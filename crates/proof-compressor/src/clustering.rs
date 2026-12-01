use std::collections::{HashMap, HashSet};
use petgraph::graph::{DiGraph, NodeIndex};
use petgraph::Direction;
use serde::{Deserialize, Serialize};
use crate::ProofNode;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProofChapter {
    pub id: usize,
    pub title: String,
    pub primary_namespace: String,
    pub node_count: usize,
    pub gateway_nodes: Vec<String>,
    pub internal_nodes: Vec<String>,
    pub depends_on_chapters: Vec<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub summary: Option<String>,
}

pub struct LouvainClustering {
    pub target_chapters: usize,
    pub resolution: f64,
}

impl LouvainClustering {
    pub fn new(target_chapters: usize) -> Self {
        Self {
            target_chapters,
            resolution: 1.0,
        }
    }

    /// Partitions the proof DAG into macro-communities (Chapters) using modularity optimization,
    /// small-community agglomeration, and recursive bisection to achieve balanced chapter sizes.
    pub fn cluster_dag(
        &self,
        graph: &DiGraph<String, ()>,
        index_to_id: &HashMap<NodeIndex, String>,
        id_to_index: &HashMap<String, NodeIndex>,
        nodes: &mut [ProofNode],
        target_theorem_id: &str,
    ) -> Vec<ProofChapter> {
        let n = graph.node_count();
        if n == 0 {
            return Vec::new();
        }

        if n <= self.target_chapters {
            return self.fallback_single_chapter(graph, index_to_id, nodes, target_theorem_id);
        }

        // 1. Build undirected weighted adjacency representation for modularity calculation
        let mut adj: Vec<Vec<(usize, f64)>> = vec![Vec::new(); n];
        let mut degrees: Vec<f64> = vec![0.0; n];

        for edge in graph.edge_indices() {
            if let Some((u, v)) = graph.edge_endpoints(edge) {
                let u_idx = u.index();
                let v_idx = v.index();
                if u_idx != v_idx {
                    adj[u_idx].push((v_idx, 1.0));
                    adj[v_idx].push((u_idx, 1.0));
                    degrees[u_idx] += 1.0;
                    degrees[v_idx] += 1.0;
                }
            }
        }

        let all_nodes: Vec<usize> = (0..n).collect();

        // 2. Initial fine-grained Louvain pass
        let mut node_to_comm = Self::run_louvain_subgraph(&all_nodes, &adj, &degrees, self.resolution);

        // Group members by community
        let mut comm_members: HashMap<usize, Vec<usize>> = HashMap::new();
        for (&u, &c) in &node_to_comm {
            comm_members.entry(c).or_default().push(u);
        }

        // 3. Small-community agglomeration: merge tiny communities (< min_size) into best connected neighbor
        let target_size = (n as f64) / (self.target_chapters as f64);
        let min_size = ((target_size * 0.35) as usize).max(4);

        loop {
            let small_comms: Vec<usize> = comm_members
                .iter()
                .filter(|(_, m)| m.len() < min_size)
                .map(|(&c, _)| c)
                .collect();

            if small_comms.is_empty() || comm_members.len() <= self.target_chapters {
                break;
            }

            // Pick the smallest community
            let &c_small = small_comms
                .iter()
                .min_by_key(|&&c| comm_members[&c].len())
                .unwrap();
            let members = comm_members.remove(&c_small).unwrap();

            // Find best connected neighboring community
            let mut neigh_weights: HashMap<usize, f64> = HashMap::new();
            for &u in &members {
                for &(v, w) in &adj[u] {
                    if let Some(&cv) = node_to_comm.get(&v) {
                        if cv != c_small && comm_members.contains_key(&cv) {
                            *neigh_weights.entry(cv).or_insert(0.0) += w;
                        }
                    }
                }
            }

            let target_comm = if let Some((&best_c, _)) = neigh_weights
                .iter()
                .max_by(|a, b| a.1.partial_cmp(b.1).unwrap())
            {
                best_c
            } else {
                // If isolated, merge with smallest available community
                *comm_members
                    .keys()
                    .min_by_key(|&&c| comm_members[&c].len())
                    .unwrap()
            };

            for &u in &members {
                node_to_comm.insert(u, target_comm);
            }
            comm_members.get_mut(&target_comm).unwrap().extend(members);
        }

        // 4. Balance to exactly target_chapters: merge or bisect
        while comm_members.len() != self.target_chapters {
            if comm_members.len() < self.target_chapters {
                // Too few communities: bisect the largest community
                let &largest_c = comm_members
                    .keys()
                    .max_by_key(|&&c| comm_members[&c].len())
                    .unwrap();
                let members = comm_members[&largest_c].clone();

                if members.len() <= 2 {
                    break;
                }

                let sub_comm = Self::run_louvain_subgraph(&members, &adj, &degrees, 1.2);
                let mut sub_groups: HashMap<usize, Vec<usize>> = HashMap::new();
                for (&u, &sc) in &sub_comm {
                    sub_groups.entry(sc).or_default().push(u);
                }

                if sub_groups.len() >= 2 {
                    let mut sorted_groups: Vec<Vec<usize>> = sub_groups.into_values().collect();
                    sorted_groups.sort_by_key(|g| std::cmp::Reverse(g.len()));

                    let new_c = comm_members.keys().max().copied().unwrap_or(0) + 1;
                    comm_members.insert(largest_c, sorted_groups[0].clone());
                    let mut remainder = Vec::new();
                    for g in &sorted_groups[1..] {
                        remainder.extend(g);
                    }
                    for &u in &remainder {
                        node_to_comm.insert(u, new_c);
                    }
                    comm_members.insert(new_c, remainder);
                } else {
                    break;
                }
            } else {
                // Too many communities: merge pair with highest normalized cross-affinity: w / (s_A + s_B)
                let mut cross_weights: HashMap<(usize, usize), f64> = HashMap::new();
                for (&u, &cu) in &node_to_comm {
                    for &(v, w) in &adj[u] {
                        if let Some(&cv) = node_to_comm.get(&v) {
                            if cu < cv && comm_members.contains_key(&cu) && comm_members.contains_key(&cv) {
                                *cross_weights.entry((cu, cv)).or_insert(0.0) += w;
                            }
                        }
                    }
                }

                let best_pair = if !cross_weights.is_empty() {
                    let mut best_score = f64::NEG_INFINITY;
                    let mut pair = (0, 0);
                    for (&(ca, cb), &w) in &cross_weights {
                        let sa = comm_members[&ca].len() as f64;
                        let sb = comm_members[&cb].len() as f64;
                        let score = w / (sa + sb);
                        if score > best_score {
                            best_score = score;
                            pair = (ca, cb);
                        }
                    }
                    pair
                } else {
                    let mut by_size: Vec<usize> = comm_members.keys().copied().collect();
                    by_size.sort_by_key(|&c| comm_members[&c].len());
                    (by_size[0], by_size[1])
                };

                let (keep_c, drop_c) = best_pair;
                let drop_members = comm_members.remove(&drop_c).unwrap();
                for &u in &drop_members {
                    node_to_comm.insert(u, keep_c);
                }
                comm_members.get_mut(&keep_c).unwrap().extend(drop_members);
            }
        }

        // 5. Build directed inter-chapter dependency graph
        let active_comms: Vec<usize> = comm_members.keys().copied().collect();
        let mut chapter_deps: HashMap<usize, HashSet<usize>> = HashMap::new();
        for &c in &active_comms {
            chapter_deps.insert(c, HashSet::new());
        }

        for i in 0..n {
            let u_idx = NodeIndex::new(i);
            let ci = node_to_comm[&i];
            for v_idx in graph.neighbors_directed(u_idx, Direction::Outgoing) {
                let cj = node_to_comm[&v_idx.index()];
                if ci != cj {
                    chapter_deps.get_mut(&ci).unwrap().insert(cj);
                }
            }
        }

        // 6. Topologically sort chapters (foundational theories first, target chapter last)
        let mut ordered_comms = active_comms.clone();
        ordered_comms.sort_by(|&a, &b| {
            let a_deps = &chapter_deps[&a];
            let b_deps = &chapter_deps[&b];
            if a_deps.contains(&b) {
                std::cmp::Ordering::Greater
            } else if b_deps.contains(&a) {
                std::cmp::Ordering::Less
            } else {
                a.cmp(&b)
            }
        });

        // Ensure the chapter containing the Target Theorem is placed last (the Apex Chapter)
        let target_node_idx = id_to_index.get(target_theorem_id);
        if let Some(&tgt_idx) = target_node_idx {
            let tgt_comm = node_to_comm[&tgt_idx.index()];
            if let Some(pos) = ordered_comms.iter().position(|&c| c == tgt_comm) {
                let elem = ordered_comms.remove(pos);
                ordered_comms.push(elem);
            }
        }

        let mut comm_to_chapter_num: HashMap<usize, usize> = HashMap::new();
        for (chap_idx, &comm_id) in ordered_comms.iter().enumerate() {
            comm_to_chapter_num.insert(comm_id, chap_idx + 1);
        }

        // 7. Gateway Identification (Exported Interface Theorems)
        // A node u in chapter C is an exported gateway if:
        // - It is the target theorem, OR
        // - It is depended on by other chapters (incoming edge from outside C) with >= 2 external callers
        //   (or it is the most-called node in chapter C).
        let mut chapters: Vec<ProofChapter> = Vec::new();
        let mut node_id_to_chapter: HashMap<String, usize> = HashMap::new();
        let mut node_id_to_is_gateway: HashMap<String, bool> = HashMap::new();

        for (chap_idx, &comm_id) in ordered_comms.iter().enumerate() {
            let chapter_num = chap_idx + 1;
            let members = &comm_members[&comm_id];

            // Count external callers for each member node
            let mut member_external_callers: HashMap<usize, usize> = HashMap::new();
            for &u in members {
                let u_idx = NodeIndex::new(u);
                let callers_count = graph
                    .neighbors_directed(u_idx, Direction::Incoming)
                    .filter(|v| node_to_comm[&v.index()] != comm_id)
                    .count();
                member_external_callers.insert(u, callers_count);
            }

            let max_external_callers = member_external_callers
                .values()
                .copied()
                .max()
                .unwrap_or(0);

            let mut internal_nodes = Vec::new();
            let mut gateway_nodes = Vec::new();
            let mut prefix_counts: HashMap<String, usize> = HashMap::new();

            for &u in members {
                let u_id = &index_to_id[&NodeIndex::new(u)];
                node_id_to_chapter.insert(u_id.clone(), chapter_num);

                let parts: Vec<&str> = u_id.split('.').collect();
                let prefix = if parts.len() >= 2 {
                    format!("{}.{}", parts[0], parts[1])
                } else {
                    parts[0].to_string()
                };
                *prefix_counts.entry(prefix).or_insert(0) += 1;

                let ext_callers = member_external_callers[&u];
                let is_target = u_id == target_theorem_id;

                // Significant gateway interface: >= 2 external callers, or top exported, or target theorem
                let is_gateway = is_target
                    || (ext_callers >= 2)
                    || (ext_callers > 0 && ext_callers == max_external_callers);

                if is_gateway {
                    gateway_nodes.push(u_id.clone());
                    node_id_to_is_gateway.insert(u_id.clone(), true);
                } else {
                    internal_nodes.push(u_id.clone());
                    node_id_to_is_gateway.insert(u_id.clone(), false);
                }
            }

            // Derive representative title
            let dominant_namespace = prefix_counts
                .into_iter()
                .max_by_key(|&(_, count)| count)
                .map(|(p, _)| p)
                .unwrap_or_else(|| format!("Module_{}", chapter_num));

            let all_member_ids: Vec<String> = members
                .iter()
                .map(|&u| index_to_id[&NodeIndex::new(u)].clone())
                .collect();
            let chapter_title = derive_chapter_title(&all_member_ids, &dominant_namespace, chapter_num, members.len(), chap_idx == ordered_comms.len() - 1);

            let depends_on: Vec<usize> = chapter_deps[&comm_id]
                .iter()
                .filter_map(|other_comm| comm_to_chapter_num.get(other_comm).copied())
                .filter(|&other_num| other_num != chapter_num)
                .collect();

            chapters.push(ProofChapter {
                id: chapter_num,
                title: chapter_title,
                primary_namespace: dominant_namespace,
                node_count: members.len(),
                gateway_nodes,
                internal_nodes,
                depends_on_chapters: depends_on,
                summary: None,
            });
        }

        // 8. Update ProofNode fields with cluster information
        for node in nodes.iter_mut() {
            if let Some(&chap_num) = node_id_to_chapter.get(&node.id) {
                node.cluster_id = Some(chap_num);
                node.is_gateway = *node_id_to_is_gateway.get(&node.id).unwrap_or(&false);
                let chap = &chapters[chap_num - 1];
                node.cluster_name = Some(chap.title.clone());
            }
        }

        chapters
    }

    /// Runs local modularity optimization on a specific subset of nodes (induced subgraph)
    fn run_louvain_subgraph(
        node_indices: &[usize],
        adj: &[Vec<(usize, f64)>],
        degrees: &[f64],
        resolution: f64,
    ) -> HashMap<usize, usize> {
        let sub_n = node_indices.len();
        if sub_n <= 1 {
            return node_indices.iter().map(|&u| (u, 0)).collect();
        }

        let idx_set: HashSet<usize> = node_indices.iter().copied().collect();
        let sub_deg: HashMap<usize, f64> = node_indices.iter().map(|&u| (u, degrees[u])).collect();
        let sub_m2: f64 = sub_deg.values().sum();
        let m2 = if sub_m2 > 0.0 { sub_m2 } else { 1.0 };

        let mut community: HashMap<usize, usize> = node_indices.iter().map(|&u| (u, u)).collect();
        let mut comm_tot: HashMap<usize, f64> = node_indices.iter().map(|&u| (u, sub_deg[&u])).collect();

        for _pass in 0..25 {
            let mut moves = 0;
            for &u in node_indices {
                let curr_c = community[&u];
                let k_u = sub_deg[&u];
                if k_u == 0.0 {
                    continue;
                }

                let mut comm_weights: HashMap<usize, f64> = HashMap::new();
                for &(v, w) in &adj[u] {
                    if idx_set.contains(&v) {
                        let c = community[&v];
                        *comm_weights.entry(c).or_insert(0.0) += w;
                    }
                }

                let k_u_in_curr = *comm_weights.get(&curr_c).unwrap_or(&0.0);
                *comm_tot.get_mut(&curr_c).unwrap() -= k_u;

                let mut best_c = curr_c;
                let mut best_gain = 0.0;

                for (&cand_c, &k_u_in_cand) in &comm_weights {
                    if cand_c == curr_c {
                        continue;
                    }
                    let tot_cand = comm_tot[&cand_c];
                    let penalty = resolution * (k_u * (tot_cand - comm_tot[&curr_c])) / m2;
                    let gain = (k_u_in_cand - k_u_in_curr) - penalty;
                    if gain > best_gain {
                        best_gain = gain;
                        best_c = cand_c;
                    }
                }

                community.insert(u, best_c);
                *comm_tot.entry(best_c).or_insert(0.0) += k_u;

                if best_c != curr_c {
                    moves += 1;
                }
            }

            if moves == 0 {
                break;
            }
        }

        // Remap to compact indices 0..K
        let mut remap: HashMap<usize, usize> = HashMap::new();
        let mut compact: HashMap<usize, usize> = HashMap::new();
        for (&u, &c) in &community {
            let next_id = remap.len();
            let compact_c = *remap.entry(c).or_insert(next_id);
            compact.insert(u, compact_c);
        }

        compact
    }

    fn fallback_single_chapter(
        &self,
        _graph: &DiGraph<String, ()>,
        _index_to_id: &HashMap<NodeIndex, String>,
        nodes: &mut [ProofNode],
        target_theorem_id: &str,
    ) -> Vec<ProofChapter> {
        let all_ids: Vec<String> = nodes.iter().map(|n| n.id.clone()).collect();
        let chap = ProofChapter {
            id: 1,
            title: "Chapitre 1 : Preuve Globale".to_string(),
            primary_namespace: "Global".to_string(),
            node_count: all_ids.len(),
            gateway_nodes: vec![target_theorem_id.to_string()],
            internal_nodes: all_ids.iter().filter(|&id| id != target_theorem_id).cloned().collect(),
            depends_on_chapters: vec![],
            summary: None,
        };
        for node in nodes.iter_mut() {
            node.cluster_id = Some(1);
            node.cluster_name = Some(chap.title.clone());
            node.is_gateway = node.id == target_theorem_id;
        }
        vec![chap]
    }
}

fn extract_domain_keywords(id: &str) -> Vec<String> {
    let mut words = Vec::new();
    let stop_words: HashSet<&str> = [
        "theorems", "thm", "mathlib", "p2m", "sol", "util", "inst", "of", "to", "is", "and", "in", 
        "at", "by", "for", "with", "lemma", "theorem", "def", "mk", "apply", "coe", "self", "eq", 
        "ne", "iff", "prop", "true", "false", "type", "sort", "nat", "int", "rat", "real", "exists",
        "has", "not", "one", "zero", "two", "three", "four", "five", "all", "any"
    ].iter().cloned().collect();

    // Split on . and _
    for part in id.split(&['.', '_'][..]) {
        if part.is_empty() {
            continue;
        }
        // Split camel case: e.g. "FreyPackage" -> "Frey", "Package"
        let mut current_word = String::new();
        for ch in part.chars() {
            if ch.is_uppercase() && !current_word.is_empty() {
                let lower = current_word.to_lowercase();
                if lower.len() > 2 && !stop_words.contains(lower.as_str()) {
                    words.push(current_word);
                }
                current_word = String::new();
            }
            current_word.push(ch);
        }
        if !current_word.is_empty() {
            let lower = current_word.to_lowercase();
            if lower.len() > 2 && !stop_words.contains(lower.as_str()) {
                words.push(current_word);
            }
        }
    }
    words
}

fn derive_chapter_title(
    member_ids: &[String],
    dominant_namespace: &str,
    chapter_num: usize,
    size: usize,
    is_apex: bool,
) -> String {
    if is_apex {
        return format!("Chapitre {} : Apex de la Démonstration & Thèse Principale ({} lemmes)", chapter_num, size);
    }

    let mut keyword_counts: HashMap<String, usize> = HashMap::new();
    for id in member_ids {
        for kw in extract_domain_keywords(id) {
            *keyword_counts.entry(kw).or_insert(0) += 1;
        }
    }

    let mut sorted_kws: Vec<(String, usize)> = keyword_counts.into_iter().collect();
    sorted_kws.sort_by(|a, b| b.1.cmp(&a.1));

    let top_kws: Vec<String> = sorted_kws
        .into_iter()
        .take(3)
        .map(|(kw, _)| kw)
        .collect();

    let theme = if !top_kws.is_empty() {
        top_kws.join(" & ")
    } else if !dominant_namespace.is_empty() {
        dominant_namespace.to_string()
    } else {
        "Fondations & Lemmes Auxiliaires".to_string()
    };

    format!("Chapitre {} : {} ({} lemmes)", chapter_num, theme, size)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_louvain_dag_clustering() {
        let mut graph: DiGraph<String, ()> = DiGraph::new();
        let mut index_to_id = HashMap::new();
        let mut id_to_index = HashMap::new();

        let ids = vec![
            "Order.le_refl",
            "Order.le_trans",
            "Group.add_assoc",
            "Group.add_comm",
            "Target.theorem",
        ];

        for id in ids.iter() {
            let idx = graph.add_node(id.to_string());
            index_to_id.insert(idx, id.to_string());
            id_to_index.insert(id.to_string(), idx);
        }

        graph.add_edge(NodeIndex::new(1), NodeIndex::new(0), ());
        graph.add_edge(NodeIndex::new(3), NodeIndex::new(2), ());
        graph.add_edge(NodeIndex::new(4), NodeIndex::new(1), ());
        graph.add_edge(NodeIndex::new(4), NodeIndex::new(3), ());

        let mut nodes: Vec<ProofNode> = ids
            .iter()
            .map(|&id| ProofNode {
                id: id.to_string(),
                name: id.to_string(),
                kind: "lemma".to_string(),
                statement_lean: "test".to_string(),
                statement_sexpr: None,
                proof_term_raw: None,
                tactics_count: 5,
                file: None,
                line: None,
                dependencies: vec![],
                is_mathlib: false,
                classification: crate::NodeClassification::RoutinePlumbing,
                annotation: None,
                cluster_id: None,
                cluster_name: None,
                is_gateway: false,
            })
            .collect();

        let clusterer = LouvainClustering::new(2);
        let chapters = clusterer.cluster_dag(
            &graph,
            &index_to_id,
            &id_to_index,
            &mut nodes,
            "Target.theorem",
        );

        assert!(!chapters.is_empty(), "Must produce chapters");
        assert!(chapters.len() <= 3, "Must respect target chapter count");

        let target_node = nodes.iter().find(|n| n.id == "Target.theorem").unwrap();
        assert!(target_node.cluster_id.is_some());
        assert!(target_node.is_gateway);
    }
}
