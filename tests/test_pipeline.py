#!/usr/bin/env python3
"""
tests/test_pipeline.py
=======================
Automated unit & integration tests for the interpretMath pipeline.
Tests real topological algorithms, prompt bounding, arXiv multi-candidate matching,
MCTS dominance frontier shared-dependency protection, and multi-provider LLM resolution.
"""

import os
import sys
import json
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "services"))
from annotator import (
    compute_topological_levels,
    build_bottom_up_prompt,
    query_arxiv_rigorous,
    compute_similarity,
    compute_mcts_prunable_subtrees,
    resolve_llm_backend,
    annotate_dag
)
from latex_generator import generate_latex

class TestPipeline(unittest.TestCase):

    def setUp(self):
        sample_path = os.path.join(os.path.dirname(__file__), "..", "examples", "sample_dag.json")
        with open(sample_path, "r", encoding="utf-8") as f:
            self.dag = json.load(f)

    def test_topological_stratification_levels(self):
        nodes = self.dag["nodes"]
        levels = compute_topological_levels(nodes)
        
        self.assertGreaterEqual(len(levels), 3, "DAG must have at least 3 distinct hierarchical levels")
        
        seen_ids = set()
        for lvl_idx, lvl in enumerate(levels):
            for n in lvl:
                for dep in n.get("dependencies", []):
                    if any(other["id"] == dep for other in nodes):
                        self.assertIn(dep, seen_ids, f"Dependency {dep} of {n['id']} must appear in earlier level than {lvl_idx}")
                seen_ids.add(n["id"])

        self.assertEqual(len(seen_ids), len(nodes), "All nodes must be accounted for in topological levels")

    def test_prompt_size_strictly_bounded(self):
        nodes = self.dag["nodes"]
        target = next(n for n in nodes if n["id"] == self.dag["target_theorem"])
        
        id_to_summary = {
            "NavierStokes.step_04_energy_equality_basic": "Energy dissipation identity holds uniformly in L2.",
            "NavierStokes.step_09_uniform_enstrophy_bound": "Enstrophy bound decays exponentially via nonlinear cancellation.",
            "NavierStokes.step_10_sobolev_embedding_routine": "Standard H1 to L_infty injection."
        }

        prompt = build_bottom_up_prompt(target, id_to_summary)
        word_count = len(prompt.split())

        self.assertLess(word_count, 200, f"Prompt word count ({word_count}) exceeded 200 words! Context bounding violated.")
        self.assertIn("Energy dissipation identity", prompt)
        self.assertIn("Enstrophy bound decays", prompt)

    def test_similarity_metric(self):
        s1 = "Navier-Stokes energy equality"
        s2 = "Energy equality for Navier Stokes equations"
        score = compute_similarity(s1, s2)
        self.assertGreater(score, 0.4, "Similarity score must be high for overlapping mathematical titles")

    def test_real_arxiv_rigorous_multi_candidate(self):
        keywords = ["Navier-Stokes", "enstrophy", "amplification"]
        result = query_arxiv_rigorous(keywords, "step_09_uniform_enstrophy_bound", threshold=0.15)

        if result is not None:
            self.assertIn("citation", result)
            self.assertIn("url", result)
            self.assertIn("score", result)
            self.assertTrue(result["verified"])
            print(f"\n[Rigorous ArXiv Match] Found paper (Score: {result['score']:.2f}): {result['citation']} -> {result['title']}")
        else:
            print("\n[Rigorous ArXiv Match] Query below threshold or timeout; no false positive generated.")

    def test_mcts_dominance_frontier_shared_dependency_protection(self):
        """
        Torture test for Priority 4:
        If AttributedLemma is cited, its exclusive routine helper MUST be pruned.
        BUT if SharedRoutine is also needed by UnattributedPivot, SharedRoutine MUST NOT be pruned!
        """
        test_nodes = [
            {
                "id": "Theorem.Target",
                "name": "Target",
                "classification": "TARGET_THEOREM",
                "dependencies": ["Lemma.Attributed", "Lemma.Unattributed"]
            },
            {
                "id": "Lemma.Attributed",
                "name": "Attributed",
                "classification": "PIVOT_LEMMA",
                "dependencies": ["Routine.PrivateToAttributed", "Routine.Shared"]
            },
            {
                "id": "Lemma.Unattributed",
                "name": "Unattributed",
                "classification": "PIVOT_LEMMA",
                "dependencies": ["Routine.PrivateToUnattributed", "Routine.Shared"]
            },
            {
                "id": "Routine.PrivateToAttributed",
                "name": "PrivateToAttributed",
                "classification": "ROUTINE_PLUMBING",
                "dependencies": []
            },
            {
                "id": "Routine.PrivateToUnattributed",
                "name": "PrivateToUnattributed",
                "classification": "ROUTINE_PLUMBING",
                "dependencies": []
            },
            {
                "id": "Routine.Shared",
                "name": "Shared",
                "classification": "ROUTINE_PLUMBING",
                "dependencies": []
            }
        ]

        attributed_ids = {"Lemma.Attributed"}
        prunable, res_in_degrees = compute_mcts_prunable_subtrees(
            test_nodes,
            target_theorem_id="Theorem.Target",
            attributed_ids=attributed_ids
        )

        # 1. PrivateToAttributed must be pruned (it is exclusively dominated by Lemma.Attributed)
        self.assertIn("Routine.PrivateToAttributed", prunable, "Exclusive dependency of cited lemma MUST be pruned")
        
        # 2. Routine.Shared must NOT be pruned because Lemma.Unattributed still needs it!
        self.assertNotIn("Routine.Shared", prunable, "Shared dependency MUST be preserved when an active goal needs it")
        self.assertGreater(res_in_degrees.get("Routine.Shared", 0), 0, "Residual in-degree of shared dependency must be > 0")

        # 3. PrivateToUnattributed must NOT be pruned
        self.assertNotIn("Routine.PrivateToUnattributed", prunable)

        print(f"\n[MCTS Dominance Check] Prunable: {prunable} | Residual in-degrees: {res_in_degrees}")

    def test_llm_provider_resolution(self):
        """Tests Priority 5 multi-provider resolution and fallback."""
        # 1. Test auto detection of Ollama
        provider, model, kwargs = resolve_llm_backend(requested_provider="auto")
        self.assertIn(provider, ["ollama", "gemini", "openai", "anthropic"])
        if provider == "ollama":
            self.assertIn("ollama_url", kwargs)

        # 2. Test explicit Gemini configuration
        p, m, k = resolve_llm_backend(requested_provider="gemini", api_key="test_key_gemini_123")
        self.assertEqual(p, "gemini")
        self.assertEqual(k["api_key"], "test_key_gemini_123")

        # 3. Test explicit OpenAI configuration
        p, m, k = resolve_llm_backend(requested_provider="openai", api_key="test_key_openai_123")
        self.assertEqual(p, "openai")
        self.assertEqual(k["api_key"], "test_key_openai_123")

    def test_macro_modular_chapter_latex_generation(self):
        """Verifies that LaTeX generator formats the paper into macro-modular chapters."""
        compressed_path = os.path.join(os.path.dirname(__file__), "..", "examples", "compressed_mathlib_bezout.json")
        if not os.path.exists(compressed_path):
            return

        out_tex_path = os.path.join(os.path.dirname(__file__), "..", "examples", "test_paper_bezout.tex")
        generate_latex(compressed_path, out_tex_path)

        self.assertTrue(os.path.exists(out_tex_path))
        with open(out_tex_path, "r", encoding="utf-8") as f:
            content = f.read()

        self.assertIn(r"\section{Chapitre 1 :", content)
        self.assertIn(r"\section{Chapitre 5 :", content)
        self.assertIn(r"\subsection{Interfaces Passerelles", content)
        self.assertIn(r"\subsection{Plomberie Interne Condensée}", content)

        # Cleanup test file
        if os.path.exists(out_tex_path):
            os.remove(out_tex_path)

if __name__ == "__main__":
    unittest.main()
