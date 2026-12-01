import json

with open("examples/blind_hierarchical_flt.json", "r", encoding="utf-8") as f:
    d = json.load(f)

print("=== AUDIT FORENSIQUE DU DÉCOMPILATEUR v7.0 (ZERO PRIOR & 2-HOP ADAPTATIF) ===")
print("Version:", d.get("version"))
print("Methodology:", d.get("methodology"))
print("Optimal Chapters K*:", d.get("optimal_chapters_count"))
print("Max Modularity Q:", d.get("max_modularity_q"))
print("Total Internal Declarations in Cone:", d.get("total_nodes"))
print("Total Master Gateways:", len(d.get("master_gateways", [])))

print("\n" + "="*70)
print("=== LES 10 CHAPITRES ÉMERGENTS (MAXIMISATION DE MODULARITÉ Q) ===")
print("="*70)
for c in d.get("chapters", []):
    print(f"\n[Chapitre {c['id']:2d}] {c['title']}")
    print("  Signature typée dominante (Syntax-Directed PascalCase):", ", ".join(c.get("top_ast_types", [])))
    print("  Synthèse ascendante du domaine:\n   ", c.get("summary"))

print("\n" + "="*70)
print("=== STRATIFICATION TOPOLOGIQUE DES 44 PASSERELLES (PROFONDEURS 0 À 30) ===")
print("="*70)
for idx, gw in enumerate(d.get("master_gateways", []), 1):
    name = gw["name"]
    cid = gw["chapter_id"]
    prof = gw.get("topological_depth", 0)
    dom = gw.get("dominated_volume", 0)
    horizon = gw["annotation"].get("horizon", "1-hop")
    print(f"[{idx:2d}] Chap {cid:2d} | Prof {prof:2d} | Dom {dom:5d} | {horizon} | {name[:55]}")

print("\n" + "="*70)
print("=== ÉCHANTILLON D'ANNOTATIONS AMNÉSIQUES À 2-SAUTS ===")
print("="*70)
sample_keys = [
    "AlgebraicGeometry_Scheme_Modules_IsInvertible_tensor",
    "ResidualGaloisRep_exists_taylorWilesPrimes_finrank",
    "groupCohomology_greenbergWiles_eq_unramifiedMenu_e",
    "CerednikDrinfeld_QM_IsFineModuli_exists_cerednikDr",
    "FreyPackage_no_frey_package"
]

for gw in d.get("master_gateways", []):
    if any(k in gw["name"] for k in sample_keys):
        print(f"\n* Lemme: {gw['name']} (Chapitre {gw['chapter_id']}, Profondeur {gw.get('topological_depth', 0)})")
        stmt = gw["annotation"].get("latex_statement") or gw["annotation"].get("enonce_fr") or ""
        sketch = gw["annotation"].get("proof_sketch") or gw["annotation"].get("mecanisme_deductif") or ""
        print("  LaTeX:", stmt[:120], "...")
        print("  Déduction locale à 2-sauts:\n   ", sketch)

print("\n" + "="*70)
print("=== SYNTHÈSE GLOBALE APEX DÉCOUVERTE DE BAS EN HAUT ===")
print("="*70)
print(d.get("global_synthesis"))
