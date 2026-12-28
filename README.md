# rado-dpl-lean4

Lean 4 (`v4.34.1`) pure-Mathlib formalization for *Extending Rado Colorings by One Point: Distance Pairs and Compression in Lean 4* (Concept DOI `10.5281/zenodo.20346816`).

- **Toolchain**: `leanprover/lean4:v4.34.1`
- **Dependencies**: `mathlib` (`d13f23b723b8a846827a245b89c10fc7d3f11612`) only (zero SAT axioms).
- **Verify root**: `RadoDplLean.VerifyRoot`
- **Audited endpoints**: `RadoDplLean/AxiomAudit.lean` (15 endpoints covering P1–P10, `thm_lower`, `thm_k1`, `opening_example`, `opening_separation`, and `rdl_main`).
- **Permitted axioms**: strictly `[propext, Classical.choice, Quot.sound]`.
