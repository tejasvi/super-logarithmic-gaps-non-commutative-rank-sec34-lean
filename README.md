# Lean 4 formalization of Paper III, Sections 3–4 (part) — version 7

**License:** Apache-2.0 (see `LICENSE`).

This record contains a Lean 4 formalization of results of Sections 3–4 of the paper

> Tejasvi S. Tomar, *Super-Logarithmic Gaps for Non-Commutative Rank, Dimension-Dependent Bounds, and
> Tightness of the Multilinear Partition-Rank Constant 2^d* (2026). Zenodo `10.5281/zenodo.25458155`
> (concept `10.5281/zenodo.25458154`), aiXiv `2612.07834`, Hexagon `2612.04951`.

It is a standalone package (namespace `PaperIII`) that depends only on Mathlib: 40 library modules and one
axiom-check file, 11,865 lines of Lean in total. `AxiomsCheck/PaperIIIAxioms.lean` prints the axioms of 223
declarations (222 theorems and one definition). Each depends only on `propext`, `Classical.choice` and
`Quot.sound`. The sources contain no `sorry`,
no `axiom` declaration, no `native_decide` and no `set_option`.

## What is new in version 7

Version 1 of this record is Zenodo `10.5281/zenodo.25475920`, version 2 is `10.5281/zenodo.25481935`,
version 3 is `10.5281/zenodo.25487588`, version 4 is `10.5281/zenodo.25491473`, version 5 is
`10.5281/zenodo.25498498`, and version 6 is `10.5281/zenodo.25500860`. Version 6 added the exact table
`M(0..8)` and Theorem 1.4 (1) with the upper bound of Theorem 1.4 (2). Version 7 adds:

- **Lemma 2.1 for every field extension** (module `AnyExt.lean`): `ncrk_K(L_K) = ncrk_F(L)` for every field
  extension `K/F`, algebraic or not (`ncrk_bc_eq_any`). The paper's abstract states this invariance for arbitrary
  field extensions, and its Lemma 2.1 proves the case `K = F̄` by a filtration argument, formalized in version 5.
  The invariance is known (the paper cites Fortin and Reutenauer, [FR04, Corollary 3]). Here a minimal
  compression of `L_K` gives a solution in `K` of a polynomial system over `F`; Hilbert's Nullstellensatz gives a
  solution in `F̄`, hence a compression of `L_{F̄}` of at most the same size, and the algebraic case finishes the
  proof; see `FORMALIZATION.md`, note 25.
- **`M(r)` and `Δ(r)` over all fields** (module `AllFields.lean`; fields and index types in `Type`, see note 26):
  the paper's `M(r)`, the largest `ncrk` over all fields and matrix formats at commutative rank `r` over `F̄`
  (`Mall`), and `Δ(r) = 2r − M(r)` (`defectAll`). `M(r)` is attained, `r ≤ M(r) ≤ H₁₂(r)`, and `M` is monotone.
  For this `M` and `Δ`:
  - the exact table: `M(r) = Mtable r` for `r ≤ 8`, attained over every field, and `Δ(6) = 2`
    (`Mall_eq_Mtable`, `exists_eq_Mall_of_fin_nine`, `defectAll_six`);
  - the bounds of Theorem 1.2 (1)–(3), and the limit `Δ(r)/log r → ∞` (`defectAll_div_log_tendsto`), which
    also holds for the least defect over each single field, finite or infinite
    (`defectAnyField_div_log_tendsto`);
  - Theorem 1.2 (4) in the paper's form `SR_F(T) ≤ 2r − Δ(r)` (`sliceRank_le_two_mul_sub_defectAll`);
  - the five lower bounds of Theorem 1.3 (2) on `δ_M` for the paper's `M` (`deltaMall_ge_s2`, ...).

  See note 26.

All other source files of version 6 are unchanged except `Main.lean` (new imports and docstrings),
`AxiomsCheck/PaperIIIAxioms.lean` and `DEPS.txt` (new entries).

## What is formalized

The full inventory, with the inputs of every theorem, is **`FORMALIZATION.md`**. In summary:

- **The bounds of Theorem 1.2 (1)–(4) over every field, finite or infinite, with no named input** (the
  `_anyField` forms and `SliceRank.lean`), from the following.
- **Theorem 1.2, for matrix spaces over every infinite field, with no named input** (the `_final` forms).
  Intermediate forms are also included: `ncrk_le_H12_inf`, `ncrk_log_bound_all` and `ncrk_superlog` take the
  base cases of Theorem 1.2 (1) at commutative rank `r = 4, 5, 8, 12` as explicit premises, and the `_classif`
  forms take the classification input.
  - (1) `ncrk(L) ≤ H₁₂(crk L)`, with the closed form of `H₁₂`.
  - (2) Its first assertion: if `Δ(t) ≥ D` for `t ≥ r₀`, then `Δ(r) ≥ D + 1` for `r ≥ R_next(D, r₀)`. And the
    bound `ncrk(L) ≤ 2r − ⌊(log₂ r)/3⌋ − 1 − 1_{r ≥ 7}` for `r = crk L ≥ 1`.
  - (3) The main display: `2 crk L − ncrk L ≥ c_K ∏_{j=1}^{K} log₂^{(j)}(crk L)` for `crk L ≥ R_K`; the form
    "every `r ≥ T_{K+4}`"; `Δ(r)/log r → ∞`; and the bound through `log₂*` for `r > T_5`.
- **`M(r)` and `Δ(r)` over all fields** (`AllFields.lean`; fields and index types in `Type`), from the
  `_anyField` forms:
  - the exact table `M(r) = Mtable r` for `r ≤ 8`, and `Δ(6) = 2`;
  - Theorem 1.2 (1)–(3) for the paper's `Δ`, including `Δ(r)/log r → ∞`, which also holds for the least defect
    over each single field;
  - Theorem 1.2 (4) in the form `SR_F(T) ≤ 2r − Δ(r)`;
  - the five lower bounds of Theorem 1.3 (2) for the paper's `M`.
- **The classification input** (`crk = 2`, `ncrk = 3` implies `Alt₃`), **Proposition 3.3** (`M(5) ≤ 7`),
  **Lemma 3.4**, **Proposition 3.5** (`M(8) ≤ 13`, `M(12) ≤ 21`) and the bound **`M(4) ≤ 6`**, over every
  infinite field.
- **Lemma 4.1 (1)–(3)**, including the uniqueness of the minimal compression of `R(L)`, and **Lemma 4.2** (the
  bootstrap, with the paper's threshold `8 r₀ + 4D + 9η`), for matrix spaces over infinite fields.
- **Lemma 3.1 (1)–(2)** and the normal form (over infinite fields), and **Lemma 3.2** (over every field).
- **The five lower bounds on `δ_M` in Theorem 1.3 (2)**, for an abstract function `M` with the stated
  properties, and for the paper's `M`.
- Theorem 1.2 (2)–(3) also for an abstract defect function `Δ`, from the inputs listed in `FORMALIZATION.md`.
- **Lemma 2.1 without `PR_F`**: `ncrk_F(L) = ncrk_K(L_K)` for every field extension `K/F`; for algebraic
  `K/F` this is the paper's filtration argument, and the general case adds Hilbert's Nullstellensatz.
- **The exact table `M(0..8)`** of Theorem 1.2 (1), upper and lower bounds, over every field, also for the
  paper's `M` over all fields (`Mall_eq_Mtable`).
- **Theorem 1.4 (1) and the upper bound of Theorem 1.4 (2)**, over every field.

Not formalized are, in particular:
- the full classification of matrix spaces of rank at most 2 (only its consequence for `crk = 2`, `ncrk = 3`
  is proved);
- the identity `PR_F(L) = ncrk_F(L)` (partition rank is not defined here; `ncrk_F(L) = ncrk(L)` is proved);
- Theorem 1.3 (1) and the partition-rank bound of Theorem 1.3 (2);
- the exactness statement of Theorem 1.4 (2) and Theorem 1.4 (3)–(4);
- Theorem 1.1.

## Relation to the companion record

Theorem 1.1, Lemma 2.1 and further results of the same paper are formalized in the companion Lean record
(Zenodo concept `10.5281/zenodo.25468399`; version 2 is `10.5281/zenodo.25475235`). Its Lemma 2.1 includes
`PR_F(L) = ncrk_F(L)`, and it contains Theorem 1.3 (1) and the exactness in Theorem 1.4 (2). That record also contains:
- Lemmas 3.1–3.2;
- the bound `ncrk(L) ≤ 2r − s₂(r)`.

This record reproves those results, and the minimal-compression part of Lemma 2.1, with its own definitions
as building blocks, and does not depend on the companion record. Its new coverage relative to the companion record is:
- Theorem 1.2 (1)–(4), with the bounds over every field, `M(r)` and `Δ(r)` over all fields, and the exact
  table `M(0..8)`;
- Theorem 1.4 (1) and the upper bound of Theorem 1.4 (2);
- the classification input, Proposition 3.3, Lemma 3.4, Proposition 3.5 and `M(4) ≤ 6`, over every infinite
  field;
- Lemmas 4.1 (1)–(3) and 4.2;
- the five lower bounds on `δ_M` of Theorem 1.3 (2).

## Layout

- `paper3_lean.tar.gz` contains:
  - `lean/PaperIII/*.lean`, the 40 library modules;
  - `lean/AxiomsCheck/PaperIIIAxioms.lean`;
  - `lean/DEPS.txt`, the import graph.
- `logs/full/` holds the logs of the recorded clean build: per-module exit codes, compiler output, timings
  and the axiom output.
- `FORMALIZATION.md`, `NOVELTY.md`, `AUDIT.md` and `AUDIT_RESOLUTION.md` are the documentation, the novelty
  check, the independent audits (one per stage of the record) and the responses to them.
- `lean-toolchain` and `lakefile.toml` are provided for building with Lake.

## Build and verify

- **Toolchain:** Lean 4 `v4.35.0` (`lean-toolchain`) and Mathlib at commit
  `56a005855ea17e0b0958f73ec801ae140b0a1679` (`lakefile.toml`).
- **Build with Lake:**
  ```
  tar xzf paper3_lean.tar.gz
  cp lean-toolchain lakefile.toml lean/
  cd lean
  lake exe cache get && lake build
  ```
- **Verify:** `lake env lean AxiomsCheck/PaperIIIAxioms.lean` prints the axioms of each theorem.
- **How this release was checked:**
  - every module was compiled from source with `lean`, in the dependency order of `DEPS.txt`, against a
    prebuilt Mathlib at the commit above;
  - the options were `-DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false`, from an empty
    output directory;
  - `AxiomsCheck/PaperIIIAxioms.lean` was then run;
  - `lake` itself was not run in that check.
- **Checksums:** `sha256sum -c SHA256SUMS`.

## Acknowledgement

Generative AI tools were used to write code, run analyses and draft text; the author directed the work and
takes full responsibility for its content. The audit reports in `AUDIT.md` are independent readings of the
Lean sources against the paper by AI agents that did not write the code.
