# Lean 4 formalization of Paper III, Sections 3–4 (part) — version 5

**License:** Apache-2.0 (see `LICENSE`).

This record contains a Lean 4 formalization of results of Sections 3–4 of the paper

> Tejasvi S. Tomar, *Super-Logarithmic Gaps for Non-Commutative Rank, Dimension-Dependent Bounds, and
> Tightness of the Multilinear Partition-Rank Constant 2^d* (2026). Zenodo `10.5281/zenodo.25458155`
> (concept `10.5281/zenodo.25458154`), aiXiv `2612.07834`, Hexagon `2612.04951`.

It is a standalone package (namespace `PaperIII`) that depends only on Mathlib: 33 library modules and one
axiom-check file, 9,151 lines of Lean in total. `AxiomsCheck/PaperIIIAxioms.lean` prints the axioms of 147
declarations (146 theorems and one definition). Each depends only on `propext`, `Classical.choice` and
`Quot.sound`. The sources contain no `sorry`,
no `axiom` declaration, no `native_decide` and no `set_option`.

## What is new in version 5

Version 1 of this record is Zenodo `10.5281/zenodo.25475920`, version 2 is `10.5281/zenodo.25481935`,
version 3 is `10.5281/zenodo.25487588`, and version 4 is `10.5281/zenodo.25491473`. Version 4 proved the
results of Sections 3–4 over every infinite field with no named input. Version 5 adds:

- **Lemma 2.1 without `PR_F`** (module `AnyField.lean`): for a matrix space `L` over a field `F` and its base
  change `L_K` (`bc K L`), `ncrk_K(L_K) ≤ ncrk_F(L)` for every extension `K/F` (`ncrk_bc_le`), and equality for
  every algebraic extension (`ncrk_le_ncrk_bc`, `ncrk_bc_eq`), through the filtration argument (`blowup`); see
  `FORMALIZATION.md`, note 21.
- **The bounds of Theorem 1.2 (1)–(3) for matrix spaces over every field `F`, finite or infinite, with no named
  input**, the commutative rank being taken over the algebraic closure as in the paper:
  `ncrk_le_H12_anyField`, `ncrk_le_two_mul_sub_three_anyField`, `ncrk_log_bound_anyField`,
  `ncrk_superlog_anyField`, `ncrk_superlog_tower_anyField` and `ncrk_logstar_anyField`.
- **Theorem 1.2 (4), order-3 slice rank over every field** (module `SliceRank.lean`): the slice rank `SR_F(T)`
  (`sliceRank`, an attained minimum), the covering step `SR_F(T) ≤ ncrk_F` of the slice pencil
  (`sliceRank_le_ncrk`), and, with `r = max_{x ∈ F̄^a} rank M(x)` (`genRank`, `genRank_eq_crk`), the bounds
  `SR_F(T) ≤ H₁₂(r)`, `SR_F(T) ≤ 2r − 3` for `r ≥ 7`, the logarithmic bound, the bound through `c_K`, its form
  for `r ≥ T_{K+4}` and the bound through `log₂*` (`sliceRank_le_H12`, `sliceRank_le_two_mul_sub_three`,
  `sliceRank_log_bound`, `sliceRank_superlog`, `sliceRank_superlog_tower`, `sliceRank_logstar`); see note 22.

All other source files of version 4 are unchanged except `Main.lean` (new imports and docstrings),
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
- **The classification input** (`crk = 2`, `ncrk = 3` implies `Alt₃`), **Proposition 3.3** (`M(5) ≤ 7`),
  **Lemma 3.4**, **Proposition 3.5** (`M(8) ≤ 13`, `M(12) ≤ 21`) and the bound **`M(4) ≤ 6`**, over every
  infinite field.
- **Lemma 4.1 (1)–(3)**, including the uniqueness of the minimal compression of `R(L)`, and **Lemma 4.2** (the
  bootstrap, with the paper's threshold `8 r₀ + 4D + 9η`), for matrix spaces over infinite fields.
- **Lemma 3.1 (1)–(2)** and the normal form (over infinite fields), and **Lemma 3.2** (over every field).
- **The five lower bounds on `δ_M` in Theorem 1.3 (2)**, for an abstract function `M` with the stated
  properties.
- Theorem 1.2 (2)–(3) also for an abstract defect function `Δ`, from the inputs listed in `FORMALIZATION.md`.
- **Lemma 2.1 without `PR_F`**: `ncrk_F(L) = ncrk_K(L_K)` for algebraic `K/F`, and `≤` for every extension.

Not formalized are, in particular:
- the full classification of matrix spaces of rank at most 2 (only its consequence for `crk = 2`, `ncrk = 3`
  is proved);
- the identity `PR_F(L) = ncrk_F(L)` (partition rank is not defined here; `ncrk_F(L) = ncrk(L)` is proved);
- the limit `Δ(r)/log r → ∞` in a form over every field (it is proved over infinite fields), and the form
  `SR_F(T) ≤ 2r − Δ(r)` with `Δ` defined over all fields (the bounds that follow from it are proved);
- the equality of minimal compression size under non-algebraic extensions (only `≤` is proved);
- the lower bounds behind the exact table `M(0..8)`, including `Δ(6) = 2`;
- Theorem 1.3 (1) and the partition-rank bound of Theorem 1.3 (2);
- Theorems 1.1 and 1.4, and Section 5.

## Relation to the companion record

Theorem 1.1, Lemma 2.1 and further results of the same paper are formalized in the companion Lean record
(Zenodo concept `10.5281/zenodo.25468399`; version 2 is `10.5281/zenodo.25475235`). Its Lemma 2.1 includes
`PR_F(L) = ncrk_F(L)`. That record also contains:
- Lemmas 3.1–3.2;
- the bound `ncrk(L) ≤ 2r − s₂(r)`.

This record reproves those results, and the minimal-compression part of Lemma 2.1, with its own definitions
as building blocks, and does not depend on the companion record. Its new coverage relative to the companion record is:
- Theorem 1.2 (1)–(4), with the bounds over every field;
- the classification input, Proposition 3.3, Lemma 3.4, Proposition 3.5 and `M(4) ≤ 6`, over every infinite
  field;
- Lemmas 4.1 (1)–(3) and 4.2;
- the five lower bounds on `δ_M` of Theorem 1.3 (2).

## Layout

- `paper3_lean.tar.gz` contains:
  - `lean/PaperIII/*.lean`, the 33 library modules;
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
