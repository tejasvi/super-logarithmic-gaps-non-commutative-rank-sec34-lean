# Lean 4 formalization of Paper III, Sections 3–4 (part) — version 3

**License:** Apache-2.0 (see `LICENSE`).

This record contains a Lean 4 formalization of results of Sections 3–4 of the paper

> Tejasvi S. Tomar, *Super-Logarithmic Gaps for Non-Commutative Rank, Dimension-Dependent Bounds, and
> Tightness of the Multilinear Partition-Rank Constant 2^d* (2026). Zenodo `10.5281/zenodo.25458155`
> (concept `10.5281/zenodo.25458154`), aiXiv `2612.07834`, Hexagon `2612.04951`.

It is a standalone package (namespace `PaperIII`) that depends only on Mathlib: 28 library modules and one
axiom-check file, 7,378 lines of Lean in total. `AxiomsCheck/PaperIIIAxioms.lean` prints the axioms of 96
theorems. Each depends only on `propext`, `Classical.choice` and `Quot.sound`. The sources contain no `sorry`,
no `axiom` declaration, no `native_decide` and no `set_option`.

## What is new in version 3

Version 1 of this record is Zenodo `10.5281/zenodo.25475920`, and version 2 is Zenodo
`10.5281/zenodo.25481935`. Version 2 proved Proposition 3.3 (`M(5) ≤ 7`) from one named input,
`Alt3Classification K`: the classification of matrix spaces of commutative rank at most 2 that the paper cites,
in the form "every matrix space with `crk = 2` and `ncrk = 3` is, after changes of basis, the full space `Alt₃`
in a `3 × 3` block" (only this "only if" direction is used). Version 3 derives the remaining base cases of
Theorem 1.2 (1) from the same named input:

- **Proposition 3.5, case `r = 12` (`M(12) ≤ 21`):** `ncrkBound_twelve` (module `Prop35.lean`).
- **Lemma 3.4** (no `8 × 6` space with `crk = 4`, `ncrk = 6` and images spanning `K⁸`): `lemma34`,
  `lemma34_lin` (module `Lemma34.lean`). For two of its cases the proof replaces the paper's coordinate and gcd
  argument by a rank count on an auxiliary space; see `FORMALIZATION.md`, note 16.
- **Proposition 3.5, case `r = 8` (`M(8) ≤ 13`):** `ncrkBound_eight` (module `Prop35Eight.lean`).
- **The bound `M(4) ≤ 6`**, which the paper cites from an earlier paper: `ncrkBound_four` (module `MFour.lean`).
- **Theorem 1.2 (1)–(3) for matrix spaces over every infinite field with the classification as the only
  named input:** `ncrk_le_H12_classif`, `ncrk_le_two_mul_sub_three_classif`, `ncrk_log_bound_classif` and
  `ncrk_superlog_classif`. Intermediate forms with some base cases still as premises are also included
  (`_cl`, `_cls`).

All other source files of version 2 are unchanged except `Main.lean` (new entries and docstrings),
`AxiomsCheck/PaperIIIAxioms.lean` and `DEPS.txt` (new entries), and docstrings of `Prop33.lean`.

## What is formalized

The full inventory, with the inputs of every theorem, is **`FORMALIZATION.md`**. In summary:

- **Theorem 1.2, for matrix spaces over every infinite field.** In the `_classif` forms the only input is the
  named classification input `Alt3Classification K`. The forms `ncrk_le_H12_inf`, `ncrk_log_bound_all` and
  `ncrk_superlog` take instead the base cases of Theorem 1.2 (1) at commutative rank `r = 4, 5, 8, 12`, stated
  as explicit premises; all four are now derived from the classification.
  - (1) `ncrk(L) ≤ H₁₂(crk L)`, with the closed form of `H₁₂`.
  - (2) Its first assertion: if `Δ(t) ≥ D` for `t ≥ r₀`, then `Δ(r) ≥ D + 1` for `r ≥ R_next(D, r₀)`. And the
    bound `ncrk(L) ≤ 2r − ⌊(log₂ r)/3⌋ − 1 − 1_{r ≥ 7}` for `r = crk L ≥ 1`.
  - (3) The main display: `2 crk L − ncrk L ≥ c_K ∏_{j=1}^{K} log₂^{(j)}(crk L)` for `crk L ≥ R_K`.
- **Proposition 3.3** (`M(5) ≤ 7`), **Lemma 3.4**, **Proposition 3.5** (`M(8) ≤ 13`, `M(12) ≤ 21`) and the bound
  **`M(4) ≤ 6`**, over infinite fields, from the named classification input (and, for Proposition 3.5, the
  bound `M(4) ≤ 6`).
- **Lemma 4.1 (1)–(3)**, including the uniqueness of the minimal compression of `R(L)`, and **Lemma 4.2** (the
  bootstrap, with the paper's threshold `8 r₀ + 4D + 9η`), for matrix spaces over infinite fields.
- **Lemma 3.1 (1)–(2)** and the normal form (over infinite fields), and **Lemma 3.2** (over every field).
- **The five lower bounds on `δ_M` in Theorem 1.3 (2)**, for an abstract function `M` with the stated
  properties.
- Theorem 1.2 (2)–(3) also for an abstract defect function `Δ`, from the inputs listed in `FORMALIZATION.md`.

Not formalized are, in particular:
- the cited classification of matrix spaces of commutative rank at most 2 (the one named input);
- the passage from infinite to finite fields;
- the identity `PR_F(L) = ncrk_F(L) = ncrk(L)`;
- the parts of Theorem 1.2 (3) beyond its main display;
- Theorem 1.2 (4), Theorem 1.3 (1), and the partition-rank bound of Theorem 1.3 (2);
- Theorems 1.1 and 1.4, and Section 5.

## Relation to the companion record

Theorem 1.1, Lemma 2.1 and further results of the same paper are formalized in the companion Lean record
(version 2: Zenodo `10.5281/zenodo.25475235`, concept `10.5281/zenodo.25468399`). That record also contains:
- Lemmas 3.1–3.2;
- the bound `ncrk(L) ≤ 2r − s₂(r)`.

This record reproves those results independently, as building blocks, and does not depend on the companion
record. Its new coverage relative to the companion record is:
- Theorem 1.2 (1)–(3);
- Proposition 3.3, Lemma 3.4, Proposition 3.5 and `M(4) ≤ 6` from the named classification input;
- Lemmas 4.1 (1)–(3) and 4.2;
- the five lower bounds on `δ_M` of Theorem 1.3 (2).

## Layout

- `paper3_lean.tar.gz` contains:
  - `lean/PaperIII/*.lean`, the 28 library modules;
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
