# Lean 4 formalization of Paper III, Sections 3–4 (part) — version 4

**License:** Apache-2.0 (see `LICENSE`).

This record contains a Lean 4 formalization of results of Sections 3–4 of the paper

> Tejasvi S. Tomar, *Super-Logarithmic Gaps for Non-Commutative Rank, Dimension-Dependent Bounds, and
> Tightness of the Multilinear Partition-Rank Constant 2^d* (2026). Zenodo `10.5281/zenodo.25458155`
> (concept `10.5281/zenodo.25458154`), aiXiv `2612.07834`, Hexagon `2612.04951`.

It is a standalone package (namespace `PaperIII`) that depends only on Mathlib: 31 library modules and one
axiom-check file, 8,458 lines of Lean in total. `AxiomsCheck/PaperIIIAxioms.lean` prints the axioms of 125
theorems. Each depends only on `propext`, `Classical.choice` and `Quot.sound`. The sources contain no `sorry`,
no `axiom` declaration, no `native_decide` and no `set_option`.

## What is new in version 4

Version 1 of this record is Zenodo `10.5281/zenodo.25475920`, version 2 is `10.5281/zenodo.25481935`, and
version 3 is `10.5281/zenodo.25487588`. Version 3 derived all base cases of Theorem 1.2 (1) and Lemma 3.4 from
one named input, `Alt3Classification K`. That input is the consequence, which Paper III uses, of the
classification of matrix spaces of rank at most 2: every matrix space with `crk = 2` and `ncrk = 3` is, after
changes of basis, the full space `Alt₃` in a `3 × 3` block. Version 4 adds:

- **The classification input, proved over every infinite field:** `alt3Classification : Alt3Classification K`
  (module `Alt3Class.lean`). The proof follows the self-contained proof in the earlier paper, with the
  compression arguments of this formalization in place of part of its coordinate analysis; see
  `FORMALIZATION.md`, note 20.
- **Sections 3–4 over every infinite field with no named input** (module `FinalForms.lean`):
  - `ncrkBound_four_final`, `ncrkBound_five_final`, `ncrkBound_eight_final`, `ncrkBound_twelve_final`
    (`M(4) ≤ 6`, Proposition 3.3, Proposition 3.5);
  - `lemma34_final` (Lemma 3.4);
  - `ncrk_le_H12_final`, `ncrk_le_two_mul_sub_three_final`, `ncrk_log_bound_final`, `ncrk_superlog_final`,
    `ncrk_superlog_tower_final`, `defectK_div_log_tendsto_final` and `ncrk_logstar_final`
    (Theorem 1.2 (1)–(3)).
- **Theorem 1.2 (3) beyond its main display** (module `TowerBounds.lean`): the form "every `r ≥ T_{K+4}`",
  `Δ(r)/log r → ∞`, and the bound through `log₂*` for `r > T_5`, with every factor `log₂^{(j)}(r)/48 > 1365`.
  Each is given both for an abstract defect function and for matrix spaces.

All other source files of version 3 are unchanged except `Main.lean` (new entries and docstrings),
`AxiomsCheck/PaperIIIAxioms.lean` and `DEPS.txt` (new entries), and one docstring of `Prop33.lean`.

## What is formalized

The full inventory, with the inputs of every theorem, is **`FORMALIZATION.md`**. In summary:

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

Not formalized are, in particular:
- the full classification of matrix spaces of rank at most 2 (only its consequence for `crk = 2`, `ncrk = 3`
  is proved);
- the passage from infinite to finite fields;
- the identity `PR_F(L) = ncrk_F(L) = ncrk(L)`;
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
- the classification input, Proposition 3.3, Lemma 3.4, Proposition 3.5 and `M(4) ≤ 6`, over every infinite
  field;
- Lemmas 4.1 (1)–(3) and 4.2;
- the five lower bounds on `δ_M` of Theorem 1.3 (2).

## Layout

- `paper3_lean.tar.gz` contains:
  - `lean/PaperIII/*.lean`, the 31 library modules;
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
