# Lean 4 formalization of Paper III, Sections 3–4 (part) — version 2

**License:** Apache-2.0 (see `LICENSE`).

This record contains a Lean 4 formalization of results of Sections 3–4 of the paper

> Tejasvi S. Tomar, *Super-Logarithmic Gaps for Non-Commutative Rank, Dimension-Dependent Bounds, and
> Tightness of the Multilinear Partition-Rank Constant 2^d* (2026). Zenodo `10.5281/zenodo.25458155`
> (concept `10.5281/zenodo.25458154`), aiXiv `2612.07834`, Hexagon `2612.04951`.

It is a standalone package (namespace `PaperIII`) that depends only on Mathlib: 24 library modules and one
axiom-check file, 5,696 lines of Lean in total. `AxiomsCheck/PaperIIIAxioms.lean` prints the axioms of 62
theorems. Each depends only on `propext`, `Classical.choice` and `Quot.sound`. The sources contain no `sorry`,
no `axiom` declaration, no `native_decide` and no `set_option`.

## What is new in version 2

Version 1 of this record is Zenodo `10.5281/zenodo.25475920`. Version 2 adds:

- **Proposition 3.3 (`M(5) ≤ 7`)** for matrix spaces over every infinite field: `ncrkBound_five`. The
  classification of matrix spaces of commutative rank at most 2 that the paper cites enters as one named
  input, `Alt3Classification K`: every matrix space with `crk = 2` and `ncrk = 3` is, after changes of basis,
  the full space `Alt₃` in a `3 × 3` block. Only the "only if" direction of that statement is used. The
  theorem `alt3Type_full` checks that the full space `Alt₃` satisfies the encoding.
- **Transposition invariance** of commutative and non-commutative rank (`crk_map_tr`, `ncrk_map_tr`, in the
  new module `Transpose.lean`), used for the third case of Proposition 3.3.
- **Theorem 1.2 (1)–(3) with the base case `r = 5` replaced by the classification**: `ncrk_le_H12_alt3`,
  `ncrk_log_bound_alt3` and `ncrk_superlog_alt3`.

All 21 other source files of version 1 are unchanged; `Main.lean`, `AxiomsCheck/PaperIIIAxioms.lean` and
`DEPS.txt` gained the new entries.

## What is formalized

The full inventory, with the inputs of every theorem, is **`FORMALIZATION.md`**. In summary:

- **Theorem 1.2, for matrix spaces over every infinite field.** The inputs are the base cases of Theorem 1.2 (1)
  at commutative rank `r = 4` (from the earlier paper), `r = 5` (Proposition 3.3) and `r = 8, 12`
  (Proposition 3.5), stated as explicit premises. The `_alt3` forms take the classification above in place of
  the case `r = 5`.
  - (1) `ncrk(L) ≤ H₁₂(crk L)`, with the closed form of `H₁₂`.
  - (2) Its first assertion: if `Δ(t) ≥ D` for `t ≥ r₀`, then `Δ(r) ≥ D + 1` for `r ≥ R_next(D, r₀)`. And the
    bound `ncrk(L) ≤ 2r − ⌊(log₂ r)/3⌋ − 1 − 1_{r ≥ 7}` for `r = crk L ≥ 1`.
  - (3) The main display: `2 crk L − ncrk L ≥ c_K ∏_{j=1}^{K} log₂^{(j)}(crk L)` for `crk L ≥ R_K`.
- **Proposition 3.3** (`M(5) ≤ 7`) over infinite fields, from the named classification input.
- **Lemma 4.1 (1)–(3)**, including the uniqueness of the minimal compression of `R(L)`, and **Lemma 4.2** (the
  bootstrap, with the paper's threshold `8 r₀ + 4D + 9η`), for matrix spaces over infinite fields.
- **Lemma 3.1 (1)–(2)** and the normal form (over infinite fields), and **Lemma 3.2** (over every field).
- **The five lower bounds on `δ_M` in Theorem 1.3 (2)**, for an abstract function `M` with the stated
  properties.
- Theorem 1.2 (2)–(3) also for an abstract defect function `Δ`, from the inputs listed in `FORMALIZATION.md`.

Not formalized are, in particular:
- the cited classification of matrix spaces of commutative rank at most 2 (a named input);
- Lemma 3.4 and Proposition 3.5, and the case `r = 4` from the earlier paper (the remaining base cases);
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
- Proposition 3.3 from the named classification input;
- Lemmas 4.1 (1)–(3) and 4.2;
- the five lower bounds on `δ_M` of Theorem 1.3 (2).

## Layout

- `paper3_lean.tar.gz` contains:
  - `lean/PaperIII/*.lean`, the 24 library modules;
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
