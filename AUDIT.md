# Independent audits: Lean formalization of Paper III, Sections 3–4 (part)

The record was built in four stages, each audited independently by reading the Lean sources and the
documentation against the paper. The reports are reproduced below, in order:

- **Part 1 (stage 1):** Lemma 3.1 (1), Lemma 3.2, the arithmetic of Theorem 1.2, Lemma 4.1 (1)–(2), and the
  `δ_M` bounds of Theorem 1.3 (2).
- **Part 2 (stage 2):** spaces of linear maps, normal form, Lemma 3.1 (2), Lemma 4.1 (3), and Theorem 1.2 (1)–(2)
  for matrix spaces.
- **Part 3 (stage 3):** Lemma 4.2 and Theorem 1.2 (3) for matrix spaces (version 1 of this record).
- **Part 4 (stage 4, this release):** Proposition 3.3 from the named classification input, transposition
  invariance, and the corresponding forms of Theorem 1.2 (version 2 of this record).

Each stage contains the previous one, and stage 4 is the released package. File and line references in
Parts 1–3 refer to the sources and documentation as they stood at that stage; in particular `FORMALIZATION.md`
and `NOVELTY.md` there mean the versions audited at that stage. "The first", "second" and "final clean build"
refer to the builds of the stage being audited; the logs of the final build of stage 4 are shipped as
`logs/full/`.

# Part 1 (stage 1)

### Independent audit: Lean formalization of Paper III, Sections 3–4 (part)

Scope: the 14 modules (`src/PaperIII/*.lean`, `src/AxiomsCheck/PaperIIIAxioms.lean`), the clean-build logs
the logs of the first clean build (not shipped), and the two docs, checked against `main.tex` of the paper. Method: reading only. No Lean or
lake was run, nothing was compiled, and no file other than this one was written.

Versions audited:
- Sources: identical to the source hashes of the first clean build (all 15 entries checked OK against the current files).
- `the stage-1 version of FORMALIZATION.md`: sha256 `258a21ce…23f4` (mtime 02:41:52 UTC). This file changed while the audit
  was running. The audited version includes the section "Integration with the companion formalization" (lines
  79–86).
- `the stage-1 version of NOVELTY.md`: sha256 `f01242ad…d8cc`.

Line references are `file:line`. Paper references are `main.tex:line`.

### Summary

Every Lean statement checked matches the paper wherever the docs say it is formalized. Some are stronger than
the paper: Lemma 3.1 (1) holds over any infinite field without `b, c > r`, and Lemma 3.2 holds over any field
and any `L`. Each named hypothesis is a result of the paper, or weaker than one, when instantiated at the
intended field. The one exception is `M ≤ H₁₂`, which is disclosed. No hypothesis makes its conclusion
trivial, and the hypothesis sets of the abstract-Δ theorems can all be satisfied together. The build and
axiom record is clean.

The problems are all in the documentation:
- The input of Theorem 1.2 (2) is mislabeled. It is in fact the first assertion of Theorem 1.2 (2) itself.
- The "Not formalized" list leaves out several things the paper states.
- A few inputs and differences are not named.

The Lean sources need no change.

### Must-Fix

**M1. Theorem 1.2 (2): the assumed input is the first half of Theorem 1.2 (2), not "the step of Lemma 4.1 (3)".**
- Evidence: `hstep` (`src/PaperIII/Thm12Two.lean:71`, likewise `:87`, `:107`, and `src/PaperIII/Main.lean:37`)
  says: if `D ≥ 1`, `r₀ ≥ 1` and `Δ(t) ≥ D` for `t ≥ r₀`, then `Δ(r) ≥ D + 1` for `r ≥ R_next(D, r₀)`. This is,
  word for word, the first assertion of Theorem 1.2 (2) (`main.tex:144–146`).
- The paper proves that assertion in the proof of Theorem 1.2 (2) (`main.tex:575`). It applies Lemma 4.1 (1)–(2)
  to `L` and Lemma 4.1 (3) to `Q(L)`. None of this reduction is formalized. `lemma41_dR` and `lemma41_dQ` are not
  linked to `hstep`.
- What is actually formalized is only the second half: the threshold sequence and the logarithmic bound
  (`main.tex:577–585`), for an abstract `Δ`.
- The docs instead say:
  - `the stage-1 version of FORMALIZATION.md:31`: "Theorem 1.2 (2) | … | the step of Lemma 4.1 (3) (`R_next`)";
  - `:77`: "Lemma 4.1 (3) enters only through the step `R_next` of Theorem 1.2 (2)".

  Read together, these suggest that Theorem 1.2 (2) is formalized apart from Lemma 4.1 (3). That overstates the
  coverage.
- Fix:
  - Table row: "Theorem 1.2 (2), second part (threshold sequence `r̃₀`, logarithmic bound for an abstract `Δ`)".
    Inputs: "the first assertion of Theorem 1.2 (2) (`Δ(r) ≥ D + 1` for `r ≥ R_next(D, r₀)`); `Δ(t) ≥ 3` for
    `t ≥ 7`; and, for `defect_ge_log_all`, `Δ(t) ≥ 1`".
  - Differences, item 2, second sentence: "The first assertion of Theorem 1.2 (2) is an input. Its proof from
    Lemma 4.1 (1)–(3) is not formalized."
  - Optional, since it changes source hashes and needs a rebuild: align the docstrings in `Main.lean:22`,
    `Main.lean:35` and `Thm12Two.lean:10`.

**M2. The "Not formalized" list (`the stage-1 version of FORMALIZATION.md:88–99`) is incomplete.** It is missing the following.
- (a) **Lemma 3.1 (2)** (`main.tex:289`: `r_Q + r_R ≤ r` and `ncrk(L) ≤ r + min(ncrk Q, ncrk R)`).
  - It enters as `BlockStep` (`Thm12One.lean:37–41`) and as `hsum`, `hnQ`, `hnR` (`Lemma41.lean:28`, `:63–64`).
  - The new Integration section (`:85–86`) says the link to the companion lemmas "has not been checked in Lean
    here". Within this package, Lemma 3.1 (2) is therefore unformalized. It appears only in the table's input
    column.
- (b) **The proof of the first assertion of Theorem 1.2 (2)** (see M1).
  - Also missing: the matrix-space form of its bound, `PR_F(L) = ncrk_F(L) = ncrk(L) ≤ 2r − ⌊(log₂ r)/3⌋ − 1 −
    1_{r≥7}` (`main.tex:148–151`). Only the abstract `Δ` version is proved.
- (c) **Three assertions of Theorem 1.2 (3)** (`main.tex:152–160`):
  - "in particular every `r ≥ T_{K+4}`";
  - "`Δ(r)/log r → ∞`";
  - the bound for `r > T_5` with `K = log₂* r − 5`, and every factor `log₂^{(j)}(r)/48 > 1365`.

  `defect_superlog` (`Thm12Three.lean:117–120`) proves only the main display. Neither the tower `T_k` nor `log₂*`
  is defined anywhere in `src/PaperIII` (grep finds no match). Yet table row `:32` names "Theorem 1.2 (3)" with no
  qualification.
- (d) **The definitions of `Δ` and `M`.** `Δ(r) = 2r − M(r)`, and `M(r)` is the maximum of `ncrk` over all fields.
  - Theorem 1.2 (2)–(3) and the `δ_M` bounds are proved for any functions `Δ`, `M` with the listed properties.
  - This is said for Theorem 1.2 (2) (`:31`, "on an abstract defect `Δ`"), but not for the Theorem 1.2 (3) row or
    the `δ_M` row.
  - The paper facts used as inputs are not listed either: `M` is strictly increasing (`main.tex:634`) and
    `Δ(t) ≤ t` (`main.tex:513`).
- Fix: add bullets for (a)–(d).

### Should-Fix

**S1. The Differences section does not say that the matrix-space results hold over one fixed field `K`, with
`crk` the largest rank over `K`.**
- `crk` is defined in `Defs.lean:28–29` as the supremum of ranks over `L ⊆ Mat(K)`. The paper's `crk` is taken
  over `F̄` (`main.tex:80`, `:286`).
- Where it matters, the theorems assume `[Infinite K]`, and there the largest rank equals the generic rank:
  `higher_id` (`HigherId.lean:211`), `lemma41_dR` (`Lemma41Two.lean:69`), `lemma41_dQ` (`Lemma41Two.lean:188`).
- `NcrkBound`, `BlockStep` and `ncrk_le_H12_of` (`Thm12One.lean:32–41`, `:63`) are stated for every field `K`.
  - Their inputs are results of the paper only when `K` is algebraically closed, or infinite once Lemma 2.1 is
    applied.
  - Over a finite `K`, with `crk` taken over `K`-points, nothing guarantees the inputs. In that case the theorem
    is consistent but says nothing.
- The paper's `M(r)` ranges over all fields; the Lean statements are per field.
- Fix: add a Differences item. Suggested wording: "Matrix-space statements are over one field `K`, and `crk` is
  the largest rank over `K`. Lemma 3.1 (1) and Lemma 4.1 (2) assume `K` infinite. The inputs of Theorem 1.2 (1)
  for matrix spaces are results of the paper for algebraically closed `K`. Passing to all fields uses Lemma 2.1,
  formalized separately."

**S2. Lemma 4.1 (1) is only an arithmetic core, and the space version adds no matrix content.**
- `lemma41_part1` (`Lemma41.lean:26–43`) takes 12 numeric hypotheses and is closed by `omega`.
- `lemma41_part1_space` (`:61–73`) is the same lemma with the numbers renamed to `crk`/`ncrk` of `L.map blkQ` and
  `L.map blkR`. It has no hypothesis `diag(I_r, 0) ∈ L` and no hypothesis `crk L = r`, so the block structure of
  `L` plays no part.
- Some inputs could be discharged inside the package:
  - `hzeroQ` and `hzeroR` (`:29–30`, `:66`, `:68`) follow from `ncrk_eq_zero_of_crk_eq_zero`
    (`Thm12One.lean:46`). They are also missing from the table's input column (`:33`).
  - `hsum` follows from `higher_id` at `k = 0` together with `exists_common`, exactly as in
    `Lemma41Two.lean:108–143`.
- Fix, either of:
  - (preferred) add a variant with `hA`, `hcrk` and `[Infinite K]` that discharges `hsum` and `hzeroQ`/`hzeroR`;
  - or label the row "Lemma 4.1 (1), arithmetic core" and list "`ncrk X = 0` when `crk X = 0`" among its inputs.

**S3. The input column misses some arguments, contrary to the docs' own rule** (`:23`, "the input is named").
- `defect_ge_of_threshold` and `defect_ge_log` take `hbase`, i.e. `Δ(t) ≥ 3` for `t ≥ 7`
  (`Thm12Two.lean:70`, `:86`).
- `defect_ge_log_all` also takes `hone`, i.e. `Δ(t) ≥ 1`, from Derksen and Makam (`:106`).
- `defect_superlog_of` takes `hbase` and `hstep` (`Main.lean:36–37`).
- Rows `:31` and `:32` do not list them.

**S4. Two inaccuracies in the Integration section** (`:83–86`).
- "The normal form is reached by transport along reindexing." The companion's normal form (`exists_normal_form`,
  `crk_transport`, `ncrk_transport` in its `NcrkTransport.lean`) uses `L ↦ P L Q` with invertible `P` and `Q`,
  re-indexing included. Re-indexing alone cannot bring a rank-`r` matrix to `diag(I_r, 0)`.
- "the arguments of `lemma41_part1_space` are meant to be supplied by these lemmas". Only `hsum`, `hnQ` and `hnR`
  come from the block lemmas. `honeQ`/`honeR` and `hDQ`/`hDR` are defect hypotheses, and `hzeroQ`/`hzeroR` are
  trivial.
- Fix: "transport along invertible row and column changes `L ↦ P L Q` (with re-indexing)", and "`hsum`, `hnQ`,
  `hnR` of `lemma41_part1_space`".

**S5. `the stage-1 version of NOVELTY.md:12–13` overstates.**
- "Lemma 4.1 (1)–(2)": part (1) is only its arithmetic core (S2).
- "the `δ_M` bounds": three of the five lower bounds in Theorem 1.3 (2) are formalized.
- Fix: "Lemma 4.1 (1) (arithmetic core) and (2)"; "three of the `δ_M` lower bounds of Theorem 1.3 (2)".

### Nits

- **N1.** "The coefficients are read off at six points" (`the stage-1 version of FORMALIZATION.md:58`, also `Alt3.lean:18`).
  The coefficients come from five points: `B₁, B₂, B₃, B₁+B₂, B₂+B₃` (`Alt3.lean:133–153`). `B₁+C` and `B₃+C` are
  used for the vanishing on the kernel.
- **N2.** `hM0` in `deltaM_ge_s2` (`DeltaM.lean:110`) is redundant: it follows from `hH 0` and `H12 0 = 0`
  (`H12.lean:64`). The table (`:35`) nonetheless lists "`M(0) = 0`" as an input.
- **N3.** In the `δ_M` row (`:35`), the labels (a), (b), (d) are not the paper's. The ranges "`r ≥ 2`" for (a) and
  "`r ≥ 4`" for (d) are missing.
- **N4.** Differences item 2 (`:76`): `Bootstrap` (`Thm12Three.lean:30–32`) is the "in particular `r ≥ 16 r₀`" form
  of Lemma 4.2. It follows from Lemma 4.2 only together with `Δ(t) ≤ t`, through `D ≤ Δ(r₀) ≤ r₀`
  (`main.tex:513`). It is weaker than Lemma 4.2's threshold `8r₀ + 4D + 9η`, which is acceptable for a
  hypothesis. Worth one sentence.
- **N5.** "All theorems below use only the standard axioms" (`:7`). `#print axioms` covers the 24 theorems of
  `Main.lean`; supporting results are covered only through them. This is harmless, since there are no `axiom`
  declarations. Suggested wording: "the 24 theorems listed in `PaperIII/Main.lean`".
- **N6.** `lemma41_part1`, `lemma41_dR` and `lemma41_dQ` do not assume `1 ≤ r₀`. For `r₀ = 0`, `hgen` applied to
  the zero space forces `D = 0`. This is a harmless degenerate generalization.
- **N7.** "The lower-bound witnesses of the exact values" (`:93`). Say explicitly that two things are not
  formalized:
  - the exact table `M(0..8)` (lower bounds);
  - the exactness of the threshold `r = 7` (`Δ(6) = 2` via `X(2, 5)`).
- **N8.** Both doc file names carry the internal tag `stage 1`, and the packaging step ships them under those
  names. The contents are clean. Follow the project's convention.
- **N9.** `Thm12One.lean:15–16` says that the inputs of `BlockStep` "are theorems of the companion
  formalization". This is not checked here, which is consistent with the disclaimer at `:85–86`. Changing it
  would require a rebuild; optional.

### Checks performed

#### 1. Faithfulness

**Lemma 3.1 (1): `block_S_RPkQ`, `higher_id`** (`HigherId.lean:160–217`; `main.tex:285–288`)
- Blocks: `P = toBlocks₁₁`, `Q = toBlocks₁₂`, `R = toBlocks₂₁`, `S = toBlocks₂₂`. This matches `(P Q; R S)`.
- Conclusion: `S = 0` and `R Pᵏ Q = 0` for all `k`, for every `B ∈ L`.
- Hypotheses: `K` infinite, `diag(I_r, 0) ∈ L`, `crk L = r` (only `≤` is used). `b, c > r` is not needed.
- At least as strong as the paper. "Inputs: none" is correct.

**Lemma 3.2: `alt3_*_syzygy`** (`Alt3.lean:32`, `:90–176`)
- `alt3 = !![0, u, t; −u, 0, −s; −t, s, 0]` is `main.tex:312`.
- Rows: `r(B) A(B) = 0` for all `B` implies `r = γ(s, t, −u)`. Columns: by antisymmetry.
- Holds over any field and any module `L`, with `u, s, t` linearly independent. This generalizes the paper.

**Theorem 1.2 (1): `H12`, `Ind`, `H12_closed`**
- `H12` (`H12.lean:28–35`) is the recursion at `main.tex:139`: base values 0, 6, 7, 13, 21 at 0, 4, 5, 8, 12.
  The fuel is adequate (see `H12_rec`, `:57`).
- `Ind` (`:152–154`) is exactly `I(r; a, b) = 1{∃ t ≥ 0 : a·2ᵗ ≤ r < b·2ᵗ}` (`main.tex:143`), with `t` unbounded.
- `H12_closed` (`:208–209`) states `H₁₂ + s₂ + I + I + I = 2r` for `r ≥ 1`. This is the closed form, written
  without truncated subtraction.
- `H12_strictMono` and `H12_add_three_le` (`r ≥ 7`) are correct.

**Theorem 1.2 (1) for matrix spaces: `le_H12`, `ncrk_le_H12_of`, `BlockStep`, `NcrkBound`**
- `le_H12` takes `M(0) = 0`, the four base cases, and `M(r) ≤ r + M(⌊r/2⌋)` for `r ≥ 1`. That is exactly what
  Lemma 3.1 (2) and monotonicity give in the paper's induction (`main.tex:411`).
- `ncrk_le_H12_of` follows the paper's induction.
- `BlockStep` is the existential form of "`ncrk L ≤ r + ncrk L'` with `crk L' ≤ ⌊r/2⌋`". Over an infinite field,
  Lemma 3.1 (2) provides it: take the block with the smaller `crk`, or `L' = 0` when `b = r` or `c = r`. The field
  caveat is S1.

**Theorem 1.2 (2): `rnext`, `r0seq`, `defect_ge_log*`**
- `rnext` (`Thm12Two.lean:25`) is `R_next` (`main.tex:146`). The ℕ subtraction in `4r₀ + D − 2` is exact, since
  `r₀, D ≥ 1`.
- `r0seq` (`:29–34`) is `r̃₀` (`main.tex:577`).
- `r0seq_le` is `D < r̃₀(D) ≤ 8^{D−2} − D` for `D ≥ 4`.
- `defect_ge_log`: `Nat.log 2 r / 3 = ⌊(log₂ r)/3⌋`.
- `defect_ge_log_all` is the displayed bound with `1_{r≥7}`, for every `r ≥ 1` (`main.tex:150`).

**Theorem 1.2 (3): `Bootstrap`, `defect_superlog`, `Rseq`, `cK`, `ilog`**
- `Bootstrap` against Lemma 4.2 (`main.tex:505–509`):
  - Hypotheses: `D ≥ 1`, `r₀ ≥ 1`, `Δ ≥ D` on `[r₀, ∞)`, `3η < D`, and `Δ ≥ 4η + 1` on `[⌈(D − 3η + 1)/2⌉, ∞)`.
  - Conclusion: `Δ(r) ≥ D + η + 1` for `r ≥ 16 r₀`.
- The ceiling is encoded correctly. Since `3η < D`, the ℕ subtraction `D − 3η ≥ 1` is exact, and
  `(D − 3η + 2)/2 = ⌈(D − 3η + 1)/2⌉`. Lean parses it as `((D − 3η) + 2)/2`.
- For the true `Δ`, Lemma 4.2 implies `Bootstrap` (see N4).
- No hypothesis evaluates `Δ(0)`: every threshold is `≥ 1`.
- Not vacuous and not self-defeating:
  - `Δ = id` satisfies `hle`, `hbase`, `hstep` and `Bootstrap` together. For `Bootstrap`,
    `D + η + 1 ≤ 2r₀ + 1 ≤ 16 r₀`.
  - The true `Δ` satisfies them by the paper.
- `Rseq`, `cK` and `ilog` (`ILog.lean:25–60`) are `R_K`, `c_K` and `log₂^{(j)}` (`main.tex:128`, `:152`).
- `∏_{j ∈ range K} ilog (j+1) r` is `∏_{j=1}^{K} log₂^{(j)} r`.
- The real logarithms are evaluated only at arguments `≥ 1` (`ilog_Rseq`, `ilog_Rseq_ge_one`).
- The coarser constants are as stated: `62/69`, and `0.99 · (62/69)/40 ≈ 0.0222 > 1/48`.

**Lemma 4.1 (1): `lemma41_part1*`** (`main.tex:449`)
- `r ≥ max(D + 1, 2r₀ + D − 1)` is encoded as `hr1` and `hr2`.
- The conclusions match: `r` even, `r_Q = r_R = r/2`, `ncrk = r − D`.
- `hDQ` and `hDR` are instances of the paper's hypothesis on `Q` and `R`, so they are weaker than it. See S2.

**Lemma 4.1 (2): `kerR`, `colSpanQ`, `lemma41_dR`, `lemma41_dQ`**
- `kerR` (`Lemma41Two.lean:44–45`) is `⋂_B ker R(B) = W_R^⊥`. So `kerR = ⊥` exactly when `d_R = r`.
- `colSpanQ` (`:184–185`) is `⋁_B im Q(B) = V_Q`. So `colSpanQ = ⊤` exactly when `d_Q = r`.
- The hypotheses are part (1)'s conclusion, `hgen`, and `r ≥ 2r₀ + 2D` (`main.tex:450`).
- `hgen` is the paper's hypothesis `Δ(t) ≥ D` for `t ≥ r₀`, restricted to spaces over `K`:
  - the paper implies it for `K = F̄`, and for any infinite `K` via Lemma 2.1;
  - it is not stronger than the paper's hypothesis;
  - it is used only on the projected block (`:178`, `:303`) and makes nothing trivial.
- `dR` follows `main.tex:465–469`. `dQ` is a direct dual argument (projection onto `V_Q`) rather than a
  transpose.

**Theorem 1.3 (2): `deltaM` and its bounds**
- `deltaM` (`DeltaM.lean:25–27`) is `δ_M` (`main.tex:179`), with `x ≤ r` and `y ≤ r − x`. `le_deltaM_iff` is
  correct.
- `deltaM_ge_s2` (`r ≥ 2`), `deltaM_eight` and `deltaM_ge_log` (`r ≥ 4`) match `main.tex:185`.
- The inputs can be satisfied together (for example `M = id`), and the true `M` satisfies them by the paper.

#### 2. Named hypotheses

None is false for the intended field. None is stronger than the paper, except `M ≤ H₁₂` in the `δ_M` bounds.
That one is disclosed (Differences 1), and its stated reason is correct: `H₁₂ ≤ H`, and `H₁₂(12) = 21` is
Proposition 3.5. None makes its conclusion trivial or circular.

`Bootstrap`, `hstep`, `BlockStep`, `NcrkBound` and `hgen` are each what the paper proves, or weaker. The one
exception is the field caveat in S1.

#### 3. Docs

The "Not formalized" list and the Differences section are incomplete; see M1, M2, S1, S3 and S4. All other
claims checked are accurate:
- the verbatim definitions: `Defs.lean:28–38` is the same text as the companion's `NcrkDefs.lean:35–49`;
- the proof notes 1, 3, 4 and 5;
- Differences item 1;
- the Mathlib claim in `the stage-1 version of NOVELTY.md`: a local Mathlib checkout at commit `56a00585` has no match for
  "commutative rank", "Fortin", "Reutenauer" or "compression space".

#### 4. Build and axioms
- `RESULTS.txt`: all 14 modules `rc=0`.
- The 13 `PaperIII_*.out` files are 0 bytes.
- `AxiomsCheck_PaperIIIAxioms.out` lists the 24 theorems of `Main.lean`. Each depends on
  `[propext, Classical.choice, Quot.sound]` or `[propext, Quot.sound]`.
- The `.time` files show `Exit status: 0` and contain only `/usr/bin/time` output. The runner sends stderr there,
  so no compiler stderr is hidden.
- The build flags (`-DautoImplicit=false` and others) are command-line options, not `set_option`.
- A grep for `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `implemented_by`, `extern`, `unsafe`,
  `opaque`, `run_cmd`, `#eval` and `ofReduceBool` finds nothing in the sources. The only hits are `#print axioms`
  and `attribute [instance]` on the fields of `RankCond` (`Generic.lean:147`, harmless).
- Imports are Mathlib and `PaperIII` only. `decide` is checked by the kernel.

#### 5. Public-record wording

Neither doc contains absolute paths, lane, session, agent or build-round names, or infrastructure jargon
(checked by grep). The file names are N8.

### Verdict

PASS after fixes: M1 and M2 are documentation fixes; the Lean sources need no change.

### Re-verification

Scope: the revised docs, `the stage-1 resolution`, the 15-module sources, and the logs of the second clean build (not shipped). The method is
the same as before: reading only, nothing compiled or run, and no file written other than this section.

Versions checked:

| File | sha256 |
|---|---|
| `the stage-1 version of FORMALIZATION.md` | `113d24cb…80c9` |
| `the stage-1 version of NOVELTY.md` | `a2df6620…bf6f` |
| `the stage-1 resolution` | `b9029c7e…6464` |
| Sources | as in the source hashes of the second clean build |

#### R1. Resolution of the earlier findings

| Finding | Status | Evidence |
|---|---|---|
| M1 | Resolved | Table row `the stage-1 version of FORMALIZATION.md:33` now reads "second part". It lists the first assertion of Theorem 1.2 (2), `Δ(t) ≥ 3` and `Δ(t) ≥ 1` as inputs. Differences 2 (`:106–107`). `Main.lean:21–23` and `Thm12Two.lean:9–13` are aligned. One docstring was missed: see R5 (n1). |
| M2 | Resolved | (a) Lemma 3.1 (2): `:136–139`. (b) Theorem 1.2 (2): first assertion, Lemma 4.1 (3), matrix-space form (`:145–147`). (c) Theorem 1.2 (3) beyond the main display: `T_{K+4}`, the limit, `log₂*` (`:149–154`), and the row now says "main display" (`:34`). (d) Abstract `Δ`, `M`, with the true-`M` facts used as inputs: Differences 4 (`:114–121`). |
| S1 | Resolved | Differences 3 (`:108–113`). |
| S2 | Resolved | Row "numerical core" (`:35`) now lists `ncrk X = 0` when `crk X = 0`. The new normal-form variant is audited in R2. |
| S3 | Resolved | `:33`, `:34`. |
| S4 | Resolved | `:128–132`: "`L ↦ P L Q` (with re-indexing)"; only `hsum`, `hnQ`, `hnR`. |
| S5 | Resolved | `the stage-1 version of NOVELTY.md:12–14`. |
| N1 | Resolved | "five points": `:65` and `Alt3.lean:18`. |
| N2 | Resolved | `hM0` removed from the signature. It is now derived from `hH 0` (`DeltaM.lean:110–112`). |
| N3 | Resolved | Ranges stated, labels (a)–(e) dropped (`:38`). |
| N4 | Resolved | Differences 2 (`:103–105`). |
| N5 | Resolved | `:7`. |
| N7 | Resolved | `:143–144`. |
| N9 | Resolved | `Thm12One.lean:15–16`. |
| N6, N8 | Unchanged, accepted | Harmless degenerate case; file-name convention. |

#### R2. Additions: faithfulness

**`deltaM_pow`** (`DeltaMTwo.lean:99–129`) against `main.tex:185`: `δ_M(2^k) ≥ 6` for `k ≥ 4`.
- Hypotheses: `M` monotone and `M ≤ H₁₂`. The paper's proof uses the weaker bound `M ≤ H` (`main.tex:640–649`).
  The stronger hypothesis is disclosed in Differences 1.
- Proof structure:
  - for `k ≥ 6`, an induction on `k` (`H12_pow_pair`, `:57–88`) from `F(2z) ≥ F(z)` and `s₂(2^k − 1) = k`;
  - the base `k = 6` and the cases `k = 4, 5` (with `min(r, ·)`) are checked by `decide +kernel`
    (`:53–54`, `:90–94`). This is kernel evaluation, not `native_decide`. The printed axioms of `deltaM_pow` are
    standard, with no `Lean.ofReduceBool`.
- The claim in note 6 (`:88–89`) is correct: without truncation the least value of `F(x) + F(2^k − x)` over
  `0 < x < 2^k` is 4 at `k = 4` and 5 at `k = 5`. I recomputed it from the `H₁₂` values: the minimum is at
  `x = 2` for `k = 4`, and at `x = 2, 4, 6` for `k = 5`.
- Non-vacuous: `M = id` satisfies both hypotheses.

**`deltaM_superlog`** (`DeltaMTwo.lean:318–413`) against `main.tex:185–188` and `:663–671`.
- Hypotheses: `M` monotone, `hM2 : M t ≤ 2t`, and `hsl`.
- `hsl` reads: for all `t ≥ R_K`, `c_K ∏_{j<K} ilog (j+1) t ≤ ((2t − M t : ℕ) : ℝ)`. This is exactly the main
  display of Theorem 1.2 (3) (`main.tex:153–154`) for `Δ_M(t) = 2t − M(t)` at the fixed `K`. Given `hM2`, the
  ℕ-subtraction is exact.
- Conclusion: `c_K ∏_{j=1}^{K} log₂^{(j)} r ≤ δ_M(r)` for `r ≥ 4 R_K`. This is the paper's claim.
- The proof follows the paper's case split.
  - `x ≤ r/4`: the sum is at most `2x + r` (this uses `hM2`), and `∏ ≤ r/2` (`prod_ilog_le`).
  - `x > r/4`: `x, r − x ≥ R_K`, and `M y` is replaced by `M(r − x)` by monotonicity. It uses
    `log₂^{(j)}(r/4) ≥ log₂^{(j)} r − 2` and `∏(1 − 2/u_j) ≥ 15/16 ≥ 1/2`.
  - This is sound. It is coarser per factor than the paper's `v_j ≥ u_j − 1`, but sufficient.

**`deltaM_superlog_of`** (`Main.lean:51–62`).
- Inputs: `M` monotone, `M ≤ H₁₂`, `hge : t ≤ M t`, and `hstep` and `Bootstrap` for `Δ_M(t) = 2t − M(t)`.
- It derives the remaining hypotheses rather than assuming them:
  - `hM2`, from `M ≤ H₁₂` and `H₁₂(t) + s₂(t) ≤ 2t`;
  - `Δ_M(t) ≥ 3` for `t ≥ 7`, from `H12_add_three_le`;
  - `Δ_M(t) ≤ t`, from `hge`.
- `hM2` and `hge` both hold for the real `M`:
  - `hM2`: `M(0) = 0`, and `M(t) ≤ 2t − 1` for `t ≥ 1` (Derksen–Makam; also `M ≤ H₁₂ ≤ 2t − s₂(t)`).
  - `hge`: the scalar space `{u I_t}` has `crk = ncrk = t` (`main.tex:513`). For `t = 0` it is trivial.
- `hstep` and `Bootstrap` for `Δ_M` are the first assertion of Theorem 1.2 (2) and the "`r ≥ 16 r₀`" form of
  Lemma 4.2, both for the true `Δ`.
- The hypothesis set is consistent: `M = id` satisfies all of it.

**`crk_blkQ_add_crk_blkR_le`** (`Lemma41Two.lean:72–104`).
- Hypotheses: `K` infinite, `diag(I_r, 0) ∈ L`, `crk L = r`. Conclusion: `crk Q(L) + crk R(L) ≤ r`.
- This is the first half of Lemma 3.1 (2) (`main.tex:289`, `:304`), in normal form.
- Proof: a common generic `B` from `exists_common`; `R(B) Q(B) = 0` from `higher_id` at `k = 0`; then
  `rank Q(B) ≤ dim ker R(B)`. This is the paper's argument.

**`lemma41_part1_normal`** (`Lemma41Two.lean:105–121`).
- It is `lemma41_part1_space` with two inputs discharged:
  - `hsum`, by `crk_blkQ_add_crk_blkR_le`;
  - `hzeroQ` and `hzeroR`, by `ncrk_eq_zero_of_crk_eq_zero`.
- Remaining inputs: `hnQ`, `hnR` (the second half of Lemma 3.1 (2)), `honeQ`/`honeR` (`Δ ≥ 1`) and `hDQ`/`hDR`.
  The docs list exactly these (`:36`).
- The statements of `lemma41_dR` and `lemma41_dQ` are unchanged.

#### R3. Build evidence (second clean build)

- `SOURCES.sha256` matches the current `src`: 17 entries (14 `PaperIII/*.lean`, `AxiomsCheck/PaperIIIAxioms.lean`,
  `DEPS.txt`), all OK.
- Compared with the first clean build, the changed files are:
  - `Alt3`, `Thm12One`, `Thm12Two`: docstrings only; the declarations are unchanged;
  - `DeltaM`: `hM0` removed;
  - `Lemma41Two`, `Main`: additions;
  - `DeltaMTwo`: new;
  - `AxiomsCheck` and `DEPS.txt`: updated.
- `RESULTS.txt`: 15 modules, all `rc=0`. The build (03:00:24–03:01:02) postdates the last source edit (02:56:39).
- All 14 `PaperIII_*.out` files are 0 bytes.
- The `.time` files contain only `/usr/bin/time` output, with `Exit status: 0`.
- `AxiomsCheck_PaperIIIAxioms.out` has 29 lines, one per theorem in the `Main.lean` list. Each shows
  `[propext, Classical.choice, Quot.sound]` or `[propext, Quot.sound]`.
- A grep of the sources for `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `implemented_by`, `extern`,
  `unsafe`, `opaque`, `run_cmd`, `#eval` and `ofReduceBool` finds nothing. Imports are Mathlib and `PaperIII`
  only.

#### R4. Public wording

There are no absolute paths, internal lane, session, agent or build names, or infrastructure jargon in:
- `the stage-1 version of FORMALIZATION.md`;
- `the stage-1 version of NOVELTY.md`;
- `the stage-1 resolution`.

#### R5. Remaining nits (optional; none blocks)

- **n1.** `Thm12Two.lean:69–70`: the docstring of `defect_ge_of_threshold` still says "the step of Lemma 4.1 (3)"
  (M1 wording). It should say "the first assertion of Theorem 1.2 (2)". Changing it means a rebuild.
- **n2.** `the stage-1 version of FORMALIZATION.md:48–49`: "Its inputs are the block step and the base cases, not the
  `crk ≤ 2` classification or Propositions 3.3–3.5" reads as a contradiction, since the base cases are the
  conclusions of Propositions 3.3–3.5. Suggested wording: "Its base cases are the conclusions of
  Propositions 3.3–3.5, taken as inputs; their proofs and the `crk ≤ 2` classification are not formalized."
- **n3.** Two input lists name more than the theorem actually takes. The error is in the safe direction.
  - `:34` (`defect_superlog_of`, "the inputs of the row above") includes `Δ(t) ≥ 1`, which
    `defect_superlog_of` does not take.
  - `:38` (`deltaM_superlog_of`, "the inputs of `defect_superlog_of`") includes `Δ ≤ t` and `Δ ≥ 3`, which it
    derives from `hge` and `M ≤ H₁₂`. Its actual extra inputs are `t ≤ M(t)`, the first assertion of
    Theorem 1.2 (2), and `Bootstrap`, all for `2t − M(t)`.
- **n4.** Differences 1 (`:99`) says the `δ_M` bounds assume `M ≤ H₁₂`. `deltaM_superlog` assumes `M(t) ≤ 2t`
  instead (the table says so). `DeltaMTwo.lean:9` has the same imprecision.

#### Re-verification verdict

**PASS.** Every earlier finding is resolved as `the stage-1 resolution` claims; N6 and N8 were left unchanged,
and I accept both. The additions `deltaM_pow`, `deltaM_superlog`, `deltaM_superlog_of`,
`crk_blkQ_add_crk_blkR_le` and `lemma41_part1_normal` match the paper. Their hypotheses are true for the real
`M` or are named results of the paper; the one stronger hypothesis, `M ≤ H₁₂`, is disclosed. None of them
trivializes its conclusion. The build evidence is clean. The four nits in R5 are optional.

### Final confirmation

Scope: nits n1–n4 from R5, and the final clean build of that stage. Reading only; this section is the only change.

Versions checked:

| File | sha256 |
|---|---|
| `the stage-1 version of FORMALIZATION.md` | `41c087cb…0547` |
| `the stage-1 resolution` | `2a2f160a…47b8` |
| `the stage-1 version of NOVELTY.md` | `a2df6620…bf6f` (unchanged) |

**(a) The four nits are fixed as claimed.**

I diffed the current `Thm12Two.lean` and `DeltaMTwo.lean` against the copies built in the second clean build. Their hashes match
the source hashes of the second clean build.
- **n1.** `Thm12Two.lean:69–70`: the docstring of `defect_ge_of_threshold` now reads "the first assertion of
  Theorem 1.2 (2) (`hstep`)".
- **n2.** `the stage-1 version of FORMALIZATION.md:48–50` now says that `ncrk_le_H12_of` takes the block step and the
  conclusions of the base cases as inputs. It also says that the proofs of the base cases (the `crk ≤ 2`
  classification and Propositions 3.3–3.5) are not formalized.
- **n3.** Both input lists now match the actual arguments.
  - `:34`, `defect_superlog_of`: `Bootstrap`, `Δ(t) ≤ t`, the first assertion of Theorem 1.2 (2), and
    `Δ(t) ≥ 3` for `t ≥ 7`.
  - `:38`, `deltaM_superlog_of`: `M` monotone, `M ≤ H₁₂`, `t ≤ M(t)`, the first assertion of Theorem 1.2 (2) and
    `Bootstrap` for `2t − M(t)`. It now also names what it derives: `M(t) ≤ 2t`, `Δ ≤ t` and `Δ ≥ 3`.
- **n4.** Differences 1 now reads "All except `deltaM_superlog` assume `M ≤ H₁₂` … `deltaM_superlog` assumes only
  `M(t) ≤ 2t`". The header of `DeltaMTwo.lean` (`:9–10`) says the same.
  - Cosmetic only: in Differences 1 the next sentence ("so the hypothesis is stronger") now follows the
    `M(t) ≤ 2t` sentence. It still means `M ≤ H₁₂`, as the context makes clear. Not a finding.

**(b) The only source changes since the second clean build are those two docstrings.**
- `diff` of the two `SOURCES.sha256` files: only `PaperIII/Thm12Two.lean` and `PaperIII/DeltaMTwo.lean` differ.
- Line diffs of those two files: `Thm12Two.lean` 69–70 (docstring) and `DeltaMTwo.lean` 9–10 (module header).
  No code changed.
- The source hashes of the final clean build match the current `src`: 17 entries, all OK.

**(c) The final clean build.**
- `RESULTS.txt`: 15 modules, all `rc=0`.
- All 14 `PaperIII_*.out` files are 0 bytes.
- All 15 `.time` files contain only timing output, with `Exit status: 0`.
- `AxiomsCheck_PaperIIIAxioms.out` has 29 lines, all `[propext, Classical.choice, Quot.sound]` or
  `[propext, Quot.sound]`. They name the same 29 theorems as in the second clean build.
- The two docs and `the stage-1 resolution` contain no jargon, paths or internal names (grep).

**Verdict: PASS. n1–n4 are fixed, the only source changes are docstrings, and the final clean build is clean with 29 theorems on standard axioms.**

# Part 2 (stage 2)

### Independent audit: Lean formalization of Paper III, Sections 3–4 (stage 2 additions)

Scope: the stage 2 package (`src/`, 19 modules under `PaperIII/`, `AxiomsCheck/PaperIIIAxioms.lean`, `DEPS.txt`),
the logs of the first clean build (not shipped), and the two docs, checked against `main.tex` of the paper. Method: reading
only. No Lean, lake or build was run, and no file other than this one was written.

Versions audited:
- Sources: all 21 files of `src/` match the source hashes of the first clean build, and they also match the build record
  stored in the same directory.
- `diff -rq` of the stage 1 and stage 2 source trees: the only new files are `LinSpace.lean`, `Blocks.lean`,
  `Lemma41Three.lean`, `NormalForm.lean` and `LogGap.lean`, and the only edited files are `Main.lean`,
  `AxiomsCheck/PaperIIIAxioms.lean` and `DEPS.txt`. The other 14 files are byte-identical to the stage 1 versions,
  which were already audited. `Main.lean` changed only by one import, the docstring lines 34–43 and the theorem
  `ncrk_le_H12_inf` (`:75–80`).
- `the stage-2 version of FORMALIZATION.md`: sha256 `ee8e0eb1…a922`. `the stage-2 version of NOVELTY.md`: sha256 `20b1fa99…2d57`.

References are `file:line` (Lean files under `src/PaperIII/`) and `main.tex:line`.

### Summary

The new statements match the paper wherever the docs say they are formalized. Their hypotheses are honest:
none is vacuous, stronger than the paper, or circular. Over an infinite field `K`, with `crk` the largest rank
over `K` and `ncrk` the minimal compression size over `K`, the package proves the following:
- Lemma 3.1 (2) (the `ncrk` half) in normal form, and the normal form itself;
- the block step, and from it `ncrk ≤ 2r − s₂(r)` and `Δ ≥ 1`, with no inputs;
- the consequences of Lemma 4.1 (3);
- the first assertion of Theorem 1.2 (2), with no input besides its own hypothesis;
- the displayed bound of Theorem 1.2 (2), from the four base cases of Theorem 1.2 (1) only.

As a check that the hypotheses are not vacuous: `spaceBound_one` proves `SpaceBound K 1 1`, so
`spaceBound_step` at `(D, r₀) = (1, 1)` already gives `SpaceBound K 2 8` with no further input.

Problems found:
- one overstatement in the docs: the Lemma 4.1 (3) row claims uniqueness of the minimal compression, which is
  not a Lean statement;
- stale docstrings left over from stage 1;
- one field caveat that is imprecise.

The build and axiom record is clean.

### Must-Fix

**M1. Lemma 4.1 (3): the docs claim "every minimal compression of `R(L)` is `(r − D, 0)`", but the Lean theorem
does not say this.**
- Paper (`main.tex:451–455`): every minimal `(p, q)`-compression of `R(L)` equals `(r − D, 0)`. "Consequently",
  `dim span{im R(B)} ≤ r − D`, and hence `dim span{im B} ≤ 2r − D`.
- `lemma41_part3` (`Lemma41Three.lean:342–345`) concludes only
  `∃ Y, finrank Y + D = r ∧ ∀ B ∈ L, ∀ v, R(B) v ∈ Y`. In words: `R(L)` has an `(r − D, 0)`-compression, which is
  the first "consequently" clause. `finrank_lcol_add_le` (`:378–382`) is the final display. Both are correct.
- The uniqueness assertion is not exported:
  - the proof shows `U = ⊤` only for the single minimal compression returned by `exists_min_comp` (`:352`);
  - `lemma41_part3_core` (`:161–169`) excludes `p ≥ 1, q ≥ 1` for an arbitrary minimal compression;
  - the case `p = 0` is argued inline (`:357–368`);
  - no theorem combines the two.
- Where the overstatement appears:
  - `the stage-2 version of FORMALIZATION.md:44`: "Lemma 4.1 (3): every minimal compression of `R(L)` is `(r − D, 0)`, so …";
  - `Lemma41Three.lean:12–13` (module doc): "every minimal compression `(U, Y)` of `R(L)` has `U` everything
    (`lemma41_part3`)".

  `Main.lean:34` and the docstring at `Lemma41Three.lean:340–341` use the accurate wording ("`R(L)` maps into a
  subspace of dimension `r − D`").
- Fix, either of:
  - (a) Doc only. Reword row 44 to "Lemma 4.1 (3), consequences: `R(L)` maps into a subspace of dimension
    `r − D`, so the images of `L` span at most `2r − D` dimensions". Add to "Not formalized": "Lemma 4.1 (3):
    that `(r − D, 0)` is the unique minimal compression of `R(L)`; only its consequences are stated."
    Optionally align `Lemma41Three.lean:12–13`.
  - (b) Lean. Add a theorem: every `(U, Y)` with `LIsComp (L.map Rlin) U Y` and size `lncrk (L.map Rlin)` has
    `U = ⊤`. It follows from `lemma41_part3_core` together with the `Y = 0` argument: there `U ≤ kerR L = ⊥`, so
    the size is `r`, which is more than `r − D`.

### Should-Fix

**S1. Stale docstrings that now contradict stage 2.** These are underclaims, so they do not affect correctness.
They are public text, however, and they disagree with the delta doc.
- `Main.lean:22–24` (a file edited in stage 2) says: "from the first assertion of Theorem 1.2 (2) (`R_next`, whose
  proof via Lemma 4.1 (3) is not formalized)".
  - The same docstring (`:41–43`) and `spaceBound_step` (`LogGap.lean:34`) now prove that assertion, for matrix
    spaces over an infinite field.
  - Suggested wording: "(an input of these abstract-`Δ` results; for matrix spaces over an infinite field it is
    proved by `spaceBound_step`)".
- In files that did not change (optional, since editing them changes their hashes and needs a rebuild):
  - `Thm12Two.lean:11–12`: "Its proof in the paper (from Lemma 4.1 (1)–(3)) is not formalized";
  - `Thm12One.lean:14–16`: "which the companion formalization … is meant to supply; that link is not checked
    here". `blockStep` (`NormalForm.lean:116`) now proves `BlockStep K` for infinite `K`.

**S2. Field caveat: the base cases for an infinite field that is not algebraically closed.**
- `the stage-2 version of FORMALIZATION.md:155` says "The base cases of Theorem 1.2 (1) are results of the paper for
  algebraically closed `K`."
- `ncrk_le_H12_inf`, `spaceBound_three`, `ncrk_log_bound` and `ncrk_log_bound_all` are stated for every infinite
  `K`. If `K` is not algebraically closed, `NcrkBound K r b` is about compressions over `K` (`crk` over `K` is the
  generic rank, because `K` is infinite). It follows from the paper only through Lemma 2.1
  (`ncrk_K = ncrk_{K̄}`, `main.tex:224–227`).
- stage 1 attached "Passing to all fields uses Lemma 2.1" to these inputs. stage 2 moved that sentence to Theorem 1.2 (2)
  only (`:156–158`).
- Suggested addition: "…for algebraically closed `K`; for other infinite `K` they follow from these through
  Lemma 2.1."
- Optional, and stronger. The paper's `M(r)` uses `ncrk(L) := ncrk_{F̄}(L)` and `crk` over `F̄`, so it is a maximum
  over spaces over algebraically closed fields.
  - So "`SpaceBound K D r₀` for every algebraically closed `K`" is exactly the paper's hypothesis "`Δ(t) ≥ D` for
    `t ≥ r₀`".
  - Hence `spaceBound_step`, applied at each algebraically closed field, is the paper's first assertion word for
    word.
  - Likewise `ncrk_log_bound_all` at `K = F̄`, applied to `L ⊗ F̄`, gives the displayed bound for `ncrk(L)`.
  - Lemma 2.1 is needed only for `PR_F(L) = ncrk_F(L) = ncrk(L)`. The base change `L ↦ L ⊗ F̄` itself is not
    formalized.
  - The current text ("passing … to all fields uses Lemma 2.1") is accurate but conservative, and could say this.

### Nits

- **N1.** `the stage-2 version of FORMALIZATION.md:7` refers to "the 44 theorems listed in `PaperIII/Main.lean`". Three of them
  are not named in `Main.lean`: `spaceBound_three`, `SpaceBound.lin` and `lncrk_map_arrowCongr`. Either say
  "listed in `AxiomsCheck/PaperIIIAxioms.lean`", or name the three in `Main.lean`.
- **N2.** `lemma41_part3` and `finrank_lcol_add_le` take `hone : SpaceBound K 1 1` as an argument.
  `spaceBound_one` (`NormalForm.lean:158`) proves it for every infinite `K`, and `spaceBound_step` discharges it
  that way (`LogGap.lean:51`, `:56`). Row 44 could add "(proved by `spaceBound_one`)", as row 42 does.
- **N3.** `spaceBound_step` and `lemma41_part3` do not assume the paper's `r₀ ≥ 1` (`main.tex:144`, `:447`).
  - This is a harmless generalization. If `r₀ = 0` and `D ≥ 1`, then `SpaceBound K D 0` fails at the zero space,
    so the theorem is vacuous there.
  - Optional one-line mention.
- **N4.** `the stage-2 version of FORMALIZATION.md:64–66` says "`spaceBound_step` and `ncrk_log_bound`, which prove the first
  assertion". Only `spaceBound_step` proves it; `ncrk_log_bound` uses it.
- **N5.** `the stage-2 version of NOVELTY.md:13` says "Lemma 4.1 (1)–(3)". Under fix M1 (a), qualify part (3) as "its consequences".
- **N6.** The Mathlib commit `56a00585` (`the stage-2 version of FORMALIZATION.md:4`, `the stage-2 version of NOVELTY.md:17`) is not recorded in the
  log bundle, so it was not checked. The Lean version 4.35.0 is confirmed by the `.time` files.

### Checks performed

#### 1. Faithfulness of the new statements

- **`LinSpace` definitions.**
  - `lcrk` (`LinSpace.lean:37–38`) is the supremum of `finrank (range f)` over `f ∈ X`.
  - `LIsComp` (`:41–42`) means `f(U) ⊆ Y`.
  - `lncrk` (`:45–46`) is the infimum of `dim Y + (dim V − dim U)`.
  - These are `crk`, `IsCompression` and `ncrk` (`Defs.lean:28–29`, `:32–34`, `:37–38`) transported along
    `toLin'`.
  - `lcol` (`:49`) is `⨆_{f ∈ X} range f`, the paper's `span{im B}`.
- **Bridges.**
  - `crk_eq_lcrk` (`:211`) and `ncrk_eq_lncrk` (`:222`), using `card n = finrank (n → K)` (`:226`).
  - Invariance under change of basis: `:135`, `:173`.
  - `toMatSp` and `SpaceBound.lin` (`:251–271`) transfer a bound to spaces of linear maps through `Fin`-indexed
    matrices.
  - This is sound, because `SpaceBound` quantifies over all finite index types in `Type`.
- **`SpaceBound K D r₀`** (`:241–243`): for all finite `p q : Type` and all `X ≤ Mat_{p×q}(K)`,
  `r₀ ≤ crk X → ncrk X + D ≤ 2 crk X`.
  - It is written additively, so no truncated subtraction is involved.
  - `SpaceBound K 1 1` is `Δ ≥ 1` restricted to spaces over `K`. `SpaceBound K D r₀` is "`Δ(t) ≥ D` for `t ≥ r₀`"
    restricted to spaces over `K`.
  - The paper's proofs apply these hypotheses only to blocks over the same field `F̄` (`main.tex:459–499`, `:575`),
    so the per-field reading is faithful. It is exact at algebraically closed `K` (S2).
- **Lemma 3.1 (2), `ncrk` half.** `ncrk_le_add_ncrk_blkQ` and `ncrk_le_add_ncrk_blkR` (`Blocks.lean:139–141`,
  `:161–163`).
  - Hypotheses: `[Infinite K]` (`:135`), `diag(I_r, 0) ∈ L`, `crk L = r`.
  - Conclusions: `ncrk L ≤ r + ncrk Q(L)` and `ncrk L ≤ r + ncrk R(L)`. Together they give `main.tex:289` (the
    minimum).
  - Proofs (`main.tex:303`):
    - for `Q`: lift `(U, Y)` to `(0 ⊕ U, Y ⊕ 0)`;
    - for `R`: lift it to the preimages under `x ↦ x∘inl` and `y ↦ y∘inr`;
    - both use `S ≡ 0` from `higher_id`.
  - The size bookkeeping checked out (`:152–157`, `:179–184`). `b, c > r` is not needed.
- **`exists_normal_form`** (`NormalForm.lean:98–102`).
  - It holds over any field.
  - It produces `L ∋ diag(I_r, 0)` with the same `crk` and `ncrk`, and with `dim lcol` at least as large. The
    construction is at `:29–90`.
  - The doc row (`:46`) correctly does not say "infinite field".
- **Block step and its consequences.**
  - `BlockStep` (`Thm12One.lean:37–41`) is proved by `blockStep` (`NormalForm.lean:116–127`, `[Infinite K]`). It
    takes the block with the smaller `crk`, which is `≤ ⌊r/2⌋` by `crk Q + crk R ≤ r`.
  - `ncrk_add_s2_le` (`:141–155`). Here `s2` is `(Nat.digits 2 r).sum` (`H12.lean:125`). The induction uses
    `s2_rec` and the monotonicity of `2t − s₂(t)` (`:129–138`). This is the companion paper's bound
    (`main.tex:82`).
  - `spaceBound_one` (`:158–162`) is `Δ ≥ 1`, which the paper cites from Theorem 1.2 (1) and Derksen–Makam
    (`main.tex:459`).
- **Lemma 4.1 (3).** `lemma41_part3` (`Lemma41Three.lean:342–345`).
  - The hypotheses are exactly those of `main.tex:446–451`:
    - `D ≥ 1`;
    - `ncrk L = 2r − D`;
    - `r ≥ D + 1`;
    - `r ≥ 2r₀ + 2D`;
    - `4r₀ + D ≤ r + 2`, which is `r ≥ 4r₀ + D − 2` with no ℕ-subtraction issue;
    - `Δ ≥ 1` and `Δ ≥ D` in the form of `SpaceBound` hypotheses.
  - For the conclusion, see M1.
  - The proof structure follows `main.tex:471–499`:
    - the case `Y = 0` corresponds to `q = r − D`, which contradicts `d_R = r` (`:350`, `:357–368`);
    - in the core, `hRbar_ge` corresponds to `ncrk R₂₁ = q`;
    - `hk₁` corresponds to `Q₁ ≢ 0`, which comes from `d_Q = r`;
    - `hp₁` corresponds to `p₁ = 0`, via `Δ ≥ 1` on `Q₁₂` and `R₂₁⁽¹⁾` and `R₂₁⁽¹⁾ Q₁₂ = 0`;
    - `htri` corresponds to `k₁ + k₂ ≤ r/2`;
    - the final case split corresponds to `max(k₁, k₂) ≥ r₀`.
  - Every hypothesis of the core is used: `hcol` in `hk₁`, `hnR` in `hRbar_ge`, and `hr3` and `hgen` in the final
    case split. `hD` of `lemma41_part3` is used in the case `Y = 0`.
  - The helper lemmas are correctly stated:
    - `rank_proj_add_rank_le` (`:61–85`, the block-triangular inequality);
    - `lncrk_map_le_of_factor` (`:87–103`, lifting along injective maps);
    - `exists_generic_lin2` (`:119–139`, through `exists_common`).
- **`finrank_lcol_add_le`** (`:378–382`) is the final display of `main.tex:451–455`.
- **First assertion of Theorem 1.2 (2).** `spaceBound_step` (`LogGap.lean:34–67`) corresponds to
  `main.tex:144–146` and the proof at `main.tex:575`.
  - Lemma 4.1 (1)–(2) are applied to a normal form `L` (`:47–52`).
  - Lemma 4.1 (3) is applied to a normal form of `Q(L)` (`:54–56`).
  - The contradiction with `d_Q = r` is at `:58–67`.
  - `rnext` (`Thm12Two.lean:26`) equals `R_next` (`main.tex:146`).
- **`spaceBound_three`** (`:70–72`) is "`Δ ≥ 3` for `r ≥ 7`", obtained from the base cases and `blockStep`.
- **Displayed bound of Theorem 1.2 (2).** `ncrk_log_bound` (`:82–99`) and `ncrk_log_bound_all` (`:103–121`)
  correspond to `main.tex:148–151`.
  - `Nat.log 2 r / 3` equals `⌊(log₂ r)/3⌋`.
  - The case `r = 7` uses `spaceBound_three`, and the cases `r ≤ 6` use `spaceBound_one`, as in `main.tex:585`.
- **`ncrk_le_H12_inf`** (`Main.lean:77–80`) is `ncrk_le_H12_of` with `blockStep` supplied.
- **Field and index types.**
  - The new modules assume only `[Infinite K]` (`Blocks.lean:135`, `Lemma41Three.lean:119`, `:156`,
    `NormalForm.lean:113`, `LogGap.lean:31`, `Main.lean:77`).
  - There is no assumption on the characteristic, no algebraic closure, and no finiteness or cardinality
    assumption.
  - The `decide` calls are on natural numbers only (`NormalForm.lean:131`, `LogGap.lean:91`, `:111`, `:118`).
  - The index types are arbitrary finite types in `Type`.
- **Docs on finite fields.** The docs say correctly that nothing over finite fields is formalized
  (`the stage-2 version of FORMALIZATION.md:178–179`).

#### 2. Proof sanity

- No hypothesis that the argument needs goes unused (see the uses listed above).
- No theorem is trivialized by an unreasonable hypothesis:
  - the base-case inputs `NcrkBound K 4 6`, `5 7`, `8 13`, `12 21` are the paper's results at algebraically
    closed `K` (`main.tex:136–139`);
  - `SpaceBound K 1 1` is proved;
  - `SpaceBound K 2 8` follows from it with no further input.
- No compiler or linter messages were produced: every `.out` file other than the axiom check is empty.

#### 3. Docs

- Table rows 42 and 45–49 are accurate, with correct input columns. Row 44: see M1.
- Notes 8–11 (`:113–137`) match the code.
- Differences 2–3 (`:144–159`) are accurate, apart from S2.
- The "Not formalized" list (`:176–197`) is complete, apart from the M1 item.
- `the stage-2 version of NOVELTY.md`:
  - The third-party Lean development it cites exists. This was checked by a keyword-only search; no statement
    of the paper was typed.
  - Its description concerns rank tests for non-commutative rational expressions, and it does not compare
    commutative and non-commutative rank, as the doc says.

#### 4. Build evidence (first clean build)

- `SOURCES.sha256` matches all 21 current files. Only the path prefix `./` differs.
- `RESULTS.txt` lists 20 modules, each with `rc=0`, followed by `ALLDONE`. All 20 `.time` files show
  `Exit status: 0`.
- The flags were `-DautoImplicit=false` and the toolchain was v4.35.0.
- The 19 module `.out` files are 0 bytes. `AxiomsCheck_PaperIIIAxioms.out` has exactly 44 lines, one for each
  `#print axioms` line in `AxiomsCheck/PaperIIIAxioms.lean:3–46`:
  - 39 lines show `[propext, Classical.choice, Quot.sound]`;
  - 5 lines show `[propext, Quot.sound]`;
  - none shows anything else.
- `DEPS.txt` equals the `import` lines of every module, as checked mechanically, and the log copy is identical.
- A grep of all sources for `sorry`, `axiom`, `native_decide`, `set_option`, `admit`, `unsafe`, `implemented_by`,
  `extern`, `opaque` and `run_cmd` matched only the `#print axioms` commands.

#### 5. Wording of the two docs

- No absolute paths. The only path-like text is `logs/`, `PaperIII/…` and `AxiomsCheck/…`.
- No lane, agent, session or build-round names, no generic reference to the labs, and no infrastructure jargon.
  This was checked by grep for path prefixes, lane, agent, session, round, upload or host terms, and build tags.

### Verdict

**PASS after fixes.**
- M1 needs only a change to the docs (option a) or one small added theorem (option b).
- S1 and S2 are recommended.
- No Lean statement is wrong, and the build record is clean.

### Re-verification

Scope: the fixes listed in `the stage-2 resolution` (sha256 `ca2bf89b…5500`), the revised
`the stage-2 version of FORMALIZATION.md` (sha256 `fb3ff40f…a5d`), the unchanged `the stage-2 version of NOVELTY.md` (sha256 `20b1fa99…2d57`),
and the final clean build of that stage. Method: reading only, as before; this section is the only text added.

#### (a) Findings

- **M1: resolved in Lean.** New theorem `lemma41_part3_min_comp` (`Lemma41Three.lean:343–375`).
  - Its hypotheses are those of `lemma41_part3`, together with an arbitrary `(U, Y)` such that
    `LIsComp (L.map Rlin) U Y` holds and `dim Y + (r − dim U) = lncrk (L.map Rlin)` (`:347–349`). This says that
    `(U, Y)` is a minimal compression of `R(L)`; `lncrk_Rlin` identifies `lncrk (L.map Rlin)` with
    `ncrk (L.map blkR)`.
  - Its conclusion is `U = ⊤ ∧ finrank Y + D = r`, i.e. `q = 0` and `p = r − D`. This is the paper's
    "every minimal `(p, q)`-compression of `R(L)` equals `(r − D, 0)`" (`main.tex:451`), stated faithfully,
    neither weaker nor stronger.
  - The quantification is over all minimal compressions, not just one. Minimal compressions exist
    (`exists_min_comp`), so the statement is not vacuous.
  - The proof (`:357–375`) is the former body of `lemma41_part3`: `lemma41_part3_core` handles `p, q ≥ 1`, and the
    case `Y = 0` gives `U ≤ kerR L = ⊥`.
  - `lemma41_part3` (`:377–386`) is now derived from it. Its statement is unchanged, and so is that of
    `finrank_lcol_add_le` (`:389–396`).
  - The statement of `lemma41_part3_core` (`:162–169`) is unchanged.
  - The module doc (`:12–15`), `Main.lean:35–38` and table row 44 now name the new theorem. That row's claim is
    now backed by a Lean statement.
- **S1: resolved.**
  - `Main.lean:22–25` now says that the first assertion is an input only of the abstract-`Δ` results, and that it
    is proved for matrix spaces by `spaceBound_step`.
  - `Thm12Two.lean:11–13` points to `spaceBound_step`.
  - `Thm12One.lean:15–16` points to `blockStep`.
  - These are docstring-only edits: the diffs against the previously audited versions touch only the lines
    quoted.
- **S2: resolved.** `the stage-2 version of FORMALIZATION.md`, Differences item 3, covers:
  - the base cases for infinite `K` that is not algebraically closed (through Lemma 2.1);
  - the exact correspondence at algebraically closed `K` (`SpaceBound`, and `spaceBound_step` as the paper's
    first assertion);
  - `ncrk_log_bound_all` at `K = F̄`;
  - the statement that the extension `L ↦ L ⊗ F̄` and `PR_F = ncrk_F = ncrk` are not formalized here.

  All of this is accurate. Lemma 2.1 (`main.tex:224–227`) does state the triple identity.
- **N1: resolved.** All 45 names printed by `AxiomsCheck/PaperIIIAxioms.lean` appear in `Main.lean` (checked
  mechanically), and doc line 7 says 45.
- **N2, N3, N4: resolved.**
  - Row 44 says "proved by `spaceBound_one`".
  - The sentence on `r₀ ≥ 1` is added (doc lines 68–69).
  - The wording on `ncrk_log_bound` is fixed (doc lines 64–66).
- **N5 and N6:** no change, and the explanations in the resolution are acceptable. With M1 fixed in Lean,
  "Lemma 4.1 (1)–(3)" in the novelty note is accurate. The Mathlib commit is still not recorded in the logs.

#### (b) Source changes since the first build

- Diffing the source hashes of the first clean build against the source hashes of the final clean build shows exactly 5 changed files:
  `AxiomsCheck/PaperIIIAxioms.lean`, `PaperIII/Lemma41Three.lean`, `PaperIII/Main.lean`, `PaperIII/Thm12One.lean`
  and `PaperIII/Thm12Two.lean`. `DEPS.txt` and the other 16 files are unchanged.
- The current `src/` matches the source hashes of the final clean build exactly, and the build record in the same
  directory matches it for all 21 files.
- How each changed file was compared:
  - `Thm12One.lean` and `Thm12Two.lean`: diffed against the audited versions, which are identical to stage 1. The
    changes are the docstring lines only.
  - `Main.lean`: compared with the version read in the first pass. Only the module docstring changed
    (`:22–25`, `:35–38`, `:44`, `:47–48`); the three theorem bodies are unchanged.
  - `Lemma41Three.lean`: compared with the version read in the first pass. The module doc changed, the new
    theorem was added, `lemma41_part3` was re-derived, and the docstrings of the two consequences were adjusted.
    The core and the helper statements are unchanged.
  - `AxiomsCheck/PaperIIIAxioms.lean`: one added line, `#print axioms PaperIII.lemma41_part3_min_comp` (`:32`).
- A grep of all sources for `sorry`, `axiom` (outside `#print axioms`), `native_decide`, `set_option`, `admit`,
  `unsafe`, `implemented_by`, `extern`, `opaque` and `run_cmd` finds nothing.

#### (c) The new build

- the results file of the final clean build of that stage lists 20 modules, each with `rc=0`, followed by `ALLDONE`.
- All 20 `.time` files show `Exit status: 0`, toolchain v4.35.0 and `-DautoImplicit=false`, with outputs written
  to the fresh output directory of this build.
- The 19 module `.out` files are 0 bytes.
- `AxiomsCheck_PaperIIIAxioms.out` has exactly 45 lines, each `[propext, Classical.choice, Quot.sound]` or
  `[propext, Quot.sound]`.
- Its only difference from the first build is the added line for `lemma41_part3_min_comp`, which uses the
  standard three axioms.
- `DEPS.txt` in the logs equals `src/DEPS.txt`.

#### (d) Public wording

`the stage-2 version of FORMALIZATION.md`, `the stage-2 version of NOVELTY.md` and `the stage-2 resolution` were grepped for absolute paths,
lane, agent, session, round, upload, host and build-tag terms, "AI", and infrastructure words. Nothing was found.

#### Remaining (optional, not blocking)

- Differences item 3, "For other infinite `K` they follow from these through Lemma 2.1", also uses the fact that
  the largest rank over an infinite `K` is the generic rank. A half-sentence could say so.

#### Final verdict

**PASS.** M1 is fixed in Lean with a faithful statement of the paper's uniqueness claim. S1, S2 and N1–N4 are
resolved as claimed. The source changes are exactly those listed, and the clean build is 20/20 with 45 standard
axiom lines.

# Part 3 (stage 3)

### Independent audit: Lean formalization of Paper III, Lemma 4.2 and Theorem 1.2 (3) (stage-3 additions)

Scope: the stage 3 package (`src/`: 22 modules under `PaperIII/`, `AxiomsCheck/PaperIIIAxioms.lean`, `DEPS.txt`), the
logs of the first clean build (not shipped), and the two docs, checked against `main.tex` of the paper. Method: reading only.
No Lean, lake or build was run, and no file other than this one was written.

Versions audited:
- Sources: all 24 files of `src/` match the source hashes of the first clean build. The tree holds exactly these 24
  files.
- `diff -rq` of the stage 2 and stage 3 source trees: the only new files are `CompBlocks.lean`, `Lemma42.lean` and
  `SuperLogSpaces.lean`, and the only edited files are `Main.lean`, `AxiomsCheck/PaperIIIAxioms.lean` and `DEPS.txt`.
  The other 19 files are byte-identical to the audited stage 2 versions. In detail:
  - `Main.lean` gains one import (`:11`) and docstring lines `:48–52`;
  - `PaperIIIAxioms.lean` gains 6 lines (`:48–53`);
  - `DEPS.txt` gains rows for the 3 new modules and adds `SuperLogSpaces` to the `Main` row.
- `FORMALIZATION.md`: sha256 `f05019fc…ffae6`. `NOVELTY.md`: sha256 `94221b6f…a187`.

References are `file:line` (Lean files under `src/PaperIII/`) and `main.tex:line`.

### Summary

The new statements match the paper. Over an infinite field `K`, with `crk` the largest rank over `K` and `ncrk`
the minimal compression size over `K`:
- `spaceBound_bootstrap` is Lemma 4.2 (`main.tex:504–510`) in the per-field form, with exactly the paper's
  hypotheses and threshold;
- `bootstrap_defectK` is its "in particular `r ≥ 16 r₀`" form for the least defect `defectK K`;
- `ncrk_superlog` is the main display of Theorem 1.2 (3) (`main.tex:152–155`). It takes only the four base cases
  `NcrkBound K 4 6`, `5 7`, `8 13`, `12 21` as inputs.

No hypothesis is vacuous, circular, or stronger than the paper's. For example, `spaceBound_bootstrap` at
`(D, r₀, η) = (1, 1, 0)` with `spaceBound_one` for both hypotheses yields `SpaceBound K 2 12` with no further input.

The proof follows the paper's Steps 1–4. I re-derived every numeric side condition from the paper's threshold
`r ≥ 8 r₀ + 4D + 9η` by hand, including the arithmetic of `step1_numbers`, `lemma42_step3` and `step4_arith`.

The build and axiom record is clean.

Findings: there is no Must-Fix. Two items should be fixed:
- the docs describe `compBlocks` as "shared with" the proof of Lemma 4.1 (3), which it is not;
- the statement of `compBlocks` is weaker than its docstring. It is correct, non-vacuous and sufficient for its use.

There are also some nits.

### Must-Fix

None.

### Should-Fix

**S1. Note 12 says `compBlocks` is "shared with the proof of Lemma 4.1 (3)". It is not shared.**
- `FORMALIZATION.md:151–152`: "Step 4 uses the blocks of the minimal compression (`compBlocks`, shared with
  the proof of Lemma 4.1 (3))".
- `Lemma41Three.lean` is byte-identical to stage 2. `CompBlocks.lean:3` imports `PaperIII.Lemma41Three`, so the
  dependency runs the other way. A grep shows that `compBlocks` is used only at `Lemma42.lean:316`.
- `lemma41_part3_core` (`Lemma41Three.lean:162–`) still contains its own copy of the block analysis. Compare
  `Lemma41Three.lean:180–300` with `CompBlocks.lean:66–184`: the code is the same, with `Rlin`, `Qlin`, `Fin r → K`
  replaced by `Rf`, `Qf`, `V`.
- The module docstring `CompBlocks.lean:8–9` ("A general form of the block analysis in the proof of Lemma 4.1 (3),
  used again in Lemma 4.2") is accurate.
- Fix (docs only): for example, "(`compBlocks`, a generalization of the block analysis in the proof of Lemma 4.1 (3)
  to any `Rf`, `Qf` with `Rf ∘ Qf = 0`)". Alternatively, refactor `lemma41_part3_core` to call `compBlocks`, which
  needs a rebuild.

**S2. The statement of `compBlocks` is weaker than its docstring. It is correct and sufficient.**
- Docstring (`CompBlocks.lean:10–15`, referenced at `:51`): "a complement `C` of `U`"; "`Q̄(B) : N → C`, `Qf(B)`
  followed by the projection onto `C` along `U`".
- Statement (`CompBlocks.lean:58–65`):
  - `C` is only required to satisfy `finrank U + finrank C = finrank V`. `IsCompl U C` is not stated.
  - `Qbar` is existential and is not linked to `Qf`. The proof has `hQbar : Qbar B x = projC (Qf B x)` (`:85–86`) and
    `hUC : IsCompl U C` (`:70`), but neither is exported. Only `Rbar` is pinned down, by the last conjunct `:65`.
- Not vacuous:
  - `Rbar` is fixed, so `finrank C ≤ lncrk (L.map Rbar)` is the real minimality statement.
  - `U₁` is tied to `Qf` by `∀ B ∈ L, ∀ x ∈ U₁, Qf B x ∈ U`.
  - The two numeric conjuncts about `Qbar` constrain `codim U₁` against `dim C − crk R̄` through any space of maps
    `N → C`. This is exactly what `step4_arith` needs: `q₁`, `k₁` and the `SpaceBound` facts about `L.map Qbar`
    (`Lemma42.lean:315–328`).
  - So Lemma 4.2 is unaffected.
- But `compBlocks` is listed in `Main.lean:49`, in `AxiomsCheck`, and in the Lemma 4.2 row of the docs. A reader of
  the docstring will assume the statement says more than it does.
- Fix, either:
  - (a) add `IsCompl U C` and, for example, `∀ B x, ((Qbar B x : C) : V) - Qf B x ∈ U` to the conclusion (both are
    already available in the proof); or
  - (b) reword the docstring: "some `Q̄ : N → C` (in the proof, `Qf(B)` followed by the projection onto `C` along
    `U`) with …", and "a subspace `C` with `dim U + dim C = dim V`".

### Nits

- **N1. Ceiling encoding.**
  - The docs (`FORMALIZATION.md:40`) write `SpaceBound K (4η + 1) ⌈(D − 3η + 1)/2⌉`. The Lean code
    (`Lemma42.lean:366`) writes `(D - 3 * η + 2) / 2`.
  - They are equal because `3η < D` makes the `ℕ` subtraction exact, and `⌈x/2⌉ = ⌊(x+1)/2⌋` for integers `x ≥ 0`.
  - One clause in the row or in note 12 would make this checkable.
- **N2. `SuperLogSpaces.lean:12`** mentions "`le_defectK_iff`-type lemmas". No lemma has that name. The actual names
  are `le_defectK`, `le_defectK_of_spaceBound` and `spaceBound_of_le_defectK` (`:84–102`).
- **N3. Differences 3, fourth bullet (`FORMALIZATION.md:181–185`).**
  - It explains that `spaceBound_step` at each algebraically closed field is the paper's first assertion of
    Theorem 1.2 (2).
  - The same sentence for `spaceBound_bootstrap` would help: at each algebraically closed `K` it gives Lemma 4.2
    for the paper's `Δ`.
- **N4. `NOVELTY.md:13`.** "Lemma 4.1 (1)–(3) and Lemma 4.2" has no "over infinite fields", unlike lines 14–16.
  Optional.
- **N5. `defectK` uses truncated subtraction** (`SuperLogSpaces.lean:33`).
  - This is harmless over infinite `K`, where `ncrk ≤ 2 crk` (`lncrk_le_two_mul_lcrk`, `Lemma42.lean:39–44`).
  - In `ncrk_superlog` the left side is positive, so the right side `((2 * crk X - ncrk X : ℕ) : ℝ)` is never
    truncated.
  - Note 13 could say "(over infinite `K`, where `ncrk ≤ 2 crk`)". Optional.
- **N6. Order of the argument in Step 4.**
  - The paper proves `p'_1 = 0` after assuming `q' ≥ 2r₀` (`main.tex:550`).
  - `compBlocks` proves `p'_1 = 0` without that assumption, which is valid because the argument uses only `Δ ≥ 1`.
  - `step4_arith` then makes the case split `C < 2r₀` / `C ≥ 2r₀` (`Lemma42.lean:89–99`).
  - This is a harmless difference. It could be mentioned in note 12.
- **N7. Logs (not part of the two docs).**
  - `RESULTS.txt:1` names the build host, and the `.time` files contain absolute build paths with internal
    directory names.
  - The stage 2 pack shipped logs in the same form. If `logs/` is published, decide whether this is acceptable.
  - As in stage 2, the Mathlib commit is not recorded in the logs. The Lean version, v4.35.0, is confirmed by the
    `.time` files.

### Checks performed

#### 1. Faithfulness

**Encoding of `Δ`.**
- `SpaceBound K D r₀` (`LinSpace.lean:241–243`): every matrix space `X` over `K` (any finite index types in `Type`)
  with `r₀ ≤ crk X` has `ncrk X + D ≤ 2 crk X`. That is, the per-field defect is at least `D` for `t ≥ r₀`.
- `crk` and `ncrk` (`Defs.lean`) are unchanged from stage 2.
- The per-field form implies the paper's statement:
  - The paper's `Δ` is over all fields, with `crk` and `ncrk` taken over `F̄`.
  - So "`Δ(t) ≥ D` for `t ≥ r₀`" gives `SpaceBound K D r₀` at every algebraically closed `K`.
  - `spaceBound_bootstrap` at each such `K` then gives the paper's conclusion, up to the extension `L ↦ L ⊗ F̄`,
    which the docs disclose as not formalized (`FORMALIZATION.md:186–187`).

**`spaceBound_bootstrap` (`Lemma42.lean:365–374`) against Lemma 4.2 (`main.tex:504–510`).**

| Paper | Lean |
|---|---|
| `D ≥ 1`, `r₀ ≥ 1` | `hD : 1 ≤ D`, `hr₀ : 1 ≤ r₀` |
| `Δ(t) ≥ D` for `t ≥ r₀` | `hgen : SpaceBound K D r₀` |
| `η ≥ 0`, `3η < D` | `η : ℕ`, `h3 : 3 * η < D` |
| `Δ(t) ≥ 4η+1` for `t ≥ ⌈(D−3η+1)/2⌉` | `hη : SpaceBound K (4 * η + 1) ((D - 3 * η + 2) / 2)` (equal, see N1) |
| `Δ(r) ≥ D+η+1` for `r ≥ 8r₀+4D+9η` | `SpaceBound K (D + η + 1) (8 * r₀ + 4 * D + 9 * η)` |
| field | `[Infinite K]` (`:154`), disclosed |

- `hD` is implied by `h3`, as in the paper.
- The reduction to `δ = D + η₀` with `η₀ ≤ η` (`:369–374`) matches `main.tex:515`:
  - `η₀ ≤ η` comes from the negated goal;
  - `hη.mono` uses `4η₀+1 ≤ 4η+1` and `(D−3η+2)/2 ≤ (D−3η₀+2)/2`.

**The "in particular `r ≥ 16 r₀`" clause.** It is formalized for the least defect:
- `bootstrap_defectK : Bootstrap (defectK K)` (`SuperLogSpaces.lean:109–116`; `Bootstrap` at
  `Thm12Three.lean:30–32`);
- `D ≤ r₀` comes from `defectK_le_self` (`:115`), as in `main.tex:513`;
- then `4D + 9η < 7D ≤ 8r₀`.

There is no `SpaceBound` form with `16 r₀`. The docs say that this form is given by `bootstrap_defectK`
(`FORMALIZATION.md:40`), which is accurate.

**`defectK` (`SuperLogSpaces.lean:31–33`).**
- It is `sInf {2t − ncrk X : X over K, crk X = t}`, the per-field `2t − max ncrk`. The set is nonempty (it contains
  the full matrix space `⊤`).
- The translation lemmas `le_defectK`, `le_defectK_of_spaceBound` and `spaceBound_of_le_defectK` (`:84–102`) are
  correct. The last one needs `1 ≤ D` to undo the truncation, and it takes that as a hypothesis.
- `bootstrap_defectK` is honest. Each hypothesis of `Bootstrap` is converted to `SpaceBound` and passed to
  `spaceBound_bootstrap`, with nothing added.

**`crk_le_ncrk`, `crk_top`, `ncrk_top`, `defectK_le_self` (`:38–82`).** These hold over any field and need no
`Infinite K`.
- `lcrk_le_lncrk`: `range f ≤ Y ⊔ f(C)` for a complement `C` of `U`, so `rank f ≤ dim Y + codim U`.
- `crk_top`: at most `t` by width, and at least `t` from `1`.
- `ncrk_top`: at most `t` by the domain, and at least `t` from `crk ≤ ncrk`.
- `defectK_le_self` follows.
- The paper uses scalar spaces. The full matrix space works just as well.

**`ncrk_superlog` (`SuperLogSpaces.lean:128–136`) against Theorem 1.2 (3) (`main.tex:152–155`).**
- Inputs: `NcrkBound K 4 6`, `5 7`, `8 13`, `12 21` (`Thm12One.lean:32–34`: every space with `crk L = r` has
  `ncrk L ≤ b`), `κ ≥ 1`, `Rseq κ ≤ crk X`.
- Conclusion: `cK κ * ∏_{j<κ} ilog (j+1) (crk X) ≤ 2 crk X − ncrk X`.
- `Rseq` (`ILog.lean:54–57`): `R_1 = 2^64`, `R_{K+1} = 2^{32 R_K}`. Index 0 is a dummy and is not used, since
  `κ ≥ 1`.
- `cK K = 1/3/48^(K−1)` (`ILog.lean:60`) equals `c_K`.
- `ilog` (`ILog.lean:25–27`): `ilog 0 x = x`, `ilog (j+1) x = logb 2 (ilog j x)`, which is `log₂^{(j)}`. The product
  over `range κ` of `ilog (j+1)` is `∏_{j=1}^{κ} log₂^{(j)}`.
- For `r ≥ R_κ` every iterated logarithm used is at least 69 (`main.tex:590`), so `Real.logb` has no junk values.
- The proof combines `defect_superlog` (stage 2), `defectK_le_self`, `defectK_log` (from `ncrk_log_bound`) and
  `bootstrap_defectK`.
  - No input is circular: `bootstrap_defectK` uses no base case, and the base cases enter only through
    `defectK_log`.
  - The final step uses `defectK K (crk X) ≤ 2 crk X − ncrk X` (`defectK_le`).
- The statement is per space, which is as strong as the defect form.

**`compBlocks`.** Correct and not vacuous; see S2 for how far its statement reaches.

**Hypotheses overall.** None is vacuous, circular, or stronger than the paper's.
- Non-vacuity witnesses:
  - `spaceBound_bootstrap` at `(1, 1, 0)` gives `SpaceBound K 2 12` from `spaceBound_one` alone;
  - at `(3, 7, 0)` it gives `SpaceBound K 4 68` from `spaceBound_three` and `spaceBound_one.mono`.
- The only unproved inputs of `ncrk_superlog` are the four base cases. They are disclosed as not formalized
  (`FORMALIZATION.md:209–211`).

#### 2. Proof structure

**Reduction.** `spaceBound_bootstrap` passes `X` to its normal form (`exists_normal_form`, stage 2), and then
`lemma42_core` (`:332–362`) runs as follows:

- **Step 1** (`main.tex:517–521`) is `block_numbers` (`:157–168`) together with `step1_numbers` (`:57–73`).
  - Inputs are stage 2 facts: `crk Q + crk R ≤ r`, `ncrk L ≤ r + ncrk Q/R`, `Δ ≥ 1`, and `SpaceBound K D r₀` on `Q`, `R`.
  - The outputs are the paper's: `δ_Q, δ_R ∈ [D, D+2η]`, `(r−η)/2 ≤ r_Q, r_R ≤ (r+η)/2`, and `ncrk Q, ncrk R ≥ r−D−η`.
  - The side condition `2r₀+D+η+1 ≤ r` follows from the threshold.
  - The paper's `s ≤ η` is not exported. It is not needed.
- **Step 2** (`main.tex:523–526`) is `level2_setup` (`:173–193`).
  - It gives a normal form `ψ(L)` of `Q(L)` (changes of basis `eV`, `eW`) with the same `crk` and `ncrk`.
  - `R` is carried along as `R(B) ∘ eW⁻¹`. Its `lncrk` equals `ncrk R(L)`, and `R̃(B) ∘ ψ(B) = 0` follows from
    `higher_id` with `k = 0`.
  - Step 1 is applied again to `ψ(L)` at `(r', η')` (`:340–343`). The side condition `2r₀+D+η'+1 ≤ r'` follows from
    `r' ≥ 4r₀+2D+4η` and `η' ≤ 2η`.
- **Step 3** (`main.tex:528–546`) is `lemma42_step3` (`:196–259`).
  - `Wtop` is the preimage of `Y'`, with `dim = p' + r'`. `Uext` is the preimage of `U'` in the columns of `Q`, so
    the restriction of `ψ(B)` to it is the paper's `Q_rest`.
  - `ψ(B)` maps `Uext` into `Wtop` (`hF1`), and `Rtop ∘ Qrest = 0`. This gives `crk Q_rest + crk R_top ≤ r'+p'`,
    with `crk Q_rest ≥ r'−q'` coming from `diag(I, 0)`.
  - The covering bound `ncrk R ≤ ncrk R_top + m_bot` comes from `lncrk_map_le_of_factor`.
  - The case `crk R_top < r₀` contradicts `r' ≥ 4r₀+2D+4η`. The paper bounds `m_bot ≤ (r+η)/2` instead; the two
    arguments are equivalent.
  - Conclusion: `D ≤ q' + η + η'`. I checked the omega step by hand.
- **Step 4** (`main.tex:548–571`) is `lemma42_step4` (`:300–328`), which uses `compBlocks` and `step4_R12`
  (`:264–297`), and finishes with `step4_arith` (`:76–108`).
  - Dictionary: `C = q'`, `Yd = p'`, `q₁ = ncrk Q'_1 = codim U₁`, `k₁ = crk Q'_1`, `lRb, nRb = crk, ncrk R'_21`,
    `l12, n12 = crk, ncrk R'_12`.
  - `hupper` gives `q' ≤ 2r₀+D+η'−1`, through the paper's cases (`q' < 2r₀`; `k'_1 = 0`; `k'_1 < r₀`;
    `k'_1 ≥ r₀` contradicts `2η < D`).
  - Then `p' ≥ 2r₀+1` and `n12 ≥ p'` (lifting a compression of `R'_12 : U' → Y'`). This gives `crk R'_12 ≥ r₀`.
  - Also `nRb ≥ q' ≥ D−3η`, so `crk R'_21 ≥ ⌈(D−3η+1)/2⌉`, and the `hη` hypothesis applies.
  - The block-triangular bound `crk R'_12 + crk R'_21 ≤ crk R'` comes from `rank_quot_add_rank_le` at a generic
    point.
  - Combined with `2 crk R' ≤ ncrk R' + D + 2η'`, this yields `4η+1 ≤ 2η' ≤ 4η`, a contradiction, as in
    `main.tex:564–571`.
  - Every input to `step4_arith` is derived. None is assumed beyond the lemma's hypotheses.
- `hbig : 4r₀+2D+2η' ≤ r'` is the paper's (`main.tex:558–560`).

**Nothing suspicious.**
- No hypothesis makes a step trivial.
- Every numeric side condition (`:338`, `:343`, `:358–362`) follows from `hr`, `h3`, `hr₀` and the Step 1 bounds.
- The generic-point facts all go through `exists_generic_lin2`, which needs `[Infinite K]`.

#### 3. Docs accuracy

The following parts are accurate:
- the table rows (`FORMALIZATION.md:40–41`);
- note 12 (`:144–155`), except "shared with" (S1);
- note 13 (`:156–159`);
- Differences 2 (`:166–173`);
- the field caveats (`:174–188`, `:207–208`);
- the "Not formalized" list (`:205–225`).

Further points:
- The proof of Lemma 4.2 was correctly removed from "Not formalized".
- "Theorem 1.2 (3) beyond its main display" lists the `T_{K+4}` remark, `Δ/log → ∞` and the `log₂*` display.
  The factor bound `> 1365` belongs to that display.
- Theorem 1.2 (4) is listed.
- The "Inputs" column for `ncrk_superlog` (only the 4 base cases) and for `spaceBound_bootstrap` (only the lemma's
  own hypotheses) is exact.
- `Main.lean:48–52` is accurate.
- All 51 `#print axioms` names occur in `Main.lean`, as checked mechanically.

#### 4. Build evidence (first clean build)

- `SOURCES.sha256` matches all 24 current files (`sha256sum -c`: all OK).
- `RESULTS.txt` lists all 23 modules with `rc=0`, followed by `ALLDONE`. All 23 `.time` files show
  `Exit status: 0`. The toolchain is v4.35.0, with `-DautoImplicit=false` and a per-run output directory.
- The 22 module `.out` files are 0 bytes. `AxiomsCheck_PaperIIIAxioms.out` has exactly 51 lines, one per
  `#print axioms` line (`PaperIIIAxioms.lean:3–53`):
  - 46 show `[propext, Classical.choice, Quot.sound]`;
  - 5 show `[propext, Quot.sound]` (`H12_strictMono`, `le_H12`, `H12_add_three_le`, `r0seq_le`,
    `defect_ge_of_threshold`);
  - none shows anything else.
  - The 6 new theorems all show the full standard triple.
- `DEPS.txt` equals the `PaperIII`/`AxiomsCheck` import lines of every module, as checked mechanically, and the log
  copy is identical.
- A whole-word grep of all sources for `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `opaque`,
  `implemented_by`, `extern`, `unsafe`, `partial`, `run_cmd`, `#eval`, `elab`, `macro` and `syntax` found nothing
  apart from the `#print axioms` commands.

#### 5. Wording of the two docs

- No absolute paths. The only path-like text is `logs/`, `PaperIII/…` and `AxiomsCheck/…`.
- No lane, agent, session or build-round names, and no infrastructure jargon. I checked this by grep for
  path prefixes, lane, agent, session, round, host, and build and pack tags.

### Verdict

**PASS.**
- There is no Must-Fix. No Lean statement is wrong, and the build and axiom record is clean.
- S1 (docs wording) and S2 (`compBlocks` docstring or statement) are recommended before release. S1 is docs only.
  S2 is a docstring change, or optionally two more conjuncts and a rebuild.

### Re-verification

Scope: `the stage-3 resolution`, the revised sources and docs, and the final clean build of that stage. Method:
reading only, as before. This section is the only text added.

Versions: `FORMALIZATION.md` sha256 `da78159d…df72`, `NOVELTY.md` `54fe0892…dcee`,
`the stage-3 resolution` `3d772a87…7cf7`.

**(a) The findings are resolved as claimed.**
- **S1.** Note 12 (`FORMALIZATION.md:151–153`) now says "`compBlocks`, a general form of the block
  analysis in the proof of Lemma 4.1 (3), which keeps its own copy". This is accurate.
- **S2.** `compBlocks` (`CompBlocks.lean:58–66`) now concludes:
  - `∃ … (hUC : IsCompl U C) …`;
  - `∀ B x, Qbar B x = Submodule.projectionOnto C U hUC.symm (Qf B x)`, which is `Qf(B)` followed by the
    projection onto `C` along `U`.

  The proof exports the `hUC` from `Submodule.exists_isCompl` and proves the new conjunct by
  `rw [hQbar, hprojC]` (`:182–183`). The statement now matches the docstring (`:8–15`). The only caller,
  `lemma42_step4`, discards the two new components with `-` (`Lemma42.lean:315`).
- **N1.** Note 12 (`:155–156`) explains why `(D − 3η + 2)/2` equals `⌈(D − 3η + 1)/2⌉`.
- **N2.** The docstring (`SuperLogSpaces.lean:12`) now names `le_defectK`, `le_defectK_of_spaceBound` and
  `spaceBound_of_le_defectK`.
- **N3.** Differences 3 (`:184–187`) now names `spaceBound_bootstrap` alongside `spaceBound_step`, as Lemma 4.2 at
  each algebraically closed field.
- **N4.** `NOVELTY.md:13` now reads "Lemma 4.1 (1)–(3) and Lemma 4.2, for matrix spaces over infinite fields".
- **N5.** Addressed in the docstring (`SuperLogSpaces.lean:13–14`). One optional detail remains: for agreement
  with the true defect only `ncrk ≤ 2 crk` is needed, and `crk_le_ncrk` plays no part.
- **N6.** No change, as agreed.
- **N7.** The claim is supported by the packaging script. It replaces the host field and the absolute build
  paths in the shipped logs, asserts that none of them remains, and does not ship the internal build record.

**(b) The source changes are exactly the claimed ones.**
- Diffing the source hashes of the first clean build against the source hashes of the final clean build shows exactly three changed files:
  `CompBlocks.lean`, `Lemma42.lean` and `SuperLogSpaces.lean`. The other 21 hashes are unchanged.
- All 24 files of `src/` match the source hashes of the final clean build.
- I undid the claimed edits in memory, without writing any file, and hashed the results. Each file reproduces its hash in the first clean build byte for byte:
  - `CompBlocks.lean`: remove the `hUC` binder, the `Qbar` conjunct and the two new `refine` components; gives
    `0a97cc62…`.
  - `Lemma42.lean`: restore the old `obtain` pattern without the two `-`; gives `163e6d14…`.
  - `SuperLogSpaces.lean`: restore the old docstring line 12; gives `cdde99c5…`.
- So nothing else changed. `Main.lean`, `AxiomsCheck` and `DEPS.txt` are byte-identical to the versions audited
  above.
- A whole-word grep for `sorry`, `admit`, `axiom`, `native_decide`, `set_option` and the other keywords listed
  above still finds nothing apart from the `#print axioms` commands.

**(c) The final clean build is clean.**
- `RESULTS.txt` lists 23 modules, each with `rc=0`, followed by `ALLDONE`. All 23 `.time` files show
  `Exit status: 0`. The toolchain is v4.35.0, with `-DautoImplicit=false`.
- The 22 module `.out` files are 0 bytes. `AxiomsCheck_PaperIIIAxioms.out` has exactly 51 lines, in the same order
  as the 51 `#print axioms` names:
  - 46 show `[propext, Classical.choice, Quot.sound]`;
  - 5 show `[propext, Quot.sound]`;
  - the file is byte-identical to the axiom output of the first clean build.
- The log copy of `DEPS.txt` equals `src/DEPS.txt`.

**(d) The public wording is clean.**
- A grep of `FORMALIZATION.md`, `NOVELTY.md` and `the stage-3 resolution` found no absolute paths,
  no lane, agent, session or round names, and no infrastructure jargon.
- The only hit is the generic phrase "build host name" in `the stage-3 resolution:31`, which names no host. This
  is acceptable.

**Verdict: PASS.** S1, S2 and N1–N5 are resolved as claimed, the only source changes are the three described, and
the final clean build is clean (23/23 `rc=0`, 51 standard axiom lines).

# Part 4 (stage 4)

### Independent audit: Lean formalization of Paper III, Proposition 3.3 and transposition (stage-4 additions)

Scope:
- the stage 4 package: `src/`, with 24 modules under `PaperIII/`, `AxiomsCheck/PaperIIIAxioms.lean` and `DEPS.txt`;
- the logs of the first clean build (not shipped);
- the two docs, checked against `main.tex` of the paper.

Method: reading only. No Lean, lake or build was run, and no file other than this one was written.

Versions audited:
- Sources: all 26 files of `src/` match the source hashes of the first clean build, and the tree holds exactly these
  26 files.
- I compared the stage 3 and stage 4 source trees file by file. 21 of the 24 stage 3 files are byte-identical. The changes are:
  - two new files, `PaperIII/Transpose.lean` and `PaperIII/Prop33.lean`;
  - `Main.lean`: one import (`:12`), docstring lines `:54–59`, and the new theorem `ncrk_superlog_alt3` (`:99–107`);
  - `PaperIIIAxioms.lean`: 10 new `#print axioms` lines (`:54–63`);
  - `DEPS.txt`: rows for the 2 new modules, and `Prop33` added to the `Main` row.
- `FORMALIZATION.md`: sha256 `3368f4f0…a12c4`. `NOVELTY.md`: sha256 `677b7bf0…dbc4`.

References are `file:line` (Lean files under `src/PaperIII/`) and `main.tex:line`.

### Summary

The new statements match the paper. Over an infinite field `K`, with `crk` the largest rank over `K` and `ncrk`
the minimal compression size over `K`:
- `ncrkBound_five` (`Prop33.lean:627`) is Proposition 3.3 (`main.tex:323–324`): `NcrkBound K 5 7`, i.e. every
  matrix space with `crk = 5` has `ncrk ≤ 7`. Its only hypothesis is `Alt3Classification K`.
- `Alt3Classification K` (`Prop33.lean:154–156`) says that every space with `crk = 2` and `ncrk = 3` satisfies
  `Alt3Type` (`:146–150`). I checked that `Alt3Type X` is equivalent to "`X` is `GL × GL`-equivalent to the full
  3-dimensional `Alt₃` in a `3 × 3` block".
  - So `Alt3Classification K` is the "only if" half of the paper's statement at `main.tex:321`.
  - For algebraically closed `K` it is no stronger than what the paper takes from the cited classification.
  - It is consistent: the full `Alt₃` space satisfies `Alt3Type`, and the statement is true over every
    algebraically closed field. It also holds over every infinite field (see 1.2).
- Transposition (`ncrk_map_tr`, `crk_map_tr`) and the normal-form transpose lemmas are correct.
- Case 2 follows the paper step for step.
- Case 1 uses a different and shorter argument, which is sound and is described correctly in note 14.
- Case 3 is Case 2 applied to `Lᵀ`, as in the paper.
- The three corollaries are the theorems audited in stage 3 with `h5` replaced by `ncrkBound_five hcl`.
- No hypothesis makes a step trivial.

The build and axiom record is clean:
- 25 modules, all with `rc=0` and `Exit status: 0`;
- every `.out` file is empty except the axiom output;
- all 61 axiom lines are standard;
- no `sorry`, `axiom`, `native_decide` or `set_option` in the sources.

Findings: there is no Must-Fix and no Lean statement is wrong. Three items in `FORMALIZATION.md` should
be fixed, all docs only:
- **S1.** A sentence still says Proposition 3.3 is not formalized.
- **S2.** The "Finite fields" bullet of "Not formalized" omits Proposition 3.3.
- **S3.** Differences item 5 is slightly imprecise about what `Alt3Classification K` is. It is "the cited
  result" only in the derived, "only if" form, and the sentence on non-closed `K` is ambiguous.

There are also a few nits, one of which is a stale declaration name in the `Transpose.lean` module docstring.

### Must-Fix

None.

### Should-Fix

**S1. Stale sentence about the base cases (`FORMALIZATION.md:65–67`).** Line 67 reads: "The proofs of
those base cases (the `crk ≤ 2` classification and Propositions 3.3–3.5) are not formalized."
- This contradicts the new table rows (`:40`, `:42`), note 14 and the revised "Not formalized" list (`:247–250`).
  All of these say that Proposition 3.3 is now proved from the classification.
- The sentence also omits `M(4) ≤ 6`, which "Not formalized" now lists (`:249–250`).
- Suggested text: "The `crk ≤ 2` classification, the bound `M(4) ≤ 6` of the earlier paper, Lemma 3.4 and
  Proposition 3.5 are not formalized. Proposition 3.3 is proved from the classification (`ncrkBound_five`), and
  `ncrk_le_H12_alt3` takes the classification in place of the base case `r = 5`."

**S2. "Not formalized → Finite fields" omits Proposition 3.3 (`FORMALIZATION.md:245–246`).**
- The paper's Proposition 3.3 holds over every field `F`: it passes to `F̄` via Lemma 2.1 (`main.tex:328`).
- `ncrkBound_five` needs `[Infinite K]` (`Prop33.lean:178`), through `higher_id`, the normal-form block lemmas and
  `bilin_vanish_of_generic`.
- The bullet lists the other infinite-only results, so Proposition 3.3 should be added there.

**S3. Differences item 5 (`FORMALIZATION.md:225–234`).** Two sentences need tightening.
- *"For algebraically closed `K` it is the cited result."* What `Alt3Classification K` encodes is not the cited
  classification (`main.tex:321`, Types (2,0), (0,2), (1,1), 4). It is:
  - the consequence the paper draws from that classification, using also the remark that every subspace of `Alt₃`
    of dimension at most 2 has `ncrk ≤ 2`;
  - and only its "only if" half.

  I checked that this deduction is correct (see 1.2), so the input is not stronger than the paper's. The text
  should still say "follows from the cited result as in the paper (only the 'only if' direction is used)".
  Correspondingly, the "Not formalized" bullet (`:247–248`) could add "nor the paper's short deduction from it of
  the form `Alt3Classification`".
- *"For other infinite `K`, `NcrkBound K 5 7` follows from the algebraically closed case through Lemma 2.1."* This
  is correct and matches item 3 (`:204–206`, `:213–214`), but it leaves open what `ncrkBound_five` means at, say,
  `K = ℚ`. Suggested addition:
  - `ncrkBound_five` is meant to be applied at `K = F̄`;
  - for non-closed `K`, `Alt3Classification K` is not the cited statement;
  - `NcrkBound K 5 7` is obtained from the closed case via Lemma 2.1 and the extension `L ↦ L ⊗ F̄`, which item 3
    already notes is not formalized here.

  Optionally, the docs could add that `Alt3Classification K` does hold for every infinite `K` (by descent; sketch
  in 1.2), but that this is neither needed nor formalized.

### Nits

- **N1. Stale names in the `Transpose.lean` module docstring (`Transpose.lean:10`).** The docstring names
  `ncrk_map_transpose` and `crk_map_transpose`, which do not exist. The declarations are `ncrk_map_tr` (`:107`) and
  `crk_map_tr` (`:114`). This is a source change, so if it is fixed the build log must be regenerated. It can wait
  for the next source revision.
- **N2. "Supporting results" (`FORMALIZATION.md:57–63`)** does not list the new general tools:
  - `alt3_left_outer`, the vector-valued form of Lemma 3.2;
  - `bilin_vanish_of_generic`, the generic-vanishing principle;
  - `quad_vanish`.

  Note 14 mentions the first two; `quad_vanish` is named nowhere in the docs. A one-line entry would make the
  list complete.
- **N3. Optional non-vacuity lemma.** The package has no Lean witness that `Alt3Type` is satisfiable, for example
  `Alt3Type (Alt₃ space)` with `ι = π = 1`, `u = A₀₁`, `s = −A₁₂`, `t = A₀₂`. Such a lemma would make the
  consistency of the named input visible in Lean. The fact is easy (checked by hand in 1.2), so this is optional.
- **N4. Case 2 is slightly more general than stated.** `prop33_case2` (`Prop33.lean:590–592`) needs only
  `Alt3Type Q(L)` and `ncrk R(L) ≥ 3`, not `crk R(L) = 3`. The docstring says this. Note 14 could mention it in
  half a sentence; harmless as is.
- **N5. `NOVELTY.md:14–15`** says "from the cited classification". "From the classification ..., taken as a
  named input (`Alt3Classification`)" would match the formalization doc.
- **N6. Inputs of the older theorems.** Table rows `:38`, `:53` and `Main.lean:22–23` still list "`r = 5`
  (Proposition 3.3)" as an input of `ncrk_le_H12_of` and `ncrk_le_H12_inf`. That is accurate, since those
  theorems still take `h5`. A parenthetical "(proved from the classification by `ncrkBound_five`)" would point
  readers to the new route.

### Checks performed

#### 1. Faithfulness

**1.1 `ncrkBound_five` (`Prop33.lean:627–670`).**
- `NcrkBound K 5 7` unfolds (`Thm12One.lean:32–34`) to: for all `m n : Type` with `Fintype` and `DecidableEq`
  instances and every `L : Submodule K (Matrix m n K)`, `crk L = 5 → ncrk L ≤ 7`. This is Proposition 3.3
  (`main.tex:324`) for `F = K` infinite, with the paper's `crk`, `ncrk` read over `K`.
- The only hypothesis is `hcl : Alt3Classification K`, plus the section variable `[Infinite K]` (`:178`).
- The case split (`:628–670`) matches the paper (`main.tex:328`):
  - `exists_normal_form` gives `L ∋ diag(I₅, 0)` with `crk L = 5` and `ncrk L = ncrk X ≥ 8`.
  - `ncrk L ≤ 5 + ncrk Q` and `ncrk L ≤ 5 + ncrk R` (Blocks) give `ncrk Q, ncrk R ≥ 3`.
  - `spaceBound_one` (`ncrk ≤ 2 crk − 1` for `crk ≥ 1`) and `ncrk = 0` at `crk = 0` give `crk Q, crk R ≥ 2`. These
    replace the paper's `M(0) = 0`, `M(1) = 1`.
  - `crk Q + crk R ≤ 5` (`crk_blkQ_add_crk_blkR_le`) leaves `(2,2)`, `(2,3)` or `crk Q ≥ 3` (hence `crk R = 2`).
  - `crk = 2` with `ncrk ≥ 3` and `spaceBound_one` gives `ncrk = 3`, which is the paper's `M(2) = 3` step. `hcl`
    then supplies `Alt3Type`.

**1.2 `Alt3Type` and `Alt3Classification` (`Prop33.lean:146–156`).**

`Alt3Type X` means: there exist
- `ι : p × 3` of rank 3 (injective) and `π : 3 × q` of rank 3 (surjective);
- linear forms `u, s, t` on `Matrix p q K` whose restrictions to `X` are linearly independent,

with `A = ι · alt3(u A, s A, t A) · π` for every `A ∈ X`. Here `alt3` (`Alt3.lean:32`) is the paper's
`Alt₃(u, s, t)` from `main.tex:311–313`, entry for entry.

*Equivalence with the paper's phrase.*
- (⇒) The map `A ↦ (u A, s A, t A)` is injective on `X`, because `A` is determined by it. It is also surjective,
  by independence. So `dim X = 3` and `X = ι · Alt₃(K) · π`. Extend `ι` and `π` to invertible `g` and `h`; then
  `X = g · (Alt₃ ⊕ 0) · h`.
- (⇐) Take `ι` to be the first three columns of `g` and `π` the first three rows of `h`. The coordinates
  `(u, s, t)` form a linear isomorphism `X → K³`; extend them arbitrarily to `Matrix p q K`.

*No stronger than the paper's input (algebraically closed `K`).* At `main.tex:321` the paper deduces from the
classification (Types (2,0), (0,2), (1,1), 4) that `(crk, ncrk) = (2, 3)` iff the space is equivalent to the full
`Alt₃` in a `3 × 3` block. `Alt3Classification K` is the "only if" half. The paper's deduction is correct:
- Types (2,0), (0,2) and (1,1) give `ncrk ≤ 2`.
- A subspace of `Alt₃` of dimension at most 2 has `ncrk ≤ 2`. Explicitly, `Alt₃(u,s,t) y = w × y` with
  `w = (s, t, −u)`. If `w` ranges over a plane `n^⊥`, then `w × n^⊥ ⊆ K n`, which gives a compression of size
  `1 + 1 = 2`. This works over any field.
- So Type 4 with `dim = 3` remains, which is exactly `Alt3Type`.

The Lean `crk` (largest rank) and `ncrk` (least `dim Y + codim U`; `Defs.lean:28–38`) are the paper's notions over
`F̄`.

*Consistent and not vacuous.*
- The full `Alt₃ ⊆ Mat₃(K)` satisfies `Alt3Type` with `ι = π = 1`, `u = A₀₁`, `s = −A₁₂`, `t = A₀₂`: indeed
  `alt3(a, −c, b)` equals `[[0,a,b],[−a,0,c],[−b,−c,0]]`.
- That space has `crk = 2` (`det Alt₃ = ust − ust = 0`) and `ncrk = 3` in every characteristic. A compression of
  size 2 would need a plane `U` with `w × U` inside a line for every `w`, which fails for `w ∉ U`.
- So the hypothesis is a true statement over every algebraically closed field, and `ncrkBound_five` is not vacuous
  there.
- For a non-closed infinite `K` it is also true, by descent. Sketch:
  - Over `K̄` (by Lemma 2.1 and the equality of generic rank) the space is `Alt₃`-type. The column and row spans are
    `K`-rational, so `X = ι X' π` with `X' ⊆ Mat₃(K)`.
  - The linear maps `k : X' → K³` with `A · k(A) ≡ 0` form a `K`-space whose extension to `K̄` is 1-dimensional
    (by Lemma 3.2). So there is a `K`-rational `k₀`, and it is an isomorphism.
  - Then `z ↦ zᵀ A(x) y` is alternating in `(x, y)`, so `A(x) = T [x]_×`. Here `T` is invertible because
    `ncrk = 3`, and `[x]_× = Alt₃(−x₃, x₁, x₂)`.

  This is not needed and not claimed (see S3).

*`Alt3Type.pull` (`:160–174`).* It pulls the forms back along `φ`. Independence on `L` follows from injectivity of
the dual map of the surjection `L → φ(L)` (`dualMap_injective_of_surjective`, `LinearIndependent.map'`). Correct.

**1.3 Transposition (`Transpose.lean`).**
- `perp U` (`:50`) is the dot-product orthogonal. `finrank_perp` (`:56–64`) computes it through the dual
  annihilator and the isomorphism `dotEquiv`, so degeneracy of the dot product on subspaces does not matter.
- `ncrk_map_tr_le` (`:85–104`) sends a minimal compression `(U, Y)` of `L` (`A U ⊆ Y`) to `(Y^⊥, U^⊥)` for `Lᵀ`.
  - The inclusion: `(Aᵀ y)·u = y·(A u) = 0` (`:92–94`).
  - The size is the same: `dim U^⊥ + (m − dim Y^⊥) = (n − dim U) + dim Y`.
- `ncrk_map_tr` (`:107–110`) follows by applying this twice, via `map_tr_tr` (`:77–83`).
- `crk_map_tr` (`:114–124`) uses `rank_transpose`.
- `fromBlocks_one_tr` (`:133–136`): `diag(I_r, 0)ᵀ = diag(I_r, 0)`.
- `map_blkQ_transpose` and `map_blkR_transpose` (`:139–148`) say `Q(Lᵀ) = R(L)ᵀ` and `R(Lᵀ) = Q(L)ᵀ`.
  `(Bᵀ).toBlocks₁₂ = (B.toBlocks₂₁)ᵀ` holds definitionally, so `congr 1` closes them. All correct.

**1.4 `prop33_case1`, `prop33_case2`.**
- `prop33_case1` (`Prop33.lean:208–210`): `diag(I₅, 0) ∈ L`, `crk L = 5`, `Alt3Type Q(L)` and `Alt3Type R(L)` give
  `False`. This is the paper's Case 1 (`main.tex:330`): there `ncrk Q = ncrk R = 3` with `crk 2`, hence both are
  full `Alt₃`.
- `prop33_case2` (`:590–592`): the same normal form, `Alt3Type Q(L)` and `ncrk R(L) ≥ 3`, give `ncrk L ≤ 6`. This
  contradicts `ncrk ≥ 8`, as in the paper's Case 2 (`main.tex:337–341`). It is slightly more general, since it does
  not need `crk R = 3` (N4).

**1.5 Corollaries.**
- `ncrk_le_H12_alt3` (`:674–676`) is `ncrk_le_H12_of blockStep h4 (ncrkBound_five hcl) h8 h12`.
- `ncrk_log_bound_alt3` (`:680–684`) is `ncrk_log_bound_all h4 (ncrkBound_five hcl) h8 h12 X hX`.
- `ncrk_superlog_alt3` (`Main.lean:99–107`) is `ncrk_superlog h4 (ncrkBound_five hcl) h8 h12 κ hκ X hX`. Its
  statement is identical to `ncrk_superlog` (`SuperLogSpaces.lean:130–133`) with `h5` replaced by `hcl`.

The underlying theorems were audited in stage 3, so the corollaries are faithful.

**1.6 General tools.**
- `alt3_left_outer` (`:59–80`) is the vector-valued form of Lemma 3.2.
  - Hypothesis: `∑ᵢ Alt₃(B)ᵢⱼ Fᵢ(B) = 0` for all `B` and `j`.
  - For each dual functional `φ`, `alt3_row_syzygy` gives `φ ∘ Fᵢ = γ_φ (s, t, −u)ᵢ`.
  - With `γ := F₀(B₂)`, where `(u, s, t)(B₂) = (0, 1, 0)`, one gets `φ(γ) = γ_φ`. So `φ(Fᵢ B − (s,t,−u)ᵢ(B) γ) = 0`
    for every `φ`, which gives the claim. Correct.
- `quad_vanish` (`:83–97`): if `a + t b + t² c = 0` for infinitely many `t`, then `c = 0`. Applying each functional
  gives a polynomial with infinitely many roots. Correct.
- `bilin_vanish_of_generic` (`:101–114`):
  - On the line `B₀ + tB`, the rank condition fails for only finitely many `t` (`finite_bad`).
  - Expanding `g(B₀ + tB) h(B₀ + tB) x = 0` gives a quadratic in `t` whose `t²` coefficient is `g(B) h(B) x`.
  - Both hypotheses are needed and natural: a point where the rank condition holds, and vanishing wherever it
    holds. Correct; it needs `[Infinite K]`.

#### 2. Proof structure

**Case 2 (`prop33_case2`, `:590–607`)** follows `main.tex:337–341`. It uses subspaces in place of row and column
operations.
- *`case2_outer_R`* (`:340–377`). From `higher_id` at `k = 0, 1` with `Q(B) = ι Alt₃(B) π` and `π` surjective:
  `R(B) ι Alt₃(B) = 0` and `R(B) P(B) ι Alt₃(B) = 0`. `alt3_left_outer` then gives `R(B) ι a = λ(a,B) γ` with
  `λ(a,B) = ∑ aᵢ (s,t,−u)ᵢ(B)`. This is the paper's `R₁ = α(s, t, −u)` in the first row; `γ` plays the role of the
  column `(α, 0, …)`.
- *`case2_R22`* (`:381–434`).
  - Take complements `V₂` of `im ι` (dimension 2) and `M'` of `Kγ`, and set `R₂₂(B) = proj_{M'} ∘ R(B)|_{V₂}`.
  - If `crk R₂₂ ≤ 1`, then `ncrk R₂₂ ≤ 1` (`spaceBound_one`, or `crk = 0`).
  - The compression `(im ι ⊕ U₂, Kγ + Y₂)` of `R(L)` then has size `≤ 1 + ncrk R₂₂ ≤ 2`, contradicting `ncrk R ≥ 3`.
  - This is the paper's "adjoining row 1 of `R`". The size arithmetic (`:413–434`) is right.
- *`case2_P21`* (`:438–510`).
  - Set `P₂₁(B) = proj_{V₂} ∘ P(B) ∘ ι`.
  - `R₂₂ P₂₁ Alt₃ ≡ 0` (`:457–478`): `R(B) v = 0` for `v = P(B) ι Alt₃(B) w`, and the `im ι`-component of `v` is sent
    into `Kγ`, which `proj_{M'}` kills.
  - `R₂₂(B)` has rank 2 equal to `dim V₂`, so it is injective. `bilin_vanish_of_generic` extends
    `P₂₁ Alt₃ = 0` from that set to all of `L`. This is the paper's "generically injective".
  - `alt3_left_outer` then gives `P₂₁(B) a = λ(a,B) c₀`.
- *`case2_compression`* (`:515–585`).
  - `U = {x : x|_{K⁵} ∈ im ι}` has codimension 2, and `Y = (im ι ⊕ 0) + K (c₀, γ)` has dimension at most 4.
  - For `x ∈ U` with `x|_{K⁵} = ι a`, `S = 0` gives `B x = (P ι a + Q x₂, R ι a)`.
  - Here `R ι a = λγ` and `P ι a = p₃ + λc₀` with `p₃ ∈ im ι`, and `Q x₂ ∈ im ι`. So `B x ∈ Y`.
  - The size is at most `4 + 2 = 6`. This is the paper's `(4, 2)`-compression: rows `1–3`, one row of `{4,5,6}`, and
    columns `{4,5}`.

**Case 1 (`prop33_case1`, `:208–305`)** uses a different argument from the paper's subcases `d = 0, 1, 2`
(`main.tex:330–335`). I checked it step by step.
- `R Q ≡ 0` (`higher_id`, `k = 0`) with `ι'` injective and `π` surjective gives `Alt₃'(B) T Alt₃(B) = 0` for
  `T = π' ι` (`:215–225`, `eq_zero_of_mul_mul_eq_zero` `:183–191`).
- `T ≠ 0` (`:227–240`): otherwise `im ι ⊆ ker π'`, which has dimension `5 − 3 = 2`.
- Each column `j` of `T Alt₃(B)` is a vector of linear forms on `L` killed by `Alt₃'(B)`. `alt3_col_syzygy` gives
  `(T Alt₃(B))_{·j} = γⱼ (s', t', −u')(B)` (`:242–252`).
- If all `γⱼ = 0`, then `T Alt₃(B) ≡ 0`. Evaluating at the dual points `(u,s,t) = e₁, e₂` kills all three columns of
  `T` (`eq_zero_of_mul_alt3`, `:196–204`):
  - `T Alt₃(1,0,0)` has columns `(−T_{·1}, T_{·0}, 0)`;
  - `T Alt₃(0,1,0)` has column 1 equal to `T_{·2}`.

  So `T = 0`, a contradiction.
- If some `γⱼ ≠ 0`, then `(s', t', −u')ᵢ = γⱼ⁻¹ ∑ₖ Tᵢₖ Alt₃(B)ₖⱼ` lies in the span of the column `j` entries of
  `Alt₃(u, s, t)`. One of those entries is identically 0, so the span has dimension at most 2 (`:267–277`). This
  contradicts the independence of `u', s', t'` on `L` (`three_le_finrank_of_li`).

The argument is sound and characteristic-free. It uses only `R Q ≡ 0` and Lemma 3.2, and needs no genericity. Note 14
(`FORMALIZATION.md:178–185`) describes it accurately.

**Case 3 (`:660–670`).**
- `Lᵀ` is again in normal form (`fromBlocks_one_tr`), with `crk Lᵀ = 5`.
- `Q(Lᵀ) = R(L)ᵀ` has `crk 2` and `ncrk 3` (`crk_map_tr`, `ncrk_map_tr`), so `hcl` gives `Alt3Type Q(Lᵀ)`.
- `R(Lᵀ) = Q(L)ᵀ` has `ncrk ≥ 3`.
- `prop33_case2` gives `ncrk Lᵀ ≤ 6`, hence `ncrk L ≤ 6`.

This is the paper's Case 3 (`main.tex:343`).

**Trivializing hypotheses: none.**
- The top-level theorems take only `hcl` (and `h4`, `h8`, `h12` for the corollaries).
- Internal helper hypotheses are discharged inside `prop33_case2`: `SpaceBound K 1 1` by `spaceBound_one`, `h2` by
  `case2_R22`, `hRPQ` and `hγ` by `case2_outer_R`.
- The contradiction in Case 1 comes from the substantive identity `R Q ≡ 0`, not from incompatible side conditions.

#### 3. Docs accuracy (`FORMALIZATION.md`)

- Line 7: 61 theorems; this matches 61 `#print axioms` lines. The 10 new names all appear in `Main.lean:54–59`.
  Lines 8–9 are correct: 56 theorems use `[propext, Classical.choice, Quot.sound]` and 5 use `[propext, Quot.sound]`.
- New rows:
  - `:40` (Proposition 3.3, infinite field, input `Alt3Classification K`): accurate.
  - `:41` (transposition, no inputs): accurate.
  - `:42` (corollaries; inputs `Alt3Classification K` and `r = 4, 8, 12`; file locations): accurate.
- Note 14 (`:167–185`):
  - The setting and the three cases are correct.
  - The Case 2 bullets match `case2_outer_R`, `case2_R22`, `case2_P21` and `case2_compression`.
  - "The transpose of a normal form is a normal form with the blocks `Q` and `R` exchanged" is correct (up to
    transposition of the blocks).
  - The Case 1 description is accurate.
- Differences item 5 (`:225–234`): the description of `Alt3Type` is accurate. Two sentences should be tightened
  (S3).
- "Not formalized" (`:243–264`):
  - The classification bullet and the "Lemma 3.4, Proposition 3.5, `M(4) ≤ 6`" bullet are accurate.
  - Proposition 3.3 is missing from the "Finite fields" bullet (S2).
  - `:65–67` is stale (S1).
- Build section (`:266–269`): 25 modules, 24 under `PaperIII/`. Accurate.
- `NOVELTY.md`: the one added bullet (`:14–15`) is accurate (wording nit N5).

#### 4. Build evidence (first clean build)

- `SOURCES.sha256`: `sha256sum -c` passes for all 26 files of `src/`, and there are no extra files.
- `RESULTS.txt` has 25 module lines, all `rc=0`, between `START` and `ALLDONE`. All 25 `.time` files report
  `Exit status: 0`.
- The build is from scratch into a fresh output directory, with `-DautoImplicit=false` and `--threads=1`. The order
  respects `DEPS.txt`: `Transpose` after `Blocks`; `Prop33` after `Transpose`, `NormalForm`, `Lemma41Three` and
  `LogGap`; `Main` after `Prop33`.
- The 24 `PaperIII_*.out` files are empty (0 bytes).
- `AxiomsCheck_PaperIIIAxioms.out` has exactly 61 lines. Each is `'PaperIII.<name>' depends on axioms: [...]`, and
  the names appear in the same order as in `PaperIIIAxioms.lean`.
  - 56 lines show `[propext, Classical.choice, Quot.sound]`.
  - 5 show `[propext, Quot.sound]`: `H12_strictMono`, `le_H12`, `H12_add_three_le`, `r0seq_le`,
    `defect_ge_of_threshold`.
  - The 10 new theorems all show `[propext, Classical.choice, Quot.sound]`.
- I grepped `src/` for `sorry`, `axiom`, `native_decide`, `set_option`, `admit`, `unsafe`, `implemented_by`,
  `extern`, `opaque`, `macro` and `#eval`, excluding the `#print axioms` lines. There were no matches.

#### 5. Wording of the two docs

- There are no absolute paths. The only path-like text is `logs/`, `PaperIII/…` and `AxiomsCheck/…`.
- There are no lane, agent, session or build-round names, and no infrastructure jargon. I checked by grep
  for home and path prefixes, round, lane, agent, session, host and build tags.
- The new Lean sources (`Prop33.lean`, `Transpose.lean`, the `Main.lean` edits) are equally clean.

### Verdict

**PASS after fixes.**
- There is no Must-Fix. Every Lean statement is faithful, the proofs are sound as far as reading allows, and the
  build and axiom record is clean.
- S1–S3 are docs-only edits to `FORMALIZATION.md` and need no rebuild. S1 matters most, because the
  current text says in one place that Proposition 3.3 is not formalized.
- N1 (the stale name in the `Transpose.lean` docstring) is a source change and can wait for the next source
  revision.

### Re-verification

Scope:
- Part 4 of `AUDIT_RESOLUTION.md`;
- the revised sources and docs;
- the final clean build (`logs/full/`).

Method: reading only, as before. This section is the only text added to this file.

Versions:
- `FORMALIZATION.md` sha256 `90b83dbb…8955`;
- `NOVELTY.md` `e0a72122…4f2f`;
- the stage-4 resolution (Part 4 of `AUDIT_RESOLUTION.md`, as then written): sha256 `cf00dbf5…c99b`.

**(a) The findings are resolved as claimed.**
- **S1.** The paragraph after "Supporting results" (`FORMALIZATION.md:70–75`) now says:
  - Proposition 3.3 is formalized from the classification (`ncrkBound_five`);
  - the three `_alt3` corollaries use it;
  - the classification itself, `r = 4`, Lemma 3.4 and Proposition 3.5 are not formalized.

  This is accurate and consistent with the table and "Not formalized".
- **S2.** The "Finite fields" bullet (`:257–258`) now lists Proposition 3.3.
- **S3.** Differences item 5 (`:234–246`) now says:
  - the encoding is *equivalent* to "`GL × GL`-equivalent to the full `Alt₃` in a `3 × 3` block";
  - `Alt3Classification K` is the "only if" direction of the statement the paper derives from the cited
    classification, and for algebraically closed `K` it follows from the cited result as in the paper;
  - `ncrkBound_five` is meant for `K = F̄`, and other infinite `K` go through Lemma 2.1.

  All three statements are accurate.
- **N1.** `Transpose.lean:10` now names `ncrk_map_tr` and `crk_map_tr`, which exist (`:107`, `:114`).
- **N2.** "Supporting results" (`:64–68`) lists `alt3_left_outer`, `bilin_vanish_of_generic` with `quad_vanish`,
  and `alt3Type_full`.
- **N3.** `alt3Type_full` (`Prop33.lean:168–187`) states non-vacuity correctly.
  - The space is `LinearMap.range (alt3Lin proj₀ proj₁ proj₂)`, i.e. `{Alt₃(v₀, v₁, v₂) : v ∈ K³}`. This is exactly
    the full 3-dimensional `Alt₃ ⊆ Mat₃(K)`.
  - The witnesses are `ι = π = 1` (rank 3 by `Matrix.rank_one`) and `u = A₀₁`, `s = −A₁₂`, `t = A₀₂`, via the new
    linear map `entryMap` (`:160–166`).
  - The proof checks two things:
    - linear independence on the space, by evaluating `g₀u + g₁s + g₂t = 0` at `Alt₃(eᵢ)` (`:176–185`);
    - `A = Alt₃(u A, s A, t A)` for every `A` in the range (`:186–187`).

    This matches my hand check in 1.2.
  - The lemma holds over every field; no `[Infinite K]` is needed.
  - It is listed in `Main.lean:56–57` and in the axiom check (`PaperIIIAxioms.lean:64`).
- **N4.** Note 14 (`:177`) says that `prop33_case2` needs only `Alt3Type Q(L)` and `ncrk R(L) ≥ 3`.
- **N5.** `NOVELTY.md:14–15` now says "taken as a named input (`Alt3Classification`)".
- **N6.** Table rows `:38` and `:53` add "(proved from the classification by `ncrkBound_five`)". `Main.lean:22–23`
  is unchanged. It was accurate as it stood, and N6 was optional.

One remaining wording nit, optional and not blocking: "The named input is consistent". The phrase appears in the
`alt3Type_full` docstring (`Prop33.lean:169`) and in Differences item 5 (`:246`).
- The lemma shows that the predicate `Alt3Type` is satisfied by the intended example. So the encoding is not
  unsatisfiable, which would otherwise make `Alt3Classification K` false at the full `Alt₃` space.
- It does not, and cannot without the cited classification, show that `Alt3Classification K` itself is true.
- More precise text would be: "Sanity check of the encoding: the full space `Alt₃` satisfies `Alt3Type`; the truth
  of `Alt3Classification K` for algebraically closed `K` rests on the cited classification."
- Similarly, "Supporting results" (`:68`) calls `Alt3Type` "the named input"; the named input is
  `Alt3Classification`, and `Alt3Type` is its conclusion.
- The docstring is a source change, so it can wait for a later source revision.

**(b) The source changes since the first clean build are only the claimed ones.**
- Comparing the source hashes of the first and the final clean builds: 22 of 26 hashes are unchanged,
  including `DEPS.txt`. Only `Transpose.lean`, `Prop33.lean`, `Main.lean` and `PaperIIIAxioms.lean` differ.
- For each of the four, I removed or restored exactly the claimed edit and recomputed the sha256. Each result equals
  the hash audited in the first clean build:
  - `Transpose.lean`: restoring the old line 10 gives `2bf187bb…`, so only the docstring line changed.
  - `Prop33.lean`: deleting lines 158–188 (`entryMap`, `entryMap_apply`, `alt3Type_full` and one blank line)
    gives `62780089…`, so nothing else changed.
  - `Main.lean`: restoring the old docstring line 56 in place of the new lines 56–57 gives `73b7ba5c…`, so this is
    a docstring-only change.
  - `PaperIIIAxioms.lean`: deleting the new last line `#print axioms PaperIII.alt3Type_full` gives `35bad65c…`.
- So every Lean statement audited above is byte-identical. The only new declarations are `entryMap`,
  `entryMap_apply` and `alt3Type_full`.

**(c) The final clean build (`logs/full/`).**
- All 26 files of `src/` match the source hashes of the final clean build, and there are no extra files.
- `RESULTS.txt` has 25 module lines, all `rc=0`, between `START` and `ALLDONE`. All 25 `.time` files report
  `Exit status: 0`. All 25 compile commands write into a fresh output directory.
- The 24 `PaperIII_*.out` files are empty.
- `AxiomsCheck_PaperIIIAxioms.out` has exactly 62 lines, with names in the same order as `PaperIIIAxioms.lean`.
  - 57 lines show `[propext, Classical.choice, Quot.sound]`.
  - The same 5 as before show `[propext, Quot.sound]`.
  - `alt3Type_full` shows `[propext, Classical.choice, Quot.sound]`.
- The grep of `src/` for `sorry`, `axiom`, `native_decide`, `set_option`, `admit`, `unsafe`, `implemented_by`,
  `extern`, `opaque`, `macro` and `#eval` (excluding `#print axioms`) has no matches.
- `FORMALIZATION.md:7` ("62 theorems") is correct.

**(d) Public wording.** I re-ran the grep on both revised docs and on the changed Lean files. It covered path
prefixes, round, lane, agent, session, generic references to the labs, host and build tags. There were no matches.

**Final verdict: PASS.**
- All Should-Fix items (S1–S3) and nits N1–N6 are resolved as claimed.
- `alt3Type_full` correctly shows that `Alt3Type` is satisfiable by the full `Alt₃`.
- The only source changes are the claimed docstring edits and one new sanity lemma.
- The final clean rebuild is 25/25 with 62 standard axiom lines.
- The remaining "consistent" wording nit is optional.
