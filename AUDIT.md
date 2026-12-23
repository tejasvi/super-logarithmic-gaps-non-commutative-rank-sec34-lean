# Independent audits: Lean formalization of Paper III, Sections 3–4 (part)

The record was built in thirteen stages, each audited independently by reading the Lean sources and the
documentation against the paper. The reports are reproduced below, in order:

- **Part 1 (stage 1):** Lemma 3.1 (1), Lemma 3.2, the arithmetic of Theorem 1.2, Lemma 4.1 (1)–(2), and the
  `δ_M` bounds of Theorem 1.3 (2).
- **Part 2 (stage 2):** spaces of linear maps, normal form, Lemma 3.1 (2), Lemma 4.1 (3), and Theorem 1.2 (1)–(2)
  for matrix spaces.
- **Part 3 (stage 3):** Lemma 4.2 and Theorem 1.2 (3) for matrix spaces (version 1 of this record).
- **Part 4 (stage 4):** Proposition 3.3 from the named classification input, transposition invariance, and the
  corresponding forms of Theorem 1.2 (version 2 of this record).
- **Part 5 (stage 5):** Proposition 3.5, case `r = 12`, from the same named input and `M(4) ≤ 6`.
- **Part 6 (stage 6):** Lemma 3.4 and Proposition 3.5, case `r = 8`.
- **Part 7 (stage 7):** `M(4) ≤ 6` from the named input, and the forms of Theorem 1.2 whose only input is the
  classification (version 3 of this record).
- **Part 8 (stage 8):** Theorem 1.2 (3) beyond its main display: the tower, `Δ(r)/log r → ∞` and the bound
  through `log₂*`.
- **Part 9 (stage 9):** the classification input itself, proved over every infinite field, and the results of
  Sections 3–4 over every infinite field with no named input (version 4 of this record, which contains
  stages 8–9).
- **Part 10 (stage 10):** Lemma 2.1 without `PR_F` (field invariance of the minimal compression size), and the
  bounds of Theorem 1.2 (1)–(3) for matrix spaces over every field, finite or infinite.
- **Part 11 (stage 11):** Theorem 1.2 (4), the bounds for order-3 slice rank over every field (version 5 of
  this record, which contains stages 10–11).
- **Part 12 (stage 12):** the lower bounds behind the exact table `M(0..8)` and the exact table itself, and
  Theorem 1.4 (1) with the upper bound of Theorem 1.4 (2), over every field (version 6).
- **Part 13 (stage 13, this release):** the audit of a draft of stage 13: Lemma 2.1 for every field extension,
  and the paper's `M(r)` and `Δ(r)` over all fields, with Theorem 1.2 (1)–(4) and the lower bounds of
  Theorem 1.3 (2) for them (version 7). The exact table for the paper's `M` was proved after that audit, in
  response to its Finding 3, and was not seen by it; the final check at the end of Part 13 covers it.

Each stage contains the previous one, and stage 13 is the released package. File and line references in
Parts 1–13 refer to the sources and documentation as they stood at that stage (in Part 13, the audited draft; its
final check refers to the package before the changes listed in the response to it); in particular `FORMALIZATION.md`
and `NOVELTY.md` there mean the versions audited at that stage. "The first", "second" and "final clean build"
refer to the builds of the stage being audited; only the logs of the final clean build of stage 13 are shipped, as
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
- the final clean build of that stage.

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

**(c) The final clean build of that stage.**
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

# Part 5 (stage 5)

### Independent audit: Lean formalization of Paper III, Proposition 3.5 case `r = 12` (stage-5 additions)

Scope:
- the stage 5 package: `src/`, with 25 modules under `PaperIII/`, `AxiomsCheck/PaperIIIAxioms.lean` and `DEPS.txt`;
- the logs of the one clean build in the package (`logs/`);
- the two docs, checked against `main.tex` of the paper.

Method: reading only. No Lean, lake or build was run, and no file in the package other than this one was written.

Versions audited:
- Sources: all 27 files of `src/` match the source hashes recorded with the clean build (`SOURCES.sha256`), and the
  tree holds exactly these 27 files. `src/DEPS.txt` is byte-identical to the copy in `logs/`.
- I compared the previously audited tree (stage 4) and the stage 5 tree file by file. 22 of the 24 stage 4 files under
  `PaperIII/` are byte-identical. The changes are exactly the expected ones:
  - one new file, `PaperIII/Prop35.lean` (576 lines, sha256 `be422a52…3d614d`);
  - `Prop33.lean`: the docstring of `alt3Type_full` (`:169–171`) only. No code changed;
  - `Main.lean`: one import (`:13`), one docstring bullet (`:62–69`) and one new theorem, `ncrk_superlog_cl`
    (`:119–126`);
  - `PaperIIIAxioms.lean`: 14 new `#print axioms` lines (`:65–78`);
  - `DEPS.txt`: a row for `Prop35` (depending on `Prop33`), and `Prop35` added to the `Main` row.
- `FORMALIZATION.md`: sha256 `0e4af374…1dd4`. `NOVELTY.md`: sha256 `d22e6e1e…a10f`.

References are `file:line` (Lean files under `src/PaperIII/`) and `main.tex:line`.

### Summary

The new statement matches the paper. Over an infinite field `K`, with `crk` the largest rank over `K` and `ncrk` the
minimal compression size over `K`:
- `ncrkBound_twelve : NcrkBound K 12 21` (`Prop35.lean:530`) is the case `r = 12` of Proposition 3.5
  (`main.tex:372–374`, proof `:393–397`): every matrix space with `crk = 12` has `ncrk ≤ 21`. Its only hypotheses
  are `Alt3Classification K` and `NcrkBound K 4 6`.
- Both inputs are legitimate:
  - `Alt3Classification K` is the input already audited for Proposition 3.3. It is used exactly at the two places
    where the paper's proof concludes that a space is `Alt₃` (`main.tex:395`, `:397`).
  - `M(4) ≤ 6` is the bound the paper takes from the earlier paper and the classification (`main.tex:321`).
  - The paper's proof of this case also uses `M(5) = 7` (Proposition 3.3), the citation `ncrk ≤ 22`, `M(6) = 10`
    implicitly, and `M(1)`, `M(2)`, `M(3)`. The Lean proof derives everything it needs from `M(4) ≤ 6`, the block
    step and `Δ ≥ 1`, all three of which are in the package. It does not use Proposition 3.3. I checked that this
    is enough (see 2.1).
- The proof follows the paper's two levels. The deviations are sound and are described correctly in note 15:
  - the second level is proved for every matrix space with `crk = 6` and `ncrk = 10` (`lcol_le_ten`);
  - the case analysis of minimal compressions of `R'` is done with a complement and a quotient, as in Lemma 4.1 (3).
- The four corollaries are the previously audited theorems with `h5 := ncrkBound_five hcl` and
  `h12 := ncrkBound_twelve hcl h4`, so they are faithful.
- No hypothesis makes a step trivial or vacuous.

The build and axiom record is clean:
- 26 modules, all with `rc=0` and `Exit status: 0`;
- every `.out` file is empty except the axiom output;
- all 76 axiom lines are standard;
- no `sorry`, `axiom`, `native_decide` or `set_option` in the sources.

Findings: there is no Must-Fix and no Should-Fix. The docs describe the code and the paper accurately and follow
the public wording rules. A few nits follow, all optional; two of them concern source docstrings.

### Must-Fix

None.

### Should-Fix

None.

### Nits

- **N1. "Not formalized", Lemma 3.4 bullet (`FORMALIZATION.md:306–307`).** The bullet reads
  "**Lemma 3.4** and the case `r = 8` of **Proposition 3.5** (`M(8) = 13`). It enters as a named base case".
  - The case `r = 8` of Proposition 3.5 is the upper bound `M(8) ≤ 13` (`main.tex:373`), and the named input is
    `NcrkBound K 8 13`. The equality also needs the lower-bound witness, which the next bullet lists separately.
  - "It" is singular after two items. Lemma 3.4 is not itself an input: it is used only inside the proof of the
    case `r = 8`.
  - Suggested text: "**Lemma 3.4** and the case `r = 8` of **Proposition 3.5** (`M(8) ≤ 13`). The case `r = 8`
    enters as a named base case, as does the bound `M(4) ≤ 6` from the earlier paper; Lemma 3.4 is used only in
    its proof." The phrase `M(8) = 13` is older than stage 5.
- **N2. Note 15, the `level2_comp` bullet (`FORMALIZATION.md:227–232`).** Two small precisions:
  - The cases `(3, 1)` and `(2, 2)` reduce to "full commutative rank" through `Δ ≥ 1` on `R̄`
    (`Prop35.lean:464`). With `ncrk R̄ = codim U ∈ {1, 2}`, `Δ ≥ 1` forces `crk R̄ = codim U`. When
    `crk R̄ < codim U`, the same bound forces `codim U = 3`. The paper says "force `crk(R'₂₁) = q'`" without
    detail, so the doc matches the paper, but half a sentence naming `Δ ≥ 1` would make the reduction visible.
  - `R̄` is defined on a complement `C` of `U` (`Prop35.lean:390–404`), as in note 8, and not on `K⁶/U`. The two
    are isomorphic, so this is cosmetic.
- **N3. Note 15, the `level2_kerR` bullet (`:223–225`).** The doc mirrors the paper's "`ncrk R' ≤ 2 + M(1) = 3`".
  The Lean step (`Prop35.lean:311–325`) covers every `e'' = 6 − d_{Q'} ≥ 2`, through
  `ncrk R' ≤ e'' + crk(P' R'ᵀ) = e'' + (3 − e'') = 3`. That is slightly more careful than the paper's "the
  symmetric `e' = 2` bound", which addresses only `e'' = 2` (the case `e'' ≥ 3` is just as easy). Optional.
- **N4. Differences item 3, second bullet (`:251–252`).** The list of results that assume `K` infinite omits
  Proposition 3.3 and the case `r = 12` of Proposition 3.5. "Not formalized → Finite fields" (`:301–302`) has them,
  so nothing is missing overall. The omission of Proposition 3.3 is older than stage 5.
- **N5. Source docstrings (a change needs a rebuild, so this can wait for the next source revision).**
  - `Main.lean:67` describes `lcol_three` as "images of a space of type `Alt₃`". That is `Alt3Type.mulVec_mem`.
    `lcol_three` is the classification-based statement for spaces of linear maps with `lcrk = 2` and `lncrk = 3`.
    The module docstring (`Prop35.lean:14–15`) and the formalization doc (`:78–80`) state this correctly.
  - The docstring of `proj_kerR` (`Prop35.lean:78–80`) reads as if it held for any given projection `P` with
    kernel `E`. The theorem asserts the existence of such a `P`, together with `φ` satisfying `φ B x = P (Q(B) x)`.
    The existential form is what is used, so this is harmless.
- **N6. Helper lemmas.** `colSpanQ_le_lcol` (named in note 15) and `ncrk_le_crk_of_crk_le_one` are not in
  "Supporting results". These two, `finrank_kerR_tr` and `Alt3Type.mulVec_mem` are not in the axiom check. Their
  axioms are covered transitively, through `ncrkBound_twelve` and `lcol_three`. Optional.

The nit N1 of the previous audit (stale declaration names in the `Transpose.lean` docstring) is resolved:
`Transpose.lean:10` names `ncrk_map_tr` and `crk_map_tr`. The new docstring of `alt3Type_full`
(`Prop33.lean:169–171`) calls it a sanity check of the encoding and says that the truth of `Alt3Classification K`
rests on the cited classification, as the previous audit suggested.

### Checks performed

#### 1. Faithfulness

**1.1 `ncrkBound_twelve` (`Prop35.lean:530–549`).**
- `NcrkBound K 12 21` unfolds (`Thm12One.lean:32–34`) to: for all `m n : Type` with `Fintype` and `DecidableEq`
  instances and every `L : Submodule K (Matrix m n K)`, `crk L = 12 → ncrk L ≤ 21`. This is the case `r = 12` of
  Proposition 3.5 and the `M(12) ≤ 21` part of Theorem 1.2 (1) (`main.tex:135`).
- The theorem sits in a section with `[Infinite K]` (`:516`). The paper's version holds over every field through
  Lemma 2.1 (`main.tex:377`). The docs state the restriction to infinite fields (`:301–302`) and that the theorem
  is meant for `K = F̄` (`:288–290`, with item 3).
- The conclusion is not weakened. `crk` and `ncrk` are the package's audited definitions (`Defs.lean:28–38`).

**1.2 The inputs.**
- `Alt3Classification K` (`Prop33.lean:154–156`) is unchanged since the previous audit, which checked that it is
  the "only if" half of the statement at `main.tex:321`. In `ncrkBound_twelve` it is used only at:
  - `level2_kerR` (`Prop35.lean:300`), for `P Q'` with `crk = 2` and `ncrk = 3`. This is the paper's "`Q̄'` is
    full `Alt₃` inside a 3-plane" (`main.tex:395`);
  - `level2_comp` through `lcol_three` (`Prop35.lean:471`), for `R̄` with `lcrk = 2` and `lncrk = 3`. This is the
    paper's "`R'₂₁` is `Alt₃` in a `3 × 3` block" (`main.tex:397`).

  The other occurrences of `hcl` only pass it on: `level2_colSpanQ` calls `level2_kerR` for the transposed space,
  and `level2_lcol`, `lcol_le_ten` and `ncrkBound_twelve` call these.
- `lcol_three` (`:250–265`) moves a space of linear maps to the matrix space `toMatSp X` (with `crk_toMatSp`,
  `ncrk_toMatSp`), applies the classification there, and moves the 3-dimensional subspace back through the basis
  equivalence. This is correct.
- `NcrkBound K 4 6` enters only through `spaceBound_two_three` (`:40–62`), that is `Δ(t) ≥ 2` for `t ≥ 3`. I
  checked the induction by hand. Write `t' = crk L'` for the block-step space, so `t' ≤ t/2`:
  - `t = 4` is `h4`;
  - for other `t ≥ 3` the block step gives `ncrk ≤ t + ncrk L'`;
  - `t' = 0` gives `ncrk ≤ t`;
  - `t' ∈ {1, 2}` gives `ncrk ≤ t + 2t' − 1`, which is at most `2t − 2` in every case (`t = 3` forces `t' ≤ 1`;
    `t = 5` gives `5 + 3`; `t ≥ 6` gives `t + 3`);
  - `t' ≥ 3` gives `ncrk ≤ t + 2t' − 2 ≤ 2t − 2` by induction.
- So `ncrkBound_twelve` uses, from outside the package, only the classification (in the form
  `Alt3Classification`) and `M(4) ≤ 6`. The paper attributes both to the cited works (`main.tex:321`). It does not
  use `NcrkBound K 8 13` or `ncrkBound_five` (checked: `ncrkBound_five` occurs in `Prop35.lean` only in the
  corollaries, `:555`, `:562`, `:570`).

**1.3 Corollaries.**
- `ncrk_le_H12_cl` (`:553–555`), `ncrk_le_two_mul_sub_three_cl` (`:559–562`), `ncrk_log_bound_cl` (`:566–570`)
  and `ncrk_superlog_cl` (`Main.lean:121–126`) apply `ncrk_le_H12_of`, `ncrk_le_two_mul_sub_three_of`,
  `ncrk_log_bound_all` and `ncrk_superlog`. The previous audits checked these four against Theorem 1.2 (1), the
  `Δ(r) ≥ 3` clause of (1), the display of (2) and the main display of (3) (`main.tex:135–155`).
- The only change is `h5 := ncrkBound_five hcl` and `h12 := ncrkBound_twelve hcl h4`. The remaining arguments are
  `hcl`, `h4` and `h8`, matching the table row (`FORMALIZATION.md:45`).
- The statements are word for word those of the `_alt3` versions (`Main.lean:112–117` for the super-logarithmic
  one), without `h12`.

**1.4 Vacuity.**
- `Alt3Classification K` and `NcrkBound K 4 6` both hold for algebraically closed `K` (by the cited results), so
  the hypotheses are jointly satisfiable and the theorem is not vacuous.
- The conclusion is a real bound: spaces with `crk = 12` exist, and the paper's table gives `M(12) ≥ 20`.
- The internal lemmas `level2_*` carry hypotheses (`r = 6`, `crk Q = crk R = 3`, `ncrk Q = ncrk R = 4`,
  `kerR L = ⊥`, `colSpanQ L = ⊤`). In the main proof they are all derived, not assumed. The main proof is by
  contradiction, so these lemmas are expected to apply to configurations that do not exist in the end.

#### 2. Proof structure

**2.1 First level (`ncrkBound_twelve`, `:530–549`).**
- `ncrk X ≤ 22` comes from `spaceBound_two_three` (`:532–534`), in place of the citation or the recursion
  (`main.tex:393`).
- Assuming `ncrk X ≥ 22`, a normal form `L` (`exists_normal_form`) has `ncrk L + 2 = 24`.
  `lemma41_part1_normal` with `D = 2`, `r₀ = 4` (`:538–541`) needs `3 ≤ 12` and `2·4 + 2 ≤ 13`, and gets
  `Δ(t) ≥ 2` for `t ≥ 4` from `sb4`. It returns `crk Q = crk R = 6` and `ncrk Q = ncrk R = 10`.
- By hand: `ncrk Q ≥ 10`, and `crk Q ≤ 5` would give `ncrk Q ≤ 2·5 − 2 = 8` (`t ≥ 4`) or `≤ 2t − 1 ≤ 5`
  (`t ≤ 3`). So `crk Q ≥ 6`, and likewise `crk R ≥ 6`. Together with `crk Q + crk R ≤ 12`, both equal 6, and
  `Δ(6) ≥ 2` gives `ncrk = 10`. So `M(5) ≤ 8` suffices where the paper uses `M(5) = 7`, as note 15 says.
- `lemma41_dQ` (`:542`; `2·4 + 2·2 = 12 ≤ 12`) gives `colSpanQ L = ⊤`, i.e. `d_Q = 12`. The paper's projection
  check `10 ≤ e + M(6 − e)` also survives with the weaker bounds: `1 + 8 < 10` and `2 + 6 < 10`. The paper also
  derives `d_R = 12`, which the end of its proof does not use. The Lean proof omits it, which is fine.
- `lcol_le_ten` applied to `Q(L)` (`:544`) bounds the span of the images of `Q(L)` by 10.
  `colSpanQ_le_lcol` (`:227–233`) gives `V_Q ≤` that span, so `12 ≤ 10`, a contradiction. This is the paper's
  final step, "`d_Q ≤ 6 + dim span{im R'} ≤ 10 < 12`".

**2.2 Second level, setup (`lcol_le_ten`, `:520–525`; `level2_lcol`, `:480–510`).**
- `lcol_le_ten` takes a normal form of `X`. `exists_normal_form` gives `finrank (lcol X) ≤ finrank (lcol L)`
  (`NormalForm.lean:98–102`), which is the needed direction. It then calls `level2_lcol` with `r = crk X = 6`.
- Stating the second level for every space with `crk = 6` and `ncrk = 10` is a faithful generalization: the
  paper's argument (`main.tex:395–397`) uses only `crk Q = 6` and `ncrk Q = 10`.
- `level2_lcol` derives `crk Q' = crk R' = 3` and `ncrk Q' = ncrk R' = 4`:
  - from Lemma 3.1 (2), `10 ≤ 6 + ncrk Q'`;
  - from `Δ ≥ 1`, `crk Q' ≥ 3`, because `crk Q' ≤ 2` gives `ncrk Q' ≤ 3`, and `crk Q' = 0` gives `ncrk Q' = 0`;
  - from `crk Q' + crk R' ≤ 6`, both crks equal 3;
  - from `Δ(3) ≥ 2`, `ncrk Q' ≤ 4`.

  This is the paper's "`M(2) = 3 < 4`", plus `M(3) = 4` for the equality.
- It then chains `level2_kerR`, `level2_colSpanQ`, `level2_comp` and `finrank_lcol_le`, giving `6 + 4`.

**2.3 `proj_kerR` (`:81–179`).** The statement gives `P` with `ker P = kerR L`, `φ` with `φ B x = P (Q(B) x)`,
`crk (φ L) + dim E = crk Q` and `ncrk Q ≤ dim E + ncrk (φ L)`. The proof:
- At a point `B` that is generic for `Q`, `R` and `φ` (`exists_common`), `R(B) Q(B) = 0` (`higher_id`) and
  `rank Q(B) + rank R(B) = r` (from `hQR`) give `im Q(B) = ker R(B) ⊇ E`.
- So `rank (P Q(B)) = rank Q(B) − dim E` (`finrank_map_add_of_ker_le`), and both ranks are the generic ones.
- A compression `(U, Y)` of `φ L` pulls back to the compression `(U, P⁻¹ Y)` of `Q(L)`, and
  `dim P⁻¹ Y ≤ dim Y + dim E`.

This is the paper's projection step (`main.tex:381`), with the hypothesis `crk Q + crk R = r` made explicit.

**2.4 `kerR_tr`, `finrank_kerR_tr` (`:183–223`).**
- For `Bᵀ`, the `R`-block is `Q(B)ᵀ` (`:195`, `:210`). So `⋂ ker Q(B)ᵀ` is the set of `v` orthogonal to every
  `im Q(B)`, which is `perp V_Q`. Both inclusions are proved.
- `finrank_perp` (`Transpose.lean:56`) gives `dim kerR(Lᵀ) + d_Q = r`.

**2.5 `level2_kerR` (`:275–328`), the paper's `d_{R'} = 6`.**
- `e := dim kerR L ≤ 2`, since `(kerR L, 0)` compresses `R(L)` and `ncrk R = 4` (`:281–291`). This is the paper's
  `e' ≤ 2`.
- `e = 2` (`:326–328`): `crk (P Q) = 1`, so `ncrk Q ≤ 2 + 1 = 3 < 4`.
- `e = 1` (`:297–325`):
  - `crk (P Q) = 2`; `ncrk (P Q) = 3`, from `4 ≤ 1 + ncrk (P Q)` and `Δ ≥ 1`;
  - so `P Q` is of type `Alt₃` (the classification), its images lie in some `W` with `dim W ≤ 3`, and
    `V_Q ≤ P⁻¹ W` gives `d_{Q'} ≤ 4`;
  - for `Lᵀ` (whose blocks are `Rᵀ`, `Qᵀ` by `map_blkQ_transpose`, `map_blkR_transpose`), `proj_kerR` and
    `finrank_kerR_tr` give `e'' = 6 − d_{Q'} ≥ 2`, `crk (P' Rᵀ) = 3 − e'' ≤ 1`, and
    `4 = ncrk R ≤ e'' + (3 − e'') = 3`.

  This is the paper's argument; see N3.
- `level2_colSpanQ` (`:331–344`) applies `level2_kerR` to `Lᵀ` and reads off `d_{Q'} = 6` from
  `finrank_kerR_tr`. This is correct.

**2.6 `level2_comp` (`:352–476`), the minimal compressions of `R'`.** Take a minimal compression `(U, Y)` of
`R(L)`, with `dim Y + codim U = 4`.
- `U = ⊤` (`:363–369`): the images lie in `Y`, with `dim Y = 4`. This is the paper's `(4, 0)`.
- `Y = 0` (`:370–383`): then `U ≤ kerR L = ⊥`, so `codim U = 6 ≠ 4`. This is the paper's `(0, 4)`.
- Otherwise, with a complement `C` of `U`, the proof uses:
  - `R̄ : C → K^m/Y` and `Q̄ = proj_C ∘ Q`, with `R̄ Q̄ = 0` (`:403–414`);
  - lifting compressions (`:416–443`), `lncrk R̄ ≥ codim U = dim C`, which is the paper's
    "`ncrk(R'₂₁) = q'`";
  - `Q̄ ≢ 0`, because otherwise `V_Q ≤ U ≠ ⊤` (`:445–457`);
  - `lcrk R̄ < dim C`, because otherwise, at a generic point, `rank Q̄ + rank R̄ ≤ dim C` contradicts
    `rank Q̄ ≥ 1` (`:465–469`).

  Then `Δ ≥ 1` on `R̄` (`:464`), with `1 ≤ dim Y`, forces `dim C = 3`, `lcrk R̄ = 2` and `lncrk R̄ = 3`. This
  covers the paper's `(3, 1)`, `(2, 2)` and `(1, 3)` with `crk R'₂₁ = 3`. `lcol_three` gives `W'` with
  `dim W' ≤ 3`, and the preimage of `W'` in `K^m` has dimension `≤ 3 + dim Y = 4` (`:471–476`). This is the
  paper's `(1, 3)` case.
- The paper's enumeration `(0,4), (1,3), (2,2), (3,1), (4,0)` is complete, and the Lean case split covers it.

**2.7 Soundness of the deviations.** Each deviation from the paper is sound, and note 15 describes each one:
- `ncrk ≤ 22` from `M(4) ≤ 6` instead of the citation;
- `Δ(t) ≥ 2` for `t ≥ 4` instead of `M(5) = 7`;
- only `d_Q = 12` at the first level;
- the second level for all spaces with `(crk, ncrk) = (6, 10)`, via a normal form;
- the complement-and-quotient form of the compression analysis.

The kernel checked every step, with standard axioms only (section 4).

#### 3. Docs accuracy

- **Header (`FORMALIZATION.md:7–10`).** "76 theorems listed in `PaperIII/Main.lean`" is correct:
  - the axiom check has 76 distinct `#print axioms` lines;
  - every name in it occurs in the `Main.lean` docstring or as a `Main.lean` theorem.
- **New table rows (`:43–45`)** match the code (names, files, inputs).
- **Updated rows (`:38`, `:56`).** These mark the case `r = 12` as proved from the classification and `r = 4`.
  This is accurate: the theorems themselves still take `h12`.
- **Supporting results (`:73–80`)** are accurate (N6).
- **The paragraph at `:82–89`** is accurate.
- **Note 15 (`:210–233`).** Every bullet matches the code, and every claimed difference from the paper is real and
  sound. In particular, "this proof does not use Proposition 3.3" is true (1.2). See N2 and N3 for two optional
  precisions.
- **Differences item 1 (`:237–240`).** The paper's `H` has base values at `r = 4, 5, 8` only (`main.tex:640`), so
  assuming `M ≤ H₁₂` does add exactly the case `r = 12` of Proposition 3.5. The parenthetical pointing to
  `ncrkBound_twelve` is correct.
- **Differences item 5 (`:288–290`).** The new bullet is correct: `hcl` is used at exactly the two places named
  (1.2), and the remark "meant for `K = F̄`" parallels the `ncrkBound_five` bullet.
- **Not formalized (`:301–307`).** The bullets are updated consistently: finite fields, the classification
  itself, and Lemma 3.4 with the case `r = 8`. See N1 for a wording precision.
- **Build (`:325–326`).** 26 modules, as built.
- **`NOVELTY.md:16–17`** describes the new result accurately (named input, `M(4) ≤ 6`, infinite fields). The
  rest of the file is unchanged.
- **`Main.lean:62–69`** is accurate, except for the `lcol_three` gloss (N5).

#### 4. Build evidence (`logs/`)

- The sources match the recorded hashes (27/27 OK), and the file set is exactly `src/`.
- `RESULTS.txt` has 26 module lines, all `rc=0`, followed by the closing line. The build order respects `DEPS.txt`:
  `Prop35` starts after `Prop33` ends, and `Main` starts after `Prop35` ends.
- Every `.time` file reports `Exit status: 0`. All 26 compile commands write into one fresh output directory. They
  pass only `-DElab.async=false`, `-DautoImplicit=false` and `-DrelaxedAutoImplicit=false`, none of which weakens
  checking.
- All 25 `PaperIII_*.out` files are empty. `AxiomsCheck_PaperIIIAxioms.out` has exactly 76 lines, each of the form
  `'PaperIII.…' depends on axioms: [propext, Classical.choice, Quot.sound]` or `[propext, Quot.sound]`. No line
  mentions `sorryAx` or any other axiom. The 14 new theorems all show the three standard axioms.
- A scan of `src/` for `sorry`, `admit`, `axiom` (outside `#print axioms`), `native_decide`, `set_option`,
  `implemented_by`, `extern`, `unsafe`, `opaque`, `macro`, `elab`, `run_cmd` and `#exit` found nothing.
- The raw `RESULTS.txt` and `.time` files contain absolute paths and a machine name. They should be shipped only in
  sanitized form. The two docs do not contain them.

#### 5. Wording of the two docs

I searched both docs for absolute path prefixes and user or directory names; for build-round, lane, agent, session
and team names; for the generic phrase about labs named in the brief; and for infrastructure jargon. Nothing was
found. Paths appear only as relative names (`src/…`, `PaperIII/…`, `logs/`).

### Verdict

**PASS.**
- There is no Must-Fix and no Should-Fix. `ncrkBound_twelve` states the case `r = 12` of Proposition 3.5 over an
  infinite field, from two legitimate named inputs. The proof follows the paper's two levels with sound and
  documented deviations, and it does not need Proposition 3.3. The build and axiom record is clean, and the docs
  are accurate.
- N1–N4 and N6 are optional doc edits and need no rebuild. N5 touches source docstrings and can wait for the next
  source revision.

### Re-verification

Scope: the doc-only edits made in response to N1–N4, recorded in Part 5 of `AUDIT_RESOLUTION.md`. Reading only, as before.
No Lean, lake or build was run, and no file other than this one was written.

Versions re-verified:
- `FORMALIZATION.md`: sha256 `49d0e4d1…df6d` (was `0e4af374…1dd4`).
- `NOVELTY.md`: unchanged (`d22e6e1e…a10f`).
- Part 5 of `AUDIT_RESOLUTION.md`: new.

**(a) The edits are accurate.** I diffed the edited doc against the stage 4 version and compared the result with the
stage-4-to-stage-5 diff audited above. The only new differences are the four edits below. Every other hunk is as audited.
- **N3, note 15, the `level2_kerR` bullet (`FORMALIZATION.md:223–227`).** The bullet now says that the
  transposed projection step gives `ncrk R' ≤ e'' + ncrk` of a space of commutative rank `3 − e''`, with
  `e'' = 6 − d_{Q'} ≥ 2`, hence at most `3`. It also says that this covers the paper's `e'' = 2` and also
  `e'' = 3`. This matches `Prop35.lean:311–325`:
  - `crk (P' Rᵀ) + e'' = 3` and `finrank_kerR_tr` give `e'' ∈ {2, 3}`;
  - `ncrk_le_crk_of_crk_le_one` gives `ncrk ≤ crk = 3 − e''`.
- **N2, note 15, the `level2_comp` bullet (`:229–235`).** The bullet now defines `R̄(B) : C → K^m/Y` on a
  complement `C` of `U`, as in the code (`Prop35.lean:390–404`). It also says that `Δ ≥ 1` forces full
  commutative rank of `R̄` when `codim U ≤ 2`, as at `Prop35.lean:464–471`. Both are accurate. One harmless
  looseness remains: "the map `R̄(B)` … has `ncrk = codim U`" means the space `R̄(L)` of these maps. This is not
  worth another edit.
- **N4, Differences item 3, bullet 2 (`:254–256`).** The bullet now includes Proposition 3.3 and the case `r = 12`
  of Proposition 3.5. Both are proved under `[Infinite K]` (`Prop33.lean`; `Prop35.lean:516`). This is accurate,
  and it is consistent with "Not formalized → Finite fields" (`:305–306`).
- **N1, "Not formalized", the case `r = 8` (`:310–312`).** The bullet now reads `M(8) ≤ 13`. It names the input
  `NcrkBound K 8 13`, and it says that Lemma 3.4 is used only in the proof of that case. This matches the paper:
  Lemma 3.4 (`main.tex:348`) is invoked only in the case `r = 8` (`main.tex:391`). It also matches the code, where
  `h8 : NcrkBound K 8 13` is an argument.
- **The resolution file** describes N1–N6 correctly. N5 is deferred to keep the sources identical to the built
  ones, and N6 is unchanged. Its claim that only the documentation changed is confirmed by (b).

**(b) The sources are unchanged.** All 27 files of `src/` still match the source hashes recorded with the clean
build (27/27 OK, no failures). The tree still holds exactly 27 files, and no file in `src/` is newer than the
recorded hash list. The build evidence of section 4 therefore still applies.

**(c) Wording.** I scanned Part 5 of `AUDIT_RESOLUTION.md`, the edited `FORMALIZATION.md` and `NOVELTY.md`
with the same checks as section 5: absolute path prefixes; user or directory names; build-round, lane, agent,
session and team names; the generic phrase about labs; and infrastructure jargon. Nothing was found.

**Verdict after re-verification: PASS.** There is still no Must-Fix and no Should-Fix. N1–N4 are resolved
accurately. N5 is deferred to the next source revision, and N6 is unchanged by choice; both are acceptable.

# Part 6 (stage 6)

### Independent audit: Lean formalization of Paper III, Lemma 3.4 and Proposition 3.5 case `r = 8` (stage-6 additions)

Scope:
- the stage 6 package: `src/`, with 27 modules under `PaperIII/`, `AxiomsCheck/PaperIIIAxioms.lean` and `DEPS.txt`;
- the logs of the one clean build in the package (`logs/`);
- the two docs, `FORMALIZATION.md` and `NOVELTY.md`, checked against `main.tex` of the paper.

Method: reading only. No Lean, lake or build was run, and no file in the package other than this one was written.

Versions audited:
- Sources: all 29 files of `src/` match the source hashes recorded with the clean build (`SOURCES.sha256`), and the
  tree holds exactly these 29 files. `src/DEPS.txt` is byte-identical to the copy in `logs/`.
- I compared the previously audited tree (stage 5) and the stage 6 tree file by file. The changes are exactly the expected
  ones, and nothing else differs:
  - two new files, `PaperIII/Lemma34.lean` (358 lines, sha256 `f4b6378a…8dd6c9`) and `PaperIII/Prop35Eight.lean`
    (476 lines, sha256 `1102f3c2…abb0a2`);
  - `Main.lean`: one import (`:14`), two docstring bullets (`:71–78`) and one new theorem, `ncrk_superlog_cls`
    (`:137–144`); nothing removed;
  - `PaperIIIAxioms.lean`: 14 new `#print axioms` lines (`:79–92`); nothing removed;
  - `DEPS.txt`: rows for `Lemma34` (depending on `Prop35`) and `Prop35Eight` (depending on `Lemma34`), and
    `Prop35Eight` added to the `Main` row.
  - The other 25 files under `PaperIII/` are byte-identical to stage 5.
- `FORMALIZATION.md`: sha256 `3c337b03…8cd5da`. `NOVELTY.md`: sha256 `762698b5…7b92f4`.

References are `file:line` (Lean files under `src/PaperIII/`) and `main.tex:line`.

### Summary

The new statements match the paper. Over an infinite field `K`, with `crk` the largest rank over `K` and `ncrk` the
minimal compression size over `K`:
- `ncrkBound_eight : NcrkBound K 8 13` (`Prop35Eight.lean:340`) is the case `r = 8` of Proposition 3.5
  (`main.tex:372–374`, proof `:379–391`): every matrix space with `crk = 8` has `ncrk ≤ 13`. Its only hypotheses
  are `Alt3Classification K` and `NcrkBound K 4 6`.
- `lemma34` (`Lemma34.lean:335`) states: every matrix space with 6 columns, `crk = 4` and `ncrk = 6`, and any
  number of rows, has images spanning at most 7 dimensions. This implies Lemma 3.4 (`main.tex:348–350`): with 8
  rows the images cannot span `K⁸`. `lemma34_lin` (`:344`) is the same statement for spaces of linear maps from a
  6-dimensional space, and it is the form used by `ncrkBound_eight`. Its only hypothesis besides the numbers is
  `Alt3Classification K`.
- Both inputs are legitimate:
  - `Alt3Classification K` is the input already audited for Propositions 3.3 and 3.5 (`r = 12`). `lemma34` uses it
    once, for `R(L)` when `ncrk R = 3` (`Lemma34.lean:130`). This is the paper's "Type 4". `ncrkBound_eight` uses
    it only through `lemma34_lin` (`Prop35Eight.lean:448`).
  - `M(4) ≤ 6` is the bound the paper takes from the earlier paper and the classification (`main.tex:321`). The
    paper's case `r = 8` uses it for `ncrk(Q) = ncrk(R) = 6` (`main.tex:379`). The Lean proof derives `M(2) ≤ 3`
    and `M(3) ≤ 4` from `Δ ≥ 1` and `spaceBound_two_three`. Both are in the package.
- Both proofs depart from the paper in places. Every departure is sound and is described correctly in notes 16–17:
  - Lemma 3.4, types `(1, 1)` and `(0, 2)`: the auxiliary space `M(B) : U → K^m × K⁴/U` replaces the paper's
    coordinates and its gcd of `2 × 2` minors. I checked this argument line by line (see 2.1).
  - Proposition 3.5, `r = 8`: one count (`top8_core`) replaces the paper's inspection of `p ∈ {0, …, 5}`. Its case
    `p = 3` then needs neither the classification nor Lemma 3.2.
- The four corollaries are the previously audited `_cl` theorems with `h8 := ncrkBound_eight hcl h4`, so they are
  faithful.
- No hypothesis makes a step trivial or vacuous.

The build and axiom record is clean:
- 28 modules, all with `rc=0` and `Exit status: 0`;
- every `.out` file is empty except the axiom output;
- all 90 axiom lines are standard;
- no `sorry`, `axiom`, `native_decide` or `set_option` in the sources.

Findings: there is no Must-Fix and no Should-Fix. The docs describe the code and the paper accurately and follow
the public wording rules. A few nits follow, all optional; some of them concern source docstrings.

### Must-Fix

None.

### Should-Fix

None.

### Nits

- **N1. What `top8_comp` states.**
  - Note 17 (`FORMALIZATION.md:274`) says "Every minimal compression of `R(L)` is `(6, 0)` (`top8_comp`)".
    `Main.lean:76` and the module docstring (`Prop35Eight.lean:13–14`) say the same.
  - The Lean statement of `top8_comp` (`Prop35Eight.lean:297–301`) is weaker. It gives a subspace `Y` with
    `dim Y ≤ 6` that contains every `R(B) v`. The proof takes one minimal compression and shows that it is
    `(6, 0)`.
  - The "every" form does follow from what is proved. `top8_core` excludes `U ≠ everything` with `Y ≠ 0`, and
    `kerR L = ⊥` excludes `Y = 0`. But no theorem states it. The docstring of `top8_comp` (`:295–296`) puts the
    precise form first.
  - Suggested wording for note 17: "the images of `R(L)` lie in a subspace of dimension at most 6 (`top8_comp`):
    a minimal compression with `Y = 0` contradicts `d_R = 8`, and one with `Y ≠ 0` and `U` not everything is
    excluded by `top8_core`".
- **N2. Note 16, the `M(L)` bullets (`FORMALIZATION.md:260–265`).** These are only about clarity:
  - "lifts to the compression of `L` consisting of the vectors whose first block lies in `U_M` and the vectors `w`
    with `(w₂, [w₁]) ∈ Y_M`" reads as one set. It is a pair, `U_X = {v : v₁ ∈ U_M}` and
    `Y_X = {w : (w₂, [w₁]) ∈ Y_M}` (`Lemma34.lean:291–293`).
  - Two facts make the pair a compression, and the note could name them: `S ≡ 0`, and `Q(L)` maps into `U`, so
    `[P(B) v₁ + Q(B) v₂] = [P(B) v₁]` (`:296–304`).
  - "so `ncrk M(L) ≤ dim U − 2`" uses `ncrk ≤ crk` for `crk ≤ 1`, which comes from `Δ ≥ 1` (`:279–283`).
- **N3. Note 17, the `d_R = 8` bullet (`FORMALIZATION.md:271–272`).** The note mirrors the paper's
  `e + M(4 − e) = 5`. The Lean step (`Prop35Eight.lean:77–81`) uses `Δ ≥ 1` for `crk = 2` (so `ncrk ≤ 3`) and
  `Δ(t) ≥ 2` for `t ≥ 3` for `crk = 3` (so `ncrk ≤ 4`). These are the values `M(2) ≤ 3` and `M(3) ≤ 4`. Half a
  sentence would make this visible. Optional.
- **N4. `NOVELTY.md:16–17`.** The bullet "Lemma 3.4 and Proposition 3.5 (…), over infinite fields, from the same
  named input and the bound `M(4) ≤ 6`" groups Lemma 3.4 with `M(4) ≤ 6`. `lemma34` takes only
  `Alt3Classification K`. Table row 46 and Differences item 5 of the formalization doc state this correctly.
  Optional.
- **N5. `F⁸` in a statement over `K`.** Table row 46 (`FORMALIZATION.md:46`), the module title
  (`Lemma34.lean:6`) and the docstring of `lemma34` (`:333–334`) say "images spanning `F⁸`". Elsewhere the docs
  write `K` for the field of the Lean statements (`K⁴/U`, `K^m/Y`). `K⁸` would be consistent. Cosmetic.
- **N6. Source docstrings.** A change needs a rebuild, so this can wait for the next source revision.
  - `Main.lean:76–77` says that Lemma 3.4 is applied "for the restriction of `Q(L)` to a complement of the common
    kernel". The code restricts to a complement `T` of `Y'^⊥` (`Prop35Eight.lean:379`). `Y'^⊥` lies inside the
    common kernel of the `Q(B)`. The two are in fact equal, by the count `6 ≤ ncrk Q ≤ dim (row span) ≤ dim Y' ≤ 6`,
    but no theorem proves this. Note 17 states the construction correctly ("a complement `T` of `Y'^⊥`").
  - `Main.lean:73`: "Tool:" is followed by two names.
  - The two docstring nits of the previous audit (its N5) are still open, although this package revises the
    sources:
    - `Main.lean:68` glosses `lcol_three` as "images of a space of type `Alt₃`", which describes
      `Alt3Type.mulVec_mem`;
    - the `proj_kerR` docstring (`Prop35.lean:78–80`) reads as universal in `P`, but the theorem is existential.

### Checks performed

#### 1. Faithfulness

**1.1 `ncrkBound_eight` (`Prop35Eight.lean:340–449`).**
- `NcrkBound K 8 13` unfolds (`Thm12One.lean:32–34`) to: for all `m n : Type` with `Fintype` and `DecidableEq`
  instances and every `L : Submodule K (Matrix m n K)`, `crk L = 8 → ncrk L ≤ 13`. This is the case `r = 8` of
  Proposition 3.5 (`main.tex:373`). Together with the lower-bound witness `X(2, 5) ⊕ Alt₃`, which is not
  formalized, it gives `M(8) = 13` in Theorem 1.2 (1) (`main.tex:135`).
- The theorem sits in a section with `[Infinite K]` (`:335`). The paper passes to `F̄` (`main.tex:377`), and its
  statement for every field goes through Lemma 2.1. The docs state the restriction to infinite fields
  (`FORMALIZATION.md:301`, `:356–357`). They also say that the theorem is meant for `K = F̄` (`:344–345`).
- `crk` and `ncrk` are the package's audited definitions (`Defs.lean:28–38`). They are unchanged.

**1.2 `lemma34`, `lemma34_lin`, `lemma34_core` (`Lemma34.lean:95–352`).**
- Paper (`main.tex:348–350`): over algebraically closed `k̄`, there is no `Q ⊆ Mat_{8×6}(k̄)` with `crk = 4`,
  `ncrk = 6` and `dim span{im X} = 8`.
- `lemma34` (`:335–337`) works for any row type `p`, with `card q = 6`, `crk X = 4` and `ncrk X = 6`. It concludes
  `finrank (lcol (toLinSp X)) ≤ 7`. Here `lcol` is the span of the images (`LinSpace.lean:49`) and `toLinSp` sends
  a matrix to its `mulVec` map. With `p = Fin 8` the images cannot span `K⁸`, so this is the paper's statement and
  slightly more (any number of rows). The paper's proof also gives the bound 7 for any number of rows.
- `lemma34_lin` (`:344–347`): `finrank V = 6`, `lcrk X = 4`, `lncrk X = 6` imply `finrank (lcol X) ≤ 7`. This is
  the same statement in basis-free form. It goes through `toMatSp`, with `crk_toMatSp` and `ncrk_toMatSp`, and the
  inclusion `lcol_le_map_lcol` from stage 5.
- `lemma34_core` (`:95–97`) is the normal-form version: `diag(I₄, 0) ∈ L`, `crk L = 4`, `ncrk L = 6`, at most 2
  columns outside the first block. `lemma34` reaches it through `exists_normal_form'` (`:69–84`), which also
  records `crk X + a = card q`, so `a = 2`. It also records `finrank lcol X ≤ finrank lcol L`, which is the
  direction needed.
- The hypotheses are satisfiable: `Alt₃ ⊕ Alt₃` in independent variables is `6 × 6` with `crk = 4`, `ncrk = 6`
  and images spanning 6 dimensions. So `lemma34` is not vacuous.

**1.3 The inputs.**
- `Alt3Classification K` (`Prop33.lean:154–156`) is unchanged. It says that every matrix space over `K` with
  `crk = 2` and `ncrk = 3` is `Alt3Type`. The earlier audits checked it against `main.tex:321`, with the sanity
  check `alt3Type_full`.
- What the paper's proofs use, compared with the Lean inputs:
  - Lemma 3.4 (`main.tex:352–370`): Lemma 3.1, `M(1) = 1`, and the four types of the cited classification
    (`main.tex:356`).
    - In Lean, `ncrk R = 3` invokes `Alt3Classification K` (`Lemma34.lean:130`), which is Type 4.
    - When `ncrk R = 2`, the three types `(2, 0)`, `(1, 1)`, `(0, 2)` are the three shapes of a compression of
      size 2. They come from `exists_min_comp` (`:134`) with no input, as note 16 and Differences item 5 say.
    - `M(1) = 1` is replaced by `Δ ≥ 1` (`spaceBound_one`, proved in the package).
  - Proposition 3.5, `r = 8` (`main.tex:379–391`): Lemma 3.1, `M(1)`, `M(2)`, `M(3)` and `M(4) = 6` (for
    `ncrk(Q) = ncrk(R) = 6`), Lemma 3.2 and the classification (case `p = 3`), and Lemma 3.4.
    - The Lean proof takes `NcrkBound K 4 6` and derives `SpaceBound K 2 3` from it (`spaceBound_two_three`,
      audited in stage 5). It uses `Δ ≥ 1`, `higher_id` and `lemma34_lin`.
    - It does not use Lemma 3.2.
- Neither input is vacuous: for algebraically closed `K` both hold, by the cited classification and the earlier
  paper. This is the setting in which the docs say the theorems are meant.

**1.4 Corollaries.**
- `ncrk_le_H12_cls` (`Prop35Eight.lean:453–455`), `ncrk_le_two_mul_sub_three_cls` (`:459–463`),
  `ncrk_log_bound_cls` (`:467–470`) and `ncrk_superlog_cls` (`Main.lean:139–144`) have word for word the
  statements of the audited `ncrk_le_H12_cl`, `ncrk_le_two_mul_sub_three_cl`, `ncrk_log_bound_cl`
  (`Prop35.lean:553–570`) and `ncrk_superlog_cl` (`Main.lean:130–135`), minus the hypothesis
  `h8 : NcrkBound K 8 13`.
- Their proofs pass `ncrkBound_eight hcl h4` in its place, so they are faithful to Theorem 1.2 (1)–(3), as before.

**1.5 Vacuity.**
- No hypothesis of the main theorems makes a step trivial.
- `top8_core` concludes `False`. That is by design: it is the exclusion step, and `top8_comp` uses it only on a
  compression that is actually given.
- The `top8_*` lemmas take `sb : SpaceBound K 2 3` as an argument. `ncrkBound_eight` supplies it from `h4`
  (`:342`).

#### 2. Soundness and structure

The kernel has checked the proofs (section 4). Here I checked the mathematics and that the code does what notes
16–17 say.

**2.1 `lemma34_core`.**
- *Numbers (`:101–126`).*
  - Lemma 3.1 (2) gives `ncrk L ≤ 4 + ncrk Q`, `ncrk L ≤ 4 + ncrk R` and `crk Q + crk R ≤ 4`.
  - `ncrk Q ≤ card n ≤ 2`, so `ncrk Q = 2`. `Δ ≥ 1` (`ncrk ≤ 2 crk − 1` for `crk ≥ 1`) forces `crk Q = 2`.
  - Then `crk R ≤ 2` and `ncrk R ≥ 2`, so `crk R = 2` and `ncrk R ∈ {2, 3}`.
- *`ncrk R = 3` (`:129–132`).* `Alt3Type.mulVec_mem` puts the images of `R(L)` in some `W` with `dim W ≤ 3`.
  `finrank_lcol_le` then bounds the span of the images of `L` by `4 + 3`.
- *`ncrk R = 2`.* Take a minimal compression `(U, Y)` of `R(L)`, with `dim Y + codim U = 2`.
  - If `U` is everything (`:140–147`), the images of `R` lie in `Y`, so the span is at most `4 + 2`.
  - Otherwise `codim U ∈ {1, 2}`.
- *`R̄` has full commutative rank (`:159–227`).* `C` is a complement of `U`, and `R̄(B) : C → K^m/Y`,
  `c ↦ [R(B) c]`.
  - A compression `(U₃, Y₃)` of `R̄` lifts to `(U ⊕ U₃, mkQ⁻¹ Y₃)` for `R`, of size `dim Y + ncrk R̄`. Hence
    `codim U ≤ ncrk R̄ ≤ dim C = codim U`.
  - With `ncrk R̄ = dim C ∈ {1, 2}`, `Δ ≥ 1` gives `crk R̄ = dim C`. So `R̄(B)` is injective at a generic `B`.
- *`Q(L)` maps into `U` (`:229–236`).*
  - `R̄ Q̄ ≡ 0`, where `Q̄ = proj_C ∘ Q`. This follows from `R Q ≡ 0` and `R(U) ⊆ Y`.
  - At a common generic point, `rank Q̄ + rank R̄ ≤ dim C`, so `crk Q̄ = 0` and `Q̄ ≡ 0` on `L`.
- *`M(B)` (`:238–256`).* `M(B) u = (R(B) u, [P(B) u]) ∈ K^m × K⁴/U` for `u ∈ U`. For `x ∈ K^n`:
  - `R(B) Q(B) x = 0` by `R Q ≡ 0`;
  - `R̄(B) proj_C(P(B) Q(B) x) = [R(B) P(B) Q(B) x] = 0` by `R P Q ≡ 0`. Where `R̄(B)` is injective,
    `P(B) Q(B) x ∈ U`, so its class is `0`.
  - Both identities come from `higher_id` with `k = 0, 1` (`:149–157`).
- *Rank count (`:258–278`).* `exists_generic_lin3` gives a `B` with `rank Q(B) = 2`, `rank R̄(B) = dim C` and
  `rank M(B) = crk M(L)`. The image of `Q(B)` is a 2-dimensional subspace of `U` inside `ker M(B)`, so
  `crk M(L) + 2 ≤ dim U ≤ 3`. Then `ncrk M(L) ≤ crk M(L)` by `Δ ≥ 1` or `crk = 0` (`:279–283`).
- *Lifting (`:285–329`).*
  - For a minimal compression `(U_M, Y_M)` of `M(L)`, put `U_X = {v : v₁ ∈ U_M}` and `Y_X = Φ⁻¹(Y_M)`, with
    `Φ(w) = (w₂, [w₁])`.
  - For `v ∈ U_X`, `S ≡ 0` gives `B v = (P v₁ + Q v₂, R v₁)`, and `Q v₂ ∈ U`. So `Φ(B v) = M(B) v₁ ∈ Y_M`.
  - `codim U_X = 4 − dim U_M` and `dim Y_X ≤ dim Y_M + dim U` (since `ker Φ ≅ U`). Hence
    `ncrk L ≤ 4 + ncrk M(L) ≤ 4 + dim U − 2 ≤ 5 < 6`.
- *Comparison with the paper.* The argument is sound, and it covers both of the paper's types `(1, 1)` and
  `(0, 2)`:
  - for `(0, 2)`, `dim U = 2`, so `M ≡ 0` and the compression has size 4, as in the paper;
  - for `(1, 1)`, `dim U = 3`, and the size is at most 5. The paper gets 4, 5 or 5 in its subcases
    `d₀ = 2, 1, 0`.
  - Note 16 describes this correctly (with the clarity nit N2).

**2.2 `top8_kerR` (`Prop35Eight.lean:54–81`).**
- `(kerR L, 0)` is a compression of `R(L)`, so `6 ≤ 8 − e` and `e ≤ 2` (`:61–71`).
- `proj_kerR` (audited in stage 5) gives a space `φ(L)` with `crk = 4 − e` and `ncrk Q ≤ e + ncrk φ(L)`.
  - For `e = 2`, `Δ ≥ 1` gives `ncrk φ ≤ 3`, so `6 ≤ 5`.
  - For `e = 1`, `SpaceBound K 2 3` gives `ncrk φ ≤ 4`, so `6 ≤ 5`.
  - This is the paper's step `main.tex:381`.
- `top8_colSpanQ` (`:84–97`) applies `top8_kerR` to the transpose, with the four block identities swapped and
  `finrank_kerR_tr`. This is the same pattern as the audited `level2_colSpanQ`.

**2.3 `top8_core` (`:104–292`).** Here `(U, Y)` is a compression of `R(L)` of size 6 with `U` not everything and
`dim Y ≥ 1`, so `q := codim U ∈ [1, 5]`.
- *`R̄`, `Q̄` (`:121–176`).* These are as in 2.1. `ncrk R̄ = q`, and `R̄ Q̄ ≡ 0`.
- *`crk Q̄ ≥ 1` (`:178–190`).* Otherwise `V_Q ≤ U`. With `d_Q = 8` this forces `U` to be everything.
- *`p₁ = 0` (`:197–239`).* This is the step of `lemma41_part3_core`.
  - Take a minimal compression `(U₁, Y₁)` of `Q̄`. If `dim Y₁ ≥ 1`, the restrictions `Q₁₂ : U₁ → Y₁` and
    `R₂₁ = R̄|_{Y₁}` both have `ncrk ≥ dim Y₁` (`lncrk_map_le_of_factor`), and `R₂₁ Q₁₂ ≡ 0`.
  - `Δ ≥ 1` on each, together with `rank Q₁₂ + rank R₂₁ ≤ dim Y₁` at a generic point, gives
    `2 dim Y₁ + 2 ≤ 2 dim Y₁`, a contradiction.
- *`Q₃₂` and the triangular bound (`:241–263`).*
  - With `Y₁ = 0`, `Q(U₁) ⊆ U`, and `Q₃₂ = Q|_{U₁} : U₁ → U`.
  - A compression of `Q₃₂` is a compression of `Q`, so `ncrk Q ≤ ncrk Q₃₂ + (dim K^n − dim U₁)`, and the last
    term is `ncrk Q̄` (`:267–268`).
  - `rank_proj_add_rank_le` gives `crk Q̄ + crk Q₃₂ ≤ crk Q = 4`.
- *Final count (`:271–292`).*
  - `crk Q̄ + crk R̄ ≤ q ≤ 5`, with `ncrk R̄ = q`.
    - If `crk R̄ ≤ 2`, `Δ ≥ 1` gives `q ≤ 3` and `crk Q̄ ≤ (q − 1)/2 ≤ 1`.
    - If `crk R̄ ≥ 3`, `Δ(t) ≥ 2` gives `crk Q̄ ≤ (q − 2)/2 ≤ 1`.
  - So `crk Q̄ = 1` and `ncrk Q̄ ≤ 1`. Also `crk Q₃₂ ≤ 3`, so `ncrk Q₃₂ ≤ 4`.
  - Then `6 = ncrk Q ≤ 1 + 4`, a contradiction.
- This is sound. It uses only `Δ ≥ 1`, `SpaceBound K 2 3` and `R Q ≡ 0`: no classification and no Lemma 3.2. It
  covers the paper's cases `p = 1, …, 5`. The paper's case `p = 0` (`Y = 0`) is handled in `top8_comp`.

**2.4 `top8_comp` (`:297–329`).** Take a minimal compression `(U, Y)` of size 6.
- If `U` is everything, `Y` has dimension 6 and contains every `R(B) v`.
- If `Y = 0`, then `U ≤ kerR L = ⊥`, so the size is 8, a contradiction.
- Otherwise `top8_core` applies.
- This is correct. See N1 for how the docs phrase it.

**2.5 `ncrkBound_eight` and `Q₀` (`:340–449`).**
- *Setup.* `ncrk X ≤ 14` comes from `SpaceBound K 2 3` at `crk = 8`, and the contrapositive hypothesis makes it 14
  (`:342–344`). After a normal form, `lemma41_part1_normal` with `D = 2`, `r₀ = 3` gives `crk Q = crk R = 4` and
  `ncrk Q = ncrk R = 6` (`:347–350`). Its side conditions `14 + 2 = 16`, `3 ≤ 8` and `8 ≤ 9` hold.
- *Transpose.* `top8_comp` on the transpose gives `Y'` with `dim Y' ≤ 6` containing every `Q(B)ᵀ e_j`, that is,
  every row of `Q(B)`. Hence `Q(B) x = 0` for `x ∈ Y'^⊥` (`:368–377`).
- *`Q₀`.* `T` is a complement of `Y'^⊥`, with `dim T = dim Y'` (`finrank_perp`), and `Q₀(B) = Q(B)|_T`.
  - Since `Q(B) x = Q₀(B)(π_T x)`, `Q₀(B)` and `Q(B)` have the same image for every `B`. So `crk Q₀ = 4`
    (`lcrk_map_eq_of_range`), and `lcol Q₀ ⊇ V_Q = K⁸` (`:438–446`).
  - A compression `(U₀, Y₀)` of `Q₀` gives the compression `(U₀ ⊕ Y'^⊥, Y₀)` of `Q`, of the same size. So
    `6 = ncrk Q ≤ ncrk Q₀ ≤ dim T ≤ 6` (`:411–435`).
- *Conclusion.* `lemma34_lin` with `finrank T = 6` gives `lcol Q₀ ≤ 7`, which contradicts `8 ≤ lcol Q₀`.
- This matches the paper's "deleting zero columns after a column basis change" (`main.tex:391`) and note 17.

**2.6 Helpers.**
- `exists_generic_lin3` (`Lemma34.lean:38–66`) combines three rank conditions through `exists_common`, as the
  audited `exists_generic_lin2` combines two.
- `lcrk_map_eq_of_range` (`Prop35Eight.lean:34–44`) compares the ranks at the two maximizers.
- The two new files define no `def`, `instance`, `notation` or `attribute`. They add theorems only.

**2.7 Soundness of the deviations.** Each deviation is sound, and notes 16–17 describe each one. This holds for:
- the `M(B)` argument;
- the single count in `top8_core` in place of `p ∈ {0, …, 5}`;
- the use of `Δ ≥ 1` and `Δ(t) ≥ 2` in place of `M(1)`, `M(2)`, `M(3)`;
- the bound `ncrk ≤ 14` followed by Lemma 4.1 (1), in place of the paper's direct use of `M(3)` and `M(4)`;
- `Q₀` as a restriction to a complement, in place of deleting zero columns.

#### 3. Docs accuracy

- **Table** (`FORMALIZATION.md:46–48`).
  - The rows for Lemma 3.4, Proposition 3.5 `r = 8` and the `_cls` corollaries name the right theorems, files and
    inputs.
  - Rows 38 and 59 now say that `r = 8` is proved by `ncrkBound_eight` from the classification and `r = 4`. This
    is correct.
  - Rows 42, 45, 50 and 60 still list `r = 8` as an argument. That is correct for those theorems, which take it as
    an argument.
- **Supporting results** (`:84–88`). The descriptions of `exists_generic_lin3`, `exists_normal_form'` and
  `lcrk_map_eq_of_range` match their statements.
- **Paragraph `:90–99`.**
  - It is correct: the `_cls` corollaries take only `Alt3Classification K` and `NcrkBound K 4 6`.
  - "Of the proofs of those base cases, … Lemma 3.4 …" is acceptable, since Lemma 3.4 is part of the proof of the
    case `r = 8`.
- **Note 16** (`:248–267`). Accurate in every step; see 2.1 and N2.
- **Note 17** (`:268–283`). Accurate; see 2.2–2.5, and N1 and N3. The claim that case `p = 3` needs neither the
  classification nor Lemma 3.2 is right: `top8_core` has no classification argument.
- **Differences item 3** (`:299–315`). Lemma 3.4 and Proposition 3.5 are now in the list of results that assume
  `K` infinite. This is correct.
- **Differences item 5** (`:342–345`). Accurate:
  - `lemma34` uses the classification once (`Lemma34.lean:130`);
  - the types `(2, 0)`, `(1, 1)`, `(0, 2)` need no input;
  - `ncrkBound_eight` uses the classification only through Lemma 3.4 (`Prop35Eight.lean:448` is the only use of
    `hcl` there).
- **"Not formalized"** (`:354–362`).
  - It now lists only the classification and `M(4) ≤ 6` as unformalized inputs. This is correct.
  - The table of exact values `M(0..8)`, which needs the lower-bound witnesses, is still listed.
- **Header and Build** (`:7–10`, `:380–381`).
  - "90 theorems listed in `PaperIII/Main.lean`" is correct. The axiom file has 90 distinct `#print axioms`
    lines, and every name in it appears in the docstring of `Main.lean`.
  - "28 modules: 27 under `PaperIII/`" matches the tree and `RESULTS.txt`.
- **`NOVELTY.md`.** The only change from stage 5 is lines 16–17 (see N4). The rest is unchanged and still
  accurate.

#### 4. Build evidence (`logs/`)

- `sha256sum -c` of `SOURCES.sha256` against `src/` reports all 29 files OK. The tree has no other files.
- `RESULTS.txt` has 28 module lines, all `rc=0`, followed by the closing line. The build order respects
  `DEPS.txt`: `Lemma34` starts when `Prop35` ends, `Prop35Eight` when `Lemma34` ends, and `Main` when
  `Prop35Eight` ends.
- All 28 `.time` files report `Exit status: 0`.
  - All compile commands write into one fresh output directory.
  - They pass only `-DElab.async=false`, `-DautoImplicit=false` and `-DrelaxedAutoImplicit=false`, none of which
    weakens checking.
  - The toolchain is Lean 4.35.0.
- All 27 `PaperIII_*.out` files are empty. `AxiomsCheck_PaperIIIAxioms.out` has exactly 90 lines. Each has the
  form `'PaperIII.…' depends on axioms: [propext, Classical.choice, Quot.sound]` or `[propext, Quot.sound]`; five
  arithmetic lemmas show the latter. No line mentions `sorryAx` or any other axiom. The 14 new theorems all show
  the three standard axioms.
- A scan of `src/` found none of the following outside `#print axioms`: `sorry`, `admit`, `axiom`,
  `native_decide`, `set_option`, `implemented_by`, `extern`, `unsafe`, `opaque`, `macro`, `elab`, `run_cmd`,
  `#exit`, `ofReduceBool`.
- The raw `RESULTS.txt` and `.time` files contain absolute paths and a machine name. As in the previous package,
  they should ship only in sanitized form. The two docs do not contain them.

#### 5. Wording of the two docs

I searched both docs for the following:
- absolute path prefixes, and user or directory names;
- build-round, lane, agent, session and team names;
- the generic phrase about labs named in the brief;
- infrastructure jargon.

Nothing was found. Paths appear only as relative names (`src/…`, `PaperIII/…`, `logs/`). The new docstrings in
`Lemma34.lean`, `Prop35Eight.lean` and `Main.lean` are also free of such terms.

### Verdict

**PASS.**

- `ncrkBound_eight` is the paper's case `r = 8` of Proposition 3.5.
- `lemma34` and `lemma34_lin` imply the paper's Lemma 3.4.
- The two inputs, `Alt3Classification K` and `M(4) ≤ 6`, are legitimate.
- The deviations from the paper are sound and correctly documented.
- The build record is clean.
- The nits N1–N6 are optional. N6 concerns source docstrings and can wait for the next source revision.

### Re-verification

Scope: the resolution note Part 6 of `AUDIT_RESOLUTION.md`, the docstring-only source revision, the logs of the new clean
build, and the edited `FORMALIZATION.md` and `NOVELTY.md`. Reading only, as before; nothing in the
package was changed except that this section was appended.

Versions re-verified:
- Sources: all 29 files of `src/` match the source hashes recorded with the new clean build, and the tree holds
  exactly these 29 files. `src/DEPS.txt` is byte-identical to the copy in the new logs.
- `FORMALIZATION.md`: sha256 `66958e7a…cd69a8`. `NOVELTY.md`: sha256 `3d24b70f…3c6acf`.
  Part 6 of `AUDIT_RESOLUTION.md`: sha256 `925be139…b5aa8a`.

**(b) The source changes are docstring-only.**
- I compared the current `src/` with a copy of the sources of the first clean build. That copy matches all 29
  hashes recorded with the first build, so it is exactly the audited tree.
- 25 of the 29 files are byte-identical. In the hash lists of the two builds, only the four expected files changed:
  `Lemma34.lean`, `Main.lean`, `Prop35.lean` and `Prop35Eight.lean`.
- Every changed line lies inside a `/-! … -/` module docstring or a `/-- … -/` declaration docstring:
  - `Lemma34.lean:6` (module docstring, `:5–25`) and `:334` (the docstring of `lemma34`): `F⁸` became `K⁸`.
  - `Main.lean:68–69`, `:74` and `:77–80`, all inside the module docstring (`:16–84`).
  - `Prop35.lean:78–80`: the docstring of `proj_kerR`. Its statement (`:81–88`) is unchanged.
  - `Prop35Eight.lean:13–17` (module docstring, `:5–22`) and `:296–297` (the docstring of `top8_comp`).
- No declaration header, statement, proof term, tactic or import changed.
- A rescan of `src/` for `sorry`, `admit`, `axiom` (outside `#print axioms`), `native_decide`, `set_option`,
  `implemented_by`, `extern`, `unsafe`, `opaque`, `macro`, `elab`, `run_cmd`, `#exit` and `ofReduceBool` found
  nothing.

**(a) The edits are accurate and resolve N1–N6.**
- **N1, resolved.** Note 17 (`FORMALIZATION.md:277–279`) now argues "every minimal compression is
  `(6, 0)`" from `d_R = 8` and `top8_core`, and says that `top8_comp` states the consequence used. The same
  wording appears in:
  - the module docstring (`Prop35Eight.lean:13–15`);
  - the docstring of `top8_comp` (`:296–297`);
  - `Main.lean:77–78`.
  All three match the Lean statements.
- **N2, resolved.** Note 16 (`:263–268`) now:
  - writes the lift as the pair `U_X = {v : v₁ ∈ U_M}`, `Y_X = {w : (w₂, [w₁]) ∈ Y_M}`;
  - names `S ≡ 0` and "`Q(L)` maps into `U`";
  - spells out `B v = (P(B) v₁ + Q(B) v₂, R(B) v₁)` and `(w₂, [w₁]) = M(B) v₁`;
  - adds the step `ncrk M(L) ≤ crk M(L)`.
  This matches `Lemma34.lean:279–329`. See R1 for a leftover duplicate clause.
- **N3, resolved.** Note 17 (`:273–276`) now says that Lean uses `Δ ≥ 1` and `Δ(3) ≥ 2` where the paper uses
  `M(2) = 3` and `M(3) = 4`. This matches `Prop35Eight.lean:77–81`.
- **N4, resolved.** `NOVELTY.md:16–18` now lists Lemma 3.4 from the named input alone, and Proposition 3.5 from
  the named input and `M(4) ≤ 6`.
- **N5, resolved.** `K⁸` replaces `F⁸` in:
  - table row 46;
  - `Lemma34.lean:6` and `:334`.
  `F⁸` no longer appears in the docs or the sources. `F̄`, for the algebraic closure, is unrelated and correctly
  kept.
- **N6, resolved.**
  - `Main.lean:77–80` now says that, for the transpose, `top8_comp` gives a subspace of codimension at most 6 on
    which every `Q(B)` vanishes, and that Lemma 3.4 is applied to the restriction of `Q(L)` to a complement of
    it. That is the construction at `Prop35Eight.lean:368–448`, since `codim Y'^⊥ = dim Y' ≤ 6`. See R2 for a
    word-order point.
  - `Main.lean:74` reads "Tools:".
  - The `lcol_three` gloss (`Main.lean:68–69`) now matches its statement (`Prop35.lean:250–253`): from the
    classification, the images of a space of linear maps with `lcrk = 2` and `lncrk = 3` span at most 3
    dimensions.
  - The `proj_kerR` docstring (`Prop35.lean:78–80`) is now existential: there are a linear map `P` with kernel `E`
    and `φ` with `φ B = P Q(B)` such that the two conclusions hold. This matches the statement. Calling `P` a
    linear map rather than a projection is also more accurate, since the statement asks only for `ker P = E`.
  - The module docstring of `Prop35Eight.lean` (`:17`) says "codimension at most `6`".
- The resolution note describes these changes correctly, and its build summary matches the new logs.

**(c) Build evidence of the new clean build (`logs/`).**
- `RESULTS.txt` has 28 module lines, all `rc=0`, followed by the closing line. The build order respects `DEPS.txt`:
  `Lemma34` starts when `Prop35` ends, `Prop35Eight` when `Lemma34` ends, `Main` when `Prop35Eight` ends, and the
  axiom check last.
- All 28 `.time` files report `Exit status: 0`, with Lean 4.35.0 and only the flags `-DElab.async=false`,
  `-DautoImplicit=false` and `-DrelaxedAutoImplicit=false`.
- All 27 `PaperIII_*.out` files are empty. `AxiomsCheck_PaperIIIAxioms.out` has 90 lines and is byte-identical to
  the first build's axiom output:
  - 85 lines are `[propext, Classical.choice, Quot.sound]`;
  - five are `[propext, Quot.sound]`;
  - nothing else appears.
- A precision on section 4, which said that the compile commands "write into one fresh output directory". The
  directory named in the commands is new for each build, but its build tree is shared with earlier builds, and it
  is also the place where Mathlib is found. This does not weaken the record:
  - every one of the 28 package modules is recompiled in each build, in dependency order;
  - `DEPS.txt` matches the `import` lines of all 28 source files exactly (I checked every file);
  - so every package import resolves to an `.olean` written earlier in the same build, and no older package
    `.olean` can be read.
  This holds for both builds.
- As before, the raw `RESULTS.txt` and `.time` files contain absolute paths and a machine name, and they should
  ship only in sanitized form.

**(d) Wording.**
- I scanned the following with the same checks as section 5:
  - the edited `FORMALIZATION.md` and `NOVELTY.md`;
  - Part 6 of `AUDIT_RESOLUTION.md`;
  - every changed docstring line.
- The checks were: absolute path prefixes; user or directory names; build-round, lane, agent, session and team
  names; the generic phrase about labs; and infrastructure jargon. Nothing was found.

**New nits (optional, cosmetic).**
- **R1. Duplicate clause in note 16.** "so `ncrk M(L) ≤ dim U − 2`" now ends both the `M(B)` bullet
  (`FORMALIZATION.md:262`) and the new bullet below it (`:263`). Dropping the clause from `:262` would
  leave each step stated once.
- **R2. Word order in `Main.lean:78–79`.** "then, for the transpose, Lemma 3.4 for the restriction of `Q(L)` …" can
  be read as applying Lemma 3.4 to the transpose. It is `top8_comp` that is applied to the transpose; Lemma 3.4 is
  applied to `Q₀`. A possible wording: "then `top8_comp` for the transpose, and Lemma 3.4 for the restriction of
  `Q(L)` to …". This is a source docstring, so it can wait for a later revision.

**Verdict after re-verification: PASS.**
- There is still no Must-Fix and no Should-Fix.
- N1–N6 are resolved, including the two docstring nits carried over from the previous audit.
- The source revision is docstring-only.
- The new clean build is complete, and its axiom record is identical to the first build's.
- R1 and R2 are optional.

# Part 7 (stage 7)

### Independent audit: Lean formalization of Paper III, the base case `M(4) ≤ 6` (stage-7 additions)

Scope:
- the package sources `src/`: 28 modules under `PaperIII/`, `AxiomsCheck/PaperIIIAxioms.lean` and `DEPS.txt`;
- the logs of the clean from-scratch build in `logs/`;
- the two docs, `FORMALIZATION.md` and `NOVELTY.md`, checked against the code and against `main.tex`
  of the paper.

Method: reading only. No Lean, lake or build was run. No file in the package other than this report was written.

References are `file:line`. Lean files are under `src/PaperIII/` unless stated otherwise. `main.tex:line` refers to
the paper.

Versions audited:
- `PaperIII/MFour.lean`: 183 lines, sha256 `f7056415…fc014575`.
- `FORMALIZATION.md`: sha256 `2c2ac988…7ec060`. `NOVELTY.md`: sha256 `c4dc482b…dc310e`.
- All 30 files of `src/` match the hashes recorded with the clean build (`logs/…/SOURCES.sha256`), and `src/` holds
  exactly these 30 files.

### Summary

The new statements are faithful, and the new argument is sound. Over an infinite field `K`, with `crk` the largest
rank over `K` and `ncrk` the minimal compression size over `K`:
- `ncrkBound_four : NcrkBound K 4 6` (`MFour.lean:136`) states `M(4) ≤ 6`: every matrix space with `crk = 4` has
  `ncrk ≤ 6`. Its only hypothesis is `Alt3Classification K`, the named input already audited for Propositions 3.3
  and 3.5 and for Lemma 3.4. The paper takes this bound from the earlier paper and the cited classification
  (`main.tex:321`, `:137`, `:411`).
- `alt3_blocks_false` (`MFour.lean:35–132`) is, line for line, the proof of `prop33_case1` (`Prop33.lean:240–338`).
  The only changes are:
  - `Fin 5` is replaced by `Fin r`, and `crk L = 5` by `crk L = r`;
  - a new hypothesis `hr : r ≤ 5`;
  - one comment.

  `hr` is used once, in the `omega` that proves `T ≠ 0` (`:67`). There, `im ι` has dimension 3 and `ker π'` has
  dimension `r − 3`, so `3 ≤ r − 3` contradicts `r ≤ 5`. No other step depends on `r`. So the theorem is a correct
  generalization of `prop33_case1` from `r = 5` to every `r ≤ 5`.
- The four `_classif` corollaries apply the previously audited `_cls` theorems to `h4 := ncrkBound_four hcl`.
  Their only input is `Alt3Classification K`, and they state Theorem 1.2 (1), the bound `Δ(r) ≥ 3` for `r ≥ 7`,
  the explicit bound of Theorem 1.2 (2) and the main display of Theorem 1.2 (3) for matrix spaces over an infinite
  field.
- No hypothesis makes a step trivial or vacuous. `hr` is necessary for the argument; see 2.2.

The source changes are exactly the expected ones:
- the new file `MFour.lean`;
- in `Main.lean`: one import, the docstring word-order fix, one new docstring bullet and one new theorem;
- six new lines in `PaperIIIAxioms.lean`;
- two changes in `DEPS.txt`.

The build record is clean:
- 29 modules, all `rc=0` and `Exit status: 0`;
- every `.out` file is empty except the axiom output;
- all 96 axiom lines are standard;
- the sources contain no `sorry`, `axiom`, `native_decide`, `set_option` or similar.

The docs describe the code and the paper accurately and follow the public wording rules.

Findings: no Must-Fix and no Should-Fix. Five optional nits follow.

### Must-Fix

None.

### Should-Fix

None.

### Nits

- **N1. `NOVELTY.md:6–7` against `:19–20`.**
  - The list is introduced as results that "appear in the paper itself …, which proves them by hand".
  - The new item, the bound `M(4) ≤ 6`, is not proved in the paper. The paper cites it (`main.tex:321`, `:411`).
  - The item itself says so ("which the paper takes from the earlier paper"), so no reader is misled. But the
    lead-in and the item disagree.
  - A possible fix: put the item after the list, e.g. "The bound `M(4) ≤ 6`, which the paper takes from the earlier
    paper, is also derived here over infinite fields from the same named input."
- **N2. "Meant for `K = F̄`" (`FORMALIZATION.md:363–364`).**
  - The bullets of Differences item 5 on `ncrkBound_five`, `ncrkBound_twelve` and `ncrkBound_eight` each say that
    the theorem is meant for `K = F̄` (`:352`, `:358`, `:362`). The new bullet on `ncrkBound_four` does not.
  - Adding "Like `ncrkBound_five`, it is meant for `K = F̄`" would keep the item uniform.
  - In the same spirit, item 3 (`:321`) calls the base cases of Theorem 1.2 (1) "results of the paper". For `r = 4`
    the paper states the value in Theorem 1.2 (1) (`main.tex:137`) but cites its proof. This wording is acceptable
    as it stands.
- **N3. "`ncrk = 7`" against "`ncrk ≥ 7`".**
  - Note 18 (`FORMALIZATION.md:295`), `Main.lean:84` and the module docstring (`MFour.lean:15–16`) phrase
    the contradiction hypothesis as `ncrk = 7`.
  - The proof assumes `¬ ncrk X ≤ 6` and works with `7 ≤ ncrk L` (`MFour.lean:138–140`). It never needs the upper
    bound 7.
  - Note 18 adds "(the largest value allowed by `Δ ≥ 1`)", which is correct, so the text is accurate. Writing
    "`ncrk ≥ 7`" would match the proof more closely. Cosmetic. The two source docstrings can wait for a later
    source revision.
- **N4. Duplicated proof.**
  - `alt3_blocks_false` repeats the roughly 100-line proof of `prop33_case1` instead of `prop33_case1` being
    derived from it as the case `r = 5`.
  - This is deliberate: note 18 says that `prop33_case1` is unchanged, which keeps the previously audited
    `Prop33.lean` byte-identical. A later revision could move `alt3_blocks_false` into `Prop33.lean` and derive
    `prop33_case1` from it. Optional.
- **N5. Raw logs.**
  - As in earlier packages, the raw `RESULTS.txt` (first line) and the `.time` files contain absolute paths and a
    machine name.
  - The log directory also holds an extra list of checksums of the files transferred for the build. It is not part
    of the build evidence. Its 30 source entries agree with `SOURCES.sha256`.
  - Only sanitized logs should ship, without that list.

### Checks performed

#### 1. Changes against the previously audited package

- The previous package's `src/` matches all hashes of its final clean build. So the comparison is against the
  audited tree.
- The two trees were compared file by file (`diff -r`) and through their build hash lists. Exactly four entries
  differ:
  - **`PaperIII/MFour.lean`** — new.
  - **`PaperIII/Main.lean`**:
    - `:15`: `public import PaperIII.MFour`;
    - `:79–80`: the docstring word-order fix. It now reads "then `top8_comp` for the transpose, and Lemma 3.4 for
      the restriction of `Q(L)` to a complement of a subspace of codimension at most `6` …", as expected;
    - `:83–87`: a new docstring bullet;
    - `:154–161`: the new theorem `ncrk_superlog_classif`.

    Nothing else in the file changed, and nothing was removed.
  - **`AxiomsCheck/PaperIIIAxioms.lean`** — six new `#print axioms` lines (`:93–98`), for `alt3_blocks_false`,
    `ncrkBound_four` and the four `_classif` theorems. Nothing was removed.
  - **`DEPS.txt`** — a new row `PaperIII/MFour.lean PaperIII/Prop35Eight.lean` (`:18`), and `PaperIII/MFour.lean`
    appended to the `Main` row (`:28`).
- The other 26 files, including `Prop33.lean`, are byte-identical.
- The imports agree with `DEPS.txt`: `MFour.lean:3` imports only `PaperIII.Prop35Eight`, and `Main.lean` imports
  `PaperIII.MFour`.

#### 2. Faithfulness and soundness

**2.1 `ncrkBound_four` (`MFour.lean:136–161`).**
- **Statement.** `NcrkBound K 4 6` unfolds (`Thm12One.lean:32–34`) to: for all `m n : Type` with `Fintype` and
  `DecidableEq` instances and every `L : Submodule K (Matrix m n K)`, `crk L = 4 → ncrk L ≤ 6`.
  - Section variables: `{K} [Field K] [Infinite K]` (`MFour.lean:29`). The unused `m n` variables are not part of
    the statement. The explicit hypothesis is only `hcl : Alt3Classification K`.
  - `crk` and `ncrk` are the audited definitions (`Defs.lean:28–38`), unchanged.
  - The statement is `M(4) ≤ 6` (`main.tex:137`, `H₁₂(4) = 6` at `:138`) over an infinite field. Through Lemma 2.1
    (formalized separately) the case `K = F̄` gives the paper's bound for every field.
- **Proof, step by step.**
  1. `exists_normal_form X` (`NormalForm.lean:98`) gives `L ∋ diag(I_{crk X}, 0)` with `crk L = crk X = 4` and
     `ncrk L = ncrk X ≥ 7`.
  2. Lemma 3.1 (2): `crk Q + crk R ≤ 4` (`crk_blkQ_add_crk_blkR_le`, `Lemma41Two.lean:74`), `ncrk L ≤ 4 + ncrk Q`
     and `ncrk L ≤ 4 + ncrk R` (`Blocks.lean:139`, `:161`). Hence `ncrk Q, ncrk R ≥ 3`.
  3. `crk Q = 0` would give `ncrk Q = 0` (`ncrk_eq_zero_of_crk_eq_zero`), contradicting step 2. So `crk Q ≥ 1`, and
     likewise `crk R ≥ 1`.
  4. `Δ ≥ 1` (`spaceBound_one`, `NormalForm.lean:158`) gives `ncrk ≤ 2 crk − 1` for both blocks, so
     `crk Q, crk R ≥ 2`. With `crk Q + crk R ≤ 4`, both equal 2, and then `ncrk Q = ncrk R = 3`.
  5. `hcl` makes both blocks `Alt3Type` (`:159–160`).
  6. `alt3_blocks_false L hA hcrk (by omega)` closes the proof, with `r = crk X = 4 ≤ 5`.

  This is exactly the argument stated in the task. It is the opening of `ncrkBound_five` (`Prop33.lean:659–689`)
  with 5 and 8 replaced by 4 and 7, where only the case `(2, 2)` survives.
- **No circularity.** None of the lemmas used takes `NcrkBound K 4 6`:
  - `spaceBound_one` comes from `ncrk ≤ 2r − s₂(r)`, by an induction without base cases;
  - the Lean signature shows `hcl` as the only hypothesis.

**2.2 `alt3_blocks_false` against `prop33_case1`.**
- I diffed `Prop33.lean:238–338` against `MFour.lean:32–132`. The differences are only those listed in the
  Summary: the header (`Fin r`, `crk L = r`, `hr : r ≤ 5`), the docstring and one comment.
- `hr` is used once, in the `omega` at `:67`. Its premises are:
  - `h1`: `finrank (range ι) ≤ finrank (ker π')`;
  - `h2`: `finrank (range ι) = 3`;
  - `h3`, after `finrank_fin_fun`: `finrank (range π') + finrank (ker π') = r`;
  - `h4`: `finrank (range π') = 3`.

  These give `3 ≤ r − 3`, which contradicts `r ≤ 5`. Here `ι : Matrix (Fin r) (Fin 3) K` comes from `Q(L)` and
  `π' : Matrix (Fin 3) (Fin r) K` from `R(L)`, so the dimensions are right.
- The rest of the argument never uses the size of the first block:
  - `R Q ≡ 0` from `higher_id` at `k = 0`;
  - cancelling the injective `ι'` and the surjective `π`;
  - the column syzygy of `Alt₃` (Lemma 3.2);
  - the dual points `B₁, B₂`;
  - the span count `≤ 2 < 3`.

  `higher_id` (`HigherId.lean:211–214`) needs only `diag(I_r, 0) ∈ L` and `crk L = r`, for any `r`.
- Mathematically:
  - For `r ≤ 5`, a 3-dimensional `im ι ⊆ K^r` cannot lie in the `(r − 3)`-dimensional `ker π'`, so `T = π' ι ≠ 0`.
  - The rest is note 14's argument.
  - For `r ≥ 6`, `T = 0` is possible. This is consistent with `M(6) = 10` (`main.tex:321`).

  The hypothesis `r ≤ 5` is therefore necessary, and not decorative. For `r ≤ 2`, `Alt3Type (L.map blkQ)` cannot
  hold (`ι` would have rank 3 with at most 2 rows), so the theorem holds trivially there. This is harmless, since
  it is used only at `r = 4`.
- `prop33_case1` follows from `alt3_blocks_false` at `r = 5`, so the new theorem is a true generalization.

**2.3 The corollaries.**
- `ncrk_le_H12_classif` (`MFour.lean:165`) is `ncrk_le_H12_cls hcl (ncrkBound_four hcl)`. It states
  `∀ r, NcrkBound K r (H12 r)`, i.e. `M(r) ≤ H₁₂(r)` (`main.tex:140–142`).
- `ncrk_le_two_mul_sub_three_classif` (`:170–173`) states `7 ≤ crk L → ncrk L + 3 ≤ 2 crk L`, i.e. `Δ(r) ≥ 3` for
  `r ≥ 7` (`main.tex:144`).
- `ncrk_log_bound_classif` (`:176–179`) states
  `1 ≤ crk X → ncrk X + (⌊log₂ crk X⌋ / 3 + 1 + 1_{crk X ≥ 7}) ≤ 2 crk X`. This is the displayed bound of
  Theorem 1.2 (2) (`main.tex:150`), since `⌊⌊x⌋/3⌋ = ⌊x/3⌋`.
- `ncrk_superlog_classif` (`Main.lean:157–161`) states the main display of Theorem 1.2 (3) (`main.tex:153`) for
  `crk X ≥ R_κ`.
- Each is the previously audited `_cls` theorem (`Prop35Eight.lean:454–472`, `Main.lean:148–153`) with
  `h4 := ncrkBound_four hcl`. The statements are otherwise identical, so they are faithful, and their only input is
  `Alt3Classification K`.

**2.4 The named input.**
- `Alt3Classification K` (`Prop33.lean:154–156`) and `Alt3Type` (`:146–150`) are unchanged.
  - `Alt3Classification K` says that every matrix space over `K` with `crk = 2` and `ncrk = 3` is `Alt3Type`.
  - This is the "only if" direction of the equivalence that the paper derives from the cited classification
    (`main.tex:321`).
- It is satisfiable, and true for algebraically closed `K` by the cited classification. The encoding has the sanity
  check `alt3Type_full`.
- `ncrkBound_four` uses it twice, once for each block. Both are the paper's "Type 4", full `Alt₃`.
- As for the earlier theorems that take this input, the results are vacuous for any field where the named input fails.
  The docs say that the classification is not formalized (`FORMALIZATION.md:103–104`, `:378–381`).

#### 3. Docs

- **Table rows.**
  - Rows 38 and 61: the base case `r = 4` now reads "earlier paper; proved from the classification by
    `ncrkBound_four`". Correct. In row 38 the theorem is over any field, and the parenthesis applies to infinite
    fields, the same pattern as for `r = 5, 8, 12`.
  - Row 49 (`ncrkBound_four`, `alt3_blocks_false`, input `Alt3Classification K`) is correct.
  - Row 50 (the four `_classif` theorems, with their files, input `Alt3Classification K`) is correct.
  - Rows 43–48 still list "the base case `r = 4`" among the inputs of `ncrkBound_twelve`, `ncrkBound_eight`,
    `spaceBound_two_three` and the `_cl`/`_cls` corollaries. This remains accurate, since those theorems take `h4`
    as an argument.
- **Paragraph after "Supporting results"** (`:92–104`). Accurate. The `_cls` corollaries use Proposition 3.3 and
  both cases of Proposition 3.5. `ncrkBound_four` derives `r = 4`. The `_classif` corollaries use all four base
  cases, and their only input is the unformalized classification.
- **Note 18** (`:293–300`). Accurate:
  - it describes the proof of 2.1 correctly, including the role of `Δ ≥ 1` and `crk Q + crk R ≤ 4`;
  - it correctly says that `alt3_blocks_false` is the argument of `prop33_case1` (note 14, case `(2, 2)`) for
    every `r ≤ 5`, with `dim ker π' = r − 3 ≤ 2`;
  - it correctly says that `prop33_case1` is unchanged, which agrees with the byte-identical `Prop33.lean`;
  - see N3 for "`ncrk = 7`".
- **Differences, item 5** (`:363–364`). Correct: `ncrkBound_four` applies `hcl` to both `Q(L)` and `R(L)`, as
  `ncrkBound_five` does in its case `(2, 2)` (`Prop33.lean:687–689`). See N2.
- **"Not formalized"** (`:373–381`). Correct: `M(4) ≤ 6` is now listed among the results over infinite fields only,
  and among the results proved from the classification. The separate entry for `M(4) ≤ 6` as an unformalized input
  was removed.
- **Counts.**
  - "96 theorems" (`:7`) matches the 96 `#print axioms` lines.
  - "29 modules: 28 under `PaperIII/`" (`:399`) matches `src/` and `RESULTS.txt`.
  - The six new names appear in the `Main.lean` docstring (`:83–87`).
- **`NOVELTY.md`** (`:17–20`).
  - Proposition 3.5 now lists `M(4) ≤ 6` as its other input, without attributing it to the earlier paper there.
  - The new item correctly says that the paper takes the bound from the earlier paper, and that it is derived here
    over infinite fields from the named input.
  - The paper does not claim a proof of it. See N1 for the lead-in.
- **Source docstrings.** The `MFour.lean` module docstring (`:5–21`) and the docstrings at `:33–34`, `:134–135`,
  `:163–164`, `:168–169`, `:175` and `Main.lean:155–156` match the statements.

#### 4. Build evidence (`logs/`)

- **Sources.** `sha256sum -c` on `SOURCES.sha256` gives OK for all 30 files, and `src/` has no other file.
  `src/DEPS.txt` is byte-identical to the copy in `logs/`.
- **`RESULTS.txt`.**
  - 29 module lines, all `rc=0`, followed by the closing line.
  - The order respects `DEPS.txt`: `MFour` starts when `Prop35Eight` ends, `Main` when `MFour` ends, and the axiom
    check comes last.
- **`.time` files.**
  - All 29 report `Exit status: 0`.
  - All use Lean 4.35.0 with the same command line: `-DElab.async=false -DautoImplicit=false
    -DrelaxedAutoImplicit=false --threads=1`, an output path and the file. No option weakens checking.
- **`.out` files.**
  - All 28 `PaperIII_*.out` files are empty.
  - `AxiomsCheck_PaperIIIAxioms.out` has exactly 96 lines, one per `#print axioms`: 91 are
    `[propext, Classical.choice, Quot.sound]` and 5 are `[propext, Quot.sound]`. Nothing else appears.
  - Its first 90 lines are byte-identical to the previous package's final axiom output. The six new theorems all
    show `[propext, Classical.choice, Quot.sound]`.
- **Forbidden constructs.** A scan of `src/` for `sorry`, `admit`, `axiom` (outside `#print axioms`),
  `native_decide`, `set_option`, `unsafe`, `implemented_by`, `extern`, `opaque`, `macro`, `elab`, `syntax`,
  `run_cmd`, `#eval` and `ofReduceBool` found nothing.
  - The only `attribute [instance]` is the previously audited one in `Generic.lean:147`.
  - `MFour.lean` has no attributes or options besides `@[expose] public section`.

#### 5. Public wording of the docs

`FORMALIZATION.md`, `NOVELTY.md` and the new or changed docstrings were scanned for:
- absolute path prefixes, user names and directory names;
- internal names of work streams, build runs or tools;
- the generic phrase about labs;
- infrastructure jargon (machine names and the words listed in the brief).

Nothing was found. Paths in the docs are relative (`PaperIII/…`, `AxiomsCheck/…`, `logs/`). See N5 for the raw logs,
which are not docs.

### Verdict

**PASS.**
- `ncrkBound_four` states `M(4) ≤ 6` over an infinite field from `Alt3Classification K` alone, and its proof is
  sound.
- `alt3_blocks_false` is a correct generalization of `prop33_case1` to every `r ≤ 5`. The bound `r ≤ 5` is used
  exactly where the dimension count needs it.
- The four corollaries are faithful, and their only input is the classification.
- The source changes are exactly the expected ones.
- The build and axiom record is complete and clean.
- The docs are accurate and follow the wording rules.
- N1–N5 are optional.

### Re-verification

Scope: the documentation edits for N1–N3 described in Part 7 of `AUDIT_RESOLUTION.md`, the source hashes, and the
wording. Method: reading only, as before. Nothing in the package was changed except this appended section.

Versions re-verified: `FORMALIZATION.md` sha256 `938667ed…ca329a5`; `NOVELTY.md` sha256
`3649d933…7cbda4`.

**(a) The edits are accurate.**
- I diffed both docs against the previous package's docs and compared the result with the diff taken during the
  audit. The only new changes are the three edits below. Nothing else in either doc changed.
- **N1, resolved.** `NOVELTY.md:6–7` now reads "which proves them by hand, except the bound `M(4) ≤ 6`, which
  the paper cites from the earlier paper". This is accurate: the paper states `M(4) = 6` after the cited
  classification and cites the earlier paper for exactness up to `r = 8` (`main.tex:321`, `:411`). The list item
  at `:19–20` repeats the attribution. That is redundant, but consistent.
- **N2, resolved.** Differences item 5 (`FORMALIZATION.md:364–365`) now ends "Like the other base cases,
  it is meant for `K = F̄`." This matches the bullets on `ncrkBound_five`, `ncrkBound_twelve` and
  `ncrkBound_eight` (`:352`, `:358`, `:362`).
- **N3, resolved in the docs.** Note 18 (`:295–296`) now reads "`ncrk ≥ 7` (so `ncrk = 7`, the largest value
  allowed by `Δ ≥ 1`)". This matches the proof, which assumes `¬ ncrk X ≤ 6` and works with `7 ≤ ncrk L`
  (`MFour.lean:138–140`). The parenthesis is correct, since `Δ ≥ 1` gives `ncrk ≤ 7` at `crk = 4`.
  - The two source docstrings (`Main.lean:84`, `MFour.lean:15`) still say "`ncrk = 7`". The resolution note leaves
    them unchanged on purpose. I agree that they are correct as written.
  - Cosmetic: the edit leaves the short line "Lemma 3.1 (2) gives" (`:296`). It renders as one paragraph.
- N4 (no change) and N5 (only sanitized logs ship, without the checksum list) are handled as the resolution note
  says.
  - The packaged logs themselves are not in this directory, so I could not check the second point here.
  - `logs/` also holds a log of an earlier, superseded build start. Like the other raw logs, it contains a machine
    name and should not ship.

**(b) The sources are unchanged.**
- `sha256sum -c` against `logs/…/SOURCES.sha256` gives OK for all 30 files.
- `src/` still holds exactly 30 files.
- So the audited clean build, its axiom record and every source finding above still apply.

**(c) Wording.**
- I scanned `FORMALIZATION.md`, `NOVELTY.md` and Part 7 of `AUDIT_RESOLUTION.md` with the checks of
  section 5. Nothing was found: no absolute paths or user names, no internal names, no generic phrase about labs
  and no infrastructure jargon.

**Verdict after re-verification: PASS.** There is still no Must-Fix and no Should-Fix. N1–N3 are resolved in the
docs, the sources are byte-identical to the audited clean build, and the wording is clean.

# Part 8 (stage 8)

### Independent audit: Lean formalization of Paper III, Theorem 1.2 (3) beyond its main display (stage-8 additions)

Scope:
- the package sources `src/`: 29 modules under `PaperIII/`, `AxiomsCheck/PaperIIIAxioms.lean` and `DEPS.txt`;
- the logs of the clean from-scratch build in `logs/`;
- the two docs, `FORMALIZATION.md` and `NOVELTY.md`, checked against the code and against `main.tex`
  of the paper.

Method: reading only. No Lean, lake or build was run. No file in the package other than this report was written.

References are `file:line`. Lean files are under `src/PaperIII/` unless stated otherwise. `main.tex:line` refers to
the paper.

Versions audited:
- `PaperIII/TowerBounds.lean`: 247 lines, sha256 `a16d735e…dd2ddffa5207`.
- `FORMALIZATION.md`: sha256 `99b72225…a2d09e90b79a`. `NOVELTY.md`: sha256 `f42d07cb…bc0a15efbd69`.
- All 31 files of `src/` match the hashes recorded with the clean build (`logs/…/SOURCES.sha256`), and `src/` holds
  exactly these 31 files.

### Summary

The new definitions and statements are faithful to `main.tex:128` and `main.tex:152–160`, and every new proof is
sound. The change against the previously audited stage 7 sources is exactly the one announced:
- a new module, `TowerBounds.lean`;
- one import line and six docstring lines in `Main.lean` (`:16`, `:89–94`);
- nine `#print axioms` lines in `AxiomsCheck/PaperIIIAxioms.lean` (`:99–107`);
- the `TowerBounds` entries in `DEPS.txt` (`:19`, `:29`).

The other 27 modules are byte-identical to stage 7.

What the new statements say:
- `tower` (`TowerBounds.lean:33–35`) is the paper's `T_0 = 1`, `T_{k+1} = 2^{T_k}`. `logstar` (`:108`) is the
  paper's `log₂*(r) = min {m ≥ 0 : log₂^{(m)}(r) ≤ 1}`, for natural `r`.
- For an abstract `Δ` with the inputs already audited for `defect_superlog`:
  - `defect_superlog_tower` (`:125`) is "in particular every `r ≥ T_{K+4}`";
  - `defect_div_log_tendsto` (`:130`) is `Δ(r)/log r → ∞`;
  - `defect_logstar` (`:158`) is the bound for `r > T_5`. It has the exponent `48^{−(m−6)}`, the product over
    `j = 1 … m−5`, and the factor claim for `1 ≤ j ≤ m−5`, with `m = log₂* r`. It also proves `m ≥ 6`.
- `ncrk_superlog_tower` (`:213`), `defectK_div_log_tendsto` (`:222`) and `ncrk_logstar` (`:231`) are the same three
  results for matrix spaces over an infinite field. Their only hypothesis is `Alt3Classification K`.

No hypothesis is vacuous or makes a step trivial. All nine new theorems use only the standard axioms. The docs
describe the additions accurately. There are no Must-Fix and no Should-Fix findings. The nits below are optional.

### Must-Fix

None.

### Should-Fix

None.

### Nits

1. **Theorem count in the delta doc** (`FORMALIZATION.md:7`). The doc says the axioms check prints
   "the 105 theorems listed in `PaperIII/Main.lean`". The count of 105 is right
   (`AxiomsCheck/PaperIIIAxioms.lean` has 105 `#print axioms` lines, and the output has 105 lines). However,
   `ilog_tower` and `ilog_strictMono` (`AxiomsCheck/PaperIIIAxioms.lean:100–101`) are not named in `Main.lean`;
   the new summary bullet (`Main.lean:89–94`) leaves them out.
   - Suggested fix: reword the doc, for example "the 105 theorems listed in `PaperIII/Main.lean` or among its
     supporting results". This keeps the sources byte-identical to the audited build.
   - Adding the two names to the `Main.lean` docstring would also work, but it changes a source hash.
2. **Note 19, bound through `log₂*`** (`FORMALIZATION.md:312–316`). The note calls the Lean proof "the
   paper's argument". That is right for the structure, but two details differ slightly:
   - The paper bounds each factor through `log₂^{(j)} r ≥ log₂^{(K)} r > T_4` (`main.tex:610`). Lean compares each
     factor directly: `log₂^{(j)} r > T_{K+4−j} ≥ T_4` (`TowerBounds.lean:189–197`). The note already describes the
     Lean version correctly.
   - The paper asserts `m ≥ 6` and `r > T_{m−1}` without proof. Lean proves both (`TowerBounds.lean:167–180`).

   One clause would make both points explicit.
3. **Novelty note, inputs of the matrix-space forms** (`NOVELTY.md:23–24`). The bullet says "from the same base
   cases". In substance this is correct, since the base cases are derived. But the new theorems take only
   `Alt3Classification K` as an argument. "From the same base cases, hence from the classification" would match the
   delta doc's table row (`FORMALIZATION.md:54`).
4. **Name `ilog_strictMono`** (`TowerBounds.lean:88`). The name suggests Mathlib's `StrictMono`, but the theorem is
   conditional: it holds where the intermediate iterates at `y` are `≥ 1`. The docstring states this correctly.
   This is cosmetic only; no change is recommended, since renaming would change the sources.
5. **Where `tower` and `logstar` are documented** (`FORMALIZATION.md:92–95`). Both appear in theorem
   statements, but the doc describes them under "Supporting results", not "Definitions". This is consistent with
   how `ilog`, `Rseq`, `cK` and `defectK` are already documented. Optional.

### Checks performed

#### 1. Faithfulness

**Definitions.**
- `tower` (`TowerBounds.lean:33–35`): `T_0 = 1`, `T_{k+1} = 2^{T_k}`, as at `main.tex:128`. `tower_four`
  (`TowerBounds.lean:39`) gives `T_4 = 65536`, as in the paper's list.
- `logstar r = sInf {m | ilog m r ≤ 1}` (`TowerBounds.lean:108`).
  - The set is nonempty (`exists_ilog_le_one`, `:97`). So `Nat.sInf_mem` (`:110`) and `Nat.notMem_of_lt_sInf`
    (`:112`) make it the least `m` with `log₂^{(m)} r ≤ 1`, as at `main.tex:128`.
  - Every iterate before the minimum is `> 1` (`one_lt_ilog_of_lt_logstar`). So the junk values of `Real.logb` at
    non-positive arguments never enter, and `ilog` agrees with the paper's partial iterated logarithm up to the
    minimizing index.
- `ilog` (`ILog.lean:24–26`), `Rseq` (`ILog.lean:54–57`) and `cK` (`ILog.lean:60`) are byte-identical to the
  audited stage 7 versions. They match `main.tex:128` and `main.tex:152`.

**Abstract `Δ`.** The section variables (`TowerBounds.lean:120–122`) are exactly the inputs of `defect_superlog`
(`Thm12Three.lean:117–119`):
- `Δ t ≤ t` for `t ≥ 1`;
- `⌊log₂ t⌋/3 + 2 ≤ Δ t` for `t ≥ 8`;
- `Bootstrap Δ`.
- `defect_superlog_tower` (`:125–128`) has the conclusion of `defect_superlog`, with `Rseq K ≤ r` replaced by
  `tower (K + 4) ≤ r` and `K ≥ 1`. This is "in particular every `r ≥ T_{K+4}`" (`main.tex:152`).
- `defect_div_log_tendsto` (`:130–131`) states `Tendsto (fun r : ℕ => (Δ r : ℝ) / Real.log r) atTop atTop`. This is a
  faithful rendering of "`Δ(r)/log r → ∞` as `r → ∞`" (`main.tex:156`):
  - the base of the logarithm does not affect divergence;
  - `atTop` on `ℕ` is `r → ∞` over integers;
  - the value at `r ∈ {0, 1}` (division by `log r = 0`) is irrelevant to an eventual statement.
- `defect_logstar` (`:158–162`) corresponds to `main.tex:156–160`:
  - The hypothesis `tower 5 < r` is `r > T_5`.
  - The first conjunct is `6 ≤ logstar r`, so `logstar r − 6` and `logstar r − 5` are not truncated.
  - The coefficient `1 / 3 / 48 ^ (logstar r − 6)` is `(1/3)·48^{−(log₂* r − 6)}`.
  - `∏ j ∈ Finset.range (logstar r − 5), ilog (j + 1) r` is `∏_{j=1}^{log₂* r − 5} log₂^{(j)} r`.
  - The factor claim `∀ j, 1 ≤ j → j ≤ logstar r − 5 → 1365 < ilog j r / 48` is "every factor
    `log₂^{(j)}(r)/48` (`1 ≤ j ≤ log₂* r − 5`) strictly exceeds `1365`".

**Matrix spaces** (`TowerBounds.lean:202–244`). The standing hypotheses are `[Field K] [Infinite K]`, and the only
argument is `hcl : Alt3Classification K`. The base cases come from `ncrkBound_four`, `ncrkBound_five`,
`ncrkBound_eight` and `ncrkBound_twelve`. The three abstract results are applied to `Δ := defectK K`
(`SuperLogSpaces.lean:33`), with the inputs `defectK_le_self`, `defectK_log_classif` (`TowerBounds.lean:206`) and
`bootstrap_defectK`.
- `ncrk_superlog_tower` and `ncrk_logstar` bound `((2 * crk X − ncrk X : ℕ) : ℝ)`, as the audited `ncrk_superlog`
  does. A lower bound on the truncated difference is no weaker than one on the integer difference.
- `defectK_div_log_tendsto` is stated for one infinite field `K`. The paper's `Δ` ranges over all fields. This
  scope is disclosed in the delta doc's Differences, items 3–4 (`FORMALIZATION.md:335–363`), and in its
  "Not formalized" section (finite fields).

**Vacuity.**
- `Δ = id` satisfies all three abstract inputs. For `Bootstrap`: from `D ≤ Δ(r₀) = r₀` and `3η < D` we get
  `D + η + 1 ≤ 2D ≤ 2r₀ ≤ 16 r₀ ≤ r`. So the abstract results are not vacuous.
- `defectK K` satisfies the inputs, as proved in Lean, from `Alt3Classification K`. That named input was audited
  previously.
- No hypothesis makes a step trivial.

#### 2. Soundness and structure (`TowerBounds.lean`)

- **`Rseq_add_le_tower`** (`:57–70`): induction from `K = 1`.
  - Base: `32·2^64 + 6 ≤ 2^70 ≤ 2^{T_4}`.
  - Step: with `X = 2^{32 R_K} ≥ 1`, `32X + 6 ≤ 64X = 2^{32 R_K + 6} ≤ 2^{T_{K+4}}`, by the induction hypothesis and
    monotonicity of `2^·`.
  - This is the paper's first threshold bound (`main.tex:589`), in the equivalent form `32 R_K + 6 ≤ T_{K+4}`.
- **`ilog_tower`** (`:73–80`): induction on `j`, using `logb 2 (2^{T_i}) = T_i` (`logb_two_pow`).
- **`ilog_strictMono`** (`:88–95`): induction on `j`. `logb_lt_logb` needs the smaller argument to be positive,
  which `1 ≤ ilog j y` provides.
- **`exists_ilog_le_one`** (`:97–105`). Either some `i < r` has `ilog i r < 1`, or `ilog_mono` with `r ≤ T_r`
  (`lt_tower`) gives `ilog r r ≤ ilog r T_r = T_0 = 1`. The case `r = 0` is covered.
- **`defect_superlog_tower`** (`:125–128`): `Rseq K ≤ tower (K + 4) ≤ r`, then `defect_superlog`.
- **`defect_div_log_tendsto`** (`:130–156`) uses the bound at `K = 2` for `r ≥ R_2`.
  - `ilog 1 r = log r / log 2` holds by definition. Since `log r > 0` (`r ≥ 2^64`), `le_div_iff₀` gives
    `(c_2/log 2)·log₂ log₂ r ≤ Δ(r)/log r`.
  - The lower function tends to `∞`: it composes `tendsto_logb_atTop` twice with `tendsto_natCast_atTop_atTop`.
  - `tendsto_atTop_mono'` concludes.
- **`defect_logstar`** (`:158–197`). After `generalize` (`:164`), the proof uses only two facts: the iterates before
  `m` are `> 1`, and the `m`-th is `≤ 1`.
  - `m ≥ 6` (`:167–172`): if `m ≤ 5`, then `1 ≤ T_{5−m} = log₂^{(m)} T_5 < log₂^{(m)} r ≤ 1`.
  - `r > T_{m−1}` (`:174–180`): otherwise `1 < log₂^{(m−1)} r ≤ log₂^{(m−1)} T_{m−1} = 1`.
  - The bound (`:184–188`) applies `defect_superlog_tower` at `K = m − 5 ≥ 1`, with `cK (m − 5) = 1/3/48^{m−6}`.
  - The factors (`:189–197`): `ilog j r > T_{m−1−j} ≥ T_4 = 65536 > 48·1365 = 65520`.
- **Specializations** (`:206–244`) are direct applications of the abstract results. `ncrk_logstar` adds
  `defectK_le X rfl`.

#### 3. Docs

`FORMALIZATION.md` was checked against the code and the paper:
- The new table row (`:54`) gives the right names, the right file and the right inputs (abstract `Δ`: the inputs of
  `defect_superlog`; matrix spaces: `Alt3Classification K`).
- The supporting-results bullet (`:92–95`) is accurate.
- Note 19 (`:306–319`) is accurate (see Nit 2). "The paper states this as a consequence without proof" is right:
  the proof of part (3), `main.tex:587–610`, does not derive the limit.
- The "beyond its main display" item is gone from "Not formalized" (`:392–408`). Nothing of Theorem 1.2 (3) remains
  unformalized apart from finite fields, which are still listed.
- The counts were updated: 105 theorems (`:7`; see Nit 1) and 30 modules, 29 under `PaperIII/` (`:412`).

`NOVELTY.md`: the only change is at `:23–24`, and it is accurate (see Nit 3).

#### 4. Build evidence (`logs/`)

- `sha256sum -c` against `SOURCES.sha256`: all 31 entries match. `src/` contains exactly these 31 files. The
  `DEPS.txt` in the logs is identical to `src/DEPS.txt`.
- `RESULTS.txt`: 30 module lines (29 `PaperIII_*` and `AxiomsCheck_PaperIIIAxioms`), all `rc=0`, followed by
  `ALLDONE`. Every `.time` file records `Exit status: 0`.
  - `TowerBounds` was built after its dependencies `MFour` and `SuperLogSpaces`.
  - `Main` was built after `TowerBounds`.
- The 29 module `.out` files are empty.
- `AxiomsCheck_PaperIIIAxioms.out` has exactly 105 lines, all of the form `'PaperIII.…' depends on axioms: [...]`.
  They come in the same order as the 105 `#print axioms` lines.
  - 100 lines show `[propext, Classical.choice, Quot.sound]`.
  - 5 lines show `[propext, Quot.sound]`: `H12_strictMono`, `le_H12`, `H12_add_three_le`, `r0seq_le` and
    `defect_ge_of_threshold`.
  - All nine new theorems show `[propext, Classical.choice, Quot.sound]`.
- A search of `src/` for `sorry`, `admit`, `axiom` (outside `#print axioms`), `native_decide`, `set_option`, `unsafe`,
  `implemented_by`, `extern`, `opaque`, `macro`, `elab`, `run_cmd`, `#eval`, `maxHeartbeats` and `ofReduceBool`
  found nothing. `TowerBounds.lean` uses `decide` once, on `0 < 1`, and kernel `rfl` for `T_4 = 65536`.

#### 5. Public wording of the docs

Both docs were searched for:
- absolute paths;
- internal project, workflow or build-run names;
- the generic phrase named in the brief;
- the infrastructure terms named in the brief.

None were found. The raw build metadata in `logs/` records machine-specific paths. Those are logs, not docs, and
outside this item.

### Verdict

**PASS.** There are no Must-Fix and no Should-Fix findings. Nits 1–5 are optional documentation or cosmetic
improvements. Nit 1, the theorem count, is the only factual imprecision found, and it can be fixed in the docs
without touching the sources.

### Re-verification

This is a short re-check after the documentation fixes. I read files only. No Lean, lake or build was run, and no
file other than this section of the report was written.

Versions re-checked:
- `FORMALIZATION.md`: sha256 `04dae384…5ca57b10c115d6006`;
- `NOVELTY.md`: sha256 `eb88af71…c7464ca334d209d0`;
- Part 8 of `AUDIT_RESOLUTION.md`.

(a) **The edits are accurate.**
- **Header** (`FORMALIZATION.md:7–8`). It now reads "105 theorems: those listed in
  `PaperIII/Main.lean`, together with the helper results `ilog_tower` and `ilog_strictMono`". This is correct:
  - every theorem named in `Main.lean` has a `#print axioms` line;
  - the only printed theorems not named there are `ilog_tower` and `ilog_strictMono`;
  - `103 + 2 = 105` matches the 105 lines of the axioms output.

  Nit 1 is resolved.
- **Note 19** (`FORMALIZATION.md:307–322`). The added sentence says that each factor is compared
  directly with `T_{K+4−j}`, where the paper goes through the `K`-th iterate. It also says that `m ≥ 6` and
  `r > T_{m−1}` are proved, where the paper asserts them. Both match `TowerBounds.lean:167–197` and
  `main.tex:610`. Nit 2 is resolved.
- **Novelty entry** (`NOVELTY.md:23–25`). It now lists the main display for matrix spaces from the base cases.
  It then lists the remaining statements of Theorem 1.2 (3), "for an abstract `Δ` and, for matrix spaces over
  infinite fields, from the classification". This matches `TowerBounds.lean:118–244`, whose matrix-space theorems
  take only `Alt3Classification K`. Nit 3 is resolved.
- **Nothing else changed.** Compared with the stage 7 docs, the delta doc differs only in the places listed in the
  original report, plus the two edits above. The novelty note differs only in this entry.
- **Nits 4 and 5.** The reasons given in Part 8 of `AUDIT_RESOLUTION.md` for leaving them unchanged are reasonable.
  Both were optional.

(b) **The sources are unchanged.**
- `sha256sum -c` of `src/` against `logs/…/SOURCES.sha256`: all 31 entries match.
- `src/` still holds exactly 31 files.
- The audited clean build, its axioms output and every source finding above still apply.

(c) **The wording is clean.** The delta doc, the novelty note and Part 8 of `AUDIT_RESOLUTION.md` were searched for:
- absolute paths;
- internal project, workflow or build-run names;
- the generic phrase named in the brief;
- the infrastructure terms named in the brief.

None were found. One optional wording nit:
- `AUDIT_RESOLUTION_D34.md:17–18` says "the other definitions of the record". An outside reader may not know what
  "the record" refers to. "The other definitions in this formalization" would be clearer.

**Verdict after re-verification: PASS.** Nits 1–3 are resolved accurately, and the sources are byte-identical to
the audited clean build. The docs' wording is clean.

# Part 9 (stage 9)

### Independent audit: Lean formalization of Paper III, the classification of matrix spaces with `crk = 2`, `ncrk = 3` (stage-9 additions)

Scope:
- the package sources `src/`: 31 modules under `PaperIII/`, `AxiomsCheck/PaperIIIAxioms.lean` and `DEPS.txt`;
- the logs of the clean from-scratch build in `logs/`;
- the two docs, `FORMALIZATION.md` and `NOVELTY.md`, checked against the code, against `main.tex` of
  Paper III, and against the proof of the classification of matrix spaces of rank at most 2 in the earlier
  paper (lemma `lem:rank2-class`, earlier paper `main.tex:409–450`).

Method: reading only. No Lean, lake or build was run. No file in the package other than this report was written.

References are `file:line`. Lean files are under `src/PaperIII/` unless stated otherwise. "Paper III `main.tex:n`"
and "earlier paper `main.tex:n`" refer to the two papers.

Versions audited (sha256):
- `PaperIII/Alt3Class.lean` (689 lines): `e295d53ebdd0685b7d0bd7641c770e276f568903200e776c2cb617736a35e93c`.
- `PaperIII/FinalForms.lean` (95 lines): `02e2fbb586454cbbd9a4770f4e82b58a0fd212d9c68b8f8593cc0bb0b2ef0fd3`.
- `PaperIII/Main.lean` (184 lines): `05e1c559e70ae271b06b1c457aa91b429b302775e13acb132f5a2c09531f038d`.
- `FORMALIZATION.md`: `24bda1fa2c2a5a3b01552a3c360f27f5c9c42eae7e03da6f17211ecbb8c32d8f`.
- `NOVELTY.md`: `c286617d04799bf83484b6fdaf6673f0dc52fe826c571b7ab3b02e96028d7366`.
- All 33 files of `src/` match the hashes recorded with the clean build (`logs/…/SOURCES.sha256`), and `src/` holds
  exactly these 33 files.

### Summary

The Lean side is correct. `alt3Classification : Alt3Classification K` (`Alt3Class.lean:681`) is a proof, over
every infinite field `K`, of the statement that the earlier stage 8 package took as a named input. The theorem has no
hypothesis besides `[Field K] [Infinite K]`. `Alt3Classification` (`Prop33.lean:154`) and `Alt3Type`
(`Prop33.lean:146`) are a faithful rendering of the "only if" direction of the statement at Paper III
`main.tex:321`. Over an algebraically closed field the Lean statement is exactly that direction, and over any
infinite field it is at least as strong.

The twelve `_final` theorems (`FinalForms.lean:31–91`) are the earlier `_classif`/`_cls` theorems with
`alt3Classification` supplied, by term-mode application. They state `M(4) ≤ 6`, Proposition 3.3, Lemma 3.4,
Proposition 3.5 and Theorem 1.2 (1)–(3) for matrix spaces over every infinite field, with no named input.

I checked every step of the new proof by hand against the earlier paper's proof (details under "Checks
performed"). It is sound, and it uses only that `K` is infinite.

The change against the audited stage 8 sources is exactly the one announced:
- two new modules, `Alt3Class.lean` and `FinalForms.lean`;
- one import line (`Main.lean:17`) and eleven docstring lines (`Main.lean:96–106`) in `Main.lean`;
- twenty `#print axioms` lines in `AxiomsCheck/PaperIIIAxioms.lean` (`:108–127`);
- the two new `DEPS.txt` entries (`:20–21`) and `FinalForms` in the `Main` entry (`:31`).

The other 29 modules are byte-identical to stage 8.

All 125 printed theorems use only the standard axioms. The build logs are clean.

The docs describe the additions accurately in substance. Three sentences are factually inaccurate and should be
corrected: two in note 20 of the delta, and the lead sentence of the novelty note. They are listed below with
some nits. All of them are doc-only. None needs a change to a Lean file or a rebuild, except the optional
Nit 1.

### Must-Fix

None.

### Should-Fix

1. **`FORMALIZATION.md:350–351`: "(this is where an infinite field is used)".**
   - Choosing `τ ∉ {0, 1}` (`Alt3Class.lean:387–388`) is the only place where the coefficient extraction uses
     the size of the field, and there three elements would suffice.
   - The proof also uses infinitude, through generic points, in these places:
     - `higher_id` (Lemma 3.1 (1), giving `S ≡ 0`, `R Q ≡ 0`, `R P Q ≡ 0`): called at `:134`, `:138`, `:213`,
       `:308`, `:311`, `:508`;
     - `crk_blkQ_add_crk_blkR_le` (`:555`) and `spaceBound_one` (`:558–559`);
     - `exists_generic_lin2` and `exists_generic_lin3` (`:175`, `:186`) in `ncrk_le_two_of_kill_line`.
   - As written, a reader would take the τ step to be the only use of infinitude.
   - Suggested wording: "(here the field needs a third element; elsewhere infinitude enters through generic
     points: Lemma 3.1, `crk Q + crk R ≤ r`, `Δ ≥ 1`, and the common generic points in
     `ncrk_le_two_of_kill_line`)".
2. **`FORMALIZATION.md:353–354`: "they take the values of a dual basis at `diag(I₂, 0)`, `B₁`, `B₂`".**
   - This is not what holds. `q₀` and `q₁` take the values `(0, 1, 0)` and `(0, 0, 1)` at these three
     members.
   - `u = p₀₀ − α q₀` takes the values `(1, u(B₁), u(B₂))`, with `u(B₁) = p₁₁(B₁)` and `u(B₂) = p₀₀(B₂)`. These
     need not vanish. The Lean code does not normalize `B₁`, `B₂` as the earlier paper does: the paper
     subtracts multiples of `A` at earlier paper `main.tex:443`.
   - The proof (`Alt3Class.lean:481–504`) uses that the evaluation matrix is unitriangular. It gets `g 0 = 0`
     from `diag(I₂, 0)` first, then `g 1` and `g 2`.
   - Suggested wording: "the matrix of their values at `diag(I₂, 0)`, `B₁`, `B₂` is unitriangular".
3. **`NOVELTY.md:6–7`, lead sentence.**
   - The sentence says that the formalized results appear in Paper III, "which proves them by hand, except the
     bound `M(4) ≤ 6`". The new item at `:21–23` adds the classification statement.
   - Paper III does not prove the classification. It cites it at Paper III `main.tex:321` ("[AL80, EH88,
     dSP15] as formulated in [Tom26b, Lemma 4.1 and Theorem 1.4]"), and the proof followed here is the earlier
     paper's.
   - The exception clause should name the classification statement as well, e.g. "except the bound
     `M(4) ≤ 6` and the classification statement, which the paper cites; the proof followed for the latter is
     the earlier paper's".

### Nits

1. **Stale source docstrings in `Prop33.lean`.** The module is unchanged since stage 8.
   - `Prop33.lean:170–171` says "The truth of `Alt3Classification K` for algebraically closed `K` rests on the
     cited classification". The delta removed the same sentence from Differences item 5, and the statement is
     now proved for every infinite `K` (`alt3Classification`).
   - `Prop33.lean:152` ("The cited classification …") and the module header `:13–15` ("taken as a named
     input") are still literally true for that module, but read as if nothing proves it.
   - Optional. Updating these comments changes the hash of `Prop33.lean` and needs a rebuild. Leaving them is
     acceptable, because `Main.lean:96–106`, `Alt3Class.lean:1–21` and the delta state the new status.
2. **`FORMALIZATION.md:7–8`.**
   - The doc says the axiom check covers "those listed in `PaperIII/Main.lean`, together with the helper results
     `ilog_tower` and `ilog_strictMono`".
   - `alt3_normal` is also printed (`AxiomsCheck/PaperIIIAxioms.lean:114`), but it is not named in the
     `Main.lean` docstring. The other 124 names are covered as stated.
   - Fix: add `alt3_normal` to the helper list, or name it in `Main.lean:99–101`. The latter needs a rebuild.
3. **`FORMALIZATION.md:408`.** "`ncrkBound_five` and `ncrkBound_four` use it for both blocks `Q(L)`
   and `R(L)` (case `(2, 2)`)" is accurate for `ncrkBound_four`. `ncrkBound_five` also uses the classification
   for the rank-2 block in the cases `(2, 3)` (`Prop33.lean:687`) and `(3, 2)` (`:697`). The stage 8 wording
   ("as `ncrkBound_five` does in its case `(2, 2)`") was precise.
4. **`FORMALIZATION.md:375`.** The wording predates stage 9. "The base cases of Theorem 1.2 (1) are
   results of the paper": the case `r = 4` is taken from the earlier paper, as the table and note 18 say.
5. **`FORMALIZATION.md:343–344`.**
   - "this argument also replaces its use of the structure of spaces of rank-1 matrices" is right overall. In
     the code, though, the replacement is mostly done by the size-1 minimal compressions of `Q(L)` and `R(L)`.
     These come from `Δ ≥ 1` (`spaceBound_one`) and are obtained at `Alt3Class.lean:575–580`.
   - The two line lemmas then exclude the "common column line" alternative.
   - Suggested wording: "the size-1 minimal compressions (from `Δ ≥ 1`), together with these two lemmas,
     replace its use of …".
6. **`NOVELTY.md:23`.** "with it, all the results above hold over every infinite field with no named
   input" is broader than meant.
   - Several items above have no named input to begin with. The syzygies hold over every field. The bootstrap
     arithmetic is stated for an abstract `Δ` and keeps its hypotheses on `Δ`.
   - The items below it (Theorem 1.2 (2)–(3) for matrix spaces, `:24–28`) also become free of input but are
     not covered by "above".
   - Suggested wording: "with it, every result in this list that used the named input (including
     Theorem 1.2 (1)–(3) for matrix spaces) holds over every infinite field with no named input".
7. **Optional.** `koszul2` (`Alt3Class.lean:89`) is proved over every field: its section has no
   `[Infinite K]`. The supporting-results entry (`FORMALIZATION.md:101–102`) could say so, as the
   entry for Lemma 3.2 does.

### Checks performed

#### 1. Faithfulness

- **`Alt3Type`** (`Prop33.lean:146–150`): there are `ι : p × 3` and `π : 3 × q` of rank 3 (injective and
  surjective) and linear forms `u, s, t` on `Matrix p q K`, linearly independent on `X`, with
  `A = ι · alt3(u A, s A, t A) · π` for all `A ∈ X`. `alt3` (`Alt3.lean:32`) is the paper's
  `[[0, u, t], [−u, 0, −s], [−t, s, 0]]`.
  - Independence on `X` makes `A ↦ (u, s, t)(A)` onto `K³`, so `X = ι Alt₃ π`.
  - Extending `ι` and `π` to invertible matrices shows that this is exactly "`GL × GL`-equivalent to the full
    3-dimensional `Alt₃` in a `3 × 3` block". The converse also holds.
  - So the equivalence claimed at `FORMALIZATION.md:401–402` is correct. The definition is not
    vacuous (`alt3Type_full`, `Prop33.lean:172`), and it is not trivially satisfiable: it forces
    `dim X ≥ 3`.
- **`Alt3Classification K`** (`Prop33.lean:154–156`): for all finite index types `p`, `q`, `crk X = 2 →
  ncrk X = 3 → Alt3Type X`. Paper III `main.tex:321` states, over `F̄`, that `(crk, ncrk) = (2, 3)` holds if
  and only if `L` is equivalent to the full `Alt₃` in a `3 × 3` block. The Lean statement is the "only if"
  direction:
  - for `K = F̄` it is that direction verbatim (`crk` is the largest rank, `ncrk` the minimal compression size,
    `Defs.lean`);
  - for other infinite `K`, `crk` is the generic rank and `ncrk` is taken over `K`, so the statement is
    stronger.
  - The "if" direction is not used by the paper's proofs that are formalized here.
- **`alt3Classification`** (`Alt3Class.lean:681–686`):
  - It is outside every `section`, so only `{K} [Field K]` and the explicit `[Infinite K]` are in scope.
  - Its proof applies `exists_normal_form_mat`, then `alt3_normal`, then `Alt3Type.of_map`.
  - No lemma in `Alt3Class.lean` takes an `Alt3Classification` argument. `grep hcl` finds nothing, and the
    only mentions are the docstring `:9` and the theorem `:681`.
  - The theorem's own axioms are standard (`PaperIIIAxioms.out`).
- **`_final` theorems** (`FinalForms.lean`). Each is a one-line term:
  - `ncrkBound_four alt3Classification`, `ncrkBound_five alt3Classification`;
  - `ncrkBound_eight` and `ncrkBound_twelve`, each with `alt3Classification` and `ncrkBound_four_final`;
  - `lemma34`, `ncrk_le_H12_classif`, `ncrk_le_two_mul_sub_three_classif`, `ncrk_log_bound_classif`,
    `ncrk_superlog_tower`, `defectK_div_log_tendsto` and `ncrk_logstar`, each applied to
    `alt3Classification`;
  - `ncrk_superlog` applied to the four `_final` base cases.

  I compared the signatures of these underlying theorems (`MFour.lean:136`, `:165–179`; `Prop33.lean:659`;
  `Prop35Eight.lean:341`; `Prop35.lean:530`; `Lemma34.lean:335`; `SuperLogSpaces.lean:130`;
  `TowerBounds.lean:213`, `:222`, `:231`). The only hypotheses left in the `_final` statements are those of the
  paper's results (`crk` thresholds, `κ ≥ 1`, `card q = 6` etc., as audited in stage 8). The file's only `variable`
  is `{K} [Field K] [Infinite K]`.
- **No vacuous hypothesis.**
  - `alt3_normal_core`'s hypotheses (`:269–276`) are all derived in `alt3_normal`. The full `Alt₃` in normal
    form satisfies them.
  - The hypotheses `hr : r = 2`, `hQ1`, `hR1` of the line lemmas are derived in `alt3_normal` (`:555–576`).

#### 2. Soundness of `Alt3Class.lean`, against the earlier paper's proof

- **`Alt3Type.of_map`** (`:35–53`): pulls `u, s, t` back along `Φ` (`Alt3Type.pull`). Independence is
  preserved because `X → Φ(X)` is onto. `rank (E_W ι) = rank ι` holds because `E_W` is injective, and
  `rank (π E_V) = rank π` because `E_V` is surjective. The identity follows from `A = E_W Φ(A) E_V`. Correct.
- **`exists_normal_form_mat`** (`:57–83`): `Φ` is conjugation by the equivalences `eV`, `eW` of the audited
  `exists_normal_form_lin`. `E_W` and `E_V` are the matrices of `eW.symm` and `eV.symm`, and `A = E_W Φ(A) E_V`
  holds for every `A`. `crk` and `ncrk` are preserved by the audited `lcrk_map_arrowCongr` and
  `lncrk_map_arrowCongr`. Correct.
- **`koszul2`** (`:89–117`): I checked the algebra.
  - For `C ∈ L` with `g(C) = 0`, the difference `h(D + C) − h(D)` gives `f₀(C) g₀(D) + f₁(C) g₁(D) = 0`, and
    `D = B₁, B₂` give `f(C) = 0`.
  - Decomposing `B = g₀(B) B₁ + g₁(B) B₂ + C`, with `h(B₁)`, `h(B₂)`, `h(B₁ + B₂)` giving `f₀(B₁) = 0`,
    `f₁(B₂) = 0` and `f₁(B₁) = −f₀(B₂)`, yields `(f₀, f₁) = c (g₁, −g₀)` with `c = f₀(B₂)`.
  - This replaces the earlier paper's "`vᵀ J v ≡ 0` forces `J` alternating" step (earlier paper
    `main.tex:437`). It holds over every field.
- **`ncrk_le_two_of_kill_line`** (`:128–227`). Here `r = 2` and `R(B) ℓ = 0`.
  - `R(B) = R̄(B) ∘ proj_C` on a complement `C` of `ℓ`, and `lcrk R̄ = crk R = 1 = dim C` (`:154–167`).
  - `R̄ Q̄ = 0` (from `R Q ≡ 0`). Together with a common generic point and `rank Q̄ + rank R̄ ≤ dim C = 1`,
    this gives `lcrk Q̄ = 0`, so `Q(L) ⊆ ℓ` (`:167–181`).
  - At a common generic point, `im Q(B) = ℓ` and `R̄(B)` is injective. Then `R P Q ≡ 0` gives `P̄(B) = 0`
    there, hence `lcrk P̄ = 0` and `P(B) ℓ ⊆ ℓ` (`:182–208`).
  - The compression `U = {v : v_top ∈ ℓ}`, `Y = ℓ ⊕ 0` has size `1 + (2 + n − (1 + n)) = 2` (`:210–227`), using
    `S ≡ 0`.
  - This covers the earlier paper's case `dim W_R = 1` (earlier paper `main.tex:433`, "Symmetrically"),
    concluding `ncrk ≤ 2` instead of "Type (1, 1)". Correct.
- **`ncrk_le_two_of_Q_line`** (`:234–258`): applies the previous lemma to `Lᵀ` with `ℓ^⊥`, which has dimension 1.
  It uses `(Bᵀ)₂₁ = (B₁₂)ᵀ`, the audited transposition lemmas for `crk`, `ncrk` and the blocks, and
  `diag(I, 0)ᵀ = diag(I, 0)`. This is the earlier paper's case `dim W_Q = 1`. Correct.
- **`alt3_normal`** (`:550–674`):
  - `crk Q + crk R ≤ 2`, `3 ≤ 2 + ncrk Q`, `3 ≤ 2 + ncrk R`, `Δ ≥ 1` and `crk = 0 ⇒ ncrk = 0` give
    `crk Q = crk R = 1` and `ncrk Q = ncrk R = 1`.
  - Minimal compressions `(U, Y)` of size 1 are then split.
  - For `R`: `Y_R = 0` means `R` kills the line `U_R`, which gives `ncrk ≤ 2`, a contradiction. Hence
    `dim Y_R = 1` and `U_R = ⊤` (`:583–592`).
  - For `Q`: `dim Y_Q = 1` with `U_Q = ⊤` would mean `Q` maps into a line, a contradiction. Hence `Y_Q = 0` and
    `U_Q` is a hyperplane `ker φ` (`:598–622`).
  - `B ↦ Q(B) w` is onto `K²`. Otherwise its range lies in a line `ker f`, so `Q` maps into a line
    (`:649–673`).
  - This is the earlier paper's `dim W_Q = dim W_R = 2` and rank-1 structure (earlier paper
    `main.tex:435`). The Lean code gets it from compressions instead of [Gan26, Lemma 11.1]. Correct.
- **`alt3_normal_core`** (`:269–538`). I checked by hand:
  - **Block shapes.** `Q(B) x = φ(x) q(B)` and `R(B) z = (ρ(B) · z) v₀`.
  - **Syzygy.** `R Q ≡ 0` gives `ρ · q ≡ 0`, so `ρ = c (q₁, −q₀)` (`koszul2`, `:327`). `c ≠ 0`, since
    otherwise `R ≡ 0`, contradicting `crk R = 1` (`:328–342`).
  - **Cubic identity** (`:344–359`). `R P Q ≡ 0` gives `c (q₁ (Pq)₀ − q₀ (Pq)₁) = 0`. Expanding this is exactly
    `p₀₁ q₁² + (p₀₀ − p₁₁) q₀ q₁ − p₁₀ q₀² = 0`. This is the identity at earlier paper `main.tex:439–442`, with
    the same index convention.
  - **Coefficient extraction.**
    - For `q(C) = 0`, the members `B₂`, `B₁`, `B₁ + B₂` give `p₀₁(C) = 0`, `p₁₀(C) = 0` and
      `(p₀₀ − p₁₁)(C) = 0` (`:361–377`).
    - `p₁₀(B₁) = 0` and `p₀₁(B₂) = 0` (`:379–386`).
    - At `B₁ + t B₂`: `t² X + t Y = 0`. Taking `t = 1` and `t = τ ∉ {0, 1}` gives `τ(τ − 1) X = 0`, so
      `X = Y = 0` (`:387–409`).
    - Hence `p₀₁ = β q₀`, `p₁₀ = α q₁` and `p₀₀ − p₁₁ = α q₀ − β q₁` on `L` (`:410–421`). This matches earlier
      paper `main.tex:443`.
  - **Explicit matrices.**
    - `ι` has rows `(0, −1, 0)`, `(1, 0, 0)`, `−c v₀(y) (0, 0, 1)`. `π` has columns `(1, 0, α)`, `(0, 1, β)`,
      `φ'(x) (0, 0, 1)`.
    - I multiplied out `ι · alt3(u, q₀, q₁) · π` entry by entry. It gives `P = [[u + α q₀, β q₀], [α q₁,
      u + β q₁]]`, `Q = q φ'`, `R = c v₀ (q₁, −q₀) = v₀ ρ` and `S = 0`. These agree with the derived entries.
    - `ι` is injective because `c ≠ 0` and `v₀(y₀) ≠ 0`. `π` is onto (explicit preimage, `:463–476`).
    - `u, q₀, q₁` are independent on `L` (unitriangular values at `diag(I₂, 0)`, `B₁`, `B₂`; see
      Should-Fix 2).
- **Only "infinite" is used.**
  - The typeclass assumptions are `[Field K]` throughout, and `[Infinite K]` in the sections `Lines`, `Core`,
    `Main` (`:123`, `:263`, `:545`) and on `alt3Classification`.
  - Infinitude is used through `τ` and through the audited generic-point lemmas listed in Should-Fix 1.

#### 3. Docs accuracy

- **`FORMALIZATION.md`, new table rows (`:52–53`).**
  - Every named theorem exists with the stated content. "None (infinite field)" is correct for both rows.
- **Supporting results (`:99–102`).**
  - The entries for `exists_normal_form_mat`, `Alt3Type.of_map` and `koszul2` match the code.
- **Paragraph after the supporting results (`:104–117`).**
  - It is correct. The last sentence matches `FinalForms.lean`.
- **Note 20 (`:330–354`).**
  - It is accurate except for the two sentences in Should-Fix 1–2 and the attribution in Nit 5.
  - "The earlier paper works over an algebraically closed field" matches earlier paper `main.tex:410`.
- **Differences item 3, base-cases bullet (`:375–376`).**
  - Correct apart from Nit 4.
  - The removed stage 8 sentence about obtaining other infinite fields through Lemma 2.1 is correctly dropped.
  - The finite-field passage and Lemma 2.1 are still listed as not formalized (`:383–384`, `:422–430`).
- **Differences item 5 (`:395–411`).**
  - Correct apart from Nit 3.
  - The claimed equivalence with `GL × GL`-equivalence holds (see 1).
  - The dropped remark about the types `(2, 0)`, `(1, 1)`, `(0, 2)` in Lemma 3.4 is still covered by note 16
    (`:272–274`).
- **"Not formalized" (`:420–432`).**
  - The classification bullet is removed, which is correct. The remaining bullets are accurate.
  - The statement counts are correct: 125 theorems (`:7`; 125 `#print axioms` lines) and 32 modules (`:436`).
- **`NOVELTY.md`.**
  - The new list item (`:21–23`) is accurate apart from Nit 6. The lead sentence needs Should-Fix 3.
  - The paragraph on the classification (`:30–34`) is honest. It reports a search summary that could not be
    confirmed, and does not rely on it.
  - One keyword search of my own (Lean, bounded-rank matrix spaces, Atkinson–Lloyd, singular `3 × 3`
    subspaces) also found no Lean formalization of this classification. This does not prove that none exists.

#### 4. Build evidence

- `sha256sum -c` of `logs/…/SOURCES.sha256` against `src/` passes for all 33 entries. `src/` contains exactly 33
  files, and `logs/…/DEPS.txt` is identical to `src/DEPS.txt`.
- `RESULTS.txt` has 32 module lines (31 `PaperIII` modules and `AxiomsCheck_PaperIIIAxioms`), all `rc=0`,
  between `START` and `ALLDONE`. The order respects `DEPS.txt`: `Alt3Class` starts when `MFour` ends, and
  `FinalForms` starts after `Alt3Class` and `TowerBounds`.
- All 32 `.time` files show `Exit status: 0` and the same compile command. The only options are
  `-DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false --threads=1`, and every command writes
  into one fresh output directory.
- Every `.out` file is empty except `AxiomsCheck_PaperIIIAxioms.out`, which consists of exactly 125 "depends on
  axioms" lines, one per `#print axioms` line:
  - 120 are `[propext, Classical.choice, Quot.sound]`;
  - 5 are `[propext, Quot.sound]` (`H12_strictMono`, `le_H12`, `H12_add_three_le`, `r0seq_le`,
    `defect_ge_of_threshold`).
  - All 20 new theorems are `[propext, Classical.choice, Quot.sound]`.
- `src/` contains none of the following:
  - `sorry`, `admit`, `axiom`, `native_decide`, `set_option`;
  - `implemented_by`, `extern`, `unsafe`, `opaque`, `macro`, `elab`, `syntax`, `run_cmd`, `#eval`,
    `ofReduceBool`, `debug.`.

#### 5. Public wording of the docs

- `FORMALIZATION.md` and `NOVELTY.md` contain no absolute paths and no internal build or work
  names.
- They do not use the generic phrase about labs, or infrastructure jargon.
- They make no claim beyond what is proved.
- "With no named input" is always qualified by "over every infinite field". The finite-field passage and
  Lemma 2.1 are listed as not formalized.
- The Lean sources contain no such wording either. A search for the forbidden terms matched only "hyperplane".

### Verdict

**PASS after fixes.** The Lean statements are faithful, the new proof is sound, and the build evidence is
complete. There is no Must-Fix finding. The three Should-Fix items are factual corrections in the two docs
(`FORMALIZATION.md:350–354`, `NOVELTY.md:6–7`). They need no change to a Lean file and no rebuild.
The nits are optional.

### Re-verification

Scope: the resolution note Part 9 of `AUDIT_RESOLUTION.md`, the current `FORMALIZATION.md` and
`NOVELTY.md`, the two changed sources, and the new clean build in the logs of the final clean build of that stage (not shipped). Method: reading only, as
before. Nothing in this report above this section was changed.

Versions re-verified (sha256):
- `FORMALIZATION.md`: `b9ed56f856bc0dc0c96f652adb70d81062ed6014f53ce0d5f14383ba3901d3fa`.
- `NOVELTY.md`: `d5b9ba7be4632e30b8a5cdec060544db164f82a32eef659c1e7218774a7e61c6`.
- Part 9 of `AUDIT_RESOLUTION.md`: `a57b2c01a7942e5e47bf94cd125132f836eeadd55a80d57be5ca69519b45d3aa`.
- `PaperIII/Prop33.lean`: `d8a195d7f41cce7068d3c3a8611a2b7f3f546cdb10c054468e39ea3103ee23bd`.
- `PaperIII/Main.lean`: `ad01cd911632586c234a2c3293080ecd5ba9431df12cb0cde70789dfd3674455`.

#### (a) The edits resolve the findings

- **Should-Fix 1** is resolved. `FORMALIZATION.md:352–354` now calls the choice of `τ ∉ {0, 1}`
  "one place where an infinite field is used". It adds that infinitude is also used through Lemma 3.1,
  `crk Q + crk R ≤ r`, `Δ ≥ 1` and generic points. This matches the code (`Alt3Class.lean:134`, `:138`, `:175`,
  `:186`, `:213`, `:308`, `:311`, `:508`, `:555`, `:558–559`).
- **Should-Fix 2** is resolved. `FORMALIZATION.md:355–356` now says that the values of `u, q₀, q₁` at
  `diag(I₂, 0)`, `B₁`, `B₂` form a unitriangular matrix. They do: the rows are `(1, u(B₁), u(B₂))`,
  `(0, 1, 0)` and `(0, 0, 1)`, which is what `Alt3Class.lean:481–504` uses.
- **Should-Fix 3** is resolved as asked. `NOVELTY.md:6–9` now names both results that the paper cites
  rather than proves. The new parenthetical overstates what is formalized; see the new finding below.
- **Nit 1** is resolved. The `alt3Type_full` docstring (`Prop33.lean:170–171`) now says that
  `Alt3Classification K` is proved over every infinite field in `Alt3Class.lean`. This is correct. The module
  header `:13–15` and the docstring `:152` are unchanged; as noted before, they are still literally true.
- **Nit 2** is resolved. `alt3_normal` is now named in the `Main.lean` summary (`:100`). Re-running the comparison
  shows that every printed theorem except `ilog_tower` and `ilog_strictMono` is named there, so
  `FORMALIZATION.md:7–8` is now exact.
- **Nit 3** is resolved. `FORMALIZATION.md:411–413` now says that `ncrkBound_five` uses the
  classification in all three of its cases: both blocks in `(2, 2)`, and the block of commutative rank 2 in
  `(2, 3)` and `(3, 2)`. This matches `Prop33.lean:687`, `:689` and `:697`.
- **Nit 4** is resolved. `FORMALIZATION.md:377` now credits the earlier paper for `r = 4`.
- **Nit 5** is resolved. `FORMALIZATION.md:343–345` now says that the earlier paper cites a lemma on
  spaces of rank-1 matrices from another source, which matches earlier paper `main.tex:424` and `:435`, and
  that this argument replaces it. Read together with the preceding bullet (`:337–338`, the size-1 minimal
  compressions from `Δ ≥ 1`), this is accurate.
- **Nit 6** is resolved. `NOVELTY.md:25–26` now names the results that hold with no named input: the base
  cases of Theorem 1.2 (1), Lemma 3.4, and Theorem 1.2 (1)–(3) for matrix spaces. This matches
  `FinalForms.lean`.
- **Nit 7** is resolved. The `koszul2` entry (`FORMALIZATION.md:101`) is now marked "over every
  field", which is correct: its section has no `[Infinite K]`.
- **The resolution note.** Its descriptions of all the changes are accurate, and so is its account of the
  rebuild (see (c)).

#### (b) The source changes are docstring-only

- `Prop33.lean`. The audited version is byte-identical to the stage 8 copy: both have sha256 `c43c8b8c…`, as
  recorded in the logs of the first clean build (not shipped). Against it, the only change is lines 170–171. These lie inside the `/-- … -/`
  docstring of `alt3Type_full`.
- `Main.lean`. I rebuilt the audited text by reverting the new three-line passage to the earlier two lines. The
  result has exactly the audited sha256 `05e1c559…f038d`. Against it, the only change is lines 100–102. These
  lie inside the module docstring (`/-! … -/`, lines 19–110).
- The other 31 files of `src/` have the same hashes as in the audited build. The two `SOURCES.sha256` files
  differ only in the lines for `Main.lean` and `Prop33.lean`.

#### (c) Build evidence in the logs of the final clean build of that stage (not shipped)

- `sha256sum -c` of its `SOURCES.sha256` against `src/` passes for all 33 entries. `src/` holds exactly 33 files,
  and its `DEPS.txt` is identical to `src/DEPS.txt`.
- `RESULTS.txt` has 32 module lines, all `rc=0`, between `START` and `ALLDONE`, in an order consistent with
  `DEPS.txt`.
- The `.time` files:
  - all 32 show `Exit status: 0`;
  - all use the same compile command as before (`-DElab.async=false -DautoImplicit=false
    -DrelaxedAutoImplicit=false --threads=1`);
  - all write into one fresh output directory.
- Every `.out` file is empty except the axiom output. That output has 125 lines, all standard: 120 are
  `[propext, Classical.choice, Quot.sound]` and 5 are `[propext, Quot.sound]`. It is byte-identical (`cmp`)
  to the axiom output of the audited build.
- `src/` still contains no `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `implemented_by`, `extern`,
  `unsafe`, `opaque`, `macro`, `elab`, `syntax`, `run_cmd`, `#eval` or `ofReduceBool`.

#### (d) Wording

- The three docs (`FORMALIZATION.md`, `NOVELTY.md`, Part 9 of `AUDIT_RESOLUTION.md`) contain none of the
  following:
  - absolute paths;
  - internal build or work names;
  - the generic phrase about labs;
  - infrastructure jargon;
  - claims beyond what is proved.

#### New finding

- **Should-Fix (new; doc only, no rebuild).** `NOVELTY.md:8–9` says "the classification of matrix spaces of
  rank at most 2 (proved here following the self-contained proof in the earlier paper)".
  - What is proved here is only the consequence that the paper uses: a space with `crk = 2` and `ncrk = 3` is the
    full `Alt₃` in a `3 × 3` block, the "only if" direction (`alt3Classification`).
  - The full four-type classification of spaces of rank at most 2 is not formalized, and neither is the "if"
    direction.
  - The same doc is precise elsewhere (`:23–24`, and `:33–35`, which separates "the classification … or the
    consequence used here"), as is the delta (table row `:52`, note 20 `:330–332`).
  - Suggested wording: "… and the classification of matrix spaces of rank at most 2 (its consequence used by the
    paper, for `crk = 2` and `ncrk = 3`, is proved here following the self-contained proof in the earlier
    paper)".
- **Nit (cosmetic, optional).** Two lines in `FORMALIZATION.md` break the doc's usual line wrapping;
  both render correctly in Markdown.
  - `:101`, the `koszul2` entry, is 130 characters long.
  - `:377–379` breaks after "Here they are".

#### Verdict after re-verification

**PASS after one doc-only fix.**
- The Lean side and the build evidence pass. The two source changes are docstring-only, and the new clean build
  is complete, with axiom output identical to the audited build.
- All earlier findings are resolved.
- One new Should-Fix remains: one parenthetical in `NOVELTY.md:8–9`. Fixing it needs no change to a Lean
  file and no rebuild.

### Final check

Reading only. Nothing in this report above this section was changed.

Versions checked (sha256):
- `FORMALIZATION.md`: `202046d19a0aca4fa66713a718ba34b40ee34ec8276c326d93aa6fb7311cfcac`.
- `NOVELTY.md`: `23f7e77d2ca9c4a4a1ae806973a74c99063b864c917d54c995094541f8d4b6c5`.
- Part 9 of `AUDIT_RESOLUTION.md`: `c884d9e0cb8573724eaa2e88baf9599e79ef7015d88f253fd1cf5fbbd0556aad`.

Findings:
- **The new Should-Fix is resolved.** `NOVELTY.md:8–9` now says that the consequence of the classification
  used by the paper, for `crk = 2` and `ncrk = 3`, is proved here, not the classification itself. This matches
  `alt3Classification` and agrees with `:23–24` and `:33–35`.
- **Cosmetic nit resolved.** The `koszul2` entry (`FORMALIZATION.md:101–102`) and Differences item 3
  (`:377–379`) are rewrapped. Item 3 now says "the consequence of the classification that they use", which is
  accurate. The only lines over the usual width are table rows and lines that predate these edits.
- **The resolution note** records these edits accurately (Part 9 of `AUDIT_RESOLUTION.md`, "After re-verification").
- **Sources are unchanged** since the final clean build. `sha256sum -c` of that build's `SOURCES.sha256` against
  `src/` passes for all 33 entries, and `src/` holds exactly 33 files. So the build evidence of the
  re-verification still applies.
- **Wording.** The three docs still contain no absolute paths, no internal build or work names, no generic
  phrase about labs, no infrastructure jargon, and no claims beyond what is proved.

**Verdict: PASS.** No open findings remain.

# Part 10 (stage 10)

### Audit of stage 10: Lemma 2.1 and Theorem 1.2 (1)–(3) over every field (`PaperIII/AnyField.lean`)

Scope: the new module `src/PaperIII/AnyField.lean`, the edits to `src/PaperIII/Main.lean`,
`src/AxiomsCheck/PaperIIIAxioms.lean` and `src/DEPS.txt`, the logs of the first clean build, and the documents
`FORMALIZATION.md` and `NOVELTY.md`. I compared against the paper source (lines 80, 132–172,
224–262) and checked Mathlib lemma statements as text. I did not build anything.

Diff against stage 9: `diff -rq` of the two source trees shows only `PaperIII/AnyField.lean` (new),
`PaperIII/Main.lean` (one import, one docstring bullet), `AxiomsCheck/PaperIIIAxioms.lean` (12 new
`#print axioms` lines) and `DEPS.txt` (new line for `AnyField`, plus `AnyField` as a dependency of `Main`).
Nothing else in the sources changed.

---

### (a) Statements: PASS (one wording nit, shared with (d))

- **`bc K L` is `L ⊗_F K`** (`src/PaperIII/AnyField.lean:39-41`). It is the `K`-span of `{A.map (algebraMap F K) | A ∈ L}`
  in `Matrix m n K`. Over a field, `L ⊗_F K → Mat(F) ⊗_F K ≅ Mat(K)` is injective, so this span is the paper's
  `L_K`. The docstring describes it correctly.
- **`crk (bc (AlgebraicClosure F) L)` is the paper's `crk(L)`.** `crk` (`src/PaperIII/Defs.lean:28-29`) is the sup of
  ranks of the members of the space. For `bc F̄ L` this is `max_{A ∈ L ⊗ F̄} rank A`, which is the paper's
  definition (paper line 80). The set is nonempty and bounded by `card n`, so the `sSup` is a maximum.
- **`IsCompression`/`ncrk` over `K` for `bc K L`** match the paper's `(p, q)`-compressions of `L_K`:
  `Y = W^⊥` with `p = dim Y`, `q = codim U`. This holds because "`A(U) ⊆ Y` for every `A ∈ L_K`" is
  equivalent to the paper's `W(A(U)) = 0`.
- **Lemma 2.1.** `ncrk_bc_le` (`:168`) assumes only `[Algebra F K]`. `ncrk_le_ncrk_bc` and `ncrk_bc_eq`
  (`:227`, `:343`) also assume `[Algebra.IsAlgebraic F K]`. The paper's Lemma 2.1 is the case `K = F̄` of the
  second equality, without `PR_F`. The Lean statement is that equality, generalized to every algebraic `K/F`.
- **The `_anyField` theorems** (`:354-406`).
  - Hypotheses: `F` is any field, with no `Infinite`, `Fintype` or characteristic assumption. `m n : Type`
    are finite with decidable equality, and `L` is an `F`-submodule of `Matrix m n F`. The conditions
    `7 ≤ r`, `1 ≤ r`, `Rseq κ ≤ r`, `tower (κ+4) ≤ r` and `tower 5 < r` are on `r = crk(bc F̄ L)`, as in the
    paper (Theorem 1.2 (1)–(3), lines 151, 160–163, 165–170).
  - No hypothesis is vacuous, and there is no hidden extra assumption.
  - The conclusions bound `ncrk L`, i.e. `ncrk_F(L)` over `F`, as claimed. The paper's `ncrk(L) := ncrk_F̄(L)`
    and `ncrk_F̄ ≤ ncrk_F`, so these statements are at least as strong as the paper's Theorem 1.2 (1)–(3)
    upper bounds. For (2) they are exactly the paper's displayed form `ncrk_F(L) = ncrk(L) ≤ …`, minus
    `PR_F`.
  - The truncated subtraction `(2r − ncrk L : ℕ)` in (3) does not weaken anything. If `ncrk L > 2r`, the
    right side is `0` and the statement would be false, so the theorem also implies `ncrk L ≤ 2r`.
- **Nit A1 (wording).** The summary phrase "Theorem 1.2 (1)–(3) for matrix spaces over every field" is
  slightly broader than what is proved. The limit statement `Δ(r)/log r → ∞` of Theorem 1.2 (3) has no
  `_anyField` form: `defectK_div_log_tendsto_final` stays over a fixed infinite field. The table row
  `FORMALIZATION.md:66` lists the lifted statements precisely and is correct. The phrase occurs at
  `src/PaperIII/AnyField.lean:12` and `:22-23`, `src/PaperIII/Main.lean:111`, `NOVELTY.md:34-36` and
  `FORMALIZATION.md:130-131`, `:428-429` and `:471-472`.
  **Fix:** write "the bounds of Theorem 1.2 (1)–(3)" there, or add "(all its bounds; the limit
  `Δ(r)/log r → ∞` remains over infinite fields, `defectK_div_log_tendsto_final`)".

### (b) Proofs: PASS with nits

- **Forbidden constructs.** A grep over all 34 source files finds no `sorry`, `admit`, `axiom`,
  `native_decide`, `set_option`, `implemented_by`, `extern`, `unsafe`, `run_cmd` or `#eval`.
- **Axioms.** All 12 new declarations (`act`, `blowup_aux`, `blowup`, `ncrk_bc_le`, `ncrk_le_ncrk_bc`,
  `ncrk_bc_eq` and the six `_anyField` forms) depend on `[propext, Classical.choice, Quot.sound]`
  (the axiom output of the first clean build, last 12 lines).
- **The argument is correct.** I checked each step:
  - `blowup_aux` (`:65-150`) is induction on `d = dim S`.
    - Base case: `S = ⊥` forces `U = ⊥`.
    - Step: pick `f` with `f s ≠ 0` for some `s ∈ S`. Then `S' = S ⊓ ker f` has dimension `d`, by
      rank–nullity of `f|_S` with range `⊤`.
    - `U' = U ⊓ ker πn` has entries in `S'`, and `act A` maps `U'` into `W' = W ⊓ ker πm`, because
      `πm ∘ act A = A ∘ πn` (`hact`).
    - `(πn U, πm W)` is a compression of `L`, which gives `ncrk L ≤ dim πm W + (b − dim πn U)` with
      `dim πn U ≤ b`.
    - Adding this to the induction hypothesis, and using rank–nullity on `U` and `W`, gives the
      `(d+1)`-statement.
  - `ncrk_le_ncrk_bc` (`:227-340`):
    - `K₀ = F(S)`, where `S` holds the coordinates of the bases of `U*`, `Y*` and the coefficients `c`. It is
      finite-dimensional because `K/F` is algebraic.
    - `u'` is `K₀`-independent, so `dim_{K₀} U = u`; also `dim_{K₀} W ≤ w`.
    - `L` maps `U` into `W` (expand `A` in the basis `bL`).
    - `blowup` with `V = K₀`, together with the tower law, gives `e(u + ncrk L) ≤ e(w + b)` with `e > 0`.
    - Hence `ncrk L ≤ w + b − u`.
  - `ncrk_bc_le` (`:168-224`): the base change of a minimal compression is a compression of `L_K` of no
    larger size.
- **Note 21 against the Lean proof.** Note 21 (`FORMALIZATION.md:372-397`) describes the proof
  accurately in its structure: the choice of `K₀` and how it differs from the paper, the induction on
  `dim S` with a linear form, the replacement of the paper's averaging by summation, the final cancellation
  by `e`, and the use of `ncrk_le_ncrk_bc` at `F̄` with the `_final` forms. It is also mathematically
  correct.
- **Nit B1.** `FORMALIZATION.md:389-390` says: "The kernels `U ∩ ker f`, `W ∩ ker f` have entries in
  `S ∩ ker f`". The Lean proof never constrains the entries of `W`: the only hypothesis is
  `∀ z ∈ U, ∀ j, z j ∈ S` (`AnyField.lean:67`), and `W ∩ ker f` is just the new target. (The
  sentence fits the separate package's version, which does require both spaces to have entries in the
  subspace.)
  **Fix:** "`U ∩ ker f` has entries in `S ∩ ker f`, of dimension `d − 1`, and `L` maps it into `W ∩ ker f`. No
  condition on the entries of `W` is needed."

### (c) Build: PASS

- The results file of the first clean build: 33 modules (32 under `PaperIII/` plus `AxiomsCheck/PaperIIIAxioms.lean`), all
  `rc=0`, then `ALLDONE`. Every module has its own start and end time in this run. The start times respect
  `DEPS.txt` (no module starts before a dependency ends). The `import` lines of every module match
  `DEPS.txt` exactly.
- All 32 `PaperIII_*.out` files are empty. The only non-empty compiler output is
  `AxiomsCheck_PaperIIIAxioms.out`. Every `*.time` file shows `Exit status: 0` and contains no extra
  (stderr) lines.
- `AxiomsCheck_PaperIIIAxioms.out` has 137 lines, one per `#print axioms` line in the same order, with 137
  distinct names. 132 lines report `[propext, Classical.choice, Quot.sound]` and 5 report
  `[propext, Quot.sound]`. No other axiom appears.
- The 137 names are the theorems named in `src/PaperIII/Main.lean` (docstring and declarations) plus
  `ilog_tower`, `ilog_strictMono`, `blowup_aux` and `act`. This matches `FORMALIZATION.md:7-9`.
- **Hashes.** The sources match the source hashes of the first clean build for all 34 files, and no source
  file is missing from the list.
  - All source modification times precede the build start.
  - The dependency list recorded with the first clean build is identical to `src/DEPS.txt`.

### (d) Documents: FAIL (one required wording fix), otherwise nits

**D1 (required).** `NOVELTY.md:48-50`: "This package proves the compression part of Lemma 2.1
independently, with its own definitions and a different form of the filtration argument (induction on the
dimension of the space of entries)."
- The sentence follows a sentence about the separate package, so it reads as a contrast with that package.
  That contrast is false. The separate package's descent (`lean/MLNC/FieldInvB.lean`, theorem `descent`) is
  itself an induction on the dimension `e` of an `F`-subspace `E₁ ⊆ K` that contains all coordinates. It
  picks a functional nonzero on `E₁`, passes to kernels, and compares with the image compression. That is
  the same form as `blowup_aux`.
- The real contrast is with the paper's filtration by coordinates in an `F`-basis plus averaging. Note 21
  states that contrast correctly.
- "Independently" also overstates. The stage 10 descent follows the same construction: the same generator set,
  and the same basis and coefficient extraction. The wording at `FORMALIZATION.md:480-482`
  ("proves the compression part of Lemma 2.1 itself, with its own definitions, so that it stays standalone")
  is accurate.
- **Fix:** replace the sentence with: "This package proves the compression part of Lemma 2.1 itself, with its
  own definitions, so that it stays standalone. The filtration argument has the same form in both packages
  (induction on the dimension of the space of entries), in place of the paper's filtration by coordinates and
  averaging."

**D2 (nit, stale).** `FORMALIZATION.md:413-417` ("One field"). The bullets "Matrix-space statements are
over one field `K`, and `crk` is the largest rank over `K`" and "… the matrix-space forms of Theorem 1.2
(1)–(3) assume `K` infinite" are no longer true for the `_anyField` forms. Those take `L` over `F` and `crk`
over `F̄`, and do not assume `F` infinite.
**Fix:** add "except the `_anyField` forms (`AnyField.lean`), which take a matrix space over any field `F` and
its commutative rank over `F̄`", and "(except the `_anyField` forms)" after "Theorem 1.2 (1)–(3)".

**D3 (nit).** Same as A1: the phrase "Theorem 1.2 (1)–(3) … over every field" leaves out the limit statement.
Fix as in A1.

**D4 (nit).** Same as B1: note 21 says `W ∩ ker f` has entries in `S ∩ ker f`. Fix as in B1.

**D5 (optional).** The paper's abstract says that minimal compression size "is invariant under arbitrary field
extensions". Lemma 2.1 and the Lean prove equality only for algebraic extensions, and `≤` for every
extension. The documents do not claim more, but a reader comparing with the abstract may assume more.
**Fix:** add under "Not formalized": "equality `ncrk_K(L_K) = ncrk_F(L)` for non-algebraic `K/F` (only `≤`,
`ncrk_bc_le`)".

**Checked and accurate:**
- The counts: 137 declarations (stage 9 had 125, plus 12 new), and 33 modules (32 + 1).
- The removal of every "Lemma 2.1 not formalized" and "finite fields not covered" claim. The updated
  "Not formalized" items at `FORMALIZATION.md:469-476` are correct.
- The `bc`, `act` and `crk`/`ncrk` identifications at `FORMALIZATION.md:25-31`.
- Table rows 63-66. Row 66's list of lifted statements matches the six theorems.
- The Mathlib claim in `NOVELTY.md:42-45`: `linearIndependent_algebraMap_comp_iff` exists at this commit
  and is used at `AnyField.lean:180`.
- The description of the separate package's Lemma 2.1:
  - `lem_field_invariance` proves `partitionRank M = ncrk_F = ncrk_F̄` for `d = 1`, and `ncrk_le_ncrk_ext` covers
    every algebraic `K/F`.
  - Its finite subextension is generated by the coordinates of both bases and the coefficients `λ_{tik}`. It
    is built as `Algebra.adjoin`, which equals the generated subfield because the generators are
    algebraic. So "the same choice of a finite subextension" is fair.
- **Wording rules.** Neither document contains any of the excluded terms, internal names, absolute paths or
  infrastructure jargon. The new docstrings in `AnyField.lean` and `Main.lean` are also clean.

### (e) Mathematical soundness of the every-field claim: PASS

- **`Algebra.IsAlgebraic F (AlgebraicClosure F)`** is a global instance
  (`AlgebraicClosure.isAlgebraic`, Mathlib `FieldTheory/IsAlgClosed/AlgebraicClosure.lean:179`). It uses the
  canonical `Algebra F (AlgebraicClosure F)`, the same instance that `bc (AlgebraicClosure F) L` elaborates
  with, so no instance mismatch is possible.
- **`Infinite (AlgebraicClosure F)`.** The `_final` theorems need `[Infinite K]`
  (`src/PaperIII/FinalForms.lean:28`). The instance comes from `AlgebraicClosure.isAlgClosed` (`:203`) together
  with `instance [IsAlgClosed K] : Infinite K` (Mathlib `FieldTheory/IsAlgClosed/Basic.lean:381`). The module
  compiled with no messages, so it was synthesized. No `Infinite F` is required anywhere in
  `AnyField.lean`.
- **Tower law.**
  - `Module.finrank_mul_finrank` (Mathlib `LinearAlgebra/Dimension/Free.lean:68`:
    `finrank F K * finrank K A = finrank F A`) is applied with `A = U` and `A = W`, which are
    `K₀`-subspaces seen as `F`-spaces. This gives `dim_F U = e·u` and `dim_F W = e·dim_{K₀} W ≤ e·w`.
  - The cancellation needs `e > 0`. That comes from `Module.finrank_pos`, using
    `FiniteDimensional F K₀` (`IntermediateField.finiteDimensional_adjoin`, with integrality from
    algebraicity). The same instance feeds `blowup`'s `[FiniteDimensional F V]`. So the inequality is not
    the degenerate `finrank = 0` case.
- **The chain is sound.** It is `ncrk_F(L) ≤ ncrk_F̄(L_F̄)` (descent), then
  `ncrk_F̄(L_F̄) ≤ bound(crk(L_F̄))` (the `_final` theorems over the infinite field `F̄`, applied to the
  matrix space `bc F̄ L` with the same index types `m`, `n`).
- **Informational, about the paper.** The abstract says the filtration lemma gives invariance "under arbitrary
  field extensions". Lemma 2.1 as stated and proved (lines 224–262) covers only `F̄`, or algebraic
  extensions. Non-algebraic extensions need an extra step (for example, comparing `F̄ ⊆ K̄` by a
  Nullstellensatz argument, or citing FR04). This does not affect any stage 10 claim.

---

### Overall verdict

The Lean deliverable passes. The statements are faithful to the paper's Lemma 2.1 (without `PR_F`) and to
the upper bounds of Theorem 1.2 (1)–(3) over every field, with `crk` over `F̄`. The proofs are correct, use
only standard axioms, and contain no forbidden constructs. The build is clean, and the hashes match the
current sources.

The documents need one required wording correction (D1, the comparison with the separate package in
`NOVELTY.md:48-50`) and should take the nits A1/D3, B1/D4 and D2 (D5 optional).

**Overall: PASS after D1 is fixed.** The Lean needs no changes. The only Lean-side edits suggested are the
docstring wording of A1 in `AnyField.lean` and `Main.lean`, which would require a rebuild only if applied
to the sources.

---

### Re-verification

Scope: Part 10 of `AUDIT_RESOLUTION.md`, the revised `NOVELTY.md` and `FORMALIZATION.md`, the
revised docstrings in `src/PaperIII/AnyField.lean` and `src/PaperIII/Main.lean`, and the new clean build
the logs of the final clean build of that stage (not shipped).

#### (1) Fixes: all applied correctly, no new inaccuracy

- **D1** (`NOVELTY.md:46-53`). The contrast with the separate package is gone. The new text says this
  package proves the compression part "itself, with its own definitions, so that it stays standalone". It
  also says the filtration argument "has the same form in both packages (induction on the dimension of the
  space of entries), in place of the paper's filtration by coordinates and averaging". This matches
  `blowup_aux` and the separate package's `descent`.
- **A1/D3.** The summary phrase now reads "the bounds of Theorem 1.2 (1)–(3)" everywhere I flagged it:
  - `src/PaperIII/AnyField.lean:12` and `:23-24`;
  - `src/PaperIII/Main.lean:111`;
  - `NOVELTY.md:34-36` and `:51`;
  - `FORMALIZATION.md:66`, `:130-131`, `:432-433` and `:476-477`.

  `FORMALIZATION.md:132-133` adds that the limit `Δ(r)/log r → ∞` is stated for the least defect
  over one infinite field (`defectK_div_log_tendsto_final`) and has no `_anyField` form. This is correct.
- **B1/D4** (`FORMALIZATION.md:391-392`). Note 21 now says that `U ∩ ker f` has entries in
  `S ∩ ker f`, of dimension `d − 1`, that `L` maps it into `W ∩ ker f`, and that no condition on the
  entries of `W` is needed. This matches `AnyField.lean:65-150`.
- **D2** (`FORMALIZATION.md:416-421`). Both "One field" bullets now except the `_anyField` forms. This
  is correct.
  - Optional nit: the Lemma 2.1 statements `ncrk_bc_le`, `ncrk_le_ncrk_bc` and `ncrk_bc_eq` also involve two
    fields. "except the statements of `AnyField.lean`" would cover them as well. This is not an inaccuracy,
    since those results are about field extensions by definition.
- **D5** (`FORMALIZATION.md:478-479`). "Not formalized" now lists equality for non-algebraic `K/F`
  (only `≤`, `ncrk_bc_le`). This is correct.
- **Cosmetic only, no fix required:**
  - Some reflowed lines break oddly or run long: `src/PaperIII/Main.lean:111-113` ("finite or / infinite,"),
    `FORMALIZATION.md:392` (176 characters), `:433-434`, and `NOVELTY.md:52`.
  - All render correctly as Markdown or docstrings.
- **Wording rules.** The revised documents and Part 10 of `AUDIT_RESOLUTION.md` contain none of the excluded terms,
  internal names, absolute paths or infrastructure jargon.

#### (2) Source changes: comment-only

- The source hashes of the first and the final clean builds differ only in `./PaperIII/AnyField.lean`
  and `./PaperIII/Main.lean`.
- I compared both files against the exact copies submitted for the first build, whose hashes `642d808b…` and
  `8527166a…` equal the audited ones. The differences are:
  - `AnyField.lean`: lines 12-13 and 23-25, inside the module docstring `/-! … -/` (lines 8-26);
  - `Main.lean`: line 111, split into 111-112, inside the module docstring (lines 20-117).
- No declaration, statement, proof, import or attribute changed. `DEPS.txt` and
  `AxiomsCheck/PaperIIIAxioms.lean` are unchanged.

#### (3) The final clean build is clean

- The results file of the final clean build: 33 modules, all `rc=0`, then `ALLDONE`. Every module was recompiled in this run,
  and the start times respect `DEPS.txt`.
- All 32 `PaperIII_*.out` files are empty, and only `AxiomsCheck_PaperIIIAxioms.out` is non-empty. Every
  `*.time` file shows `Exit status: 0` with no extra (stderr) lines.
- `AxiomsCheck_PaperIIIAxioms.out` has 137 lines: 132 report `[propext, Classical.choice, Quot.sound]` and 5
  report `[propext, Quot.sound]`. It is byte-identical to the axiom output of the first clean build.
- **Hashes.**
  - The sources match the source hashes of the final clean build for all 34 files.
  - The dependency list recorded with the final clean build equals `src/DEPS.txt`.
  - The source modification times precede the build start.
- No `sorry`, `axiom`, `native_decide` or `set_option` appears in the sources.

#### (4) Part 10 of `AUDIT_RESOLUTION.md` is accurate

- Items 1-5 describe the applied fixes correctly.
- The claims "comments only", "33/33 modules", "no compiler messages apart from the `#print axioms` output",
  "137 declarations with standard axioms only" and "only those two source files differ from the first clean
  build" are all verified above.
- "8,890 lines" equals the total line count of the 33 `.lean` sources.

#### Re-verification verdict

**PASS.** All required and optional fixes are applied correctly and introduce no new inaccuracy. The source
changes are comment-only, and the final clean build is clean with 137 standard-axiom declarations and hashes
matching the current sources. The resolution note is accurate.

All five areas are now PASS: (a) statements, (b) proofs, (c) build, (d) documents and (e) soundness. The
remaining items are one optional wording nit (D2 scope) and cosmetic line wrapping.

# Part 11 (stage 11)

### Audit of stage 11: Theorem 1.2 (4), order-3 slice rank over every field (`PaperIII/SliceRank.lean`)

Scope: the new module `src/PaperIII/SliceRank.lean`, the edits to `src/PaperIII/Main.lean`,
`src/AxiomsCheck/PaperIIIAxioms.lean` and `src/DEPS.txt`, the logs of the clean build of that stage (not shipped), and the documents
`FORMALIZATION.md` and `NOVELTY.md`. I compared against the paper source (line 80, the slice-rank
paragraph at line 128, Theorem 1.2 at lines 132–172 with part (4) at lines 161–166, and the proof of part (4)
at line 612) and checked the Mathlib lemmas used as text at commit `56a00585`. I did not build anything.

Diff against stage 10: `diff -r` of the two source trees shows only:
- `PaperIII/SliceRank.lean` (new);
- `PaperIII/Main.lean`: one `public import PaperIII.SliceRank` and one five-line docstring bullet;
- `AxiomsCheck/PaperIIIAxioms.lean`: 10 new `#print axioms` lines (`sliceRank_le_card`, `sliceRank_spec`,
  `sliceRank_le_ncrk`, `genRank_eq_crk` and the six bounds);
- `DEPS.txt`: a new line `PaperIII/SliceRank.lean PaperIII/AnyField.lean`, and `SliceRank` added to `Main`'s line.

Nothing else in the sources changed. The import matches the `DEPS.txt` line.

---

### (a) Statements: PASS

- **`IsSlice`** (`src/PaperIII/SliceRank.lean:42-45`) is the standard rank-1 slice. Its three disjuncts are
  `S_{ijk} = u_i M_{jk}`, `u_j M_{ik}` and `u_k M_{ij}`, with `u` and `M` taking values in `F`. This is the
  paper's "tensors of the form `u ⊗ M` along any of the three modes" (main.tex:128). The zero tensor counts as
  a slice (`u = 0`). That is harmless for a minimum.
- **`sliceRank`** (`:48-49`) is `sInf {s | ∃ f : Fin s → tensor, (∀ t, IsSlice (f t)) ∧ ∑ t, f t = T}`. It
  is not degenerate.
  - The set is nonempty for finite `a`. `sliceRank_spec` (`:67-78`) exhibits the decomposition
    `T = ∑_i e_i ⊗ T_{i,·,·}` into `card a` mode-1 slices and applies `Nat.sInf_mem`. So the value is an
    attained minimum.
  - `sliceRank_le_card` (`:57-63`) shows that no decomposition indexed by any finite type is shorter.
  - Together the two results characterize `sliceRank T` as the least length of a slice decomposition with
    entries in `F`. That is `SR_F(T)`.
  - Junk value: the definition itself needs no `Fintype`. For index types that are all infinite, the set can
    be empty and `sInf ∅ = 0`. No stated result depends on this. Every bound assumes `a`, `b`, `c` finite,
    and `sliceRank_le_ncrk` (which omits `Fintype a`) builds a decomposition explicitly.
- **`slice` and `pencil`** (`:35`, `:38-39`). The slices are taken along the first mode, `T_{i,·,·} ∈ Mat_{b×c}`.
  `pencil T` is their `F`-span, i.e. `{M(x) : x ∈ F^a}` with `M(x) = ∑ᵢ xᵢ T_{i,·,·}`. This is the paper's
  `L := M(F^a)` (main.tex:612) in the paper's orientation: columns are indexed by `c`, and the compression
  data `U ≤ F^c`, `Y ≤ F^b` give `p = dim Y`, `q = codim U` (`src/PaperIII/Defs.lean:31-38`).
- **`genRank K T`** (`:52-53`) is `sSup {rank(∑ᵢ xᵢ • T_i^K) : x ∈ K^a}`. The ranks are bounded by `card c`
  and the set is nonempty, so the `sSup` is a maximum. At `K = AlgebraicClosure F` this is exactly the paper's
  `r := max_{x ∈ F̄^a} rank M(x)` (main.tex:161). `genRank_eq_crk` (`:146-147`) identifies it with
  `crk (bc K (pencil T))` for every extension `K`, and hence with the paper's `crk(L)` (main.tex:80) at `K = F̄`.
- **The bounds** (`:184-239`) take any field `F`, with no `Infinite`, characteristic or perfectness
  assumption. The index types `a b c : Type` are finite, with `DecidableEq b`, `DecidableEq c`. These are data
  instances that are not mentioned in the statements and are needed only by the `_anyField` lemmas, so they
  are harmless.
  - `sliceRank_le_ncrk`: `SR_F(T) ≤ ncrk_F(pencil T)`, the paper's covering statement (main.tex:128).
  - `sliceRank_le_H12`: `SR_F(T) ≤ H₁₂(r)`, with no `r ≥ 1` hypothesis. This is correct and slightly
    stronger. At `r = 0` every slice is `0`, so `T = 0` and `SR = 0 = H₁₂(0)`.
  - `sliceRank_le_two_mul_sub_three`: `SR + 3 ≤ 2r` for `r ≥ 7`. This is the paper's `2r − Δ(r)` together
    with `Δ(r) ≥ 3` for `r ≥ 7` (Theorem 1.2 (1)).
  - `sliceRank_log_bound`: `SR + (⌊log₂ r⌋/3 + 1 + 1_{r≥7}) ≤ 2r` for `r ≥ 1`. `Nat.log 2 r / 3` equals
    `⌊(log₂ r)/3⌋`, which is the paper's second term in the `min`.
  - `sliceRank_superlog`: `c_κ ∏_{j=1}^{κ} log₂^{(j)} r ≤ (2r ∸ SR : ℝ)` for `κ ≥ 1`, `r ≥ R_κ`. This is the
    last display of part (4).
  - `sliceRank_superlog_tower` and `sliceRank_logstar`: the forms for `r ≥ T_{κ+4}` and through `log₂*` for
    `r > T_5`. The paper's part (4) implies them through `2r − Δ(r)` and part (3).
  - Truncated subtraction does not weaken the statements. If the left side is positive, `2r ∸ SR ≥ LHS > 0`
    gives the real inequality. If it is not positive, the paper's form follows from `SR ≤ H₁₂(r) ≤ 2r`.
  - The `min(H₁₂(r), …)` of the paper is given by the two separate bounds.
- **Non-vacuity.** Take `a = 1` and `T_{1,·,·} = I_n`. Then `genRank = n`, so each hypothesis `r ≥ 1`, `r ≥ 7`,
  `r ≥ R_κ`, `r ≥ T_{κ+4}`, `r > T_5` is satisfiable. For tensors with `a`, `b`, `c` much larger than `r`, the
  trivial bound `SR ≤ min(a, b, c)` is far weaker than these bounds.
- **Relation to `SR_F(T) ≤ 2r − Δ(r)`.** That form is not stated, and `FORMALIZATION.md:462-465`
  (Differences 4) describes this correctly: `M(r)` over all fields is not defined in the package. Its content
  for a single tensor is `SR_F(T) ≤ ncrk_F(M) = ncrk(M_{F̄})`, with `crk(M_{F̄}) = r`, which is `≤ M(r)` by the
  definition of `M`. In Lean this is `sliceRank_le_ncrk` with `ncrk_bc_eq` and `genRank_eq_crk`, all in the
  package. Every explicit bound of part (4) is stated directly.
- Informational: `a b c : Type` is universe 0, inherited from `bc`'s `{m n : Type}`. Every finite index set is
  equivalent to some `Fin n`, so this is not a mathematical restriction. No fix needed.

### (b) Proofs: PASS

- **Forbidden constructs.** A grep over all 34 source files finds no `sorry`, `admit`, `axiom` (other than
  `#print axioms`), `native_decide`, `set_option`, `implemented_by`, `extern`, `unsafe`, `opaque`, `run_cmd`,
  `#exit`, `elab`, `macro` or `syntax`. `SliceRank.lean` imports only `PaperIII.AnyField`.
- **Axioms.** All 10 new declarations depend on `[propext, Classical.choice, Quot.sound]` (the last 10 lines
  of the axiom output of that build).
- **The argument is correct.** I checked each step.
  - `sliceRank_le_ncrk` (`:89-142`):
    - Take a minimal compression `(U, Y)` via `Nat.sInf_mem`. The set is nonempty by `(⊤, ⊤)`, and `ncrk`
      equals `dim Y + (card c − dim U)`.
    - Take a complement `U'` (`Submodule.exists_isCompl`, Mathlib/LinearAlgebra/Basis/VectorSpace.lean:280),
      so `dim U + dim U' = card c` (`Submodule.finrank_add_eq_of_isCompl`,
      Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.lean:249).
    - Split `e_k = α_k + β_k`. Then `T_{ijk} = (T_i e_k)_j = (T_i α_k)_j + (T_i β_k)_j`
      (`Matrix.mulVec_single_one`).
    - `T_i α_k ∈ Y`, since `T_i ∈ pencil T` and `α_k ∈ U`. Expanding it in a basis `(y_s)` of `Y` gives the
      `dim Y` mode-2 slices `(y_s)_j γ_s(i,k)`.
    - Expanding `β_k` in a basis `(v_l)` of `U'` gives the `dim U'` mode-3 slices `δ_l(k) (T_i v_l)_j`.
    - The slice witnesses (`:116-118`) match the second and third disjuncts of `IsSlice` exactly. The count
      `dim Y + dim U' = ncrk` closes by `omega`.
  - `genRank_eq_crk` (`:146-173`): `bc K (pencil T) = span_K {T_i^K}`. For `⊆`, `span_induction` uses the
    map being additive and `F`-semilinear. For `⊇`, it uses `map_mem_bc`. Then
    `Submodule.mem_span_range_iff_exists_fun` identifies the carrier with `{∑ xᵢ T_i^K}`, and the two `sSup`s
    coincide by `Set.range_comp`. Nothing is assumed about `K`.
  - The six bounds rewrite `genRank` to `crk (bc F̄ (pencil T))` and compose `sliceRank_le_ncrk` with the
    corresponding `_anyField` lemma (`src/PaperIII/AnyField.lean:354-406`, audited with stage 10). The
    super-logarithmic bounds use `Nat.sub_le_sub_left`.
- **Note 22** (`FORMALIZATION.md:415-424`) describes these proofs accurately: the complement, the
  decomposition `e_k = α_k + β_k`, the mode-2 slices from `Y` and mode-3 slices from `U'`, the span argument for
  `genRank_eq_crk`, and the final composition.
  - The paper (main.tex:612) takes the `F`-defined compression of size `ncrk(L)` from Lemma 2.1 and covers by
    adapted bases. The Lean takes a minimal compression over `F` (`ncrk_F`) and then applies the descent
    `ncrk_F ≤ ncrk_{F̄}` inside the `_anyField` forms. This is the same argument with the two steps in the
    other order.
  - Optional nit B1: the last bullet of note 22 could say so. **Fix:** "The bounds then follow from the
    `_anyField` forms applied to the pencil (they contain the descent `ncrk_F(M) ≤ ncrk(M)` of Lemma 2.1, which
    the paper applies before covering)."

### (c) Build: PASS

- The results file of that build lists all 34 modules with `rc=0`, between `START` and `ALLDONE`. Every `.time`
  file records `Exit status: 0`. All 34 compile commands write into this build's own fresh output directory.
  `SliceRank` starts after `AnyField` ends, and `Main` after `SliceRank`.
- Every `.out` file is empty except `AxiomsCheck_PaperIIIAxioms.out`, so there are no compiler messages.
  That file has exactly 147 lines, each of the form `'PaperIII.<name>' depends on axioms: …`:
  - 142 with `[propext, Classical.choice, Quot.sound]`;
  - 5 with `[propext, Quot.sound]`;
  - in the same order as the 147 `#print axioms` lines of `src/AxiomsCheck/PaperIIIAxioms.lean`, with no
    duplicates.
- The sources match the source hashes recorded with the clean build: OK for all 35 entries: 34 `.lean` files and
  `DEPS.txt`. These are all the files in `src/`. The hashes of the source copy that was built, recorded at
  build time, are identical to those hashes. The dependency list of that build is identical to `src/DEPS.txt`.
- **The description of the 147 printed names holds** (`FORMALIZATION.md:7-9`). I compared them by
  script with the identifiers in `src/PaperIII/Main.lean`.
  - Every printed name except `ilog_tower`, `ilog_strictMono`, `blowup_aux` and `act` occurs in the `Main.lean`
    summary. `alt3Classification` occurs as `alt3Classification : Alt3Classification K`.
  - Every theorem named there is printed. The only declared names in the summary that are not printed are the
    definitions `crk`, `ncrk`, `tower`, `logstar`, `BlockStep` and `Bootstrap`, which "the theorems listed"
    excludes.
  - The count is 137 + 10 = 147.

### (d) Documents: PASS with nits

Checked and correct:
- The counts: 147 declarations (`:7`); 34 modules, 33 under `PaperIII/` (`:522`, matching the 33 files).
- The new Definitions paragraph (`:33-41`) and table rows `:77-78`.
- The cross-reference to note 22 (`:145`). Notes 1–22 and Differences 1–6 are numbered consecutively, and
  "note 14", "note 20", "note 21" and "note 22" point to the right notes.
- No document or source refers to a Differences item by number, only "(see Differences)" at `:60`, so the
  renumbering 4→5, 5→6 broke nothing.
- "Theorem 1.2 (4) (slice rank)" is correctly removed from "Not formalized" (`:513`).
- The `Main.lean` bullet (`src/PaperIII/Main.lean:117-121`) and the `SliceRank.lean` docstrings are accurate.
- The NOVELTY bullet `NOVELTY.md:38-39` is accurate. "Mathlib does not define [slice rank]" holds: a
  grep of Mathlib at `56a00585` for `slice rank`, `sliceRank` and `slice_rank` finds nothing.

Public-record wording: PASS.
- Neither document contains the excluded qualifiers or a generic reference to labs.
- There are no lane, agent, session or build-round names, no absolute paths and no infrastructure jargon.

Findings (all nits; none makes a claim false):

- **D1 (stale exception), `FORMALIZATION.md:441-444`** (Differences 3, first bullet). "Matrix-space
  statements are over one field `K`, … except the statements of `AnyField.lean`". `SliceRank.lean` is now a
  second exception: `genRank_eq_crk` relates the pencil over `F` to its base change to any extension `K`, and
  the `sliceRank_*` bounds take a tensor over any field `F` with `r` taken over `F̄`. After the stage 10
  resolution this bullet was meant to cover every two-field statement.
  **Fix:** "… except the statements of `AnyField.lean` and `SliceRank.lean`: … the `_anyField` forms take a
  matrix space over any field `F` and its commutative rank over `F̄`, and the slice-rank bounds take a tensor
  over any field `F` and `r = max_{x ∈ F̄^a} rank M(x)`."
- **D2 (incomplete list), `FORMALIZATION.md:462-465`** (Differences 4). The list of bounds "stated
  directly" omits `SR_F(T) ≤ 2r − 3` for `r ≥ 7` (`sliceRank_le_two_mul_sub_three`). Table row `:78` lists that
  bound under Theorem 1.2 (4).
  **Fix:** add "and `2r − 3` for `r ≥ 7` (from `Δ(r) ≥ 3`)". Optionally also add: "Its content for one tensor,
  `SR_F(T) ≤ ncrk_F(M) = ncrk(M)` with `crk(M) = r`, is `sliceRank_le_ncrk` with `ncrk_bc_eq` and
  `genRank_eq_crk`."
- **D3 (incomplete), `FORMALIZATION.md:503-506`** ("Not formalized", first bullet). "Over a finite
  field `F` they are not needed for the bounds of Theorem 1.2 (1)–(3)". This now also holds for (4).
  **Fix:** "… for the bounds of Theorem 1.2 (1)–(4): those are obtained over `F̄` and carried to `F` by
  Lemma 2.1 (the `_anyField` forms, and for slice rank `SliceRank.lean`)."
- **D4 (cosmetic, line wrap).** The edits left short lines at `FORMALIZATION.md:513` ("… the
  partition-rank bound of" followed by a break) and `NOVELTY.md:4-6` ("tensor). No" followed by
  "statement …"). They render correctly in Markdown. **Fix:** rewrap both paragraphs.
- **D5 (vague attribution), `NOVELTY.md:57`.** The sentence reads "Slice rank appears in other Lean
  developments around the slice-rank method for cap sets."
  - The best-known cap set formalization (Lean 3, 2019) follows Ellenberg–Gijswijt's original formulation,
    not slice rank. As far as I could tell from keyword searches, it does not define slice rank.
  - Keyword searches do return several independent Lean 4 repositories that define slice rank: around Tao's
    slice-rank lemma, and in tensor-rank projects. I did not inspect them.
  - The sentence is plausible but imprecise. **Fix (optional):** "Slice rank is defined in some independent
    Lean projects (around Tao's slice-rank lemma and tensor ranks); Mathlib does not define it."
  - The following claim, "no Lean result bounding slice rank by minimal compression size or by the generic
    rank of the slice pencil", is consistent with what I found.

### (e) Mathematical soundness of the every-field claim: PASS

- **What is bounded.** `sliceRank T` uses slices `u ⊗ M` with `u`, `M` valued in `F`, so it is `SR_F(T)`, as in
  the paper. In general `SR_F(T) ≥ SR_{F̄}(T)`, so bounding `SR_F` is the stronger statement, and it is the one
  proved.
- **The chain** has three links, each proved in the package:
  1. `SR_F(T) ≤ ncrk_F(pencil T)` (`sliceRank_le_ncrk`, every field).
  2. `ncrk_F(pencil T) ≤ ncrk_{F̄}(bc F̄ (pencil T))` (descent `ncrk_le_ncrk_bc`, Lemma 2.1, audited with stage 10),
     followed by the `_final` bounds over the infinite field `F̄`.
  3. `crk(bc F̄ (pencil T)) = genRank F̄ T` (`genRank_eq_crk`).

  Nothing requires `F` infinite, perfect or of any characteristic.
- **The transfer `genRank = crk(bc …)`** is correct. `bc K L` is the `K`-span of the images of `L`. When `L` is
  spanned by the slices, that span equals the `K`-span of the images of the slices: the image map is additive
  and sends `r • A` to `algebraMap r • A^K`. Its members are therefore exactly the `M(x)`, `x ∈ K^a`, and the
  two suprema range over the same set of ranks. This is the paper's identification
  `crk(L) = max_{A ∈ L ⊗ F̄} rank A = max_{x ∈ F̄^a} rank M(x)` (main.tex:80, :161).
- **Orientation.** The pencil is `b × c` with compressions `U ≤ F^c`, `Y ≤ F^b`. A compression of size `p + q`
  yields `p` slices along the second mode and `q` along the third, exactly as in the paper's covering remark.

### Overall verdict

**PASS.** The new module states Theorem 1.2 (4) faithfully: the standard order-3 slice rank over `F`, attained
and not degenerate; `r` taken over `F̄`; all explicit bounds of part (4) together with their tower and `log₂*`
forms; no hidden hypotheses. The proofs are correct and use only the standard axioms. The clean build matches
the current sources. No Lean change is needed. The document nits D1–D3 are recommended. D4, D5 and B1 are
optional.

---

### Re-verification

I checked the documentation fixes listed in Part 11 of `AUDIT_RESOLUTION.md` against `FORMALIZATION.md`
and `NOVELTY.md` (diffed again against the stage 10 versions) and re-ran the source hash check.

**(1) The fixes are applied correctly and add no inaccuracy.**
- **D1** (`FORMALIZATION.md:442-446`). The "One field" exception now covers `AnyField.lean` and
  `SliceRank.lean`. It says that `genRank_eq_crk` relates a space over `F` to its base change, and that the
  slice-rank bounds take a tensor over any field `F` with `r = max_{x ∈ F̄^a} rank M(x)`. Correct.
- **D2** (`:464-469`). Differences 4 now lists `2r − 3` for `r ≥ 7`. It adds that the paper's form, for one
  tensor, amounts to `SR_F(T) ≤ ncrk_F(M) = ncrk(M)` with `crk(M) = r`, given by `sliceRank_le_ncrk`,
  `ncrk_bc_eq` and `genRank_eq_crk`. This is correct: `ncrk(M) ≤ M(r)` holds by the definition of `M`, and
  `ncrk(M)` is the paper's `ncrk` over `F̄`, matching the notation fixed at `:29-31`.
- **D3** (`:508-510`). "Not formalized" now says Theorem 1.2 (1)–(4) and names `SliceRank.lean`. Correct.
- **D4.** `FORMALIZATION.md:517-518` and `NOVELTY.md:4-5` are rewrapped.
- **D5** (`NOVELTY.md:56-58`). The novelty sentence now uses the suggested wording. The claim that Mathlib
  does not define slice rank was checked in the audit.
- **B1** (`FORMALIZATION.md:424-425`). Note 22 now says that the `_anyField` forms contain the descent
  `ncrk_F(M) ≤ ncrk(M)` of Lemma 2.1, which the paper applies before covering. Correct.
- The rest of the diff against stage 10 is unchanged from the audited version:
  - counts 147 and 34/33;
  - table rows `:77-78`;
  - notes 1–22 and Differences 1–6 numbered consecutively;
  - the note 22 cross-reference at `:145`.
- Wording rules: still met in both documents and in the resolution file.
- **Cosmetic nit (optional).** The D5 edit left one overlong line, `NOVELTY.md:57` (121 characters),
  followed by a short line. **Fix:** rewrap lines 56-58. The overlong lines of `FORMALIZATION.md`
  (`:290`, `:327`, `:349-350`, `:461`) were already present in stage 10 and are not new.

**(2) The sources are unchanged.** The sources again match the source hashes recorded with the clean build: OK for
all 35 entries, which are all the files in `src/`. `diff -r` against stage 10 still shows only the four audited
changes. The audited clean build therefore stands.

**(3) The resolution file is accurate.**
- It states correctly that no Lean change was needed. D1–D3 were the recommended fixes and D4, D5 and B1 the
  optional ones.
- Items 1–6 match the edits above.
- Item 4 is true for the two paragraphs flagged in the audit. It does not mention the new overlong line from D5
  (cosmetic only).

#### Re-verification verdict

**PASS.** All six points are applied correctly, with no new inaccuracy. The sources are unchanged and the
resolution file is accurate. One optional cosmetic rewrap remains (`NOVELTY.md:56-58`).

# Part 12 (stage 12)

### Audit of stage 12: lower bounds of the table of Theorem 1.2 (1), and Theorem 1.4 (1)–(2)

Scope: the new modules `src/PaperIII/TableLowerA.lean`, `TableLowerB.lean`, `TableLowerC.lean` and
`DimBounds.lean`; the edits to `src/PaperIII/Main.lean`, `src/AxiomsCheck/PaperIIIAxioms.lean` and
`src/DEPS.txt`; the logs of the first clean build; and the documents `FORMALIZATION.md` and
`NOVELTY.md`.

I compared the work with the paper source:
- line 80: `crk`/`ncrk` over `F̄`;
- lines 141–150: Theorem 1.2 (1), with `M(r)` defined over all fields;
- lines 193–215: Theorem 1.4;
- lines 261–278: the proof of Theorem 1.1 (3);
- line 285: Lemma 3.1;
- line 401: the witness list;
- lines 674–683: the proof of Theorem 1.4 (1)–(2).

I read the Mathlib lemmas as text at commit `56a00585`. I built nothing.

**Diff against the previous version.** `diff -r` of the two source trees shows only:
- three new table modules and the new `DimBounds.lean`;
- `Main.lean`: two `public import` lines and two docstring bullets (`:124-132`);
- `PaperIIIAxioms.lean`: 12 new `#print axioms` lines (`:150-161`);
- `DEPS.txt`: four new lines, and `TableLowerC`, `DimBounds` added to `Main`'s line.

I checked every line of `DEPS.txt` against the actual `import` lines of all 38 files: they agree, and every
`.lean` file appears.

**The table modules are unchanged copies.** The sha256 sums of the three files equal the entries in the
checksum list supplied with the modules, and the supplied copies hash to the same values. Their prefixes are
`b553f223…`, `0b44e6be…` and `bac13b98…`. The note accompanying them says the files were built against a copy of
`PaperIII/Defs.lean` with prefix `0d9144651a2783e7`. This is the hash of `src/PaperIII/Defs.lean`, which is
unchanged since the previous version. I read the supplied files as text only. Its fourth file
(`TableLowerCheck.lean`, an `example` and a `#print axioms`) is correctly not copied.

---

### (a) Statements: PASS with nits

**`thm12_1_lower`** (`src/PaperIII/TableLowerC.lean:430-431`):
`∀ K [Field K] (r : Fin 9), ∃ p q (L : Submodule K (Matrix (Fin p) (Fin q) K)), crk L = r ∧ ncrk L = Mtable r`,
where `Mtable = ![0, 1, 3, 4, 6, 7, 10, 11, 13]` (`:426`).
- `crk` and `ncrk` are the package's definitions from `Defs.lean`:
  - `crk` is the `sSup` of the ranks over the `K`-points of `L`;
  - `ncrk` is the `sInf` of `dim Y + codim U` over `K`-subspaces.
- Nothing is hidden. There are no hypotheses on `K`, and the format `p × q` is existential, as in the
  paper's "over all fields and matrix formats".
- **Fit with the paper's `M(r)`.** The paper defines `M(r)` as a maximum over all fields, with `crk` and `ncrk`
  over `F̄`. A lower bound therefore needs one field. At `K` algebraically closed, the `K`-point `crk` is the
  paper's `crk`, and `ncrk_K = ncrk_{K̄}` trivially. So `thm12_1_lower (AlgebraicClosure F)` is exactly
  `M(r) ≥ Mtable r`. Taking `F = ZMod p` and `F = ℚ` gives it in every characteristic.
- With the upper bound `ncrk_le_H12_anyField` already in the package, and `H₁₂(r) = Mtable r` for `r ≤ 8`, this
  gives the full table. The values are `H₁₂(6) = 6 + H₁₂(3) = 10` and so on. The two halves are not combined
  into one Lean theorem (see the optional suggestion in (d)).
- **Finite `K`.** For a finite `K` the instance is a statement about `crk` over `K`-points. It does not by
  itself state that `crk(L_{K̄}) = r`. That is true for these witnesses, because `rank_altM_le` and
  `rank_Xk_le` hold at every point of every field, including `K̄`. But it is not derived in Lean. The documents
  say only the safe thing (`FORMALIZATION.md:484-485`): over an algebraically closed field this is
  the paper's lower bound. This is acceptable.

**`ncrk_eq_crk_of_finrank_le_two`** (`src/PaperIII/DimBounds.lean:209-210`) and
**`ncrk_le_of_finrank_le_three`** (`:241-242`):
- Hypotheses: `[Infinite K]`, `X : Submodule K (Matrix p q K)` with `p q : Type`, `Fintype`, `DecidableEq`,
  and `finrank K X ≤ 2`, respectively `≤ 3`.
- Conclusions: `ncrk X = crk X`, respectively `ncrk X ≤ crk X + crk X / 2`.
- For natural numbers, `r + r / 2 = ⌊3r/2⌋`.
- Over an infinite field these are Theorem 1.4 (1) and the upper bound of 1.4 (2), with `crk` and `ncrk` over
  `K`.

**The `_anyField` forms** (`:295-297`, `:304-305`):
- Hypotheses: any field `F` and `finrank F L ≤ 2` (respectively `≤ 3`).
- Conclusions:
  - `ncrk L = crk (bc F̄ L) ∧ ncrk (bc F̄ L) = crk (bc F̄ L)`;
  - `ncrk L ≤ crk (bc F̄ L) + crk (bc F̄ L) / 2`.
- This is the paper's Theorem 1.4 (1) and the upper bound of (2) exactly: `dim_F L`, `crk` over `F̄`, and
  both `ncrk_F` and `ncrk`. In the second form only `ncrk_F` is stated, but it equals `ncrk` by `ncrk_bc_eq`.

**No vacuity.** The `Infinite` and `DecidableEq` hypotheses are harmless. `p q : Type` (universe 0) is a
cosmetic restriction, since every finite index type has a copy in `Type`.

**Nits.**
- **A1.** `src/PaperIII/DimBounds.lean:6` is headed "Theorem 1.4 (1)–(2)", but only the upper bound of (2) is
  proved. The body of the docstring (`:15-16`) is precise.
  - The same applies to note 24's heading (`FORMALIZATION.md:449`).
  - **Fix:** in the note, say "Theorem 1.4 (1) and the upper bound of (2)". The source heading can wait for
    the next rebuild.
- **A2.** "`r = 6` … is `Δ(6) = 2`" appears in three places:
  - `src/PaperIII/Main.lean:126-127`;
  - `FORMALIZATION.md:83`;
  - `NOVELTY.md:39`.

  `thm12_1_lower` alone gives `M(6) ≥ 10`, that is `Δ(6) ≤ 2`. That is all the exactness of the threshold
  `r = 7` needs. `Δ(6) = 2` also uses the upper bound `H₁₂(6) = 10`.
  - **Fix (documents):** write "`M(6) ≥ 10`, i.e. `Δ(6) ≤ 2` (so `Δ(6) = 2` with `H₁₂(6) = 10`), and the
    threshold `r = 7` is exact".

### (b) Proofs: PASS

**Forbidden tokens.** I grepped all 38 files for `sorry`, `admit`, `axiom`, `native_decide`, `set_option`,
`opaque`, `unsafe`, `implemented_by`, `extern`, `#eval` and `run_cmd`. There are no hits outside the
`#print axioms` lines.

The table modules use plain `decide` four times (`TableLowerC.lean:277,388,391,408`):
- `BZ * BinvZ = 1`, a 6 × 6 integer matrix identity;
- three binomial and arithmetic facts.

These are allowed. The older `decide` uses (`NormalForm`, `LogGap`, `Thm12Two`) are unchanged.

**Table modules.**
- **The blow-up bound** (`TableLowerA.lean:162-206`) is correct.
  - For a compression `(U, Y)` of `L`, `∑ A_i ⊗ T_i` maps `{z : z(·, j) ∈ U ∀ j}` into the analogous space
    for `Y` (`blowup_mem`). The coordinate identity is at `TableLowerA.lean:168-178`.
  - The dimensions are `s·dim U` and `s·dim Y` (`finrank_colSub`).
  - `rank_le_of_maps` (`:113-122`) then gives `rank ≤ s·(dim Y + n − dim U) = s·ncrk L`.
- **`full_dsum`** (`TableLowerA.lean:384-417`) restricts a compression of `diag(L₁, L₂)` to `(π₁U, Y ∩ (K^{m₁} ⊕ 0))` and
  `(π₂U, Y ∩ (0 ⊕ K^{m₂}))`. It then uses `dim U ≤ dim π₁U + dim π₂U` and `dim Y₁ + dim Y₂ ≤ dim Y`. This is
  correct. `crk_dsum` uses that the maximum is attained (`exists_rank_eq_crk`).
- **`Alt₃`.**
  - `crk = 2`: every member kills `(t, −s, u)`, and `rank Alt₃(1, 0, 0) ≥ 2`.
  - `ncrk = 3`: the blow-up by `(I₂, S₋₁, S₁)` has an explicit integer inverse.
- **`X(2, 5)`.**
  - `rank (w ∧ ·) = C(2p, p)` for `w ≠ 0` (`rank_Xk`, `TableLowerC.lean:232-243`). A diagonal submatrix gives
    `C(2p, p) ≤ rank X_p` and `C(2p, p−1) ≤ rank X_{p−1}`. Then `X_p X_{p−1} = 0` (`Xk_comp`, by the
    antisymmetry `cc_antisymm`) and Sylvester's inequality give equality, with `C(2p+1, p) = C(2p, p) + C(2p, p−1)`.
  - `ncrk = 10` from `blowup_xM` (the blow-up is `B₂`) and `rank_toeplitzB`.
- **`rank_toeplitzB`** (`TableLowerB.lean:423-497`) holds for every `p`.
  - It orders the rows by the injective key `ι + κ·N`.
  - It uses the paper's bijection `Ψ(T, j) = (T ∖ {t_j}, j + p − t_j)`, which is the paper's line 263 in
    0-indexed form.
  - It proves `κ` strictly increasing along off-diagonal nonzeros (`kap_lt`).
  - So the permuted matrix is upper triangular with diagonal `±1`, has unit determinant over `ℤ`, and has full
    rank over every field.
- The witnesses and their assembly (`TableLowerC.lean:432-441`) match the paper's list at line 401. `E ⊕ Alt₃` gives `(3, 4)`,
  `Alt₃²` gives `(4, 6)`, `E ⊕ Alt₃²` gives `(5, 7)`, `E ⊕ X` gives `(7, 11)` and `Alt₃ ⊕ X` gives `(8, 13)`.

**The Krylov argument** (`DimBounds.lean:109-177`) is correct. Let `B₀ = [[P, Q], [R, S]]`, and let `W` be the
span of the images of `Pᵏ Q`.
- `W` is `P`-invariant (`krylov_invariant`), contains `im Q` (`mulVec_mem_krylov`), and is killed by `R`
  because `R Pᵏ Q = 0` (`krylov_ker`).
- For `B = s·diag(I, 0) + t·B₀` and `x` with `x₁ ∈ W`, the first block of `Bx` is
  `s x₁ + t(P x₁ + Q x₂) ∈ W`. The second block is `t(R x₁ + S x₂) = 0`, since `S = 0`.
- So `(W ⊕ K^n, W ⊕ 0)` is a compression. Its size is at most `dim W + (r + n − dim W − n) = r`.
- `S = 0` and `R Pᵏ Q = 0` come from `higher_id` (Lemma 3.1 (1)). The block formula `hB₀mul` uses `hS`.

**Note 24** (`FORMALIZATION.md:449-463`) describes this accurately:
- the pencil;
- `W` invariant, containing `im Q`, killed by `R`;
- the compression `W ⊕ K^{b−r} → W ⊕ 0` of size `r`;
- the case `r = 0` through `ncrk_add_s2_le`;
- part (2) as the paper's argument;
- the transfer through `finrank_bc_le` and `ncrk_bc_eq`.

Part (2) (`:241-261`) is the paper's argument, line 677:
- `blkQ` and `blkR` vanish at `diag(I_r, 0) ≠ 0`, so their images have dimension at most 2;
- part (1) gives `ncrk = crk` on both;
- `crk Q + crk R ≤ r` and `ncrk L ≤ r + ncrk Q`, `ncrk L ≤ r + ncrk R` give `2·ncrk ≤ 3r`.

**The three named helpers.**
- **`exists_pencil`** (`:64-100`) is correct. If `L ⊆ span{A}`, take `B₀ = 0`. Otherwise `A, B₀` are
  independent, their span has dimension 2, lies in `L`, and so equals `L` (`eq_of_le_of_finrank_le`).
- **`finrank_map_add_one_le`** (`:222-237`) is correct. It is rank–nullity for `φ|_L`, whose kernel contains
  `A ≠ 0`.
- **`finrank_bc_le`** (`:271-291`) is correct. `bc K L` lies in the `K`-span of the images of an `F`-basis of
  `L`, which has dimension at most `finrank F L` (`finrank_range_le_card`).
- **`exists_normal_form_dim`** (`:186-197`) is also correct. It transports the dimension through three linear
  equivalences.

**Note 23** (`FORMALIZATION.md:435-448`) is accurate on:
- authorship and unchanged inclusion;
- dependencies on `Defs.lean` and Mathlib only;
- the `PaperIII.TableLower` namespace;
- the witnesses;
- the blow-up bound;
- the additivity of `crk` and preservation of full `ncrk`.

There is one imprecision, B1.
- **B1.** `:446-447`: "`B₂`, shown unitriangular up to permutation as in the paper's proof of Theorem 1.1 (3)".
  The bijection `Ψ` is the paper's. The acyclicity certificate is not.
  - The paper takes the largest index on a cycle and shows that one gap coordinate `d_M` strictly increases.
    It then uses a topological sort (main.tex:274-276).
  - The Lean proof uses the potential `κ(T, j) = ∑_{x ∈ T, x ≥ t_j} 2^x`, which strictly increases along every
    edge.
  - **Fix:** "… shown unitriangular up to permutation with the paper's bijection `Ψ`, acyclicity being
    certified by a potential in place of the paper's gap-vector argument". The note accompanying the table modules and
    `TableLowerB.lean:10-27` describe the potential correctly.
  - Optional under-claim: `rank_toeplitzB` covers every `p` (the "invertible over every field" of Theorem 1.1 (3)),
    not only `B₂`.

### (c) Build: PASS

**Results.** The results file of the first clean build has 38 `rc=0` lines (37 `PaperIII` modules and the axioms file), plus
`START` and `ALLDONE`, with no `SKIP`.
- The start and end times respect the order in `DEPS.txt`. For example, `TableLowerC` starts at 16:08:32,
  after `A` ended at :30 and `B` at :32. `DimBounds` starts after `AnyField` ends (16:11:17). `Main` starts at
  16:11:22, after `DimBounds` and `SliceRank`.
- The driver compiles every module in the dependency graph. Each module's stdout goes to `.out` and its
  stderr to `.time`. Every `.out` file is empty except `AxiomsCheck_PaperIIIAxioms.out`. No `.time` file
  contains "warning" or "error".
- The package modules are all compiled from source in this run, against the prebuilt Mathlib `56a00585`. That
  is what "clean from-scratch build" means here.

**Axioms.** `AxiomsCheck_PaperIIIAxioms.out` has exactly 159 lines, all of the form "depends on axioms".
- 154 are `[propext, Classical.choice, Quot.sound]`.
- 5 are `[propext, Quot.sound]`: `H12_strictMono`, `le_H12`, `H12_add_three_le`, `r0seq_le` and
  `defect_ge_of_threshold`, all unchanged from the previous version.
- The file has 159 `#print axioms` lines, with no duplicates. Their order matches the output line by line
  (147 previously, plus the 12 new ones).

**Hashes.** Checking the sources against the source hashes of the first clean build gives OK on all 39 entries, which are all
the files in `src/`. The dependency list of the first clean build is byte-identical to `src/DEPS.txt`.

**The documents' description of the 159 names** (`FORMALIZATION.md:7-10`) holds exactly.
- The printed names that do not appear in `Main.lean` are exactly the ten helpers listed:
  - `ilog_tower`, `ilog_strictMono`, `blowup_aux`;
  - `krylov_invariant`, `krylov_ker`, `exists_pencil`, `exists_normal_form_dim`, `finrank_map_add_one_le`,
    `finrank_bc_le`;
  - the definition `act`.
- `alt3Classification` appears in `Main.lean` as "`alt3Classification : Alt3Classification K`".
- Every theorem named in `Main.lean` is printed. The names in `Main.lean` that are not printed are
  non-theorems: `crk`, `ncrk`, `BlockStep`, `Bootstrap`, `tower`, `logstar` and `Mtable`.

### (d) Documents: PASS with nits

The changes against the previous documents are correct:
- the count 159 and the helper list;
- `38 modules: 37 under PaperIII/` (`:566`);
- the two definitions (`:44-45`);
- four table rows (`:83-86`);
- notes 23–24, which keep notes 1–24 numbered consecutively, with the cross-references to notes 14 and 20–22
  still right;
- the Differences 3 addition (`:479-485`);
- "Lower bounds behind the exact values" removed from "Not formalized";
- "Section 5" replaced by the precise list (`:553-557`).

I checked the attribution to the separate package (`:559-561`) against the text of that package's
documentation:
- its first record lists Theorem 1.1 (all parts), Lemma 2.1, Theorem 1.3 (1) and the exactness in
  Theorem 1.4 (2);
- its proposed next version adds the partition-rank bound of Theorem 1.3 (2).

So the sentence is correct for that package's current development version.

**Wording rules.** Both documents and the new source docstrings pass:
- no claims beyond what is proved;
- no lane, agent, session or build-round names;
- no absolute paths;
- no infrastructure jargon;
- no generic references to the labs.

The only hit for "scratch" is "from-scratch build".

**Nits** (A1 and A2 above also apply to the documents).
- **D1. Stale title.** `FORMALIZATION.md:1` and `NOVELTY.md:1` still say "Paper III, Sections
  3–4 (part)". The package now also covers Section 5 (Theorem 1.4 (1)–(2), proved in the paper's Section 5)
  and Section 2 (Lemma 2.1, and through `rank_toeplitzB` the invertibility of `B_p`).
  - **Fix:** "Paper III (part)" or "Paper III, Sections 2–5 (part)".
  - The `Main.lean:24` heading has the same staleness. It can wait for the next source change.
- **D2. Two senses of "companion formalization".** `:436` says the table modules come from "the developers of
  the companion formalization of Theorem 1.1". Elsewhere in the same document (`:17`, `:166`, `:537-542`),
  "the companion formalization" means the `TensorRanksII` package for `ncrk ≤ 2r − s₂(r)`. The novelty
  document correctly says "separate formalization" (`NOVELTY.md:40`).
  - **Fix:** "… by the developers of the separate package that formalizes Theorem 1.1 …".
- **D3. Infinite-field lists not updated.**
  - `:486-488` (Differences 3, "… assume `K` infinite") should add `ncrk_le_of_pencil`,
    `ncrk_eq_crk_of_finrank_le_two` and `ncrk_le_of_finrank_le_three`.
  - `:546-549` ("Finite fields, intermediate results … not needed for the bounds of Theorem 1.2 (1)–(4)")
    should add "and of Theorem 1.4 (1)–(2)", which reach finite fields through the `_anyField` forms in the
    same way.
- **D4.** `NOVELTY.md:42-43`: "with a proof from Lemma 3.1 in place of the Kronecker canonical form". Only
  part (1) is proved differently; part (2) is the paper's argument.
  - **Fix:** "with a proof of part (1) from Lemma 3.1 …".
- **D5. Before release.** The partition-rank bound of Theorem 1.3 (2) is credited to the separate package
  (`:559-561`). That bound is only in the separate package's proposed next version. If that version is not
  public when this document is released, drop or qualify those words.
- **D6 (optional).** The "exact table" is two theorems: `thm12_1_lower` and `ncrk_le_H12_anyField`/`_final`.
  Making it explicit would close the gap mentioned in (a). Either add a one-line lemma `∀ r : Fin 9, H12 r = Mtable r`,
  or add a sentence after the table row at `:83` saying the two combine because `H₁₂(r) = M(r)` for `r ≤ 8`.
- **D7 (optional).** `α_F(1) = α_F(2) = 1` (Theorem 1.4 (1)) and `α_F(3) = 3/2` (1.4 (2)) are not stated,
  because `α_F` is not defined. "Not formalized" (`:553-557`) mentions only the bounds on `α_F(m)` for
  `m ≥ 4`. One clause would make the accounting complete.
- **Novelty searches.** The new novelty sentence (`NOVELTY.md:64-65`) is consistent with what I could
  check:
  - Mathlib `56a00585` contains no "Kronecker canonical", "pencil" or "Krylov" in the linear-algebra sense; the
    only hit is the Krylov–Bogolyubov theorem in dynamics;
  - a keyword search found no Lean formalization of the Kronecker canonical form.

### (e) Soundness of the every-field claims: PASS

**Theorem 1.4.** The `_anyField` forms apply the infinite-field theorems at the infinite field `F̄` to
`bc F̄ L`.
- The dimension hypothesis transfers through `finrank_bc_le` (`dim_{F̄} L_{F̄} ≤ dim_F L`). The inequality is
  enough because the hypotheses are upper bounds.
- `ncrk_bc_eq` (Lemma 2.1, already audited) identifies `ncrk(bc F̄ L)` with `ncrk_F(L)`.
- The proof needs no finite-field version of Lemma 3.1.
- `crk(bc F̄ L)` is the paper's `crk(L)` (line 80).

So both forms hold over every field, finite or not, exactly as the paper states them.

**Lower bounds.** `thm12_1_lower` holds over every field with no hypothesis.
- Every rank bound used is proved at every point of every field: `rank_altM_le` and `rank_Xk_le`.
- Every lower bound is either exhibited at a point (`two_le_rank_altM`, `rank_Xk` at `Pi.single 0 1`) or comes
  from an integer matrix with unit determinant (`BZ_mul`, `rank_toeplitzB`). These survive every
  characteristic.
- At algebraically closed `K` it is the paper's lower bound for `M(r)` in every characteristic.
- At other fields it is the analogous statement with `crk` over `K`-points, which is how the documents
  present it.

### Overall verdict

**PASS with nits.**
- The table modules are byte-identical to the files supplied by the separate package's developers. They prove the lower bounds
  `M(r) ≥ (0, 1, 3, 4, 6, 7, 10, 11, 13)` for `r ≤ 8` over every field, with no hidden hypotheses. Instantiated
  at an algebraically closed field, this is the paper's statement.
- `DimBounds.lean` proves Theorem 1.4 (1) and the upper bound of Theorem 1.4 (2) faithfully.
  - Over infinite fields it uses a correct Krylov-space replacement for the Kronecker canonical form, and the
    paper's own argument for (2).
  - Over every field it states them with `crk` over `F̄`.
- The build is clean: 38/38 modules, no messages. The 159 declarations use standard axioms only, and the
  sources match `SOURCES.sha256`.
- No Lean change is needed. Recommended document fixes:
  - A2 (`Δ(6) ≤ 2` from the lower bound, `= 2` with the upper bound);
  - B1 (the acyclicity certificate differs from the paper's);
  - D1–D4;
  - D5 before release.
- A1, D6, D7 and the `Main.lean` heading are optional or can wait for the next rebuild.

---

### Re-verification

Scope:
- Part 12 of `AUDIT_RESOLUTION.md`;
- the final clean build of that stage (not shipped);
- the source changes since the first clean build;
- the updated `FORMALIZATION.md` and `NOVELTY.md`.

I built nothing.

**(1) `PaperIII/ExactTable.lean` is correct and means what the documents say.**

`H12_eq_Mtable (r : Fin 9) : H12 r = Mtable r` (`:20-21`).
- The proof is `fin_cases r <;> decide`, which uses plain `decide`.
- `H12` is the audited fuel-recursive definition (`H12.lean:28-35`), so the kernel evaluates it.
- The values agree with the paper's recursion. For example, `H₁₂(6) = 6 + H₁₂(3) = 6 + 3 + H₁₂(1) = 10` and
  `H₁₂(7) = 7 + H₁₂(3) = 11`.

`exact_table (r : Fin 9)` (`:25-34`) is a conjunction of two statements.
- **Upper half.** For every field `F` and every `L : Submodule F (Matrix p q F)` with
  `crk (bc (AlgebraicClosure F) L) = r`, we have `ncrk L ≤ Mtable r`.
  - The proof rewrites `ncrk_le_H12_anyField F L` with the hypothesis and `H12_eq_Mtable`.
  - This is `ncrk_F(L) ≤ M(r)` with `crk` over `F̄`.
  - `ncrk_F(L) = ncrk(L)` by `ncrk_bc_eq`. So this is the paper's upper bound for all fields and formats.
- **Lower half.** This is `thm12_1_lower` verbatim.
- At `K` algebraically closed, the two halves together give the paper's `M(r) = Mtable r` for `r ≤ 8`, hence
  `Δ(6) = 12 − 10 = 2`.
- At a finite `K`, the lower half is still the statement with `crk` over `K`-points. Differences 3
  (`FORMALIZATION.md:486-487`) still says this.
- There are no hidden hypotheses, nothing is vacuous, and the source has no forbidden tokens.
- The module docstring (`:6-13`) describes both theorems accurately.

**(2) Source diffs: as stated.**
- `diff` of the two `SOURCES.sha256` files shows changes only in:
  - `AxiomsCheck/PaperIIIAxioms.lean`: two new lines, `H12_eq_Mtable` and `exact_table`;
  - `DEPS.txt`: a new line `PaperIII/ExactTable.lean PaperIII/AnyField.lean PaperIII/TableLowerC.lean`, and
    `ExactTable` added to `Main`'s line;
  - `PaperIII/DimBounds.lean`;
  - `PaperIII/Main.lean`;
  - the new `PaperIII/ExactTable.lean`.
- A file-by-file `diff -r` against the copy of the first build's sources (which checks out against
  the source hashes of the first clean build) confirms this.
- `DimBounds.lean` differs in one docstring line (`:6`, the A1 heading).
- `Main.lean` differs in its docstring: the heading (`:25`) and the table bullet (`:127-129`). It also gains the
  necessary `public import PaperIII.ExactTable` (`:22`). That import is not a docstring change, but it is
  expected and harmless.
- All 39 `DEPS.txt` lines again match the actual imports, and every file is listed.

**(3) The final clean build is clean.**
- `RESULTS.txt` has 39 `rc=0` lines and no `SKIP`. The order follows `DEPS.txt`: `ExactTable` starts at
  16:29:50, when `AnyField` ends, after `TableLowerC` (16:27:10). `Main` starts after `ExactTable`,
  `SliceRank` and `DimBounds`.
- Only `AxiomsCheck_PaperIIIAxioms.out` is non-empty. No `.time` file contains "warning" or "error".
- The axioms output has exactly 161 lines, all of the form "depends on axioms".
  - 156 are `[propext, Classical.choice, Quot.sound]`; the two new ones are among them.
  - 5 are `[propext, Quot.sound]`, the same five as before.
- The 161 printed names have no duplicates.
- The printed names that are absent from `Main.lean` are exactly the ten helpers the delta lists, so the
  description at `:7-10` still holds. Every theorem named in `Main.lean` is printed.
- Checking the sources against the source hashes of the final clean build gives OK on all 40 entries, which are all the files
  in `src/`. The build's source copy is identical to `src/`, and the dependency list of that build equals `src/DEPS.txt`.
- The sources have 10,927 lines, as the resolution file says.

**(4) The document fixes are correct.** None of them adds an inaccuracy.
- **A2.** The table row at `:83` now says the lower bounds give `M(r) ≥ Mtable r` and `Δ(6) ≤ 2`. The new row
  `:84` credits `Δ(6) = 2` to `exact_table` and `H12_eq_Mtable`. `NOVELTY.md:39-41` says
  "with the upper bounds the exact table itself, including `Δ(6) = 2`". `Main.lean:127-129` is also fixed.
- **B1.** Note 23 (`:447-449`) now says: the paper's bijection `Ψ`, with triangularity certified by a potential
  in place of the paper's argument. This is correct.
- **D1.** Both titles, and the `Main.lean` heading, now mention parts of Sections 2 and 5. This is accurate.
- **D2.** Note 23 (`:437-438`) now says "the separate package that formalizes Theorem 1.1".
- **D3.** The changes at `:488-490` (Differences 3) and `:551-555` ("Not formalized") are correct.
- **D4.** `NOVELTY.md:42-43` now says "a proof of part (1) from Lemma 3.1".
- **D5.** The credit to the separate package (`:565-566`) no longer mentions Theorem 1.3 (2). The partition-rank
  bound stays in this package's own "Not formalized" list (`:560-561`). This is consistent.
- **A1.** The note 24 heading (`:451`) is fixed.
- **D7.** Differences 3 (`:491-493`) says that `α_F` is not defined. It says `α_F(1) = α_F(2) = 1` and
  `α_F(3) ≤ 3/2` are the content of the two `_anyField` theorems.
  - This is right: they give `ncrk/crk = 1`, respectively `≤ 3/2`, for every admissible `L`, with `ncrk` over
    `F̄` through `ncrk_bc_eq`.
  - The value `1` also uses that some admissible `L` exists, which is trivial.
  - "Not formalized" (`:561-563`) now lists `α_F(3) = 3/2` (through the exactness) and the bounds for `m ≥ 4`.
- **Counts.** "161 declarations" (`:7`) and "39 modules: 38 under `PaperIII/`" (`:572`) are correct.
- **Wording rules.** These are still met in both documents and in the changed sources.

**(5) The resolution file is accurate.** Items 1–9 match the edits above, and so do the build figures (39
modules, 161 declarations, 10,927 lines) and the list of changed files. There are two small imprecisions.
- Item 1 says the novelty note's `Δ(6) = 2` claim now "cite[s] `exact_table`". The novelty note describes the
  exact table but does not name `exact_table`, which is consistent with its style.
- The closing paragraph calls the `Main.lean` change a docstring change. It also adds the import of
  `ExactTable`.

**Remaining nits (cosmetic, optional).**
- `FORMALIZATION.md:44-45` puts "(`H12_eq_Mtable`: …)" inside the sentence about
  `TableLowerC.lean`. It reads as if that lemma were defined there. **Fix:** add "(`ExactTable.lean`)".
- The edits left new overlong lines: `:45` (153 characters) and `:451` (145 characters). They also left a short
  line, `:566` ("… in a separate package. This"). **Fix:** rewrap.

#### Re-verification verdict

**PASS.**
- `ExactTable.lean` is sound and states the exact table `M(0..8)` as the documents describe: the upper half over
  every field with `crk` over `F̄`, and the lower half as before.
- The source changes are exactly the expected ones.
- The final clean build is clean: 39/39 modules and 161 standard-axiom declarations, with hashes matching
  `src/`.
- Every recommended fix is applied correctly, with no new inaccuracy.
- Only the cosmetic points above remain.

# Part 13 (stage 13)

### Independent audit: Paper III Sections 3–4 record, version 7 additions

**Scope.** The two new modules `lean/PaperIII/AnyExt.lean` (285 lines) and `lean/PaperIII/AllFields.lean`
(433 lines); the changes to `lean/PaperIII/Main.lean`, the check module `lean/AxiomsCheck/PaperIIIAxioms.lean`
and `lean/DEPS.txt`; the clean-build log; and the drafts of the release description and `FORMALIZATION.md`.

**Method.** Every file was read as text. The proofs were re-derived by hand against the paper (the definitions
of Section 1, Theorem 1.2, Theorem 1.3 (2), Lemma 2.1) and against the Mathlib sources at the pinned commit
`56a00585`, also read as text. No Lean tooling was run. Checksums, diffs, import lists, line counts and the
axiom output were checked with small read-only Python tools.

### (a) Statements — PASS with nits

**`lean/PaperIII/AnyExt.lean`.**
- `ncrk_le_ncrk_bc_any`: for fields `F`, `K` (any universes) with `[Algebra F K]`, finite index types
  `m n : Type` and `L : Submodule F (Matrix m n F)`, `ncrk L ≤ ncrk (bc K L)`. `ncrk_bc_eq_any`:
  `ncrk (bc K L) = ncrk L`. No named input. For fields, `[Algebra F K]` is exactly a field extension (the map
  is injective). `bc K L` is the `K`-span of the images of the members of `L`, i.e. `L_K`, and `ncrk` is the
  record's minimal compression size `dim Y + codim U`. So the two theorems state `ncrk_F(L) ≤ ncrk_K(L_K)` and
  `ncrk_K(L_K) = ncrk_F(L)` for every field extension `K/F`, algebraic or not.
- `exists_zero_algebraicClosure`: a set `S` of polynomials over `F` in finitely many variables (`[Finite σ]`;
  `S` itself may be infinite) with a common zero in some field `K` with `[Algebra F K]` has a common zero in
  `AlgebraicClosure F`. This is a correct form of the weak Nullstellensatz, relative to the base field. In this
  Mathlib, `MvPolynomial.vanishingIdeal_zeroLocus_eq_radical` takes `[Field k] [Field K] [Algebra k K]
  [IsAlgClosed K] [Finite σ]`, so the points may lie in any algebraically closed `F`-algebra, as note 25 says.
- `CVar d a b m n = (Fin a × n) ⊕ (Fin b × m) ⊕ (Fin d × Fin a × Fin b) ⊕ (Fin a × n)`. Sums associate to the
  right, so `inl` holds the entries of the `uᵢ`, `inr ∘ inl` those of the `y_k`, `inr ∘ inr ∘ inl` the
  `c_{lik}`, and `inr ∘ inr ∘ inr` the entries of `V`. This is the order of the docstring.
- `eqnP B l i r = ∑_s C(B_l[r,s])·X(u_{i,s}) − ∑_k X(c_{lik})·X(y_{k,r})`, that is
  `(B_l uᵢ)_r − ∑_k c_{lik} (y_k)_r`. `eqnR i j = ∑_s X(V_{i,s})·X(u_{j,s}) − C(δ_{ij})`, that is
  `(V U)_{ij} − δ_{ij}` for the `n × a` matrix `U` with columns `uᵢ`. `compSys a b B` is the union of the
  ranges of `eqnP` over `(l, i, r)` and of `eqnR` over `(i, j)`. All three encode what their docstrings say.
- Relation to the paper. Lemma 2.1 states `ncrk_F(L) = ncrk_{F̄}(L)`. The paper introduces it (line 222) as
  showing that minimal compression size does not drop under algebraic field extensions, "cf. [FR04,
  Corollary 3]", and its proof treats `F̄` by filtration. The new theorems extend the descent inequality to
  every extension, which is a known statement. The module docstring says this: "This invariance is known (the
  paper points to [FR04, Corollary 3]); here it is derived from Lemma 2.1 and Hilbert's Nullstellensatz".
  Accurate. See also observation O1.

**`lean/PaperIII/AllFields.lean`.**
- `ncrkVals r` is the set of `ncrk L` over all `F : Type` with `Field F`, all finite `p q : Type` (with
  decidable equality) and all `L : Submodule F (Matrix p q F)` with `crk (bc (AlgebraicClosure F) L) = r`;
  `Mall r = sSup (ncrkVals r)`; `defectAll r = 2r − Mall r`.
- Faithfulness. The paper (line 80) sets `crk(L) := max_{A ∈ L ⊗ F̄} rank A` and `ncrk(L) := ncrk_{F̄}(L)`, and
  (lines 130, 133) `M(r) := max_{crk(L) = r} ncrk(L)` over all fields and matrix formats. Here
  `crk (bc (AlgebraicClosure F) L)` is the paper's `crk(L)`, and `ncrk L = ncrk_F(L)` equals
  `ncrk_{F̄}(L_{F̄})` by `ncrk_bc_eq`. So `ncrkVals r` is the paper's set of values, restricted to fields in
  `Type`. It is nonempty and bounded (`ncrkVals_nonempty`, `ncrkVals_bddAbove`), so `sSup` is a maximum
  (`Mall_mem`), like the paper's `max`. The existential `Fintype` and `DecidableEq` instances do not restrict
  the set: `Fintype` is a subsingleton, a `DecidableEq` instance always exists classically, and `bc`, `crk` and
  `ncrk` do not use them. `defectAll 0 = 0`, where the paper defines `Δ(r)` only for `r ≥ 1`. This is
  disclosed.
- Universe restrictions (fields in `Type`, index types in `Type`). These are acceptable. A space over a field
  in any universe has the same `ncrk_F(L)` and `crk(L_{F̄})` as the same space over the subfield generated by
  the entries of a basis of `L`. That subfield is countable, so it has a copy in `Type`. The equality uses
  `ncrk_bc_eq_any` for `ncrk` and the invariance of the generic rank for `crk`. So nothing is lost
  mathematically. The reduction is not formalized, which is usual. Disclosure: the module docstring of
  `AllFields.lean`, the docstring of `ncrkVals` (for fields), and in `FORMALIZATION.md` the definitions, item 3
  of the Differences and note 26. It is not in the release description. Several docstrings and table rows also
  say "every field `F`" for theorems whose field is in `Type` (Finding 4).
- `defectAnyField F r` (for `F : Type`) is the least `2r − ncrk_F(L)` over the spaces `L` over `F` with
  `crk(L_{F̄}) = r`. The set is nonempty (`Mat_r(F)`), so `sInf` is a minimum. Every such `ncrk_F(L)` is at most
  `Mall r`, so `defectAnyField F r ≥ Δ(r)`, and the limit follows from `defectAll_div_log_tendsto`. This is a
  fair "form over every field": it uses the paper's `crk` (over `F̄`), it holds for finite and infinite `F`, and
  it is weaker than the all-fields limit, which is the paper's statement. See observation O2.
- `sliceRank_le_two_mul_sub_defectAll`: `sliceRank T ≤ 2r − defectAll r` with
  `r = genRank (AlgebraicClosure F) T = max_{x ∈ F̄^a} rank M(x)`. This is the first inequality of Theorem
  1.2 (4). The paper assumes `r ≥ 1`; the Lean statement needs no such condition, so it is at least as strong.
  `two_mul_sub_defectAll_le_min` (for `r ≥ 1`) is the second inequality, with
  `Nat.log 2 r / 3 = ⌊(log₂ r)/3⌋`.
- `deltaMall_*`: `deltaM M r = 2r − max_{x ≤ r, y ≤ r − x} (min(r, M x) + min(r, M y))` is the paper's
  `δ_M(r)` (lines 179–187). The five theorems are the five bounds with the paper's ranges (`r ≥ 2`; `r = 8`;
  `2^k` with `k ≥ 4`; `r ≥ 4`; `r ≥ 4 R_K` with `K ≥ 1`) for `M = Mall`. They state what the paper states.
- Theorem 1.2 (1) also gives the exact values `M(0..8)` and the exactness of the threshold `7`. For `Mall`,
  only the upper bounds follow (`Mall_le_H12`); `Mtable r ≤ Mall r` and `defectAll 6 = 2` are not stated. The
  new texts do not claim them, but the existing exact-table wording now reads as if they were proved
  (Finding 3).

### (b) Proofs — PASS

**`AnyExt.lean`.**
1. *Properness of the ideal.* If `span S = ⊤`, then `1 ∈ span S ≤ ker (aeval x)`, so `1 = 0` in the field `K`.
2. *Nullstellensatz step.* If `zeroLocus F̄ (span S) = ∅`, then `vanishingIdeal_zeroLocus_eq_radical` and
   `vanishingIdeal_empty` give `(span S).radical = ⊤`, hence `span S = ⊤` (`Ideal.radical_eq_top`), a
   contradiction. A point of the zero locus is a common zero of `S` (`mem_zeroLocus_iff`,
   `Ideal.subset_span`). The instances used (`IsAlgClosed (AlgebraicClosure F)`, `Finite σ`) are available.
3. *Solution in `K` and the left inverse `V`* (`exists_zero_compSys`). Take bases `bU`, `bY` of `U`, `Y`.
   `B_l uᵢ ∈ Y` by the compression property applied to `(B_l).map ∈ bc K L` (`map_mem_bc`). The coordinates
   `c_{lik}` come from `bY.repr`, and `sum_repr` gives `B_l uᵢ = ∑_k c_{lik} y_k`. The matrix `Um` with
   columns `uᵢ` has trivial kernel: `Um *ᵥ w = ∑ wᵢ uᵢ` (up to `mul_comm`), and the `uᵢ` are independent.
   `LinearMap.exists_leftInverse_of_injective` gives `g` with `g ∘ Um = id`, and `toMatrix'` turns this into
   `toMatrix' g * Um = 1` (`toLin'_apply'`, `toMatrix'_comp`, `toMatrix'_toLin'`, `toMatrix'_id`). The point
   assigns `uᵢ`, `y_k`, `c` and `V = toMatrix' g`. By `aeval_eqnP` and `aeval_eqnR`, each equation becomes an
   entry of `B_l uᵢ = ∑ c y` or of `V Um = 1`.
4. *Evaluation lemmas.* `aeval` of sums, products, `C` and `X` gives the displayed right-hand sides.
5. *Linear independence and the compression of `L_E`* (`ncrk_bc_le_of_zero`). From a zero in a field `E` we get
   `B_l uᵢ = ∑_k c_{lik} y_k` and `V Um = 1`. If `∑ gᵢ uᵢ = 0`, then `Um g = 0`, so
   `g = (V Um) g = V (Um g) = 0`. Every `A ∈ L` is `∑ β_l B_l`. Base change is linear in `A`, so
   `A_E uᵢ ∈ span y`. Span induction over the generators of `bc E L`, then over those of `span u`, shows that
   `(span u, span y)` is a compression of `L_E`. *Dimension count:* `dim span u = a` (`finrank_span_eq_card`)
   and `dim span y ≤ b` (`finrank_range_le_card`). `Nat.sInf_le` then gives
   `ncrk(L_E) ≤ dim span y + (n − a) ≤ b + (n − a)`.
6. `ncrk_le_ncrk_bc_any`. A minimal compression `(U, Y)` of `L_K` exists (`Nat.sInf_mem`; the set contains the
   size of `(⊤, ⊤)`). Steps 3, 2 and 5 give `ncrk(L_{F̄}) ≤ dim Y + (n − dim U) = ncrk(L_K)`, and
   `ncrk_le_ncrk_bc` at `F̄` gives `ncrk_F(L) ≤ ncrk(L_{F̄})`. `ncrk_bc_eq_any` adds `ncrk_bc_le`.

**`AllFields.lean`.**
1. `crk_bc_top`: `≤` by `rank_le_card_width`; `≥` because `1.map = 1 ∈ bc K ⊤` has rank `t`.
2. `ncrk_le_ncrk_dsum`. Take a minimal compression `(U, Y)` of `L₁ ⊕ L₂`, and set `U₁ = {u : (u, 0) ∈ U}`
   (`comap` of the inclusion) and `Y₁ = π₁ Y`. Since `diag(A, 0)(u, 0) = (A u, 0)` (`blk1_mulVec`), `(U₁, Y₁)`
   is a compression of `L₁`, and `dim Y₁ ≤ dim Y`. Let `R` be the range of the inclusion, of dimension `n₁`.
   Then `dim(U ⊔ R) + dim(U ⊓ R) = dim U + n₁` (`Submodule.finrank_sup_add_finrank_inf_eq`) and
   `dim(U ⊔ R) ≤ n₁ + n₂`. Also `U ⊓ R` is the image of `U₁` (`Submodule.map_comap_eq`), so
   `dim(U ⊓ R) ≤ dim U₁`. Hence `dim U ≤ n₂ + dim U₁`, so `n₁ − dim U₁ ≤ (n₁ + n₂) − dim U` (the truncated
   subtractions are exact by `dim U₁ ≤ n₁` and `dim U ≤ n₁ + n₂`). So
   `ncrk L₁ ≤ dim Y₁ + (n₁ − dim U₁) ≤ ncrk(L₁ ⊕ L₂)`.
3. `map_bc_le` is `Submodule.map_span_le`. `bc_dsum`, `⊆`: each generator satisfies
   `diag(X, Y).map = diag(X.map, Y.map)` (`Matrix.fromBlocks_map`), which lies in the `K`-subspace
   `dsum (bc K L₁) (bc K L₂)`. `⊇`: write `diag(X, Y) = diag(X, 0) + diag(0, Y)`. The images of `bc K L₁` and
   `bc K L₂` under the two block embeddings lie in `bc K (dsum L₁ L₂)` by `map_bc_le`, since on generators
   `diag(A.map, 0) = diag(A, 0).map`. `crk_bc_dsum` follows from `bc_dsum` and the version-6 `crk_dsum`.
4. `ncrkVals` is bounded by `2r`, since `ncrk_F(L) ≤ H₁₂(crk) ≤ 2 crk` (`ncrk_le_H12_anyField`,
   `H12_add_s2_le`). It is nonempty by `Mat_r(ℚ)` and `crk_bc_top`.
5. *Maximizers, `subst`, `omega`.* `Mall_mem` (`Nat.sSup_mem`) gives `F : Type` and `L` with `crk(L_{F̄}) = r`
   and `ncrk L = Mall r`. `subst` replaces the bound variable `r` by `crk(L_{F̄})`, and the version-6
   `_anyField` bound for `L` gives the claim. The `omega` steps are linear facts over `ℕ`, and the truncated
   subtraction is exact by `Mall r ≤ 2r`. For example, in `three_le_defectAll`, `ncrk L + 3 ≤ 2r` and
   `ncrk L = Mall r` give `3 ≤ 2r − Mall r`. `defectAll_superlog` and `defectAll_logstar` rewrite `Mall r`
   back to `ncrk L` under the cast. `le_Mall` uses `ncrk_top`. `Mall_le_succ` uses `L ⊕ Mat_1(F)` with
   `crk_bc_dsum`, `crk_bc_top`, `ncrk_le_Mall` and `ncrk_le_ncrk_dsum`.
6. *Limit.* For `r ≥ R_2`, `Δ(r) ≥ c_2 · log₂ r · log₂ log₂ r` (`defectAll_superlog` with `K = 2`;
   `ilog 1 r = log r / log 2` by definition). With `log r > 0` (`r ≥ 2^64`) and `le_div_iff₀`, this gives
   `Δ(r)/log r ≥ (c_2 / log 2) · log₂ log₂ r`, and `log₂ log₂ r → ∞` (`tendsto_logb_atTop` twice;
   `tendsto_atTop_mono'`). The argument is that of the version-6 `defect_div_log_tendsto`.
   `defectAnyField_div_log_tendsto` follows by `div_le_div_of_nonneg_right` for `r ≥ 1`.
7. `deltaMall_*` instantiate the abstract results at `M = Mall`, with inputs `Mall_mono`, `Mall_le_H12` and
   `Mall_le_two_mul`. For (d), the input `M t + (⌊log₂ t⌋/3 + 2) ≤ 2t` for `t ≥ 8` comes from `defectAll_log`
   (the indicator is `1` for `t ≥ 8`) and `Mall_add_defectAll`. For (e), the input on `2t − M t` for `t ≥ R_K`
   is `defectAll_superlog`, by unfolding `defectAll`.

**Forbidden constructs.** Neither module contains `sorry`, `admit`, `axiom`, `native_decide` or `set_option`,
and neither does the rest of the tree. The two modules also have no `decide`, attributes, instances,
`implemented_by`/`extern` or `macro`/`elab`. There are no hidden or control characters: the non-ASCII
characters are mathematical symbols, plus a combining macron used for `F̄` in comments only.

### (c) Byte identity — PASS

- 37 of the 40 files of version 6 are byte-identical (sha256).
- `lean/PaperIII/Main.lean` gains `public import PaperIII.AnyExt`, `public import PaperIII.AllFields` and two
  docstring bullets (14 lines), and nothing else.
- `lean/AxiomsCheck/PaperIIIAxioms.lean` gains 47 `#print axioms` lines at the end (161 → 208), and nothing
  else.
- In `lean/DEPS.txt`, the line of `Main.lean` gains `PaperIII/AnyExt.lean PaperIII/AllFields.lean`, and two
  lines are added: `PaperIII/AnyExt.lean PaperIII/AnyField.lean` and
  `PaperIII/AllFields.lean PaperIII/SliceRank.lean PaperIII/TableLowerA.lean PaperIII/DeltaMTwo.lean`. These
  match the own-module imports. The Mathlib import `Mathlib.RingTheory.Nullstellensatz` is not listed, which
  is the convention. A full check of all 41 entries against the imports found no mismatch.

### (d) Build — PASS

- All 41 modules (40 under `PaperIII/` and the check module) have `rc=0`. The toolchain is Lean `v4.35.0`,
  with `-DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false`, single-threaded.
- The only non-empty compiler output is that of the check module: 208 lines, each of the form "depends on
  axioms", in the same order as its 208 `#print axioms` lines, and all within
  `[propext, Classical.choice, Quot.sound]`. `map_bc_le` and `bc_dsum` use only `propext` and `Quot.sound`.
  The outputs of `AnyExt.lean` and `AllFields.lean` are empty.
- `SOURCES.sha256` has 42 entries, all of which match the source tree, and the tree has no unlisted file. The
  copy of `DEPS.txt` in the log equals the tree's.
- The check module prints all 47 theorems of the two new modules. The 208 printed declarations are 207
  theorems and the definition `act`. Every theorem named in the docstring of `Main.lean` is printed.
- The Mathlib copy read for this audit is at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, the commit
  pinned by the record.

### (e) Docstrings — PASS with nits

- The relation to the paper is stated correctly: generalization of the descent of Lemma 2.1, a known
  invariance; `Mall`/`defectAll` as the paper's `M(r)`/`Δ(r)` with `crk` over `F̄`.
- The theorem numbers are correct: Theorem 1.2 (1)–(4), and Theorem 1.3 (2) (a)–(e) in the record's labelling
  of the five bounds, in the paper's order.
- The Mathlib names are correct: `MvPolynomial.vanishingIdeal_zeroLocus_eq_radical` exists and plays the stated
  role.
- The docstrings of `CVar`, `eqnP`, `eqnR`, `compSys`, `exists_zero_compSys`, `ncrk_bc_le_of_zero`,
  `ncrk_le_ncrk_dsum`, `map_bc_le`, `bc_dsum`, `crk_bc_top`, `ncrkVals`, `Mall`, `defectAll`,
  `defectAnyField` and `deltaMall_*` match the code.
- Nits: Findings 4 and 5.

### (f) Documentation drafts — PASS with nits

Verified:
- The counts. There are 40 library modules, counting `Main.lean` as version 6 did. The total of 11,708 lines
  was recounted from the tree: 10,927 in version 6, plus 718 in the two modules, 16 in `Main.lean` and 47 in
  the check module. The 208 declarations are 207 theorems and one definition.
- The definitions paragraph of `FORMALIZATION.md` and its five new table rows. Every Lean identifier in the new
  text exists.
- Notes 25 and 26. They are accurate. For example, note 26's account of the limit matches the proof, and note
  25's account of the Nullstellensatz step matches the Mathlib statement.
- The changed paragraphs of "Differences from the paper": the last bullet of item 3, item 4 and item 5.
- The removal of the two items from the not-formalized list of the release description ("the limit … in a
  form over every field …, and the form `SR_F(T) ≤ 2r − Δ(r)` …" and "the equality … under non-algebraic
  extensions"). Also the corresponding changes in `FORMALIZATION.md`: the "Field extensions" item of its
  not-formalized list, "has no `_anyField` form", and "This form is not stated, since `M(r)` over all fields is
  not defined here" are all gone. No remaining text claims that these items are not formalized. The module
  docstrings of version 6 that speak of an abstract `M` or `Δ` still describe those modules correctly.
- The version history in the release description. The identifier given for version 6
  (`10.5281/zenodo.25500860`) agrees with the published version 6, and the filtration argument was indeed
  added in version 5.

Findings 1, 2, 3, 4 and 6 concern the drafts.

### Findings

1. **Location:** the release description, "What is formalized", first and second bullets.
   **Issue:** The first bullet ends "…(the `_anyField` forms and `SliceRank.lean`), from the following." In
   version 6, "the following" was the bullet on the `_final` forms. The new `AllFields.lean` bullet now sits
   between the two, so the text says that the `_anyField` bounds come from the `M(r)`/`Δ(r)` results. That is
   the reverse of the dependency: `AllFields.lean` builds on the `_anyField` forms.
   **Fix:** Move the `AllFields.lean` bullet below the `_final` bullet, or replace "from the following" by
   "from the `_final` forms below".

2. **Location:** `FORMALIZATION.md`, "Differences from the paper", item 3 ("One field"), first bullet.
   **Issue:** The list of exceptions ("except the statements of `AnyField.lean`, `SliceRank.lean` and
   `DimBounds.lean`") has not been updated. The statements of `AnyExt.lean` (base change to an arbitrary
   extension) and of `AllFields.lean` (`crk` of the base change to `F̄`) are exceptions too.
   **Fix:** Add both modules, with a clause for each.

3. **Location:** the `FORMALIZATION.md` table row "Theorem 1.2 (1), the exact table" ("`H₁₂(r) = M(r)` for
   `r ≤ 8` … `M(r)` is attained over every field; in particular `Δ(6) = 2`"); the bullet on `thm12_1_lower`
   in item 3 of the Differences; the release-description bullet "The exact table `M(0..8)`"; and the
   exact-table bullet in the docstring of `lean/PaperIII/Main.lean` (line 130).
   **Issue:** `Mall` and `defectAll` are now introduced as "the paper's `M(r)`" and "`Δ(r)`", so "`M(r)`" and
   "`Δ(6)`" in these places read as `Mall` and `defectAll`. But `Mtable r ≤ Mall r` (for `r ≤ 8`) and
   `defectAll 6 = 2` are not proved. `thm12_1_lower` computes `crk` over the witnesses' own field, `Mall` uses
   `crk` of the base change to `F̄`, and no lemma relates the two. Only the upper bounds, such as
   `Mall 12 ≤ 21`, follow from `Mall_le_H12`.
   **Fix:** Write `Mtable r` in these places, and add to note 26 that the exact values and the exactness of
   the threshold `7` are not stated for `Mall`/`defectAll`. Alternatively, prove `Mall r = Mtable r` for
   `r ≤ 8`, e.g. by computing `crk` of the base change of each witness with `bc_dsum` and `crk_bc_dsum`.

4. **Location:** in `lean/PaperIII/AllFields.lean`, the docstrings of `ncrk_le_Mall` (line 193),
   `ncrk_le_two_mul_sub_defectAll` (line 242), `defectAnyField_div_log_tendsto` (lines 371–372) and
   `sliceRank_le_two_mul_sub_defectAll` (lines 392–393). In `FORMALIZATION.md`, the table rows for
   `M(r)`/`Δ(r)` ("for every field `F`"), for the per-field limit and for Theorem 1.2 (4) in the paper's form.
   The `AllFields.lean` bullets of the release description.
   **Issue:** These theorems take their field in `Type`, as `ncrkVals` requires, unlike the `_anyField` forms,
   which allow any universe. The restriction is disclosed for the definition but not for these statements. The
   release description does not mention it at all.
   **Fix:** Write "every field `F` in `Type`" in these places, or add one sentence to note 26 that lists these
   theorems. Add "(fields and index types in `Type`; see note 26)" to the release-description bullet.

5. **Location:** `lean/PaperIII/AnyExt.lean`, line 27, and `lean/PaperIII/Main.lean`, line 142 ("a
   compression of `L_{F̄}` of the same size"); the release description, line 27 of the draft ("a minimal
   compression of `L_K` is written as a polynomial system over `F`").
   **Issue:** `ncrk_bc_le_of_zero` gives a compression of size at most `b + (n − a)`, because
   `dim span y_k ≤ b`. Equality holds only a posteriori, by minimality. The phrase in the release description
   is loose: the compression gives a solution in `K` of a polynomial system over `F`.
   **Fix:** Write "of at most the same size", and "…gives a solution in `K` of a polynomial system over `F`".

6. **Location:** `FORMALIZATION.md`, table row "Theorem 1.2 (4) in the paper's form".
   **Issue:** The displayed chain includes `2r − Δ(r) ≤ min(…)`, which `two_mul_sub_defectAll_le_min` proves
   for `r ≥ 1` only, as in the paper. The row omits this condition. (The first inequality holds for every
   `r`.)
   **Fix:** Add "for `r ≥ 1`".

**Observations** (no change required)
- O1. The paper's abstract (line 65) states that minimal compression size "is invariant under arbitrary field
  extensions", while the proof of Lemma 2.1 covers `F̄`. `ncrk_bc_eq_any` formalizes the abstract's statement.
  The descriptions could say so.
- O2. For an infinite field `K`, `defectAnyField K` (with `crk` over `K̄`) and the version-6 `defectK K` (with
  `crk` over `K`) agree mathematically, but no lemma identifies them. The drafts present them as separate
  forms, which is accurate.
- O3. The `DecidableEq` binders in `ncrkVals`, `exists_ncrk_eq_Mall` and `defectAnyField` are redundant but
  harmless.
- O4. Monotonicity of `Mall` is proved, not the paper's strict increase. Item 5 of the Differences already says
  so.

### Overall verdict: PASS with nits

The two modules state what the record claims: Lemma 2.1 for every field extension, and the paper's `M(r)` and
`Δ(r)` over all fields (in `Type`) with Theorem 1.2 (1)–(4) and Theorem 1.3 (2) for them. Every proof step
re-derives correctly. The tree differs from version 6 only as described, and the clean build and axiom output
are as required. The findings concern documentation and docstring wording, and one presentation gap: the
exact table is not restated for `Mall`. None affects the correctness of a Lean statement.

---

### Final check: Paper III Sections 3–4 Lean record, version 7

**Scope.** The release package (`SHA256SUMS`, `paper3_lean.tar.gz`, `logs/full/`, `AUDIT.md`,
`AUDIT_RESOLUTION.md`, `FORMALIZATION.md`, `NOVELTY.md`); the release wrappers (the release description,
`FORMALIZATION.md`, `NOVELTY.md`, `AUDIT.md`, `AUDIT_RESOLUTION.md`, `LICENSE`, `lakefile.toml`, `lean-toolchain`,
`SHA256SUMS`); the section of `lean/PaperIII/AllFields.lean` from `bc_span_range` to `defectAll_six`, which the
audit of the version 7 additions has not seen; the resolution of that audit's six findings and of its
observation O1; and the documents.

**Method.** Every file was read as text, after unpacking the tarball into an empty folder. The new proofs were
re-derived by hand against the paper (line 80, the commutative rank over `F̄`; line 133, `M(r)` and `Δ(r)`;
lines 135–143 and 439, the exact table, `Δ(6) = 2` and the exactness of the threshold `7`; line 163; Lemma 2.1,
lines 224–229; the abstract, line 65) and against the Mathlib sources at the pinned commit `56a00585`, also read
as text. Checksums, file lists, diffs against version 6, import lists, line counts, declaration lists and the
axiom output were checked with small read-only Python tools. No Lean tooling was run and nothing was built.

### (a) Integrity — PASS

- `sha256sum -c SHA256SUMS` passes in the package (89 entries: the tarball, the four documents, and the 84 files
  of `logs/full/`; every file of the package except `SHA256SUMS` itself is listed) and in the wrappers (8
  entries).
- `paper3_lean.tar.gz` unpacks to `lean/` with 42 regular files and no links: the 41 `.lean` files named in
  `logs/full/DEPS.txt` (40 under `PaperIII/` and `AxiomsCheck/PaperIIIAxioms.lean`) and `lean/DEPS.txt`, which is
  byte-identical to `logs/full/DEPS.txt`. Owners, modes and dates in the tarball are normalized.
- Against the version-6 sources (which equal `lean/` of the version-6 tarball, checked), 37 of the 40 version-6
  files are byte-identical. Only `PaperIII/Main.lean`, `AxiomsCheck/PaperIIIAxioms.lean` and `DEPS.txt` differ, and
  `PaperIII/AnyExt.lean` and `PaperIII/AllFields.lean` are new.
  - `Main.lean`: two `public import` lines (`AnyExt`, `AllFields`) and 17 docstring lines, nothing else.
  - `PaperIIIAxioms.lean`: the 163 version-6 lines are unchanged; 62 `#print axioms` lines are appended.
  - `DEPS.txt`: the line of `Main.lean` gains `AnyExt.lean` and `AllFields.lean`, and the lines of the two new
    modules are added.
- All 41 lines of `DEPS.txt` match the own-module imports of the files (`public import PaperIII.…`), in order;
  no mismatch. Mathlib imports are not listed, as in version 6.
- The package's `AUDIT.md`, `AUDIT_RESOLUTION.md`, `FORMALIZATION.md` and `NOVELTY.md` are byte-identical to the
  wrapper copies. `LICENSE` and `lean-toolchain` are as in version 6; `lakefile.toml` differs from version 6 only
  in `version = "0.7.0"`, and pins Mathlib at the commit read for this check.

### (b) Build evidence — PASS

- `logs/full/RESULTS.txt` has `rc=0` for all 41 modules, which are exactly the modules of `DEPS.txt`; no module
  starts before all of its own-module imports have finished.
- There are 41 `.out` and 41 `.time` files. Every `.out` file is empty except `AxiomsCheck_PaperIIIAxioms.out`.
  Every `.time` file records `Exit status: 0` and the command `nice -n 19 lean -DElab.async=false
  -DautoImplicit=false -DrelaxedAutoImplicit=false --threads=1 -o build/….olean -i build/….ilean <module>.lean`.
- `AxiomsCheck_PaperIIIAxioms.out` has 223 lines, one per `#print axioms` line of the check module and in the
  same order; each reads "depends on axioms" and lists `[propext, Classical.choice, Quot.sound]` (213 lines) or
  `[propext, Quot.sound]` (10 lines, among them `bc_span_range`, `altM_map` and `bc_altSp`). No `sorryAx`, no
  other axiom. Its first 161 lines are identical to the version-6 output.
- The 223 printed declarations are 222 theorems and the definition `act`. The check module prints all 53
  theorems of `AllFields.lean` and all 9 theorems of `AnyExt.lean` (the definitions `ncrkVals`, `Mall`,
  `defectAll`, `FullAll`, `defectAnyField`, `CVar`, `eqnP`, `eqnR`, `compSys` are not printed). Every theorem named
  in the docstring of `Main.lean` is printed.
- The logs name no host and no path: the commands use relative paths, and the start line of
  `logs/full/RESULTS.txt` carries a generic placeholder in place of a host name, as in version 6. Outside the
  package, the unsanitized record of the same build was compared: it differs only in the host field, the
  absolute paths in the timing commands and a closing status line, and its source checksums match the tarball
  (42 of 42).

### (c) The new section of `AllFields.lean` — PASS with nits

Re-derivation, in source order (lines 268–399).

- **`bc_span_range`** (`bc K (span F (range g)) = span K (range fun v => (g v).map (algebraMap F K))` for
  `g : ι → Matrix m n F`, index types in `Type`, fields in any universe). `bc K L` is by definition the `K`-span
  of the image of `L` under `A ↦ A.map (algebraMap F K)`.
  - `≤`: `Submodule.span_le` reduces the claim to `A.map (algebraMap F K) ∈ S` for `A ∈ span F (range g)`, with
    `S` the right-hand side. This is `Submodule.span_induction` (Mathlib: cases `mem`, `zero`,
    `add x y hx hy`, `smul a x hx`, matching the case patterns used): a generator `g v` maps to a generator of
    `S`; `Matrix.map_zero f (h : f 0 = 0)` with `map_zero`; `Matrix.map_add f hf M N` with `map_add`; and
    `Matrix.map_smulₛₗ f σ r (hf : ∀ a, f (r • a) = σ r • f a) M : (r • M).map f = σ r • M.map f` with
    `f = σ = algebraMap F K`, whose hypothesis becomes `map_mul` after `smul_eq_mul` on both sides. Then
    `zero_mem`, `add_mem`, `smul_mem`. Mathematically: the entrywise map is additive and semilinear along
    `algebraMap`, so it sends the `F`-span of the `g v` into the `K`-span of their images.
  - `≥`: `span_le` again; each generator is `map_mem_bc K` applied to `g v ∈ span F (range g)`.
- **`altM_map`, `xM_map`.** The entries of `altM K v` and `xM K v` are casts of integers (`altZ : Fin 3 → Fin 3 →
  Fin 3 → ℤ`, `wedgeCoef … : ℤ`), so entrywise `algebraMap F K ((z : ℤ) : F) = (z : K)`, the simp lemma
  `map_intCast` for ring homomorphisms; `ext` and `simp` with `Matrix.map_apply`, `Matrix.of_apply`.
- **`bc_altSp`, `bc_xSp`.** Unfold `altSp K = span K (range (altM K))` (likewise `xSp`), rewrite with
  `bc_span_range` (index types `Fin 3`, resp. `Fin 5` and the subtypes of `Finset (Fin 5)`, all in `Type`), and
  rewrite under the binder with `altM_map` (resp. `xM_map`). Hence `bc K (altSp F) = altSp K` and
  `bc K (xSp F) = xSp K`.
- **`FullAll F r w`**: some `L ⊆ Mat_{p×q}(F)` (finite `p q : Type`) with `crk (bc K L) = r` for every field
  `K : Type` with `[Algebra F K]`, `ncrk L = w` and `card q = w`.
- **`FullAll.add`**: witness `dsum L₁ L₂` on `p₁ ⊕ p₂`, `q₁ ⊕ q₂`. Commutative rank: `crk_bc_dsum`
  (`bc_dsum`, then the version-6 `crk_dsum`) gives `crk (bc K L₁) + crk (bc K L₂) = r₁ + r₂`. Minimal compression
  size: the version-6 `full_dsum (h₁ : ncrk L₁ = card n₁) (h₂ : ncrk L₂ = card n₂) :
  ncrk (dsum L₁ L₂) = card (n₁ ⊕ n₂)`, its inputs from `ncrk Lᵢ = wᵢ = card qᵢ`, then `Fintype.card_sum`.
  Columns: `Fintype.card_sum`.
- **`fullAll_zero`, `fullAll_one`**: `⊤` on `Fin 0`, `Fin 1`; `crk_bc_top F K t` (the base change of `Mat_t(F)`
  to any extension has `crk = t`), `ncrk_top t`, `Fintype.card_fin`. **`fullAll_alt`**: `altSp F`;
  `crk (bc K (altSp F)) = crk (altSp K) = 2` (`bc_altSp`, `crk_altSp` over `K`), `ncrk_altSp = 3` over `F`, 3
  columns. **`fullAll_X`**: `xSp F`; `crk = 6` after every base change (`bc_xSp`, `crk_xSp`), and
  `ncrk_xSp = card {S : Finset (Fin 5) // #S = 2} = choose 5 2 = 10` (`Fintype.card_finset_len`,
  `Fintype.card_fin`, and `decide` for `choose 5 2 = 10`).
- **`fullAll_table`** against `thm12_1_lower` and `Mtable = ![0, 1, 3, 4, 6, 7, 10, 11, 13]`: the nine cases are
  the constructions of `thm12_1_lower` (`0`, `E`, `Alt₃`, `E ⊕ Alt₃`, `Alt₃ ⊕ Alt₃`, `E ⊕ (Alt₃ ⊕ Alt₃)`, `X`,
  `E ⊕ X`, `Alt₃ ⊕ X`), with `(r, w)` = `(0, 0)`, `(1, 1)`, `(2, 3)`, `(3, 4)`, `(4, 6)`, `(5, 7)`, `(6, 10)`,
  `(7, 11)`, `(8, 13)`, which is `Mtable`. (`thm12_1_lower` uses the same spaces up to reindexing; its zero witness
  is `⊥` on `Fin 0`, the same space as `⊤` on `Fin 0`.)
- **`le_Mall_of_fullAll`**: for the witness `L`, `ncrk_le_Mall L : ncrk L ≤ Mall (crk (bc F̄ L))`; the condition of
  `FullAll` at `K = AlgebraicClosure F` (a field in `Type`) gives `crk (bc F̄ L) = r`, and `ncrk L = w`.
- **`Mall_eq_Mtable`** (`Mall r = Mtable r`, `r : Fin 9`): `Mall r ≤ H₁₂(r) = Mtable r` (`Mall_le_H12`,
  `H12_eq_Mtable`), and `Mtable r ≤ Mall r` from `fullAll_table ℚ r`. For example `H₁₂(6) = 6 + H₁₂(3) =
  6 + 3 + H₁₂(1) = 10`.
- **`exists_eq_Mall_of_fin_nine`**: the witness of `fullAll_table F r`, with `crk` over `F̄` equal to `r` (the
  `FullAll` condition at `F̄`) and `ncrk L = Mtable r = Mall r` (`Mall_eq_Mtable`).
- **`defectAll_six`**: `Mall 6 = Mtable 6 = 10`, so `defectAll 6 = 2·6 − 10 = 2` (`omega`).

Statements against docstrings and documents. `Mall` is the paper's `M(r)` (line 133): `ncrkVals r` is the set of
`ncrk_F(L)` over all fields `F : Type`, all finite index types in `Type` and all `L` with
`crk (bc (AlgebraicClosure F) L) = r`, which is the paper's `crk(L)` (line 80), and `ncrk_F(L) = ncrk_{F̄}(L_{F̄})`
by `ncrk_bc_eq`. So `Mall_eq_Mtable` is the exact table of line 137 for the paper's `M` (fields in `Type`),
`defectAll_six` is `Δ(6) = 2` (line 439), and with `three_le_defectAll` the threshold `r = 7` is exact (line 143).
With `ncrk_le_Mall`, `exists_eq_Mall_of_fin_nine` also shows that the table holds over each single field in
`Type`, consistent with the paper's "in every characteristic" (line 135). The docstrings of `Mall_eq_Mtable`,
`exists_eq_Mall_of_fin_nine`, `defectAll_six` and the module docstring say exactly this. One wording nit:
Finding 1.

Forbidden constructs: no `sorry`, `admit`, `axiom`, `native_decide` or `set_option` in the new section or
anywhere in the 41 files. The new section has one `decide` (line 358, `choose 5 2 = 10`, checked by the kernel),
no attribute, no instance and no hidden or control character.

### (d) Resolution of the audit findings — PASS with nits

The response's list of changed sources is confirmed: the source checksums recorded with the audited build
(outside the package) differ from the tarball in exactly `AllFields.lean`, `AnyExt.lean`, `Main.lean`,
`PaperIIIAxioms.lean` and `DEPS.txt`. The 15 new theorems are those of the new section, so 208 + 15 = 223.

1. **Order of the bullets.** Made and correct: in the release description the `AllFields.lean` bullet now follows
   the bullet on the `_final` forms and reads "from the `_anyField` forms", so "from the following" in the first
   bullet again points to the `_final` forms.
2. **Differences, item 3, first bullet.** Made and correct: `AnyExt.lean` and `AllFields.lean` are among the
   exceptions, with one clause each.
3. **The exact table and `Mall`.** Made, by proof, and correct (section (c)). The places named by the finding
   are now true for `Mall` and `defectAll`: the table row "Theorem 1.2 (1), the exact table", the bullet on
   `thm12_1_lower` in Differences item 3, the release-description bullet on the exact table and the exact-table
   bullet of `Main.lean`. The new table row, note 26 (third bullet), the `Main.lean` bullet and the release
   description name the new theorems.
4. **Fields in `Type`.** Made in the four docstrings (`ncrk_le_Mall`, `ncrk_le_two_mul_sub_defectAll`,
   `defectAnyField_div_log_tendsto`, `sliceRank_le_two_mul_sub_defectAll`), in the module docstring, in the table
   rows that quantify over a field and in both release-description bullets. The list in note 26 is incomplete:
   Finding 2.
5. **"Of at most the same size".** Made and correct: the module docstring of `AnyExt.lean` (line 27), the comment
   in the proof of `ncrk_le_ncrk_bc_any`, the `Main.lean` bullet, and the release description ("gives a solution
   in `K` of a polynomial system over `F`").
6. **`r ≥ 1`.** Made and correct: the row for Theorem 1.2 (4) in the paper's form states `SR_F(T) ≤ 2r − Δ(r)`
   and, separately, `2r − Δ(r) ≤ min(…)` for `r ≥ 1`, which is `two_mul_sub_defectAll_le_min`.
- **O1.** Made and correct: the release description says that the abstract (line 65) states the invariance for
  arbitrary field extensions and that Lemma 2.1 (lines 224–229) proves the case `K = F̄`.

### (e) Documents — PASS with nits

- **Counts.** 40 library modules (40 files under `PaperIII/`, counting `Main.lean` as version 6 did) and one
  axiom-check file. 223 declarations = 222 theorems + `act`. 11,865 lines of Lean, recounted over the 41 files
  with the version-6 convention (version 6: 10,927; plus 285 in `AnyExt.lean`, 572 in `AllFields.lean`, 19 in
  `Main.lean` and 62 in the check module). The build section of `FORMALIZATION.md` says 41 modules.
- **Versions and identifiers.** The paper's identifiers, versions 1–5 and the companion record are carried over
  from version 6 unchanged; the added identifier of version 6, `10.5281/zenodo.25500860`, is the one under which
  another published record cites version 6 of this record.
- **"What is new in version 7"**, the six new table rows on `AllFields.lean` and the row on `AnyExt.lean`, the
  definitions paragraph, and notes 25–26 agree with the sources; every Lean identifier in the three documents
  exists in the sources or in Mathlib (for example `LinearMap.exists_leftInverse_of_injective`, used by dot
  notation in `AnyExt.lean`). Two wording nits in note 26: Findings 2 and 3.
- **Differences.** Item 3 (first and last bullets), item 4 and item 5 are changed as described and are
  accurate. The two items removed from the not-formalized lists (the limit over every field together with
  `SR_F(T) ≤ 2r − Δ(r)`, and the equality under non-algebraic extensions; in `FORMALIZATION.md`, the "Field
  extensions" item) are now formalized (`defectAnyField_div_log_tendsto`, `defectAll_div_log_tendsto`,
  `sliceRank_le_two_mul_sub_defectAll`, `ncrk_bc_eq_any`), and no remaining text says otherwise.
- **Claims beyond the sources.** None found in a statement about Lean results. The universe restriction is
  disclosed for `AllFields.lean` as a whole (module docstring, release description, note 26; see Finding 2 for
  the list in note 26); the first assertion of Theorem 1.2 (2) and Lemma 4.2 are
  correctly said not to be stated for `defectAll`. `NOVELTY.md` (version 7 section) claims no novelty for the
  invariance and describes `AllFields.lean` as the paper's own definitions and statements.
- **`AUDIT.md` and `AUDIT_RESOLUTION.md`.** Composition as intended: in `AUDIT.md`, Parts 1–12 are those of
  version 6 except the head (thirteen stages, the Part 13 bullet, "stage 13") and the two references of Part 12
  to its final clean build, now "the final clean build of that stage (not shipped)" and "the dependency list of
  that build"; Part 13 is the audit of the version 7 additions with only its headings changed to the style of
  Part 12. In `AUDIT_RESOLUTION.md`, Parts 1–12 are those of version 6 except the head ("thirteen"), and Part 13
  is the response with only its heading changed. But the head of `AUDIT.md` describes Part 13 inaccurately:
  Finding 4.

### (f) Public wording — PASS

No internal name, absolute path, host name, build tag or excluded word occurs in the release description,
`FORMALIZATION.md`, `NOVELTY.md`, the head and Part 13 of `AUDIT.md`, `AUDIT_RESOLUTION.md`, `LICENSE`,
`lakefile.toml`, `lean-toolchain`, the logs, or the two new modules and the changed lines of `Main.lean` and
the check module. The only matches of the excluded words are in the published Parts 1–12 of `AUDIT.md`, in the
file name of the release description in the wrappers' `SHA256SUMS` (unavoidable, as in version 6), and in
unchanged version-6 modules (the name of a cast-normalization tactic, and one comment).

### Findings

1. **Location:** `lean/PaperIII/AllFields.lean`, the docstrings of `FullAll` (lines 324–325) and `fullAll_table`
   (line 362).
   **Issue:** They say "after every base change", but `FullAll` quantifies only over extension fields
   `K : Type`. Harmless: only `K = F̄`, a field in `Type`, is used, and the lemmas behind it (`crk_bc_top`,
   `bc_altSp`, `bc_xSp`, `crk_bc_dsum`) hold for extensions in any universe. But the record otherwise writes
   "in `Type`" wherever it applies.
   **Fix:** "after every base change to a field in `Type`".

2. **Location:** `FORMALIZATION.md`, note 26, last bullet (lines 519–522); the response to Finding 4 relies on it.
   **Issue:** The list of the theorems of `AllFields.lean` that take their field in `Type` omits
   `ncrk_mem_ncrkVals`, `defectAll_le_defectAnyField`, and the new `FullAll.add`, `fullAll_zero`, `fullAll_one`,
   `fullAll_alt`, `fullAll_X`, `fullAll_table` and `le_Mall_of_fullAll`. Conversely, "the theorems … that take a
   field" reads as all of them, while `crk_bc_top`, `ncrk_le_ncrk_dsum`, `map_bc_le`, `bc_dsum`, `crk_bc_dsum`,
   `ncrk_le_two_mul_crk_bc`, `bc_span_range`, `altM_map`, `bc_altSp`, `xM_map` and `bc_xSp` take fields in any
   universe.
   **Fix:** Complete the list, or write: "the theorems whose field enters `ncrkVals`, `defectAnyField` or
   `FullAll` take it in `Type`; the base-change tools of the module and the `_anyField` forms allow any universe."

3. **Location:** `FORMALIZATION.md`, note 26, first bullet (lines 502–504).
   **Issue:** "every statement about `Δ(r)` follows from the `_anyField` form for a space at which `M(r)` is
   attained" is now too broad: `defectAll_six` also needs `Mall 6 ≥ 10` from the witnesses (third bullet), and
   `defectAll_le_self` comes from `Mat_r(ℚ)`.
   **Fix:** "every lower bound on `Δ(r)` of Theorem 1.2 (1)–(3) follows from …".

4. **Location:** `AUDIT.md`, head (lines 28–36).
   **Issue:** (i) The bullet for Part 13 says that it covers the paper's `M(r)` and `Δ(r)` "with the exact table".
   Part 13 in fact reports the exact table for `Mall` as not proved (its Finding 3); the proof, the section of
   `AllFields.lean` from `bc_span_range` to `defectAll_six`, was added afterwards and is described only in Part 13
   of `AUDIT_RESOLUTION.md`, which does not say that the audit has not seen it (Part 1 of `AUDIT_RESOLUTION.md`
   used the heading "Additions after the audit" for such a case). (ii) The caveat "File and line references in
   Parts 1–12 refer to the sources and documentation as they stood at that stage" leaves out Part 13, whose counts
   and line numbers are those of the audited draft (`AllFields.lean` of 433 lines, 208 printed declarations, 47
   new theorems, 11,708 lines, the line numbers in its Finding 4, "no `decide`"), not those of the release (572
   lines, 223 declarations, 62 new theorems, 11,865 lines; `fullAll_X` uses `decide`).
   **Fix:** Write "Parts 1–13" in the caveat, describe Part 13 as the audit of a draft of stage 13, and add one
   sentence, in the head or in Part 13 of `AUDIT_RESOLUTION.md`, that the exact table for the paper's `M` was
   proved after the audit, in response to its Finding 3, and was not seen by that audit.

### Observations (no change required)

- The response lists the changes to `AllFields.lean` as "new section and docstrings"; the file also gains the
  import of `ExactTable`, which the response names under `DEPS.txt`.
- `xM_map` and `bc_xSp` use `Classical.choice`, while `bc_span_range`, `altM_map` and `bc_altSp` use only
  `propext` and `Quot.sound`. Both are within the standard axioms.

### Overall verdict: PASS with nits

The package is intact and consistent with its build logs, and the tree differs from version 6 only as described.
The new section of `AllFields.lean` re-derives correctly: the base change of `Alt₃` and `X(2, 5)` is the same
space over the extension, the witnesses of `thm12_1_lower` keep their commutative rank under base change, and
hence `Mall r = Mtable r` for `r ≤ 8`, attained over every field in `Type`, and `defectAll 6 = 2`. These are the
paper's exact table and `Δ(6) = 2` for its `M` over all fields, with no named input and only the standard axioms.
The six findings and O1 of the audit are resolved as the response says. The four findings above concern wording
in a docstring, in note 26 and in the head of `AUDIT.md`; none affects a Lean statement or proof.
