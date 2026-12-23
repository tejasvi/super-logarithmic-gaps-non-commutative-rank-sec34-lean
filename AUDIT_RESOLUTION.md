# Resolution of the audit findings

The thirteen parts below answer the thirteen audits in `AUDIT.md`, in the same order.

# Part 1 (stage 1)

### Resolution of the audit findings: Lean formalization of Paper III, Sections 3–4 (part)

The audit's verdict was "PASS after fixes": the problems were in the documentation, and the Lean sources
needed no change. All findings are addressed below.

Some sources were changed:
- docstrings were corrected;
- the redundant hypothesis of N2 was removed;
- a variant of Lemma 4.1 (1) was added for S2.

At the same time, the two remaining `δ_M` lower bounds of Theorem 1.3 (2) were added (`DeltaMTwo.lean`, and
`deltaM_superlog_of` in `Main.lean`). The package was rebuilt from scratch:
- 15 modules, all without error;
- no compiler messages apart from the axiom output;
- 29 theorems printed, each with standard axioms only.

### Must-Fix

- **M1** (the input of Theorem 1.2 (2) is its own first assertion).
  - Fixed. The table row now reads "Theorem 1.2 (2), second part: the threshold sequence `r̃₀` and the
    logarithmic bound, for an abstract `Δ`". Its inputs are listed as the first assertion of Theorem 1.2 (2),
    `Δ(t) ≥ 3` for `t ≥ 7`, and, for `defect_ge_log_all`, `Δ(t) ≥ 1`.
  - Differences item 2 now says that the first assertion is an input and that its proof from Lemma 4.1 (1)–(3)
    is not formalized.
  - The docstrings of `Thm12Two.lean` and `Main.lean` were aligned with this.
- **M2** (the "Not formalized" list was incomplete). Fixed: bullets added for each of (a)–(d).
  - (a) Lemma 3.1 (2).
    - The bound `ncrk(L) ≤ r + min(ncrk Q, ncrk R)` and the normal form remain inputs.
    - `r_Q + r_R ≤ r` is now proved in normal form; see S2.
  - (b) Theorem 1.2 (2): the proof of its first assertion, Lemma 4.1 (3), and the matrix-space form of its
    bound.
  - (c) Theorem 1.2 (3) beyond its main display: `T_{K+4}`, `Δ(r)/log r → ∞`, and `K = log₂* r − 5`. The
    table now says "main display".
  - (d) The abstract `Δ` and `M`, in the new Differences item 4. It lists the facts about the true `M` used
    as inputs: monotonicity, and `t ≤ M(t)`, i.e. `Δ(t) ≤ t`.

### Should-Fix

- **S1** (one field). Fixed: new Differences item 3, using the suggested wording.
- **S2** (Lemma 4.1 (1) is only a numerical core). Both remedies were applied.
  - The rows are now labelled "Lemma 4.1 (1), numerical core". The input `ncrk X = 0` when `crk X = 0` is
    listed.
  - A new variant `lemma41_part1_normal` (`Lemma41Two.lean`) takes `diag(I_r, 0) ∈ L`, `crk L = r` and an
    infinite field. It proves `crk Q + crk R ≤ r` (`crk_blkQ_add_crk_blkR_le`, from `R(B) Q(B) = 0` at a
    generic `B` via `higher_id` and `exists_common`), and `ncrk X = 0` for `crk X = 0`
    (`ncrk_eq_zero_of_crk_eq_zero`).
- **S3** (missing inputs). Fixed. The table lists `hbase` and `hone` for Theorem 1.2 (2), and `Δ(t) ≤ t`
  together with the inputs of `defect_superlog_of` for Theorem 1.2 (3).
- **S4** (Integration section). Fixed, with both suggested wordings:
  - transport along `L ↦ P L Q` with re-indexing;
  - only `hsum`, `hnQ`, `hnR`.
- **S5** (novelty overstated). Fixed. The novelty note now says:
  - "Lemma 4.1 (1) (the numerical core, and its normal form over an infinite field with `crk Q + crk R ≤ r`
    proved)";
  - "the five lower bounds on `δ_M` in Theorem 1.3 (2), for an abstract `M`". All five are now formalized.

### Nits

- **N1.** "five points", in the delta and in the docstring of `Alt3.lean`.
- **N2.** The hypothesis `M 0 = 0` was removed from `deltaM_ge_s2`. It is now derived from `M ≤ H₁₂`.
- **N3.** The `δ_M` row states each bound with its range and drops the labels (a)–(e).
- **N4.** Added to Differences item 2: `Bootstrap` follows from Lemma 4.2 together with `Δ(t) ≤ t`, through
  `D ≤ Δ(r₀) ≤ r₀` and `8 r₀ + 4D + 9η ≤ 16 r₀`.
- **N5.** The axiom statement now refers to the theorems listed in `PaperIII/Main.lean`.
- **N6.** No change. The degenerate case `r₀ = 0` is harmless, as the audit notes.
- **N7.** The "Not formalized" list names the exact table `M(0..8)` and the exactness of the threshold `r = 7`.
- **N8.** No change. The file names follow the convention of the earlier delivered packages.
- **N9.** The docstring of `Thm12One.lean` now says that the companion formalization is meant to supply
  these inputs and that the link is not checked here.

### Additions after the audit (to be re-audited)

- `DeltaMTwo.lean`:
  - `deltaM_pow`: `δ_M(2^k) ≥ 6` for `k ≥ 4`;
  - `deltaM_superlog`: `δ_M(r) ≥ c_K ∏ log₂^{(j)} r` for `r ≥ 4 R_K`;
  - supporting lemmas `H12_double_le`, `s2_two_pow_sub_one`, `H12_pow_pair`, `prod_ilog_le`,
    `ilog_ge_sixtyfour`, `ilog_chain`, `sum_two_div_ilog_le`, `half_prod_le_prod_sub_two`, `ilog_quarter`.
- `Main.lean`: `deltaM_superlog_of`, which derives the super-logarithmic bound from the inputs of
  `defect_superlog_of` for `Δ(t) = 2t − M(t)`.
- `Lemma41Two.lean`: `crk_blkQ_add_crk_blkR_le`, `lemma41_part1_normal`.

### Re-verification nits

The re-verification verdict was PASS. Its four optional nits were also addressed:
- **n1.** The docstring of `defect_ge_of_threshold` now names the first assertion of Theorem 1.2 (2).
- **n2.** The note on `ncrk_le_H12_of` now says it takes the conclusions of the base cases as inputs, and
  that their proofs are not formalized.
- **n3.** The input lists of `defect_superlog_of` and `deltaM_superlog_of` now name exactly their arguments.
  The second also says which facts it derives.
- **n4.** Differences item 1 and the header of `DeltaMTwo.lean` now say that `deltaM_superlog` assumes only
  `M(t) ≤ 2t`.

n1 and n4 change docstrings only. The package was rebuilt from scratch afterwards: 15 modules without error,
no compiler messages apart from the axiom output, 29 theorems with standard axioms only.

The final confirmation was PASS. Its one cosmetic remark was also taken: in Differences item 1, the
sentence on `M(t) ≤ 2t` now comes last, so that "this hypothesis is stronger" refers to `M ≤ H₁₂`. This is a
documentation change only.

# Part 2 (stage 2)

### Resolution of the audit findings: Lean formalization of Paper III, Sections 3–4 (part)

The audit's verdict was "PASS after fixes". No Lean statement was found wrong, and the build record was
clean. All findings are addressed below.

The package was rebuilt from scratch after the changes:
- 20 modules, all without error;
- no compiler messages apart from the axiom output;
- 45 theorems printed, each with standard axioms only.

### Must-Fix

- **M1** (Lemma 4.1 (3): the uniqueness of the minimal compression was claimed but not stated). Fixed by
  option (b), in Lean.
  - New theorem `lemma41_part3_min_comp` (`Lemma41Three.lean`): every `(U, Y)` with
    `LIsComp (L.map Rlin) U Y` and size `lncrk (L.map Rlin)` has `U = ⊤` and `dim Y = r − D`. This is the
    paper's "every minimal `(p, q)`-compression of `R(L)` equals `(r − D, 0)`".
  - The proof combines `lemma41_part3_core` (the case `p, q ≥ 1`) with the case `Y = 0`, where
    `U ≤ kerR L = ⊥`.
  - `lemma41_part3` is now derived from it.
  - The module docstring, `Main.lean`, the axiom check and the table row name the new theorem.

### Should-Fix

- **S1** (stale docstrings). Fixed in all three files.
  - `Main.lean`: the first assertion of Theorem 1.2 (2) is an input only of the abstract-`Δ` results, and is
    proved for matrix spaces by `spaceBound_step`.
  - `Thm12Two.lean`: points to `spaceBound_step`.
  - `Thm12One.lean`: points to `blockStep`.
- **S2** (field caveat). Fixed in Differences item 3, including the optional, stronger point.
  - For infinite `K` that are not algebraically closed, the base cases follow through Lemma 2.1.
  - `SpaceBound K D r₀` for every algebraically closed `K` is the paper's hypothesis, so `spaceBound_step`
    at each algebraically closed field is the paper's first assertion.
  - The extension `L ↦ L ⊗ F̄` and `PR_F = ncrk_F = ncrk` are not formalized here.

### Nits

- **N1.** `Main.lean` now names all 45 theorems of the axiom check, including `spaceBound_three`,
  `SpaceBound.lin` and `lncrk_map_arrowCongr`.
- **N2.** The Lemma 4.1 (3) row now says that `SpaceBound K 1 1` is proved by `spaceBound_one`.
- **N3.** Added a sentence: the paper's `r₀ ≥ 1` is not assumed, and for `r₀ = 0` the hypothesis fails at
  the zero space.
- **N4.** Reworded: only `spaceBound_step` proves the first assertion; `ncrk_log_bound` uses it.
- **N5.** No change needed: with M1 fixed in Lean, "Lemma 4.1 (1)–(3)" in the novelty note is accurate.
- **N6.** No change. The Mathlib commit is the one used throughout the series. The logs record the Lean
  version only.

The re-verification verdict was PASS. Its one optional remark was also taken: Differences item 3 now notes
that the passage through Lemma 2.1 uses that, over an infinite field, the largest rank equals the generic
rank. This is a documentation change only.

# Part 3 (stage 3)

### Resolution of the audit findings: Lean formalization of Paper III, Sections 3–4 (part)

The audit's verdict was PASS, with no Must-Fix findings. The two Should-Fix findings and the nits are
addressed below.

The package was rebuilt from scratch after the changes:
- 23 modules, all without error;
- no compiler messages apart from the axiom output;
- 51 theorems printed, each with standard axioms only.

### Should-Fix

- **S1** (note 12 said that `compBlocks` is shared with the proof of Lemma 4.1 (3)). Reworded. `compBlocks`
  is a general form of the block analysis in that proof, which keeps its own copy.
- **S2** (`compBlocks` states less than its docstring). Fixed in Lean. The conclusion now also states:
  - `IsCompl U C`;
  - `Q̄(B) x = π_C (Qf(B) x)`, where `π_C` is the projection onto `C` along `U`.

  The only caller, `lemma42_step4`, ignores the two new components.

### Nits

- **N1.** Note 12 now explains that `(D − 3η + 2)/2` equals `⌈(D − 3η + 1)/2⌉` because `3η < D`.
- **N2.** The `SuperLogSpaces.lean` docstring names the actual lemmas `le_defectK`,
  `le_defectK_of_spaceBound` and `spaceBound_of_le_defectK`.
- **N3.** The field-caveat bullet now names `spaceBound_bootstrap` alongside `spaceBound_step`.
- **N4.** The novelty note now says that Lemma 4.2 is formalized for matrix spaces over infinite fields.
- **N5.** The `SuperLogSpaces.lean` docstring notes that `defectK` uses truncated subtraction, which agrees
  with the true defect over infinite fields.
- **N6.** No change. As the audit notes, the order of the case split is harmless.
- **N7.** No change to the record. The shipped logs are cleaned of the build host name and paths by the
  packaging step. The Mathlib commit is the one used throughout the series.

The re-verification verdict was PASS. Its one optional remark is left as is: the docstring of
`SuperLogSpaces.lean` cites `crk_le_ncrk` where `ncrk ≤ 2 crk` alone suffices, which is harmless and does
not justify another rebuild.

# Part 4 (stage 4)

### Resolution of the audit findings: Lean formalization of Paper III, Sections 3–4 (part)

The audit's verdict was "PASS after fixes", with no Must-Fix findings. The Should-Fix findings and the nits are
addressed below.

The package was rebuilt from scratch after the changes:
- 25 modules, all without error;
- no compiler messages apart from the axiom output;
- 62 theorems printed, each with standard axioms only.

### Should-Fix

- **S1** (the paragraph after "Supporting results" said that Proposition 3.3 is not formalized). Reworded. It
  now says that Proposition 3.3 is formalized from the classification (`ncrkBound_five`), names the corollaries
  that use it, and lists what remains unformalized:
  - the classification itself;
  - the case `r = 4`;
  - Lemma 3.4;
  - Proposition 3.5.
- **S2** (the "Finite fields" bullet). Proposition 3.3 is now listed.
- **S3** (Differences item 5). Reworded:
  - `Alt3Classification K` is the "only if" direction of the statement the paper derives from the cited
    classification, and for algebraically closed `K` it follows from the cited result as in the paper;
  - `ncrkBound_five` is meant for `K = F̄`, and other infinite `K` go through Lemma 2.1.

### Nits

- **N1.** The `Transpose.lean` docstring now names `ncrk_map_tr` and `crk_map_tr`. This is a source change; the
  package was rebuilt.
- **N2.** "Supporting results" lists `alt3_left_outer`, `bilin_vanish_of_generic`, `quad_vanish` and
  `alt3Type_full`.
- **N3.** Done in Lean. The new theorem `alt3Type_full` (`Prop33.lean`) shows that the full space
  `Alt₃ ⊆ Mat₃(K)` is of type `Alt₃`, with `ι = π = 1`. It is listed in `Main.lean` and in the axiom check,
  which now prints 62 theorems.
- **N4.** Note 14 says that `prop33_case2` needs only `Q(L)` of type `Alt₃` and `ncrk R(L) ≥ 3`.
- **N5.** The novelty note now says that the classification is taken as a named input (`Alt3Classification`).
- **N6.** The input column of `ncrk_le_H12_of` and `ncrk_le_H12_inf` adds "(proved from the classification by
  `ncrkBound_five`)" to the base case `r = 5`.

### After re-verification (final verdict PASS)

- Optional wording nit ("the named input is consistent"): fixed in `FORMALIZATION.md`. "Supporting
  results" now calls `Alt3Type` the conclusion of the named input `Alt3Classification`. Differences item 5 now
  reads "Sanity check of the encoding: …; the truth of `Alt3Classification K` for algebraically closed `K` rests
  on the cited classification." This is a docs-only edit with no rebuild.
- The same phrase in the `alt3Type_full` docstring (`Prop33.lean`) is a source change. As the auditor suggested,
  it is left for the next source revision, so the shipped sources stay byte-identical to the audited clean build.

# Part 5 (stage 5)

### Resolution of the audit findings: Lean formalization of Paper III, Sections 3–4 (part)

The audit's verdict was PASS, with no Must-Fix and no Should-Fix findings. The optional nits are addressed
below. All changes are to the documentation; the Lean sources are byte-identical to the audited clean build.

### Nits

- **N1** ("Not formalized", the case `r = 8`). Now reads `M(8) ≤ 13`, says that this case enters as the named
  base case `NcrkBound K 8 13`, and that Lemma 3.4 is used only in its proof.
- **N2** (note 15, the minimal compressions of `R'`). Note 15 now says that `R̄(B)` is defined on a complement
  `C` of `U`, and that `Δ ≥ 1` is what forces full commutative rank of `R̄` when `codim U ≤ 2`.
- **N3** (note 15, the step `d_{R'} = 6`). Note 15 now says that the Lean step bounds `ncrk R'` for every
  `e'' = 6 − d_{Q'} ≥ 2`, which covers the paper's case `e'' = 2` and also `e'' = 3`.
- **N4** (Differences item 3). The list of results that assume `K` infinite now includes Proposition 3.3 and the
  case `r = 12` of Proposition 3.5.
- **N5** (two source docstrings: the gloss of `lcol_three` in `Main.lean`, and the `proj_kerR` docstring, which
  reads as universal although the theorem is existential). These are source changes. They are left for the
  next source revision, so that the shipped sources stay byte-identical to the audited clean build.
- **N6** (helper lemmas not listed in "Supporting results" or the axiom check). No change: their axioms are
  covered by those of the theorems that use them, which are printed.

# Part 6 (stage 6)

### Resolution of the audit findings: Lean formalization of Paper III, Sections 3–4 (part)

The audit's verdict was PASS, with no Must-Fix and no Should-Fix findings. All optional nits were taken. The
source changes are to docstrings only, together with the open docstring nits of the previous stage, which
were deferred to this source revision. The package was rebuilt from scratch after the changes:
- 28 modules, all without error;
- no compiler messages apart from the axiom output;
- 90 theorems printed, each with standard axioms only.

### Nits

- **N1** ("every minimal compression of `R(L)` is `(6, 0)`" attributed to `top8_comp`).
  - Note 17 now says that every minimal compression of `R(L)` is `(6, 0)` because `Y = 0` contradicts `d_R = 8`
    and otherwise `top8_core` applies.
  - It also says that `top8_comp` states the consequence used: the images of the `R(B)` lie in a subspace of
    dimension at most 6.
  - The module docstring of `Prop35Eight.lean`, the docstring of `top8_comp` and the summary in `Main.lean` are
    reworded in the same way.
- **N2** (note 16, the lifted compression). Now written as the pair `(U_X, Y_X)`. The note names the facts the
  lift uses (`S ≡ 0`, `Q(L)` maps into `U`) and the step `ncrk M(L) ≤ crk M(L)`.
- **N3** (note 17, `d_R = 8`). Now says that Lean uses `Δ ≥ 1` and `Δ(3) ≥ 2` where the paper uses `M(2) = 3`
  and `M(3) = 4`.
- **N4** (novelty note). Lemma 3.4 is now listed separately, from the classification only.
- **N5** (`F⁸` in statements over `K`). Now `K⁸`, in the docs and in the docstrings of `Lemma34.lean`.
- **N6** (source docstrings).
  - In `Main.lean`:
    - "complement of the common kernel" now reads "a complement of a subspace of codimension at most `6` on
      which every `Q(B)` vanishes", as in the code;
    - "Tool:" now reads "Tools:";
    - the gloss of `lcol_three` now says that, from the classification, the images of a space of linear maps
      with `lcrk = 2` and `lncrk = 3` span at most 3 dimensions.
  - The docstring of `proj_kerR` (`Prop35.lean`) now states the existence of `P` and `P Q(L)`.
  - The module docstring of `Prop35Eight.lean` says "codimension at most `6`", in place of "codimension `6`".

### After re-verification (final verdict PASS)

- **R1** (duplicate clause in note 16). Removed: "so `ncrk M(L) ≤ dim U − 2`" now ends only the bullet on
  `ncrk M(L) ≤ crk M(L)`. This is a docs-only edit, with no rebuild.
- **R2** (word order in the `Main.lean` summary: `top8_comp` is applied to the transpose, Lemma 3.4 to `Q₀`).
  This is a source docstring. It is left for the next source revision, so that the shipped sources stay
  byte-identical to the re-verified clean build.

# Part 7 (stage 7)

### Resolution of the audit findings: Lean formalization of Paper III, Sections 3–4 (part)

The audit's verdict was PASS, with no Must-Fix and no Should-Fix findings. The optional nits are addressed
below. All changes are to the documentation; the Lean sources are byte-identical to the audited clean build.

### Nits

1. **Novelty note, "proves them by hand".** The introduction now says that the paper proves the listed
   results by hand, except the bound `M(4) ≤ 6`, which it cites from the earlier paper.
2. **Differences item 5, the bullet for `ncrkBound_four`.** It now says, as for the other base cases, that it
   is meant for `K = F̄`.
3. **"`ncrk = 7`" in note 18.** It now reads "`ncrk ≥ 7` (so `ncrk = 7`, the largest value allowed by `Δ ≥ 1`)".
   The two source docstrings that say "`ncrk = 7`" are correct as written (`ncrk ≤ 7` by `Δ ≥ 1`) and are left
   unchanged, so that the shipped sources stay byte-identical to the audited clean build.
4. **`alt3_blocks_false` repeats the proof of `prop33_case1`.** No change. This is deliberate: it keeps
   `Prop33.lean` byte-identical to the audited earlier stages.
5. **Raw logs.** Only sanitized logs are shipped (`logs/full/`). The checksum list of transferred files is not
   shipped.

# Part 8 (stage 8)

### Resolution of the audit findings: Lean formalization of Paper III, Sections 3–4 (part)

The audit's verdict was PASS, with no Must-Fix and no Should-Fix findings. The optional nits are addressed
below. All changes are to the documentation; the Lean sources are byte-identical to the audited clean build.

### Nits

1. **"the 105 theorems listed in `Main.lean`".** The header now says that the axiom check prints the theorems
   listed in `Main.lean` together with the helper results `ilog_tower` and `ilog_strictMono`.
2. **Note 19, departures from the paper.** Note 19 now says that each factor is compared directly with
   `T_{K+4−j}` (the paper goes through the `K`-th iterate), and that `m ≥ 6` and `r > T_{m−1}` are proved from
   the definition of `log₂*` (the paper asserts them).
3. **Novelty note, "from the same base cases".** The entry now says that the new statements are proved for an
   abstract `Δ` and, for matrix spaces over infinite fields, from the classification.
4. **The name `ilog_strictMono`.** No change. Its docstring states the condition (intermediate values at least
   `1`), and renaming would change the sources.
5. **`tower` and `logstar` under "Supporting results".** No change. This matches how the other definitions in
   this formalization are documented.

# Part 9 (stage 9)

### Resolution of the audit findings: Lean formalization of Paper III, Sections 3–4 (part)

The audit's verdict was "PASS after fixes", with no Must-Fix findings. The three Should-Fix findings were in the
documentation. They are fixed below, and the optional nits were taken. Two of the nits are source docstrings
(`Prop33.lean` and `Main.lean`). The package was rebuilt from scratch after these docstring-only changes:
- 32 modules, all without error;
- no compiler messages apart from the axiom output;
- 125 theorems printed, each with standard axioms only.

The axiom output is byte-identical to that of the audited build.

### Should-Fix

1. **Note 20, "this is where an infinite field is used".** The note now says that the choice of `τ ∉ {0, 1}` is
   one place where an infinite field is used. It also says the field is used through Lemma 3.1,
   `crk Q + crk R ≤ r`, `Δ ≥ 1` and generic points.
2. **Note 20, "values of a dual basis".** The note now says that the values of `u, q₀, q₁` at
   `diag(I₂, 0)`, `B₁`, `B₂` form a unitriangular matrix.
3. **Novelty note, lead sentence.** It now names both results that the paper cites rather than proves: the
   bound `M(4) ≤ 6`, and the classification of matrix spaces of rank at most 2. For the classification it says
   that the proof here follows the self-contained proof of the earlier paper.

### Nits

- **The `alt3Type_full` docstring (`Prop33.lean`)** now says that `Alt3Classification K` is proved over every
  infinite field in `Alt3Class.lean`. This is a source change and was rebuilt.
- **`alt3_normal`** is now named in the `Main.lean` summary (source change, rebuilt). The delta doc's header
  is therefore accurate as it stands.
- **Differences item 5.** It now says that `ncrkBound_five` uses the classification in all three of its
  cases.
- **Differences item 3.** The base-case bullet now credits the earlier paper for `r = 4`.
- **Note 20, the rank-1 lemma.** It now says that the earlier paper cites a lemma on spaces of rank-1 matrices
  from another source, and that this argument replaces it.
- **Novelty note.** The final claim now names the results that hold with no named input: the base cases of
  Theorem 1.2 (1), Lemma 3.4 and Theorem 1.2 (1)–(3) for matrix spaces.
- **`koszul2`.** It is now marked "over every field" in "Supporting results".

### After re-verification

- **New Should-Fix (novelty note, lead sentence).** The parenthetical now says that the consequence of the
  classification used by the paper (for `crk = 2` and `ncrk = 3`) is proved here, not the classification
  itself.
- **Cosmetic.** Two over-long lines of the delta doc are rewrapped; Differences item 3 now also says "the
  consequence of the classification".

These are documentation edits only, with no rebuild.

# Part 10 (stage 10)

### Audit resolution: Paper III, Sections 3–4, every-field passage (stage 10)

The audit (Part 10 of `AUDIT.md`) found no problem in the Lean statements, proofs or build. It required one wording
correction in the novelty note (D1) and listed nits (A1/D3, B1/D4, D2) and one optional addition (D5). All
were applied.

1. **D1 (required), `NOVELTY.md`.** The sentence contrasting this package's filtration argument with the
   separate package's is replaced. It now says that this package proves the compression part of Lemma 2.1
   itself, with its own definitions, so that it stays standalone, and that the filtration argument has the
   same form in both packages (induction on the dimension of the space of entries), in place of the paper's
   filtration by coordinates and averaging.
2. **A1/D3.** "Theorem 1.2 (1)–(3) over every field" now reads "the bounds of Theorem 1.2 (1)–(3)" in
   `AnyField.lean`, `Main.lean` (docstrings), `NOVELTY.md` and `FORMALIZATION.md`. The delta
   also says that the limit `Δ(r)/log r → ∞` is stated over one infinite field
   (`defectK_div_log_tendsto_final`) and has no `_anyField` form.
3. **B1/D4.** Note 21 now says that `U ∩ ker f` has entries in `S ∩ ker f` and is mapped into `W ∩ ker f`, and
   that no condition on the entries of `W` is needed.
4. **D2.** The "One field" bullets under Differences now except the `_anyField` forms.
5. **D5.** "Not formalized" now lists the equality `ncrk_K(L_K) = ncrk_F(L)` for non-algebraic `K/F` (only
   `≤` is proved, `ncrk_bc_le`).

The docstring edits changed `PaperIII/AnyField.lean` and `PaperIII/Main.lean` (comments only). The package was
rebuilt from scratch (the final clean build): 33/33 modules, no compiler messages apart from the `#print axioms` output,
137 declarations with standard axioms only, 8,890 lines. Only those two source files differ from the first clean build.

After the re-verification (PASS), two optional points were applied to the documentation only: the "One field"
exception now covers all statements of `AnyField.lean`, and a few reflowed lines in the delta and the novelty
note were rewrapped. No source file changed.

# Part 11 (stage 11)

### Audit resolution: Paper III, Theorem 1.2 (4), slice rank over every field (stage 11)

The audit (Part 11 of `AUDIT.md`) found no problem in the Lean statements, proofs or build, and no change to the Lean
is needed. It recommended three documentation fixes (D1–D3) and listed optional points (D4, D5, B1). All were
applied, to the documentation only; no source file changed, so the audited clean build stands.

1. **D1.** "Differences 3", first bullet, now names `SliceRank.lean` as a second exception, alongside
   `AnyField.lean`.
2. **D2.** "Differences 4" now lists `2r − 3` for `r ≥ 7` among the bounds stated directly. It also says that
   the content of `SR_F(T) ≤ 2r − Δ(r)` for one tensor is `sliceRank_le_ncrk` together with `ncrk_bc_eq` and
   `genRank_eq_crk`.
3. **D3.** The first "Not formalized" bullet now says the bounds of Theorem 1.2 (1)–(4).
4. **D4.** The two badly wrapped paragraphs are rewrapped, and so is the long line that the D5 edit created
   (noted in the re-verification).
5. **D5.** The novelty note now says that slice rank is defined in some independent Lean projects, around Tao's
   slice-rank lemma and tensor ranks, and that Mathlib does not define it.
6. **B1.** Note 22 now says that the `_anyField` forms contain the descent `ncrk_F(M) ≤ ncrk(M)` of Lemma 2.1,
   which the paper applies before covering.

This package ships together with the earlier every-field step (stage 10: Lemma 2.1 without `PR_F` and the
`_anyField` forms), whose audit and resolution are included as Part 10 of `AUDIT.md` and Part 10 of `AUDIT_RESOLUTION.md`.
The logs shipped with version 5 were those of the stage 11 clean build (34 modules), which contains the audited stage 10
sources unchanged apart from the import of `SliceRank` and the docstring bullet in `Main.lean`, the new axiom
lines and the new `DEPS.txt` entries.

# Part 12 (stage 12)

### Audit resolution: Paper III, exact table and Theorem 1.4 (1)–(2) upper bounds (stage 12)

The audit (Part 12 of `AUDIT.md`) found no problem in the Lean statements, proofs or build. Its recommended fixes were
to the documentation and docstrings; all were applied, and the optional point D6 was taken as a new module.

1. **A2 (`Δ(6) = 2`).** The lower bounds alone give `M(6) ≥ 10`, i.e. `Δ(6) ≤ 2`. A new module
   `ExactTable.lean` proves `H12_eq_Mtable` (`H₁₂(r) = Mtable r` for `r ≤ 8`) and `exact_table`, which combines
   the upper bound over every field (`ncrk_le_H12_anyField`) with the lower bounds (`thm12_1_lower`). The claims of
   `Δ(6) = 2` in `Main.lean` and the delta now cite `exact_table`, and the novelty note now derives it from the
   exact table; the lower-bound row of the
   delta says `Δ(6) ≤ 2`, and a new row lists the exact table.
2. **B1.** Note 23 now says that the triangularity of `B₂` uses the paper's bijection `Ψ` and is certified by a
   potential function in place of the paper's argument.
3. **D1.** The titles of the delta and the novelty note, and the summary heading of `Main.lean`, now say
   "Sections 3–4 (part), with parts of Sections 2 and 5".
4. **D2.** Note 23 now says "the separate package that formalizes Theorem 1.1".
5. **D3.** The list of results that assume `K` infinite and the first "Not formalized" bullet now include
   Theorem 1.4 (1)–(2) (except the `_anyField` forms).
6. **D4.** The novelty note now says that only part (1) of Theorem 1.4 is proved from Lemma 3.1 in place of the
   Kronecker canonical form.
7. **D5.** The credit to the separate package no longer mentions the partition-rank bound of Theorem 1.3 (2).
8. **A1.** The heading of `DimBounds.lean` and of note 24 now say "Theorem 1.4 (1) and the upper bound of
   Theorem 1.4 (2)".
9. **D7.** "Differences" now says that `α_F(m)` is not defined here, that `α_F(1) = α_F(2) = 1` and
   `α_F(3) ≤ 3/2` are the content of the two `_anyField` theorems of `DimBounds.lean`, and "Not formalized" lists
   `α_F(3) = 3/2` (which needs the exactness statement) and the bounds for `m ≥ 4`.

The source changes (the new module `ExactTable.lean`, its import and docstrings in `Main.lean`, one docstring
of `DimBounds.lean`, two new `#print axioms` lines and the `DEPS.txt` entries) were followed by a clean
rebuild from scratch: 39 modules, no
compiler messages apart from the `#print axioms` output, 161 declarations with standard axioms only,
10,927 lines. Relative to the first clean build, only `ExactTable.lean` (new), `Main.lean`, `DimBounds.lean`,
`AxiomsCheck/PaperIIIAxioms.lean` and `DEPS.txt` differ.

After the re-verification (PASS), its cosmetic points were applied to the documentation only: the delta now
says that `H12_eq_Mtable` is in `ExactTable.lean`, and three lines were rewrapped. No source file changed.

# Part 13 (stage 13)

### Response to the audit of the version 7 additions

The audit found no error in a Lean statement or proof (overall verdict PASS with nits). All six findings were
taken. Finding 3 was resolved by a proof rather than by rewording, so that the exact table now holds for the
paper's `M`. The sources changed only in `PaperIII/AllFields.lean` (new section, new import of `ExactTable`, and
docstrings), `PaperIII/AnyExt.lean` (two phrases), `PaperIII/Main.lean` (docstring),
`AxiomsCheck/PaperIIIAxioms.lean` (the 15 new theorems) and `DEPS.txt` (the new import of `ExactTable.lean`). A
new clean build of all 41 modules compiles with no message except the axiom output: 223 declarations, all within
`[propext, Classical.choice, Quot.sound]`.

1. **Release description, order of the bullets.** Taken. The `AllFields.lean` bullet now follows the bullet on
   the `_final` forms and says that it comes from the `_anyField` forms.
2. **Differences, item 3, first bullet.** Taken. `AnyExt.lean` and `AllFields.lean` are added to the exceptions,
   with a clause for each: `ncrk_bc_eq_any` relates a space over `F` to its base change to any extension, and
   the statements of `AllFields.lean` range over all fields `F` in `Type`, with the commutative rank over `F̄`.
3. **The exact table and `Mall`.** Taken, by proof. New in `AllFields.lean`:
   - `bc_span_range`: the base change of the span of a family is the span of the base changes;
   - `altM_map`, `bc_altSp`, `xM_map`, `bc_xSp`: the base change of `Alt₃` and of `X(2, 5)` over `F` is the same
     space over the extension;
   - `FullAll F r w` (a space with `w` columns and `ncrk = w` whose commutative rank is `r` after every base
     change), `FullAll.add` (with `bc_dsum`, `crk_bc_dsum` and `full_dsum`), `fullAll_zero`, `fullAll_one`,
     `fullAll_alt`, `fullAll_X`, and `fullAll_table`: the witnesses of `thm12_1_lower`, over every field
     `F` in `Type`;
   - `le_Mall_of_fullAll`, `Mall_eq_Mtable` (`M(r) = Mtable r` for `r ≤ 8`, from `Mall_le_H12`,
     `H12_eq_Mtable` and the witnesses over `ℚ`), `exists_eq_Mall_of_fin_nine` (attained over every field `F`
     in `Type`, with the commutative rank over `F̄`), and `defectAll_six` (`Δ(6) = 2`).

   The statements in the places listed by the finding are now true for `Mall` and `defectAll` as well. The
   table gets a row for the exact table of the paper's `M`, note 26 describes the argument, and `Main.lean`
   and the release description name the new theorems. These additions were made after the audit and were not
   seen by it; the final check, reproduced at the end of Part 13 of `AUDIT.md`, re-derives them.
4. **Fields in `Type`.** Taken. The docstrings of `ncrk_le_Mall`, `ncrk_le_two_mul_sub_defectAll`,
   `defectAnyField_div_log_tendsto` and `sliceRank_le_two_mul_sub_defectAll`, and the module docstring, now say
   "every field `F` in `Type`". So do the table rows and the release-description bullets. Note 26 says which
   theorems of `AllFields.lean` take their field in `Type`, and that the `_anyField` forms allow any universe.
5. **"Of the same size".** Taken. `AnyExt.lean` (module docstring and the comment in the proof of
   `ncrk_le_ncrk_bc_any`) and the `Main.lean` bullet now say "of at most the same size". The release description
   now says that a minimal compression of `L_K` gives a solution in `K` of a polynomial system over `F`.
6. **`r ≥ 1`.** Taken. The row for Theorem 1.2 (4) in the paper's form states `SR_F(T) ≤ 2r − Δ(r)` and,
   separately, `2r − Δ(r) ≤ min(…)` for `r ≥ 1`.

**Observations.** O1 is taken: the release description now says that the paper's abstract states the
invariance for arbitrary field extensions and that Lemma 2.1 proves the case `K = F̄`. O2–O4 need no change.

---

### Response to the final check of version 7

The final check found no error in a Lean statement or proof (overall verdict PASS with nits). All four findings
were taken; they change one docstring line of `PaperIII/AllFields.lean`, note 26 of `FORMALIZATION.md` and the
head of `AUDIT.md`. A new clean build of all 41 modules compiles with no message except the axiom output (223
declarations, all within `[propext, Classical.choice, Quot.sound]`), and the package was rebuilt from it.

1. **`FullAll`, `fullAll_table`.** Taken. Their docstrings now say "after every base change to a field in
   `Type`", and the module docstring names `bc_altSp` and `bc_xSp` (any universe) apart from `FullAll` (extensions
   in `Type`).
2. **Note 26, last bullet.** Taken, with the suggested wording: the theorems whose field enters `ncrkVals`,
   `defectAnyField` or `FullAll` take it in `Type`; the base-change tools of the module, which are listed, and the
   `_anyField` forms allow any universe.
3. **Note 26, first bullet.** Taken: "every lower bound on `Δ(r)` of Theorem 1.2 (1)–(3) follows from the
   `_anyField` form for a space at which `M(r)` is attained".
4. **Head of `AUDIT.md`.** Taken. The caveat on stage-specific references now covers Parts 1–13 and says that
   Part 13 refers to the audited draft and its final check to the released package. The bullet for Part 13
   describes it as the audit of a draft of stage 13 and says that the exact table for the paper's `M` was proved
   after that audit, in response to its Finding 3, was not seen by it, and is covered by the final check. Part 13
   of `AUDIT_RESOLUTION.md` says the same in its answer to Finding 3.

**Observations.** The first is taken: the response to the audit now names the new import of `ExactTable` among
the changes to `AllFields.lean`. The second needs no change.
