# Lean formalization: Paper III, Sections 3–4 (part)

Paper: "Super-Logarithmic Gaps for Non-Commutative Rank, Dimension-Dependent Bounds, and Tightness of
the Multilinear Partition-Rank Constant 2^d" (Zenodo 10.5281/zenodo.25458155). Toolchain: Lean 4.35.0,
Mathlib `56a00585`. A standalone package (namespace `PaperIII`) that depends only on Mathlib.

`AxiomsCheck/PaperIIIAxioms.lean` prints the axioms of the 62 theorems listed in `PaperIII/Main.lean`.
Each uses only the standard axioms: `[propext, Classical.choice, Quot.sound]`, or for some only
`[propext, Quot.sound]`. The sources contain no `sorry`, no `axiom`, no `native_decide` and no
`set_option`.

## Definitions

`PaperIII/Defs.lean` restates, word for word, the definitions of the companion formalization of
`ncrk(L) ≤ 2r − s₂(r)`:
- `crk L` — the largest rank of a matrix of `L`;
- `IsCompression L U Y` — `A(U) ⊆ Y` for all `A ∈ L`;
- `ncrk L` — the least `dim Y + codim U` over compressions.

`ncrk` is the minimal compression size. The identification with the non-commutative rank (Fortin and
Reutenauer) is not formalized and is not used.

`PaperIII/LinSpace.lean` defines the same three notions for spaces of linear maps between
finite-dimensional spaces (`lcrk`, `LIsComp`, `lncrk`), together with `lcol`, the span of the images. It
proves that they agree with the matrix definitions (`crk_eq_lcrk`, `ncrk_eq_lncrk`) and are invariant under
changes of basis on both sides (`lcrk_map_arrowCongr`, `lncrk_map_arrowCongr`). `SpaceBound K D r₀` says
that every matrix space over `K` with `crk ≥ r₀` has `ncrk ≤ 2 crk − D`.

## What is formalized

Every input that a theorem takes as an argument is listed in the third column.

| Paper | Lean | Inputs taken as arguments |
|---|---|---|
| Lemma 3.1 (1): `S ≡ 0`, `R(B) P(B)ᵏ Q(B) ≡ 0` for all `k ≥ 0` | `block_S_RPkQ`, `higher_id` (`HigherId.lean`) | none (infinite field) |
| Lemma 3.2 (syzygies of `Alt₃`) | `alt3_row_syzygy`, `alt3_col_syzygy` (`Alt3.lean`) | none |
| Theorem 1.2 (1), arithmetic: the recursion `H₁₂`, its closed form, `M ≤ H₁₂`, `H₁₂(r) ≤ 2r − 3` for `r ≥ 7` | `H12_closed`, `H12_strictMono`, `le_H12`, `H12_add_three_le` (`H12.lean`) | for `le_H12`: `M(0) = 0`, the base values, `M(r) ≤ r + M(⌊r/2⌋)` |
| Theorem 1.2 (1) for matrix spaces over a field `K` | `ncrk_le_H12_of`, `ncrk_le_two_mul_sub_three_of` (`Thm12One.lean`) | `BlockStep` (Lemma 3.1 (2) after a normal form); the base cases `r = 4` (earlier paper), `r = 5` (Proposition 3.3; proved from the classification by `ncrkBound_five`), `r = 8, 12` (Proposition 3.5) |
| Theorem 1.2 (2), second part: the threshold sequence `r̃₀` and the logarithmic bound, for an abstract `Δ` | `r0seq_le`, `defect_ge_of_threshold`, `defect_ge_log`, `defect_ge_log_all` (`Thm12Two.lean`) | the first assertion of Theorem 1.2 (2) (`Δ(r) ≥ D + 1` for `r ≥ R_next(D, r₀)`); `Δ(t) ≥ 3` for `t ≥ 7`; for `defect_ge_log_all` also `Δ(t) ≥ 1` for `t ≥ 1` |
| Proposition 3.3 (`M(5) ≤ 7`) over an infinite field: every matrix space with `crk = 5` has `ncrk ≤ 7` | `ncrkBound_five`, with the cases `prop33_case1`, `prop33_case2` (`Prop33.lean`) | the classification of matrix spaces of commutative rank at most 2, as `Alt3Classification K` (see Differences) |
| Transposition: `crk Lᵀ = crk L`, `ncrk Lᵀ = ncrk L` | `crk_map_tr`, `ncrk_map_tr` (`Transpose.lean`) | none |
| Theorem 1.2 (1)–(3) for matrix spaces over an infinite field, with the base case `r = 5` replaced by the classification | `ncrk_le_H12_alt3`, `ncrk_log_bound_alt3` (`Prop33.lean`), `ncrk_superlog_alt3` (`Main.lean`) | `Alt3Classification K` and the base cases `r = 4, 8, 12` |
| Lemma 4.2 for matrix spaces over an infinite field: `Δ(r) ≥ D + η + 1` for `r ≥ 8 r₀ + 4D + 9η` | `spaceBound_bootstrap`, `lemma42_core` (`Lemma42.lean`), `compBlocks` (`CompBlocks.lean`); the form `r ≥ 16 r₀`: `bootstrap_defectK` (`SuperLogSpaces.lean`) | none besides the hypotheses of the lemma: `D ≥ 1`, `r₀ ≥ 1`, `3η < D`, `SpaceBound K D r₀`, and `SpaceBound K (4η + 1) ⌈(D − 3η + 1)/2⌉` |
| Theorem 1.2 (3), main display, for matrix spaces over an infinite field: `2 crk X − ncrk X ≥ c_κ ∏_{j=1}^{κ} log₂^{(j)}(crk X)` for `crk X ≥ R_κ` | `ncrk_superlog` (`SuperLogSpaces.lean`) | the base cases `r = 4, 5, 8, 12` of Theorem 1.2 (1) |
| Theorem 1.2 (3), main display, for an abstract `Δ` | `defect_superlog` (`Thm12Three.lean`), `defect_superlog_of` (`Main.lean`) | Lemma 4.2's conclusion in the form `r ≥ 16 r₀` (`Bootstrap`); `Δ(t) ≤ t`; for `defect_superlog`, the bound of Theorem 1.2 (2); for `defect_superlog_of`, the first assertion of Theorem 1.2 (2) and `Δ(t) ≥ 3` for `t ≥ 7` |
| Lemma 4.1 (1), numerical core | `lemma41_part1`, `lemma41_part1_space` (`Lemma41.lean`) | Lemma 3.1 (2) (`crk Q + crk R ≤ r`; `ncrk L ≤ r + ncrk Q`, `ncrk L ≤ r + ncrk R`); `Δ ≥ 1` on `Q`, `R`; `ncrk X = 0` when `crk X = 0`; `Δ(t) ≥ D` for `t ≥ r₀` on `Q`, `R` |
| Lemma 4.1 (1) in normal form (`diag(I_r, 0) ∈ L`, `crk L = r`, infinite field) | `crk_blkQ_add_crk_blkR_le`, `lemma41_part1_normal` (`Lemma41Two.lean`) | `ncrk L ≤ r + ncrk Q`, `ncrk L ≤ r + ncrk R` (Lemma 3.1 (2); proved by `ncrk_le_add_ncrk_blkQ`, `ncrk_le_add_ncrk_blkR`); `Δ ≥ 1` on `Q`, `R` (proved by `spaceBound_one`); `Δ(t) ≥ D` for `t ≥ r₀` on `Q`, `R` |
| Lemma 4.1 (2): `d_R = d_Q = r` | `lemma41_dR`, `lemma41_dQ` (`Lemma41Two.lean`) | Lemma 4.1 (1)'s conclusion; `ncrk X ≤ 2 crk X − D` for spaces `X` over `K` with `crk X ≥ r₀` |
| Lemma 4.1 (3): every minimal compression of `R(L)` is `(r − D, 0)`, so the images of `L` span at most `2r − D` dimensions (normal form, infinite field) | `lemma41_part3_min_comp`, `lemma41_part3`, `finrank_lcol_add_le` (`Lemma41Three.lean`) | `SpaceBound K 1 1` (`Δ ≥ 1`; proved by `spaceBound_one`) and `SpaceBound K D r₀` (`Δ(t) ≥ D` for `t ≥ r₀`) on all matrix spaces over `K`; `D ≥ 1`; `r ≥ max(D + 1, 2r₀ + 2D, 4r₀ + D − 2)` |
| Lemma 3.1 (2) in normal form: `r_Q + r_R ≤ r`, `ncrk(L) ≤ r + ncrk Q`, `ncrk(L) ≤ r + ncrk R` (infinite field) | `crk_blkQ_add_crk_blkR_le` (`Lemma41Two.lean`), `ncrk_le_add_ncrk_blkQ`, `ncrk_le_add_ncrk_blkR` (`Blocks.lean`) | none |
| Normal form: every matrix space is, after invertible changes of basis on both sides, a space `L ∋ diag(I_r, 0)` with the same `crk`, `ncrk` and at least the same span of images | `exists_normal_form` (`NormalForm.lean`) | none |
| Lemma 3.1 (2) in the form used by Theorem 1.2 (1) (`BlockStep`), and `ncrk(L) ≤ 2r − s₂(r)`, `Δ ≥ 1` (infinite field) | `blockStep`, `ncrk_add_s2_le`, `spaceBound_one` (`NormalForm.lean`) | none |
| Theorem 1.2 (1) for matrix spaces over an infinite field | `ncrk_le_H12_inf` (`Main.lean`) | the base cases `r = 4` (earlier paper), `r = 5` (Proposition 3.3; proved from the classification by `ncrkBound_five`), `r = 8, 12` (Proposition 3.5) |
| Theorem 1.2 (2) for matrix spaces over an infinite field: the first assertion, and `ncrk(L) ≤ 2r − ⌊(log₂ r)/3⌋ − 1 − 1_{r ≥ 7}` | `spaceBound_step`, `ncrk_log_bound`, `ncrk_log_bound_all` (`LogGap.lean`) | for `spaceBound_step`: none (besides `D ≥ 1` and the hypothesis `SpaceBound K D r₀` of the assertion); for the bound: the base cases `r = 4, 5, 8, 12` of Theorem 1.2 (1) |
| Theorem 1.3 (2), all five lower bounds on `δ_M`, for an abstract `M`: `δ_M(r) ≥ max(2, s₂(r))` for `r ≥ 2`; `δ_M(8) ≥ 4`; `δ_M(2^k) ≥ 6` for `k ≥ 4`; `δ_M(r) ≥ 2⌊(log₂ r)/3⌋ + 1` for `r ≥ 4`; `δ_M(r) ≥ c_K ∏_{j=1}^{K} log₂^{(j)} r` for `r ≥ 4 R_K` | `deltaM_ge_s2`, `deltaM_eight` (`DeltaM.lean`); `deltaM_pow` (`DeltaMTwo.lean`); `deltaM_ge_log` (`DeltaM.lean`); `deltaM_superlog` (`DeltaMTwo.lean`), `deltaM_superlog_of` (`Main.lean`) | `M` monotone and `M ≤ H₁₂` (`deltaM_eight` uses only `M ≤ H₁₂`; `deltaM_superlog` uses `M(t) ≤ 2t` in place of `M ≤ H₁₂`); for the logarithmic bound, Theorem 1.2 (2)'s bound on `2t − M(t)`; for `deltaM_superlog`, Theorem 1.2 (3)'s bound on `2t − M(t)`; for `deltaM_superlog_of`, `t ≤ M(t)`, the first assertion of Theorem 1.2 (2) and `Bootstrap` for `Δ(t) = 2t − M(t)` (it derives `M(t) ≤ 2t`, `Δ(t) ≤ t` and `Δ(t) ≥ 3` for `t ≥ 7`) |

Supporting results:
- `exists_common` (`Generic.lean`): over an infinite field, finitely many rank conditions, each satisfied
  somewhere in a matrix space, are satisfied at one point of it. This replaces the paper's "nonempty
  Zariski-open sets intersect".
- `k ≤ rank M ⟺ det(X M Y) ≠ 0` for some `X`, `Y`.
- `s₂(x + y) ≤ s₂(x) + s₂(y)`.
- Iterated logarithms (`ILog.lean`).
- `alt3_left_outer` (`Prop33.lean`): the vector-valued form of Lemma 3.2. If `∑ᵢ Alt₃(B)ᵢⱼ Fᵢ(B) = 0`, then
  `Fᵢ(B) = (s, t, −u)ᵢ(B) γ` for a fixed vector `γ`.
- `bilin_vanish_of_generic` and `quad_vanish` (`Prop33.lean`): an identity `g(B) h(B) = 0`, quadratic in `B`,
  that holds wherever a rank condition holds, holds everywhere in the space.
- `alt3Type_full` (`Prop33.lean`): the full space `Alt₃` satisfies `Alt3Type`, the conclusion of the named
  input `Alt3Classification`.

The theorem `ncrk_le_H12_of` takes the block step and the conclusions of the base cases as inputs; over
an infinite field the block step is proved (`blockStep`), and `ncrk_le_H12_inf` takes only the base cases.
Of the proofs of those base cases, Proposition 3.3 is formalized from the cited classification of spaces of
commutative rank at most 2 (`ncrkBound_five`; the corollaries `ncrk_le_H12_alt3`, `ncrk_log_bound_alt3`,
`ncrk_superlog_alt3` use it). The classification itself, the case `r = 4` from the earlier paper, Lemma 3.4
and Proposition 3.5 are not formalized.

The abstract-`Δ` results of Theorem 1.2 (2) (`defect_ge_log`, ...) remain. Alongside them,
`spaceBound_step` proves the first assertion of Theorem 1.2 (2) for matrix spaces instead of assuming it,
and `ncrk_log_bound` uses it.

`spaceBound_step` and `lemma41_part3` do not assume the paper's `r₀ ≥ 1`. For `r₀ = 0` and `D ≥ 1` the
hypothesis `SpaceBound K D 0` fails at the zero space, so nothing is lost.

## Proofs: notes

1. **Lemma 3.1 (1).** The hypothesis is that `rank(diag(I_r, 0) + u B) ≤ r` for every `u` in an infinite
   field. This shape is the same as in the companion formalization's `k = 0` lemma.
   - The bordered `(r + 1)`-minors vanish as polynomials in `u`, hence over `K⟦X⟧`.
   - There `I + XP` is invertible, with inverse `∑ₖ (−XP)ᵏ`.
   - The Schur complement gives `S_{ij} = ∑ₖ (−1)ᵏ Xᵏ⁺¹ (R Pᵏ Q)_{ij}`.

   The paper obtains the same coefficients from the adjugate of `tI + P`. The paper's assumption
   `b, c > r` is not needed.
2. **Lemma 3.2** holds over every field and every vector space `L`. The paper assumes an algebraically
   closed field and a finite-dimensional `L`.
   - The forms `r_i` vanish on `ker u ∩ ker s ∩ ker t`.
   - So each `r_i` is a combination of `u`, `s`, `t`.
   - The coefficients are read off at five points.
3. **Theorem 1.2 (3).** The induction follows the paper. Two estimates are coarser than the paper's but
   still sufficient:
   - the ratio `∏ y_j / x_j` is bounded below by `62/69` instead of `0.9`;
   - the final factor is `0.99 · (62/69)/40 > 1/48`.

   The constants `R_1 = 2^64`, `R_{K+1} = 2^{32 R_K}` and `c_K = (1/3)·48^{−(K−1)}` are the paper's.
4. **Lemma 4.1 (1)–(2).**
   - In normal form, `crk Q + crk R ≤ r` is proved: at a generic `B`, `R(B) Q(B) = 0` gives
     `rank Q(B) ≤ dim ker R(B) = r − rank R(B)`.
   - In Lemma 4.1 (2), the projection modulo `E = W_R^⊥` is realized by composing with a linear projection
     whose kernel is `E`, and the restriction to `V_Q` by composing with a projection onto `V_Q`. Quotient
     spaces are not used.
5. **Theorem 1.2 (1) for matrix spaces.** The induction "via Lemma 3.1 (2) and Propositions 3.3–3.5" is
   formalized over a fixed field with the block step and the four base cases as arguments.
6. **`δ_M(2^k) ≥ 6`.** The paper splits into cases by the lowest `1`-bit of `x` and evaluates
   `H ≥ H₁₂`. Here, with `F(t) = 2t − H₁₂(t)`:
   - `F(2z) ≥ F(z)` for all `z`;
   - for odd `x`, `y` with `x + y = 2^k`, `s₂(x) + s₂(y) ≥ k + 1`.

   By induction on `k`, these give `F(x) + F(2^k − x) ≥ 6` for `k ≥ 6` and `0 < x < 2^k`. The base case
   `k = 6` is checked by kernel evaluation.

   The cases `k = 4, 5` are evaluated directly with the truncation `min(r, ·)`. Without the truncation,
   the bound fails there: the least value of `F(x) + F(2^k − x)` is 4 at `k = 4` and 5 at `k = 5`.
7. **The super-logarithmic bound on `δ_M`.** The case split `x ≤ r/4` / `x > r/4` is the paper's.
   - For `x ≤ r/4`, `∏_{j=1}^{K} log₂^{(j)} r ≤ r/2` is proved by induction on `K`, using
     `(log₂ x)² ≤ x` for `x ≥ 2^66`.
   - For `x > r/4`, the proof uses `log₂^{(j)}(r/4) ≥ log₂^{(j)}(r) − 2` and `∏ (1 − 2/u_j) ≥ 15/16`. The
     latter follows from the Weierstrass product inequality, since `u_{K−m} ≥ 64 · 2^m` gives
     `∑ 2/u_j ≤ 1/16`. The paper only needs this ratio to exceed `1/2`.
8. **Lemma 4.1 (3)** follows the paper, written with subspaces instead of changes of coordinates.
   - `(U, Y)` is a minimal compression of `R(L)`, `C` a complement of `U`. The paper's blocks become:
     - `R̄(B) : C → K^m/Y`, induced by `R(B)`;
     - `Q̄(B) : K^n → C`, `Q(B)` followed by the projection onto `C` along `U`;
     - `Q₁₂(B)`, `R₂₁⁽¹⁾(B)` and `Q₃₂(B)`, restrictions and projections relative to a minimal compression
       `(U₁, Y₁)` of `Q̄(L)`.
   - Each inequality "`ncrk` of a block `≤` ... `+ ncrk` of a sub-block" is one lifting of compressions
     (`lncrk_map_le_of_factor` and the first step of `lemma41_part3_core`).
   - The rank inequalities at a generic point use `exists_common`. They are
     `rank Q₁₂ + rank R₂₁⁽¹⁾ ≤ p₁` and the block-triangular bound `rank Q̄ + rank Q₃₂ ≤ rank Q`.
   - The case `q = r − D` (no rows) contradicts `d_R = r` (Lemma 4.1 (2)), as in the paper.
9. **Normal form.** For `A ∈ X` of rank `r`, take a complement `C` of `ker A` and a complement `W'` of
   `im A`. The changes of basis are `K^r ⊕ K^a ≅ C ⊕ ker A` and `K^r ⊕ K^b ≅ im A ⊕ W'`, where the first
   summand of the second goes through `A|_C`. In these coordinates, `A` is `diag(I_r, 0)`.
10. **`Δ ≥ 1` and the block step.**
    - From the normal form and Lemma 3.1 (2), the block with the smaller `crk` gives the block step.
    - The induction of Theorem 1.2 (1), with `H(t) = t + H(⌊t/2⌋)` and no base cases, then gives
      `ncrk ≤ 2r − s₂(r)` (`ncrk_add_s2_le`), so `Δ ≥ 1`.
    - The paper cites `Δ ≥ 1` (Derksen and Makam) instead of proving it. The bound `ncrk ≤ 2r − s₂(r)` is
      the result of the companion paper; it is reproved here independently, over infinite fields.
11. **The first assertion of Theorem 1.2 (2)** (`spaceBound_step`) follows the paper.
    - Suppose `ncrk X = 2r − D`, and put `X` in normal form `L`.
    - Lemma 4.1 (1)–(2) for `L` give `crk Q(L) = r/2`, `ncrk Q(L) = r − D` and `d_Q = r`.
    - Lemma 4.1 (3), applied to a normal form of `Q(L)`, bounds the span of the images of `Q(L)` by
      `r − D < r`, a contradiction.

12. **Lemma 4.2** (`lemma42_core`) follows the paper's four steps, written with subspaces.
    - Step 1 is arithmetic on the blocks of a normal form (`step1_numbers`, `block_numbers`).
    - Step 2 takes a normal form `L₂` of `Q(L)` by changes of basis `eV`, `eW` (`level2_setup`). `R(B)` is
      carried along as `R(B) ∘ eW⁻¹`, so that its product with the transported `Q(B)` is still `0`; this
      replaces the paper's simultaneous change of coordinates.
    - Step 3 uses the preimage `W_top` of `Y'` and the restriction of `Q` to the preimage of `U'`, for a
      minimal compression `(U', Y')` of `R'(L₂)` (`lemma42_step3`).
    - Step 4 uses the blocks of the minimal compression (`compBlocks`, a general form of the block
      analysis in the proof of Lemma 4.1 (3), which keeps its own copy), the restriction `R'₁₂ : U' → Y'`
      (`step4_R12`) and arithmetic (`step4_arith`).
    - The reduction to `δ = D + η` exactly is in `spaceBound_bootstrap`.
    - The hypothesis "`Δ(t) ≥ 4η + 1` for `t ≥ ⌈(D − 3η + 1)/2⌉`" is written with `(D − 3η + 2)/2`, which
      equals the ceiling because `3η < D` makes the natural-number subtraction exact.
    - The threshold `8 r₀ + 4D + 9η` is the paper's. `bootstrap_defectK` derives the form `r ≥ 16 r₀`
      from `Δ(t) ≤ t`, as the paper does.
13. **Theorem 1.2 (3) for matrix spaces.** `defectK K t` is the least defect `2 crk X − ncrk X` over matrix
    spaces `X` over `K` with `crk X = t`. It satisfies `defectK K t ≤ t` (the full matrix space has
    `crk = ncrk = t`; `crk_le_ncrk`), the logarithmic bound (from `ncrk_log_bound`) and `Bootstrap` (from
    `spaceBound_bootstrap`). The abstract induction `defect_superlog` then applies.

14. **Proposition 3.3.** The setting is the paper's: a normal form with `crk = 5` and `ncrk ≥ 8` gives
    `ncrk Q, ncrk R ≥ 3`, hence `(crk Q, crk R) ∈ {(2, 2), (2, 3), (3, 2)}`.
    - Case `(2, 3)` (`prop33_case2`, which needs only `Q(L)` of type `Alt₃` and `ncrk R(L) ≥ 3`) follows the
      paper, written with subspaces:
      - Lemma 3.2 gives `R(B) ι a = λ(a, B) γ` (`alt3_left_outer`);
      - the block `R₂₂` has `crk = 2`, else `ncrk R ≤ 2`;
      - `R₂₂ P₂₁ Alt₃ ≡ 0` and generic injectivity of `R₂₂` give `P₂₁ Alt₃ ≡ 0` (`bilin_vanish_of_generic`:
        a quadratic identity holding wherever a rank condition holds holds everywhere);
      - Lemma 3.2 again gives `P₂₁(B) a = λ(a, B) c₀`;
      - the compression `(U, Y)`, with `codim U = 2` and `dim Y ≤ 4`, gives `ncrk ≤ 6`.
    - Case `(3, 2)` is case `(2, 3)` for the transposed space, via `crk_map_tr` and `ncrk_map_tr`; the
      transpose of a normal form is a normal form with the blocks `Q` and `R` exchanged.
    - Case `(2, 2)` (`prop33_case1`) uses a different argument from the paper's three subcases `d = 0, 1, 2`:
      - with `Q(B) = ι Alt₃(B) π` and `R(B) = ι' Alt₃'(B) π'`, the identity `R Q ≡ 0` gives
        `Alt₃'(B) T Alt₃(B) ≡ 0` for the fixed matrix `T = π' ι`, and `T ≠ 0` because `im ι` (dimension 3) is not
        contained in `ker π'` (dimension 2);
      - by Lemma 3.2 (column form), every column of `T Alt₃(B)` is a multiple of `(s', t', −u')(B)`;
      - if all these multiples vanish, then `T Alt₃(B) ≡ 0`, which forces `T = 0`;
      - otherwise `s', t', u'` lie in the span of the two nonzero entries of a column of `Alt₃`, which
        contradicts their linear independence.

## Differences from the paper

1. **`δ_M` bounds.** All except `deltaM_superlog` assume `M ≤ H₁₂` (Theorem 1.2 (1)), while the paper's
   proof uses `M ≤ H`. `H₁₂ ≤ H`, so this hypothesis is stronger. It adds the case `r = 12` of
   Proposition 3.5 to the inputs. `deltaM_superlog` assumes only `M(t) ≤ 2t`.
2. **Lemma 4.2 and Theorem 1.2 (2).**
   - In the abstract-`Δ` result `defect_superlog`, Lemma 4.2 enters through its conclusion in the form
     `r ≥ 16 r₀` (`Bootstrap`). It follows from Lemma 4.2 together with `Δ(t) ≤ t`: this gives
     `D ≤ Δ(r₀) ≤ r₀`, hence `8 r₀ + 4D + 9η ≤ 16 r₀`. For matrix spaces over an infinite field, Lemma 4.2
     is proved (`spaceBound_bootstrap`), and `ncrk_superlog` takes only the base cases.
   - In the abstract-`Δ` results (`defect_ge_log`, `defect_superlog`, ...) the first assertion of
     Theorem 1.2 (2) (`R_next`) is an input. For matrix spaces over an infinite field it is proved
     (`spaceBound_step`).
3. **One field.**
   - Matrix-space statements are over one field `K`, and `crk` is the largest rank over `K`.
   - Lemma 3.1, Lemma 4.1, Lemma 4.2, the normal form consequences (`blockStep`, `spaceBound_one`) and the
     matrix-space forms of Theorem 1.2 (1)–(3) assume `K` infinite.
   - The base cases of Theorem 1.2 (1) are results of the paper for algebraically closed `K`. For other
     infinite `K` they follow from these through Lemma 2.1, which is formalized separately (using also that
     over an infinite field the largest rank equals the generic rank).
   - The paper's `ncrk` and `M(r)` are taken over the algebraic closure. So `SpaceBound K D r₀` for every
     algebraically closed `K` is the paper's hypothesis "`Δ(t) ≥ D` for `t ≥ r₀`", and `spaceBound_step`
     and `spaceBound_bootstrap`, applied at each algebraically closed field, are the paper's first assertion
     of Theorem 1.2 (2) and Lemma 4.2. Likewise
     `ncrk_log_bound_all` and `ncrk_superlog` at `K = F̄` give the displayed bounds for `ncrk(L)` once `L` is
     extended to `F̄`.
     That extension (`L ↦ L ⊗ F̄`) and the identity `PR_F(L) = ncrk_F(L) = ncrk(L)` (Lemma 2.1) are not
     formalized here.
   - The paper's `M(r)` ranges over all fields.
4. **Abstract `Δ` and `M`.**
   - Theorem 1.2 (2)–(3) and the `δ_M` bounds are proved for any functions `Δ`, `M` with the listed
     properties.
   - The paper's `Δ(r) = 2r − M(r)`, where `M(r)` is the largest `ncrk` of a space of commutative rank `r`.
   - The facts about the true `M` used as inputs are:
     - monotonicity (the paper shows `M` is strictly increasing);
     - `t ≤ M(t)`, i.e. `Δ(t) ≤ t`, from the scalar spaces;
     - the bounds of Theorem 1.2 listed in the table.

5. **The classification of spaces of commutative rank at most 2** enters only through
   `Alt3Classification K`: every matrix space `X` over `K` with `crk X = 2` and `ncrk X = 3` is of type
   `Alt3Type`. That is, there are:
   - `ι` and `π` of rank 3;
   - linear forms `u, s, t`, linearly independent on `X`,

   with `A = ι · Alt₃(u(A), s(A), t(A)) · π` for every `A ∈ X`. This is equivalent to "`X` is
   `GL × GL`-equivalent to the full space `Alt₃` in a `3 × 3` block".
   - `Alt3Classification K` is the "only if" direction of the statement the paper derives from the cited
     classification. For algebraically closed `K` it follows from the cited result as in the paper.
   - `ncrkBound_five` is meant for `K = F̄`. For other infinite `K`, `NcrkBound K 5 7` follows from the
     algebraically closed case through Lemma 2.1.
   - Sanity check of the encoding: the full space `Alt₃` satisfies `Alt3Type` (`alt3Type_full`). The truth
     of `Alt3Classification K` for algebraically closed `K` rests on the cited classification.

## Relation to the companion formalization

- The definitions in `PaperIII/Defs.lean` match the companion definitions (namespace `TensorRanksII`)
  word for word, so the two transfer by unfolding.
- The block step, the normal form and `ncrk ≤ 2r − s₂(r)` are proved in this package over infinite fields.
  The package does not depend on the companion formalization.

## Not formalized

- **Finite fields.** Lemma 3.1, Lemma 4.1, Lemma 4.2, Proposition 3.3, the block step and the matrix-space
  forms of Theorem 1.2 (1)–(3) are proved over infinite fields only.
- **The classification of matrix spaces of commutative rank at most 2** that the paper cites. Proposition 3.3
  (`M(5) ≤ 7`) is proved from it (`ncrkBound_five`).
- **Lemma 3.4** and **Proposition 3.5** (`M(8) = 13`, `M(12) ≤ 21`). They enter as named base cases, as does
  the bound `M(4) ≤ 6` from the earlier paper.
- **Lower bounds behind the exact values:** the exact table `M(0..8)`, and the exactness of the threshold
  `r = 7` (`Δ(6) = 2` via `X(2, 5)`).
- **Theorem 1.2 (2):** the identity `PR_F(L) = ncrk_F(L) = ncrk(L)` in its displayed bound, and its
  passage to finite fields.
- **Theorem 1.2 (3) beyond its main display:**
  - "in particular every `r ≥ T_{K+4}`";
  - `Δ(r)/log r → ∞`;
  - the bound for `r > T_5` with `K = log₂* r − 5`.

  The tower `T_k` and `log₂*` are not defined here.
- **Elsewhere in the paper:** Theorem 1.2 (4) (slice rank), Theorem 1.3 (1), the partition-rank bound of
  Theorem 1.3 (2) (`PR_F(M) ≤ 4r − δ_M(r)`, resp. `2^d r − d δ_M(r)`), and Section 5.

Theorem 1.1 and Lemma 2.1 are formalized separately.

## Build

Clean from-scratch build of 25 modules: 24 under `PaperIII/` and `AxiomsCheck/PaperIIIAxioms.lean`.
All compile without error and with no compiler messages, apart from the `#print axioms` output (`logs/`).
