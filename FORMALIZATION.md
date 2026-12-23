# Lean formalization: Paper III, Sections 3–4 (part), with parts of Sections 2 and 5

Paper: "Super-Logarithmic Gaps for Non-Commutative Rank, Dimension-Dependent Bounds, and Tightness of
the Multilinear Partition-Rank Constant 2^d" (Zenodo 10.5281/zenodo.25458155). Toolchain: Lean 4.35.0,
Mathlib `56a00585`. A standalone package (namespace `PaperIII`) that depends only on Mathlib.

`AxiomsCheck/PaperIIIAxioms.lean` prints the axioms of 223 declarations: the theorems listed in
`PaperIII/Main.lean`, together with the helper results `ilog_tower`, `ilog_strictMono`, `blowup_aux`,
`krylov_invariant`, `krylov_ker`, `exists_pencil`, `exists_normal_form_dim`, `finrank_map_add_one_le`,
`finrank_bc_le`, the definition `act`, and every theorem of `AnyExt.lean` and `AllFields.lean` (added in
version 7).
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

`PaperIII/AnyField.lean` defines, for a field extension `K/F` and a matrix space `L` over `F`:
- `bc K L` — the base change `L_K`, the `K`-span of the images of the members of `L` in `Mat(K)`;
- `act A` — an `F`-matrix acting coordinatewise on vectors with entries in an `F`-vector space `V`.

The paper's commutative rank of a matrix space `L` over `F` is the largest rank over the algebraic closure,
`crk(L) = max_{A ∈ L ⊗ F̄} rank A`. In Lean this is `crk (bc (AlgebraicClosure F) L)`. The paper's `ncrk(L)` is
`ncrk (bc (AlgebraicClosure F) L)`, and `ncrk_F(L)` is `ncrk L`.

`PaperIII/SliceRank.lean` defines, for an order-3 tensor `T : a → b → c → F` over a field `F`:
- `slice T i` — the slice `T_{i,·,·}`, a `b × c` matrix, and `pencil T` — the matrix space spanned by the
  slices, whose members are the values `M(x) = ∑ᵢ xᵢ T_{i,·,·}`, `x ∈ F^a`;
- `IsSlice S` — `S` is a rank-1 slice `u ⊗ M` along one of the three modes (`S_{ijk} = u_i M_{jk}`,
  `u_j M_{ik}` or `u_k M_{ij}`);
- `sliceRank T` — the least number of rank-1 slices whose sum is `T` (`SR_F(T)`); it is attained
  (`sliceRank_spec`) and no decomposition is shorter (`sliceRank_le_card`);
- `genRank K T` — `max_{x ∈ K^a} rank M(x)` for an extension `K`. At `K = F̄` this is the `r` of the paper's
  Theorem 1.2 (4), and `genRank_eq_crk` identifies it with `crk (bc K (pencil T))`.

`PaperIII/TableLowerC.lean` defines `Mtable = (0, 1, 3, 4, 6, 7, 10, 11, 13)`, the values `M(0), …, M(8)` of
Theorem 1.2 (1); `H12_eq_Mtable` (`ExactTable.lean`) proves `H₁₂(r) = Mtable r` for `r ≤ 8`.
`PaperIII/DimBounds.lean` defines `krylov P Q`, the span of the images of all `Pᵏ Q`.

`PaperIII/AnyExt.lean` defines `compSys a b B`, the equations of a compression for a family `B = (B_l)` of
matrices over `F` (`eqnP`, `eqnR`; unknowns `CVar`): vectors `uᵢ` (`i < a`) and `y_k` (`k < b`), coefficients
`c_{lik}` and a matrix `V` with `B_l uᵢ = ∑_k c_{lik} y_k` and `V U = I_a`. `PaperIII/AllFields.lean` defines:
- `ncrkVals r` — the values `ncrk_F(L)` of the matrix spaces `L` over a field `F` with `crk(L_{F̄}) = r`, over
  all fields `F` and all index types (fields and index types in `Type`);
- `Mall r` — the supremum of `ncrkVals r`, the paper's `M(r)` ("over all fields and matrix formats"); it is
  attained (`exists_ncrk_eq_Mall`);
- `defectAll r` — `2r − Mall r`, the paper's `Δ(r)` (the paper defines it for `r ≥ 1`; here `defectAll 0 = 0`);
- `defectAnyField F r` — the least defect `2r − ncrk_F(L)` over the matrix spaces `L` over one field `F` with
  `crk(L_{F̄}) = r`.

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
| Theorem 1.2 (1) for matrix spaces over a field `K` | `ncrk_le_H12_of`, `ncrk_le_two_mul_sub_three_of` (`Thm12One.lean`) | `BlockStep` (Lemma 3.1 (2) after a normal form); the base cases `r = 4` (earlier paper; proved from the classification by `ncrkBound_four`), `r = 5` (Proposition 3.3; proved from the classification by `ncrkBound_five`), `r = 8` (Proposition 3.5; proved from the classification and `r = 4` by `ncrkBound_eight`), `r = 12` (Proposition 3.5; proved from the classification and `r = 4` by `ncrkBound_twelve`) |
| Theorem 1.2 (2), second part: the threshold sequence `r̃₀` and the logarithmic bound, for an abstract `Δ` | `r0seq_le`, `defect_ge_of_threshold`, `defect_ge_log`, `defect_ge_log_all` (`Thm12Two.lean`) | the first assertion of Theorem 1.2 (2) (`Δ(r) ≥ D + 1` for `r ≥ R_next(D, r₀)`); `Δ(t) ≥ 3` for `t ≥ 7`; for `defect_ge_log_all` also `Δ(t) ≥ 1` for `t ≥ 1` |
| Proposition 3.3 (`M(5) ≤ 7`) over an infinite field: every matrix space with `crk = 5` has `ncrk ≤ 7` | `ncrkBound_five`, with the cases `prop33_case1`, `prop33_case2` (`Prop33.lean`) | the classification of matrix spaces of commutative rank at most 2, as `Alt3Classification K` (see Differences) |
| Transposition: `crk Lᵀ = crk L`, `ncrk Lᵀ = ncrk L` | `crk_map_tr`, `ncrk_map_tr` (`Transpose.lean`) | none |
| Theorem 1.2 (1)–(3) for matrix spaces over an infinite field, with the base case `r = 5` replaced by the classification | `ncrk_le_H12_alt3`, `ncrk_log_bound_alt3` (`Prop33.lean`), `ncrk_superlog_alt3` (`Main.lean`) | `Alt3Classification K` and the base cases `r = 4, 8, 12` |
| Proposition 3.5, case `r = 12` (`M(12) ≤ 21`) over an infinite field: every matrix space with `crk = 12` has `ncrk ≤ 21` | `ncrkBound_twelve`; the second level `lcol_le_ten`, `level2_lcol`, `level2_kerR`, `level2_colSpanQ`, `level2_comp` (`Prop35.lean`) | `Alt3Classification K`; the base case `r = 4` (`M(4) ≤ 6`, earlier paper) |
| `Δ(t) ≥ 2` for `t ≥ 3`, for matrix spaces over an infinite field | `spaceBound_two_three` (`Prop35.lean`) | the base case `r = 4` |
| Theorem 1.2 (1)–(3) for matrix spaces over an infinite field, with the base cases `r = 5` and `r = 12` replaced by the classification | `ncrk_le_H12_cl`, `ncrk_le_two_mul_sub_three_cl`, `ncrk_log_bound_cl` (`Prop35.lean`), `ncrk_superlog_cl` (`Main.lean`) | `Alt3Classification K` and the base cases `r = 4, 8` |
| Lemma 3.4 over an infinite field: a matrix space with `6` columns, `crk = 4` and `ncrk = 6` has images spanning at most `7` dimensions; so no such `8 × 6` space has images spanning `K⁸` | `lemma34`, `lemma34_lin`, `lemma34_core` (`Lemma34.lean`) | `Alt3Classification K` |
| Proposition 3.5, case `r = 8` (`M(8) ≤ 13`) over an infinite field: every matrix space with `crk = 8` has `ncrk ≤ 13` | `ncrkBound_eight`; `top8_kerR`, `top8_colSpanQ`, `top8_core`, `top8_comp` (`Prop35Eight.lean`) | `Alt3Classification K`; the base case `r = 4` |
| Theorem 1.2 (1)–(3) for matrix spaces over an infinite field, with the base cases `r = 5, 8, 12` replaced by the classification | `ncrk_le_H12_cls`, `ncrk_le_two_mul_sub_three_cls`, `ncrk_log_bound_cls` (`Prop35Eight.lean`), `ncrk_superlog_cls` (`Main.lean`) | `Alt3Classification K` and the base case `r = 4` |
| The base case `r = 4` (`M(4) ≤ 6`, from the earlier paper) over an infinite field: every matrix space with `crk = 4` has `ncrk ≤ 6` | `ncrkBound_four`, `alt3_blocks_false` (`MFour.lean`) | `Alt3Classification K` |
| Theorem 1.2 (1)–(3) for matrix spaces over an infinite field, with all four base cases `r = 4, 5, 8, 12` derived from the classification | `ncrk_le_H12_classif`, `ncrk_le_two_mul_sub_three_classif`, `ncrk_log_bound_classif` (`MFour.lean`), `ncrk_superlog_classif` (`Main.lean`) | `Alt3Classification K` |
| The classification used by the paper, over every infinite field: every matrix space with `crk = 2` and `ncrk = 3` is the full space `Alt₃` in a `3 × 3` block (the "only if" direction) | `alt3Classification : Alt3Classification K`; `alt3_normal`, `alt3_normal_core`, `ncrk_le_two_of_kill_line`, `ncrk_le_two_of_Q_line` (`Alt3Class.lean`) | none (infinite field) |
| `M(4) ≤ 6`, Proposition 3.3, Lemma 3.4, Proposition 3.5 and Theorem 1.2 (1)–(3) for matrix spaces over every infinite field, with no named input | `ncrkBound_four_final`, `ncrkBound_five_final`, `ncrkBound_eight_final`, `ncrkBound_twelve_final`, `lemma34_final`, `ncrk_le_H12_final`, `ncrk_le_two_mul_sub_three_final`, `ncrk_log_bound_final`, `ncrk_superlog_final`, `ncrk_superlog_tower_final`, `defectK_div_log_tendsto_final`, `ncrk_logstar_final` (`FinalForms.lean`) | none (infinite field) |
| Lemma 2.1, base extension: `ncrk_K(L_K) ≤ ncrk_F(L)` for every field extension `K/F` | `ncrk_bc_le` (`AnyField.lean`) | none |
| Lemma 2.1, descent: `ncrk_F(L) ≤ ncrk_K(L_K)` for every algebraic extension `K/F` (the filtration argument) | `ncrk_le_ncrk_bc`, `blowup`, `blowup_aux` (`AnyField.lean`) | none |
| Lemma 2.1 without `PR_F`: `ncrk_F(L) = ncrk_K(L_K)` for every algebraic extension `K/F`, in particular `ncrk_F(L) = ncrk(L)` (`K = F̄`) | `ncrk_bc_eq` (`AnyField.lean`) | none |
| Lemma 2.1 for every field extension: `ncrk_F(L) = ncrk_K(L_K)` for every extension `K/F`, algebraic or not (known, [FR04, Corollary 3]; the paper proves the algebraic case) | `ncrk_le_ncrk_bc_any`, `ncrk_bc_eq_any`; `exists_zero_algebraicClosure`, `exists_zero_compSys`, `ncrk_bc_le_of_zero` (`AnyExt.lean`) | none |
| The bounds of Theorem 1.2 (1)–(3) for matrix spaces over every field `F`, finite or infinite, with no named input: with `r = crk(L)` the commutative rank over `F̄`, `ncrk_F(L) ≤ H₁₂(r)`; `ncrk_F(L) ≤ 2r − 3` for `r ≥ 7`; `ncrk_F(L) ≤ 2r − ⌊(log₂ r)/3⌋ − 1 − 1_{r ≥ 7}` for `r ≥ 1`; `2r − ncrk_F(L) ≥ c_κ ∏_{j=1}^{κ} log₂^{(j)} r` for `r ≥ R_κ`, in particular for `r ≥ T_{κ+4}`; the bound through `log₂*` for `r > T_5` | `ncrk_le_H12_anyField`, `ncrk_le_two_mul_sub_three_anyField`, `ncrk_log_bound_anyField`, `ncrk_superlog_anyField`, `ncrk_superlog_tower_anyField`, `ncrk_logstar_anyField` (`AnyField.lean`) | none |
| Theorem 1.2 (4), the covering step: a compression of the slice pencil of size `p + q` covers `T` by `p + q` rank-1 slices, so `SR_F(T) ≤ ncrk_F(M)`, over every field | `sliceRank_le_ncrk` (`SliceRank.lean`) | none |
| Theorem 1.2 (4) over every field `F`, with no named input: with `r = max_{x ∈ F̄^a} rank M(x)`, `SR_F(T) ≤ H₁₂(r)`; `SR_F(T) ≤ 2r − 3` for `r ≥ 7`; `SR_F(T) ≤ 2r − ⌊(log₂ r)/3⌋ − 1 − 1_{r ≥ 7}` for `r ≥ 1`; `SR_F(T) ≤ 2r − c_K ∏_{j=1}^{K} log₂^{(j)} r` for `r ≥ R_K`, in particular for `r ≥ T_{K+4}`; and the bound through `log₂*` for `r > T_5` | `sliceRank_le_H12`, `sliceRank_le_two_mul_sub_three`, `sliceRank_log_bound`, `sliceRank_superlog`, `sliceRank_superlog_tower`, `sliceRank_logstar` (`SliceRank.lean`), with `genRank_eq_crk` | none |
| `M(r)` and `Δ(r) = 2r − M(r)` over all fields and matrix formats, with `crk` over `F̄`: `M(r)` is attained, `M(0) = 0`, `r ≤ M(r) ≤ H₁₂(r) ≤ 2r`, `M` is monotone, and `ncrk_F(L) ≤ 2r − Δ(r)` for every field `F` in `Type` | `Mall`, `defectAll`, `exists_ncrk_eq_Mall`, `Mall_zero`, `le_Mall`, `Mall_le_H12`, `Mall_le_two_mul`, `Mall_mono`, `ncrk_le_two_mul_sub_defectAll` (`AllFields.lean`) | none |
| Theorem 1.2 (1), the exact table for the paper's `M` over all fields: `M(r) = Mtable r` for `r ≤ 8`, attained over every field `F` in `Type` with `crk` over `F̄`; hence `Δ(6) = 2`, so the threshold `r = 7` of `Δ(r) ≥ 3` is exact for this `Δ` | `Mall_eq_Mtable`, `exists_eq_Mall_of_fin_nine`, `defectAll_six`; the witnesses of `thm12_1_lower` after every base change: `fullAll_table`, `bc_altSp`, `bc_xSp`, `bc_span_range` (`AllFields.lean`) | none |
| Theorem 1.2 (1)–(3) for `Δ` over all fields: `Δ(r) ≥ 3` for `r ≥ 7`; `Δ(r) ≥ ⌊(log₂ r)/3⌋ + 1 + 1_{r ≥ 7}` for `r ≥ 1`; `Δ(r) ≥ c_K ∏_{j=1}^{K} log₂^{(j)} r` for `r ≥ R_K`, in particular for `r ≥ T_{K+4}`; the bound through `log₂*` for `r > T_5`; and `Δ(r)/log r → ∞` | `three_le_defectAll`, `defectAll_log`, `defectAll_superlog`, `defectAll_superlog_tower`, `defectAll_logstar`, `defectAll_div_log_tendsto` (`AllFields.lean`) | none |
| Theorem 1.2 (3), `Δ(r)/log r → ∞`, over every field `F` in `Type`, finite or infinite, for the least defect `2r − ncrk_F(L)` of the matrix spaces `L` over `F` with `crk(L_{F̄}) = r` | `defectAnyField_div_log_tendsto`, from `defectAll_le_defectAnyField` (`AllFields.lean`) | none |
| Theorem 1.2 (4) in the paper's form, over every field `F` in `Type`: `SR_F(T) ≤ 2r − Δ(r)`, and `2r − Δ(r) ≤ min(H₁₂(r), 2r − ⌊(log₂ r)/3⌋ − 1 − 1_{r ≥ 7})` for `r ≥ 1`, with `r = max_{x ∈ F̄^a} rank M(x)` and `Δ` over all fields | `sliceRank_le_two_mul_sub_defectAll`, `sliceRank_le_Mall`, `two_mul_sub_defectAll_le_min` (`AllFields.lean`) | none |
| Theorem 1.2 (1), the lower bounds behind the exact table: over every field `K` and for each `r ≤ 8`, a matrix space with `crk = r` and `ncrk = M(r)`, `M(0..8) = (0, 1, 3, 4, 6, 7, 10, 11, 13)` (so `M(r) ≥ Mtable r`, and `Δ(6) ≤ 2`) | `thm12_1_lower` (`TableLowerC.lean`; tools in `TableLowerA.lean`, `TableLowerB.lean`) | none |
| Theorem 1.2 (1), the exact table: both halves together, `H₁₂(r) = M(r)` for `r ≤ 8`, so `ncrk_F(L) ≤ M(r)` over every field with `crk(L) = r` over `F̄`, and `M(r)` is attained over every field; in particular `Δ(6) = 2`, so the threshold `r = 7` of `Δ(r) ≥ 3` is exact | `exact_table`, `H12_eq_Mtable` (`ExactTable.lean`) | none |
| Theorem 1.4 (1) over an infinite field: `dim L ≤ 2` gives `ncrk L = crk L` | `ncrk_eq_crk_of_finrank_le_two`, via `ncrk_le_of_pencil` (`DimBounds.lean`) | none (infinite field) |
| Theorem 1.4 (2), the upper bound, over an infinite field: `dim L ≤ 3` gives `ncrk L ≤ ⌊3 crk L / 2⌋` | `ncrk_le_of_finrank_le_three` (`DimBounds.lean`) | none (infinite field) |
| Theorem 1.4 (1) and the upper bound of Theorem 1.4 (2) over every field `F`: with `crk` over `F̄`, `dim_F L ≤ 2` gives `ncrk_F(L) = ncrk(L) = crk(L)`, and `dim_F L ≤ 3` gives `ncrk_F(L) ≤ ⌊3 crk(L)/2⌋` | `ncrk_eq_crk_of_finrank_le_two_anyField`, `ncrk_le_of_finrank_le_three_anyField` (`DimBounds.lean`) | none |
| Lemma 4.2 for matrix spaces over an infinite field: `Δ(r) ≥ D + η + 1` for `r ≥ 8 r₀ + 4D + 9η` | `spaceBound_bootstrap`, `lemma42_core` (`Lemma42.lean`), `compBlocks` (`CompBlocks.lean`); the form `r ≥ 16 r₀`: `bootstrap_defectK` (`SuperLogSpaces.lean`) | none besides the hypotheses of the lemma: `D ≥ 1`, `r₀ ≥ 1`, `3η < D`, `SpaceBound K D r₀`, and `SpaceBound K (4η + 1) ⌈(D − 3η + 1)/2⌉` |
| Theorem 1.2 (3), main display, for matrix spaces over an infinite field: `2 crk X − ncrk X ≥ c_κ ∏_{j=1}^{κ} log₂^{(j)}(crk X)` for `crk X ≥ R_κ` | `ncrk_superlog` (`SuperLogSpaces.lean`) | the base cases `r = 4, 5, 8, 12` of Theorem 1.2 (1) |
| Theorem 1.2 (3), main display, for an abstract `Δ` | `defect_superlog` (`Thm12Three.lean`), `defect_superlog_of` (`Main.lean`) | Lemma 4.2's conclusion in the form `r ≥ 16 r₀` (`Bootstrap`); `Δ(t) ≤ t`; for `defect_superlog`, the bound of Theorem 1.2 (2); for `defect_superlog_of`, the first assertion of Theorem 1.2 (2) and `Δ(t) ≥ 3` for `t ≥ 7` |
| Theorem 1.2 (3) beyond its main display: "in particular every `r ≥ T_{K+4}`"; `Δ(r)/log r → ∞`; for `r > T_5`, with `m = log₂* r ≥ 6`, `Δ(r) ≥ (1/3)·48^{−(m−6)} ∏_{j=1}^{m−5} log₂^{(j)} r`, every factor `log₂^{(j)}(r)/48` exceeding `1365` | for an abstract `Δ`: `defect_superlog_tower`, `defect_div_log_tendsto`, `defect_logstar`; for matrix spaces over an infinite field: `ncrk_superlog_tower`, `defectK_div_log_tendsto` (for the least defect `defectK K`), `ncrk_logstar` (`TowerBounds.lean`) | for an abstract `Δ`: the inputs of `defect_superlog` (`Δ(t) ≤ t`, the bound of Theorem 1.2 (2), `Bootstrap`); for matrix spaces: `Alt3Classification K` |
| Lemma 4.1 (1), numerical core | `lemma41_part1`, `lemma41_part1_space` (`Lemma41.lean`) | Lemma 3.1 (2) (`crk Q + crk R ≤ r`; `ncrk L ≤ r + ncrk Q`, `ncrk L ≤ r + ncrk R`); `Δ ≥ 1` on `Q`, `R`; `ncrk X = 0` when `crk X = 0`; `Δ(t) ≥ D` for `t ≥ r₀` on `Q`, `R` |
| Lemma 4.1 (1) in normal form (`diag(I_r, 0) ∈ L`, `crk L = r`, infinite field) | `crk_blkQ_add_crk_blkR_le`, `lemma41_part1_normal` (`Lemma41Two.lean`) | `ncrk L ≤ r + ncrk Q`, `ncrk L ≤ r + ncrk R` (Lemma 3.1 (2); proved by `ncrk_le_add_ncrk_blkQ`, `ncrk_le_add_ncrk_blkR`); `Δ ≥ 1` on `Q`, `R` (proved by `spaceBound_one`); `Δ(t) ≥ D` for `t ≥ r₀` on `Q`, `R` |
| Lemma 4.1 (2): `d_R = d_Q = r` | `lemma41_dR`, `lemma41_dQ` (`Lemma41Two.lean`) | Lemma 4.1 (1)'s conclusion; `ncrk X ≤ 2 crk X − D` for spaces `X` over `K` with `crk X ≥ r₀` |
| Lemma 4.1 (3): every minimal compression of `R(L)` is `(r − D, 0)`, so the images of `L` span at most `2r − D` dimensions (normal form, infinite field) | `lemma41_part3_min_comp`, `lemma41_part3`, `finrank_lcol_add_le` (`Lemma41Three.lean`) | `SpaceBound K 1 1` (`Δ ≥ 1`; proved by `spaceBound_one`) and `SpaceBound K D r₀` (`Δ(t) ≥ D` for `t ≥ r₀`) on all matrix spaces over `K`; `D ≥ 1`; `r ≥ max(D + 1, 2r₀ + 2D, 4r₀ + D − 2)` |
| Lemma 3.1 (2) in normal form: `r_Q + r_R ≤ r`, `ncrk(L) ≤ r + ncrk Q`, `ncrk(L) ≤ r + ncrk R` (infinite field) | `crk_blkQ_add_crk_blkR_le` (`Lemma41Two.lean`), `ncrk_le_add_ncrk_blkQ`, `ncrk_le_add_ncrk_blkR` (`Blocks.lean`) | none |
| Normal form: every matrix space is, after invertible changes of basis on both sides, a space `L ∋ diag(I_r, 0)` with the same `crk`, `ncrk` and at least the same span of images | `exists_normal_form` (`NormalForm.lean`) | none |
| Lemma 3.1 (2) in the form used by Theorem 1.2 (1) (`BlockStep`), and `ncrk(L) ≤ 2r − s₂(r)`, `Δ ≥ 1` (infinite field) | `blockStep`, `ncrk_add_s2_le`, `spaceBound_one` (`NormalForm.lean`) | none |
| Theorem 1.2 (1) for matrix spaces over an infinite field | `ncrk_le_H12_inf` (`Main.lean`) | the base cases `r = 4` (earlier paper; proved from the classification by `ncrkBound_four`), `r = 5` (Proposition 3.3; proved from the classification by `ncrkBound_five`), `r = 8` (Proposition 3.5; proved from the classification and `r = 4` by `ncrkBound_eight`), `r = 12` (Proposition 3.5; proved from the classification and `r = 4` by `ncrkBound_twelve`) |
| Theorem 1.2 (2) for matrix spaces over an infinite field: the first assertion, and `ncrk(L) ≤ 2r − ⌊(log₂ r)/3⌋ − 1 − 1_{r ≥ 7}` | `spaceBound_step`, `ncrk_log_bound`, `ncrk_log_bound_all` (`LogGap.lean`) | for `spaceBound_step`: none (besides `D ≥ 1` and the hypothesis `SpaceBound K D r₀` of the assertion); for the bound: the base cases `r = 4, 5, 8, 12` of Theorem 1.2 (1) |
| Theorem 1.3 (2), all five lower bounds on `δ_M`, for an abstract `M`: `δ_M(r) ≥ max(2, s₂(r))` for `r ≥ 2`; `δ_M(8) ≥ 4`; `δ_M(2^k) ≥ 6` for `k ≥ 4`; `δ_M(r) ≥ 2⌊(log₂ r)/3⌋ + 1` for `r ≥ 4`; `δ_M(r) ≥ c_K ∏_{j=1}^{K} log₂^{(j)} r` for `r ≥ 4 R_K` | `deltaM_ge_s2`, `deltaM_eight` (`DeltaM.lean`); `deltaM_pow` (`DeltaMTwo.lean`); `deltaM_ge_log` (`DeltaM.lean`); `deltaM_superlog` (`DeltaMTwo.lean`), `deltaM_superlog_of` (`Main.lean`) | `M` monotone and `M ≤ H₁₂` (`deltaM_eight` uses only `M ≤ H₁₂`; `deltaM_superlog` uses `M(t) ≤ 2t` in place of `M ≤ H₁₂`); for the logarithmic bound, Theorem 1.2 (2)'s bound on `2t − M(t)`; for `deltaM_superlog`, Theorem 1.2 (3)'s bound on `2t − M(t)`; for `deltaM_superlog_of`, `t ≤ M(t)`, the first assertion of Theorem 1.2 (2) and `Bootstrap` for `Δ(t) = 2t − M(t)` (it derives `M(t) ≤ 2t`, `Δ(t) ≤ t` and `Δ(t) ≥ 3` for `t ≥ 7`) |
| Theorem 1.3 (2), the five lower bounds on `δ_M` for the paper's `M` (`Mall`, over all fields): `δ_M(r) ≥ max(2, s₂(r))` for `r ≥ 2`; `δ_M(8) ≥ 4`; `δ_M(2^k) ≥ 6` for `k ≥ 4`; `δ_M(r) ≥ 2⌊(log₂ r)/3⌋ + 1` for `r ≥ 4`; `δ_M(r) ≥ c_K ∏_{j=1}^{K} log₂^{(j)} r` for `r ≥ 4 R_K` | `deltaMall_ge_s2`, `deltaMall_eight`, `deltaMall_pow`, `deltaMall_ge_log`, `deltaMall_superlog` (`AllFields.lean`), from the abstract results with `M = Mall` | none |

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
- `proj_kerR` (`Prop35.lean`): the projection step of Lemma 4.1 (2), with no hypothesis on `Δ`. If
  `crk Q + crk R = r` and `P` is a projection with kernel `E = ⋂_{B ∈ L} ker R(B)`, then
  `crk (P Q(L)) = crk Q − dim E` and `ncrk Q ≤ dim E + ncrk (P Q(L))`.
- `kerR_tr`, `finrank_kerR_tr` (`Prop35.lean`): for the transposed space, `⋂_{B ∈ L} ker R(Bᵀ)` is the
  orthogonal of `V_Q`, so its dimension is `r − d_Q`.
- `Alt3Type.mulVec_mem`, `lcol_three` (`Prop35.lean`): the images of the members of a space of type `Alt₃`,
  and (from the classification) of a space of linear maps with `lcrk = 2` and `lncrk = 3`, lie in a subspace
  of dimension at most 3.
- `exists_generic_lin3` (`Lemma34.lean`): a common generic point for three linear-map-valued functions.
- `exists_normal_form'` (`Lemma34.lean`): the normal form, recording also that `crk X + a` is the number of
  columns of `X`.
- `lcrk_map_eq_of_range` (`Prop35Eight.lean`): two spaces whose members have the same images, member by
  member, have the same commutative rank.
- `tower` and `logstar` (`TowerBounds.lean`): the power tower `T_0 = 1`, `T_{k+1} = 2^{T_k}`, and
  `log₂*(r) = min {m : log₂^{(m)} r ≤ 1}` for natural `r`; `Rseq_add_le_tower` (`32 R_K + 6 ≤ T_{K+4}`),
  `ilog_tower` (`log₂^{(j)}(T_k) = T_{k−j}`) and `ilog_strictMono` (strict monotonicity of `log₂^{(j)}` where the
  intermediate values are at least `1`).
- `exists_normal_form_mat`, `Alt3Type.of_map` (`Alt3Class.lean`): the normal form with explicit changes of
  basis `A = E_W Φ(A) E_V`, and the transfer of `Alt3Type` along it.
- `koszul2` (`Alt3Class.lean`, over every field): if `f₀ g₀ + f₁ g₁ ≡ 0` on a space where `(g₀, g₁)` takes
  the values `(1, 0)` and `(0, 1)`, then `(f₀, f₁) = c (g₁, −g₀)`.

The theorem `ncrk_le_H12_of` takes the block step and the conclusions of the base cases as inputs; over
an infinite field the block step is proved (`blockStep`), and `ncrk_le_H12_inf` takes only the base cases.
Of the proofs of those base cases, Proposition 3.3, Lemma 3.4 and Proposition 3.5 are formalized from the
cited classification of spaces of commutative rank at most 2 (`ncrkBound_five`, `lemma34`, `ncrkBound_eight`,
`ncrkBound_twelve`; the last two also take the case `r = 4`). The corollaries `ncrk_le_H12_alt3`,
`ncrk_log_bound_alt3`, `ncrk_superlog_alt3` use Proposition 3.3; `ncrk_le_H12_cl`,
`ncrk_le_two_mul_sub_three_cl`, `ncrk_log_bound_cl`, `ncrk_superlog_cl` use Proposition 3.3 and the case
`r = 12`; `ncrk_le_H12_cls`, `ncrk_le_two_mul_sub_three_cls`, `ncrk_log_bound_cls`, `ncrk_superlog_cls` use
all three, so their only inputs are the classification and the case `r = 4`. The case `r = 4`, which the
paper takes from the earlier paper, is also derived from the classification (`ncrkBound_four`), and
`ncrk_le_H12_classif`, `ncrk_le_two_mul_sub_three_classif`, `ncrk_log_bound_classif`,
`ncrk_superlog_classif` use all four base cases: their only input is the classification. The classification
itself is proved over every infinite field (`alt3Classification`, note 20), so the `_final` forms
(`FinalForms.lean`) take no named input. Lemma 2.1 (without `PR_F`, note 21) carries the `_final` forms of
the bounds of Theorem 1.2 (1)–(3) at `K = F̄` down to matrix spaces over every field `F` (the `_anyField`
forms). The limit `Δ(r)/log r → ∞` is stated for the least defect over one infinite field
(`defectK_div_log_tendsto_final`), for the paper's `Δ` over all fields (`defectAll_div_log_tendsto`) and for the
least defect over each single field, finite or infinite (`defectAnyField_div_log_tendsto`); see note 26.
Lemma 2.1 itself holds for every field extension (`ncrk_bc_eq_any`, note 25). The covering step `sliceRank_le_ncrk` (note 22)
turns the `_anyField` forms into the bounds of Theorem 1.2 (4) for slice rank.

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

15. **Proposition 3.5, case `r = 12`** (`ncrkBound_twelve`) follows the paper's two levels, with these
    differences in the inputs:
    - `ncrk ≤ 22` comes from `spaceBound_two_three` (`Δ(t) ≥ 2` for `t ≥ 3`, by induction with the block step
      and `M(4) ≤ 6`), in place of the citation or the recursion.
    - For `ncrk = 22`, Lemma 4.1 (1)–(2) with `D = 2`, `r₀ = 4` (`lemma41_part1_normal`, `lemma41_dQ`) give
      `crk Q = crk R = 6`, `ncrk Q = ncrk R = 10` and `d_Q = 12`. Where the paper uses `M(5) = 7` and
      `M(4) = 6`, the bounds `Δ ≥ 1` and `Δ(t) ≥ 2` for `t ≥ 4` suffice, so this proof does not use
      Proposition 3.3.
    - The second level is stated for every matrix space with `crk = 6` and `ncrk = 10` (`lcol_le_ten`): the
      images of its members span at most `10` dimensions. Applied to `Q(L)`, whose images span `V_Q` of
      dimension `12` (`colSpanQ_le_lcol`), this is the contradiction.
    - In a normal form of such a space (`level2_lcol`), `Δ ≥ 1` and `Δ(3) ≥ 2` give `crk Q' = crk R' = 3` and
      `ncrk Q' = ncrk R' = 4`.
    - `d_{R'} = 6` (`level2_kerR`) is the paper's argument, with the projection step `proj_kerR`. For `e' = 1`,
      `P Q'` has `crk = 2` and `ncrk = 3`, so it is of type `Alt₃` by the classification and `d_{Q'} ≤ 1 + 3`.
      The projection step for the transposed space then gives `ncrk R' ≤ e'' + ncrk` of a space of commutative
      rank `3 − e''`, with `e'' = 6 − d_{Q'} ≥ 2`; this is at most `3`, a contradiction (the paper's case
      `e'' = 2`, `2 + M(1) = 3`; the Lean step also covers `e'' = 3`).
    - `d_{Q'} = 6` (`level2_colSpanQ`) is `d_{R'} = 6` for the transposed space (`kerR_tr`).
    - The minimal compressions of `R'` (`level2_comp`) are handled with subspaces, as in Lemma 4.1 (3). For a
      minimal compression `(U, Y)`: if `U` is everything, `dim Y = 4`; `Y = 0` contradicts `d_{R'} = 6`;
      otherwise, with `C` a complement of `U`, the map `R̄(B) : C → K^m/Y` induced by `R(B)` has
      `ncrk = codim U`. By `Δ ≥ 1`, `codim U ≤ 2` forces full commutative rank of `R̄`, which is impossible, since
      `R̄ Q̄ ≡ 0` and `Q̄ ≢ 0` (by `d_{Q'} = 6`); this covers the paper's cases `(3, 1)`, `(2, 2)` and `(1, 3)` with
      `crk R'₂₁ = 3`. What remains is `codim U = 3` with `R̄` of commutative rank 2 and `ncrk 3`, of type `Alt₃`
      by the classification (`lcol_three`), so the images of `R'` lie in a subspace of dimension `1 + 3`.
    - The images of the members then span at most `6 + 4 = 10` dimensions (`finrank_lcol_le`).

16. **Lemma 3.4** (`lemma34_core`) follows the paper's first steps and then argues differently.
    - In a normal form with `crk = 4`, `ncrk = 6` and two columns outside the first block, `Δ ≥ 1` gives
      `crk Q = crk R = 2`, `ncrk Q = 2` and `ncrk R ∈ {2, 3}`.
    - If `ncrk R = 3`, `R(L)` is of type `Alt₃` by the classification, its images span at most 3 dimensions,
      and those of `L` at most `4 + 3 = 7` (the paper's type `Alt₃`).
    - If `ncrk R = 2`, a minimal compression `(U, Y)` of `R(L)` has `dim Y + codim U = 2`. These are the
      paper's types `(2, 0)`, `(1, 1)` and `(0, 2)`, so this step needs no classification. Type `(2, 0)` gives
      images spanning at most `4 + 2` dimensions.
    - Types `(1, 1)` and `(0, 2)` are handled together, without the paper's coordinates and without its gcd
      of `2 × 2` minors:
      - `R̄ : C → K^m/Y`, on a complement `C` of `U`, has `ncrk = codim U ≤ 2`, hence full commutative rank
        by `Δ ≥ 1`; with `R̄ Q̄ ≡ 0` this gives `Q̄ ≡ 0`, i.e. `Q(L)` maps into `U`;
      - `M(B) : U → K^m × K⁴/U`, `u ↦ (R(B) u, [P(B) u])`, vanishes on the image of `Q(B)` wherever `R̄(B)` is
        injective (by `R Q ≡ 0` and `R P Q ≡ 0`); at a common generic point (`exists_generic_lin3`),
        `crk M(L) ≤ dim U − 2 ≤ 1`;
      - `ncrk M(L) ≤ crk M(L)` (by `Δ ≥ 1` when `crk M(L) = 1`), so `ncrk M(L) ≤ dim U − 2`;
      - a compression `(U_M, Y_M)` of `M(L)` lifts to the compression `(U_X, Y_X)` of `L`, where
        `U_X = {v : v₁ ∈ U_M}` and `Y_X = {w : (w₂, [w₁]) ∈ Y_M}`: since `S ≡ 0` and `Q(L)` maps into `U`,
        `B v` has blocks `(P(B) v₁ + Q(B) v₂, R(B) v₁)`, so `(w₂, [w₁]) = M(B) v₁`. Its size is at most `4`
        more. So `ncrk L ≤ 4 + dim U − 2 ≤ 5`, a contradiction.
    - `lemma34` passes to a normal form that records the number of columns (`exists_normal_form'`), and
      `lemma34_lin` to spaces of linear maps (through `toMatSp`).
17. **Proposition 3.5, case `r = 8`** (`ncrkBound_eight`) follows the paper's outline.
    - `ncrk ≤ 14` comes from `spaceBound_two_three`. For `ncrk = 14`, Lemma 4.1 (1) with `D = 2`, `r₀ = 3`
      gives `crk Q = crk R = 4` and `ncrk Q = ncrk R = 6`.
    - `d_R = 8` (`top8_kerR`) is the paper's projection argument, with `proj_kerR`: for `e ∈ {1, 2}`,
      `6 ≤ e + ncrk` of a space of commutative rank `4 − e`, which is at most `5`. Where the paper uses
      `M(2) = 3` and `M(3) = 4`, Lean uses `Δ ≥ 1` and `Δ(3) ≥ 2`. `d_Q = 8` (`top8_colSpanQ`) follows by
      transposition.
    - Every minimal compression of `R(L)` is `(6, 0)`: `Y = 0` contradicts `d_R = 8`, and otherwise
      `top8_core` applies. `top8_comp` states the consequence used: the images of the `R(B)` lie in a subspace
      of dimension at most 6. `top8_core` is the proof of Lemma 4.1 (3) (`lemma41_part3_core`) with a
      different final count: `crk Q̄ + crk R̄ ≤ codim U`, `ncrk R̄ = codim U ≤ 5` and `Δ(t) ≥ 2` for `t ≥ 3` give `crk Q̄ ≤ 1`,
      so `6 = ncrk Q ≤ ncrk Q̄ + ncrk Q₃₂ ≤ 1 + 4`. This replaces the paper's inspection of
      `p ∈ {0, …, 5}`; in particular its case `p = 3` needs neither the classification nor Lemma 3.2 here.
    - Applied to the transposed space, this puts the images of the `Q(B)ᵀ` in a subspace `Y'` of dimension at
      most 6, so `Q(L)` vanishes on `Y'^⊥`. The restriction `Q₀` of `Q(L)` to a complement `T` of `Y'^⊥` has
      the same images, so `crk Q₀ = 4` and its images span `V_Q`, of dimension 8; and
      `6 = ncrk Q ≤ ncrk Q₀ ≤ dim T ≤ 6`. Lemma 3.4 (`lemma34_lin`) excludes this. (The paper deletes zero
      columns after a change of basis.)
18. **The base case `r = 4`** (`ncrkBound_four`). The paper takes `M(4) ≤ 6` from the earlier paper; here it
    is derived from the classification.
    - In a normal form with `crk = 4` and `ncrk ≥ 7` (so `ncrk = 7`, the largest value allowed by `Δ ≥ 1`),
      Lemma 3.1 (2) gives `ncrk Q, ncrk R ≥ 3`, and `Δ ≥ 1` with `crk Q + crk R ≤ 4` gives `crk Q = crk R = 2` and
      `ncrk Q = ncrk R = 3`. By the classification, both blocks are of type `Alt₃`.
    - `alt3_blocks_false` excludes this. It is the argument of `prop33_case1` (note 14, case `(2, 2)`), stated
      for every `r ≤ 5`: the fixed matrix `T = π' ι` is nonzero because `im ι` (dimension 3) is not inside
      `ker π'` (dimension `r − 3 ≤ 2`). `prop33_case1` itself is unchanged.
19. **Theorem 1.2 (3) beyond its main display** (`TowerBounds.lean`) follows the paper.
    - "In particular every `r ≥ T_{K+4}`": `32 R_K + 6 ≤ T_{K+4}` by induction (the paper proves
      `32 R_K ≤ T_{K+4} − 6`), so the bound of the main display applies (`defect_superlog_tower`).
    - `Δ(r)/log r → ∞` (`defect_div_log_tendsto`) uses the case `K = 2`: for `r ≥ R_2`,
      `Δ(r)/log r ≥ (c_2/log 2) · log₂ log₂ r`, which tends to infinity. The paper states this as a consequence
      without proof.
    - The bound through `log₂*` (`defect_logstar`) is the paper's argument: for `r > T_5` and `m = log₂* r`, `m ≥ 6`
      and `r > T_{m−1} = T_{(m−5)+4}`, so the main display applies at `K = m − 5`, with `c_{m−5} = (1/3)·48^{−(m−6)}`;
      and `log₂^{(j)} r > log₂^{(j)}(T_{K+4}) = T_{K+4−j} ≥ T_4 = 65536` for `1 ≤ j ≤ K`, so every factor
      `log₂^{(j)}(r)/48` exceeds `1365`. The comparisons use `ilog_tower` and the (strict) monotonicity of the
      iterated logarithm where its intermediate values are at least `1`. Two small departures: each factor is
      compared directly with `T_{K+4−j}`, where the paper goes through the `K`-th iterate; and `m ≥ 6` and
      `r > T_{m−1}` are proved (from the definition of `log₂*`), where the paper asserts them.
    - For matrix spaces over an infinite field the three results are applied to the least defect `defectK K`,
      whose inputs come from the classification only (`ncrk_superlog_tower`, `defectK_div_log_tendsto`,
      `ncrk_logstar`).
20. **The classification** (`alt3Classification`, `Alt3Class.lean`) follows the earlier paper's self-contained
    proof of the classification of matrix spaces of rank at most 2, in the case used here (`crk = 2`,
    `ncrk = 3`), with the compression arguments of this development in place of part of its coordinate
    analysis. The earlier paper works over an algebraically closed field; the proof here uses only that the
    field is infinite.
    - A normal form with explicit changes of basis (`exists_normal_form_mat`) reduces to a space
      `L ∋ diag(I₂, 0)`, and `Alt3Type` transfers back (`Alt3Type.of_map`).
    - Lemma 3.1 (2) and `Δ ≥ 1` give `crk Q = crk R = 1` and `ncrk Q = ncrk R = 1`, so each of `Q(L)`, `R(L)`
      has a minimal compression of size 1.
    - If every `R(B)` kills a fixed line `ℓ` (`ncrk_le_two_of_kill_line`): `R(B)` induces a map on a complement
      of `ℓ` of full commutative rank, so `Q(L)` maps into `ℓ`; at a generic point `im Q(B) = ℓ` and `R(B)` is
      injective on the complement, so `R P Q ≡ 0` gives `P(B) ℓ ⊆ ℓ`; and `L` has a compression of size `2`.
      If every `Q(B)` maps into a fixed line, the same applies to the transposed space
      (`ncrk_le_two_of_Q_line`). These are the earlier paper's cases `dim W_Q = 1` and `dim W_R = 1`; this
      argument also replaces its use of a lemma on spaces of rank-1 matrices, which it cites from another
      source.
    - Otherwise every `Q(B)` vanishes on a fixed hyperplane `ker φ` and every `R(B)` maps into a fixed line
      `K v₀`, so `L` lives in a `3 × 3` block (`alt3_normal_core`). Put `q(B) = Q(B) w` (with `φ w = 1`; onto
      `K²` on `L`) and `ρ_j(B) = ψ(R(B) e_j)` (with `ψ v₀ = 1`).
    - `R Q ≡ 0` gives `ρ · q ≡ 0`, hence `ρ = c (q₁, −q₀)` with `c ≠ 0` (`koszul2`; `c ≠ 0` since `R ≢ 0`).
      `R P Q ≡ 0` then gives the identity `p₀₁ q₁² + (p₀₀ − p₁₁) q₀ q₁ − p₁₀ q₀² ≡ 0`.
    - The earlier paper's coefficient extraction is done by evaluating this identity at sums of members
      and at `B₁ + τ B₂` for one `τ ∉ {0, 1}` (one place where an infinite field is used; it is also used
      through Lemma 3.1, `crk Q + crk R ≤ r`, `Δ ≥ 1` and generic points). It determines all
      entries of every member in terms of three linear forms `u, q₀, q₁`.
    - Explicit `ι`, `π` of rank 3 then give `B = ι · Alt₃(u(B), q₀(B), q₁(B)) · π`, and `u, q₀, q₁` are
      linearly independent on `L`: their values at `diag(I₂, 0)`, `B₁`, `B₂` form a unitriangular matrix.

21. **Lemma 2.1 without `PR_F`** (`AnyField.lean`).
    - Base extension (`ncrk_bc_le`, every extension `K/F`): a minimal compression `(U, Y)` of `L` gives the
      compression `(U_K, Y_K)` of `L_K` spanned by the images of bases of `U` and `Y`. `dim_K U_K = dim U` by
      Mathlib's `linearIndependent_algebraMap_comp_iff`, and `dim_K Y_K ≤ dim Y`. The paper calls this
      direction immediate.
    - Descent (`ncrk_le_ncrk_bc`, algebraic `K/F`): take a minimal compression `(U*, Y*)` of `L_K` with bases
      `(uᵢ)`, `(y_k)`, a basis `(A_l)` of `L`, and write `A_l uᵢ = ∑_k c_{lik} y_k`. The coordinates of the
      `uᵢ`, of the `y_k` and the coefficients `c_{lik}` generate a subfield `K₀` of finite degree `e` over `F`.
      Let `U = span_{K₀}(uᵢ)` and `W = span_{K₀}(y_k)` in `K₀^b`, `K₀^c`. Then `dim_{K₀} U = u` and
      `dim_{K₀} W ≤ w`, and every `A ∈ L` maps `U` into `W`. The paper takes `K₀` generated by the coordinates of
      the `uᵢ` alone, and `W = L_{K₀}(U)` with `dim_{K₀} W = w` by base change. Adding the `y_k` and the
      `c_{lik}` to the generators gives the inequality `dim_{K₀} W ≤ w` directly, which is all that is used.
    - The filtration argument (`blowup`): if the members of `L` act coordinatewise on vectors with entries in a
      finite-dimensional `F`-space `V` and map `U` into `W` (as `F`-spaces), then
      `dim_F U + dim V · ncrk_F(L) ≤ dim_F W + dim V · b`. The proof (`blowup_aux`) is by induction on the
      dimension `d` of a subspace `S ⊆ V` containing all entries. It picks a linear form `f` nonzero on `S`.
      Applying `f` entrywise maps `U`, `W` onto a compression `(f(U), f(W))` of `L`, so
      `ncrk_F(L) ≤ dim f(W) + b − dim f(U)`. `U ∩ ker f` has entries in `S ∩ ker f`, of dimension `d − 1`,
      and `L` maps it into `W ∩ ker f`. No condition on the entries of `W` is needed. This replaces the
      paper's filtration by the coordinates in an `F`-basis of `K₀` and its averaging step. The sum over the
      `e` steps is used directly.
    - With `V = K₀`, `dim_F U = e u` and `dim_F W ≤ e w`, this gives `e(u + ncrk_F(L)) ≤ e(w + b)`, so
      `ncrk_F(L) ≤ w + b − u = ncrk_K(L_K)`.
    - The `_anyField` forms apply `ncrk_le_ncrk_bc` at `K = AlgebraicClosure F` and the `_final` forms over the
      infinite field `F̄` to `L_{F̄}`.
    - The identity `PR_F(L) = ncrk_F(L)`, which the paper cites, is not formalized: partition rank is not
      defined in this package.

22. **Theorem 1.2 (4)** (`SliceRank.lean`) follows the paper's one-line argument, "any `(p, q)`-compression of
    `M` over `F` covers `T` by `p + q` slices".
    - `sliceRank_le_ncrk`: take a minimal compression `(U, Y)` of the pencil and a complement `U'` of `U`, of
      dimension `codim U`. Write each standard basis vector `e_k = α_k + β_k` with `α_k ∈ U`, `β_k ∈ U'`.
      Then `T_{ijk} = (T_i α_k)_j + (T_i β_k)_j`. Expanding `T_i α_k ∈ Y` in a basis `(y_s)` of `Y` gives
      `p = dim Y` slices `(y_s)_j · γ_s(i, k)` along the second mode. Expanding `β_k` in a basis `(v_l)` of `U'`
      gives `q = codim U` slices `δ_l(k) · (T_i v_l)_j` along the third mode.
    - `genRank_eq_crk`: the base change of the pencil is the `K`-span of the images of the slices, so its
      members are exactly the `M(x)`, `x ∈ K^a`.
    - The bounds then follow from the `_anyField` forms applied to the pencil. They contain the descent
      `ncrk_F(M) ≤ ncrk(M)` of Lemma 2.1, which the paper applies before covering.

23. **The lower bounds of the exact table** (`TableLowerA.lean`, `TableLowerB.lean`, `TableLowerC.lean`). These
    three modules were written for this package by the developers of the separate package that formalizes
    Theorem 1.1, against `PaperIII/Defs.lean`, and are included unchanged. They use only `PaperIII/Defs.lean`
    and Mathlib, and their auxiliary results are in the namespace `PaperIII.TableLower`.
    - The witnesses are the paper's: direct sums in independent variables of `E = (x)` (`crk = ncrk = 1`),
      `Alt₃` (`crk = 2`, `ncrk = 3`) and `X(2, 5)` (`crk = 6`, `ncrk = 10`): `0`, `E`, `Alt₃`, `E ⊕ Alt₃`,
      `Alt₃²`, `E ⊕ Alt₃²`, `X`, `E ⊕ X`, `Alt₃ ⊕ X`.
    - `crk` of each witness is computed over the points of the space itself, so the statement holds over
      every field, finite or infinite; over an algebraically closed field it is the paper's lower bound.
    - `ncrk = #columns` is proved by a blow-up: a compression of size `p + q` bounds the rank of
      `∑ A_i ⊗ T_i` by `s (p + q)` for `s × s` matrices `T_i`. The blow-ups used have full rank over every
      field. For `X(2, 5)` this is the Toeplitz blow-up `B₂`, shown unitriangular up to permutation with the
      paper's bijection `Ψ` from the proof of Theorem 1.1 (3); the triangularity is certified by a potential
      function in place of the paper's argument.
    - `crk` is additive and `ncrk = #columns` is preserved under these direct sums.
24. **Theorem 1.4 (1) and the upper bound of Theorem 1.4 (2)** (`DimBounds.lean`). The paper proves part (1)
    with the Kronecker canonical form of a pencil over `F̄`. Here part (1) is proved from Lemma 3.1 instead.
    - In normal form (`diag(I_r, 0) ∈ L`, `crk L = r`), a space of dimension at most 2 is spanned by
      `diag(I_r, 0)` and one matrix `B₀ = [[P, Q], [R, S]]` (`exists_pencil`). Lemma 3.1 gives `S = 0` and
      `R Pᵏ Q = 0` for all `k`.
    - The Krylov space `W` of `P` on the image of `Q` is `P`-invariant, contains the image of `Q`, and is
      killed by `R`. So every member of `L` maps `W ⊕ K^{b−r}` into `W ⊕ 0`, a compression of size
      `dim W + (r − dim W) = r` (`ncrk_le_of_pencil`). With `crk ≤ ncrk` this gives `ncrk L = crk L`.
    - The case `r = 0` follows from `ncrk ≤ 2r − s₂(r)`.
    - Part (2) is the paper's argument: `Q(L)` and `R(L)` vanish at `diag(I_r, 0) ≠ 0`, so they have dimension at
      most 2 (`finrank_map_add_one_le`). Part (1) gives `ncrk Q = crk Q` and `ncrk R = crk R`, and Lemma 3.1 (2)
      with `crk Q + crk R ≤ r` gives `ncrk L ≤ r + ⌊r/2⌋`.
    - Over every field: `dim_{F̄} L_{F̄} ≤ dim_F L` (`finrank_bc_le`), and Lemma 2.1 (`ncrk_bc_eq`) carries the
      bounds to `ncrk_F(L)`.

25. **Lemma 2.1 for every field extension** (`AnyExt.lean`). `AnyField.lean` gives `ncrk_K(L_K) ≤ ncrk_F(L)`
    for every extension and the reverse inequality for algebraic ones. For an arbitrary extension `K/F`:
    - Fix a basis `B = (B_l)` of `L`. A minimal compression `(U, Y)` of `L_K`, with `a = dim U` and
      `b = dim Y`, gives a solution in `K` of `compSys a b B` (`exists_zero_compSys`): bases `uᵢ` of `U` and
      `y_k` of `Y`, the coefficients of `B_l uᵢ` in the `y_k`, and a left inverse `V` of `U`
      (`LinearMap.exists_leftInverse_of_injective`).
    - The ideal generated by `compSys a b B` is proper, since its members vanish at that point. By Hilbert's
      Nullstellensatz (`MvPolynomial.vanishingIdeal_zeroLocus_eq_radical`, which allows any algebraically
      closed `F`-algebra as the field of points) it has a zero in `F̄` (`exists_zero_algebraicClosure`).
    - A zero in an extension `E` gives a compression of `L_E` of size at most `b + (n − a)`
      (`ncrk_bc_le_of_zero`): `V U = I_a` makes the `uᵢ` linearly independent, and span induction over the
      generators of `L_E` and of `span uᵢ` shows that `L_E` maps `span uᵢ` into `span y_k`.
    - Hence `ncrk_F(L) ≤ ncrk_{F̄}(L_{F̄}) ≤ ncrk_K(L_K)`, the first step by `ncrk_le_ncrk_bc`.
26. **`M(r)` and `Δ(r)` over all fields** (`AllFields.lean`).
    - `ncrkVals r` is bounded by `2r` (`ncrk_F(L) ≤ H₁₂(r) ≤ 2r`, from the `_anyField` form) and nonempty
      (`Mat_r(ℚ)`, with `crk_bc_top`). So its supremum `Mall r` is attained (`Nat.sSup_mem`), and every
      lower bound on `Δ(r)` of Theorem 1.2 (1)–(3) follows from the `_anyField` form for a space at which `M(r)`
      is attained.
    - `r ≤ M(r)` comes from `Mat_r(ℚ)` (`ncrk_top`). Monotonicity uses `L ⊕ Mat_1(F)` for a space `L` at which
      `M(r)` is attained: base change commutes with the direct sum (`bc_dsum`), so `crk` over `F̄` is `r + 1`
      (`crk_dsum`), and a compression `(U, Y)` of `L₁ ⊕ L₂` restricts to the compression
      `({u : (u, 0) ∈ U}, π₁ Y)` of `L₁`, which is not larger (`ncrk_le_ncrk_dsum`).
    - The exact table for `Mall`: the witnesses of `thm12_1_lower` (direct sums of `Mat_1`, `Alt₃` and `X(2, 5)`)
      keep their commutative rank under every base change, since the base change of `Alt₃` or `X(2, 5)` over `F`
      is the same space over the extension (`bc_altSp`, `bc_xSp`) and base change commutes with direct sums
      (`fullAll_table`). With `Mall ≤ H₁₂` and `H12_eq_Mtable` this gives `Mall r = Mtable r` for `r ≤ 8`.
    - The limit `Δ(r)/log r → ∞` is derived as `defect_div_log_tendsto` is, from the bound with `K = 2`.
      `defectAnyField F r ≥ Δ(r)` gives the limit over each single field.
    - The `δ_M` bounds are the abstract results with `M = Mall`: their inputs `M` monotone, `M ≤ H₁₂`,
      `M(t) ≤ 2t` and the bounds of Theorem 1.2 (2)–(3) on `2t − M(t)` are proved here.
    - The first assertion of Theorem 1.2 (2) and Lemma 4.2 are not stated for `defectAll`; the bounds that the
      paper derives from them are.
    - In `ncrkVals`, fields and index types range over `Type`. The theorems whose field enters `ncrkVals`,
      `defectAnyField` or `FullAll` take it in `Type`; the base-change tools of the module (`crk_bc_top`,
      `ncrk_le_ncrk_dsum`, `map_bc_le`, `bc_dsum`, `crk_bc_dsum`, `ncrk_le_two_mul_crk_bc`, `bc_span_range`,
      `altM_map`, `bc_altSp`, `xM_map`, `bc_xSp`) and the `_anyField` forms allow any universe.

## Differences from the paper

1. **`δ_M` bounds.** All except `deltaM_superlog` assume `M ≤ H₁₂` (Theorem 1.2 (1)), while the paper's
   proof uses `M ≤ H`. `H₁₂ ≤ H`, so this hypothesis is stronger. It adds the case `r = 12` of
   Proposition 3.5 to the inputs (proved from the classification by `ncrkBound_twelve`). `deltaM_superlog`
   assumes only `M(t) ≤ 2t`.
2. **Lemma 4.2 and Theorem 1.2 (2).**
   - In the abstract-`Δ` result `defect_superlog`, Lemma 4.2 enters through its conclusion in the form
     `r ≥ 16 r₀` (`Bootstrap`). It follows from Lemma 4.2 together with `Δ(t) ≤ t`: this gives
     `D ≤ Δ(r₀) ≤ r₀`, hence `8 r₀ + 4D + 9η ≤ 16 r₀`. For matrix spaces over an infinite field, Lemma 4.2
     is proved (`spaceBound_bootstrap`), and `ncrk_superlog` takes only the base cases.
   - In the abstract-`Δ` results (`defect_ge_log`, `defect_superlog`, ...) the first assertion of
     Theorem 1.2 (2) (`R_next`) is an input. For matrix spaces over an infinite field it is proved
     (`spaceBound_step`).
3. **One field.**
   - Matrix-space statements are over one field `K`, and `crk` is the largest rank over `K`, except the
     statements of `AnyField.lean`, `SliceRank.lean`, `DimBounds.lean`, `AnyExt.lean` and `AllFields.lean`:
     Lemma 2.1, `genRank_eq_crk` and `finrank_bc_le` relate a space over `F` to its base change to an extension
     `K`, the `_anyField` forms take a matrix space over any field `F` and its commutative rank over `F̄`, the
     slice-rank bounds take a tensor over any field `F` and `r = max_{x ∈ F̄^a} rank M(x)`, `ncrk_bc_eq_any`
     relates a space over `F` to its base change to any extension, and the statements of `AllFields.lean` range
     over all fields `F` in `Type`, with the commutative rank over `F̄`.
   - `thm12_1_lower` takes `crk` over the field of the witnesses itself. Over an algebraically closed field
     this is the paper's lower bound for `M(r)`.
   - Lemma 3.1, Lemma 4.1, Lemma 4.2, Proposition 3.3, Lemma 3.4, Proposition 3.5, the normal form
     consequences (`blockStep`, `spaceBound_one`), the matrix-space forms of Theorem 1.2 (1)–(3) and
     Theorem 1.4 (1)–(2) (except the `_anyField` forms) assume `K` infinite.
   - The paper's `α_F(m)` (a supremum of ratios) is not defined here. Its values `α_F(1) = α_F(2) = 1` and the
     bound `α_F(3) ≤ 3/2` are the content of `ncrk_eq_crk_of_finrank_le_two_anyField` and
     `ncrk_le_of_finrank_le_three_anyField`.
   - The base cases of Theorem 1.2 (1) are results of the paper (and, for `r = 4`, of the earlier paper) for
     algebraically closed `K`. Here they are proved over every infinite field (`ncrkBound_*_final`), together
     with the consequence of the classification that they use.
   - The paper's `crk`, `ncrk` and `M(r)` are taken over the algebraic closure. So `SpaceBound K D r₀` for
     every algebraically closed `K` is the paper's hypothesis "`Δ(t) ≥ D` for `t ≥ r₀`", and `spaceBound_step`
     and `spaceBound_bootstrap`, applied at each algebraically closed field, are the paper's first assertion
     of Theorem 1.2 (2) and Lemma 4.2. Likewise
     `ncrk_log_bound_all` and `ncrk_superlog` at `K = F̄` give the displayed bounds for `ncrk(L)` once `L` is
     extended to `F̄`.
   - That extension is `bc (AlgebraicClosure F) L`. The identity `ncrk_F(L) = ncrk(L)` of Lemma 2.1 is
     `ncrk_bc_eq`, and the `_anyField` forms state the bounds of Theorem 1.2 (1)–(3) for matrix spaces over
     every field `F`, with `crk` and the bounds as in the paper. The identity `PR_F(L) = ncrk_F(L)` is not formalized.
   - The paper's `M(r)` ranges over all fields. The `_anyField` forms bound `ncrk_F(L)` for every field `F`
     and every `L` with `crk(L) = r`, the commutative rank being taken over `F̄` as in the paper. `Mall`
     (`AllFields.lean`) is this `M(r)`, with fields and index types in `Type`.
4. **Theorem 1.2 (4).** The paper states `SR_F(T) ≤ 2r − Δ(r)`, with `Δ(r) = 2r − M(r)` and `M(r)` the
   largest `ncrk` over all fields. This form is `sliceRank_le_two_mul_sub_defectAll` (`AllFields.lean`). The
   bounds of Theorem 1.2 (4) that follow from it (`H₁₂(r)`, `2r − 3` for `r ≥ 7`, the logarithmic bound
   and the bound through `c_K`) are also stated directly, together with the forms for `r ≥ T_{K+4}` and through
   `log₂*`. Its content for one tensor, `SR_F(T) ≤ ncrk_F(M) = ncrk(M)` with `crk(M) = r`, is
   `sliceRank_le_ncrk` together with `ncrk_bc_eq` and `genRank_eq_crk`.
5. **Abstract `Δ` and `M`.**
   - Theorem 1.2 (2)–(3) and the `δ_M` bounds are proved for any functions `Δ`, `M` with the listed
     properties.
   - The paper's `Δ(r) = 2r − M(r)`, where `M(r)` is the largest `ncrk` of a space of commutative rank `r`.
   - The facts about the true `M` used as inputs are:
     - monotonicity (the paper shows `M` is strictly increasing);
     - `t ≤ M(t)`, i.e. `Δ(t) ≤ t`, from the scalar spaces;
     - the bounds of Theorem 1.2 listed in the table.
   - For the paper's `M` (`Mall`) these inputs are proved, so the `δ_M` bounds hold for it (`deltaMall_*`), and
     Theorem 1.2 (1)–(3) for the paper's `Δ` are `three_le_defectAll`, `defectAll_log`, `defectAll_superlog`
     and their consequences.

6. **The classification of spaces of commutative rank at most 2.** The intermediate theorems take it as the
   named input `Alt3Classification K`: every matrix space `X` over `K` with `crk X = 2` and `ncrk X = 3` is of
   type `Alt3Type`. That is, there are:
   - `ι` and `π` of rank 3;
   - linear forms `u, s, t`, linearly independent on `X`,

   with `A = ι · Alt₃(u(A), s(A), t(A)) · π` for every `A ∈ X`. This is equivalent to "`X` is
   `GL × GL`-equivalent to the full space `Alt₃` in a `3 × 3` block".
   - `Alt3Classification K` is the "only if" direction of the statement the paper derives from the cited
     classification.
   - It is proved over every infinite field (`alt3Classification`, note 20); the paper uses it over the
     algebraic closure.
   - The full space `Alt₃` satisfies `Alt3Type` (`alt3Type_full`).
   - `ncrkBound_five` uses it in all three of its cases (for both blocks in case `(2, 2)`, and for the block of
     commutative rank 2 in cases `(2, 3)` and `(3, 2)`); `ncrkBound_four` uses it for both blocks;
     `ncrkBound_twelve` uses it at the two places where the paper concludes that a space is `Alt₃`
     (in `level2_kerR` and `level2_comp`); `lemma34` uses it once, for `R(L)` when `ncrk R = 3`;
     `ncrkBound_eight` uses it only through Lemma 3.4.

## Relation to the companion formalization

- The definitions in `PaperIII/Defs.lean` match the companion definitions (namespace `TensorRanksII`)
  word for word, so the two transfer by unfolding.
- The block step, the normal form and `ncrk ≤ 2r − s₂(r)` are proved in this package over infinite fields.
  The package does not depend on the companion formalization.

## Not formalized

- **Finite fields, intermediate results.** Lemma 3.1, Lemma 4.1, Lemma 4.2, Proposition 3.3, Lemma 3.4,
  Proposition 3.5, the bound `M(4) ≤ 6` and the block step are proved over infinite fields only. Over a
  finite field `F` they are not needed for the bounds of Theorem 1.2 (1)–(4) and Theorem 1.4 (1)–(2): those
  are obtained over `F̄` and carried to `F` by Lemma 2.1 (the `_anyField` forms, and for slice rank
  `SliceRank.lean`).
- **Theorem 1.2 (2) and Lemma 2.1:** the identity `PR_F(L) = ncrk_F(L)` (cited by the paper; partition
  rank is not defined here). The identity `ncrk_F(L) = ncrk(L)` is formalized (`ncrk_bc_eq`).
- **Elsewhere in the paper:** Theorem 1.3 (1), the partition-rank bound of Theorem 1.3 (2)
  (`PR_F(M) ≤ 4r − δ_M(r)`, resp. `2^d r − d δ_M(r)`), the exactness statement of Theorem 1.4 (2) (that
  `⌊3r/2⌋` is attained, hence `α_F(3) = 3/2`), and Theorem 1.4 (3)–(4) (the column-span inequality,
  `α_F(4) ≤ 5/3`, the bounds on `α_F(m)` for `m ≥ 4`, and `ncrk ≤ 9` for `dim L ≤ 4`, `crk L = 6`).

Theorem 1.1, Lemma 2.1 (including `PR_F(L) = ncrk_F(L)`), Theorem 1.3 (1) and the exactness in
Theorem 1.4 (2) are formalized in a separate package. This package proves the compression part of Lemma 2.1
itself, with its own definitions, so that it stays standalone.

## Build

Clean from-scratch build of 41 modules: 40 under `PaperIII/` and `AxiomsCheck/PaperIIIAxioms.lean`.
All compile without error and with no compiler messages, apart from the `#print axioms` output (`logs/`).
