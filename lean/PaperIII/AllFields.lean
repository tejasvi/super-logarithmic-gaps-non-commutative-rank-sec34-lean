module

public import PaperIII.SliceRank
public import PaperIII.TableLowerA
public import PaperIII.DeltaMTwo
public import PaperIII.ExactTable

/-!
# Paper III: `M(r)` and `Δ(r)` over all fields

The paper sets `M(r) := max_{crk(L) = r} ncrk(L)` "over all fields and matrix formats", and `Δ(r) := 2r − M(r)`.
This module defines both. Here `ncrk` is the minimal compression size of the record (`Defs.lean`), taken over the
field of definition, and the commutative rank is taken over the algebraic closure, as in the paper. By Lemma 2.1
(`ncrk_bc_eq`), `ncrk_F(L)` equals the minimal compression size of `L_{F̄}`. Fields and index types range over
`Type`. The paper defines `Δ(r)` for `r ≥ 1`; here `Δ(0) = 0`.

* `Mall r` — `M(r)`: the largest `ncrk_F(L)` over all fields `F` and all matrix spaces `L` over `F` with
  `crk(L_{F̄}) = r`. It is attained (`exists_ncrk_eq_Mall`), `M(0) = 0` (`Mall_zero`),
  `r ≤ M(r) ≤ H₁₂(r) ≤ 2r` (`le_Mall`, `Mall_le_H12`, `Mall_le_two_mul`), and `M` is monotone (`Mall_mono`).
* `defectAll r` — `Δ(r) = 2r − M(r)`, so `ncrk_F(L) ≤ 2r − Δ(r)` over every field `F` in `Type`
  (`ncrk_le_two_mul_sub_defectAll`) and `Δ(r) ≤ r` (`defectAll_le_self`).
* The exact table for this `M`: `M(r) = Mtable r` for `r ≤ 8` (`Mall_eq_Mtable`), attained over every field `F`
  in `Type` (`exists_eq_Mall_of_fin_nine`), and `Δ(6) = 2` (`defectAll_six`), so the threshold `r = 7` of
  `Δ(r) ≥ 3` is exact. The witnesses of `thm12_1_lower` keep their commutative rank under every base change
  (`bc_altSp`, `bc_xSp`; `FullAll`, for extensions in `Type`).
* The bounds of Theorem 1.2 (1)–(3) for `Δ`: `three_le_defectAll`, `defectAll_log`, `defectAll_superlog`,
  `defectAll_superlog_tower`, `defectAll_logstar`; and the limit `Δ(r)/log r → ∞`
  (`defectAll_div_log_tendsto`).
* `defectAnyField F r` — the least defect `2r − ncrk_F(L)` over the matrix spaces `L` over one field `F`, finite or
  infinite, with `crk(L_{F̄}) = r`. Since `Δ(r) ≤ defectAnyField F r`, the limit holds for it over every field
  `F` in `Type` (`defectAnyField_div_log_tendsto`).
* Theorem 1.2 (4) in the paper's form: `SR_F(T) ≤ 2r − Δ(r)`, with `r = max_{x ∈ F̄^a} rank M(x)`
  (`sliceRank_le_two_mul_sub_defectAll`), and `2r − Δ(r) ≤ min(H₁₂(r), 2r − ⌊(log₂ r)/3⌋ − 1 − 1_{r ≥ 7})`
  for `r ≥ 1` (`two_mul_sub_defectAll_le_min`).
* The lower bounds of Theorem 1.3 (2) on `δ_M` for the paper's `M`: `deltaMall_ge_s2`, `deltaMall_eight`,
  `deltaMall_pow`, `deltaMall_ge_log`, `deltaMall_superlog`.
* Tools: `crk_bc_top` (`crk` of the base change of `Mat_t(F)` is `t`); `bc_dsum` (base change commutes with
  direct sums); `ncrk_le_ncrk_dsum` (a compression of `L₁ ⊕ L₂` restricts to one of `L₁`); `bc_span_range` (the
  base change of a span is the span of the base changes).
-/

@[expose] public section

namespace PaperIII

open Module Matrix Filter Real TableLower

section Top

variable (F : Type*) [Field F] (K : Type*) [Field K] [Algebra F K]

/-- The base change of the full matrix space `Mat_t(F)` to any extension `K` has commutative rank `t`. -/
theorem crk_bc_top (t : ℕ) : crk (bc K (⊤ : Submodule F (Matrix (Fin t) (Fin t) F))) = t := by
  apply le_antisymm
  · refine crk_le_of (fun A _ => ?_)
    simpa using A.rank_le_card_width
  · have h1 : (1 : Matrix (Fin t) (Fin t) F).map (algebraMap F K) ∈
        bc K (⊤ : Submodule F (Matrix (Fin t) (Fin t) F)) := map_mem_bc K Submodule.mem_top
    rw [Matrix.map_one _ (map_zero _) (map_one _)] at h1
    have h2 := rank_le_crk _ h1
    rwa [Matrix.rank_one, Fintype.card_fin] at h2

end Top

section DirSum

variable {K : Type*} [Field K] {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]

/-- `ncrk L₁ ≤ ncrk (L₁ ⊕ L₂)`: a compression `(U, Y)` of the direct sum restricts to the compression
`({u : (u, 0) ∈ U}, π₁ Y)` of `L₁`, which is not larger. -/
theorem ncrk_le_ncrk_dsum (L₁ : Submodule K (Matrix m₁ n₁ K)) (L₂ : Submodule K (Matrix m₂ n₂ K)) :
    ncrk L₁ ≤ ncrk (dsum L₁ L₂) := by
  obtain ⟨U, Y, hc, hv⟩ := exists_comp_ncrk (dsum L₁ L₂)
  obtain ⟨U₁, hU₁⟩ : ∃ U₁ : Submodule K (n₁ → K), U₁ = U.comap (inclL n₁ n₂) := ⟨_, rfl⟩
  obtain ⟨Y₁, hY₁⟩ : ∃ Y₁ : Submodule K (m₁ → K), Y₁ = Y.map (projL m₁ m₂) := ⟨_, rfl⟩
  have hc₁ : IsCompression L₁ U₁ Y₁ := by
    intro A hA u hu
    rw [hU₁, Submodule.mem_comap] at hu
    have h := hc _ (fromBlocks_mem_dsum hA L₂.zero_mem) _ hu
    rw [hY₁, Submodule.mem_map]
    refine ⟨_, h, ?_⟩
    rw [blk1_mulVec]
    rfl
  have h1 := ncrk_le_of_comp hc₁
  have h2 : finrank K Y₁ ≤ finrank K Y := by
    rw [hY₁]
    exact Submodule.finrank_map_le _ _
  have hinj : Function.Injective (inclL n₁ n₂ : (n₁ → K) →ₗ[K] (n₁ ⊕ n₂ → K)) := by
    intro u v huv
    funext i
    simpa [inclL] using congrFun huv (Sum.inl i)
  have hR : finrank K (LinearMap.range (inclL n₁ n₂ : (n₁ → K) →ₗ[K] (n₁ ⊕ n₂ → K))) =
      Fintype.card n₁ := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U
    (LinearMap.range (inclL n₁ n₂ : (n₁ → K) →ₗ[K] (n₁ ⊕ n₂ → K)))
  have hsup := finrank_le_card' (U ⊔ LinearMap.range (inclL n₁ n₂ : (n₁ → K) →ₗ[K] (n₁ ⊕ n₂ → K)))
  have hinf : finrank K ↥(U ⊓ LinearMap.range (inclL n₁ n₂ : (n₁ → K) →ₗ[K] (n₁ ⊕ n₂ → K))) ≤
      finrank K U₁ := by
    have e : U ⊓ LinearMap.range (inclL n₁ n₂ : (n₁ → K) →ₗ[K] (n₁ ⊕ n₂ → K)) =
        U₁.map (inclL n₁ n₂) := by
      rw [hU₁, Submodule.map_comap_eq, inf_comm]
    rw [e]
    exact Submodule.finrank_map_le _ _
  have h4 := finrank_le_card' U₁
  have h5 := finrank_le_card' U
  rw [Fintype.card_sum] at hv hsup h5
  omega

/-- A `K`-linear map that sends the base change of every member of `L` into `N` sends `L_K` into `N`. -/
theorem map_bc_le {F : Type*} [Field F] [Algebra F K] {p q : Type} {V : Type*} [AddCommGroup V] [Module K V]
    (f : Matrix p q K →ₗ[K] V) (L : Submodule F (Matrix p q F)) (N : Submodule K V)
    (h : ∀ A ∈ L, f (A.map (algebraMap F K)) ∈ N) : (bc K L).map f ≤ N := by
  unfold bc
  rw [Submodule.map_span_le]
  rintro _ ⟨A, hA, rfl⟩
  exact h A hA

variable {F : Type*} [Field F] [Algebra F K] {p₁ q₁ p₂ q₂ : Type} [Fintype p₁] [Fintype q₁] [Fintype p₂]
  [Fintype q₂]

omit [Fintype p₁] [Fintype q₁] [Fintype p₂] [Fintype q₂] in
/-- Base change commutes with direct sums: `(L₁ ⊕ L₂)_K = (L₁)_K ⊕ (L₂)_K`. -/
theorem bc_dsum (L₁ : Submodule F (Matrix p₁ q₁ F)) (L₂ : Submodule F (Matrix p₂ q₂ F)) :
    bc K (dsum L₁ L₂) = dsum (bc K L₁) (bc K L₂) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨Z, hZ, rfl⟩
    obtain ⟨⟨X, Y⟩, ⟨hX, hY⟩, rfl⟩ := hZ
    show (fromBlocks X 0 0 Y).map (algebraMap F K) ∈ _
    rw [Matrix.fromBlocks_map]
    simpa using fromBlocks_mem_dsum (map_mem_bc K hX) (map_mem_bc K hY)
  · rintro _ ⟨⟨X, Y⟩, ⟨hX, hY⟩, rfl⟩
    have hl : (bc K L₁).map ((blkLin p₁ q₁ p₂ q₂).comp (LinearMap.inl K _ _)) ≤ bc K (dsum L₁ L₂) := by
      refine map_bc_le _ _ _ (fun A hA => ?_)
      have h := map_mem_bc K (fromBlocks_mem_dsum (L₂ := L₂) hA L₂.zero_mem)
      rw [Matrix.fromBlocks_map] at h
      simpa [blkLin] using h
    have hr : (bc K L₂).map ((blkLin p₁ q₁ p₂ q₂).comp (LinearMap.inr K _ _)) ≤ bc K (dsum L₁ L₂) := by
      refine map_bc_le _ _ _ (fun A hA => ?_)
      have h := map_mem_bc K (fromBlocks_mem_dsum (L₁ := L₁) L₁.zero_mem hA)
      rw [Matrix.fromBlocks_map] at h
      simpa [blkLin] using h
    have e : blkLin p₁ q₁ p₂ q₂ (X, Y) = (blkLin p₁ q₁ p₂ q₂).comp (LinearMap.inl K _ _) X +
        (blkLin p₁ q₁ p₂ q₂).comp (LinearMap.inr K _ _) Y := by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← map_add]
      simp
    rw [e]
    exact Submodule.add_mem _ (hl ⟨X, hX, rfl⟩) (hr ⟨Y, hY, rfl⟩)

/-- `crk((L₁ ⊕ L₂)_K) = crk((L₁)_K) + crk((L₂)_K)`. -/
theorem crk_bc_dsum (L₁ : Submodule F (Matrix p₁ q₁ F)) (L₂ : Submodule F (Matrix p₂ q₂ F)) :
    crk (bc K (dsum L₁ L₂)) = crk (bc K L₁) + crk (bc K L₂) := by
  rw [bc_dsum, crk_dsum]

end DirSum

section Sets

/-- The values `ncrk_F(L)` of the matrix spaces `L` over a field `F` with `crk(L_{F̄}) = r`, over all fields `F`
in `Type`. -/
def ncrkVals (r : ℕ) : Set ℕ :=
  {k | ∃ (F : Type) (_ : Field F) (p q : Type) (_ : Fintype p) (_ : Fintype q) (_ : DecidableEq p)
    (_ : DecidableEq q) (L : Submodule F (Matrix p q F)), crk (bc (AlgebraicClosure F) L) = r ∧ ncrk L = k}

/-- `M(r)`: the largest `ncrk_F(L)` over all fields `F` and all matrix spaces `L` over `F` with
`crk(L_{F̄}) = r`. -/
noncomputable def Mall (r : ℕ) : ℕ := sSup (ncrkVals r)

/-- `Δ(r) = 2r − M(r)`. -/
noncomputable def defectAll (r : ℕ) : ℕ := 2 * r - Mall r

end Sets

section Bounds

/-- `ncrk_F(L) ≤ 2 crk(L_{F̄})` over every field. -/
theorem ncrk_le_two_mul_crk_bc {F : Type*} [Field F] {p q : Type} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] (L : Submodule F (Matrix p q F)) : ncrk L ≤ 2 * crk (bc (AlgebraicClosure F) L) :=
  (ncrk_le_H12_anyField F L).trans ((Nat.le_add_right _ _).trans (H12_add_s2_le _))

variable {F : Type} [Field F] {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

theorem ncrk_mem_ncrkVals (L : Submodule F (Matrix p q F)) :
    ncrk L ∈ ncrkVals (crk (bc (AlgebraicClosure F) L)) :=
  ⟨F, inferInstance, p, q, inferInstance, inferInstance, inferInstance, inferInstance, L, rfl, rfl⟩

theorem ncrkVals_bddAbove (r : ℕ) : BddAbove (ncrkVals r) := by
  refine ⟨2 * r, ?_⟩
  rintro k ⟨F, _, p, q, _, _, _, _, L, hr, rfl⟩
  rw [← hr]
  exact ncrk_le_two_mul_crk_bc L

theorem ncrkVals_nonempty (r : ℕ) : (ncrkVals r).Nonempty := by
  have h := ncrk_mem_ncrkVals (⊤ : Submodule ℚ (Matrix (Fin r) (Fin r) ℚ))
  rw [crk_bc_top] at h
  exact ⟨_, h⟩

/-- `ncrk_F(L) ≤ M(crk(L_{F̄}))` over every field `F` in `Type`. -/
theorem ncrk_le_Mall (L : Submodule F (Matrix p q F)) : ncrk L ≤ Mall (crk (bc (AlgebraicClosure F) L)) :=
  le_csSup (ncrkVals_bddAbove _) (ncrk_mem_ncrkVals L)

theorem Mall_mem (r : ℕ) : Mall r ∈ ncrkVals r :=
  Nat.sSup_mem (ncrkVals_nonempty r) (ncrkVals_bddAbove r)

/-- `M(r)` is attained: some matrix space `L` over some field `F` has `crk(L_{F̄}) = r` and `ncrk_F(L) = M(r)`. -/
theorem exists_ncrk_eq_Mall (r : ℕ) :
    ∃ (F : Type) (_ : Field F) (p q : Type) (_ : Fintype p) (_ : Fintype q) (_ : DecidableEq p)
      (_ : DecidableEq q) (L : Submodule F (Matrix p q F)),
      crk (bc (AlgebraicClosure F) L) = r ∧ ncrk L = Mall r :=
  Mall_mem r

theorem Mall_le_two_mul (r : ℕ) : Mall r ≤ 2 * r := by
  obtain ⟨F, _, p, q, _, _, _, _, L, hr, hk⟩ := Mall_mem r
  subst hr
  rw [← hk]
  exact ncrk_le_two_mul_crk_bc L

/-- `M ≤ H₁₂`. -/
theorem Mall_le_H12 (r : ℕ) : Mall r ≤ H12 r := by
  obtain ⟨F, _, p, q, _, _, _, _, L, hr, hk⟩ := Mall_mem r
  subst hr
  rw [← hk]
  exact ncrk_le_H12_anyField F L

theorem Mall_zero : Mall 0 = 0 := Nat.le_zero.mp ((Mall_le_H12 0).trans H12_zero.le)

/-- `r ≤ M(r)`, from `Mat_r(ℚ)`. -/
theorem le_Mall (r : ℕ) : r ≤ Mall r := by
  have h := ncrk_le_Mall (⊤ : Submodule ℚ (Matrix (Fin r) (Fin r) ℚ))
  rwa [crk_bc_top, ncrk_top] at h

theorem defectAll_le_self (r : ℕ) : defectAll r ≤ r := by
  have := le_Mall r
  unfold defectAll
  omega

theorem Mall_add_defectAll (r : ℕ) : Mall r + defectAll r = 2 * r := by
  have := Mall_le_two_mul r
  unfold defectAll
  omega

theorem two_mul_sub_defectAll (r : ℕ) : 2 * r - defectAll r = Mall r := by
  have := Mall_le_two_mul r
  unfold defectAll
  omega

/-- `ncrk_F(L) ≤ 2r − Δ(r)` over every field `F` in `Type`, with `r = crk(L_{F̄})`. -/
theorem ncrk_le_two_mul_sub_defectAll (L : Submodule F (Matrix p q F)) :
    ncrk L ≤ 2 * crk (bc (AlgebraicClosure F) L) - defectAll (crk (bc (AlgebraicClosure F) L)) := by
  rw [two_mul_sub_defectAll]
  exact ncrk_le_Mall L

/-- `M` is monotone: `L ⊕ Mat_1(F)` has `crk = r + 1` over `F̄` and `ncrk ≥ ncrk L`. -/
theorem Mall_le_succ (r : ℕ) : Mall r ≤ Mall (r + 1) := by
  obtain ⟨F, _, p, q, _, _, _, _, L, hr, hk⟩ := Mall_mem r
  have h1 : crk (bc (AlgebraicClosure F) (dsum L (⊤ : Submodule F (Matrix (Fin 1) (Fin 1) F)))) = r + 1 := by
    rw [crk_bc_dsum, crk_bc_top, hr]
  have h2 := ncrk_le_Mall (dsum L (⊤ : Submodule F (Matrix (Fin 1) (Fin 1) F)))
  rw [h1] at h2
  have h3 := ncrk_le_ncrk_dsum L (⊤ : Submodule F (Matrix (Fin 1) (Fin 1) F))
  omega

theorem Mall_mono : Monotone Mall := monotone_nat_of_le_succ Mall_le_succ

end Bounds

section Table

/-- The base change of the span of a family of matrices is the span of their base changes. -/
theorem bc_span_range {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K] {m n ι : Type}
    (g : ι → Matrix m n F) :
    bc K (Submodule.span F (Set.range g)) =
      Submodule.span K (Set.range fun v => (g v).map (algebraMap F K)) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨A, hA, rfl⟩
    have hA' : A ∈ Submodule.span F (Set.range g) := hA
    clear hA
    show A.map (algebraMap F K) ∈ _
    induction hA' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      exact Submodule.subset_span ⟨v, rfl⟩
    | zero =>
      rw [Matrix.map_zero _ (map_zero _)]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [Matrix.map_add _ (map_add _)]
      exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [Matrix.map_smulₛₗ _ (algebraMap F K) c (fun a => by rw [smul_eq_mul, smul_eq_mul, map_mul])]
      exact Submodule.smul_mem _ _ hx
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, rfl⟩
    exact map_mem_bc K (Submodule.subset_span ⟨v, rfl⟩)

variable {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K]

theorem altM_map (v : Fin 3) : (altM F v).map (algebraMap F K) = altM K v := by
  ext x y
  simp [altM]

/-- The base change of `Alt₃` over `F` is `Alt₃` over `K`. -/
theorem bc_altSp : bc K (altSp F) = altSp K := by
  unfold altSp
  rw [bc_span_range]
  simp only [altM_map]

theorem xM_map (v : Fin (2 * 2 + 1)) : (xM F v).map (algebraMap F K) = xM K v := by
  ext T S
  simp [xM]

/-- The base change of `X(2, 5)` over `F` is `X(2, 5)` over `K`. -/
theorem bc_xSp : bc K (xSp F) = xSp K := by
  unfold xSp
  rw [bc_span_range]
  simp only [xM_map]

end Table

section TableAll

/-- A matrix space over `F` with `w` columns and `ncrk = w` whose commutative rank is `r` after every base
change to a field in `Type`. -/
def FullAll (F : Type) [Field F] (r w : ℕ) : Prop :=
  ∃ (p q : Type) (_ : Fintype p) (_ : Fintype q) (_ : DecidableEq p) (_ : DecidableEq q)
    (L : Submodule F (Matrix p q F)),
    (∀ (K : Type) [Field K] [Algebra F K], crk (bc K L) = r) ∧ ncrk L = w ∧ Fintype.card q = w

variable (F : Type) [Field F]

theorem FullAll.add {F : Type} [Field F] {r₁ w₁ r₂ w₂ : ℕ} (h₁ : FullAll F r₁ w₁) (h₂ : FullAll F r₂ w₂) :
    FullAll F (r₁ + r₂) (w₁ + w₂) := by
  obtain ⟨p₁, q₁, _, _, _, _, L₁, hr₁, hn₁, hc₁⟩ := h₁
  obtain ⟨p₂, q₂, _, _, _, _, L₂, hr₂, hn₂, hc₂⟩ := h₂
  refine ⟨p₁ ⊕ p₂, q₁ ⊕ q₂, inferInstance, inferInstance, inferInstance, inferInstance, dsum L₁ L₂,
    fun K _ _ => ?_, ?_, ?_⟩
  · rw [crk_bc_dsum, hr₁ K, hr₂ K]
  · rw [full_dsum (hn₁.trans hc₁.symm) (hn₂.trans hc₂.symm), Fintype.card_sum, hc₁, hc₂]
  · rw [Fintype.card_sum, hc₁, hc₂]

theorem fullAll_zero : FullAll F 0 0 :=
  ⟨Fin 0, Fin 0, inferInstance, inferInstance, inferInstance, inferInstance, ⊤,
    fun K _ _ => crk_bc_top F K 0, ncrk_top 0, Fintype.card_fin 0⟩

theorem fullAll_one : FullAll F 1 1 :=
  ⟨Fin 1, Fin 1, inferInstance, inferInstance, inferInstance, inferInstance, ⊤,
    fun K _ _ => crk_bc_top F K 1, ncrk_top 1, Fintype.card_fin 1⟩

theorem fullAll_alt : FullAll F 2 3 :=
  ⟨Fin 3, Fin 3, inferInstance, inferInstance, inferInstance, inferInstance, altSp F,
    fun K _ _ => by rw [bc_altSp, crk_altSp], ncrk_altSp, Fintype.card_fin 3⟩

theorem fullAll_X : FullAll F 6 10 := by
  have h10 : Fintype.card {S : Finset (Fin (2 * 2 + 1)) // S.card = 2} = 10 := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
    decide
  exact ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, xSp F,
    fun K _ _ => by rw [bc_xSp, crk_xSp], by rw [ncrk_xSp, h10], h10⟩

/-- The witnesses of `thm12_1_lower`, with their commutative rank after every base change to a field in `Type`. -/
theorem fullAll_table (r : Fin 9) : FullAll F r (Mtable r) := by
  fin_cases r
  · exact fullAll_zero F
  · exact fullAll_one F
  · exact fullAll_alt F
  · exact (fullAll_one F).add (fullAll_alt F)
  · exact (fullAll_alt F).add (fullAll_alt F)
  · exact (fullAll_one F).add ((fullAll_alt F).add (fullAll_alt F))
  · exact fullAll_X F
  · exact (fullAll_one F).add (fullAll_X F)
  · exact (fullAll_alt F).add (fullAll_X F)

theorem le_Mall_of_fullAll {r w : ℕ} (h : FullAll F r w) : w ≤ Mall r := by
  obtain ⟨p, q, _, _, _, _, L, hr, hn, -⟩ := h
  have h1 := ncrk_le_Mall L
  rwa [hr (AlgebraicClosure F), hn] at h1

/-- **Theorem 1.2 (1), the exact table, for the paper's `M`:** `M(r) = Mtable r` for `r ≤ 8`. -/
theorem Mall_eq_Mtable (r : Fin 9) : Mall r = Mtable r :=
  le_antisymm ((Mall_le_H12 r).trans (H12_eq_Mtable r).le) (le_Mall_of_fullAll ℚ (fullAll_table ℚ r))

/-- `M(r)` is attained over every field `F` in `Type` for `r ≤ 8`: some matrix space `L` over `F` has
`crk(L_{F̄}) = r` and `ncrk_F(L) = M(r)`. -/
theorem exists_eq_Mall_of_fin_nine (r : Fin 9) :
    ∃ (p q : Type) (_ : Fintype p) (_ : Fintype q) (_ : DecidableEq p) (_ : DecidableEq q)
      (L : Submodule F (Matrix p q F)), crk (bc (AlgebraicClosure F) L) = r ∧ ncrk L = Mall r := by
  obtain ⟨p, q, _, _, _, _, L, hr, hn, -⟩ := fullAll_table F r
  exact ⟨p, q, inferInstance, inferInstance, inferInstance, inferInstance, L, hr _,
    by rw [hn, Mall_eq_Mtable]⟩

/-- `Δ(6) = 2`, so the threshold `r = 7` of `Δ(r) ≥ 3` (`three_le_defectAll`) is exact. -/
theorem defectAll_six : defectAll 6 = 2 := by
  have h : Mall 6 = 10 := Mall_eq_Mtable 6
  unfold defectAll
  omega

end TableAll

section Defect

/-- **Theorem 1.2 (1), `Δ(r) ≥ 3` for `r ≥ 7`**, for `Δ` over all fields. -/
theorem three_le_defectAll {r : ℕ} (hr : 7 ≤ r) : 3 ≤ defectAll r := by
  obtain ⟨F, _, p, q, _, _, _, _, L, hrL, hk⟩ := Mall_mem r
  subst hrL
  have h := ncrk_le_two_mul_sub_three_anyField F L hr
  unfold defectAll
  omega

/-- **Theorem 1.2 (2)** for `Δ` over all fields: `Δ(r) ≥ ⌊(log₂ r)/3⌋ + 1 + 1_{r ≥ 7}` for `r ≥ 1`. -/
theorem defectAll_log {r : ℕ} (hr : 1 ≤ r) :
    Nat.log 2 r / 3 + 1 + (if 7 ≤ r then 1 else 0) ≤ defectAll r := by
  obtain ⟨F, _, p, q, _, _, _, _, L, hrL, hk⟩ := Mall_mem r
  subst hrL
  have h := ncrk_log_bound_anyField F L hr
  unfold defectAll
  omega

/-- `2r − Δ(r) ≤ min(H₁₂(r), 2r − ⌊(log₂ r)/3⌋ − 1 − 1_{r ≥ 7})` for `r ≥ 1` (the second inequality of the display
of Theorem 1.2 (4)). -/
theorem two_mul_sub_defectAll_le_min {r : ℕ} (hr : 1 ≤ r) :
    2 * r - defectAll r ≤ min (H12 r) (2 * r - (Nat.log 2 r / 3 + 1 + if 7 ≤ r then 1 else 0)) := by
  rw [two_mul_sub_defectAll]
  refine le_min (Mall_le_H12 r) ?_
  have h1 := defectAll_log hr
  have h2 := Mall_add_defectAll r
  omega

/-- **Theorem 1.2 (3), main display**, for `Δ` over all fields: `Δ(r) ≥ c_κ ∏_{j=1}^{κ} log₂^{(j)} r` for
`r ≥ R_κ`. -/
theorem defectAll_superlog (κ : ℕ) (hκ : 1 ≤ κ) {r : ℕ} (hr : Rseq κ ≤ r) :
    cK κ * ∏ j ∈ Finset.range κ, ilog (j + 1) (r : ℝ) ≤ defectAll r := by
  obtain ⟨F, _, p, q, _, _, _, _, L, hrL, hk⟩ := Mall_mem r
  subst hrL
  have h := ncrk_superlog_anyField F κ hκ L hr
  unfold defectAll
  rw [← hk]
  exact h

/-- **Theorem 1.2 (3), every `r ≥ T_{κ+4}`**, for `Δ` over all fields. -/
theorem defectAll_superlog_tower (κ : ℕ) (hκ : 1 ≤ κ) {r : ℕ} (hr : tower (κ + 4) ≤ r) :
    cK κ * ∏ j ∈ Finset.range κ, ilog (j + 1) (r : ℝ) ≤ defectAll r :=
  defectAll_superlog κ hκ (by have := Rseq_add_le_tower κ hκ; omega)

/-- **Theorem 1.2 (3), the bound through `log₂*`**, for `Δ` over all fields: for `r > T_5`, `m = log₂* r ≥ 6`,
`Δ(r) ≥ (1/3)·48^{−(m−6)} ∏_{j=1}^{m−5} log₂^{(j)} r`, and every factor `log₂^{(j)}(r)/48` (`1 ≤ j ≤ m − 5`)
exceeds `1365`. -/
theorem defectAll_logstar {r : ℕ} (hr : tower 5 < r) :
    6 ≤ logstar r ∧
    (1 / 3 / 48 ^ (logstar r - 6) : ℝ) * ∏ j ∈ Finset.range (logstar r - 5), ilog (j + 1) (r : ℝ) ≤
      defectAll r ∧
    ∀ j, 1 ≤ j → j ≤ logstar r - 5 → (1365 : ℝ) < ilog j (r : ℝ) / 48 := by
  obtain ⟨F, _, p, q, _, _, _, _, L, hrL, hk⟩ := Mall_mem r
  subst hrL
  obtain ⟨h1, h2, h3⟩ := ncrk_logstar_anyField F L hr
  refine ⟨h1, ?_, h3⟩
  unfold defectAll
  rw [← hk]
  exact h2

/-- **Theorem 1.2 (3): `Δ(r)/log r → ∞`**, for `Δ` over all fields. -/
theorem defectAll_div_log_tendsto :
    Tendsto (fun r : ℕ => (defectAll r : ℝ) / Real.log r) atTop atTop := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hg : Tendsto (fun r : ℕ => cK 2 / Real.log 2 * ilog 2 (r : ℝ)) atTop atTop := by
    refine Tendsto.const_mul_atTop (div_pos (cK_pos 2) hl2) ?_
    have h1 : Tendsto (fun x : ℝ => logb 2 (logb 2 x)) atTop atTop :=
      (tendsto_logb_atTop (by norm_num)).comp (tendsto_logb_atTop (by norm_num))
    exact (h1.comp tendsto_natCast_atTop_atTop).congr fun r => rfl
  refine tendsto_atTop_mono' atTop ?_ hg
  filter_upwards [eventually_ge_atTop (Rseq 2)] with r hr
  have hb := defectAll_superlog 2 (by norm_num) hr
  have hr2 : (2 : ℝ) ≤ r := by
    have h64 := two_pow_le_Rseq 2
    have : 2 ≤ r := le_trans (le_trans (by norm_num) h64) hr
    exact_mod_cast this
  have hlogr : 0 < Real.log r := Real.log_pos (by linarith)
  rw [le_div_iff₀ hlogr]
  have hp : ∏ j ∈ Finset.range 2, ilog (j + 1) (r : ℝ) = ilog 1 (r : ℝ) * ilog 2 (r : ℝ) := by
    rw [Finset.prod_range_succ, Finset.prod_range_one]
  have e1 : ilog 1 (r : ℝ) = Real.log r / Real.log 2 := rfl
  rw [hp, e1] at hb
  calc cK 2 / Real.log 2 * ilog 2 (r : ℝ) * Real.log r
      = cK 2 * (Real.log r / Real.log 2 * ilog 2 (r : ℝ)) := by ring
    _ ≤ defectAll r := hb

end Defect

section PerField

variable (F : Type) [Field F]

/-- The least defect `2r − ncrk_F(L)` over the matrix spaces `L` over the field `F` with `crk(L_{F̄}) = r`. -/
noncomputable def defectAnyField (r : ℕ) : ℕ :=
  sInf {d | ∃ (p q : Type) (_ : Fintype p) (_ : Fintype q) (_ : DecidableEq p) (_ : DecidableEq q)
    (L : Submodule F (Matrix p q F)), crk (bc (AlgebraicClosure F) L) = r ∧ d = 2 * r - ncrk L}

/-- `Δ(r)` is at most the least defect over any one field. -/
theorem defectAll_le_defectAnyField (r : ℕ) : defectAll r ≤ defectAnyField F r := by
  apply le_csInf
  · exact ⟨_, Fin r, Fin r, inferInstance, inferInstance, inferInstance, inferInstance, ⊤,
      crk_bc_top F (AlgebraicClosure F) r, rfl⟩
  · rintro d ⟨p, q, _, _, _, _, L, hr, rfl⟩
    have h := ncrk_le_Mall L
    rw [hr] at h
    unfold defectAll
    omega

/-- **Theorem 1.2 (3), `Δ(r)/log r → ∞`, over every field `F` in `Type`**, finite or infinite: for the least
defect of the matrix spaces over `F`, with the commutative rank over `F̄`. -/
theorem defectAnyField_div_log_tendsto :
    Tendsto (fun r : ℕ => (defectAnyField F r : ℝ) / Real.log r) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ defectAll_div_log_tendsto
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hlog : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast hr)
  have h1 : (defectAll r : ℝ) ≤ defectAnyField F r := by exact_mod_cast defectAll_le_defectAnyField F r
  exact div_le_div_of_nonneg_right h1 hlog

end PerField

section Slice

variable {F : Type} [Field F] {a b c : Type} [Fintype a] [Fintype b] [Fintype c] [DecidableEq b] [DecidableEq c]

/-- `SR_F(T) ≤ M(r)` with `r = max_{x ∈ F̄^a} rank M(x)`. -/
theorem sliceRank_le_Mall (T : a → b → c → F) : sliceRank T ≤ Mall (genRank (AlgebraicClosure F) T) := by
  rw [genRank_eq_crk]
  exact (sliceRank_le_ncrk T).trans (ncrk_le_Mall (pencil T))

/-- **Theorem 1.2 (4), the paper's form:** for every field `F` in `Type` and every order-3 tensor `T` over `F`,
`SR_F(T) ≤ 2r − Δ(r)` with `r = max_{x ∈ F̄^a} rank M(x)` and `Δ` over all fields. -/
theorem sliceRank_le_two_mul_sub_defectAll (T : a → b → c → F) :
    sliceRank T ≤ 2 * genRank (AlgebraicClosure F) T - defectAll (genRank (AlgebraicClosure F) T) := by
  rw [two_mul_sub_defectAll]
  exact sliceRank_le_Mall T

end Slice

section DeltaMall

/-- **Theorem 1.3 (2) (a)** for the paper's `M`: `δ_M(r) ≥ max(2, s₂(r))` for `r ≥ 2`. -/
theorem deltaMall_ge_s2 {r : ℕ} (hr : 2 ≤ r) : max 2 (s2 r) ≤ deltaM Mall r :=
  deltaM_ge_s2 Mall Mall_mono Mall_le_H12 hr

/-- **Theorem 1.3 (2) (b)** for the paper's `M`: `δ_M(8) ≥ 4`. -/
theorem deltaMall_eight : 4 ≤ deltaM Mall 8 :=
  deltaM_eight Mall Mall_le_H12

/-- **Theorem 1.3 (2) (c)** for the paper's `M`: `δ_M(2^k) ≥ 6` for every `k ≥ 4`. -/
theorem deltaMall_pow {k : ℕ} (hk : 4 ≤ k) : 6 ≤ deltaM Mall (2 ^ k) :=
  deltaM_pow Mall Mall_mono Mall_le_H12 hk

/-- **Theorem 1.3 (2) (d)** for the paper's `M`: `δ_M(r) ≥ 2⌊(log₂ r)/3⌋ + 1` for `r ≥ 4`. -/
theorem deltaMall_ge_log {r : ℕ} (hr : 4 ≤ r) : 2 * (Nat.log 2 r / 3) + 1 ≤ deltaM Mall r :=
  deltaM_ge_log Mall Mall_mono Mall_le_H12 (fun t ht => by
    have h1 := defectAll_log (r := t) (by omega)
    have h2 := Mall_add_defectAll t
    split_ifs at h1 with h7
    · omega
    · omega) hr

/-- **Theorem 1.3 (2) (e)** for the paper's `M`: `δ_M(r) ≥ c_K ∏_{j=1}^{K} log₂^{(j)} r` for `r ≥ 4 R_K`. -/
theorem deltaMall_superlog {K : ℕ} (hK : 1 ≤ K) {r : ℕ} (hr : 4 * Rseq K ≤ r) :
    cK K * ∏ j ∈ Finset.range K, ilog (j + 1) (r : ℝ) ≤ deltaM Mall r :=
  deltaM_superlog Mall Mall_mono Mall_le_two_mul hK (fun _ ht => defectAll_superlog K hK ht) hr

end DeltaMall

end PaperIII

end
