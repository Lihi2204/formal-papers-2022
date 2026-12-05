/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigori A. Karagulyan, "Sharp inequalities
   involving multiplicative chaos sums", arXiv:2212.05431, https://arxiv.org/abs/2212.05431,
   DOI: https://doi.org/10.1007/s10474-024-01451-w. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05431.ExtremeInequality
public import Papers.arxiv_2212_05431.OrliczLuxemburg
public import Papers.arxiv_2212_05431.BonamiKiener
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Multiplicative Chaos Domination and Classical Walsh Comparison

Formalization of Remark 1.2 and Corollary 1.2 of `arXiv:2212.05431`:
- `quasiPoly`, `isSeparatelyConvex_comp_iSup_norm_quasiPoly`,
  `isSeparatelyConvex_comp_norm_of_map_zero`,
- `counterexample_remark_nonmonotone_convex`, `counterexample_corollary_chaos_nonmonotone_convex`,
  `counterexample_corollary_chaos_walshFun_lt_dim`,
- `chaos_max_convex_domination`, `chaos_convex_domination`,
  `chaos_convex_domination_of_map_zero`, `chaos_max_convex_domination_of_map_zero`,
  `chaos_convex_domination_of_young`, `chaos_max_convex_domination_of_young`,
- classical Walsh (`walshFun`) domination inequalities:
  `chaos_walshFun_max_convex_domination_of_le_dim`,
  `chaos_walshFun_convex_domination_of_le_dim`,
  `chaos_walshFun_max_convex_domination_of_infMultError`,
  `chaos_walshFun_convex_domination_of_infMultError`,
  `chaos_walshFun_max_convex_domination_of_infMultError_ae`,
  `chaos_walshFun_convex_domination_of_infMultError_ae`,
  `chaos_walshFun_partialSum_max_convex_domination_of_infMultError`,
  `chaos_walshFun_max_convex_domination_of_multiplicative`,
  `chaos_walshFun_convex_domination_of_multiplicative`,
  `chaos_walshFun_partialSum_max_convex_domination_of_multiplicative`.
-/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace Papers.arxiv_2212_05431

/-! ### Quasi-polynomials and monotonicity necessity -/

/-- A multilinear quasi-polynomial `P(t) = ∑ A ∈ 𝒜, (∏ k ∈ A, t k) • x A` valued in a real
module `X`. -/
@[expose] def quasiPoly {n : ℕ} {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (𝒜 : Finset (Finset (Fin n))) (x : Finset (Fin n) → X) (t : Fin n → ℝ) : X :=
  ∑ A ∈ 𝒜, (∏ k ∈ A, t k) • x A

theorem quasiPoly_def {n : ℕ} {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (𝒜 : Finset (Finset (Fin n))) (x : Finset (Fin n) → X) (t : Fin n → ℝ) :
    quasiPoly 𝒜 x t = ∑ A ∈ 𝒜, (∏ k ∈ A, t k) • x A := rfl

private lemma convexOn_Ici_monotoneOn_of_map_zero {Φ : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ici 0) Φ)
    (h0 : Φ 0 = 0) (hnn : ∀ t ≥ 0, 0 ≤ Φ t) : MonotoneOn Φ (Set.Ici 0) := fun x hx y hy hxy ↦ by
  rcases eq_or_lt_of_le hy with rfl | hypos
  · rw [le_antisymm hxy hx]
  · have hc := hconv.2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hypos.le)
      (sub_nonneg.mpr ((div_le_one hypos).mpr hxy)) (div_nonneg hx hypos.le)
      (sub_add_cancel 1 (x / y))
    simp only [smul_eq_mul, h0, mul_zero, zero_add, div_mul_cancel₀ x hypos.ne'] at hc
    exact hc.trans (mul_le_of_le_one_left (hnn y hypos.le) ((div_le_one hypos).mpr hxy))

private lemma isSeparatelyConvex_norm_quasiPoly {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (𝒜 : Finset (Finset (Fin n))) (x : Finset (Fin n) → X) :
    Convex.IsSeparatelyConvex (fun t : Fin n → ℝ ↦ ‖quasiPoly 𝒜 x t‖) := by
  rw [Convex.isSeparatelyConvex_iff]; intro u i
  refine ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab ↦ ?_⟩
  have haff : quasiPoly 𝒜 x (Function.update u i (a * s₁ + b * s₂)) =
      a • quasiPoly 𝒜 x (Function.update u i s₁) + b • quasiPoly 𝒜 x (Function.update u i s₂) := by
    simp only [quasiPoly_def, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hiA : i ∈ A
    · have hprod : ∀ s : ℝ, (∏ k ∈ A, Function.update u i s k) = s * ∏ k ∈ A.erase i, u k :=
        fun s ↦ by
          rw [← Finset.mul_prod_erase A _ hiA, Function.update_self]; congr 1
          exact Finset.prod_congr rfl fun k hk ↦
            Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
      rw [hprod, hprod, hprod, smul_smul, smul_smul, ← add_smul]; congr 1; ring
    · have hprod : ∀ s : ℝ, (∏ k ∈ A, Function.update u i s k) = ∏ k ∈ A, u k := fun s ↦
        Finset.prod_congr rfl fun k hk ↦ Function.update_of_ne (fun h : k = i ↦ hiA (h ▸ hk)) _ _
      rw [hprod, hprod, hprod, smul_smul, smul_smul, ← add_smul, ← add_mul, hab, one_mul]
  simp only [smul_eq_mul]; rw [haff]
  exact (norm_add_le _ _).trans_eq (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])

/-- **Remark 1.2 (with monotonicity)**: For any nonempty finite family of quasi-polynomials `P_j`
and any convex, monotone function `Φ : [0, ∞) → ℝ`, `t ↦ Φ (⨆ j, ‖P_j(t)‖)` is separately
convex. -/
theorem isSeparatelyConvex_comp_iSup_norm_quasiPoly {n : ℕ} {ι X : Type*} [Finite ι] [Nonempty ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (𝒜 : ι → Finset (Finset (Fin n))) (x : ι → Finset (Fin n) → X)
    {Φ : ℝ → ℝ} (hΦ_conv : ConvexOn ℝ (Set.Ici 0) Φ) (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) :
    Convex.IsSeparatelyConvex (fun t : Fin n → ℝ ↦ Φ (⨆ j : ι, ‖quasiPoly (𝒜 j) (x j) t‖)) := by
  rw [Convex.isSeparatelyConvex_iff]; intro u i
  refine ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab ↦ ?_⟩
  let f : (Fin n → ℝ) → ℝ := fun t ↦ ⨆ j : ι, ‖quasiPoly (𝒜 j) (x j) t‖
  have hf_nn : ∀ t, 0 ≤ f t := fun t ↦
    le_ciSup_of_le (Set.finite_range _).bddAbove (Classical.arbitrary ι) (norm_nonneg _)
  have hf_conv : f (Function.update u i (a * s₁ + b * s₂)) ≤
      a * f (Function.update u i s₁) + b * f (Function.update u i s₂) := ciSup_le fun j ↦ by
    have hj := ((Convex.isSeparatelyConvex_iff.mp (isSeparatelyConvex_norm_quasiPoly (𝒜 j) (x j)))
      u i).2 (Set.mem_univ s₁) (Set.mem_univ s₂) ha hb hab
    simp only [smul_eq_mul] at hj
    exact hj.trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_ciSup (Set.finite_range _).bddAbove j
        (f := fun j ↦ ‖quasiPoly (𝒜 j) (x j) (Function.update u i s₁)‖)) ha)
      (mul_le_mul_of_nonneg_left (le_ciSup (Set.finite_range _).bddAbove j
        (f := fun j ↦ ‖quasiPoly (𝒜 j) (x j) (Function.update u i s₂)‖)) hb))
  have h1 := hΦ_mono (hf_nn _) (add_nonneg (mul_nonneg ha (hf_nn _)) (mul_nonneg hb (hf_nn _)))
    hf_conv
  have h2 := hΦ_conv.2 (x := f (Function.update u i s₁)) (y := f (Function.update u i s₂))
    (Set.mem_Ici.mpr (hf_nn _)) (Set.mem_Ici.mpr (hf_nn _)) ha hb hab
  simp only [smul_eq_mul] at h2 ⊢; exact h1.trans h2

/-- When `Φ` is convex and nonnegative on `[0, ∞)` with `Φ 0 = 0`, monotonicity on `[0, ∞)` is
automatic, so `t ↦ Φ ‖quasiPoly 𝒜 x t‖` is separately convex. -/
theorem isSeparatelyConvex_comp_norm_of_map_zero {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (𝒜 : Finset (Finset (Fin n))) (x : Finset (Fin n) → X) {Φ : ℝ → ℝ}
    (hΦ_conv : ConvexOn ℝ (Set.Ici 0) Φ) (hΦ_0 : Φ 0 = 0) (hΦ_nn : ∀ t ≥ 0, 0 ≤ Φ t) :
    Convex.IsSeparatelyConvex (fun t : Fin n → ℝ ↦ Φ ‖quasiPoly 𝒜 x t‖) := by
  rw [show (fun t : Fin n → ℝ ↦ Φ ‖quasiPoly 𝒜 x t‖) =
      fun t : Fin n → ℝ ↦ Φ (⨆ _ : Unit, ‖quasiPoly 𝒜 x t‖) by ext t; simp]
  exact isSeparatelyConvex_comp_iSup_norm_quasiPoly (fun _ : Unit ↦ 𝒜) (fun _ : Unit ↦ x)
    hΦ_conv (convexOn_Ici_monotoneOn_of_map_zero hΦ_conv hΦ_0 hΦ_nn)

private lemma convexOn_Ici_sub_one_sq : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ (t - 1) ^ 2) := by
  let haff : AffineMap ℝ ℝ ℝ :=
    { toFun := fun t ↦ t - 1, map_vadd' := fun p v ↦ by simp; ring, linear := LinearMap.id }
  exact ((Even.convexOn_pow (by decide : Even 2)).comp_affineMap haff).subset
    (Set.subset_univ _) (convex_Ici 0)

/-- **Counterexample for Remark 1.2 without monotonicity**: Without monotonicity of
`Φ : [0, ∞) → [0, ∞)`, `t ↦ Φ (max_j ‖P_j(t)‖)` need not be separately convex
(`Φ(t) = (t - 1)^2`, `P_1(t) = t`). -/
theorem counterexample_remark_nonmonotone_convex :
    ∃ (Φ : ℝ → ℝ) (𝒜 : Fin 1 → Finset (Finset (Fin 1))) (x : Fin 1 → Finset (Fin 1) → ℝ),
      ConvexOn ℝ (Set.Ici 0) Φ ∧ (∀ t ≥ 0, 0 ≤ Φ t) ∧
      (∀ j, (𝒜 j).Nonempty) ∧ (∀ j, ∀ A ∈ 𝒜 j, A.Nonempty) ∧
      ¬ Convex.IsSeparatelyConvex
          (fun t : Fin 1 → ℝ ↦ Φ (⨆ j : Fin 1, ‖quasiPoly (𝒜 j) (x j) t‖)) := by
  refine ⟨fun t ↦ (t - 1) ^ 2, fun _ ↦ {Finset.univ}, fun _ _ ↦ 1,
    convexOn_Ici_sub_one_sq, fun _ _ ↦ sq_nonneg _,
    fun _ ↦ Finset.singleton_nonempty _,
    fun _ A hA ↦ by rw [Finset.mem_singleton.mp hA]; exact Finset.univ_nonempty, fun hconv ↦ ?_⟩
  have h1 := ((Convex.isSeparatelyConvex_iff.mp hconv) (fun _ ↦ 0) 0).2 (Set.mem_univ (-1))
    (Set.mem_univ (1 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul, ciSup_unique, quasiPoly_def, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Finset.prod_singleton, Function.update_self, Real.norm_eq_abs] at h1
  norm_num at h1

private lemma isDMultiplicative_rademacherFun_unitIco (N : ℕ) :
    IsDMultiplicative N unitIcoMeasure
      (fun (k : Fin N) x ↦ MeasureTheory.rademacherFun (k.1 + 1) x) := by
  intro S hSne _; obtain ⟨k₀, hk₀⟩ := hSne
  rw [unitIcoMeasure_def, setIntegral_congr_set Ioo_ae_eq_Ico.symm]; simp_rw [prodSubset_def]
  rw [integral_rademacher_comp_eq_finBool N (fun v ↦ ∏ k ∈ S, v k)]
  let flip : (Fin N → Bool) ≃ (Fin N → Bool) :=
    { toFun := fun ε ↦ Function.update ε k₀ (!ε k₀)
      invFun := fun ε ↦ Function.update ε k₀ (!ε k₀)
      left_inv := fun ε ↦ by ext j; by_cases hj : j = k₀ <;> simp [hj]
      right_inv := fun ε ↦ by ext j; by_cases hj : j = k₀ <;> simp [hj] }
  have hneg : ∀ ε : Fin N → Bool, (∏ k ∈ S, if flip ε k then (1 : ℝ) else -1) =
      -(∏ k ∈ S, if ε k then (1 : ℝ) else -1) := fun ε ↦ by
    rw [← Finset.mul_prod_erase S _ hk₀, ← Finset.mul_prod_erase S _ hk₀,
      show (∏ k ∈ S.erase k₀, if flip ε k then (1 : ℝ) else -1) =
        ∏ k ∈ S.erase k₀, if ε k then (1 : ℝ) else -1 from Finset.prod_congr rfl fun k hk ↦ by
          simp [flip, Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
    cases hε : ε k₀ <;> simp [flip, hε]
  have hsum := Equiv.sum_comp flip (fun ε : Fin N → Bool ↦ ∏ k ∈ S, if ε k then (1 : ℝ) else -1)
  simp_rw [hneg, Finset.sum_neg_distrib] at hsum; rw [mul_eq_zero]; right; linarith

private lemma isMultiplicativeSystem_rademacherFun_unitIco :
    IsMultiplicativeSystem unitIcoMeasure
      (fun (k : ℕ) x ↦ MeasureTheory.rademacherFun (k + 1) x) := by
  intro S hSne
  let N : ℕ := S.sup id + 1
  have hltN : ∀ i ∈ S, i < N := fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  let liftS : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.1 ∈ S
  have hmap : liftS.map Fin.valEmbedding = S := by
    ext i; simp only [liftS, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    exact ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hi ↦ ⟨⟨i, hltN i hi⟩, hi, rfl⟩⟩
  have hne : liftS.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hSne
    exact ⟨⟨i₀, hltN i₀ hi₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  have hcard : liftS.card ≤ N := by simpa using Finset.card_le_univ liftS
  have heq : prodSubset (fun (k : ℕ) x ↦ MeasureTheory.rademacherFun (k + 1) x) S =
      prodSubset (fun (k : Fin N) x ↦ MeasureTheory.rademacherFun (k.1 + 1) x) liftS := by
    ext x; rw [prodSubset_def, prodSubset_def, ← hmap, Finset.prod_map]; rfl
  rw [heq]
  exact isDMultiplicative_rademacherFun_unitIco N liftS hne hcard

/-- **Counterexample for Corollary 1.2 (`\eqref{x14}`) without monotonicity**: Without monotonicity
of `Φ` on `[0, ∞)`, `\eqref{x14}` fails even for a non-vanishing infinite multiplicative system
(`Φ(t) = (t - 1)^2`, `φ k x = (1 / 2) * r_{k+1}(x)`, `A_0 = {0}`, `b_0 = 1`: LHS `= 1 / 4`,
Walsh and arbitrary `±1`-valued Rademacher RHS `= 0`). -/
theorem counterexample_corollary_chaos_nonmonotone_convex :
    ∃ (Φ : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (A : Fin 1 → Finset ℕ) (b : Fin 1 → ℝ),
      ConvexOn ℝ (Set.Ici 0) Φ ∧ (∀ t ≥ 0, 0 ≤ Φ t) ∧ (∀ k, Measurable (φ k)) ∧
      (∀ k x, φ k x ≠ 0) ∧ (∀ k x, |φ k x| ≤ 1) ∧
      IsMultiplicativeSystem unitIcoMeasure φ ∧
      infMultError unitIcoMeasure (fun _ ↦ -1) (fun _ ↦ 1) φ = 0 ∧
      dMultErrorInf unitIcoMeasure (fun _ ↦ -1) (fun _ ↦ 1) φ 2 = 0 ∧
      Function.Injective A ∧ (∀ k, (A k).Nonempty ∧ (A k).card ≤ 2) ∧
      (1 + (infMultError unitIcoMeasure (fun _ ↦ -1) (fun _ ↦ 1) φ).toReal) *
          ∫ x, Φ ‖∑ k : Fin 1,
            MeasureTheory.walshFun (∑ i ∈ A k, 2 ^ i) x • b k‖ ∂unitIcoMeasure <
        ∫ x, Φ ‖∑ k : Fin 1, prodSubset φ (A k) x • b k‖ ∂unitIcoMeasure ∧
      ¬ ∃ r : ℕ → ℝ → ℝ, (∀ k x, r k x ∈ ({-1, 1} : Set ℝ)) ∧
        ∫ x, Φ ‖∑ k : Fin 1, prodSubset φ (A k) x • b k‖ ∂unitIcoMeasure ≤
          (1 + (dMultErrorInf unitIcoMeasure (fun _ ↦ -1) (fun _ ↦ 1) φ 2).toReal) *
            ∫ x, Φ ‖∑ k : Fin 1, prodSubset r (A k) x • b k‖ ∂unitIcoMeasure := by
  let φ : ℕ → ℝ → ℝ := fun k x ↦ (1 / 2 : ℝ) * MeasureTheory.rademacherFun (k + 1) x
  have hmult : IsMultiplicativeSystem unitIcoMeasure φ := by
    intro S hSne
    have hprod : ∀ x, prodSubset φ S x =
        (1 / 2 : ℝ) ^ S.card *
          prodSubset (fun k y ↦ MeasureTheory.rademacherFun (k + 1) y) S x := fun x ↦ by
      simp [φ, prodSubset_def, Finset.prod_mul_distrib, Finset.prod_const]
    simp_rw [hprod]
    rw [integral_const_mul, isMultiplicativeSystem_rademacherFun_unitIco S hSne, mul_zero]
  have hAB : ∀ _ : ℕ, (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hinf0 : infMultError unitIcoMeasure (fun _ ↦ -1) (fun _ ↦ 1) φ = 0 :=
    infMultError_eq_zero_of_isMultiplicativeSystem unitIcoMeasure hAB hmult
  have hd2_0 : dMultErrorInf unitIcoMeasure (fun _ ↦ -1) (fun _ ↦ 1) φ 2 = 0 :=
    (dMultErrorInf_eq_zero_iff unitIcoMeasure hAB φ 2).mpr
      ((isMultiplicativeSystem_iff_forall_isDMultiplicative unitIcoMeasure φ).mp hmult 2)
  have hlhs : ∫ x, ((‖∑ _ : Fin 1, prodSubset φ ({0} : Finset ℕ) x • (1 : ℝ)‖ - 1) ^ 2)
      ∂unitIcoMeasure = 1 / 4 := by
    have hpt : ∀ x : ℝ,
        ((‖∑ _ : Fin 1, prodSubset φ ({0} : Finset ℕ) x • (1 : ℝ)‖ - 1) ^ 2) = 1 / 4 := by
      intro x
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        prodSubset_singleton,
        smul_eq_mul, mul_one, Real.norm_eq_abs, φ, abs_mul, MeasureTheory.abs_rademacherFun]
      norm_num
    simp_rw [hpt]; rw [integral_const]; simp
  have hwalsh0 : ∫ x, ((‖∑ _ : Fin 1,
      MeasureTheory.walshFun (∑ i ∈ ({0} : Finset ℕ), 2 ^ i) x • (1 : ℝ)‖ - 1) ^ 2)
      ∂unitIcoMeasure = 0 := by
    have hpt : ∀ x : ℝ, ((‖∑ _ : Fin 1,
        MeasureTheory.walshFun (∑ i ∈ ({0} : Finset ℕ), 2 ^ i) x • (1 : ℝ)‖ - 1) ^ 2) = 0 := by
      intro x
      rw [Finset.univ_unique, Finset.sum_singleton, smul_eq_mul, mul_one,
        ← prod_rademacherFun_eq_walshFun, Finset.prod_singleton, Real.norm_eq_abs,
        MeasureTheory.abs_rademacherFun]
      norm_num
    simp_rw [hpt]; simp
  refine ⟨fun t ↦ (t - 1) ^ 2, φ, fun _ ↦ {0}, fun _ ↦ 1, convexOn_Ici_sub_one_sq,
    fun _ _ ↦ sq_nonneg _, fun k ↦ measurable_const.mul (MeasureTheory.measurable_rademacherFun _),
    fun k x ↦ mul_ne_zero (by norm_num) (abs_ne_zero.mp (by
      rw [MeasureTheory.abs_rademacherFun]; norm_num)),
    fun k x ↦ by
      simp only [φ, abs_mul, MeasureTheory.abs_rademacherFun]; norm_num,
    hmult, hinf0, hd2_0, fun i j _ ↦ Subsingleton.elim i j, fun _ ↦ by simp, ?_, ?_⟩
  · rw [hinf0, hwalsh0, hlhs]; norm_num
  · rintro ⟨r, hr_val, hdom⟩
    have hrhs_zero : ∀ x : ℝ,
        ((‖∑ _ : Fin 1, prodSubset r ({0} : Finset ℕ) x • (1 : ℝ)‖ - 1) ^ 2) = 0 := fun x ↦ by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        prodSubset_singleton,
        smul_eq_mul, mul_one, Real.norm_eq_abs]
      rcases Set.mem_insert_iff.mp (hr_val 0 x) with hneg | hpos
      · norm_num [hneg]
      · rw [Set.mem_singleton_iff] at hpos; norm_num [hpos]
    simp_rw [hrhs_zero] at hdom; rw [hlhs, hd2_0] at hdom; norm_num at hdom

/-! ### Corollary 1.2: Chaos domination inequalities -/

private lemma chaos_sum_eq_quasiPoly {n m : ℕ} {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (A : Fin m → Finset (Fin n)) (b : Fin m → X) (t : Fin n → ℝ) :
    (∑ k : Fin m, (∏ i ∈ A k, t i) • b k) = quasiPoly (Finset.univ.image A)
      (fun S ↦ ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ A k = S), b k) t := by
  classical
  simp only [quasiPoly_def]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image A) (g := A)
    (fun k _ ↦ Finset.mem_image_of_mem A (Finset.mem_univ k))]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2], ← Finset.smul_sum]

section ChaosDomination

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {n m d : ℕ} (hd : 2 ≤ d)
  {φ : Fin n → Ω → ℝ} (hφ_meas : ∀ k, Measurable (φ k)) (hφ_bd : ∀ k ω, |φ k ω| ≤ 1)

include hd hφ_meas hφ_bd

/-- **Corollary 1.2 (`\label{C2}`, `\eqref{x17}`)** for maximal Banach-space-valued multiplicative
chaos sums (`2 ≤ d`) with convex monotone `Φ : [0, ∞) → [0, ∞)`. -/
theorem chaos_max_convex_domination {J : ℕ} (A : Fin m → Finset (Fin n))
    (b : Fin (J + 1) → Fin m → X) {Φ : ℝ → ℝ}
    (hΦ_conv : ConvexOn ℝ (Set.Ici 0) Φ) (hΦ_mono : MonotoneOn Φ (Set.Ici 0))
    (hΦ_nn : ∀ t ≥ 0, 0 ≤ Φ t) :
    ∃ r : Fin n → ℝ → ℝ, (∀ k, Measurable (r k)) ∧ (∀ k x, r k x ∈ ({-1, 1} : Set ℝ)) ∧
      (∀ k, ∫ x, r k x ∂unitIcoMeasure = 0) ∧ IsDIndependent d unitIcoMeasure r ∧
      ∫ ω, Φ (⨆ j : Fin (J + 1), ‖∑ k : Fin m, prodSubset φ (A k) ω • b j k‖) ∂μ ≤
        (1 + dMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ d) *
          ∫ x, Φ (⨆ j : Fin (J + 1), ‖∑ k : Fin m, prodSubset r (A k) x • b j k‖)
            ∂unitIcoMeasure := by
  let 𝒜₀ : Fin (J + 1) → Finset (Finset (Fin n)) := fun _ ↦ Finset.univ.image A
  let c₀ : Fin (J + 1) → Finset (Fin n) → X := fun j S ↦
    ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ A k = S), b j k
  obtain ⟨r, hr_meas, hr_val, hr_mean, hr_indep, hdom⟩ := extreme_inequality_rademacher (μ := μ)
    (by omega : 1 ≤ d) hφ_meas hφ_bd
    (isSeparatelyConvex_comp_iSup_norm_quasiPoly 𝒜₀ c₀ hΦ_conv hΦ_mono)
    (fun t ↦ hΦ_nn _ (le_ciSup_of_le (Set.finite_range _).bddAbove (0 : Fin (J + 1))
      (norm_nonneg (quasiPoly (𝒜₀ 0) (c₀ 0) t))))
  have hrew : ∀ ψ : Fin n → ℝ, Φ (⨆ j : Fin (J + 1), ‖quasiPoly (𝒜₀ j) (c₀ j) ψ‖) =
      Φ (⨆ j : Fin (J + 1), ‖∑ k : Fin m, prodSubset (fun i _ ↦ ψ i) (A k) () • b j k‖) :=
    fun ψ ↦ by
      dsimp only [𝒜₀, c₀]; congr 1
      exact iSup_congr fun j ↦ by simp only [prodSubset_def, ← chaos_sum_eq_quasiPoly]
  exact ⟨r, hr_meas, hr_val, hr_mean, hr_indep, by simpa only [hrew, prodSubset_def] using hdom⟩

/-- **Corollary 1.2 (`\label{C2}`, `\eqref{x14}`)** for Banach-space-valued multiplicative chaos
sums (`2 ≤ d`) with convex monotone `Φ : [0, ∞) → [0, ∞)`. -/
theorem chaos_convex_domination (A : Fin m → Finset (Fin n)) (b : Fin m → X) {Φ : ℝ → ℝ}
    (hΦ_conv : ConvexOn ℝ (Set.Ici 0) Φ) (hΦ_mono : MonotoneOn Φ (Set.Ici 0))
    (hΦ_nn : ∀ t ≥ 0, 0 ≤ Φ t) :
    ∃ r : Fin n → ℝ → ℝ, (∀ k, Measurable (r k)) ∧ (∀ k x, r k x ∈ ({-1, 1} : Set ℝ)) ∧
      (∀ k, ∫ x, r k x ∂unitIcoMeasure = 0) ∧ IsDIndependent d unitIcoMeasure r ∧
      ∫ ω, Φ ‖∑ k : Fin m, prodSubset φ (A k) ω • b k‖ ∂μ ≤
        (1 + dMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ d) *
          ∫ x, Φ ‖∑ k : Fin m, prodSubset r (A k) x • b k‖ ∂unitIcoMeasure := by
  obtain ⟨r, hr_meas, hr_val, hr_mean, hr_indep, hdom⟩ :=
    chaos_max_convex_domination (μ := μ) (J := 0) hd hφ_meas hφ_bd A (fun _ ↦ b) hΦ_conv
      hΦ_mono hΦ_nn
  exact ⟨r, hr_meas, hr_val, hr_mean, hr_indep, by simpa using hdom⟩

/-- **Corollary 1.2 (`\eqref{x14}`)** when `Φ : [0, ∞) → [0, ∞)` is convex with `Φ 0 = 0`. -/
theorem chaos_convex_domination_of_map_zero (A : Fin m → Finset (Fin n)) (b : Fin m → X)
    {Φ : ℝ → ℝ} (hΦ_conv : ConvexOn ℝ (Set.Ici 0) Φ) (hΦ_0 : Φ 0 = 0)
    (hΦ_nn : ∀ t ≥ 0, 0 ≤ Φ t) :
    ∃ r : Fin n → ℝ → ℝ, (∀ k, Measurable (r k)) ∧ (∀ k x, r k x ∈ ({-1, 1} : Set ℝ)) ∧
      (∀ k, ∫ x, r k x ∂unitIcoMeasure = 0) ∧ IsDIndependent d unitIcoMeasure r ∧
      ∫ ω, Φ ‖∑ k : Fin m, prodSubset φ (A k) ω • b k‖ ∂μ ≤
        (1 + dMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ d) *
          ∫ x, Φ ‖∑ k : Fin m, prodSubset r (A k) x • b k‖ ∂unitIcoMeasure :=
  chaos_convex_domination hd hφ_meas hφ_bd A b hΦ_conv
    (convexOn_Ici_monotoneOn_of_map_zero hΦ_conv hΦ_0 hΦ_nn) hΦ_nn

/-- **Corollary 1.2 (`\eqref{x17}`)** when `Φ : [0, ∞) → [0, ∞)` is convex with `Φ 0 = 0`. -/
theorem chaos_max_convex_domination_of_map_zero {J : ℕ} (A : Fin m → Finset (Fin n))
    (b : Fin (J + 1) → Fin m → X) {Φ : ℝ → ℝ} (hΦ_conv : ConvexOn ℝ (Set.Ici 0) Φ)
    (hΦ_0 : Φ 0 = 0) (hΦ_nn : ∀ t ≥ 0, 0 ≤ Φ t) :
    ∃ r : Fin n → ℝ → ℝ, (∀ k, Measurable (r k)) ∧ (∀ k x, r k x ∈ ({-1, 1} : Set ℝ)) ∧
      (∀ k, ∫ x, r k x ∂unitIcoMeasure = 0) ∧ IsDIndependent d unitIcoMeasure r ∧
      ∫ ω, Φ (⨆ j : Fin (J + 1), ‖∑ k : Fin m, prodSubset φ (A k) ω • b j k‖) ∂μ ≤
        (1 + dMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ d) *
          ∫ x, Φ (⨆ j : Fin (J + 1), ‖∑ k : Fin m, prodSubset r (A k) x • b j k‖)
            ∂unitIcoMeasure :=
  chaos_max_convex_domination hd hφ_meas hφ_bd A b hΦ_conv
    (convexOn_Ici_monotoneOn_of_map_zero hΦ_conv hΦ_0 hΦ_nn) hΦ_nn

/-- **Corollary 1.2 (`\eqref{x14}`)** specialized to any Young function `IsPaperYoungFunction Φ`. -/
theorem chaos_convex_domination_of_young (A : Fin m → Finset (Fin n)) (b : Fin m → X)
    {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ) :
    ∃ r : Fin n → ℝ → ℝ, (∀ k, Measurable (r k)) ∧ (∀ k x, r k x ∈ ({-1, 1} : Set ℝ)) ∧
      (∀ k, ∫ x, r k x ∂unitIcoMeasure = 0) ∧ IsDIndependent d unitIcoMeasure r ∧
      ∫ ω, Φ ‖∑ k : Fin m, prodSubset φ (A k) ω • b k‖ ∂μ ≤
        (1 + dMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ d) *
          ∫ x, Φ ‖∑ k : Fin m, prodSubset r (A k) x • b k‖ ∂unitIcoMeasure :=
  chaos_convex_domination hd hφ_meas hφ_bd A b hΦ.convexOn hΦ.monotoneOn
    fun _ ht ↦ hΦ.nonneg ht

/-- **Corollary 1.2 (`\eqref{x17}`)** specialized to any Young function `IsPaperYoungFunction Φ`. -/
theorem chaos_max_convex_domination_of_young {J : ℕ} (A : Fin m → Finset (Fin n))
    (b : Fin (J + 1) → Fin m → X) {Φ : ℝ → ℝ} (hΦ : IsPaperYoungFunction Φ) :
    ∃ r : Fin n → ℝ → ℝ, (∀ k, Measurable (r k)) ∧ (∀ k x, r k x ∈ ({-1, 1} : Set ℝ)) ∧
      (∀ k, ∫ x, r k x ∂unitIcoMeasure = 0) ∧ IsDIndependent d unitIcoMeasure r ∧
      ∫ ω, Φ (⨆ j : Fin (J + 1), ‖∑ k : Fin m, prodSubset φ (A k) ω • b j k‖) ∂μ ≤
        (1 + dMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ d) *
          ∫ x, Φ (⨆ j : Fin (J + 1), ‖∑ k : Fin m, prodSubset r (A k) x • b j k‖)
            ∂unitIcoMeasure :=
  chaos_max_convex_domination hd hφ_meas hφ_bd A b hΦ.convexOn hΦ.monotoneOn
    fun _ ht ↦ hΦ.nonneg ht

end ChaosDomination

/-! ### Classical Walsh (`walshFun`) chaos domination and `2 ≤ d < ∞` counterexample -/

private noncomputable def twoMultWalshCounterexamplePhi (k : ℕ) (x : ℝ) : ℝ :=
  match k with
  | 0 => MeasureTheory.rademacherFun 1 x
  | 1 => MeasureTheory.rademacherFun 2 x
  | 2 => MeasureTheory.rademacherFun 1 x * MeasureTheory.rademacherFun 2 x
  | m + 3 => MeasureTheory.rademacherFun (m + 3) x

private def twoMultWalshSupport : ℕ → Finset ℕ
  | 0 => {0}
  | 1 => {1}
  | 2 => {0, 1}
  | m + 3 => {m + 2}

private lemma twoMultWalshSupport_nonempty (k : ℕ) : (twoMultWalshSupport k).Nonempty := by
  match k with
  | 0 => exact ⟨0, by simp [twoMultWalshSupport]⟩
  | 1 => exact ⟨1, by simp [twoMultWalshSupport]⟩
  | 2 => exact ⟨0, by simp [twoMultWalshSupport]⟩
  | m + 3 => exact ⟨m + 2, by simp [twoMultWalshSupport]⟩

private lemma twoMultWalshSupport_injective : Function.Injective twoMultWalshSupport := by
  intro a b hab
  match a, b with
  | 0, 0 | 1, 1 | 2, 2 => rfl
  | m + 3, n + 3 =>
    simp only [twoMultWalshSupport, Finset.singleton_inj] at hab; omega
  | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 =>
    exfalso; revert hab; decide
  | 0, m + 3 | 1, m + 3 =>
    simp only [twoMultWalshSupport, Finset.singleton_inj] at hab; omega
  | 2, m + 3 =>
    have h := congrArg Finset.card hab; simp [twoMultWalshSupport] at h
  | m + 3, 0 | m + 3, 1 =>
    simp only [twoMultWalshSupport, Finset.singleton_inj] at hab; omega
  | m + 3, 2 =>
    have h := congrArg Finset.card hab; simp [twoMultWalshSupport] at h

private lemma twoMultWalshCounterexamplePhi_eq_prod (k : ℕ) (x : ℝ) :
    twoMultWalshCounterexamplePhi k x =
      prodSubset (fun j y ↦ MeasureTheory.rademacherFun (j + 1) y) (twoMultWalshSupport k) x := by
  match k with
  | 0 => simp [twoMultWalshCounterexamplePhi, twoMultWalshSupport]
  | 1 => simp [twoMultWalshCounterexamplePhi, twoMultWalshSupport]
  | 2 =>
    simp [twoMultWalshCounterexamplePhi, twoMultWalshSupport, prodSubset_def,
      Finset.prod_pair (by decide : (0 : ℕ) ≠ 1)]
  | m + 3 => simp [twoMultWalshCounterexamplePhi, twoMultWalshSupport]

private lemma prod_rademacherFun_mul_eq_symmDiff (T₁ T₂ : Finset ℕ) (x : ℝ) :
    (∏ j ∈ T₁, MeasureTheory.rademacherFun (j + 1) x) *
        (∏ j ∈ T₂, MeasureTheory.rademacherFun (j + 1) x) =
      ∏ j ∈ symmDiff T₁ T₂, MeasureTheory.rademacherFun (j + 1) x := by
  have hsq : ∀ j : ℕ,
      MeasureTheory.rademacherFun (j + 1) x * MeasureTheory.rademacherFun (j + 1) x = 1 :=
    fun j ↦ by
      rw [← sq, ← sq_abs, MeasureTheory.abs_rademacherFun, one_pow]
  have h1 : T₁ = (T₁ \ T₂) ∪ (T₁ ∩ T₂) := (Finset.sdiff_union_inter T₁ T₂).symm
  have h2 : T₂ = (T₂ \ T₁) ∪ (T₁ ∩ T₂) := by
    rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter T₂ T₁).symm
  have hd1 : Disjoint (T₁ \ T₂) (T₁ ∩ T₂) := Finset.disjoint_sdiff_inter T₁ T₂
  have hd2 : Disjoint (T₂ \ T₁) (T₁ ∩ T₂) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter T₂ T₁
  have hds : Disjoint (T₁ \ T₂) (T₂ \ T₁) := disjoint_sdiff_sdiff
  conv_lhs => lhs; rw [h1, Finset.prod_union hd1]
  conv_lhs => rhs; rw [h2, Finset.prod_union hd2]
  rw [show (∏ j ∈ T₁ \ T₂, MeasureTheory.rademacherFun (j + 1) x) *
        (∏ j ∈ T₁ ∩ T₂, MeasureTheory.rademacherFun (j + 1) x) *
        ((∏ j ∈ T₂ \ T₁, MeasureTheory.rademacherFun (j + 1) x) *
          (∏ j ∈ T₁ ∩ T₂, MeasureTheory.rademacherFun (j + 1) x)) =
      ((∏ j ∈ T₁ \ T₂, MeasureTheory.rademacherFun (j + 1) x) *
        (∏ j ∈ T₂ \ T₁, MeasureTheory.rademacherFun (j + 1) x)) *
      ∏ j ∈ T₁ ∩ T₂,
        (MeasureTheory.rademacherFun (j + 1) x * MeasureTheory.rademacherFun (j + 1) x) by
    rw [Finset.prod_mul_distrib]; ring]
  simp_rw [hsq, Finset.prod_const_one, mul_one, ← Finset.prod_union hds, Finset.symmDiff_def]

private lemma isDMultiplicative_twoMultWalshCounterexamplePhi :
    IsDMultiplicative 2 unitIcoMeasure twoMultWalshCounterexamplePhi := by
  intro S hSne hScard
  have h12 : S.card = 1 ∨ S.card = 2 := by
    have hpos : 0 < S.card := Finset.card_pos.mpr hSne; omega
  rcases h12 with hc1 | hc2
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
    simp_rw [prodSubset_singleton, twoMultWalshCounterexamplePhi_eq_prod]
    exact isMultiplicativeSystem_rademacherFun_unitIco _ (twoMultWalshSupport_nonempty a)
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc2
    have hpt : ∀ x, prodSubset twoMultWalshCounterexamplePhi {a, b} x =
        prodSubset (fun j y ↦ MeasureTheory.rademacherFun (j + 1) y)
          (symmDiff (twoMultWalshSupport a) (twoMultWalshSupport b)) x := fun x ↦ by
      rw [prodSubset_def, Finset.prod_pair hab, twoMultWalshCounterexamplePhi_eq_prod,
        twoMultWalshCounterexamplePhi_eq_prod, prodSubset_def, prodSubset_def,
        prod_rademacherFun_mul_eq_symmDiff, prodSubset_def]
    simp_rw [hpt]
    have hne : (symmDiff (twoMultWalshSupport a) (twoMultWalshSupport b)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hab (twoMultWalshSupport_injective (symmDiff_eq_bot.mp hemp))
    exact isMultiplicativeSystem_rademacherFun_unitIco _ hne

private lemma sum_fin2_bool (f : (Fin 2 → Bool) → ℝ) :
    ∑ ε : Fin 2 → Bool, f ε =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun p ↦ ![p.1, p.2], invFun := fun ε ↦ (ε 0, ε 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ε ↦ by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk]; ring

private lemma sum_fin3_bool (f : (Fin 3 → Bool) → ℝ) :
    ∑ ε : Fin 3 → Bool, f ε =
      (f ![false, false, false] + f ![false, false, true] +
        f ![false, true, false] + f ![false, true, true]) +
      (f ![true, false, false] + f ![true, false, true] +
        f ![true, true, false] + f ![true, true, true]) := by
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin 3 ↦ Bool), Fintype.sum_prod_type,
    Fintype.sum_bool, sum_fin2_bool, sum_fin2_bool]
  have h1 : ∀ a b c : Bool, (@Fin.cons 2 (fun _ ↦ Bool) a ![b, c]) = ![a, b, c] := by
    intro a b c; ext i; fin_cases i <;> rfl
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, h1]; ring

private lemma iSup_fin3 (g : Fin 3 → ℝ) :
    (⨆ j : Fin 3, g j) = max (g 0) (max (g 1) (g 2)) := by
  refine le_antisymm (ciSup_le fun ⟨jv, hj⟩ ↦ ?_) (max_le
    (le_ciSup (Set.finite_range g).bddAbove 0) (max_le
      (le_ciSup (Set.finite_range g).bddAbove 1)
      (le_ciSup (Set.finite_range g).bddAbove 2)))
  interval_cases jv
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- **Counterexample for classical Walsh replacement when `2 ≤ d < ∞`
(`\eqref{x14}`–`\eqref{x17}`)**:
For a finite degree `d = 2`, replacing `2`-independent Rademacher products by the classical Walsh
system `w_{A_k}` fails in both `\eqref{x14}` and `\eqref{x17}`, even for the Young function
`Φ(t) = t ^ 4` and an infinite `2`-multiplicative sequence (`μ_2(φ) = 0`, `φ = (r_1, r_2, r_1 r_2,
r_3, r_4, …)`, `A_0 = {0, 1}`, `A_1 = {2}`, `b = 1`: LHS `= 16`, classical Walsh RHS `= 8` in
`\eqref{x14}` and `17 / 2` in `\eqref{x17}`). -/
theorem counterexample_corollary_chaos_walshFun_lt_dim :
    ∃ (Φ : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (A : Fin 2 → Finset ℕ) (b : Fin 2 → ℝ),
      IsPaperYoungFunction Φ ∧ (∀ k, Measurable (φ k)) ∧ (∀ k x, |φ k x| ≤ 1) ∧
      IsDMultiplicative 2 unitIcoMeasure φ ∧
      dMultErrorInf unitIcoMeasure (fun _ ↦ -1) (fun _ ↦ 1) φ 2 = 0 ∧
      Function.Injective A ∧ (∀ k, (A k).Nonempty ∧ (A k).card ≤ 2) ∧
      (1 + (dMultErrorInf unitIcoMeasure (fun _ ↦ -1) (fun _ ↦ 1) φ 2).toReal) *
          ∫ x, Φ ‖∑ k : Fin 2,
            MeasureTheory.walshFun (∑ i ∈ A k, 2 ^ i) x • b k‖ ∂unitIcoMeasure <
        ∫ x, Φ ‖∑ k : Fin 2, prodSubset φ (A k) x • b k‖ ∂unitIcoMeasure ∧
      (1 + (dMultErrorInf unitIcoMeasure (fun _ ↦ -1) (fun _ ↦ 1) φ 2).toReal) *
          ∫ x, Φ (⨆ j : Fin 3, ‖∑ k ∈ Finset.univ.filter (fun k : Fin 2 ↦ k.1 < j.1),
            MeasureTheory.walshFun (∑ i ∈ A k, 2 ^ i) x • b k‖) ∂unitIcoMeasure <
        ∫ x, Φ (⨆ j : Fin 3, ‖∑ k ∈ Finset.univ.filter (fun k : Fin 2 ↦ k.1 < j.1),
          prodSubset φ (A k) x • b k‖) ∂unitIcoMeasure := by
  let Φ : ℝ → ℝ := fun t ↦ t ^ (4 : ℝ)
  let A : Fin 2 → Finset ℕ := ![{0, 1}, {2}]
  have hmeas_phi : ∀ k, Measurable (twoMultWalshCounterexamplePhi k) := by
    intro k
    match k with
    | 0 => exact MeasureTheory.measurable_rademacherFun 1
    | 1 => exact MeasureTheory.measurable_rademacherFun 2
    | 2 =>
      exact (MeasureTheory.measurable_rademacherFun 1).mul
        (MeasureTheory.measurable_rademacherFun 2)
    | m + 3 => exact MeasureTheory.measurable_rademacherFun (m + 3)
  have hbd_phi : ∀ k x, |twoMultWalshCounterexamplePhi k x| ≤ 1 := by
    intro k x
    match k with
    | 0 => exact (MeasureTheory.abs_rademacherFun 1 x).le
    | 1 => exact (MeasureTheory.abs_rademacherFun 2 x).le
    | 2 =>
      change |MeasureTheory.rademacherFun 1 x * MeasureTheory.rademacherFun 2 x| ≤ 1
      rw [abs_mul, MeasureTheory.abs_rademacherFun, MeasureTheory.abs_rademacherFun, mul_one]
    | m + 3 => exact (MeasureTheory.abs_rademacherFun (m + 3) x).le
  refine ⟨Φ, twoMultWalshCounterexamplePhi, A, fun _ ↦ 1, isPaperYoungFunction_rpow (by norm_num),
    hmeas_phi, hbd_phi, isDMultiplicative_twoMultWalshCounterexamplePhi, ?_⟩
  have herr0 : dMultErrorInf unitIcoMeasure (fun _ ↦ -1) (fun _ ↦ 1)
      twoMultWalshCounterexamplePhi 2 = 0 :=
    (dMultErrorInf_eq_zero_iff unitIcoMeasure (fun _ ↦ ⟨by norm_num, by norm_num⟩)
      twoMultWalshCounterexamplePhi 2).mpr isDMultiplicative_twoMultWalshCounterexamplePhi
  have hprod0 : ∀ x : ℝ, prodSubset twoMultWalshCounterexamplePhi (A 0) x =
      MeasureTheory.rademacherFun 1 x * MeasureTheory.rademacherFun 2 x := fun x ↦ by
    simp [A, prodSubset_def, Finset.prod_pair (by decide : (0 : ℕ) ≠ 1),
      twoMultWalshCounterexamplePhi]
  have hprod1 : ∀ x : ℝ, prodSubset twoMultWalshCounterexamplePhi (A 1) x =
      MeasureTheory.rademacherFun 1 x * MeasureTheory.rademacherFun 2 x := fun x ↦ by
    simp [A, prodSubset_def, twoMultWalshCounterexamplePhi]
  have hr_abs : ∀ x : ℝ,
      |MeasureTheory.rademacherFun 1 x * MeasureTheory.rademacherFun 2 x| = 1 := fun x ↦ by
    rw [abs_mul, MeasureTheory.abs_rademacherFun, MeasureTheory.abs_rademacherFun, mul_one]
  have hf0 : (Finset.univ.filter (fun k : Fin 2 ↦ k.1 < (0 : Fin 3).1)) = ∅ := by decide
  have hf1 : (Finset.univ.filter (fun k : Fin 2 ↦ k.1 < (1 : Fin 3).1)) = {0} := by decide
  have hf2 : (Finset.univ.filter (fun k : Fin 2 ↦ k.1 < (2 : Fin 3).1)) = {0, 1} := by decide
  have hlhs : ∫ x, Φ ‖∑ k : Fin 2, prodSubset twoMultWalshCounterexamplePhi (A k) x • (1 : ℝ)‖
      ∂unitIcoMeasure = 16 := by
    have hpt : ∀ x : ℝ,
        Φ ‖∑ k : Fin 2, prodSubset twoMultWalshCounterexamplePhi (A k) x • (1 : ℝ)‖ = 16 := by
      intro x; rw [Fin.sum_univ_two, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hprod0, hprod1,
        ← two_mul, Real.norm_eq_abs, abs_mul, hr_abs, mul_one]; norm_num [Φ]
    simp_rw [hpt]; rw [integral_const]; simp
  have hlhs_max : ∫ x, Φ (⨆ j : Fin 3, ‖∑ k ∈ Finset.univ.filter (fun k : Fin 2 ↦ k.1 < j.1),
      prodSubset twoMultWalshCounterexamplePhi (A k) x • (1 : ℝ)‖) ∂unitIcoMeasure = 16 := by
    have hpt : ∀ x : ℝ, (⨆ j : Fin 3, ‖∑ k ∈ Finset.univ.filter (fun k : Fin 2 ↦ k.1 < j.1),
        prodSubset twoMultWalshCounterexamplePhi (A k) x • (1 : ℝ)‖) = 2 := fun x ↦ by
      rw [iSup_fin3, hf0, hf1, hf2, Finset.sum_empty, norm_zero, Finset.sum_singleton,
        Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
      simp only [smul_eq_mul, mul_one, hprod0, hprod1, ← two_mul, Real.norm_eq_abs, abs_mul, hr_abs]
      norm_num
    simp_rw [hpt]; rw [integral_const]; norm_num [Φ]
  have hw0 : ∀ x : ℝ, MeasureTheory.walshFun (∑ i ∈ A 0, 2 ^ i) x =
      MeasureTheory.rademacherFun 1 x * MeasureTheory.rademacherFun 2 x := fun x ↦ by
    rw [show (∑ i ∈ A 0, 2 ^ i) = ∑ j ∈ ({0, 1} : Finset ℕ), 2 ^ j by decide,
      ← prod_rademacherFun_eq_walshFun, Finset.prod_pair (by decide)]
  have hw1 : ∀ x : ℝ, MeasureTheory.walshFun (∑ i ∈ A 1, 2 ^ i) x =
      MeasureTheory.rademacherFun 3 x := fun x ↦ by
    rw [show (∑ i ∈ A 1, 2 ^ i) = ∑ j ∈ ({2} : Finset ℕ), 2 ^ j by decide,
      ← prod_rademacherFun_eq_walshFun, Finset.prod_singleton]
  have hrhs : ∫ x, Φ ‖∑ k : Fin 2,
      MeasureTheory.walshFun (∑ i ∈ A k, 2 ^ i) x • (1 : ℝ)‖ ∂unitIcoMeasure = 8 := by
    rw [unitIcoMeasure_def, setIntegral_congr_set Ioo_ae_eq_Ico.symm]
    have hpt : ∀ x : ℝ, Φ ‖∑ k : Fin 2, MeasureTheory.walshFun (∑ i ∈ A k, 2 ^ i) x • (1 : ℝ)‖ =
        (fun v : Fin 3 → ℝ ↦ |v 0 * v 1 + v 2| ^ (4 : ℝ))
          (fun k : Fin 3 ↦ MeasureTheory.rademacherFun (k.1 + 1) x) := fun x ↦ by
      rw [Fin.sum_univ_two, hw0, hw1]; simp [Φ, Real.norm_eq_abs]
    simp_rw [hpt]
    rw [integral_rademacher_comp_eq_finBool 3 (fun v ↦ |v 0 * v 1 + v 2| ^ (4 : ℝ)), sum_fin3_bool]
    norm_num
  have hrhs_max : ∫ x, Φ (⨆ j : Fin 3, ‖∑ k ∈ Finset.univ.filter (fun k : Fin 2 ↦ k.1 < j.1),
      MeasureTheory.walshFun (∑ i ∈ A k, 2 ^ i) x • (1 : ℝ)‖) ∂unitIcoMeasure = 17 / 2 := by
    rw [unitIcoMeasure_def, setIntegral_congr_set Ioo_ae_eq_Ico.symm]
    have hpt : ∀ x : ℝ, Φ (⨆ j : Fin 3, ‖∑ k ∈ Finset.univ.filter (fun k : Fin 2 ↦ k.1 < j.1),
          MeasureTheory.walshFun (∑ i ∈ A k, 2 ^ i) x • (1 : ℝ)‖) =
        (fun v : Fin 3 → ℝ ↦ (max 0 (max |v 0 * v 1| |v 0 * v 1 + v 2|)) ^ (4 : ℝ))
          (fun k : Fin 3 ↦ MeasureTheory.rademacherFun (k.1 + 1) x) := fun x ↦ by
      dsimp only [Φ]; congr 1
      rw [iSup_fin3, hf0, hf1, hf2, Finset.sum_empty, norm_zero, Finset.sum_singleton,
        Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), hw0, hw1]
      simp [Real.norm_eq_abs]
    simp_rw [hpt]
    rw [integral_rademacher_comp_eq_finBool 3
      (fun v ↦ (max 0 (max |v 0 * v 1| |v 0 * v 1 + v 2|)) ^ (4 : ℝ)), sum_fin3_bool]
    norm_num
  refine ⟨herr0, ?_, ?_, by rw [herr0, hrhs, hlhs]; norm_num,
    by rw [herr0, hrhs_max, hlhs_max]; norm_num⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  · intro k; fin_cases k <;> simp [A]

private lemma prodSubset_rademacherFun_eq_walshFun {N : ℕ} (S : Finset (Fin N)) (x : ℝ) :
    prodSubset (fun (k : Fin N) y ↦ MeasureTheory.rademacherFun (k.1 + 1) y) S x =
      MeasureTheory.walshFun (∑ i ∈ S, 2 ^ i.1) x := by
  rw [prodSubset_def, show (∏ i ∈ S, MeasureTheory.rademacherFun (i.1 + 1) x) =
      ∏ j ∈ S.map Fin.valEmbedding, MeasureTheory.rademacherFun (j + 1) x by simp,
    prod_rademacherFun_eq_walshFun,
    show (∑ j ∈ S.map Fin.valEmbedding, 2 ^ j) = ∑ i ∈ S, 2 ^ i.1 by simp]

section WalshChaosDomination

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Corollary 1.2 (`\label{C2}`, `\eqref{x17}`) with classical Walsh functions (`n ≤ d`)**:
When `n ≤ d`, every maximal Banach-space-valued multiplicative chaos sum on `Fin n` is dominated
by the corresponding classical Walsh (`walshFun`) sum on `(0, 1)` with factor `1 + μ_d(φ)`. -/
theorem chaos_walshFun_max_convex_domination_of_le_dim {n m d J : ℕ} (hnd : n ≤ d)
    {φ : Fin n → Ω → ℝ} (hφ_meas : ∀ k, Measurable (φ k)) (hφ_bd : ∀ k ω, |φ k ω| ≤ 1)
    {A : Fin m → Finset (Fin n)} (hA : ∀ k, (A k).Nonempty) (b : Fin (J + 1) → Fin m → X)
    {Φ : ℝ → ℝ} (hΦ_conv : ConvexOn ℝ (Set.Ici 0) Φ) (hΦ_mono : MonotoneOn Φ (Set.Ici 0))
    (hΦ_nn : ∀ t ≥ 0, 0 ≤ Φ t) :
    ∫ ω, Φ (⨆ j : Fin (J + 1), ‖∑ k : Fin m, prodSubset φ (A k) ω • b j k‖) ∂μ ≤
      (1 + dMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ d) *
        ∫ x in Set.Ioo (0 : ℝ) 1, Φ (⨆ j : Fin (J + 1),
          ‖∑ k : Fin m, MeasureTheory.walshFun (∑ i ∈ A k, 2 ^ i.1) x • b j k‖) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [← setIntegral_congr_set Ioo_ae_eq_Ico.symm, ← unitIcoMeasure_def]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, norm_zero, ciSup_const, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    nlinarith [dMultError_nonneg μ (A := fun _ ↦ -1) (B := fun _ ↦ 1)
      (fun _ ↦ ⟨by norm_num, by norm_num⟩) φ d, hΦ_nn 0 le_rfl]
  · obtain ⟨i₀, _⟩ := hA ⟨0, hm⟩
    have hn : 1 ≤ n := by have := i₀.2; omega
    let 𝒜₀ : Fin (J + 1) → Finset (Finset (Fin n)) := fun _ ↦ Finset.univ.image A
    let c₀ : Fin (J + 1) → Finset (Fin n) → X := fun j S ↦
      ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ A k = S), b j k
    let rN : Fin n → ℝ → ℝ := fun k x ↦ MeasureTheory.rademacherFun (k.1 + 1) x
    have hr_meas : ∀ k, Measurable (rN k) := fun k ↦ MeasureTheory.measurable_rademacherFun _
    have hr_val : ∀ k x, rN k x ∈ ({-1, 1} : Set ℝ) := fun k x ↦ by
      simpa [or_comm] using eq_or_eq_neg_of_abs_eq (MeasureTheory.abs_rademacherFun (k.1 + 1) x)
    have hr_mult := isDMultiplicative_rademacherFun_unitIco n
    have hr_indep : IsDIndependent n unitIcoMeasure rN :=
      isDIndependent_of_twoValued_of_isDMultiplicative (a := fun _ ↦ -1) (b := fun _ ↦ 1) hr_meas
        (fun _ ↦ ⟨by norm_num, by norm_num⟩) hr_val hr_mult
    have hdom := extreme_inequality_rademacher_of_eq_dim (μ := μ) (μ' := unitIcoMeasure)
      hn hφ_meas hφ_bd hr_meas hr_val
      (fun k ↦ by simpa [prodSubset_singleton] using hr_mult {k} ⟨k, by simp⟩ hn) hr_indep
      (isSeparatelyConvex_comp_iSup_norm_quasiPoly 𝒜₀ c₀ hΦ_conv hΦ_mono)
      (fun t ↦ hΦ_nn _ (le_ciSup_of_le (Set.finite_range _).bddAbove (0 : Fin (J + 1))
        (norm_nonneg (quasiPoly (𝒜₀ 0) (c₀ 0) t))))
    have hrew : ∀ ψ : Fin n → ℝ, Φ (⨆ j : Fin (J + 1), ‖quasiPoly (𝒜₀ j) (c₀ j) ψ‖) =
        Φ (⨆ j : Fin (J + 1), ‖∑ k : Fin m, (∏ i ∈ A k, ψ i) • b j k‖) := fun ψ ↦ by
      dsimp only [𝒜₀, c₀]; congr 1; exact iSup_congr fun j ↦ by simp only [← chaos_sum_eq_quasiPoly]
    dsimp only [rN] at hdom
    simp_rw [hrew, ← prodSubset_def, prodSubset_rademacherFun_eq_walshFun] at hdom
    rw [unitIcoMeasure_def, setIntegral_congr_set Ioo_ae_eq_Ico.symm] at hdom
    have herr_mono := dMultError_mono μ (A := fun _ ↦ -1) (B := fun _ ↦ 1)
      (fun _ ↦ ⟨by norm_num, by norm_num⟩) φ hnd
    exact hdom.trans (mul_le_mul_of_nonneg_right (by linarith)
      (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
        hΦ_nn _ (le_ciSup_of_le (Set.finite_range _).bddAbove 0 (norm_nonneg _))))

/-- **Corollary 1.2 (`\label{C2}`, `\eqref{x14}`) with classical Walsh functions (`n ≤ d`)**:
When `n ≤ d`, every Banach-space-valued multiplicative chaos sum on `Fin n` is dominated by the
corresponding classical Walsh (`walshFun`) sum on `(0, 1)` with factor `1 + μ_d(φ)`. -/
theorem chaos_walshFun_convex_domination_of_le_dim {n m d : ℕ} (hnd : n ≤ d) {φ : Fin n → Ω → ℝ}
    (hφ_meas : ∀ k, Measurable (φ k)) (hφ_bd : ∀ k ω, |φ k ω| ≤ 1)
    {A : Fin m → Finset (Fin n)} (hA : ∀ k, (A k).Nonempty) (b : Fin m → X) {Φ : ℝ → ℝ}
    (hΦ_conv : ConvexOn ℝ (Set.Ici 0) Φ) (hΦ_mono : MonotoneOn Φ (Set.Ici 0))
    (hΦ_nn : ∀ t ≥ 0, 0 ≤ Φ t) :
    ∫ ω, Φ ‖∑ k : Fin m, prodSubset φ (A k) ω • b k‖ ∂μ ≤
      (1 + dMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ d) *
        ∫ x in Set.Ioo (0 : ℝ) 1,
          Φ ‖∑ k : Fin m, MeasureTheory.walshFun (∑ i ∈ A k, 2 ^ i.1) x • b k‖ := by
  simpa using chaos_walshFun_max_convex_domination_of_le_dim (μ := μ) (J := 0) hnd hφ_meas hφ_bd hA
    (fun _ ↦ b) hΦ_conv hΦ_mono hΦ_nn

/-- **Corollary 1.2 (`\label{C2}`, `\eqref{x17}`) for infinite sequences (`d = ∞`)**:
For any bounded measurable sequence `φ : ℕ → Ω → ℝ` (`|φ n ω| ≤ 1`) with finite `∞`-multiplicative
error `infMultError μ (-1) 1 φ < ⊤`, every maximal Banach-space-valued chaos sum is dominated by
the classical Walsh (`walshFun`) chaos sum on `(0, 1)` with factor
`1 + (infMultError μ (-1) 1 φ).toReal`. -/
theorem chaos_walshFun_max_convex_domination_of_infMultError {m J : ℕ} {φ : ℕ → Ω → ℝ}
    (hφ_meas : ∀ n, Measurable (φ n)) (hφ_bd : ∀ n ω, |φ n ω| ≤ 1)
    (herr : infMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ < ⊤) {A : Fin m → Finset ℕ}
    (hA : ∀ k, (A k).Nonempty) (b : Fin (J + 1) → Fin m → X) {Φ : ℝ → ℝ}
    (hΦ_conv : ConvexOn ℝ (Set.Ici 0) Φ) (hΦ_mono : MonotoneOn Φ (Set.Ici 0))
    (hΦ_nn : ∀ t ≥ 0, 0 ≤ Φ t) :
    ∫ ω, Φ (⨆ j : Fin (J + 1), ‖∑ k : Fin m, prodSubset φ (A k) ω • b j k‖) ∂μ ≤
      (1 + (infMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ).toReal) *
        ∫ x in Set.Ioo (0 : ℝ) 1, Φ (⨆ j : Fin (J + 1),
          ‖∑ k : Fin m, MeasureTheory.walshFun (∑ i ∈ A k, 2 ^ i) x • b j k‖) := by
  let N : ℕ := (Finset.univ.biUnion A).sup id + 1
  have hltN : ∀ (k : Fin m), ∀ i ∈ A k, i < N := fun k i hi ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hi⟩))
  let liftA : Fin m → Finset (Fin N) := fun k ↦ Finset.univ.filter fun i : Fin N ↦ i.1 ∈ A k
  have hmap_lift : ∀ k : Fin m, (liftA k).map Fin.valEmbedding = A k := fun k ↦ by
    ext i; simp only [liftA, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    exact ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hi ↦ ⟨⟨i, hltN k i hi⟩, hi, rfl⟩⟩
  have hlift_ne : ∀ k : Fin m, (liftA k).Nonempty := fun k ↦
    let ⟨i₀, hi₀⟩ := hA k; ⟨⟨i₀, hltN k i₀ hi₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  have hdom := chaos_walshFun_max_convex_domination_of_le_dim (μ := μ) (n := N) (d := N) le_rfl
    (fun i : Fin N ↦ hφ_meas i.1) (fun (i : Fin N) ω ↦ hφ_bd i.1 ω) hlift_ne b
    hΦ_conv hΦ_mono hΦ_nn
  simp_rw [show ∀ (k : Fin m) (ω : Ω), prodSubset (fun i : Fin N ↦ φ i.1) (liftA k) ω =
      prodSubset φ (A k) ω from fun k ω ↦ by
        rw [prodSubset_def, prodSubset_def, ← hmap_lift k, Finset.prod_map]; rfl,
    show ∀ k : Fin m, (∑ i ∈ liftA k, 2 ^ i.1) = ∑ i ∈ A k, 2 ^ i from fun k ↦ by
      rw [← hmap_lift k, Finset.sum_map]; rfl] at hdom
  have herr_le : dMultError μ (fun _ ↦ -1) (fun _ ↦ 1) (fun i : Fin N ↦ φ i.1) N ≤
      (infMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ).toReal := by
    let ℱN := Finset.univ.powerset.filter (fun S : Finset (Fin N) ↦ S.Nonempty ∧ S.card ≤ N)
    let f_emb : ℱN → {T : Finset ℕ // T.Nonempty} :=
      fun S ↦ ⟨S.1.map Fin.valEmbedding, (Finset.mem_filter.mp S.2).2.1.map⟩
    let g_emb : {T : Finset ℕ // T.Nonempty} → ENNReal :=
      fun T ↦ ENNReal.ofReal |∫ ω, prodSubset φ T.1 ω ∂μ|
    rw [← ENNReal.toReal_ofReal (dMultError_nonneg μ (fun _ ↦ ⟨by norm_num, by norm_num⟩) _ N)]
    refine ENNReal.toReal_mono herr.ne ?_
    rw [dMultError_def, multErrorSet_def, infMultError_def,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by simp [truncScale_def, abs_nonneg]),
      Finset.filter_true_of_mem (fun S hS ↦ (Finset.mem_filter.mp hS).2.1)]
    simp only [truncScale_def, neg_neg, min_self, inv_one, Finset.prod_const_one, one_mul]
    rw [← Finset.sum_coe_sort ℱN, Finset.sum_congr rfl fun S _ ↦ (by
      simp only [g_emb, show prodSubset (fun i : Fin N ↦ φ i.1) S.1 = prodSubset φ (f_emb S).1
        by ext ω; simp [f_emb, prodSubset_def]] :
      ENNReal.ofReal |∫ ω, prodSubset (fun i : Fin N ↦ φ i.1) S.1 ω ∂μ| = g_emb (f_emb S))]
    exact (Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext (Finset.map_injective
      Fin.valEmbedding (congrArg Subtype.val h))).symm.trans_le (sum_le_tsum _)
  exact hdom.trans (mul_le_mul_of_nonneg_right (by linarith)
    (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
      hΦ_nn _ (le_ciSup_of_le (Set.finite_range _).bddAbove 0 (norm_nonneg _))))

/-- **Corollary 1.2 (`\label{C2}`, `\eqref{x14}`) for infinite sequences (`d = ∞`)**:
For any bounded measurable sequence `φ : ℕ → Ω → ℝ` (`|φ n ω| ≤ 1`) with finite `∞`-multiplicative
error `infMultError μ (-1) 1 φ < ⊤`, every Banach-space-valued chaos sum is dominated by the
classical Walsh (`walshFun`) chaos sum on `(0, 1)` with factor
`1 + (infMultError μ (-1) 1 φ).toReal`. -/
theorem chaos_walshFun_convex_domination_of_infMultError {m : ℕ} {φ : ℕ → Ω → ℝ}
    (hφ_meas : ∀ n, Measurable (φ n)) (hφ_bd : ∀ n ω, |φ n ω| ≤ 1)
    (herr : infMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ < ⊤) {A : Fin m → Finset ℕ}
    (hA : ∀ k, (A k).Nonempty) (b : Fin m → X) {Φ : ℝ → ℝ}
    (hΦ_conv : ConvexOn ℝ (Set.Ici 0) Φ) (hΦ_mono : MonotoneOn Φ (Set.Ici 0))
    (hΦ_nn : ∀ t ≥ 0, 0 ≤ Φ t) :
    ∫ ω, Φ ‖∑ k : Fin m, prodSubset φ (A k) ω • b k‖ ∂μ ≤
      (1 + (infMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ).toReal) *
        ∫ x in Set.Ioo (0 : ℝ) 1,
          Φ ‖∑ k : Fin m, MeasureTheory.walshFun (∑ i ∈ A k, 2 ^ i) x • b k‖ := by
  simpa using chaos_walshFun_max_convex_domination_of_infMultError (μ := μ) (J := 0) hφ_meas hφ_bd
    herr hA (fun _ ↦ b) hΦ_conv hΦ_mono hΦ_nn

/-- **Corollary 1.2 (`\label{C2}`, `\eqref{x17}`) for a.e.-bounded infinite sequences (`d = ∞`)**:
Matching the `‖φ_n‖_∞ ≤ 1` hypothesis of Corollary 1.2, every maximal Banach-space-valued chaos sum
is dominated by the classical Walsh (`walshFun`) chaos sum on `(0, 1)` with factor
`1 + (infMultError μ (-1) 1 φ).toReal`. -/
theorem chaos_walshFun_max_convex_domination_of_infMultError_ae {m J : ℕ} {φ : ℕ → Ω → ℝ}
    (hφ_meas : ∀ n, Measurable (φ n)) (hφ_bd : ∀ n, ∀ᵐ ω ∂μ, |φ n ω| ≤ 1)
    (herr : infMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ < ⊤) {A : Fin m → Finset ℕ}
    (hA : ∀ k, (A k).Nonempty) (b : Fin (J + 1) → Fin m → X) {Φ : ℝ → ℝ}
    (hΦ_conv : ConvexOn ℝ (Set.Ici 0) Φ) (hΦ_mono : MonotoneOn Φ (Set.Ici 0))
    (hΦ_nn : ∀ t ≥ 0, 0 ≤ Φ t) :
    ∫ ω, Φ (⨆ j : Fin (J + 1), ‖∑ k : Fin m, prodSubset φ (A k) ω • b j k‖) ∂μ ≤
      (1 + (infMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ).toReal) *
        ∫ x in Set.Ioo (0 : ℝ) 1, Φ (⨆ j : Fin (J + 1),
          ‖∑ k : Fin m, MeasureTheory.walshFun (∑ i ∈ A k, 2 ^ i) x • b j k‖) := by
  let φ' : ℕ → Ω → ℝ := fun n ω ↦ max (-1 : ℝ) (min (1 : ℝ) (φ n ω))
  have hφ'_meas : ∀ n, Measurable (φ' n) :=
    fun n ↦ measurable_const.max (measurable_const.min (hφ_meas n))
  have hφ'_bd : ∀ n ω, |φ' n ω| ≤ 1 := fun n ω ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hall : ∀ᵐ ω ∂μ, ∀ n : ℕ, φ' n ω = φ n ω :=
    ae_all_iff.mpr fun n ↦ (hφ_bd n).mono fun ω hω ↦ by
      rcases abs_le.mp hω with ⟨hl, hr⟩
      simp [φ', min_eq_right hr, max_eq_right hl]
  have herr_eq : infMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ' =
      infMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ := by
    simp only [infMultError_def]
    refine tsum_congr fun S ↦ ?_
    have hint_S : ∫ ω, prodSubset φ' S.1 ω ∂μ = ∫ ω, prodSubset φ S.1 ω ∂μ :=
      integral_congr_ae (hall.mono fun ω hω ↦ prodSubset_congr ω fun k _ ↦ hω k)
    rw [hint_S]
  have hint_eq : ∫ ω, Φ (⨆ j : Fin (J + 1), ‖∑ k : Fin m, prodSubset φ' (A k) ω • b j k‖) ∂μ =
      ∫ ω, Φ (⨆ j : Fin (J + 1), ‖∑ k : Fin m, prodSubset φ (A k) ω • b j k‖) ∂μ :=
    integral_congr_ae (hall.mono fun ω hω ↦ congrArg Φ (iSup_congr fun j ↦ congrArg norm
      (Finset.sum_congr rfl fun k _ ↦
        congrArg (· • b j k) (prodSubset_congr ω fun i _ ↦ hω i))))
  have herr' : infMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ' < ⊤ := by rwa [herr_eq]
  have hdom := chaos_walshFun_max_convex_domination_of_infMultError hφ'_meas hφ'_bd herr'
    hA b hΦ_conv hΦ_mono hΦ_nn
  rwa [hint_eq, herr_eq] at hdom

/-- **Corollary 1.2 (`\label{C2}`, `\eqref{x14}`) for a.e.-bounded infinite sequences (`d = ∞`)**:
Matching the `‖φ_n‖_∞ ≤ 1` hypothesis of Corollary 1.2, every Banach-space-valued chaos sum is
dominated by the classical Walsh (`walshFun`) chaos sum on `(0, 1)` with factor
`1 + (infMultError μ (-1) 1 φ).toReal`. -/
theorem chaos_walshFun_convex_domination_of_infMultError_ae {m : ℕ} {φ : ℕ → Ω → ℝ}
    (hφ_meas : ∀ n, Measurable (φ n)) (hφ_bd : ∀ n, ∀ᵐ ω ∂μ, |φ n ω| ≤ 1)
    (herr : infMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ < ⊤) {A : Fin m → Finset ℕ}
    (hA : ∀ k, (A k).Nonempty) (b : Fin m → X) {Φ : ℝ → ℝ}
    (hΦ_conv : ConvexOn ℝ (Set.Ici 0) Φ) (hΦ_mono : MonotoneOn Φ (Set.Ici 0))
    (hΦ_nn : ∀ t ≥ 0, 0 ≤ Φ t) :
    ∫ ω, Φ ‖∑ k : Fin m, prodSubset φ (A k) ω • b k‖ ∂μ ≤
      (1 + (infMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ).toReal) *
        ∫ x in Set.Ioo (0 : ℝ) 1,
          Φ ‖∑ k : Fin m, MeasureTheory.walshFun (∑ i ∈ A k, 2 ^ i) x • b k‖ := by
  simpa using chaos_walshFun_max_convex_domination_of_infMultError_ae (μ := μ) (J := 0) hφ_meas
    hφ_bd herr hA (fun _ ↦ b) hΦ_conv hΦ_mono hΦ_nn

/-- **Corollary 1.2 (`\label{C2}`, `\eqref{x17}`) literal maximal partial-sum inequality
(`d = ∞`)**:
For any a.e.-bounded measurable sequence `φ : ℕ → Ω → ℝ` (`∀ n, ∀ᵐ ω, |φ n ω| ≤ 1`) with finite
`∞`-multiplicative error, the maximal partial-sum norm of a Banach-space-valued chaos sum is
dominated by the corresponding classical Walsh (`walshFun`) maximal partial-sum norm. -/
theorem chaos_walshFun_partialSum_max_convex_domination_of_infMultError {m : ℕ} {φ : ℕ → Ω → ℝ}
    (hφ_meas : ∀ n, Measurable (φ n)) (hφ_bd : ∀ n, ∀ᵐ ω ∂μ, |φ n ω| ≤ 1)
    (herr : infMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ < ⊤) {A : Fin m → Finset ℕ}
    (hA : ∀ k, (A k).Nonempty) (b : Fin m → X) {Φ : ℝ → ℝ}
    (hΦ_conv : ConvexOn ℝ (Set.Ici 0) Φ) (hΦ_mono : MonotoneOn Φ (Set.Ici 0))
    (hΦ_nn : ∀ t ≥ 0, 0 ≤ Φ t) :
    ∫ ω, Φ (⨆ j : Fin (m + 1), ‖∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1),
        prodSubset φ (A k) ω • b k‖) ∂μ ≤
      (1 + (infMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ).toReal) *
        ∫ x in Set.Ioo (0 : ℝ) 1, Φ (⨆ j : Fin (m + 1),
          ‖∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1),
            MeasureTheory.walshFun (∑ i ∈ A k, 2 ^ i) x • b k‖) := by
  let b_part : Fin (m + 1) → Fin m → X := fun j k ↦ if k.1 < j.1 then b k else 0
  have hsum : ∀ (c : Fin m → ℝ) (j : Fin (m + 1)),
      (∑ k : Fin m, c k • b_part j k) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1), c k • b k := fun c j ↦ by
    simp [b_part, smul_ite, Finset.sum_filter]
  simpa only [hsum] using chaos_walshFun_max_convex_domination_of_infMultError_ae (μ := μ) (J := m)
    hφ_meas hφ_bd herr hA b_part hΦ_conv hΦ_mono hΦ_nn

/-- **Corollary 1.2 (`\label{C2}`, `\eqref{x17}`) for multiplicative systems (`μ_∞(φ) = 0`)**:
For any bounded multiplicative system `φ : ℕ → Ω → ℝ` (`|φ n ω| ≤ 1`), maximal Banach-space-valued
chaos sums are dominated with constant `1` by classical Walsh (`walshFun`) chaos sums. -/
theorem chaos_walshFun_max_convex_domination_of_multiplicative {m J : ℕ} {φ : ℕ → Ω → ℝ}
    (hφ_meas : ∀ n, Measurable (φ n)) (hφ_bd : ∀ n ω, |φ n ω| ≤ 1)
    (hφ_mult : IsMultiplicativeSystem μ φ) {A : Fin m → Finset ℕ} (hA : ∀ k, (A k).Nonempty)
    (b : Fin (J + 1) → Fin m → X) {Φ : ℝ → ℝ}
    (hΦ_conv : ConvexOn ℝ (Set.Ici 0) Φ) (hΦ_mono : MonotoneOn Φ (Set.Ici 0))
    (hΦ_nn : ∀ t ≥ 0, 0 ≤ Φ t) :
    ∫ ω, Φ (⨆ j : Fin (J + 1), ‖∑ k : Fin m, prodSubset φ (A k) ω • b j k‖) ∂μ ≤
      ∫ x in Set.Ioo (0 : ℝ) 1, Φ (⨆ j : Fin (J + 1),
        ‖∑ k : Fin m, MeasureTheory.walshFun (∑ i ∈ A k, 2 ^ i) x • b j k‖) := by
  have herr0 : infMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ = 0 := by
    rw [infMultError_def, tsum_eq_zero_iff]; intro S; simp [hφ_mult S.1 S.2]
  have herr_lt : infMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ < ⊤ := by
    rw [herr0]; exact ENNReal.zero_lt_top
  simpa [herr0] using chaos_walshFun_max_convex_domination_of_infMultError hφ_meas hφ_bd
    herr_lt hA b hΦ_conv hΦ_mono hΦ_nn

/-- **Corollary 1.2 (`\label{C2}`, `\eqref{x14}`) for multiplicative systems (`μ_∞(φ) = 0`)**:
For any bounded multiplicative system `φ : ℕ → Ω → ℝ` (`|φ n ω| ≤ 1`), Banach-space-valued chaos
sums are dominated with constant `1` by classical Walsh (`walshFun`) chaos sums. -/
theorem chaos_walshFun_convex_domination_of_multiplicative {m : ℕ} {φ : ℕ → Ω → ℝ}
    (hφ_meas : ∀ n, Measurable (φ n)) (hφ_bd : ∀ n ω, |φ n ω| ≤ 1)
    (hφ_mult : IsMultiplicativeSystem μ φ) {A : Fin m → Finset ℕ} (hA : ∀ k, (A k).Nonempty)
    (b : Fin m → X) {Φ : ℝ → ℝ}
    (hΦ_conv : ConvexOn ℝ (Set.Ici 0) Φ) (hΦ_mono : MonotoneOn Φ (Set.Ici 0))
    (hΦ_nn : ∀ t ≥ 0, 0 ≤ Φ t) :
    ∫ ω, Φ ‖∑ k : Fin m, prodSubset φ (A k) ω • b k‖ ∂μ ≤
      ∫ x in Set.Ioo (0 : ℝ) 1,
        Φ ‖∑ k : Fin m, MeasureTheory.walshFun (∑ i ∈ A k, 2 ^ i) x • b k‖ := by
  simpa using chaos_walshFun_max_convex_domination_of_multiplicative (μ := μ) (J := 0) hφ_meas
    hφ_bd hφ_mult hA (fun _ ↦ b) hΦ_conv hΦ_mono hΦ_nn

/-- **Corollary 1.2 (`\label{C2}`, `\eqref{x17}`) literal maximal partial-sum inequality for
multiplicative systems (`μ_∞(φ) = 0`)**:
For any a.e.-bounded multiplicative system `φ : ℕ → Ω → ℝ` (`∀ n, ∀ᵐ ω, |φ n ω| ≤ 1`), the maximal
partial-sum norm of a Banach-space-valued chaos sum is dominated with constant `1` by the classical
Walsh (`walshFun`) maximal partial-sum norm. -/
theorem chaos_walshFun_partialSum_max_convex_domination_of_multiplicative {m : ℕ} {φ : ℕ → Ω → ℝ}
    (hφ_meas : ∀ n, Measurable (φ n)) (hφ_bd : ∀ n, ∀ᵐ ω ∂μ, |φ n ω| ≤ 1)
    (hφ_mult : IsMultiplicativeSystem μ φ) {A : Fin m → Finset ℕ} (hA : ∀ k, (A k).Nonempty)
    (b : Fin m → X) {Φ : ℝ → ℝ}
    (hΦ_conv : ConvexOn ℝ (Set.Ici 0) Φ) (hΦ_mono : MonotoneOn Φ (Set.Ici 0))
    (hΦ_nn : ∀ t ≥ 0, 0 ≤ Φ t) :
    ∫ ω, Φ (⨆ j : Fin (m + 1), ‖∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1),
        prodSubset φ (A k) ω • b k‖) ∂μ ≤
      ∫ x in Set.Ioo (0 : ℝ) 1, Φ (⨆ j : Fin (m + 1),
        ‖∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1),
          MeasureTheory.walshFun (∑ i ∈ A k, 2 ^ i) x • b k‖) := by
  have herr0 : infMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ = 0 :=
    infMultError_eq_zero_of_isMultiplicativeSystem μ (fun _ ↦ ⟨by norm_num, by norm_num⟩) hφ_mult
  have herr_lt : infMultError μ (fun _ ↦ -1) (fun _ ↦ 1) φ < ⊤ := by
    rw [herr0]; exact ENNReal.zero_lt_top
  simpa [herr0] using chaos_walshFun_partialSum_max_convex_domination_of_infMultError hφ_meas hφ_bd
    herr_lt hA b hΦ_conv hΦ_mono hΦ_nn

end WalshChaosDomination

end Papers.arxiv_2212_05431

end
