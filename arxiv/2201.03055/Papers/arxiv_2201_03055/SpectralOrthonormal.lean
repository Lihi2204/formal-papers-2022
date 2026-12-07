module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Grover, Sushil Singla,
   "Subdifferential set of the joint numerical radius of a tuple of matrices", arXiv:2201.03055v2,
   https://arxiv.org/abs/2201.03055, DOI: https://doi.org/10.1080/03081087.2022.2119194.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Spectral Orthonormalization of Finite-Dimensional Convex Rank-One Combinations

Provides `Papers.arxiv_2201_03055.exists_orthonormal_combo_of_unit_combo`, which replaces any finite
convex combination of unit vectors in a finite-dimensional subspace `ℋ₁ ≤ ℋ` by a convex
combination of **orthonormal** vectors in `ℋ₁` (at most `min h (dim ℋ₁)` in number) inducing the
exact same quadratic-form functional `∑ i, t_i ⟪A x_i, B x_i⟫` for all bounded linear operators
`A, B : ℋ →L[ℂ] 𝒦`.

Used to establish the orthonormal witness and `dim ℋ₁` / `dim ℋ` bounds in the Section 2
Hilbert-space subspace orthogonality result of `arXiv:2201.03055v2`.
-/

public section

noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2201_03055

/-- Given `h ≥ 1` unit vectors `x : Fin h → ℋ` in a finite-dimensional subspace `ℋ₁ : Submodule ℂ ℋ`
and positive weights `t : Fin h → ℝ` summing to `1`, there exist `1 ≤ m ≤ min h (finrank ℂ ℋ₁)`,
an orthonormal family `u : Fin m → ℋ` in `ℋ₁`, and positive weights `s : Fin m → ℝ` summing to `1`
inducing the same weighted inner product `∑ i, t_i ⟪A x_i, B x_i⟫` for every `A, B : ℋ →L[ℂ] 𝒦`. -/
theorem exists_orthonormal_combo_of_unit_combo
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (ℋ₁ : Submodule ℂ ℋ) [FiniteDimensional ℂ ℋ₁]
    (h : ℕ) (x : Fin h → ℋ) (t : Fin h → ℝ)
    (_hh : 1 ≤ h)
    (hx_mem : ∀ i : Fin h, x i ∈ ℋ₁)
    (hx_norm : ∀ i : Fin h, ‖x i‖ = 1)
    (ht_pos : ∀ i : Fin h, 0 < t i)
    (ht_sum : (∑ i : Fin h, t i) = 1) :
    ∃ (m : ℕ) (u : Fin m → ℋ) (s : Fin m → ℝ),
      1 ≤ m ∧ m ≤ h ∧ m ≤ Module.finrank ℂ ℋ₁ ∧
      Orthonormal ℂ u ∧
      (∀ j : Fin m, u j ∈ ℋ₁) ∧
      (∀ j : Fin m, 0 < s j) ∧
      (∑ j : Fin m, s j) = 1 ∧
      ∀ {𝒦 : Type*} [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦]
        (A B : ℋ →L[ℂ] 𝒦),
        ∑ j : Fin m, (s j : ℂ) * ⟪A (u j), B (u j)⟫_ℂ =
          ∑ i : Fin h, (t i : ℂ) * ⟪A (x i), B (x i)⟫_ℂ := by
  let xSub : Fin h → ↥ℋ₁ := fun i ↦ ⟨x i, hx_mem i⟩
  let P : ↥ℋ₁ →ₗ[ℂ] ↥ℋ₁ :=
    { toFun := fun y ↦ ∑ i : Fin h, ((t i : ℂ) * ⟪xSub i, y⟫_ℂ) • xSub i
      map_add' := fun y₁ y₂ ↦ by
        simp only [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c y ↦ by
        simp only [inner_smul_right, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul]; ring_nf }
  have hP_symm : P.IsSymmetric := by
    intro y z
    simp only [P, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, sum_inner, inner_smul_left,
      inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [starRingEnd_apply, star_mul, Complex.star_def, Complex.conj_ofReal,
      ← inner_conj_symm (xSub i) y, Complex.conj_conj]
    ring
  let n₁ : ℕ := Module.finrank ℂ ↥ℋ₁
  let e : OrthonormalBasis (Fin n₁) ℂ ↥ℋ₁ := hP_symm.eigenvectorBasis rfl
  let lam : Fin n₁ → ℝ := hP_symm.eigenvalues rfl
  have hP_eigen (a : Fin n₁) : P (e a) = (lam a : ℂ) • e a :=
    hP_symm.apply_eigenvectorBasis rfl a
  have he_self (a : Fin n₁) : ⟪e a, e a⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), e.orthonormal.1 a]; simp
  have hlam_eq (a : Fin n₁) : lam a = ∑ i : Fin h, t i * ‖⟪xSub i, e a⟫_ℂ‖ ^ 2 := by
    have h1 : ⟪e a, P (e a)⟫_ℂ = (lam a : ℂ) := by
      rw [hP_eigen a, inner_smul_right, he_self a, mul_one]
    have h2 : ⟪e a, P (e a)⟫_ℂ = ∑ i : Fin h, ((t i * ‖⟪xSub i, e a⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      simp only [P, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, inner_smul_right]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc
        (t i : ℂ) * ⟪xSub i, e a⟫_ℂ * ⟪e a, xSub i⟫_ℂ =
            (t i : ℂ) * (⟪xSub i, e a⟫_ℂ * (starRingEnd ℂ) ⟪xSub i, e a⟫_ℂ) := by
          rw [← inner_conj_symm (xSub i) (e a), Complex.conj_conj]
          ring
        _ = (t i : ℂ) * ((‖⟪xSub i, e a⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        _ = ((t i * ‖⟪xSub i, e a⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul]
    have hre := congr_arg Complex.re (h1.symm.trans h2)
    simpa only [Complex.re_sum, Complex.ofReal_re] using hre
  have hlam_nonneg (a : Fin n₁) : 0 ≤ lam a := by
    rw [hlam_eq a]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (ht_pos i).le (sq_nonneg _)
  have hlam_sum : (∑ a : Fin n₁, lam a) = 1 := by
    calc
      ∑ a : Fin n₁, lam a = ∑ a : Fin n₁, ∑ i : Fin h, t i * ‖⟪xSub i, e a⟫_ℂ‖ ^ 2 :=
        Finset.sum_congr rfl fun a _ ↦ hlam_eq a
      _ = ∑ i : Fin h, t i * ∑ a : Fin n₁, ‖⟪e a, xSub i⟫_ℂ‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← inner_conj_symm (e a) (xSub i), Complex.norm_conj]
      _ = ∑ i : Fin h, t i * ‖xSub i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [e.sum_sq_norm_inner_right (xSub i)]
      _ = ∑ i : Fin h, t i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hx1 : ‖xSub i‖ = 1 := hx_norm i
        rw [hx1, one_pow, mul_one]
      _ = 1 := ht_sum
  let posIdx : Finset (Fin n₁) := Finset.univ.filter (fun a : Fin n₁ ↦ 0 < lam a)
  let m : ℕ := posIdx.card
  have hm_pos : 1 ≤ m := by
    rw [Nat.succ_le_iff, Finset.card_pos]
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : ∀ a : Fin n₁, lam a = 0 := fun a ↦ by
      have ha : a ∉ posIdx := hemp ▸ Finset.notMem_empty a
      simp only [posIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
      exact le_antisymm ha (hlam_nonneg a)
    have hsum0 : (∑ a : Fin n₁, lam a) = 0 := Finset.sum_eq_zero fun a _ ↦ hzero a
    linarith
  have hm_le_n₁ : m ≤ n₁ := by
    simpa [m] using Finset.card_le_univ posIdx
  let V : Submodule ℂ ↥ℋ₁ := Submodule.span ℂ (Set.range xSub)
  have hP_mem_V (y : ↥ℋ₁) : P y ∈ V := by
    change ∑ i : Fin h, ((t i : ℂ) * ⟪xSub i, y⟫_ℂ) • xSub i ∈ V
    exact Submodule.sum_mem V fun i _ ↦ V.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  have he_mem_V {a : Fin n₁} (ha : a ∈ posIdx) : e a ∈ V := by
    have hla : 0 < lam a := (Finset.mem_filter.mp ha).2
    have heq : e a = ((lam a : ℂ)⁻¹) • P (e a) := by
      rw [hP_eigen a, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hla.ne'), one_smul]
    rw [heq]
    exact V.smul_mem _ (hP_mem_V (e a))
  let iso := posIdx.orderIsoOfFin rfl
  have hm_le_h : m ≤ h := by
    classical
    let v : Fin m → ↥V := fun j ↦ ⟨e (iso j).1, he_mem_V (iso j).2⟩
    have hv_li : LinearIndependent ℂ v := by
      have horth : Orthonormal ℂ (fun j : Fin m ↦ (v j : ↥ℋ₁)) :=
        e.orthonormal.comp (fun j ↦ (iso j).1) (Subtype.val_injective.comp iso.injective)
      exact (horth.linearIndependent).of_comp V.subtype
    have hm_le_V : m ≤ Module.finrank ℂ V := by
      simpa using hv_li.fintype_card_le_finrank
    have hV_le_h : Module.finrank ℂ V ≤ h := by
      have hcard : Module.finrank ℂ V ≤ (Set.range xSub).toFinset.card :=
        finrank_span_le_card (Set.range xSub)
      have hrange : (Set.range xSub).toFinset.card ≤ h := by
        rw [Set.toFinset_range]
        exact (Finset.card_image_le (f := xSub) (s := Finset.univ)).trans (by simp)
      exact hcard.trans hrange
    exact hm_le_V.trans hV_le_h
  let u : Fin m → ℋ := fun j ↦ ((e (iso j).1 : ↥ℋ₁) : ℋ)
  let s : Fin m → ℝ := fun j ↦ lam (iso j).1
  refine ⟨m, u, s, hm_pos, hm_le_h, hm_le_n₁, ?_, ?_, ?_, ?_, ?_⟩
  · have horth_sub : Orthonormal ℂ (fun j : Fin m ↦ e (iso j).1) :=
      e.orthonormal.comp (fun j ↦ (iso j).1) (Subtype.val_injective.comp iso.injective)
    exact ⟨fun j ↦ horth_sub.1 j, fun {j₁ j₂} hj ↦ horth_sub.2 hj⟩
  · exact fun j ↦ (e (iso j).1).2
  · exact fun j ↦ (Finset.mem_filter.mp (iso j).2).2
  · have hs_sum : (∑ j : Fin m, s j) = ∑ a ∈ posIdx, lam a := by
      rw [← Finset.sum_coe_sort posIdx]
      exact Fintype.sum_equiv iso.toEquiv _ _ (fun j ↦ rfl)
    rw [hs_sum]
    calc
      ∑ a ∈ posIdx, lam a = ∑ a : Fin n₁, if 0 < lam a then lam a else 0 := by
        rw [Finset.sum_filter]
      _ = ∑ a : Fin n₁, lam a := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        split_ifs with ha
        · rfl
        · rw [not_lt] at ha
          exact (le_antisymm ha (hlam_nonneg a)).symm
      _ = 1 := hlam_sum
  · intro 𝒦 _ _ A B
    have hx_expand (i : Fin h) : x i = ∑ a : Fin n₁, ⟪e a, xSub i⟫_ℂ • ((e a : ↥ℋ₁) : ℋ) := by
      have hsub : xSub i = ∑ a : Fin n₁, ⟪e a, xSub i⟫_ℂ • e a := (e.sum_repr' (xSub i)).symm
      simpa [Submodule.coe_sum] using congr_arg Subtype.val hsub
    have hP_entry (a b : Fin n₁) :
        ∑ i : Fin h, (t i : ℂ) * ⟪xSub i, e a⟫_ℂ * ⟪e b, xSub i⟫_ℂ =
          if b = a then (lam a : ℂ) else 0 := by
      have h1 : ⟪e b, P (e a)⟫_ℂ =
          ∑ i : Fin h, (t i : ℂ) * ⟪xSub i, e a⟫_ℂ * ⟪e b, xSub i⟫_ℂ := by
        simp only [P, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, inner_smul_right, mul_assoc]
      have h2 : ⟪e b, P (e a)⟫_ℂ = if b = a then (lam a : ℂ) else 0 := by
        rw [hP_eigen a, inner_smul_right]
        by_cases hba : b = a
        · subst hba; simp
        · simp [e.orthonormal.2 hba, hba]
      exact h1.symm.trans h2
    have hsum_full :
        ∑ i : Fin h, (t i : ℂ) * ⟪A (x i), B (x i)⟫_ℂ =
          ∑ a : Fin n₁, (lam a : ℂ) * ⟪A ((e a : ↥ℋ₁) : ℋ), B ((e a : ↥ℋ₁) : ℋ)⟫_ℂ := by
      calc
        ∑ i : Fin h, (t i : ℂ) * ⟪A (x i), B (x i)⟫_ℂ =
            ∑ i : Fin h, (t i : ℂ) *
              ⟪∑ a : Fin n₁, ⟪e a, xSub i⟫_ℂ • A ((e a : ↥ℋ₁) : ℋ),
                ∑ b : Fin n₁, ⟪e b, xSub i⟫_ℂ • B ((e b : ↥ℋ₁) : ℋ)⟫_ℂ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          conv_lhs =>
            rw [hx_expand i]
            simp only [map_sum, map_smul]
        _ = ∑ i : Fin h, ∑ a : Fin n₁, ∑ b : Fin n₁,
              ((t i : ℂ) * ⟪xSub i, e a⟫_ℂ * ⟪e b, xSub i⟫_ℂ) *
                ⟪A ((e a : ↥ℋ₁) : ℋ), B ((e b : ↥ℋ₁) : ℋ)⟫_ℂ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sum_inner, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [inner_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [inner_smul_left, inner_smul_right, starRingEnd_apply,
            ← inner_conj_symm (xSub i) (e a)]
          simp only [Complex.star_def]
          ring
        _ = ∑ a : Fin n₁, ∑ b : Fin n₁,
              (∑ i : Fin h, (t i : ℂ) * ⟪xSub i, e a⟫_ℂ * ⟪e b, xSub i⟫_ℂ) *
                ⟪A ((e a : ↥ℋ₁) : ℋ), B ((e b : ↥ℋ₁) : ℋ)⟫_ℂ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_mul]
        _ = ∑ a : Fin n₁, ∑ b : Fin n₁,
              (if b = a then (lam a : ℂ) else 0) *
                ⟪A ((e a : ↥ℋ₁) : ℋ), B ((e b : ↥ℋ₁) : ℋ)⟫_ℂ := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hP_entry a b]
        _ = ∑ a : Fin n₁, (lam a : ℂ) * ⟪A ((e a : ↥ℋ₁) : ℋ), B ((e a : ↥ℋ₁) : ℋ)⟫_ℂ := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp
    have hsum_pos :
        (∑ j : Fin m, (s j : ℂ) * ⟪A (u j), B (u j)⟫_ℂ) =
          ∑ a ∈ posIdx, (lam a : ℂ) * ⟪A ((e a : ↥ℋ₁) : ℋ), B ((e a : ↥ℋ₁) : ℋ)⟫_ℂ := by
      rw [← Finset.sum_coe_sort posIdx]
      exact Fintype.sum_equiv iso.toEquiv _ _ (fun j ↦ rfl)
    rw [hsum_full, hsum_pos, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with ha
    · rfl
    · rw [not_lt] at ha
      have h0 : lam a = 0 := le_antisymm ha (hlam_nonneg a)
      simp [h0]

end Papers.arxiv_2201_03055

end
