module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Morozov, Nikolai Zamarashkin,
   Eugene Tyrtyshnikov, "On the algorithm of best approximation by low rank matrices in the
   Chebyshev norm", arXiv:2201.12301, https://arxiv.org/abs/2201.12301. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.RCLike.Basic
public import Papers.arxiv_2201_12301.Defs

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Existence, Haar Uniqueness, Extremal Cardinality, and Nikolsky Continuity

Formalizes Section 3.1 of `arXiv:2201.12301`:
- Haar's theorem for matrix Chebyshev systems (`haar_uniqueness_iff`): for `V : Matrix m n 𝕜`
  with `Fintype.card n < Fintype.card m`, best uniform approximation is unique for every
  `a : m → 𝕜` if and only if the columns of `V` form a Chebyshev system (`IsChebyshevSystem V`).
- Statement 2 (`optimal_solution_has_equal_elements`): for a Chebyshev system with `n < m`,
  the residual of a best approximation attains its maximum magnitude at least `Fintype.card n + 1`
  positions.
- Nikolsky's continuity theorem (`nikolsky_continuity`, `nikolsky_continuity_bestCoeff`): for a
  Chebyshev system `V` with `n < m`, the unique best coefficient vector `bestCoeff V a` depends
  continuously on `(a, V)`.

## Main declarations

* `Papers.arxiv_2201_12301.IsChebyshevSystem.card_extremalResidualSet_ge`: at least `r + 1`
  extremal residual entries.
* `Papers.arxiv_2201_12301.optimal_solution_has_equal_elements`: explicit `Fin (r + 1)`
  embedding form of Statement 2.
* `Papers.arxiv_2201_12301.IsChebyshevSystem.unique_isBestCoeff`: uniqueness direction of
  Haar's theorem (`main.tex:304`).
* `Papers.arxiv_2201_12301.haar_uniqueness_iff`,
  `Papers.arxiv_2201_12301.haar_uniqueness_iff_of_le`: full characterization of universal
  uniqueness by `IsChebyshevSystem` (`main.tex:304`).
* `Papers.arxiv_2201_12301.bestCoeff`: chosen best-approximation coefficient vector.
* `Papers.arxiv_2201_12301.isOpen_isChebyshevSystem`,
  `Papers.arxiv_2201_12301.nikolsky_continuity`,
  `Papers.arxiv_2201_12301.nikolsky_continuity_bestCoeff`: openness of Chebyshev systems and
  epsilon-delta continuity of `bestCoeff` in `(a, V)`.

## Source correspondence

* `main.tex`:
  - Theorem 2 (Haar, lines 304–306): `haar_uniqueness_iff`
  - Statement 2 (lines 308–321):
    `optimal_solution_has_equal_elements`, `IsChebyshevSystem.card_extremalResidualSet_ge`
  - Theorem 3 (Nikolsky, lines 323–326): `nikolsky_continuity`,
    `nikolsky_continuity_bestCoeff`

## Formalization Notes

None (edge cases `n = 0` or `m = 0` are handled naturally via `Fintype.card n < Fintype.card m`).
-/

public section

open scoped Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2201_12301

section ChebyshevHaar

variable {𝕜 m n : Type*} [RCLike 𝕜]

private lemma norm_mulVec_le [Fintype m] [Fintype n] (V : Matrix m n 𝕜) (x : n → 𝕜) :
    ‖V *ᵥ x‖ ≤ (Fintype.card n : ℝ) * ‖V‖ * ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  calc ‖(V *ᵥ x) i‖
      ≤ ∑ j : n, ‖V i j * x j‖ := norm_sum_le _ _
    _ = ∑ j : n, ‖V i j‖ * ‖x j‖ := by simp only [norm_mul]
    _ ≤ ∑ _j : n, ‖V‖ * ‖x‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul (Matrix.norm_apply_le_norm V) (norm_le_pi_norm x j)
          (norm_nonneg _) (norm_nonneg _)
    _ = (Fintype.card n : ℝ) * ‖V‖ * ‖x‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma continuous_norm_sub_mulVec [Fintype m] [Fintype n] (V : Matrix m n 𝕜)
    (a : m → 𝕜) : Continuous fun x : n → 𝕜 ↦ ‖a - V *ᵥ x‖ := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / ((Fintype.card n : ℝ) * ‖V‖ + 1), div_pos hε (by positivity), fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  have hsub : (a - V *ᵥ y) - (a - V *ᵥ x) = V *ᵥ (x - y) := by rw [Matrix.mulVec_sub]; abel
  have hdiff : |‖a - V *ᵥ y‖ - ‖a - V *ᵥ x‖| ≤ ‖V *ᵥ (x - y)‖ := by
    simpa only [hsub] using abs_norm_sub_norm_le (a - V *ᵥ y) (a - V *ᵥ x)
  have hlt : (Fintype.card n : ℝ) * ‖V‖ * ‖x - y‖ < ε := by
    rw [← dist_eq_norm, dist_comm]
    calc (Fintype.card n : ℝ) * ‖V‖ * dist y x
        ≤ ((Fintype.card n : ℝ) * ‖V‖ + 1) * dist y x := by gcongr; linarith
      _ < ((Fintype.card n : ℝ) * ‖V‖ + 1) * (ε / ((Fintype.card n : ℝ) * ‖V‖ + 1)) :=
          mul_lt_mul_of_pos_left hy (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact hdiff.trans_lt ((norm_mulVec_le V (x - y)).trans_lt hlt)

private lemma mulVec_eq_zero_of_isChebyshevSystem [Fintype m] [Fintype n] {V : Matrix m n 𝕜}
    (hV : IsChebyshevSystem V) (hle : Fintype.card n ≤ Fintype.card m) {x : n → 𝕜}
    (hx : V *ᵥ x = 0) : x = 0 := by
  have hcol : LinearIndependent 𝕜 V.col :=
    hV.linearIndependent_col (by simpa only [Nat.card_eq_fintype_card] using hle)
  have hsum : ∑ j : n, x j • V.col j = 0 := by
    ext i
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      mul_comm] using congrFun hx i
  exact funext (Fintype.linearIndependent_iff.mp hcol x hsum)

private lemma exists_coercivity_const [Fintype m] [Fintype n] [Nonempty n] {V : Matrix m n 𝕜}
    (hV : IsChebyshevSystem V) (hle : Fintype.card n ≤ Fintype.card m) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x : n → 𝕜, c₀ * ‖x‖ ≤ ‖V *ᵥ x‖ := by
  have hcont : Continuous fun x : n → 𝕜 ↦ ‖V *ᵥ x‖ := by
    simpa only [zero_sub, norm_neg] using continuous_norm_sub_mulVec V 0
  have hs_ne : (Metric.sphere (0 : n → 𝕜) 1).Nonempty := by
    classical
    refine ⟨Pi.single (Classical.arbitrary n) (1 : 𝕜), ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, Pi.norm_single, norm_one]
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := (isCompact_sphere (0 : n → 𝕜) 1).exists_isMinOn
    hs_ne hcont.continuousOn
  have hx₀_norm : ‖x₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx₀_mem
  have hc₀_pos : 0 < ‖V *ᵥ x₀‖ := norm_pos_iff.mpr fun h ↦
    (fun h0 ↦ by simp [h0] at hx₀_norm) (mulVec_eq_zero_of_isChebyshevSystem hV hle h)
  refine ⟨‖V *ᵥ x₀‖, hc₀_pos, fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · let s : 𝕜 := ((‖x‖ : ℝ) : 𝕜)⁻¹
    have hs_norm : ‖s‖ = ‖x‖⁻¹ := by simp [s]
    have hsx_mem : s • x ∈ Metric.sphere (0 : n → 𝕜) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, hs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hmin : ‖V *ᵥ x₀‖ ≤ ‖V *ᵥ (s • x)‖ := hx₀_min hsx_mem
    rw [Matrix.mulVec_smul, norm_smul, hs_norm] at hmin
    have hmul := mul_le_mul_of_nonneg_right hmin (norm_nonneg x)
    rwa [mul_assoc, mul_comm ‖V *ᵥ x‖, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), one_mul] at hmul

/-- If fewer than `Fintype.card n + 1` entries of `a - V *ᵥ u` attain `‖a - V *ᵥ u‖` when `V` is a
Chebyshev system with `Fintype.card n < Fintype.card m`, then `u` is not a best approximation:
solving on the extremal rows produces a descent direction `p`. -/
theorem IsChebyshevSystem.card_extremalResidualSet_ge [Fintype m] [Fintype n]
    {V : Matrix m n 𝕜} (hV : IsChebyshevSystem V) (hlt : Fintype.card n < Fintype.card m)
    (a : m → 𝕜) {u : n → 𝕜} (hu : IsBestCoeff V a u) :
    Fintype.card n + 1 ≤ (extremalResidualSet V a u).card := by
  classical
  have : Nonempty m := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) hlt)
  by_contra hcard_lt
  push Not at hcard_lt
  let E : Finset m := extremalResidualSet V a u
  have hcard_le : E.card ≤ Fintype.card n := Nat.lt_succ_iff.mp hcard_lt
  let μ : ℝ := ‖a - V *ᵥ u‖
  have hμ_ne : μ ≠ 0 := fun hμ0 ↦ by
    have hE_univ : E = Finset.univ := by
      ext j; simp only [E, Finset.mem_univ, iff_true, mem_extremalResidualSet_iff]
      have hj : ‖a j - (V *ᵥ u) j‖ ≤ μ := norm_le_pi_norm (a - V *ᵥ u) j
      linarith [norm_nonneg (a j - (V *ᵥ u) j)]
    have hcard_eq : E.card = Fintype.card m := by rw [hE_univ, Finset.card_univ]
    omega
  obtain ⟨S, hES, _, hScard⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ E)
    hcard_le (by simpa only [Finset.card_univ] using hlt.le)
  let e : n ≃ S := Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hScard])
  let row : n ↪ m := ⟨fun k ↦ (e k).1, fun k₁ k₂ h ↦ e.injective (Subtype.ext h)⟩
  have hunit : IsUnit (V.submatrix row id).det :=
    isUnit_iff_ne_zero.mpr ((isChebyshevSystem_iff_det_ne_zero V).mp hV row)
  let p : n → 𝕜 := (V.submatrix row id)⁻¹ *ᵥ fun k ↦ a (row k) - (V *ᵥ u) (row k)
  have hp_sub : (V.submatrix row id) *ᵥ p = fun k ↦ a (row k) - (V *ᵥ u) (row k) := by
    dsimp [p]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hp_E : ∀ i ∈ E, (V *ᵥ p) i = a i - (V *ᵥ u) i := fun i hi ↦ by
    have hk := congrFun hp_sub (e.symm ⟨i, hES hi⟩)
    have hlhs : ((V.submatrix row id) *ᵥ p) (e.symm ⟨i, hES hi⟩) =
        (V *ᵥ p) (row (e.symm ⟨i, hES hi⟩)) := by
      simp [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    rwa [hlhs, show row (e.symm ⟨i, hES hi⟩) = i from
      congrArg Subtype.val (e.apply_symm_apply ⟨i, hES hi⟩)] at hk
  let U : Finset m := Finset.univ \ E
  have hUne : U.Nonempty := by
    by_contra hU
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hU
    have := Finset.card_le_card hU; rw [Finset.card_univ] at this; omega
  obtain ⟨i₀, hi₀U, hi₀_max⟩ := U.exists_max_image (fun i ↦ ‖a i - (V *ᵥ u) i‖) hUne
  let M : ℝ := ‖a i₀ - (V *ᵥ u) i₀‖
  have hM_lt : M < μ := lt_of_le_of_ne (norm_le_pi_norm (a - V *ᵥ u) i₀) (by
    simpa only [E, mem_extremalResidualSet_iff, M, μ] using (Finset.mem_sdiff.mp hi₀U).2)
  let δ : ℝ := min (1 / 2) ((μ - M) / (2 * (‖V *ᵥ p‖ + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (sub_pos.mpr hM_lt) (by positivity))
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_mul_lt : δ * ‖V *ᵥ p‖ < μ - M := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_right (1 / 2)
      ((μ - M) / (2 * (‖V *ᵥ p‖ + 1)))) (norm_nonneg (V *ᵥ p))
    have h2 : ((μ - M) / (2 * (‖V *ᵥ p‖ + 1))) * ‖V *ᵥ p‖ < (μ - M) / 2 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) zero_lt_two]
      nlinarith [sub_pos.mpr hM_lt]
    linarith [sub_pos.mpr hM_lt]
  let w : n → 𝕜 := u + (δ : 𝕜) • p
  have hbound : ∀ i : m, ‖(a - V *ᵥ w) i‖ < μ := fun i ↦ by
    have hcoord : (a - V *ᵥ w) i = (a i - (V *ᵥ u) i) - (δ : 𝕜) * (V *ᵥ p) i := by
      simp only [w, Pi.sub_apply, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_smul,
        Pi.smul_apply, smul_eq_mul]; ring
    by_cases hiE : i ∈ E
    · have hE_norm : ‖a i - (V *ᵥ u) i‖ = μ := mem_extremalResidualSet_iff.mp hiE
      have hsub : (a - V *ᵥ w) i = ((1 - δ : ℝ) : 𝕜) * (a i - (V *ᵥ u) i) := by
        rw [hcoord, hp_E i hiE]; push_cast; ring
      rw [hsub, norm_mul, RCLike.norm_ofReal, abs_of_pos (by linarith), hE_norm]
      nlinarith [lt_of_le_of_ne (norm_nonneg (a - V *ᵥ u)) (Ne.symm hμ_ne)]
    · have hiM : ‖a i - (V *ᵥ u) i‖ ≤ M :=
        hi₀_max i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiE⟩)
      have hvp : ‖(δ : 𝕜) * (V *ᵥ p) i‖ ≤ δ * ‖V *ᵥ p‖ := by
        rw [norm_mul, RCLike.norm_ofReal, abs_of_pos hδ_pos]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (V *ᵥ p) i) hδ_pos.le
      rw [hcoord]; linarith [norm_sub_le (a i - (V *ᵥ u) i) ((δ : 𝕜) * (V *ᵥ p) i)]
  obtain ⟨i_max, _, hi_max⟩ :=
    Finset.univ.exists_max_image (fun i : m ↦ ‖(a - V *ᵥ w) i‖) Finset.univ_nonempty
  exact (((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
    hi_max i (Finset.mem_univ i)).trans_lt (hbound i_max)).not_ge (isBestCoeff_iff.mp hu w)

/-- Statement 2 (`main.tex:308–321`): for a Chebyshev
system `V : Matrix m n 𝕜` with `Fintype.card n < Fintype.card m`, any best approximation attains
its maximum residual magnitude at `Fintype.card n + 1` distinct row indices. -/
theorem optimal_solution_has_equal_elements [Fintype m] [Fintype n] {V : Matrix m n 𝕜}
    (hV : IsChebyshevSystem V) (hlt : Fintype.card n < Fintype.card m)
    (a : m → 𝕜) {u : n → 𝕜} (hu : IsBestCoeff V a u) :
    ∃ idx : Fin (Fintype.card n + 1) ↪ m,
      ∀ j : Fin (Fintype.card n + 1), ‖a (idx j) - (V *ᵥ u) (idx j)‖ = ‖a - V *ᵥ u‖ := by
  obtain ⟨e⟩ : Nonempty (Fin (Fintype.card n + 1) ↪ extremalResidualSet V a u) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_fin, Fintype.card_coe] using
        hV.card_extremalResidualSet_ge hlt a hu)
  exact ⟨e.trans (Function.Embedding.subtype _), fun j ↦ mem_extremalResidualSet_iff.mp (e j).2⟩

/-- Uniqueness direction of Haar's theorem (`main.tex:304`): if `V` is a Chebyshev system with
`Fintype.card n ≤ Fintype.card m`, then every `a : m → 𝕜` has at most one best approximation
coefficient vector. -/
theorem IsChebyshevSystem.unique_isBestCoeff [Fintype m] [Fintype n] {V : Matrix m n 𝕜}
    (hV : IsChebyshevSystem V) (hle : Fintype.card n ≤ Fintype.card m) (a : m → 𝕜)
    {u₁ u₂ : n → 𝕜} (hu₁ : IsBestCoeff V a u₁) (hu₂ : IsBestCoeff V a u₂) : u₁ = u₂ := by
  classical
  rcases lt_or_eq_of_le hle with hlt | hcard
  · let u : n → 𝕜 := (2 : 𝕜)⁻¹ • (u₁ + u₂)
    let μ : ℝ := chebApproxError V a
    have hμ₁ : ‖a - V *ᵥ u₁‖ = μ := hu₁.norm_sub_mulVec_eq
    have hμ₂ : ‖a - V *ᵥ u₂‖ = μ := hu₂.norm_sub_mulVec_eq
    have hres_mid : a - V *ᵥ u = (2 : 𝕜)⁻¹ • (a - V *ᵥ u₁) + (2 : 𝕜)⁻¹ • (a - V *ᵥ u₂) := by
      ext i; simp only [u, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec_smul, Matrix.mulVec_add]
      rw [show a i = ((2 : 𝕜)⁻¹ + (2 : 𝕜)⁻¹) * a i by norm_num]; ring
    have hnorm2 : ‖(2 : 𝕜)‖ = 2 := by simp
    have hle_μ : ‖a - V *ᵥ u‖ ≤ μ := by
      have h1 : ‖a - V *ᵥ u‖ ≤ ‖(2 : 𝕜)⁻¹ • (a - V *ᵥ u₁)‖ + ‖(2 : 𝕜)⁻¹ • (a - V *ᵥ u₂)‖ := by
        rw [hres_mid]; exact norm_add_le _ _
      rw [norm_smul, norm_smul, norm_inv, hnorm2, hμ₁, hμ₂] at h1; linarith
    have hu_norm : ‖a - V *ᵥ u‖ = μ := le_antisymm hle_μ (chebApproxError_le_norm_sub V a u)
    obtain ⟨e⟩ : Nonempty (n ↪ extremalResidualSet V a u) :=
      Function.Embedding.nonempty_of_card_le (by
        simpa only [Fintype.card_coe] using Nat.le_of_succ_le
          (hV.card_extremalResidualSet_ge hlt a (isBestCoeff_iff_norm_eq.mpr hu_norm)))
    let row : n ↪ m := e.trans (Function.Embedding.subtype _)
    have hunit : IsUnit (V.submatrix row id).det :=
      isUnit_iff_ne_zero.mpr ((isChebyshevSystem_iff_det_ne_zero V).mp hV row)
    have heq_on_E : ∀ i ∈ extremalResidualSet V a u, (V *ᵥ (u₁ - u₂)) i = 0 := fun i hi ↦ by
      let z₁ : 𝕜 := a i - (V *ᵥ u₁) i
      let z₂ : 𝕜 := a i - (V *ᵥ u₂) i
      have hz₁ : ‖z₁‖ ≤ μ := hμ₁ ▸ norm_le_pi_norm (a - V *ᵥ u₁) i
      have hz₂ : ‖z₂‖ ≤ μ := hμ₂ ▸ norm_le_pi_norm (a - V *ᵥ u₂) i
      have hmid_eq : (a - V *ᵥ u) i = (2 : 𝕜)⁻¹ * (z₁ + z₂) := by
        simpa [z₁, z₂, smul_eq_mul, mul_add] using congrFun hres_mid i
      have hsum_eq : z₁ + z₂ = (2 : 𝕜) * (a - V *ᵥ u) i := by
        rw [hmid_eq, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
      have hEi : ‖(a - V *ᵥ u) i‖ = μ := by
        simpa only [Pi.sub_apply, hu_norm] using mem_extremalResidualSet_iff.mp hi
      have hpara := parallelogram_law_with_norm 𝕜 z₁ z₂
      rw [show ‖z₁ + z₂‖ = 2 * μ by rw [hsum_eq, norm_mul, hnorm2, hEi]] at hpara
      have hdiff0 : ‖z₁ - z₂‖ = 0 := by
        nlinarith [norm_nonneg (z₁ - z₂), mul_self_le_mul_self (norm_nonneg _) hz₁,
          mul_self_le_mul_self (norm_nonneg _) hz₂]
      have hVu : (V *ᵥ u₁) i = (V *ᵥ u₂) i :=
        sub_right_inj.mp (sub_eq_zero.mp (norm_eq_zero.mp hdiff0))
      simp only [Matrix.mulVec_sub, Pi.sub_apply, hVu, sub_self]
    have hsub_zero : (V.submatrix row id) *ᵥ (u₁ - u₂) = 0 := by
      ext k
      simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using heq_on_E (row k) (e k).2
    have hu_diff := congrArg ((V.submatrix row id)⁻¹ *ᵥ ·) hsub_zero
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hu_diff
    exact sub_eq_zero.mp hu_diff
  · let e : n ≃ m := Fintype.equivOfCardEq hcard
    let row : n ↪ m := e.toEmbedding
    have hunit : IsUnit (V.submatrix row id).det :=
      isUnit_iff_ne_zero.mpr ((isChebyshevSystem_iff_det_ne_zero V).mp hV row)
    let y : n → 𝕜 := (V.submatrix row id)⁻¹ *ᵥ fun k ↦ a (row k)
    have hVy : V *ᵥ y = a := by
      have hsub : (V.submatrix row id) *ᵥ y = fun k ↦ a (row k) := by
        dsimp [y]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
      ext i
      have hk := congrFun hsub (e.symm i)
      have hlhs : ((V.submatrix row id) *ᵥ y) (e.symm i) = (V *ᵥ y) (row (e.symm i)) := by
        simp [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      rwa [hlhs, show row (e.symm i) = i from e.apply_symm_apply i] at hk
    have hVu : ∀ w : n → 𝕜, IsBestCoeff V a w → V *ᵥ w = a := fun w hw ↦ by
      have hle0 : ‖a - V *ᵥ w‖ ≤ 0 := by
        simpa only [hVy, sub_self, norm_zero] using isBestCoeff_iff.mp hw y
      exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _)))).symm
    exact sub_eq_zero.mp (mulVec_eq_zero_of_isChebyshevSystem hV hle
      (by rw [Matrix.mulVec_sub, hVu u₁ hu₁, hVu u₂ hu₂, sub_self]))

/-- Haar's uniqueness characterization (`main.tex:304`) for `Fintype.card n ≤ Fintype.card m`:
every `a : m → 𝕜` admits a unique best approximation coefficient vector if and only if the
columns of `V` form a Chebyshev system. -/
theorem haar_uniqueness_iff_of_le [Fintype m] [Fintype n] (V : Matrix m n 𝕜)
    (hle : Fintype.card n ≤ Fintype.card m) :
    (∀ a : m → 𝕜, ∃! u : n → 𝕜, IsBestCoeff V a u) ↔ IsChebyshevSystem V := by
  classical
  constructor
  · intro huniq
    by_contra hnot
    rw [isChebyshevSystem_iff] at hnot
    push Not at hnot
    obtain ⟨row, hnot_ind⟩ := hnot
    let B : Matrix n n 𝕜 := V.submatrix row id
    obtain ⟨c, hcsum, k₀, hck₀⟩ := Fintype.not_linearIndependent_iff.mp hnot_ind
    have hnot_col : ¬ LinearIndependent 𝕜 B.col := fun hcol ↦
      hnot_ind (Matrix.linearIndependent_row_iff_isUnit.mpr
        (Matrix.linearIndependent_col_iff_isUnit.mp hcol))
    obtain ⟨p, hpsum, j₀, hpj₀⟩ := Fintype.not_linearIndependent_iff.mp hnot_col
    have hp_ne : p ≠ 0 := fun h ↦ hpj₀ (congrFun h j₀)
    have hVp_row : ∀ k : n, (V *ᵥ p) (row k) = 0 := fun k ↦ by
      simpa [B, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Matrix.submatrix_apply, mul_comm] using congrFun hpsum k
    have hcw_zero : ∀ w : n → 𝕜, ∑ k : n, c k * (V *ᵥ w) (row k) = 0 := fun w ↦ by
      have h1 : ∀ k : n, c k * (V *ᵥ w) (row k) = ∑ j : n, (c k * V (row k) j) * w j := fun k ↦ by
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [h1]; rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have hj : ∑ k : n, c k * V (row k) j = 0 := by
          simpa [B, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.submatrix_apply]
            using congrFun hcsum j
        rw [← Finset.sum_mul, hj, zero_mul]
    let d : n → 𝕜 := fun k ↦ if c k = 0 then 0 else starRingEnd 𝕜 (c k) / ((‖c k‖ : ℝ) : 𝕜)
    have hd_norm : ∀ k : n, ‖d k‖ ≤ 1 := fun k ↦ by
      by_cases hck : c k = 0
      · simp [d, hck]
      · simp only [d, hck, ↓reduceIte, norm_div, RCLike.norm_conj, RCLike.norm_ofReal,
          abs_of_nonneg (norm_nonneg (c k)), div_self (norm_ne_zero_iff.mpr hck), le_refl]
    have hcd : ∀ k : n, c k * d k = ((‖c k‖ : ℝ) : 𝕜) := fun k ↦ by
      by_cases hck : c k = 0
      · simp [d, hck]
      · simp only [d, hck, ↓reduceIte]
        have hnorm_ne : ((‖c k‖ : ℝ) : 𝕜) ≠ 0 :=
          RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hck)
        rw [← mul_div_assoc, RCLike.mul_conj, sq, mul_div_cancel_right₀ _ hnorm_ne]
    let a : m → 𝕜 := fun i ↦ if h : ∃ k : n, row k = i then d h.choose else 0
    have ha_row : ∀ k : n, a (row k) = d k := fun k ↦ by
      simp only [a]; split_ifs with hex
      · rw [row.injective hex.choose_spec]
      · exact absurd ⟨k, rfl⟩ hex
    have ha_not : ∀ i : m, ¬ (∃ k : n, row k = i) → a i = 0 := fun i hi ↦ by
      dsimp only [a]; rw [dite_eq_right_iff]; exact fun h ↦ absurd h hi
    have hS_pos : 0 < ∑ k : n, ‖c k‖ := lt_of_lt_of_le (norm_pos_iff.mpr hck₀)
      (Finset.single_le_sum (fun k _ ↦ norm_nonneg (c k)) (Finset.mem_univ k₀))
    have hlow : ∀ w : n → 𝕜, 1 ≤ ‖a - V *ᵥ w‖ := fun w ↦ by
      have hsum_id : ∑ k : n, c k * (a (row k) - (V *ᵥ w) (row k)) =
          ((∑ k : n, ‖c k‖ : ℝ) : 𝕜) := by
        simp_rw [ha_row, mul_sub]; rw [Finset.sum_sub_distrib, hcw_zero w, sub_zero]
        exact (Finset.sum_congr rfl fun k _ ↦ hcd k).trans (by push_cast; rfl)
      have hineq : ∑ k : n, ‖c k‖ ≤ (∑ k : n, ‖c k‖) * ‖a - V *ᵥ w‖ := calc
        ∑ k : n, ‖c k‖
            = ‖((∑ k : n, ‖c k‖ : ℝ) : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_of_pos hS_pos]
          _ = ‖∑ k : n, c k * (a (row k) - (V *ᵥ w) (row k))‖ := by rw [← hsum_id]
          _ ≤ ∑ k : n, ‖c k‖ * ‖(a - V *ᵥ w) (row k)‖ := by
              simpa only [norm_mul, Pi.sub_apply] using norm_sum_le Finset.univ
                fun k ↦ c k * (a (row k) - (V *ᵥ w) (row k))
          _ ≤ (∑ k : n, ‖c k‖) * ‖a - V *ᵥ w‖ := by
              rw [Finset.sum_mul]
              exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
                (norm_le_pi_norm (a - V *ᵥ w) (row k)) (norm_nonneg _)
      exact le_of_mul_le_mul_left (by simpa only [mul_one] using hineq) hS_pos
    have h0_best : IsBestCoeff V a 0 := isBestCoeff_iff.mpr fun w ↦
      le_trans ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
        simp only [Matrix.mulVec_zero, sub_zero]
        by_cases hex : ∃ k : n, row k = i
        · obtain ⟨k, rfl⟩ := hex; rw [ha_row k]; exact hd_norm k
        · rw [ha_not i hex, norm_zero]; exact zero_le_one) (hlow w)
    let δ : 𝕜 := (((‖V *ᵥ p‖ + 1)⁻¹ : ℝ) : 𝕜)
    have hδ_ne : δ ≠ 0 := RCLike.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))
    have hδp_best : IsBestCoeff V a (δ • p) := isBestCoeff_iff.mpr fun w ↦
      le_trans ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
        by_cases hex : ∃ k : n, row k = i
        · obtain ⟨k, rfl⟩ := hex
          simp only [Pi.sub_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
            hVp_row k, mul_zero, sub_zero, ha_row k]; exact hd_norm k
        · have hδ_norm : ‖δ‖ = (‖V *ᵥ p‖ + 1)⁻¹ := by
            rw [show δ = (((‖V *ᵥ p‖ + 1)⁻¹ : ℝ) : 𝕜) from rfl, RCLike.norm_ofReal,
              abs_of_pos (inv_pos.mpr (by positivity))]
          rw [Pi.sub_apply, ha_not i hex, zero_sub, norm_neg, Matrix.mulVec_smul, Pi.smul_apply,
            smul_eq_mul, norm_mul, hδ_norm]
          calc (‖V *ᵥ p‖ + 1)⁻¹ * ‖(V *ᵥ p) i‖
              ≤ (‖V *ᵥ p‖ + 1)⁻¹ * (‖V *ᵥ p‖ + 1) := mul_le_mul_of_nonneg_left
                ((norm_le_pi_norm (V *ᵥ p) i).trans (le_add_of_nonneg_right zero_le_one))
                (by positivity)
            _ = 1 := inv_mul_cancel₀ (by positivity)) (hlow w)
    exact smul_ne_zero hδ_ne hp_ne ((huniq a).unique hδp_best h0_best)
  · intro hV a
    obtain ⟨u, hu⟩ := exists_isBestCoeff V a
    exact ⟨u, hu, fun v hv ↦ hV.unique_isBestCoeff hle a hv hu⟩

/-- Haar's theorem (`main.tex:304`, lines 304–306): for `V : Matrix m n 𝕜` with
`Fintype.card n < Fintype.card m`, every `a : m → 𝕜` has a unique best uniform approximation if
and only if `IsChebyshevSystem V`. -/
theorem haar_uniqueness_iff [Fintype m] [Fintype n] (V : Matrix m n 𝕜)
    (hlt : Fintype.card n < Fintype.card m) :
    (∀ a : m → 𝕜, ∃! u : n → 𝕜, IsBestCoeff V a u) ↔ IsChebyshevSystem V :=
  haar_uniqueness_iff_of_le V hlt.le

/-- Canonical best uniform approximation coefficient vector for `a : m → 𝕜` with respect to
`V : Matrix m n 𝕜`. -/
@[nolint defsWithUnderscore]
noncomputable def bestCoeff [Fintype m] [Fintype n] (V : Matrix m n 𝕜) (a : m → 𝕜) : n → 𝕜 :=
  (exists_isBestCoeff V a).choose

/-- Definitional expansion of `bestCoeff`. -/
theorem bestCoeff_def [Fintype m] [Fintype n] (V : Matrix m n 𝕜) (a : m → 𝕜) :
    bestCoeff V a = (exists_isBestCoeff V a).choose := by rfl

/-- `bestCoeff V a` is a best uniform approximation coefficient vector for `(V, a)`. -/
theorem bestCoeff_isBestCoeff [Fintype m] [Fintype n] (V : Matrix m n 𝕜) (a : m → 𝕜) :
    IsBestCoeff V a (bestCoeff V a) :=
  (exists_isBestCoeff V a).choose_spec

/-- The residual norm at `bestCoeff V a` equals `chebApproxError V a`. -/
@[simp, grind =]
theorem norm_sub_mulVec_bestCoeff [Fintype m] [Fintype n] (V : Matrix m n 𝕜) (a : m → 𝕜) :
    ‖a - V *ᵥ bestCoeff V a‖ = chebApproxError V a :=
  (bestCoeff_isBestCoeff V a).norm_sub_mulVec_eq

/-- For a Chebyshev system `V` with `Fintype.card n ≤ Fintype.card m`, `u` is a best coefficient
vector if and only if `u = bestCoeff V a`. -/
theorem IsChebyshevSystem.eq_bestCoeff_iff [Fintype m] [Fintype n] {V : Matrix m n 𝕜}
    (hV : IsChebyshevSystem V) (hle : Fintype.card n ≤ Fintype.card m) (a : m → 𝕜)
    {u : n → 𝕜} : u = bestCoeff V a ↔ IsBestCoeff V a u :=
  ⟨fun h ↦ h ▸ bestCoeff_isBestCoeff V a,
    fun hu ↦ hV.unique_isBestCoeff hle a hu (bestCoeff_isBestCoeff V a)⟩

/-- Uniqueness equality `u = bestCoeff V a` for a Chebyshev system with
`Fintype.card n ≤ Fintype.card m`. -/
theorem bestCoeff_unique [Fintype m] [Fintype n] {V : Matrix m n 𝕜} (hV : IsChebyshevSystem V)
    (hle : Fintype.card n ≤ Fintype.card m) (a : m → 𝕜) {u : n → 𝕜} (hu : IsBestCoeff V a u) :
    u = bestCoeff V a :=
  (hV.eq_bestCoeff_iff hle a).mpr hu

/-- The set of Chebyshev systems in `Matrix m n 𝕜` is open in the elementwise max topology. -/
theorem isOpen_isChebyshevSystem [Finite m] [Finite n] :
    IsOpen {V : Matrix m n 𝕜 | IsChebyshevSystem V} := by
  classical
  have : Fintype n := Fintype.ofFinite n
  have heq : {V : Matrix m n 𝕜 | IsChebyshevSystem V} =
      ⋂ row : n ↪ m, {V : Matrix m n 𝕜 | (V.submatrix row id).det ≠ 0} := by
    ext V; simp only [Set.mem_ofPred_eq, Set.mem_iInter, isChebyshevSystem_iff_det_ne_zero]
  rw [heq]
  have : Finite (n ↪ m) := Finite.of_injective _ DFunLike.coe_injective
  refine isOpen_iInter_of_finite fun row ↦ isOpen_ne.preimage (Continuous.matrix_det ?_)
  exact continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply j).comp (continuous_apply (row i))

private lemma nikolsky_continuity_of_le [Fintype m] [Fintype n] {V : Matrix m n 𝕜}
    (hV : IsChebyshevSystem V) (hle : Fintype.card n ≤ Fintype.card m) (a : m → 𝕜) :
    ∀ ε > 0, ∃ δ > 0, ∀ (W : Matrix m n 𝕜) (b : m → 𝕜) (u : n → 𝕜),
      IsBestCoeff W b u → ‖a - b‖ + ‖V - W‖ < δ → ‖bestCoeff V a - u‖ < ε := by
  intro ε hε
  by_cases hn : IsEmpty n
  · exact ⟨1, zero_lt_one, fun _ _ u _ _ ↦ by
      simpa [Subsingleton.elim (bestCoeff V a) u] using hε⟩
  · have : Nonempty n := not_isEmpty_iff.mp hn
    obtain ⟨c₀, hc₀_pos, hc₀⟩ := exists_coercivity_const hV hle
    let u₀ : n → 𝕜 := bestCoeff V a
    let R : ℝ := 4 * (‖a‖ + 1) / c₀
    let K : Set (n → 𝕜) := Metric.closedBall (0 : n → 𝕜) R
    let S : Set (n → 𝕜) := K \ Metric.ball u₀ ε
    let δ₀ : ℝ := min 1 (c₀ / (2 * ((Fintype.card n : ℝ) + 1)))
    have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (div_pos hc₀_pos (by positivity))
    have hδ₀_mem : ∀ (W : Matrix m n 𝕜) (b : m → 𝕜) (u : n → 𝕜),
        IsBestCoeff W b u → ‖a - b‖ + ‖V - W‖ < δ₀ → u ∈ K := fun W b u hu hdist ↦ by
      have hab : ‖a - b‖ < 1 := lt_of_le_of_lt
        (le_add_of_nonneg_right (norm_nonneg (V - W))) (hdist.trans_le (min_le_left _ _))
      have hVW_lt : ‖V - W‖ < δ₀ :=
        lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg (a - b))) hdist
      have hVW : (Fintype.card n : ℝ) * ‖V - W‖ ≤ c₀ / 2 := by
        calc (Fintype.card n : ℝ) * ‖V - W‖
            ≤ ((Fintype.card n : ℝ) + 1) * (c₀ / (2 * ((Fintype.card n : ℝ) + 1))) :=
              mul_le_mul (le_add_of_nonneg_right zero_le_one)
                (hVW_lt.le.trans (min_le_right _ _)) (norm_nonneg _) (by positivity)
          _ = c₀ / 2 := by field_simp
      have hWu_le : ‖W *ᵥ u‖ ≤ 2 * (‖a‖ + 1) := by
        have hres : ‖b - W *ᵥ u‖ ≤ ‖b‖ := by
          simpa only [Matrix.mulVec_zero, sub_zero] using isBestCoeff_iff.mp hu 0
        have hb : ‖b‖ ≤ ‖a‖ + 1 := by
          have := norm_sub_le a (a - b); rw [sub_sub_cancel] at this; linarith
        have := norm_sub_le b (b - W *ᵥ u); rw [sub_sub_cancel] at this; linarith
      have hWu_ge : (c₀ / 2) * ‖u‖ ≤ ‖W *ᵥ u‖ := by
        have hV_sub_W := (norm_mulVec_le (V - W) u).trans
          (mul_le_mul_of_nonneg_right hVW (norm_nonneg u))
        have htri : ‖V *ᵥ u‖ ≤ ‖W *ᵥ u‖ + ‖(V - W) *ᵥ u‖ := by
          rw [show V *ᵥ u = W *ᵥ u + (V - W) *ᵥ u by rw [Matrix.sub_mulVec]; abel]
          exact norm_add_le _ _
        linarith [hc₀ u]
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (le_div_iff₀ hc₀_pos).mpr (by linarith)
    rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
    · refine ⟨δ₀, hδ₀_pos, fun W b u hu hdist ↦ ?_⟩
      have hu_ball : u ∈ Metric.ball u₀ ε := by
        by_contra hnb
        have : u ∈ S := ⟨hδ₀_mem W b u hu hdist, hnb⟩
        rw [hS_empty] at this; exact this
      simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hu_ball
    · obtain ⟨u_min, hu_minS, hu_min⟩ :=
        ((isCompact_closedBall (0 : n → 𝕜) R).diff Metric.isOpen_ball).exists_isMinOn hS_ne
          (continuous_norm_sub_mulVec V a).continuousOn
      let η : ℝ := ‖a - V *ᵥ u_min‖ - ‖a - V *ᵥ u₀‖
      have hu_min_ne : u_min ≠ u₀ := fun heq ↦ hu_minS.2 (by simpa [heq] using hε)
      have hnot_best : ¬ IsBestCoeff V a u_min := fun hbest ↦
        hu_min_ne (hV.unique_isBestCoeff hle a hbest (bestCoeff_isBestCoeff V a))
      have hne_min : ‖a - V *ᵥ u₀‖ ≠ ‖a - V *ᵥ u_min‖ := fun heq ↦
        hnot_best ((isBestCoeff_iff_norm_eq).mpr (heq.symm.trans (norm_sub_mulVec_bestCoeff V a)))
      have hη_pos : 0 < η := sub_pos.mpr
        (lt_of_le_of_ne (isBestCoeff_iff.mp (bestCoeff_isBestCoeff V a) u_min) hne_min)
      have hR_nonneg : 0 ≤ R := by positivity
      let C : ℝ := 2 + (Fintype.card n : ℝ) * (R + ‖u₀‖)
      have hC_pos : 0 < C := by positivity
      refine ⟨min δ₀ (η / C), lt_min hδ₀_pos (div_pos hη_pos hC_pos), fun W b u hu hdist ↦ ?_⟩
      have huK : u ∈ K := hδ₀_mem W b u hu (hdist.trans_le (min_le_left _ _))
      have hu_norm : ‖u‖ ≤ R := by
        simpa only [K, Metric.mem_closedBall, dist_zero_right] using huK
      have h1 : ‖a - V *ᵥ u‖ ≤ ‖a - b‖ + ‖b - W *ᵥ u‖ + (Fintype.card n : ℝ) * ‖V - W‖ * R := by
        rw [show a - V *ᵥ u = (a - b) + (b - W *ᵥ u) - (V - W) *ᵥ u by
          rw [Matrix.sub_mulVec]; abel]
        have hb := (norm_mulVec_le (V - W) u).trans
          (mul_le_mul_of_nonneg_left hu_norm (by positivity))
        linarith [norm_sub_le ((a - b) + (b - W *ᵥ u)) ((V - W) *ᵥ u),
          norm_add_le (a - b) (b - W *ᵥ u)]
      have h2 :
          ‖b - W *ᵥ u‖ ≤ ‖a - b‖ + ‖a - V *ᵥ u₀‖ + (Fintype.card n : ℝ) * ‖V - W‖ * ‖u₀‖ := by
        have hba : ‖(b - a) + (a - V *ᵥ u₀)‖ ≤ ‖a - b‖ + ‖a - V *ᵥ u₀‖ := by
          simpa only [norm_sub_rev b a] using norm_add_le (b - a) (a - V *ᵥ u₀)
        have hsp : b - W *ᵥ u₀ = (b - a) + (a - V *ᵥ u₀) + (V - W) *ᵥ u₀ := by
          rw [Matrix.sub_mulVec]; abel
        have h3 := norm_add_le ((b - a) + (a - V *ᵥ u₀)) ((V - W) *ᵥ u₀)
        rw [← hsp] at h3
        linarith [isBestCoeff_iff.mp hu u₀, norm_mulVec_le (V - W) u₀]
      have hsum_strict : 2 * ‖a - b‖ + (Fintype.card n : ℝ) * ‖V - W‖ * (R + ‖u₀‖) < η :=
        calc 2 * ‖a - b‖ + (Fintype.card n : ℝ) * ‖V - W‖ * (R + ‖u₀‖)
            ≤ C * (‖a - b‖ + ‖V - W‖) := by
              nlinarith [norm_nonneg (a - b), norm_nonneg (V - W),
                show (2 : ℝ) ≤ C from le_add_of_nonneg_right (by positivity),
                show (Fintype.card n : ℝ) * (R + ‖u₀‖) ≤ C from le_add_of_nonneg_left zero_le_two]
          _ < C * min δ₀ (η / C) := mul_lt_mul_of_pos_left hdist hC_pos
          _ ≤ C * (η / C) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
          _ = η := mul_div_cancel₀ η hC_pos.ne'
      have hlt_min : ‖a - V *ᵥ u‖ < ‖a - V *ᵥ u_min‖ := by
        have : ‖a - V *ᵥ u‖ < ‖a - V *ᵥ u₀‖ + η := by linarith
        simpa [η] using this
      have hu_ball : u ∈ Metric.ball u₀ ε := by
        by_contra hnb; exact (hu_min ⟨huK, hnb⟩).not_gt hlt_min
      simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hu_ball

/-- Nikolsky's continuity theorem (Theorem 3, `main.tex:323–326`): for a Chebyshev
system `V : Matrix m n 𝕜` with `Fintype.card n < Fintype.card m`, any best coefficient vector `u`
for `(W, b)` converges to `bestCoeff V a` as `‖a - b‖ + ‖V - W‖ → 0`. -/
theorem nikolsky_continuity [Fintype m] [Fintype n] {V : Matrix m n 𝕜} (hV : IsChebyshevSystem V)
    (hlt : Fintype.card n < Fintype.card m) (a : m → 𝕜) :
    ∀ ε > 0, ∃ δ > 0, ∀ (W : Matrix m n 𝕜) (b : m → 𝕜) (u : n → 𝕜),
      IsBestCoeff W b u → ‖a - b‖ + ‖V - W‖ < δ → ‖bestCoeff V a - u‖ < ε :=
  nikolsky_continuity_of_le hV hlt.le a

/-- Bundled `bestCoeff` form of Nikolsky's continuity theorem:
for `(W, b)` sufficiently close to `(V, a)`, `W` remains a Chebyshev system and `bestCoeff W b` is
within `ε` of `bestCoeff V a`. -/
theorem nikolsky_continuity_bestCoeff [Fintype m] [Fintype n] {V : Matrix m n 𝕜}
    (hV : IsChebyshevSystem V) (hlt : Fintype.card n < Fintype.card m) (a : m → 𝕜) :
    ∀ ε > 0, ∃ δ > 0, ∀ (W : Matrix m n 𝕜) (b : m → 𝕜),
      ‖a - b‖ + ‖V - W‖ < δ → IsChebyshevSystem W ∧ ‖bestCoeff V a - bestCoeff W b‖ < ε := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, hopen⟩ := Metric.isOpen_iff.mp (isOpen_isChebyshevSystem (𝕜 := 𝕜)) V hV
  obtain ⟨δ₂, hδ₂, hcont⟩ := nikolsky_continuity hV hlt a ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun W b hdist ↦ ?_⟩
  have hVW : dist W V < δ₁ := by
    rw [dist_eq_norm, norm_sub_rev]
    exact lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg (a - b)))
      (hdist.trans_le (min_le_left _ _))
  exact ⟨hopen hVW, hcont W b (bestCoeff W b) (bestCoeff_isBestCoeff W b)
    (hdist.trans_le (min_le_right _ _))⟩

end ChebyshevHaar

end Papers.arxiv_2201_12301
