module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Chuaqui, Rodrigo Hernández,
   "Families of Homomorphic Mappings in the Polydisk", arXiv:2208.06934,
   https://arxiv.org/abs/2208.06934. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2208_06934.MoebiusNormalization
public import Papers.arxiv_2208_06934.Preliminaries
public import Papers.arxiv_2208_06934.SchwarzianNorm

import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IsLUB
import Papers.arxiv_2208_06934.PolydiskFamilies
import Papers.arxiv_2208_06934.SchwarzianIntegrability
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Section 4 Restricted Polydisk Families, Order Finiteness, and Compactness

This module formalizes the restricted polydisk families `𝓕_{α,r}`, their order `μ_r(α)`,
finiteness of `μ_r(α)` and `λ_α`, Montel–Hurwitz sequential compactness of `𝓕_{α,r}` and `𝓕_α`,
and extremal attainment of `μ_r(α)` and `λ_α` from Section 4 of Martin Chuaqui and
Rodrigo Hernández, *Families of Homomorphic Mappings in the Polydisk* (`arXiv:2208.06934`),
proved in Lean under standard Lean axioms.

## Main declarations

* `polydiskFamilyR`, `restrictedFamilyOrder`: the restricted family `𝓕_{α,r}` on `polydiskR n r`
  and its order `μ_r(α) = sup_{f ∈ 𝓕_{α,r}} |∇J_f(0)|`.
* `restrictedFamilyOrder_bddAbove`, `familyOrder_bddAbove`,
  `familyOrder_le_restrictedFamilyOrder`: finiteness of `μ_r(α)` and `λ_α` for `2 ≤ n`,
  `0 < r ≤ 1`, and comparison `λ_α ≤ μ_r(α)`.
* `exists_subseq_tendstoLocallyUniformlyOn_polydiskFamilyR`,
  `exists_subseq_tendstoLocallyUniformlyOn_polydiskFamily`,
  `exists_extremal_polydiskFamilyR`, `exists_extremal_polydiskFamily`: sequential compactness of
  `𝓕_{α,r}` and `𝓕_α` and attainment of `μ_r(α)` and `λ_α`.

## Source correspondence

* Section 3 (line 447) and Section 4 (lines 870–877): restricted families `𝓕_{α,r}`, order
  `μ_r(α)` `(4.1)`, compactness of `𝓕_α` and `𝓕_{α,r}`, attainment of `μ_r(α)`, and `λ_α ≤ μ_r(α)`.

## Formalization Notes

* Finiteness and compactness of `𝓕_{α,r}` and `𝓕_α` require `2 ≤ n`; see
  `README.md#formalization-notes` for the compiling `n = 1` counterexample.
-/

public section

noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Matrix

namespace Papers.arxiv_2208_06934

/-! ### 1. Restricted Families `𝓕_{α,r}` and Order `μ_r(α)` -/

/-- The restricted family `𝓕_{α,r}` of locally biholomorphic maps `f` on `polydiskR n r`
normalized by `f(0) = 0`, `Df(0) = I`, and `‖S_f(z)(v)‖_z ≤ α ‖v‖_z^2` on `polydiskR n r`
(with `0 ≤ α`). -/
@[nolint defsWithUnderscore]
def polydiskFamilyR (n : ℕ) (r α : ℝ) : Set ((Fin n → ℂ) → (Fin n → ℂ)) :=
  {f | IsLocallyBiholomorphicOn f (polydiskR n r) ∧ f 0 = 0 ∧ jacMatrix f 0 = 1 ∧ 0 ≤ α ∧
    ∀ z ∈ polydiskR n r, ∀ v : Fin n → ℂ,
      bergmanNorm z (schwarzianQuad f z v) ≤ α * bergmanNorm z v ^ 2}

/-- The restricted order `μ_r(α) = sup_{f ∈ 𝓕_{α,r}} |∇J_f(0)|`. -/
@[nolint defsWithUnderscore]
def restrictedFamilyOrder (n : ℕ) (r α : ℝ) : ℝ :=
  sSup {euclidNorm (cGrad (complexJacobian f) 0) | f ∈ polydiskFamilyR n r α}

/-- Definitional unfolding of `polydiskFamilyR`. -/
lemma polydiskFamilyR_def (n : ℕ) (r α : ℝ) :
    polydiskFamilyR n r α =
      {f | IsLocallyBiholomorphicOn f (polydiskR n r) ∧ f 0 = 0 ∧ jacMatrix f 0 = 1 ∧ 0 ≤ α ∧
        ∀ z ∈ polydiskR n r, ∀ v : Fin n → ℂ,
          bergmanNorm z (schwarzianQuad f z v) ≤ α * bergmanNorm z v ^ 2} := by rfl

/-- Membership characterization for `polydiskFamilyR`. -/
@[simp] lemma mem_polydiskFamilyR_iff {n : ℕ} {r α : ℝ} {f : (Fin n → ℂ) → (Fin n → ℂ)} :
    f ∈ polydiskFamilyR n r α ↔
      IsLocallyBiholomorphicOn f (polydiskR n r) ∧ f 0 = 0 ∧ jacMatrix f 0 = 1 ∧ 0 ≤ α ∧
        ∀ z ∈ polydiskR n r, ∀ v : Fin n → ℂ,
          bergmanNorm z (schwarzianQuad f z v) ≤ α * bergmanNorm z v ^ 2 := by rfl

/-- At radius `r = 1`, `polydiskFamilyR n 1 α` coincides with `polydiskFamily n α`. -/
@[simp] lemma polydiskFamilyR_one (n : ℕ) (α : ℝ) :
    polydiskFamilyR n 1 α = polydiskFamily n α := by
  ext f; rw [mem_polydiskFamilyR_iff, mem_polydiskFamily_iff_bound, polydiskR_one]

private lemma isLocallyBiholomorphicOn_sub {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {Ω₁ Ω₂ : Set (Fin n → ℂ)} (hsub : Ω₁ ⊆ Ω₂) (hf : IsLocallyBiholomorphicOn f Ω₂) :
    IsLocallyBiholomorphicOn f Ω₁ := by
  rw [isLocallyBiholomorphicOn_iff] at hf ⊢
  exact ⟨hf.1.mono hsub, fun z hz ↦ hf.2 z (hsub hz)⟩

/-- Restriction to a smaller polydisk `r₁ ≤ r₂` enlarges the family `𝓕_{α,r}`. -/
lemma polydiskFamilyR_anti_radius {n : ℕ} {r₁ r₂ α : ℝ} (hr : r₁ ≤ r₂) :
    polydiskFamilyR n r₂ α ⊆ polydiskFamilyR n r₁ α := by
  intro f hf; rw [mem_polydiskFamilyR_iff] at hf ⊢
  have hsub : polydiskR n r₁ ⊆ polydiskR n r₂ := by
    rw [polydiskR_def, polydiskR_def]; exact Metric.ball_subset_ball hr
  exact ⟨isLocallyBiholomorphicOn_sub hsub hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1,
    fun z hz v ↦ hf.2.2.2.2 z (hsub hz) v⟩

/-- For `r ≤ 1`, `polydiskFamily n α ⊆ polydiskFamilyR n r α`. -/
lemma polydiskFamily_subset_polydiskFamilyR {n : ℕ} {r α : ℝ} (hr : r ≤ 1) :
    polydiskFamily n α ⊆ polydiskFamilyR n r α := by
  rw [← polydiskFamilyR_one]; exact polydiskFamilyR_anti_radius hr

/-- Monotonicity of `polydiskFamilyR` in the Schwarzian bound `α`. -/
lemma polydiskFamilyR_mono {n : ℕ} {r α β : ℝ} (hαβ : α ≤ β) :
    polydiskFamilyR n r α ⊆ polydiskFamilyR n r β := by
  intro f hf; rw [mem_polydiskFamilyR_iff] at hf ⊢
  exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1.trans hαβ, fun z hz v ↦
    (hf.2.2.2.2 z hz v).trans (mul_le_mul_of_nonneg_right hαβ (sq_nonneg _))⟩

/-- For negative `α`, `polydiskFamilyR n r α` is empty. -/
lemma polydiskFamilyR_eq_empty_of_neg {n : ℕ} {r α : ℝ} (hα : α < 0) :
    polydiskFamilyR n r α = ∅ := by
  ext f; simp only [Set.mem_empty_iff_false, iff_false]
  intro hf; exact absurd (mem_polydiskFamilyR_iff.mp hf).2.2.2.1 (not_le.mpr hα)

/-- The identity map belongs to `polydiskFamilyR n r α` whenever `0 ≤ α`. -/
lemma id_mem_polydiskFamilyR {n : ℕ} {r α : ℝ} (hα : 0 ≤ α) :
    (id : (Fin n → ℂ) → (Fin n → ℂ)) ∈ polydiskFamilyR n r α := by
  rw [mem_polydiskFamilyR_iff]
  have hid_bih : IsLocallyBiholomorphicOn (id : (Fin n → ℂ) → (Fin n → ℂ)) (polydiskR n r) := by
    rw [isLocallyBiholomorphicOn_iff]
    exact ⟨differentiableOn_id, fun z _ ↦ by
      rw [complexJacobian_def, jacMatrix_id, Matrix.det_one]; exact one_ne_zero⟩
  refine ⟨hid_bih, rfl, jacMatrix_id 0, hα, fun z _ v ↦ ?_⟩
  have hq : schwarzianQuad (id : (Fin n → ℂ) → (Fin n → ℂ)) z v = 0 := by
    ext k; rw [schwarzianQuad_apply_eq_sum]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hid2 : ∀ l, cPartial2 i j (fun w : Fin n → ℂ ↦ w l) z = 0 := fun l ↦ by
      have hc : cPartial j (fun w : Fin n → ℂ ↦ w l) =
          fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℂ) l j := funext fun w ↦ by
        change cPartial j (fun x ↦ id x l) w = _; rw [← jacMatrix_apply, jacMatrix_id]
      rw [cPartial2_def, hc, cPartial_def, fderiv_const_apply, zero_apply]
    have hJ : complexJacobian (id : (Fin n → ℂ) → (Fin n → ℂ)) = fun _ ↦ 1 := by
      ext w; rw [complexJacobian_def, jacMatrix_id, Matrix.det_one]
    have hJ1 : ∀ m, cPartial m (complexJacobian (id : (Fin n → ℂ) → (Fin n → ℂ))) z = 0 :=
      fun m ↦ by rw [hJ, cPartial_def, fderiv_const_apply, zero_apply]
    simp [schwarzianCoeff_def, hid2, hJ1]
  rw [hq, bergmanNorm_zero_right]; exact mul_nonneg hα (sq_nonneg _)

/-- Definitional unfolding of `restrictedFamilyOrder`. -/
lemma restrictedFamilyOrder_def (n : ℕ) (r α : ℝ) :
    restrictedFamilyOrder n r α =
      sSup {euclidNorm (cGrad (complexJacobian f) 0) | f ∈ polydiskFamilyR n r α} := by rfl

/-- Nonnegativity of `restrictedFamilyOrder n r α`. -/
lemma restrictedFamilyOrder_nonneg (n : ℕ) (r α : ℝ) : 0 ≤ restrictedFamilyOrder n r α := by
  rw [restrictedFamilyOrder_def]
  refine Real.sSup_nonneg ?_; rintro _ ⟨_, _, rfl⟩; exact euclidNorm_nonneg _

/-- For negative `α`, `restrictedFamilyOrder n r α = 0`. -/
lemma restrictedFamilyOrder_eq_zero_of_neg {n : ℕ} {r α : ℝ} (hα : α < 0) :
    restrictedFamilyOrder n r α = 0 := by
  simp [restrictedFamilyOrder_def, polydiskFamilyR_eq_empty_of_neg hα]

/-- Pointwise bound `|∇J_f(0)| ≤ μ_r(α)` for `f ∈ polydiskFamilyR n r α`, guarded by
boundedness of the supremum set. -/
lemma euclidNorm_cGrad_complexJacobian_le_restrictedFamilyOrder {n : ℕ} {r α : ℝ}
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : f ∈ polydiskFamilyR n r α)
    (hbdd : BddAbove {euclidNorm (cGrad (complexJacobian g) 0) | g ∈ polydiskFamilyR n r α}) :
    euclidNorm (cGrad (complexJacobian f) 0) ≤ restrictedFamilyOrder n r α :=
  le_csSup hbdd ⟨f, hf, rfl⟩

/-- Characterization of `BddAbove` and `restrictedFamilyOrder n r α ≤ C` via a uniform bound
over `polydiskFamilyR n r α`. -/
theorem restrictedFamilyOrder_le_iff {n : ℕ} (r α C : ℝ) :
    (BddAbove {euclidNorm (cGrad (complexJacobian f) 0) | f ∈ polydiskFamilyR n r α} ∧
        restrictedFamilyOrder n r α ≤ C) ↔
      (0 ≤ C ∧ ∀ f ∈ polydiskFamilyR n r α, euclidNorm (cGrad (complexJacobian f) 0) ≤ C) := by
  refine ⟨fun ⟨hbdd, hle⟩ ↦ ⟨(restrictedFamilyOrder_nonneg n r α).trans hle, fun f hf ↦
    (euclidNorm_cGrad_complexJacobian_le_restrictedFamilyOrder hf hbdd).trans hle⟩,
    fun ⟨hC, hbound⟩ ↦ ⟨⟨C, by rintro _ ⟨f, hf, rfl⟩; exact hbound f hf⟩,
      Real.sSup_le (by rintro _ ⟨f, hf, rfl⟩; exact hbound f hf) hC⟩⟩

/-! ### 2. Polarization and Finiteness of `μ_r(α)` and `λ_α` (`2 ≤ n`, `0 < r ≤ 1`) -/

section Boundedness

private lemma sqrt_two_mul_norm_le_bergmanNorm {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ polydisk n)
    (u : Fin n → ℂ) (k : Fin n) : Real.sqrt 2 * ‖u k‖ ≤ bergmanNorm z u := by
  have hk_pos : 0 < 1 - ‖z k‖ ^ 2 :=
    sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_polydisk_iff.mp hz k) two_ne_zero)
  have hsingle : ‖u k‖ ^ 2 ≤ ‖u k‖ ^ 2 / (1 - ‖z k‖ ^ 2) ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hk_pos)).mpr
      (mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [sq_nonneg ‖z k‖]))
  have hsum : ‖u k‖ ^ 2 / (1 - ‖z k‖ ^ 2) ^ 2 ≤ ∑ i : Fin n, ‖u i‖ ^ 2 / (1 - ‖z i‖ ^ 2) ^ 2 :=
    Finset.single_le_sum (f := fun i : Fin n ↦ ‖u i‖ ^ 2 / (1 - ‖z i‖ ^ 2) ^ 2)
      (fun i _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ k)
  have hsq : (Real.sqrt 2 * ‖u k‖) ^ 2 ≤ bergmanNorm z u ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two, bergmanNorm_sq, bergmanNormSq_def]
    exact mul_le_mul_of_nonneg_left (hsingle.trans hsum) zero_le_two
  exact (sq_le_sq₀ (by positivity) (bergmanNorm_nonneg z u)).mp hsq

/-- Evaluating `schwarzianQuad f z` on the `i`-th coordinate basis vector recovers the diagonal
Schwarzian coefficient `S^k_{ii} f(z)`. -/
lemma schwarzianQuad_single_apply {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (z : Fin n → ℂ) (k i : Fin n) :
    schwarzianQuad f z (Pi.single i (1 : ℂ)) k = schwarzianCoeff f k i i z := by
  rw [schwarzianQuad_apply_eq_sum,
    Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
      simp [Pi.single_apply, ha])
      (fun hi ↦ absurd (Finset.mem_univ i) hi),
    Finset.sum_eq_single i (fun b _ hb ↦ by simp [hb])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp

/-- Polarization identity recovering `4 * S^k_{ij} f(z)` from `schwarzianQuad f z` on
`e_i ± e_j`. -/
lemma schwarzianQuad_polarize {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω)
    {z : Fin n → ℂ} (hz : z ∈ Ω) (k i j : Fin n) :
    schwarzianQuad f z (Pi.single i (1 : ℂ) + Pi.single j (1 : ℂ)) k -
        schwarzianQuad f z (Pi.single i (1 : ℂ) - Pi.single j (1 : ℂ)) k =
      4 * schwarzianCoeff f k i j z := by
  let ei : Fin n → ℂ := Pi.single i (1 : ℂ); let ej : Fin n → ℂ := Pi.single j (1 : ℂ)
  rw [schwarzianQuad_apply_eq_sum, schwarzianQuad_apply_eq_sum, ← Finset.sum_sub_distrib]
  have hs : ∀ p q : Fin n,
      ∑ a, ∑ b, 2 * ((Pi.single p (1 : ℂ) : Fin n → ℂ) a *
          (Pi.single q (1 : ℂ) : Fin n → ℂ) b) * schwarzianCoeff f k a b z =
        2 * schwarzianCoeff f k p q z := fun p q ↦ by
    rw [Finset.sum_eq_single p (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
        simp [Pi.single_apply, ha])
      (fun hp ↦ absurd (Finset.mem_univ p) hp),
      Finset.sum_eq_single q (fun b _ hb ↦ by simp [hb])
      (fun hq ↦ absurd (Finset.mem_univ q) hq)]
    simp
  have hsum : ∑ a, ((∑ b, (ei + ej) a * (ei + ej) b * schwarzianCoeff f k a b z) -
        ∑ b, (ei - ej) a * (ei - ej) b * schwarzianCoeff f k a b z) =
      (∑ a, ∑ b, 2 * (ei a * ej b) * schwarzianCoeff f k a b z) +
        (∑ a, ∑ b, 2 * (ej a * ei b) * schwarzianCoeff f k a b z) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [hsum, hs i j, hs j i, schwarzianCoeff_symm hΩ hf hz k i j]; ring

private lemma norm_schwarzianCoeff_le_of_mem_polydiskR {n : ℕ} {r α : ℝ}
    (hr1 : r < 1) {f : (Fin n → ℂ) → (Fin n → ℂ)}
    (hf : f ∈ polydiskFamilyR n r α) {z : Fin n → ℂ} (hz : z ∈ polydiskR n r) (k i j : Fin n) :
    ‖schwarzianCoeff f k i j z‖ ≤ Real.sqrt 2 * α / (1 - r ^ 2) ^ 2 := by
  obtain ⟨hf_bih, _, _, hα, hbound⟩ := mem_polydiskFamilyR_iff.mp hf
  have hf_diff := ((isLocallyBiholomorphicOn_iff f (polydiskR n r)).mp hf_bih).1
  have hzr : ∀ m : Fin n, ‖z m‖ < r := fun m ↦
    (norm_le_pi_norm z m).trans_lt (by simpa [polydiskR_def, mem_ball_zero_iff] using hz)
  have hz_poly : z ∈ polydisk n := polydiskR_subset_polydisk hr1.le hz
  have hr_sq_pos : 0 < 1 - r ^ 2 :=
    sub_pos.mpr (pow_lt_one₀ (lt_of_le_of_lt (norm_nonneg _) (hzr i)).le hr1 two_ne_zero)
  have hden_le : ∀ m : Fin n, 1 / (1 - ‖z m‖ ^ 2) ^ 2 ≤ 1 / (1 - r ^ 2) ^ 2 := fun m ↦
    one_div_le_one_div_of_le (sq_pos_of_pos hr_sq_pos)
      (pow_le_pow_left₀ hr_sq_pos.le (by nlinarith [hzr m, norm_nonneg (z m)]) 2)
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  by_cases hij : i = j
  · subst hij
    have hv_sq : bergmanNorm z (Pi.single i (1 : ℂ)) ^ 2 ≤ 2 / (1 - r ^ 2) ^ 2 := by
      rw [bergmanNorm_sq, bergmanNormSq_def, Finset.sum_eq_single i (fun a _ ha ↦ by simp [ha])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (hden_le i) zero_le_two
    have hq2 := (sqrt_two_mul_norm_le_bergmanNorm hz_poly (schwarzianQuad f z (Pi.single i 1))
      k).trans ((hbound z hz _).trans (mul_le_mul_of_nonneg_left hv_sq hα))
    rw [schwarzianQuad_single_apply] at hq2
    have hm := mul_le_mul_of_nonneg_right hq2 (sq_nonneg (1 - r ^ 2))
    rw [mul_assoc α, div_mul_cancel₀ _ (sq_pos_of_pos hr_sq_pos).ne'] at hm
    exact (le_div_iff₀ (sq_pos_of_pos hr_sq_pos)).mpr (by nlinarith [hsqrt2, hsq2])
  · let ei : Fin n → ℂ := Pi.single i (1 : ℂ); let ej : Fin n → ℂ := Pi.single j (1 : ℂ)
    have hv_pm : ∀ ε : ℂ, ‖ε‖ = 1 → bergmanNorm z (ei + ε • ej) ^ 2 ≤ 4 / (1 - r ^ 2) ^ 2 := by
      intro ε hε; rw [bergmanNorm_sq, bergmanNormSq_def]
      have hsplit : ∑ m : Fin n, ‖(ei + ε • ej) m‖ ^ 2 / (1 - ‖z m‖ ^ 2) ^ 2 =
          1 / (1 - ‖z i‖ ^ 2) ^ 2 + 1 / (1 - ‖z j‖ ^ 2) ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) _
            (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
        have htail : ∑ m ∈ (Finset.univ.erase i).erase j,
            ‖(ei + ε • ej) m‖ ^ 2 / (1 - ‖z m‖ ^ 2) ^ 2 = 0 := Finset.sum_eq_zero fun m hm ↦ by
          simp [ei, ej, (Finset.mem_erase.mp hm).1,
            (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1]
        rw [htail, add_zero]; simp [ei, ej, hij, Ne.symm hij, hε]
      rw [hsplit]
      calc 2 * (1 / (1 - ‖z i‖ ^ 2) ^ 2 + 1 / (1 - ‖z j‖ ^ 2) ^ 2)
          ≤ 2 * (1 / (1 - r ^ 2) ^ 2 + 1 / (1 - r ^ 2) ^ 2) := by linarith [hden_le i, hden_le j]
        _ = 4 / (1 - r ^ 2) ^ 2 := by ring
    have hqp : Real.sqrt 2 * ‖schwarzianQuad f z (ei + ej) k‖ ≤ α * (4 / (1 - r ^ 2) ^ 2) :=
      (sqrt_two_mul_norm_le_bergmanNorm hz_poly _ k).trans ((hbound z hz _).trans
        (mul_le_mul_of_nonneg_left (by simpa using hv_pm 1 norm_one) hα))
    have hqm : Real.sqrt 2 * ‖schwarzianQuad f z (ei - ej) k‖ ≤ α * (4 / (1 - r ^ 2) ^ 2) :=
      (sqrt_two_mul_norm_le_bergmanNorm hz_poly _ k).trans ((hbound z hz _).trans
        (mul_le_mul_of_nonneg_left
          (by simpa [sub_eq_add_neg, neg_one_smul] using hv_pm (-1) (by simp)) hα))
    have hpol := congrArg norm (schwarzianQuad_polarize (isOpen_polydiskR n r) hf_diff hz k i j)
    rw [norm_mul, Complex.norm_ofNat] at hpol
    have htri : 4 * ‖schwarzianCoeff f k i j z‖ ≤
        ‖schwarzianQuad f z (ei + ej) k‖ + ‖schwarzianQuad f z (ei - ej) k‖ := by
      rw [← hpol]; exact norm_sub_le _ _
    have hmul : 4 * Real.sqrt 2 * ‖schwarzianCoeff f k i j z‖ ≤
        2 * (α * (4 / (1 - r ^ 2) ^ 2)) := by nlinarith [htri, hqp, hqm, hsqrt2]
    have hm : 4 * Real.sqrt 2 * ‖schwarzianCoeff f k i j z‖ * (1 - r ^ 2) ^ 2 ≤ 8 * α :=
      (mul_le_mul_of_nonneg_right hmul (sq_nonneg (1 - r ^ 2))).trans_eq
        (by field_simp [(sq_pos_of_pos hr_sq_pos).ne']; ring)
    exact (le_div_iff₀ (sq_pos_of_pos hr_sq_pos)).mpr (by nlinarith [hsqrt2, hsq2])

private lemma norm_cPartial_schwarzianCoeff_le_of_mem_polydiskR {n : ℕ} {r ρ α : ℝ}
    (hρr : ρ < r) (hr1 : r < 1) {f : (Fin n → ℂ) → (Fin n → ℂ)}
    (hf : f ∈ polydiskFamilyR n r α) {z : Fin n → ℂ} (hz : z ∈ polydiskR n ρ)
    (m k i j : Fin n) :
    ‖cPartial m (schwarzianCoeff f k i j) z‖ ≤
      2 * (Real.sqrt 2 * α / (1 - r ^ 2) ^ 2) / (r - ρ) := by
  have hball_sub : Metric.ball z (r - ρ) ⊆ polydiskR n r := fun y hy ↦ by
    rw [polydiskR_def, Metric.mem_ball, dist_zero_right] at hz ⊢
    rw [Metric.mem_ball, dist_eq_norm] at hy
    calc ‖y‖ = ‖(y - z) + z‖ := by congr 1; abel
      _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
      _ < (r - ρ) + ρ := add_lt_add hy hz
      _ = r := by ring
  have hfd := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
    ((differentiableOn_schwarzianCoeff (isOpen_polydiskR n r)
      (mem_polydiskFamilyR_iff.mp hf).1 k i j).mono hball_sub)
    (sub_pos.mpr hρr) fun y hy ↦
      norm_schwarzianCoeff_le_of_mem_polydiskR hr1 hf (hball_sub hy) k i j
  have hunit : ‖(Pi.single m (1 : ℂ) : Fin n → ℂ)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a ↦ by by_cases ha : a = m <;> simp [ha]
  rw [cPartial_def]
  exact ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hunit)).trans hfd

private lemma norm_schwarzianZeroCoeff_le_of_mem_polydiskR {n : ℕ} (hn : 2 ≤ n) {r ρ α : ℝ}
    (hρr : ρ < r) (hr1 : r < 1) {f : (Fin n → ℂ) → (Fin n → ℂ)}
    (hf : f ∈ polydiskFamilyR n r α) {z : Fin n → ℂ} (hz : z ∈ polydiskR n ρ) (i j : Fin n) :
    let M₁ := Real.sqrt 2 * α / (1 - r ^ 2) ^ 2
    ‖schwarzianZeroCoeff f i j z‖ ≤
      ((n : ℝ) * (2 * M₁ / (r - ρ)) + (n : ℝ) ^ 2 * M₁ ^ 2) / ((n : ℝ) - 1) := by
  intro M₁; obtain ⟨hf_bih, _, _, hα, _⟩ := mem_polydiskFamilyR_iff.mp hf
  have hM₁ : 0 ≤ M₁ := by positivity
  have hz_r : z ∈ polydiskR n r := by
    rw [polydiskR_def] at hz ⊢; exact Metric.ball_subset_ball hρr.le hz
  rw [schwarzianZeroCoeff_eq_sum_cPartial hn (isOpen_polydiskR n r) hf_bih hz_r i j]
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hinv_norm : ‖-(1 / ((n : ℂ) - 1))‖ = 1 / ((n : ℝ) - 1) := by
    have hc : ((n : ℂ) - 1) = (((n : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [norm_neg, norm_div, norm_one, hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn1_pos]
  have hinv_norm' : ‖1 / ((n : ℂ) - 1)‖ = 1 / ((n : ℝ) - 1) := by simpa [norm_neg] using hinv_norm
  have hsum1 : ‖∑ m, cPartial m (schwarzianCoeff f m i j) z‖ ≤ (n : ℝ) * (2 * M₁ / (r - ρ)) :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun m _ ↦
      norm_cPartial_schwarzianCoeff_le_of_mem_polydiskR hρr hr1 hf hz m m i j).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
  have hsum2 : ‖∑ m, ∑ k, schwarzianCoeff f k m j z * schwarzianCoeff f m i k z‖ ≤
      (n : ℝ) ^ 2 * M₁ ^ 2 := by
    refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun m _ ↦ by
      simpa only [norm_mul] using norm_sum_le Finset.univ
        (fun k ↦ schwarzianCoeff f k m j z * schwarzianCoeff f m i k z)).trans ?_
    refine (Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun k _ ↦
      mul_le_mul (norm_schwarzianCoeff_le_of_mem_polydiskR hr1 hf hz_r k m j)
        (norm_schwarzianCoeff_le_of_mem_polydiskR hr1 hf hz_r m i k) (norm_nonneg _) hM₁).trans_eq
      ?_
    simp [nsmul_eq_mul]; ring
  calc ‖-(1 / ((n : ℂ) - 1)) * ∑ m, cPartial m (schwarzianCoeff f m i j) z +
          1 / ((n : ℂ) - 1) * ∑ m, ∑ k, schwarzianCoeff f k m j z * schwarzianCoeff f m i k z‖
      ≤ ‖-(1 / ((n : ℂ) - 1))‖ * ‖∑ m, cPartial m (schwarzianCoeff f m i j) z‖ +
          ‖1 / ((n : ℂ) - 1)‖ *
            ‖∑ m, ∑ k, schwarzianCoeff f k m j z * schwarzianCoeff f m i k z‖ := by
        simpa only [norm_mul] using norm_add_le
          (-(1 / ((n : ℂ) - 1)) * ∑ m, cPartial m (schwarzianCoeff f m i j) z)
          (1 / ((n : ℂ) - 1) * ∑ m, ∑ k, schwarzianCoeff f k m j z * schwarzianCoeff f m i k z)
    _ ≤ (1 / ((n : ℝ) - 1)) * ((n : ℝ) * (2 * M₁ / (r - ρ))) +
          (1 / ((n : ℝ) - 1)) * ((n : ℝ) ^ 2 * M₁ ^ 2) := by
        rw [hinv_norm, hinv_norm']
        exact add_le_add (mul_le_mul_of_nonneg_left hsum1 (one_div_nonneg.mpr hn1_pos.le))
          (mul_le_mul_of_nonneg_left hsum2 (one_div_nonneg.mpr hn1_pos.le))
    _ = ((n : ℝ) * (2 * M₁ / (r - ρ)) + (n : ℝ) ^ 2 * M₁ ^ 2) / ((n : ℝ) - 1) := by ring

private lemma cGrad_normalizedPDESol_zero_of_open {n : ℕ} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (h0 : (0 : Fin n → ℂ) ∈ Ω) {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {u₀ : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f Ω) (hf0 : f 0 = 0)
    (hjac0 : jacMatrix f 0 = 1) (hu₀ : DifferentiableOn ℂ u₀ Ω) (hu₀0 : u₀ 0 = 1)
    (hgrad_u₀ : cGrad u₀ 0 = -normCoeff f) :
    cGrad (normalizedPDESol f u₀) 0 = 0 := by
  have hf_at := hf.differentiableAt (hΩ.mem_nhds h0)
  have hu_at := hu₀.differentiableAt (hΩ.mem_nhds h0)
  let p : Fin n → (Fin n → ℂ) →L[ℂ] ℂ := fun i ↦
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i
  have hL_fd : HasFDerivAt (fun z ↦ 1 + ∑ i : Fin n, normCoeff f i * f z i)
      (∑ i : Fin n, normCoeff f i • ((p i).comp (fderiv ℂ f 0))) 0 :=
    (HasFDerivAt.fun_sum fun i _ ↦
      ((p i).hasFDerivAt.comp 0 hf_at.hasFDerivAt).const_mul (normCoeff f i)).const_add 1
  ext k; rw [cGrad_apply, Pi.zero_apply]
  have heq_u : normalizedPDESol f u₀ = fun z ↦ (1 + ∑ i : Fin n, normCoeff f i * f z i) * u₀ z :=
    funext fun z ↦ normalizedPDESol_apply f u₀ z
  rw [heq_u, cPartial_mul hL_fd.differentiableAt hu_at k, hu₀0, mul_one]
  have hL_part : cPartial k (fun z ↦ 1 + ∑ i : Fin n, normCoeff f i * f z i) 0 = normCoeff f k := by
    rw [cPartial_def, hL_fd.fderiv, sum_apply]
    calc ∑ i : Fin n, (normCoeff f i • ((p i).comp (fderiv ℂ f 0))) (Pi.single k 1)
        = ∑ i : Fin n, normCoeff f i * jacMatrix f 0 i k := Finset.sum_congr rfl fun i _ ↦ by
            have hpi := (p i).hasFDerivAt.comp 0 hf_at.hasFDerivAt
            rw [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, jacMatrix_apply,
              cPartial_def, show (fun w ↦ f w i) = ⇑(p i) ∘ f from rfl, hpi.fderiv]; rfl
      _ = normCoeff f k := by simp_rw [hjac0, Matrix.one_apply]; simp
  have hu0_part : cPartial k u₀ 0 = -normCoeff f k := by
    simpa [cGrad_apply] using congrFun hgrad_u₀ k
  rw [show (1 + ∑ i : Fin n, normCoeff f i * f 0 i) = 1 from by simp [hf0], hL_part, hu0_part]
  ring

private lemma cPartial_mul_id_coord_zero {n : ℕ} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (h0 : (0 : Fin n → ℂ) ∈ Ω) {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {u₀ : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f Ω) (hf0 : f 0 = 0)
    (hjac0 : jacMatrix f 0 = 1) (hu₀ : DifferentiableOn ℂ u₀ Ω) (hu₀0 : u₀ 0 = 1)
    (m j : Fin n) :
    cPartial j (fun z ↦ f z m * u₀ z) 0 = if m = j then 1 else 0 := by
  have hf_m : DifferentiableAt ℂ (fun z ↦ f z m) 0 :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ)
      m).differentiableAt.comp 0 (hf.differentiableAt (hΩ.mem_nhds h0))
  rw [cPartial_mul hf_m (hu₀.differentiableAt (hΩ.mem_nhds h0)) j, hu₀0, mul_one, hf0,
    Pi.zero_apply, zero_mul, add_zero, ← jacMatrix_apply, hjac0, Matrix.one_apply]

private lemma restrictedFamilyOrder_bddAbove_of_lt {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {α : ℝ} (hα : 0 ≤ α) :
    BddAbove {euclidNorm (cGrad (complexJacobian f) 0) | f ∈ polydiskFamilyR n r α} := by
  let M₁ : ℝ := Real.sqrt 2 * α / (1 - r ^ 2) ^ 2
  have hM₁ : 0 ≤ M₁ := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let M₀ : ℝ := ((n : ℝ) * (2 * M₁ / (r / 2)) + (n : ℝ) ^ 2 * M₁ ^ 2) / ((n : ℝ) - 1)
  have hM₀ : 0 ≤ M₀ := by positivity
  let ρ : ℝ := r / 2; have hρ_pos : 0 < ρ := half_pos hr0
  let E_max : ℝ := Real.exp (pdeGronwallConst n ρ M₁ M₀)
  have hE_pos : 0 < E_max := Real.exp_pos _
  let C₂ : ℝ := 8 * (n : ℝ) * Real.sqrt E_max / r
  have hC₂ : 0 ≤ C₂ := by positivity
  let r₁ : ℝ := min (r / 4) (1 / (2 * C₂ + 1))
  have hr₁_pos : 0 < r₁ := by positivity
  let M_g : ℝ := 2 * Real.sqrt E_max; have hMg_pos : 0 < M_g := by positivity
  let s₁ : ℝ := uniformCoveringRadius r₁ M_g
  have hs₁_pos : 0 < s₁ := uniformCoveringRadius_pos hr₁_pos hMg_pos.le
  refine ⟨((n : ℝ) + 1) / s₁, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨hf_bih, hf0, hjac0, _, _⟩ := mem_polydiskFamilyR_iff.mp hf
  have hf_diff := ((isLocallyBiholomorphicOn_iff f (polydiskR n r)).mp hf_bih).1
  have hΩ := isOpen_polydiskR n r; have h0_mem := zero_mem_polydiskR (n := n) hr0
  obtain ⟨u₀, hu₀_diff, hu₀_0, hpow₀, hgrad_u₀⟩ :=
    exists_differentiableOn_pow_mul_eq_jacobian_zero hΩ (convex_polydiskR n r) h0_mem hf_bih
  have hJ0 : complexJacobian f 0 = 1 := by rw [complexJacobian_def, hjac0, Matrix.det_one]
  have hpow : ∀ z ∈ polydiskR n r, u₀ z ^ (n + 1) * complexJacobian f z = 1 := fun z hz ↦ by
    simpa [hJ0] using hpow₀ z hz
  have hgrad_u₀' : cGrad u₀ 0 = -normCoeff f := by
    rw [hgrad_u₀, hJ0, inv_one, one_smul, normCoeff_def]; ext i; simp
  let u := normalizedPDESol f u₀
  have hball_sub : Metric.ball (0 : Fin n → ℂ) ρ ⊆ polydiskR n r := by
    rw [polydiskR_def]; exact Metric.ball_subset_ball (by dsimp only [ρ]; linarith)
  have hf_sub := isLocallyBiholomorphicOn_sub hball_sub hf_bih
  have hf_sub_diff := ((isLocallyBiholomorphicOn_iff f (Metric.ball 0 ρ)).mp hf_sub).1
  have hu₀_sub := hu₀_diff.mono hball_sub
  have hpow_sub : ∀ z ∈ Metric.ball (0 : Fin n → ℂ) ρ, u₀ z ^ (n + 1) * complexJacobian f z = 1 :=
    fun z hz ↦ hpow z (hball_sub hz)
  have hu₀_sol := isSolution_schwarzianSystem_of_pow_mul isOpen_ball hf_sub_diff hu₀_sub
    one_ne_zero hpow_sub
  have hvm_sol : ∀ m : Fin n,
      (schwarzianSystem f).IsSolution (Metric.ball 0 ρ) (fun z ↦ f z m * u₀ z) := fun m ↦
    isSolution_mul_schwarzianSystem isOpen_ball hf_sub hu₀_sub one_ne_zero hpow_sub m
  have hu_sol : (schwarzianSystem f).IsSolution (Metric.ball 0 ρ) u := by
    have hadd := SchwarzianPDE.isSolution_add isOpen_ball hu₀_sol
      (SchwarzianPDE.isSolution_sum isOpen_ball (normCoeff f) hvm_sol)
    have heq : (fun z ↦ u₀ z + ∑ i : Fin n, normCoeff f i * (f z i * u₀ z)) = u := by
      ext z; dsimp only [u]; rw [normalizedPDESol_apply, add_mul, one_mul, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rwa [← heq]
  have hS_bd : ∀ z ∈ Metric.ball (0 : Fin n → ℂ) ρ,
      (∀ k i j, ‖(schwarzianSystem f).P k i j z‖ ≤ M₁) ∧
      (∀ i j, ‖(schwarzianSystem f).P0 i j z‖ ≤ M₀) := fun z hz ↦ by
    have hz' : z ∈ polydiskR n (r / 2) := by rw [polydiskR_def]; exact hz
    refine ⟨fun k i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [schwarzianSystem_P]
      exact norm_schwarzianCoeff_le_of_mem_polydiskR hr1 hf (hball_sub hz) k i j
    · rw [schwarzianSystem_P0]
      simpa [M₀, M₁, show r - r / 2 = r / 2 by ring] using
        norm_schwarzianZeroCoeff_le_of_mem_polydiskR hn (half_lt_self hr0) hr1 hf hz' i j
  have hu_grad0 : cGrad u 0 = 0 :=
    cGrad_normalizedPDESol_zero_of_open hΩ h0_mem hf_diff hf0 hjac0 hu₀_diff hu₀_0 hgrad_u₀'
  have hu0 : u 0 = 1 := normalizedPDESol_zero hf0 hu₀_0
  have hu_init : ‖u 0‖ ^ 2 + ∑ j, ‖cPartial j u 0‖ ^ 2 = 1 := by
    have h0j : ∀ j, cPartial j u 0 = 0 := fun j ↦ by
      simpa [cGrad_apply] using congrFun hu_grad0 j
    simp [hu0, h0j]
  have hu_bound : ∀ z ∈ Metric.ball (0 : Fin n → ℂ) ρ,
      ‖u z‖ ^ 2 + ∑ j, ‖cPartial j u z‖ ^ 2 ≤ E_max := fun z hz ↦ by
    simpa [hu_init] using pde_solution_norm_sq_add_grad_le hρ_pos hM₁ hM₀ hS_bd hu_sol hz
  have hvm_bound : ∀ m : Fin n, ∀ z ∈ Metric.ball (0 : Fin n → ℂ) ρ,
      ‖f z m * u₀ z‖ ^ 2 ≤ E_max := fun m z hz ↦ by
    have hc : ∀ j, cPartial j (fun w ↦ f w m * u₀ w) 0 = if m = j then 1 else 0 := fun j ↦
      cPartial_mul_id_coord_zero hΩ h0_mem hf_diff hf0 hjac0 hu₀_diff hu₀_0 m j
    have hsum_sq : ∑ j : Fin n, ‖cPartial j (fun w ↦ f w m * u₀ w) 0‖ ^ 2 = 1 := by
      simp_rw [hc]; rw [Finset.sum_eq_single m (fun j _ hj ↦ by simp [Ne.symm hj])
        (fun hm ↦ absurd (Finset.mem_univ m) hm)]; simp
    have hinit : ‖f 0 m * u₀ 0‖ ^ 2 + ∑ j, ‖cPartial j (fun w ↦ f w m * u₀ w) 0‖ ^ 2 = 1 := by
      simp [hf0, hsum_sq]
    have hb := pde_solution_norm_sq_add_grad_le hρ_pos hM₁ hM₀ hS_bd (hvm_sol m) hz
    rw [hinit, one_mul] at hb
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans hb
  have hu_diff : DifferentiableOn ℂ u (Metric.ball 0 ρ) := by
    rw [show u = fun z ↦ (1 + ∑ i : Fin n, normCoeff f i * f z i) * u₀ z from
      funext fun z ↦ normalizedPDESol_apply f u₀ z]
    exact ((differentiableOn_const 1).add (DifferentiableOn.fun_sum fun i _ ↦
      (differentiableOn_const _).mul ((ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin n ↦ ℂ) i).differentiable.comp_differentiableOn
        (hf_diff.mono hball_sub)))).fun_mul hu₀_sub
  have hdu_le : ∀ y ∈ Metric.ball (0 : Fin n → ℂ) ρ,
      ‖fderiv ℂ u y‖ ≤ (n : ℝ) * Real.sqrt E_max := fun y hy ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [fderiv_apply_eq_sum_cPartial u y v]
    have hcp : ∀ j, ‖cPartial j u y‖ ≤ Real.sqrt E_max := fun j ↦ Real.le_sqrt_of_sq_le <| by
      linarith [hu_bound y hy, sq_nonneg ‖u y‖, Finset.single_le_sum
        (f := fun j ↦ ‖cPartial j u y‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)]
    calc ‖∑ j, v j • cPartial j u y‖
        ≤ ∑ j, ‖v j‖ * ‖cPartial j u y‖ := by
          simpa only [norm_smul] using norm_sum_le Finset.univ (fun j ↦ v j • cPartial j u y)
      _ ≤ ∑ _j : Fin n, ‖v‖ * Real.sqrt E_max := Finset.sum_le_sum fun j _ ↦
          mul_le_mul (norm_le_pi_norm v j) (hcp j) (norm_nonneg _) (norm_nonneg _)
      _ = ((n : ℝ) * Real.sqrt E_max) * ‖v‖ := by simp [nsmul_eq_mul]; ring
  have hddu_le : ∀ y ∈ Metric.ball (0 : Fin n → ℂ) (r / 4),
      ‖fderiv ℂ (fderiv ℂ u) y‖ ≤ C₂ := fun y hy ↦ by
    have hball_y : Metric.ball y (r / 4) ⊆ Metric.ball (0 : Fin n → ℂ) ρ := fun w hw ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hy ⊢; rw [Metric.mem_ball, dist_eq_norm] at hw
      calc ‖w‖ = ‖(w - y) + y‖ := by congr 1; abel
        _ ≤ ‖w - y‖ + ‖y‖ := norm_add_le _ _
        _ < r / 4 + r / 4 := add_lt_add hw hy
        _ = ρ := by dsimp only [ρ]; ring
    have hdu_diff : DifferentiableOn ℂ (fderiv ℂ u) (Metric.ball (0 : Fin n → ℂ) ρ) :=
      ((hu_diff.analyticOnNhd_of_finiteDimensional isOpen_ball).fderiv_of_isOpen
        isOpen_ball).differentiableOn
    refine (TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
      (hdu_diff.mono hball_y) (by positivity) (fun w hw ↦ hdu_le w (hball_y hw))).trans_eq ?_
    dsimp only [C₂]; field_simp [hr0.ne']; ring
  have hdu0 : fderiv ℂ u 0 = 0 := by
    ext v; rw [fderiv_apply_eq_sum_cPartial u 0 v, zero_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by
      have hj := congrFun hu_grad0 j
      simp only [cGrad_apply, Pi.zero_apply] at hj; rw [hj, smul_zero]
  have hr₁_le_r4 : r₁ ≤ r / 4 := min_le_left _ _
  have hball_r1_r4 := Metric.ball_subset_ball (x := (0 : Fin n → ℂ)) hr₁_le_r4
  have hball_r1_rho : Metric.ball (0 : Fin n → ℂ) r₁ ⊆ Metric.ball (0 : Fin n → ℂ) ρ :=
    hball_r1_r4.trans (Metric.ball_subset_ball (by dsimp only [ρ]; linarith))
  have hdu_small : ∀ y ∈ Metric.ball (0 : Fin n → ℂ) r₁, ‖fderiv ℂ u y‖ ≤ C₂ * r₁ := fun y hy ↦ by
    have hdu_diff : DifferentiableOn ℂ (fderiv ℂ u) (Metric.ball (0 : Fin n → ℂ) (r / 4)) :=
      (((hu_diff.analyticOnNhd_of_finiteDimensional isOpen_ball).fderiv_of_isOpen
        isOpen_ball).differentiableOn).mono
        (Metric.ball_subset_ball (by dsimp only [ρ]; linarith))
    have hmvt := (convex_ball (0 : Fin n → ℂ) (r / 4)).norm_image_sub_le_of_norm_fderivWithin_le
      hdu_diff (fun w hw ↦ by rw [fderivWithin_of_isOpen isOpen_ball hw]; exact hddu_le w hw)
      (mem_ball_self (by positivity)) (hball_r1_r4 hy)
    rw [hdu0, sub_zero, sub_zero] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy).le hC₂)
  have hu_lower : ∀ z ∈ Metric.ball (0 : Fin n → ℂ) r₁, (1 / 2 : ℝ) ≤ ‖u z‖ := fun z hz ↦ by
    have hmvt := (convex_ball (0 : Fin n → ℂ) r₁).norm_image_sub_le_of_norm_fderivWithin_le
      (hu_diff.mono hball_r1_rho)
      (fun w hw ↦ by rw [fderivWithin_of_isOpen isOpen_ball hw]; exact hdu_small w hw)
      (mem_ball_self hr₁_pos) hz
    rw [hu0, sub_zero] at hmvt
    have hz_lt1 : ‖z‖ ≤ 1 := by linarith [mem_ball_zero_iff.mp hz, hr₁_le_r4]
    have hhalf : C₂ * r₁ * ‖z‖ ≤ 1 / 2 := by
      calc C₂ * r₁ * ‖z‖ ≤ C₂ * r₁ := by nlinarith [mul_nonneg hC₂ hr₁_pos.le]
        _ ≤ C₂ * (1 / (2 * C₂ + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC₂
        _ ≤ 1 / 2 := by rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]; linarith
    have htri : (1 : ℝ) ≤ ‖u z - 1‖ + ‖u z‖ := by
      calc (1 : ℝ) = ‖-(u z - 1) + u z‖ := by rw [show -(u z - 1) + u z = 1 from by ring, norm_one]
        _ ≤ ‖u z - 1‖ + ‖u z‖ := by simpa only [norm_neg] using norm_add_le (-(u z - 1)) (u z)
    linarith [hmvt.trans hhalf]
  let g := normalizedMap f
  have hden_ne : ∀ z ∈ Metric.ball (0 : Fin n → ℂ) r₁,
      1 + ∑ i : Fin n, normCoeff f i * f z i ≠ 0 := fun z hz h0 ↦ by
    have h0' := hu_lower z hz
    have huz0 : u z = 0 := by dsimp only [u]; rw [normalizedPDESol_apply, h0, zero_mul]
    rw [huz0, norm_zero] at h0'; linarith
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : Fin n → ℂ) r₁) :=
    ((isLocallyBiholomorphicOn_iff _ _).mp
      (isLocallyBiholomorphicOn_normalizedMap hΩ hf_bih)).1.mono
      fun z hz ↦ ⟨hball_sub (hball_r1_rho hz), hden_ne z hz⟩
  have hg_bd : ∀ z ∈ Metric.ball (0 : Fin n → ℂ) r₁, ‖g z‖ ≤ M_g := fun z hz ↦ by
    rw [pi_norm_le_iff_of_nonneg hMg_pos.le]; intro m
    have hu₀z : u₀ z ≠ 0 := fun h0 ↦ by
      have := hpow z (hball_sub (hball_r1_rho hz)); simp [h0] at this
    have hgm : g z m = (f z m * u₀ z) / u z := by
      dsimp only [g, u]; rw [normalizedMap_apply, moebiusNormMap_apply, normalizedPDESol_apply]
      field_simp [hu₀z, hden_ne z hz]
    rw [hgm, norm_div]
    calc ‖f z m * u₀ z‖ / ‖u z‖
        ≤ Real.sqrt E_max / (1 / 2) := div_le_div₀ (Real.sqrt_nonneg _)
          (Real.le_sqrt_of_sq_le (hvm_bound m z (hball_r1_rho hz))) (by norm_num) (hu_lower z hz)
      _ = M_g := by dsimp only [M_g]; ring
  have hcover := euclidBall_subset_image_of_uniform_bound hr₁_pos hMg_pos.le hg_diff
    (normalizedMap_zero hf0) (fderiv_normalizedMap_zero hΩ h0_mem hf_diff hf0 hjac0) hg_bd
  have ha_le : euclidNorm (normCoeff f) ≤ 1 / s₁ := by
    by_contra hgt; push Not at hgt
    have ha_pos : 0 < euclidNorm (normCoeff f) := lt_trans (one_div_pos.mpr hs₁_pos) hgt
    let a := normCoeff f
    let w : Fin n → ℂ := fun i ↦ star (a i) / ((euclidNorm a ^ 2 : ℝ) : ℂ)
    have hw_norm : euclidNorm w = 1 / euclidNorm a := by
      rw [euclidNorm_def]
      have hsum : ∑ i : Fin n, ‖w i‖ ^ 2 = (1 / euclidNorm a) ^ 2 := by
        calc ∑ i : Fin n, ‖w i‖ ^ 2
            = ∑ i : Fin n, ‖a i‖ ^ 2 / (euclidNorm a ^ 2) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
              dsimp only [w]
              rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
                norm_star, div_pow]
          _ = euclidNorm a ^ 2 / (euclidNorm a ^ 2) ^ 2 := by rw [← Finset.sum_div, euclidNorm_sq]
          _ = (1 / euclidNorm a) ^ 2 := by field_simp [ha_pos.ne']
      rw [hsum, Real.sqrt_sq (one_div_nonneg.mpr ha_pos.le)]
    obtain ⟨z, hz_ball, hgz⟩ := hcover
      (show w ∈ {v : Fin n → ℂ | euclidNorm v < s₁} from by
        rw [Set.mem_ofPred_eq, hw_norm, one_div_lt ha_pos hs₁_pos]; exact hgt)
    have hsum_aw : ∑ i : Fin n, a i * w i = 1 := by
      have hterm : ∀ i : Fin n, a i * w i =
          ((‖a i‖ ^ 2 : ℝ) : ℂ) / ((euclidNorm a ^ 2 : ℝ) : ℂ) := fun i ↦ by
        dsimp only [w]; rw [mul_div_assoc', Complex.star_def, Complex.mul_conj']; simp
      simp_rw [hterm, ← Finset.sum_div, ← Complex.ofReal_sum, ← euclidNorm_sq a]
      exact div_self (by exact_mod_cast (sq_pos_of_pos ha_pos).ne')
    have hprod := one_sub_sum_mul_moebiusNormMap_mul (a := a) (w := f z) (hden_ne z hz_ball)
    dsimp only [g] at hgz; rw [normalizedMap_apply] at hgz
    rw [hgz, show 1 - ∑ i : Fin n, a i * w i = 0 from by rw [hsum_aw, sub_self], zero_mul] at hprod
    exact zero_ne_one hprod
  rw [euclidNorm_normCoeff] at ha_le
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc euclidNorm (cGrad (complexJacobian f) 0)
      = ((n : ℝ) + 1) * ((1 / ((n : ℝ) + 1)) * euclidNorm (cGrad (complexJacobian f) 0)) := by
        field_simp [hn1_pos.ne']
    _ ≤ ((n : ℝ) + 1) * (1 / s₁) := mul_le_mul_of_nonneg_left ha_le hn1_pos.le
    _ = ((n : ℝ) + 1) / s₁ := by ring

/-- Finiteness of `restrictedFamilyOrder n r α` (`2 ≤ n`, `0 < r ≤ 1`). -/
theorem restrictedFamilyOrder_bddAbove {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) (α : ℝ) :
    BddAbove {euclidNorm (cGrad (complexJacobian f) 0) | f ∈ polydiskFamilyR n r α} := by
  by_cases hα : 0 ≤ α
  · by_cases hr_lt : r < 1
    · exact restrictedFamilyOrder_bddAbove_of_lt hn hr0 hr_lt hα
    · have hr_eq1 : r = 1 := le_antisymm hr1 (not_lt.mp hr_lt); subst hr_eq1
      exact (restrictedFamilyOrder_bddAbove_of_lt hn (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
        hα).mono (by
        rintro _ ⟨f, hf, rfl⟩; exact ⟨f, polydiskFamilyR_anti_radius (by norm_num) hf, rfl⟩)
  · rw [polydiskFamilyR_eq_empty_of_neg (not_le.mp hα)]; simp

/-- Finiteness of `familyOrder n α` (`2 ≤ n`). -/
theorem familyOrder_bddAbove {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    BddAbove {euclidNorm (cGrad (complexJacobian f) 0) | f ∈ polydiskFamily n α} := by
  simpa [polydiskFamilyR_one] using restrictedFamilyOrder_bddAbove hn zero_lt_one le_rfl α

/-- Monotonicity of `restrictedFamilyOrder n r α` in `α` (`2 ≤ n`, `0 < r ≤ 1`). -/
lemma restrictedFamilyOrder_mono {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {α β : ℝ} (hαβ : α ≤ β) :
    restrictedFamilyOrder n r α ≤ restrictedFamilyOrder n r β := by
  by_cases hα : 0 ≤ α
  · rw [restrictedFamilyOrder_def, restrictedFamilyOrder_def]
    refine csSup_le_csSup (restrictedFamilyOrder_bddAbove hn hr0 hr1 β)
      ⟨_, id, id_mem_polydiskFamilyR hα, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩; exact ⟨f, polydiskFamilyR_mono hαβ hf, rfl⟩
  · rw [restrictedFamilyOrder_eq_zero_of_neg (not_le.mp hα)]
    exact restrictedFamilyOrder_nonneg n r β

/-- Comparison `λ_α ≤ μ_r(α)` for `2 ≤ n` and `0 < r ≤ 1`. -/
theorem familyOrder_le_restrictedFamilyOrder {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) (α : ℝ) :
    familyOrder n α ≤ restrictedFamilyOrder n r α := by
  by_cases hα : 0 ≤ α
  · rw [familyOrder_def, restrictedFamilyOrder_def]
    refine csSup_le_csSup (restrictedFamilyOrder_bddAbove hn hr0 hr1 α)
      ⟨_, id, id_mem_polydiskFamily hα, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩; exact ⟨f, polydiskFamily_subset_polydiskFamilyR hr1 hf, rfl⟩
  · rw [familyOrder_eq_zero_of_neg (not_le.mp hα),
      restrictedFamilyOrder_eq_zero_of_neg (not_le.mp hα)]

end Boundedness

/-! ### 3. Sequential Compactness of `𝓕_{α,r}` and Attainment of `μ_r(α)` and `λ_α` -/

section Compactness

private lemma tendsto_sum_univ {α : Type*} [Fintype α] {F : ℕ → α → ℂ} {f : α → ℂ}
    (hF : ∀ i, Tendsto (fun k ↦ F k i) Filter.atTop (𝓝 (f i))) :
    Tendsto (fun k ↦ ∑ i : α, F k i) Filter.atTop (𝓝 (∑ i : α, f i)) :=
  (show Continuous (fun g : α → ℂ ↦ ∑ i, g i) by fun_prop).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr hF)

private lemma tendstoLocallyUniformlyOn_quotient_of_nonzero {n : ℕ} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) {A B : ℕ → (Fin n → ℂ) → ℂ} {a b : (Fin n → ℂ) → ℂ}
    (ha_cont : ContinuousOn a Ω) (hb_cont : ContinuousOn b Ω)
    (hA : TendstoLocallyUniformlyOn A a Filter.atTop Ω)
    (hB : TendstoLocallyUniformlyOn B b Filter.atTop Ω) (hb_ne : ∀ z ∈ Ω, b z ≠ 0) :
    TendstoLocallyUniformlyOn (fun k z ↦ A k z / B k z) (fun z ↦ a z / b z) Filter.atTop Ω := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ] at hA hB ⊢
  intro K hK_sub hK_cpt
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [Metric.tendstoUniformlyOn_iff]
  obtain ⟨z_min, hz_min_K, hz_min⟩ :=
    hK_cpt.exists_isMinOn hKne (continuous_norm.comp_continuousOn (hb_cont.mono hK_sub))
  let c : ℝ := ‖b z_min‖
  have hc_pos : 0 < c := norm_pos_iff.mpr (hb_ne z_min (hK_sub hz_min_K))
  obtain ⟨z_max, _, hz_max⟩ :=
    hK_cpt.exists_isMaxOn hKne (continuous_norm.comp_continuousOn (ha_cont.mono hK_sub))
  let M_a : ℝ := ‖a z_max‖ + 1; have hMa_pos : 0 < M_a := by positivity
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let δ : ℝ := min (c / 2) (min (ε * c / 4) (ε * c ^ 2 / (4 * M_a)))
  have hδ_pos : 0 < δ := by positivity
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hA K hK_sub hK_cpt)) δ hδ_pos,
    (Metric.tendstoUniformlyOn_iff.mp (hB K hK_sub hK_cpt)) δ hδ_pos] with k hkA hkB z hz
  have hc_z : c ≤ ‖b z‖ := hz_min hz
  have hMa_z : ‖a z‖ ≤ M_a := by
    have hle : ‖a z‖ ≤ ‖a z_max‖ := hz_max hz
    dsimp only [M_a]; linarith
  have hBk_sub : ‖b z - B k z‖ < δ := by simpa [dist_eq_norm] using hkB z hz
  have hBk_c2 : c / 2 ≤ ‖B k z‖ := by
    linarith [norm_sub_norm_le (b z) (B k z),
      min_le_left (c / 2) (min (ε * c / 4) (ε * c ^ 2 / (4 * M_a)))]
  have hBk_ne : B k z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hAk_sub : ‖a z - A k z‖ < δ := by simpa [dist_eq_norm] using hkA z hz
  have hdiv_eq : a z / b z - A k z / B k z =
      (a z - A k z) / B k z + a z * (B k z - b z) / (b z * B k z) := by
    field_simp [hb_ne z (hK_sub hz), hBk_ne]; ring
  rw [dist_eq_norm, hdiv_eq]
  have ht1 : ‖(a z - A k z) / B k z‖ < ε / 2 := by
    rw [norm_div]
    calc ‖a z - A k z‖ / ‖B k z‖ ≤ ‖a z - A k z‖ / (c / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hBk_c2
      _ < δ / (c / 2) := div_lt_div_of_pos_right hAk_sub (by positivity)
      _ ≤ (ε * c / 4) / (c / 2) := div_le_div_of_nonneg_right
          ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)
      _ = ε / 2 := by field_simp [hc_pos.ne']; ring
  have ht2 : ‖a z * (B k z - b z) / (b z * B k z)‖ < ε / 2 := by
    rw [norm_div, norm_mul, norm_mul, norm_sub_rev]
    have hnum : ‖a z‖ * ‖b z - B k z‖ < M_a * δ :=
      (mul_le_mul_of_nonneg_right hMa_z (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left hBk_sub hMa_pos)
    calc ‖a z‖ * ‖b z - B k z‖ / (‖b z‖ * ‖B k z‖)
        ≤ (‖a z‖ * ‖b z - B k z‖) / (c * (c / 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul hc_z hBk_c2 (by positivity) (by positivity))
      _ < (M_a * δ) / (c * (c / 2)) := div_lt_div_of_pos_right hnum (by positivity)
      _ ≤ (M_a * (ε * c ^ 2 / (4 * M_a))) / (c * (c / 2)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            ((min_le_right _ _).trans (min_le_right _ _)) hMa_pos.le) (by positivity)
      _ = ε / 2 := by field_simp [hc_pos.ne', hMa_pos.ne']; ring
  linarith [norm_add_le ((a z - A k z) / B k z) (a z * (B k z - b z) / (b z * B k z))]

private lemma tendstoLocallyUniformlyOn_finPi {n : ℕ} {Ω : Set (Fin n → ℂ)}
    {F : ℕ → (Fin n → ℂ) → (Fin n → ℂ)} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    (hcoord : ∀ m : Fin n,
      TendstoLocallyUniformlyOn (fun k z ↦ F k z m) (fun z ↦ f z m) Filter.atTop Ω) :
    TendstoLocallyUniformlyOn F f Filter.atTop Ω := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]; intro ε hε z₀ hz₀
  choose t ht ha using fun m : Fin n ↦
    (Metric.tendstoLocallyUniformlyOn_iff.mp (hcoord m)) ε hε z₀ hz₀
  refine ⟨⋂ m : Fin n, t m, Filter.iInter_mem.mpr ht, ?_⟩
  filter_upwards [Filter.eventually_all.mpr ha] with b hb z hz
  rw [dist_eq_norm, pi_norm_lt_iff hε]
  intro m; simpa [dist_eq_norm] using hb m z (Set.mem_iInter.mp hz m)

private lemma cPartial_complexJacobian_zero_of_pow_mul {n : ℕ} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (h0 : (0 : Fin n → ℂ) ∈ Ω) {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {u₀ : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f Ω) (hu₀ : DifferentiableOn ℂ u₀ Ω)
    (hu₀0 : u₀ 0 = 1) (hJ0 : complexJacobian f 0 = 1)
    (hpow : ∀ z ∈ Ω, u₀ z ^ (n + 1) * complexJacobian f z = 1) (i : Fin n) :
    cPartial i (complexJacobian f) 0 = -((n : ℂ) + 1) * cPartial i u₀ 0 := by
  have heq : (fun x ↦ u₀ x ^ (n + 1) * complexJacobian f x) =ᶠ[𝓝 (0 : Fin n → ℂ)]
      fun _ ↦ (1 : ℂ) := by filter_upwards [hΩ.mem_nhds h0] with z hz; exact hpow z hz
  have hup : HasFDerivAt (fun x ↦ u₀ x ^ (n + 1))
      ((((n + 1 : ℕ) : ℂ) * u₀ 0 ^ n) • fderiv ℂ u₀ 0) 0 := by
    simpa [nsmul_eq_mul] using (hu₀.differentiableAt (hΩ.mem_nhds h0)).hasFDerivAt.pow (n + 1)
  have hJp := ((differentiableOn_complexJacobian hΩ hf).differentiableAt
    (hΩ.mem_nhds h0)).hasFDerivAt
  have hzero : fderiv ℂ (fun x ↦ u₀ x ^ (n + 1) * complexJacobian f x) 0 = 0 := by
    rw [heq.fderiv_eq, fderiv_const_apply]
  have hlin := congrArg (fun L : (Fin n → ℂ) →L[ℂ] ℂ ↦ L (Pi.single i 1))
    (hzero.symm.trans (hup.mul hJp).fderiv)
  simp only [zero_apply, add_apply, smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one, hu₀0,
    one_pow, mul_one, hJ0] at hlin
  rw [← cPartial_def i u₀ 0, ← cPartial_def i (complexJacobian f) 0] at hlin
  linear_combination -hlin

/-- **Sequential compactness of `𝓕_{α,r}`**: every sequence in `polydiskFamilyR n r α`
(`2 ≤ n`, `0 < r ≤ 1`) admits a strictly monotone subsequence converging locally uniformly on
`polydiskR n r` to a mapping `f_lim ∈ polydiskFamilyR n r α`, with
`∇J_{f_{φ k}}(0) → ∇J_{f_lim}(0)`. -/
theorem exists_subseq_tendstoLocallyUniformlyOn_polydiskFamilyR {n : ℕ} (hn : 2 ≤ n)
    {r α : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {F : ℕ → (Fin n → ℂ) → (Fin n → ℂ)}
    (hF : ∀ k, F k ∈ polydiskFamilyR n r α) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ f_lim ∈ polydiskFamilyR n r α,
        TendstoLocallyUniformlyOn (fun k ↦ F (φ k)) f_lim Filter.atTop (polydiskR n r) ∧
        Tendsto (fun k ↦ cGrad (complexJacobian (F (φ k))) 0) Filter.atTop
          (𝓝 (cGrad (complexJacobian f_lim) 0)) := by
  have hΩ := isOpen_polydiskR n r; have h0_mem := zero_mem_polydiskR (n := n) hr0
  have hconv_r := convex_polydiskR n r
  have hα : 0 ≤ α := (mem_polydiskFamilyR_iff.mp (hF 0)).2.2.2.1
  have hex_u₀ : ∀ k, ∃ u₀ : (Fin n → ℂ) → ℂ,
      DifferentiableOn ℂ u₀ (polydiskR n r) ∧ u₀ 0 = 1 ∧
      (∀ z ∈ polydiskR n r, u₀ z ^ (n + 1) * complexJacobian (F k) z = 1) ∧
      cGrad u₀ 0 = -normCoeff (F k) := by
    intro k; have hFk := mem_polydiskFamilyR_iff.mp (hF k)
    obtain ⟨u₀, hu₀_diff, hu₀_0, hpow₀, hgrad₀⟩ :=
      exists_differentiableOn_pow_mul_eq_jacobian_zero hΩ hconv_r h0_mem hFk.1
    have hJ0 : complexJacobian (F k) 0 = 1 := by
      rw [complexJacobian_def, hFk.2.2.1, Matrix.det_one]
    refine ⟨u₀, hu₀_diff, hu₀_0, fun z hz ↦ by simpa [hJ0] using hpow₀ z hz, ?_⟩
    rw [hgrad₀, hJ0, inv_one, one_smul, normCoeff_def]; ext i; simp
  choose u₀ hu₀_diff hu₀_0 hpow hu₀_grad using hex_u₀
  let U : ℕ → Fin (n + 1) → (Fin n → ℂ) → ℂ :=
    fun k ↦ Fin.cases (u₀ k) (fun m z ↦ F k z m * u₀ k z)
  have hU_diff : ∀ a k, DifferentiableOn ℂ (U k a) (polydiskR n r) := fun a k ↦
    Fin.cases (hu₀_diff k) (fun m ↦ by
      have hFm : DifferentiableOn ℂ (fun z ↦ F k z m) (polydiskR n r) := fun z hz ↦
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ)
          m).differentiableAt.comp_differentiableWithinAt z
          (((isLocallyBiholomorphicOn_iff _ _).mp
            (mem_polydiskFamilyR_iff.mp (hF k)).1).1 z hz)
      exact hFm.fun_mul (hu₀_diff k)) a
  obtain ⟨B, hB⟩ := restrictedFamilyOrder_bddAbove hn hr0 hr1 α
  have hU_bd : ∀ ρ ∈ Set.Ioo 0 r, ∃ M : ℝ, ∀ k a, ∀ z ∈ polydiskR n ρ, ‖U k a z‖ ≤ M := by
    intro ρ ⟨hρ_pos, hρ_lt⟩
    let r' : ℝ := (ρ + r) / 2
    have hρr' : ρ < r' := by dsimp only [r']; linarith
    have hr'r : r' < r := by dsimp only [r']; linarith
    have hr'1 : r' < 1 := hr'r.trans_le hr1
    let M₁ : ℝ := Real.sqrt 2 * α / (1 - r' ^ 2) ^ 2; have hM₁ : 0 ≤ M₁ := by positivity
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    let M₀ : ℝ := ((n : ℝ) * (2 * M₁ / (r' - ρ)) + (n : ℝ) ^ 2 * M₁ ^ 2) / ((n : ℝ) - 1)
    have hM₀ : 0 ≤ M₀ := by positivity
    let E₀ : ℝ := 1 + (B / ((n : ℝ) + 1)) ^ 2
    refine ⟨Real.sqrt (E₀ * Real.exp (pdeGronwallConst n ρ M₁ M₀)), fun k a z hz ↦ ?_⟩
    have hFk' : F k ∈ polydiskFamilyR n r' α := polydiskFamilyR_anti_radius hr'r.le (hF k)
    have hFk := mem_polydiskFamilyR_iff.mp (hF k)
    have hFk_diff := ((isLocallyBiholomorphicOn_iff _ _).mp hFk.1).1
    have hsub_ρr : Metric.ball (0 : Fin n → ℂ) ρ ⊆ polydiskR n r := by
      rw [polydiskR_def]; exact Metric.ball_subset_ball hρ_lt.le
    have hsub_ρr' : Metric.ball (0 : Fin n → ℂ) ρ ⊆ polydiskR n r' := by
      rw [polydiskR_def]; exact Metric.ball_subset_ball hρr'.le
    have hf_sub := isLocallyBiholomorphicOn_sub hsub_ρr hFk.1
    have hf_sub_diff := ((isLocallyBiholomorphicOn_iff _ _).mp hf_sub).1
    have hu₀_sub := (hu₀_diff k).mono hsub_ρr
    have hpow_sub : ∀ w ∈ Metric.ball (0 : Fin n → ℂ) ρ,
        u₀ k w ^ (n + 1) * complexJacobian (F k) w = 1 := fun w hw ↦ hpow k w (hsub_ρr hw)
    have hS_bd : ∀ w ∈ Metric.ball (0 : Fin n → ℂ) ρ,
        (∀ c i j, ‖(schwarzianSystem (F k)).P c i j w‖ ≤ M₁) ∧
        (∀ i j, ‖(schwarzianSystem (F k)).P0 i j w‖ ≤ M₀) := fun w hw ↦ by
      have hw' : w ∈ polydiskR n ρ := by rw [polydiskR_def]; exact hw
      refine ⟨fun c i j ↦ ?_, fun i j ↦ ?_⟩
      · rw [schwarzianSystem_P]
        exact norm_schwarzianCoeff_le_of_mem_polydiskR hr'1 hFk' (hsub_ρr' hw) c i j
      · rw [schwarzianSystem_P0]
        exact norm_schwarzianZeroCoeff_le_of_mem_polydiskR hn hρr' hr'1 hFk' hw' i j
    have hU_sol : (schwarzianSystem (F k)).IsSolution (Metric.ball 0 ρ) (U k a) :=
      Fin.cases (isSolution_schwarzianSystem_of_pow_mul isOpen_ball hf_sub_diff hu₀_sub
        one_ne_zero hpow_sub) (fun m ↦ isSolution_mul_schwarzianSystem isOpen_ball hf_sub hu₀_sub
        one_ne_zero hpow_sub m) a
    have hinit : ‖U k a 0‖ ^ 2 + ∑ j, ‖cPartial j (U k a) 0‖ ^ 2 ≤ E₀ := by
      refine Fin.cases ?_ (fun m ↦ ?_) a
      · have hnorm_grad : euclidNorm (cGrad (u₀ k) 0) ≤ B / ((n : ℝ) + 1) := by
          rw [hu₀_grad k, euclidNorm_neg, euclidNorm_normCoeff, one_div, div_eq_mul_inv, mul_comm B]
          exact mul_le_mul_of_nonneg_left (hB ⟨F k, hF k, rfl⟩) (by positivity)
        have hsum_sq : ∑ j, ‖cPartial j (u₀ k) 0‖ ^ 2 ≤ (B / ((n : ℝ) + 1)) ^ 2 := by
          have hsq := pow_le_pow_left₀ (euclidNorm_nonneg _) hnorm_grad 2
          rw [euclidNorm_sq] at hsq; simpa only [cGrad_apply] using hsq
        dsimp only [U, E₀]; simp only [Fin.cases_zero, hu₀_0 k, norm_one, one_pow]; linarith
      · have hc : ∀ j, cPartial j (U k m.succ) 0 = if m = j then 1 else 0 := fun j ↦
          cPartial_mul_id_coord_zero hΩ h0_mem hFk_diff hFk.2.1 hFk.2.2.1
            (hu₀_diff k) (hu₀_0 k) m j
        have hsum_sq : ∑ j, ‖cPartial j (U k m.succ) 0‖ ^ 2 = 1 := by
          simp_rw [hc]; rw [Finset.sum_eq_single m (fun j _ hj ↦ by simp [Ne.symm hj])
            (fun hm ↦ absurd (Finset.mem_univ m) hm)]; simp
        have h0_val : U k m.succ 0 = 0 := by simp [U, hFk.2.1]
        dsimp only [E₀]; rw [h0_val, norm_zero, zero_pow two_ne_zero, zero_add, hsum_sq]
        linarith [sq_nonneg (B / ((n : ℝ) + 1))]
    have hz_ball : z ∈ Metric.ball (0 : Fin n → ℂ) ρ := by rw [← polydiskR_def]; exact hz
    refine Real.le_sqrt_of_sq_le <|
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
        ((pde_solution_norm_sq_add_grad_le hρ_pos hM₁ hM₀ hS_bd hU_sol hz_ball).trans
          (mul_le_mul_of_nonneg_right hinit (Real.exp_nonneg _)))
  obtain ⟨φ, hφ, G, hG⟩ :=
    tendstoLocallyUniformlyOn_tuple_subseq_of_bounded_polydiskR hr0 hU_diff hU_bd
  let u₀_lim : (Fin n → ℂ) → ℂ := G 0
  let v_lim : Fin n → (Fin n → ℂ) → ℂ := fun m ↦ G m.succ
  have hu₀_lim_0 : u₀_lim 0 = 1 := by
    have ht := (hG 0).2.tendsto_at h0_mem
    have hconst : (fun k ↦ U (φ k) 0 0) = fun _ ↦ (1 : ℂ) := by
      ext k; simp [U, hu₀_0 (φ k)]
    rw [hconst] at ht; exact (tendsto_const_nhds_iff.mp ht).symm
  have hu₀_ne : ∀ k, ∀ z ∈ polydiskR n r, U (φ k) 0 z ≠ 0 := fun k z hz h0 ↦ by
    have h0' : u₀ (φ k) z = 0 := by simpa [U] using h0
    have := hpow (φ k) z hz; simp [h0'] at this
  have hu₀_lim_ne : ∀ z ∈ polydiskR n r, u₀_lim z ≠ 0 := by
    have hdic := Complex.hurwitz_forall_ne_or_forall_eq_zero hΩ hconv_r.isPreconnected
      (Eventually.of_forall fun k ↦ hU_diff 0 (φ k)) (hG 0).2 (Frequently.of_forall hu₀_ne)
    exact hdic.resolve_right fun hzero ↦ by
      have := hzero 0 h0_mem; dsimp only [u₀_lim] at hu₀_lim_0; rw [hu₀_lim_0] at this
      exact one_ne_zero this
  let f_lim : (Fin n → ℂ) → (Fin n → ℂ) := fun z m ↦ v_lim m z / u₀_lim z
  have hf_lim_diff : DifferentiableOn ℂ f_lim (polydiskR n r) := fun z hz ↦
    differentiableWithinAt_pi.mpr fun m ↦ by
      have hinv : DifferentiableWithinAt ℂ (fun x ↦ (u₀_lim x)⁻¹) (polydiskR n r) z :=
        (differentiableAt_inv (hu₀_lim_ne z hz)).comp_differentiableWithinAt z ((hG 0).1 z hz)
      have hsm : DifferentiableWithinAt ℂ (fun x ↦ v_lim m x / u₀_lim x) (polydiskR n r) z := by
        simpa only [div_eq_inv_mul, smul_eq_mul] using hinv.fun_smul ((hG m.succ).1 z hz)
      exact hsm
  have hf_conv : TendstoLocallyUniformlyOn (fun k ↦ F (φ k)) f_lim Filter.atTop (polydiskR n r) :=
    tendstoLocallyUniformlyOn_finPi fun m ↦
      (tendstoLocallyUniformlyOn_quotient_of_nonzero hΩ (hG m.succ).1.continuousOn
        (hG 0).1.continuousOn (hG m.succ).2 (hG 0).2 hu₀_lim_ne).congr
        (fun k z hz ↦ by
          change U (φ k) m.succ z / U (φ k) 0 z = F (φ k) z m
          simp only [U, Fin.cases_succ, Fin.cases_zero]
          exact mul_div_cancel_right₀ _ (hu₀_ne k z hz))
  have hFk_diff : ∀ k, DifferentiableOn ℂ (F (φ k)) (polydiskR n r) := fun k ↦
    ((isLocallyBiholomorphicOn_iff _ _).mp (mem_polydiskFamilyR_iff.mp (hF (φ k))).1).1
  have hpow_lim : ∀ z ∈ polydiskR n r,
      u₀_lim z ^ (n + 1) * complexJacobian f_lim z = 1 := fun z hz ↦ by
    have ht := (((hG 0).2.tendsto_at hz).pow (n + 1)).mul
      (tendsto_complexJacobian_of_tendstoLocallyUniformlyOn hΩ hFk_diff hf_conv hz)
    have hconst : (fun k ↦ U (φ k) 0 z ^ (n + 1) * complexJacobian (F (φ k)) z) = fun _ ↦ 1 :=
      funext fun k ↦ hpow (φ k) z hz
    rw [hconst] at ht; exact (tendsto_const_nhds_iff.mp ht).symm
  have hf_lim_Jne : ∀ z ∈ polydiskR n r, complexJacobian f_lim z ≠ 0 := fun z hz hJ ↦ by
    have := hpow_lim z hz; rw [hJ, mul_zero] at this; exact zero_ne_one this
  have hf_lim_0 : f_lim 0 = 0 := by
    have ht := hf_conv.tendsto_at h0_mem
    have hconst : (fun k ↦ F (φ k) 0) = fun _ ↦ 0 :=
      funext fun k ↦ (mem_polydiskFamilyR_iff.mp (hF (φ k))).2.1
    rw [hconst] at ht; exact (tendsto_const_nhds_iff.mp ht).symm
  have hf_lim_jac0 : jacMatrix f_lim 0 = 1 := by
    have ht := tendsto_jacMatrix_of_tendstoLocallyUniformlyOn hΩ hFk_diff hf_conv h0_mem
    have hconst : (fun k ↦ jacMatrix (F (φ k)) 0) = fun _ ↦ 1 :=
      funext fun k ↦ (mem_polydiskFamilyR_iff.mp (hF (φ k))).2.2.1
    rw [hconst] at ht; exact (tendsto_const_nhds_iff.mp ht).symm
  have hf_lim_bound : ∀ z ∈ polydiskR n r, ∀ v : Fin n → ℂ,
      bergmanNorm z (schwarzianQuad f_lim z v) ≤ α * bergmanNorm z v ^ 2 := fun z hz v ↦ by
    have hquad_tend : Tendsto (fun k ↦ schwarzianQuad (F (φ k)) z v) Filter.atTop
        (𝓝 (schwarzianQuad f_lim z v)) := by
      rw [tendsto_pi_nhds]; intro c; simp_rw [schwarzianQuad_apply_eq_sum]
      exact tendsto_sum_univ fun i ↦ tendsto_sum_univ fun j ↦
        tendsto_const_nhds.mul (tendsto_schwarzianCoeff_of_tendstoLocallyUniformlyOn hΩ hFk_diff
          hf_conv hz (hf_lim_Jne z hz) c i j)
    have hcont : Continuous (fun w : Fin n → ℂ ↦ bergmanNorm z w) := by
      simp_rw [bergmanNorm_def, bergmanNormSq_def]; fun_prop
    exact le_of_tendsto (hcont.continuousAt.tendsto.comp hquad_tend)
      (Eventually.of_forall fun k ↦ (mem_polydiskFamilyR_iff.mp (hF (φ k))).2.2.2.2 z hz v)
  have hf_lim_mem : f_lim ∈ polydiskFamilyR n r α :=
    ⟨(isLocallyBiholomorphicOn_iff f_lim (polydiskR n r)).mpr ⟨hf_lim_diff, hf_lim_Jne⟩,
      hf_lim_0, hf_lim_jac0, hα, hf_lim_bound⟩
  have hgrad_tend : Tendsto (fun k ↦ cGrad (complexJacobian (F (φ k))) 0) Filter.atTop
      (𝓝 (cGrad (complexJacobian f_lim) 0)) := by
    rw [tendsto_pi_nhds]; intro i
    have hu₀_conv_i := (tendstoLocallyUniformlyOn_cPartial hΩ
      (fun k ↦ hu₀_diff (φ k)) (hG 0).2 i).tendsto_at h0_mem
    have hlim_c := cPartial_complexJacobian_zero_of_pow_mul hΩ h0_mem hf_lim_diff (hG 0).1
      hu₀_lim_0 (by rw [complexJacobian_def, hf_lim_jac0, Matrix.det_one]) hpow_lim i
    have hseq_c : ∀ k, cPartial i (complexJacobian (F (φ k))) 0 =
        -((n : ℂ) + 1) * cPartial i (u₀ (φ k)) 0 := fun k ↦
      cPartial_complexJacobian_zero_of_pow_mul hΩ h0_mem (hFk_diff k) (hu₀_diff (φ k))
        (hu₀_0 (φ k)) (by rw [complexJacobian_def,
          (mem_polydiskFamilyR_iff.mp (hF (φ k))).2.2.1, Matrix.det_one]) (hpow (φ k)) i
    simp_rw [cGrad_apply, hseq_c, hlim_c]; exact tendsto_const_nhds.mul hu₀_conv_i
  exact ⟨φ, hφ, f_lim, hf_lim_mem, hf_conv, hgrad_tend⟩

/-- Sequential compactness of `polydiskFamily n α` (`2 ≤ n`). -/
theorem exists_subseq_tendstoLocallyUniformlyOn_polydiskFamily {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} {F : ℕ → (Fin n → ℂ) → (Fin n → ℂ)} (hF : ∀ k, F k ∈ polydiskFamily n α) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ f_lim ∈ polydiskFamily n α,
        TendstoLocallyUniformlyOn (fun k ↦ F (φ k)) f_lim Filter.atTop (polydisk n) ∧
        Tendsto (fun k ↦ cGrad (complexJacobian (F (φ k))) 0) Filter.atTop
          (𝓝 (cGrad (complexJacobian f_lim) 0)) := by
  obtain ⟨φ, hφ, f_lim, hf_mem, hconv, hgrad⟩ :=
    exists_subseq_tendstoLocallyUniformlyOn_polydiskFamilyR hn zero_lt_one le_rfl
      (fun k ↦ by rw [polydiskFamilyR_one]; exact hF k)
  rw [polydiskFamilyR_one] at hf_mem; rw [polydiskR_one] at hconv
  exact ⟨φ, hφ, f_lim, hf_mem, hconv, hgrad⟩

/-- Attainment of `restrictedFamilyOrder n r α` (`2 ≤ n`, `0 < r ≤ 1`, `0 ≤ α`). -/
theorem exists_extremal_polydiskFamilyR {n : ℕ} (hn : 2 ≤ n) {r α : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hα : 0 ≤ α) :
    ∃ f ∈ polydiskFamilyR n r α,
      euclidNorm (cGrad (complexJacobian f) 0) = restrictedFamilyOrder n r α := by
  let S : Set ℝ := {euclidNorm (cGrad (complexJacobian f) 0) | f ∈ polydiskFamilyR n r α}
  obtain ⟨x, _, hx_tend, hx_mem⟩ := exists_seq_tendsto_sSup
    (⟨_, id, id_mem_polydiskFamilyR hα, rfl⟩ : S.Nonempty)
    (restrictedFamilyOrder_bddAbove hn hr0 hr1 α)
  have hx_mem' : ∀ k, ∃ f ∈ polydiskFamilyR n r α,
      euclidNorm (cGrad (complexJacobian f) 0) = x k := hx_mem
  choose F hF_mem hF_eq using hx_mem'
  obtain ⟨φ, hφ, f_lim, hf_lim_mem, _, hgrad⟩ :=
    exists_subseq_tendstoLocallyUniformlyOn_polydiskFamilyR hn hr0 hr1 hF_mem
  have hcont : Continuous (fun v : Fin n → ℂ ↦ euclidNorm v) := by
    simp_rw [euclidNorm_def]; fun_prop
  have ht1 : Tendsto (fun k ↦ euclidNorm (cGrad (complexJacobian (F (φ k))) 0)) Filter.atTop
      (𝓝 (euclidNorm (cGrad (complexJacobian f_lim) 0))) := hcont.continuousAt.tendsto.comp hgrad
  have ht2 : Tendsto (fun k ↦ euclidNorm (cGrad (complexJacobian (F (φ k))) 0)) Filter.atTop
      (𝓝 (restrictedFamilyOrder n r α)) := by
    have heq : (fun k ↦ euclidNorm (cGrad (complexJacobian (F (φ k))) 0)) = x ∘ φ :=
      funext fun k ↦ hF_eq (φ k)
    rw [heq, restrictedFamilyOrder_def]; exact hx_tend.comp hφ.tendsto_atTop
  exact ⟨f_lim, hf_lim_mem, tendsto_nhds_unique ht1 ht2⟩

/-- Attainment of `familyOrder n α` (`2 ≤ n`, `0 ≤ α`). -/
theorem exists_extremal_polydiskFamily {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 ≤ α) :
    ∃ f ∈ polydiskFamily n α,
      euclidNorm (cGrad (complexJacobian f) 0) = familyOrder n α := by
  obtain ⟨f, hf, heq⟩ := exists_extremal_polydiskFamilyR hn zero_lt_one le_rfl hα
  rw [polydiskFamilyR_one] at hf
  exact ⟨f, hf, heq.trans (by simp [restrictedFamilyOrder_def, familyOrder_def])⟩

end Compactness

end Papers.arxiv_2208_06934

end
