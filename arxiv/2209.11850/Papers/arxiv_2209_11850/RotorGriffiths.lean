module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira Herbst, "Griffiths inequalities for
   non-interacting rotors", arXiv:2209.11850 (v1), https://arxiv.org/abs/2209.11850. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Isserlis
public import Papers.arxiv_2209_11850.DirichletForm
public import Papers.arxiv_2209_11850.SphericalHeatKernel
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Polar–Gaussian Conversion and Spherical Isserlis–Wick Contraction

This module formalizes the single-site spherical moment ingredients in Section 2 (lines 468–474)
of Ira Herbst, *Griffiths inequalities for non-interacting rotors* (`arXiv:2209.11850v1`), toward
multi-site polynomial kernel preservation (`RotorPolynomialKernel.lean`) and Theorem 2.1
(`RotorGriffithsMain.lean`).

## Main declarations

- `integrable_norm_pow_stdGaussian`, `integral_norm_pow_stdGaussian_pos`: integrability and
  strict positivity of standard Gaussian radial moments on $\mathbb{R}^{d+1}$.
- `sphereGaussianMomentRatio`,
  `integral_sphere_eq_sphereGaussianMomentRatio_mul_integral_stdGaussian`,
  `integral_sphere_prod_inner_eq_sphereGaussianMomentRatio`: polar-to-Gaussian conversion on
  $\mathbb{R}^{d+1}$ for continuous positively homogeneous functions and inner-product monomials
  (Section 2, lines 470–472).
- `integral_stdGaussian_prod_inner_eq_sum_isPairing`,
  `integral_sphere_prod_inner_eq_sum_isPairing`, `integral_sphere_prod_inner_eq_zero_of_odd`:
  Gaussian and spherical Isserlis–Wick pair-partition expansions and odd-degree vanishing of
  spherical inner-product monomial integrals (lines 472–474).
- `integral_sphere_prod_fin_inner_eq_zero_of_odd`:
  `Fin L`-indexed specialization of `integral_sphere_prod_inner_eq_zero_of_odd` (line 474).

## Source correspondence

- `main.tex` (`arXiv:2209.11850v1`, Section 2, lines 468–474):
  - Polar-to-Gaussian conversion formula (lines 470–472): `sphereGaussianMomentRatio`,
    `integral_sphere_eq_sphereGaussianMomentRatio_mul_integral_stdGaussian`,
    `integral_sphere_prod_inner_eq_sphereGaussianMomentRatio`.
  - Isserlis–Wick pair-partition expansion and odd-degree vanishing (lines 472–474):
    `integral_stdGaussian_prod_inner_eq_sum_isPairing`,
    `integral_sphere_prod_inner_eq_sum_isPairing`, `integral_sphere_prod_inner_eq_zero_of_odd`,
    `integral_sphere_prod_fin_inner_eq_zero_of_odd`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Topology Finset
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

namespace Papers.arxiv_2209_11850

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### 1. Polar-to-Gaussian Conversion on $\mathbb{R}^{d+1}$ -/

private lemma integrable_prod_eval_mul_one_add_norm_sq_pow (d : ℕ) :
    ∀ (k m : ℕ) (idx : Fin m → Fin (d + 1)),
      Integrable (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
        (∏ u : Fin m, x (idx u)) * (1 + ‖x‖ ^ 2) ^ k)
        (stdGaussian (EuclideanSpace ℝ (Fin (d + 1))))
  | 0, m, idx => by
    rw [← multivariateGaussian_zero_one]
    simpa only [pow_zero, mul_one] using
      integrable_prod_eval_multivariateGaussian_zero
        (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) Finset.univ idx
  | k + 1, m, idx => by
    have hsplit : (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
        (∏ u : Fin m, x (idx u)) * (1 + ‖x‖ ^ 2) ^ (k + 1)) =
        (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
          (∏ u : Fin m, x (idx u)) * (1 + ‖x‖ ^ 2) ^ k) +
        fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
          ∑ i : Fin (d + 1),
            (∏ u : Fin (m + 2), x (Fin.append idx ![i, i] u)) * (1 + ‖x‖ ^ 2) ^ k := by
      ext x
      have hnorm : ‖x‖ ^ 2 = ∑ i : Fin (d + 1), x i * x i := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs, sq]
      have hprod (i : Fin (d + 1)) :
          (∏ u : Fin (m + 2), x (Fin.append idx ![i, i] u)) =
            (∏ u : Fin m, x (idx u)) * (x i * x i) := by
        rw [Fin.prod_univ_add, Fin.prod_univ_two]
        congr 1
        · refine Finset.prod_congr rfl fun u _ ↦ ?_
          rw [Fin.append_left]
        · rw [Fin.append_right, Fin.append_right]
          rfl
      rw [Pi.add_apply, pow_succ', ← mul_assoc, mul_add, mul_one, hnorm, Finset.mul_sum, add_mul,
        Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hprod i]
    rw [hsplit]
    refine (integrable_prod_eval_mul_one_add_norm_sq_pow d k m idx).add ?_
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    exact integrable_prod_eval_mul_one_add_norm_sq_pow d k (m + 2) (Fin.append idx ![i, i])

/-- Every radial power `x ↦ ‖x‖ ^ L` is integrable under
`stdGaussian (EuclideanSpace ℝ (Fin (d + 1)))`. -/
theorem integrable_norm_pow_stdGaussian (d L : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖x‖ ^ L)
      (stdGaussian (EuclideanSpace ℝ (Fin (d + 1)))) := by
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
      (1 : ℝ) * (1 + ‖x‖ ^ 2) ^ L) (stdGaussian (EuclideanSpace ℝ (Fin (d + 1)))) := by
    simpa using integrable_prod_eval_mul_one_add_norm_sq_pow d L 0 Fin.elim0
  refine hdom.mono' (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
      ‖x‖ ^ L).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg x) L), one_mul]
  refine pow_le_pow_left₀ (norm_nonneg x) ?_ L
  nlinarith [sq_nonneg (‖x‖ - 1)]

/-- Every radial moment $\int_{\mathbb{R}^{d+1}} \|x\|^L\, d\mu_{\mathrm{std}}(x)$ is strictly
positive. -/
theorem integral_norm_pow_stdGaussian_pos (d L : ℕ) :
    0 < ∫ x : EuclideanSpace ℝ (Fin (d + 1)), ‖x‖ ^ L
      ∂stdGaussian (EuclideanSpace ℝ (Fin (d + 1))) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let χ := TauCeti.Probability.chiMeasure (Module.finrank ℝ E) 1
  have hk_pos : (0 : ℝ) < Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin]
    positivity
  have : IsProbabilityMeasure χ :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure hk_pos.le zero_lt_one
  have hmap : (stdGaussian E).map (fun x : E ↦ ‖x‖) = χ :=
    TauCeti.Probability.stdGaussian_map_norm E
  have hint_chi : Integrable (fun r : ℝ ↦ r ^ L) χ := by
    rw [← hmap]
    exact (integrable_map_measure (by fun_prop : Continuous fun r : ℝ ↦ r ^ L).aestronglyMeasurable
      measurable_norm.aemeasurable).mpr (integrable_norm_pow_stdGaussian d L)
  have heq : ∫ x : E, ‖x‖ ^ L ∂stdGaussian E = ∫ r : ℝ, r ^ L ∂χ := by
    rw [← hmap, integral_map measurable_norm.aemeasurable
      (by fun_prop : Continuous fun r : ℝ ↦ r ^ L).aestronglyMeasurable]
  rw [heq]
  have hae_pos : ∀ᵐ r ∂χ, 0 < r ^ L := by
    filter_upwards [TauCeti.Probability.ae_pos_chiMeasure (s := 1) hk_pos] with r hr
    exact pow_pos hr L
  have hsupp_ae : ∀ᵐ r ∂χ, r ∈ Function.support (fun r : ℝ ↦ r ^ L) :=
    hae_pos.mono fun _ hr ↦ hr.ne'
  have hcompl : χ (Function.support (fun r : ℝ ↦ r ^ L))ᶜ = 0 :=
    ae_iff.mp (by simpa only [Classical.not_not] using hsupp_ae)
  have hpos_supp : 0 < χ (Function.support (fun r : ℝ ↦ r ^ L)) := by
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    have huniv : χ Set.univ = 0 := by
      rw [← Set.union_compl_self (Function.support (fun r : ℝ ↦ r ^ L))]
      exact le_antisymm ((measure_union_le _ _).trans (by simp [h0, hcompl]))
        (zero_le (α := ℝ≥0∞))
    exact absurd huniv (Measure.measure_univ_ne_zero.mpr (IsProbabilityMeasure.ne_zero χ))
  exact (integral_pos_iff_support_of_nonneg_ae
    (hae_pos.mono fun _ h ↦ h.le) hint_chi).mpr hpos_supp

/-- Polar-to-Gaussian conversion constant
$C_{d, L} = (\int_{\mathbb{R}^{d+1}} \|x\|^L\, d\mu_{\mathrm{std}}(x))^{-1} > 0$
(Section 2, lines 471–472). -/
def sphereGaussianMomentRatio (d L : ℕ) : ℝ :=
  (∫ x : EuclideanSpace ℝ (Fin (d + 1)), ‖x‖ ^ L
    ∂stdGaussian (EuclideanSpace ℝ (Fin (d + 1))))⁻¹

/-- Definitional unfolding of `sphereGaussianMomentRatio`. -/
theorem sphereGaussianMomentRatio_def (d L : ℕ) :
    sphereGaussianMomentRatio d L =
      (∫ x : EuclideanSpace ℝ (Fin (d + 1)), ‖x‖ ^ L
        ∂stdGaussian (EuclideanSpace ℝ (Fin (d + 1))))⁻¹ := rfl

theorem sphereGaussianMomentRatio_pos (d L : ℕ) :
    0 < sphereGaussianMomentRatio d L :=
  inv_pos.mpr (integral_norm_pow_stdGaussian_pos d L)

/-- **Polar-to-Gaussian conversion on $\mathbb{R}^{d+1}$** (Section 2, lines 470–472): for any
continuous positively $L$-homogeneous function $P$ on $\mathbb{R}^{d+1}$,
$$\int_{\mathbb{S}^d} P(\sigma)\, d\sigma = C_{d, L} \int_{\mathbb{R}^{d+1}} P(x)\,
d\mu_{\mathrm{std}}(x).$$ -/
theorem integral_sphere_eq_sphereGaussianMomentRatio_mul_integral_stdGaussian
    (d L : ℕ) {P : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hP_cont : Continuous P)
    (hP_hom : ∀ (r : ℝ) (u : RotorSphere (d + 1)), 0 ≤ r →
      P (r • (u : EuclideanSpace ℝ (Fin (d + 1)))) =
        r ^ L * P (u : EuclideanSpace ℝ (Fin (d + 1)))) :
    ∫ σ : RotorSphere (d + 1), P (σ : EuclideanSpace ℝ (Fin (d + 1)))
        ∂rotorSphereMeasure (d + 1) =
      sphereGaussianMomentRatio d L *
        ∫ x : EuclideanSpace ℝ (Fin (d + 1)), P x
          ∂stdGaussian (EuclideanSpace ℝ (Fin (d + 1))) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let e := northPole d
  let Φ : E → RotorSphere (d + 1) × ℝ := fun x ↦ (TauCeti.sphereDirection e x, ‖x‖)
  let χ := TauCeti.Probability.chiMeasure (Module.finrank ℝ E) 1
  have hk_pos : (0 : ℝ) < Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin]
    positivity
  have : IsProbabilityMeasure χ :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure hk_pos.le zero_lt_one
  have hΦ_meas : Measurable Φ :=
    (TauCeti.measurable_sphereDirection e).prodMk measurable_norm
  have hΦ_map : (stdGaussian E).map Φ = (rotorSphereMeasure (d + 1)).prod χ := by
    rw [rotorSphereMeasure_def]
    exact TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e
  have hP_polar : ∀ x : E, P x = ‖x‖ ^ L * P (TauCeti.sphereDirection e x : E) := by
    intro x
    conv_lhs => rw [← TauCeti.norm_smul_sphereDirection e x]
    exact hP_hom ‖x‖ (TauCeti.sphereDirection e x) (norm_nonneg x)
  let G : RotorSphere (d + 1) × ℝ → ℝ := fun p ↦ p.2 ^ L * P (p.1 : E)
  have hG_cont : Continuous G := by
    dsimp only [G]
    fun_prop
  have hG_int : Integrable G ((rotorSphereMeasure (d + 1)).prod χ) := by
    have h1 : Integrable (fun _ : RotorSphere (d + 1) ↦ (1 : ℝ)) (rotorSphereMeasure (d + 1)) :=
      integrable_const 1
    have h2 : Integrable (fun r : ℝ ↦ |r| ^ L) χ := by
      have hmap : (stdGaussian E).map (fun x : E ↦ ‖x‖) = χ :=
        TauCeti.Probability.stdGaussian_map_norm E
      rw [← hmap, integrable_map_measure
        (by fun_prop : Continuous fun r : ℝ ↦ |r| ^ L).aestronglyMeasurable
        measurable_norm.aemeasurable]
      convert integrable_norm_pow_stdGaussian d L using 2 with x
      simp [abs_norm]
    obtain ⟨C, hC⟩ := (isCompact_univ (X := RotorSphere (d + 1))).exists_bound_of_continuousOn
      (hP_cont.comp continuous_subtype_val).continuousOn
    have hprod_int : Integrable (fun p : RotorSphere (d + 1) × ℝ ↦ (1 : ℝ) * |p.2| ^ L)
        ((rotorSphereMeasure (d + 1)).prod χ) := h1.mul_prod h2
    refine (hprod_int.const_mul |C|).mono' hG_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_mul, abs_pow, one_mul]
    have hp1 : |P (p.1 : E)| ≤ |C| := (hC p.1 trivial).trans (le_abs_self _)
    calc |p.2| ^ L * |P (p.1 : E)| ≤ |p.2| ^ L * |C| :=
          mul_le_mul_of_nonneg_left hp1 (pow_nonneg (abs_nonneg _) L)
      _ = |C| * |p.2| ^ L := mul_comm _ _
  have hG_eq : ∫ x : E, P x ∂stdGaussian E =
      (∫ x : E, ‖x‖ ^ L ∂stdGaussian E) *
        ∫ σ : RotorSphere (d + 1), P (σ : E) ∂rotorSphereMeasure (d + 1) := by
    have hcomp : ∫ x : E, P x ∂stdGaussian E =
        ∫ p : RotorSphere (d + 1) × ℝ, G p ∂((rotorSphereMeasure (d + 1)).prod χ) := by
      rw [← hΦ_map, integral_map hΦ_meas.aemeasurable hG_cont.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      exact hP_polar x
    rw [hcomp, MeasureTheory.integral_prod G hG_int]
    have hinner : ∀ u : RotorSphere (d + 1),
        (∫ r : ℝ, G (u, r) ∂χ) = (∫ r : ℝ, r ^ L ∂χ) * P (u : E) := by
      intro u
      dsimp only [G]
      rw [integral_mul_const]
    simp_rw [hinner]
    rw [integral_const_mul]
    have hrad : ∫ r : ℝ, r ^ L ∂χ = ∫ x : E, ‖x‖ ^ L ∂stdGaussian E := by
      have hmap : (stdGaussian E).map (fun x : E ↦ ‖x‖) = χ :=
        TauCeti.Probability.stdGaussian_map_norm E
      rw [← hmap, integral_map measurable_norm.aemeasurable
        (by fun_prop : Continuous fun r : ℝ ↦ r ^ L).aestronglyMeasurable]
    rw [hrad]
  rw [hG_eq, ← mul_assoc, sphereGaussianMomentRatio_def,
    inv_mul_cancel₀ (integral_norm_pow_stdGaussian_pos d L).ne', one_mul]

/-- Specialization of polar-to-Gaussian conversion to a product of linear inner products
$\prod_{k \in s} \langle a_k, \sigma \rangle$. -/
theorem integral_sphere_prod_inner_eq_sphereGaussianMomentRatio
    (d : ℕ) {α : Type*} (s : Finset α)
    (a : α → EuclideanSpace ℝ (Fin (d + 1))) :
    ∫ σ : RotorSphere (d + 1),
        (∏ k ∈ s, ⟪a k, (σ : EuclideanSpace ℝ (Fin (d + 1)))⟫)
        ∂rotorSphereMeasure (d + 1) =
      sphereGaussianMomentRatio d s.card *
        ∫ x : EuclideanSpace ℝ (Fin (d + 1)), (∏ k ∈ s, ⟪a k, x⟫)
          ∂stdGaussian (EuclideanSpace ℝ (Fin (d + 1))) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ ∏ k ∈ s, ⟪a k, x⟫) := by
    fun_prop
  refine integral_sphere_eq_sphereGaussianMomentRatio_mul_integral_stdGaussian d s.card
    hcont fun r u _ ↦ ?_
  simp only [inner_smul_right, Finset.prod_mul_distrib, Finset.prod_const]

/-! ### 2. Single-Site Inner-Product Monomial Integral via Isserlis' Theorem -/

private lemma pairing_block_gaussian_eval (d : ℕ) {α : Type*} [DecidableEq α]
    (a : α → EuclideanSpace ℝ (Fin (d + 1))) {B : Finset α} (hB : B.card = 2) :
    (∑ ψ : B → Fin (d + 1),
      (∏ k ∈ B.attach, (a k.1).ofLp (ψ k)) *
        pairBlockWeight
          (fun u v : B ↦ (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ψ u) (ψ v))
          Finset.univ) =
      pairBlockWeight (fun u v : α ↦ ⟪a u, a v⟫) B := by
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hB
  let e2 : Fin 2 ≃ ({u, v} : Finset α) :=
    { toFun i := if i = 0 then ⟨u, by simp⟩ else ⟨v, by simp⟩
      invFun k := if k.1 = u then 0 else 1
      left_inv i := by fin_cases i <;> simp [huv.symm]
      right_inv k := by
        rcases k with ⟨k, hk⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> simp [huv.symm] }
  have hsum : (∑ ψ : ({u, v} : Finset α) → Fin (d + 1),
      (∏ k ∈ ({u, v} : Finset α).attach, (a k.1).ofLp (ψ k)) *
        pairBlockWeight
          (fun x y : ({u, v} : Finset α) ↦
            (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ψ x) (ψ y))
          Finset.univ) =
      ∑ f : Fin 2 → Fin (d + 1),
        ((a u).ofLp (f 0) * (a v).ofLp (f 1)) *
          (if f 0 = f 1 then (1 : ℝ) else 0) := by
    refine (Fintype.sum_equiv (Equiv.piCongrLeft (fun _ ↦ Fin (d + 1)) e2) _ _
      fun f ↦ ?_).symm
    have hprod : (∏ k ∈ ({u, v} : Finset α).attach,
        (a k.1).ofLp (Equiv.piCongrLeft (fun _ ↦ Fin (d + 1)) e2 f k)) =
        (a u).ofLp (f 0) * (a v).ofLp (f 1) := by
      rw [Finset.attach_eq_univ,
        ← Fintype.prod_equiv e2
          (fun i : Fin 2 ↦
            (a (e2 i).1).ofLp (Equiv.piCongrLeft (fun _ ↦ Fin (d + 1)) e2 f (e2 i)))
          (fun k : ({u, v} : Finset α) ↦
            (a k.1).ofLp (Equiv.piCongrLeft (fun _ ↦ Fin (d + 1)) e2 f k))
          (fun _ ↦ rfl),
        Fin.prod_univ_two]
      simp only [Equiv.piCongrLeft_apply_apply]
      rfl
    have huniv : (Finset.univ : Finset ({u, v} : Finset α)) = {e2 0, e2 1} := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases k with ⟨k, hk⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · left; ext; simp [e2]
      · right; ext; simp [e2]
    have hne01 : e2 0 ≠ e2 1 := by
      intro h
      exact huv (congrArg Subtype.val h)
    have hpw : pairBlockWeight
        (fun x y : ({u, v} : Finset α) ↦
          (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
            (Equiv.piCongrLeft (fun _ ↦ Fin (d + 1)) e2 f x)
            (Equiv.piCongrLeft (fun _ ↦ Fin (d + 1)) e2 f y))
        Finset.univ = if f 0 = f 1 then (1 : ℝ) else 0 := by
      rw [huniv, pairBlockWeight_pair hne01 (by simp [Matrix.one_apply, eq_comm])]
      simp [Equiv.piCongrLeft_apply_apply, Matrix.one_apply]
    rw [hprod, hpw]
  rw [hsum, pairBlockWeight_pair huv (real_inner_comm (a u) (a v)).symm]
  have hpi2 : (∑ f : Fin 2 → Fin (d + 1),
      ((a u).ofLp (f 0) * (a v).ofLp (f 1)) * (if f 0 = f 1 then (1 : ℝ) else 0)) =
      ∑ m₀ : Fin (d + 1), ∑ m₁ : Fin (d + 1),
        ((a u).ofLp m₀ * (a v).ofLp m₁) * (if m₀ = m₁ then (1 : ℝ) else 0) := by
    rw [← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv (finTwoArrowEquiv (Fin (d + 1))) _ _ fun f ↦ ?_)
    simp [finTwoArrowEquiv]
  rw [hpi2, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun m₀ _ ↦ ?_
  rw [Finset.sum_eq_single m₀]
  · simp [mul_comm]
  · intro m₁ _ hm₁
    simp [Ne.symm hm₁]
  · intro hnot
    exact (hnot (Finset.mem_univ m₀)).elim

private lemma finpartition_part_eval_eq {α β : Type*} [DecidableEq α] {s : Finset α}
    (P : Finpartition s) (φ : ∀ B : P.parts, B.1 → β) {B : P.parts} (u : B.1) :
    φ ⟨P.part u.1, P.part_mem.mpr (P.le B.2 u.2)⟩
      ⟨u.1, P.mem_part (P.le B.2 u.2)⟩ = φ B u := by
  rcases B with ⟨B, hB⟩
  rcases u with ⟨u, hu⟩
  obtain rfl : P.part u = B := P.part_eq_of_mem hB hu
  rfl

/-- **Isserlis–Wick expansion of a product of linear inner products under standard Gaussian**
(Section 2, line 473):
$$\int_{\mathbb{R}^{d+1}} \prod_{k \in s} \langle a_k, x \rangle\, d\mu_{\mathrm{std}}(x)
= \sum_{P \in \mathrm{Pairings}(s)} \prod_{\{u, v\} \in P} \langle a_u, a_v \rangle.$$ -/
theorem integral_stdGaussian_prod_inner_eq_sum_isPairing
    (d : ℕ) {α : Type*} [DecidableEq α] (s : Finset α)
    (a : α → EuclideanSpace ℝ (Fin (d + 1))) :
    ∫ x : EuclideanSpace ℝ (Fin (d + 1)), (∏ k ∈ s, ⟪a k, x⟫)
        ∂stdGaussian (EuclideanSpace ℝ (Fin (d + 1))) =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ P.IsPairing),
        ∏ B ∈ P.parts, pairBlockWeight (fun u v ↦ ⟪a u, a v⟫) B := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  have hexp : ∀ x : E, (∏ k ∈ s, ⟪a k, x⟫) =
      ∑ idx : s → Fin (d + 1),
        (∏ k : s, (a k.1).ofLp (idx k)) * (∏ k : s, x (idx k)) := by
    intro x
    rw [← Finset.prod_coe_sort s]
    have hinner : ∀ k : s, ⟪a k.1, x⟫ = ∑ m : Fin (d + 1), (a k.1).ofLp m * x m := by
      intro k
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [mul_comm]
    simp_rw [hinner]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [Finset.prod_mul_distrib]
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun idx _ ↦
    (by
      rw [← multivariateGaussian_zero_one]
      exact (integrable_prod_eval_multivariateGaussian_zero
        (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) Finset.univ idx).const_mul _)]
  simp_rw [integral_const_mul, ← multivariateGaussian_zero_one,
    integral_prod_eval_multivariateGaussian_zero
      (Matrix.PosDef.one.posSemidef : (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ).PosSemidef)
      Finset.univ,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum_univ :
      (∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset s) ↦ P.IsPairing),
        ∑ idx : s → Fin (d + 1),
          (∏ k : s, (a k.1).ofLp (idx k)) *
            ∏ B ∈ P.parts,
              pairBlockWeight
                (fun u v : s ↦ (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (idx u) (idx v)) B) =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset s) ↦ P.IsPairing),
        ∏ B ∈ P.parts, pairBlockWeight (fun u v : s ↦ ⟪a u.1, a v.1⟫) B := by
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    have hP_pair : P.IsPairing := (Finset.mem_filter.mp hP).2
    let eP : (∀ B : P.parts, B.1 → Fin (d + 1)) ≃ (s → Fin (d + 1)) :=
      { toFun φ k := φ ⟨P.part k, P.part_mem.mpr (Finset.mem_univ k)⟩
          ⟨k, P.mem_part (Finset.mem_univ k)⟩
        invFun idx B u := idx u.1
        left_inv φ := by
          funext B u
          exact finpartition_part_eval_eq P φ u
        right_inv idx := rfl }
    rw [← Fintype.sum_equiv eP _ _ fun _ ↦ rfl]
    have hsplit_idx : ∀ φ : ∀ B : P.parts, B.1 → Fin (d + 1),
        (∏ k : s, (a k.1).ofLp (eP φ k)) *
          (∏ B ∈ P.parts,
            pairBlockWeight
              (fun u v : s ↦
                (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (eP φ u) (eP φ v)) B) =
        ∏ B : P.parts,
          ((∏ k ∈ B.1.attach, (a k.1.1).ofLp (φ B k)) *
            pairBlockWeight
              (fun u v : B.1 ↦
                (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (φ B u) (φ B v))
              Finset.univ) := by
      intro φ
      have ha_biUnion : (∏ k : s, (a k.1).ofLp (eP φ k)) =
          ∏ B : P.parts, ∏ k ∈ B.1.attach, (a k.1.1).ofLp (φ B k) := by
        have huniv_eq : (Finset.univ : Finset s) = P.parts.biUnion id := P.biUnion_parts.symm
        rw (occs := [1]) [huniv_eq, Finset.prod_biUnion P.disjoint]
        rw [← Finset.prod_coe_sort P.parts]
        refine Finset.prod_congr rfl fun B _ ↦ ?_
        rw [← Finset.prod_attach]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        exact congrArg (a k.1.1).ofLp (finpartition_part_eval_eq P φ k)
      have hpw_biUnion :
          (∏ B ∈ P.parts,
            pairBlockWeight
              (fun u v : s ↦
                (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (eP φ u) (eP φ v)) B) =
          ∏ B : P.parts,
            pairBlockWeight
              (fun u v : B.1 ↦
                (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (φ B u) (φ B v))
              Finset.univ := by
        rw [← Finset.prod_coe_sort P.parts]
        refine Finset.prod_congr rfl fun B _ ↦ ?_
        rw [pairBlockWeight_def, pairBlockWeight_def]
        congr 1
        refine (Finset.sum_bij
          (s := (Finset.univ : Finset B.1).offDiag)
          (t := B.1.offDiag)
          (fun p _ ↦ (p.1.1, p.2.1))
          (fun p hp ↦ by
            obtain ⟨_, _, hne⟩ := Finset.mem_offDiag.mp hp
            exact Finset.mem_offDiag.mpr ⟨p.1.2, p.2.2, fun h ↦ hne (Subtype.ext h)⟩)
          (fun p₁ _ p₂ _ h ↦ Prod.ext (Subtype.ext (Prod.mk.inj h).1)
            (Subtype.ext (Prod.mk.inj h).2))
          (fun q hq ↦ by
            obtain ⟨hq1, hq2, hne⟩ := Finset.mem_offDiag.mp hq
            exact ⟨(⟨q.1, hq1⟩, ⟨q.2, hq2⟩),
              Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
                fun h ↦ hne (congrArg Subtype.val h)⟩, rfl⟩)
          (fun p _ ↦ ?_)).symm
        change (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (φ B p.1) (φ B p.2) =
          (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (eP φ p.1.1) (eP φ p.2.1)
        rw [← finpartition_part_eval_eq P φ p.1, ← finpartition_part_eval_eq P φ p.2]
        rfl
      rw [ha_biUnion, hpw_biUnion, ← Finset.prod_mul_distrib]
    simp_rw [hsplit_idx]
    rw [← Fintype.prod_sum (fun (B : P.parts) (ψ : B.1 → Fin (d + 1)) ↦
      (∏ k ∈ B.1.attach, (a k.1.1).ofLp (ψ k)) *
        pairBlockWeight
          (fun u v : B.1 ↦ (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (ψ u) (ψ v))
          Finset.univ),
      ← Finset.prod_coe_sort P.parts]
    refine Finset.prod_congr rfl fun B _ ↦ ?_
    have hB_card : B.1.card = 2 := (Finpartition.isPairing_iff.mp hP_pair) B.1 B.2
    exact pairing_block_gaussian_eval d (fun u : s ↦ a u.1) hB_card
  rw [hsum_univ]
  exact sum_isPairing_pairBlockWeight_equiv
    ⟨Subtype.val, fun x ↦ ⟨x, Finset.mem_univ x⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
    (fun _ _ ↦ real_inner_comm _ _) (fun _ _ ↦ real_inner_comm _ _) (fun _ _ _ ↦ rfl)

/-- **Isserlis–Wick pair-partition formula on the sphere $\mathbb{S}^d$**
(Section 2, lines 472–474):
$$\int_{\mathbb{S}^d} \prod_{k \in s} \langle a_k, \sigma \rangle\, d\sigma
= C_{d, |s|} \sum_{P \in \mathrm{Pairings}(s)} \prod_{\{u, v\} \in P} \langle a_u, a_v \rangle.$$ -/
theorem integral_sphere_prod_inner_eq_sum_isPairing
    (d : ℕ) {α : Type*} [DecidableEq α] (s : Finset α)
    (a : α → EuclideanSpace ℝ (Fin (d + 1))) :
    ∫ σ : RotorSphere (d + 1),
        (∏ k ∈ s, ⟪a k, (σ : EuclideanSpace ℝ (Fin (d + 1)))⟫)
        ∂rotorSphereMeasure (d + 1) =
      sphereGaussianMomentRatio d s.card *
        ∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ P.IsPairing),
          ∏ B ∈ P.parts, pairBlockWeight (fun u v ↦ ⟪a u, a v⟫) B := by
  rw [integral_sphere_prod_inner_eq_sphereGaussianMomentRatio,
    integral_stdGaussian_prod_inner_eq_sum_isPairing]

/-- **Odd-degree vanishing of spherical inner-product monomial integrals** (Section 2, line 474):
if `Odd s.card`, then
$\int_{\mathbb{S}^d} \prod_{k \in s} \langle a_k, \sigma \rangle\, d\sigma = 0$. -/
theorem integral_sphere_prod_inner_eq_zero_of_odd
    (d : ℕ) {α : Type*} {s : Finset α} (hs : Odd s.card)
    (a : α → EuclideanSpace ℝ (Fin (d + 1))) :
    ∫ σ : RotorSphere (d + 1),
        (∏ k ∈ s, ⟪a k, (σ : EuclideanSpace ℝ (Fin (d + 1)))⟫)
        ∂rotorSphereMeasure (d + 1) = 0 := by
  classical
  rw [integral_sphere_prod_inner_eq_sum_isPairing,
    Finset.filter_eq_empty_iff.mpr fun _ _ ↦
      Finpartition.not_isPairing_of_not_even (Nat.not_even_iff_odd.mpr hs),
    Finset.sum_empty, mul_zero]

/-- `Fin L`-indexed specialization of `integral_sphere_prod_inner_eq_zero_of_odd` (line 474). -/
theorem integral_sphere_prod_fin_inner_eq_zero_of_odd
    (d : ℕ) {L : ℕ} (hL : Odd L) (a : Fin L → EuclideanSpace ℝ (Fin (d + 1))) :
    ∫ σ : RotorSphere (d + 1),
        (∏ k : Fin L, ⟪a k, (σ : EuclideanSpace ℝ (Fin (d + 1)))⟫)
        ∂rotorSphereMeasure (d + 1) = 0 := by
  simpa using integral_sphere_prod_inner_eq_zero_of_odd d
    (s := (Finset.univ : Finset (Fin L))) (by simpa using hL) a

end Papers.arxiv_2209_11850
end
