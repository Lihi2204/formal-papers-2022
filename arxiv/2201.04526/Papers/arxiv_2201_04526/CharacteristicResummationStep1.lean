module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Nikolaev, "Borel Summability for
   Nonlinear Differential Systems on Characteristic Domains", arXiv:2201.04526 (v4),
   https://arxiv.org/abs/2201.04526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.GevreyBorel.BorelDisc
public import Papers.arxiv_2201_04526.CharacteristicFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Characteristic Integral Operator and Step 1 Contraction

Formalizes Step 1 of Sections 2.2 and 2.3 of `arXiv:2201.04526v4` (`project.tex`, lines 603–640,
774–785):

- `charIntegralOp`: the characteristic integral operator along the real forward flows
  `forwardFlow X (lam i) (U i) u x`.
- `exists_charIntegralOp_fixedPoint`: existence of a bounded holomorphic fixed point on
  `U i ×ˢ borelDisc 0 r₁`.
- `charIntegralOp_fixedPoint_pde`: verification that any bounded holomorphic fixed point solves
  the normalised differential system via flow shift and differentiation at `s = 0`.
-/

public section

open Asymptotics Filter MeasureTheory Metric Set Topology
open scoped BigOperators Complex Interval

namespace Papers.arxiv_2201_04526

open Finset (range)

section CharacteristicIntegral

/-- Characteristic integral operator (`project.tex:603-606, 774-780`): given component domains
`U i` forward-invariant under `(lam i)⁻¹ ∂_x` and coupling sets `E i`, maps a tuple of functions
`g : Fin N → ℂ → ℂ → ℂ` to
`-(∫ u in Ioi 0, exp (-u / ℏ) * G_an (Φ_i^u x, ℏ,
  fun j ↦ if j ∈ E i then g j (Φ_i^u x) ℏ else 0) i)`. -/
@[expose]
noncomputable def charIntegralOp {N : ℕ} (X : Set ℂ) (lam : Fin N → ℂ → ℂ)
    (U : Fin N → Set ℂ) (E : Fin N → Finset (Fin N))
    (G_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ))
    (g : Fin N → ℂ → ℂ → ℂ) : Fin N → ℂ → ℂ → ℂ :=
  fun i x ℏ ↦
    -∫ u in Ioi (0 : ℝ),
        Complex.exp (-((u : ℂ) / ℏ)) *
          G_an (forwardFlow X (lam i) (U i) u x, ℏ,
            fun j ↦ if j ∈ E i then g j (forwardFlow X (lam i) (U i) u x) ℏ else 0) i

@[simp, grind =]
theorem charIntegralOp_apply {N : ℕ} (X : Set ℂ) (lam : Fin N → ℂ → ℂ)
    (U : Fin N → Set ℂ) (E : Fin N → Finset (Fin N))
    (G_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ))
    (g : Fin N → ℂ → ℂ → ℂ) (i : Fin N) (x ℏ : ℂ) :
    charIntegralOp X lam U E G_an g i x ℏ =
      -∫ u in Ioi (0 : ℝ),
          Complex.exp (-((u : ℂ) / ℏ)) *
            G_an (forwardFlow X (lam i) (U i) u x, ℏ,
              fun j ↦ if j ∈ E i then g j (forwardFlow X (lam i) (U i) u x) ℏ else 0) i :=
  rfl

private lemma norm_exp_neg_div_le_of_mem_borelDisc {r₀ u : ℝ} (hu : 0 ≤ u)
    {ℏ : ℂ} (hℏ : ℏ ∈ borelDisc 0 r₀) :
    ‖Complex.exp (-((u : ℂ) / ℏ))‖ ≤ Real.exp (-(1 / r₀) * u) := by
  have hre_gt : 1 / r₀ < (1 / ℏ).re := by
    simpa [Complex.ofReal_zero, zero_mul, Complex.exp_zero] using (mem_borelDisc_iff.mp hℏ).2
  have hre_eq : (-((u : ℂ) / ℏ)).re = -(1 / ℏ).re * u := by
    rw [show -((u : ℂ) / ℏ) = -(1 / ℏ) * (u : ℂ) by ring, Complex.re_mul_ofReal, Complex.neg_re]
  rw [Complex.norm_exp, hre_eq]
  exact Real.exp_le_exp.mpr (by nlinarith)

private lemma integrableOn_const_mul_exp_neg_div {r₀ C : ℝ} (hr₀ : 0 < r₀) :
    IntegrableOn (fun u : ℝ ↦ C * Real.exp (-(1 / r₀) * u)) (Ioi 0) :=
  (integrableOn_exp_mul_Ioi (neg_neg_of_pos (one_div_pos.mpr hr₀)) 0).const_mul C

private lemma integral_const_mul_exp_neg_div {r₀ C : ℝ} (hr₀ : 0 < r₀) :
    ∫ u in Ioi (0 : ℝ), C * Real.exp (-(1 / r₀) * u) = C * r₀ := by
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos (one_div_pos.mpr hr₀)) 0]
  simp only [mul_zero, Real.exp_zero, one_div]
  field_simp [hr₀.ne']

private lemma restrictFlowVec_mem_closedBall {N : ℕ} {X : Set ℂ} {lam : Fin N → ℂ → ℂ}
    {U : Fin N → Set ℂ} {E : Fin N → Finset (Fin N)} {r₀ ρ : ℝ}
    (hU_inv : ∀ i, IsForwardInvariantDomain X (lam i) (U i))
    (hU_sub : ∀ i, ∀ j ∈ E i, U i ⊆ U j) (hρ : 0 ≤ ρ)
    {g : Fin N → ℂ → ℂ → ℂ}
    (hg_bd : ∀ i, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r₀, ‖g i x ℏ‖ ≤ ρ)
    {i : Fin N} {x ℏ : ℂ} (hx : x ∈ U i) (hℏ : ℏ ∈ borelDisc 0 r₀) {u : ℝ} (hu : 0 ≤ u) :
    (fun j ↦ if j ∈ E i then g j (forwardFlow X (lam i) (U i) u x) ℏ else 0) ∈
      Metric.closedBall (0 : Fin N → ℂ) ρ := by
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg hρ).mpr fun j ↦ ?_
  by_cases hj : j ∈ E i
  · simp only [hj, ↓reduceIte]
    exact hg_bd j _ (hU_sub i j hj (forwardFlow_mem (hU_inv i) hx hu)) _ hℏ
  · simp only [hj, ↓reduceIte, norm_zero]; exact hρ

private lemma norm_charIntegrand_le {N : ℕ} {X : Set ℂ} {lam : Fin N → ℂ → ℂ}
    {U : Fin N → Set ℂ} {E : Fin N → Finset (Fin N)}
    {G_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)} {r₀ ρ C : ℝ}
    (hU_inv : ∀ i, IsForwardInvariantDomain X (lam i) (U i))
    (hU_sub : ∀ i, ∀ j ∈ E i, U i ⊆ U j) (hρ : 0 ≤ ρ)
    (hG_bd : ∀ i, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r₀,
      ∀ y ∈ Metric.closedBall (0 : Fin N → ℂ) ρ, ‖G_an (x, ℏ, y) i‖ ≤ C)
    {g : Fin N → ℂ → ℂ → ℂ}
    (hg_bd : ∀ i, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r₀, ‖g i x ℏ‖ ≤ ρ)
    {i : Fin N} {x ℏ : ℂ} (hx : x ∈ U i) (hℏ : ℏ ∈ borelDisc 0 r₀) {u : ℝ} (hu : 0 ≤ u) :
    ‖Complex.exp (-((u : ℂ) / ℏ)) *
        G_an (forwardFlow X (lam i) (U i) u x, ℏ,
          fun j ↦ if j ∈ E i then g j (forwardFlow X (lam i) (U i) u x) ℏ else 0) i‖ ≤
      C * Real.exp (-(1 / r₀) * u) := by
  have hΦ : forwardFlow X (lam i) (U i) u x ∈ U i := forwardFlow_mem (hU_inv i) hx hu
  have hy := restrictFlowVec_mem_closedBall hU_inv hU_sub hρ hg_bd hx hℏ hu
  rw [norm_mul]
  calc ‖Complex.exp (-((u : ℂ) / ℏ))‖ * ‖G_an (forwardFlow X (lam i) (U i) u x, ℏ, _) i‖
      ≤ Real.exp (-(1 / r₀) * u) * C :=
        mul_le_mul (norm_exp_neg_div_le_of_mem_borelDisc hu hℏ)
          (hG_bd i _ hΦ ℏ hℏ _ hy) (norm_nonneg _) (Real.exp_pos _).le
    _ = C * Real.exp (-(1 / r₀) * u) := mul_comm _ _

private lemma charIntegralOp_integrand_continuousOn {N : ℕ} {X : Set ℂ}
    {lam : Fin N → ℂ → ℂ} {U : Fin N → Set ℂ} {E : Fin N → Finset (Fin N)}
    {G_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)} {r₀ R ρ : ℝ}
    (hX : IsOpen X) (hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) X)
    (hlam_ne : ∀ i, ∀ x ∈ X, lam i x ≠ 0)
    (hU_inv : ∀ i, IsForwardInvariantDomain X (lam i) (U i))
    (hU_sub : ∀ i, ∀ j ∈ E i, U i ⊆ U j) (hρ : 0 ≤ ρ) (hρR : ρ < R)
    (hG_diff : ∀ i, DifferentiableOn ℂ (fun p ↦ G_an p i)
      (U i ×ˢ (borelDisc 0 r₀ ×ˢ Metric.ball (0 : Fin N → ℂ) R)))
    {g : Fin N → ℂ → ℂ → ℂ}
    (hg_diff : ∀ i, DifferentiableOn ℂ (Function.uncurry (g i)) (U i ×ˢ borelDisc 0 r₀))
    (hg_bd : ∀ i, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r₀, ‖g i x ℏ‖ ≤ ρ) (i : Fin N) :
    ContinuousOn
      (fun q : ℝ × (ℂ × ℂ) ↦
        Complex.exp (-((q.1 : ℂ) / q.2.2)) *
          G_an (forwardFlow X (lam i) (U i) q.1 q.2.1, q.2.2,
            fun j ↦ if j ∈ E i then g j (forwardFlow X (lam i) (U i) q.1 q.2.1) q.2.2 else 0) i)
      (Ici 0 ×ˢ (U i ×ˢ borelDisc 0 r₀)) := by
  let S : Set (ℝ × (ℂ × ℂ)) := Ici 0 ×ˢ (U i ×ˢ borelDisc 0 r₀)
  have hS_snd : ContinuousOn (fun q : ℝ × (ℂ × ℂ) ↦ q.2) S := continuousOn_snd
  have hS_x : ContinuousOn (fun q : ℝ × (ℂ × ℂ) ↦ q.2.1) S :=
    continuousOn_fst.comp hS_snd (mapsTo_univ _ _)
  have hS_ℏ : ContinuousOn (fun q : ℝ × (ℂ × ℂ) ↦ q.2.2) S :=
    continuousOn_snd.comp hS_snd (mapsTo_univ _ _)
  have hflow_cont : ContinuousOn (fun q : ℝ × (ℂ × ℂ) ↦ forwardFlow X (lam i) (U i) q.1 q.2.1) S :=
    (continuousOn_forwardFlow hX (hlam_diff i) (hlam_ne i) (hU_inv i)).comp
      (continuousOn_fst.prodMk hS_x) fun q hq ↦ ⟨hq.1, hq.2.1⟩
  have hexp_cont : ContinuousOn (fun q : ℝ × (ℂ × ℂ) ↦ Complex.exp (-((q.1 : ℂ) / q.2.2))) S :=
    ((Complex.continuous_ofReal.continuousOn.comp continuousOn_fst (mapsTo_univ _ _)).div
      hS_ℏ fun q hq ↦ (mem_borelDisc_iff.mp hq.2.2).1).neg.cexp
  have hy_cont : ContinuousOn
      (fun q : ℝ × (ℂ × ℂ) ↦ fun j : Fin N ↦
        if j ∈ E i then g j (forwardFlow X (lam i) (U i) q.1 q.2.1) q.2.2 else 0) S := by
    refine continuousOn_pi.mpr fun j ↦ ?_
    by_cases hj : j ∈ E i
    · simp only [hj, ↓reduceIte]
      exact (hg_diff j).continuousOn.comp (hflow_cont.prodMk hS_ℏ)
        fun q hq ↦ ⟨hU_sub i j hj (forwardFlow_mem (hU_inv i) hq.2.1 hq.1), hq.2.2⟩
    · simp only [hj, ↓reduceIte]; exact continuousOn_const
  have harg_maps : MapsTo
      (fun q : ℝ × (ℂ × ℂ) ↦
        (forwardFlow X (lam i) (U i) q.1 q.2.1, q.2.2,
          fun j ↦ if j ∈ E i then g j (forwardFlow X (lam i) (U i) q.1 q.2.1) q.2.2 else 0))
      S (U i ×ˢ (borelDisc 0 r₀ ×ˢ Metric.ball (0 : Fin N → ℂ) R)) := fun q hq ↦
    ⟨forwardFlow_mem (hU_inv i) hq.2.1 hq.1, hq.2.2,
      closedBall_subset_ball hρR
        (restrictFlowVec_mem_closedBall hU_inv hU_sub hρ hg_bd hq.2.1 hq.2.2 hq.1)⟩
  exact hexp_cont.mul ((hG_diff i).continuousOn.comp
    (hflow_cont.prodMk (hS_ℏ.prodMk hy_cont)) harg_maps)

private lemma charIntegralOp_integrableOn {N : ℕ} {X : Set ℂ}
    {lam : Fin N → ℂ → ℂ} {U : Fin N → Set ℂ} {E : Fin N → Finset (Fin N)}
    {G_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)} {r₀ R ρ C : ℝ}
    (hX : IsOpen X) (hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) X)
    (hlam_ne : ∀ i, ∀ x ∈ X, lam i x ≠ 0)
    (hU_inv : ∀ i, IsForwardInvariantDomain X (lam i) (U i))
    (hU_sub : ∀ i, ∀ j ∈ E i, U i ⊆ U j)
    (hr₀ : 0 < r₀) (hρ : 0 ≤ ρ) (hρR : ρ < R)
    (hG_diff : ∀ i, DifferentiableOn ℂ (fun p ↦ G_an p i)
      (U i ×ˢ (borelDisc 0 r₀ ×ˢ Metric.ball (0 : Fin N → ℂ) R)))
    (hG_bd : ∀ i, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r₀,
      ∀ y ∈ Metric.closedBall (0 : Fin N → ℂ) ρ, ‖G_an (x, ℏ, y) i‖ ≤ C)
    {g : Fin N → ℂ → ℂ → ℂ}
    (hg_diff : ∀ i, DifferentiableOn ℂ (Function.uncurry (g i)) (U i ×ˢ borelDisc 0 r₀))
    (hg_bd : ∀ i, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r₀, ‖g i x ℏ‖ ≤ ρ)
    {i : Fin N} {x ℏ : ℂ} (hx : x ∈ U i) (hℏ : ℏ ∈ borelDisc 0 r₀) :
    IntegrableOn
      (fun u : ℝ ↦
        Complex.exp (-((u : ℂ) / ℏ)) *
          G_an (forwardFlow X (lam i) (U i) u x, ℏ,
            fun j ↦ if j ∈ E i then g j (forwardFlow X (lam i) (U i) u x) ℏ else 0) i)
      (Ioi 0) := by
  have hcont := (charIntegralOp_integrand_continuousOn hX hlam_diff hlam_ne hU_inv hU_sub hρ hρR
    hG_diff hg_diff hg_bd i).comp (continuousOn_id.prodMk (continuousOn_const (c := (x, ℏ))))
    fun (u : ℝ) hu ↦ ⟨hu, hx, hℏ⟩
  refine (integrableOn_const_mul_exp_neg_div (r₀ := r₀) (C := C) hr₀).mono'
    ((hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  exact norm_charIntegrand_le hU_inv hU_sub hρ hG_bd hg_bd hx hℏ hu.le

private lemma norm_charIntegralOp_le {N : ℕ} {X : Set ℂ}
    {lam : Fin N → ℂ → ℂ} {U : Fin N → Set ℂ} {E : Fin N → Finset (Fin N)}
    {G_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)} {r₀ R ρ C : ℝ}
    (hX : IsOpen X) (hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) X)
    (hlam_ne : ∀ i, ∀ x ∈ X, lam i x ≠ 0)
    (hU_inv : ∀ i, IsForwardInvariantDomain X (lam i) (U i))
    (hU_sub : ∀ i, ∀ j ∈ E i, U i ⊆ U j)
    (hr₀ : 0 < r₀) (hρ : 0 ≤ ρ) (hρR : ρ < R)
    (hG_diff : ∀ i, DifferentiableOn ℂ (fun p ↦ G_an p i)
      (U i ×ˢ (borelDisc 0 r₀ ×ˢ Metric.ball (0 : Fin N → ℂ) R)))
    (hG_bd : ∀ i, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r₀,
      ∀ y ∈ Metric.closedBall (0 : Fin N → ℂ) ρ, ‖G_an (x, ℏ, y) i‖ ≤ C)
    {g : Fin N → ℂ → ℂ → ℂ}
    (hg_diff : ∀ i, DifferentiableOn ℂ (Function.uncurry (g i)) (U i ×ˢ borelDisc 0 r₀))
    (hg_bd : ∀ i, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r₀, ‖g i x ℏ‖ ≤ ρ)
    {i : Fin N} {x ℏ : ℂ} (hx : x ∈ U i) (hℏ : ℏ ∈ borelDisc 0 r₀) :
    ‖charIntegralOp X lam U E G_an g i x ℏ‖ ≤ C * r₀ := by
  have hint := charIntegralOp_integrableOn hX hlam_diff hlam_ne hU_inv hU_sub hr₀ hρ hρR
    hG_diff hG_bd hg_diff hg_bd hx hℏ
  have hdom := integrableOn_const_mul_exp_neg_div (r₀ := r₀) (C := C) hr₀
  rw [charIntegralOp_apply, norm_neg]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae hint.norm hdom ?_).trans_eq (integral_const_mul_exp_neg_div hr₀)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  exact norm_charIntegrand_le hU_inv hU_sub hρ hG_bd hg_bd hx hℏ hu.le

private lemma norm_charIntegralOp_sub_le {N : ℕ} {X : Set ℂ}
    {lam : Fin N → ℂ → ℂ} {U : Fin N → Set ℂ} {E : Fin N → Finset (Fin N)}
    {G_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)} {r₀ R ρ C L d : ℝ}
    (hX : IsOpen X) (hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) X)
    (hlam_ne : ∀ i, ∀ x ∈ X, lam i x ≠ 0)
    (hU_inv : ∀ i, IsForwardInvariantDomain X (lam i) (U i))
    (hU_sub : ∀ i, ∀ j ∈ E i, U i ⊆ U j)
    (hr₀ : 0 < r₀) (hρ : 0 ≤ ρ) (hρR : ρ < R) (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hG_diff : ∀ i, DifferentiableOn ℂ (fun p ↦ G_an p i)
      (U i ×ˢ (borelDisc 0 r₀ ×ˢ Metric.ball (0 : Fin N → ℂ) R)))
    (hG_bd : ∀ i, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r₀,
      ∀ y ∈ Metric.closedBall (0 : Fin N → ℂ) ρ, ‖G_an (x, ℏ, y) i‖ ≤ C)
    (hG_lip : ∀ i, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r₀,
      ∀ y₁ ∈ Metric.closedBall (0 : Fin N → ℂ) ρ,
      ∀ y₂ ∈ Metric.closedBall (0 : Fin N → ℂ) ρ,
        ‖G_an (x, ℏ, y₁) i - G_an (x, ℏ, y₂) i‖ ≤ L * ‖y₁ - y₂‖)
    {g₁ g₂ : Fin N → ℂ → ℂ → ℂ}
    (hg₁_diff : ∀ i, DifferentiableOn ℂ (Function.uncurry (g₁ i)) (U i ×ˢ borelDisc 0 r₀))
    (hg₂_diff : ∀ i, DifferentiableOn ℂ (Function.uncurry (g₂ i)) (U i ×ˢ borelDisc 0 r₀))
    (hg₁_bd : ∀ i, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r₀, ‖g₁ i x ℏ‖ ≤ ρ)
    (hg₂_bd : ∀ i, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r₀, ‖g₂ i x ℏ‖ ≤ ρ)
    (hg_dist : ∀ j, ∀ x ∈ U j, ∀ ℏ ∈ borelDisc 0 r₀, ‖g₁ j x ℏ - g₂ j x ℏ‖ ≤ d)
    {i : Fin N} {x ℏ : ℂ} (hx : x ∈ U i) (hℏ : ℏ ∈ borelDisc 0 r₀) :
    ‖charIntegralOp X lam U E G_an g₁ i x ℏ - charIntegralOp X lam U E G_an g₂ i x ℏ‖ ≤
      (L * d) * r₀ := by
  have hint₁ := charIntegralOp_integrableOn hX hlam_diff hlam_ne hU_inv hU_sub hr₀ hρ hρR
    hG_diff hG_bd hg₁_diff hg₁_bd hx hℏ
  have hint₂ := charIntegralOp_integrableOn hX hlam_diff hlam_ne hU_inv hU_sub hr₀ hρ hρR
    hG_diff hG_bd hg₂_diff hg₂_bd hx hℏ
  have hdom := integrableOn_const_mul_exp_neg_div (r₀ := r₀) (C := L * d) hr₀
  rw [charIntegralOp_apply, charIntegralOp_apply, neg_sub_neg, ← integral_sub hint₂ hint₁]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae (hint₂.sub hint₁).norm hdom ?_).trans_eq
    (integral_const_mul_exp_neg_div hr₀)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have hΦ : forwardFlow X (lam i) (U i) u x ∈ U i := forwardFlow_mem (hU_inv i) hx hu.le
  let y₁ : Fin N → ℂ := fun j ↦ if j ∈ E i then g₁ j (forwardFlow X (lam i) (U i) u x) ℏ else 0
  let y₂ : Fin N → ℂ := fun j ↦ if j ∈ E i then g₂ j (forwardFlow X (lam i) (U i) u x) ℏ else 0
  have hy₁ := restrictFlowVec_mem_closedBall hU_inv hU_sub hρ hg₁_bd hx hℏ hu.le
  have hy₂ := restrictFlowVec_mem_closedBall hU_inv hU_sub hρ hg₂_bd hx hℏ hu.le
  have hy_diff : ‖y₂ - y₁‖ ≤ d := by
    refine (pi_norm_le_iff_of_nonneg hd).mpr fun j ↦ ?_
    dsimp [y₁, y₂]
    by_cases hj : j ∈ E i
    · simp only [hj, ↓reduceIte, norm_sub_rev]
      exact hg_dist j _ (hU_sub i j hj hΦ) _ hℏ
    · simp only [hj, ↓reduceIte, sub_self, norm_zero]; exact hd
  simp only [Pi.sub_apply, ← mul_sub, norm_mul]
  calc ‖Complex.exp (-((u : ℂ) / ℏ))‖ *
        ‖G_an (forwardFlow X (lam i) (U i) u x, ℏ, y₂) i -
          G_an (forwardFlow X (lam i) (U i) u x, ℏ, y₁) i‖
      ≤ Real.exp (-(1 / r₀) * u) * (L * ‖y₂ - y₁‖) :=
        mul_le_mul (norm_exp_neg_div_le_of_mem_borelDisc hu.le hℏ)
          (hG_lip i _ hΦ ℏ hℏ y₂ hy₂ y₁ hy₁) (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ Real.exp (-(1 / r₀) * u) * (L * d) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy_diff hL) (Real.exp_pos _).le
    _ = (L * d) * Real.exp (-(1 / r₀) * u) := mul_comm _ _

private lemma differentiableOn_charIntegralOp {N : ℕ} {X : Set ℂ}
    {lam : Fin N → ℂ → ℂ} {U : Fin N → Set ℂ} {E : Fin N → Finset (Fin N)}
    {G_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)} {r₀ R ρ C : ℝ}
    (hX : IsOpen X) (hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) X)
    (hlam_ne : ∀ i, ∀ x ∈ X, lam i x ≠ 0)
    (hU_inv : ∀ i, IsForwardInvariantDomain X (lam i) (U i))
    (hU_sub : ∀ i, ∀ j ∈ E i, U i ⊆ U j)
    (hr₀ : 0 < r₀) (hρ : 0 ≤ ρ) (hρR : ρ < R)
    (hG_diff : ∀ i, DifferentiableOn ℂ (fun p ↦ G_an p i)
      (U i ×ˢ (borelDisc 0 r₀ ×ˢ Metric.ball (0 : Fin N → ℂ) R)))
    (hG_bd : ∀ i, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r₀,
      ∀ y ∈ Metric.closedBall (0 : Fin N → ℂ) ρ, ‖G_an (x, ℏ, y) i‖ ≤ C)
    {g : Fin N → ℂ → ℂ → ℂ}
    (hg_diff : ∀ i, DifferentiableOn ℂ (Function.uncurry (g i)) (U i ×ˢ borelDisc 0 r₀))
    (hg_bd : ∀ i, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r₀, ‖g i x ℏ‖ ≤ ρ) (i : Fin N) :
    DifferentiableOn ℂ (Function.uncurry (charIntegralOp X lam U E G_an g i))
      (U i ×ˢ borelDisc 0 r₀) := by
  intro p₀ hp₀
  have hS_open : IsOpen (U i ×ˢ borelDisc 0 r₀) := (hU_inv i).1.prod (isOpen_borelDisc 0 r₀)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp hS_open p₀ hp₀
  let δ : ℝ := δ₂ / 2
  have hδ : 0 < δ := half_pos hδ₂
  have hball_sub : closedBall p₀ δ ⊆ U i ×ˢ borelDisc 0 r₀ :=
    (closedBall_subset_ball (half_lt_self hδ₂)).trans hball₂
  let F : (ℂ × ℂ) → ℝ → ℂ := fun p u ↦
    Complex.exp (-((u : ℂ) / p.2)) *
      G_an (forwardFlow X (lam i) (U i) u p.1, p.2,
        fun j ↦ if j ∈ E i then g j (forwardFlow X (lam i) (U i) u p.1) p.2 else 0) i
  have hF_holo : ∀ u : ℝ, 0 ≤ u → DifferentiableOn ℂ (fun p ↦ F p u) (U i ×ˢ borelDisc 0 r₀) := by
    intro u hu
    have hΦ_diff : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ forwardFlow X (lam i) (U i) u p.1)
        (U i ×ˢ borelDisc 0 r₀) :=
      (differentiableOn_forwardFlow hX (hlam_diff i) (hlam_ne i) (hU_inv i) hu).comp
        differentiableOn_fst fun _ hp ↦ hp.1
    have hS_snd : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ p.2) (U i ×ˢ borelDisc 0 r₀) :=
      differentiableOn_snd
    have hne : ∀ p ∈ U i ×ˢ borelDisc 0 r₀, p.2 ≠ 0 :=
      fun p hp ↦ (mem_borelDisc_iff.mp hp.2).1
    have hexp_diff : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ Complex.exp (-((u : ℂ) / p.2)))
        (U i ×ˢ borelDisc 0 r₀) := by
      simp_rw [div_eq_mul_inv]
      exact ((hS_snd.inv hne).const_mul (u : ℂ)).neg.cexp
    have hy_diff : DifferentiableOn ℂ
        (fun p : ℂ × ℂ ↦ fun j : Fin N ↦
          if j ∈ E i then g j (forwardFlow X (lam i) (U i) u p.1) p.2 else 0)
        (U i ×ˢ borelDisc 0 r₀) := by
      refine differentiableOn_pi.mpr fun j ↦ ?_
      by_cases hj : j ∈ E i
      · simp only [hj, ↓reduceIte]
        exact (hg_diff j).comp (hΦ_diff.prodMk hS_snd)
          fun _ hp ↦ ⟨hU_sub i j hj (forwardFlow_mem (hU_inv i) hp.1 hu), hp.2⟩
      · simp only [hj, ↓reduceIte]; exact differentiableOn_const _
    have harg_maps : MapsTo
        (fun p : ℂ × ℂ ↦ (forwardFlow X (lam i) (U i) u p.1, p.2,
          fun j ↦ if j ∈ E i then g j (forwardFlow X (lam i) (U i) u p.1) p.2 else 0))
        (U i ×ˢ borelDisc 0 r₀) (U i ×ˢ (borelDisc 0 r₀ ×ˢ Metric.ball (0 : Fin N → ℂ) R)) :=
      fun p hp ↦ ⟨forwardFlow_mem (hU_inv i) hp.1 hu, hp.2, closedBall_subset_ball hρR
        (restrictFlowVec_mem_closedBall hU_inv hU_sub hρ hg_bd hp.1 hp.2 hu)⟩
    exact hexp_diff.mul ((hG_diff i).comp (hΦ_diff.prodMk (hS_snd.prodMk hy_diff)) harg_maps)
  have hF_bd : ∀ u : ℝ, 0 ≤ u → ∀ p ∈ U i ×ˢ borelDisc 0 r₀,
      ‖F p u‖ ≤ C * Real.exp (-(1 / r₀) * u) :=
    fun u hu p hp ↦ norm_charIntegrand_le hU_inv hU_sub hρ hG_bd hg_bd hp.1 hp.2 hu
  let F' : (ℂ × ℂ) → ℝ → ((ℂ × ℂ) →L[ℂ] ℂ) := fun p u ↦ fderiv ℂ (fun q ↦ F q u) p
  have hF_joint : ContinuousOn (fun q : ℝ × (ℂ × ℂ) ↦ F q.2 q.1)
      (Ici 0 ×ˢ (U i ×ˢ borelDisc 0 r₀)) :=
    charIntegralOp_integrand_continuousOn hX hlam_diff hlam_ne hU_inv hU_sub hρ hρR hG_diff
      hg_diff hg_bd i
  have hF'_cont : ContinuousOn (F' p₀) (Ici 0) := by
    intro u₀ (hu₀ : 0 ≤ u₀)
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let M : ℝ := u₀ + 1
    have hK_cpt : IsCompact (Icc 0 M ×ˢ closedBall p₀ δ) :=
      isCompact_Icc.prod (isCompact_closedBall p₀ δ)
    have hF_unif : UniformContinuousOn (fun q : ℝ × (ℂ × ℂ) ↦ F q.2 q.1)
        (Icc 0 M ×ˢ closedBall p₀ δ) :=
      hK_cpt.uniformContinuousOn_of_continuous
        (hF_joint.mono (prod_mono Icc_subset_Ici_self hball_sub))
    obtain ⟨η, hη, hη_unif⟩ := Metric.uniformContinuousOn_iff.mp hF_unif (ε * δ / 4) (by positivity)
    refine ⟨min η 1, lt_min hη zero_lt_one, fun u (hu : 0 ≤ u) hudist ↦ ?_⟩
    rw [Real.dist_eq] at hudist
    have hu_M : u ≤ M := by dsimp [M]; linarith [(abs_lt.mp hudist).2, min_le_right η 1]
    have hu₀_M : u₀ ≤ M := by dsimp [M]; linarith
    have hdiff_sub : DifferentiableOn ℂ (fun q ↦ F q u - F q u₀) (ball p₀ δ) :=
      ((hF_holo u hu).sub (hF_holo u₀ hu₀)).mono (ball_subset_closedBall.trans hball_sub)
    have hbd_sub : ∀ q ∈ ball p₀ δ, ‖F q u - F q u₀‖ ≤ ε * δ / 4 := fun q hq ↦ by
      have hdist_q : dist (u, q) (u₀, q) < η := by
        rw [Prod.dist_eq, Real.dist_eq, dist_self]
        exact max_lt (hudist.trans_le (min_le_left η 1)) hη
      exact (dist_eq_norm (F q u) (F q u₀) ▸
        hη_unif (u, q) ⟨⟨hu, hu_M⟩, ball_subset_closedBall hq⟩
          (u₀, q) ⟨⟨hu₀, hu₀_M⟩, ball_subset_closedBall hq⟩ hdist_q).le
    have hcauchy := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le hdiff_sub hδ hbd_sub
    have hda : DifferentiableAt ℂ (fun q ↦ F q u) p₀ :=
      (hF_holo u hu).differentiableAt (hS_open.mem_nhds hp₀)
    have hda₀ : DifferentiableAt ℂ (fun q ↦ F q u₀) p₀ :=
      (hF_holo u₀ hu₀).differentiableAt (hS_open.mem_nhds hp₀)
    change ‖fderiv ℂ ((fun q ↦ F q u) - (fun q ↦ F q u₀)) p₀‖ ≤ _ at hcauchy
    rw [fderiv_sub hda hda₀] at hcauchy
    rw [dist_eq_norm]
    calc ‖F' p₀ u - F' p₀ u₀‖ ≤ 2 * (ε * δ / 4) / δ := hcauchy
      _ = ε / 2 := by field_simp [hδ.ne']; norm_num
      _ < ε := half_lt_self hε
  have hF_meas : ∀ᶠ p in 𝓝 p₀, AEStronglyMeasurable (F p) (volume.restrict (Ioi 0)) := by
    refine Eventually.mono (hS_open.mem_nhds hp₀) fun p hp ↦ ?_
    have hcont : ContinuousOn (F p) (Ici 0) :=
      hF_joint.comp (continuousOn_id.prodMk (continuousOn_const (c := p)))
        fun (u : ℝ) hu ↦ ⟨hu, hp⟩
    exact (hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hF_int : Integrable (F p₀) (volume.restrict (Ioi 0)) :=
    charIntegralOp_integrableOn hX hlam_diff hlam_ne hU_inv hU_sub hr₀ hρ hρR
      hG_diff hG_bd hg_diff hg_bd hp₀.1 hp₀.2
  have hF'_meas : AEStronglyMeasurable (F' p₀) (volume.restrict (Ioi 0)) :=
    (hF'_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hF'_bound : ∀ᵐ u ∂volume.restrict (Ioi 0), ∀ p ∈ ball p₀ δ,
      ‖F' p u‖ ≤ (2 * C / δ) * Real.exp (-(1 / r₀) * u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) p hp
    have hball_p : ball p δ ⊆ U i ×ˢ borelDisc 0 r₀ := by
      refine Subset.trans (fun q hq ↦ ?_) hball₂
      rw [mem_ball, dist_eq_norm] at hp hq ⊢
      calc ‖q - p₀‖ = ‖(q - p) + (p - p₀)‖ := by abel_nf
        _ ≤ ‖q - p‖ + ‖p - p₀‖ := norm_add_le _ _
        _ < δ + δ := add_lt_add hq hp
        _ = δ₂ := add_halves δ₂
    have hfc := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
      ((hF_holo u hu.le).mono hball_p) hδ fun q hq ↦ hF_bd u hu.le q (hball_p hq)
    refine hfc.trans_eq (by ring)
  have hbound_int : Integrable (fun u : ℝ ↦ (2 * C / δ) * Real.exp (-(1 / r₀) * u))
      (volume.restrict (Ioi 0)) :=
    integrableOn_const_mul_exp_neg_div (r₀ := r₀) (C := 2 * C / δ) hr₀
  have hF_diff : ∀ᵐ u ∂volume.restrict (Ioi 0), ∀ p ∈ ball p₀ δ,
      HasFDerivAt (fun q ↦ F q u) (F' p u) p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) p hp
    exact ((hF_holo u hu.le).differentiableAt
      (hS_open.mem_nhds (hball_sub (ball_subset_closedBall hp)))).hasFDerivAt
  have hint_fderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds p₀ hδ) hF_meas hF_int hF'_meas hF'_bound hbound_int hF_diff
  exact hint_fderiv.neg.differentiableAt.differentiableWithinAt

/-- Existence of a bounded holomorphic fixed point for `charIntegralOp` on
`U i ×ˢ borelDisc 0 r₁` (`project.tex:603-640, 774-785`). -/
theorem exists_charIntegralOp_fixedPoint {N : ℕ} {X : Set ℂ}
    {lam : Fin N → ℂ → ℂ} {U : Fin N → Set ℂ} {E : Fin N → Finset (Fin N)}
    {G_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)} {r₁ R ρ C L : ℝ}
    (hX : IsOpen X) (hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) X)
    (hlam_ne : ∀ i, ∀ x ∈ X, lam i x ≠ 0)
    (hU_inv : ∀ i, IsForwardInvariantDomain X (lam i) (U i))
    (hU_sub : ∀ i, ∀ j ∈ E i, U i ⊆ U j)
    (hr₁ : 0 < r₁) (hρ : 0 < ρ) (hρR : ρ < R) (hL : 0 < L)
    (hCr₁ : C * r₁ ≤ ρ) (hLr₁ : L * r₁ < 1)
    (hG_diff : ∀ i, DifferentiableOn ℂ (fun p ↦ G_an p i)
      (U i ×ˢ (borelDisc 0 r₁ ×ˢ Metric.ball (0 : Fin N → ℂ) R)))
    (hG_bd : ∀ i, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r₁,
      ∀ y ∈ Metric.closedBall (0 : Fin N → ℂ) ρ, ‖G_an (x, ℏ, y) i‖ ≤ C)
    (hG_lip : ∀ i, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r₁,
      ∀ y₁ ∈ Metric.closedBall (0 : Fin N → ℂ) ρ,
      ∀ y₂ ∈ Metric.closedBall (0 : Fin N → ℂ) ρ,
        ‖G_an (x, ℏ, y₁) i - G_an (x, ℏ, y₂) i‖ ≤ L * ‖y₁ - y₂‖) :
    ∃ g : Fin N → ℂ → ℂ → ℂ,
      (∀ i, DifferentiableOn ℂ (Function.uncurry (g i)) (U i ×ˢ borelDisc 0 r₁)) ∧
      (∀ i, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r₁, ‖g i x ℏ‖ ≤ ρ) ∧
      (∀ i, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r₁, g i x ℏ = charIntegralOp X lam U E G_an g i x ℏ) := by
  let gIter : ℕ → Fin N → ℂ → ℂ → ℂ := Nat.rec 0 (fun _ h ↦ charIntegralOp X lam U E G_an h)
  have hgIter_prop : ∀ k : ℕ,
      (∀ i, DifferentiableOn ℂ (Function.uncurry (gIter k i)) (U i ×ˢ borelDisc 0 r₁)) ∧
      (∀ i, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r₁, ‖gIter k i x ℏ‖ ≤ ρ) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ ↦ differentiableOn_const _, fun i x hx ℏ hh ↦ ?_⟩
      change ‖(0 : ℂ)‖ ≤ ρ
      simpa using hρ.le
    | succ k ih =>
      refine ⟨fun i ↦ differentiableOn_charIntegralOp hX hlam_diff hlam_ne hU_inv hU_sub hr₁ hρ.le
        hρR hG_diff hG_bd ih.1 ih.2 i, fun i x hx ℏ hh ↦ ?_⟩
      exact (norm_charIntegralOp_le hX hlam_diff hlam_ne hU_inv hU_sub hr₁ hρ.le hρR
        hG_diff hG_bd ih.1 ih.2 hx hh).trans hCr₁
  have hgIter_step : ∀ k : ℕ, ∀ i, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r₁,
      ‖gIter (k + 1) i x ℏ - gIter k i x ℏ‖ ≤ (L * r₁) ^ k * ρ := by
    intro k
    induction k with
    | zero =>
      intro i x hx ℏ hh
      have h0 : gIter 0 i x ℏ = 0 := rfl
      rw [h0, sub_zero, pow_zero, one_mul]
      exact (hgIter_prop 1).2 i x hx ℏ hh
    | succ k ih =>
      intro i x hx ℏ hh
      have hdist := norm_charIntegralOp_sub_le hX hlam_diff hlam_ne hU_inv hU_sub hr₁ hρ.le hρR
        hL.le (by positivity) hG_diff hG_bd hG_lip (hgIter_prop (k + 1)).1 (hgIter_prop k).1
        (hgIter_prop (k + 1)).2 (hgIter_prop k).2 ih hx hh
      exact hdist.trans_eq (by rw [pow_succ']; ring)
  let g : Fin N → ℂ → ℂ → ℂ := fun i x ℏ ↦ ∑' k : ℕ, (gIter (k + 1) i x ℏ - gIter k i x ℏ)
  have hmaj : Summable (fun k : ℕ ↦ (L * r₁) ^ k * ρ) :=
    (summable_geometric_of_lt_one (by positivity) hLr₁).mul_right ρ
  have hg_unif : ∀ i : Fin N, TendstoUniformlyOn
      (fun m (p : ℂ × ℂ) ↦ gIter m i p.1 p.2) (Function.uncurry (g i)) atTop
      (U i ×ˢ borelDisc 0 r₁) := by
    intro i
    have hlim := tendstoUniformlyOn_tsum_nat hmaj (f := fun k (p : ℂ × ℂ) ↦
      gIter (k + 1) i p.1 p.2 - gIter k i p.1 p.2)
      (fun k p (hp : p ∈ U i ×ˢ borelDisc 0 r₁) ↦ hgIter_step k i p.1 hp.1 p.2 hp.2)
    refine hlim.congr (Eventually.of_forall fun m p _ ↦ ?_)
    have htel := Finset.sum_range_sub (fun k ↦ gIter k i p.1 p.2) m
    have h0 : gIter 0 i p.1 p.2 = 0 := rfl
    rwa [h0, sub_zero] at htel
  have hg_diff : ∀ i, DifferentiableOn ℂ (Function.uncurry (g i)) (U i ×ˢ borelDisc 0 r₁) :=
    fun i ↦ (hg_unif i).differentiableOn (Eventually.of_forall fun k ↦ (hgIter_prop k).1 i)
      ((hU_inv i).1.prod (isOpen_borelDisc 0 r₁))
  have hg_bd : ∀ i, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r₁, ‖g i x ℏ‖ ≤ ρ := by
    intro i x hx ℏ hh
    have htend : Tendsto (fun m ↦ ‖gIter m i x ℏ‖) atTop (𝓝 ‖g i x ℏ‖) :=
      ((hg_unif i).tendsto_at (x := (x, ℏ)) ⟨hx, hh⟩).norm
    exact le_of_tendsto htend (Eventually.of_forall fun m ↦ (hgIter_prop m).2 i x hx ℏ hh)
  have hg_tail : ∀ m j, ∀ x ∈ U j, ∀ ℏ ∈ borelDisc 0 r₁,
      ‖gIter m j x ℏ - g j x ℏ‖ ≤ (L * r₁) ^ m * (ρ / (1 - L * r₁)) := by
    intro m j x hx ℏ hh
    have hsumm : Summable (fun k : ℕ ↦ gIter (k + 1) j x ℏ - gIter k j x ℏ) :=
      hmaj.of_norm_bounded fun k ↦ hgIter_step k j x hx ℏ hh
    have htel : ∑ k ∈ range m, (gIter (k + 1) j x ℏ - gIter k j x ℏ) = gIter m j x ℏ := by
      have h := Finset.sum_range_sub (fun k ↦ gIter k j x ℏ) m
      have h0 : gIter 0 j x ℏ = 0 := rfl
      rwa [h0, sub_zero] at h
    have hdiff_eq : gIter m j x ℏ - g j x ℏ =
        -∑' k : ℕ, (gIter (k + m + 1) j x ℏ - gIter (k + m) j x ℏ) := by
      have hsum_split := hsumm.sum_add_tsum_nat_add m
      change ∑ k ∈ range m, (gIter (k + 1) j x ℏ - gIter k j x ℏ) +
          ∑' k : ℕ, (gIter (k + m + 1) j x ℏ - gIter (k + m) j x ℏ) = g j x ℏ at hsum_split
      rw [htel] at hsum_split
      rw [← hsum_split]; ring
    rw [hdiff_eq, norm_neg]
    have hsumm_shift : Summable (fun k : ℕ ↦ (L * r₁) ^ (k + m) * ρ) :=
      (summable_nat_add_iff m).2 hmaj
    have hsumm_norm : Summable (fun k : ℕ ↦ ‖gIter (k + m + 1) j x ℏ - gIter (k + m) j x ℏ‖) :=
      hsumm_shift.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun k ↦ hgIter_step (k + m) j x hx ℏ hh
    refine (norm_tsum_le_tsum_norm hsumm_norm).trans ?_
    refine (hsumm_norm.tsum_le_tsum (fun k ↦ hgIter_step (k + m) j x hx ℏ hh)
      hsumm_shift).trans_eq ?_
    have hrew : (fun k : ℕ ↦ (L * r₁) ^ (k + m) * ρ) =
        fun k : ℕ ↦ ((L * r₁) ^ m * ρ) * (L * r₁) ^ k := funext fun k ↦ by rw [pow_add]; ring
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hLr₁]
    ring
  have hg_fix : ∀ i, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r₁,
      g i x ℏ = charIntegralOp X lam U E G_an g i x ℏ := by
    intro i x hx ℏ hh
    have hlim₁ : Tendsto (fun m ↦ gIter (m + 1) i x ℏ) atTop (𝓝 (g i x ℏ)) :=
      ((hg_unif i).tendsto_at (x := (x, ℏ)) ⟨hx, hh⟩).comp (tendsto_add_atTop_nat 1)
    have hrate : Tendsto (fun m : ℕ ↦ (L * r₁) ^ (m + 1) * (ρ / (1 - L * r₁))) atTop (𝓝 0) := by
      rw [← zero_mul (ρ / (1 - L * r₁))]
      exact ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hLr₁).comp
        (tendsto_add_atTop_nat 1)).mul_const (ρ / (1 - L * r₁))
    have hlim₂ : Tendsto (fun m ↦ gIter (m + 1) i x ℏ) atTop
        (𝓝 (charIntegralOp X lam U E G_an g i x ℏ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hrate
      have hsub := norm_charIntegralOp_sub_le hX hlam_diff hlam_ne hU_inv hU_sub hr₁ hρ.le hρR
        hL.le (by positivity) hG_diff hG_bd hG_lip (hgIter_prop m).1 hg_diff (hgIter_prop m).2
        hg_bd (hg_tail m) hx hh
      exact hsub.trans_eq (by rw [pow_succ]; ring)
    exact tendsto_nhds_unique hlim₁ hlim₂
  exact ⟨g, hg_diff, hg_bd, hg_fix⟩

private lemma setIntegral_Ioi_shift_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℝ → E) (s : ℝ) :
    ∫ u in Ioi (0 : ℝ), f (s + u) = ∫ v in Ioi s, f v := by
  have h1 : ∫ u in Ioi (0 : ℝ), f (s + u) =
      ∫ u : ℝ, (Ioi (0 : ℝ)).indicator (fun t ↦ f (s + t)) u :=
    (integral_indicator measurableSet_Ioi).symm
  have h2 : (fun u : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun t ↦ f (s + t)) u) =
      fun u : ℝ ↦ (Ioi s).indicator f (s + u) := by
    ext u
    by_cases hu : 0 < u
    · simp [Set.indicator_of_mem, mem_Ioi, hu, show s < s + u by linarith]
    · simp [Set.indicator_of_notMem, mem_Ioi, hu, show ¬ s < s + u by linarith]
  rw [h1, h2, integral_add_left_eq_self (fun v ↦ (Ioi s).indicator f v) s,
    integral_indicator measurableSet_Ioi]

/-- Any bounded holomorphic fixed point of `charIntegralOp` solves the componentwise PDE
`ℏ * (lam i x)⁻¹ * ∂_x (g i x ℏ) = g i x ℏ + ℏ * G_an (x, ℏ, ...) i`. -/
theorem charIntegralOp_fixedPoint_pde {N : ℕ} {X : Set ℂ}
    {lam : Fin N → ℂ → ℂ} {U : Fin N → Set ℂ} {E : Fin N → Finset (Fin N)}
    {G_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)} {r₁ R ρ C : ℝ}
    (hX : IsOpen X) (hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) X)
    (hlam_ne : ∀ i, ∀ x ∈ X, lam i x ≠ 0)
    (hU_inv : ∀ i, IsForwardInvariantDomain X (lam i) (U i))
    (hU_sub : ∀ i, ∀ j ∈ E i, U i ⊆ U j)
    (hr₁ : 0 < r₁) (hρ : 0 ≤ ρ) (hρR : ρ < R)
    (hG_diff : ∀ i, DifferentiableOn ℂ (fun p ↦ G_an p i)
      (U i ×ˢ (borelDisc 0 r₁ ×ˢ Metric.ball (0 : Fin N → ℂ) R)))
    (hG_bd : ∀ i, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r₁,
      ∀ y ∈ Metric.closedBall (0 : Fin N → ℂ) ρ, ‖G_an (x, ℏ, y) i‖ ≤ C)
    {g : Fin N → ℂ → ℂ → ℂ}
    (hg_diff : ∀ i, DifferentiableOn ℂ (Function.uncurry (g i)) (U i ×ˢ borelDisc 0 r₁))
    (hg_bd : ∀ i, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r₁, ‖g i x ℏ‖ ≤ ρ)
    (hg_fix : ∀ i, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r₁,
      g i x ℏ = charIntegralOp X lam U E G_an g i x ℏ)
    {i : Fin N} {x ℏ : ℂ} (hx : x ∈ U i) (hℏ : ℏ ∈ borelDisc 0 r₁) :
    ℏ * (lam i x)⁻¹ * deriv (fun u ↦ g i u ℏ) x =
      g i x ℏ + ℏ * G_an (x, ℏ, fun j ↦ if j ∈ E i then g j x ℏ else 0) i := by
  have hℏ0 : ℏ ≠ 0 := (mem_borelDisc_iff.mp hℏ).1
  let φ : ℝ → ℂ := fun u ↦
    G_an (forwardFlow X (lam i) (U i) u x, ℏ,
      fun j ↦ if j ∈ E i then g j (forwardFlow X (lam i) (U i) u x) ℏ else 0) i
  let ψ : ℝ → ℂ := fun u ↦ Complex.exp (-((u : ℂ) / ℏ)) * φ u
  have hψ_cont : ContinuousOn ψ (Ici 0) :=
    (charIntegralOp_integrand_continuousOn hX hlam_diff hlam_ne hU_inv hU_sub hρ hρR hG_diff
      hg_diff hg_bd i).comp (continuousOn_id.prodMk (continuousOn_const (c := (x, ℏ))))
      fun (u : ℝ) hu ↦ ⟨hu, hx, hℏ⟩
  have hψ_int : IntegrableOn ψ (Ioi 0) :=
    charIntegralOp_integrableOn hX hlam_diff hlam_ne hU_inv hU_sub hr₁ hρ hρR hG_diff hG_bd
      hg_diff hg_bd hx hℏ
  have hflow_eq : ∀ s : ℝ, 0 ≤ s →
      g i (forwardFlow X (lam i) (U i) s x) ℏ =
        -Complex.exp ((s : ℂ) / ℏ) * ∫ v in Ioi s, ψ v := by
    intro s hs
    have hΦ_mem : forwardFlow X (lam i) (U i) s x ∈ U i := forwardFlow_mem (hU_inv i) hx hs
    rw [hg_fix i _ hΦ_mem ℏ hℏ, charIntegralOp_apply]
    have hint_s :
        (∫ u in Ioi (0 : ℝ),
          Complex.exp (-((u : ℂ) / ℏ)) *
            G_an (forwardFlow X (lam i) (U i) u (forwardFlow X (lam i) (U i) s x), ℏ,
              fun j ↦ if j ∈ E i then
                g j (forwardFlow X (lam i) (U i) u (forwardFlow X (lam i) (U i) s x)) ℏ
              else 0) i) =
          Complex.exp ((s : ℂ) / ℏ) * ∫ u in Ioi (0 : ℝ), ψ (s + u) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hadd := (forwardFlow_add hX (hlam_diff i) (hlam_ne i) (hU_inv i) hx hs hu.le).symm
      simp only [ψ, φ]
      rw [← hadd]
      have hexp : Complex.exp ((s : ℂ) / ℏ) * Complex.exp (-(((s + u : ℝ) : ℂ) / ℏ)) =
          Complex.exp (-((u : ℂ) / ℏ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hℏ0]; ring
      rw [← mul_assoc, hexp]
    rw [hint_s, setIntegral_Ioi_shift_zero ψ s]
    ring
  have hgx_diff : DifferentiableAt ℂ (fun u ↦ g i u ℏ) x :=
    ((hg_diff i).comp (differentiableOn_id.prodMk (differentiableOn_const ℏ))
      fun _ hu ↦ ⟨hu, hℏ⟩).differentiableAt ((hU_inv i).1.mem_nhds hx)
  have hlhs_deriv : HasDerivWithinAt (fun s : ℝ ↦ g i (forwardFlow X (lam i) (U i) s x) ℏ)
      (deriv (fun u ↦ g i u ℏ) x * (lam i x)⁻¹) (Ici 0) 0 := by
    have hgx_at0 : HasDerivAt (fun u ↦ g i u ℏ) (deriv (fun u ↦ g i u ℏ) x)
        (forwardFlow X (lam i) (U i) 0 x) := by
      rw [forwardFlow_zero]; exact hgx_diff.hasDerivAt
    have hcomp := hasDerivWithinAt_comp_forwardFlow (hU_inv i) hx le_rfl hgx_at0
    rwa [forwardFlow_zero] at hcomp
  let I : ℝ → ℂ := fun s ↦ ∫ v in Ioi s, ψ v
  have hI_eq : ∀ s ∈ Ici (0 : ℝ), I s = I 0 - ∫ v in (0 : ℝ)..s, ψ v := by
    intro s (hs : 0 ≤ s)
    dsimp [I]
    rw [← intervalIntegral.integral_Ioi_sub_Ioi hψ_int hs]
    ring
  have hftc_interval : HasDerivWithinAt (fun s : ℝ ↦ ∫ v in (0 : ℝ)..s, ψ v) (ψ 0) (Ici 0) 0 :=
    intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi 0) IntervalIntegrable.refl
      ((hψ_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi 0)
      ((hψ_cont 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self)
  have hI_deriv : HasDerivWithinAt I (-ψ 0) (Ici 0) 0 := by
    have hsub := (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (I 0)).sub hftc_interval
    simp only [zero_sub] at hsub
    exact hsub.congr (fun s hs ↦ hI_eq s hs) (hI_eq 0 (mem_Ici.mpr le_rfl))
  have hexp_deriv : HasDerivWithinAt (fun s : ℝ ↦ -Complex.exp ((s : ℂ) / ℏ)) (-ℏ⁻¹) (Ici 0) 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) / ℏ) ℏ⁻¹ 0 := by
      simpa [div_eq_mul_inv] using (Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const ℏ⁻¹
    have hneg := hlin.cexp.neg.hasDerivWithinAt (s := Ici 0)
    simp only [Complex.ofReal_zero, zero_div, Complex.exp_zero, one_mul] at hneg
    exact hneg.congr (fun _ _ ↦ rfl) rfl
  have hrhs_deriv : HasDerivWithinAt (fun s : ℝ ↦ -Complex.exp ((s : ℂ) / ℏ) * I s)
      ((-ℏ⁻¹) * I 0 + (-1) * (-ψ 0)) (Ici 0) 0 := by
    have hmul := hexp_deriv.mul hI_deriv
    simp only [Complex.ofReal_zero, zero_div, Complex.exp_zero] at hmul
    exact hmul.congr (fun _ _ ↦ rfl) rfl
  have hlhs_eq_rhs : HasDerivWithinAt (fun s : ℝ ↦ -Complex.exp ((s : ℂ) / ℏ) * I s)
      (deriv (fun u ↦ g i u ℏ) x * (lam i x)⁻¹) (Ici 0) 0 :=
    hlhs_deriv.congr (fun s hs ↦ (hflow_eq s hs).symm) (hflow_eq 0 le_rfl).symm
  have hderiv_eq := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hlhs_eq_rhs hrhs_deriv
  have hg_at_0 : g i x ℏ = -I 0 := by
    simpa [forwardFlow_zero, Complex.ofReal_zero, zero_div, Complex.exp_zero, I] using
      hflow_eq 0 le_rfl
  have hψ0 : ψ 0 = G_an (x, ℏ, fun j ↦ if j ∈ E i then g j x ℏ else 0) i := by
    simp [ψ, φ, forwardFlow_zero]
  have hcomb : deriv (fun u ↦ g i u ℏ) x * (lam i x)⁻¹ =
      ℏ⁻¹ * g i x ℏ + G_an (x, ℏ, fun j ↦ if j ∈ E i then g j x ℏ else 0) i := by
    rw [hderiv_eq, hg_at_0, hψ0]; ring
  calc ℏ * (lam i x)⁻¹ * deriv (fun u ↦ g i u ℏ) x
      = ℏ * (deriv (fun u ↦ g i u ℏ) x * (lam i x)⁻¹) := by ring
    _ = ℏ * (ℏ⁻¹ * g i x ℏ + G_an (x, ℏ, fun j ↦ if j ∈ E i then g j x ℏ else 0) i) := by
          rw [hcomb]
    _ = g i x ℏ + ℏ * G_an (x, ℏ, fun j ↦ if j ∈ E i then g j x ℏ else 0) i := by
          field_simp [hℏ0]

end CharacteristicIntegral

end Papers.arxiv_2201_04526
