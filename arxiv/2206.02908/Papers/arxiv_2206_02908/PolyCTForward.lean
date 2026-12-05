module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Papanikos, Benedikt Wirth, "A
   non-convex variational model for joint polyenergetic CT reconstruction, sensor denoising and
   material decomposition", arXiv:2206.02908 (v1), https://arxiv.org/abs/2206.02908. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2206_02908.ForwardOperators

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# Polyenergetic CT Forward Operators and Concrete Circular Trajectory

This module formalizes in Lean with standard axioms the polyenergetic CT forward operators
($\widetilde{\mathscr{I}}$, $\widetilde{\mathscr{F}}$, $\mathscr{I}$, $\mathscr{F}$), their
$L^1$ Lipschitz continuity and unclamped $L^\infty$ regularity, and the concrete 2D circular
source trajectory in Section 2.1 of Georgios Papanikos and Benedikt Wirth, *"A non-convex
variational model for joint polyenergetic CT reconstruction, sensor denoising and material
decomposition"* (`arXiv:2206.02908v1`).

## Main declarations

* `Papers.arxiv_2206_02908.energyMeasure`, `Papers.arxiv_2206_02908.energyRayMeasure`:
  photon energy measure $\mathcal{L}^1|_{[E_{\min}, E_{\max}]}$ and product measure
  $\mathcal{L}^1|_{[E_{\min}, E_{\max}]} \otimes \mathcal{H}^n|_\Sigma$.
* `Papers.arxiv_2206_02908.expectedIntensityGen`,
  `Papers.arxiv_2206_02908.polyCTForwardGen`: general polyenergetic intensity
  $\widetilde{\mathscr{I}}(u)$ and forward operator $\widetilde{\mathscr{F}}(u)$.
* `Papers.arxiv_2206_02908.MaterialDistributionLp`,
  `Papers.arxiv_2206_02908.expectedIntensityRaw`,
  `Papers.arxiv_2206_02908.polyCTForwardRaw`,
  `Papers.arxiv_2206_02908.expectedIntensity`, `Papers.arxiv_2206_02908.polyCTForward`,
  `Papers.arxiv_2206_02908.polyCTForwardTop`: multi-material polyenergetic intensity
  $\mathscr{I}(\boldsymbol{w})$ and forward operator $\mathscr{F}(\boldsymbol{w})$ on
  $L^q(\Omega)^{N_{\mathrm{mat}}}$.
* `Papers.arxiv_2206_02908.integrable_expectedIntensityRaw_of_top`,
  `Papers.arxiv_2206_02908.memLp_top_polyCTForwardRaw_of_top`: unclamped integrability and
  $L^\infty(\Sigma)$ boundedness for arbitrary signed $\boldsymbol{w} \in
  (L^\infty(\Omega))^{N_{\mathrm{mat}}}$.
* `Papers.arxiv_2206_02908.lipschitz_expectedIntensity_L1`,
  `Papers.arxiv_2206_02908.continuousOn_expectedIntensity_L1`,
  `Papers.arxiv_2206_02908.lipschitz_polyCTForward_L1`,
  `Papers.arxiv_2206_02908.continuousOn_polyCTForward_L1`: $L^1$ Lipschitz bounds and
  continuity of $\mathscr{I}$ and $\mathscr{F}$.
* `Papers.arxiv_2206_02908.circularSourceCurve2D`,
  `Papers.arxiv_2206_02908.isSmoothSourceCurve_circularSourceCurve2D`,
  `Papers.arxiv_2206_02908.disjoint_circularSourceCurve2D_ball`: concrete 2D circular CT source
  curve instantiating `IsSmoothSourceCurve` disjoint from the imaged disk.

## Source correspondence

* Section 2.1 ("The polyenergetic CT forward operator") and Section 2.3:
  * Definition 2.3 (`expectedIntensityGen`, `polyCTForwardGen`).
  * Equations (2)–(3) (`expectedIntensityRaw`, `polyCTForwardRaw`, `expectedIntensity`,
    `polyCTForward`, `expectedIntensityRaw_ae_eq_gen`, `polyCTForwardRaw_ae_eq_gen`).
  * Lemma 2.4 (`lipschitz_expectedIntensity_L1`, `continuousOn_expectedIntensity_L1`,
    `lipschitz_polyCTForward_L1`, `continuousOn_polyCTForward_L1`, `polyCTForwardTop`).
  * Unclamped $L^\infty$ regularity for Lemma 2.5 (`integrable_expectedIntensityRaw_of_top`,
    `memLp_top_polyCTForwardRaw_of_top`).
  * Circular X-ray source trajectory (`circularSourceCurve2D`,
    `isSmoothSourceCurve_circularSourceCurve2D`, `disjoint_circularSourceCurve2D_ball`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Measure Metric Module Set Filter Function
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Papers.arxiv_2206_02908

/-! ### 1. Energy-Sinogram Product Measure and General Polyenergetic Operators -/

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.forall_mem_cons] at hf
    simp_rw [Finset.sum_cons]
    exact hf.1.add (ih hf.2)

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.forall_mem_cons] at hf
    simp_rw [Finset.sum_cons]
    rw [integral_add hf.1 (integrable_sum_finset s hf.2), ih hf.2]

/-- Photon energy measure $\mathcal{L}^1|_{[E_{\min}, E_{\max}]}$ on $\mathbb{R}$. -/
abbrev energyMeasure (Emin Emax : ℝ) : Measure ℝ :=
  volume.restrict (Set.Icc Emin Emax)

instance isFiniteMeasure_energyMeasure (Emin Emax : ℝ) :
    IsFiniteMeasure (energyMeasure Emin Emax) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

/-- Product measure $\mathcal{L}^1|_{[E_{\min}, E_{\max}]} \otimes \mathcal{H}^n|_\Sigma$ on
$\mathbb{R} \times \mathrm{RaySpace}\,n$. -/
abbrev energyRayMeasure {n : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (ξ : Set (EuclideanSpace ℝ (Fin n))) (Emin Emax : ℝ) :
    Measure (ℝ × RaySpace n) :=
  (energyMeasure Emin Emax).prod (rayMeasure Ω ξ)

theorem isFiniteMeasure_energyRayMeasure {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (Emin Emax : ℝ) :
    IsFiniteMeasure (energyRayMeasure Ω ξ Emin Emax) :=
  have := isFiniteMeasure_rayMeasure Ω ξ
  Measure.prod.instIsFiniteMeasure _ _

/-- General polyenergetic expected X-ray intensity:
$\widetilde{\mathscr{I}}(u)(E, x, \theta) = I_0(E) \exp(-(\mathscr{D}(u(\cdot, E)))(x, \theta))$. -/
def expectedIntensityGen {n : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (I₀ : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (Er : ℝ × RaySpace n) : ℝ :=
  I₀ Er.1 * Real.exp (-divXRayRaw Ω (fun z ↦ u z Er.1) Er.2)

theorem expectedIntensityGen_def {n : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (I₀ : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (Er : ℝ × RaySpace n) :
    expectedIntensityGen Ω I₀ u Er =
      I₀ Er.1 * Real.exp (-divXRayRaw Ω (fun z ↦ u z Er.1) Er.2) := by rfl

/-- General polyenergetic CT forward operator:
$\widetilde{\mathscr{F}}(u)(x, \theta) =
  \int_{E_{\min}}^{E_{\max}} \widetilde{\mathscr{I}}(u)(E, x, \theta)\,\mathrm{d}E$. -/
def polyCTForwardGen {n : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (r : RaySpace n) : ℝ :=
  ∫ E, expectedIntensityGen Ω I₀ u (E, r) ∂energyMeasure Emin Emax

theorem polyCTForwardGen_def {n : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (r : RaySpace n) :
    polyCTForwardGen Ω Emin Emax I₀ u r =
      ∫ E, expectedIntensityGen Ω I₀ u (E, r) ∂energyMeasure Emin Emax := by rfl

/-! ### 2. Multi-Material Polyenergetic CT Forward Model and $L^1$ / $L^\infty$ Regularity -/

/-- Space of $N_{\mathrm{mat}}$-component $L^q(\Omega)$ material density fields
$(L^q(\Omega))^{N_{\mathrm{mat}}}$. -/
abbrev MaterialDistributionLp {n : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (q : ℝ≥0∞) (Nmat : ℕ) : Type :=
  Fin Nmat → Lp ℝ q (domainMeasure Ω)

/-- Admissible box constraint $w_i(z) \in [0, 1]$ a.e. on $\Omega$ for each material
$i \in \{1, \dots, N_{\mathrm{mat}}\}$. -/
def IsBoxAdmissible {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {q : ℝ≥0∞}
    (w : MaterialDistributionLp Ω q Nmat) : Prop :=
  ∀ i : Fin Nmat, ∀ᵐ z ∂domainMeasure Ω, 0 ≤ w i z ∧ w i z ≤ 1

theorem isBoxAdmissible_def {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {q : ℝ≥0∞}
    (w : MaterialDistributionLp Ω q Nmat) :
    IsBoxAdmissible w ↔ ∀ i : Fin Nmat, ∀ᵐ z ∂domainMeasure Ω, 0 ≤ w i z ∧ w i z ≤ 1 := by rfl

/-- Nonnegativity constraint $w_i(z) \ge 0$ a.e. on $\Omega$ for each material $i$. -/
def IsNonnegMaterial {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {q : ℝ≥0∞}
    (w : MaterialDistributionLp Ω q Nmat) : Prop :=
  ∀ i : Fin Nmat, ∀ᵐ z ∂domainMeasure Ω, 0 ≤ w i z

theorem isNonnegMaterial_def {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {q : ℝ≥0∞}
    (w : MaterialDistributionLp Ω q Nmat) :
    IsNonnegMaterial w ↔ ∀ i : Fin Nmat, ∀ᵐ z ∂domainMeasure Ω, 0 ≤ w i z := by rfl

theorem IsBoxAdmissible.isNonnegMaterial {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {q : ℝ≥0∞}
    {w : MaterialDistributionLp Ω q Nmat} (hw : IsBoxAdmissible w) :
    IsNonnegMaterial w :=
  fun i ↦ (hw i).mono fun _ hz ↦ hz.1

/-- The real exponential function is $1$-Lipschitz on $(-\infty, 0]$:
$|\exp(-a) - \exp(-b)| \le |a - b|$ for all $a, b \ge 0$. -/
theorem abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have hlip : LipschitzOnWith 1 Real.exp (Set.Iic (0 : ℝ)) := by
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun x _ ↦ Real.differentiableAt_exp) (fun x hx ↦ ?_) (convex_Iic 0)
    rw [Real.deriv_exp, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs,
      Real.abs_exp]
    exact Real.exp_le_one_iff.mpr hx
  have hdist := hlip.dist_le_mul (-a) (neg_nonpos.mpr ha) (-b) (neg_nonpos.mpr hb)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, neg_sub_neg] at hdist
  rwa [abs_sub_comm b a] at hdist

private lemma isNonnegMaterial_sup_zero {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {q : ℝ≥0∞}
    (w : MaterialDistributionLp Ω q Nmat) :
    IsNonnegMaterial (fun i ↦ w i ⊔ 0) := fun i ↦ by
  filter_upwards [Lp.coeFn_sup (w i) 0, Lp.coeFn_zero ℝ q (domainMeasure Ω)] with z hsup h0
  rw [hsup, Pi.sup_apply, h0, Pi.zero_apply]
  exact le_sup_right

private lemma sup_zero_eq_self_of_isNonnegMaterial {n Nmat : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {q : ℝ≥0∞}
    {w : MaterialDistributionLp Ω q Nmat} (hw : IsNonnegMaterial w) (i : Fin Nmat) :
    w i ⊔ 0 = w i := by
  ext1
  filter_upwards [Lp.coeFn_sup (w i) 0, Lp.coeFn_zero ℝ q (domainMeasure Ω), hw i]
    with z hsup h0 hz
  rw [hsup, Pi.sup_apply, h0, Pi.zero_apply, sup_eq_left.mpr hz]

private lemma ae_abs_le_norm_of_lp_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ (∞ : ℝ≥0∞) μ) :
    ∀ᵐ r ∂μ, |f r| ≤ ‖f‖ := by
  filter_upwards [eNorm_ae_le_eLpNormEssSup f μ] with r hr
  rw [Real.eNorm_eq_ofReal_abs, ← eLpNorm_exponent_top (Lp.aestronglyMeasurable f)] at hr
  have hle := ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) hr
  rwa [ENNReal.toReal_ofReal (abs_nonneg _), ← Lp.norm_def] at hle

section MultiMaterial

variable {n Nmat : ℕ} [Fact (2 ≤ n)]
  {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
  {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
  (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
  (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))

/-- Pointwise multi-material expected X-ray intensity:
$\mathscr{I}(\boldsymbol{w})(E, x, \theta) =
  I_0(E) \exp(-\sum_{i=1}^{N_{\mathrm{mat}}} g_i(E) (\mathscr{D} w_i)(x, \theta))$. -/
def expectedIntensityRaw
    (I₀ : ℝ → ℝ) (g : Fin Nmat → ℝ → ℝ) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (w : MaterialDistributionLp Ω q Nmat) (Er : ℝ × RaySpace n) : ℝ :=
  I₀ Er.1 * Real.exp (-∑ i : Fin Nmat, g i Er.1 * divXRay hΩb hdisj q (w i) Er.2)

theorem expectedIntensityRaw_def
    (I₀ : ℝ → ℝ) (g : Fin Nmat → ℝ → ℝ) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (w : MaterialDistributionLp Ω q Nmat) (Er : ℝ × RaySpace n) :
    expectedIntensityRaw hΩb hdisj I₀ g w Er =
      I₀ Er.1 * Real.exp (-∑ i : Fin Nmat, g i Er.1 * divXRay hΩb hdisj q (w i) Er.2) := by
  rfl

/-- Pointwise multi-material polyenergetic CT forward operator:
$\mathscr{F}(\boldsymbol{w})(x, \theta) =
  \int_{E_{\min}}^{E_{\max}} \mathscr{I}(\boldsymbol{w})(E, x, \theta)\,\mathrm{d}E$. -/
def polyCTForwardRaw
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (g : Fin Nmat → ℝ → ℝ) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (w : MaterialDistributionLp Ω q Nmat) (r : RaySpace n) : ℝ :=
  ∫ E, expectedIntensityRaw hΩb hdisj I₀ g w (E, r) ∂energyMeasure Emin Emax

theorem polyCTForwardRaw_def
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (g : Fin Nmat → ℝ → ℝ) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (w : MaterialDistributionLp Ω q Nmat) (r : RaySpace n) :
    polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w r =
      ∫ E, expectedIntensityRaw hΩb hdisj I₀ g w (E, r) ∂energyMeasure Emin Emax := by
  rfl

/-- Multi-material decomposition compatibility: $\mathscr{I}(\boldsymbol{w})$ agrees
$\mathcal{L}^1|_{[E_{\min}, E_{\max}]} \otimes \mathcal{H}^n|_\Sigma$-a.e. with
$\widetilde{\mathscr{I}}(\sum_i g_i w_i)$. -/
theorem expectedIntensityRaw_ae_eq_gen
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (g : Fin Nmat → ℝ → ℝ) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (w : MaterialDistributionLp Ω q Nmat) :
    expectedIntensityRaw hΩb hdisj I₀ g w =ᵐ[energyRayMeasure Ω ξ Emin Emax]
      expectedIntensityGen Ω I₀ (fun z E ↦ ∑ i : Fin Nmat, g i E * w i z) := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  have hae_ray : ∀ᵐ r ∂rayMeasure Ω ξ,
      ∀ i : Fin Nmat, divXRay hΩb hdisj q (w i) r = divXRayRaw Ω (w i) r ∧
        IntegrableOn (w i)
          (halfLine (WithLp.ofLp r).1 (WithLp.ofLp r).2 ∩
            (Ω : Set (EuclideanSpace ℝ (Fin n)))) μHE[1] := by
    rw [eventually_all]
    intro i
    filter_upwards [coeFn_divXRay hΩb hdisj q (w i),
      integrableOn_halfLine_of_memLp hΩb hdisj (Lp.memLp (w i))] with r hcoe hint
    exact ⟨hcoe, hint⟩
  filter_upwards [MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
    hae_ray] with Er hEr
  rw [expectedIntensityRaw_def, expectedIntensityGen_def, divXRayRaw_def]
  congr 1
  refine congrArg Real.exp (congrArg Neg.neg ?_)
  have hsum := integral_sum_finset Finset.univ fun i _ ↦ (hEr i).2.const_mul (g i Er.1)
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(hEr i).1, divXRayRaw_def, integral_const_mul]

/-- Multi-material decomposition compatibility for $\mathscr{F}(\boldsymbol{w})$:
$\mathscr{F}(\boldsymbol{w})$ agrees $\mathcal{H}^n|_\Sigma$-a.e. with
$\widetilde{\mathscr{F}}(\sum_i g_i w_i)$. -/
theorem polyCTForwardRaw_ae_eq_gen
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (g : Fin Nmat → ℝ → ℝ) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (w : MaterialDistributionLp Ω q Nmat) :
    polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w =ᵐ[rayMeasure Ω ξ]
      polyCTForwardGen Ω Emin Emax I₀ (fun z E ↦ ∑ i : Fin Nmat, g i E * w i z) := by
  have hae_ray : ∀ᵐ r ∂rayMeasure Ω ξ,
      ∀ i : Fin Nmat, divXRay hΩb hdisj q (w i) r = divXRayRaw Ω (w i) r ∧
        IntegrableOn (w i)
          (halfLine (WithLp.ofLp r).1 (WithLp.ofLp r).2 ∩
            (Ω : Set (EuclideanSpace ℝ (Fin n)))) μHE[1] := by
    rw [eventually_all]
    intro i
    filter_upwards [coeFn_divXRay hΩb hdisj q (w i),
      integrableOn_halfLine_of_memLp hΩb hdisj (Lp.memLp (w i))] with r hcoe hint
    exact ⟨hcoe, hint⟩
  filter_upwards [hae_ray] with r hr
  dsimp only [polyCTForwardRaw, polyCTForwardGen]
  refine integral_congr_ae (Eventually.of_forall fun E ↦ ?_)
  dsimp only
  rw [expectedIntensityRaw_def, expectedIntensityGen_def, divXRayRaw_def]
  congr 1
  refine congrArg Real.exp (congrArg Neg.neg ?_)
  have hsum := integral_sum_finset Finset.univ fun i _ ↦ (hr i).2.const_mul (g i E)
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(hr i).1, divXRayRaw_def, integral_const_mul]

/-- Almost-everywhere strong measurability of `expectedIntensityRaw` on
$[E_{\min}, E_{\max}] \times \Sigma$. -/
theorem aestronglyMeasurable_expectedIntensityRaw
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat) :
    AEStronglyMeasurable (expectedIntensityRaw hΩb hdisj I₀ g w)
      (energyRayMeasure Ω ξ Emin Emax) := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  have hI₀ : AEStronglyMeasurable (fun Er : ℝ × RaySpace n ↦ I₀ Er.1)
      (energyRayMeasure Ω ξ Emin Emax) :=
    (hI₀_meas.comp measurable_fst).aestronglyMeasurable
  have hsum : AEStronglyMeasurable
      (fun Er : ℝ × RaySpace n ↦ ∑ i : Fin Nmat, g i Er.1 * divXRay hΩb hdisj q (w i) Er.2)
      (energyRayMeasure Ω ξ Emin Emax) := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_
    have hg : AEStronglyMeasurable (fun Er : ℝ × RaySpace n ↦ g i Er.1)
        (energyRayMeasure Ω ξ Emin Emax) :=
      ((hg_meas i).comp measurable_fst).aestronglyMeasurable
    have hD : AEStronglyMeasurable (fun Er : ℝ × RaySpace n ↦ divXRay hΩb hdisj q (w i) Er.2)
        (energyRayMeasure Ω ξ Emin Emax) :=
      (Lp.aestronglyMeasurable (divXRay hΩb hdisj q (w i))).comp_snd
    exact hg.mul hD
  exact hI₀.mul (Real.continuous_exp.comp_aestronglyMeasurable hsum.neg)

/-- Nonnegativity of `expectedIntensityRaw` almost everywhere for any material distribution
whenever $I_0 \ge 0$ a.e. on $[E_{\min}, E_{\max}]$. -/
theorem expectedIntensityRaw_nonneg_ae
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (g : Fin Nmat → ℝ → ℝ) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (w : MaterialDistributionLp Ω q Nmat) :
    ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax, 0 ≤ expectedIntensityRaw hΩb hdisj I₀ g w Er := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  filter_upwards [MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
    hI₀_nonneg] with Er hE
  exact mul_nonneg hE (Real.exp_pos _).le

/-- Nonnegativity of `polyCTForwardRaw` for any material distribution whenever $I_0 \ge 0$ a.e.
on $[E_{\min}, E_{\max}]$. -/
theorem polyCTForwardRaw_nonneg
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (g : Fin Nmat → ℝ → ℝ) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (w : MaterialDistributionLp Ω q Nmat) (r : RaySpace n) :
    0 ≤ polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w r :=
  integral_nonneg_of_ae (hI₀_nonneg.mono fun _ hE ↦ mul_nonneg hE (Real.exp_pos _).le)

private lemma ae_divXRay_nonneg_of_isNonnegMaterial
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {w : MaterialDistributionLp Ω q Nmat}
    (hw : IsNonnegMaterial w) :
    ∀ᵐ r ∂rayMeasure Ω ξ, ∀ i : Fin Nmat, 0 ≤ divXRay hΩb hdisj q (w i) r :=
  eventually_all.mpr fun i ↦ divXRay_nonneg hΩb hdisj (w i) (hw i)

/-- Pointwise bounds $0 \le \mathscr{I}(\boldsymbol{w})(E, r) \le I_0(E)$ a.e. for nonnegative
material distributions $\boldsymbol{w} \ge 0$. -/
theorem expectedIntensityRaw_bounds_ae
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (g : Fin Nmat → ℝ → ℝ) (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {w : MaterialDistributionLp Ω q Nmat} (hw : IsNonnegMaterial w) :
    ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax,
      0 ≤ expectedIntensityRaw hΩb hdisj I₀ g w Er ∧
        expectedIntensityRaw hΩb hdisj I₀ g w Er ≤ I₀ Er.1 := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  have haeI₀ : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax, 0 ≤ I₀ Er.1 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hI₀_nonneg
  have haeg : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax, ∀ i : Fin Nmat, 0 ≤ g i Er.1 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (eventually_all.mpr hg_nonneg)
  have haeR : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax,
      ∀ i : Fin Nmat, 0 ≤ divXRay hΩb hdisj q (w i) Er.2 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (ae_divXRay_nonneg_of_isNonnegMaterial hΩb hdisj hw)
  filter_upwards [haeI₀, haeg, haeR] with Er hI₀_nn hg_nn hDw
  have hsum_nn : 0 ≤ ∑ i : Fin Nmat, g i Er.1 * divXRay hΩb hdisj q (w i) Er.2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hg_nn i) (hDw i)
  refine ⟨mul_nonneg hI₀_nn (Real.exp_pos _).le, ?_⟩
  calc
    I₀ Er.1 * Real.exp (-∑ i : Fin Nmat, g i Er.1 * divXRay hΩb hdisj q (w i) Er.2)
      ≤ I₀ Er.1 * 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hsum_nn)) hI₀_nn
    _ = I₀ Er.1 := mul_one _

/-- For $\boldsymbol{w} \ge 0$, $\mathscr{I}(\boldsymbol{w}) \in L^1([E_{\min}, E_{\max}] \times
\Sigma)$. -/
theorem memLp_one_expectedIntensityRaw
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {w : MaterialDistributionLp Ω q Nmat} (hw : IsNonnegMaterial w) :
    MemLp (expectedIntensityRaw hΩb hdisj I₀ g w) 1 (energyRayMeasure Ω ξ Emin Emax) := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  refine memLp_one_iff_integrable.mpr ?_
  have hdom_int : Integrable (fun Er : ℝ × RaySpace n ↦ I₀ Er.1)
      (energyRayMeasure Ω ξ Emin Emax) :=
    hI₀_int.comp_fst (rayMeasure Ω ξ)
  refine hdom_int.mono (aestronglyMeasurable_expectedIntensityRaw hΩb hdisj Emin Emax I₀
    hI₀_meas g hg_meas w) ?_
  filter_upwards [expectedIntensityRaw_bounds_ae hΩb hdisj Emin Emax I₀ hI₀_nonneg g
    hg_nonneg hw] with Er hbd
  rw [Real.norm_of_nonneg hbd.1, Real.norm_of_nonneg (hbd.1.trans hbd.2)]
  exact hbd.2

/-- Pointwise bounds $0 \le \mathscr{F}(\boldsymbol{w})(r) \le \int_{E_{\min}}^{E_{\max}} I_0(E)\,
\mathrm{d}E$ a.e. on $\Sigma$ for $\boldsymbol{w} \ge 0$. -/
theorem polyCTForwardRaw_bounds_ae
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {w : MaterialDistributionLp Ω q Nmat} (hw : IsNonnegMaterial w) :
    ∀ᵐ r ∂rayMeasure Ω ξ,
      0 ≤ polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w r ∧
        polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w r ≤ ∫ E, I₀ E ∂energyMeasure Emin Emax := by
  filter_upwards [ae_divXRay_nonneg_of_isNonnegMaterial hΩb hdisj hw] with r hDw
  have hae_bd : ∀ᵐ E ∂energyMeasure Emin Emax,
      0 ≤ expectedIntensityRaw hΩb hdisj I₀ g w (E, r) ∧
        expectedIntensityRaw hΩb hdisj I₀ g w (E, r) ≤ I₀ E := by
    filter_upwards [hI₀_nonneg, eventually_all.mpr hg_nonneg] with E hI₀_nn hg_nn
    have hsum_nn : 0 ≤ ∑ i : Fin Nmat, g i E * divXRay hΩb hdisj q (w i) r :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hg_nn i) (hDw i)
    refine ⟨mul_nonneg hI₀_nn (Real.exp_pos _).le, ?_⟩
    exact (mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hsum_nn)) hI₀_nn).trans_eq (mul_one _)
  have hsum_meas : Measurable fun E : ℝ ↦
      ∑ i : Fin Nmat, g i E * divXRay hΩb hdisj q (w i) r :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (hg_meas i).mul measurable_const
  have hmeas_E : Measurable fun E : ℝ ↦ expectedIntensityRaw hΩb hdisj I₀ g w (E, r) :=
    hI₀_meas.mul (Real.continuous_exp.measurable.comp hsum_meas.neg)
  have hint_E : Integrable (fun E : ℝ ↦ expectedIntensityRaw hΩb hdisj I₀ g w (E, r))
      (energyMeasure Emin Emax) := by
    refine hI₀_int.mono hmeas_E.aestronglyMeasurable ?_
    filter_upwards [hae_bd] with E hbd
    rw [Real.norm_of_nonneg hbd.1, Real.norm_of_nonneg (hbd.1.trans hbd.2)]
    exact hbd.2
  exact ⟨integral_nonneg_of_ae (hae_bd.mono fun _ h ↦ h.1),
    integral_mono_ae hint_E hI₀_int (hae_bd.mono fun _ h ↦ h.2)⟩

/-- For $\boldsymbol{w} \ge 0$, $\mathscr{F}(\boldsymbol{w}) \in L^\infty(\Sigma)$. -/
theorem memLp_top_polyCTForwardRaw
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {w : MaterialDistributionLp Ω q Nmat} (hw : IsNonnegMaterial w) :
    MemLp (polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w) (∞ : ℝ≥0∞) (rayMeasure Ω ξ) := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  have haesm : AEStronglyMeasurable (polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w)
      (rayMeasure Ω ξ) := by
    have haesm_prod : AEStronglyMeasurable
        (fun rE : RaySpace n × ℝ ↦ expectedIntensityRaw hΩb hdisj I₀ g w (rE.2, rE.1))
        ((rayMeasure Ω ξ).prod (energyMeasure Emin Emax)) :=
      (aestronglyMeasurable_expectedIntensityRaw hΩb hdisj Emin Emax I₀ hI₀_meas g
        hg_meas w).comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
    exact haesm_prod.integral_prod_right'
  refine memLp_top_of_bound haesm (∫ E, I₀ E ∂energyMeasure Emin Emax) ?_
  filter_upwards [polyCTForwardRaw_bounds_ae hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int
    g hg_meas hg_nonneg hw] with r hbd
  rw [Real.norm_of_nonneg hbd.1]
  exact hbd.2

/-- For $\boldsymbol{w} \ge 0$ and any $1 \le p \le \infty$,
$\mathscr{F}(\boldsymbol{w}) \in L^p(\Sigma)$. -/
theorem memLp_polyCTForwardRaw
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (p : ℝ≥0∞)
    {w : MaterialDistributionLp Ω q Nmat} (hw : IsNonnegMaterial w) :
    MemLp (polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w) p (rayMeasure Ω ξ) := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  exact (memLp_top_polyCTForwardRaw hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
    hg_meas hg_nonneg hw).mono_exponent le_top

/-- For $u \in L^\infty(\Omega)$, $|(\mathscr{D} u)(r)| \le \mathrm{diam}(\Omega)
\|u\|_{L^\infty(\Omega)}$ almost everywhere on $\Sigma$. -/
theorem ae_abs_divXRay_top_le_diam_mul_norm (u : Lp ℝ ⊤ (domainMeasure Ω)) :
    ∀ᵐ r ∂rayMeasure Ω ξ,
      |divXRay hΩb hdisj ⊤ u r| ≤
        Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) * ‖u‖ := by
  filter_upwards [ae_abs_le_norm_of_lp_top (divXRay hΩb hdisj ⊤ u)] with r hr
  exact hr.trans ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_divXRay_top_le_diam hΩb hdisj) (norm_nonneg u)))

/-- **Unclamped $L^1([E_{\min}, E_{\max}] \times \Sigma)$ integrability of
$\mathscr{I}(\boldsymbol{w})$ for arbitrary
$\boldsymbol{w} \in (L^\infty(\Omega))^{N_{\mathrm{mat}}}$** (without requiring
$\boldsymbol{w} \ge 0$). -/
theorem integrable_expectedIntensityRaw_of_top
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, |g i E| ≤ C)
    (w : MaterialDistributionLp Ω ⊤ Nmat) :
    Integrable (expectedIntensityRaw hΩb hdisj I₀ g (q := ⊤) w)
      (energyRayMeasure Ω ξ Emin Emax) := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  let C : Fin Nmat → ℝ := fun i ↦ max (hg_bdd i).choose 0
  let M : ℝ :=
    Real.exp (∑ i : Fin Nmat, C i * (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) * ‖w i‖))
  have haeg : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax, ∀ i : Fin Nmat, |g i Er.1| ≤ C i :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (eventually_all.mpr fun i ↦ (hg_bdd i).choose_spec.mono fun _ h ↦
        h.trans (le_max_left _ _))
  have haeD : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax,
      ∀ i : Fin Nmat, |divXRay hΩb hdisj ⊤ (w i) Er.2| ≤
        Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) * ‖w i‖ :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (eventually_all.mpr fun i ↦ ae_abs_divXRay_top_le_diam_mul_norm hΩb hdisj (w i))
  have hdom : Integrable (fun Er : ℝ × RaySpace n ↦ ‖I₀ Er.1‖ * M)
      (energyRayMeasure Ω ξ Emin Emax) :=
    (hI₀_int.norm.mul_const M).comp_fst (rayMeasure Ω ξ)
  refine hdom.mono' (aestronglyMeasurable_expectedIntensityRaw hΩb hdisj Emin Emax I₀ hI₀_meas
    g hg_meas w) ?_
  filter_upwards [haeg, haeD] with Er hgE hDr
  rw [expectedIntensityRaw_def, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  calc
    -∑ i : Fin Nmat, g i Er.1 * divXRay hΩb hdisj ⊤ (w i) Er.2
      ≤ |∑ i : Fin Nmat, g i Er.1 * divXRay hΩb hdisj ⊤ (w i) Er.2| := neg_le_abs _
    _ ≤ ∑ i : Fin Nmat, |g i Er.1 * divXRay hΩb hdisj ⊤ (w i) Er.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin Nmat, C i * (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) * ‖w i‖) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul (hgE i) (hDr i) (abs_nonneg _) (le_max_right _ _)

/-- **Unclamped $L^\infty(\Sigma)$ regularity of $\mathscr{F}(\boldsymbol{w})$ for arbitrary
$\boldsymbol{w} \in (L^\infty(\Omega))^{N_{\mathrm{mat}}}$** (without requiring
$\boldsymbol{w} \ge 0$). -/
theorem memLp_top_polyCTForwardRaw_of_top
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, |g i E| ≤ C)
    (w : MaterialDistributionLp Ω ⊤ Nmat) :
    MemLp (polyCTForwardRaw hΩb hdisj Emin Emax I₀ g (q := ⊤) w) ⊤ (rayMeasure Ω ξ) := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  let C : Fin Nmat → ℝ := fun i ↦ max (hg_bdd i).choose 0
  let M : ℝ :=
    Real.exp (∑ i : Fin Nmat, C i * (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) * ‖w i‖))
  have haesm : AEStronglyMeasurable
      (polyCTForwardRaw hΩb hdisj Emin Emax I₀ g (q := ⊤) w) (rayMeasure Ω ξ) := by
    have haesm_prod : AEStronglyMeasurable
        (fun rE : RaySpace n × ℝ ↦ expectedIntensityRaw hΩb hdisj I₀ g (q := ⊤) w (rE.2, rE.1))
        ((rayMeasure Ω ξ).prod (energyMeasure Emin Emax)) :=
      (aestronglyMeasurable_expectedIntensityRaw hΩb hdisj Emin Emax I₀ hI₀_meas g
        hg_meas w).comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
    exact haesm_prod.integral_prod_right'
  refine memLp_top_of_bound haesm (∫ E, ‖I₀ E‖ * M ∂energyMeasure Emin Emax) ?_
  have haeg : ∀ᵐ E ∂energyMeasure Emin Emax, ∀ i : Fin Nmat, |g i E| ≤ C i :=
    eventually_all.mpr fun i ↦ (hg_bdd i).choose_spec.mono fun _ h ↦ h.trans (le_max_left _ _)
  filter_upwards [eventually_all.mpr fun i ↦
    ae_abs_divXRay_top_le_diam_mul_norm hΩb hdisj (w i)] with r hDr
  have hae_le : ∀ᵐ E ∂energyMeasure Emin Emax,
      ‖expectedIntensityRaw hΩb hdisj I₀ g (q := ⊤) w (E, r)‖ ≤ ‖I₀ E‖ * M := by
    filter_upwards [haeg] with E hgE
    rw [expectedIntensityRaw_def, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    calc
      -∑ i : Fin Nmat, g i E * divXRay hΩb hdisj ⊤ (w i) r
        ≤ |∑ i : Fin Nmat, g i E * divXRay hΩb hdisj ⊤ (w i) r| := neg_le_abs _
      _ ≤ ∑ i : Fin Nmat, |g i E * divXRay hΩb hdisj ⊤ (w i) r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin Nmat, C i * (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) * ‖w i‖) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (hgE i) (hDr i) (abs_nonneg _) (le_max_right _ _)
  have hsum_meas : Measurable fun E : ℝ ↦
      ∑ i : Fin Nmat, g i E * divXRay hΩb hdisj ⊤ (w i) r :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (hg_meas i).mul measurable_const
  have hmeas_E : Measurable fun E : ℝ ↦
      expectedIntensityRaw hΩb hdisj I₀ g (q := ⊤) w (E, r) :=
    hI₀_meas.mul (Real.continuous_exp.measurable.comp hsum_meas.neg)
  have hint_E : Integrable (fun E : ℝ ↦
      ‖expectedIntensityRaw hΩb hdisj I₀ g (q := ⊤) w (E, r)‖)
      (energyMeasure Emin Emax) :=
    (hI₀_int.norm.mul_const M).mono' hmeas_E.norm.aestronglyMeasurable
      (hae_le.mono fun _ h ↦ by rwa [Real.norm_of_nonneg (norm_nonneg _)])
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_ae hint_E (hI₀_int.norm.mul_const M) hae_le)

/-- Multi-material expected X-ray intensity operator $\mathscr{I}(\boldsymbol{w}) \in
L^1([E_{\min}, E_{\max}] \times \Sigma)$ (extended outside the nonnegative cone by clamping
negative components to $0$ so it is globally well-defined on $(L^q(\Omega))^{N_{\mathrm{mat}}}$
and agrees with `expectedIntensityRaw` on all $\boldsymbol{w} \ge 0$). -/
def expectedIntensity
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat) :
    Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax) :=
  (memLp_one_expectedIntensityRaw hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
    hg_meas hg_nonneg (isNonnegMaterial_sup_zero w)).toLp
    (expectedIntensityRaw hΩb hdisj I₀ g (fun i ↦ w i ⊔ 0))

/-- Multi-material polyenergetic CT forward operator $\mathscr{F}(\boldsymbol{w}) \in L^p(\Sigma)$
for $1 \le p \le \infty$. -/
def polyCTForward
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (p : ℝ≥0∞) (w : MaterialDistributionLp Ω q Nmat) :
    Lp ℝ p (rayMeasure Ω ξ) :=
  (memLp_polyCTForwardRaw hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
    hg_nonneg p (isNonnegMaterial_sup_zero w)).toLp
    (polyCTForwardRaw hΩb hdisj Emin Emax I₀ g (fun i ↦ w i ⊔ 0))

/-- Specialization $\mathscr{F}(\boldsymbol{w}) \in L^\infty(\Sigma)$. -/
abbrev polyCTForwardTop
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat) :
    Lp ℝ (∞ : ℝ≥0∞) (rayMeasure Ω ξ) :=
  polyCTForward hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas hg_nonneg
    (∞ : ℝ≥0∞) w

theorem coeFn_expectedIntensity_of_nonneg
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {w : MaterialDistributionLp Ω q Nmat} (hw : IsNonnegMaterial w) :
    expectedIntensity hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas hg_nonneg w
      =ᵐ[energyRayMeasure Ω ξ Emin Emax] expectedIntensityRaw hΩb hdisj I₀ g w := by
  have heq : (fun i ↦ w i ⊔ 0) = w := funext (sup_zero_eq_self_of_isNonnegMaterial hw)
  have h1 := MemLp.coeFn_toLp (memLp_one_expectedIntensityRaw hΩb hdisj Emin Emax I₀ hI₀_meas
    hI₀_nonneg hI₀_int g hg_meas hg_nonneg (isNonnegMaterial_sup_zero w))
  exact h1.trans (EventuallyEq.of_eq (congrArg (expectedIntensityRaw hΩb hdisj I₀ g) heq))

theorem coeFn_polyCTForward_of_nonneg
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (p : ℝ≥0∞)
    {w : MaterialDistributionLp Ω q Nmat} (hw : IsNonnegMaterial w) :
    polyCTForward hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas hg_nonneg p w
      =ᵐ[rayMeasure Ω ξ] polyCTForwardRaw hΩb hdisj Emin Emax I₀ g w := by
  have heq : (fun i ↦ w i ⊔ 0) = w := funext (sup_zero_eq_self_of_isNonnegMaterial hw)
  have h1 := MemLp.coeFn_toLp (memLp_polyCTForwardRaw hΩb hdisj Emin Emax I₀ hI₀_meas
    hI₀_nonneg hI₀_int g hg_meas hg_nonneg p (isNonnegMaterial_sup_zero w))
  exact h1.trans (EventuallyEq.of_eq (congrArg (polyCTForwardRaw hΩb hdisj Emin Emax I₀ g) heq))

/-- Pointwise Lipschitz bound on $\mathscr{I}$: for $\boldsymbol{w}, \tilde{\boldsymbol{w}} \ge 0$,
$|\mathscr{I}(\boldsymbol{w}) - \mathscr{I}(\tilde{\boldsymbol{w}})| \le
  I_0(E) g_{\max} \sum_{i=1}^{N_{\mathrm{mat}}} |\mathscr{D} w_i - \mathscr{D} \tilde{w}_i|$
almost everywhere on $[E_{\min}, E_{\max}] \times \Sigma$. -/
theorem abs_expectedIntensityRaw_sub_le_ae
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (g : Fin Nmat → ℝ → ℝ) (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    (gBound : ℝ) (hgBound : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, g i E ≤ gBound)
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {w w' : MaterialDistributionLp Ω q Nmat}
    (hw : IsNonnegMaterial w) (hw' : IsNonnegMaterial w') :
    ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax,
      |expectedIntensityRaw hΩb hdisj I₀ g w Er - expectedIntensityRaw hΩb hdisj I₀ g w' Er| ≤
        (I₀ Er.1 * gBound) *
          ∑ i : Fin Nmat, |divXRay hΩb hdisj q (w i) Er.2 - divXRay hΩb hdisj q (w' i) Er.2| := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  have haeI₀ : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax, 0 ≤ I₀ Er.1 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hI₀_nonneg
  have haeg_nn : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax, ∀ i : Fin Nmat, 0 ≤ g i Er.1 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (eventually_all.mpr hg_nonneg)
  have haeg_le : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax, ∀ i : Fin Nmat, g i Er.1 ≤ gBound :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (eventually_all.mpr hgBound)
  have haeR1 : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax,
      ∀ i : Fin Nmat, 0 ≤ divXRay hΩb hdisj q (w i) Er.2 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (ae_divXRay_nonneg_of_isNonnegMaterial hΩb hdisj hw)
  have haeR2 : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax,
      ∀ i : Fin Nmat, 0 ≤ divXRay hΩb hdisj q (w' i) Er.2 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (ae_divXRay_nonneg_of_isNonnegMaterial hΩb hdisj hw')
  filter_upwards [haeI₀, haeg_nn, haeg_le, haeR1, haeR2] with Er hI₀_nn hg_nn hg_le hDw hDw'
  have hs1 : 0 ≤ ∑ i : Fin Nmat, g i Er.1 * divXRay hΩb hdisj q (w i) Er.2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hg_nn i) (hDw i)
  have hs2 : 0 ≤ ∑ i : Fin Nmat, g i Er.1 * divXRay hΩb hdisj q (w' i) Er.2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hg_nn i) (hDw' i)
  dsimp only [expectedIntensityRaw]
  rw [← mul_sub, abs_mul, abs_of_nonneg hI₀_nn, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hI₀_nn
  calc
    |Real.exp (-∑ i : Fin Nmat, g i Er.1 * divXRay hΩb hdisj q (w i) Er.2) -
        Real.exp (-∑ i : Fin Nmat, g i Er.1 * divXRay hΩb hdisj q (w' i) Er.2)|
      ≤ |(∑ i : Fin Nmat, g i Er.1 * divXRay hΩb hdisj q (w i) Er.2) -
          ∑ i : Fin Nmat, g i Er.1 * divXRay hΩb hdisj q (w' i) Er.2| :=
        abs_exp_neg_sub_exp_neg_le hs1 hs2
    _ = |∑ i : Fin Nmat, g i Er.1 *
          (divXRay hΩb hdisj q (w i) Er.2 - divXRay hΩb hdisj q (w' i) Er.2)| := by
        rw [← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i : Fin Nmat, |g i Er.1 *
          (divXRay hΩb hdisj q (w i) Er.2 - divXRay hΩb hdisj q (w' i) Er.2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin Nmat, gBound *
          |divXRay hΩb hdisj q (w i) Er.2 - divXRay hΩb hdisj q (w' i) Er.2| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hg_nn i)]
        exact mul_le_mul_of_nonneg_right (hg_le i) (abs_nonneg _)
    _ = gBound * ∑ i : Fin Nmat,
          |divXRay hΩb hdisj q (w i) Er.2 - divXRay hΩb hdisj q (w' i) Er.2| := by
        rw [Finset.mul_sum]

/-- **$L^1$ Lipschitz estimate for $\mathscr{I}$**:
for $\boldsymbol{w}, \tilde{\boldsymbol{w}} \in L^1(\Omega)^{N_{\mathrm{mat}}}$ with
$\boldsymbol{w}, \tilde{\boldsymbol{w}} \ge 0$ a.e.,
$\|\mathscr{I}(\boldsymbol{w}) - \mathscr{I}(\tilde{\boldsymbol{w}})\|_{L^1([E_{\min},E_{\max}]
  \times \Sigma)} \le (\int_{E_{\min}}^{E_{\max}} I_0\,\mathrm{d}E) g_{\max} \|\mathscr{D}\|_{1,1}
  \sum_{i=1}^{N_{\mathrm{mat}}} \|w_i - \tilde{w}_i\|_{L^1(\Omega)}$. -/
theorem lipschitz_expectedIntensity_L1
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    (gBound : ℝ) (hgBound : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, g i E ≤ gBound)
    {w w' : MaterialDistributionLp Ω 1 Nmat}
    (hw : IsNonnegMaterial w) (hw' : IsNonnegMaterial w') :
    ‖expectedIntensity hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas hg_nonneg w -
      expectedIntensity hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas hg_nonneg w'‖
      ≤ (∫ E, I₀ E ∂energyMeasure Emin Emax) * gBound * ‖divXRay hΩb hdisj 1‖ *
          ∑ i : Fin Nmat, ‖w i - w' i‖ := by
  rcases Nat.eq_zero_or_pos Nmat with rfl | hNmat
  · simp [Subsingleton.elim w w']
  let i₀ : Fin Nmat := ⟨0, hNmat⟩
  have := isFiniteMeasure_rayMeasure Ω ξ
  rw [L1.norm_eq_integral_norm]
  have hterm_int : ∀ i ∈ (Finset.univ : Finset (Fin Nmat)),
      Integrable (fun r : RaySpace n ↦
        |divXRay hΩb hdisj 1 (w i) r - divXRay hΩb hdisj 1 (w' i) r|)
        (rayMeasure Ω ξ) := fun i _ ↦
    ((memLp_one_iff_integrable.mp (Lp.memLp (divXRay hΩb hdisj 1 (w i)))).sub
      (memLp_one_iff_integrable.mp (Lp.memLp (divXRay hΩb hdisj 1 (w' i))))).abs
  have hsum_int : Integrable (fun r : RaySpace n ↦
      ∑ i : Fin Nmat, |divXRay hΩb hdisj 1 (w i) r - divXRay hΩb hdisj 1 (w' i) r|)
      (rayMeasure Ω ξ) := integrable_sum_finset _ hterm_int
  have hrhs_int : Integrable (fun Er : ℝ × RaySpace n ↦
      (I₀ Er.1 * gBound) *
        ∑ i : Fin Nmat, |divXRay hΩb hdisj 1 (w i) Er.2 - divXRay hΩb hdisj 1 (w' i) Er.2|)
      (energyRayMeasure Ω ξ Emin Emax) :=
    (hI₀_int.mul_const gBound).mul_prod hsum_int
  let Iw := expectedIntensity hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
    hg_nonneg w
  let Iw' := expectedIntensity hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
    hg_nonneg w'
  have hlhs_int : Integrable (fun Er : ℝ × RaySpace n ↦ ‖(Iw - Iw') Er‖)
      (energyRayMeasure Ω ξ Emin Emax) :=
    (memLp_one_iff_integrable.mp (Lp.memLp (Iw - Iw'))).norm
  have hae_le : ∀ᵐ Er ∂energyRayMeasure Ω ξ Emin Emax,
      ‖(Iw - Iw') Er‖ ≤
        (I₀ Er.1 * gBound) *
          ∑ i : Fin Nmat, |divXRay hΩb hdisj 1 (w i) Er.2 - divXRay hΩb hdisj 1 (w' i) Er.2| := by
    filter_upwards [Lp.coeFn_sub Iw Iw',
      coeFn_expectedIntensity_of_nonneg hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
        hg_meas hg_nonneg hw,
      coeFn_expectedIntensity_of_nonneg hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
        hg_meas hg_nonneg hw',
      abs_expectedIntensityRaw_sub_le_ae hΩb hdisj Emin Emax I₀ hI₀_nonneg g hg_nonneg gBound
        hgBound hw hw'] with Er hsub hc1 hc2 hbd
    rw [hsub, Pi.sub_apply, hc1, hc2, Real.norm_eq_abs]
    exact hbd
  have hIg_nn : 0 ≤ (∫ E, I₀ E ∂energyMeasure Emin Emax) * gBound := by
    have hI₀_int_nn : 0 ≤ ∫ E, I₀ E ∂energyMeasure Emin Emax := integral_nonneg_of_ae hI₀_nonneg
    rcases eq_or_lt_of_le hI₀_int_nn with h0 | hpos
    · rw [← h0, zero_mul]
    · have hμ_ne : energyMeasure Emin Emax ≠ 0 := by
        intro hμ0; rw [hμ0, integral_zero_measure] at hpos; exact lt_irrefl 0 hpos
      have : (ae (energyMeasure Emin Emax)).NeBot := ae_neBot.mpr hμ_ne
      obtain ⟨_, hE1, hE2⟩ := ((hg_nonneg i₀).and (hgBound i₀)).exists
      exact mul_nonneg hI₀_int_nn (hE1.trans hE2)
  calc
    ∫ Er, ‖(Iw - Iw') Er‖ ∂energyRayMeasure Ω ξ Emin Emax
      ≤ ∫ Er, (I₀ Er.1 * gBound) *
            ∑ i : Fin Nmat, |divXRay hΩb hdisj 1 (w i) Er.2 - divXRay hΩb hdisj 1 (w' i) Er.2|
          ∂energyRayMeasure Ω ξ Emin Emax :=
        integral_mono_ae hlhs_int hrhs_int hae_le
    _ = (∫ E, I₀ E * gBound ∂energyMeasure Emin Emax) *
          ∫ r, ∑ i : Fin Nmat,
            |divXRay hΩb hdisj 1 (w i) r - divXRay hΩb hdisj 1 (w' i) r| ∂rayMeasure Ω ξ := by
        simpa only [smul_eq_mul] using integral_prod_smul (μ := energyMeasure Emin Emax)
          (ν := rayMeasure Ω ξ) (fun E : ℝ ↦ I₀ E * gBound)
          (fun r : RaySpace n ↦ ∑ i : Fin Nmat,
            |divXRay hΩb hdisj 1 (w i) r - divXRay hΩb hdisj 1 (w' i) r|)
    _ = ((∫ E, I₀ E ∂energyMeasure Emin Emax) * gBound) *
          ∑ i : Fin Nmat,
            ∫ r, |divXRay hΩb hdisj 1 (w i) r - divXRay hΩb hdisj 1 (w' i) r| ∂rayMeasure Ω ξ := by
        rw [integral_mul_const, integral_sum_finset _ hterm_int]
    _ = ((∫ E, I₀ E ∂energyMeasure Emin Emax) * gBound) *
          ∑ i : Fin Nmat, ‖divXRay hΩb hdisj 1 (w i - w' i)‖ := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_sub, L1.norm_eq_integral_norm]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (divXRay hΩb hdisj 1 (w i)) (divXRay hΩb hdisj 1 (w' i))]
          with r hsub
        rw [hsub, Pi.sub_apply, Real.norm_eq_abs]
    _ ≤ ((∫ E, I₀ E ∂energyMeasure Emin Emax) * gBound) *
          ∑ i : Fin Nmat, ‖divXRay hΩb hdisj 1‖ * ‖w i - w' i‖ :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ ContinuousLinearMap.le_opNorm _ _) hIg_nn
    _ = (∫ E, I₀ E ∂energyMeasure Emin Emax) * gBound * ‖divXRay hΩb hdisj 1‖ *
          ∑ i : Fin Nmat, ‖w i - w' i‖ := by
        rw [← Finset.mul_sum]; ring

/-- **$L^1$ contraction from $\mathscr{I}$ to $\mathscr{F}$**:
for $\boldsymbol{w}, \tilde{\boldsymbol{w}} \in L^1(\Omega)^{N_{\mathrm{mat}}}$ with
$\boldsymbol{w}, \tilde{\boldsymbol{w}} \ge 0$ a.e.,
$\|\mathscr{F}(\boldsymbol{w}) - \mathscr{F}(\tilde{\boldsymbol{w}})\|_{L^1(\Sigma)} \le
  \|\mathscr{I}(\boldsymbol{w}) -
    \mathscr{I}(\tilde{\boldsymbol{w}})\|_{L^1([E_{\min},E_{\max}] \times \Sigma)}$. -/
theorem norm_polyCTForward_sub_le_expectedIntensity
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    {w w' : MaterialDistributionLp Ω 1 Nmat}
    (hw : IsNonnegMaterial w) (hw' : IsNonnegMaterial w') :
    ‖polyCTForward hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas hg_nonneg 1 w -
      polyCTForward hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas hg_nonneg 1 w'‖ ≤
      ‖expectedIntensity hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas hg_nonneg w -
        expectedIntensity hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
          hg_nonneg w'‖ := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
  have hintI1 : Integrable (expectedIntensityRaw hΩb hdisj I₀ g w)
      (energyRayMeasure Ω ξ Emin Emax) :=
    memLp_one_iff_integrable.mp (memLp_one_expectedIntensityRaw hΩb hdisj Emin Emax I₀ hI₀_meas
      hI₀_nonneg hI₀_int g hg_meas hg_nonneg hw)
  have hintI2 : Integrable (expectedIntensityRaw hΩb hdisj I₀ g w')
      (energyRayMeasure Ω ξ Emin Emax) :=
    memLp_one_iff_integrable.mp (memLp_one_expectedIntensityRaw hΩb hdisj Emin Emax I₀ hI₀_meas
      hI₀_nonneg hI₀_int g hg_meas hg_nonneg hw')
  have hint_diff : Integrable
      (fun Er : ℝ × RaySpace n ↦
        expectedIntensityRaw hΩb hdisj I₀ g w Er - expectedIntensityRaw hΩb hdisj I₀ g w' Er)
      (energyRayMeasure Ω ξ Emin Emax) := hintI1.sub hintI2
  let Iw := expectedIntensity hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
    hg_nonneg w
  let Iw' := expectedIntensity hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
    hg_nonneg w'
  let Fw := polyCTForward hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
    hg_nonneg 1 w
  let Fw' := polyCTForward hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
    hg_nonneg 1 w'
  have hrhs_eq :
      ∫ Er, ‖(Iw - Iw') Er‖ ∂energyRayMeasure Ω ξ Emin Emax =
        ∫ r, ∫ E, ‖expectedIntensityRaw hΩb hdisj I₀ g w (E, r) -
          expectedIntensityRaw hΩb hdisj I₀ g w' (E, r)‖
          ∂energyMeasure Emin Emax ∂rayMeasure Ω ξ := by
    have hcongr :
        ∫ Er, ‖(Iw - Iw') Er‖ ∂energyRayMeasure Ω ξ Emin Emax =
          ∫ Er, ‖expectedIntensityRaw hΩb hdisj I₀ g w Er -
            expectedIntensityRaw hΩb hdisj I₀ g w' Er‖
            ∂energyRayMeasure Ω ξ Emin Emax := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub Iw Iw',
        coeFn_expectedIntensity_of_nonneg hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
          hg_meas hg_nonneg hw,
        coeFn_expectedIntensity_of_nonneg hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
          hg_meas hg_nonneg hw'] with Er hsub hc1 hc2
      rw [hsub, Pi.sub_apply, hc1, hc2]
    rw [hcongr]
    exact integral_prod_symm _ hint_diff.norm
  rw [hrhs_eq]
  have hlhs_int : Integrable (fun r : RaySpace n ↦ ‖(Fw - Fw') r‖) (rayMeasure Ω ξ) :=
    (memLp_one_iff_integrable.mp (Lp.memLp (Fw - Fw'))).norm
  have hrhs_int : Integrable
      (fun r : RaySpace n ↦ ∫ E,
        ‖expectedIntensityRaw hΩb hdisj I₀ g w (E, r) -
          expectedIntensityRaw hΩb hdisj I₀ g w' (E, r)‖
        ∂energyMeasure Emin Emax) (rayMeasure Ω ξ) :=
    hint_diff.integral_norm_prod_right
  refine integral_mono_ae hlhs_int hrhs_int ?_
  filter_upwards [Lp.coeFn_sub Fw Fw',
    coeFn_polyCTForward_of_nonneg hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
      hg_nonneg 1 hw,
    coeFn_polyCTForward_of_nonneg hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas
      hg_nonneg 1 hw',
    hintI1.prod_left_ae, hintI2.prod_left_ae] with r hsub hc1 hc2 hi1 hi2
  rw [hsub, Pi.sub_apply, hc1, hc2, polyCTForwardRaw_def, polyCTForwardRaw_def,
    ← integral_sub hi1 hi2]
  exact norm_integral_le_integral_norm _

/-- **$L^1$ Lipschitz estimate for $\mathscr{F}$**:
for $\boldsymbol{w}, \tilde{\boldsymbol{w}} \in L^1(\Omega)^{N_{\mathrm{mat}}}$ with
$\boldsymbol{w}, \tilde{\boldsymbol{w}} \ge 0$ a.e.,
$\|\mathscr{F}(\boldsymbol{w}) - \mathscr{F}(\tilde{\boldsymbol{w}})\|_{L^1(\Sigma)} \le
  (\int_{E_{\min}}^{E_{\max}} I_0\,\mathrm{d}E) g_{\max} \|\mathscr{D}\|_{1,1}
  \sum_{i=1}^{N_{\mathrm{mat}}} \|w_i - \tilde{w}_i\|_{L^1(\Omega)}$. -/
theorem lipschitz_polyCTForward_L1
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    (gBound : ℝ) (hgBound : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, g i E ≤ gBound)
    {w w' : MaterialDistributionLp Ω 1 Nmat}
    (hw : IsNonnegMaterial w) (hw' : IsNonnegMaterial w') :
    ‖polyCTForward hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas hg_nonneg 1 w -
      polyCTForward hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas hg_nonneg 1 w'‖ ≤
      (∫ E, I₀ E ∂energyMeasure Emin Emax) * gBound * ‖divXRay hΩb hdisj 1‖ *
        ∑ i : Fin Nmat, ‖w i - w' i‖ :=
  (norm_polyCTForward_sub_le_expectedIntensity hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg
    hI₀_int g hg_meas hg_nonneg hw hw').trans
    (lipschitz_expectedIntensity_L1 hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
      hg_meas hg_nonneg gBound hgBound hw hw')

/-- **Continuity of $\mathscr{I}$ from $L^1(\Omega; [0, 1]^{N_{\mathrm{mat}}})$ to
$L^1([E_{\min}, E_{\max}] \times \Sigma)$**. -/
theorem continuousOn_expectedIntensity_L1
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, g i E ≤ C) :
    ContinuousOn
      (expectedIntensity hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas hg_nonneg
        (q := 1))
      {w : MaterialDistributionLp Ω 1 Nmat | IsBoxAdmissible w} := by
  let gBound : ℝ := ∑ i : Fin Nmat, |(hg_bdd i).choose|
  have hgBound_nn : 0 ≤ gBound := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hgBound : ∀ i : Fin Nmat, ∀ᵐ E ∂energyMeasure Emin Emax, g i E ≤ gBound := fun i ↦
    (hg_bdd i).choose_spec.mono fun _ hE ↦ hE.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j : Fin Nmat ↦ |(hg_bdd j).choose|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)))
  let K : ℝ := (∫ E, I₀ E ∂energyMeasure Emin Emax) * gBound * ‖divXRay hΩb hdisj 1‖
  let C : ℝ := K * (Nmat : ℝ) + 1
  have hI₀_nn : 0 ≤ ∫ E, I₀ E ∂energyMeasure Emin Emax := integral_nonneg_of_ae hI₀_nonneg
  have hK_nn : 0 ≤ K := mul_nonneg (mul_nonneg hI₀_nn hgBound_nn) (norm_nonneg _)
  have hKN_nn : 0 ≤ K * (Nmat : ℝ) := mul_nonneg hK_nn (Nat.cast_nonneg Nmat)
  have hC_pos : 0 < C := by dsimp only [C]; linarith
  rw [Metric.continuousOn_iff]
  intro w hw ε hε
  refine ⟨ε / C, div_pos hε hC_pos, fun w' hw' hdist ↦ ?_⟩
  rw [dist_eq_norm]
  have hsum_le : ∑ i : Fin Nmat, ‖w' i - w i‖ ≤ (Nmat : ℝ) * dist w' w := by
    calc
      ∑ i : Fin Nmat, ‖w' i - w i‖
        ≤ ∑ _i : Fin Nmat, dist w' w :=
          Finset.sum_le_sum fun i _ ↦ by rw [← dist_eq_norm]; exact dist_le_pi_dist w' w i
      _ = (Nmat : ℝ) * dist w' w := by simp
  calc
    ‖expectedIntensity hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas hg_nonneg w' -
        expectedIntensity hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas hg_nonneg w‖
      ≤ K * ∑ i : Fin Nmat, ‖w' i - w i‖ :=
        lipschitz_expectedIntensity_L1 hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
          hg_meas hg_nonneg gBound hgBound hw'.isNonnegMaterial hw.isNonnegMaterial
    _ ≤ K * ((Nmat : ℝ) * dist w' w) := mul_le_mul_of_nonneg_left hsum_le hK_nn
    _ ≤ C * dist w' w := by
        have hd_nn : 0 ≤ dist w' w := dist_nonneg
        dsimp only [C]; nlinarith
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- **Continuity of $\mathscr{F}$ from $L^1(\Omega; [0, 1]^{N_{\mathrm{mat}}})$ to
$L^1(\Sigma)$**. -/
theorem continuousOn_polyCTForward_L1
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (hI₀_meas : Measurable I₀)
    (hI₀_nonneg : ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ I₀ E)
    (hI₀_int : Integrable I₀ (energyMeasure Emin Emax))
    (g : Fin Nmat → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i, ∀ᵐ E ∂energyMeasure Emin Emax, 0 ≤ g i E)
    (hg_bdd : ∀ i, ∃ C : ℝ, ∀ᵐ E ∂energyMeasure Emin Emax, g i E ≤ C) :
    ContinuousOn
      (polyCTForward hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas hg_nonneg
        (q := 1) 1)
      {w : MaterialDistributionLp Ω 1 Nmat | IsBoxAdmissible w} := by
  let gBound : ℝ := ∑ i : Fin Nmat, |(hg_bdd i).choose|
  have hgBound_nn : 0 ≤ gBound := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hgBound : ∀ i : Fin Nmat, ∀ᵐ E ∂energyMeasure Emin Emax, g i E ≤ gBound := fun i ↦
    (hg_bdd i).choose_spec.mono fun _ hE ↦ hE.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j : Fin Nmat ↦ |(hg_bdd j).choose|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)))
  let K : ℝ := (∫ E, I₀ E ∂energyMeasure Emin Emax) * gBound * ‖divXRay hΩb hdisj 1‖
  let C : ℝ := K * (Nmat : ℝ) + 1
  have hI₀_nn : 0 ≤ ∫ E, I₀ E ∂energyMeasure Emin Emax := integral_nonneg_of_ae hI₀_nonneg
  have hK_nn : 0 ≤ K := mul_nonneg (mul_nonneg hI₀_nn hgBound_nn) (norm_nonneg _)
  have hKN_nn : 0 ≤ K * (Nmat : ℝ) := mul_nonneg hK_nn (Nat.cast_nonneg Nmat)
  have hC_pos : 0 < C := by dsimp only [C]; linarith
  rw [Metric.continuousOn_iff]
  intro w hw ε hε
  refine ⟨ε / C, div_pos hε hC_pos, fun w' hw' hdist ↦ ?_⟩
  rw [dist_eq_norm]
  have hsum_le : ∑ i : Fin Nmat, ‖w' i - w i‖ ≤ (Nmat : ℝ) * dist w' w := by
    calc
      ∑ i : Fin Nmat, ‖w' i - w i‖
        ≤ ∑ _i : Fin Nmat, dist w' w :=
          Finset.sum_le_sum fun i _ ↦ by rw [← dist_eq_norm]; exact dist_le_pi_dist w' w i
      _ = (Nmat : ℝ) * dist w' w := by simp
  calc
    ‖polyCTForward hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas hg_nonneg 1 w' -
        polyCTForward hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g hg_meas hg_nonneg 1 w‖
      ≤ K * ∑ i : Fin Nmat, ‖w' i - w i‖ :=
        lipschitz_polyCTForward_L1 hΩb hdisj Emin Emax I₀ hI₀_meas hI₀_nonneg hI₀_int g
          hg_meas hg_nonneg gBound hgBound hw'.isNonnegMaterial hw.isNonnegMaterial
    _ ≤ K * ((Nmat : ℝ) * dist w' w) := mul_le_mul_of_nonneg_left hsum_le hK_nn
    _ ≤ C * dist w' w := by
        have hd_nn : 0 ≤ dist w' w := dist_nonneg
        dsimp only [C]; nlinarith
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

end MultiMaterial

/-! ### 3. Concrete 2D Circular CT Source Trajectory -/

/-- Parameterization $\gamma_R(t) = (R \cos t, R \sin t) \in \mathbb{R}^2$ of a circular CT
source trajectory of radius $R$. -/
def circularSourceParam2D (R : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  R • (Real.cos t • EuclideanSpace.single 0 (1 : ℝ) +
    Real.sin t • EuclideanSpace.single 1 (1 : ℝ))

/-- Concrete 2D circular CT source curve $\xi_R = \{(R \cos t, R \sin t) : t \in [0, 2\pi]\}$
of radius $R > 0$. -/
def circularSourceCurve2D (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  circularSourceParam2D R '' Set.Icc 0 (2 * Real.pi)

@[simp]
theorem circularSourceParam2D_apply_zero (R t : ℝ) :
    circularSourceParam2D R t 0 = R * Real.cos t := by
  simp [circularSourceParam2D]

@[simp]
theorem circularSourceParam2D_apply_one (R t : ℝ) :
    circularSourceParam2D R t 1 = R * Real.sin t := by
  simp [circularSourceParam2D]

theorem norm_circularSourceParam2D {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    ‖circularSourceParam2D R t‖ = R := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, circularSourceParam2D_apply_zero,
    circularSourceParam2D_apply_one]
  simp only [Real.norm_eq_abs, sq_abs]
  have hsq : (R * Real.cos t) ^ 2 + (R * Real.sin t) ^ 2 = R ^ 2 := by
    calc
      (R * Real.cos t) ^ 2 + (R * Real.sin t) ^ 2
        = R ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
      _ = R ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = R ^ 2 := mul_one _
  rw [hsq, Real.sqrt_sq hR]

/-- For every $R > 0$, the circular X-ray trajectory $\xi_R \subset \mathbb{R}^2$ is a genuine
`IsSmoothSourceCurve`. -/
theorem isSmoothSourceCurve_circularSourceCurve2D {R : ℝ} (hR : 0 < R) :
    IsSmoothSourceCurve (circularSourceCurve2D R) := by
  refine ⟨0, 2 * Real.pi, circularSourceParam2D R, by positivity, ?_, ?_, ?_, rfl⟩
  · unfold circularSourceParam2D
    fun_prop
  · intro t _
    let v : EuclideanSpace ℝ (Fin 2) :=
      R • ((-Real.sin t) • EuclideanSpace.single 0 (1 : ℝ) +
        Real.cos t • EuclideanSpace.single 1 (1 : ℝ))
    have hderiv : HasDerivAt (circularSourceParam2D R) v t := by
      unfold circularSourceParam2D
      exact ((Real.hasDerivAt_cos t).smul_const (EuclideanSpace.single 0 (1 : ℝ)) |>.add
        ((Real.hasDerivAt_sin t).smul_const (EuclideanSpace.single 1 (1 : ℝ)))).const_smul R
    rw [hderiv.deriv]
    intro h0
    have h00 : v 0 = 0 := by rw [h0]; simp
    have h01 : v 1 = 0 := by rw [h0]; simp
    have hv0 : v 0 = R * (-Real.sin t) := by simp [v]
    have hv1 : v 1 = R * Real.cos t := by simp [v]
    rw [hv0] at h00
    rw [hv1] at h01
    have hsin0 : Real.sin t = 0 := by
      rcases mul_eq_zero.mp h00 with hR0 | hs0
      · exact absurd hR0 hR.ne'
      · exact neg_eq_zero.mp hs0
    have hcos0 : Real.cos t = 0 := by
      rcases mul_eq_zero.mp h01 with hR0 | hc0
      · exact absurd hR0 hR.ne'
      · exact hc0
    have h1 := Real.sin_sq_add_cos_sq t
    rw [hsin0, hcos0] at h1
    norm_num at h1
  · intro t₁ ht₁ t₂ ht₂ heq
    have hc : Real.cos t₁ = Real.cos t₂ := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      simp only [circularSourceParam2D_apply_zero] at h0
      exact mul_left_cancel₀ hR.ne' h0
    have hs : Real.sin t₁ = Real.sin t₂ := by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
      simp only [circularSourceParam2D_apply_one] at h1
      exact mul_left_cancel₀ hR.ne' h1
    rcases Real.cos_eq_cos_iff.mp hc with ⟨k, hk | hk⟩
    · have hpi : 0 < Real.pi := Real.pi_pos
      have hk0 : k = 0 := by
        have hlt1 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by
          linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
        have hgt1 : (-1 : ℝ) * (2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by
          linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
        have hk_lt : (k : ℝ) < 1 := lt_of_mul_lt_mul_right hlt1 (by positivity)
        have hk_gt : (-1 : ℝ) < (k : ℝ) := lt_of_mul_lt_mul_right hgt1 (by positivity)
        have hk_lt' : k < (1 : ℤ) := by exact_mod_cast hk_lt
        have hk_gt' : (-1 : ℤ) < k := by exact_mod_cast hk_gt
        omega
      subst hk0
      simp only [Int.cast_zero, mul_zero, zero_mul, zero_add] at hk
      exact hk.symm
    · have hpi : 0 < Real.pi := Real.pi_pos
      have hk1 : k = 1 := by
        have hgt0 : 0 * (2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by
          linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
        have hlt2 : (k : ℝ) * (2 * Real.pi) < 2 * (2 * Real.pi) := by
          linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
        have hk_gt : (0 : ℝ) < (k : ℝ) := lt_of_mul_lt_mul_right hgt0 (by positivity)
        have hk_lt : (k : ℝ) < 2 := lt_of_mul_lt_mul_right hlt2 (by positivity)
        have hk_gt' : (0 : ℤ) < k := by exact_mod_cast hk_gt
        have hk_lt' : k < (2 : ℤ) := by exact_mod_cast hk_lt
        omega
      subst hk1
      simp only [Int.cast_one, mul_one] at hk
      rw [hk, Real.sin_two_pi_sub] at hs
      have hsin0 : Real.sin t₁ = 0 := by linarith
      rcases lt_trichotomy t₁ Real.pi with hlt | rfl | hgt
      · exact absurd hsin0 (Real.sin_pos_of_pos_of_lt_pi ht₁.1 hlt).ne'
      · linarith
      · have hsub : 0 < 2 * Real.pi - t₁ := by linarith [ht₁.2]
        have hsub_lt : 2 * Real.pi - t₁ < Real.pi := by linarith
        have hs2 : 0 < Real.sin (2 * Real.pi - t₁) := Real.sin_pos_of_pos_of_lt_pi hsub hsub_lt
        rw [Real.sin_two_pi_sub, hsin0, neg_zero] at hs2
        exact absurd hs2 (lt_irrefl 0)

/-- If $0 < r < R$, the circular CT source curve $\xi_R$ of radius $R$ is disjoint from the
closure of the open disk $B_r(0) \subset \mathbb{R}^2$. -/
theorem disjoint_circularSourceCurve2D_ball {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    Disjoint (circularSourceCurve2D R)
      (closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)) := by
  rw [Set.disjoint_left]
  rintro x ⟨t, _, rfl⟩ hxcl
  have hxball : circularSourceParam2D R t ∈ Metric.closedBall 0 r :=
    closure_ball_subset_closedBall hxcl
  rw [mem_closedBall_zero_iff, norm_circularSourceParam2D (hr.trans hrR).le] at hxball
  linarith

end Papers.arxiv_2206_02908
