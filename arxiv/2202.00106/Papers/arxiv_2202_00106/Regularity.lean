module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiří Benedikt, Petr Girg, Lukáš Kotrla,
   Peter Takáč, "On the strong comparison principle for degenerate elliptic problems with
   convection", arXiv:2202.00106 (v1), https://arxiv.org/abs/2202.00106, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126267. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2202_00106.Defs

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# One-Dimensional Elliptic Regularity, Flux Equivalence, and Symmetries

This module establishes the interior-up-to-boundary $C^1([a, c])$ regularity of weak solutions to
the one-dimensional degenerate $p$-Laplacian problem with convection and reaction, the equivalence
between the `TauCeti.W1p` / `TauCeti.W1p0` weak formulation and the integral Carathéodory flux
equation, piecewise-$C^1$ flux constructors for explicit solutions and counterexamples, homogeneous
$W_0^{1,p}$ boundary characterization, subinterval restriction, vertical shift invariance, and
reflection symmetry under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2202.00106».IsWeakSolutionOn.contDiffOn`,
  `Papers.«arxiv-2202.00106».IsWeakSolutionOn.flux_sub_eq_intervalIntegral`,
  `Papers.«arxiv-2202.00106».IsWeakSolutionOn.absolutelyContinuousOnInterval_flux`:
  forward 1D regularity showing every weak solution belongs to $C^1([a, c])$ with absolutely
  continuous flux $|u'|^{p-2} u'$ satisfying the integral ODE on $[a, c]$.
* `Papers.«arxiv-2202.00106».isWeakSolutionOn_of_contDiffOn_flux`,
  `Papers.«arxiv-2202.00106».isWeakSolutionOn_iff_contDiffOn_flux`,
  `Papers.«arxiv-2202.00106».isWeakSolutionOn_of_hasDerivAt_off_countable`:
  converse and equivalence between Sobolev weak solutions and $C^1([a, c])$ integral-flux
  solutions, plus a countable-exception classical ODE constructor.
* `Papers.«arxiv-2202.00106».IsDirichletWeakSolution.mem_w1p0`: homogeneous Dirichlet weak
  solutions have Sobolev witnesses in `TauCeti.w1p0Submodule`.
* `Papers.«arxiv-2202.00106».IsWeakSolutionOn.mono_Icc`,
  `Papers.«arxiv-2202.00106».IsWeakSolutionOn.add_const_zero_reaction`,
  `Papers.«arxiv-2202.00106».IsWeakSolution.zero_solution`,
  `Papers.«arxiv-2202.00106».IsWeakSolution.comp_neg`,
  `Papers.«arxiv-2202.00106».IsDirichletWeakSolution.comp_neg`,
  `Papers.«arxiv-2202.00106».IsWeakSolutionOn.source_ae_eq_of_eqOn`,
  `Papers.«arxiv-2202.00106».IsWeakSolutionOn.hasDerivAt_flux_of_continuousAt`:
  domain localization, vertical shift, reflection symmetry, source uniqueness, and pointwise flux
  differentiation.

## Source correspondence

* Equivalence of $W^{1,p}$ weak solutions and $C^1([-1, 1])$ solutions with locally integrable flux
  derivative in `arXiv:2202.00106v1` (§1.3, §2.1, §3.1–§3.2).
* Reflection transformation `\eqref{eq:intro:counter}`$\widetilde{\phantom{x}}$ sending
  $x \mapsto -x$ and $b(x) \mapsto -b(-x)$ in `arXiv:2202.00106v1` (§1.3, lines 582–632).
-/

public section

namespace Papers.arxiv_2202_00106

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Gradient Topology

/-! ### Private analytic helpers on 1D intervals -/

private lemma gradient_real_eq_deriv (f : ℝ → ℝ) (x : ℝ) : _root_.gradient f x = deriv f x := by
  simpa using gradient_eq_deriv (𝕜 := ℝ) (g := f) (u := x)

private lemma lineDeriv_one_eq_deriv {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    lineDeriv ℝ f x 1 = deriv f x := by
  rw [hf.lineDeriv_eq_fderiv, deriv]

private lemma integrableOn_pLaplaceFlux_gradient {a c p : ℝ} (hp : 1 < p)
    (U : TauCeti.W1p volume (openInterval a c) (sobolevExp p)) :
    IntegrableOn (fun x ↦ pLaplaceFlux p (TauCeti.W1p.gradient U x)) (Set.Ioo a c) volume := by
  have hp0 : 0 < p := by linarith
  have hmem : MemLp (TauCeti.W1p.gradient U) (ENNReal.ofReal p)
      (volume.restrict (Set.Ioo a c)) := by
    simpa [sobolevExp_of_one_le hp.le] using Lp.memLp (TauCeti.W1p.gradient U)
  have hint_pow : Integrable (fun x ↦ ‖TauCeti.W1p.gradient U x‖ ^ p)
      (volume.restrict (Set.Ioo a c)) := by
    simpa [ENNReal.toReal_ofReal hp0.le] using
      hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (volume.restrict (Set.Ioo a c)) := Real.isFiniteMeasure_restrict_Ioo a c
  refine ((integrable_const (1 : ℝ)).add hint_pow).mono'
    ((continuous_pLaplaceFlux hp).comp_aestronglyMeasurable hmem.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_pLaplaceFlux hp]
  rcases le_or_gt |TauCeti.W1p.gradient U x| 1 with hle | hgt
  · linarith [Real.rpow_le_one (abs_nonneg _) hle (by linarith : 0 ≤ p - 1),
      Real.rpow_nonneg (abs_nonneg (TauCeti.W1p.gradient U x)) p]
  · linarith [Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith : p - 1 ≤ p)]

private lemma continuousOn_reaction_comp {a c : ℝ} {φ : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hφ : ContinuousOn (Function.uncurry φ) (Set.Icc a c ×ˢ Set.univ))
    (hu : ContinuousOn u (Set.Icc a c)) :
    ContinuousOn (fun x ↦ φ x (u x)) (Set.Icc a c) :=
  hφ.comp (continuousOn_id.prodMk hu) fun _ hx ↦ ⟨hx, trivial⟩

private lemma integrableOn_source_rhs {a c : ℝ} {b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {f u : ℝ → ℝ}
    (hb : ContinuousOn b (Set.Icc a c))
    (hφ : ContinuousOn (Function.uncurry φ) (Set.Icc a c ×ˢ Set.univ))
    (hu : ContinuousOn u (Set.Icc a c))
    (hdu : ContinuousOn (derivWithin u (Set.Icc a c)) (Set.Icc a c))
    (hf : IntegrableOn f (Set.Ioo a c) volume) :
    IntegrableOn (fun x ↦ -b x * derivWithin u (Set.Icc a c) x + φ x (u x) - f x)
      (Set.Ioo a c) volume :=
  (((hb.neg.mul hdu).add (continuousOn_reaction_comp hφ hu)).integrableOn_Icc.mono_set
    Set.Ioo_subset_Icc_self).sub hf

private lemma integrableOn_mul_gradient {a c : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)] {b : ℝ → ℝ}
    (hb : ContinuousOn b (Set.Icc a c)) (U : TauCeti.W1p volume (openInterval a c) q) :
    IntegrableOn (fun x ↦ b x * TauCeti.W1p.gradient U x) (Set.Ioo a c) volume := by
  have : IsFiniteMeasure (volume.restrict (openInterval a c : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo a c
  have hg : IntegrableOn (TauCeti.W1p.gradient U) (Set.Ioo a c) volume :=
    (Lp.memLp (TauCeti.W1p.gradient U)).integrable (Fact.out : 1 ≤ q)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  refine (hg.norm.const_mul M).mono'
    (((hb.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
      hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hM x (Set.Ioo_subset_Icc_self hx)) (norm_nonneg _)

private lemma ae_norm_value_le_mul_norm {a c : ℝ} (hab : a < c) {q : ℝ≥0∞} [Fact (1 ≤ q)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : TauCeti.W1p volume (openInterval a c) q,
      ∀ᵐ x ∂volume.restrict (Set.Ioo a c), ‖TauCeti.W1p.value η x‖ ≤ C * ‖η‖ := by
  have : IsFiniteMeasure (volume.restrict (openInterval a c : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo a c
  set A := (ENNReal.ofReal (c - a) ^ (1 - 1 / q.toReal)).toReal
  refine ⟨((c - a)⁻¹ + 1) * A, by positivity, fun η ↦ ?_⟩
  have hw : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo a c, isOpen_Ioo⟩
      (TauCeti.W1p.value η) (TauCeti.W1p.gradient η) 1 := by
    simpa [openInterval_def] using (TauCeti.W1p.hasWeakFDerivOn η).hasWeakLineDerivOn 1
  have hg_int : IntegrableOn (TauCeti.W1p.gradient η) (Set.Ioo a c) volume :=
    (Lp.memLp (TauCeti.W1p.gradient η)).integrable (Fact.out : 1 ≤ q)
  obtain ⟨v, hv, hae⟩ := hw.exists_continuousOn_ae_eq hg_int
  have hv_int : ∫ t in Set.Ioo a c, ‖TauCeti.W1p.value η t‖ ≤ A * ‖η‖ := by
    have h := Lp.integral_norm_le_mul_norm (TauCeti.W1p.value η)
    simp only [Measure.restrict_apply_univ, coe_openInterval, Real.volume_Ioo] at h
    exact h.trans (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le η) ENNReal.toReal_nonneg)
  have hg_norm : ∫ t in Set.Ioo a c, ‖TauCeti.W1p.gradient η t‖ ≤ A * ‖η‖ := by
    have h := Lp.integral_norm_le_mul_norm (TauCeti.W1p.gradient η)
    simp only [Measure.restrict_apply_univ, coe_openInterval, Real.volume_Ioo] at h
    exact h.trans (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_gradient_le η) ENNReal.toReal_nonneg)
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
  rw [hx]
  have hpt := hw.norm_le_setAverage_add_integral hab hg_int hv hae (Set.Ioo_subset_Icc_self hxIoo)
  simp only [setAverage_eq, smul_eq_mul, measureReal_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)] at hpt
  calc
    ‖v x‖ ≤ (c - a)⁻¹ * (∫ t in Set.Ioo a c, ‖TauCeti.W1p.value η t‖) +
        ∫ t in Set.Ioo a c, ‖TauCeti.W1p.gradient η t‖ := hpt
    _ ≤ (c - a)⁻¹ * (A * ‖η‖) + A * ‖η‖ := by gcongr
    _ = (((c - a)⁻¹ + 1) * A) * ‖η‖ := by ring

private lemma continuous_setIntegral_mul_value {a c : ℝ} (hab : a < c)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {K : ℝ → ℝ} (hK : IntegrableOn K (Set.Ioo a c) volume) :
    Continuous fun η : TauCeti.W1p volume (openInterval a c) q ↦
      ∫ x in Set.Ioo a c, K x * TauCeti.W1p.value η x := by
  obtain ⟨C, _, hbound⟩ := ae_norm_value_le_mul_norm (q := q) hab
  have hint : ∀ η : TauCeti.W1p volume (openInterval a c) q,
      IntegrableOn (fun x ↦ K x * TauCeti.W1p.value η x) (Set.Ioo a c) volume := fun η ↦
    (hK.norm.mul_const (C * ‖η‖)).mono'
      (hK.aestronglyMeasurable.mul (Lp.memLp (TauCeti.W1p.value η)).aestronglyMeasurable)
      ((hbound η).mono fun x hx ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  let L : TauCeti.W1p volume (openInterval a c) q →ₗ[ℝ] ℝ :=
    { toFun := fun η ↦ ∫ x in Set.Ioo a c, K x * TauCeti.W1p.value η x
      map_add' := fun η₁ η₂ ↦ by
        rw [← integral_add (hint η₁) (hint η₂)]
        exact integral_congr_ae ((TauCeti.W1p.value_add_ae η₁ η₂).mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.add_apply, mul_add])
      map_smul' := fun r η ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae ((TauCeti.W1p.value_smul_ae r η).mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul]; ring) }
  exact (L.mkContinuous (C * ∫ x in Set.Ioo a c, ‖K x‖) fun η ↦ by
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae (hint η).norm
      (hK.norm.mul_const _) ((hbound η).mono fun x hx ↦ by
        dsimp only; rw [norm_mul]
        exact mul_le_mul_of_nonneg_left hx (norm_nonneg _))).trans_eq ?_)
    rw [integral_mul_const]; ring).continuous

private lemma continuous_setIntegral_mul_gradient {a c : ℝ} (hab : a < c)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {Φ : ℝ → ℝ} (hΦ : ContinuousOn Φ (Set.Icc a c)) :
    Continuous fun η : TauCeti.W1p volume (openInterval a c) q ↦
      ∫ x in Set.Ioo a c, Φ x * TauCeti.W1p.gradient η x := by
  have : IsFiniteMeasure (volume.restrict (openInterval a c : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo a c
  have hint := fun η : TauCeti.W1p volume (openInterval a c) q ↦ integrableOn_mul_gradient hΦ η
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ
  have hM0 : 0 ≤ M := (norm_nonneg (Φ a)).trans (hM a (Set.left_mem_Icc.mpr hab.le))
  set A := (ENNReal.ofReal (c - a) ^ (1 - 1 / q.toReal)).toReal
  let L : TauCeti.W1p volume (openInterval a c) q →ₗ[ℝ] ℝ :=
    { toFun := fun η ↦ ∫ x in Set.Ioo a c, Φ x * TauCeti.W1p.gradient η x
      map_add' := fun η₁ η₂ ↦ by
        rw [← integral_add (hint η₁) (hint η₂), TauCeti.W1p.gradient_add]
        exact integral_congr_ae ((Lp.coeFn_add (TauCeti.W1p.gradient η₁)
          (TauCeti.W1p.gradient η₂)).mono fun x hx ↦ by dsimp only; rw [hx, Pi.add_apply, mul_add])
      map_smul' := fun r η ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        have hgs : TauCeti.W1p.gradient (r • η) = r • TauCeti.W1p.gradient η := by
          rw [← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply, map_smul]
        rw [hgs]
        exact integral_congr_ae ((Lp.coeFn_smul r (TauCeti.W1p.gradient η)).mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul]; ring) }
  refine (L.mkContinuous (M * A) fun η ↦ ?_).continuous
  have hg_int : IntegrableOn (TauCeti.W1p.gradient η) (Set.Ioo a c) volume :=
    (Lp.memLp (TauCeti.W1p.gradient η)).integrable (Fact.out : 1 ≤ q)
  have hg_norm : ∫ x in Set.Ioo a c, ‖TauCeti.W1p.gradient η x‖ ≤ A * ‖η‖ := by
    have h := Lp.integral_norm_le_mul_norm (TauCeti.W1p.gradient η)
    simp only [Measure.restrict_apply_univ, coe_openInterval, Real.volume_Ioo] at h
    exact h.trans (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_gradient_le η) ENNReal.toReal_nonneg)
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae (hint η).norm
    (hg_int.norm.const_mul M) ?_).trans ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM x (Set.Ioo_subset_Icc_self hx)) (norm_nonneg _)
  · rw [integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hg_norm hM0

/-! ### 1D Elliptic regularity and Carathéodory flux equivalence -/

private lemma exists_contDiffOn_and_flux_eq_of_isWeakSolutionOn {a c p : ℝ}
    {b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {f u : ℝ → ℝ}
    (hsol : IsWeakSolutionOn a c p b φ f u)
    (hb : ContinuousOn b (Set.Icc a c))
    (hφ : ContinuousOn (Function.uncurry φ) (Set.Icc a c ×ˢ Set.univ))
    (hf : IntegrableOn f (Set.Ioo a c) volume) :
    ContDiffOn ℝ 1 u (Set.Icc a c) ∧
      ∀ s ∈ Set.Icc a c, ∀ t ∈ Set.Icc a c,
        pLaplaceFlux p (derivWithin u (Set.Icc a c) t) -
            pLaplaceFlux p (derivWithin u (Set.Icc a c) s) =
          ∫ x in s..t, (-b x * derivWithin u (Set.Icc a c) x + φ x (u x) - f x) := by
  obtain ⟨hab, hp, hu_cont, U, hU_val, hweak⟩ := isWeakSolutionOn_iff.mp hsol
  set gU : ℝ → ℝ := ⇑(TauCeti.W1p.gradient U)
  set ΦU : ℝ → ℝ := fun x ↦ pLaplaceFlux p (gU x)
  set SU : ℝ → ℝ := fun x ↦ -b x * gU x + φ x (u x) - f x
  have hΦU_int : IntegrableOn ΦU (Set.Ioo a c) volume := integrableOn_pLaplaceFlux_gradient hp U
  have hbgU_int : IntegrableOn (fun x ↦ b x * gU x) (Set.Ioo a c) volume :=
    integrableOn_mul_gradient hb U
  have hφu_int : IntegrableOn (fun x ↦ φ x (u x)) (Set.Ioo a c) volume :=
    ((continuousOn_reaction_comp hφ hu_cont).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hSU_int : IntegrableOn SU (Set.Ioo a c) volume :=
    ((hbgU_int.neg.add hφu_int).sub hf).congr_fun (fun x _ ↦ by simp [SU]) measurableSet_Ioo
  have hweak_flux : TauCeti.HasWeakLineDerivOn volume (openInterval a c) ΦU SU 1 := by
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, hΦU_int.locallyIntegrableOn,
      hSU_int.locallyIntegrableOn, fun ψ ↦ ?_⟩
    let ηψ : TauCeti.W1p0 volume (openInterval a c) (sobolevExp p) :=
      ⟨TauCeti.W1p.ofTestFunctionₗ volume (openInterval a c) (sobolevExp p) ψ,
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
    have heq := hweak ηψ
    have hval_ae :
        TauCeti.W1p.value ηψ.1 =ᵐ[volume.restrict (Set.Ioo a c)] (ψ : ℝ → ℝ) :=
      TauCeti.W1p.value_ofTestFunctionₗ_ae ψ
    have hgrad_ae :
        TauCeti.W1p.gradient ηψ.1 =ᵐ[volume.restrict (Set.Ioo a c)]
          fun x ↦ lineDeriv ℝ (ψ : ℝ → ℝ) x 1 := by
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae
        (mu := volume) (Omega := openInterval a c) (sobolevExp p) ψ] with x hx
      change TauCeti.W1p.gradient
        (TauCeti.W1p.ofTestFunctionₗ volume (openInterval a c) (sobolevExp p) ψ) x = _
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hx, gradient_real_eq_deriv,
        lineDeriv_one_eq_deriv (ψ.contDiff.differentiable (by simp) x)]
    have hI1 : (∫ x in Set.Ioo a c, ΦU x * TauCeti.W1p.gradient ηψ.1 x) =
        ∫ x, lineDeriv ℝ (ψ : ℝ → ℝ) x 1 • ΦU x := by
      rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul ψ 1]
      exact integral_congr_ae (hgrad_ae.mono fun x hx ↦ by
        dsimp only; rw [hx, smul_eq_mul, mul_comm])
    have mul_val : ∀ F : ℝ → ℝ, (∫ x in Set.Ioo a c, F x * TauCeti.W1p.value ηψ.1 x) =
        ∫ x in Set.Ioo a c, (ψ : ℝ → ℝ) x * F x := fun F ↦
      integral_congr_ae (hval_ae.mono fun x hx ↦ by dsimp only; rw [hx, mul_comm])
    rw [hI1, mul_val (fun x ↦ b x * gU x), mul_val (fun x ↦ φ x (u x)), mul_val f] at heq
    obtain ⟨Mψ, hMψ⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
    have mul_ψ_int : ∀ {h : ℝ → ℝ}, IntegrableOn h (Set.Ioo a c) volume →
        IntegrableOn (fun x ↦ (ψ : ℝ → ℝ) x * h x) (Set.Ioo a c) volume := fun hh ↦
      (hh.norm.const_mul Mψ).mono' (ψ.continuous.aestronglyMeasurable.mul hh.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMψ x) (norm_nonneg _))
    rw [← TauCeti.setIntegral_smul_eq_integral_smul ψ]
    change ∫ x, lineDeriv ℝ (ψ : ℝ → ℝ) x 1 • ΦU x =
      -∫ x in Set.Ioo a c, (ψ : ℝ → ℝ) x • SU x
    have hrhs : ∫ x in Set.Ioo a c, (ψ : ℝ → ℝ) x • SU x =
        -(∫ x in Set.Ioo a c, (ψ : ℝ → ℝ) x * (b x * gU x)) +
          (∫ x in Set.Ioo a c, (ψ : ℝ → ℝ) x * φ x (u x)) -
          ∫ x in Set.Ioo a c, (ψ : ℝ → ℝ) x * f x := by
      have hcongr : ∫ x in Set.Ioo a c, (ψ : ℝ → ℝ) x • SU x =
          ∫ x in Set.Ioo a c,
            ((-(fun x ↦ (ψ : ℝ → ℝ) x * (b x * gU x))) + fun x ↦ (ψ : ℝ → ℝ) x * φ x (u x)) x -
              (ψ : ℝ → ℝ) x * f x :=
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          simp only [SU, smul_eq_mul, Pi.add_apply, Pi.neg_apply]; ring)
      rw [hcongr, integral_sub ((mul_ψ_int hbgU_int).neg.add (mul_ψ_int hφu_int)) (mul_ψ_int hf)]
      simp only [Pi.add_apply]
      rw [integral_add (mul_ψ_int hbgU_int).neg (mul_ψ_int hφu_int)]
      simp only [Pi.neg_apply, integral_neg]
    linarith
  obtain ⟨Ψ, hΨ_cont, hΨ_ae⟩ := hweak_flux.exists_continuousOn_ae_eq hSU_int
  set w : ℝ → ℝ := fun x ↦ pLaplaceFluxInv p (Ψ x)
  have hw_cont : ContinuousOn w (Set.Icc a c) :=
    (continuous_pLaplaceFluxInv hp).comp_continuousOn hΨ_cont
  have hgU_ae : gU =ᵐ[volume.restrict (Set.Ioo a c)] w :=
    hΨ_ae.mono fun x hx ↦ by dsimp only [w]; rw [← hx, pLaplaceFluxInv_pLaplaceFlux hp]
  have hu_weak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo a c, isOpen_Ioo⟩
      (TauCeti.W1p.value U) w 1 :=
    (by simpa [openInterval_def] using (TauCeti.W1p.hasWeakFDerivOn U).hasWeakLineDerivOn 1 :
      TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo a c, isOpen_Ioo⟩
        (TauCeti.W1p.value U) gU 1).congr_ae_deriv hgU_ae
  have hu_ftc : ∀ s ∈ Set.Icc a c, ∀ t ∈ Set.Icc a c, ∫ r in s..t, w r = u t - u s :=
    fun s hs t ht ↦ hu_weak.integral_eq_sub
      (hw_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self) hu_cont hU_val hs ht
  set wExt : ℝ → ℝ := fun x ↦ w (Set.projIcc a c hab.le x)
  have hwExt_cont : Continuous wExt :=
    hw_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun x ↦ (Set.projIcc a c hab.le x).2
  set uExt : ℝ → ℝ := fun x ↦ u a + ∫ r in a..x, wExt r
  have huExt_deriv : ∀ x : ℝ, HasDerivAt uExt (wExt x) x := fun x ↦
    (intervalIntegral.integral_hasDerivAt_right (hwExt_cont.intervalIntegrable a x)
      hwExt_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hwExt_cont.continuousAt).const_add (u a)
  have huExt_c1 : ContDiff ℝ 1 uExt := contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (huExt_deriv x).differentiableAt,
      (funext fun x ↦ (huExt_deriv x).deriv) ▸ hwExt_cont⟩
  have hEqOn : Set.EqOn u uExt (Set.Icc a c) := fun x hx ↦ by
    dsimp only [uExt]
    have hint_eq : (∫ r in a..x, wExt r) = ∫ r in a..x, w r :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [Set.uIcc_of_le hx.1] at hr
        dsimp only [wExt]
        rw [Set.projIcc_of_mem hab.le ⟨hr.1, hr.2.trans hx.2⟩]
    rw [hint_eq, hu_ftc a (Set.left_mem_Icc.mpr hab.le) x hx]; ring
  have hu_c1 : ContDiffOn ℝ 1 u (Set.Icc a c) := huExt_c1.contDiffOn.congr hEqOn
  have hdu_eq : ∀ x ∈ Set.Icc a c, derivWithin u (Set.Icc a c) x = w x := fun x hx ↦ by
    have hd1 : HasDerivWithinAt uExt (w x) (Set.Icc a c) x := by
      simpa [wExt, Set.projIcc_of_mem hab.le hx] using (huExt_deriv x).hasDerivWithinAt
    exact (hd1.congr hEqOn (hEqOn hx)).derivWithin (uniqueDiffOn_Icc hab x hx)
  set Su : ℝ → ℝ := fun x ↦ -b x * derivWithin u (Set.Icc a c) x + φ x (u x) - f x
  have hSU_ae : SU =ᵐ[volume.restrict (Set.Ioo a c)] Su := by
    filter_upwards [hgU_ae, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    dsimp only [SU, Su]
    rw [hx, hdu_eq x (Set.Ioo_subset_Icc_self hxIoo)]
  have hΨ_eq : Set.EqOn Ψ (fun x ↦ pLaplaceFlux p (derivWithin u (Set.Icc a c) x)) (Set.Icc a c) :=
    fun x hx ↦ by dsimp only; rw [hdu_eq x hx, pLaplaceFlux_pLaplaceFluxInv hp]
  have hΦ_ae : ΦU =ᵐ[volume.restrict (Set.Ioo a c)]
      fun x ↦ pLaplaceFlux p (derivWithin u (Set.Icc a c) x) := by
    filter_upwards [hΨ_ae, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    exact hx.trans (hΨ_eq (Set.Ioo_subset_Icc_self hxIoo))
  refine ⟨hu_c1, fun s hs t ht ↦ ?_⟩
  exact ((hweak_flux.congr_ae_deriv hSU_ae).integral_eq_sub (hSU_int.congr hSU_ae)
    (hΨ_cont.congr hΨ_eq.symm) hΦ_ae hs ht).symm

private lemma integrableOn_of_memLp_top {a c : ℝ} {f : ℝ → ℝ}
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo a c))) :
    IntegrableOn f (Set.Ioo a c) volume := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo a c)) := Real.isFiniteMeasure_restrict_Ioo a c
  exact hf.integrable le_top

/-- Every weak solution of the 1D $p$-Laplacian equation on $(a, c)$ with $f \in L^1(a, c)$ belongs
to $C^1([a, c])$. -/
theorem IsWeakSolutionOn.contDiffOn_of_integrableOn {a c p : ℝ} {b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {f u : ℝ → ℝ} (hsol : IsWeakSolutionOn a c p b φ f u) (hb : ContinuousOn b (Set.Icc a c))
    (hφ : ContinuousOn (Function.uncurry φ) (Set.Icc a c ×ˢ Set.univ))
    (hf : IntegrableOn f (Set.Ioo a c) volume) : ContDiffOn ℝ 1 u (Set.Icc a c) :=
  (exists_contDiffOn_and_flux_eq_of_isWeakSolutionOn hsol hb hφ hf).1

/-- Every weak solution of the 1D $p$-Laplacian equation on $(a, c)$ with $f \in L^\infty(a, c)$
belongs to $C^1([a, c])$. -/
theorem IsWeakSolutionOn.contDiffOn {a c p : ℝ} {b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {f u : ℝ → ℝ}
    (hsol : IsWeakSolutionOn a c p b φ f u) (hb : ContinuousOn b (Set.Icc a c))
    (hφ : ContinuousOn (Function.uncurry φ) (Set.Icc a c ×ˢ Set.univ))
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo a c))) : ContDiffOn ℝ 1 u (Set.Icc a c) :=
  hsol.contDiffOn_of_integrableOn hb hφ (integrableOn_of_memLp_top hf)

/-- Carathéodory integral flux identity on $[a, c]$ for weak solutions with $f \in L^1(a, c)$. -/
theorem IsWeakSolutionOn.flux_sub_eq_intervalIntegral_of_integrableOn {a c p : ℝ} {b : ℝ → ℝ}
    {φ : ℝ → ℝ → ℝ} {f u : ℝ → ℝ} (hsol : IsWeakSolutionOn a c p b φ f u)
    (hb : ContinuousOn b (Set.Icc a c))
    (hφ : ContinuousOn (Function.uncurry φ) (Set.Icc a c ×ˢ Set.univ))
    (hf : IntegrableOn f (Set.Ioo a c) volume) {s t : ℝ} (hs : s ∈ Set.Icc a c)
    (ht : t ∈ Set.Icc a c) :
    pLaplaceFlux p (derivWithin u (Set.Icc a c) t) -
        pLaplaceFlux p (derivWithin u (Set.Icc a c) s) =
      ∫ x in s..t, (-b x * derivWithin u (Set.Icc a c) x + φ x (u x) - f x) :=
  (exists_contDiffOn_and_flux_eq_of_isWeakSolutionOn hsol hb hφ hf).2 s hs t ht

/-- Carathéodory integral flux identity on $[a, c]$ for weak solutions with
$f \in L^\infty(a, c)$. -/
theorem IsWeakSolutionOn.flux_sub_eq_intervalIntegral {a c p : ℝ} {b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {f u : ℝ → ℝ} (hsol : IsWeakSolutionOn a c p b φ f u) (hb : ContinuousOn b (Set.Icc a c))
    (hφ : ContinuousOn (Function.uncurry φ) (Set.Icc a c ×ˢ Set.univ))
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo a c))) {s t : ℝ} (hs : s ∈ Set.Icc a c)
    (ht : t ∈ Set.Icc a c) :
    pLaplaceFlux p (derivWithin u (Set.Icc a c) t) -
        pLaplaceFlux p (derivWithin u (Set.Icc a c) s) =
      ∫ x in s..t, (-b x * derivWithin u (Set.Icc a c) x + φ x (u x) - f x) :=
  hsol.flux_sub_eq_intervalIntegral_of_integrableOn hb hφ (integrableOn_of_memLp_top hf) hs ht

/-- Absolute continuity of the $p$-Laplacian flux $x \mapsto |u'(x)|^{p-2} u'(x)$ on $[a, c]$ for
weak solutions with $f \in L^1(a, c)$. -/
theorem IsWeakSolutionOn.absolutelyContinuousOnInterval_flux_of_integrableOn {a c p : ℝ}
    {b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {f u : ℝ → ℝ} (hsol : IsWeakSolutionOn a c p b φ f u)
    (hb : ContinuousOn b (Set.Icc a c))
    (hφ : ContinuousOn (Function.uncurry φ) (Set.Icc a c ×ˢ Set.univ))
    (hf : IntegrableOn f (Set.Ioo a c) volume) :
    AbsolutelyContinuousOnInterval
      (fun x ↦ pLaplaceFlux p (derivWithin u (Set.Icc a c) x)) a c := by
  obtain ⟨hab, _, hu_cont, _⟩ := isWeakSolutionOn_iff.mp hsol
  have hu_c1 := hsol.contDiffOn_of_integrableOn hb hφ hf
  have hSu_int := integrableOn_source_rhs hb hφ hu_cont
    (hu_c1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl) hf
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hSu_int
  have hconst := (LipschitzWith.const
    (pLaplaceFlux p (derivWithin u (Set.Icc a c) a))).lipschitzOnWith.absolutelyContinuousOnInterval
    (a := a) (b := c)
  refine (hconst.add (hint.absolutelyContinuousOnInterval_intervalIntegral'
    Set.left_mem_uIcc)).congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hab.le] at ht
  simp only [Pi.add_apply]
  linarith [hsol.flux_sub_eq_intervalIntegral_of_integrableOn hb hφ hf
    (Set.left_mem_Icc.mpr hab.le) ht]

/-- Absolute continuity of the $p$-Laplacian flux $x \mapsto |u'(x)|^{p-2} u'(x)$ on $[a, c]$ for
weak solutions with $f \in L^\infty(a, c)$. -/
theorem IsWeakSolutionOn.absolutelyContinuousOnInterval_flux {a c p : ℝ} {b : ℝ → ℝ}
    {φ : ℝ → ℝ → ℝ} {f u : ℝ → ℝ} (hsol : IsWeakSolutionOn a c p b φ f u)
    (hb : ContinuousOn b (Set.Icc a c))
    (hφ : ContinuousOn (Function.uncurry φ) (Set.Icc a c ×ˢ Set.univ))
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo a c))) :
    AbsolutelyContinuousOnInterval
      (fun x ↦ pLaplaceFlux p (derivWithin u (Set.Icc a c) x)) a c :=
  hsol.absolutelyContinuousOnInterval_flux_of_integrableOn hb hφ (integrableOn_of_memLp_top hf)

/-- Interior differentiability of a weak solution at every $x \in (a, c)$. -/
theorem IsWeakSolutionOn.differentiableAt {a c p : ℝ} {b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {f u : ℝ → ℝ}
    (hsol : IsWeakSolutionOn a c p b φ f u) (hb : ContinuousOn b (Set.Icc a c))
    (hφ : ContinuousOn (Function.uncurry φ) (Set.Icc a c ×ˢ Set.univ))
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo a c))) {x : ℝ} (hx : x ∈ Set.Ioo a c) :
    DifferentiableAt ℝ u x :=
  ((hsol.contDiffOn hb hφ hf).differentiableOn one_ne_zero).differentiableAt
    (Icc_mem_nhds hx.1 hx.2)

/-- Agreement of `derivWithin u (Set.Icc a c)` with `deriv u` at interior points $x \in (a, c)$. -/
theorem IsWeakSolutionOn.derivWithin_eq_deriv {a c p : ℝ} {b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {f u : ℝ → ℝ} (_ : IsWeakSolutionOn a c p b φ f u) {x : ℝ} (hx : x ∈ Set.Ioo a c) :
    derivWithin u (Set.Icc a c) x = deriv u x :=
  derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)

/-- Any $C^1([a, c])$ function $u$ represents a Sobolev class on $(a, c)$ whose weak gradient agrees
almost everywhere with `derivWithin u (Set.Icc a c)`. -/
theorem gradient_ae_eq_derivWithin_of_contDiffOn {a c : ℝ} (hab : a < c) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Set.Icc a c)) {U : TauCeti.W1p volume (openInterval a c) q}
    (hU : TauCeti.W1p.value U =ᵐ[volume.restrict (Set.Ioo a c)] u) :
    TauCeti.W1p.gradient U =ᵐ[volume.restrict (Set.Ioo a c)] derivWithin u (Set.Icc a c) := by
  have hdu_cont := hu.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hgrad_eq : Set.EqOn (_root_.gradient u) (derivWithin u (Set.Icc a c)) (Set.Ioo a c) :=
    fun x hx ↦ (gradient_real_eq_deriv u x).trans
      (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm
  have hv_lp : MemLp u q (volume.restrict (openInterval a c)) :=
    hu.continuousOn.memLp_restrict_of_subset_isCompact (μ := volume) isCompact_Icc measurableSet_Ioo
      Set.Ioo_subset_Icc_self q
  have hg_lp : MemLp (_root_.gradient u) q (volume.restrict (openInterval a c)) :=
    (hdu_cont.memLp_restrict_of_subset_isCompact (μ := volume) isCompact_Icc measurableSet_Ioo
      Set.Ioo_subset_Icc_self q).ae_eq
      (Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioo) fun x hx ↦ (hgrad_eq hx).symm)
  obtain ⟨V, hV_val, hV_grad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (mu := volume) (Omega := openInterval a c) (p := q) (hu.mono Set.Ioo_subset_Icc_self)
    hv_lp hg_lp
  rw [TauCeti.W1p.ext_value (Lp.ext (hU.trans hV_val.symm))]
  filter_upwards [hV_grad, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
  exact hx.trans (hgrad_eq hxIoo)

/-- Converse 1D regularity: any $u \in C^1([a, c])$ satisfying the integral flux identity on
$[a, c]$ with $f \in L^1(a, c)$ is a Sobolev weak solution on $(a, c)$. -/
theorem isWeakSolutionOn_of_contDiffOn_flux_of_integrableOn {a c p : ℝ} {b : ℝ → ℝ}
    {φ : ℝ → ℝ → ℝ} {f u : ℝ → ℝ} (hab : a < c) (hp : 1 < p) (hb : ContinuousOn b (Set.Icc a c))
    (hφ : ContinuousOn (Function.uncurry φ) (Set.Icc a c ×ˢ Set.univ))
    (hf : IntegrableOn f (Set.Ioo a c) volume) (hu : ContDiffOn ℝ 1 u (Set.Icc a c))
    (hflux : ∀ s ∈ Set.Icc a c, ∀ t ∈ Set.Icc a c,
      pLaplaceFlux p (derivWithin u (Set.Icc a c) t) -
          pLaplaceFlux p (derivWithin u (Set.Icc a c) s) =
        ∫ x in s..t, (-b x * derivWithin u (Set.Icc a c) x + φ x (u x) - f x)) :
    IsWeakSolutionOn a c p b φ f u := by
  have hdu_cont := hu.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hv_lp : MemLp u (sobolevExp p) (volume.restrict (openInterval a c)) :=
    hu.continuousOn.memLp_restrict_of_subset_isCompact (μ := volume) isCompact_Icc measurableSet_Ioo
      Set.Ioo_subset_Icc_self (sobolevExp p)
  have hgrad_eq : Set.EqOn (_root_.gradient u) (derivWithin u (Set.Icc a c)) (Set.Ioo a c) :=
    fun x hx ↦ (gradient_real_eq_deriv u x).trans
      (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm
  have hg_lp : MemLp (_root_.gradient u) (sobolevExp p) (volume.restrict (openInterval a c)) :=
    (hdu_cont.memLp_restrict_of_subset_isCompact (μ := volume) isCompact_Icc measurableSet_Ioo
      Set.Ioo_subset_Icc_self (sobolevExp p)).ae_eq
      (Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioo) fun x hx ↦ (hgrad_eq hx).symm)
  obtain ⟨U, hU_val, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (mu := volume) (Omega := openInterval a c) (p := sobolevExp p)
    (hu.mono Set.Ioo_subset_Icc_self) hv_lp hg_lp
  have hU_grad := gradient_ae_eq_derivWithin_of_contDiffOn hab hu hU_val
  rw [isWeakSolutionOn_iff]
  refine ⟨hab, hp, hu.continuousOn, U, hU_val, ?_⟩
  set Φu : ℝ → ℝ := fun x ↦ pLaplaceFlux p (derivWithin u (Set.Icc a c) x)
  set Su : ℝ → ℝ := fun x ↦ -b x * derivWithin u (Set.Icc a c) x + φ x (u x) - f x
  have hΦu_cont : ContinuousOn Φu (Set.Icc a c) :=
    (continuous_pLaplaceFlux hp).comp_continuousOn hdu_cont
  have hbu_int : IntegrableOn (fun x ↦ b x * derivWithin u (Set.Icc a c) x) (Set.Ioo a c) volume :=
    (hb.mul hdu_cont).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hφu_int : IntegrableOn (fun x ↦ φ x (u x)) (Set.Ioo a c) volume :=
    (continuousOn_reaction_comp hφ hu.continuousOn).integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have hSu_int := integrableOn_source_rhs hb hφ hu.continuousOn hdu_cont hf
  have hΦu_weak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo a c, isOpen_Ioo⟩ Φu Su 1 := by
    have hprim := (TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Set.Ioo a c, isOpen_Ioo⟩)
      (v := (1 : ℝ)) (Φu a)).add (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hSu_int)
    rw [show (fun _ : ℝ ↦ (0 : ℝ)) + Su = Su from zero_add Su] at hprim
    refine hprim.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp only [Pi.add_apply]
    linarith [hflux a (Set.left_mem_Icc.mpr hab.le) t (Set.Ioo_subset_Icc_self ht)]
  set Sset : Set (TauCeti.W1p volume (openInterval a c) (sobolevExp p)) :=
    {v | (∫ x in Set.Ioo a c, Φu x * TauCeti.W1p.gradient v x) -
        (∫ x in Set.Ioo a c, b x * derivWithin u (Set.Icc a c) x * TauCeti.W1p.value v x) +
        (∫ x in Set.Ioo a c, φ x (u x) * TauCeti.W1p.value v x) =
      ∫ x in Set.Ioo a c, f x * TauCeti.W1p.value v x}
  have hclosed : IsClosed Sset := isClosed_eq
    (((continuous_setIntegral_mul_gradient hab hΦu_cont).sub
      (continuous_setIntegral_mul_value hab hbu_int)).add
      (continuous_setIntegral_mul_value hab hφu_int))
    (continuous_setIntegral_mul_value hab hf)
  have htest : ∀ ψ : 𝓓(openInterval a c, ℝ),
      TauCeti.W1p.ofTestFunctionₗ volume (openInterval a c) (sobolevExp p) ψ ∈ Sset := fun ψ ↦ by
    let wψ := TauCeti.W1p.ofTestFunctionₗ volume (openInterval a c) (sobolevExp p) ψ
    have hibp := hΦu_weak.integral_deriv_smul_eq_sub hSu_int hΦu_cont EventuallyEq.rfl hab.le
      (ψ.contDiff.of_le (by simp))
    have hψa : (ψ : ℝ → ℝ) a = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ (ψ.tsupport_subset h).1.ne rfl
    have hψc : (ψ : ℝ → ℝ) c = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ (ψ.tsupport_subset h).2.ne rfl
    rw [hψa, hψc, zero_smul, zero_smul, sub_zero, zero_sub,
      intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hibp
    have hval_ae := TauCeti.W1p.value_ofTestFunctionₗ_ae
      (mu := volume) (Omega := openInterval a c) (p := sobolevExp p) ψ
    have hgrad_ae :
        TauCeti.W1p.gradient wψ =ᵐ[volume.restrict (Set.Ioo a c)] deriv (ψ : ℝ → ℝ) := by
      dsimp only [wψ]; rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      exact (TauCeti.gradientTestFunctionLp_apply_ae
        (mu := volume) (Omega := openInterval a c) (sobolevExp p) ψ).mono fun x hx ↦
          hx.trans (gradient_real_eq_deriv _ x)
    change (∫ x in Set.Ioo a c, Φu x * TauCeti.W1p.gradient wψ x) -
      (∫ x in Set.Ioo a c, b x * derivWithin u (Set.Icc a c) x * TauCeti.W1p.value wψ x) +
      (∫ x in Set.Ioo a c, φ x (u x) * TauCeti.W1p.value wψ x) =
      ∫ x in Set.Ioo a c, f x * TauCeti.W1p.value wψ x
    have hT1 : (∫ x in Set.Ioo a c, Φu x * TauCeti.W1p.gradient wψ x) =
        ∫ x in Set.Ioo a c, deriv (ψ : ℝ → ℝ) x • Φu x :=
      integral_congr_ae (hgrad_ae.mono fun x hx ↦ by dsimp only; rw [hx, smul_eq_mul, mul_comm])
    have mul_val : ∀ F : ℝ → ℝ, (∫ x in Set.Ioo a c, F x * TauCeti.W1p.value wψ x) =
        ∫ x in Set.Ioo a c, F x * (ψ : ℝ → ℝ) x := fun F ↦
      integral_congr_ae (hval_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hT1, mul_val (fun x ↦ b x * derivWithin u (Set.Icc a c) x),
      mul_val (fun x ↦ φ x (u x)), mul_val f, hibp]
    obtain ⟨Mψ, hMψ⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
    have mul_ψ : ∀ {h : ℝ → ℝ}, IntegrableOn h (Set.Ioo a c) volume →
        IntegrableOn (fun x ↦ h x * (ψ : ℝ → ℝ) x) (Set.Ioo a c) volume := fun hh ↦
      (hh.norm.const_mul Mψ).mono' (hh.aestronglyMeasurable.mul ψ.continuous.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ by
          rw [norm_mul, mul_comm Mψ]; exact mul_le_mul_of_nonneg_left (hMψ x) (norm_nonneg _))
    have hrhs : ∫ x in Set.Ioo a c, (ψ : ℝ → ℝ) x • Su x =
        -(∫ x in Set.Ioo a c, b x * derivWithin u (Set.Icc a c) x * (ψ : ℝ → ℝ) x) +
          (∫ x in Set.Ioo a c, φ x (u x) * (ψ : ℝ → ℝ) x) -
          ∫ x in Set.Ioo a c, f x * (ψ : ℝ → ℝ) x := by
      have hcongr : ∫ x in Set.Ioo a c, (ψ : ℝ → ℝ) x • Su x =
          ∫ x in Set.Ioo a c,
            ((-(fun x ↦ b x * derivWithin u (Set.Icc a c) x * (ψ : ℝ → ℝ) x)) +
              fun x ↦ φ x (u x) * (ψ : ℝ → ℝ) x) x - f x * (ψ : ℝ → ℝ) x :=
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          simp only [Su, smul_eq_mul, Pi.add_apply, Pi.neg_apply]; ring)
      rw [hcongr, integral_sub ((mul_ψ hbu_int).neg.add (mul_ψ hφu_int)) (mul_ψ hf)]
      simp only [Pi.add_apply]
      rw [integral_add (mul_ψ hbu_int).neg (mul_ψ hφu_int)]
      simp only [Pi.neg_apply, integral_neg]
    linarith
  intro η
  have hmem : (∫ x in Set.Ioo a c, Φu x * TauCeti.W1p.gradient η.1 x) -
      (∫ x in Set.Ioo a c, b x * derivWithin u (Set.Icc a c) x * TauCeti.W1p.value η.1 x) +
      (∫ x in Set.Ioo a c, φ x (u x) * TauCeti.W1p.value η.1 x) =
      ∫ x in Set.Ioo a c, f x * TauCeti.W1p.value η.1 x :=
    TauCeti.w1p0Submodule_subset_of_isClosed hclosed htest η.2
  have h1 : (∫ x in Set.Ioo a c, pLaplaceFlux p (TauCeti.W1p.gradient U x) *
        TauCeti.W1p.gradient η.1 x) = ∫ x in Set.Ioo a c, Φu x * TauCeti.W1p.gradient η.1 x :=
    integral_congr_ae (hU_grad.mono fun x hx ↦ by dsimp only [Φu]; rw [hx])
  have h2 : (∫ x in Set.Ioo a c, b x * TauCeti.W1p.gradient U x * TauCeti.W1p.value η.1 x) =
      ∫ x in Set.Ioo a c, b x * derivWithin u (Set.Icc a c) x * TauCeti.W1p.value η.1 x :=
    integral_congr_ae (hU_grad.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [h1, h2]; exact hmem

/-- Converse 1D regularity for bounded sources $f \in L^\infty(a, c)$: any $u \in C^1([a, c])$
satisfying the integral flux identity on $[a, c]$ is a Sobolev weak solution on $(a, c)$. -/
theorem isWeakSolutionOn_of_contDiffOn_flux {a c p : ℝ} {b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {f u : ℝ → ℝ}
    (hab : a < c) (hp : 1 < p) (hb : ContinuousOn b (Set.Icc a c))
    (hφ : ContinuousOn (Function.uncurry φ) (Set.Icc a c ×ˢ Set.univ))
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo a c))) (hu : ContDiffOn ℝ 1 u (Set.Icc a c))
    (hflux : ∀ s ∈ Set.Icc a c, ∀ t ∈ Set.Icc a c,
      pLaplaceFlux p (derivWithin u (Set.Icc a c) t) -
          pLaplaceFlux p (derivWithin u (Set.Icc a c) s) =
        ∫ x in s..t, (-b x * derivWithin u (Set.Icc a c) x + φ x (u x) - f x)) :
    IsWeakSolutionOn a c p b φ f u :=
  isWeakSolutionOn_of_contDiffOn_flux_of_integrableOn hab hp hb hφ (integrableOn_of_memLp_top hf)
    hu hflux

/-- Equivalence between `IsWeakSolutionOn` and the $C^1([a, c])$ Carathéodory flux formulation
under $b \in C([a, c])$, $\varphi \in C([a, c] \times \mathbb{R})$, and $f \in L^\infty(a, c)$. -/
theorem isWeakSolutionOn_iff_contDiffOn_flux {a c p : ℝ} {b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {f u : ℝ → ℝ}
    (hab : a < c) (hp : 1 < p) (hb : ContinuousOn b (Set.Icc a c))
    (hφ : ContinuousOn (Function.uncurry φ) (Set.Icc a c ×ˢ Set.univ))
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo a c))) :
    IsWeakSolutionOn a c p b φ f u ↔
      ContDiffOn ℝ 1 u (Set.Icc a c) ∧
        ∀ s ∈ Set.Icc a c, ∀ t ∈ Set.Icc a c,
          pLaplaceFlux p (derivWithin u (Set.Icc a c) t) -
              pLaplaceFlux p (derivWithin u (Set.Icc a c) s) =
            ∫ x in s..t, (-b x * derivWithin u (Set.Icc a c) x + φ x (u x) - f x) :=
  ⟨fun h ↦ ⟨h.contDiffOn hb hφ hf,
      fun s hs t ht ↦ h.flux_sub_eq_intervalIntegral (s := s) (t := t) hb hφ hf hs ht⟩,
    fun ⟨hu, hflux⟩ ↦ isWeakSolutionOn_of_contDiffOn_flux hab hp hb hφ hf hu hflux⟩

/-- Piecewise / countable-exception classical ODE constructor for `IsWeakSolutionOn` under
$f \in L^1(a, c)$: if $u \in C^1([a, c])$ satisfies the classical ODE off a countable set
$S \subset \mathbb{R}$, then $u$ is a weak solution on $(a, c)$. -/
theorem isWeakSolutionOn_of_hasDerivAt_off_countable_of_integrableOn {a c p : ℝ} {b : ℝ → ℝ}
    {φ : ℝ → ℝ → ℝ} {f u : ℝ → ℝ} {S : Set ℝ} (hab : a < c) (hp : 1 < p)
    (hb : ContinuousOn b (Set.Icc a c))
    (hφ : ContinuousOn (Function.uncurry φ) (Set.Icc a c ×ˢ Set.univ))
    (hf : IntegrableOn f (Set.Ioo a c) volume) (hu : ContDiffOn ℝ 1 u (Set.Icc a c))
    (hS : S.Countable) (hode : ∀ x ∈ Set.Ioo a c \ S,
      HasDerivAt (fun t ↦ pLaplaceFlux p (deriv u t)) (-b x * deriv u x + φ x (u x) - f x) x) :
    IsWeakSolutionOn a c p b φ f u := by
  refine isWeakSolutionOn_of_contDiffOn_flux_of_integrableOn hab hp hb hφ hf hu fun s hs t ht ↦ ?_
  have hdu_cont := hu.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  set Φu : ℝ → ℝ := fun x ↦ pLaplaceFlux p (derivWithin u (Set.Icc a c) x)
  set Su : ℝ → ℝ := fun x ↦ -b x * derivWithin u (Set.Icc a c) x + φ x (u x) - f x
  have hΦu_cont : ContinuousOn Φu (Set.Icc a c) :=
    (continuous_pLaplaceFlux hp).comp_continuousOn hdu_cont
  have hSu_int := integrableOn_source_rhs hb hφ hu.continuousOn hdu_cont hf
  have hSu_ii : IntervalIntegrable Su volume s t :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hSu_int).mono_set
      (Set.uIcc_subset_uIcc (Set.uIcc_of_le hab.le ▸ hs) (Set.uIcc_of_le hab.le ▸ ht))
  exact (MeasureTheory.integral_eq_of_hasDerivAt_off_countable Φu Su hS
    (hΦu_cont.mono (Set.uIcc_subset_Icc hs ht)) (fun x hx ↦ by
      have hxIoo : x ∈ Set.Ioo a c :=
        ⟨(le_min hs.1 ht.1).trans_lt hx.1.1, hx.1.2.trans_le (max_le hs.2 ht.2)⟩
      have hd := hode x ⟨hxIoo, hx.2⟩
      have hev : (fun r ↦ pLaplaceFlux p (deriv u r)) =ᶠ[𝓝 x] Φu :=
        Filter.eventually_of_mem (Ioo_mem_nhds hxIoo.1 hxIoo.2) fun r hr ↦ by
          dsimp only [Φu]; rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
      rw [show -b x * deriv u x + φ x (u x) - f x = Su x by
        dsimp only [Su]; rw [derivWithin_of_mem_nhds (Icc_mem_nhds hxIoo.1 hxIoo.2)]] at hd
      exact hd.congr_of_eventuallyEq hev.symm) hSu_ii).symm

/-- Piecewise / countable-exception classical ODE constructor for `IsWeakSolutionOn` under
$f \in L^\infty(a, c)$. -/
theorem isWeakSolutionOn_of_hasDerivAt_off_countable {a c p : ℝ} {b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {f u : ℝ → ℝ} {S : Set ℝ} (hab : a < c) (hp : 1 < p) (hb : ContinuousOn b (Set.Icc a c))
    (hφ : ContinuousOn (Function.uncurry φ) (Set.Icc a c ×ˢ Set.univ))
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo a c))) (hu : ContDiffOn ℝ 1 u (Set.Icc a c))
    (hS : S.Countable) (hode : ∀ x ∈ Set.Ioo a c \ S,
      HasDerivAt (fun t ↦ pLaplaceFlux p (deriv u t)) (-b x * deriv u x + φ x (u x) - f x) x) :
    IsWeakSolutionOn a c p b φ f u :=
  isWeakSolutionOn_of_hasDerivAt_off_countable_of_integrableOn hab hp hb hφ
    (integrableOn_of_memLp_top hf) hu hS hode

/-! ### Structural, boundary, uniqueness, and symmetry properties -/

/-- Any Sobolev class on $(a, c)$ whose continuous representative on $[a, c]$ vanishes at both
endpoints belongs to `TauCeti.w1p0Submodule`. -/
theorem mem_w1p0Submodule_of_continuousOn_zero_endpoints {a c p : ℝ} (hab : a < c) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc a c)) (hua : u a = 0) (huc : u c = 0)
    {U : TauCeti.W1p volume (openInterval a c) (sobolevExp p)}
    (hU : TauCeti.W1p.value U =ᵐ[volume.restrict (Set.Ioo a c)] u) :
    U ∈ TauCeti.w1p0Submodule volume (openInterval a c) (sobolevExp p) := by
  refine TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (sobolevExp_ne_top p)
    (Metric.isBounded_Ioo a c) (by simpa [closure_Ioo hab.ne] using hu) ?_ hU
  intro x hx; rw [coe_openInterval, frontier_Ioo hab] at hx
  rcases hx with rfl | rfl <;> assumption

/-- For any `IsDirichletWeakSolution`, every Sobolev representative on $(-1, 1)$ lies in
`TauCeti.w1p0Submodule`. -/
theorem IsDirichletWeakSolution.mem_w1p0 {p : ℝ} {b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {f u : ℝ → ℝ}
    (h : IsDirichletWeakSolution p b φ f u)
    {U : TauCeti.W1p volume unitOpenInterval (sobolevExp p)}
    (hU : TauCeti.W1p.value U =ᵐ[volume.restrict (Set.Ioo (-1) 1)] u) :
    U ∈ TauCeti.w1p0Submodule volume unitOpenInterval (sobolevExp p) := by
  obtain ⟨hsol, hu_neg, hu_pos⟩ := isDirichletWeakSolution_iff.mp h
  obtain ⟨_, _, hu_cont, _⟩ := isWeakSolutionOn_iff.mp hsol
  exact mem_w1p0Submodule_of_continuousOn_zero_endpoints (by norm_num) hu_cont hu_neg hu_pos hU

/-- Subinterval restriction: a weak solution on $(a, c)$ restricts to a weak solution on every
nonempty subinterval $(a', c') \subseteq (a, c)$. -/
theorem IsWeakSolutionOn.mono_Icc {a c a' c' p : ℝ} {b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {f u : ℝ → ℝ}
    (hsol : IsWeakSolutionOn a c p b φ f u)
    (ha : a ≤ a') (hac' : a' < c') (hc : c' ≤ c) :
    IsWeakSolutionOn a' c' p b φ f u := by
  obtain ⟨_, hp, hu_cont, U, hU_val, hweak⟩ := isWeakSolutionOn_iff.mp hsol
  have hsub : openInterval a' c' ≤ openInterval a c := openInterval_le_openInterval ha hc
  let U' : TauCeti.W1p volume (openInterval a' c') (sobolevExp p) := TauCeti.W1p.restrictL hsub U
  have hU'_val : TauCeti.W1p.value U' =ᵐ[volume.restrict (Set.Ioo a' c')] u :=
    (TauCeti.W1p.value_restrictL_ae hsub U).trans
      (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo ha hc) hU_val)
  have hU'_grad : TauCeti.W1p.gradient U' =ᵐ[volume.restrict (Set.Ioo a' c')]
      TauCeti.W1p.gradient U := TauCeti.W1p.gradient_restrictL_ae hsub U
  rw [isWeakSolutionOn_iff]
  refine ⟨hac', hp, hu_cont.mono (Set.Icc_subset_Icc ha hc), U', hU'_val, fun η ↦ ?_⟩
  let ηExt : TauCeti.W1p volume (openInterval a c) (sobolevExp p) :=
    (TauCeti.W1p0.extendByZeroL hsub η).1
  have hval_ext : TauCeti.W1p.value ηExt =ᵐ[volume.restrict (Set.Ioo a c)]
      (Set.Ioo a' c').indicator (TauCeti.W1p.value η.1) := by
    dsimp only [ηExt]; rw [TauCeti.W1p0.value_extendByZeroL]
    exact TauCeti.coeFn_extendByZeroLpₗᵢ ℝ
      (measurableSet_Ioo : MeasurableSet (Set.Ioo a' c')).nullMeasurableSet
      (Set.Ioo_subset_Ioo ha hc) _
  have hgrad_ext : TauCeti.W1p.gradient ηExt =ᵐ[volume.restrict (Set.Ioo a c)]
      (Set.Ioo a' c').indicator (TauCeti.W1p.gradient η.1) := by
    dsimp only [ηExt]; rw [TauCeti.W1p0.gradient_extendByZeroL]
    exact TauCeti.coeFn_extendByZeroLpₗᵢ ℝ
      (measurableSet_Ioo : MeasurableSet (Set.Ioo a' c')).nullMeasurableSet
      (Set.Ioo_subset_Ioo ha hc) _
  have ind_int : ∀ (F G hG : ℝ → ℝ),
      G =ᵐ[volume.restrict (Set.Ioo a c)] (Set.Ioo a' c').indicator hG →
      (∫ x in Set.Ioo a c, F x * G x) = ∫ x in Set.Ioo a' c', F x * hG x := fun F G hG hae ↦ by
    have hcongr : (∫ x in Set.Ioo a c, F x * G x) =
        ∫ x in Set.Ioo a c, (Set.Ioo a' c').indicator (fun x ↦ F x * hG x) x :=
      integral_congr_ae (hae.mono fun x hx ↦ by
        dsimp only; rw [hx]; by_cases hmem : x ∈ Set.Ioo a' c' <;> simp [hmem])
    rw [hcongr, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo ha hc)]
  have heq := hweak (TauCeti.W1p0.extendByZeroL hsub η)
  rw [ind_int _ _ _ hgrad_ext, ind_int _ _ _ hval_ext, ind_int _ _ _ hval_ext,
    ind_int _ _ _ hval_ext] at heq
  have h1 : (∫ x in Set.Ioo a' c',
        pLaplaceFlux p (TauCeti.W1p.gradient U' x) * TauCeti.W1p.gradient η.1 x) =
      ∫ x in Set.Ioo a' c',
        pLaplaceFlux p (TauCeti.W1p.gradient U x) * TauCeti.W1p.gradient η.1 x :=
    integral_congr_ae (hU'_grad.mono fun x hx ↦ by dsimp only; rw [hx])
  have h2 : (∫ x in Set.Ioo a' c', b x * TauCeti.W1p.gradient U' x * TauCeti.W1p.value η.1 x) =
      ∫ x in Set.Ioo a' c', b x * TauCeti.W1p.gradient U x * TauCeti.W1p.value η.1 x :=
    integral_congr_ae (hU'_grad.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [h1, h2]; exact heq

/-- Vertical translation invariance when $\varphi \equiv 0$: if $u$ solves on $(a, c)$, then
$x \mapsto u(x) + c_0$ also solves on $(a, c)$ for every constant $c_0 \in \mathbb{R}$. -/
theorem IsWeakSolutionOn.add_const_zero_reaction {a c p : ℝ} {b f u : ℝ → ℝ}
    (hsol : IsWeakSolutionOn a c p b (fun _ _ ↦ 0) f u) (c₀ : ℝ) :
    IsWeakSolutionOn a c p b (fun _ _ ↦ 0) f (fun x ↦ u x + c₀) := by
  obtain ⟨hab, hp, hu_cont, U, hU_val, hweak⟩ := isWeakSolutionOn_iff.mp hsol
  have : IsFiniteMeasure (volume.restrict (openInterval a c : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo a c
  rw [isWeakSolutionOn_iff]
  refine ⟨hab, hp, hu_cont.add continuousOn_const, U + TauCeti.W1p.const c₀, ?_, fun η ↦ ?_⟩
  · filter_upwards [TauCeti.W1p.value_add_const_ae U c₀, hU_val] with x hx1 hx2; rw [hx1, hx2]
  · rw [TauCeti.W1p.gradient_add_const]; simpa using hweak η

/-- The zero function is a weak solution on $(a, c)$ for zero reaction and zero source when
$p > 1$. -/
theorem isWeakSolutionOn_zero {a c p : ℝ} (hab : a < c) (hp : 1 < p) (b : ℝ → ℝ) :
    IsWeakSolutionOn a c p b (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
  have : IsFiniteMeasure (volume.restrict (openInterval a c : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo a c
  rw [isWeakSolutionOn_iff]
  refine ⟨hab, hp, continuousOn_const, TauCeti.W1p.const 0, ?_, fun η ↦ ?_⟩
  · rw [TauCeti.W1p.value_const]
    exact Lp.coeFn_const (sobolevExp p) (volume.restrict (Set.Ioo a c)) (0 : ℝ)
  · rw [TauCeti.W1p.gradient_const]
    have hg0 := Lp.coeFn_zero ℝ (sobolevExp p) (volume.restrict (openInterval a c : Set ℝ))
    have h1 : (∫ x in (openInterval a c : Set ℝ),
        pLaplaceFlux p ((0 : Lp ℝ (sobolevExp p) (volume.restrict (openInterval a c : Set ℝ))) x) *
          TauCeti.W1p.gradient η.1 x) = 0 := by
      rw [integral_congr_ae (hg0.mono fun x hx ↦ show _ = (0 : ℝ) by
        rw [hx, Pi.zero_apply, pLaplaceFlux_zero, zero_mul]), integral_zero]
    have h2 : (∫ x in (openInterval a c : Set ℝ),
        b x * (0 : Lp ℝ (sobolevExp p) (volume.restrict (openInterval a c : Set ℝ))) x *
          TauCeti.W1p.value η.1 x) = 0 := by
      rw [integral_congr_ae (hg0.mono fun x hx ↦ show _ = (0 : ℝ) by
        rw [hx, Pi.zero_apply, mul_zero, zero_mul]), integral_zero]
    change (∫ x in (openInterval a c : Set ℝ),
        pLaplaceFlux p ((0 : Lp ℝ (sobolevExp p) (volume.restrict (openInterval a c : Set ℝ))) x) *
          TauCeti.W1p.gradient η.1 x) -
      (∫ x in (openInterval a c : Set ℝ),
        b x * (0 : Lp ℝ (sobolevExp p) (volume.restrict (openInterval a c : Set ℝ))) x *
          TauCeti.W1p.value η.1 x) + _ = _
    rw [h1, h2]; simp

/-- The zero function is a homogeneous Dirichlet weak solution on $(-1, 1)$ for zero reaction and
zero source when $p > 1$. -/
theorem IsWeakSolution.zero_solution {p : ℝ} (hp : 1 < p) (b : ℝ → ℝ) :
    IsDirichletWeakSolution p b (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) :=
  isDirichletWeakSolution_iff.mpr ⟨isWeakSolutionOn_zero (by norm_num) hp b, rfl, rfl⟩

/-- Reflection symmetry on $(a, c) \mapsto (-c, -a)$: if $u$ solves with $(b, \varphi, f)$ on
$(a, c)$, then $x \mapsto u(-x)$ solves with $(x \mapsto -b(-x), (x, s) \mapsto \varphi(-x, s),
x \mapsto f(-x))$ on $(-c, -a)$. -/
theorem IsWeakSolutionOn.comp_neg {a c p : ℝ} {b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {f u : ℝ → ℝ}
    (hsol : IsWeakSolutionOn a c p b φ f u) :
    IsWeakSolutionOn (-c) (-a) p (fun x ↦ -b (-x)) (fun x s ↦ φ (-x) s)
      (fun x ↦ f (-x)) (fun x ↦ u (-x)) := by
  obtain ⟨hab, hp, hu_cont, U, hU_val, hweak⟩ := isWeakSolutionOn_iff.mp hsol
  let gNeg : ℝ ≃ᵃⁱ[ℝ] ℝ := (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv
  have hgNeg_apply : ∀ x : ℝ, gNeg x = -x := fun _ ↦ rfl
  have hUV : (openInterval (-c) (-a) : Set ℝ) = gNeg ⁻¹' (openInterval a c : Set ℝ) := by
    ext x; simp only [coe_openInterval, Set.mem_preimage, hgNeg_apply, Set.mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hVU : (openInterval a c : Set ℝ) = gNeg ⁻¹' (openInterval (-c) (-a) : Set ℝ) := by
    ext x; simp only [coe_openInterval, Set.mem_preimage, hgNeg_apply, Set.mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  let Uneg := TauCeti.W1p.compAffineIsometryEquivL gNeg hUV U
  have hmp : MeasurePreserving gNeg (volume.restrict (Set.Ioo (-c) (-a)))
      (volume.restrict (Set.Ioo a c)) := by
    have hUV' : Set.Ioo (-c) (-a) = (LinearIsometryEquiv.neg ℝ) ⁻¹' Set.Ioo a c := hUV
    rw [hUV']
    exact (LinearIsometryEquiv.neg ℝ).measurePreserving.restrict_preimage measurableSet_Ioo
  have hUneg_val : TauCeti.W1p.value Uneg =ᵐ[volume.restrict (Set.Ioo (-c) (-a))] fun x ↦ u (-x) :=
    (TauCeti.W1p.value_compAffineIsometryEquivL_ae gNeg hUV U).trans
      (hmp.quasiMeasurePreserving.ae hU_val)
  have hUneg_grad : TauCeti.W1p.gradient Uneg =ᵐ[volume.restrict (Set.Ioo (-c) (-a))]
      fun x ↦ -(TauCeti.W1p.gradient U (-x)) :=
    TauCeti.W1p.gradient_compAffineIsometryEquivL_ae gNeg hUV U
  rw [isWeakSolutionOn_iff]
  refine ⟨by linarith, hp, hu_cont.comp continuousOn_neg (fun x hx ↦ ⟨by linarith [hx.2],
    by linarith [hx.1]⟩), Uneg, hUneg_val, fun η ↦ ?_⟩
  let ηNeg : TauCeti.W1p0 volume (openInterval a c) (sobolevExp p) :=
    ⟨TauCeti.W1p.compAffineIsometryEquivL gNeg hVU η.1,
      TauCeti.W1p.compAffineIsometryEquivL_mem_w1p0Submodule gNeg hVU η.2⟩
  have hη_val :
      TauCeti.W1p.value ηNeg.1 =ᵐ[volume.restrict (Set.Ioo a c)]
        fun y ↦ TauCeti.W1p.value η.1 (-y) :=
    TauCeti.W1p.value_compAffineIsometryEquivL_ae gNeg hVU η.1
  have hη_grad :
      TauCeti.W1p.gradient ηNeg.1 =ᵐ[volume.restrict (Set.Ioo a c)]
        fun y ↦ -(TauCeti.W1p.gradient η.1 (-y)) :=
    TauCeti.W1p.gradient_compAffineIsometryEquivL_ae gNeg hVU η.1
  have neg_int : ∀ H : ℝ → ℝ, (∫ x in Set.Ioo (-c) (-a), H (-x)) = ∫ y in Set.Ioo a c, H y :=
    fun H ↦ by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -c ≤ -a),
        intervalIntegral.integral_comp_neg, neg_neg, neg_neg,
        intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  have heq := hweak ηNeg
  have hI1 : (∫ x in Set.Ioo (-c) (-a),
      pLaplaceFlux p (TauCeti.W1p.gradient Uneg x) * TauCeti.W1p.gradient η.1 x) =
      ∫ y in Set.Ioo a c,
        pLaplaceFlux p (TauCeti.W1p.gradient U y) * TauCeti.W1p.gradient ηNeg.1 y := by
    have hc1 : (∫ x in Set.Ioo (-c) (-a),
        pLaplaceFlux p (TauCeti.W1p.gradient Uneg x) * TauCeti.W1p.gradient η.1 x) =
        ∫ x in Set.Ioo (-c) (-a),
          pLaplaceFlux p (TauCeti.W1p.gradient U (-x)) * (-(TauCeti.W1p.gradient η.1 (-(-x)))) :=
      integral_congr_ae (hUneg_grad.mono fun x hx ↦ by
        dsimp only at hx ⊢; rw [hx, pLaplaceFlux_neg, neg_neg, neg_mul, mul_neg])
    rw [hc1, neg_int (fun y ↦ pLaplaceFlux p (TauCeti.W1p.gradient U y) *
      (-(TauCeti.W1p.gradient η.1 (-y))))]
    exact integral_congr_ae (hη_grad.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])
  have hI2 : (∫ x in Set.Ioo (-c) (-a),
      (-b (-x)) * TauCeti.W1p.gradient Uneg x * TauCeti.W1p.value η.1 x) =
      ∫ y in Set.Ioo a c, b y * TauCeti.W1p.gradient U y * TauCeti.W1p.value ηNeg.1 y := by
    have hc2 : (∫ x in Set.Ioo (-c) (-a),
        (-b (-x)) * TauCeti.W1p.gradient Uneg x * TauCeti.W1p.value η.1 x) =
        ∫ x in Set.Ioo (-c) (-a),
          b (-x) * TauCeti.W1p.gradient U (-x) * TauCeti.W1p.value η.1 (-(-x)) :=
      integral_congr_ae (hUneg_grad.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, neg_neg]; ring)
    rw [hc2, neg_int (fun y ↦ b y * TauCeti.W1p.gradient U y * TauCeti.W1p.value η.1 (-y))]
    exact integral_congr_ae (hη_val.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])
  have mul_val : ∀ F : ℝ → ℝ,
      (∫ x in Set.Ioo (-c) (-a), F (-x) * TauCeti.W1p.value η.1 x) =
      ∫ y in Set.Ioo a c, F y * TauCeti.W1p.value ηNeg.1 y := fun F ↦ by
    have hc : (∫ x in Set.Ioo (-c) (-a), F (-x) * TauCeti.W1p.value η.1 x) =
        ∫ x in Set.Ioo (-c) (-a), F (-x) * TauCeti.W1p.value η.1 (-(-x)) := by simp_rw [neg_neg]
    rw [hc, neg_int (fun y ↦ F y * TauCeti.W1p.value η.1 (-y))]
    exact integral_congr_ae (hη_val.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])
  rw [hI1, hI2, mul_val (fun y ↦ φ y (u y)), mul_val f]; exact heq

/-- Reflection symmetry on $(-1, 1)$: if $u$ solves with $(b, \varphi, f)$, then
$x \mapsto u(-x)$ solves with $(x \mapsto -b(-x), (x, s) \mapsto \varphi(-x, s),
x \mapsto f(-x))$. -/
theorem IsWeakSolution.comp_neg {p : ℝ} {b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {f u : ℝ → ℝ}
    (hsol : IsWeakSolution p b φ f u) :
    IsWeakSolution p (fun x ↦ -b (-x)) (fun x s ↦ φ (-x) s)
      (fun x ↦ f (-x)) (fun x ↦ u (-x)) := by
  rw [isWeakSolution_iff] at hsol ⊢; simpa using hsol.comp_neg

/-- Reflection symmetry for homogeneous Dirichlet weak solutions on $(-1, 1)$. -/
theorem IsDirichletWeakSolution.comp_neg {p : ℝ} {b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {f u : ℝ → ℝ}
    (hsol : IsDirichletWeakSolution p b φ f u) :
    IsDirichletWeakSolution p (fun x ↦ -b (-x)) (fun x s ↦ φ (-x) s)
      (fun x ↦ f (-x)) (fun x ↦ u (-x)) := by
  obtain ⟨hw, hm1, hp1⟩ := isDirichletWeakSolution_iff.mp hsol
  exact isDirichletWeakSolution_iff.mpr ⟨by simpa using hw.comp_neg, by simpa using hp1,
    by simpa using hm1⟩

/-- Source uniqueness on $(a, c)$: if $u$ and $v$ solve `IsWeakSolutionOn` with locally integrable
sources $f$ and $g$ and agree everywhere on $(a, c)$, then $f = g$ a.e. on $(a, c)$. -/
theorem IsWeakSolutionOn.source_ae_eq_of_eqOn_of_locallyIntegrableOn {a c p : ℝ}
    {b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {f g u v : ℝ → ℝ}
    (hu : IsWeakSolutionOn a c p b φ f u) (hv : IsWeakSolutionOn a c p b φ g v)
    (hf : LocallyIntegrableOn f (Set.Ioo a c) volume)
    (hg : LocallyIntegrableOn g (Set.Ioo a c) volume) (heq : Set.EqOn u v (Set.Ioo a c)) :
    f =ᵐ[volume.restrict (Set.Ioo a c)] g := by
  obtain ⟨_, _, _, U, hU_val, hweakU⟩ := isWeakSolutionOn_iff.mp hu
  obtain ⟨_, _, _, V, hV_val, hweakV⟩ := isWeakSolutionOn_iff.mp hv
  have hUV : U = V := TauCeti.W1p.ext_value (Lp.ext (by
    filter_upwards [hU_val, hV_val, ae_restrict_mem measurableSet_Ioo] with x hxu hxv hx
    exact hxu.trans ((heq hx).trans hxv.symm)))
  subst hUV
  have hdiff_zero : ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → tsupport ψ ⊆ Set.Ioo a c →
      HasCompactSupport ψ → ∫ x, ψ x • (f x - g x) = 0 := fun ψ hψ hsupp hcs ↦ by
    let φt : 𝓓(openInterval a c, ℝ) := ⟨ψ, hψ, hcs, hsupp⟩
    let η : TauCeti.W1p0 volume (openInterval a c) (sobolevExp p) :=
      ⟨TauCeti.W1p.ofTestFunctionₗ volume (openInterval a c) (sobolevExp p) φt,
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φt⟩
    have hval_ae : TauCeti.W1p.value η.1 =ᵐ[volume.restrict (Set.Ioo a c)] ψ :=
      TauCeti.W1p.value_ofTestFunctionₗ_ae φt
    have heqU := hweakU η; have heqV := hweakV η
    have hφ_eq : (∫ x in Set.Ioo a c, φ x (u x) * TauCeti.W1p.value η.1 x) =
        ∫ x in Set.Ioo a c, φ x (v x) * TauCeti.W1p.value η.1 x :=
      integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
        dsimp only; rw [heq hx])
    rw [hφ_eq] at heqU
    have hfg_eq : (∫ x in Set.Ioo a c, f x * ψ x) = ∫ x in Set.Ioo a c, g x * ψ x := by
      have hf1 : (∫ x in Set.Ioo a c, f x * TauCeti.W1p.value η.1 x) =
          ∫ x in Set.Ioo a c, f x * ψ x :=
        integral_congr_ae (hval_ae.mono fun x hx ↦ by dsimp only; rw [hx])
      have hg1 : (∫ x in Set.Ioo a c, g x * TauCeti.W1p.value η.1 x) =
          ∫ x in Set.Ioo a c, g x * ψ x :=
        integral_congr_ae (hval_ae.mono fun x hx ↦ by dsimp only; rw [hx])
      linarith [heqU.symm.trans heqV]
    change ∫ x, (φt : ℝ → ℝ) x • (f x - g x) = 0
    rw [← TauCeti.setIntegral_smul_eq_integral_smul φt]
    change ∫ x in Set.Ioo a c, ψ x * (f x - g x) = 0
    have hint_f : IntegrableOn (fun x ↦ ψ x * f x) (Set.Ioo a c) volume :=
      ((hf.integrable_smul_left_of_hasCompactSupport hψ.continuous hcs hsupp).congr
        (Filter.Eventually.of_forall fun _ ↦ smul_eq_mul _ _)).integrableOn
    have hint_g : IntegrableOn (fun x ↦ ψ x * g x) (Set.Ioo a c) volume :=
      ((hg.integrable_smul_left_of_hasCompactSupport hψ.continuous hcs hsupp).congr
        (Filter.Eventually.of_forall fun _ ↦ smul_eq_mul _ _)).integrableOn
    have hc : (∫ x in Set.Ioo a c, ψ x * (f x - g x)) = ∫ x in Set.Ioo a c, ψ x * f x - ψ x * g x :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)
    rw [hc, integral_sub hint_f hint_g,
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm (ψ x) (f x)),
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm (ψ x) (g x)),
      hfg_eq, sub_self]
  have hae0 := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.sub hg)
    fun ψ hψ hcs hsupp ↦ hdiff_zero ψ hψ hsupp hcs
  exact (ae_restrict_iff' measurableSet_Ioo).mpr
    (hae0.mono fun _ hx hxIoo ↦ sub_eq_zero.mp (hx hxIoo))

/-- Source uniqueness on $(a, c)$ for $f, g \in L^\infty(a, c)$: if $u$ and $v$ solve
`IsWeakSolutionOn` and agree on $(a, c)$, then $f = g$ a.e. on $(a, c)$. -/
theorem IsWeakSolutionOn.source_ae_eq_of_eqOn {a c p : ℝ}
    {b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {f g u v : ℝ → ℝ}
    (hu : IsWeakSolutionOn a c p b φ f u) (hv : IsWeakSolutionOn a c p b φ g v)
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo a c)))
    (hg : MemLp g ⊤ (volume.restrict (Set.Ioo a c))) (heq : Set.EqOn u v (Set.Ioo a c)) :
    f =ᵐ[volume.restrict (Set.Ioo a c)] g :=
  hu.source_ae_eq_of_eqOn_of_locallyIntegrableOn hv
    (integrableOn_of_memLp_top hf).locallyIntegrableOn
    (integrableOn_of_memLp_top hg).locallyIntegrableOn heq

/-- Pointwise differentiation of the flux $x \mapsto |u'(x)|^{p-2} u'(x)$ at any interior point
$x_0 \in (a, c)$ where the source $f \in L^1(a, c)$ is continuous. -/
theorem IsWeakSolutionOn.hasDerivAt_flux_of_continuousAt_of_integrableOn {a c p : ℝ}
    {b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {f u : ℝ → ℝ} (hsol : IsWeakSolutionOn a c p b φ f u)
    (hb : ContinuousOn b (Set.Icc a c))
    (hφ : ContinuousOn (Function.uncurry φ) (Set.Icc a c ×ˢ Set.univ))
    (hf : IntegrableOn f (Set.Ioo a c) volume) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a c)
    (hfc : ContinuousAt f x₀) :
    HasDerivAt (fun x ↦ pLaplaceFlux p (deriv u x))
      (-b x₀ * deriv u x₀ + φ x₀ (u x₀) - f x₀) x₀ := by
  obtain ⟨hab, _, hu_cont, _⟩ := isWeakSolutionOn_iff.mp hsol
  have hu_c1 := hsol.contDiffOn_of_integrableOn hb hφ hf
  have hdu_cont := hu_c1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  set Su : ℝ → ℝ := fun x ↦ -b x * derivWithin u (Set.Icc a c) x + φ x (u x) - f x
  have hSu_int := integrableOn_source_rhs hb hφ hu_cont hdu_cont hf
  have hIcc_nhds : Set.Icc a c ∈ 𝓝 x₀ := Icc_mem_nhds hx₀.1 hx₀.2
  have hSu_contAt : ContinuousAt Su x₀ :=
    (((hb.continuousAt hIcc_nhds).neg.mul (hdu_cont.continuousAt hIcc_nhds)).add
      ((continuousOn_reaction_comp hφ hu_cont).continuousAt hIcc_nhds)).sub hfc
  have hSu_ii : IntervalIntegrable Su volume a x₀ :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hSu_int).mono_set
      (Set.uIcc_subset_uIcc (Set.uIcc_of_le hab.le ▸ Set.left_mem_Icc.mpr hab.le)
        (Set.uIcc_of_le hab.le ▸ Set.Ioo_subset_Icc_self hx₀))
  have hd_prim := (intervalIntegral.integral_hasDerivAt_right hSu_ii
    ⟨Set.Ioo a c, Ioo_mem_nhds hx₀.1 hx₀.2, hSu_int.aestronglyMeasurable⟩ hSu_contAt).const_add
    (pLaplaceFlux p (derivWithin u (Set.Icc a c) a))
  rw [show Su x₀ = -b x₀ * deriv u x₀ + φ x₀ (u x₀) - f x₀ by
    dsimp only [Su]; rw [derivWithin_of_mem_nhds hIcc_nhds]] at hd_prim
  refine hd_prim.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx₀.1 hx₀.2] with x hx
  have hftc := hsol.flux_sub_eq_intervalIntegral_of_integrableOn hb hφ hf
    (Set.left_mem_Icc.mpr hab.le) (Set.Ioo_subset_Icc_self hx)
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)] at hftc
  linarith

/-- Pointwise differentiation of the flux $x \mapsto |u'(x)|^{p-2} u'(x)$ at any interior point
$x_0 \in (a, c)$ where $f \in L^\infty(a, c)$ is continuous. -/
theorem IsWeakSolutionOn.hasDerivAt_flux_of_continuousAt {a c p : ℝ} {b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {f u : ℝ → ℝ} (hsol : IsWeakSolutionOn a c p b φ f u) (hb : ContinuousOn b (Set.Icc a c))
    (hφ : ContinuousOn (Function.uncurry φ) (Set.Icc a c ×ˢ Set.univ))
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo a c))) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a c)
    (hfc : ContinuousAt f x₀) :
    HasDerivAt (fun x ↦ pLaplaceFlux p (deriv u x))
      (-b x₀ * deriv u x₀ + φ x₀ (u x₀) - f x₀) x₀ :=
  hsol.hasDerivAt_flux_of_continuousAt_of_integrableOn hb hφ (integrableOn_of_memLp_top hf) hx₀ hfc

end Papers.arxiv_2202_00106
