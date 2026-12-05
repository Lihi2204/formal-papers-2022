module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John. D. Gibbon, Kolluru Venkata Kiran,
   Nadia Bihari Padhan, Rahul Pandit, "An analytical and computational study of the
   incompressible Toner-Tu Equations", arXiv:2206.00414v2, https://arxiv.org/abs/2206.00414,
   DOI: https://doi.org/10.1016/j.physd.2022.133594. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00414.ThreeDimLadder

import PaperLib.Analysis.PDE.PeriodicSolenoidal
import PaperLib.Analysis.Sobolev.PeriodicAgmonMoser
import PaperLib.Analysis.Sobolev.PeriodicIteratedDerivative
import PaperLib.Analysis.Sobolev.PeriodicLogConvexity
import PaperLib.Analysis.Sobolev.PeriodicSpatialAgmon
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Three-Dimensional Higher-Order Sobolev Ladder and `Q_{n,m}` Hierarchy (`n \ge 2`)

This module formalizes the higher-order (`n \ge 1`) 3D Sobolev ladder inequalities,
platform-regularized and unshifted higher-order ratio estimates, inductive `Q_{n,1}` time-average
bounds, and subcritical higher-moment `Q_{n,m}` bounds (`\label{fgt1a}`–`\label{Qn3}`) of
Section 7.1 and Appendix C of `arXiv:2206.00414v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_00414.exists_sobolevH_deriv_le_three`,
  `Papers.arxiv_2206_00414.exists_sobolevH_deriv_le_agmon_three_of_zeroMean`,
  `Papers.arxiv_2206_00414.exists_sobolevH_deriv_le_agmon_three`.
* `Papers.arxiv_2206_00414.exists_timeAvg_sobolevH_succ_div_pow_add_le_three`,
  `Papers.arxiv_2206_00414.exists_timeAvg_sobolevH_succ_div_pow_le_three_of_zeroMean`.
* `Papers.arxiv_2206_00414.exists_timeAvg_threeDimNormQ_one_succ_le`,
  `Papers.arxiv_2206_00414.exists_limsup_timeAvg_threeDimNormQ_one_succ_le`.
* `Papers.arxiv_2206_00414.exists_threeDimNormQ_higher_le`,
  `Papers.arxiv_2206_00414.exists_timeAvg_threeDimNormQ_higher_le`,
  `Papers.arxiv_2206_00414.exists_limsup_timeAvg_threeDimNormQ_higher_le`.

## Source correspondence

* `arxiv-2.tex` (`arXiv:2206.00414v2`):
  * `\label{subsec:est3}` and `\label{appB}` (`\label{fgt1a}`–`\label{Qn3}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_00414

open Filter InnerProductSpace MeasureTheory PeriodicBox Set Topology
open scoped ContDiff Gradient InnerProductSpace Laplacian Pointwise Real

/-! ### 1. Multi-Index Calculus Helpers and 3D Ladder (`\label{fgt1a}`–`\label{fgt2}`) -/

private lemma contDiff_zero_multiPartialDeriv {d n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin d) → E} (hf : ContDiff ℝ n f)
    (α : Fin n → Fin d) : ContDiff ℝ 0 (multiPartialDeriv α f) :=
  (by simpa only [zero_add] using hf : ContDiff ℝ ((0 : WithTop ℕ∞) + n) f).boxMultiPartialDeriv α

private lemma multiPartialDeriv_zero_fn {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    ∀ {n : ℕ} (α : Fin n → Fin d) (x : EuclideanSpace ℝ (Fin d)),
      multiPartialDeriv α (0 : EuclideanSpace ℝ (Fin d) → E) x = 0
  | 0, _, _ => rfl
  | _ + 1, α, x => by
    have hfun : multiPartialDeriv (Fin.tail α) (0 : EuclideanSpace ℝ (Fin d) → E) = 0 :=
      funext fun y ↦ multiPartialDeriv_zero_fn (Fin.tail α) y
    rw [multiPartialDeriv_succ, hfun, coordPartial_zero, Pi.zero_apply]

private lemma multiPartialDeriv_add {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ {n : ℕ} (α : Fin n → Fin d) {f g : EuclideanSpace ℝ (Fin d) → E},
      ContDiff ℝ n f → ContDiff ℝ n g → ∀ x,
        multiPartialDeriv α (fun y ↦ f y + g y) x =
          multiPartialDeriv α f x + multiPartialDeriv α g x
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, α, f, g, hf, hg, x => by
    have hf' : ContDiff ℝ n f := hf.of_le (by norm_cast; omega)
    have hg' : ContDiff ℝ n g := hg.of_le (by norm_cast; omega)
    have hfun : multiPartialDeriv (Fin.tail α) (fun y ↦ f y + g y) =
        fun y ↦ multiPartialDeriv (Fin.tail α) f y + multiPartialDeriv (Fin.tail α) g y :=
      funext fun y ↦ multiPartialDeriv_add (Fin.tail α) hf' hg' y
    have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (1 : WithTop ℕ∞) + n := by norm_cast; omega
    have hdf := ((hcast ▸ hf).boxMultiPartialDeriv (Fin.tail α)).differentiable one_ne_zero x
    have hdg := ((hcast ▸ hg).boxMultiPartialDeriv (Fin.tail α)).differentiable one_ne_zero x
    rw [multiPartialDeriv_succ, hfun, coordPartial_add hdf hdg (α 0)]; rfl

private lemma multiPartialDeriv_sub {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ {n : ℕ} (α : Fin n → Fin d) {f g : EuclideanSpace ℝ (Fin d) → E},
      ContDiff ℝ n f → ContDiff ℝ n g → ∀ x,
        multiPartialDeriv α (fun y ↦ f y - g y) x =
          multiPartialDeriv α f x - multiPartialDeriv α g x
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, α, f, g, hf, hg, x => by
    have hf' : ContDiff ℝ n f := hf.of_le (by norm_cast; omega)
    have hg' : ContDiff ℝ n g := hg.of_le (by norm_cast; omega)
    have hfun : multiPartialDeriv (Fin.tail α) (fun y ↦ f y - g y) =
        fun y ↦ multiPartialDeriv (Fin.tail α) f y - multiPartialDeriv (Fin.tail α) g y :=
      funext fun y ↦ multiPartialDeriv_sub (Fin.tail α) hf' hg' y
    have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (1 : WithTop ℕ∞) + n := by norm_cast; omega
    have hdf := ((hcast ▸ hf).boxMultiPartialDeriv (Fin.tail α)).differentiable one_ne_zero x
    have hdg := ((hcast ▸ hg).boxMultiPartialDeriv (Fin.tail α)).differentiable one_ne_zero x
    rw [multiPartialDeriv_succ, hfun, coordPartial_sub hdf hdg (α 0)]; rfl

private lemma multiPartialDeriv_finSum {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} (s : Finset ι) {n : ℕ} (α : Fin n → Fin d)
    (F : ι → EuclideanSpace ℝ (Fin d) → E) (hF : ∀ i ∈ s, ContDiff ℝ n (F i))
    (x : EuclideanSpace ℝ (Fin d)) :
    multiPartialDeriv α (fun y ↦ ∑ i ∈ s, F i y) x = ∑ i ∈ s, multiPartialDeriv α (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact multiPartialDeriv_zero_fn α x
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha_cd := hF a (Finset.mem_insert_self a s)
    have hs_cd : ContDiff ℝ n (fun y ↦ ∑ i ∈ s, F i y) :=
      ContDiff.sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    change multiPartialDeriv α (fun y ↦ F a y + (fun z ↦ ∑ i ∈ s, F i z) y) x = _
    rw [multiPartialDeriv_add α ha_cd hs_cd x, ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

private lemma multiPartialDeriv_laplacian {d m n : ℕ} (α : Fin n → Fin d)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hu : ContDiff ℝ (n + 2 : ℕ) u) (x : EuclideanSpace ℝ (Fin d)) :
    multiPartialDeriv α (Δ u) x = Δ (multiPartialDeriv α u) x := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_cast; omega)
  have hfun : Δ u = fun y ↦ ∑ j : Fin d, coordPartial j (coordPartial j u) y :=
    funext fun y ↦ laplacian_eq_sum_coordPartial hu2 y
  have hcd_j : ∀ j : Fin d, ContDiff ℝ (n + 1 : ℕ) (coordPartial j u) := fun j ↦ by
    have hcast : ((n + 2 : ℕ) : WithTop ℕ∞) = ((n + 1 : ℕ) : WithTop ℕ∞) + 1 := by norm_cast
    exact (hcast ▸ hu).coordPartial le_rfl j
  have hcd_jj : ∀ j : Fin d, ContDiff ℝ n (coordPartial j (coordPartial j u)) := fun j ↦ by
    have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by norm_cast
    exact (hcast ▸ hcd_j j).coordPartial le_rfl j
  have hcd_α2 : ContDiff ℝ 2 (multiPartialDeriv α u) := by
    have hcast : ((n + 2 : ℕ) : WithTop ℕ∞) = (2 : WithTop ℕ∞) + n := by norm_cast; omega
    exact (hcast ▸ hu).boxMultiPartialDeriv α
  rw [hfun, multiPartialDeriv_finSum Finset.univ α _ fun j _ ↦ hcd_jj j,
    laplacian_eq_sum_coordPartial hcd_α2 x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomm1 : multiPartialDeriv α (coordPartial j (coordPartial j u)) x =
      coordPartial j (multiPartialDeriv α (coordPartial j u)) x :=
    multiPartialDeriv_coordPartial_comm α j (hcd_j j) x
  have hcomm2 : multiPartialDeriv α (coordPartial j u) =
      coordPartial j (multiPartialDeriv α u) := funext fun y ↦
    multiPartialDeriv_coordPartial_comm α j (hu.of_le (by norm_cast; omega)) y
  rw [hcomm1, hcomm2]

private lemma gradient_apply_coord_hl {d : ℕ} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (i : Fin d) :
    ∇ q x i = coordPartial i q x := by
  have hi : ⟪∇ q x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = ∇ q x i := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [← hi, inner_gradient_left, coordPartial_apply]

private lemma coordPartial_gradient {d : ℕ} (j : Fin d)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : ContDiff ℝ 2 q) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial j (∇ q) x = ∇ (coordPartial j q) x := by
  have hg_cd : ContDiff ℝ 1 (∇ q) := hq.gradient_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hgc : ∀ i : Fin d, (fun y ↦ ∇ q y i) = coordPartial i q :=
    fun i ↦ funext fun y ↦ gradient_apply_coord_hl i
  ext i
  rw [coordPartial_euclidean_apply (hg_cd.differentiable one_ne_zero x) j i, hgc i,
    gradient_apply_coord_hl i, coordPartial_comm hq j i x]

private lemma multiPartialDeriv_gradient {d : ℕ} :
    ∀ {n : ℕ} (α : Fin n → Fin d) {q : EuclideanSpace ℝ (Fin d) → ℝ},
      ContDiff ℝ (n + 1 : ℕ) q → ∀ x,
        multiPartialDeriv α (∇ q) x = ∇ (multiPartialDeriv α q) x
  | 0, _, _, _, _ => rfl
  | n + 1, α, q, hq, x => by
    have hq_cd : ContDiff ℝ (n + 1 : ℕ) q := hq.of_le (by norm_cast; omega)
    have hfun : multiPartialDeriv (Fin.tail α) (∇ q) =
        ∇ (multiPartialDeriv (Fin.tail α) q) :=
      funext fun y ↦ multiPartialDeriv_gradient (Fin.tail α) hq_cd y
    have hcd2 : ContDiff ℝ 2 (multiPartialDeriv (Fin.tail α) q) := by
      have hcast : ((n + 2 : ℕ) : WithTop ℕ∞) = (2 : WithTop ℕ∞) + n := by norm_cast; omega
      exact (hcast ▸ hq).boxMultiPartialDeriv (Fin.tail α)
    rw [multiPartialDeriv_succ, hfun, coordPartial_gradient (α 0) hcd2 x]; rfl

private lemma pointwiseDiv_multiPartialDeriv {d : ℕ} {n : ℕ} (α : Fin n → Fin d)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiff ℝ (n + 1 : ℕ) u) (hdiv : ∀ y, TauCeti.PDE.pointwiseDiv u y = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.PDE.pointwiseDiv (multiPartialDeriv α u) x = 0 := by
  have hα_cd : ContDiff ℝ 1 (multiPartialDeriv α u) := by
    have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (1 : WithTop ℕ∞) + n := by norm_cast; omega
    exact (hcast ▸ hu).boxMultiPartialDeriv α
  rw [pointwiseDiv_eq_sum_coordPartial (hα_cd.differentiable one_ne_zero x)]
  have hu_n : ContDiff ℝ n u := hu.of_le (by norm_cast; omega)
  have hcomp : ∀ j : Fin d, (fun y ↦ multiPartialDeriv α u y j) =
      multiPartialDeriv α (fun z ↦ u z j) := fun j ↦ funext fun y ↦
    multiPartialDeriv_euclidean_apply α hu_n y j
  have hcj : ∀ j : Fin d, ContDiff ℝ (n + 1 : ℕ) (fun z ↦ u z j) := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hu
  have hterm : ∀ j : Fin d, coordPartial j (fun y ↦ multiPartialDeriv α u y j) x =
      multiPartialDeriv α (coordPartial j (fun z ↦ u z j)) x := fun j ↦ by
    rw [hcomp j, ← multiPartialDeriv_coordPartial_comm α j (hcj j) x]
  simp_rw [hterm]
  have hcd_j : ∀ j : Fin d, ContDiff ℝ n (coordPartial j (fun z ↦ u z j)) := fun j ↦ by
    have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by norm_cast
    exact (hcast ▸ (hcj j)).coordPartial le_rfl j
  rw [← multiPartialDeriv_finSum Finset.univ α _ (fun j _ ↦ hcd_j j) x]
  have hzero : (fun y ↦ ∑ j : Fin d, coordPartial j (fun z ↦ u z j) y) = 0 := funext fun y ↦ by
    have hd := hu.differentiable (by simp) y
    rw [← pointwiseDiv_eq_sum_coordPartial hd]; exact hdiv y
  rw [hzero, multiPartialDeriv_zero_fn]

private lemma continuous_finset_sum_hl {ι X E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι)
    {f : ι → X → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma abs_sum_integral_inner_multiPartialDeriv_le {d n : ℕ}
    {u F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiff ℝ n u) (hF : ContDiff ℝ n F) :
    |∑ α : Fin n → Fin d, ∫ x in unitPeriodicBox d,
        ⟪multiPartialDeriv α u x, multiPartialDeriv α F x⟫_ℝ| ≤
      Real.sqrt (unitSobolevEnergy n u) * Real.sqrt (unitSobolevEnergy n F) := by
  have hint_α : ∀ α : Fin n → Fin d, IntegrableOn (fun x ↦
      ⟪multiPartialDeriv α u x, multiPartialDeriv α F x⟫_ℝ) (unitPeriodicBox d) volume := fun α ↦
    ((contDiff_zero_multiPartialDeriv hu α).continuous.inner
      (contDiff_zero_multiPartialDeriv hF α).continuous).continuousOn.integrableOn_compact
      (isCompact_unitPeriodicBox d)
  rw [← integral_finsetSum Finset.univ fun α _ ↦ hint_α α]
  have hpt : ∀ x, |∑ α : Fin n → Fin d, ⟪multiPartialDeriv α u x, multiPartialDeriv α F x⟫_ℝ| ≤
      iteratedGradHSNorm n u x * iteratedGradHSNorm n F x := fun x ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun α _ ↦
      abs_real_inner_le_norm _ _).trans ?_)
    rw [iteratedGradHSNorm_def, iteratedGradHSNorm_def, iteratedGradHSNormSq_def,
      iteratedGradHSNormSq_def]
    exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
  have hint_rhs : IntegrableOn (fun x ↦ iteratedGradHSNorm n u x * iteratedGradHSNorm n F x)
      (unitPeriodicBox d) volume :=
    ((hu.continuous_iteratedGradHSNorm.mul hF.continuous_iteratedGradHSNorm).continuousOn
      |>.integrableOn_compact (isCompact_unitPeriodicBox d))
  have hmono : |∫ x in unitPeriodicBox d, ∑ α : Fin n → Fin d,
        ⟪multiPartialDeriv α u x, multiPartialDeriv α F x⟫_ℝ| ≤
      ∫ x in unitPeriodicBox d, iteratedGradHSNorm n u x * iteratedGradHSNorm n F x :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
      (setIntegral_mono_on
        ((continuous_finset_sum_hl Finset.univ fun α _ ↦
          (contDiff_zero_multiPartialDeriv hu α).continuous.inner
            (contDiff_zero_multiPartialDeriv hF α).continuous).norm.continuousOn
          |>.integrableOn_compact (isCompact_unitPeriodicBox d))
        hint_rhs (measurableSet_unitPeriodicBox d) fun x _ ↦
          (Real.norm_eq_abs _).trans_le (hpt x))
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (hu.continuous_iteratedGradHSNorm.continuousOn.memLp_restrict_of_subset_isCompact
      (μ := volume) (isCompact_unitPeriodicBox d) (measurableSet_unitPeriodicBox d)
      Set.Subset.rfl 2)
    (hF.continuous_iteratedGradHSNorm.continuousOn.memLp_restrict_of_subset_isCompact
      (μ := volume) (isCompact_unitPeriodicBox d) (measurableSet_unitPeriodicBox d)
      Set.Subset.rfl 2)
  have hsq_eq : ∀ v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ∫ x in unitPeriodicBox d, iteratedGradHSNorm n v x ^ 2 = unitSobolevEnergy n v := fun v ↦ by
    simp_rw [sq_iteratedGradHSNorm, unitSobolevEnergy_def, periodicSobolevEnergy_def,
      periodicBox_one]
  rw [hsq_eq u, hsq_eq F] at hcs
  exact hmono.trans ((Real.le_sqrt_of_sq_le hcs).trans_eq
    (Real.sqrt_mul (unitSobolevEnergy_nonneg n u) (unitSobolevEnergy n F)))

/-- Higher-order 3D Sobolev ladder differential inequality (`n \ge 1`). -/
theorem exists_sobolevH_deriv_le_three {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
        IsPeriodicITTSolutionOn 3 P U u p → ∀ {t : ℝ}, t ∈ U →
          (1 / 2 : ℝ) * deriv (fun τ ↦ sobolevH n (u τ)) t ≤
            P.α₀ * sobolevH n (u t) - (1 / 2 : ℝ) * P.Re_ν⁻¹ * sobolevH (n + 1) (u t) +
              C * (P.Re_β + P.Re_ν) * sobolevH n (u t) * unitSupNorm (u t) ^ 2 := by
  obtain ⟨C_m, hCm_pos, hCm⟩ := exists_moser_cubic_bound (d := 3) (m := 3) hn
  obtain ⟨C_c, hCc_pos, hCc⟩ := exists_convective_iteratedGrad_l2_bound (d := 3) (n := n)
  let C : ℝ := max C_m ((1 / 2 : ℝ) * C_c ^ 2)
  refine ⟨C, lt_of_lt_of_le hCm_pos (le_max_left _ _), fun {P U} hU {u p} hsol {t} ht ↦ ?_⟩
  have hu_per := hsol.u_periodic t ht
  have hp_per := hsol.p_periodic t ht
  have hu_cd := hsol.u_spatial_smooth t ht
  have hp_cd := hsol.p_spatial_smooth t ht
  have hu_n : ContDiff ℝ n (u t) := hu_cd.of_le (by simp)
  have hu_n1 : ContDiff ℝ (n + 1 : ℕ) (u t) := hu_cd.of_le (by simp)
  have hu_n2 : ContDiff ℝ (n + 2 : ℕ) (u t) := hu_cd.of_le (by simp)
  have hp_n1 : ContDiff ℝ (n + 1 : ℕ) (p t) := hp_cd.of_le (by simp)
  obtain ⟨hrhs, hw_cd, _⟩ := hsol.timeDerivVec_eq_and_smooth_periodic ht
  have hcub_cd : ContDiff ℝ ∞ (fun y ↦ ‖u t y‖ ^ 2 • u t y) :=
    (show (fun y ↦ ‖u t y‖ ^ 2 • u t y) = fun y ↦ ⟪u t y, u t y⟫_ℝ • u t y from
      funext fun y ↦ by rw [real_inner_self_eq_norm_sq]) ▸ (hu_cd.inner ℝ hu_cd).smul hu_cd
  have hΔ_cd : ContDiff ℝ ∞ (Δ (u t)) :=
    (show Δ (u t) = fun x ↦ ∑ j : Fin 3, coordPartial j (coordPartial j (u t)) x from
      funext fun x ↦ laplacian_eq_sum_coordPartial (hu_cd.of_le (by simp)) x) ▸ ContDiff.sum
      fun j _ ↦ (hu_cd.coordPartial (m := ∞) (by simp) j).coordPartial (m := ∞) (by simp) j
  have hcv_cd : ContDiff ℝ ∞ (TauCeti.PDE.directionalConvection (u t) (u t)) :=
    (show TauCeti.PDE.directionalConvection (u t) (u t) = fun x ↦ fderiv ℝ (u t) x (u t x) from
      funext fun x ↦ TauCeti.PDE.directionalConvection_apply _ _ x) ▸
      (hu_cd.fderiv_right (by simp)).clm_apply hu_cd
  have hgr_cd : ContDiff ℝ ∞ (∇ (p t)) :=
    hp_cd.gradient_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
  have h_int : ∀ {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : ContDiff ℝ n F)
      (α : Fin n → Fin 3), IntegrableOn (fun x ↦
        ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α F x⟫_ℝ) (unitPeriodicBox 3) volume :=
    fun hF α ↦ ((contDiff_zero_multiPartialDeriv hu_n α).continuous.inner
      (contDiff_zero_multiPartialDeriv hF α).continuous).continuousOn.integrableOn_compact
      (isCompact_unitPeriodicBox 3)
  have hderiv : (1 / 2 : ℝ) * deriv (fun τ ↦ sobolevH n (u τ)) t =
      ∑ α : Fin n → Fin 3, ∫ x in unitPeriodicBox 3,
        ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (timeDerivVec u t) x⟫_ℝ := by
    rw [show (fun τ ↦ sobolevH n (u τ)) = fun τ ↦ unitSobolevEnergy n (u τ) from
      funext fun _ ↦ sobolevH_def n _, (hsol.hasDerivAt_unitSobolevEnergy hU ht n).deriv]
    ring
  have hsplit : ∑ α : Fin n → Fin 3, ∫ x in unitPeriodicBox 3,
        ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (timeDerivVec u t) x⟫_ℝ =
      P.α₀ * sobolevH n (u t) - P.Re_ν⁻¹ * sobolevH (n + 1) (u t) -
        P.Re_β * (∑ α : Fin n → Fin 3, ∫ x in unitPeriodicBox 3,
          ⟪multiPartialDeriv α (u t) x,
            multiPartialDeriv α (fun y ↦ ‖u t y‖ ^ 2 • u t y) x⟫_ℝ) -
        (∑ α : Fin n → Fin 3, ∫ x in unitPeriodicBox 3,
          ⟪multiPartialDeriv α (u t) x,
            multiPartialDeriv α (TauCeti.PDE.directionalConvection (u t) (u t)) x⟫_ℝ) := by
    have hpt : ∀ α x, ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (timeDerivVec u t) x⟫_ℝ =
        P.α₀ * ‖multiPartialDeriv α (u t) x‖ ^ 2 +
          P.Re_ν⁻¹ * ⟪multiPartialDeriv α (u t) x, Δ (multiPartialDeriv α (u t)) x⟫_ℝ -
          P.Re_β * ⟪multiPartialDeriv α (u t) x,
            multiPartialDeriv α (fun y ↦ ‖u t y‖ ^ 2 • u t y) x⟫_ℝ -
          ⟪multiPartialDeriv α (u t) x,
            multiPartialDeriv α (TauCeti.PDE.directionalConvection (u t) (u t)) x⟫_ℝ -
          ⟪multiPartialDeriv α (u t) x, ∇ (multiPartialDeriv α (p t)) x⟫_ℝ := fun α x ↦ by
      rw [hrhs]
      have h1 := ((hu_cd.const_smul P.α₀).of_le (by simp) : ContDiff ℝ n _)
      have h2 := ((hΔ_cd.const_smul P.Re_ν⁻¹).of_le (by simp) : ContDiff ℝ n _)
      have h3 := ((hcub_cd.const_smul P.Re_β).of_le (by simp) : ContDiff ℝ n _)
      have h4 := (hcv_cd.of_le (by simp) : ContDiff ℝ n _)
      have h5 := (hgr_cd.of_le (by simp) : ContDiff ℝ n _)
      rw [multiPartialDeriv_sub α (((h1.add h2).sub h3).sub h4) h5 x,
        multiPartialDeriv_sub α ((h1.add h2).sub h3) h4 x,
        multiPartialDeriv_sub α (h1.add h2) h3 x,
        multiPartialDeriv_add α h1 h2 x,
        multiPartialDeriv_const_smul, multiPartialDeriv_const_smul, multiPartialDeriv_const_smul,
        multiPartialDeriv_laplacian α hu_n2 x, multiPartialDeriv_gradient α hp_n1 x]
      simp only [inner_sub_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hlap_id : ∑ α : Fin n → Fin 3, ∫ x in unitPeriodicBox 3,
          ⟪multiPartialDeriv α (u t) x, Δ (multiPartialDeriv α (u t)) x⟫_ℝ =
        -sobolevH (n + 1) (u t) := by
      have hi_Δ : ∀ α : Fin n → Fin 3, IntegrableOn (fun x ↦
            ⟪multiPartialDeriv α (u t) x, Δ (multiPartialDeriv α (u t)) x⟫_ℝ)
          (unitPeriodicBox 3) volume := fun α ↦ by
        have hcd2 : ContDiff ℝ 2 (multiPartialDeriv α (u t)) := by
          have hcast : ((n + 2 : ℕ) : WithTop ℕ∞) = (2 : WithTop ℕ∞) + n := by norm_cast; omega
          exact (hcast ▸ hu_n2).boxMultiPartialDeriv α
        exact (hcd2.continuous.inner hcd2.continuous_laplacian).continuousOn.integrableOn_compact
          (isCompact_unitPeriodicBox 3)
      rw [← integral_finsetSum Finset.univ fun α _ ↦ hi_Δ α]
      have hL := setIntegral_multiPartialDeriv_inner_laplacian_periodicBox zero_lt_one n
        hu_per hu_n2
      rw [periodicBox_one, periodicSobolevEnergy_one, ← sobolevH_apply] at hL; linarith
    have hgrad_id : ∀ α : Fin n → Fin 3, ∫ x in unitPeriodicBox 3,
        ⟪multiPartialDeriv α (u t) x, ∇ (multiPartialDeriv α (p t)) x⟫_ℝ = 0 := fun α ↦ by
      have hg0 := setIntegral_inner_gradient_periodicBox_eq_zero zero_lt_one
        (hp_per.multiPartialDeriv α) (hu_per.multiPartialDeriv α)
        (by have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (1 : WithTop ℕ∞) + n := by norm_cast; omega
            exact (hcast ▸ hp_n1).boxMultiPartialDeriv α)
        (by have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (1 : WithTop ℕ∞) + n := by norm_cast; omega
            exact (hcast ▸ hu_n1).boxMultiPartialDeriv α)
        (pointwiseDiv_multiPartialDeriv α hu_n1 (hsol.div_free t ht))
      rw [periodicBox_one] at hg0
      exact (setIntegral_congr_fun (measurableSet_unitPeriodicBox 3) fun x _ ↦
        real_inner_comm _ _).trans hg0
    have hnorm_id : ∑ α : Fin n → Fin 3, ∫ x in unitPeriodicBox 3,
        ‖multiPartialDeriv α (u t) x‖ ^ 2 = sobolevH n (u t) := by
      have hint_α : ∀ α : Fin n → Fin 3, IntegrableOn (fun x ↦
          ‖multiPartialDeriv α (u t) x‖ ^ 2) (unitPeriodicBox 3) volume := fun α ↦
        ((contDiff_zero_multiPartialDeriv hu_n α).continuous.norm.pow 2).continuousOn
          |>.integrableOn_compact (isCompact_unitPeriodicBox 3)
      rw [← integral_finsetSum Finset.univ fun α _ ↦ hint_α α,
        sobolevH_apply, unitSobolevEnergy_def, periodicSobolevEnergy_def, periodicBox_one]
      refine setIntegral_congr_fun (measurableSet_unitPeriodicBox 3) fun x _ ↦ ?_
      rw [iteratedGradHSNormSq_def]
    have h_gr_int : ∀ α, IntegrableOn (fun x ↦
          ⟪multiPartialDeriv α (u t) x, ∇ (multiPartialDeriv α (p t)) x⟫_ℝ)
        (unitPeriodicBox 3) volume := fun α ↦ by
      have heq : (fun x ↦ ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (∇ (p t)) x⟫_ℝ) =
          fun x ↦ ⟪multiPartialDeriv α (u t) x, ∇ (multiPartialDeriv α (p t)) x⟫_ℝ :=
        funext fun x ↦ by rw [multiPartialDeriv_gradient α hp_n1 x]
      exact heq ▸ h_int (hgr_cd.of_le (by simp) : ContDiff ℝ n _) α
    have h_lap_int : ∀ α, IntegrableOn (fun x ↦
          ⟪multiPartialDeriv α (u t) x, Δ (multiPartialDeriv α (u t)) x⟫_ℝ)
        (unitPeriodicBox 3) volume := fun α ↦ by
      have heq : (fun x ↦ ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (Δ (u t)) x⟫_ℝ) =
          fun x ↦ ⟪multiPartialDeriv α (u t) x, Δ (multiPartialDeriv α (u t)) x⟫_ℝ :=
        funext fun x ↦ by rw [multiPartialDeriv_laplacian α hu_n2 x]
      exact heq ▸ h_int (hΔ_cd.of_le (by simp) : ContDiff ℝ n _) α
    have heach : ∀ α : Fin n → Fin 3, ∫ x in unitPeriodicBox 3,
          ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (timeDerivVec u t) x⟫_ℝ =
        P.α₀ * (∫ x in unitPeriodicBox 3, ‖multiPartialDeriv α (u t) x‖ ^ 2) +
          P.Re_ν⁻¹ * (∫ x in unitPeriodicBox 3,
            ⟪multiPartialDeriv α (u t) x, Δ (multiPartialDeriv α (u t)) x⟫_ℝ) -
          P.Re_β * (∫ x in unitPeriodicBox 3, ⟪multiPartialDeriv α (u t) x,
            multiPartialDeriv α (fun y ↦ ‖u t y‖ ^ 2 • u t y) x⟫_ℝ) -
          (∫ x in unitPeriodicBox 3, ⟪multiPartialDeriv α (u t) x,
            multiPartialDeriv α (TauCeti.PDE.directionalConvection (u t) (u t)) x⟫_ℝ) :=
      fun α ↦ by
        have i1 : IntegrableOn (fun x ↦ P.α₀ * ‖multiPartialDeriv α (u t) x‖ ^ 2)
            (unitPeriodicBox 3) volume :=
          (((contDiff_zero_multiPartialDeriv hu_n α).continuous.norm.pow 2).continuousOn
            |>.integrableOn_compact (μ := volume) (isCompact_unitPeriodicBox 3)).const_mul P.α₀
        have i2 := (h_lap_int α).const_mul P.Re_ν⁻¹
        have i3 := (h_int (hcub_cd.of_le (by simp)) α).const_mul P.Re_β
        have i4 := h_int (hcv_cd.of_le (by simp)) α; have i5 := h_gr_int α
        rw [setIntegral_congr_fun (measurableSet_unitPeriodicBox 3) fun x _ ↦ hpt α x,
          integral_sub, integral_sub, integral_sub, integral_add]
        · simp only [integral_const_mul, hgrad_id α, sub_zero]
        · exact i1
        · exact i2
        · exact i1.add i2
        · exact i3
        · exact (i1.add i2).sub i3
        · exact i4
        · exact ((i1.add i2).sub i3).sub i4
        · exact i5
    simp_rw [heach, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hnorm_id, hlap_id, mul_neg, ← sub_eq_add_neg]
  have hcub_bd := (le_abs_self _).trans (abs_sum_integral_inner_multiPartialDeriv_le hu_n
    (hcub_cd.of_le (by simp)))
  have hmos := hCm (u t) hu_per hu_n
  rw [← sobolevH_apply] at hcub_bd hmos
  have hcub_le : -(P.Re_β * ∑ α : Fin n → Fin 3, ∫ x in unitPeriodicBox 3,
        ⟪multiPartialDeriv α (u t) x,
          multiPartialDeriv α (fun y ↦ ‖u t y‖ ^ 2 • u t y) x⟫_ℝ) ≤
      C_m * P.Re_β * sobolevH n (u t) * unitSupNorm (u t) ^ 2 := by
    have h1 : |∑ α : Fin n → Fin 3, ∫ x in unitPeriodicBox 3, ⟪multiPartialDeriv α (u t) x,
        multiPartialDeriv α (fun y ↦ ‖u t y‖ ^ 2 • u t y) x⟫_ℝ| ≤
        C_m * sobolevH n (u t) * unitSupNorm (u t) ^ 2 := by
      calc _ ≤ Real.sqrt (sobolevH n (u t)) *
              Real.sqrt (unitSobolevEnergy n (fun y ↦ ‖u t y‖ ^ 2 • u t y)) :=
            by simpa only [← sobolevH_apply] using
              abs_sum_integral_inner_multiPartialDeriv_le hu_n (hcub_cd.of_le (by simp))
        _ ≤ Real.sqrt (sobolevH n (u t)) *
              (C_m * unitSupNorm (u t) ^ 2 * Real.sqrt (sobolevH n (u t))) :=
            mul_le_mul_of_nonneg_left hmos (Real.sqrt_nonneg _)
        _ = C_m * (Real.sqrt (sobolevH n (u t)) * Real.sqrt (sobolevH n (u t))) *
              unitSupNorm (u t) ^ 2 := by ring
        _ = C_m * sobolevH n (u t) * unitSupNorm (u t) ^ 2 := by
            rw [Real.mul_self_sqrt (sobolevH_nonneg n (u t))]
    have h2 := neg_le_abs (∑ α : Fin n → Fin 3, ∫ x in unitPeriodicBox 3,
      ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (fun y ↦ ‖u t y‖ ^ 2 • u t y) x⟫_ℝ)
    nlinarith [P.Re_β_pos]
  have hconv_le : -(∑ α : Fin n → Fin 3, ∫ x in unitPeriodicBox 3,
        ⟪multiPartialDeriv α (u t) x,
          multiPartialDeriv α (TauCeti.PDE.directionalConvection (u t) (u t)) x⟫_ℝ) ≤
      (1 / 2 : ℝ) * P.Re_ν⁻¹ * sobolevH (n + 1) (u t) +
        ((1 / 2 : ℝ) * C_c ^ 2) * P.Re_ν * sobolevH n (u t) * unitSupNorm (u t) ^ 2 := by
    have hcc := hCc (u t) hu_per hu_n1
    have h1 : |∑ α : Fin n → Fin 3, ∫ x in unitPeriodicBox 3, ⟪multiPartialDeriv α (u t) x,
          multiPartialDeriv α (TauCeti.PDE.directionalConvection (u t) (u t)) x⟫_ℝ| ≤
        (C_c * Real.sqrt (sobolevH n (u t)) * unitSupNorm (u t)) *
          Real.sqrt (sobolevH (n + 1) (u t)) := by
      calc _ ≤ Real.sqrt (sobolevH n (u t)) *
              Real.sqrt (unitSobolevEnergy n (TauCeti.PDE.directionalConvection (u t) (u t))) :=
            by simpa only [← sobolevH_apply] using
              abs_sum_integral_inner_multiPartialDeriv_le hu_n (hcv_cd.of_le (by simp))
        _ ≤ Real.sqrt (sobolevH n (u t)) *
              (C_c * unitSupNorm (u t) * Real.sqrt (unitSobolevEnergy (n + 1) (u t))) :=
            mul_le_mul_of_nonneg_left hcc (Real.sqrt_nonneg _)
        _ = (C_c * Real.sqrt (sobolevH n (u t)) * unitSupNorm (u t)) *
              Real.sqrt (sobolevH (n + 1) (u t)) := by rw [← sobolevH_apply]; ring
    have hν := P.Re_ν_pos
    have hHn_nn := sobolevH_nonneg n (u t)
    have hHn1_nn := sobolevH_nonneg (n + 1) (u t)
    have hsup_nn := unitSupNorm_nonneg (u t)
    have h2m := two_mul_le_add_sq (Real.sqrt (P.Re_ν⁻¹ * sobolevH (n + 1) (u t)))
      (Real.sqrt (P.Re_ν * C_c ^ 2 * sobolevH n (u t) * unitSupNorm (u t) ^ 2))
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), mul_assoc 2,
      ← Real.sqrt_mul (by positivity)] at h2m
    have hν0 := hν.ne'
    have hprod : P.Re_ν⁻¹ * sobolevH (n + 1) (u t) *
          (P.Re_ν * C_c ^ 2 * sobolevH n (u t) * unitSupNorm (u t) ^ 2) =
        (C_c * Real.sqrt (sobolevH n (u t)) * unitSupNorm (u t)) ^ 2 *
          sobolevH (n + 1) (u t) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hHn_nn]; field_simp
    rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at h2m
    have hneg := neg_le_abs (∑ α : Fin n → Fin 3, ∫ x in unitPeriodicBox 3,
      ⟪multiPartialDeriv α (u t) x,
        multiPartialDeriv α (TauCeti.PDE.directionalConvection (u t) (u t)) x⟫_ℝ)
    linarith
  have hbase_nn : 0 ≤ sobolevH n (u t) * unitSupNorm (u t) ^ 2 :=
    mul_nonneg (sobolevH_nonneg n (u t)) (sq_nonneg _)
  have hCm_C : C_m * P.Re_β * sobolevH n (u t) * unitSupNorm (u t) ^ 2 ≤
      C * P.Re_β * sobolevH n (u t) * unitSupNorm (u t) ^ 2 := by
    have := mul_le_mul_of_nonneg_right (le_max_left C_m ((1 / 2 : ℝ) * C_c ^ 2))
      (mul_nonneg P.Re_β_pos.le hbase_nn)
    linarith
  have hCc_C : ((1 / 2 : ℝ) * C_c ^ 2) * P.Re_ν * sobolevH n (u t) * unitSupNorm (u t) ^ 2 ≤
      C * P.Re_ν * sobolevH n (u t) * unitSupNorm (u t) ^ 2 := by
    have := mul_le_mul_of_nonneg_right (le_max_right C_m ((1 / 2 : ℝ) * C_c ^ 2))
      (mul_nonneg P.Re_ν_pos.le hbase_nn)
    linarith
  linarith

/-- Zero-mean Agmon-inserted higher-order 3D ladder inequality (`n \ge 2`). -/
theorem exists_sobolevH_deriv_le_agmon_three_of_zeroMean {n : ℕ} (hn : 2 ≤ n) :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
        IsPeriodicITTSolutionOn 3 P U u p → ∀ {t : ℝ}, t ∈ U →
          IsPeriodicZeroMean 1 (u t) →
          (1 / 2 : ℝ) * deriv (fun τ ↦ sobolevH n (u τ)) t ≤
            P.α₀ * sobolevH n (u t) - (1 / 2 : ℝ) * P.Re_ν⁻¹ * sobolevH (n + 1) (u t) +
              C * (P.Re_β + P.Re_ν) *
                sobolevH n (u t) ^ (1 + 1 / (2 * ((n : ℝ) - 1))) *
                sobolevH 1 (u t) ^ (1 - 1 / (2 * ((n : ℝ) - 1))) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_sobolevH_deriv_le_three (n := n) (by omega)
  obtain ⟨Cₐ, hCₐ_pos, hCₐ⟩ :=
    exists_unitSupNorm_sq_three_le_agmon_of_zeroMean (k := 3) (n := n) hn
  refine ⟨C₀ * Cₐ, mul_pos hC₀_pos hCₐ_pos, fun {P U} hU {u p} hsol {t} ht hzm ↦ ?_⟩
  have h1 := hC₀ hU hsol ht
  have hag := hCₐ (u t) hzm ((hsol.u_spatial_smooth t ht).of_le (by simp))
  dsimp only at hag; rw [← sobolevH_apply, ← sobolevH_apply] at hag
  have hHn := sobolevH_nonneg n (u t)
  have hcoef : 0 ≤ C₀ * (P.Re_β + P.Re_ν) :=
    mul_nonneg hC₀_pos.le (add_pos P.Re_β_pos P.Re_ν_pos).le
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have ha_nn : 0 ≤ 1 / (2 * ((n : ℝ) - 1)) := by positivity
  have hmul : C₀ * (P.Re_β + P.Re_ν) * sobolevH n (u t) * unitSupNorm (u t) ^ 2 ≤
      C₀ * Cₐ * (P.Re_β + P.Re_ν) *
        sobolevH n (u t) ^ (1 + 1 / (2 * ((n : ℝ) - 1))) *
        sobolevH 1 (u t) ^ (1 - 1 / (2 * ((n : ℝ) - 1))) := by
    have h2 := mul_le_mul_of_nonneg_left hag (mul_nonneg hcoef hHn)
    refine h2.trans_eq ?_
    rw [show sobolevH n (u t) ^ (1 + 1 / (2 * ((n : ℝ) - 1))) =
        sobolevH n (u t) * sobolevH n (u t) ^ (1 / (2 * ((n : ℝ) - 1))) by
      rw [Real.rpow_add_of_nonneg hHn zero_le_one ha_nn, Real.rpow_one]]
    ring
  linarith

/-- Arbitrary-mean Agmon-inserted higher-order 3D ladder inequality (`n \ge 2`). -/
theorem exists_sobolevH_deriv_le_agmon_three {n : ℕ} (hn : 2 ≤ n) :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
        IsPeriodicITTSolutionOn 3 P U u p → ∀ {t : ℝ}, t ∈ U →
          (1 / 2 : ℝ) * deriv (fun τ ↦ sobolevH n (u τ)) t ≤
            P.α₀ * sobolevH n (u t) - (1 / 2 : ℝ) * P.Re_ν⁻¹ * sobolevH (n + 1) (u t) +
              C * (P.Re_β + P.Re_ν) *
                (sobolevH n (u t) ^ (1 + 1 / (2 * ((n : ℝ) - 1))) *
                  sobolevH 1 (u t) ^ (1 - 1 / (2 * ((n : ℝ) - 1))) +
                  sobolevH n (u t) * sobolevH 0 (u t)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_sobolevH_deriv_le_three (n := n) (by omega)
  obtain ⟨Cₐ, hCₐ_pos, hCₐ⟩ := exists_unitSupNorm_sq_three_le_agmon (k := 3) (n := n) hn
  refine ⟨C₀ * Cₐ, mul_pos hC₀_pos hCₐ_pos, fun {P U} hU {u p} hsol {t} ht ↦ ?_⟩
  have h1 := hC₀ hU hsol ht
  have hag := hCₐ (u t) (hsol.u_periodic t ht) ((hsol.u_spatial_smooth t ht).of_le (by simp))
  dsimp only at hag; rw [← sobolevH_apply, ← sobolevH_apply, ← sobolevH_apply] at hag
  have hHn := sobolevH_nonneg n (u t)
  have hcoef : 0 ≤ C₀ * (P.Re_β + P.Re_ν) :=
    mul_nonneg hC₀_pos.le (add_pos P.Re_β_pos P.Re_ν_pos).le
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have ha_nn : 0 ≤ 1 / (2 * ((n : ℝ) - 1)) := by positivity
  have hmul : C₀ * (P.Re_β + P.Re_ν) * sobolevH n (u t) * unitSupNorm (u t) ^ 2 ≤
      C₀ * Cₐ * (P.Re_β + P.Re_ν) *
        (sobolevH n (u t) ^ (1 + 1 / (2 * ((n : ℝ) - 1))) *
          sobolevH 1 (u t) ^ (1 - 1 / (2 * ((n : ℝ) - 1))) +
          sobolevH n (u t) * sobolevH 0 (u t)) := by
    have h2 := mul_le_mul_of_nonneg_left hag (mul_nonneg hcoef hHn)
    refine h2.trans_eq ?_
    rw [show sobolevH n (u t) ^ (1 + 1 / (2 * ((n : ℝ) - 1))) =
        sobolevH n (u t) * sobolevH n (u t) ^ (1 / (2 * ((n : ℝ) - 1))) by
      rw [Real.rpow_add_of_nonneg hHn zero_le_one ha_nn, Real.rpow_one]]
    ring
  linarith

/-! ### 2. Platform-Regularized and Unshifted Ratio Bounds (`\label{fgt3a}`–`\label{fgt3b}`) -/

private lemma timeAvg_congr_hl {T : ℝ} {f g : ℝ → ℝ}
    (hfg : ∀ t ∈ Set.uIcc 0 T, f t = g t) : timeAvg T f = timeAvg T g := by
  rw [timeAvg_apply, timeAvg_apply, intervalIntegral.integral_congr hfg]

private lemma timeAvg_sobolevH_succ_div_pow_core {n : ℕ} (hn : 2 ≤ n) {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U) {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} (hsol : IsPeriodicITTSolutionOn 3 P U u p)
    {T η : ℝ} (hT : 0 < T) (hsub : Set.Icc 0 T ⊆ U)
    (hden : ∀ t ∈ Set.Icc 0 T, 0 < sobolevH n (u t) + η)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hpt : ∀ t ∈ Set.Icc 0 T, (1 / 2 : ℝ) * deriv (fun τ ↦ sobolevH n (u τ)) t ≤
      P.α₀ * sobolevH n (u t) - (1 / 2 : ℝ) * P.Re_ν⁻¹ * sobolevH (n + 1) (u t) + g t) :
    timeAvg T (fun t ↦ sobolevH (n + 1) (u t) /
        (sobolevH n (u t) + η) ^ (2 * (n : ℝ) / (2 * (n : ℝ) - 1))) ≤
      2 * P.α₀ * P.Re_ν * timeAvg T (fun t ↦ sobolevH n (u t) /
          (sobolevH n (u t) + η) ^ (2 * (n : ℝ) / (2 * (n : ℝ) - 1))) +
        2 * P.Re_ν * timeAvg T (fun t ↦ g t /
          (sobolevH n (u t) + η) ^ (2 * (n : ℝ) / (2 * (n : ℝ) - 1))) +
        P.Re_ν * (2 * (n : ℝ) - 1) * ((sobolevH n (u T) + η) ^ (-(1 / (2 * (n : ℝ) - 1))) -
          (sobolevH n (u 0) + η) ^ (-(1 / (2 * (n : ℝ) - 1)))) / T := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n1_pos : 0 < 2 * (n : ℝ) - 1 := by linarith
  have h2n1_ne : 2 * (n : ℝ) - 1 ≠ 0 := h2n1_pos.ne'
  let k : ℝ := 2 * (n : ℝ) / (2 * (n : ℝ) - 1)
  let q : ℝ := 1 / (2 * (n : ℝ) - 1)
  have hq_exp : -q - 1 = -k := by dsimp [q, k]; field_simp; ring
  have hHn_c := (hsol.continuousOn_sobolevH hU n).mono hsub
  have hg_den_c : ContinuousOn (fun t ↦ (sobolevH n (u t) + η) ^ k) (Set.Icc 0 T) :=
    (hHn_c.fun_add (continuousOn_const (c := η))).rpow_const fun t ht ↦ Or.inl (hden t ht).ne'
  have hi_div : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Icc 0 T) →
      IntervalIntegrable (fun t ↦ f t / (sobolevH n (u t) + η) ^ k) volume 0 T := fun hf ↦
    (hf.div hg_den_c fun t ht ↦ (Real.rpow_pos_of_pos (hden t ht) k).ne').intervalIntegrable_of_Icc
      (μ := volume) hT.le
  have hd_pow : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun τ ↦ -(2 * (n : ℝ) - 1) * (sobolevH n (u τ) + η) ^ (-q))
        (deriv (fun τ ↦ sobolevH n (u τ)) t / (sobolevH n (u t) + η) ^ k) t := fun t ht ↦ by
    have hd_s := hsol.hasDerivAt_unitSobolevEnergy hU (hsub ht) n
    have hd_H : HasDerivAt (fun τ ↦ sobolevH n (u τ) + η)
        (deriv (fun τ ↦ sobolevH n (u τ)) t) t := by
      have hdr : HasDerivAt (fun τ ↦ sobolevH n (u τ)) (deriv (fun τ ↦ sobolevH n (u τ)) t) t := by
        have hs : (fun τ ↦ sobolevH n (u τ)) = fun τ ↦ unitSobolevEnergy n (u τ) :=
          funext fun _ ↦ sobolevH_def n _
        rw [hs, hd_s.deriv]; exact hd_s
      exact hdr.add_const η
    have hr := (hd_H.rpow_const (Or.inl (hden t ht).ne') (p := -q)).const_mul (-(2 * (n : ℝ) - 1))
    refine hr.congr_deriv ?_
    rw [hq_exp, Real.rpow_neg (hden t ht).le, div_eq_mul_inv]
    dsimp [q]; field_simp
  have hi_d := hi_div (hsol.continuousOn_deriv_sobolevH hU hsub n)
  have hi_l := (hi_div ((hsol.continuousOn_sobolevH hU (n + 1)).mono hsub)).const_mul
    ((1 / 2 : ℝ) * P.Re_ν⁻¹)
  have hi_n := (hi_div hHn_c).const_mul P.α₀; have hi_g := hi_div hg_cont
  have hmono := timeAvg_mono hT hi_l ((hi_n.add hi_g).add (hi_d.const_mul (-(1 / 2 : ℝ))))
    fun t ht ↦ by
      have := div_le_div_of_nonneg_right (hpt t ht) (Real.rpow_pos_of_pos (hden t ht) k).le
      linarith [show (1 / 2 * deriv (fun τ ↦ sobolevH n (u τ)) t) / (sobolevH n (u t) + η) ^ k =
          -(-(1 / 2) * (deriv (fun τ ↦ sobolevH n (u τ)) t / (sobolevH n (u t) + η) ^ k)) by
        ring, show (P.α₀ * sobolevH n (u t) - 1 / 2 * P.Re_ν⁻¹ * sobolevH (n + 1) (u t) + g t) /
          (sobolevH n (u t) + η) ^ k = P.α₀ * (sobolevH n (u t) / (sobolevH n (u t) + η) ^ k) -
          1 / 2 * P.Re_ν⁻¹ * (sobolevH (n + 1) (u t) / (sobolevH n (u t) + η) ^ k) +
          g t / (sobolevH n (u t) + η) ^ k by ring]
  rw [timeAvg_const_mul, timeAvg_add (hi_n.add hi_g) (hi_d.const_mul _), timeAvg_add hi_n hi_g,
    timeAvg_const_mul, timeAvg_const_mul, timeAvg_deriv hT hd_pow hi_d] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (mul_pos zero_lt_two P.Re_ν_pos).le
  have hν0 := P.Re_ν_pos.ne'
  refine (by field_simp : 2 * P.Re_ν * (1 / 2 * P.Re_ν⁻¹ * timeAvg T (fun t ↦
      sobolevH (n + 1) (u t) / (sobolevH n (u t) + η) ^ k)) = timeAvg T (fun t ↦
      sobolevH (n + 1) (u t) / (sobolevH n (u t) + η) ^ k)).symm.trans_le (hmul.trans_eq ?_)
  dsimp [q]; ring

/-- Platform-regularized finite-horizon higher-order ratio bound (`n \ge 2`, `\eta > 0`,
`\label{fgt3a}`–`\label{fgt3b}`). -/
theorem exists_timeAvg_sobolevH_succ_div_pow_add_le_three {n : ℕ} (hn : 2 ≤ n) :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
        IsPeriodicITTSolutionOn 3 P U u p → ∀ {T η : ℝ}, 0 < T → 0 < η → Set.Icc 0 T ⊆ U →
          timeAvg T (fun t ↦ sobolevH (n + 1) (u t) /
              (sobolevH n (u t) + η) ^ (2 * (n : ℝ) / (2 * (n : ℝ) - 1))) ≤
            2 * P.α₀ * P.Re_ν * η ^ (-(1 / (2 * (n : ℝ) - 1))) +
              C * P.Re_ν * (P.Re_β + P.Re_ν) *
                (timeAvg T (fun t ↦ threeDimNormQ n 1 (u t)) ^ (1 / (2 * ((n : ℝ) - 1))) *
                  timeAvg T (fun t ↦ threeDimNormQ 1 1 (u t)) ^
                    ((2 * (n : ℝ) - 3) / (2 * ((n : ℝ) - 1))) +
                  η ^ (-(1 / (2 * (n : ℝ) - 1))) * timeAvg T (fun t ↦ sobolevH 0 (u t))) +
              P.Re_ν * (2 * (n : ℝ) - 1) * η ^ (-(1 / (2 * (n : ℝ) - 1))) / T := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_sobolevH_deriv_le_agmon_three (n := n) hn
  refine ⟨2 * C₀, by positivity, fun {P U} hU {u p} hsol {T η} hT hη hsub ↦ ?_⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n1_pos : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
  let k : ℝ := 2 * (n : ℝ) / (2 * (n : ℝ) - 1)
  let q : ℝ := 1 / (2 * (n : ℝ) - 1)
  let a : ℝ := 1 / (2 * ((n : ℝ) - 1))
  let r : ℝ := (2 * (n : ℝ) - 3) / (2 * ((n : ℝ) - 1))
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hr_pos : 0 < r := by dsimp [r]; exact div_pos (by linarith) (by positivity)
  have har : a + r = 1 := by dsimp [a, r]; field_simp; ring
  have h1a : 1 - a = r := by linarith
  have hk_pos : 0 < k := by dsimp [k]; positivity
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hHn_c := (hsol.continuousOn_sobolevH hU n).mono hsub
  have hH1_c := (hsol.continuousOn_sobolevH hU 1).mono hsub
  have hH0_c := (hsol.continuousOn_sobolevH hU 0).mono hsub
  have hden : ∀ t ∈ Set.Icc 0 T, 0 < sobolevH n (u t) + η :=
    fun t _ ↦ add_pos_of_nonneg_of_pos (sobolevH_nonneg n (u t)) hη
  let g : ℝ → ℝ := fun t ↦ C₀ * (P.Re_β + P.Re_ν) *
    (sobolevH n (u t) ^ (1 + a) * sobolevH 1 (u t) ^ (1 - a) +
      sobolevH n (u t) * sobolevH 0 (u t))
  have hg_c : ContinuousOn g (Set.Icc 0 T) := continuousOn_const.fun_mul
    (((hHn_c.rpow_const fun _ _ ↦ Or.inr (by positivity)).fun_mul
      (hH1_c.rpow_const fun _ _ ↦ Or.inr (by dsimp [a]; rw [h1a]; exact hr_pos.le))).fun_add
      (hHn_c.fun_mul hH0_c))
  have hcore := timeAvg_sobolevH_succ_div_pow_core hn hU hsol hT hsub hden hg_c
    fun t ht ↦ hC₀ hU hsol (hsub ht)
  have hratio_bd : ∀ t, sobolevH n (u t) / (sobolevH n (u t) + η) ^ k ≤ η ^ (-q) := fun t ↦ by
    have hs := add_pos_of_nonneg_of_pos (sobolevH_nonneg n (u t)) hη
    calc sobolevH n (u t) / (sobolevH n (u t) + η) ^ k
        ≤ (sobolevH n (u t) + η) / (sobolevH n (u t) + η) ^ k :=
          div_le_div_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hs k).le
      _ = (sobolevH n (u t) + η) ^ (-q) := by
          nth_rw 1 [← Real.rpow_one (sobolevH n (u t) + η)]
          rw [← Real.rpow_sub hs, show (1 : ℝ) - k = -q by dsimp [k, q]; field_simp; ring]
      _ ≤ η ^ (-q) :=
          Real.rpow_le_rpow_of_nonpos hη (by linarith [sobolevH_nonneg n (u t)]) (by linarith)
  have hden_c : ContinuousOn (fun t ↦ (sobolevH n (u t) + η) ^ k) (Set.Icc 0 T) :=
    (hHn_c.fun_add (continuousOn_const (c := η))).rpow_const fun t ht ↦ Or.inl (hden t ht).ne'
  have ht1 : timeAvg T (fun t ↦ sobolevH n (u t) / (sobolevH n (u t) + η) ^ k) ≤ η ^ (-q) :=
    (timeAvg_mono hT ((hHn_c.div hden_c fun t ht ↦
      (Real.rpow_pos_of_pos (hden t ht) k).ne').intervalIntegrable_of_Icc (μ := volume) hT.le)
      intervalIntegrable_const fun t _ ↦ hratio_bd t).trans_eq (timeAvg_const hT.ne' _)
  have hQ_eq : ∀ t, sobolevH n (u t) ^ (1 + a - k) = threeDimNormQ n 1 (u t) ^ a := fun t ↦ by
    rw [threeDimNormQ_one_eq_sobolevH_rpow (by omega), ← Real.rpow_mul (sobolevH_nonneg n (u t))]
    congr 1; dsimp [a, k]; field_simp; ring
  have hmain_pt : ∀ t, sobolevH n (u t) ^ (1 + a) * sobolevH 1 (u t) ^ (1 - a) /
        (sobolevH n (u t) + η) ^ k ≤
      threeDimNormQ n 1 (u t) ^ a * threeDimNormQ 1 1 (u t) ^ r := fun t ↦ by
    have hHn := sobolevH_nonneg n (u t)
    rcases hHn.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by positivity), zero_mul, zero_div]
      exact mul_nonneg (Real.rpow_nonneg (threeDimNormQ_nonneg n 1 (u t)) _)
        (Real.rpow_nonneg (threeDimNormQ_nonneg 1 1 (u t)) _)
    · have hpow_le : sobolevH n (u t) ^ k ≤ (sobolevH n (u t) + η) ^ k :=
        Real.rpow_le_rpow hHn (by linarith) hk_pos.le
      calc sobolevH n (u t) ^ (1 + a) * sobolevH 1 (u t) ^ (1 - a) / (sobolevH n (u t) + η) ^ k
          ≤ sobolevH n (u t) ^ (1 + a) * sobolevH 1 (u t) ^ (1 - a) / sobolevH n (u t) ^ k :=
            div_le_div_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hHn _)
              (Real.rpow_nonneg (sobolevH_nonneg 1 (u t)) _))
              (Real.rpow_pos_of_pos hpos k) hpow_le
        _ = (sobolevH n (u t) ^ (1 + a) / sobolevH n (u t) ^ k) *
              sobolevH 1 (u t) ^ (1 - a) := by ring
        _ = threeDimNormQ n 1 (u t) ^ a * threeDimNormQ 1 1 (u t) ^ r := by
            rw [← Real.rpow_sub hpos, hQ_eq t, h1a, threeDimNormQ_one_one, ← sobolevH_apply]
  have hQn_c : ContinuousOn (fun t ↦ threeDimNormQ n 1 (u t)) (Set.Icc 0 T) :=
    (hHn_c.rpow_const fun _ _ ↦ Or.inr (div_nonneg zero_le_one (by linarith))).congr
      fun t _ ↦ threeDimNormQ_one_eq_sobolevH_rpow (n := n) (by omega) (u t)
  have hQ1_c : ContinuousOn (fun t ↦ threeDimNormQ 1 1 (u t)) (Set.Icc 0 T) :=
    hH1_c.congr fun t _ ↦ by dsimp only; rw [threeDimNormQ_one_one, sobolevH_apply]
  have hhold := timeAvg_mul_rpow_le hT ha_pos hr_pos har hQn_c hQ1_c
    (fun t _ ↦ threeDimNormQ_nonneg n 1 (u t)) (fun t _ ↦ threeDimNormQ_nonneg 1 1 (u t))
  have ht2 : timeAvg T (fun t ↦ g t / (sobolevH n (u t) + η) ^ k) ≤
      C₀ * (P.Re_β + P.Re_ν) * (timeAvg T (fun t ↦ threeDimNormQ n 1 (u t)) ^ a *
        timeAvg T (fun t ↦ threeDimNormQ 1 1 (u t)) ^ r +
        η ^ (-q) * timeAvg T (fun t ↦ sobolevH 0 (u t))) := by
    have hi_g := (hg_c.div hden_c fun t ht ↦
      (Real.rpow_pos_of_pos (hden t ht) k).ne').intervalIntegrable_of_Icc (μ := volume) hT.le
    have hi_m := ((hQn_c.rpow_const fun _ _ ↦ Or.inr ha_pos.le).mul
      (hQ1_c.rpow_const fun _ _ ↦ Or.inr hr_pos.le)).intervalIntegrable_of_Icc (μ := volume) hT.le
    have hi_0 := (hH0_c.intervalIntegrable_of_Icc (μ := volume) hT.le).const_mul (η ^ (-q))
    have hstep := timeAvg_mono hT hi_g ((hi_m.add hi_0).const_mul (C₀ * (P.Re_β + P.Re_ν)))
      fun t _ ↦ by
        dsimp only [g, Pi.div_apply, Pi.add_apply, Pi.mul_apply]
        rw [mul_div_assoc (C₀ * _), add_div, mul_div_right_comm _ (sobolevH 0 (u t))]
        exact mul_le_mul_of_nonneg_left (add_le_add (hmain_pt t)
          (mul_le_mul_of_nonneg_right (hratio_bd t) (sobolevH_nonneg 0 (u t))))
          (mul_nonneg hC₀_pos.le (add_pos P.Re_β_pos P.Re_ν_pos).le)
    rw [timeAvg_const_mul, timeAvg_add hi_m hi_0, timeAvg_const_mul] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_left (add_le_add hhold le_rfl)
      (mul_nonneg hC₀_pos.le (add_pos P.Re_β_pos P.Re_ν_pos).le))
  have hbd : P.Re_ν * (2 * (n : ℝ) - 1) * ((sobolevH n (u T) + η) ^ (-q) -
        (sobolevH n (u 0) + η) ^ (-q)) / T ≤
      P.Re_ν * (2 * (n : ℝ) - 1) * η ^ (-q) / T := by
    have hdiff : (sobolevH n (u T) + η) ^ (-q) - (sobolevH n (u 0) + η) ^ (-q) ≤ η ^ (-q) := by
      have hT_le : (sobolevH n (u T) + η) ^ (-q) ≤ η ^ (-q) :=
        Real.rpow_le_rpow_of_nonpos hη (by linarith [sobolevH_nonneg n (u T)]) (by linarith)
      linarith [Real.rpow_nonneg (hden 0 ⟨le_rfl, hT.le⟩).le (-q)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff
      (mul_nonneg P.Re_ν_pos.le h2n1_pos.le)) hT.le
  have h2_nn : 0 ≤ 2 * P.α₀ * P.Re_ν := mul_nonneg (mul_nonneg zero_le_two P.α₀_pos.le)
    P.Re_ν_pos.le
  exact (hcore.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ht1 h2_nn)
    (mul_le_mul_of_nonneg_left ht2 (mul_nonneg zero_le_two P.Re_ν_pos.le))) hbd)).trans_eq
    (by ring)

/-- Unshifted zero-mean higher-order ratio bound (`n \ge 2`) when `H_n > 0` on
`[0, T]`. -/
theorem exists_timeAvg_sobolevH_succ_div_pow_le_three_of_zeroMean {n : ℕ} (hn : 2 ≤ n) :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
        {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
        IsPeriodicITTSolutionOn 3 P U u p → ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
          (∀ t ∈ Set.Icc 0 T, IsPeriodicZeroMean 1 (u t)) →
          (∀ t ∈ Set.Icc 0 T, 0 < sobolevH n (u t)) →
            timeAvg T (fun t ↦ sobolevH (n + 1) (u t) /
                sobolevH n (u t) ^ (2 * (n : ℝ) / (2 * (n : ℝ) - 1))) ≤
              2 * P.α₀ * P.Re_ν * timeAvg T (fun t ↦
                  sobolevH n (u t) ^ (-(1 / (2 * (n : ℝ) - 1)))) +
                C * P.Re_ν * (P.Re_β + P.Re_ν) *
                  timeAvg T (fun t ↦ threeDimNormQ n 1 (u t)) ^ (1 / (2 * ((n : ℝ) - 1))) *
                  timeAvg T (fun t ↦ threeDimNormQ 1 1 (u t)) ^
                    ((2 * (n : ℝ) - 3) / (2 * ((n : ℝ) - 1))) +
                P.Re_ν * (2 * (n : ℝ) - 1) * (sobolevH n (u T) ^ (-(1 / (2 * (n : ℝ) - 1))) -
                  sobolevH n (u 0) ^ (-(1 / (2 * (n : ℝ) - 1)))) / T := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_sobolevH_deriv_le_agmon_three_of_zeroMean (n := n) hn
  refine ⟨2 * C₀, by positivity, fun {P U} hU {u p} hsol {T} hT hsub hzm hpos ↦ ?_⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
  have h2n1_ne : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  let k : ℝ := 2 * (n : ℝ) / (2 * (n : ℝ) - 1)
  let q : ℝ := 1 / (2 * (n : ℝ) - 1)
  let a : ℝ := 1 / (2 * ((n : ℝ) - 1))
  let r : ℝ := (2 * (n : ℝ) - 3) / (2 * ((n : ℝ) - 1))
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hr_pos : 0 < r := by dsimp [r]; exact div_pos (by linarith) (by linarith)
  have har : a + r = 1 := by dsimp [a, r]; field_simp; ring
  have h1a : 1 - a = r := by linarith
  have hHn_c := (hsol.continuousOn_sobolevH hU n).mono hsub
  have hH1_c := (hsol.continuousOn_sobolevH hU 1).mono hsub
  let g : ℝ → ℝ := fun t ↦
    C₀ * (P.Re_β + P.Re_ν) * sobolevH n (u t) ^ (1 + a) * sobolevH 1 (u t) ^ (1 - a)
  have hg_c : ContinuousOn g (Set.Icc 0 T) :=
    ((continuousOn_const.fun_mul (hHn_c.rpow_const fun _ _ ↦ Or.inr (by positivity))).fun_mul
      (hH1_c.rpow_const fun _ _ ↦ Or.inr (by dsimp [a]; rw [h1a]; exact hr_pos.le)))
  have hcore := timeAvg_sobolevH_succ_div_pow_core (η := 0) hn hU hsol hT hsub
    (fun t ht ↦ by simpa only [add_zero] using hpos t ht) hg_c
    fun t ht ↦ (hC₀ hU hsol (hsub ht) (hzm t ht)).trans_eq (by dsimp [g])
  simp only [add_zero] at hcore
  have hratio_eq : timeAvg T (fun t ↦ sobolevH n (u t) / sobolevH n (u t) ^ k) =
      timeAvg T (fun t ↦ sobolevH n (u t) ^ (-q)) := timeAvg_congr_hl fun t ht ↦ by
    have hpt := hpos t (Set.uIcc_of_le hT.le ▸ ht)
    nth_rw 1 [← Real.rpow_one (sobolevH n (u t))]
    rw [← Real.rpow_sub hpt]
    congr 1; dsimp [k, q]; field_simp; ring
  have hQ_eq : ∀ t, sobolevH n (u t) ^ (1 + a - k) = threeDimNormQ n 1 (u t) ^ a := fun t ↦ by
    rw [threeDimNormQ_one_eq_sobolevH_rpow (by omega), ← Real.rpow_mul (sobolevH_nonneg n (u t))]
    congr 1; dsimp [a, k]; field_simp; ring
  have hg_eq : timeAvg T (fun t ↦ g t / sobolevH n (u t) ^ k) =
      C₀ * (P.Re_β + P.Re_ν) *
        timeAvg T (fun t ↦ threeDimNormQ n 1 (u t) ^ a * threeDimNormQ 1 1 (u t) ^ r) := by
    rw [← timeAvg_const_mul]; refine timeAvg_congr_hl fun t ht ↦ ?_
    have hpt := hpos t (Set.uIcc_of_le hT.le ▸ ht)
    dsimp [g]; rw [mul_div_right_comm, mul_div_assoc (C₀ * _), mul_assoc (C₀ * _),
      ← Real.rpow_sub hpt, hQ_eq t, h1a, threeDimNormQ_one_one, ← sobolevH_apply]
  have hQn_c : ContinuousOn (fun t ↦ threeDimNormQ n 1 (u t)) (Set.Icc 0 T) :=
    (hHn_c.rpow_const fun _ _ ↦ Or.inr (div_nonneg zero_le_one (by linarith))).congr
      fun t _ ↦ threeDimNormQ_one_eq_sobolevH_rpow (n := n) (by omega) (u t)
  have hQ1_c : ContinuousOn (fun t ↦ threeDimNormQ 1 1 (u t)) (Set.Icc 0 T) :=
    hH1_c.congr fun t _ ↦ by dsimp only; rw [threeDimNormQ_one_one, sobolevH_apply]
  have hhold := timeAvg_mul_rpow_le hT ha_pos hr_pos har hQn_c hQ1_c
    (fun t _ ↦ threeDimNormQ_nonneg n 1 (u t)) (fun t _ ↦ threeDimNormQ_nonneg 1 1 (u t))
  rw [hratio_eq, hg_eq] at hcore
  have hmul_c : 2 * P.Re_ν * (C₀ * (P.Re_β + P.Re_ν) *
      timeAvg T (fun t ↦ threeDimNormQ n 1 (u t) ^ a * threeDimNormQ 1 1 (u t) ^ r)) ≤
      2 * C₀ * P.Re_ν * (P.Re_β + P.Re_ν) * timeAvg T (fun t ↦ threeDimNormQ n 1 (u t)) ^ a *
        timeAvg T (fun t ↦ threeDimNormQ 1 1 (u t)) ^ r := by
    have := mul_le_mul_of_nonneg_left hhold
      (mul_nonneg (mul_nonneg zero_le_two P.Re_ν_pos.le)
        (mul_nonneg hC₀_pos.le (add_pos P.Re_β_pos P.Re_ν_pos).le))
    linarith
  linarith

/-! ### 3. Inductive `Q_{n,1}` and `Q_{n,m}` Hierarchy (`\label{Qn1}`–`\label{Qn3}`) -/

private lemma rpow_neg_le_add {e r S T : ℝ} (he : e ≤ r) (hr : r ≤ S) (hT : 0 < T) :
    T ^ (-r) ≤ T ^ (-e) + T ^ (-S) := by
  have h1 : 0 ≤ T ^ (-e) := Real.rpow_nonneg hT.le _
  have h2 : 0 ≤ T ^ (-S) := Real.rpow_nonneg hT.le _
  rcases le_or_gt T 1 with hT1 | hT1
  · exact (Real.rpow_le_rpow_of_exponent_ge hT hT1 (by linarith)).trans (le_add_of_nonneg_left h1)
  · exact (Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith)).trans (le_add_of_nonneg_right h2)

private lemma exists_timeAvg_threeDimNormQ_one_succ_uniform {n : ℕ} (hn : 1 ≤ n) :
    ∃ M : DimensionlessITT → ℝ, (∀ P, 0 < M P) ∧
      ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
        ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
          {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
          IsPeriodicITTSolutionOn 3 P U u p → ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
            timeAvg T (fun t ↦ threeDimNormQ n 1 (u t)) ≤
              M P + K * (T ^ (-(1 / 3 : ℝ)) + T⁻¹) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨fun P ↦ P.α₀ * P.activityParam * P.Re_ν,
      fun P ↦ mul_pos (mul_pos P.α₀_pos P.activityParam_pos) P.Re_ν_pos,
      fun {P U} hU {u p} hsol ↦ ⟨P.Re_ν * sobolevH 0 (u 0),
        mul_nonneg P.Re_ν_pos.le (sobolevH_nonneg 0 (u 0)), fun {T} hT hsub ↦ ?_⟩⟩
    have h1 := hsol.timeAvg_threeDimNormQ_one_one_le hU hT hsub
    have hmax : max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 ≤ sobolevH 0 (u 0) :=
      max_le (by linarith [sobolevH_nonneg 0 (u T)]) (sobolevH_nonneg 0 (u 0))
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmax P.Re_ν_pos.le) hT.le
    simp only [div_eq_mul_inv] at h1 hdiv
    have htr : P.Re_ν * sobolevH 0 (u 0) * T⁻¹ ≤
        P.Re_ν * sobolevH 0 (u 0) * (T ^ (-(1 / 3 : ℝ)) + T⁻¹) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.rpow_nonneg hT.le (-(1 / 3 : ℝ))])
        (mul_nonneg P.Re_ν_pos.le (sobolevH_nonneg 0 (u 0)))
    dsimp only
    linarith
  | succ k hk ih =>
    rcases hk.eq_or_lt with rfl | hk2
    · obtain ⟨C, hC_pos, hC⟩ := exists_timeAvg_threeDimNormQ_two_one_le
      refine ⟨fun P ↦ C * (P.α₀ * P.activityParam * P.Re_ν ^ (7 / 3 : ℝ) +
          P.α₀ ^ (2 / 3 : ℝ) * P.activityParam ^ (1 / 3 : ℝ) * P.Re_ν ^ (2 / 3 : ℝ) +
          P.α₀ ^ (1 / 3 : ℝ) * P.activityParam ^ (2 / 3 : ℝ) * P.Re_ν),
        fun P ↦ by have := P.α₀_pos; have := P.activityParam_pos; have := P.Re_ν_pos; positivity,
        fun {P U} hU {u p} hsol ↦ ?_⟩
      obtain ⟨K, hK_nn, hK⟩ := hC hU hsol
      refine ⟨2 * K, by positivity, fun {T} hT hsub ↦ ?_⟩
      have hbd := hK hT hsub
      have h23 : T ^ (-(2 / 3 : ℝ)) ≤ T ^ (-(1 / 3 : ℝ)) + T⁻¹ := by
        simpa only [Real.rpow_neg_one] using
          rpow_neg_le_add (e := 1 / 3) (r := 2 / 3) (S := 1) (by norm_num) (by norm_num) hT
      have hsum : T ^ (-(1 / 3 : ℝ)) + T ^ (-(2 / 3 : ℝ)) + T⁻¹ ≤
          2 * (T ^ (-(1 / 3 : ℝ)) + T⁻¹) := by linarith
      linarith [mul_le_mul_of_nonneg_left hsum hK_nn]
    · have hk2' : 2 ≤ k := by omega
      obtain ⟨Mₖ, hMₖ_pos, hMₖ⟩ := ih
      obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_timeAvg_sobolevH_succ_div_pow_add_le_three hk2'
      have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2'
      let p : ℝ := 1 / (2 * (k : ℝ) + 1)
      let q : ℝ := 2 * (k : ℝ) / (2 * (k : ℝ) + 1)
      let a : ℝ := 1 / (2 * ((k : ℝ) - 1))
      let r : ℝ := (2 * (k : ℝ) - 3) / (2 * ((k : ℝ) - 1))
      have hp_pos : 0 < p := by dsimp [p]; positivity
      have hq_pos : 0 < q := by dsimp [q]; positivity
      have hpq : p + q = 1 := by dsimp [p, q]; field_simp; ring
      have ha_pos : 0 < a := by dsimp [a]; exact div_pos one_pos (by linarith)
      have hr_pos : 0 < r := by dsimp [r]; exact div_pos (by linarith) (by linarith)
      have har : a + r = 1 := by
        dsimp [a, r]
        have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
        field_simp; ring
      let M₁ : DimensionlessITT → ℝ := fun P ↦ P.α₀ * P.activityParam * P.Re_ν
      let A_m : DimensionlessITT → ℝ := fun P ↦
        2 * P.α₀ * P.Re_ν + C₁ * P.Re_ν * (P.Re_β + P.Re_ν) *
          ((a * Mₖ P + r * M₁ P) + P.activityParam)
      refine ⟨fun P ↦ p * A_m P + q * (Mₖ P + 1), fun P ↦ by
        have := P.α₀_pos; have := P.Re_ν_pos; have := P.Re_β_pos; have := P.activityParam_pos
        have := hMₖ_pos P; dsimp [A_m, M₁]; positivity, fun {P U} hU {u p_f} hsol ↦ ?_⟩
      obtain ⟨Kₖ, hKₖ_nn, hKₖ⟩ := hMₖ hU hsol
      let E₀ := sobolevH 0 (u 0)
      have hE₀_nn : 0 ≤ E₀ := sobolevH_nonneg 0 (u 0)
      let K₁ : ℝ := P.Re_ν * E₀
      let K₀ : ℝ := E₀ / (2 * P.α₀)
      let K_A : ℝ := C₁ * P.Re_ν * (P.Re_β + P.Re_ν) * (a * Kₖ + r * K₁ + K₀) +
        P.Re_ν * (2 * (k : ℝ) - 1)
      refine ⟨p * K_A + q * Kₖ, by
        have := P.α₀_pos; have := P.Re_ν_pos; have := P.Re_β_pos
        have hk21 : 0 ≤ 2 * (k : ℝ) - 1 := by linarith
        dsimp [K_A, K₁, K₀]; positivity, fun {T} hT hsub ↦ ?_⟩
      have hT_nn := (add_nonneg (Real.rpow_nonneg hT.le (-(1 / 3 : ℝ))) (inv_nonneg.mpr hT.le))
      have h1T : T⁻¹ ≤ T ^ (-(1 / 3 : ℝ)) + T⁻¹ :=
        le_add_of_nonneg_left (Real.rpow_nonneg hT.le _)
      have hbd_k := hKₖ hT hsub
      have hbd_1 : timeAvg T (fun t ↦ threeDimNormQ 1 1 (u t)) ≤
          M₁ P + K₁ * (T ^ (-(1 / 3 : ℝ)) + T⁻¹) := by
        have h1 := hsol.timeAvg_threeDimNormQ_one_one_le hU hT hsub
        have hmax : max (E₀ - sobolevH 0 (u T)) 0 ≤ E₀ :=
          max_le (by linarith [sobolevH_nonneg 0 (u T)]) hE₀_nn
        have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmax P.Re_ν_pos.le) hT.le
        simp only [div_eq_mul_inv] at h1 hdiv
        have htr := mul_le_mul_of_nonneg_left h1T (mul_nonneg P.Re_ν_pos.le hE₀_nn)
        dsimp [M₁, K₁, E₀] at hmax hdiv htr ⊢; linarith
      have hbd_0 : timeAvg T (fun t ↦ sobolevH 0 (u t)) ≤
          P.activityParam + K₀ * (T ^ (-(1 / 3 : ℝ)) + T⁻¹) := by
        have h0 := hsol.timeAvg_sobolevH_zero_le hU hT hsub
        have hmax : max (E₀ - sobolevH 0 (u T)) 0 ≤ E₀ :=
          max_le (by linarith [sobolevH_nonneg 0 (u T)]) hE₀_nn
        have hdiv := div_le_div_of_nonneg_right hmax (mul_pos (mul_pos zero_lt_two P.α₀_pos) hT).le
        have h2α : E₀ / (2 * P.α₀ * T) = K₀ * T⁻¹ := by dsimp [K₀]; ring
        have hK₀_nn : 0 ≤ K₀ := div_nonneg hE₀_nn (mul_pos zero_lt_two P.α₀_pos).le
        have htr := mul_le_mul_of_nonneg_left h1T hK₀_nn
        dsimp [E₀] at hmax hdiv h2α; linarith
      have hprod_nn : 0 ≤ timeAvg T (fun t ↦ threeDimNormQ k 1 (u t)) :=
        timeAvg_nonneg hT fun t _ ↦ threeDimNormQ_nonneg k 1 (u t)
      have h1_nn : 0 ≤ timeAvg T (fun t ↦ threeDimNormQ 1 1 (u t)) :=
        timeAvg_nonneg hT fun t _ ↦ threeDimNormQ_nonneg 1 1 (u t)
      have hgm := Real.geom_mean_le_arith_mean2_weighted ha_pos.le hr_pos.le hprod_nn h1_nn har
      have hratio_bd : timeAvg T (fun t ↦ sobolevH (k + 1) (u t) /
            (sobolevH k (u t) + 1) ^ (2 * (k : ℝ) / (2 * (k : ℝ) - 1))) ≤
          A_m P + K_A * (T ^ (-(1 / 3 : ℝ)) + T⁻¹) := by
        have hst := hC₁ hU hsol hT zero_lt_one hsub
        rw [Real.one_rpow, mul_one, mul_one, one_mul, div_eq_mul_inv (P.Re_ν * _)] at hst
        have hcomb : timeAvg T (fun t ↦ threeDimNormQ k 1 (u t)) ^ a *
              timeAvg T (fun t ↦ threeDimNormQ 1 1 (u t)) ^ r +
              timeAvg T (fun t ↦ sobolevH 0 (u t)) ≤
            (a * Mₖ P + r * M₁ P) + P.activityParam +
              (a * Kₖ + r * K₁ + K₀) * (T ^ (-(1 / 3 : ℝ)) + T⁻¹) := by
          have ha_l := mul_le_mul_of_nonneg_left hbd_k ha_pos.le
          have hr_l := mul_le_mul_of_nonneg_left hbd_1 hr_pos.le
          linarith
        have hc_nn : 0 ≤ C₁ * P.Re_ν * (P.Re_β + P.Re_ν) :=
          mul_nonneg (mul_nonneg hC₁_pos.le P.Re_ν_pos.le) (add_pos P.Re_β_pos P.Re_ν_pos).le
        have h1_c := mul_le_mul_of_nonneg_left hcomb hc_nn
        have hbd_tr := mul_le_mul_of_nonneg_left h1T
          (mul_nonneg P.Re_ν_pos.le (by linarith : 0 ≤ 2 * (k : ℝ) - 1))
        dsimp [A_m, K_A]; linarith
      have hHn_c := (hsol.continuousOn_sobolevH hU k).mono hsub
      have hHn1_c := (hsol.continuousOn_sobolevH hU (k + 1)).mono hsub
      let k_exp : ℝ := 2 * (k : ℝ) / (2 * (k : ℝ) - 1)
      let den : ℝ → ℝ := fun t ↦ (sobolevH k (u t) + 1) ^ (1 / (2 * (k : ℝ) - 1))
      have hden_pos : ∀ t, 0 < sobolevH k (u t) + 1 :=
        fun t ↦ add_pos_of_nonneg_of_pos (sobolevH_nonneg k (u t)) zero_lt_one
      have hden_c : ContinuousOn den (Set.Icc 0 T) :=
        (hHn_c.fun_add (continuousOn_const (c := (1 : ℝ)))).rpow_const
          fun t _ ↦ Or.inl (hden_pos t).ne'
      have hnum_c : ContinuousOn (fun t ↦ sobolevH (k + 1) (u t) /
          (sobolevH k (u t) + 1) ^ k_exp) (Set.Icc 0 T) :=
        hHn1_c.div ((hHn_c.fun_add (continuousOn_const (c := (1 : ℝ)))).rpow_const
          fun t _ ↦ Or.inl (hden_pos t).ne') fun t _ ↦
          (Real.rpow_pos_of_pos (hden_pos t) k_exp).ne'
      have hhold := timeAvg_mul_rpow_le hT hp_pos hq_pos hpq hnum_c hden_c
        (fun t _ ↦ div_nonneg (sobolevH_nonneg (k + 1) (u t))
          (Real.rpow_nonneg (hden_pos t).le _))
        (fun t _ ↦ Real.rpow_nonneg (hden_pos t).le _)
      have hQ_eq : (fun t ↦ threeDimNormQ (k + 1) 1 (u t)) =
          fun t ↦ (sobolevH (k + 1) (u t) / (sobolevH k (u t) + 1) ^ k_exp) ^ p *
            den t ^ q := funext fun t ↦ by
        rw [threeDimNormQ_one_eq_sobolevH_rpow (by omega),
          Real.div_rpow (sobolevH_nonneg (k + 1) (u t)) (Real.rpow_nonneg (hden_pos t).le _),
          ← Real.rpow_mul (hden_pos t).le, ← Real.rpow_mul (hden_pos t).le]
        dsimp [den, k_exp, p, q]
        have hexp_eq : 1 / (2 * (k : ℝ) - 1) * (2 * (k : ℝ) / (2 * (k : ℝ) + 1)) =
            2 * (k : ℝ) / (2 * (k : ℝ) - 1) * (1 / (2 * (k : ℝ) + 1)) := by ring
        have hp_eq : 1 / (2 * ((k + 1 : ℕ) : ℝ) - 1) = 1 / (2 * (k : ℝ) + 1) := by
          push_cast; ring
        rw [hexp_eq, hp_eq, div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hden_pos t) _).ne']
      rw [← hQ_eq] at hhold
      have hden_bd : timeAvg T den ≤ (Mₖ P + 1) + Kₖ * (T ^ (-(1 / 3 : ℝ)) + T⁻¹) := by
        have hQn_c : ContinuousOn (fun t ↦ threeDimNormQ k 1 (u t)) (Set.Icc 0 T) :=
          (hHn_c.rpow_const fun _ _ ↦ Or.inr (div_nonneg zero_le_one (by linarith))).congr
            fun t _ ↦ threeDimNormQ_one_eq_sobolevH_rpow (by omega) (u t)
        have hmono := timeAvg_mono hT (hden_c.intervalIntegrable_of_Icc (μ := volume) hT.le)
          ((hQn_c.intervalIntegrable_of_Icc (μ := volume) hT.le).add intervalIntegrable_const)
          fun t _ ↦ by
            have hrpow := Real.rpow_add_le_add_rpow (sobolevH_nonneg k (u t)) zero_le_one
              (p := 1 / (2 * (k : ℝ) - 1)) (div_nonneg zero_le_one (by linarith))
              (div_le_one_of_le₀ (by linarith) (by linarith))
            rw [Real.one_rpow, ← threeDimNormQ_one_eq_sobolevH_rpow (by omega)] at hrpow
            exact hrpow
        rw [timeAvg_add (hQn_c.intervalIntegrable_of_Icc (μ := volume) hT.le)
          intervalIntegrable_const, timeAvg_const hT.ne' 1] at hmono
        linarith
      have hgm2 := Real.geom_mean_le_arith_mean2_weighted hp_pos.le hq_pos.le
        (timeAvg_nonneg hT fun t _ ↦ div_nonneg (sobolevH_nonneg (k + 1) (u t))
          (Real.rpow_nonneg (hden_pos t).le k_exp))
        (timeAvg_nonneg hT fun t _ ↦ Real.rpow_nonneg (hden_pos t).le (1 / (2 * (k : ℝ) - 1))) hpq
      have hp_l := mul_le_mul_of_nonneg_left hratio_bd hp_pos.le
      have hq_l := mul_le_mul_of_nonneg_left hden_bd hq_pos.le
      dsimp only
      linarith

/-- Inductive finite-horizon `Q_{n,1}` bound (`n \ge 1`, `\label{Qn1}`–`\label{Qn3}`). -/
theorem exists_timeAvg_threeDimNormQ_one_succ_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ M : DimensionlessITT → ℝ, (∀ P, 0 < M P) ∧ ∃ e > (0 : ℝ), ∃ S : ℝ, 1 ≤ S ∧
      ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
        ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
          {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
          IsPeriodicITTSolutionOn 3 P U u p → ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
            timeAvg T (fun t ↦ threeDimNormQ n 1 (u t)) ≤ M P + K * (T ^ (-e) + T ^ (-S)) := by
  obtain ⟨M, hM_pos, hM⟩ := exists_timeAvg_threeDimNormQ_one_succ_uniform hn
  refine ⟨M, hM_pos, 1 / 3, by norm_num, 1, le_rfl, fun {P U} hU {u p} hsol ↦ ?_⟩
  obtain ⟨K, hK_nn, hK⟩ := hM hU hsol
  exact ⟨K, hK_nn, fun {T} hT hsub ↦ by simpa only [Real.rpow_neg_one] using hK hT hsub⟩

/-- Asymptotic inductive `Q_{n,1}` bound (`n \ge 1`, `\label{Qn1}`–`\label{Qn3}`). -/
theorem exists_limsup_timeAvg_threeDimNormQ_one_succ_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ M : DimensionlessITT → ℝ, (∀ P, 0 < M P) ∧
      ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
        ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
          {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
          IsPeriodicITTSolutionOn 3 P U u p → Set.Ici (0 : ℝ) ⊆ U →
            Filter.limsup (fun T ↦ timeAvg T (fun t ↦ threeDimNormQ n 1 (u t)))
              Filter.atTop ≤ M P := by
  obtain ⟨M, hM_pos, e, he_pos, S, hS, hM⟩ := exists_timeAvg_threeDimNormQ_one_succ_le hn
  refine ⟨M, hM_pos, fun {P U} hU {u p} hsol hsub ↦ ?_⟩
  obtain ⟨K, _, hK⟩ := hM hU hsol
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS
  have hlim : Tendsto (fun T ↦ M P + K * (T ^ (-e) + T ^ (-S))) Filter.atTop (𝓝 (M P)) := by
    simpa using tendsto_const_nhds.add
      (((tendsto_rpow_neg_atTop he_pos).add (tendsto_rpow_neg_atTop hS_pos)).const_mul K)
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun T ↦ timeAvg T (fun t ↦ threeDimNormQ n 1 (u t))) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦
        timeAvg_nonneg hT fun _ _ ↦ threeDimNormQ_nonneg n 1 _)
  exact (Filter.limsup_le_limsup ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦
    hK hT (fun _ hτ ↦ hsub hτ.1)) hcob hlim.isBoundedUnder_le).trans_eq hlim.limsup_eq

/-- Pointwise higher-order subcritical 3D interpolation `Q_{n,m} \le C Q_{n+2,1}^p Q_{1,1}^q`
with `p, q > 0` and `p + q = 1` (`n \ge 2`, `m \ge 1`). -/
theorem exists_threeDimNormQ_higher_le {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ∃ C > 0,
      let b : ℝ := (2 * (m : ℝ) * ((n : ℝ) - 1) + 3 * ((m : ℝ) - 1)) /
        (2 * (m : ℝ) * ((n : ℝ) + 1))
      let α : ℝ := scalingExponent n m 3
      let p : ℝ := ((2 * (n : ℝ) + 3) / 2) * b * α
      let q : ℝ := (1 - b) * α / 2
      (0 < p ∧ 0 < q ∧ p + q = 1) ∧
      ∀ u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        IsSpatiallyPeriodic 1 u → ContDiff ℝ (n + 2 : ℕ) u →
          threeDimNormQ n m u ≤ C * threeDimNormQ (n + 2) 1 u ^ p * threeDimNormQ 1 1 u ^ q := by
  have hn_pos : 1 ≤ n := by omega
  have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN : (n : ℝ) + 3 * ((m : ℝ) - 1) / (2 * (m : ℝ)) < ((n + 2 : ℕ) : ℝ) := by
    push_cast
    have hlt : 3 * ((m : ℝ) - 1) / (2 * (m : ℝ)) < 2 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_unitLpNorm_iteratedGrad_three_le (k := 3) hn_pos hm hN
  let b : ℝ := (2 * (m : ℝ) * ((n : ℝ) - 1) + 3 * ((m : ℝ) - 1)) /
    (2 * (m : ℝ) * ((n : ℝ) + 1))
  let α : ℝ := scalingExponent n m 3
  let p : ℝ := ((2 * (n : ℝ) + 3) / 2) * b * α
  let q : ℝ := (1 - b) * α / 2
  have hb_pos : 0 < b := by dsimp [b]; exact div_pos (by nlinarith) (by positivity)
  have h1b_eq : 1 - b = ((m : ℝ) + 3) / (2 * (m : ℝ) * ((n : ℝ) + 1)) := by
    dsimp [b]; have : 2 * (m : ℝ) * ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp; ring
  have h1b_pos : 0 < 1 - b := by rw [h1b_eq]; positivity
  have hα_pos : 0 < α := by
    dsimp [α]; exact scalingExponent_pos (by linarith) (by push_cast; nlinarith)
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hpq : p + q = 1 := by
    dsimp [p, q]; rw [h1b_eq]; dsimp [b, α]; rw [scalingExponent_three]
    have h1 : 2 * (m : ℝ) * ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : 2 * (m : ℝ) * ((n : ℝ) + 1) - 3 ≠ 0 := by nlinarith
    field_simp; ring
  refine ⟨C₀ ^ α, Real.rpow_pos_of_pos hC₀_pos α, ⟨hp_pos, hq_pos, hpq⟩,
    fun u hu_per hu_cd ↦ ?_⟩
  have hag := hC₀ u hu_per hu_cd
  dsimp only at hag; push_cast at hag
  have hpow := Real.rpow_le_rpow (unitLpNorm_nonneg _ _) hag hα_pos.le
  have hEn2_nn := unitSobolevEnergy_nonneg (n + 2) u
  have hE1_nn := unitSobolevEnergy_nonneg 1 u
  have h_b_eq : (2 * (m : ℝ) * ((n : ℝ) - 1) + 3 * ((m : ℝ) - 1)) /
      (2 * (m : ℝ) * ((n : ℝ) + 2 - 1)) = b := by dsimp [b]; ring_nf
  rw [← threeDimNormQ_apply, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hC₀_pos.le (by positivity), h_b_eq] at hpow
  have hQ_n2 : ((unitSobolevEnergy (n + 2) u ^ (1 / 2 : ℝ)) ^ b) ^ α =
      threeDimNormQ (n + 2) 1 u ^ p := by
    have hden2 : 2 * ((n : ℝ) + 2) - 1 = 2 * (n : ℝ) + 3 := by ring
    have hden0 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
    rw [threeDimNormQ_one_eq_sobolevH_rpow (by omega), sobolevH_apply,
      ← Real.rpow_mul hEn2_nn, ← Real.rpow_mul hEn2_nn, ← Real.rpow_mul hEn2_nn]
    congr 1; push_cast; rw [hden2]; dsimp [p]; field_simp
  have hQ_1 : ((unitSobolevEnergy 1 u ^ (1 / 2 : ℝ)) ^ (1 - b)) ^ α =
      threeDimNormQ 1 1 u ^ q := by
    rw [threeDimNormQ_one_one, ← Real.rpow_mul hE1_nn, ← Real.rpow_mul hE1_nn]
    congr 1; dsimp [q]; ring
  rwa [hQ_n2, hQ_1] at hpow

/-- Finite-horizon subcritical higher-order 3D `Q_{n,m}` bound (`n \ge 2`, `m \ge 1`). -/
theorem exists_timeAvg_threeDimNormQ_higher_le {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ∃ M : DimensionlessITT → ℝ, (∀ P, 0 < M P) ∧ ∃ e > (0 : ℝ), ∃ S : ℝ, 1 ≤ S ∧
      ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
        ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
          {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
          IsPeriodicITTSolutionOn 3 P U u p → ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
            timeAvg T (fun t ↦ threeDimNormQ n m (u t)) ≤ M P + K * (T ^ (-e) + T ^ (-S)) := by
  obtain ⟨C, hC_pos, ⟨hp, hq, hpq⟩, hpt⟩ := exists_threeDimNormQ_higher_le hn hm
  obtain ⟨M₂, hM₂_pos, hM₂⟩ := exists_timeAvg_threeDimNormQ_one_succ_uniform (n := n + 2) (by omega)
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := exists_timeAvg_threeDimNormQ_one_succ_uniform (n := 1) le_rfl
  let p_exp := ((2 * (n : ℝ) + 3) / 2) *
    ((2 * (m : ℝ) * ((n : ℝ) - 1) + 3 * ((m : ℝ) - 1)) / (2 * (m : ℝ) * ((n : ℝ) + 1))) *
    scalingExponent n m 3
  let q_exp := (1 - (2 * (m : ℝ) * ((n : ℝ) - 1) + 3 * ((m : ℝ) - 1)) /
    (2 * (m : ℝ) * ((n : ℝ) + 1))) * scalingExponent n m 3 / 2
  refine ⟨fun P ↦ C * (p_exp * M₂ P + q_exp * M₁ P),
    fun P ↦ mul_pos hC_pos (add_pos (mul_pos hp (hM₂_pos P)) (mul_pos hq (hM₁_pos P))),
    1 / 3, by norm_num, 1, le_rfl, fun {P U} hU {u p} hsol ↦ ?_⟩
  obtain ⟨K₂, hK₂_nn, hK₂⟩ := hM₂ hU hsol
  obtain ⟨K₁, hK₁_nn, hK₁⟩ := hM₁ hU hsol
  refine ⟨C * (p_exp * K₂ + q_exp * K₁),
    mul_nonneg hC_pos.le (add_nonneg (mul_nonneg hp.le hK₂_nn) (mul_nonneg hq.le hK₁_nn)),
    fun {T} hT hsub ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hQ_c : ContinuousOn (fun t ↦ threeDimNormQ n m (u t)) (Set.Icc 0 T) :=
    ((hsol.continuousOn_unitLpNorm_iteratedGradHSNorm hU hm_pos hsub n).rpow_const fun _ _ ↦
      Or.inr (scalingExponent_pos (n := n) (d := 3) hm_pos
        (by push_cast; nlinarith)).le).congr
      fun t _ ↦ threeDimNormQ_apply n m (u t)
  have hQ2_c : ContinuousOn (fun t ↦ threeDimNormQ (n + 2) 1 (u t)) (Set.Icc 0 T) :=
    ((hsol.continuousOn_sobolevH hU (n + 2)).mono hsub |>.rpow_const fun _ _ ↦
      Or.inr (div_nonneg zero_le_one (by push_cast; linarith))).congr
      fun t _ ↦ threeDimNormQ_one_eq_sobolevH_rpow (by omega) (u t)
  have hQ1_c : ContinuousOn (fun t ↦ threeDimNormQ 1 1 (u t)) (Set.Icc 0 T) :=
    ((hsol.continuousOn_sobolevH hU 1).mono hsub).congr fun t _ ↦
      by dsimp only; rw [threeDimNormQ_one_one, sobolevH_apply]
  have hmono := timeAvg_mono hT (hQ_c.intervalIntegrable_of_Icc (μ := volume) hT.le)
    (((hQ2_c.rpow_const fun _ _ ↦ Or.inr hp.le).fun_mul
      (hQ1_c.rpow_const fun _ _ ↦ Or.inr hq.le)).const_mul C |>.intervalIntegrable_of_Icc
      (μ := volume) hT.le) fun t ht ↦ by
    simpa only [mul_assoc] using hpt (u t) (hsol.u_periodic t (hsub ht))
      ((hsol.u_spatial_smooth t (hsub ht)).of_le (by simp))
  rw [timeAvg_const_mul] at hmono
  have hhold := timeAvg_mul_rpow_le hT hp hq hpq hQ2_c hQ1_c
    (fun t _ ↦ threeDimNormQ_nonneg (n + 2) 1 (u t)) (fun t _ ↦ threeDimNormQ_nonneg 1 1 (u t))
  have hgm := Real.geom_mean_le_arith_mean2_weighted hp.le hq.le
    (timeAvg_nonneg hT fun t _ ↦ threeDimNormQ_nonneg (n + 2) 1 (u t))
    (timeAvg_nonneg hT fun t _ ↦ threeDimNormQ_nonneg 1 1 (u t)) hpq
  have h2 := hK₂ hT hsub
  have h1 := hK₁ hT hsub
  have hcomb : p_exp * timeAvg T (fun t ↦ threeDimNormQ (n + 2) 1 (u t)) +
        q_exp * timeAvg T (fun t ↦ threeDimNormQ 1 1 (u t)) ≤
      (p_exp * M₂ P + q_exp * M₁ P) + (p_exp * K₂ + q_exp * K₁) * (T ^ (-(1 / 3 : ℝ)) + T⁻¹) := by
    have hp_l := mul_le_mul_of_nonneg_left h2 hp.le
    have hq_l := mul_le_mul_of_nonneg_left h1 hq.le
    dsimp only [p_exp, q_exp]; linarith
  have hmul := mul_le_mul_of_nonneg_left ((hhold.trans hgm).trans hcomb) hC_pos.le
  simp only [Real.rpow_neg_one]
  exact hmono.trans (hmul.trans_eq (by ring))

/-- Asymptotic subcritical higher-order 3D `Q_{n,m}` bound (`n \ge 2`, `m \ge 1`). -/
theorem exists_limsup_timeAvg_threeDimNormQ_higher_le {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ∃ M : DimensionlessITT → ℝ, (∀ P, 0 < M P) ∧
      ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
        ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
          {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
          IsPeriodicITTSolutionOn 3 P U u p → Set.Ici (0 : ℝ) ⊆ U →
            Filter.limsup (fun T ↦ timeAvg T (fun t ↦ threeDimNormQ n m (u t)))
              Filter.atTop ≤ M P := by
  obtain ⟨M, hM_pos, e, he_pos, S, hS, hM⟩ := exists_timeAvg_threeDimNormQ_higher_le hn hm
  refine ⟨M, hM_pos, fun {P U} hU {u p} hsol hsub ↦ ?_⟩
  obtain ⟨K, _, hK⟩ := hM hU hsol
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS
  have hlim : Tendsto (fun T ↦ M P + K * (T ^ (-e) + T ^ (-S))) Filter.atTop (𝓝 (M P)) := by
    simpa using tendsto_const_nhds.add
      (((tendsto_rpow_neg_atTop he_pos).add (tendsto_rpow_neg_atTop hS_pos)).const_mul K)
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun T ↦ timeAvg T (fun t ↦ threeDimNormQ n m (u t))) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦
        timeAvg_nonneg hT fun _ _ ↦ threeDimNormQ_nonneg n m _)
  exact (Filter.limsup_le_limsup ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦
    hK hT (fun _ hτ ↦ hsub hτ.1)) hcob hlim.isBoundedUnder_le).trans_eq hlim.limsup_eq

end Papers.arxiv_2206_00414

end
