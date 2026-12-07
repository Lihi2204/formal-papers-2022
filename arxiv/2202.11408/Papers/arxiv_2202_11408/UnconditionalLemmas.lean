module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Siemianowski, "Brezis--Kato Type
   Regularity Results for Higher Order Elliptic Operators", arXiv:2202.11408 (arXiv:2202.11408v1),
   https://arxiv.org/abs/2202.11408. Original paper copyright (c) 2022 Jakub Siemianowski,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_11408.Defs

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Unconditional Preliminary Propositions and Perturbation Lemmas

This module formalizes the unconditionally provable analytical results of Jakub Siemianowski,
*Brezis--Kato Type Regularity Results for Higher Order Elliptic Operators* (`arXiv:2202.11408v1`):

* **Kato's perturbation invertibility lemma** (Kato 1995, Ch. IV, §1, Theorem 1.16, used in
  Proposition 2.6): bounded invertibility of `T - Q` under a relatively `T`-bounded perturbation
  `‖Q u‖ ≤ θ ‖T u‖` with `0 ≤ θ < 1`.
* **Local measurability of `L^p_loc`, Carathéodory compositions, and strong solutions**
  (`MemComplexLpLoc.aestronglyMeasurable_restrict`, `IsCaratheodoryOn.aestronglyMeasurable_comp`,
  `IsStrongSolution.aestronglyMeasurable_comp`).
* **Proposition 2.3** (`prop2_memComplexLpLoc_comp`): local `L^{Ns/(N+2ms)}`
  integrability of the Carathéodory composition `g(·, u)` when `u ∈ L^s_loc(Ω)` (`s ≥ N/(N-2m)`)
  and `‖g(x, u(x))‖ ≤ pot(x)(1 + ‖u(x)‖)` with `0 ≤ pot ∈ L^{N/(2m)}_loc(Ω)`.
* **Lemma 2.4** (`lem1_exists_lp_linfty_decomp`): Van der Vorst's `L^p + L^∞`
  splitting `a v = q_ε v + f_ε` with `‖q_ε‖_{L^p(U)} < ε` and `f_ε ∈ L^∞(U)`.
* **Polynomial-to-Brezis–Kato potential reductions and composition integrability** (equation
  `(2.14)` in the proof of Theorem 2.1, and the corresponding reductions in Theorems 3.2 and 3.3),
  together with real-exponent local Sobolev and Morrey wrappers on `MemComplexWkpRealLoc`.

## Main declarations

* `Papers.arxiv_2202_11408.kato_thm_iv_1_16_bijective`
* `Papers.arxiv_2202_11408.MemComplexLpLoc.aestronglyMeasurable_restrict`
* `Papers.arxiv_2202_11408.IsCaratheodoryOn.aestronglyMeasurable_comp`
* `Papers.arxiv_2202_11408.IsStrongSolution.aestronglyMeasurable_comp`
* `Papers.arxiv_2202_11408.prop2_memComplexLpLoc_comp`
* `Papers.arxiv_2202_11408.lem1_exists_lp_linfty_decomp`
* `Papers.arxiv_2202_11408.polynomialGrowth_implies_brezisKatoPotential`
* `Papers.arxiv_2202_11408.polynomialGrowth_veryWeak_implies_brezisKatoPotential`
* `Papers.arxiv_2202_11408.polynomialGrowth_divForm_implies_brezisKatoPotential`
* `Papers.arxiv_2202_11408.memComplexLpLoc_comp_of_polynomialGrowth`
* `Papers.arxiv_2202_11408.MemComplexWkpRealLoc.memComplexCkHolderLoc_of_forall`

## Source correspondence

Corresponds to `main.tex` Section 1 (line 287 Carathéodory
superposition), Proposition 2.3, Lemma 2.4, the unnumbered relative-boundedness display in the
proof of Proposition 2.6 (`main.tex:588–592`, Kato Ch. IV Thm. 1.16), equation `(2.14)`
(`main.tex:762`), and the polynomial-growth reductions in Theorems 3.2 and 3.3.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_11408

open Filter HigherOrderElliptic MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

section KatoPerturbation

/-- Kato's perturbation stability of bounded invertibility (Kato 1995, *Perturbation Theory for
Linear Operators*, Ch. IV, §1, Theorem 1.16): if `T : D →ₗ[ℂ] Y` admits a bounded right-and-left
inverse `Tinv : Y →L[ℂ] D` and `Q : D →ₗ[ℂ] Y` satisfies `‖Q u‖ ≤ θ ‖T u‖` for all `u : D` with
`0 ≤ θ < 1`, then `T - Q : D →ₗ[ℂ] Y` is bijective. -/
theorem kato_thm_iv_1_16_bijective {D Y : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (T Q : D →ₗ[ℂ] Y) (Tinv : Y →L[ℂ] D)
    (hRT : ∀ y : Y, T (Tinv y) = y) (hLT : ∀ u : D, Tinv (T u) = u)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hQ : ∀ u : D, ‖Q u‖ ≤ θ * ‖T u‖) :
    Function.Bijective (T - Q) := by
  let S0 : Y →ₗ[ℂ] Y := Q.comp Tinv.toLinearMap
  have hS0 : ∀ y : Y, ‖S0 y‖ ≤ θ * ‖y‖ := fun y ↦ by
    simpa [S0, hRT y] using hQ (Tinv y)
  let SL : Y →L[ℂ] Y := S0.mkContinuous θ hS0
  have hSL_norm : ‖SL‖ < 1 := (LinearMap.mkContinuous_norm_le S0 hθ0 hS0).trans_lt hθ1
  let U : (Y →L[ℂ] Y)ˣ := Units.oneSub SL hSL_norm
  have hU_val : (U : Y →L[ℂ] Y) = 1 - SL := Units.val_oneSub SL hSL_norm
  have hfactor : ∀ u : D, (T - Q) u = (U : Y →L[ℂ] Y) (T u) := fun u ↦ by
    rw [hU_val]
    simp [SL, S0, hLT u, sub_eq_add_neg]
  refine ⟨fun u₁ u₂ h12 ↦ ?_, fun y ↦ ?_⟩
  · have hTu : (U : Y →L[ℂ] Y) (T u₁) = (U : Y →L[ℂ] Y) (T u₂) := by
      rw [← hfactor u₁, ← hfactor u₂, h12]
    have hT12 : T u₁ = T u₂ := by
      have h1 := congrArg (fun z ↦ ((U⁻¹ : (Y →L[ℂ] Y)ˣ) : Y →L[ℂ] Y) z) hTu
      change ((U⁻¹ * U : (Y →L[ℂ] Y)ˣ) : Y →L[ℂ] Y) (T u₁) =
        ((U⁻¹ * U : (Y →L[ℂ] Y)ˣ) : Y →L[ℂ] Y) (T u₂) at h1
      simpa using h1
    rw [← hLT u₁, ← hLT u₂, hT12]
  · refine ⟨Tinv (((U⁻¹ : (Y →L[ℂ] Y)ˣ) : Y →L[ℂ] Y) y), ?_⟩
    rw [hfactor, hRT]
    change ((U * U⁻¹ : (Y →L[ℂ] Y)ˣ) : Y →L[ℂ] Y) y = y
    simp

end KatoPerturbation

section LocalMeasurability

variable {N : ℕ}

private lemma aestronglyMeasurable_finset_sum {ι α β : Type*} [MeasurableSpace α]
    [NormedAddCommGroup β] {μ : Measure α} (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aestronglyMeasurable_const (b := (0 : β)) (μ := μ)
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        (fun x ↦ f a x + ∑ i ∈ s, f i x) := by
      funext x
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Any locally `L^p` function `u ∈ L^p_loc(Ω; ℂ)` is a.e. strongly measurable on `Ω` with
respect to restricted Lebesgue measure. -/
theorem MemComplexLpLoc.aestronglyMeasurable_restrict
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞}
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : MemComplexLpLoc Ω p u) :
    AEStronglyMeasurable u (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  let Cov := {V : Opens (EuclideanSpace ℝ (Fin N)) // IsCompactlyContained V Ω}
  have hcov : (Ω : Set (EuclideanSpace ℝ (Fin N))) = ⋃ V : Cov, (V.1 : Set _) := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
      have hcb : Metric.closedBall x (r / 2) ⊆ Ω :=
        (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
      exact Set.mem_iUnion.2 ⟨⟨⟨Metric.ball x (r / 2), Metric.isOpen_ball⟩,
        isCompactlyContained_ball hcb⟩, Metric.mem_ball_self (half_pos hr)⟩
    · obtain ⟨V, hxV⟩ := Set.mem_iUnion.1 hx
      exact V.2.le hxV
  obtain ⟨T, hTc, hTu⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun V : Cov ↦ (V.1 : Set (EuclideanSpace ℝ (Fin N)))) (fun V ↦ V.1.isOpen)
  have : Countable T := hTc.to_subtype
  have hΩ_eq : (Ω : Set (EuclideanSpace ℝ (Fin N))) =
      ⋃ V : T, (V.1.1 : Set (EuclideanSpace ℝ (Fin N))) := by
    rw [hcov, ← hTu, Set.biUnion_eq_iUnion]
  rw [hΩ_eq, aestronglyMeasurable_iUnion_iff]
  intro V
  exact (hu V.1.1 V.1.2).aestronglyMeasurable

/-- Carathéodory superposition measurability: if `g` is Carathéodory on `Ω` and `u` is a.e.
strongly measurable on `Ω`, then `x ↦ g x (u x)` is a.e. strongly measurable on `Ω`. -/
theorem IsCaratheodoryOn.aestronglyMeasurable_comp
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ} (hg : IsCaratheodoryOn Ω g)
    {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hu : AEStronglyMeasurable u (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) :
    AEStronglyMeasurable (fun x ↦ g x (u x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  classical
  rcases (isCaratheodoryOn_iff Ω g).1 hg with ⟨hg_meas, hg_cont⟩
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let v : EuclideanSpace ℝ (Fin N) → ℂ := hu.mk u
  have hv_m : Measurable v := hu.stronglyMeasurable_mk.measurable
  have huv : u =ᵐ[μ] v := hu.ae_eq_mk
  let s : ℕ → SimpleFunc (EuclideanSpace ℝ (Fin N)) ℂ :=
    SimpleFunc.approxOn v hv_m Set.univ 0 (Set.mem_univ 0)
  have hs_meas : ∀ n : ℕ, AEStronglyMeasurable (fun x ↦ g x (s n x)) μ := fun n ↦ by
    have heq : (fun x ↦ g x (s n x)) =
        fun x ↦ ∑ c ∈ (s n).range, ((s n) ⁻¹' {c}).indicator (fun y ↦ g y c) x := by
      funext x
      symm
      rw [Finset.sum_eq_single (s n x)]
      · exact Set.indicator_of_mem rfl _
      · intro c _ hc
        exact Set.indicator_of_notMem (f := fun y ↦ g y c)
          (fun hmem : x ∈ (s n) ⁻¹' {c} ↦ hc (Set.mem_singleton_iff.1 hmem).symm)
      · intro hnot
        exact absurd ((s n).mem_range_self x) hnot
    rw [heq]
    exact aestronglyMeasurable_finset_sum (s n).range fun c _ ↦
      (hg_meas c).indicator ((s n).measurableSet_fiber c)
  have hv_comp : AEStronglyMeasurable (fun x ↦ g x (v x)) μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop hs_meas ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ
    have htend : Tendsto (fun n ↦ s n x) atTop (𝓝 (v x)) :=
      SimpleFunc.tendsto_approxOn hv_m (Set.mem_univ 0) (by simp)
    exact ((hg_cont x hxΩ).tendsto (v x)).comp htend
  exact hv_comp.congr (huv.mono fun x hx ↦ congrArg (g x) hx.symm)

private lemma memComplexLpLoc_localWeakMultiDeriv
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : MemComplexWkpLoc Ω p k u)
    (α : MultiIndex N) (hα : MultiIndex.degree α ≤ k) :
    MemComplexLpLoc Ω p (localWeakMultiDeriv α hα hu) := fun U hU ↦ by
  obtain ⟨w, hw⟩ := hu U hU
  exact (Lp.memLp (weakMultiDeriv α hα w)).ae_eq
    (localWeakMultiDeriv_ae_eq α hα hu hU w hw).symm

/-- For any strong solution `u` of `Lu = g(x, u)` a.e. in `Ω` under standing `L^∞_loc`
coefficient assumptions, the right-hand side `x ↦ g x (u x)` is automatically a.e. strongly
measurable on `Ω`. -/
theorem IsStrongSolution.aestronglyMeasurable_comp
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ} {m : ℕ}
    {a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    {g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ} {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (ha : HasStandingCoeffAssumptions Ω m a) (hsol : IsStrongSolution Ω p m a g u) :
    AEStronglyMeasurable (fun x ↦ g x (u x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  rw [hasStandingCoeffAssumptions_def] at ha
  rw [isStrongSolution_def] at hsol
  rcases hsol with ⟨hp, hu, heq⟩
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
  have hL_meas : AEStronglyMeasurable (diffOpLocalApply m a hu)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
    have hfun : diffOpLocalApply m a hu = fun x ↦
        (-1 : ℂ) ^ m * ∑ α ∈ (multiIndicesLe N (2 * m)).attach,
          a α.1 x * localWeakMultiDeriv α.1 (mem_multiIndicesLe.1 α.2) hu x := by
      funext x
      exact diffOpLocalApply_def m a hu x
    rw [hfun]
    refine (aestronglyMeasurable_finset_sum (multiIndicesLe N (2 * m)).attach
      fun α _ ↦ ?_).const_mul ((-1 : ℂ) ^ m)
    have hdeg : MultiIndex.degree α.1 ≤ 2 * m := mem_multiIndicesLe.1 α.2
    have ha_meas := MemComplexLpLoc.aestronglyMeasurable_restrict (ha.1 α.1 hdeg)
    have hD_meas := MemComplexLpLoc.aestronglyMeasurable_restrict
      (memComplexLpLoc_localWeakMultiDeriv hu α.1 hdeg)
    exact ha_meas.mul hD_meas
  exact hL_meas.congr heq

end LocalMeasurability

section BrezisKatoLemmas

variable {N : ℕ}

/-- Measurable-composition form of local `L^{Ns/(N + 2ms)}` integrability under a Brezis–Kato
potential bound: if `m ≥ 1`, `N > 2m`, `s ≥ N / (N - 2m)`, `u ∈ L^s_loc(Ω)`, `x ↦ g x (u x)` is
a.e. strongly measurable on `Ω`, and `HasBrezisKatoPotentialBound Ω m g u` holds, then
`g(·, u) ∈ L^{Ns/(N + 2ms)}_loc(Ω)`. -/
theorem prop2_memComplexLpLoc_comp_of_measurable {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N)
    {g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ} {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hg_meas : AEStronglyMeasurable (fun x ↦ g x (u x)) (volume.restrict (Ω : Set _)))
    {s : ℝ} (hs : (N : ℝ) / ((N : ℝ) - 2 * (m : ℝ)) ≤ s)
    (hu : MemComplexLpLoc Ω (ENNReal.ofReal s) u)
    (hpot : HasBrezisKatoPotentialBound Ω m g u) :
    MemComplexLpLoc Ω (ENNReal.ofReal ((N : ℝ) * s / ((N : ℝ) + 2 * (m : ℝ) * s)))
      (fun x ↦ g x (u x)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hN2m_pos : (0 : ℝ) < (N : ℝ) - 2 * (m : ℝ) := by
    have : (2 * m : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  have hs_pos : 0 < s := lt_of_lt_of_le (div_pos hN_pos hN2m_pos) hs
  have hden_pos : 0 < (N : ℝ) + 2 * (m : ℝ) * s := by positivity
  let q : ℝ := (N : ℝ) * s / ((N : ℝ) + 2 * (m : ℝ) * s)
  let r₀ : ℝ := (N : ℝ) / (2 * (m : ℝ))
  have hq_ge_one : 1 ≤ q := by
    rw [le_div_iff₀ hden_pos, one_mul]
    rw [div_le_iff₀ hN2m_pos] at hs
    nlinarith
  have hq_le_r₀ : q ≤ r₀ := by
    dsimp only [q, r₀]
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    nlinarith
  have hinv : q⁻¹ = r₀⁻¹ + s⁻¹ := by
    dsimp only [q, r₀]
    field_simp [hN_pos.ne', hm_pos.ne', hs_pos.ne', hden_pos.ne']
    ring
  rw [hasBrezisKatoPotentialBound_def] at hpot
  obtain ⟨pot, hpot_nonneg, hpot_lp, hbound⟩ := hpot
  intro U hU
  have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono subset_closure).trans_lt hU.1.measure_lt_top⟩
  have hpotU : MemLp (fun x ↦ (pot x : ℂ)) (ENNReal.ofReal r₀) (volume.restrict (U : Set _)) :=
    hpot_lp U hU
  have hpotU_real : MemLp pot (ENNReal.ofReal r₀) (volume.restrict (U : Set _)) := by
    have h1 := hpotU.norm
    refine h1.ae_eq (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [Real.norm_of_nonneg (hpot_nonneg x)]
  have hpotU_q : MemLp pot (ENNReal.ofReal q) (volume.restrict (U : Set _)) :=
    hpotU_real.mono_exponent (ENNReal.ofReal_le_ofReal hq_le_r₀)
  have huU : MemLp u (ENNReal.ofReal s) (volume.restrict (U : Set _)) := hu U hU
  have hprod : MemLp (fun x ↦ pot x * ‖u x‖) (ENNReal.ofReal q) (volume.restrict (U : Set _)) := by
    have hp_pos : 0 < r₀ := by positivity
    have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq_ge_one
    have hinv_enn : (ENNReal.ofReal q)⁻¹ = (ENNReal.ofReal r₀)⁻¹ + (ENNReal.ofReal s)⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos hq_pos, ← ENNReal.ofReal_inv_of_pos hp_pos,
        ← ENNReal.ofReal_inv_of_pos hs_pos, ← ENNReal.ofReal_add (inv_nonneg.2 hp_pos.le)
        (inv_nonneg.2 hs_pos.le), hinv]
    have : ENNReal.HolderTriple (ENNReal.ofReal r₀) (ENNReal.ofReal s) (ENNReal.ofReal q) :=
      ⟨hinv_enn.symm⟩
    exact hpotU_real.mul huU.norm
  have hrhs : MemLp (fun x ↦ pot x * (1 + ‖u x‖)) (ENNReal.ofReal q)
      (volume.restrict (U : Set _)) := by
    have heq : (fun x ↦ pot x * (1 + ‖u x‖)) = (fun x ↦ pot x + pot x * ‖u x‖) := by
      funext x; ring
    rw [heq]
    exact hpotU_q.add hprod
  have hgU_meas : AEStronglyMeasurable (fun x ↦ g x (u x)) (volume.restrict (U : Set _)) :=
    hg_meas.mono_measure (Measure.restrict_mono (SetLike.coe_subset_coe.2 hU.le) le_rfl)
  have hboundU : ∀ᵐ x ∂volume.restrict (U : Set _), ‖g x (u x)‖ ≤ ‖pot x * (1 + ‖u x‖)‖ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.2 hU.le) hbound] with x hx
    have hnonneg : 0 ≤ pot x * (1 + ‖u x‖) := mul_nonneg (hpot_nonneg x) (by positivity)
    rw [Real.norm_of_nonneg hnonneg]
    exact hx
  exact hrhs.of_le hgU_meas hboundU

/-- Local `L^{Ns/(N + 2ms)}` integrability of a Carathéodory nonlinearity under a Brezis–Kato
potential bound: let `m ≥ 1`, `N > 2m`, `g` be Carathéodory on `Ω`, and `s ≥ N / (N - 2m)`. If
`u ∈ L^s_loc(Ω)` and `‖g(x, u(x))‖ ≤ pot(x)(1 + ‖u(x)‖)` a.e. in `Ω` for a non-negative
`pot ∈ L^{N/(2m)}_loc(Ω)`, then `g(·, u) ∈ L^{Ns/(N + 2ms)}_loc(Ω)`. -/
theorem prop2_memComplexLpLoc_comp {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N)
    {g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ} (hg : IsCaratheodoryOn Ω g)
    {u : EuclideanSpace ℝ (Fin N) → ℂ}
    {s : ℝ} (hs : (N : ℝ) / ((N : ℝ) - 2 * (m : ℝ)) ≤ s)
    (hu : MemComplexLpLoc Ω (ENNReal.ofReal s) u)
    (hpot : HasBrezisKatoPotentialBound Ω m g u) :
    MemComplexLpLoc Ω (ENNReal.ofReal ((N : ℝ) * s / ((N : ℝ) + 2 * (m : ℝ) * s)))
      (fun x ↦ g x (u x)) :=
  prop2_memComplexLpLoc_comp_of_measurable hm hN
    (hg.aestronglyMeasurable_comp (MemComplexLpLoc.aestronglyMeasurable_restrict hu))
    hs hu hpot

/-- General polynomial-to-Brezis–Kato potential reduction: when `m ≥ 1`, `N > 2m`, `s > 0`,
`r > 1`, `(r - 1) * (N / (2m)) = s`, `u ∈ L^s_loc(Ω)`, and `‖g(x, z)‖ ≤ C (1 + ‖z‖^r)` on `Ω`,
the quotient `pot(x) = ‖g(x, u(x))‖ / (1 + ‖u(x)‖)` belongs to `L^{N/(2m)}_loc(Ω)` and witnesses
`HasBrezisKatoPotentialBound Ω m g u`. -/
theorem polynomialGrowth_implies_brezisKatoPotential_of_exp
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N)
    {g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ} {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hg_meas : AEStronglyMeasurable (fun x ↦ g x (u x)) (volume.restrict (Ω : Set _)))
    {s r : ℝ} (hs : 0 < s) (hr : 1 < r)
    (hexp : (r - 1) * ((N : ℝ) / (2 * (m : ℝ))) = s)
    (hu : MemComplexLpLoc Ω (ENNReal.ofReal s) u)
    (hpoly : HasPolynomialGrowth Ω g r) :
    HasBrezisKatoPotentialBound Ω m g u := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  let q₀ : ℝ := (N : ℝ) / (2 * (m : ℝ))
  have hq₀_gt_one : 1 < q₀ := (one_lt_div (by positivity)).2 (by exact_mod_cast hN)
  have hq₀_pos : 0 < q₀ := zero_lt_one.trans hq₀_gt_one
  have hr_nonneg : 0 ≤ r := zero_le_one.trans hr.le
  have hr1_pos : 0 < r - 1 := sub_pos.2 hr
  have hs_ne_zero : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.2 hs).ne'
  have hq₀_ne_zero : ENNReal.ofReal q₀ ≠ 0 := (ENNReal.ofReal_pos.2 hq₀_pos).ne'
  rw [hasPolynomialGrowth_def] at hpoly
  obtain ⟨C, hC0, hC⟩ := hpoly
  let pot : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ‖g x (u x)‖ / (1 + ‖u x‖)
  rw [hasBrezisKatoPotentialBound_def]
  refine ⟨pot, fun x ↦ div_nonneg (norm_nonneg _) (by positivity), ?_, ?_⟩
  · intro U hU
    have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact (measure_mono subset_closure).trans_lt hU.1.measure_lt_top⟩
    have huU : MemLp u (ENNReal.ofReal s) (volume.restrict (U : Set _)) := hu U hU
    have hur : MemLp (fun x ↦ ‖u x‖ ^ (r - 1)) (ENNReal.ofReal q₀)
        (volume.restrict (U : Set _)) := by
      have hur_meas : AEStronglyMeasurable (fun x ↦ ‖u x‖ ^ (r - 1))
          (volume.restrict (U : Set _)) :=
        (huU.aestronglyMeasurable.norm.aemeasurable.pow_const (r - 1)).aestronglyMeasurable
      rw [← integrable_norm_rpow_iff hur_meas hq₀_ne_zero ENNReal.ofReal_ne_top]
      refine (huU.integrable_norm_rpow hs_ne_zero ENNReal.ofReal_ne_top).congr
        (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal hs.le, ENNReal.toReal_ofReal hq₀_pos.le,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) (r - 1)),
        ← Real.rpow_mul (norm_nonneg _), hexp]
    have hconst : MemLp (fun _ : EuclideanSpace ℝ (Fin N) ↦ (2 * C : ℝ)) (ENNReal.ofReal q₀)
        (volume.restrict (U : Set _)) := memLp_const (2 * C)
    have hdom : MemLp (fun x ↦ 2 * C * (1 + ‖u x‖ ^ (r - 1))) (ENNReal.ofReal q₀)
        (volume.restrict (U : Set _)) := by
      have heq : (fun x ↦ 2 * C * (1 + ‖u x‖ ^ (r - 1))) =
          (fun x ↦ 2 * C + (2 * C) * ‖u x‖ ^ (r - 1)) := by
        funext x; ring
      rw [heq]
      exact hconst.add (hur.const_mul (2 * C))
    have hpot_meas : AEStronglyMeasurable (fun x ↦ (pot x : ℂ))
        (volume.restrict (U : Set _)) := by
      have hgU := hg_meas.mono_measure
        (Measure.restrict_mono (SetLike.coe_subset_coe.2 hU.le) le_rfl)
      have huU_meas := huU.aestronglyMeasurable
      exact Complex.continuous_ofReal.comp_aestronglyMeasurable
        (hgU.norm.aemeasurable.div
          (aemeasurable_const.add huU_meas.norm.aemeasurable)).aestronglyMeasurable
    refine hdom.of_le hpot_meas ?_
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hxU
    have hxΩ : x ∈ Ω := hU.le hxU
    have hpot_nonneg : 0 ≤ pot x := div_nonneg (norm_nonneg _) (by positivity)
    have hrhs_nonneg : 0 ≤ 2 * C * (1 + ‖u x‖ ^ (r - 1)) := by positivity
    rw [Complex.norm_real, Real.norm_of_nonneg hpot_nonneg, Real.norm_of_nonneg hrhs_nonneg]
    have hgx := hC x hxΩ (u x)
    have hdiv : pot x ≤ C * (1 + ‖u x‖ ^ r) / (1 + ‖u x‖) :=
      div_le_div_of_nonneg_right hgx (by positivity)
    refine hdiv.trans ?_
    by_cases hu1 : ‖u x‖ ≤ 1
    · have hp1' : ‖u x‖ ^ r ≤ 1 := Real.rpow_le_one (norm_nonneg _) hu1 hr_nonneg
      have h1 : C * (1 + ‖u x‖ ^ r) / (1 + ‖u x‖) ≤ 2 * C := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg (u x)]
      nlinarith [Real.rpow_nonneg (norm_nonneg (u x)) (r - 1), hr1_pos]
    · push Not at hu1
      have hu0 : 0 < ‖u x‖ := zero_lt_one.trans hu1
      have h1_le : 1 ≤ ‖u x‖ ^ r := Real.one_le_rpow hu1.le hr_nonneg
      have hr_split : ‖u x‖ ^ r = ‖u x‖ ^ (r - 1) * ‖u x‖ := by
        have := Real.rpow_add hu0 (r - 1) 1
        simpa [sub_add_cancel] using this
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.rpow_nonneg (norm_nonneg (u x)) (r - 1)]
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    have hpos : 0 < 1 + ‖u x‖ := by positivity
    simp only [pot]
    rw [div_mul_cancel₀ _ hpos.ne']

/-- Subcritical strong-solution polynomial-to-potential reduction: when `1 < p < N/(2m)`,
`u ∈ L^{Np/(N-2mp)}_loc(Ω)`, and `‖g(x, s)‖ ≤ C (1 + ‖s‖^{N/(N-2mp)})`,
`HasBrezisKatoPotentialBound Ω m g u` holds. -/
theorem polynomialGrowth_implies_brezisKatoPotential
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N)
    {g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ} {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hg_meas : AEStronglyMeasurable (fun x ↦ g x (u x)) (volume.restrict (Ω : Set _)))
    {p : ℝ} (hp1 : 1 < p) (hpN : 2 * (m : ℝ) * p < (N : ℝ))
    (hu : MemComplexLpLoc Ω (ENNReal.ofReal ((N : ℝ) * p / ((N : ℝ) - 2 * (m : ℝ) * p))) u)
    (hpoly : HasPolynomialGrowth Ω g ((N : ℝ) / ((N : ℝ) - 2 * (m : ℝ) * p))) :
    HasBrezisKatoPotentialBound Ω m g u := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hden_pos : 0 < (N : ℝ) - 2 * (m : ℝ) * p := sub_pos.2 hpN
  have hs_pos : 0 < (N : ℝ) * p / ((N : ℝ) - 2 * (m : ℝ) * p) := by positivity
  have hr_gt_one : 1 < (N : ℝ) / ((N : ℝ) - 2 * (m : ℝ) * p) := by
    rw [one_lt_div hden_pos]
    have : 0 < 2 * (m : ℝ) * p := by positivity
    linarith
  have hexp : ((N : ℝ) / ((N : ℝ) - 2 * (m : ℝ) * p) - 1) * ((N : ℝ) / (2 * (m : ℝ))) =
      (N : ℝ) * p / ((N : ℝ) - 2 * (m : ℝ) * p) := by
    field_simp [hN_pos.ne', hm_pos.ne', hden_pos.ne']
    ring
  exact polynomialGrowth_implies_brezisKatoPotential_of_exp hm hN hg_meas hs_pos hr_gt_one
    hexp hu hpoly

/-- Very-weak-solution polynomial-to-potential reduction: when `m ≥ 1`, `N > 2m`,
`p > N / (N - 2m)`, `u ∈ L^p_loc(Ω)`, and `‖g(x, s)‖ ≤ C (1 + ‖s‖^{(N + 2mp)/N})`,
`HasBrezisKatoPotentialBound Ω m g u` holds. -/
theorem polynomialGrowth_veryWeak_implies_brezisKatoPotential
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N)
    {g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ} {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hg_meas : AEStronglyMeasurable (fun x ↦ g x (u x)) (volume.restrict (Ω : Set _)))
    {p : ℝ} (hp : (N : ℝ) / ((N : ℝ) - 2 * (m : ℝ)) < p)
    (hu : MemComplexLpLoc Ω (ENNReal.ofReal p) u)
    (hpoly : HasPolynomialGrowth Ω g (((N : ℝ) + 2 * (m : ℝ) * p) / (N : ℝ))) :
    HasBrezisKatoPotentialBound Ω m g u := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hN2m_pos : (0 : ℝ) < (N : ℝ) - 2 * (m : ℝ) := by
    have : (2 * m : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  have hp_pos : 0 < p := (div_pos hN_pos hN2m_pos).trans hp
  have hr_gt_one : 1 < ((N : ℝ) + 2 * (m : ℝ) * p) / (N : ℝ) := by
    rw [one_lt_div hN_pos]
    have : 0 < 2 * (m : ℝ) * p := by positivity
    linarith
  have hexp : (((N : ℝ) + 2 * (m : ℝ) * p) / (N : ℝ) - 1) *
      ((N : ℝ) / (2 * (m : ℝ))) = p := by
    field_simp [hN_pos.ne', hm_pos.ne']
    ring
  exact polynomialGrowth_implies_brezisKatoPotential_of_exp hm hN hg_meas hp_pos hr_gt_one
    hexp hu hpoly

/-- Divergence-form subcritical polynomial-to-potential reduction: when `m ≥ 1`, `N > 2m`,
`N / (N - m) < p`, `m * p < N`, `u ∈ L^{Np/(N - mp)}_loc(Ω)`, and
`‖g(x, s)‖ ≤ C (1 + ‖s‖^{(N + mp)/(N - mp)})`, `HasBrezisKatoPotentialBound Ω m g u` holds. -/
theorem polynomialGrowth_divForm_implies_brezisKatoPotential
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N)
    {g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ} {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hg_meas : AEStronglyMeasurable (fun x ↦ g x (u x)) (volume.restrict (Ω : Set _)))
    {p : ℝ} (hp : (N : ℝ) / ((N : ℝ) - (m : ℝ)) < p) (hpN : (m : ℝ) * p < (N : ℝ))
    (hu : MemComplexLpLoc Ω (ENNReal.ofReal ((N : ℝ) * p / ((N : ℝ) - (m : ℝ) * p))) u)
    (hpoly : HasPolynomialGrowth Ω g
      (((N : ℝ) + (m : ℝ) * p) / ((N : ℝ) - (m : ℝ) * p))) :
    HasBrezisKatoPotentialBound Ω m g u := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hNm_pos : (0 : ℝ) < (N : ℝ) - (m : ℝ) := by
    have : (2 * m : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  have hp_pos : 0 < p := (div_pos hN_pos hNm_pos).trans hp
  have hden_pos : 0 < (N : ℝ) - (m : ℝ) * p := sub_pos.2 hpN
  have hs_pos : 0 < (N : ℝ) * p / ((N : ℝ) - (m : ℝ) * p) := by positivity
  have hr_gt_one : 1 < ((N : ℝ) + (m : ℝ) * p) / ((N : ℝ) - (m : ℝ) * p) := by
    rw [one_lt_div hden_pos]
    have : 0 < (m : ℝ) * p := by positivity
    linarith
  have hexp : (((N : ℝ) + (m : ℝ) * p) / ((N : ℝ) - (m : ℝ) * p) - 1) *
      ((N : ℝ) / (2 * (m : ℝ))) = (N : ℝ) * p / ((N : ℝ) - (m : ℝ) * p) := by
    field_simp [hm_pos.ne', hden_pos.ne']
    ring
  exact polynomialGrowth_implies_brezisKatoPotential_of_exp hm hN hg_meas hs_pos hr_gt_one
    hexp hu hpoly

/-- Local `L^q_loc` integrability for all `q ≥ 1` of a polynomially growing composition
`g(·, u)` (`r ≥ 0`) whenever `u ∈ L^q_loc(Ω)` for every `q ≥ 1`. -/
theorem memComplexLpLoc_comp_of_polynomialGrowth
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ} {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hg_meas : AEStronglyMeasurable (fun x ↦ g x (u x)) (volume.restrict (Ω : Set _)))
    (hu : ∀ q : ℝ, 1 ≤ q → MemComplexLpLoc Ω (ENNReal.ofReal q) u)
    {r : ℝ} (hr : 0 ≤ r) (hpoly : HasPolynomialGrowth Ω g r) :
    ∀ q : ℝ, 1 ≤ q → MemComplexLpLoc Ω (ENNReal.ofReal q) (fun x ↦ g x (u x)) := by
  rw [hasPolynomialGrowth_def] at hpoly
  obtain ⟨C, hC0, hC⟩ := hpoly
  intro q hq U hU
  have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono subset_closure).trans_lt hU.1.measure_lt_top⟩
  let r' : ℝ := max r 1
  have hr'1 : 1 ≤ r' := le_max_right r 1
  have hr'_pos : 0 < r' := zero_lt_one.trans_le hr'1
  have hqr'1 : 1 ≤ q * r' := one_le_mul_of_one_le_of_one_le hq hr'1
  have huU : MemLp u (ENNReal.ofReal (q * r')) (volume.restrict (U : Set _)) :=
    hu (q * r') hqr'1 U hU
  have hur' : MemLp (fun x ↦ ‖u x‖ ^ r') (ENNReal.ofReal q) (volume.restrict (U : Set _)) := by
    have hpow := huU.norm_rpow_div (ENNReal.ofReal r')
    rw [ENNReal.toReal_ofReal hr'_pos.le] at hpow
    have hdiv : ENNReal.ofReal (q * r') / ENNReal.ofReal r' = ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_div_of_pos hr'_pos, mul_div_cancel_right₀ q hr'_pos.ne']
    rwa [hdiv] at hpow
  have hconst : MemLp (fun _ : EuclideanSpace ℝ (Fin N) ↦ (2 * C : ℝ)) (ENNReal.ofReal q)
      (volume.restrict (U : Set _)) := memLp_const (2 * C)
  have hdom : MemLp (fun x ↦ 2 * C + C * ‖u x‖ ^ r') (ENNReal.ofReal q)
      (volume.restrict (U : Set _)) := hconst.add (hur'.const_mul C)
  have hgU_meas : AEStronglyMeasurable (fun x ↦ g x (u x)) (volume.restrict (U : Set _)) :=
    hg_meas.mono_measure (Measure.restrict_mono (SetLike.coe_subset_coe.2 hU.le) le_rfl)
  refine hdom.of_le hgU_meas ?_
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hxU
  have hxΩ : x ∈ Ω := hU.le hxU
  have hrhs_nonneg : 0 ≤ 2 * C + C * ‖u x‖ ^ r' := by positivity
  rw [Real.norm_of_nonneg hrhs_nonneg]
  have hgx := hC x hxΩ (u x)
  have hpow_le : ‖u x‖ ^ r ≤ 1 + ‖u x‖ ^ r' := by
    by_cases hu1 : ‖u x‖ ≤ 1
    · have hle1 : ‖u x‖ ^ r ≤ 1 := Real.rpow_le_one (norm_nonneg _) hu1 hr
      linarith [Real.rpow_nonneg (norm_nonneg (u x)) r']
    · push Not at hu1
      have hle_r' : ‖u x‖ ^ r ≤ ‖u x‖ ^ r' :=
        Real.rpow_le_rpow_of_exponent_le hu1.le (le_max_left r 1)
      linarith
  nlinarith

/-- Van der Vorst's `L^p + L^∞` decomposition (Van der Vorst 1993, Appendix B, Lemma B.2): let
`1 ≤ p < ∞` and `U ⊆ ℝ^N`. Given `a ∈ L^p(U)` and `v ∈ L^1(U)`, for every `ε > 0` there exist
`q_ε ∈ L^p(U)` and `f_ε ∈ L^∞(U)` with `‖q_ε‖_{L^p(U)} < ε` and
`a(x) v(x) = q_ε(x) v(x) + f_ε(x)` for all `x ∈ U`. -/
theorem lem1_exists_lp_linfty_decomp {U : Set (EuclideanSpace ℝ (Fin N))}
    {p : ℝ} (hp : 1 ≤ p)
    {a v : EuclideanSpace ℝ (Fin N) → ℂ}
    (ha : MemLp a (ENNReal.ofReal p) (volume.restrict U))
    (hv : MemLp v 1 (volume.restrict U))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ qε fε : EuclideanSpace ℝ (Fin N) → ℂ,
      MemLp qε (ENNReal.ofReal p) (volume.restrict U) ∧
      MemLp fε ⊤ (volume.restrict U) ∧
      eLpNorm qε (ENNReal.ofReal p) (volume.restrict U) < ENNReal.ofReal ε ∧
      ∀ x ∈ U, a x * v x = qε x * v x + fε x := by
  classical
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  let S : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun k ↦
    {x | ‖a x‖ < (k : ℝ) + 1 ∧ ‖v x‖ < (k : ℝ) + 1}
  let q : ℕ → EuclideanSpace ℝ (Fin N) → ℂ := fun k x ↦
    if x ∈ S k then ((1 : ℂ) / ((k : ℂ) + 1)) * a x else a x
  let f : ℕ → EuclideanSpace ℝ (Fin N) → ℂ := fun k x ↦ (a x - q k x) * v x
  have hk_norm : ∀ k : ℕ, ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := fun k ↦ by
    have heq : ((k + 1 : ℕ) : ℂ) = (k : ℂ) + 1 := by push_cast; rfl
    rw [← heq, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
  have hS_meas : ∀ k : ℕ, NullMeasurableSet (S k) (volume.restrict U) := fun k ↦
    (ha.aestronglyMeasurable.norm.aemeasurable.nullMeasurable measurableSet_Iio).inter
      (hv.aestronglyMeasurable.norm.aemeasurable.nullMeasurable measurableSet_Iio)
  have hq_meas : ∀ k : ℕ, AEStronglyMeasurable (q k) (volume.restrict U) := fun k ↦
    AEStronglyMeasurable.piecewise (hS_meas k)
      (ha.aestronglyMeasurable.const_mul _).restrict ha.aestronglyMeasurable.restrict
  have hq_norm_le : ∀ k : ℕ, ∀ x, ‖q k x‖ ≤ ‖a x‖ := fun k x ↦ by
    dsimp only [q]
    split_ifs
    · rw [norm_mul, norm_div, norm_one, hk_norm]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀ hk1 (by positivity))
    · exact le_rfl
  have hq_lp : ∀ k : ℕ, MemLp (q k) (ENNReal.ofReal p) (volume.restrict U) := fun k ↦
    ha.of_le (hq_meas k) (Filter.Eventually.of_forall (hq_norm_le k))
  have hf_lp : ∀ k : ℕ, MemLp (f k) ⊤ (volume.restrict U) := fun k ↦ by
    have hf_meas : AEStronglyMeasurable (f k) (volume.restrict U) :=
      (ha.aestronglyMeasurable.sub (hq_meas k)).mul hv.aestronglyMeasurable
    refine memLp_top_of_bound hf_meas (((k : ℝ) + 1) ^ 2) (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [f, q]
    split_ifs with hx
    · have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk_ne : (k : ℂ) + 1 ≠ 0 := by
        intro h0; have := hk_norm k; rw [h0, norm_zero] at this; linarith
      have hdiff : a x - ((1 : ℂ) / ((k : ℂ) + 1)) * a x =
          ((k : ℂ) / ((k : ℂ) + 1)) * a x := by
        field_simp [hk_ne]
        ring
      rw [hdiff, norm_mul, norm_mul, norm_div, Complex.norm_natCast, hk_norm]
      have hfrac : (k : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hk1_pos]; linarith
      calc (k : ℝ) / ((k : ℝ) + 1) * ‖a x‖ * ‖v x‖
          ≤ 1 * ((k : ℝ) + 1) * ((k : ℝ) + 1) := by
            gcongr
            · exact hx.1.le
            · exact hx.2.le
        _ = ((k : ℝ) + 1) ^ 2 := by ring
    · simp only [sub_self, zero_mul, norm_zero]
      positivity
  have ha_pow_int : Integrable (fun x ↦ ‖a x‖ ^ p) (volume.restrict U) :=
    (ha.integrable_norm_rpow hp_ne_zero hp_ne_top).congr
      (Filter.Eventually.of_forall fun x ↦ by simp [ENNReal.toReal_ofReal hp_pos.le])
  have htendsto : Tendsto (fun k : ℕ ↦ ∫ x in U, ‖q k x‖ ^ p) atTop (𝓝 0) := by
    have h0 : (∫ _ : EuclideanSpace ℝ (Fin N) in U, (0 : ℝ)) = 0 := by simp
    rw [← h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖a x‖ ^ p)
      (Filter.Eventually.of_forall fun k ↦
        (hq_lp k).aestronglyMeasurable.norm.aemeasurable.pow_const p |>.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun k ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      ha_pow_int
      (Filter.Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hq_norm_le k x) hp_pos.le
    · obtain ⟨k₀, hk₀⟩ := exists_nat_gt (max ‖a x‖ ‖v x‖)
      have hev : ∀ᶠ k : ℕ in atTop, ‖q k x‖ ^ p = (‖a x‖ / ((k : ℝ) + 1)) ^ p := by
        filter_upwards [eventually_ge_atTop k₀] with k hk
        have hxS : x ∈ S k := by
          have hk' : max ‖a x‖ ‖v x‖ < (k : ℝ) + 1 := by
            have : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk
            linarith
          exact ⟨(le_max_left _ _).trans_lt hk', (le_max_right _ _).trans_lt hk'⟩
        simp [q, hxS, hk_norm, div_eq_mul_inv, mul_comm]
      refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
      have hdiv0 : Tendsto (fun k : ℕ ↦ ‖a x‖ / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hrpow0 : Tendsto (fun k : ℕ ↦ (‖a x‖ / ((k : ℝ) + 1)) ^ p) atTop (𝓝 ((0 : ℝ) ^ p)) :=
        hdiv0.rpow tendsto_const_nhds (Or.inr hp_pos)
      rwa [Real.zero_rpow hp_pos.ne'] at hrpow0
  have h_eps_pow : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((tendsto_order.1 htendsto).2 (ε ^ p) h_eps_pow)
  refine ⟨q k, f k, hq_lp k, hf_lp k, ?_, fun x _ ↦ by dsimp only [f]; ring⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top (hq_meas k),
    ENNReal.toReal_ofReal hp_pos.le, one_div]
  have hint_eq : (∫⁻ x in U, ‖q k x‖ₑ ^ p) = ENNReal.ofReal (∫ x in U, ‖q k x‖ ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      ((hq_lp k).integrable_norm_rpow hp_ne_zero hp_ne_top |>.congr
        (Filter.Eventually.of_forall fun x ↦ by simp [ENNReal.toReal_ofReal hp_pos.le]))
      (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
  rw [hint_eq]
  have hlt1 : ENNReal.ofReal (∫ x in U, ‖q k x‖ ^ p) < ENNReal.ofReal (ε ^ p) :=
    (ENNReal.ofReal_lt_ofReal_iff h_eps_pow).2 (hk k le_rfl)
  calc (ENNReal.ofReal (∫ x in U, ‖q k x‖ ^ p)) ^ p⁻¹
      < (ENNReal.ofReal (ε ^ p)) ^ p⁻¹ :=
        ENNReal.rpow_lt_rpow hlt1 (inv_pos.2 hp_pos)
    _ = ENNReal.ofReal ε := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hε.le p) (inv_nonneg.2 hp_pos.le),
          ← Real.rpow_mul hε.le, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]

end BrezisKatoLemmas

section RealSobolevWrappers

variable {N : ℕ}

/-- Exponent monotonicity for real-exponent local Sobolev spaces: if `1 ≤ q ≤ p`, then
`W^{k, p}_loc(Ω; ℂ) ⊆ W^{k, q}_loc(Ω; ℂ)`. -/
theorem MemComplexWkpRealLoc.mono_exponent
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p q : ℝ} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hu : MemComplexWkpRealLoc Ω p k u) (hq1 : 1 ≤ q) (hqp : q ≤ p) :
    MemComplexWkpRealLoc Ω q k u := by
  rw [memComplexWkpRealLoc_def] at hu ⊢
  rcases hu with ⟨hp1, hu⟩
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp1⟩
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hq1⟩
  exact ⟨hq1, hu.mono_exponent (ENNReal.ofReal_le_ofReal hqp)⟩

/-- Inclusion `W^{k, p}_loc(Ω; ℂ) ⊆ L^p_loc(Ω; ℂ)` for real exponent `p`. -/
theorem MemComplexWkpRealLoc.memComplexLpLoc
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hu : MemComplexWkpRealLoc Ω p k u) :
    MemComplexLpLoc Ω (ENNReal.ofReal p) u := by
  rw [memComplexWkpRealLoc_def] at hu
  rcases hu with ⟨hp1, hu⟩
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp1⟩
  exact hu.memComplexLpLoc

/-- Subcritical real-exponent local Sobolev embedding: if `N ≥ 1`, `k * p < N`, and
`1 ≤ q ≤ N * p / (N - k * p)`, then `W^{k, p}_loc(Ω; ℂ) ⊆ L^q_loc(Ω; ℂ)`. -/
theorem MemComplexWkpRealLoc.memComplexLpLoc_of_subcritical
    {k : ℕ} (hN : 1 ≤ N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {p q : ℝ} (hkp : (k : ℝ) * p < (N : ℝ))
    (hq1 : 1 ≤ q) (hqp : q ≤ (N : ℝ) * p / ((N : ℝ) - (k : ℝ) * p))
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : MemComplexWkpRealLoc Ω p k u) :
    MemComplexLpLoc Ω (ENNReal.ofReal q) u := by
  rw [memComplexWkpRealLoc_def] at hu
  rcases hu with ⟨hp1, hu⟩
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp1⟩
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hq1⟩
  have hp0 : 0 ≤ p := zero_le_one.trans hp1
  have hq0 : 0 ≤ q := zero_le_one.trans hq1
  exact hu.memComplexLpLoc_of_subcritical hN ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (by simpa [ENNReal.toReal_ofReal hp0] using hkp)
    (by simpa [ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal hq0] using hqp)

/-- Critical and supercritical real-exponent local Sobolev embedding: if `k < N`, `N ≤ k * p`,
and `1 ≤ q`, then `W^{k, p}_loc(Ω; ℂ) ⊆ L^q_loc(Ω; ℂ)`. -/
theorem MemComplexWkpRealLoc.memComplexLpLoc_of_supercritical
    {k : ℕ} (hkN : k < N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {p q : ℝ} (hkp : (N : ℝ) ≤ (k : ℝ) * p) (hq1 : 1 ≤ q)
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : MemComplexWkpRealLoc Ω p k u) :
    MemComplexLpLoc Ω (ENNReal.ofReal q) u := by
  rw [memComplexWkpRealLoc_def] at hu
  rcases hu with ⟨hp1, hu⟩
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp1⟩
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hq1⟩
  have hp0 : 0 ≤ p := zero_le_one.trans hp1
  exact hu.memComplexLpLoc_of_supercritical hkN ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (by simpa [ENNReal.toReal_ofReal hp0] using hkp)

/-- Higher-order local Morrey–Hölder regularity across all finite exponents: if `N ≥ 1` and
`u ∈ W^{k+1, q}_loc(Ω; ℂ)` for every `q ≥ 1`, then `u ∈ C^{k, h}_loc(Ω; ℂ)` for every
`0 < h < 1`. -/
theorem MemComplexWkpRealLoc.memComplexCkHolderLoc_of_forall
    {k : ℕ} (hN : 1 ≤ N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hu : ∀ q : ℝ, 1 ≤ q → MemComplexWkpRealLoc Ω q (k + 1) u)
    (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    MemComplexCkHolderLoc Ω k ⟨h, hh0.le⟩ u := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have h1h_pos : 0 < 1 - h := sub_pos.2 hh1
  let q : ℝ := (N : ℝ) / (1 - h) + 1
  have hdiv_pos : 0 < (N : ℝ) / (1 - h) := div_pos hN_pos h1h_pos
  have hq1 : 1 ≤ q := by dsimp only [q]; linarith
  have hq0 : 0 ≤ q := zero_le_one.trans hq1
  have hhq := hu q hq1
  rw [memComplexWkpRealLoc_def] at hhq
  rcases hhq with ⟨_, hu_q⟩
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hq1⟩
  let γ : ℝ≥0 := ⟨h, hh0.le⟩
  have hγ_coe : (γ : ℝ) = h := rfl
  refine hu_q.memComplexCkHolderLoc_of_morrey (γ := γ) hN ENNReal.ofReal_ne_top
    (by exact_mod_cast hh0) (by rw [hγ_coe]; exact hh1) ?_
  rw [ENNReal.toReal_ofReal hq0, hγ_coe]
  dsimp only [q]
  linarith

end RealSobolevWrappers

end Papers.arxiv_2202_11408
