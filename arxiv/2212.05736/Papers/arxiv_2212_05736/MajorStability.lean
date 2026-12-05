module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Stability analysis of
   mean field type control system with major agent", arXiv:2212.05736,
   https://arxiv.org/abs/2212.05736. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Stability analysis of mean
field type control system with major agent", arXiv:2212.05736 (v1),
https://arxiv.org/abs/2212.05736. Original paper copyright (c) 2022 Yurii Averboukh, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md.
-/

public import Papers.arxiv_2212_05736.StabilityEstimate

import TauCeti.Analysis.ODE.Gronwall

/-!
# Uniform Time-Integral Convergence under Narrow Convergence

This module formalizes Subsection 6.3 (Proposition 6.3) of Yurii
Averboukh, *"Stability analysis of mean field type control system with major agent"*
(`arXiv:2212.05736v1`), together with the continuous dependence of minor-agent trajectories on
initial state and relaxed control under `IsSLLL0`.

## Main declarations

* `timeRamp`: continuous piecewise-linear cutoff on $[0, T]$ equal to $1$ on $[0, n T / M]$ and
  $0$ on $[(n + 1) T / M, T]$.
* `tendsto_setIntegral_major_narrow`: uniform convergence in $t \in [0, T]$ of
  $\int_{[0, t] \times W} \psi(\tau, w) \, \zeta^k(d(\tau, w))$ along narrowly convergent relaxed
  controls $\zeta^k \to \zeta$ (Proposition 6.3).
* `continuous_minorTraj_family`: continuity of any family of minor-agent trajectories in
  $(x_0, \xi) \in \mathbb{R}^d \times \mathcal{U}$ under `IsSLLL0`.

## Source correspondence

Source file: `averboukh-stability_DI_ab.tex` (`arXiv:2212.05736v1`).

* Subsection 6.3 (`\label{prop:action_major}`, Proposition 6.3):
  `tendsto_setIntegral_major_narrow`.
-/

public section

noncomputable section

open Filter Set MeasureTheory TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_05736

section ActionMajor

/-- Continuous piecewise-linear ramp cutoff on `[0, T]` equal to `1` on `[0, n * T / M]` and `0` on
`[(n + 1) * T / M, T]`. -/
def timeRamp {T : ℝ} (_hT : 0 < T) (M : ℕ) (n : Fin M) (τ : TimeInterval T) : ℝ :=
  max 0 (min 1 (((n.1 + 1 : ℝ) * T - (M : ℝ) * τ.1) / T))

/-- Definitional equation for `timeRamp`. -/
theorem timeRamp_def {T : ℝ} (hT : 0 < T) (M : ℕ) (n : Fin M) :
    timeRamp hT M n = fun τ ↦ max 0 (min 1 (((n.1 + 1 : ℝ) * T - (M : ℝ) * τ.1) / T)) := by
  unfold timeRamp; rfl

/-- Evaluation equation for `timeRamp`. -/
@[simp, grind =]
theorem timeRamp_apply {T : ℝ} (hT : 0 < T) (M : ℕ) (n : Fin M) (τ : TimeInterval T) :
    timeRamp hT M n τ = max 0 (min 1 (((n.1 + 1 : ℝ) * T - (M : ℝ) * τ.1) / T)) := by
  unfold timeRamp; rfl

/-- `timeRamp` is continuous on `[0, T]`. -/
lemma continuous_timeRamp {T : ℝ} (hT : 0 < T) (M : ℕ) (n : Fin M) :
    Continuous (timeRamp hT M n) := by
  rw [timeRamp_def]
  exact continuous_const.max (continuous_const.min
    (((continuous_const.sub (continuous_const.mul continuous_subtype_val)).div_const T)))

/-- `timeRamp` takes nonnegative values. -/
lemma timeRamp_nonneg {T : ℝ} (hT : 0 < T) (M : ℕ) (n : Fin M) (τ : TimeInterval T) :
    0 ≤ timeRamp hT M n τ := by
  rw [timeRamp_apply]
  exact le_max_left 0 _

/-- `timeRamp` is bounded above by `1`. -/
lemma timeRamp_le_one {T : ℝ} (hT : 0 < T) (M : ℕ) (n : Fin M) (τ : TimeInterval T) :
    timeRamp hT M n τ ≤ 1 := by
  rw [timeRamp_apply]
  exact max_le zero_le_one (min_le_left 1 _)

/-- `timeRamp` equals `1` on `[0, n * T / M]`. -/
lemma timeRamp_eq_one {T : ℝ} (hT : 0 < T) (M : ℕ) (n : Fin M) {τ : TimeInterval T}
    (hτ : τ.1 ≤ (n.1 : ℝ) * T / (M : ℝ)) :
    timeRamp hT M n τ = 1 := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (Fin.pos n)
  have hmul : (M : ℝ) * τ.1 ≤ (n.1 : ℝ) * T := (le_div_iff₀' hM).mp hτ
  have hge : 1 ≤ ((n.1 + 1 : ℝ) * T - (M : ℝ) * τ.1) / T := by
    rw [le_div_iff₀ hT]
    linarith
  rw [timeRamp_apply, min_eq_left hge, max_eq_right zero_le_one]

/-- `timeRamp` equals `0` on `[(n + 1) * T / M, T]`. -/
lemma timeRamp_eq_zero {T : ℝ} (hT : 0 < T) (M : ℕ) (n : Fin M) {τ : TimeInterval T}
    (hτ : ((n.1 + 1 : ℝ) * T) / (M : ℝ) ≤ τ.1) :
    timeRamp hT M n τ = 0 := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (Fin.pos n)
  have hmul : (n.1 + 1 : ℝ) * T ≤ (M : ℝ) * τ.1 := (div_le_iff₀' hM).mp hτ
  have hle : ((n.1 + 1 : ℝ) * T - (M : ℝ) * τ.1) / T ≤ 0 := by
    rw [div_le_iff₀ hT]
    linarith
  rw [timeRamp_apply, min_eq_right (hle.trans zero_le_one), max_eq_left hle]

/-- Difference between the sharp `[0, t]` integral and the `timeRamp hT (N + 1) n` integral against
any relaxed control `ξ` is bounded by `C * (T / (N + 1))` when `t` lies in the `n`-th grid cell. -/
lemma norm_setIntegral_sub_timeRamp_le {T : ℝ} {W : Type*}
    [MetricSpace W] [CompactSpace W] [MeasurableSpace W] [BorelSpace W]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hT : 0 < T) (ξ : RelaxedControl T W) {φ : TimeInterval T × W → E} (hφ : Continuous φ)
    {C : ℝ} (hbound : ∀ q : TimeInterval T × W, ‖φ q‖ ≤ C)
    (N : ℕ) (n : Fin (N + 1)) {t : TimeInterval T}
    (ht_lo : (n.1 : ℝ) * T / ((N + 1 : ℕ) : ℝ) ≤ t.1)
    (ht_hi : t.1 ≤ ((n.1 + 1 : ℝ) * T) / ((N + 1 : ℕ) : ℝ)) :
    ‖(∫ q : TimeInterval T × W in {q | q.1.1 ≤ t.1}, φ q
        ∂((ξ : FiniteMeasure (TimeInterval T × W)) : Measure _)) -
      (∫ q : TimeInterval T × W, timeRamp hT (N + 1) n q.1 • φ q
        ∂((ξ : FiniteMeasure (TimeInterval T × W)) : Measure _))‖ ≤
      C * (T / ((N + 1 : ℕ) : ℝ)) := by
  rw [← RelaxedControl.measure_def]
  have hSt : MeasurableSet {q : TimeInterval T × W | q.1.1 ≤ t.1} :=
    (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const).measurableSet
  rw [← integral_indicator hSt]
  have hint1 : Integrable ({q : TimeInterval T × W | q.1.1 ≤ t.1}.indicator φ) ξ.measure :=
    (integrable_of_continuous_relaxedControl ξ hφ).indicator hSt
  have hcont2 : Continuous (fun q : TimeInterval T × W ↦ timeRamp hT (N + 1) n q.1 • φ q) :=
    ((continuous_timeRamp hT (N + 1) n).comp continuous_fst).smul hφ
  have hint2 :
      Integrable (fun q : TimeInterval T × W ↦ timeRamp hT (N + 1) n q.1 • φ q) ξ.measure :=
    integrable_of_continuous_relaxedControl ξ hcont2
  rw [← integral_sub hint1 hint2]
  let a : ℝ := (n.1 : ℝ) * T / ((N + 1 : ℕ) : ℝ)
  let b : ℝ := ((n.1 + 1 : ℝ) * T) / ((N + 1 : ℕ) : ℝ)
  let S : Set (TimeInterval T × W) := (fun q : TimeInterval T × W ↦ q.1.1) ⁻¹' Set.Ioc a b
  have hS : MeasurableSet S :=
    measurableSet_Ioc.preimage (measurable_subtype_coe.comp measurable_fst)
  have hsupp : ∀ q : TimeInterval T × W,
      {q : TimeInterval T × W | q.1.1 ≤ t.1}.indicator φ q - timeRamp hT (N + 1) n q.1 • φ q =
        S.indicator (fun q ↦ {q : TimeInterval T × W | q.1.1 ≤ t.1}.indicator φ q -
          timeRamp hT (N + 1) n q.1 • φ q) q := by
    intro q
    by_cases hqS : q ∈ S
    · rw [Set.indicator_of_mem hqS]
    · rw [Set.indicator_of_notMem hqS]
      simp only [S, mem_preimage, mem_Ioc, not_and_or, not_lt, not_le] at hqS
      rcases hqS with hle_a | hgt_b
      · have hqt : q.1.1 ≤ t.1 := hle_a.trans ht_lo
        have hramp : timeRamp hT (N + 1) n q.1 = 1 := timeRamp_eq_one hT (N + 1) n hle_a
        rw [Set.indicator_of_mem (show q ∈ {q : TimeInterval T × W | q.1.1 ≤ t.1} from hqt),
          hramp, one_smul, sub_self]
      · have hqt : ¬(q.1.1 ≤ t.1) := not_le.mpr (ht_hi.trans_lt hgt_b)
        have hramp : timeRamp hT (N + 1) n q.1 = 0 :=
          timeRamp_eq_zero hT (N + 1) n hgt_b.le
        rw [Set.indicator_of_notMem (show q ∉ {q : TimeInterval T × W | q.1.1 ≤ t.1} from hqt),
          hramp, zero_smul, sub_self]
  rw [integral_congr_ae (ae_of_all _ hsupp), integral_indicator hS]
  calc ‖∫ q in S, ({q : TimeInterval T × W | q.1.1 ≤ t.1}.indicator φ q -
          timeRamp hT (N + 1) n q.1 • φ q) ∂ξ.measure‖
      ≤ ∫ q in S, ‖{q : TimeInterval T × W | q.1.1 ≤ t.1}.indicator φ q -
          timeRamp hT (N + 1) n q.1 • φ q‖ ∂ξ.measure :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ in S, C ∂ξ.measure := by
        refine setIntegral_mono_on (hint1.sub hint2).norm.integrableOn
          (integrable_const C) hS fun q _ ↦ ?_
        have hr_nn : 0 ≤ timeRamp hT (N + 1) n q.1 := timeRamp_nonneg hT (N + 1) n q.1
        have hr_le : timeRamp hT (N + 1) n q.1 ≤ 1 := timeRamp_le_one hT (N + 1) n q.1
        by_cases hqt : q.1.1 ≤ t.1
        · rw [Set.indicator_of_mem (show q ∈ {q : TimeInterval T × W | q.1.1 ≤ t.1} from hqt)]
          conv_lhs => arg 1; arg 1; rw [← one_smul ℝ (φ q)]
          rw [← sub_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr_le)]
          calc (1 - timeRamp hT (N + 1) n q.1) * ‖φ q‖
              ≤ 1 * C := mul_le_mul (by linarith) (hbound q) (norm_nonneg _) zero_le_one
            _ = C := one_mul C
        · rw [Set.indicator_of_notMem (show q ∉ {q : TimeInterval T × W | q.1.1 ≤ t.1} from hqt),
            zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hr_nn]
          exact (mul_le_mul_of_nonneg_right hr_le (norm_nonneg _)).trans (by simpa using hbound q)
    _ = C * ξ.measure.real S := by simp [mul_comm]
    _ = C * (T / ((N + 1 : ℕ) : ℝ)) := by
        congr 1
        rw [Measure.real, ← Measure.map_apply
          (by fun_prop : Measurable fun q : TimeInterval T × W ↦ q.1.1) measurableSet_Ioc,
          map_fst_val_relaxedControl, Measure.restrict_apply measurableSet_Ioc]
        have ha0 : 0 ≤ a := by dsimp only [a]; positivity
        have hbT : b ≤ T := by
          dsimp only [b]
          rw [div_le_iff₀ (by positivity)]
          have hn : (n.1 + 1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt n.2
          exact (mul_le_mul_of_nonneg_right hn hT.le).trans (by ring_nf; exact le_rfl)
        have hinter : Set.Ioc a b ∩ Set.Icc (0 : ℝ) T = Set.Ioc a b :=
          Set.inter_eq_left.mpr fun x hx ↦ ⟨ha0.trans hx.1.le, hx.2.trans hbT⟩
        have hab : a ≤ b := by
          dsimp only [a, b]
          gcongr
          linarith
        rw [hinter, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
        dsimp only [a, b]
        field_simp
        ring

/-- Euclidean norm on `StateSpace d` is bounded by the `ℓ^1` sum of coordinate magnitudes. -/
lemma stateSpace_norm_le_sum_abs {d : ℕ} (v : StateSpace d) :
    ‖v‖ ≤ ∑ i : Fin d, |v i| := by
  have hsq : ‖v‖ ^ 2 ≤ (∑ i : Fin d, |v i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (v i)
  have hsum_nn : 0 ≤ ∑ i : Fin d, |v i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (v i)
  nlinarith [norm_nonneg v]

/-- Proposition 6.3: if `ψ : TimeInterval T × W → StateSpace d` is
jointly continuous and `ζs k → ζ` narrowly in `RelaxedControl T W`, then
`∫_{[0,t]×W} ψ(τ, w) ζs k(d(τ, w)) → ∫_{[0,t]×W} ψ(τ, w) ζ(d(τ, w))` uniformly in `t ∈ [0, T]`. -/
theorem tendsto_setIntegral_major_narrow {T : ℝ} {d : ℕ} {W : Type*}
    [MetricSpace W] [CompactSpace W] [MeasurableSpace W] [BorelSpace W]
    (hT : 0 < T) {ψ : TimeInterval T × W → StateSpace d} (hψ : Continuous ψ)
    {ζs : ℕ → RelaxedControl T W} {ζ : RelaxedControl T W}
    (hζ : Tendsto (fun k ↦ (ζs k : FiniteMeasure (TimeInterval T × W))) atTop
      (𝓝 (ζ : FiniteMeasure (TimeInterval T × W)))) :
    Tendsto (fun k : ℕ ↦ ⨆ t : TimeInterval T,
        ‖(∫ q : TimeInterval T × W in {q | q.1.1 ≤ t.1}, ψ q
            ∂((ζs k : FiniteMeasure (TimeInterval T × W)) : Measure _)) -
          (∫ q : TimeInterval T × W in {q | q.1.1 ≤ t.1}, ψ q
            ∂((ζ : FiniteMeasure (TimeInterval T × W)) : Measure _))‖)
      atTop (𝓝 0) := by
  have : Nonempty W := nonempty_of_relaxedControl hT ζ
  have : Nonempty (TimeInterval T) := ⟨⟨0, ⟨le_rfl, hT.le⟩⟩⟩
  obtain ⟨q₀, -, hq₀⟩ := isCompact_univ.exists_isMaxOn
    (⟨⟨⟨0, ⟨le_rfl, hT.le⟩⟩, Classical.arbitrary W⟩, Set.mem_univ _⟩)
    (continuous_norm.comp hψ).continuousOn
  let C : ℝ := ‖ψ q₀‖
  have hC : 0 ≤ C := norm_nonneg _
  have hbound : ∀ q : TimeInterval T × W, ‖ψ q‖ ≤ C := fun q ↦ isMaxOn_iff.mp hq₀ q (Set.mem_univ q)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (C + 1) * T / ε)
  have hN_err : 2 * (C * (T / ((N + 1 : ℕ) : ℝ))) < ε / 2 := by
    have h1 : 4 * (C + 1) * T < ε * ((N + 1 : ℕ) : ℝ) := by
      have hdiv := (div_lt_iff₀ hε).mp hN
      push_cast at hdiv ⊢
      nlinarith
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hrew : 2 * (C * (T / ((N + 1 : ℕ) : ℝ))) = 2 * C * T / ((N + 1 : ℕ) : ℝ) := by ring
    rw [hrew, div_lt_iff₀ hpos]
    calc 2 * C * T
        ≤ 2 * (C + 1) * T := by nlinarith [hT]
      _ < ε / 2 * ((N + 1 : ℕ) : ℝ) := by linarith
  have hgrid : ∀ n : Fin (N + 1),
      Tendsto (fun k : ℕ ↦
        ‖(∫ q : TimeInterval T × W, timeRamp hT (N + 1) n q.1 • ψ q
            ∂((ζs k : FiniteMeasure (TimeInterval T × W)) : Measure _)) -
          (∫ q : TimeInterval T × W, timeRamp hT (N + 1) n q.1 • ψ q
            ∂((ζ : FiniteMeasure (TimeInterval T × W)) : Measure _))‖)
      atTop (𝓝 0) := by
    intro n
    have hcoord : ∀ i : Fin d,
        Tendsto (fun k : ℕ ↦
          |(∫ q : TimeInterval T × W, timeRamp hT (N + 1) n q.1 * (ψ q) i
              ∂((ζs k : FiniteMeasure (TimeInterval T × W)) : Measure _)) -
            (∫ q : TimeInterval T × W, timeRamp hT (N + 1) n q.1 * (ψ q) i
              ∂((ζ : FiniteMeasure (TimeInterval T × W)) : Measure _))|)
        atTop (𝓝 0) := by
      intro i
      have hcont_i : Continuous (fun q : TimeInterval T × W ↦
          timeRamp hT (N + 1) n q.1 * (ψ q) i) :=
        ((continuous_timeRamp hT (N + 1) n).comp continuous_fst).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hψ)
      let f_bcf : BoundedContinuousFunction (TimeInterval T × W) ℝ :=
        BoundedContinuousFunction.mkOfCompact ⟨_, hcont_i⟩
      have hlim := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hζ) f_bcf
      exact tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hlim)
    have hsum_lim : Tendsto (fun k : ℕ ↦ ∑ i : Fin d,
          |(∫ q : TimeInterval T × W, timeRamp hT (N + 1) n q.1 * (ψ q) i
              ∂((ζs k : FiniteMeasure (TimeInterval T × W)) : Measure _)) -
            (∫ q : TimeInterval T × W, timeRamp hT (N + 1) n q.1 * (ψ q) i
              ∂((ζ : FiniteMeasure (TimeInterval T × W)) : Measure _))|)
        atTop (𝓝 0) := by
      have hfin : ∀ S : Finset (Fin d), Tendsto (fun k : ℕ ↦ ∑ i ∈ S,
            |(∫ q : TimeInterval T × W, timeRamp hT (N + 1) n q.1 * (ψ q) i
                ∂((ζs k : FiniteMeasure (TimeInterval T × W)) : Measure _)) -
              (∫ q : TimeInterval T × W, timeRamp hT (N + 1) n q.1 * (ψ q) i
                ∂((ζ : FiniteMeasure (TimeInterval T × W)) : Measure _))|)
          atTop (𝓝 0) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
            simp_rw [Finset.sum_insert ha]
            simpa using (hcoord a).add ih
      exact hfin Finset.univ
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum_lim
    let v : StateSpace d :=
      (∫ q : TimeInterval T × W, timeRamp hT (N + 1) n q.1 • ψ q
        ∂((ζs k : FiniteMeasure (TimeInterval T × W)) : Measure _)) -
      (∫ q : TimeInterval T × W, timeRamp hT (N + 1) n q.1 • ψ q
        ∂((ζ : FiniteMeasure (TimeInterval T × W)) : Measure _))
    have hv_coord : ∀ i : Fin d,
        v i = (∫ q : TimeInterval T × W, timeRamp hT (N + 1) n q.1 * (ψ q) i
            ∂((ζs k : FiniteMeasure (TimeInterval T × W)) : Measure _)) -
          (∫ q : TimeInterval T × W, timeRamp hT (N + 1) n q.1 * (ψ q) i
            ∂((ζ : FiniteMeasure (TimeInterval T × W)) : Measure _)) := by
      intro i
      let proj : StateSpace d →L[ℝ] ℝ := PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin d ↦ ℝ) i
      have h1 := proj.integral_comp_comm
        (φ := fun q : TimeInterval T × W ↦ timeRamp hT (N + 1) n q.1 • ψ q)
        (integrable_of_continuous_relaxedControl (ζs k)
          (((continuous_timeRamp hT (N + 1) n).comp continuous_fst).smul hψ))
      have h2 := proj.integral_comp_comm
        (φ := fun q : TimeInterval T × W ↦ timeRamp hT (N + 1) n q.1 • ψ q)
        (integrable_of_continuous_relaxedControl ζ
          (((continuous_timeRamp hT (N + 1) n).comp continuous_fst).smul hψ))
      simp only [RelaxedControl.measure_def] at h1 h2
      change proj v = _
      dsimp only [v]
      rw [map_sub, ← h1, ← h2]
      rfl
    calc ‖v‖
        ≤ ∑ i : Fin d, |v i| := stateSpace_norm_le_sum_abs v
      _ = ∑ i : Fin d, |(∫ q : TimeInterval T × W, timeRamp hT (N + 1) n q.1 * (ψ q) i
            ∂((ζs k : FiniteMeasure (TimeInterval T × W)) : Measure _)) -
          (∫ q : TimeInterval T × W, timeRamp hT (N + 1) n q.1 * (ψ q) i
            ∂((ζ : FiniteMeasure (TimeInterval T × W)) : Measure _))| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hv_coord i]
  have hall : ∀ᶠ k in atTop, ∀ n : Fin (N + 1),
      ‖(∫ q : TimeInterval T × W, timeRamp hT (N + 1) n q.1 • ψ q
          ∂((ζs k : FiniteMeasure (TimeInterval T × W)) : Measure _)) -
        (∫ q : TimeInterval T × W, timeRamp hT (N + 1) n q.1 • ψ q
          ∂((ζ : FiniteMeasure (TimeInterval T × W)) : Measure _))‖ < ε / 2 :=
    eventually_all.mpr fun n ↦ (hgrid n).eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hall] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_ciSup_of_le
    (isCompact_range (continuous_norm_setIntegral_sub hT (ζs k) ζ hψ)).bddAbove
    ⟨0, ⟨le_rfl, hT.le⟩⟩ (norm_nonneg _))]
  calc (⨆ t : TimeInterval T,
        ‖(∫ q : TimeInterval T × W in {q | q.1.1 ≤ t.1}, ψ q
            ∂((ζs k : FiniteMeasure (TimeInterval T × W)) : Measure _)) -
          (∫ q : TimeInterval T × W in {q | q.1.1 ≤ t.1}, ψ q
            ∂((ζ : FiniteMeasure (TimeInterval T × W)) : Measure _))‖)
      ≤ ε / 2 + 2 * (C * (T / ((N + 1 : ℕ) : ℝ))) := by
        refine ciSup_le fun t ↦ ?_
        let M : ℕ := N + 1
        have hM : (0 : ℝ) < M := by positivity
        let idx : ℕ := min N ⌊t.1 * (M : ℝ) / T⌋₊
        have hidx_lt : idx < N + 1 := Nat.lt_succ_of_le (min_le_left _ _)
        let n : Fin (N + 1) := ⟨idx, hidx_lt⟩
        have hlo : (n.1 : ℝ) * T / (M : ℝ) ≤ t.1 := by
          have hfl : (⌊t.1 * (M : ℝ) / T⌋₊ : ℝ) ≤ t.1 * (M : ℝ) / T :=
            Nat.floor_le (div_nonneg (mul_nonneg t.2.1 hM.le) hT.le)
          have hle_fl : (n.1 : ℝ) ≤ t.1 * (M : ℝ) / T :=
            (Nat.cast_le.mpr (min_le_right _ _)).trans hfl
          rw [div_le_iff₀ hM]
          calc (n.1 : ℝ) * T
              ≤ (t.1 * (M : ℝ) / T) * T := mul_le_mul_of_nonneg_right hle_fl hT.le
            _ = t.1 * (M : ℝ) := div_mul_cancel₀ _ hT.ne'
        have hhi : t.1 ≤ ((n.1 + 1 : ℝ) * T) / (M : ℝ) := by
          by_cases hmin : N ≤ ⌊t.1 * (M : ℝ) / T⌋₊
          · have hn_eq : (n.1 : ℝ) = N := by
              simp [n, idx, min_eq_left hmin]
            have h1 : ((n.1 + 1 : ℝ) * T) / (M : ℝ) = T := by
              have hM_eq : (M : ℝ) = (N : ℝ) + 1 := by simp [M]
              rw [hn_eq, hM_eq, mul_div_cancel_left₀ T (by positivity)]
            rw [h1]
            exact t.2.2
          · push Not at hmin
            have hn_eq : n.1 = ⌊t.1 * (M : ℝ) / T⌋₊ := min_eq_right hmin.le
            have hlt_fl : t.1 * (M : ℝ) / T < (n.1 : ℝ) + 1 := by
              rw [hn_eq]
              exact Nat.lt_floor_add_one _
            rw [le_div_iff₀ hM]
            calc t.1 * (M : ℝ)
                = (t.1 * (M : ℝ) / T) * T := (div_mul_cancel₀ _ hT.ne').symm
              _ ≤ ((n.1 : ℝ) + 1) * T := mul_le_mul_of_nonneg_right hlt_fl.le hT.le
        have hk_est := norm_setIntegral_sub_timeRamp_le hT (ζs k) hψ hbound N n hlo hhi
        have hlim_est := norm_setIntegral_sub_timeRamp_le hT ζ hψ hbound N n hlo hhi
        have hmid := hk n
        let A1 := ∫ q : TimeInterval T × W in {q | q.1.1 ≤ t.1}, ψ q
          ∂((ζs k : FiniteMeasure (TimeInterval T × W)) : Measure _)
        let B1 := ∫ q : TimeInterval T × W, timeRamp hT (N + 1) n q.1 • ψ q
          ∂((ζs k : FiniteMeasure (TimeInterval T × W)) : Measure _)
        let B2 := ∫ q : TimeInterval T × W, timeRamp hT (N + 1) n q.1 • ψ q
          ∂((ζ : FiniteMeasure (TimeInterval T × W)) : Measure _)
        let A2 := ∫ q : TimeInterval T × W in {q | q.1.1 ≤ t.1}, ψ q
          ∂((ζ : FiniteMeasure (TimeInterval T × W)) : Measure _)
        have hdecomp : A1 - A2 = (A1 - B1) + (B1 - B2) + (B2 - A2) := by abel
        calc ‖A1 - A2‖
            ≤ ‖A1 - B1‖ + ‖B1 - B2‖ + ‖B2 - A2‖ :=
              (hdecomp ▸ (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
          _ ≤ C * (T / (M : ℝ)) + ε / 2 + C * (T / (M : ℝ)) :=
              add_le_add (add_le_add hk_est hmid.le) (norm_sub_rev B2 A2 ▸ hlim_est)
          _ = ε / 2 + 2 * (C * (T / ((N + 1 : ℕ) : ℝ))) := by
              dsimp only [M]; ring
    _ < ε / 2 + ε / 2 := add_lt_add_right hN_err (ε / 2)
    _ = ε := add_halves ε

/-- Any family `T₀` of minor-agent trajectories for `f ∈ SLLL₀[A]` is continuous on
`StateSpace d × RelaxedControl T U`. -/
lemma continuous_minorTraj_family {T A : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {d d' : ℕ} {U V : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    (hT : 0 < T) {f : MinorDynamics T p d d' U V} (hf : IsSLLL0 A f)
    {m : C(TimeInterval T, WassSpace p d)} {y : CurveSpace T d'} {ζ : RelaxedControl T V}
    {T₀ : StateSpace d × RelaxedControl T U → CurveSpace T d}
    (hT₀_traj : ∀ q : StateSpace d × RelaxedControl T U, IsMinorTraj f m y q.1 q.2 ζ (T₀ q)) :
    Continuous T₀ := by
  have hcont_m : Continuous (fun r : TimeInterval T ↦ momentNorm p (m r)) := by
    simp_rw [momentNorm_eq_dist_dirac]
    exact continuous_const.dist m.continuous
  have hcont_y : Continuous (fun r : TimeInterval T ↦ ‖y r‖) := continuous_norm.comp y.continuous
  obtain ⟨cm, -, hcm⟩ := isCompact_univ.exists_isMaxOn (⟨⟨0, ⟨le_rfl, hT.le⟩⟩, Set.mem_univ _⟩)
    hcont_m.continuousOn
  obtain ⟨cy, -, hcy⟩ := isCompact_univ.exists_isMaxOn (⟨⟨0, ⟨le_rfl, hT.le⟩⟩, Set.mem_univ _⟩)
    hcont_y.continuousOn
  let c : ℝ := max (momentNorm p (m cm)) ‖y cy‖
  have hmc : ∀ r : TimeInterval T, momentNorm p (m r) ≤ c := fun r ↦
    (isMaxOn_iff.mp hcm r (Set.mem_univ r)).trans (le_max_left _ _)
  have hyc : ∀ r : TimeInterval T, ‖y r‖ ≤ c := fun r ↦
    (isMaxOn_iff.mp hcy r (Set.mem_univ r)).trans (le_max_right _ _)
  obtain ⟨BI, BII, hBI, hBII, hLip_fI, hLip_fII⟩ := hf.2 c
  let L : ℝ := BI + BII
  have hL : 0 ≤ L := add_nonneg hBI hBII
  rw [continuous_iff_seqContinuous]
  intro qs q hqs
  rw [tendsto_iff_dist_tendsto_zero]
  have hq1_lim : Tendsto (fun k ↦ ‖(qs k).1 - q.1‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr
      ((continuous_fst.tendsto q).comp hqs))
  have hq2_lim : Tendsto (fun k ↦ ((qs k).2 : FiniteMeasure (TimeInterval T × U))) atTop
      (𝓝 (q.2 : FiniteMeasure (TimeInterval T × U))) :=
    (continuous_subtype_val.tendsto q.2).comp ((continuous_snd.tendsto q).comp hqs)
  have hφ_cont : Continuous (fun w : TimeInterval T × U ↦
      f.fI w.1 (T₀ q w.1) (m w.1) (y w.1) w.2) :=
    f.continuous_fI.comp (continuous_fst.prodMk (((T₀ q).continuous.comp continuous_fst).prodMk
      ((m.continuous.comp continuous_fst).prodMk
        ((y.continuous.comp continuous_fst).prodMk continuous_snd))))
  have hact_lim := tendsto_setIntegral_major_narrow hT hφ_cont hq2_lim
  let D : ℕ → ℝ := fun k ↦
    (‖(qs k).1 - q.1‖ + ⨆ t : TimeInterval T,
      ‖(∫ w : TimeInterval T × U in {w | w.1.1 ≤ t.1}, f.fI w.1 (T₀ q w.1) (m w.1) (y w.1) w.2
          ∂(((qs k).2 : FiniteMeasure (TimeInterval T × U)) : Measure _)) -
        (∫ w : TimeInterval T × U in {w | w.1.1 ≤ t.1}, f.fI w.1 (T₀ q w.1) (m w.1) (y w.1) w.2
          ∂((q.2 : FiniteMeasure (TimeInterval T × U)) : Measure _))‖) * Real.exp (L * T)
  have hD_lim : Tendsto D atTop (𝓝 0) := by
    dsimp only [D]
    simpa only [zero_add, zero_mul] using (hq1_lim.add hact_lim).mul_const (Real.exp (L * T))
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hD_lim
  rw [ContinuousMap.dist_le (by
    have : 0 ≤ ‖(qs k).1 - q.1‖ := norm_nonneg _
    have : 0 ≤ ⨆ t : TimeInterval T,
        ‖(∫ w : TimeInterval T × U in {w | w.1.1 ≤ t.1}, f.fI w.1 (T₀ q w.1) (m w.1) (y w.1) w.2
            ∂(((qs k).2 : FiniteMeasure (TimeInterval T × U)) : Measure _)) -
          (∫ w : TimeInterval T × U in {w | w.1.1 ≤ t.1}, f.fI w.1 (T₀ q w.1) (m w.1) (y w.1) w.2
            ∂((q.2 : FiniteMeasure (TimeInterval T × U)) : Measure _))‖ :=
      le_ciSup_of_le
        (isCompact_range (continuous_norm_setIntegral_sub hT (qs k).2 q.2 hφ_cont)).bddAbove
        ⟨0, ⟨le_rfl, hT.le⟩⟩ (norm_nonneg _)
    positivity)]
  intro t
  let u : ℝ → ℝ := fun τ ↦ ‖T₀ (qs k) (clampTime hT.le τ) - T₀ q (clampTime hT.le τ)‖
  have hu_cont : Continuous u :=
    (continuous_norm.comp ((T₀ (qs k)).continuous.sub (T₀ q).continuous)).comp
      (continuous_clampTime hT.le)
  let A_sup : ℝ := ⨆ s : TimeInterval T,
    ‖(∫ w : TimeInterval T × U in {w | w.1.1 ≤ s.1}, f.fI w.1 (T₀ q w.1) (m w.1) (y w.1) w.2
        ∂(((qs k).2 : FiniteMeasure (TimeInterval T × U)) : Measure _)) -
      (∫ w : TimeInterval T × U in {w | w.1.1 ≤ s.1}, f.fI w.1 (T₀ q w.1) (m w.1) (y w.1) w.2
        ∂((q.2 : FiniteMeasure (TimeInterval T × U)) : Measure _))‖
  have hu_gron : ∀ r ∈ Set.Icc (0 : ℝ) T,
      u r ≤ (‖(qs k).1 - q.1‖ + A_sup) + L * ∫ τ in (0 : ℝ)..r, u τ := by
    intro r hr
    let r' : TimeInterval T := ⟨r, hr⟩
    have hur : u r = ‖T₀ (qs k) r' - T₀ q r'‖ := by simp only [u, r', clampTime_of_mem hT.le hr]
    rw [hur, hT₀_traj (qs k) r', hT₀_traj q r']
    let I₁ := ∫ w : TimeInterval T × U in {w | w.1.1 ≤ r'.1},
      f.fI w.1 (T₀ (qs k) w.1) (m w.1) (y w.1) w.2
        ∂(((qs k).2 : FiniteMeasure (TimeInterval T × U)) : Measure _)
    let I₁_m := ∫ w : TimeInterval T × U in {w | w.1.1 ≤ r'.1},
      f.fI w.1 (T₀ q w.1) (m w.1) (y w.1) w.2
        ∂(((qs k).2 : FiniteMeasure (TimeInterval T × U)) : Measure _)
    let I₁' := ∫ w : TimeInterval T × U in {w | w.1.1 ≤ r'.1},
      f.fI w.1 (T₀ q w.1) (m w.1) (y w.1) w.2
        ∂((q.2 : FiniteMeasure (TimeInterval T × U)) : Measure _)
    let I₂ := ∫ w : TimeInterval T × V in {w | w.1.1 ≤ r'.1},
      f.fII w.1 (T₀ (qs k) w.1) (m w.1) (y w.1) w.2
        ∂((ζ : FiniteMeasure (TimeInterval T × V)) : Measure _)
    let I₂' := ∫ w : TimeInterval T × V in {w | w.1.1 ≤ r'.1},
      f.fII w.1 (T₀ q w.1) (m w.1) (y w.1) w.2
        ∂((ζ : FiniteMeasure (TimeInterval T × V)) : Measure _)
    have hdecomp : ((qs k).1 + I₁ + I₂) - (q.1 + I₁' + I₂') =
        ((qs k).1 - q.1) + (I₁_m - I₁') + ((I₁ - I₁_m) + (I₂ - I₂')) := by abel
    rw [hdecomp]
    have hact_le : ‖I₁_m - I₁'‖ ≤ A_sup :=
      le_ciSup (isCompact_range (continuous_norm_setIntegral_sub hT (qs k).2 q.2 hφ_cont)).bddAbove
        r'
    have hcont_d1 : Continuous (fun w : TimeInterval T × U ↦
        f.fI w.1 (T₀ (qs k) w.1) (m w.1) (y w.1) w.2 -
          f.fI w.1 (T₀ q w.1) (m w.1) (y w.1) w.2) :=
      (f.continuous_fI.comp (continuous_fst.prodMk
        (((T₀ (qs k)).continuous.comp continuous_fst).prodMk
          ((m.continuous.comp continuous_fst).prodMk
            ((y.continuous.comp continuous_fst).prodMk continuous_snd))))).sub hφ_cont
    have hsub1 : I₁ - I₁_m = ∫ w : TimeInterval T × U in {w | w.1.1 ≤ r'.1},
        (f.fI w.1 (T₀ (qs k) w.1) (m w.1) (y w.1) w.2 -
          f.fI w.1 (T₀ q w.1) (m w.1) (y w.1) w.2)
        ∂(((qs k).2 : FiniteMeasure (TimeInterval T × U)) : Measure _) := by
      dsimp only [I₁, I₁_m]
      simp_rw [← RelaxedControl.measure_def]
      exact (integral_sub (integrable_of_continuous_relaxedControl (qs k).2
        (f.continuous_fI.comp (continuous_fst.prodMk
          (((T₀ (qs k)).continuous.comp continuous_fst).prodMk
            ((m.continuous.comp continuous_fst).prodMk
              ((y.continuous.comp continuous_fst).prodMk continuous_snd)))))).integrableOn
        (integrable_of_continuous_relaxedControl (qs k).2 hφ_cont).integrableOn).symm
    have hcont_d2 : Continuous (fun w : TimeInterval T × V ↦
        f.fII w.1 (T₀ (qs k) w.1) (m w.1) (y w.1) w.2 -
          f.fII w.1 (T₀ q w.1) (m w.1) (y w.1) w.2) :=
      (f.continuous_fII.comp (continuous_fst.prodMk
        (((T₀ (qs k)).continuous.comp continuous_fst).prodMk
          ((m.continuous.comp continuous_fst).prodMk
            ((y.continuous.comp continuous_fst).prodMk continuous_snd))))).sub
      (f.continuous_fII.comp (continuous_fst.prodMk
        (((T₀ q).continuous.comp continuous_fst).prodMk
          ((m.continuous.comp continuous_fst).prodMk
            ((y.continuous.comp continuous_fst).prodMk continuous_snd)))))
    have hsub2 : I₂ - I₂' = ∫ w : TimeInterval T × V in {w | w.1.1 ≤ r'.1},
        (f.fII w.1 (T₀ (qs k) w.1) (m w.1) (y w.1) w.2 -
          f.fII w.1 (T₀ q w.1) (m w.1) (y w.1) w.2)
        ∂((ζ : FiniteMeasure (TimeInterval T × V)) : Measure _) := by
      dsimp only [I₂, I₂']
      simp_rw [← RelaxedControl.measure_def]
      exact (integral_sub (integrable_of_continuous_relaxedControl ζ
        (f.continuous_fII.comp (continuous_fst.prodMk
          (((T₀ (qs k)).continuous.comp continuous_fst).prodMk
            ((m.continuous.comp continuous_fst).prodMk
              ((y.continuous.comp continuous_fst).prodMk continuous_snd)))))).integrableOn
        (integrable_of_continuous_relaxedControl ζ
          (f.continuous_fII.comp (continuous_fst.prodMk
            (((T₀ q).continuous.comp continuous_fst).prodMk
              ((m.continuous.comp continuous_fst).prodMk
                ((y.continuous.comp continuous_fst).prodMk continuous_snd)))))).integrableOn).symm
    have h1 : ‖I₁ - I₁_m‖ ≤ ∫ τ in (0 : ℝ)..r, BI * u τ := by
      rw [hsub1]
      refine (norm_setIntegral_relaxedControl_le hT.le (qs k).2 r' hcont_d1
        ((continuous_const (y := BI)).mul
          (continuous_norm.comp ((T₀ (qs k)).continuous.sub (T₀ q).continuous)))
        fun w ↦ ?_).trans (le_of_eq ?_)
      · simpa using hLip_fI w.1 (T₀ (qs k) w.1) (T₀ q w.1) (m w.1) (m w.1) (y w.1) (y w.1) w.2
          (hmc w.1) (hmc w.1) (hyc w.1) (hyc w.1)
      · rfl
    have h2 : ‖I₂ - I₂'‖ ≤ ∫ τ in (0 : ℝ)..r, BII * u τ := by
      rw [hsub2]
      refine (norm_setIntegral_relaxedControl_le hT.le ζ r' hcont_d2
        ((continuous_const (y := BII)).mul
          (continuous_norm.comp ((T₀ (qs k)).continuous.sub (T₀ q).continuous)))
        fun w ↦ ?_).trans (le_of_eq ?_)
      · simpa using hLip_fII w.1 (T₀ (qs k) w.1) (T₀ q w.1) (m w.1) (m w.1) (y w.1) (y w.1) w.2
          (hmc w.1) (hmc w.1) (hyc w.1) (hyc w.1)
      · rfl
    have h12 : ‖(I₁ - I₁_m) + (I₂ - I₂')‖ ≤ L * ∫ τ in (0 : ℝ)..r, u τ := by
      calc ‖(I₁ - I₁_m) + (I₂ - I₂')‖
          ≤ ‖I₁ - I₁_m‖ + ‖I₂ - I₂'‖ := norm_add_le _ _
        _ ≤ (∫ τ in (0 : ℝ)..r, BI * u τ) + (∫ τ in (0 : ℝ)..r, BII * u τ) := add_le_add h1 h2
        _ = L * ∫ τ in (0 : ℝ)..r, u τ := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
            dsimp only [L]; ring
    calc ‖((qs k).1 - q.1) + (I₁_m - I₁') + ((I₁ - I₁_m) + (I₂ - I₂'))‖
        ≤ ‖(qs k).1 - q.1‖ + ‖I₁_m - I₁'‖ + ‖(I₁ - I₁_m) + (I₂ - I₂')‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (‖(qs k).1 - q.1‖ + A_sup) + L * ∫ τ in (0 : ℝ)..r, u τ :=
          add_le_add (add_le_add le_rfl hact_le) h12
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral
    hu_cont.continuousOn hL hu_gron t.1 t.2
  have hut : u t.1 = dist (T₀ (qs k) t) (T₀ q t) := by
    simp only [u, clampTime_of_mem hT.le t.2, dist_eq_norm]
  rw [hut, sub_zero] at hgron
  refine hgron.trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 hL)) ?_
  have : 0 ≤ ‖(qs k).1 - q.1‖ := norm_nonneg _
  have : 0 ≤ A_sup := le_ciSup_of_le
    (isCompact_range (continuous_norm_setIntegral_sub hT (qs k).2 q.2 hφ_cont)).bddAbove
    ⟨0, ⟨le_rfl, hT.le⟩⟩ (norm_nonneg _)
  positivity

end ActionMajor

end Papers.arxiv_2212_05736
