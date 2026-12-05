module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "The Subdifferential
   Descent Method in a Nonsmooth Variational Problem", arXiv:2205.01093,
   https://arxiv.org/abs/2205.01093. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01093.Subdifferential
public import PaperLib.MeasureTheory.Integral.WeakL1

import PaperLib.MeasureTheory.Constructions.MeasurableProjection
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Ioffe Lower Semicontinuity of the Bolza Variational Functional

This module establishes the Tonelli--Ioffe sequential lower semicontinuity theorem for the
extended-real Bolza variational functional
$$\overline{J}(x, z) = \int_0^T f(x(t), z(t), t)\,dt \in [-\infty, \infty]$$
with respect to uniform convergence $x_k \to \bar{x}$ on $[0, T]$ and weak
$L^1([0, T], \mathbb{R}^n)$ convergence $z_k \rightharpoonup \bar{z}$ (`arXiv:2205.01093`,
Section 2, `Theorem 1.1` & `Theorem 1.2`).

## Main declarations

* `Papers.arxiv_2205_01093.HasCoerciveLowerBound`: uniform-on-bounded-states linear growth lower
  bound in the velocity variable $y$ with $L^1([0, T])$ remainder.
* `Papers.arxiv_2205_01093.HasCoerciveLowerBound.of_ioffe`: deduction of `HasCoerciveLowerBound`
  from the Tonelli--Ioffe integrand conditions (`IsIoffeBolzaIntegrand`).
* `Papers.arxiv_2205_01093.HasCoerciveLowerBound.of_rockafellar`: deduction of
  `HasCoerciveLowerBound` from the Rockafellar conjugate growth condition
  (`IsRockafellarBolzaIntegrand`).
* `Papers.arxiv_2205_01093.bolzaFunctionalEReal_le_liminf_of_tendstoWeaklyL1On`: sequential
  lower semicontinuity $\overline{J}(\bar{x}, \bar{z}) \le \liminf_{k \to \infty}
  \overline{J}(x_k, z_k)$ under uniform convergence of trajectories and weak $L^1$ convergence of
  derivatives.

## Source correspondence

* `nonsmooth_variational_problem.tex` (`arXiv:2205.01093`):
  - Section 2 (`Theorem 1.1`, lines 195–218): `HasCoerciveLowerBound.of_ioffe`,
    `bolzaFunctionalEReal_le_liminf_of_tendstoWeaklyL1On`.
  - Section 2 (`Theorem 1.2`, lines 222–229): `HasCoerciveLowerBound.of_rockafellar`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2205_01093

/-! ### Coercive lower bounds for Bolza integrands -/

/-- Uniform-on-bounded-states linear coercivity in the velocity variable $y$: for every state
bound $M \ge 0$ and slope $R > 0$, there exists an interval-integrable remainder $C_R \in L^1[0, T]$
such that $R \|y\| - C_R(t) \le f(x, y, t)$ for a.e. $t \in [0, T]$ and all $\|x\| \le M$,
$y \in \mathbb{R}^n$. -/
def HasCoerciveLowerBound {n : ℕ} (T : ℝ) (f : StateDeriv n → ℝ → EReal) : Prop :=
  ∀ (M R : ℝ), 0 ≤ M → 0 < R →
    ∃ C_R : ℝ → ℝ, IntervalIntegrable C_R volume 0 T ∧
      ∀ᵐ t ∂(intervalMeasure T), ∀ x y : Eucl n, ‖x‖ ≤ M →
        ((R * ‖y‖ - C_R t : ℝ) : EReal) ≤ f (pairStateDeriv x y) t

/-- Definitional characterization of `HasCoerciveLowerBound`. -/
lemma hasCoerciveLowerBound_def {n : ℕ} (T : ℝ) (f : StateDeriv n → ℝ → EReal) :
    HasCoerciveLowerBound T f ↔
      ∀ (M R : ℝ), 0 ≤ M → 0 < R →
        ∃ C_R : ℝ → ℝ, IntervalIntegrable C_R volume 0 T ∧
          ∀ᵐ t ∂(intervalMeasure T), ∀ x y : Eucl n, ‖x‖ ≤ M →
            ((R * ‖y‖ - C_R t : ℝ) : EReal) ≤ f (pairStateDeriv x y) t :=
  Iff.rfl

/-- Deduction of `HasCoerciveLowerBound` from the Tonelli--Ioffe integrand hypotheses. -/
theorem HasCoerciveLowerBound.of_ioffe {n : ℕ} {T : ℝ} {x₀ xT : Eucl n}
    {f : StateDeriv n → ℝ → EReal} (hf : IsIoffeBolzaIntegrand T x₀ xT f) :
    HasCoerciveLowerBound T f := by
  obtain ⟨_, _, _, _, p, q, r, hp_nn, _, _, _, _, hq_mono, hp_super, _, hr_int, hf_lb⟩ := hf
  intro M R hM hR
  obtain ⟨ω₁, hω₁⟩ := Filter.tendsto_atTop_atTop.mp hp_super R
  set ω₀ : ℝ := max ω₁ 1
  have hω₀_pos : 0 < ω₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨fun t ↦ R * ω₀ + q M - r t,
    (intervalIntegrable_const.sub hr_int), ?_⟩
  filter_upwards [hf_lb] with t ht x y hxM
  have hp_bound : R * ‖y‖ - R * ω₀ ≤ p ‖y‖ := by
    rcases le_total ω₀ ‖y‖ with hge | hlt
    · have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le hω₀_pos hge
      have hdiv := hω₁ ‖y‖ ((le_max_left ω₁ 1).trans hge)
      have hmul : R * ‖y‖ ≤ p ‖y‖ := (le_div_iff₀ hy_pos).mp hdiv
      have hRω₀ : 0 ≤ R * ω₀ := mul_nonneg hR.le hω₀_pos.le
      linarith
    · have h1 : R * ‖y‖ - R * ω₀ ≤ 0 := by nlinarith
      exact h1.trans (hp_nn ‖y‖ (norm_nonneg y))
  have hq_bound : q ‖x‖ ≤ q M := hq_mono (norm_nonneg x) hM hxM
  have hreal : R * ‖y‖ - (R * ω₀ + q M - r t) ≤ p ‖y‖ - q ‖x‖ + r t := by linarith
  exact (EReal.coe_le_coe_iff.mpr hreal).trans (ht x y)

private lemma coe_sub_le_of_coe_sub_le {a B : ℝ} {z : EReal}
    (hz_bot : z ≠ ⊥) (h : ((a : ℝ) : EReal) - z ≤ (B : EReal)) :
    ((a - B : ℝ) : EReal) ≤ z := by
  rcases eq_or_lt_of_le (le_top : z ≤ ⊤) with htop | hlt_top
  · rw [htop]
    exact le_top
  · lift z to ℝ using ⟨hlt_top.ne, hz_bot⟩ with v
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at h
    exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- Deduction of `HasCoerciveLowerBound` from Rockafellar's conjugate growth condition
(`Theorem 1.2` setup). -/
theorem HasCoerciveLowerBound.of_rockafellar {n : ℕ} {T : ℝ}
    {f : StateDeriv n → ℝ → EReal} (hf : IsRockafellarBolzaIntegrand T f) :
    HasCoerciveLowerBound T f := by
  obtain ⟨hbot, _, _, _, μ, σ, ρ, hσρ_nn, hσ_int, hρ_int, hμ_int, hconj⟩ := hf
  intro M R hM hR
  classical
  let S : Finset (Eucl n) :=
    {0} ∪ (Finset.univ.image (fun i : Fin n ↦ (R * Real.sqrt n) • EuclideanSpace.single i 1)) ∪
      (Finset.univ.image (fun i : Fin n ↦ -(R * Real.sqrt n) • EuclideanSpace.single i 1))
  let C_R : ℝ → ℝ :=
    fun t ↦ (∑ w ∈ S, |μ w t|) + M * (σ t + ρ t * (R * Real.sqrt n))
  have hsum_int : IntervalIntegrable (fun t ↦ ∑ w ∈ S, |μ w t|) volume 0 T := by
    have heq : (fun t ↦ ∑ w ∈ S, |μ w t|) = ∑ w ∈ S, fun t ↦ |μ w t| :=
      funext fun t ↦ (Finset.sum_apply t S (fun w t ↦ |μ w t|)).symm
    rw [heq]
    exact IntervalIntegrable.sum S fun w _ ↦ (hμ_int w).abs
  have hC_int : IntervalIntegrable C_R volume 0 T :=
    hsum_int.add ((hσ_int.add (hρ_int.mul_const (R * Real.sqrt n))).const_mul M)
  refine ⟨C_R, hC_int, ?_⟩
  rw [intervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun t ht x y hxM ↦ ?_
  have hw_ex : ∃ w ∈ S, ‖w‖ ≤ R * Real.sqrt n ∧ R * ‖y‖ ≤ ⟪w, y⟫_ℝ := by
    rcases eq_or_ne n 0 with rfl | hn
    · refine ⟨0, by simp [S], by simp, ?_⟩
      have hy0 : y = 0 := Subsingleton.elim y 0
      simp [hy0]
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn))
      obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun i ↦ |WithLp.ofLp y i|) hne
      have hnorm_sq : ‖y‖ ^ 2 ≤ (n : ℝ) * |WithLp.ofLp y i₀| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc
          ∑ i : Fin n, ‖WithLp.ofLp y i‖ ^ 2
              = ∑ i : Fin n, |WithLp.ofLp y i| ^ 2 :=
                Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs]
          _ ≤ ∑ _i : Fin n, |WithLp.ofLp y i₀| ^ 2 :=
                Finset.sum_le_sum fun i _ ↦
                  sq_le_sq.mpr (by rw [abs_abs, abs_abs]; exact hi₀ i (Finset.mem_univ i))
          _ = (n : ℝ) * |WithLp.ofLp y i₀| ^ 2 := by simp
      have hnorm_le : ‖y‖ ≤ Real.sqrt n * |WithLp.ofLp y i₀| := by
        rw [← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_sq (abs_nonneg (WithLp.ofLp y i₀)),
          ← Real.sqrt_mul (Nat.cast_nonneg n)]
        exact Real.sqrt_le_sqrt hnorm_sq
      by_cases hyi : 0 ≤ WithLp.ofLp y i₀
      · refine ⟨(R * Real.sqrt n) • EuclideanSpace.single i₀ 1, ?_, ?_, ?_⟩
        · simp [S]
        · rw [norm_smul, PiLp.norm_single, Real.norm_eq_abs, norm_one, mul_one,
            abs_of_nonneg (mul_nonneg hR.le (Real.sqrt_nonneg n))]
        · rw [inner_smul_left, EuclideanSpace.inner_single_left]
          simp only [conj_trivial, one_mul]
          rw [abs_of_nonneg hyi] at hnorm_le
          calc
            R * ‖y‖ ≤ R * (Real.sqrt n * WithLp.ofLp y i₀) :=
              mul_le_mul_of_nonneg_left hnorm_le hR.le
            _ = R * Real.sqrt n * WithLp.ofLp y i₀ := by ring
      · push Not at hyi
        refine ⟨-(R * Real.sqrt n) • EuclideanSpace.single i₀ 1, ?_, ?_, ?_⟩
        · simp [S]
        · rw [norm_smul, PiLp.norm_single, Real.norm_eq_abs, norm_one, mul_one,
            abs_neg, abs_of_nonneg (mul_nonneg hR.le (Real.sqrt_nonneg n))]
        · rw [inner_smul_left, EuclideanSpace.inner_single_left]
          simp only [conj_trivial, one_mul]
          rw [abs_of_neg hyi] at hnorm_le
          calc
            R * ‖y‖ ≤ R * (Real.sqrt n * -WithLp.ofLp y i₀) :=
              mul_le_mul_of_nonneg_left hnorm_le hR.le
            _ = -(R * Real.sqrt n) * WithLp.ofLp y i₀ := by ring
  obtain ⟨w, hwS, hw_norm, hw_inner⟩ := hw_ex
  have hconj_w := (rockafellarConjugate_le_iff).mp (hconj t ht x w) y
  have h1 := coe_sub_le_of_coe_sub_le (hbot t ht (pairStateDeriv x y)) hconj_w
  have hμ_le : μ w t ≤ ∑ w' ∈ S, |μ w' t| :=
    (le_abs_self (μ w t)).trans
      (Finset.single_le_sum (fun w' _ ↦ abs_nonneg (μ w' t)) hwS)
  have hσ_nn : 0 ≤ σ t := (hσρ_nn t ht).1
  have hρ_nn : 0 ≤ ρ t := (hσρ_nn t ht).2
  have hsr_nn : 0 ≤ σ t + ρ t * ‖w‖ := add_nonneg hσ_nn (mul_nonneg hρ_nn (norm_nonneg w))
  have hsr_le : σ t + ρ t * ‖w‖ ≤ σ t + ρ t * (R * Real.sqrt n) := by
    linarith [mul_le_mul_of_nonneg_left hw_norm hρ_nn]
  have hM_term : ‖x‖ * (σ t + ρ t * ‖w‖) ≤ M * (σ t + ρ t * (R * Real.sqrt n)) :=
    (mul_le_mul_of_nonneg_right hxM hsr_nn).trans (mul_le_mul_of_nonneg_left hsr_le hM)
  have hreal : R * ‖y‖ - C_R t ≤ ⟪w, y⟫_ℝ - (μ w t + ‖x‖ * (σ t + ρ t * ‖w‖)) := by
    dsimp only [C_R]
    linarith
  exact (EReal.coe_le_coe_iff.mpr hreal).trans h1

/-! ### Auxiliary measurability, convexity, and duality lemmas for Ioffe's theorem -/

private lemma aemeasurable_comp_of_isBolzaMeasurable {n : ℕ} {T : ℝ}
    {f : StateDeriv n → ℝ → EReal} (hmeas : IsBolzaMeasurable T f)
    {φ : ℝ → StateDeriv n} (hφ : AEStronglyMeasurable φ (intervalMeasure T)) :
    AEMeasurable (fun t ↦ f (φ t) t) (intervalMeasure T) := by
  let _ : MeasurableSpace (StateDeriv n) := borel (StateDeriv n)
  have _ : BorelSpace (StateDeriv n) := ⟨rfl⟩
  let μ := intervalMeasure T
  let φ₀ := hφ.mk φ
  have hφ_eq : φ =ᵐ[μ] φ₀ := hφ.ae_eq_mk
  have hφ₀_meas : Measurable φ₀ := hφ.stronglyMeasurable_mk.measurable
  let ψ : NullMeasurableSpace ℝ μ → StateDeriv n × NullMeasurableSpace ℝ μ :=
    fun t ↦ (φ₀ (t : ℝ), t)
  have hψ_meas : Measurable ψ := by
    have hcoe : @Measurable (NullMeasurableSpace ℝ μ) ℝ _ Real.measurableSpace id :=
      (measurable_id : @Measurable ℝ ℝ Real.measurableSpace Real.measurableSpace id).nullMeasurable
    exact (hφ₀_meas.comp hcoe).prodMk measurable_id
  have hind_meas : NullMeasurable
      (fun t : ℝ ↦ Set.indicator ((Set.univ : Set (StateDeriv n)) ×ˢ Set.Icc (0 : ℝ) T)
        (fun p : StateDeriv n × NullMeasurableSpace ℝ μ ↦ f p.1 (p.2 : ℝ)) (φ₀ t, t)) μ :=
    ((isBolzaMeasurable_def T f).mp hmeas).comp hψ_meas
  have hae : (fun t ↦ f (φ t) t) =ᵐ[μ]
      (fun t ↦ Set.indicator ((Set.univ : Set (StateDeriv n)) ×ˢ Set.Icc (0 : ℝ) T)
        (fun p : StateDeriv n × NullMeasurableSpace ℝ μ ↦ f p.1 (p.2 : ℝ)) (φ₀ t, t)) := by
    have hmem : ∀ᵐ t ∂μ, t ∈ Set.Icc 0 T := by
      dsimp only [μ]
      rw [intervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
      exact Filter.Eventually.of_forall fun _ ht ↦ ht
    filter_upwards [hφ_eq, hmem] with t hqt ht
    have hpair : ((φ₀ t, (t : NullMeasurableSpace ℝ μ)) :
        StateDeriv n × NullMeasurableSpace ℝ μ) ∈
        (Set.univ : Set (StateDeriv n)) ×ˢ Set.Icc (0 : ℝ) T := ⟨trivial, ht⟩
    have hind_mem : Set.indicator ((Set.univ : Set (StateDeriv n)) ×ˢ Set.Icc (0 : ℝ) T)
        (fun p : StateDeriv n × NullMeasurableSpace ℝ μ ↦ f p.1 (p.2 : ℝ))
        (φ₀ t, (t : NullMeasurableSpace ℝ μ)) = f (φ₀ t) t :=
      Set.indicator_of_mem hpair _
    rw [hqt, hind_mem]
  exact hind_meas.aemeasurable.congr hae.symm

private lemma erealIntervalIntegral_eq_coe_lintegral_of_nonneg {T : ℝ} {g : ℝ → EReal}
    (hnn : ∀ t, 0 ≤ g t) :
    erealIntervalIntegral T g =
      ((∫⁻ t, (g t).toENNReal ∂(intervalMeasure T) : ℝ≥0∞) : EReal) := by
  have hneg : ∀ t, (-g t).toENNReal = 0 := fun t ↦
    EReal.toENNReal_eq_zero_iff.mpr (EReal.neg_le_zero.mpr (hnn t))
  have hneg_int : ∫⁻ t, (-g t).toENNReal ∂(intervalMeasure T) = 0 := by
    simp [hneg]
  rw [erealIntervalIntegral_def, hneg_int,
    ite_eq_right_iff.mpr fun hne ↦ absurd hne ENNReal.zero_ne_top,
    ENNReal.toEReal_zero, sub_zero]

private lemma ereal_convex_sum_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {g : E → EReal} (hnn : ∀ y, 0 ≤ g y)
    (hconv : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)})
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (v : ι → E)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) :
    g (∑ i ∈ s, w i • v i) ≤ ∑ i ∈ s, ((w i : ℝ) : EReal) * g (v i) := by
  classical
  by_cases htop : ∃ i ∈ s, 0 < w i ∧ g (v i) = ⊤
  · obtain ⟨i₀, hi₀s, hwi₀, hgi₀⟩ := htop
    have hterm_top : ((w i₀ : ℝ) : EReal) * g (v i₀) = ⊤ := by
      rw [hgi₀, EReal.coe_mul_top_of_pos hwi₀]
    have hsum_top : ∑ i ∈ s, ((w i : ℝ) : EReal) * g (v i) = ⊤ := by
      refine eq_top_iff.mpr ?_
      rw [← hterm_top]
      exact Finset.single_le_sum (f := fun i ↦ ((w i : ℝ) : EReal) * g (v i))
        (fun i hi ↦ EReal.mul_nonneg (EReal.coe_nonneg.mpr (hw0 i hi)) (hnn (v i))) hi₀s
    rw [hsum_top]
    exact le_top
  · push Not at htop
    let s' : Finset ι := s.filter (fun i ↦ 0 < w i)
    have hsub : s' ⊆ s := Finset.filter_subset _ s
    have hw0' : ∀ i ∈ s', 0 ≤ w i := fun i hi ↦ hw0 i (hsub hi)
    have hw1' : ∑ i ∈ s', w i = 1 := by
      rw [← hw1]
      refine Finset.sum_subset hsub fun i hi hni ↦ ?_
      simp only [s', Finset.mem_filter, not_and, not_lt] at hni
      exact le_antisymm (hni hi) (hw0 i hi)
    have hv_eq : ∑ i ∈ s, w i • v i = ∑ i ∈ s', w i • v i := by
      refine (Finset.sum_subset hsub fun i hi hni ↦ ?_).symm
      simp only [s', Finset.mem_filter, not_and, not_lt] at hni
      have hwi0 : w i = 0 := le_antisymm (hni hi) (hw0 i hi)
      simp [hwi0]
    have hrhs_eq : ∑ i ∈ s, ((w i : ℝ) : EReal) * g (v i) =
        ∑ i ∈ s', ((w i : ℝ) : EReal) * g (v i) := by
      refine (Finset.sum_subset hsub fun i hi hni ↦ ?_).symm
      simp only [s', Finset.mem_filter, not_and, not_lt] at hni
      have hwi0 : w i = 0 := le_antisymm (hni hi) (hw0 i hi)
      simp [hwi0]
    have hmem' : ∀ i ∈ s', (v i, (g (v i)).toReal) ∈ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} := by
      intro i hi
      obtain ⟨his, hw_pos⟩ := Finset.mem_filter.mp hi
      have hne_top : g (v i) ≠ ⊤ := htop i his hw_pos
      have hne_bot : g (v i) ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hnn (v i)))
      change g (v i) ≤ (((g (v i)).toReal : ℝ) : EReal)
      rw [EReal.coe_toReal hne_top hne_bot]
    have hcomb := hconv.sum_mem hw0' hw1' hmem'
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sum, Prod.snd_sum, smul_eq_mul] at hcomb
    rw [hv_eq, hrhs_eq]
    refine hcomb.trans_eq ?_
    have hcoe_sum :
        ((∑ i ∈ s', w i * (g (v i)).toReal : ℝ) : EReal) =
          ∑ i ∈ s', ((w i * (g (v i)).toReal : ℝ) : EReal) := by
      induction s' using Finset.induction_on with
      | empty => simp
      | @insert a S_fin ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]
    rw [hcoe_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨his, hw_pos⟩ := Finset.mem_filter.mp hi
    have hne_top : g (v i) ≠ ⊤ := htop i his hw_pos
    have hne_bot : g (v i) ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hnn (v i)))
    rw [EReal.coe_mul, EReal.coe_toReal hne_top hne_bot]

private lemma integrable_eucl_of_coord {n : ℕ} {μ : Measure ℝ} {z : ℝ → Eucl n}
    (hz : ∀ i : Fin n, Integrable (fun t ↦ WithLp.ofLp (z t) i) μ) :
    Integrable z μ :=
  integrable_piLp_iff.mpr hz

private lemma integrable_coord_of_eucl {n : ℕ} {μ : Measure ℝ} {z : ℝ → Eucl n}
    (hz : Integrable z μ) (i : Fin n) :
    Integrable (fun t ↦ WithLp.ofLp (z t) i) μ :=
  (integrable_piLp_iff.mp hz) i

private lemma tendsto_toWeakSpace_lp_eucl {n : ℕ} {T : ℝ} {z : ℕ → ℝ → Eucl n}
    {z_bar : ℝ → Eucl n}
    (hz_weak : ∀ i : Fin n,
      TendstoWeaklyL1On (fun k t ↦ WithLp.ofLp (z k t) i)
        (fun t ↦ WithLp.ofLp (z_bar t) i) 0 T)
    (hz_int : ∀ k, Integrable (z k) (intervalMeasure T))
    (hzbar_int : Integrable z_bar (intervalMeasure T)) :
    Tendsto (fun k ↦ toWeakSpace ℝ (Lp (Eucl n) 1 (intervalMeasure T))
        ((memLp_one_iff_integrable.2 (hz_int k)).toLp (z k))) atTop
      (𝓝 (toWeakSpace ℝ (Lp (Eucl n) 1 (intervalMeasure T))
        ((memLp_one_iff_integrable.2 hzbar_int).toLp z_bar))) := by
  let μ := intervalMeasure T
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro φ
  let e_i (i : Fin n) : ℝ →L[ℝ] Eucl n :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i 1)
  let lift_i (i : Fin n) : Lp ℝ 1 μ →L[ℝ] Lp (Eucl n) 1 μ :=
    (e_i i).compLpL 1 μ
  have hdecomp (u : ℝ → Eucl n) (hu : Integrable u μ) :
      (memLp_one_iff_integrable.2 hu).toLp u =
        ∑ i : Fin n, lift_i i
          ((memLp_one_iff_integrable.2 (integrable_coord_of_eucl hu i)).toLp
            (fun t ↦ WithLp.ofLp (u t) i)) := by
    refine Lp.ext ?_
    have hsum_fn :
        ((∑ i : Fin n, lift_i i ((memLp_one_iff_integrable.2 (integrable_coord_of_eucl hu i)).toLp
          (fun t ↦ WithLp.ofLp (u t) i)) : Lp (Eucl n) 1 μ) : ℝ → Eucl n) =ᵐ[μ]
        ∑ i : Fin n, (lift_i i ((memLp_one_iff_integrable.2 (integrable_coord_of_eucl hu i)).toLp
          (fun t ↦ WithLp.ofLp (u t) i)) : ℝ → Eucl n) :=
      Lp.coeFn_finsetSum Finset.univ _
    have hcoord (i : Fin n) :
        (lift_i i ((memLp_one_iff_integrable.2 (integrable_coord_of_eucl hu i)).toLp
          (fun s ↦ WithLp.ofLp (u s) i)) : ℝ → Eucl n) =ᵐ[μ]
        fun t ↦ (WithLp.ofLp (u t) i) • EuclideanSpace.single i 1 := by
      filter_upwards [(e_i i).coeFn_compLpL
        ((memLp_one_iff_integrable.2 (integrable_coord_of_eucl hu i)).toLp
          (fun s ↦ WithLp.ofLp (u s) i)),
        (memLp_one_iff_integrable.2 (integrable_coord_of_eucl hu i)).coeFn_toLp] with t ht1 ht2
      rw [ht1, ht2]
      simp [e_i]
    have hall : ∀ᵐ t ∂μ, ∀ i : Fin n,
        (lift_i i ((memLp_one_iff_integrable.2 (integrable_coord_of_eucl hu i)).toLp
          (fun s ↦ WithLp.ofLp (u s) i)) : ℝ → Eucl n) t =
          (WithLp.ofLp (u t) i) • EuclideanSpace.single i 1 :=
      ae_all_iff.mpr hcoord
    filter_upwards [(memLp_one_iff_integrable.2 hu).coeFn_toLp, hsum_fn, hall] with
      t htu htsum hti
    rw [htu, htsum, Finset.sum_apply]
    simp_rw [hti]
    ext j
    simp [Pi.single_apply]
  have heval (u : ℝ → Eucl n) (hu : Integrable u μ) :
      φ ((memLp_one_iff_integrable.2 hu).toLp u) =
        ∑ i : Fin n, (φ.comp (lift_i i))
          ((memLp_one_iff_integrable.2 (integrable_coord_of_eucl hu i)).toLp
            (fun t ↦ WithLp.ofLp (u t) i)) := by
    rw [hdecomp u hu, map_sum]
    rfl
  rw [heval _ hzbar_int]
  simp_rw [heval _ (hz_int _)]
  have hsum_tendsto : ∀ S : Finset (Fin n),
      Tendsto (fun k ↦ ∑ i ∈ S, (φ.comp (lift_i i))
        ((memLp_one_iff_integrable.2 (integrable_coord_of_eucl (hz_int k) i)).toLp
          (fun t ↦ WithLp.ofLp (z k t) i))) atTop
        (𝓝 (∑ i ∈ S, (φ.comp (lift_i i))
          ((memLp_one_iff_integrable.2 (integrable_coord_of_eucl hzbar_int i)).toLp
            (fun t ↦ WithLp.ofLp (z_bar t) i)))) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S_fin ha ih =>
      simp_rw [Finset.sum_insert ha]
      refine Filter.Tendsto.add ?_ ih
      have hw_i := (tendstoWeaklyL1On_iff_tendsto_toWeakSpace
        (fun k ↦ (hz_weak a).integrableOn_seq k)
        (hz_weak a).integrableOn_limit).mp (hz_weak a)
      have heval_i :=
        TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_i (φ.comp (lift_i a))
      exact heval_i
  exact hsum_tendsto Finset.univ

private noncomputable def denseSeqWithZero (n : ℕ) : ℕ → Eucl n
  | 0 => 0
  | k + 1 => TopologicalSpace.denseSeq (Eucl n) k

private lemma denseRange_denseSeqWithZero (n : ℕ) : DenseRange (denseSeqWithZero n) := by
  refine (TopologicalSpace.denseRange_denseSeq (Eucl n)).mono ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨k + 1, rfl⟩

private noncomputable def ioffeHApprox {n : ℕ} (M_x : ℝ) (x_bar : ℝ → Eucl n)
    (ftilde : StateDeriv n → ℝ → EReal) (m : ℕ) (w : Eucl n) (t : ℝ) : EReal :=
  ⨆ p : {p : StateDeriv n // ‖statePart p - x_bar t‖ ≤ 1 / ((m : ℝ) + 1) ∧ ‖statePart p‖ ≤ M_x},
    ((⟪w, derivPart p.1⟫_ℝ : ℝ) : EReal) - ftilde p.1 t

private noncomputable def ioffeGApprox {n : ℕ} (M_x : ℝ) (x_bar : ℝ → Eucl n)
    (ftilde : StateDeriv n → ℝ → EReal) (m : ℕ) (y : Eucl n) (t : ℝ) : EReal :=
  ⨆ k : ℕ, ((⟪denseSeqWithZero n k, y⟫_ℝ : ℝ) : EReal) -
    ioffeHApprox M_x x_bar ftilde m (denseSeqWithZero n k) t

private lemma ioffeGApprox_nonneg {n : ℕ} {M_x : ℝ} {x_bar : ℝ → Eucl n}
    {ftilde : StateDeriv n → ℝ → EReal} (hft_nn : ∀ p t, 0 ≤ ftilde p t)
    (m : ℕ) (y : Eucl n) (t : ℝ) :
    0 ≤ ioffeGApprox M_x x_bar ftilde m y t := by
  have hh0 : ioffeHApprox M_x x_bar ftilde m 0 t ≤ 0 := by
    refine iSup_le fun p ↦ ?_
    simp only [inner_zero_left, EReal.coe_zero, zero_sub]
    exact EReal.neg_le_zero.mpr (hft_nn p.1 t)
  have h0 : (0 : EReal) ≤ ((⟪denseSeqWithZero n 0, y⟫_ℝ : ℝ) : EReal) -
      ioffeHApprox M_x x_bar ftilde m (denseSeqWithZero n 0) t := by
    simp only [denseSeqWithZero, inner_zero_left, EReal.coe_zero, zero_sub]
    exact EReal.neg_nonneg.mpr hh0
  exact h0.trans (le_iSup (fun k ↦ ((⟪denseSeqWithZero n k, y⟫_ℝ : ℝ) : EReal) -
    ioffeHApprox M_x x_bar ftilde m (denseSeqWithZero n k) t) 0)

private lemma ioffeGApprox_le_ftilde {n : ℕ} {M_x : ℝ} {x_bar : ℝ → Eucl n}
    {ftilde : StateDeriv n → ℝ → EReal} (hft_nn : ∀ p t, 0 ≤ ftilde p t)
    (m : ℕ) {x y : Eucl n} {t : ℝ}
    (hx_near : ‖x - x_bar t‖ ≤ 1 / ((m : ℝ) + 1)) (hx_bdd : ‖x‖ ≤ M_x) :
    ioffeGApprox M_x x_bar ftilde m y t ≤ ftilde (pairStateDeriv x y) t := by
  refine iSup_le fun k ↦ ?_
  set p₀ : StateDeriv n := pairStateDeriv x y
  have hp₀ : ‖statePart p₀ - x_bar t‖ ≤ 1 / ((m : ℝ) + 1) ∧ ‖statePart p₀‖ ≤ M_x := by
    rw [statePart_pairStateDeriv]
    exact ⟨hx_near, hx_bdd⟩
  have hle_h : ((⟪denseSeqWithZero n k, y⟫_ℝ : ℝ) : EReal) - ftilde p₀ t ≤
      ioffeHApprox M_x x_bar ftilde m (denseSeqWithZero n k) t := by
    have h1 := le_iSup (fun p : {p : StateDeriv n //
        ‖statePart p - x_bar t‖ ≤ 1 / ((m : ℝ) + 1) ∧ ‖statePart p‖ ≤ M_x} ↦
      ((⟪denseSeqWithZero n k, derivPart p.1⟫_ℝ : ℝ) : EReal) - ftilde p.1 t) ⟨p₀, hp₀⟩
    rwa [derivPart_pairStateDeriv] at h1
  rcases eq_or_lt_of_le (le_top : ftilde p₀ t ≤ ⊤) with htop | hlt_top
  · rw [htop]
    exact le_top
  · have hne_bot : ftilde p₀ t ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hft_nn p₀ t))
    lift ftilde p₀ t to ℝ using ⟨hlt_top.ne, hne_bot⟩ with v
    set h := ioffeHApprox M_x x_bar ftilde m (denseSeqWithZero n k) t
    have hh_ne_bot : h ≠ ⊥ := by
      intro hbot
      rw [hbot, ← EReal.coe_sub] at hle_h
      exact EReal.coe_ne_bot _ (le_antisymm hle_h bot_le)
    rcases eq_or_lt_of_le (le_top : h ≤ ⊤) with hhtop | hhlt_top
    · rw [hhtop]
      exact bot_le
    · lift h to ℝ using ⟨hhlt_top.ne, hh_ne_bot⟩ with u
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at hle_h
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith

private lemma ioffeGApprox_monotone {n : ℕ} (M_x : ℝ) (x_bar : ℝ → Eucl n)
    (ftilde : StateDeriv n → ℝ → EReal) (y : Eucl n) (t : ℝ) :
    Monotone (fun m ↦ ioffeGApprox M_x x_bar ftilde m y t) := by
  intro m₁ m₂ hm
  refine iSup_mono fun k ↦ ?_
  have hh_anti : ioffeHApprox M_x x_bar ftilde m₂ (denseSeqWithZero n k) t ≤
      ioffeHApprox M_x x_bar ftilde m₁ (denseSeqWithZero n k) t := by
    refine iSup_le fun p ↦ ?_
    have hdiv : (1 : ℝ) / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) := by
      gcongr
    have hp' : ‖statePart p.1 - x_bar t‖ ≤ 1 / ((m₁ : ℝ) + 1) ∧ ‖statePart p.1‖ ≤ M_x :=
      ⟨p.2.1.trans hdiv, p.2.2⟩
    exact le_iSup (fun q : {q : StateDeriv n //
        ‖statePart q - x_bar t‖ ≤ 1 / ((m₁ : ℝ) + 1) ∧ ‖statePart q‖ ≤ M_x} ↦
      ((⟪denseSeqWithZero n k, derivPart q.1⟫_ℝ : ℝ) : EReal) - ftilde q.1 t) ⟨p.1, hp'⟩
  exact EReal.sub_le_sub (le_refl _) hh_anti

private lemma ioffeGApprox_lsc {n : ℕ} (M_x : ℝ) (x_bar : ℝ → Eucl n)
    (ftilde : StateDeriv n → ℝ → EReal) (m : ℕ) (t : ℝ) :
    LowerSemicontinuous (fun y : Eucl n ↦ ioffeGApprox M_x x_bar ftilde m y t) := by
  refine lowerSemicontinuous_iSup fun k ↦ ?_
  set h := ioffeHApprox M_x x_bar ftilde m (denseSeqWithZero n k) t
  rcases eq_or_lt_of_le (le_top : h ≤ ⊤) with htop | hlt_top
  · have heq :
        (fun y : Eucl n ↦ ((⟪denseSeqWithZero n k, y⟫_ℝ : ℝ) : EReal) - h) = fun _ ↦ ⊥ := by
      ext y
      simp [htop]
    rw [heq]
    exact lowerSemicontinuous_const
  · rcases eq_or_lt_of_le (bot_le : ⊥ ≤ h) with hbot | hgt_bot
    · have heq :
          (fun y : Eucl n ↦ ((⟪denseSeqWithZero n k, y⟫_ℝ : ℝ) : EReal) - h) = fun _ ↦ ⊤ := by
        ext y
        simp [← hbot]
      rw [heq]
      exact lowerSemicontinuous_const
    · lift h to ℝ using ⟨hlt_top.ne, hgt_bot.ne'⟩ with u
      have heq : (fun y : Eucl n ↦ ((⟪denseSeqWithZero n k, y⟫_ℝ : ℝ) : EReal) - (u : EReal)) =
          fun y : Eucl n ↦ ((⟪denseSeqWithZero n k, y⟫_ℝ - u : ℝ) : EReal) := by
        ext y
        rw [EReal.coe_sub]
      rw [heq]
      exact continuous_coe_real_ereal.lowerSemicontinuous.comp
        ((continuous_inner.comp (continuous_const.prodMk continuous_id)).sub continuous_const)

private lemma ioffeGApprox_convex {n : ℕ} (M_x : ℝ) (x_bar : ℝ → Eucl n)
    (ftilde : StateDeriv n → ℝ → EReal) (m : ℕ) (t : ℝ) :
    Convex ℝ {p : Eucl n × ℝ | ioffeGApprox M_x x_bar ftilde m p.1 t ≤ (p.2 : EReal)} := by
  have heq : {p : Eucl n × ℝ | ioffeGApprox M_x x_bar ftilde m p.1 t ≤ (p.2 : EReal)} =
      ⋂ k : ℕ, {p : Eucl n × ℝ |
        ((⟪denseSeqWithZero n k, p.1⟫_ℝ : ℝ) : EReal) -
          ioffeHApprox M_x x_bar ftilde m (denseSeqWithZero n k) t ≤ (p.2 : EReal)} := by
    ext p
    simp [ioffeGApprox, iSup_le_iff]
  rw [heq]
  refine convex_iInter fun k ↦ ?_
  set h := ioffeHApprox M_x x_bar ftilde m (denseSeqWithZero n k) t
  rcases eq_or_lt_of_le (le_top : h ≤ ⊤) with htop | hlt_top
  · have hset : {p : Eucl n × ℝ |
        ((⟪denseSeqWithZero n k, p.1⟫_ℝ : ℝ) : EReal) - h ≤ (p.2 : EReal)} = Set.univ := by
      ext p
      simp [htop]
    rw [hset]
    exact convex_univ
  · rcases eq_or_lt_of_le (bot_le : ⊥ ≤ h) with hbot | hgt_bot
    · have hset : {p : Eucl n × ℝ |
          ((⟪denseSeqWithZero n k, p.1⟫_ℝ : ℝ) : EReal) - h ≤ (p.2 : EReal)} = ∅ := by
        ext p
        simp [← hbot]
      rw [hset]
      exact convex_empty
    · lift h to ℝ using ⟨hlt_top.ne, hgt_bot.ne'⟩ with u
      intro p₁ hp₁ p₂ hp₂ a b ha hb hab
      simp only [Set.mem_ofPred_eq, ← EReal.coe_sub, EReal.coe_le_coe_iff, Prod.smul_fst,
        Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hp₁ hp₂ ⊢
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have hu_split : a * u + b * u = u := by linear_combination u * hab
      nlinarith

private lemma measurable_ioffeHApprox {n : ℕ} {T M_x : ℝ} {x_bar : ℝ → Eucl n}
    (hx_cont : ContinuousOn x_bar (Set.Icc 0 T))
    {ftilde : StateDeriv n → ℝ → EReal}
    (hft_meas : @Measurable (StateDeriv n × NullMeasurableSpace ℝ (intervalMeasure T)) EReal
      (@Prod.instMeasurableSpace (StateDeriv n) (NullMeasurableSpace ℝ (intervalMeasure T))
        (borel (StateDeriv n)) _)
      _ (fun q ↦ ftilde q.1 (q.2 : ℝ)))
    (m : ℕ) (w : Eucl n) :
    @Measurable (NullMeasurableSpace ℝ (intervalMeasure T)) EReal _ _
      (fun t : NullMeasurableSpace ℝ (intervalMeasure T) ↦
        ioffeHApprox M_x x_bar ftilde m w (t : ℝ)) := by
  let _ : MeasurableSpace (Eucl n) := borel (Eucl n)
  have _ : BorelSpace (Eucl n) := ⟨rfl⟩
  let _ : MeasurableSpace (StateDeriv n) := borel (StateDeriv n)
  have _ : BorelSpace (StateDeriv n) := ⟨rfl⟩
  let μ := intervalMeasure T
  have _ : IsFiniteMeasure μ := isFiniteMeasure_intervalMeasure T
  let T_sp := NullMeasurableSpace ℝ μ
  have hx_aem : AEStronglyMeasurable x_bar μ := hx_cont.aestronglyMeasurable measurableSet_Icc
  have hx_meas : Measurable (fun t : T_sp ↦ x_bar (t : ℝ)) :=
    hx_aem.aemeasurable.nullMeasurable
  have hst_meas : Measurable (fun q : StateDeriv n × T_sp ↦ statePart q.1) := by
    have hcont : Continuous (statePart : StateDeriv n → Eucl n) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
        (continuous_apply (Fin.castAdd n i)).comp (PiLp.continuous_ofLp 2 _))
    exact hcont.measurable.comp measurable_fst
  have hdv_meas : Measurable (fun q : StateDeriv n × T_sp ↦ derivPart q.1) := by
    have hcont : Continuous (derivPart : StateDeriv n → Eucl n) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
        (continuous_apply (Fin.natAdd n i)).comp (PiLp.continuous_ofLp 2 _))
    exact hcont.measurable.comp measurable_fst
  have hxb_meas : Measurable (fun q : StateDeriv n × T_sp ↦ x_bar (q.2 : ℝ)) :=
    hx_meas.comp measurable_snd
  have hdiff_meas : Measurable (fun q : StateDeriv n × T_sp ↦ ‖statePart q.1 - x_bar (q.2 : ℝ)‖) :=
    (hst_meas.sub hxb_meas).norm
  have hnorm_meas : Measurable (fun q : StateDeriv n × T_sp ↦ ‖statePart q.1‖) :=
    hst_meas.norm
  have hval_meas : Measurable (fun q : StateDeriv n × T_sp ↦
      ((⟪w, derivPart q.1⟫_ℝ : ℝ) : EReal) - ftilde q.1 (q.2 : ℝ)) := by
    have hlin : Continuous (fun y : Eucl n ↦ ((⟪w, y⟫_ℝ : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp (continuous_inner.comp (continuous_const.prodMk continuous_id))
    exact (hlin.measurable.comp hdv_meas).sub hft_meas
  refine measurable_of_Ioi fun a ↦ ?_
  let G : Set (StateDeriv n × T_sp) :=
    {q | ‖statePart q.1 - x_bar (q.2 : ℝ)‖ ≤ 1 / ((m : ℝ) + 1) ∧
      ‖statePart q.1‖ ≤ M_x ∧
      a < ((⟪w, derivPart q.1⟫_ℝ : ℝ) : EReal) - ftilde q.1 (q.2 : ℝ)}
  have hG_meas : MeasurableSet G := by
    have h1 : MeasurableSet {q : StateDeriv n × T_sp |
        ‖statePart q.1 - x_bar (q.2 : ℝ)‖ ≤ 1 / ((m : ℝ) + 1)} :=
      hdiff_meas measurableSet_Iic
    have h2 : MeasurableSet {q : StateDeriv n × T_sp | ‖statePart q.1‖ ≤ M_x} :=
      hnorm_meas measurableSet_Iic
    have h3 : MeasurableSet {q : StateDeriv n × T_sp |
        a < ((⟪w, derivPart q.1⟫_ℝ : ℝ) : EReal) - ftilde q.1 (q.2 : ℝ)} :=
      hval_meas measurableSet_Ioi
    exact h1.inter (h2.inter h3)
  have hpre_eq : (fun t : T_sp ↦ ioffeHApprox M_x x_bar ftilde m w (t : ℝ)) ⁻¹' Set.Ioi a =
      Prod.snd '' G := by
    ext t
    simp only [mem_preimage, mem_Ioi, ioffeHApprox, lt_iSup_iff, Subtype.exists, mem_image,
      Prod.exists, exists_eq_right, G, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp, hlt⟩
      exact ⟨p, hp.1, hp.2, hlt⟩
    · rintro ⟨p, hp1, hp2, hlt⟩
      exact ⟨p, ⟨hp1, hp2⟩, hlt⟩
  rw [hpre_eq]
  have _ : IsFiniteMeasure μ.completion :=
    ⟨by
      change μ.completion (Set.univ : Set ℝ) < ∞
      rw [Measure.completion_apply]
      exact measure_lt_top μ univ⟩
  exact hG_meas.measurableSet_snd_image_of_isComplete μ.completion

private lemma iSup_ioffeGApprox_eq {n : ℕ} {T M_x : ℝ} {x_bar : ℝ → Eucl n}
    {f : StateDeriv n → ℝ → EReal} {ℓ : ℝ → ℝ}
    {ftilde : StateDeriv n → ℝ → EReal}
    (hft_nn : ∀ p t, 0 ≤ ftilde p t)
    (hft_eq : ∀ p t, t ∈ Set.Icc 0 T → ‖statePart p‖ ≤ M_x →
      ((ℓ t : ℝ) : EReal) ≤ f p t → ftilde p t = f p t - (ℓ t : EReal))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (hxb_bdd : ‖x_bar t‖ ≤ M_x)
    (hℓ_t : ∀ x y : Eucl n, ‖x‖ ≤ M_x → ((ℓ t : ℝ) : EReal) ≤ f (pairStateDeriv x y) t)
    (hbot_t : ∀ w : StateDeriv n, f w t ≠ ⊥)
    (hlsc_t : LowerSemicontinuous (fun w : StateDeriv n ↦ f w t))
    (hconv_t : Convex ℝ {p : Eucl n × ℝ | f (pairStateDeriv (x_bar t) p.1) t ≤ (p.2 : EReal)})
    (hcoerc_t : ∀ R : ℕ, ∃ C : ℝ, ∀ x y : Eucl n, ‖x‖ ≤ M_x →
      (((R : ℝ) * ‖y‖ - C : ℝ) : EReal) ≤ f (pairStateDeriv x y) t)
    (y₀ : Eucl n) :
    (⨆ m : ℕ, ioffeGApprox M_x x_bar ftilde m y₀ t) =
      ftilde (pairStateDeriv (x_bar t) y₀) t := by
  have hle : (⨆ m : ℕ, ioffeGApprox M_x x_bar ftilde m y₀ t) ≤
      ftilde (pairStateDeriv (x_bar t) y₀) t := by
    refine iSup_le fun m ↦ ?_
    refine ioffeGApprox_le_ftilde hft_nn m ?_ hxb_bdd
    simp only [sub_self, norm_zero]
    positivity
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨a₀, ha₀_gt, ha₀_lt⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨a, ha_gt, ha_lt⟩ := EReal.exists_between_coe_real ha₀_lt
  let φ : Eucl n → EReal := fun y ↦ f (pairStateDeriv (x_bar t) y) t - (ℓ t : EReal)
  have hφ_eq : ∀ y, ftilde (pairStateDeriv (x_bar t) y) t = φ y := fun y ↦ by
    apply hft_eq _ t ht (by simpa using hxb_bdd) (hℓ_t (x_bar t) y hxb_bdd)
  rw [hφ_eq y₀] at ha_lt
  have hφ_bot : ∀ y, φ y ≠ ⊥ := by
    intro y hbot_y
    have h1 := hbot_t (pairStateDeriv (x_bar t) y)
    dsimp only [φ] at hbot_y
    rcases eq_or_lt_of_le (le_top : f (pairStateDeriv (x_bar t) y) t ≤ ⊤) with htop | hlt_top
    · rw [htop, EReal.top_sub_coe] at hbot_y
      simp at hbot_y
    · lift f (pairStateDeriv (x_bar t) y) t to ℝ using ⟨hlt_top.ne, h1⟩ with v
      rw [← EReal.coe_sub] at hbot_y
      exact EReal.coe_ne_bot _ hbot_y
  have hφ_lsc : LowerSemicontinuous φ := by
    intro y r hr
    have hcont : Continuous (fun z : Eucl n ↦ pairStateDeriv (x_bar t) z) :=
      continuous_pairStateDeriv.comp (continuous_const.prodMk continuous_id)
    rcases eq_or_lt_of_le (bot_le : ⊥ ≤ r) with rfl | hr_gt_bot
    · exact Filter.Eventually.of_forall fun z ↦ bot_lt_iff_ne_bot.mpr (hφ_bot z)
    · rcases eq_or_lt_of_le (le_top : r ≤ ⊤) with hr_top | hr_lt_top
      · rw [hr_top] at hr
        exact absurd hr (not_lt_of_ge le_top)
      · lift r to ℝ using ⟨hr_lt_top.ne, hr_gt_bot.ne'⟩ with r₀
        have hr' : ((r₀ + ℓ t : ℝ) : EReal) < f (pairStateDeriv (x_bar t) y) t := by
          dsimp only [φ] at hr
          rcases eq_or_lt_of_le (le_top : f (pairStateDeriv (x_bar t) y) t ≤ ⊤) with htop | hlt_top
          · rw [htop]
            exact EReal.coe_lt_top _
          · have h1 := hbot_t (pairStateDeriv (x_bar t) y)
            lift f (pairStateDeriv (x_bar t) y) t to ℝ using ⟨hlt_top.ne, h1⟩ with v
            rw [← EReal.coe_sub] at hr
            have hr_real : r₀ < v - ℓ t := EReal.coe_lt_coe_iff.mp hr
            exact EReal.coe_lt_coe_iff.mpr (by linarith)
        have hopen := (hlsc_t.comp hcont).isOpen_preimage ((r₀ + ℓ t : ℝ) : EReal)
        refine Filter.mem_of_superset (hopen.mem_nhds hr') fun z hz ↦ ?_
        simp only [mem_preimage, mem_Ioi, Function.comp_apply] at hz ⊢
        change ((r₀ : ℝ) : EReal) < f (pairStateDeriv (x_bar t) z) t - (ℓ t : EReal)
        rcases eq_or_lt_of_le (le_top : f (pairStateDeriv (x_bar t) z) t ≤ ⊤) with htop | hlt_top
        · rw [htop, EReal.top_sub_coe]
          exact EReal.coe_lt_top _
        · have h1 := hbot_t (pairStateDeriv (x_bar t) z)
          lift f (pairStateDeriv (x_bar t) z) t to ℝ using ⟨hlt_top.ne, h1⟩ with v
          have hz_real : r₀ + ℓ t < v := EReal.coe_lt_coe_iff.mp hz
          rw [← EReal.coe_sub, EReal.coe_lt_coe_iff]
          linarith
  have hφ_conv : Convex ℝ {p : Eucl n × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
    intro p₁ hp₁ p₂ hp₂ u v hu hv huv
    have hmem (p : Eucl n × ℝ) (hp : φ p.1 ≤ (p.2 : EReal)) :
        (p.1, p.2 + ℓ t) ∈
          {q : Eucl n × ℝ | f (pairStateDeriv (x_bar t) q.1) t ≤ (q.2 : EReal)} := by
      change f (pairStateDeriv (x_bar t) p.1) t ≤ ((p.2 + ℓ t : ℝ) : EReal)
      dsimp only [φ] at hp
      rcases eq_or_lt_of_le (le_top : f (pairStateDeriv (x_bar t) p.1) t ≤ ⊤) with htop | hlt_top
      · rw [htop, EReal.top_sub_coe] at hp
        exact absurd hp (not_le_of_gt (EReal.coe_lt_top _))
      · have h1 := hbot_t (pairStateDeriv (x_bar t) p.1)
        lift f (pairStateDeriv (x_bar t) p.1) t to ℝ using ⟨hlt_top.ne, h1⟩ with w
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at hp
        exact EReal.coe_le_coe_iff.mpr (by linarith)
    have hcomb := hconv_t (hmem p₁ hp₁) (hmem p₂ hp₂) hu hv huv
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hcomb
    change f (pairStateDeriv (x_bar t) (u • p₁.1 + v • p₂.1)) t - (ℓ t : EReal) ≤
      ((u * p₁.2 + v * p₂.2 : ℝ) : EReal)
    rcases eq_or_lt_of_le (le_top : f (pairStateDeriv (x_bar t) (u • p₁.1 + v • p₂.1)) t ≤ ⊤) with
      htop | hlt_top
    · rw [htop] at hcomb
      exact absurd hcomb (not_le_of_gt (EReal.coe_lt_top _))
    · have h1 := hbot_t (pairStateDeriv (x_bar t) (u • p₁.1 + v • p₂.1))
      lift f (pairStateDeriv (x_bar t) (u • p₁.1 + v • p₂.1)) t to ℝ using ⟨hlt_top.ne, h1⟩ with w
      rw [EReal.coe_le_coe_iff] at hcomb
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hlin : u * (p₁.2 + ℓ t) + v * (p₂.2 + ℓ t) = (u * p₁.2 + v * p₂.2) + ℓ t := by
        linear_combination ℓ t * huv
      linarith
  obtain ⟨L, c, hLc_le, hLc_eq⟩ := TauCeti.exists_affine_le_of_lt hφ_conv hφ_lsc hφ_bot ha_lt
  let w_star : Eucl n := (InnerProductSpace.toDual ℝ (Eucl n)).symm L
  have hw_star : ∀ y : Eucl n, L y = ⟪w_star, y⟫_ℝ := fun y ↦ by simp [w_star]
  simp_rw [hw_star] at hLc_le hLc_eq
  have ha₀_lt_a : a₀ < a := EReal.coe_lt_coe_iff.mp ha_gt
  set δ : ℝ := (a - a₀) / 3
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  set R : ℕ := ⌈‖w_star‖ + 2⌉₊ + 1
  obtain ⟨C_R, hCR⟩ := hcoerc_t R
  have hR_ge : ‖w_star‖ + 2 ≤ (R : ℝ) := by
    have h1 : ‖w_star‖ + 2 ≤ (⌈‖w_star‖ + 2⌉₊ : ℝ) := Nat.le_ceil _
    push_cast [R]
    linarith
  set M_y : ℝ := max 0 (C_R + ℓ t + |c| + 1)
  have hMy_nn : 0 ≤ M_y := le_max_left _ _
  let U : Set (Eucl n × Eucl n) :=
    {q | ((⟪w_star, q.2⟫_ℝ + c - δ : ℝ) : EReal) < f (pairStateDeriv q.1 q.2) t - (ℓ t : EReal)}
  have hU_open : IsOpen U := by
    have hcont_f : LowerSemicontinuous (fun q : Eucl n × Eucl n ↦ f (pairStateDeriv q.1 q.2) t) :=
      hlsc_t.comp continuous_pairStateDeriv
    have hcont_g : Continuous
        (fun q : Eucl n × Eucl n ↦ ((⟪w_star, q.2⟫_ℝ + c - δ + ℓ t : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp
        ((((continuous_inner.comp (continuous_const.prodMk continuous_snd)).add
          continuous_const).sub continuous_const).add continuous_const)
    have heq : U = {q : Eucl n × Eucl n |
        ((⟪w_star, q.2⟫_ℝ + c - δ + ℓ t : ℝ) : EReal) < f (pairStateDeriv q.1 q.2) t} := by
      ext q
      simp only [U, Set.mem_ofPred_eq]
      rcases eq_or_lt_of_le (le_top : f (pairStateDeriv q.1 q.2) t ≤ ⊤) with htop | hlt_top
      · rw [htop, EReal.top_sub_coe]
        exact iff_of_true (EReal.coe_lt_top _) (EReal.coe_lt_top _)
      · have h1 := hbot_t (pairStateDeriv q.1 q.2)
        lift f (pairStateDeriv q.1 q.2) t to ℝ using ⟨hlt_top.ne, h1⟩ with v
        rw [← EReal.coe_sub, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
        constructor <;> intro h <;> linarith
    rw [heq, isOpen_iff_mem_nhds]
    intro q hq
    obtain ⟨b, hgb, hfb⟩ := EReal.exists_between_coe_real hq
    have h1 : {q' | ((b : ℝ) : EReal) < f (pairStateDeriv q'.1 q'.2) t} ∈ 𝓝 q :=
      (hcont_f.isOpen_preimage ((b : ℝ) : EReal)).mem_nhds hfb
    have h2 : {q' | ((⟪w_star, q'.2⟫_ℝ + c - δ + ℓ t : ℝ) : EReal) < (b : EReal)} ∈ 𝓝 q :=
      (hcont_g.isOpen_preimage (Set.Iio ((b : ℝ) : EReal)) isOpen_Iio).mem_nhds hgb
    exact Filter.mem_of_superset (Filter.inter_mem h1 h2) fun q' ⟨hq1, hq2⟩ ↦
      show ((⟪w_star, q'.2⟫_ℝ + c - δ + ℓ t : ℝ) : EReal) < f (pairStateDeriv q'.1 q'.2) t from
        hq2.trans hq1
  have hsub_U : ({x_bar t} : Set (Eucl n)) ×ˢ Metric.closedBall (0 : Eucl n) M_y ⊆ U := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [mem_singleton_iff] at hx
    subst hx
    simp only [U, Set.mem_ofPred_eq]
    have hlt1 : ((⟪w_star, y⟫_ℝ + c - δ : ℝ) : EReal) < ((⟪w_star, y⟫_ℝ + c : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr (by linarith)
    exact hlt1.trans_le (hLc_le y)
  obtain ⟨V₁, V₂, hV₁_open, _, hx_V₁, hK_V₂, hprod_U⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : Eucl n) M_y)
      hU_open hsub_U
  obtain ⟨r_tube, hr_pos, hball_V₁⟩ := Metric.isOpen_iff.mp hV₁_open (x_bar t) (hx_V₁ rfl)
  obtain ⟨m, hm_lt⟩ := exists_nat_gt (1 / r_tube)
  have hm_rad : 1 / ((m : ℝ) + 1) < r_tube := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < (m : ℝ) * r_tube := (div_lt_iff₀ hr_pos).mp hm_lt
    nlinarith
  let η : ℝ := min 1 (min (δ / (M_y + 1)) (δ / (‖y₀‖ + 1)))
  have hη_pos : 0 < η := lt_min zero_lt_one (lt_min (div_pos hδ (by positivity))
    (div_pos hδ (by positivity)))
  obtain ⟨k, hk_dist⟩ := (denseRange_denseSeqWithZero n).exists_dist_lt w_star hη_pos
  set w : Eucl n := denseSeqWithZero n k
  have hw_dist : ‖w - w_star‖ < η := by
    rw [dist_comm, dist_eq_norm] at hk_dist
    exact hk_dist
  have hw_le1 : ‖w - w_star‖ ≤ 1 := hw_dist.le.trans (min_le_left _ _)
  have hw_My : ‖w - w_star‖ * M_y ≤ δ := by
    have h1 : ‖w - w_star‖ ≤ δ / (M_y + 1) :=
      hw_dist.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : ‖w - w_star‖ * (M_y + 1) ≤ δ := (le_div_iff₀ (by positivity)).mp h1
    nlinarith [norm_nonneg (w - w_star)]
  have hw_y0 : ‖w - w_star‖ * ‖y₀‖ < δ := by
    have h1 : ‖w - w_star‖ < δ / (‖y₀‖ + 1) :=
      lt_of_lt_of_le hw_dist ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : ‖w - w_star‖ * (‖y₀‖ + 1) < δ := (lt_div_iff₀ (by positivity)).mp h1
    nlinarith [norm_nonneg (w - w_star)]
  have hh_ub : ioffeHApprox M_x x_bar ftilde m w t ≤ ((-c + 2 * δ : ℝ) : EReal) := by
    refine iSup_le fun p ↦ ?_
    set x := statePart p.1
    set y := derivPart p.1
    have hp_eq : p.1 = pairStateDeriv x y := (pairStateDeriv_statePart_derivPart p.1).symm
    have hx_near : ‖x - x_bar t‖ ≤ 1 / ((m : ℝ) + 1) := p.2.1
    have hx_bdd : ‖x‖ ≤ M_x := p.2.2
    rw [hp_eq, hft_eq (pairStateDeriv x y) t ht (by simpa using hx_bdd) (hℓ_t x y hx_bdd)]
    by_cases hy_big : M_y < ‖y‖
    · have hw_norm : ‖w‖ ≤ ‖w_star‖ + 1 := by
        calc
          ‖w‖ = ‖w_star + (w - w_star)‖ := by abel_nf
          _ ≤ ‖w_star‖ + ‖w - w_star‖ := norm_add_le _ _
          _ ≤ ‖w_star‖ + 1 := by linarith
      have hinner : ⟪w, y⟫_ℝ ≤ ((R : ℝ) - 1) * ‖y‖ := by
        calc
          ⟪w, y⟫_ℝ ≤ ‖w‖ * ‖y‖ := real_inner_le_norm w y
          _ ≤ (‖w_star‖ + 1) * ‖y‖ := mul_le_mul_of_nonneg_right hw_norm (norm_nonneg y)
          _ ≤ ((R : ℝ) - 1) * ‖y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y)
      have hcoerc_y := hCR x y hx_bdd
      have h1 : (((R : ℝ) * ‖y‖ - C_R - ℓ t : ℝ) : EReal) ≤
          f (pairStateDeriv x y) t - (ℓ t : EReal) := by
        rcases eq_or_lt_of_le (le_top : f (pairStateDeriv x y) t ≤ ⊤) with htop | hlt_top
        · rw [htop, EReal.top_sub_coe]
          exact le_top
        · have hb := hbot_t (pairStateDeriv x y)
          lift f (pairStateDeriv x y) t to ℝ using ⟨hlt_top.ne, hb⟩ with v
          rw [EReal.coe_le_coe_iff] at hcoerc_y
          rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
          linarith
      have h2 : ⟪w, y⟫_ℝ - ((R : ℝ) * ‖y‖ - C_R - ℓ t) ≤ -c + 2 * δ := by
        have hMy1 : C_R + ℓ t + |c| + 1 ≤ M_y := le_max_right _ _
        have hc_abs : c ≤ |c| := le_abs_self c
        have hinner' : ⟪w, y⟫_ℝ ≤ (R : ℝ) * ‖y‖ - ‖y‖ := hinner.trans_eq (by ring)
        linarith
      rcases eq_or_lt_of_le (le_top : f (pairStateDeriv x y) t ≤ ⊤) with htop | hlt_top
      · rw [htop, EReal.top_sub_coe]
        simp
      · have hb := hbot_t (pairStateDeriv x y)
        lift f (pairStateDeriv x y) t to ℝ using ⟨hlt_top.ne, hb⟩ with v
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at h1
        rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
    · push Not at hy_big
      have hx_V1 : x ∈ V₁ := hball_V₁ (by simpa [dist_eq_norm] using hx_near.trans_lt hm_rad)
      have hy_V2 : y ∈ V₂ := hK_V₂ (by simpa [Metric.mem_closedBall] using hy_big)
      have hxy_U : (x, y) ∈ U := hprod_U (mk_mem_prod hx_V1 hy_V2)
      simp only [U, Set.mem_ofPred_eq] at hxy_U
      have hinner : ⟪w, y⟫_ℝ ≤ ⟪w_star, y⟫_ℝ + δ := by
        have hdiff : ⟪w - w_star, y⟫_ℝ = ⟪w, y⟫_ℝ - ⟪w_star, y⟫_ℝ := inner_sub_left w w_star y
        have hcs : ⟪w - w_star, y⟫_ℝ ≤ ‖w - w_star‖ * ‖y‖ := real_inner_le_norm _ _
        nlinarith [norm_nonneg (w - w_star)]
      rcases eq_or_lt_of_le (le_top : f (pairStateDeriv x y) t ≤ ⊤) with htop | hlt_top
      · rw [htop, EReal.top_sub_coe]
        simp
      · have hb := hbot_t (pairStateDeriv x y)
        lift f (pairStateDeriv x y) t to ℝ using ⟨hlt_top.ne, hb⟩ with v
        rw [← EReal.coe_sub, EReal.coe_lt_coe_iff] at hxy_U
        rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
  have hg_lb : ((⟪w, y₀⟫_ℝ - (-c + 2 * δ) : ℝ) : EReal) ≤
      ((⟪w, y₀⟫_ℝ : ℝ) : EReal) - ioffeHApprox M_x x_bar ftilde m w t := by
    rcases eq_or_lt_of_le (bot_le : ⊥ ≤ ioffeHApprox M_x x_bar ftilde m w t) with hbot_h | hgt_bot
    · rw [← hbot_h, EReal.coe_sub_bot]
      exact le_top
    · rcases eq_or_lt_of_le (le_top : ioffeHApprox M_x x_bar ftilde m w t ≤ ⊤) with htop | hlt_top
      · rw [htop] at hh_ub
        exact absurd hh_ub (not_le_of_gt (EReal.coe_lt_top _))
      · lift ioffeHApprox M_x x_bar ftilde m w t to ℝ using ⟨hlt_top.ne, hgt_bot.ne'⟩ with u
        rw [EReal.coe_le_coe_iff] at hh_ub
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
  have hy0_inner : ⟪w_star, y₀⟫_ℝ - δ < ⟪w, y₀⟫_ℝ := by
    have hdiff : ⟪w_star - w, y₀⟫_ℝ = ⟪w_star, y₀⟫_ℝ - ⟪w, y₀⟫_ℝ := inner_sub_left w_star w y₀
    have hcs : ⟪w_star - w, y₀⟫_ℝ ≤ ‖w_star - w‖ * ‖y₀‖ := real_inner_le_norm _ _
    rw [norm_sub_rev] at hcs
    linarith
  have ha₀_lt_g : (a₀ : EReal) < ioffeGApprox M_x x_bar ftilde m y₀ t := by
    have hreal : a₀ < ⟪w, y₀⟫_ℝ - (-c + 2 * δ) := by
      dsimp only [δ] at hy0_inner ⊢
      linarith
    exact (EReal.coe_lt_coe_iff.mpr hreal).trans_le
      (hg_lb.trans (le_iSup (fun j ↦ ((⟪denseSeqWithZero n j, y₀⟫_ℝ : ℝ) : EReal) -
        ioffeHApprox M_x x_bar ftilde m (denseSeqWithZero n j) t) k))
  exact lt_asymm (ha₀_lt_g.trans_le (le_iSup (fun j ↦ ioffeGApprox M_x x_bar ftilde j y₀ t) m))
    ha₀_gt

/-! ### Tonelli--Ioffe sequential lower semicontinuity theorem -/

/-- **Tonelli--Ioffe sequential lower semicontinuity theorem** (`Theorem 1.1` & `Theorem 1.2`):
if $x_k \to \bar{x}$ uniformly on $[0, T]$ with $\bar{x}$ continuous and $x_k$ measurable, and
$z_k \rightharpoonup \bar{z}$ weakly in $L^1([0, T], \mathbb{R}^n)$, then
$$\overline{J}(\bar{x}, \bar{z}) \le \liminf_{k \to \infty} \overline{J}(x_k, z_k).$$ -/
theorem bolzaFunctionalEReal_le_liminf_of_tendstoWeaklyL1On {n : ℕ} {T : ℝ} (hT : 0 < T)
    {f : StateDeriv n → ℝ → EReal}
    (hbot : ∀ t ∈ Set.Icc 0 T, ∀ w : StateDeriv n, f w t ≠ ⊥)
    (hmeas : IsBolzaMeasurable T f)
    (hlsc : ∀ t ∈ Set.Icc 0 T, LowerSemicontinuous (fun w : StateDeriv n ↦ f w t))
    (hconv : ∀ t ∈ Set.Icc 0 T, ∀ x : Eucl n,
      Convex ℝ {p : Eucl n × ℝ | f (pairStateDeriv x p.1) t ≤ (p.2 : EReal)})
    (hcoerc : HasCoerciveLowerBound T f)
    {x : ℕ → ℝ → Eucl n} {x_bar : ℝ → Eucl n}
    (hx_meas : ∀ k, AEStronglyMeasurable (x k) (intervalMeasure T))
    (hx_unif : TendstoUniformlyOn x x_bar atTop (Set.Icc 0 T))
    (hx_cont : ContinuousOn x_bar (Set.Icc 0 T))
    {z : ℕ → ℝ → Eucl n} {z_bar : ℝ → Eucl n}
    (hz_weak : ∀ i : Fin n,
      TendstoWeaklyL1On (fun k t ↦ WithLp.ofLp (z k t) i)
        (fun t ↦ WithLp.ofLp (z_bar t) i) 0 T) :
    bolzaFunctionalEReal T f x_bar z_bar ≤
      Filter.liminf (fun k ↦ bolzaFunctionalEReal T f (x k) (z k)) atTop := by
  let _ : MeasurableSpace (Eucl n) := borel (Eucl n)
  have _ : BorelSpace (Eucl n) := ⟨rfl⟩
  let _ : MeasurableSpace (StateDeriv n) := borel (StateDeriv n)
  have _ : BorelSpace (StateDeriv n) := ⟨rfl⟩
  let μ := intervalMeasure T
  have _ : IsFiniteMeasure μ := isFiniteMeasure_intervalMeasure T
  have hT_nn : 0 ≤ T := hT.le
  -- Step 1: Uniform `L^∞` bound `M_x` on `x_bar` and tail `x' k = x (k + N₀)`
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  have hev_N₀ := Metric.tendstoUniformlyOn_iff.mp hx_unif 1 zero_lt_one
  rw [Filter.eventually_atTop] at hev_N₀
  obtain ⟨N₀, hN₀⟩ := hev_N₀
  set M_x : ℝ := max M₀ 0 + 1
  have hMx_nn : 0 ≤ M_x := by positivity
  let x' : ℕ → ℝ → Eucl n := fun k ↦ x (k + N₀)
  let z' : ℕ → ℝ → Eucl n := fun k ↦ z (k + N₀)
  have hx'_unif : TendstoUniformlyOn x' x_bar atTop (Set.Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff] at hx_unif ⊢
    intro ε hε
    exact (tendsto_add_atTop_nat N₀).eventually (hx_unif ε hε)
  have hz'_weak : ∀ i : Fin n,
      TendstoWeaklyL1On (fun k t ↦ WithLp.ofLp (z' k t) i)
        (fun t ↦ WithLp.ofLp (z_bar t) i) 0 T :=
    fun i ↦ (hz_weak i).comp (tendsto_add_atTop_nat N₀)
  have hxb_bdd : ∀ t ∈ Set.Icc 0 T, ‖x_bar t‖ ≤ M_x := fun t ht ↦
    (hM₀ t ht).trans ((le_max_left M₀ 0).trans (by linarith))
  have hx'_bdd : ∀ k, ∀ t ∈ Set.Icc 0 T, ‖x' k t‖ ≤ M_x := by
    intro k t ht
    have hd : dist (x_bar t) (x (k + N₀) t) < 1 := hN₀ (k + N₀) (Nat.le_add_left N₀ k) t ht
    rw [dist_comm, dist_eq_norm] at hd
    calc
      ‖x' k t‖ = ‖x_bar t + (x (k + N₀) t - x_bar t)‖ := by dsimp [x']; abel_nf
      _ ≤ ‖x_bar t‖ + ‖x (k + N₀) t - x_bar t‖ := norm_add_le _ _
      _ ≤ M₀ + 1 := add_le_add (hM₀ t ht) hd.le
      _ ≤ M_x := by dsimp [M_x]; linarith [le_max_left M₀ 0]
  have hliminf_shift :
      Filter.liminf (fun k ↦ bolzaFunctionalEReal T f (x' k) (z' k)) atTop =
        Filter.liminf (fun k ↦ bolzaFunctionalEReal T f (x k) (z k)) atTop := by
    simp only [Filter.liminf_eq]
    congr 1
    ext a
    simp only [Set.mem_ofPred_eq, Filter.eventually_atTop]
    constructor
    · rintro ⟨N, hN⟩
      refine ⟨N + N₀, fun k hk ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      have hidx : N + m + N₀ = N + N₀ + m := by omega
      simpa [x', z', hidx] using hN (N + m) (Nat.le_add_right N m)
    · rintro ⟨N, hN⟩
      exact ⟨N, fun k hk ↦ hN (k + N₀) (hk.trans (Nat.le_add_right k N₀))⟩
  rw [← hliminf_shift]
  -- Step 2: Shift integrand by `ℓ(t) = -C_1(t)` from `hcoerc M_x 1`
  obtain ⟨C₁, hC₁_int, hC₁_lb⟩ := hcoerc M_x 1 hMx_nn zero_lt_one
  let ℓ : ℝ → ℝ := fun t ↦ -C₁ t
  have hℓ_int : IntervalIntegrable ℓ volume 0 T := hC₁_int.neg
  have hℓ_lb : ∀ᵐ t ∂μ, ∀ x y : Eucl n, ‖x‖ ≤ M_x →
      ((ℓ t : ℝ) : EReal) ≤ f (pairStateDeriv x y) t := by
    filter_upwards [hC₁_lb] with t ht x y hxM
    have h1 : ℓ t ≤ 1 * ‖y‖ - C₁ t := by
      dsimp only [ℓ]
      linarith [norm_nonneg y]
    exact (EReal.coe_le_coe_iff.mpr h1).trans (ht x y hxM)
  have hxb_aem : AEStronglyMeasurable x_bar μ := hx_cont.aestronglyMeasurable measurableSet_Icc
  have hx'_aem : ∀ k, AEStronglyMeasurable (x' k) μ := fun k ↦ hx_meas (k + N₀)
  have hzbar_int : Integrable z_bar μ :=
    integrable_eucl_of_coord fun i ↦ (hz_weak i).integrableOn_limit
  have hz'_int : ∀ k, Integrable (z' k) μ :=
    fun k ↦ integrable_eucl_of_coord fun i ↦ (hz'_weak i).integrableOn_seq k
  have hpair_bar_aem : AEStronglyMeasurable (fun t ↦ pairStateDeriv (x_bar t) (z_bar t)) μ :=
    continuous_pairStateDeriv.comp_aestronglyMeasurable
      (hxb_aem.prodMk hzbar_int.aestronglyMeasurable)
  have hpair_seq_aem : ∀ k, AEStronglyMeasurable (fun t ↦ pairStateDeriv (x' k t) (z' k t)) μ :=
    fun k ↦ continuous_pairStateDeriv.comp_aestronglyMeasurable
      ((hx'_aem k).prodMk (hz'_int k).aestronglyMeasurable)
  have hmem_Icc : ∀ᵐ t ∂μ, t ∈ Set.Icc 0 T := by
    dsimp only [μ]
    rw [intervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun _ ht ↦ ht
  have hbar_lb : ∀ᵐ t ∂μ, ((ℓ t : ℝ) : EReal) ≤ f (pairStateDeriv (x_bar t) (z_bar t)) t := by
    filter_upwards [hℓ_lb, hmem_Icc] with t ht htm
    exact ht (x_bar t) (z_bar t) (hxb_bdd t htm)
  have hseq_lb : ∀ k, ∀ᵐ t ∂μ, ((ℓ t : ℝ) : EReal) ≤ f (pairStateDeriv (x' k t) (z' k t)) t := by
    intro k
    filter_upwards [hℓ_lb, hmem_Icc] with t ht htm
    exact ht (x' k t) (z' k t) (hx'_bdd k t htm)
  -- Construct non-negative jointly measurable shifted integrand `ftilde`
  let ftilde : StateDeriv n → ℝ → EReal :=
    fun p t ↦ if t ∈ Set.Icc 0 T ∧ ‖statePart p‖ ≤ M_x then max 0 (f p t - (ℓ t : EReal)) else 0
  have hft_nn : ∀ p t, 0 ≤ ftilde p t := by
    intro p t
    dsimp only [ftilde]
    split_ifs
    · exact le_max_left _ _
    · exact le_refl _
  have hft_eq : ∀ p t, t ∈ Set.Icc 0 T → ‖statePart p‖ ≤ M_x →
      ((ℓ t : ℝ) : EReal) ≤ f p t → ftilde p t = f p t - (ℓ t : EReal) := by
    intro p t htm hpm hpos
    have hnn : 0 ≤ f p t - (ℓ t : EReal) :=
      (EReal.sub_nonneg (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _))).mpr hpos
    dsimp only [ftilde]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨htm, hpm⟩ h), max_eq_right hnn]
  let T_sp := NullMeasurableSpace ℝ μ
  have hft_meas : Measurable (fun q : StateDeriv n × T_sp ↦ ftilde q.1 (q.2 : ℝ)) := by
    have hℓ_ion : IntegrableOn ℓ (Set.Icc 0 T) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT_nn).mp hℓ_int).congr_set_ae
        Ioc_ae_eq_Icc.symm
    have hℓ_meas : Measurable (fun t : T_sp ↦ ℓ (t : ℝ)) :=
      hℓ_ion.aestronglyMeasurable.aemeasurable.nullMeasurable
    have hst_meas : Measurable (fun q : StateDeriv n × T_sp ↦ statePart q.1) := by
      have hcont : Continuous (statePart : StateDeriv n → Eucl n) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
          (continuous_apply (Fin.castAdd n i)).comp (PiLp.continuous_ofLp 2 _))
      exact hcont.measurable.comp measurable_fst
    have hcond_meas : MeasurableSet
        {q : StateDeriv n × T_sp | (q.2 : ℝ) ∈ Set.Icc 0 T ∧ ‖statePart q.1‖ ≤ M_x} := by
      have hcoe : @Measurable (NullMeasurableSpace ℝ μ) ℝ _ Real.measurableSpace id :=
        (measurable_id :
          @Measurable ℝ ℝ Real.measurableSpace Real.measurableSpace id).nullMeasurable
      have h1 : MeasurableSet {q : StateDeriv n × T_sp | (q.2 : ℝ) ∈ Set.Icc 0 T} :=
        (hcoe.comp measurable_snd) measurableSet_Icc
      have h2 : MeasurableSet {q : StateDeriv n × T_sp | ‖statePart q.1‖ ≤ M_x} :=
        hst_meas.norm measurableSet_Iic
      exact h1.inter h2
    have hind_meas : Measurable (fun q : StateDeriv n × T_sp ↦
        Set.indicator ((Set.univ : Set (StateDeriv n)) ×ˢ Set.Icc (0 : ℝ) T)
          (fun p : StateDeriv n × T_sp ↦ f p.1 (p.2 : ℝ)) q) :=
      (isBolzaMeasurable_def T f).mp hmeas
    have hℓ_prod_meas : Measurable (fun q : StateDeriv n × T_sp ↦ (ℓ (q.2 : ℝ) : EReal)) :=
      measurable_coe_real_ereal.comp (hℓ_meas.comp measurable_snd)
    have hbody_meas : Measurable (fun q : StateDeriv n × T_sp ↦
        max 0 (Set.indicator ((Set.univ : Set (StateDeriv n)) ×ˢ Set.Icc (0 : ℝ) T)
          (fun p : StateDeriv n × T_sp ↦ f p.1 (p.2 : ℝ)) q - (ℓ (q.2 : ℝ) : EReal))) :=
      measurable_const.max (hind_meas.sub hℓ_prod_meas)
    have hite_eq : (fun q : StateDeriv n × T_sp ↦ ftilde q.1 (q.2 : ℝ)) =
        fun q : StateDeriv n × T_sp ↦
          @ite _ (q ∈ {q : StateDeriv n × T_sp | (q.2 : ℝ) ∈ Set.Icc 0 T ∧ ‖statePart q.1‖ ≤ M_x})
            (Classical.decPred _ q)
            (max 0 (Set.indicator ((Set.univ : Set (StateDeriv n)) ×ˢ Set.Icc (0 : ℝ) T)
              (fun p : StateDeriv n × T_sp ↦ f p.1 (p.2 : ℝ)) q - (ℓ (q.2 : ℝ) : EReal)))
            0 := by
      ext q
      dsimp only [ftilde]
      let t : ℝ := q.2
      by_cases hq : t ∈ Set.Icc 0 T ∧ ‖statePart q.1‖ ≤ M_x
      · have hlhs : (if t ∈ Set.Icc 0 T ∧ ‖statePart q.1‖ ≤ M_x then
            max 0 (f q.1 t - (ℓ t : EReal)) else 0) = max 0 (f q.1 t - (ℓ t : EReal)) :=
          ite_eq_left_iff.mpr fun h ↦ absurd hq h
        have hrhs : @ite _ (q ∈ {q : StateDeriv n × T_sp |
              (q.2 : ℝ) ∈ Set.Icc 0 T ∧ ‖statePart q.1‖ ≤ M_x}) (Classical.decPred _ q)
            (max 0 (Set.indicator ((Set.univ : Set (StateDeriv n)) ×ˢ Set.Icc (0 : ℝ) T)
              (fun p : StateDeriv n × T_sp ↦ f p.1 (p.2 : ℝ)) q - (ℓ (q.2 : ℝ) : EReal))) 0 =
            max 0 (f q.1 t - (ℓ t : EReal)) := by
          refine ((@ite_eq_left_iff _ _ (Classical.decPred _ q) _ _).mpr
            fun h ↦ absurd hq h).trans ?_
          congr 2
          exact Set.indicator_of_mem (s := (Set.univ : Set (StateDeriv n)) ×ˢ Set.Icc (0 : ℝ) T)
            (f := fun p : StateDeriv n × T_sp ↦ f p.1 (p.2 : ℝ)) ⟨trivial, hq.1⟩
        exact hlhs.trans hrhs.symm
      · exact (ite_eq_right_iff.mpr fun h ↦ absurd h hq).trans
          ((@ite_eq_right_iff _ _ (Classical.decPred _ q) _ _).mpr
            fun h ↦ absurd h hq).symm
    rw [hite_eq]
    exact @Measurable.ite _ _ _ _ _ _ _ (Classical.decPred _)
      hcond_meas hbody_meas measurable_const
  set I_ℓ : ℝ := ∫ t in (0 : ℝ)..T, ℓ t
  have hsplit_traj (u v : ℝ → Eucl n)
      (huv_aem : AEStronglyMeasurable (fun t ↦ pairStateDeriv (u t) (v t)) μ)
      (hu_bdd : ∀ t ∈ Set.Icc 0 T, ‖u t‖ ≤ M_x)
      (huv_lb : ∀ᵐ t ∂μ, ((ℓ t : ℝ) : EReal) ≤ f (pairStateDeriv (u t) (v t)) t) :
      bolzaFunctionalEReal T f u v =
        ((∫⁻ t, (ftilde (pairStateDeriv (u t) (v t)) t).toENNReal ∂μ : ℝ≥0∞) : EReal) +
          (I_ℓ : EReal) := by
    rw [bolzaFunctionalEReal_def,
      erealIntervalIntegral_add_real_ae hT_nn
        (aemeasurable_comp_of_isBolzaMeasurable hmeas huv_aem) hℓ_int huv_lb]
    congr 1
    have hae : (fun t ↦ f (pairStateDeriv (u t) (v t)) t - (ℓ t : EReal)) =ᵐ[μ]
        (fun t ↦ ftilde (pairStateDeriv (u t) (v t)) t) := by
      filter_upwards [hmem_Icc, huv_lb] with t htm hpos
      rw [hft_eq _ t htm (by simpa using hu_bdd t htm) hpos]
    have heq_int :
        erealIntervalIntegral T (fun t ↦ f (pairStateDeriv (u t) (v t)) t - (ℓ t : EReal)) =
          erealIntervalIntegral T (fun t ↦ ftilde (pairStateDeriv (u t) (v t)) t) := by
      refine le_antisymm
        (erealIntervalIntegral_mono_ae hae.le ?_) (erealIntervalIntegral_mono_ae hae.symm.le ?_)
      · have hneg :
            ∀ᵐ t ∂μ, (- (f (pairStateDeriv (u t) (v t)) t - (ℓ t : EReal))).toENNReal = 0 := by
          filter_upwards [huv_lb] with t ht
          exact EReal.toENNReal_eq_zero_iff.mpr (EReal.neg_le_zero.mpr
            ((EReal.sub_nonneg (Or.inr (EReal.coe_ne_top _))
              (Or.inr (EReal.coe_ne_bot _))).mpr ht))
        rw [lintegral_congr_ae hneg, lintegral_zero]
        exact ENNReal.zero_ne_top
      · have hneg : ∀ t, (-ftilde (pairStateDeriv (u t) (v t)) t).toENNReal = 0 := fun t ↦
          EReal.toENNReal_eq_zero_iff.mpr (EReal.neg_le_zero.mpr (hft_nn _ t))
        simp [hneg]
    rw [heq_int, erealIntervalIntegral_eq_coe_lintegral_of_nonneg (fun t ↦ hft_nn _ t)]
  rw [hsplit_traj x_bar z_bar hpair_bar_aem hxb_bdd hbar_lb]
  simp_rw [fun k ↦ hsplit_traj (x' k) (z' k) (hpair_seq_aem k) (hx'_bdd k) (hseq_lb k)]
  have hcancel (u : EReal) : (u + (I_ℓ : EReal)) + ((-I_ℓ : ℝ) : EReal) = u := by
    rcases eq_or_lt_of_le (le_top : u ≤ ⊤) with rfl | hlt_top
    · simp
    · rcases eq_or_lt_of_le (bot_le : ⊥ ≤ u) with rfl | hgt_bot
      · simp
      · lift u to ℝ using ⟨hlt_top.ne, hgt_bot.ne'⟩ with r
        rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]
        ring
  have hsub_eq (u : EReal) : u - (I_ℓ : EReal) = u + ((-I_ℓ : ℝ) : EReal) := by
    rcases eq_or_lt_of_le (le_top : u ≤ ⊤) with rfl | hlt_top
    · simp
    · rcases eq_or_lt_of_le (bot_le : ⊥ ≤ u) with rfl | hgt_bot
      · simp
      · lift u to ℝ using ⟨hlt_top.ne, hgt_bot.ne'⟩ with r
        rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]
        ring
  let addIso : EReal ≃o EReal :=
    { toFun := fun u ↦ u + (I_ℓ : EReal)
      invFun := fun u ↦ u - (I_ℓ : EReal)
      left_inv := fun u ↦ by
        change (u + (I_ℓ : EReal)) - (I_ℓ : EReal) = u
        rw [hsub_eq]
        exact hcancel u
      right_inv := fun _ ↦ EReal.sub_add_cancel
      map_rel_iff' := by
        intro a b
        refine ⟨fun h ↦ ?_, fun h ↦ add_le_add_left h (I_ℓ : EReal)⟩
        have h' := add_le_add_left h ((-I_ℓ : ℝ) : EReal)
        change (a + (I_ℓ : EReal)) + ((-I_ℓ : ℝ) : EReal) ≤
          (b + (I_ℓ : EReal)) + ((-I_ℓ : ℝ) : EReal) at h'
        rwa [hcancel a, hcancel b] at h' }
  have hliminf_add :
      Filter.liminf (fun k ↦
        ((∫⁻ t, (ftilde (pairStateDeriv (x' k t) (z' k t)) t).toENNReal ∂μ : ℝ≥0∞) : EReal) +
          (I_ℓ : EReal)) atTop =
      (Filter.liminf (fun k ↦
        ((∫⁻ t, (ftilde (pairStateDeriv (x' k t) (z' k t)) t).toENNReal ∂μ : ℝ≥0∞) : EReal))
          atTop) +
        (I_ℓ : EReal) :=
    (OrderIso.liminf_apply addIso).symm
  rw [hliminf_add]
  refine add_le_add_left ?_ (I_ℓ : EReal)
  set aSeq : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ t, (ftilde (pairStateDeriv (x' k t) (z' k t)) t).toENNReal ∂μ
  set L_inf : ℝ≥0∞ := Filter.liminf aSeq atTop
  suffices hgoal : ∫⁻ t, (ftilde (pairStateDeriv (x_bar t) (z_bar t)) t).toENNReal ∂μ ≤ L_inf by
    have hlim_coe : ((L_inf : ℝ≥0∞) : EReal) ≤
        Filter.liminf (fun k ↦ ((aSeq k : ℝ≥0∞) : EReal)) atTop := by
      rw [Filter.le_liminf_iff']
      intro b hb
      rcases eq_or_lt_of_le (bot_le : ⊥ ≤ b) with hbot_b | hgt_b
      · rw [← hbot_b]
        exact Filter.Eventually.of_forall fun _ ↦ bot_le
      · have hne_top : b ≠ ⊤ := ne_of_lt (hb.trans_le le_top)
        revert hb
        lift b to ℝ using ⟨hne_top, hgt_b.ne'⟩ with br
        intro hb
        rcases lt_or_ge br 0 with hbr_neg | hbr0
        · have h0 : ((br : ℝ) : EReal) < ((0 : ℝ≥0∞) : EReal) :=
            (EReal.coe_lt_coe_iff.mpr hbr_neg).trans_eq EReal.coe_zero.symm
          exact Filter.Eventually.of_forall fun _ ↦
            (h0.trans_le (EReal.coe_ennreal_le_coe_ennreal_iff.mpr zero_le)).le
        · have hb_lt : ENNReal.ofReal br < L_inf := by
            rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hbr0]
            exact hb
          filter_upwards [Filter.eventually_lt_of_lt_liminf hb_lt] with k hk
          rw [← max_eq_left hbr0, ← EReal.coe_ennreal_ofReal]
          exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hk.le
    exact (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hgoal).trans hlim_coe
  -- Step 3: Prove `∫⁻ t, (ftilde (pairStateDeriv (x_bar t) (z_bar t)) t).toENNReal ∂μ ≤ L_inf`
  obtain ⟨φ, hφ_lim, hφ_top⟩ := exists_seq_tendsto_liminf (u := aSeq) (f := atTop)
  let x'' : ℕ → ℝ → Eucl n := fun r ↦ x' (φ r)
  let z'' : ℕ → ℝ → Eucl n := fun r ↦ z' (φ r)
  have hx''_unif : TendstoUniformlyOn x'' x_bar atTop (Set.Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff] at hx'_unif ⊢
    exact fun ε hε ↦ hφ_top.eventually (hx'_unif ε hε)
  have hz''_weak : ∀ i : Fin n,
      TendstoWeaklyL1On (fun r t ↦ WithLp.ofLp (z'' r t) i)
        (fun t ↦ WithLp.ofLp (z_bar t) i) 0 T :=
    fun i ↦ (hz'_weak i).comp hφ_top
  have hz''_int : ∀ r, Integrable (z'' r) μ := fun r ↦ hz'_int (φ r)
  have hweak_lp := tendsto_toWeakSpace_lp_eucl hz''_weak hz''_int hzbar_int
  obtain ⟨s, w, hw0, hw1, hmazur⟩ := TauCeti.exists_tendsto_sum_smul_of_tendsto_weak hweak_lp
  let y_tilde : ℕ → ℝ → Eucl n := fun r t ↦ ∑ i ∈ s r, w r i • z'' (r + i) t
  have hy_tilde_int : ∀ r, Integrable (y_tilde r) μ := by
    intro r
    dsimp only [y_tilde]
    induction s r using Finset.induction_on with
    | empty => simp
    | @insert a S_fin ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((hz''_int (r + a)).smul (w r a)).add ih
  have hy_tilde_toLp : ∀ r, (memLp_one_iff_integrable.2 (hy_tilde_int r)).toLp (y_tilde r) =
      ∑ i ∈ s r, w r i • (memLp_one_iff_integrable.2 (hz''_int (r + i))).toLp (z'' (r + i)) := by
    intro r
    refine Lp.ext ?_
    have hsum_fn :
        ((∑ i ∈ s r, w r i • (memLp_one_iff_integrable.2 (hz''_int (r + i))).toLp (z'' (r + i)) :
          Lp (Eucl n) 1 μ) : ℝ → Eucl n) =ᵐ[μ]
        ∑ i ∈ s r, (w r i • (memLp_one_iff_integrable.2 (hz''_int (r + i))).toLp (z'' (r + i)) :
          Lp (Eucl n) 1 μ) :=
      Lp.coeFn_finsetSum (s r) _
    have hsmul_fn (i : ℕ) :
        ((w r i • (memLp_one_iff_integrable.2 (hz''_int (r + i))).toLp (z'' (r + i)) :
          Lp (Eucl n) 1 μ) : ℝ → Eucl n) =ᵐ[μ]
        fun t ↦ w r i • z'' (r + i) t := by
      filter_upwards [Lp.coeFn_smul (w r i)
        ((memLp_one_iff_integrable.2 (hz''_int (r + i))).toLp (z'' (r + i))),
        (memLp_one_iff_integrable.2 (hz''_int (r + i))).coeFn_toLp] with t ht1 ht2
      simp [ht1, ht2]
    have hall : ∀ᵐ t ∂μ, ∀ i ∈ s r,
        ((w r i • (memLp_one_iff_integrable.2 (hz''_int (r + i))).toLp (z'' (r + i)) :
          Lp (Eucl n) 1 μ) : ℝ → Eucl n) t = w r i • z'' (r + i) t :=
      (ae_ball_iff (s r).countable_toSet).mpr fun i _ ↦ hsmul_fn i
    filter_upwards [(memLp_one_iff_integrable.2 (hy_tilde_int r)).coeFn_toLp, hsum_fn, hall] with
      t hty htsum hti
    rw [hty, htsum, Finset.sum_apply]
    dsimp only [y_tilde]
    exact Finset.sum_congr rfl fun i hi ↦ (hti i hi).symm
  have hmazur' : Tendsto (fun r ↦ (memLp_one_iff_integrable.2 (hy_tilde_int r)).toLp (y_tilde r))
      atTop (𝓝 ((memLp_one_iff_integrable.2 hzbar_int).toLp z_bar)) := by
    simpa only [hy_tilde_toLp] using hmazur
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hmazur').exists_seq_tendsto_ae
  have hy_tilde_ae : ∀ᵐ t ∂μ, Tendsto (fun r ↦ y_tilde (ψ r) t) atTop (𝓝 (z_bar t)) := by
    have hae_seq : ∀ᵐ t ∂μ, ∀ r,
        ((memLp_one_iff_integrable.2 (hy_tilde_int (ψ r))).toLp (y_tilde (ψ r)) : ℝ → Eucl n) t =
          y_tilde (ψ r) t :=
      ae_all_iff.mpr fun r ↦ (memLp_one_iff_integrable.2 (hy_tilde_int (ψ r))).coeFn_toLp
    filter_upwards [hψ_ae, hae_seq, (memLp_one_iff_integrable.2 hzbar_int).coeFn_toLp] with
      t hlim hseq hbar
    simpa only [hseq, hbar] using hlim
  have hg_comp_aem (m : ℕ) {u : ℝ → Eucl n} (hu : AEStronglyMeasurable u μ) :
      AEMeasurable (fun t ↦ (ioffeGApprox M_x x_bar ftilde m (u t) t).toENNReal) μ := by
    refine measurable_id.ereal_toENNReal.comp_aemeasurable (AEMeasurable.iSup fun k ↦ ?_)
    have hlin : AEMeasurable
        (fun t ↦ ((⟪denseSeqWithZero n k, u t⟫_ℝ : ℝ) : EReal)) μ :=
      (continuous_coe_real_ereal.comp
        (continuous_inner.comp (continuous_const.prodMk continuous_id))).measurable
        |>.comp_aemeasurable hu.aemeasurable
    have hh_null : NullMeasurable
        (fun t : ℝ ↦ ioffeHApprox M_x x_bar ftilde m (denseSeqWithZero n k) t) μ :=
      measurable_ioffeHApprox (M_x := M_x) hx_cont hft_meas m (denseSeqWithZero n k)
    have hh : AEMeasurable
        (fun t ↦ ioffeHApprox M_x x_bar ftilde m (denseSeqWithZero n k) t) μ :=
      hh_null.aemeasurable
    exact hlin.sub hh
  have hft_comp_aem : ∀ k,
      AEMeasurable (fun t ↦ (ftilde (pairStateDeriv (x' k t) (z' k t)) t).toENNReal) μ := by
    intro k
    refine measurable_id.ereal_toENNReal.comp_aemeasurable ?_
    have hae : (fun t ↦ ftilde (pairStateDeriv (x' k t) (z' k t)) t) =ᵐ[μ]
        (fun t ↦ f (pairStateDeriv (x' k t) (z' k t)) t - (ℓ t : EReal)) := by
      filter_upwards [hmem_Icc, hseq_lb k] with t htm hpos
      rw [hft_eq _ t htm (by simpa using hx'_bdd k t htm) hpos]
    have hℓ_ion : IntegrableOn ℓ (Set.Icc 0 T) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT_nn).mp hℓ_int).congr_set_ae
        Ioc_ae_eq_Icc.symm
    exact ((aemeasurable_comp_of_isBolzaMeasurable hmeas (hpair_seq_aem k)).sub
      (measurable_coe_real_ereal.comp_aemeasurable
        hℓ_ion.aestronglyMeasurable.aemeasurable)).congr hae.symm
  have hgt_toENNReal {x : EReal} {r : ℝ≥0∞} (hx0 : 0 ≤ x) :
      r < x.toENNReal ↔ ((r : ℝ≥0∞) : EReal) < x := by
    rcases eq_or_lt_of_le (le_top : x ≤ ⊤) with rfl | hlt_top
    · rw [EReal.toENNReal_top]
      refine ⟨fun hr ↦ ?_, fun h ↦ ?_⟩
      · rw [← ENNReal.ofReal_toReal hr.ne, EReal.coe_ennreal_ofReal,
          max_eq_left ENNReal.toReal_nonneg]
        exact EReal.coe_lt_top _
      · by_contra htop
        push Not at htop
        rw [top_le_iff.mp htop, EReal.coe_ennreal_top] at h
        exact lt_irrefl ⊤ h
    · have hne_bot : x ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hx0)
      lift x to ℝ using ⟨hlt_top.ne, hne_bot⟩ with v
      rw [EReal.real_coe_toENNReal]
      refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
      · have hr_ne_top : r ≠ ⊤ := (hr.trans_le le_top).ne
        rw [← EReal.coe_ennreal_toReal hr_ne_top, EReal.coe_lt_coe_iff]
        exact (ENNReal.lt_ofReal_iff_toReal_lt hr_ne_top).mp hr
      · have hr_ne_top : r ≠ ⊤ :=
          ne_of_lt (EReal.coe_ennreal_lt_coe_ennreal_iff.mp (hr.trans (EReal.coe_lt_top v)))
        rw [← EReal.coe_ennreal_toReal hr_ne_top, EReal.coe_lt_coe_iff] at hr
        exact (ENNReal.lt_ofReal_iff_toReal_lt hr_ne_top).mpr hr
  -- Fixed-`m` Fatou + convexity inequality
  have hm_bound (m : ℕ) :
      ∫⁻ t, (ioffeGApprox M_x x_bar ftilde m (z_bar t) t).toENNReal ∂μ ≤ L_inf := by
    have hfatou_pt : ∀ᵐ t ∂μ,
        (ioffeGApprox M_x x_bar ftilde m (z_bar t) t).toENNReal ≤
          Filter.liminf (fun r ↦ (ioffeGApprox M_x x_bar ftilde m (y_tilde (ψ r) t) t).toENNReal)
            atTop := by
      filter_upwards [hy_tilde_ae] with t ht_lim
      have hlsc_enn : LowerSemicontinuous
          (fun y : Eucl n ↦ (ioffeGApprox M_x x_bar ftilde m y t).toENNReal) := by
        intro y r hr
        have hr_bot := (hgt_toENNReal (ioffeGApprox_nonneg hft_nn m y t)).mp hr
        refine Filter.mem_of_superset
          ((ioffeGApprox_lsc M_x x_bar ftilde m t).isOpen_preimage ((r : ℝ≥0∞) : EReal)
            |>.mem_nhds hr_bot) fun z hz ↦ ?_
        simp only [mem_preimage, mem_Ioi] at hz ⊢
        exact (hgt_toENNReal (ioffeGApprox_nonneg hft_nn m z t)).mpr hz
      rw [Filter.le_liminf_iff']
      intro b hb
      exact (ht_lim.eventually ((hlsc_enn.isOpen_preimage b).mem_nhds hb)).mono fun _ h ↦
        le_of_lt h
    have hstep1 : ∫⁻ t, (ioffeGApprox M_x x_bar ftilde m (z_bar t) t).toENNReal ∂μ ≤
        Filter.liminf
          (fun r ↦ ∫⁻ t, (ioffeGApprox M_x x_bar ftilde m (y_tilde (ψ r) t) t).toENNReal ∂μ)
          atTop :=
      (lintegral_mono_ae hfatou_pt).trans
        (lintegral_liminf_le' fun r ↦ hg_comp_aem m (hy_tilde_int (ψ r)).aestronglyMeasurable)
    have hev_R₀ := Metric.tendstoUniformlyOn_iff.mp hx''_unif (1 / ((m : ℝ) + 1)) (by positivity)
    rw [Filter.eventually_atTop] at hev_R₀
    obtain ⟨R₀, hR₀⟩ := hev_R₀
    have hstep2 :
        Filter.liminf
          (fun r ↦ ∫⁻ t, (ioffeGApprox M_x x_bar ftilde m (y_tilde (ψ r) t) t).toENNReal ∂μ)
          atTop ≤ L_inf := by
      rw [Filter.liminf_le_iff']
      intro b hb
      rcases eq_or_lt_of_le (le_top : L_inf ≤ ⊤) with hL_top | hL_lt_top
      · rw [hL_top] at hb
        exact absurd hb (not_lt_of_ge le_top)
      · obtain ⟨c_enn, hL_lt_c, hc_lt_b⟩ := exists_between hb
        have hev_a : ∀ᶠ j in atTop, aSeq (φ j) < c_enn :=
          hφ_lim.eventually (Iio_mem_nhds hL_lt_c)
        rw [eventually_atTop] at hev_a
        obtain ⟨J₀, hJ₀⟩ := hev_a
        have hψ_top : Tendsto ψ atTop atTop := hψ_mono.tendsto_atTop
        have hev_r : ∀ᶠ r in atTop, max R₀ J₀ ≤ ψ r :=
          hψ_top.eventually (Filter.eventually_ge_atTop (max R₀ J₀))
        refine hev_r.frequently.mono fun r hr ↦ ?_
        have hr_R₀ : R₀ ≤ ψ r := (le_max_left R₀ J₀).trans hr
        have hr_J₀ : J₀ ≤ ψ r := (le_max_right R₀ J₀).trans hr
        have hcoe_mul_toENNReal {r : ℝ} {x : EReal} (hr : 0 ≤ r) (hx : 0 ≤ x) :
            (((r : ℝ) : EReal) * x).toENNReal = ENNReal.ofReal r * x.toENNReal := by
          rcases eq_or_lt_of_le (le_top : x ≤ ⊤) with rfl | hlt_top
          · rcases eq_or_lt_of_le hr with rfl | hr_pos
            · simp
            · rw [EReal.coe_mul_top_of_pos hr_pos, EReal.toENNReal_top,
                ENNReal.mul_top (ENNReal.ofReal_pos.mpr hr_pos).ne']
          · have hne_bot : x ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hx)
            lift x to ℝ using ⟨hlt_top.ne, hne_bot⟩ with v
            rw [← EReal.coe_mul, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal,
              ENNReal.ofReal_mul hr]
        have hconv_ae : ∀ᵐ t ∂μ,
            (ioffeGApprox M_x x_bar ftilde m (y_tilde (ψ r) t) t).toENNReal ≤
              ∑ i ∈ s (ψ r), ENNReal.ofReal (w (ψ r) i) *
                (ftilde (pairStateDeriv (x'' (ψ r + i) t) (z'' (ψ r + i) t)) t).toENNReal := by
          filter_upwards [hmem_Icc] with t htm
          have h1 := ereal_convex_sum_le (fun y ↦ ioffeGApprox_nonneg hft_nn m y t)
            (ioffeGApprox_convex M_x x_bar ftilde m t) (s (ψ r)) (w (ψ r))
            (fun i ↦ z'' (ψ r + i) t) (hw0 (ψ r)) (hw1 (ψ r))
          have h2 : ∑ i ∈ s (ψ r), ((w (ψ r) i : ℝ) : EReal) *
              ioffeGApprox M_x x_bar ftilde m (z'' (ψ r + i) t) t ≤
              ∑ i ∈ s (ψ r), ((w (ψ r) i : ℝ) : EReal) *
                ftilde (pairStateDeriv (x'' (ψ r + i) t) (z'' (ψ r + i) t)) t := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hwi : 0 ≤ w (ψ r) i := hw0 (ψ r) i hi
            have hd : dist (x_bar t) (x'' (ψ r + i) t) < 1 / ((m : ℝ) + 1) :=
              hR₀ (ψ r + i) (hr_R₀.trans (Nat.le_add_right (ψ r) i)) t htm
            rw [dist_comm, dist_eq_norm] at hd
            have hg_le := ioffeGApprox_le_ftilde hft_nn m (y := z'' (ψ r + i) t) hd.le
              (hx'_bdd (φ (ψ r + i)) t htm)
            exact mul_le_mul_of_nonneg_left hg_le (EReal.coe_nonneg.mpr hwi)
          refine (EReal.toENNReal_le_toENNReal (h1.trans h2)).trans_eq ?_
          have hw0_r : ∀ i ∈ s (ψ r), 0 ≤ w (ψ r) i := hw0 (ψ r)
          revert hw0_r
          induction s (ψ r) using Finset.induction_on with
          | empty => intro _; simp
          | @insert a S_fin ha ih =>
            intro hw0_ins
            have hwa : 0 ≤ w (ψ r) a := hw0_ins a (Finset.mem_insert_self a S_fin)
            have hwS : ∀ i ∈ S_fin, 0 ≤ w (ψ r) i :=
              fun i hi ↦ hw0_ins i (Finset.mem_insert_of_mem hi)
            rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.toENNReal_add, ih hwS]
            · congr 1
              exact hcoe_mul_toENNReal hwa (hft_nn _ t)
            · exact EReal.mul_nonneg (EReal.coe_nonneg.mpr hwa) (hft_nn _ t)
            · refine Finset.sum_nonneg fun i hi ↦ ?_
              exact EReal.mul_nonneg (EReal.coe_nonneg.mpr (hwS i hi)) (hft_nn _ t)
        have hlint_le :
            ∫⁻ t, (ioffeGApprox M_x x_bar ftilde m (y_tilde (ψ r) t) t).toENNReal ∂μ ≤
              ∑ i ∈ s (ψ r), ENNReal.ofReal (w (ψ r) i) * aSeq (φ (ψ r + i)) := by
          refine (lintegral_mono_ae hconv_ae).trans ?_
          have hlint_sum :
              ∫⁻ t, ∑ i ∈ s (ψ r), ENNReal.ofReal (w (ψ r) i) *
                (ftilde (pairStateDeriv (x'' (ψ r + i) t) (z'' (ψ r + i) t)) t).toENNReal ∂μ =
              ∑ i ∈ s (ψ r), ∫⁻ t, ENNReal.ofReal (w (ψ r) i) *
                (ftilde (pairStateDeriv (x'' (ψ r + i) t) (z'' (ψ r + i) t)) t).toENNReal ∂μ := by
            induction s (ψ r) using Finset.induction_on with
            | empty => simp
            | @insert a S_fin ha ih =>
              simp_rw [Finset.sum_insert ha]
              rw [lintegral_add_left' ((hft_comp_aem (φ (ψ r + a))).const_mul _) _, ih]
          rw [hlint_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have hsum_le : ∑ i ∈ s (ψ r), ENNReal.ofReal (w (ψ r) i) * aSeq (φ (ψ r + i)) ≤ c_enn := by
          calc
            ∑ i ∈ s (ψ r), ENNReal.ofReal (w (ψ r) i) * aSeq (φ (ψ r + i))
                ≤ ∑ i ∈ s (ψ r), ENNReal.ofReal (w (ψ r) i) * c_enn := by
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  exact mul_le_mul_of_nonneg_left
                    (hJ₀ (ψ r + i) (hr_J₀.trans (Nat.le_add_right (ψ r) i))).le zero_le
            _ = (∑ i ∈ s (ψ r), ENNReal.ofReal (w (ψ r) i)) * c_enn :=
                  (Finset.sum_mul _ _ _).symm
            _ = ENNReal.ofReal (∑ i ∈ s (ψ r), w (ψ r) i) * c_enn := by
                  rw [ENNReal.ofReal_sum_of_nonneg (hw0 (ψ r))]
            _ = c_enn := by rw [hw1 (ψ r), ENNReal.ofReal_one, one_mul]
        exact ((hlint_le.trans hsum_le).trans_lt hc_lt_b).le
    exact hstep1.trans hstep2
  -- Step 4: Monotone Convergence as `m → ∞`
  have hcoerc_ae : ∀ᵐ t ∂μ, ∀ R : ℕ, ∃ C : ℝ, ∀ x y : Eucl n, ‖x‖ ≤ M_x →
      (((R : ℝ) * ‖y‖ - C : ℝ) : EReal) ≤ f (pairStateDeriv x y) t := by
    rw [ae_all_iff]
    intro R
    obtain ⟨C_R, _, hCR_ae⟩ := hcoerc M_x ((R : ℝ) + 1) hMx_nn (by positivity)
    filter_upwards [hCR_ae] with t ht
    refine ⟨C_R t, fun x y hxM ↦ ?_⟩
    have h1 : (R : ℝ) * ‖y‖ - C_R t ≤ ((R : ℝ) + 1) * ‖y‖ - C_R t := by
      nlinarith [norm_nonneg y]
    exact (EReal.coe_le_coe_iff.mpr h1).trans (ht x y hxM)
  have hiSup_ae :
      (fun t ↦ ⨆ m : ℕ, (ioffeGApprox M_x x_bar ftilde m (z_bar t) t).toENNReal) =ᵐ[μ]
        (fun t ↦ (ftilde (pairStateDeriv (x_bar t) (z_bar t)) t).toENNReal) := by
    filter_upwards [hmem_Icc, hcoerc_ae, hℓ_lb] with t htm hct hℓt
    have heq := iSup_ioffeGApprox_eq hft_nn hft_eq htm (hxb_bdd t htm) hℓt (hbot t htm)
      (hlsc t htm) (hconv t htm (x_bar t)) hct (z_bar t)
    rw [← heq]
    refine le_antisymm (iSup_le fun m ↦ EReal.toENNReal_le_toENNReal
      (le_iSup (fun j ↦ ioffeGApprox M_x x_bar ftilde j (z_bar t) t) m)) ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hr_gt, hr_lt⟩ := exists_between hlt
    have hsup_nn : 0 ≤ ⨆ m : ℕ, ioffeGApprox M_x x_bar ftilde m (z_bar t) t :=
      (ioffeGApprox_nonneg hft_nn 0 (z_bar t) t).trans
        (le_iSup (fun m ↦ ioffeGApprox M_x x_bar ftilde m (z_bar t) t) 0)
    obtain ⟨m, hm⟩ := lt_iSup_iff.mp ((hgt_toENNReal hsup_nn).mp hr_lt)
    have hm_enn := (hgt_toENNReal (ioffeGApprox_nonneg hft_nn m (z_bar t) t)).mpr hm
    exact not_le_of_gt (hm_enn.trans_le (le_iSup (fun j ↦
      (ioffeGApprox M_x x_bar ftilde j (z_bar t) t).toENNReal) m)) hr_gt.le
  rw [← lintegral_congr_ae hiSup_ae,
    lintegral_iSup' (fun m ↦ hg_comp_aem m hzbar_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t m₁ m₂ hm ↦
        EReal.toENNReal_le_toENNReal (ioffeGApprox_monotone M_x x_bar ftilde (z_bar t) t hm))]
  exact iSup_le hm_bound

end Papers.arxiv_2205_01093
