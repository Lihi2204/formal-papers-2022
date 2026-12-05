module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jader E. Brasil, Elismar R. Oliveira,
   Rafael Rigão Souza, "Thermodynamic formalism for general iterated function systems with
   measures", arXiv:2211.04919, https://arxiv.org/abs/2211.04919. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Authors: Jader E. Brasil, Elismar R. Oliveira, Rafael Rigão Souza.
Title: "Thermodynamic formalism for general iterated function systems with measures",
arXiv:2211.04919 (arXiv:2211.04919v1), https://arxiv.org/abs/2211.04919.
Copyright © 2022 Jader E. Brasil, Elismar R. Oliveira, Rafael Rigão Souza.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties; see Section 5 (Disclaimer of Warranties and Limitation of
Liability) of CC BY 4.0. This Lean 4 module is an AI-generated formalization adapted from
the source preprint. No endorsement by the original authors is implied.
-/

public import Papers.arxiv_2211_04919.SpectralRadius
public import Papers.arxiv_2211_04919.VariableDiscounting
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Positive Eigenfunctions via Variable Discounting and Contractive Hölder Sufficiency

Existence of strictly positive continuous eigenfunctions of $B_q$ associated to the spectral radius
$\rho(B_q)$ (Theorem 2.6, lines 546–561) and unconditional verification for contractive IFS with
Hölder continuous log-densities, from Section 2 of Jader E. Brasil, Elismar R.
Oliveira, and Rafael Rigão Souza, *Thermodynamic formalism for general iterated function systems
with measures* (`arXiv:2211.04919v1`, https://arxiv.org/abs/2211.04919).

## Main declarations

- `IsUniformlyDeltaBounded`, `IsUniformlyDeltaDominated`: uniform oscillation and modulus bounds
  for discounted fixed-point families.
- `exists_pos_eigenfunction_ifsTransferOp`: existence of a strictly positive continuous
  eigenfunction $h$ with $B_q h = \rho(B_q) h$.
- `isUniformlyDeltaBounded_of_contractive_holder`,
  `isUniformlyDeltaDominated_of_contractive_holder`,
  `exists_pos_eigenfunction_of_contractive_holder`: unconditional sufficiency for contractive IFS
  with Hölder log-densities.

## Source correspondence

- `arXiv:2211.04919v1`, Section 2 (`\label{basics}`, lines 546–561): Theorem 2.6
  (`exists_pos_eigenfunction_ifsTransferOp`, `exists_pos_eigenfunction_of_contractive_holder`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2211_04919

/-! ### 4. Uniform $\delta$-Boundedness, Uniform $\delta$-Domination, and Eigenfunction Existence -/

section EigenfunctionExistence
variable {Θ X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]

omit [MeasurableSpace X] [BorelSpace X] in
/-- A potential $u \in C(X \times \Theta, \mathbb{R})$ is *uniformly $\delta$-bounded* for an
admissible discount sequence $(\delta_n)$ if the oscillations $|w_n(x) - w_n(y)|$ of its discounted
fixed points are uniformly bounded in $n \in \mathbb{N}$ and $x, y \in X$. -/
def IsUniformlyDeltaBounded {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) (u : C(X × Θ, ℝ))
    {δ : ℕ → ℝ → ℝ} (hδ : IsAdmissibleDiscountSeq δ) : Prop :=
  ∃ C ≥ 0, ∀ (n : ℕ) (x y : X),
    |discountedFixedPoint hτ μ u hδ n x - discountedFixedPoint hτ μ u hδ n y| ≤ C

omit [MeasurableSpace X] [BorelSpace X] in
theorem isUniformlyDeltaBounded_def {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) (u : C(X × Θ, ℝ))
    {δ : ℕ → ℝ → ℝ} (hδ : IsAdmissibleDiscountSeq δ) :
    IsUniformlyDeltaBounded hτ μ u hδ = ∃ C ≥ 0, ∀ (n : ℕ) (x y : X),
        |discountedFixedPoint hτ μ u hδ n x - discountedFixedPoint hτ μ u hδ n y| ≤ C := by rfl

omit [MeasurableSpace X] [BorelSpace X] in
/-- A potential $u \in C(X \times \Theta, \mathbb{R})$ is *uniformly $\delta$-dominated* for an
admissible discount sequence $(\delta_n)$ if there exist a modulus $\omega : \mathbb{R} \to
\mathbb{R}$ continuous at $0$ with $\omega(0) = 0$ and a radius $r > 0$ such that $|w_n(x) -
w_n(y)| \le \omega(d(x, y))$ whenever $d(x, y) < r$. -/
def IsUniformlyDeltaDominated {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) (u : C(X × Θ, ℝ))
    {δ : ℕ → ℝ → ℝ} (hδ : IsAdmissibleDiscountSeq δ) : Prop :=
  ∃ ω : ℝ → ℝ, ContinuousAt ω 0 ∧ ω 0 = 0 ∧ ∃ r > 0, ∀ (n : ℕ) (x y : X), dist x y < r →
      |discountedFixedPoint hτ μ u hδ n x - discountedFixedPoint hτ μ u hδ n y| ≤ ω (dist x y)

omit [MeasurableSpace X] [BorelSpace X] in
theorem isUniformlyDeltaDominated_def {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) (u : C(X × Θ, ℝ))
    {δ : ℕ → ℝ → ℝ} (hδ : IsAdmissibleDiscountSeq δ) : IsUniformlyDeltaDominated hτ μ u hδ =
      (∃ ω : ℝ → ℝ, ContinuousAt ω 0 ∧ ω 0 = 0 ∧ ∃ r > 0, ∀ (n : ℕ) (x y : X), dist x y < r →
          |discountedFixedPoint hτ μ u hδ n x - discountedFixedPoint hτ μ u hδ n y| ≤
            ω (dist x y)) := by rfl

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] in
private lemma tendsto_shift_uniform_on_Icc {δ : ℕ → ℝ → ℝ} (hδ : IsAdmissibleDiscountSeq δ)
    {M : ℕ → ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hM_lim : Tendsto (fun k : ℕ ↦ M (φ k)) atTop atTop) {C : ℝ} (_hC : 0 ≤ C) :
    ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ a ∈ Set.Icc (-C) 0,
      |(δ (φ k) (M (φ k) + a) - δ (φ k) (M (φ k))) - a| < ε := by
  intro ε hε
  let η : ℝ := ε / 3
  have hη : 0 < η := by positivity
  obtain ⟨t_fin, ht_sub, ht_fin, hcover⟩ :=
    Metric.finite_approx_of_totallyBounded (isCompact_Icc (a := (0 : ℝ)) (b := C)).totallyBounded
      η hη
  have hfin_ev : ∀ b ∈ t_fin, ∀ᶠ k : ℕ in atTop,
      ∀ t > 0, |(δ (φ k) (t + b) - δ (φ k) t) - b| < η := by
    intro b hb; rcases (ht_sub hb).1.eq_or_lt with rfl | hb_pos
    · exact Eventually.of_forall fun _ _ _ ↦ by simpa using hη
    · have hunif := (Metric.tendstoUniformlyOn_iff.mp (hδ.tendstoUniformlyOn_diff hb_pos)) η hη
      exact (hφ.tendsto_atTop.eventually hunif).mono fun k hk t ht ↦ by
        have hkt := hk t ht; rwa [Real.dist_eq, abs_sub_comm] at hkt
  filter_upwards [(Filter.eventually_all_finite ht_fin).mpr hfin_ev,
    hM_lim.eventually (Filter.eventually_gt_atTop (C + 1))] with k hk hMk a ha
  have hmem_neg : -a ∈ Set.Icc (0 : ℝ) C := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  obtain ⟨b, hb_mem, hdist⟩ := Set.mem_iUnion₂.mp (hcover hmem_neg)
  have hb_close : |(-a) - b| < η := by simpa [Metric.mem_ball, Real.dist_eq] using hdist
  have ht_pos : 0 < M (φ k) - b := by linarith [(ht_sub hb_mem).2]
  have hb_step := hk b hb_mem (M (φ k) - b) ht_pos
  rw [sub_add_cancel] at hb_step
  have hlip : |δ (φ k) (M (φ k) + a) - δ (φ k) (M (φ k) - b)| ≤ |a + b| := by
    refine (lipschitz_one_of_contractionModulus (fun _ ht ↦ hδ.bddAbove_increments (φ k) ht)
      (hδ.contractionModulus_isVariableDiscountFun (φ k)) (by linarith [ha.1]) ht_pos.le).trans ?_
    ring_nf; exact le_rfl
  have hab_lt : |a + b| < η := by
    have : a + b = -((-a) - b) := by ring
    rwa [this, abs_neg]
  let A₁ : ℝ := δ (φ k) (M (φ k) + a) - δ (φ k) (M (φ k) - b)
  let A₂ : ℝ := (δ (φ k) (M (φ k)) - δ (φ k) (M (φ k) - b)) - b
  have hdecomp : (δ (φ k) (M (φ k) + a) - δ (φ k) (M (φ k))) - a = A₁ - A₂ - (a + b) := by
    dsimp [A₁, A₂]; ring
  calc
    |(δ (φ k) (M (φ k) + a) - δ (φ k) (M (φ k))) - a| = |A₁ - A₂ - (a + b)| := by rw [hdecomp]
    _ ≤ |A₁| + |A₂| + |a + b| := (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ < η + η + η := add_lt_add (add_lt_add (hlip.trans_lt hab_lt) hb_step) hab_lt
    _ = ε := by simp [η]; ring

omit [MeasurableSpace X] [BorelSpace X] in
private lemma exists_eigenvalue_unbounded_case {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) (u : C(X × Θ, ℝ))
    {δ : ℕ → ℝ → ℝ} (hδ : IsAdmissibleDiscountSeq δ) {xm : ℕ → X} (hxm : ∀ (n : ℕ) (y : X),
      discountedFixedPoint hτ μ u hδ n y ≤ discountedFixedPoint hτ μ u hδ n (xm n))
    {C : ℝ} (hC_nn : 0 ≤ C) (hz_mem : ∀ (n : ℕ) (x : X),
      discountedFixedPoint hτ μ u hδ n x - discountedFixedPoint hτ μ u hδ n (xm n) ∈
        Set.Icc (-C) 0)
    {ψ : ℕ → ℕ} (hψ_mono : StrictMono ψ) {z_lim : C(X, ℝ)}
    (hz_lim : Tendsto (fun k : ℕ ↦ discountedFixedPoint hτ μ u hδ (ψ k) -
      ContinuousMap.const X (discountedFixedPoint hτ μ u hδ (ψ k) (xm (ψ k)))) atTop (𝓝 z_lim))
    (hM_unbdd : Tendsto (fun k : ℕ ↦ discountedFixedPoint hτ μ u hδ (ψ k) (xm (ψ k)))
      atTop atTop) :
    ∃ c : ℝ, ∀ x : X, Real.exp c * Real.exp (z_lim x) =
      ∫ θ, Real.exp (u (x, θ) + z_lim (τ θ x)) ∂(μ : Measure Θ) := by
  let w : ℕ → C(X, ℝ) := fun n ↦ discountedFixedPoint hτ μ u hδ n
  let M : ℕ → ℝ := fun n ↦ w n (xm n)
  let z : ℕ → C(X, ℝ) := fun n ↦ w n - ContinuousMap.const X (M n)
  have hM_nn : ∀ n : ℕ, 0 ≤ M n := fun n ↦ discountedFixedPoint_nonneg hτ μ u hδ n (xm n)
  have hc_seq : ∀ k : ℕ, M (ψ k) - δ (ψ k) (M (ψ k)) ∈ Set.Icc (0 : ℝ) (2 * ‖u‖) := by
    intro k; refine ⟨sub_nonneg.mpr ((hδ.isVariableDiscountFun (ψ k)).le_self (hM_nn (ψ k))), ?_⟩
    have hexp := exp_discountedFixedPoint_eq hτ μ u hδ (ψ k) (xm (ψ k))
    have hint := integrable_exp_discounted hτ μ (nonnegShiftPotential u)
      (fun _ ht ↦ hδ.bddAbove_increments (ψ k) ht)
      (hδ.contractionModulus_isVariableDiscountFun (ψ k))
      (discountedFixedPoint_nonneg hτ μ u hδ (ψ k)) (xm (ψ k))
    simp only [nonnegShiftPotential_apply] at hint
    have hupp : Real.exp (M (ψ k)) ≤ Real.exp (2 * ‖u‖ + δ (ψ k) (M (ψ k))) := by
      calc
        Real.exp (M (ψ k))
          = ∫ θ, Real.exp (u (xm (ψ k), θ) + ‖u‖ + δ (ψ k) (w (ψ k) (τ θ (xm (ψ k)))))
              ∂(μ : Measure Θ) := hexp
        _ ≤ ∫ _, Real.exp (2 * ‖u‖ + δ (ψ k) (M (ψ k))) ∂(μ : Measure Θ) :=
            integral_mono hint (integrable_const _) fun θ ↦ Real.exp_le_exp.mpr (by
              have hu_le := u.apply_le_norm (xm (ψ k), θ)
              have hδ_le : δ (ψ k) (w (ψ k) (τ θ (xm (ψ k)))) ≤ δ (ψ k) (M (ψ k)) :=
                (hδ.isVariableDiscountFun (ψ k)).monotoneOn
                  (discountedFixedPoint_nonneg hτ μ u hδ (ψ k) (τ θ (xm (ψ k))))
                  (hM_nn (ψ k)) (hxm (ψ k) (τ θ (xm (ψ k))))
              linarith)
        _ = Real.exp (2 * ‖u‖ + δ (ψ k) (M (ψ k))) := by simp
    linarith [Real.exp_le_exp.mp hupp]
  obtain ⟨c_bar, _, α, hα_mono, hc_lim⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * ‖u‖)).tendsto_subseq hc_seq
  let φ : ℕ → ℕ := ψ ∘ α
  have hφ_mono : StrictMono φ := hψ_mono.comp hα_mono
  have hM_φ : Tendsto (fun j : ℕ ↦ M (φ j)) atTop atTop := hM_unbdd.comp hα_mono.tendsto_atTop
  have hz_φ : Tendsto (fun j : ℕ ↦ z (φ j)) atTop (𝓝 z_lim) := hz_lim.comp hα_mono.tendsto_atTop
  refine ⟨c_bar - ‖u‖, fun x ↦ ?_⟩
  have h_lhs : Tendsto (fun j : ℕ ↦
      Real.exp ((M (φ j) - δ (φ j) (M (φ j))) - ‖u‖ + z (φ j) x)) atTop
      (𝓝 (Real.exp (c_bar - ‖u‖) * Real.exp (z_lim x))) := by
    rw [← Real.exp_add]; exact (Real.continuous_exp.tendsto _).comp
      ((hc_lim.sub tendsto_const_nhds).add (((continuous_eval_const x).tendsto _).comp hz_φ))
  have h_rhs : Tendsto (fun j : ℕ ↦ ∫ θ,
      Real.exp (u (x, θ) + (δ (φ j) (M (φ j) + z (φ j) (τ θ x)) - δ (φ j) (M (φ j))))
      ∂(μ : Measure Θ)) atTop
      (𝓝 (∫ θ, Real.exp (u (x, θ) + z_lim (τ θ x)) ∂(μ : Measure Θ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ : Θ ↦ Real.exp (‖u‖ + ‖z_lim‖ + 1)) ?_ (integrable_const _) ?_ ?_
    · intro j; have hδc : Continuous (fun θ : Θ ↦ δ (φ j) (M (φ j) + z (φ j) (τ θ x))) := by
        have heq : (fun θ : Θ ↦ δ (φ j) (M (φ j) + z (φ j) (τ θ x))) =
            fun θ ↦ δ (φ j) (w (φ j) (τ θ x)) := by ext θ; simp [z]
        rw [heq]; exact continuous_discount_comp (fun _ ht ↦ hδ.bddAbove_increments (φ j) ht)
          (hδ.contractionModulus_isVariableDiscountFun (φ j))
          ((w (φ j)).continuous.comp (hτ.continuous_eval x))
          (fun θ ↦ discountedFixedPoint_nonneg hτ μ u hδ (φ j) (τ θ x))
      exact (Real.continuous_exp.comp
        ((u.continuous.comp (continuous_const.prodMk continuous_id)).add
          (hδc.sub continuous_const))).aestronglyMeasurable
    · intro j; refine Eventually.of_forall fun θ ↦ ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; refine Real.exp_le_exp.mpr ?_
      have hδ_nonpos : δ (φ j) (M (φ j) + z (φ j) (τ θ x)) - δ (φ j) (M (φ j)) ≤ 0 := by
        have hwz : M (φ j) + z (φ j) (τ θ x) = w (φ j) (τ θ x) := by simp [z]
        rw [hwz, sub_nonpos]; exact (hδ.isVariableDiscountFun (φ j)).monotoneOn
          (discountedFixedPoint_nonneg hτ μ u hδ (φ j) (τ θ x))
          (hM_nn (φ j)) (hxm (φ j) (τ θ x))
      linarith [u.apply_le_norm (x, θ), norm_nonneg z_lim]
    · refine Eventually.of_forall fun θ ↦ ?_
      refine (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.add ?_)
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [tendsto_shift_uniform_on_Icc hδ hφ_mono hM_φ hC_nn (ε / 2) (half_pos hε),
        (Metric.tendsto_nhds.mp hz_φ) (ε / 2) (half_pos hε)] with j hj_s hj_z
      rw [Real.dist_eq]
      have h1 := hj_s (z (φ j) (τ θ x)) (hz_mem (φ j) (τ θ x))
      have h2 : |z (φ j) (τ θ x) - z_lim (τ θ x)| < ε / 2 :=
        (ContinuousMap.dist_apply_le_dist (τ θ x)).trans_lt hj_z
      calc
        |(δ (φ j) (M (φ j) + z (φ j) (τ θ x)) - δ (φ j) (M (φ j))) - z_lim (τ θ x)|
          ≤ |(δ (φ j) (M (φ j) + z (φ j) (τ θ x)) - δ (φ j) (M (φ j))) - z (φ j) (τ θ x)| +
              |z (φ j) (τ θ x) - z_lim (τ θ x)| := abs_sub_le _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add h1 h2
        _ = ε := add_halves ε
  refine tendsto_nhds_unique h_lhs (h_rhs.congr fun j ↦ ?_)
  have hexp_x := exp_discountedFixedPoint_eq hτ μ u hδ (φ j) x
  have hlhs_rw : (M (φ j) - δ (φ j) (M (φ j))) - ‖u‖ + z (φ j) x =
      w (φ j) x - (‖u‖ + δ (φ j) (M (φ j))) := by
    simp only [z, ContinuousMap.sub_apply, ContinuousMap.const_apply]; ring
  symm; rw [hlhs_rw, Real.exp_sub, div_eq_iff (Real.exp_pos _).ne', hexp_x, mul_comm,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only; rw [← Real.exp_add]; congr 1
  have hwz : M (φ j) + z (φ j) (τ θ x) = w (φ j) (τ θ x) := by simp [z]
  rw [hwz]; ring

omit [MeasurableSpace X] [BorelSpace X] in
private lemma exists_eigenvalue_bounded_case {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) (u : C(X × Θ, ℝ))
    {δ : ℕ → ℝ → ℝ} (hδ : IsAdmissibleDiscountSeq δ)
    {xm : ℕ → X} {ψ : ℕ → ℕ} (hψ_mono : StrictMono ψ) {z_lim : C(X, ℝ)}
    (hz_lim : Tendsto (fun k : ℕ ↦ discountedFixedPoint hτ μ u hδ (ψ k) -
      ContinuousMap.const X (discountedFixedPoint hτ μ u hδ (ψ k) (xm (ψ k)))) atTop (𝓝 z_lim))
    (hM_bdd : ¬ Tendsto (fun k : ℕ ↦ discountedFixedPoint hτ μ u hδ (ψ k) (xm (ψ k)))
      atTop atTop) :
    ∃ c : ℝ, ∀ x : X, Real.exp c * Real.exp (z_lim x) =
      ∫ θ, Real.exp (u (x, θ) + z_lim (τ θ x)) ∂(μ : Measure Θ) := by
  let w : ℕ → C(X, ℝ) := fun n ↦ discountedFixedPoint hτ μ u hδ n
  let M : ℕ → ℝ := fun n ↦ w n (xm n)
  let z : ℕ → C(X, ℝ) := fun n ↦ w n - ContinuousMap.const X (M n)
  rw [Filter.tendsto_atTop_atTop] at hM_bdd; push Not at hM_bdd
  obtain ⟨B, hB⟩ := hM_bdd
  have hfreq : ∃ᶠ k : ℕ in atTop, M (ψ k) ∈ Set.Icc (0 : ℝ) (max B 0) := by
    rw [Filter.frequently_atTop]; intro N
    obtain ⟨k, hkN, hkB⟩ := hB N
    exact ⟨k, hkN, discountedFixedPoint_nonneg hτ μ u hδ (ψ k) _, hkB.le.trans (le_max_left _ _)⟩
  obtain ⟨M_star, _, α, hα_mono, hM_lim⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := max B 0)).isSeqCompact.subseq_of_frequently_in hfreq
  let φ : ℕ → ℕ := ψ ∘ α
  have hφ_mono : StrictMono φ := hψ_mono.comp hα_mono
  let w_lim : C(X, ℝ) := z_lim + ContinuousMap.const X M_star
  have hw_φ : Tendsto (fun j : ℕ ↦ w (φ j)) atTop (𝓝 w_lim) := by
    have heq : (fun j : ℕ ↦ w (φ j)) = fun j ↦ z (φ j) + ContinuousMap.const X (M (φ j)) := by
      ext j y; simp [z]
    rw [heq]; refine (hz_lim.comp hα_mono.tendsto_atTop).add ?_
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hM_lim) ε hε] with j hj
    exact (ContinuousMap.dist_lt_iff hε).mpr fun _ ↦ hj
  have hw_lim_nn : ∀ y : X, 0 ≤ w_lim y := fun y ↦
    ge_of_tendsto (((continuous_eval_const y).tendsto _).comp hw_φ)
      (Eventually.of_forall fun j ↦ discountedFixedPoint_nonneg hτ μ u hδ (φ j) y)
  refine ⟨-‖u‖, fun x ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hw_φ 1 one_pos
  let ψ' : ℕ → ℕ := fun j ↦ φ (j + N₀)
  have hψ'_mono : StrictMono ψ' := hφ_mono.comp fun a b hab ↦ Nat.add_lt_add_right hab N₀
  have hw_ψ' : Tendsto (fun j : ℕ ↦ w (ψ' j)) atTop (𝓝 w_lim) :=
    (tendsto_add_atTop_iff_nat N₀).mpr hw_φ
  have h_pt_eq : Real.exp (-‖u‖) * Real.exp (w_lim x) =
      ∫ θ, Real.exp (u (x, θ) + w_lim (τ θ x)) ∂(μ : Measure Θ) := by
    have hlhs : Tendsto (fun j : ℕ ↦ Real.exp (-‖u‖) * Real.exp (w (ψ' j) x)) atTop
        (𝓝 (Real.exp (-‖u‖) * Real.exp (w_lim x))) :=
      ((Real.continuous_exp.tendsto _).comp
        (((continuous_eval_const x).tendsto _).comp hw_ψ')).const_mul _
    have hrhs : Tendsto (fun j : ℕ ↦
        ∫ θ, Real.exp (u (x, θ) + δ (ψ' j) (w (ψ' j) (τ θ x))) ∂(μ : Measure Θ)) atTop
        (𝓝 (∫ θ, Real.exp (u (x, θ) + w_lim (τ θ x)) ∂(μ : Measure Θ))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun _ : Θ ↦ Real.exp (‖u‖ + ‖w_lim‖ + 1)) ?_ (integrable_const _) ?_ ?_
      · intro j; exact (Real.continuous_exp.comp
          ((u.continuous.comp (continuous_const.prodMk continuous_id)).add
            (continuous_discount_comp (fun _ ht ↦ hδ.bddAbove_increments (ψ' j) ht)
              (hδ.contractionModulus_isVariableDiscountFun (ψ' j))
              ((w (ψ' j)).continuous.comp (hτ.continuous_eval x))
              (fun θ ↦ discountedFixedPoint_nonneg hτ μ u hδ (ψ' j) (τ θ x))))).aestronglyMeasurable
      · intro j; refine Eventually.of_forall fun θ ↦ ?_
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; refine Real.exp_le_exp.mpr ?_
        have hδ_le :=
          (hδ.isVariableDiscountFun (ψ' j)).le_self
            (discountedFixedPoint_nonneg hτ μ u hδ (ψ' j) (τ θ x))
        have hw_close : |w (ψ' j) (τ θ x) - w_lim (τ θ x)| < 1 :=
          (ContinuousMap.dist_apply_le_dist (τ θ x)).trans_lt (hN₀ (j + N₀) (Nat.le_add_left _ _))
        linarith [u.apply_le_norm (x, θ), w_lim.apply_le_norm (τ θ x), (abs_lt.mp hw_close).2]
      · refine Eventually.of_forall fun θ ↦ ?_
        refine (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.add ?_)
        rw [Metric.tendsto_nhds]; intro ε hε
        filter_upwards [(Metric.tendsto_nhds.mp
            ((hδ.tendsto_self (hw_lim_nn (τ θ x))).comp hψ'_mono.tendsto_atTop))
            (ε / 2) (half_pos hε),
          (Metric.tendsto_nhds.mp hw_ψ') (ε / 2) (half_pos hε)] with j hj_δ hj_w
        rw [Real.dist_eq] at hj_δ ⊢
        have hlip := lipschitz_one_of_contractionModulus
          (fun _ ht ↦ hδ.bddAbove_increments (ψ' j) ht)
          (hδ.contractionModulus_isVariableDiscountFun (ψ' j))
          (discountedFixedPoint_nonneg hτ μ u hδ (ψ' j) (τ θ x)) (hw_lim_nn (τ θ x))
        have hw_θ : |w (ψ' j) (τ θ x) - w_lim (τ θ x)| < ε / 2 :=
          (ContinuousMap.dist_apply_le_dist (τ θ x)).trans_lt hj_w
        calc
          |δ (ψ' j) (w (ψ' j) (τ θ x)) - w_lim (τ θ x)|
            ≤ |δ (ψ' j) (w (ψ' j) (τ θ x)) - δ (ψ' j) (w_lim (τ θ x))| +
                |δ (ψ' j) (w_lim (τ θ x)) - w_lim (τ θ x)| := abs_sub_le _ _ _
          _ < ε / 2 + ε / 2 := add_lt_add (hlip.trans_lt hw_θ) hj_δ
          _ = ε := add_halves ε
    refine tendsto_nhds_unique hlhs (hrhs.congr fun j ↦ ?_)
    have hexp_x := exp_discountedFixedPoint_eq hτ μ u hδ (ψ' j) x
    symm; change Real.exp (-‖u‖) * Real.exp (discountedFixedPoint hτ μ u hδ (ψ' j) x) = _
    rw [hexp_x, ← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only; rw [← Real.exp_add]; congr 1; ring
  have hdiv := congrArg (fun r : ℝ ↦ r * Real.exp (-M_star)) h_pt_eq
  have hlhs_s : Real.exp (-‖u‖) * Real.exp (w_lim x) * Real.exp (-M_star) =
      Real.exp (-‖u‖) * Real.exp (z_lim x) := by rw [mul_assoc, ← Real.exp_add]; simp [w_lim]
  have hrhs_s : (∫ θ, Real.exp (u (x, θ) + w_lim (τ θ x)) ∂(μ : Measure Θ)) * Real.exp (-M_star) =
      ∫ θ, Real.exp (u (x, θ) + z_lim (τ θ x)) ∂(μ : Measure Θ) := by
    rw [← integral_mul_const]; refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only; rw [← Real.exp_add]; congr 1; simp [w_lim]; ring
  exact hlhs_s ▸ hrhs_s ▸ hdiv

/-- Existence of a strictly positive continuous eigenfunction of $B_q$ with eigenvalue equal to the
Gelfand radius $\rho(B_q)$ under uniform $\delta$-boundedness and uniform $\delta$-domination for
an admissible discount sequence $(\delta_n)$. -/
theorem exists_pos_eigenfunction_ifsTransferOp {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (μ : ProbabilityMeasure Θ) (J : C(Θ × X, ℝ))
    (hJ_pos : ∀ p : Θ × X, 0 < J p)
    (hq : ∀ x : X, q x = (μ : Measure Θ).withDensity (fun θ ↦ ENNReal.ofReal (J (θ, x))))
    {δ : ℕ → ℝ → ℝ} (hδ : IsAdmissibleDiscountSeq δ)
    (h_bdd : have := hR.nonempty; IsUniformlyDeltaBounded hR.isContinuousIFS μ
      ⟨fun p : X × Θ ↦ Real.log (J (p.2, p.1)),
        (J.continuous.comp continuous_swap).log fun p ↦ (hJ_pos (p.2, p.1)).ne'⟩ hδ)
    (h_dom : have := hR.nonempty; IsUniformlyDeltaDominated hR.isContinuousIFS μ
      ⟨fun p : X × Θ ↦ Real.log (J (p.2, p.1)),
        (J.continuous.comp continuous_swap).log fun p ↦ (hJ_pos (p.2, p.1)).ne'⟩ hδ) :
    ∃ h : C(X, ℝ), (∀ x : X, 0 < h x) ∧
      ifsTransferOp hR h = gelfandRadius (ifsTransferOp hR) • h := by
  have : Nonempty X := hR.nonempty
  let u : C(X × Θ, ℝ) := ⟨fun p : X × Θ ↦ Real.log (J (p.2, p.1)),
    (J.continuous.comp continuous_swap).log fun p ↦ (hJ_pos (p.2, p.1)).ne'⟩
  let w : ℕ → C(X, ℝ) := fun n ↦ discountedFixedPoint hR.isContinuousIFS μ u hδ n
  obtain ⟨C, hC_nn, hC⟩ := h_bdd
  obtain ⟨ω, hω_cont, hω_zero, r, hr_pos, hω⟩ := h_dom
  have hex_max : ∀ n : ℕ, ∃ x : X, ∀ y : X, w n y ≤ w n x := fun n ↦ by
    obtain ⟨xm, -, hxm⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty (w n).continuous.continuousOn
    exact ⟨xm, fun y ↦ hxm (Set.mem_univ y)⟩
  let xm : ℕ → X := fun n ↦ Classical.choose (hex_max n)
  have hxm_spec : ∀ (n : ℕ) (y : X), w n y ≤ w n (xm n) := fun n ↦ Classical.choose_spec (hex_max n)
  let z : ℕ → C(X, ℝ) := fun n ↦ w n - ContinuousMap.const X (w n (xm n))
  have hz_mem : ∀ (n : ℕ) (x : X), z n x ∈ Set.Icc (-C) 0 := fun n x ↦ by
    refine ⟨?_, sub_nonpos.mpr (hxm_spec n x)⟩
    have habs : |w n x - w n (xm n)| ≤ C := hC n x (xm n)
    have hsub : z n x = w n x - w n (xm n) := rfl
    linarith [(abs_le.mp habs).1]
  let zb : ℕ → (X →ᵇ ℝ) := fun n ↦ ContinuousMap.equivBoundedOfCompact X ℝ (z n)
  have hequi : Equicontinuous (fun a : Set.range zb ↦ (a.1 : X → ℝ)) := by
    intro x₀; rw [Metric.equicontinuousAt_iff]; intro ε hε
    have hω_lim : Tendsto ω (𝓝 0) (𝓝 0) := by simpa [hω_zero] using hω_cont.tendsto
    obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhds_nhds.mp hω_lim ε hε
    refine ⟨min r η, lt_min hr_pos hη_pos, fun x hx ⟨_, n, rfl⟩ ↦ ?_⟩
    have hxr : dist x₀ x < r := dist_comm x x₀ ▸ hx.trans_le (min_le_left _ _)
    have hxη : dist x₀ x < η := dist_comm x x₀ ▸ hx.trans_le (min_le_right _ _)
    have hzb_sub : zb n x₀ - zb n x = w n x₀ - w n x := by simp [zb, z]
    rw [Real.dist_eq, hzb_sub]
    have h2 : |ω (dist x₀ x)| < ε := by
      simpa [Real.dist_eq] using hη (by simpa [Real.dist_eq] using hxη)
    exact (hω n x₀ x hxr).trans_lt ((le_abs_self _).trans_lt h2)
  have hK_cpt : IsCompact (closure (Set.range zb)) :=
    BoundedContinuousFunction.arzela_ascoli (Set.Icc (-C) 0) isCompact_Icc (Set.range zb)
      (by rintro _ x ⟨n, rfl⟩; exact hz_mem n x) hequi
  obtain ⟨z_lim_b, -, ψ, hψ_mono, hψ_lim⟩ :=
    hK_cpt.tendsto_subseq (fun n ↦ subset_closure (Set.mem_range_self n))
  let z_lim : C(X, ℝ) := (ContinuousMap.isometryEquivBoundedOfCompact X ℝ).symm z_lim_b
  have hz_lim : Tendsto (fun k : ℕ ↦ z (ψ k)) atTop (𝓝 z_lim) :=
    (((ContinuousMap.isometryEquivBoundedOfCompact X ℝ).symm.continuous.tendsto z_lim_b).comp
      hψ_lim).congr fun _ ↦ rfl
  have h_eig_exists : ∃ c : ℝ, ∀ x : X, Real.exp c * Real.exp (z_lim x) =
        ∫ θ, Real.exp (u (x, θ) + z_lim (τ θ x)) ∂(μ : Measure Θ) := by
    by_cases hM_unbdd : Tendsto (fun k : ℕ ↦ w (ψ k) (xm (ψ k))) atTop atTop
    · exact exists_eigenvalue_unbounded_case hR.isContinuousIFS μ u hδ hxm_spec hC_nn hz_mem
        hψ_mono hz_lim hM_unbdd
    · exact exists_eigenvalue_bounded_case hR.isContinuousIFS μ u hδ hψ_mono hz_lim hM_unbdd
  obtain ⟨c, hc_eig⟩ := h_eig_exists
  let h : C(X, ℝ) := ⟨fun x ↦ Real.exp (z_lim x), Real.continuous_exp.comp z_lim.continuous⟩
  have hh_pos : ∀ x : X, 0 < h x := fun x ↦ Real.exp_pos (z_lim x)
  have hh_eig_exp : ifsTransferOp hR h = Real.exp c • h := by
    ext x; rw [ifsTransferOp_apply, ContinuousMap.smul_apply, smul_eq_mul, hq x]
    have hJ_meas : Measurable (fun θ : Θ ↦ ENNReal.ofReal (J (θ, x))) :=
      (J.continuous.comp (continuous_id.prodMk continuous_const)).measurable.ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul hJ_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : (fun θ : Θ ↦ (ENNReal.ofReal (J (θ, x))).toReal • h (τ θ x)) =
        fun θ : Θ ↦ Real.exp (u (x, θ) + z_lim (τ θ x)) := by
      ext θ
      change (ENNReal.ofReal (J (θ, x))).toReal • Real.exp (z_lim (τ θ x)) =
        Real.exp (Real.log (J (θ, x)) + z_lim (τ θ x))
      rw [ENNReal.toReal_ofReal (hJ_pos (θ, x)).le, smul_eq_mul, Real.exp_add,
        Real.exp_log (hJ_pos (θ, x))]
    rw [hcongr, ← hc_eig x]; rfl
  exact ⟨h, hh_pos,
    (gelfandRadius_ifsTransferOp_eq_of_eigenfunction hR (Real.exp_pos c) hh_pos hh_eig_exp).symm ▸
      hh_eig_exp⟩

/-! ### 5. Unconditional Sufficiency for Contractive IFS with Hölder Log-Densities -/

omit [MeasurableSpace X] [BorelSpace X] in
private lemma discountedFixedPoint_holder_bound {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) (J : C(Θ × X, ℝ))
    (hJ_pos : ∀ p : Θ × X, 0 < J p) {r_contr : ℝ} (hr0 : 0 ≤ r_contr) (hr1 : r_contr < 1)
    (hcontr : ∀ (θ : Θ) (x y : X), dist (τ θ x) (τ θ y) ≤ r_contr * dist x y)
    {K α : ℝ} (hK : 0 ≤ K) (hα0 : 0 < α)
    (hhold : ∀ (θ : Θ) (x y : X), |Real.log (J (θ, x)) - Real.log (J (θ, y))| ≤ K * dist x y ^ α)
    {δ : ℕ → ℝ → ℝ} (hδ : IsAdmissibleDiscountSeq δ) (n : ℕ) (x y : X) :
    |discountedFixedPoint hτ μ
        ⟨fun p : X × Θ ↦ Real.log (J (p.2, p.1)),
          (J.continuous.comp continuous_swap).log fun p ↦ (hJ_pos (p.2, p.1)).ne'⟩ hδ n x -
      discountedFixedPoint hτ μ
        ⟨fun p : X × Θ ↦ Real.log (J (p.2, p.1)),
          (J.continuous.comp continuous_swap).log fun p ↦ (hJ_pos (p.2, p.1)).ne'⟩ hδ n y| ≤
      (K / (1 - r_contr ^ α)) * dist x y ^ α := by
  let u : C(X × Θ, ℝ) := ⟨fun p : X × Θ ↦ Real.log (J (p.2, p.1)),
    (J.continuous.comp continuous_swap).log fun p ↦ (hJ_pos (p.2, p.1)).ne'⟩
  let L : ℝ := K / (1 - r_contr ^ α)
  have h1_pos : 0 < 1 - r_contr ^ α := sub_pos.mpr (Real.rpow_lt_one hr0 hr1 hα0)
  have hL_nn : 0 ≤ L := div_nonneg hK h1_pos.le
  let T := discountedLogTransferOp hτ μ (nonnegShiftPotential_nonneg u)
    (fun _ ht ↦ (hδ.isVariableDiscountFun n).apply_nonneg ht)
    (fun _ ht ↦ hδ.bddAbove_increments n ht) (hδ.contractionModulus_isVariableDiscountFun n)
  let S : Set {w : C(X, ℝ) // 0 ≤ w} := {w | ∀ x₁ x₂ : X, |w.1 x₁ - w.1 x₂| ≤ L * dist x₁ x₂ ^ α}
  have hS_closed : IsClosed S := by
    have heq : S = ⋂ (x₁ : X) (x₂ : X),
        {w : {w : C(X, ℝ) // 0 ≤ w} | |w.1 x₁ - w.1 x₂| ≤ L * dist x₁ x₂ ^ α} := by
      ext w; simp [S]
    rw [heq]; exact isClosed_iInter fun x₁ ↦ isClosed_iInter fun x₂ ↦
      isClosed_le (continuous_abs.comp (((continuous_eval_const x₁).comp continuous_subtype_val).sub
        ((continuous_eval_const x₂).comp continuous_subtype_val))) continuous_const
  have hzero_mem : (⟨0, le_rfl⟩ : {w : C(X, ℝ) // 0 ≤ w}) ∈ S := fun _ _ ↦ by
    simp only [ContinuousMap.zero_apply, sub_zero, abs_zero]; positivity
  have hT_maps : Set.MapsTo T S S := by
    intro w hw x₁ x₂
    have h_side : ∀ z₁ z₂ : X, (T w).1 z₁ ≤ (T w).1 z₂ + L * dist z₁ z₂ ^ α := by
      intro z₁ z₂
      have hg₁ := integrable_exp_discounted hτ μ (nonnegShiftPotential u)
        (fun _ ht ↦ hδ.bddAbove_increments n ht)
        (hδ.contractionModulus_isVariableDiscountFun n) (ContinuousMap.le_def.mp w.2) z₁
      have hg₂ := integrable_exp_discounted hτ μ (nonnegShiftPotential u)
        (fun _ ht ↦ hδ.bddAbove_increments n ht)
        (hδ.contractionModulus_isVariableDiscountFun n) (ContinuousMap.le_def.mp w.2) z₂
      have hpos₁ := zero_lt_one.trans_le (one_le_integral_exp_discounted hτ μ
        (nonnegShiftPotential_nonneg u) (fun _ ht ↦ (hδ.isVariableDiscountFun n).apply_nonneg ht)
        (fun _ ht ↦ hδ.bddAbove_increments n ht)
        (hδ.contractionModulus_isVariableDiscountFun n) (ContinuousMap.le_def.mp w.2) z₁)
      have hpos₂ := zero_lt_one.trans_le (one_le_integral_exp_discounted hτ μ
        (nonnegShiftPotential_nonneg u) (fun _ ht ↦ (hδ.isVariableDiscountFun n).apply_nonneg ht)
        (fun _ ht ↦ hδ.bddAbove_increments n ht)
        (hδ.contractionModulus_isVariableDiscountFun n) (ContinuousMap.le_def.mp w.2) z₂)
      let μΘ : Measure Θ := (μ : Measure Θ)
      have hint_le : ∫ θ, Real.exp (nonnegShiftPotential u (z₁, θ) + δ n (w.1 (τ θ z₁))) ∂μΘ ≤
          Real.exp (L * dist z₁ z₂ ^ α) *
            ∫ θ, Real.exp (nonnegShiftPotential u (z₂, θ) + δ n (w.1 (τ θ z₂))) ∂μΘ := by
        rw [← integral_const_mul]; refine integral_mono hg₁ (hg₂.const_mul _) fun θ ↦ ?_
        simp only [nonnegShiftPotential_apply]; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hu_diff : u (z₁, θ) - u (z₂, θ) ≤ K * dist z₁ z₂ ^ α := (abs_le.mp (hhold θ z₁ z₂)).2
        have hδ_diff : δ n (w.1 (τ θ z₁)) - δ n (w.1 (τ θ z₂)) ≤ L * r_contr ^ α * dist z₁ z₂ ^ α :=
          ((le_abs_self _).trans (lipschitz_one_of_contractionModulus
            (fun _ ht ↦ hδ.bddAbove_increments n ht)
            (hδ.contractionModulus_isVariableDiscountFun n)
            (ContinuousMap.le_def.mp w.2 _) (ContinuousMap.le_def.mp w.2 _))).trans
            ((hw (τ θ z₁) (τ θ z₂)).trans ((mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow dist_nonneg (hcontr θ z₁ z₂) hα0.le) hL_nn).trans_eq
              (by rw [Real.mul_rpow hr0 dist_nonneg, mul_assoc])))
        have hKL : K + L * r_contr ^ α = L := by dsimp [L]; field_simp [h1_pos.ne']; ring
        have hsum : (u (z₁, θ) - u (z₂, θ)) + (δ n (w.1 (τ θ z₁)) - δ n (w.1 (τ θ z₂))) ≤
            L * dist z₁ z₂ ^ α := by rw [← hKL, add_mul]; linarith
        linarith
      rw [discountedLogTransferOp_coe_apply, discountedLogTransferOp_coe_apply]
      exact (Real.log_le_log hpos₁ hint_le).trans_eq
        (by rw [Real.log_mul (Real.exp_pos _).ne' hpos₂.ne', Real.log_exp, add_comm])
    have h12 := h_side x₁ x₂
    have h21 : (T w).1 x₂ ≤ (T w).1 x₁ + L * dist x₁ x₂ ^ α := by
      simpa [dist_comm x₂ x₁] using h_side x₂ x₁
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  let _ : CompleteSpace {w : C(X, ℝ) // 0 ≤ w} := completeSpace_nonneg_continuousMap
  have : Nonempty {w : C(X, ℝ) // 0 ≤ w} := ⟨⟨0, le_rfl⟩⟩
  have hT_contr := dist_discountedLogTransferOp_le hτ μ (nonnegShiftPotential_nonneg u)
    (fun _ ht ↦ (hδ.isVariableDiscountFun n).apply_nonneg ht)
    (fun _ ht ↦ hδ.bddAbove_increments n ht)
    (hδ.contractionModulus_isVariableDiscountFun n)
  obtain ⟨w_mat, ⟨hw_mat_fix, hw_mat_iter⟩, _⟩ :=
    existsUnique_fixedPt_of_isVariableDiscountFun
      (hδ.contractionModulus_isVariableDiscountFun n) hT_contr
  have hw_mat_S : w_mat ∈ S := hS_closed.mem_of_tendsto (hw_mat_iter ⟨0, le_rfl⟩)
      (Eventually.of_forall fun k ↦ (hT_maps.iterate k) hzero_mem)
  have hw_eq := eq_discountedFixedPointNonneg_of_isFixedPt hτ μ u hδ n hw_mat_fix
  have hmem : discountedFixedPointNonneg hτ μ u hδ n ∈ S := hw_eq ▸ hw_mat_S
  simpa [val_discountedFixedPointNonneg, u, L] using hmem x y

omit [MeasurableSpace X] [BorelSpace X] in
/-- Every contractive IFS with Hölder log-density $u(x, \theta) = \log J(\theta, x)$ satisfies
`IsUniformlyDeltaBounded` for any admissible discount sequence $(\delta_n)$. -/
theorem isUniformlyDeltaBounded_of_contractive_holder {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) (J : C(Θ × X, ℝ))
    (hJ_pos : ∀ p : Θ × X, 0 < J p) (hcontr : ∃ r_contr ∈ Set.Ico (0 : ℝ) 1,
      ∀ (θ : Θ) (x y : X), dist (τ θ x) (τ θ y) ≤ r_contr * dist x y)
    (hhold : ∃ K ≥ 0, ∃ α ∈ Set.Ioc (0 : ℝ) 1,
      ∀ (θ : Θ) (x y : X), |Real.log (J (θ, x)) - Real.log (J (θ, y))| ≤ K * dist x y ^ α)
    {δ : ℕ → ℝ → ℝ} (hδ : IsAdmissibleDiscountSeq δ) : IsUniformlyDeltaBounded hτ μ
      ⟨fun p : X × Θ ↦ Real.log (J (p.2, p.1)),
        (J.continuous.comp continuous_swap).log fun p ↦ (hJ_pos (p.2, p.1)).ne'⟩ hδ := by
  obtain ⟨r_contr, ⟨hr0, hr1⟩, hcontr'⟩ := hcontr
  obtain ⟨K, hK, α, ⟨hα0, _⟩, hhold'⟩ := hhold
  have h1_pos : 0 < 1 - r_contr ^ α := sub_pos.mpr (Real.rpow_lt_one hr0 hr1 hα0)
  refine ⟨(K / (1 - r_contr ^ α)) * Metric.diam (Set.univ : Set X) ^ α, by positivity,
    fun n x y ↦ ?_⟩
  refine (discountedFixedPoint_holder_bound hτ μ J hJ_pos hr0 hr1 hcontr' hK hα0
    hhold' hδ n x y).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg
      (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ x) (Set.mem_univ y))
      hα0.le) (div_nonneg hK h1_pos.le)

omit [MeasurableSpace X] [BorelSpace X] in
/-- Every contractive IFS with Hölder log-density $u(x, \theta) = \log J(\theta, x)$ satisfies
`IsUniformlyDeltaDominated` for any admissible discount sequence $(\delta_n)$. -/
theorem isUniformlyDeltaDominated_of_contractive_holder {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) (J : C(Θ × X, ℝ))
    (hJ_pos : ∀ p : Θ × X, 0 < J p) (hcontr : ∃ r_contr ∈ Set.Ico (0 : ℝ) 1,
      ∀ (θ : Θ) (x y : X), dist (τ θ x) (τ θ y) ≤ r_contr * dist x y)
    (hhold : ∃ K ≥ 0, ∃ α ∈ Set.Ioc (0 : ℝ) 1,
      ∀ (θ : Θ) (x y : X), |Real.log (J (θ, x)) - Real.log (J (θ, y))| ≤ K * dist x y ^ α)
    {δ : ℕ → ℝ → ℝ} (hδ : IsAdmissibleDiscountSeq δ) : IsUniformlyDeltaDominated hτ μ
      ⟨fun p : X × Θ ↦ Real.log (J (p.2, p.1)),
        (J.continuous.comp continuous_swap).log fun p ↦ (hJ_pos (p.2, p.1)).ne'⟩ hδ := by
  obtain ⟨r_contr, ⟨hr0, hr1⟩, hcontr'⟩ := hcontr
  obtain ⟨K, hK, α, ⟨hα0, _⟩, hhold'⟩ := hhold
  refine ⟨fun t : ℝ ↦ (K / (1 - r_contr ^ α)) * max t 0 ^ α, ?_, ?_, 1, one_pos, fun n x y _ ↦ ?_⟩
  · exact continuousAt_const.mul ((Real.continuous_rpow_const hα0.le).continuousAt.comp
      (continuous_id.max continuous_const).continuousAt)
  · simp [Real.zero_rpow hα0.ne']
  · simpa [max_eq_left dist_nonneg] using
      discountedFixedPoint_holder_bound hτ μ J hJ_pos hr0 hr1 hcontr' hK hα0 hhold' hδ n x y

/-- Unconditional Ruelle–Perron–Frobenius eigenfunction existence for contractive IFSm with Hölder
continuous log-densities: if $\tau$ is uniformly contractive and $\log J(\theta, \cdot)$ is
uniformly $\alpha$-Hölder, then $B_q$ admits a strictly positive continuous eigenfunction with
eigenvalue equal to `gelfandRadius (ifsTransferOp hR)`. -/
theorem exists_pos_eigenfunction_of_contractive_holder {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (μ : ProbabilityMeasure Θ) (J : C(Θ × X, ℝ))
    (hJ_pos : ∀ p : Θ × X, 0 < J p)
    (hq : ∀ x : X, q x = (μ : Measure Θ).withDensity (fun θ ↦ ENNReal.ofReal (J (θ, x))))
    (hcontr : ∃ r_contr ∈ Set.Ico (0 : ℝ) 1,
      ∀ (θ : Θ) (x y : X), dist (τ θ x) (τ θ y) ≤ r_contr * dist x y)
    (hhold : ∃ K ≥ 0, ∃ α ∈ Set.Ioc (0 : ℝ) 1,
      ∀ (θ : Θ) (x y : X), |Real.log (J (θ, x)) - Real.log (J (θ, y))| ≤ K * dist x y ^ α) :
    ∃ h : C(X, ℝ), (∀ x : X, 0 < h x) ∧
      ifsTransferOp hR h = gelfandRadius (ifsTransferOp hR) • h := by
  have : Nonempty X := hR.nonempty
  exact exists_pos_eigenfunction_ifsTransferOp hR μ J hJ_pos hq
    isAdmissibleDiscountSeq_stdLinearDiscountSeq
    (isUniformlyDeltaBounded_of_contractive_holder hR.isContinuousIFS μ J hJ_pos hcontr hhold
      isAdmissibleDiscountSeq_stdLinearDiscountSeq)
    (isUniformlyDeltaDominated_of_contractive_holder hR.isContinuousIFS μ J hJ_pos hcontr hhold
      isAdmissibleDiscountSeq_stdLinearDiscountSeq)
end EigenfunctionExistence

end Papers.arxiv_2211_04919
