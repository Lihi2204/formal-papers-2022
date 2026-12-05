module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaan Ul Haque, Vivek Borkar,
   "Concentration bounds for SSP Q-learning for average cost MDPs", arXiv:2206.03328 (v1),
   https://arxiv.org/abs/2206.03328. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2206_03328.Model

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Filtration Adaptedness, Dense Almost-Sure Bounds, and Lemma 1 (`Bound_x_n`)

Establishes filtration adaptedness of `(x_n, λ_n)`, Carathéodory measurability and conditional-mean
vanishing of `M_{n+1}(ω, X ω)`, universal almost-sure norm bounds across
`WeightedSupFun ι v × [-g, g]` by separability, and Lemma 1 (`Bound_x_n`):
`sup_{n ≥ N} ‖x_n‖ ≤ ‖x_N‖ + K / (1 - α)` almost surely.

## Main declarations

* `Papers.«arxiv-2206.03328».CoupledMarkovSA.norm_F_sub_le`: norm Lipschitz bound for `F`.
* `Papers.«arxiv-2206.03328».CoupledMarkovSA.measurable_M_comp`,
  `Papers.«arxiv-2206.03328».CoupledMarkovSA.measurable_fastIter_and_slowIter`:
  Carathéodory measurability and joint adaptedness of `(x_n, λ_n)` to `ℱ_n`.
* `Papers.«arxiv-2206.03328».CoupledMarkovSA.ae_forall_abs_M_le`,
  `Papers.«arxiv-2206.03328».CoupledMarkovSA.ae_forall_norm_M_le`,
  `Papers.«arxiv-2206.03328».CoupledMarkovSA.ae_norm_F_add_M_le`:
  universal almost-sure growth bounds for `M_n` and `F + M_{n+1}`.
* `Papers.«arxiv-2206.03328».CoupledMarkovSA.ae_norm_fastIter_le`,
  `Papers.«arxiv-2206.03328».CoupledMarkovSA.ae_iSup_norm_fastIter_le`,
  `Papers.«arxiv-2206.03328».CoupledMarkovSA.memLp_top_fastIter`,
  `Papers.«arxiv-2206.03328».CoupledMarkovSA.ae_norm_fastIter_le_of_threshold_bound`,
  `Papers.«arxiv-2206.03328».CoupledMarkovSA.ae_norm_fastIter_le_of_memLp_threshold`:
  Lemma 1 (`Bound_x_n`) and `L^∞` iterate norm bounds.
* `Papers.«arxiv-2206.03328».CoupledMarkovSA.condExp_M_comp_ae_eq_zero`,
  `Papers.«arxiv-2206.03328».CoupledMarkovSA.condExp_M_comp_apply_ae_eq_zero`:
  martingale-difference conditional expectation property along adapted `L^∞`-bounded random
  variables.

## Source correspondence

* `main.tex` (`arXiv:2206.03328v1`):
  * Section 3 (lines 173–196): adaptedness, martingale difference property, and dense a.s. bounds.
  * Section 4, Lemma 1 (`\label{Bound_x_n}`, lines 254–278):
    `Papers.«arxiv-2206.03328».CoupledMarkovSA.ae_norm_fastIter_le`,
    `Papers.«arxiv-2206.03328».CoupledMarkovSA.ae_iSup_norm_fastIter_le`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MeasureTheory Topology

namespace Papers.arxiv_2206_03328

namespace CoupledMarkovSA

section MeasurableHelpers

private lemma measurable_M_comp_aux {Ω ι : Type*}
    [Finite ι] {v : ι → ℝ} [MeasureTheory.IsPosWeight v]
    [MeasurableSpace (WeightedSupFun ι v)] [BorelSpace (WeightedSupFun ι v)]
    (M : Ω → WeightedSupFun ι v → WeightedSupFun ι v)
    (mFn : MeasurableSpace Ω)
    (hM_meas : ∀ x, @Measurable Ω (WeightedSupFun ι v) mFn _ (fun ω ↦ M ω x))
    (hM_cont : ∀ ω, Continuous (M ω))
    {X : Ω → WeightedSupFun ι v} (hX : @Measurable Ω (WeightedSupFun ι v) mFn _ X) :
    @Measurable Ω (WeightedSupFun ι v) mFn _ (fun ω ↦ M ω (X ω)) := by
  let _instFD : FiniteDimensional ℝ (WeightedSupFun ι v) := inferInstance
  let _instProp : ProperSpace (WeightedSupFun ι v) := inferInstance
  let _instSep : TopologicalSpace.SeparableSpace (WeightedSupFun ι v) := inferInstance
  let _instSC : SecondCountableTopology (WeightedSupFun ι v) :=
    UniformSpace.secondCountable_of_separable (WeightedSupFun ι v)
  let _instProdOM : OpensMeasurableSpace (WeightedSupFun ι v × WeightedSupFun ι v) :=
    inferInstance
  let _mΩ' : MeasurableSpace Ω := mFn
  have hX_sm : StronglyMeasurable X := hX.stronglyMeasurable
  have h_approx : ∀ p : ℕ, Measurable (fun ω ↦ M ω (hX_sm.approx p ω)) := by
    intro p
    let s : SimpleFunc Ω (WeightedSupFun ι v) := hX_sm.approx p
    have heq : (fun ω ↦ M ω (s ω)) =
        fun ω ↦ ∑ y ∈ s.range, (s ⁻¹' {y}).indicator (fun ω' ↦ M ω' y) ω := by
      ext ω
      rw [Finset.sum_eq_single (s ω)]
      · simp
      · intro y _ hy
        simp [Set.indicator_of_notMem, hy.symm]
      · intro hmem
        exact False.elim (hmem (s.mem_range_self ω))
    change Measurable (fun ω ↦ M ω (s ω))
    rw [heq]
    classical
    refine s.range.induction_on (by simp [measurable_const]) fun a t hat ih ↦ ?_
    simp_rw [Finset.sum_insert hat]
    exact continuous_add.measurable.comp
      ((Measurable.indicator (hM_meas a) (s.measurableSet_preimage {a})).prodMk ih)
  refine measurable_of_tendsto_metrizable' atTop h_approx ?_
  rw [tendsto_pi_nhds]
  intro ω
  exact (hM_cont ω).continuousAt.tendsto.comp (hX_sm.tendsto_approx ω)

private lemma measurable_pair_step_aux {Ω ι S : Type*}
    [Finite ι] {v : ι → ℝ} [MeasureTheory.IsPosWeight v]
    [MeasurableSpace (WeightedSupFun ι v)] [BorelSpace (WeightedSupFun ι v)]
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (mFk mFk1 : MeasurableSpace Ω) (hle : mFk ≤ mFk1)
    (F : WeightedSupFun ι v → S → ℝ → WeightedSupFun ι v)
    (M : Ω → WeightedSupFun ι v → WeightedSupFun ι v)
    (f : WeightedSupFun ι v → ℝ) (Γ : ℝ → ℝ) (ak a'k : ℝ)
    (Yk : Ω → S) (xk : Ω → WeightedSupFun ι v) (lamk : Ω → ℝ)
    (hF_cont : ∀ s, Continuous (fun p : WeightedSupFun ι v × ℝ ↦ F p.1 s p.2))
    (hf_cont : Continuous f) (hΓ_cont : Continuous Γ)
    (hY : @Measurable Ω S mFk _ Yk)
    (hx : @Measurable Ω (WeightedSupFun ι v) mFk _ xk)
    (hlam : @Measurable Ω ℝ mFk _ lamk)
    (hM_meas : ∀ x, @Measurable Ω (WeightedSupFun ι v) mFk1 _ (fun ω ↦ M ω x))
    (hM_cont : ∀ ω, Continuous (M ω)) :
    @Measurable Ω (WeightedSupFun ι v) mFk1 _
      (fun ω ↦ xk ω + ak • (F (xk ω) (Yk ω) (lamk ω) - xk ω + M ω (xk ω))) ∧
    @Measurable Ω ℝ mFk1 _ (fun ω ↦ Γ (lamk ω + a'k * f (xk ω))) := by
  classical
  let _instS : Fintype S := Fintype.ofFinite S
  let _instSC : SecondCountableTopology (WeightedSupFun ι v) :=
    UniformSpace.secondCountable_of_separable (WeightedSupFun ι v)
  let _instProdOM : OpensMeasurableSpace (WeightedSupFun ι v × WeightedSupFun ι v) :=
    inferInstance
  let _mΩ' : MeasurableSpace Ω := mFk1
  have hxk1 : Measurable xk := hx.mono hle le_rfl
  have hlamk1 : Measurable lamk := hlam.mono hle le_rfl
  have hlam_succ : Measurable (fun ω ↦ Γ (lamk ω + a'k * f (xk ω))) :=
    hΓ_cont.measurable.comp (hlamk1.add (measurable_const.mul (hf_cont.measurable.comp hxk1)))
  have hF_meas : Measurable (fun ω ↦ F (xk ω) (Yk ω) (lamk ω)) := by
    have heq : (fun ω ↦ F (xk ω) (Yk ω) (lamk ω)) =
        fun ω ↦ ∑ s : S, if Yk ω = s then F (xk ω) s (lamk ω) else 0 := by
      ext ω
      rw [Finset.sum_eq_single (Yk ω)]
      · simp
      · intro s _ hs
        simp [hs.symm]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [heq]
    refine (Finset.univ : Finset S).induction_on (by simp [measurable_const]) fun a t hat ih ↦ ?_
    simp_rw [Finset.sum_insert hat]
    have hset : MeasurableSet {ω | Yk ω = a} := hle _ (hY (measurableSet_singleton a))
    have hcomp : Measurable (fun ω ↦ F (xk ω) a (lamk ω)) :=
      (hF_cont a).measurable.comp (hxk1.prodMk hlamk1)
    exact continuous_add.measurable.comp
      ((Measurable.ite hset hcomp measurable_const).prodMk ih)
  have hM_meas' : Measurable (fun ω ↦ M ω (xk ω)) :=
    measurable_M_comp_aux M mFk1 hM_meas hM_cont hxk1
  have hsub : Measurable (fun ω ↦ F (xk ω) (Yk ω) (lamk ω) - xk ω) :=
    continuous_sub.measurable.comp (hF_meas.prodMk hxk1)
  have hadd : Measurable (fun ω ↦ F (xk ω) (Yk ω) (lamk ω) - xk ω + M ω (xk ω)) :=
    continuous_add.measurable.comp (hsub.prodMk hM_meas')
  have hsmul : Measurable (fun ω ↦ ak • (F (xk ω) (Yk ω) (lamk ω) - xk ω + M ω (xk ω))) :=
    (continuous_const_smul ak).measurable.comp hadd
  have hx_succ : Measurable (fun ω ↦ xk ω + ak • (F (xk ω) (Yk ω) (lamk ω) - xk ω + M ω (xk ω))) :=
    continuous_add.measurable.comp (hxk1.prodMk hsmul)
  exact ⟨hx_succ, hlam_succ⟩

private lemma exists_approx_bounded_aux {Ω ι : Type*}
    [Finite ι] {v : ι → ℝ} [MeasureTheory.IsPosWeight v]
    [MeasurableSpace (WeightedSupFun ι v)] [BorelSpace (WeightedSupFun ι v)]
    (mFn : MeasurableSpace Ω) {X : Ω → WeightedSupFun ι v} {R : ℝ} (hR : 0 ≤ R)
    (hX : @Measurable Ω (WeightedSupFun ι v) mFn _ X) :
    ∃ (Xb : Ω → WeightedSupFun ι v)
      (Y_seq : ℕ → Ω → WeightedSupFun ι v)
      (S_fin : ℕ → Finset (WeightedSupFun ι v)),
      @Measurable Ω (WeightedSupFun ι v) mFn _ Xb ∧
      (∀ ω, ‖X ω‖ ≤ R → Xb ω = X ω) ∧
      (∀ ω, ‖Xb ω‖ ≤ R) ∧
      (∀ p, @Measurable Ω (WeightedSupFun ι v) mFn _ (Y_seq p)) ∧
      (∀ p ω, ‖Y_seq p ω‖ ≤ R) ∧
      (∀ ω, Tendsto (fun p ↦ Y_seq p ω) atTop (𝓝 (Xb ω))) ∧
      (∀ p y, @MeasurableSet Ω mFn {ω | Y_seq p ω = y}) ∧
      (∀ p ω, Y_seq p ω ∈ S_fin p) := by
  classical
  let _instSC : SecondCountableTopology (WeightedSupFun ι v) :=
    UniformSpace.secondCountable_of_separable (WeightedSupFun ι v)
  let _mΩ' : MeasurableSpace Ω := mFn
  let Xb : Ω → WeightedSupFun ι v := fun ω ↦ if ‖X ω‖ ≤ R then X ω else 0
  have hXb_meas : Measurable Xb :=
    Measurable.ite ((continuous_norm.measurable.comp hX) measurableSet_Iic) hX measurable_const
  have hXb_eq : ∀ ω, ‖X ω‖ ≤ R → Xb ω = X ω := fun ω h ↦ by simp [Xb, h]
  have hXb_norm : ∀ ω, ‖Xb ω‖ ≤ R := fun ω ↦ by
    dsimp only [Xb]
    split_ifs with h
    · exact h
    · simpa using hR
  have hXb_sm : StronglyMeasurable Xb := hXb_meas.stronglyMeasurable
  let s : ℕ → SimpleFunc Ω (WeightedSupFun ι v) := fun p ↦ hXb_sm.approxBounded R p
  refine ⟨Xb, fun p ω ↦ s p ω, fun p ↦ (s p).range, hXb_meas, hXb_eq, hXb_norm,
    fun p ↦ (s p).measurable, fun p ω ↦ hXb_sm.norm_approxBounded_le hR p ω,
    fun ω ↦ hXb_sm.tendsto_approxBounded_of_norm_le (hXb_norm ω),
    fun p y ↦ (s p).measurableSet_preimage {y}, fun p ω ↦ (s p).mem_range_self ω⟩

end MeasurableHelpers

section IterateBounds

variable {Ω ι S : Type*} [mΩ : MeasurableSpace Ω]
  [Fintype ι] [Nonempty ι] {v : ι → ℝ} [MeasureTheory.IsPosWeight v]
  [MeasurableSpace (WeightedSupFun ι v)] [BorelSpace (WeightedSupFun ι v)]
  [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  (sys : CoupledMarkovSA Ω ι S v)

/-- Carathéodory measurability: if `X : Ω → WeightedSupFun ι v` is `ℱ_k`-measurable (`k ≤ n`),
then `ω ↦ M n ω (X ω)` is `ℱ_n`-measurable. -/
lemma measurable_M_comp {k n : ℕ} (hk : k ≤ n)
    {X : Ω → WeightedSupFun ι v} (hX : Measurable[sys.ℱ k] X) :
    Measurable[sys.ℱ n] (fun ω ↦ sys.M n ω (X ω)) :=
  measurable_M_comp_aux (sys.M n) (sys.ℱ n)
    (fun x ↦ sys.hM_meas n x) (sys.hM_cont n) (hX.mono (sys.ℱ.mono hk) le_rfl)

/-- Coordinatewise Lipschitz continuity of `x ↦ F(x, i, λ)` lifts to norm Lipschitz continuity
with constant `κ(d) * L₃`. -/
lemma norm_F_sub_le (x z : WeightedSupFun ι v) (i : S) (lam : ℝ) :
    ‖sys.F x i lam - sys.F z i lam‖ ≤ (sys.kappa * sys.L₃) * ‖x - z‖ := by
  rw [sys.kappa_def, mul_assoc]
  have hle : ∀ ℓ, |(sys.F x i lam - sys.F z i lam) ℓ| ≤ sys.L₃ * ‖x - z‖ :=
    fun ℓ ↦ sys.hF_lip_x x z i lam ℓ
  exact norm_le_saKappa_mul_of_abs_le (sys.F x i lam - sys.F z i lam)
    (mul_nonneg sys.hL₃ (norm_nonneg _)) hle

/-- Joint continuity of `(x, λ) ↦ F(x, s, λ)` for each fixed state `s : S`. -/
lemma continuous_F_uncurry (s : S) :
    Continuous (fun p : WeightedSupFun ι v × ℝ ↦ sys.F p.1 s p.2) := by
  rw [Metric.continuous_iff]
  intro ⟨x, lam⟩ ε hε
  set L : ℝ := sys.kappa * sys.L₃ + sys.L_lam + 1
  have hL : 0 < L := by
    have h1 := sys.hL₃
    have h2 := sys.hL_lam
    have h3 := sys.kappa_pos
    positivity
  refine ⟨ε / L, div_pos hε hL, fun ⟨x', lam'⟩ hp ↦ ?_⟩
  have hx : dist x' x < ε / L := (le_max_left (dist x' x) (dist lam' lam)).trans_lt hp
  have hlam : dist lam' lam < ε / L := (le_max_right (dist x' x) (dist lam' lam)).trans_lt hp
  rw [dist_eq_norm] at hx ⊢
  rw [Real.dist_eq] at hlam
  calc ‖sys.F x' s lam' - sys.F x s lam‖
      = ‖(sys.F x' s lam' - sys.F x s lam') + (sys.F x s lam' - sys.F x s lam)‖ := by
          congr 1; abel
    _ ≤ ‖sys.F x' s lam' - sys.F x s lam'‖ + ‖sys.F x s lam' - sys.F x s lam‖ :=
          norm_add_le _ _
    _ ≤ (sys.kappa * sys.L₃) * ‖x' - x‖ + sys.L_lam * |lam' - lam| :=
          add_le_add (sys.norm_F_sub_le x' x s lam') (sys.hF_lip_lam x s lam' lam)
    _ ≤ (sys.kappa * sys.L₃) * (ε / L) + sys.L_lam * (ε / L) := by
          gcongr
          · exact mul_nonneg sys.kappa_pos.le sys.hL₃
          · exact sys.hL_lam
    _ < L * (ε / L) := by
          have hε_pos : 0 < ε / L := div_pos hε hL
          nlinarith
    _ = ε := mul_div_cancel₀ ε hL.ne'

/-- Joint continuity of `f : WeightedSupFun ι v → ℝ`. -/
lemma continuous_f : Continuous sys.f := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (sys.L₄ + 1), div_pos hε (by linarith [sys.hL₄]), fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hy
  calc |sys.f y - sys.f x| ≤ sys.L₄ * ‖y - x‖ := sys.hf_lip y x
    _ ≤ sys.L₄ * (ε / (sys.L₄ + 1)) := mul_le_mul_of_nonneg_left hy.le sys.hL₄
    _ < (sys.L₄ + 1) * (ε / (sys.L₄ + 1)) := by
        have hpos : 0 < ε / (sys.L₄ + 1) := div_pos hε (by linarith [sys.hL₄])
        nlinarith
    _ = ε := mul_div_cancel₀ ε (by linarith [sys.hL₄])

/-- Continuity of `Γ : ℝ → ℝ`. -/
lemma continuous_Γ : Continuous sys.Γ :=
  Metric.continuous_iff.mpr fun u ε hε ↦ ⟨ε, hε, fun w hw ↦ by
    rw [Real.dist_eq] at hw ⊢
    exact (sys.hΓ_lip w u).trans_lt hw⟩

/-- Joint adaptedness of `(fastIter n, slowIter n)` to the filtration `ℱ n`. -/
theorem measurable_fastIter_and_slowIter (n : ℕ) :
    Measurable[sys.ℱ n] (sys.fastIter n) ∧ Measurable[sys.ℱ n] (sys.slowIter n) := by
  induction n with
  | zero => exact ⟨sys.hx₀_meas, sys.hlam₀_meas⟩
  | @succ k ih =>
    rcases ih with ⟨hxk, hlamk⟩
    exact measurable_pair_step_aux (sys.ℱ k) (sys.ℱ (k + 1)) (sys.ℱ.mono (Nat.le_succ k))
      sys.F (sys.M (k + 1)) sys.f sys.Γ (sys.a k) (sys.a' k) (sys.Y k)
      (sys.fastIter k) (sys.slowIter k) sys.continuous_F_uncurry sys.continuous_f
      sys.continuous_Γ (sys.hY_meas k) hxk hlamk (sys.hM_meas (k + 1)) (sys.hM_cont (k + 1))

lemma measurable_fastIter (n : ℕ) : Measurable[sys.ℱ n] (sys.fastIter n) :=
  (sys.measurable_fastIter_and_slowIter n).1

lemma measurable_slowIter (n : ℕ) : Measurable[sys.ℱ n] (sys.slowIter n) :=
  (sys.measurable_fastIter_and_slowIter n).2

/-- Almost-sure universal componentwise bound on `M_n(ω, x)` across all `x : WeightedSupFun ι v`,
obtained from pointwise a.s. bounds on a countable dense subset and continuity of `M_n(ω)`. -/
lemma ae_forall_abs_M_le (n : ℕ) (ℓ : ι) :
    ∀ᵐ ω ∂sys.μ, ∀ x : WeightedSupFun ι v, |sys.M n ω x ℓ| ≤ sys.K₀ * (1 + ‖x‖) := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (WeightedSupFun ι v)
  have hD_ae : ∀ᵐ ω ∂sys.μ, ∀ q ∈ D, |sys.M n ω q ℓ| ≤ sys.K₀ * (1 + ‖q‖) := by
    rw [ae_ball_iff hD_cnt]
    intro q _
    exact sys.hM_bd n q ℓ
  filter_upwards [hD_ae] with ω hω x
  have hcont1 : Continuous (fun y : WeightedSupFun ι v ↦ |sys.M n ω y ℓ|) :=
    ((WeightedSupFun.continuous_apply ℓ).comp (sys.hM_cont n ω)).abs
  have hcont2 : Continuous (fun y : WeightedSupFun ι v ↦ sys.K₀ * (1 + ‖y‖)) :=
    continuous_const.mul (continuous_const.add continuous_norm)
  have hclosed : IsClosed {y : WeightedSupFun ι v | |sys.M n ω y ℓ| ≤ sys.K₀ * (1 + ‖y‖)} :=
    isClosed_le hcont1 hcont2
  have hsub : D ⊆ {y : WeightedSupFun ι v | |sys.M n ω y ℓ| ≤ sys.K₀ * (1 + ‖y‖)} :=
    fun q hq ↦ hω q hq
  exact hclosed.closure_subset (closure_mono hsub (hD_dense x))

/-- Almost-sure universal norm bound on `M_n(ω, x)` across all `x : WeightedSupFun ι v`. -/
lemma ae_forall_norm_M_le (n : ℕ) :
    ∀ᵐ ω ∂sys.μ, ∀ x : WeightedSupFun ι v,
      ‖sys.M n ω x‖ ≤ sys.kappa * (sys.K₀ * (1 + ‖x‖)) := by
  have hall : ∀ᵐ ω ∂sys.μ, ∀ ℓ : ι, ∀ x : WeightedSupFun ι v,
      |sys.M n ω x ℓ| ≤ sys.K₀ * (1 + ‖x‖) :=
    ae_all_iff.mpr fun ℓ ↦ sys.ae_forall_abs_M_le n ℓ
  filter_upwards [hall] with ω hω x
  rw [sys.kappa_def]
  exact norm_le_saKappa_mul_of_abs_le _
    (mul_nonneg sys.hK₀ (by linarith [norm_nonneg x])) fun ℓ ↦ hω ℓ x

/-- Almost-sure envelope bound along the coupled trajectory `(x_k, Y_k, λ_k)` for all `k ≥ 1`. -/
lemma ae_norm_F_add_M_le {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂sys.μ,
      ‖sys.F (sys.fastIter k ω) (sys.Y k ω) (sys.slowIter k ω) +
        sys.M (k + 1) ω (sys.fastIter k ω)‖ ≤ sys.K + sys.α * ‖sys.fastIter k ω‖ := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (WeightedSupFun ι v)
  have h_ae : ∀ᵐ ω ∂sys.μ, ∀ q ∈ D, ∀ r : ℚ,
      (r : ℝ) ∈ Set.Icc (-sys.g) sys.g →
        ‖sys.F q (sys.Y k ω) r + sys.M (k + 1) ω q‖ ≤ sys.K + sys.α * ‖q‖ := by
    rw [ae_ball_iff hD_cnt]
    intro q _
    rw [ae_all_iff]
    intro r
    by_cases hr : (r : ℝ) ∈ Set.Icc (-sys.g) sys.g
    · exact (sys.hF_tilde k q r hr).mono fun ω hω _ ↦ hω
    · exact ae_of_all sys.μ fun _ hmem ↦ absurd hmem hr
  filter_upwards [h_ae] with ω hω
  set s : S := sys.Y k ω
  set x : WeightedSupFun ι v := sys.fastIter k ω
  set lam : ℝ := sys.slowIter k ω
  have hlam_mem : lam ∈ Set.Icc (-sys.g) sys.g := sys.slowIter_mem_Icc hk ω
  have hcont : Continuous (fun p : WeightedSupFun ι v × ℝ ↦
      ‖sys.F p.1 s p.2 + sys.M (k + 1) ω p.1‖) :=
    ((sys.continuous_F_uncurry s).add ((sys.hM_cont (k + 1) ω).comp continuous_fst)).norm
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hcont_rhs : Continuous (fun p : WeightedSupFun ι v × ℝ ↦ sys.K + sys.α * ‖p.1‖) :=
    continuous_const.add (continuous_const.mul (continuous_norm.comp continuous_fst))
  obtain ⟨δ₁, hδ₁, hball₁⟩ :=
    Metric.continuous_iff.mp hcont (x, lam) (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hball₂⟩ :=
    Metric.continuous_iff.mp hcont_rhs (x, lam) (ε / 2) (half_pos hε)
  set δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨q, hqD, hqx⟩ := hD_dense.exists_dist_lt x hδ
  have hg1_pos : 0 < 4 * (sys.g + 1) := by linarith [sys.hg]
  set t : ℝ := min (1 / 2) (δ / (4 * (sys.g + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ hg1_pos)
  have ht_le : t ≤ 1 / 2 := min_le_left _ _
  set y : ℝ := (1 - t) * lam
  have hy_lo : -sys.g < y := by nlinarith [hlam_mem.1, sys.hg]
  have hy_hi : y < sys.g := by nlinarith [hlam_mem.2, sys.hg]
  have hy_lam : |y - lam| ≤ δ / 4 := by
    rw [show y - lam = -t * lam by ring, abs_mul, abs_neg, abs_of_pos ht_pos]
    have hlam_abs : |lam| ≤ sys.g := abs_le.mpr hlam_mem
    have ht_le2 : t ≤ δ / (4 * (sys.g + 1)) := min_le_right _ _
    have hg_le : sys.g ≤ sys.g + 1 := le_add_of_nonneg_right zero_le_one
    calc t * |lam| ≤ (δ / (4 * (sys.g + 1))) * sys.g :=
          mul_le_mul ht_le2 hlam_abs (abs_nonneg _) (div_pos hδ hg1_pos).le
      _ ≤ (δ / (4 * (sys.g + 1))) * (sys.g + 1) :=
          mul_le_mul_of_nonneg_left hg_le (div_pos hδ hg1_pos).le
      _ = δ / 4 := by field_simp [(by linarith [sys.hg] : sys.g + 1 ≠ 0)]
  have hlt_max : max (-sys.g) (y - δ / 4) < min sys.g (y + δ / 4) :=
    max_lt (lt_min (by linarith [sys.hg]) (by linarith)) (lt_min (by linarith) (by linarith))
  obtain ⟨r, hr_lo, hr_hi⟩ := exists_rat_btwn hlt_max
  have hr_mem : (r : ℝ) ∈ Set.Icc (-sys.g) sys.g :=
    ⟨(le_max_left (-sys.g) (y - δ / 4)).trans hr_lo.le,
     hr_hi.le.trans (min_le_left sys.g (y + δ / 4))⟩
  have hr_y : |(r : ℝ) - y| ≤ δ / 4 := abs_le.mpr
    ⟨by linarith [le_max_right (-sys.g) (y - δ / 4)],
     by linarith [min_le_right sys.g (y + δ / 4)]⟩
  have hr_lam : dist ((r : ℝ)) lam < δ := by
    rw [Real.dist_eq]
    calc |(r : ℝ) - lam| ≤ |(r : ℝ) - y| + |y - lam| := abs_sub_le _ _ _
      _ ≤ δ / 4 + δ / 4 := add_le_add hr_y hy_lam
      _ < δ := by linarith
  have hp_dist : dist (q, (r : ℝ)) (x, lam) < δ :=
    max_lt (dist_comm x q ▸ hqx) hr_lam
  have h1 : ‖sys.F x s lam + sys.M (k + 1) ω x‖ ≤
      ‖sys.F q s r + sys.M (k + 1) ω q‖ + ε / 2 := by
    have hd := hball₁ (q, (r : ℝ)) (hp_dist.trans_le (min_le_left _ _))
    rw [Real.dist_eq] at hd
    linarith [le_abs_self (‖sys.F x s lam + sys.M (k + 1) ω x‖ -
      ‖sys.F q s r + sys.M (k + 1) ω q‖), abs_sub_comm ‖sys.F q s r + sys.M (k + 1) ω q‖
      ‖sys.F x s lam + sys.M (k + 1) ω x‖]
  have h2 : sys.K + sys.α * ‖q‖ ≤ sys.K + sys.α * ‖x‖ + ε / 2 := by
    have hd := hball₂ (q, (r : ℝ)) (hp_dist.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at hd
    linarith [le_abs_self ((sys.K + sys.α * ‖q‖) - (sys.K + sys.α * ‖x‖))]
  exact h1.trans ((add_le_add (hω q hqD r hr_mem) le_rfl).trans (by linarith))

/-- **Lemma 1 (`Bound_x_n`, `main.tex:254-256`)**: almost-sure uniform bound on the fast-timescale
iterates `‖x_n‖ ≤ ‖x_N‖ + K / (1 - α)` for all `n ≥ N`. -/
theorem ae_norm_fastIter_le :
    ∀ᵐ ω ∂sys.μ, ∀ n ≥ sys.threshold,
      ‖sys.fastIter n ω‖ ≤ ‖sys.fastIter sys.threshold ω‖ + sys.K / (1 - sys.α) := by
  refine ae_norm_saFastIter_le sys.F sys.M sys.f sys.Γ sys.a sys.a' sys.Y sys.x₀ sys.lam₀
    sys.hα_nn sys.hα_lt sys.hK sys.threshold
    (fun k _ ↦ sys.ha_nn k) (fun k hk ↦ sys.step_le_one_of_threshold_le hk)
    fun k hk ↦ sys.ae_norm_F_add_M_le (sys.one_le_threshold.trans hk)

/-- Supremum formulation of Lemma 1 (`Bound_x_n`): `⨆ n ≥ N, ‖x_n‖ ≤ ‖x_N‖ + K / (1 - α)` a.s. -/
theorem ae_iSup_norm_fastIter_le :
    ∀ᵐ ω ∂sys.μ,
      (⨆ n : {n : ℕ // sys.threshold ≤ n}, ‖sys.fastIter n.1 ω‖) ≤
        ‖sys.fastIter sys.threshold ω‖ + sys.K / (1 - sys.α) := by
  filter_upwards [sys.ae_norm_fastIter_le] with ω hω
  exact ciSup_le fun ⟨n, hn⟩ ↦ hω n hn

/-- Almost-sure deterministic norm bound `‖x_k‖ ≤ R_k` for every individual index `k : ℕ` when
`x₀` and `λ₀` are essentially bounded (`MemLp · ∞ μ`). -/
lemma exists_ae_norm_fastIter_le
    (hx₀_lp : MemLp sys.x₀ ∞ sys.μ) (hlam₀_lp : MemLp sys.lam₀ ∞ sys.μ) (k : ℕ) :
    ∃ R_k ≥ 0,
      (∀ᵐ ω ∂sys.μ, ‖sys.fastIter k ω‖ ≤ R_k) ∧
      (∀ᵐ ω ∂sys.μ, |sys.slowIter k ω| ≤ max sys.g (lpNorm sys.lam₀ ∞ sys.μ)) := by
  have hΩ_ne : Nonempty Ω := nonempty_of_isProbabilityMeasure sys.μ
  let s₀ : S := sys.Y 0 (Classical.arbitrary Ω)
  have hS_ne : Finset.univ (α := S).Nonempty := ⟨s₀, Finset.mem_univ s₀⟩
  set R₀ : ℝ := lpNorm sys.x₀ ∞ sys.μ
  have hR₀ : 0 ≤ R₀ := ENNReal.toReal_nonneg
  have hx₀ : ∀ᵐ ω ∂sys.μ, ‖sys.x₀ ω‖ ≤ R₀ := by
    have hlt : eLpNormEssSup sys.x₀ sys.μ < ∞ := by
      simpa [MemLp, eLpNorm_exponent_top hx₀_lp.aestronglyMeasurable] using hx₀_lp
    filter_upwards [ae_le_eLpNormEssSup (f := sys.x₀) (μ := sys.μ)] with ω hω
    dsimp only [R₀, lpNorm]
    rw [eLpNorm_exponent_top hx₀_lp.aestronglyMeasurable]
    simpa [toReal_eNorm] using ENNReal.toReal_mono hlt.ne hω
  set R_lam₀ : ℝ := lpNorm sys.lam₀ ∞ sys.μ
  have hlam₀ : ∀ᵐ ω ∂sys.μ, |sys.lam₀ ω| ≤ R_lam₀ := by
    have hlt : eLpNormEssSup sys.lam₀ sys.μ < ∞ := by
      simpa [MemLp, eLpNorm_exponent_top hlam₀_lp.aestronglyMeasurable] using hlam₀_lp
    filter_upwards [ae_le_eLpNormEssSup (f := sys.lam₀) (μ := sys.μ)] with ω hω
    dsimp only [R_lam₀, lpNorm]
    rw [eLpNorm_exponent_top hlam₀_lp.aestronglyMeasurable]
    simpa [toReal_eNorm, Real.norm_eq_abs] using ENNReal.toReal_mono hlt.ne hω
  set M_F₀ : ℝ := Finset.univ.sup' hS_ne (fun s : S ↦ ‖sys.F 0 s 0‖)
  have hM_F₀ : 0 ≤ M_F₀ :=
    le_trans (norm_nonneg _) (Finset.le_sup' (fun s : S ↦ ‖sys.F 0 s 0‖) (Finset.mem_univ s₀))
  induction k with
  | zero =>
    refine ⟨R₀, hR₀, hx₀, ?_⟩
    filter_upwards [hlam₀] with ω hω
    exact hω.trans (le_max_right _ _)
  | @succ k ih =>
    rcases ih with ⟨R_k, hR_k, hxk_bd, hlamk_bd⟩
    set M_lam : ℝ := max sys.g R_lam₀
    have hM_lam : 0 ≤ M_lam := le_trans sys.hg.le (le_max_left _ _)
    set R_next : ℝ :=
      |1 - sys.a k| * R_k +
        sys.a k * (M_F₀ + (sys.kappa * sys.L₃) * R_k + sys.L_lam * M_lam +
          sys.kappa * (sys.K₀ * (1 + R_k)))
    have h1 := sys.ha_nn k
    have h2 : 0 ≤ sys.kappa * sys.L₃ := mul_nonneg sys.kappa_pos.le sys.hL₃
    have h3 := sys.hL_lam
    have h4 : 0 ≤ sys.kappa * (sys.K₀ * (1 + R_k)) :=
      mul_nonneg sys.kappa_pos.le (mul_nonneg sys.hK₀ (by linarith))
    have hR_next : 0 ≤ R_next :=
      add_nonneg (mul_nonneg (abs_nonneg _) hR_k)
        (mul_nonneg h1 (add_nonneg (add_nonneg (add_nonneg hM_F₀ (mul_nonneg h2 hR_k))
          (mul_nonneg h3 hM_lam)) h4))
    refine ⟨R_next, hR_next, ?_, ?_⟩
    · filter_upwards [hxk_bd, hlamk_bd, sys.ae_forall_norm_M_le (k + 1)] with ω hωx hωlam hωM
      have hF_bd : ‖sys.F (sys.fastIter k ω) (sys.Y k ω) (sys.slowIter k ω)‖ ≤
          M_F₀ + (sys.kappa * sys.L₃) * R_k + sys.L_lam * M_lam := by
        calc ‖sys.F (sys.fastIter k ω) (sys.Y k ω) (sys.slowIter k ω)‖
            = ‖(sys.F (sys.fastIter k ω) (sys.Y k ω) (sys.slowIter k ω) -
                sys.F 0 (sys.Y k ω) (sys.slowIter k ω)) +
                (sys.F 0 (sys.Y k ω) (sys.slowIter k ω) - sys.F 0 (sys.Y k ω) 0) +
                sys.F 0 (sys.Y k ω) 0‖ := by congr 1; abel
          _ ≤ ‖sys.F (sys.fastIter k ω) (sys.Y k ω) (sys.slowIter k ω) -
                sys.F 0 (sys.Y k ω) (sys.slowIter k ω)‖ +
                ‖sys.F 0 (sys.Y k ω) (sys.slowIter k ω) - sys.F 0 (sys.Y k ω) 0‖ +
                ‖sys.F 0 (sys.Y k ω) 0‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ (sys.kappa * sys.L₃) * ‖sys.fastIter k ω - 0‖ +
                sys.L_lam * |sys.slowIter k ω - 0| + M_F₀ :=
              add_le_add
                (add_le_add (sys.norm_F_sub_le _ _ _ _) (sys.hF_lip_lam _ _ _ _))
                (Finset.le_sup' (fun s : S ↦ ‖sys.F 0 s 0‖) (Finset.mem_univ _))
          _ ≤ (sys.kappa * sys.L₃) * R_k + sys.L_lam * M_lam + M_F₀ := by
              rw [sub_zero, sub_zero]
              gcongr
          _ = M_F₀ + (sys.kappa * sys.L₃) * R_k + sys.L_lam * M_lam := by ring
      have hM_bd : ‖sys.M (k + 1) ω (sys.fastIter k ω)‖ ≤
          sys.kappa * (sys.K₀ * (1 + R_k)) := by
        refine (hωM (sys.fastIter k ω)).trans ?_
        gcongr
        · exact sys.kappa_pos.le
        · exact sys.hK₀
      rw [sys.fastIter_succ_eq_one_sub]
      calc ‖(1 - sys.a k) • sys.fastIter k ω +
              sys.a k • (sys.F (sys.fastIter k ω) (sys.Y k ω) (sys.slowIter k ω) +
                sys.M (k + 1) ω (sys.fastIter k ω))‖
          ≤ ‖(1 - sys.a k) • sys.fastIter k ω‖ +
              ‖sys.a k • (sys.F (sys.fastIter k ω) (sys.Y k ω) (sys.slowIter k ω) +
                sys.M (k + 1) ω (sys.fastIter k ω))‖ := norm_add_le _ _
        _ = |1 - sys.a k| * ‖sys.fastIter k ω‖ +
              sys.a k * ‖sys.F (sys.fastIter k ω) (sys.Y k ω) (sys.slowIter k ω) +
                sys.M (k + 1) ω (sys.fastIter k ω)‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (sys.ha_nn k)]
        _ ≤ |1 - sys.a k| * R_k +
              sys.a k * (‖sys.F (sys.fastIter k ω) (sys.Y k ω) (sys.slowIter k ω)‖ +
                ‖sys.M (k + 1) ω (sys.fastIter k ω)‖) :=
            add_le_add (mul_le_mul_of_nonneg_left hωx (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sys.ha_nn k))
        _ ≤ R_next := by
            dsimp only [R_next]
            gcongr
    · refine ae_of_all sys.μ fun ω ↦ ?_
      exact (sys.abs_slowIter_le_of_pos (Nat.succ_pos k) ω).trans (le_max_left _ _)

/-- Essential boundedness (`MemLp · ∞ μ`) of every fast iterate `x_k` whenever `x₀` and `λ₀` are
essentially bounded (in particular for deterministic initial conditions). -/
theorem memLp_top_fastIter
    (hx₀ : MemLp sys.x₀ ∞ sys.μ) (hlam₀ : MemLp sys.lam₀ ∞ sys.μ) (k : ℕ) :
    MemLp (sys.fastIter k) ∞ sys.μ := by
  obtain ⟨R_k, _, h_bd, _⟩ := sys.exists_ae_norm_fastIter_le hx₀ hlam₀ k
  have hmeas : Measurable (sys.fastIter k) :=
    (sys.measurable_fastIter k).mono (sys.ℱ.le' k) le_rfl
  exact memLp_top_of_bound hmeas.aestronglyMeasurable R_k h_bd

/-- Uniform deterministic almost-sure iterate norm bound `‖x_n‖ ≤ R_N + K / (1 - α)` for all
`n ≥ N` given any deterministic almost-sure bound `R_N` on `‖x_N‖`. -/
theorem ae_norm_fastIter_le_of_threshold_bound {R_N : ℝ}
    (hRN : ∀ᵐ ω ∂sys.μ, ‖sys.fastIter sys.threshold ω‖ ≤ R_N) :
    ∀ᵐ ω ∂sys.μ, ∀ n ≥ sys.threshold,
      ‖sys.fastIter n ω‖ ≤ R_N + sys.K / (1 - sys.α) := by
  filter_upwards [sys.ae_norm_fastIter_le, hRN] with ω hω hωN n hn
  exact (hω n hn).trans (add_le_add hωN le_rfl)

/-- Uniform almost-sure iterate norm bound `‖x_n‖ ≤ normXThreshold + K / (1 - α)` for all `n ≥ N`
under `MemLp (fastIter N) ∞ μ`. -/
theorem ae_norm_fastIter_le_of_memLp_threshold
    (hxN : MemLp (sys.fastIter sys.threshold) ∞ sys.μ) :
    ∀ᵐ ω ∂sys.μ, ∀ n ≥ sys.threshold,
      ‖sys.fastIter n ω‖ ≤ sys.normXThreshold + sys.K / (1 - sys.α) :=
  sys.ae_norm_fastIter_le_of_threshold_bound (sys.ae_norm_fastIter_threshold_le_normXThreshold hxN)

/-- Integrability of `ω ↦ M (n + 1) ω (X ω)` for any `ℱ_n`-measurable, a.s. bounded `X`. -/
lemma integrable_M_comp_of_ae_bound {n : ℕ} {X : Ω → WeightedSupFun ι v} {R : ℝ}
    (hX : Measurable[sys.ℱ n] X) (hX_bd : ∀ᵐ ω ∂sys.μ, ‖X ω‖ ≤ R) :
    Integrable (fun ω ↦ sys.M (n + 1) ω (X ω)) sys.μ := by
  have hm : Measurable (fun ω ↦ sys.M (n + 1) ω (X ω)) :=
    (sys.measurable_M_comp (Nat.le_succ n) hX).mono (sys.ℱ.le' (n + 1)) le_rfl
  refine Integrable.of_bound hm.aestronglyMeasurable (sys.kappa * (sys.K₀ * (1 + R))) ?_
  filter_upwards [sys.ae_forall_norm_M_le (n + 1), hX_bd] with ω hωM hωX
  refine (hωM (X ω)).trans ?_
  have := sys.kappa_pos.le
  have := sys.hK₀
  gcongr

/-- Martingale-difference vanishing `μ[M_{n+1}(X) | ℱ_n] =ᵐ 0` for any `ℱ_n`-measurable,
almost-surely bounded random vector `X`, proved via bounded simple-function approximation and
dominated convergence. -/
theorem condExp_M_comp_ae_eq_zero {n : ℕ} {X : Ω → WeightedSupFun ι v} {R : ℝ} (hR : 0 ≤ R)
    (hX : Measurable[sys.ℱ n] X) (hX_bd : ∀ᵐ ω ∂sys.μ, ‖X ω‖ ≤ R) :
    sys.μ[fun ω ↦ sys.M (n + 1) ω (X ω) | sys.ℱ n] =ᵐ[sys.μ] 0 := by
  classical
  obtain ⟨Xb, Y_seq, S_fin, hXb_meas, hXb_eq, hXb_norm, hY_meas, hY_norm, hY_tend, hY_pre,
    hY_mem⟩ := exists_approx_bounded_aux (sys.ℱ n) hR hX
  have hXb_ae : (fun ω ↦ sys.M (n + 1) ω (Xb ω)) =ᵐ[sys.μ] fun ω ↦ sys.M (n + 1) ω (X ω) := by
    filter_upwards [hX_bd] with ω hω
    rw [hXb_eq ω hω]
  have hint_Xb : Integrable (fun ω ↦ sys.M (n + 1) ω (Xb ω)) sys.μ :=
    sys.integrable_M_comp_of_ae_bound hXb_meas (ae_of_all sys.μ hXb_norm)
  have hce_Xb : sys.μ[fun ω ↦ sys.M (n + 1) ω (Xb ω) | sys.ℱ n] =ᵐ[sys.μ] 0 := by
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq (sys.ℱ.le' n) hint_Xb
      (fun _ _ _ ↦ integrableOn_zero) (fun A hA _ ↦ ?_) aestronglyMeasurable_zero
    simp only [Pi.zero_apply, integral_zero]
    have hs_tend : ∀ ω, Tendsto (fun p ↦ sys.M (n + 1) ω (Y_seq p ω)) atTop
        (𝓝 (sys.M (n + 1) ω (Xb ω))) := fun ω ↦
      (sys.hM_cont (n + 1) ω).continuousAt.tendsto.comp (hY_tend ω)
    have hs_int_zero : ∀ p, ∫ ω in A, sys.M (n + 1) ω (Y_seq p ω) ∂sys.μ = 0 := fun p ↦ by
      have heq : (fun ω ↦ sys.M (n + 1) ω (Y_seq p ω)) =
          fun ω ↦ ∑ y ∈ S_fin p, {ω' | Y_seq p ω' = y}.indicator
            (fun ω' ↦ sys.M (n + 1) ω' y) ω := by
        ext ω
        rw [Finset.sum_eq_single (Y_seq p ω)]
        · simp
        · intro y _ hy; simp [Set.indicator_of_notMem, hy.symm]
        · intro hmem; exact False.elim (hmem (hY_mem p ω))
      have hint_ind : ∀ y ∈ S_fin p, IntegrableOn
          ({ω' | Y_seq p ω' = y}.indicator (fun ω' ↦ sys.M (n + 1) ω' y)) A sys.μ := fun y _ ↦ by
        have hm_pre : MeasurableSet {ω' | Y_seq p ω' = y} := sys.ℱ.le' n _ (hY_pre p y)
        exact (((sys.hM_mds y).integrable n).indicator hm_pre).integrableOn
      rw [heq, integral_finsetSum (S_fin p) hint_ind]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hm_pre_n : MeasurableSet[sys.ℱ n] {ω' | Y_seq p ω' = y} := hY_pre p y
      have hm_pre : MeasurableSet {ω' | Y_seq p ω' = y} := sys.ℱ.le' n _ hm_pre_n
      rw [setIntegral_indicator hm_pre]
      have hAB_n : MeasurableSet[sys.ℱ n] (A ∩ {ω' | Y_seq p ω' = y}) :=
        @MeasurableSet.inter Ω (sys.ℱ n) A {ω' | Y_seq p ω' = y} hA hm_pre_n
      rw [← setIntegral_condExp (sys.ℱ.le' n) ((sys.hM_mds y).integrable n) hAB_n]
      calc ∫ ω in A ∩ {ω' | Y_seq p ω' = y},
              sys.μ[fun ω' ↦ sys.M (n + 1) ω' y | sys.ℱ n] ω ∂sys.μ
          = ∫ _ω in A ∩ {ω' | Y_seq p ω' = y}, (0 : WeightedSupFun ι v) ∂sys.μ :=
            setIntegral_congr_ae (sys.ℱ.le' n _ hAB_n)
              (((sys.hM_mds y).condExp_ae_eq_zero n).mono fun _ hω _ ↦ hω)
        _ = 0 := integral_zero _ _
    set B_const : ℝ := sys.kappa * (sys.K₀ * (1 + R))
    have hdom_ae : ∀ p, ∀ᵐ ω ∂sys.μ.restrict A, ‖sys.M (n + 1) ω (Y_seq p ω)‖ ≤ B_const :=
        fun p ↦ by
      refine ae_restrict_of_ae ?_
      filter_upwards [sys.ae_forall_norm_M_le (n + 1)] with ω hωM
      refine (hωM (Y_seq p ω)).trans ?_
      dsimp only [B_const]
      have := sys.kappa_pos.le
      have := sys.hK₀
      have := hY_norm p ω
      gcongr
    have hasm : ∀ p, AEStronglyMeasurable (fun ω ↦ sys.M (n + 1) ω (Y_seq p ω))
        (sys.μ.restrict A) := fun p ↦
      ((sys.measurable_M_comp (Nat.le_succ n) (hY_meas p)).mono
        (sys.ℱ.le' (n + 1)) le_rfl).aestronglyMeasurable
    have htend_int := tendsto_integral_of_dominated_convergence (μ := sys.μ.restrict A)
      (fun _ ↦ B_const) hasm (integrable_const B_const) hdom_ae (ae_of_all _ hs_tend)
    have htend_zero : Tendsto (fun p ↦ ∫ ω in A, sys.M (n + 1) ω (Y_seq p ω) ∂sys.μ) atTop
        (𝓝 (0 : WeightedSupFun ι v)) := by
      simpa only [hs_int_zero] using tendsto_const_nhds
    exact tendsto_nhds_unique htend_zero htend_int
  exact (condExp_congr_ae hXb_ae.symm).trans hce_Xb

/-- Coordinatewise conditional-mean vanishing `μ[fun ω ↦ M_{n+1}(ω, X ω) ℓ | ℱ_n] =ᵐ 0` for any
`ℱ_n`-measurable, almost-surely bounded random vector `X` and coordinate `ℓ : ι`. -/
theorem condExp_M_comp_apply_ae_eq_zero {n : ℕ} {X : Ω → WeightedSupFun ι v} {R : ℝ} (hR : 0 ≤ R)
    (hX : Measurable[sys.ℱ n] X) (hX_bd : ∀ᵐ ω ∂sys.μ, ‖X ω‖ ≤ R) (ℓ : ι) :
    sys.μ[fun ω ↦ sys.M (n + 1) ω (X ω) ℓ | sys.ℱ n] =ᵐ[sys.μ] 0 := by
  let projCLM : WeightedSupFun ι v →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.proj ℓ).comp (WeightedSupFun.toFunLinearEquiv ι v).toLinearMap)
  have hint := sys.integrable_M_comp_of_ae_bound hX hX_bd
  have hcomm := projCLM.comp_condExp_comm (m := sys.ℱ n) hint
  have hzero := sys.condExp_M_comp_ae_eq_zero hR hX hX_bd
  filter_upwards [hcomm.symm, hzero] with ω hω1 hω2
  change (sys.μ[projCLM ∘ fun ω' ↦ sys.M (n + 1) ω' (X ω') | sys.ℱ n]) ω = 0
  rw [hω1]
  simp [Function.comp_apply, hω2]

end IterateBounds

end CoupledMarkovSA

end Papers.arxiv_2206_03328
