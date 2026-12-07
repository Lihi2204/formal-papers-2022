module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Sarantsev, "IID Time Series
   Testing", arXiv:2203.10405, https://arxiv.org/abs/2203.10405. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10405.AppendixCumulant
public import Papers.arxiv_2203_10405.CovarianceCLT
public import TauCeti.Probability.Independence.DisjointBlocks
public import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.StrongLaw

/-!
# Lag-Product Martingale Difference Array CLT (`arXiv:2203.10405v2`)

This module constructs the stationary lag-product martingale difference array and proves its
univariate central limit theorem used in the Cramér–Wold proof of Theorem 1 (`\label{thm:main-cov}`,
`testing.tex:142-171`) of Andrey Sarantsev, *"IID Time Series Testing"* (`arXiv:2203.10405v2`):

1. **$L^2$ Moment Identities and Convergence-in-Probability Utilities**:
   * `integral_sum_centeredRV_sq` and `integral_sum_centeredRV_lag_prod_sq`: exact second-moment
     identities for finite sums of centered test functions and positive-lag products.
   * Markov and algebraic convergence-in-probability helpers.
2. **Lag-Product Martingale Difference Array**:
   * `lagFiltration`, `lagMartingaleDiff`, and `lagMartingaleCoeff`.
   * Verification of `IsMartingaleDiffArray`, `IsUncondLindebergArray`, and convergence in
     probability of the predictable quadratic variation to the Kronecker quadratic form
     $u^\top (I_K \otimes \mathbf{Q}) u$.
   * `tendstoInDistribution_lagMartingale_sum`: univariate martingale CLT for the scaled
     lag-product sum.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real
open scoped ENNReal Kronecker MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2203_10405

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma integrable_finset_sum_aux {ι : Type*} (s : Finset ι) {g : ι → Ω → ℝ}
    (hg : ∀ i ∈ s, Integrable (g i) P) : Integrable (fun ω ↦ ∑ i ∈ s, g i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp_rw [Finset.sum_empty]
    exact integrable_zero Ω ℝ P
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma integral_finset_sum_aux {ι : Type*} (s : Finset ι) {g : ι → Ω → ℝ}
    (hg : ∀ i ∈ s, Integrable (g i) P) :
    ∫ ω, (∑ i ∈ s, g i ω) ∂P = ∑ i ∈ s, ∫ ω, g i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)]

private lemma memLp_finset_sum_aux {ι : Type*} (s : Finset ι) {p : ℝ≥0∞} {g : ι → Ω → ℝ}
    (hg : ∀ i ∈ s, MemLp (g i) p P) : MemLp (fun ω ↦ ∑ i ∈ s, g i ω) p P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp_rw [Finset.sum_empty]
    exact (MemLp.zero (p := p) (μ := P) : MemLp (0 : Ω → ℝ) p P)
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

omit [MeasurableSpace Ω] in
private lemma condExp_finset_sum_aux {ι : Type*} (m' : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) P) :
    P[fun ω ↦ ∑ i ∈ s, g i ω | m'] =ᵐ[P] fun ω ↦ ∑ i ∈ s, P[g i | m'] ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp_rw [Finset.sum_empty]
    exact (condExp_zero (μ := P) (m := m') (E := ℝ)).eventuallyEq
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    have hadd := condExp_add (m := m') (hg a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))
    have hfun : (fun ω ↦ g a ω + ∑ i ∈ s, g i ω) = g a + fun ω ↦ ∑ i ∈ s, g i ω := rfl
    filter_upwards [hadd, ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)] with ω h1 h2
    simp only [Pi.add_apply] at h1
    rw [hfun, h1, h2]

/-! ### 1. $L^2$ Moment Identities and Convergence-in-Probability Utilities -/

section SecondMomentsAndInProb

/-- Exact second moment of a finite sum of centered i.i.d. test functions:
$\mathbb{E}[(\sum_{t \in S} Y_{t, i})^2] = |S|\, Q(f_i, f_i)$. -/
lemma integral_sum_centeredRV_sq [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (i : Fin m) (S : Finset ℕ) :
    ∫ ω, (∑ t ∈ S, centeredRV (fun ω' ↦ f i (X t ω')) P ω) ^ 2 ∂P =
      (S.card : ℝ) * theoreticalCov X P (f i) (f i) := by
  have hexp : ∀ ω : Ω, (∑ t ∈ S, centeredRV (fun ω' ↦ f i (X t ω')) P ω) ^ 2 =
      ∑ t ∈ S, ∑ s ∈ S, centeredRV (fun ω' ↦ f i (X t ω')) P ω *
        centeredRV (fun ω' ↦ f i (X s ω')) P ω := fun ω ↦ by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]
  have hint_pair (t s : ℕ) :
      Integrable (fun ω ↦ centeredRV (fun ω' ↦ f i (X t ω')) P ω *
        centeredRV (fun ω' ↦ f i (X s ω')) P ω) P :=
    (memLp_centeredRV (hf.memLp_two_time hX i t)).integrable_mul
      (memLp_centeredRV (hf.memLp_two_time hX i s))
  have hint_inner (t : ℕ) :
      Integrable (fun ω ↦ ∑ s ∈ S, centeredRV (fun ω' ↦ f i (X t ω')) P ω *
        centeredRV (fun ω' ↦ f i (X s ω')) P ω) P :=
    integrable_finset_sum_aux S fun s _ ↦ hint_pair t s
  rw [integral_finset_sum_aux S fun t _ ↦ hint_inner t]
  have hterm : ∀ t ∈ S,
      (∫ ω, ∑ s ∈ S, centeredRV (fun ω' ↦ f i (X t ω')) P ω *
          centeredRV (fun ω' ↦ f i (X s ω')) P ω ∂P) =
        theoreticalCov X P (f i) (f i) := by
    intro t ht
    rw [integral_finset_sum_aux S fun s _ ↦ hint_pair t s]
    simp_rw [integral_centeredRV_time_mul_eq hX hf i i]
    rw [Finset.sum_ite_eq S t]
    simp [ht]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

/-- Exact second moment of a finite sum of positive-lag centered products: for $L \ge 1$,
$\mathbb{E}[(\sum_{t \in S} Y_{t, i} Y_{t+L, j})^2] = |S|\, Q(f_i, f_i)\, Q(f_j, f_j)$. -/
lemma integral_sum_centeredRV_lag_prod_sq [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (i j : Fin m) {L : ℕ} (hL : 1 ≤ L) (S : Finset ℕ) :
    ∫ ω, (∑ t ∈ S, centeredRV (fun ω' ↦ f i (X t ω')) P ω *
      centeredRV (fun ω' ↦ f j (X (t + L) ω')) P ω) ^ 2 ∂P =
      (S.card : ℝ) * (theoreticalCov X P (f i) (f i) * theoreticalCov X P (f j) (f j)) := by
  have hexp : ∀ ω : Ω,
      (∑ t ∈ S, centeredRV (fun ω' ↦ f i (X t ω')) P ω *
        centeredRV (fun ω' ↦ f j (X (t + L) ω')) P ω) ^ 2 =
      ∑ t ∈ S, ∑ s ∈ S,
        centeredRV (fun ω' ↦ f i (X t ω')) P ω *
          centeredRV (fun ω' ↦ f j (X (t + L) ω')) P ω *
          centeredRV (fun ω' ↦ f i (X s ω')) P ω *
          centeredRV (fun ω' ↦ f j (X (s + L) ω')) P ω := fun ω ↦ by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  simp_rw [hexp]
  have hint_prod (t s : ℕ) :
      Integrable (fun ω ↦ centeredRV (fun ω' ↦ f i (X t ω')) P ω *
        centeredRV (fun ω' ↦ f j (X (t + L) ω')) P ω *
        centeredRV (fun ω' ↦ f i (X s ω')) P ω *
        centeredRV (fun ω' ↦ f j (X (s + L) ω')) P ω) P := by
    have h1 := (memLp_two_centeredRV_mul hX hf i j t (t + L)).integrable_mul
      (memLp_two_centeredRV_mul hX hf i j s (s + L))
    exact h1.congr (.of_forall fun ω ↦ by simp only [Pi.mul_apply]; ring)
  rw [integral_finset_sum_aux S fun t _ ↦ integrable_finset_sum_aux S fun s _ ↦ hint_prod t s]
  have hterm : ∀ t ∈ S,
      (∫ ω, ∑ s ∈ S,
          centeredRV (fun ω' ↦ f i (X t ω')) P ω *
            centeredRV (fun ω' ↦ f j (X (t + L) ω')) P ω *
            centeredRV (fun ω' ↦ f i (X s ω')) P ω *
            centeredRV (fun ω' ↦ f j (X (s + L) ω')) P ω ∂P) =
        theoreticalCov X P (f i) (f i) * theoreticalCov X P (f j) (f j) := by
    intro t ht
    rw [integral_finset_sum_aux S fun s _ ↦ hint_prod t s]
    have h1 : ∀ s ∈ S,
        (∫ ω, centeredRV (fun ω' ↦ f i (X t ω')) P ω *
            centeredRV (fun ω' ↦ f j (X (t + L) ω')) P ω *
            centeredRV (fun ω' ↦ f i (X s ω')) P ω *
            centeredRV (fun ω' ↦ f j (X (s + L) ω')) P ω ∂P) =
          if t = s then
            theoreticalCov X P (f i) (f i) * theoreticalCov X P (f j) (f j)
          else 0 := fun s _ ↦ by
      rw [integral_centeredRV_lag_four_prod_eq hX hf i j i j t s hL hL]
      simp
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq S t]
    simp [ht]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

/-- $L^1$ convergence to $0$ implies convergence to $0$ in probability. -/
lemma tendsto_measureReal_abs_ge_of_tendsto_integral_abs
    {R : ℕ → Ω → ℝ} (hint : ∀ᶠ N in atTop, Integrable (fun ω ↦ |R N ω|) P)
    (hlim : Tendsto (fun N ↦ ∫ ω, |R N ω| ∂P) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ P.real {ω | ε ≤ |R N ω|}) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa using hlim.const_mul ε⁻¹)
  filter_upwards [hint] with N hN
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦ abs_nonneg (R N ω)) hN ε
  rw [Measure.real_def]
  calc (P {ω | ε ≤ |R N ω|}).toReal
      = ε⁻¹ * (ε * (P {ω | ε ≤ |R N ω|}).toReal) := by field_simp [hε.ne']
    _ ≤ ε⁻¹ * ∫ ω, |R N ω| ∂P := mul_le_mul_of_nonneg_left hmark (inv_nonneg.mpr hε.le)

/-- $L^2$ convergence to $0$ implies convergence to $0$ in probability. -/
lemma tendsto_measureReal_abs_ge_of_tendsto_integral_sq [IsFiniteMeasure P]
    {R : ℕ → Ω → ℝ} (hint : ∀ᶠ N in atTop, Integrable (fun ω ↦ (R N ω) ^ 2) P)
    (hlim : Tendsto (fun N ↦ ∫ ω, (R N ω) ^ 2 ∂P) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ P.real {ω | ε ≤ |R N ω|}) atTop (𝓝 0) := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa using hlim.const_mul (ε ^ 2)⁻¹)
  filter_upwards [hint] with N hN
  have hsub : {ω | ε ≤ |R N ω|} ⊆ {ω | ε ^ 2 ≤ (R N ω) ^ 2} := fun ω hω ↦ by
    have h1 : ε ≤ |R N ω| := hω
    calc ε ^ 2 ≤ |R N ω| ^ 2 := sq_le_sq' (by linarith [abs_nonneg (R N ω)]) h1
      _ = (R N ω) ^ 2 := sq_abs (R N ω)
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦ sq_nonneg (R N ω)) hN (ε ^ 2)
  calc P.real {ω | ε ≤ |R N ω|}
      ≤ P.real {ω | ε ^ 2 ≤ (R N ω) ^ 2} := measureReal_mono hsub
    _ = (ε ^ 2)⁻¹ * (ε ^ 2 * (P {ω | ε ^ 2 ≤ (R N ω) ^ 2}).toReal) := by
        rw [Measure.real_def]; field_simp [hε2.ne']
    _ ≤ (ε ^ 2)⁻¹ * ∫ ω, (R N ω) ^ 2 ∂P :=
        mul_le_mul_of_nonneg_left hmark (inv_nonneg.mpr hε2.le)

/-- Convergence in probability is preserved under almost-everywhere equality for each index. -/
lemma tendsto_measureReal_abs_sub_ge_congr_ae
    {F G : ℕ → Ω → ℝ} {c : ℝ}
    (heq : ∀ᶠ N in atTop, F N =ᵐ[P] G N)
    (hG : ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ P.real {ω | ε ≤ |G N ω - c|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ P.real {ω | ε ≤ |F N ω - c|}) atTop (𝓝 0) := by
  intro ε hε
  refine (hG ε hε).congr' ?_
  filter_upwards [heq] with N hN
  refine measureReal_congr ?_
  filter_upwards [hN] with ω hω
  simp only [hω]

/-- Convergence in probability is preserved under scalar multiplication. -/
lemma tendsto_measureReal_abs_sub_ge_const_mul
    {F : ℕ → Ω → ℝ} {c : ℝ}
    (hF : ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ P.real {ω | ε ≤ |F N ω - c|}) atTop (𝓝 0))
    (w : ℝ) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ P.real {ω | ε ≤ |w * F N ω - w * c|}) atTop (𝓝 0) := by
  intro ε hε
  by_cases hw : w = 0
  · subst hw
    have hempty : ∀ N, {ω : Ω | ε ≤ |(0 : ℝ) * F N ω - 0 * c|} = ∅ := fun N ↦ by
      ext ω; simp [not_le.mpr hε]
    simp_rw [hempty, measureReal_empty]
    exact tendsto_const_nhds
  · have hwa : 0 < |w| := abs_pos.mpr hw
    refine (hF (ε / |w|) (div_pos hε hwa)).congr fun N ↦ ?_
    congr 1; ext ω
    simp only [Set.mem_ofPred_eq, ← mul_sub, abs_mul, div_le_iff₀' hwa]

/-- Convergence in probability is preserved under addition. -/
lemma tendsto_measureReal_abs_sub_ge_add [IsFiniteMeasure P]
    {F G : ℕ → Ω → ℝ} {a b : ℝ}
    (hF : ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ P.real {ω | ε ≤ |F N ω - a|}) atTop (𝓝 0))
    (hG : ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ P.real {ω | ε ≤ |G N ω - b|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ P.real {ω | ε ≤ |(F N ω + G N ω) - (a + b)|}) atTop (𝓝 0) := by
  intro ε hε
  have hlim : Tendsto (fun N ↦ P.real {ω | ε / 2 ≤ |F N ω - a|} +
      P.real {ω | ε / 2 ≤ |G N ω - b|}) atTop (𝓝 0) := by
    simpa using (hF (ε / 2) (half_pos hε)).add (hG (ε / 2) (half_pos hε))
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_) hlim
  refine (measureReal_mono ?_).trans (measureReal_union_le
    {ω | ε / 2 ≤ |F N ω - a|} {ω | ε / 2 ≤ |G N ω - b|})
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra h
  push Not at h
  have htri : |(F N ω + G N ω) - (a + b)| ≤ |F N ω - a| + |G N ω - b| := by
    have : (F N ω + G N ω) - (a + b) = (F N ω - a) + (G N ω - b) := by ring
    rw [this]; exact abs_add_le _ _
  linarith

/-- Convergence in probability is preserved under finite sums. -/
lemma tendsto_measureReal_abs_sub_ge_sum [IsFiniteMeasure P]
    {α : Type*} (s : Finset α) {F : α → ℕ → Ω → ℝ} {c : α → ℝ}
    (hF : ∀ a ∈ s, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ P.real {ω | ε ≤ |F a N ω - c a|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ P.real {ω | ε ≤ |(∑ a ∈ s, F a N ω) - ∑ a ∈ s, c a|})
        atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    have hempty : {ω : Ω | ε ≤ |(0 : ℝ) - 0|} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, sub_self, abs_zero, Set.mem_empty_iff_false, iff_false,
        not_le]; exact hε
    simp_rw [Finset.sum_empty, hempty, measureReal_empty]
    exact tendsto_const_nhds
  | @insert a s has ih =>
    intro ε hε
    have h1 := hF a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)
    simpa only [Finset.sum_insert has] using tendsto_measureReal_abs_sub_ge_add h1 h2 ε hε

end SecondMomentsAndInProb

/-! ### 2. Lag-Product Martingale Difference Array and Univariate CLT -/

section LagMartingaleArray

/-- Natural filtration $\mathcal{F}_r := \sigma(X_0, \ldots, X_{r+K})$ for the $K$-lag product
martingale difference sequence. -/
def lagFiltration (X : ℕ → Ω → ℝ) (hXm : ∀ n, Measurable (X n)) (K : ℕ) :
    Filtration ℕ ‹MeasurableSpace Ω› where
  seq r := TauCeti.Probability.blockSigma X (Set.Iic (r + K))
  mono' _ _ h := TauCeti.Probability.blockSigma_mono (Set.Iic_subset_Iic.mpr (by omega))
  le' r := TauCeti.Probability.blockSigma_le _ (fun i _ ↦ hXm i)

/-- Predictable coefficient $H_{r, j}(\omega) := \sum_{k=0}^{K-1} \sum_{i=0}^{m-1}
u_{k, i, j}\, Y_{r + K - k, i}(\omega)$, which is $\mathcal{F}_r$-measurable. -/
noncomputable def lagMartingaleCoeff (X : ℕ → Ω → ℝ) (P : Measure Ω) {m : ℕ}
    (f : Fin m → ℝ → ℝ) (K : ℕ) (u : EuclideanSpace ℝ (Fin K × (Fin m × Fin m)))
    (r : ℕ) (j : Fin m) (ω : Ω) : ℝ :=
  ∑ k : Fin K, ∑ i : Fin m,
    u (k, (i, j)) * centeredRV (fun ω' ↦ f i (X (r + (K - k.1)) ω')) P ω

/-- Stationary lag-product martingale difference
$D_r(\omega) := \sum_{q = (k, (i, j))} u_q\, Y_{r + K - k, i}(\omega)\, Y_{r + K + 1, j}(\omega)$
for Cramér–Wold direction $u \in \mathbb{R}^{K m^2}$. -/
noncomputable def lagMartingaleDiff (X : ℕ → Ω → ℝ) (P : Measure Ω) {m : ℕ}
    (f : Fin m → ℝ → ℝ) (K : ℕ) (u : EuclideanSpace ℝ (Fin K × (Fin m × Fin m)))
    (r : ℕ) (ω : Ω) : ℝ :=
  ∑ q : Fin K × (Fin m × Fin m),
    u q * centeredRV (fun ω' ↦ f q.2.1 (X (r + (K - q.1.1)) ω')) P ω *
      centeredRV (fun ω' ↦ f q.2.2 (X (r + K + 1) ω')) P ω

@[simp]
lemma lagMartingaleDiff_apply (X : ℕ → Ω → ℝ) (P : Measure Ω) {m : ℕ}
    (f : Fin m → ℝ → ℝ) (K : ℕ) (u : EuclideanSpace ℝ (Fin K × (Fin m × Fin m)))
    (r : ℕ) (ω : Ω) :
    lagMartingaleDiff X P f K u r ω =
      ∑ q : Fin K × (Fin m × Fin m),
        u q * centeredRV (fun ω' ↦ f q.2.1 (X (r + (K - q.1.1)) ω')) P ω *
          centeredRV (fun ω' ↦ f q.2.2 (X (r + K + 1) ω')) P ω := by rfl

private lemma centeredRV_comp_eq_sub_theoreticalMean
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (i : Fin m) (t : ℕ) (ω : Ω) :
    centeredRV (fun ω' ↦ f i (X t ω')) P ω = f i (X t ω) - theoreticalMean X P (f i) := by
  rw [centeredRV_apply, theoreticalMean_apply, (hf.identDistrib_comp hX i t).integral_eq]

private lemma stronglyMeasurable_centeredRV_blockSigma
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hf : HasFiniteFourthMoments X P f) (i : Fin m) {S : Set ℕ} {t : ℕ} (ht : t ∈ S) :
    StronglyMeasurable[TauCeti.Probability.blockSigma X S]
      (centeredRV (fun ω' ↦ f i (X t ω')) P) := by
  have hm : Measurable[TauCeti.Probability.blockSigma X S]
      (centeredRV (fun ω' ↦ f i (X t ω')) P) := by
    rw [centeredRV_def]
    exact ((hf.measurable i).comp
      (TauCeti.Probability.measurable_blockSigma_of_mem ht)).sub measurable_const
  exact hm.stronglyMeasurable

private lemma lagMartingaleDiff_eq_sum_coeff_mul
    (X : ℕ → Ω → ℝ) (P : Measure Ω) {m : ℕ} (f : Fin m → ℝ → ℝ) (K : ℕ)
    (u : EuclideanSpace ℝ (Fin K × (Fin m × Fin m))) (r : ℕ) (ω : Ω) :
    lagMartingaleDiff X P f K u r ω =
      ∑ j : Fin m, lagMartingaleCoeff X P f K u r j ω *
        centeredRV (fun ω' ↦ f j (X (r + K + 1) ω')) P ω := by
  unfold lagMartingaleDiff lagMartingaleCoeff
  calc ∑ q : Fin K × (Fin m × Fin m),
          u q * centeredRV (fun ω' ↦ f q.2.1 (X (r + (K - q.1.1)) ω')) P ω *
            centeredRV (fun ω' ↦ f q.2.2 (X (r + K + 1) ω')) P ω
      = ∑ k : Fin K, ∑ i : Fin m, ∑ j : Fin m,
          u (k, (i, j)) * centeredRV (fun ω' ↦ f i (X (r + (K - k.1)) ω')) P ω *
            centeredRV (fun ω' ↦ f j (X (r + K + 1) ω')) P ω := by
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    _ = ∑ k : Fin K, ∑ j : Fin m, ∑ i : Fin m,
          u (k, (i, j)) * centeredRV (fun ω' ↦ f i (X (r + (K - k.1)) ω')) P ω *
            centeredRV (fun ω' ↦ f j (X (r + K + 1) ω')) P ω :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ j : Fin m, ∑ k : Fin K, ∑ i : Fin m,
          u (k, (i, j)) * centeredRV (fun ω' ↦ f i (X (r + (K - k.1)) ω')) P ω *
            centeredRV (fun ω' ↦ f j (X (r + K + 1) ω')) P ω := Finset.sum_comm
    _ = ∑ j : Fin m, (∑ k : Fin K, ∑ i : Fin m,
          u (k, (i, j)) * centeredRV (fun ω' ↦ f i (X (r + (K - k.1)) ω')) P ω) *
            centeredRV (fun ω' ↦ f j (X (r + K + 1) ω')) P ω := by
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        simp_rw [Finset.sum_mul]

private lemma stronglyMeasurable_lagMartingaleCoeff
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (K : ℕ)
    (hXm : ∀ n, Measurable (X n)) (hf : HasFiniteFourthMoments X P f)
    (u : EuclideanSpace ℝ (Fin K × (Fin m × Fin m))) (r : ℕ) (j : Fin m) :
    StronglyMeasurable[lagFiltration X hXm K r] (lagMartingaleCoeff X P f K u r j) := by
  unfold lagMartingaleCoeff
  refine Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
    Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (stronglyMeasurable_const.mul
        (stronglyMeasurable_centeredRV_blockSigma hf i (S := Set.Iic (r + K)) (by
          simp only [Set.mem_Iic]; omega)))

private lemma stronglyMeasurable_lagMartingaleDiff
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (K : ℕ)
    (hXm : ∀ n, Measurable (X n)) (hf : HasFiniteFourthMoments X P f)
    (u : EuclideanSpace ℝ (Fin K × (Fin m × Fin m))) (r : ℕ) :
    StronglyMeasurable[lagFiltration X hXm K (r + 1)] (lagMartingaleDiff X P f K u r) := by
  have hfun : lagMartingaleDiff X P f K u r =
      fun ω ↦ ∑ j : Fin m, lagMartingaleCoeff X P f K u r j ω *
        centeredRV (fun ω' ↦ f j (X (r + K + 1) ω')) P ω :=
    funext (lagMartingaleDiff_eq_sum_coeff_mul X P f K u r)
  rw [hfun]
  refine Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
  have hH : StronglyMeasurable[lagFiltration X hXm K (r + 1)]
      (lagMartingaleCoeff X P f K u r j) :=
    (stronglyMeasurable_lagMartingaleCoeff K hXm hf u r j).mono
      ((lagFiltration X hXm K).mono (Nat.le_succ r))
  have hY : StronglyMeasurable[lagFiltration X hXm K (r + 1)]
      (centeredRV (fun ω' ↦ f j (X (r + K + 1) ω')) P) :=
    stronglyMeasurable_centeredRV_blockSigma hf j (S := Set.Iic (r + 1 + K)) (by
      simp only [Set.mem_Iic]; omega)
  exact hH.mul hY

private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 where
  inv_add_inv_eq_inv := by
    have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [h4, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
      ← ENNReal.div_eq_inv_mul, ENNReal.add_halves]

private lemma memLp_four_lagMartingaleCoeff [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (u : EuclideanSpace ℝ (Fin K × (Fin m × Fin m))) (r : ℕ) (j : Fin m) :
    MemLp (lagMartingaleCoeff X P f K u r j) 4 P := by
  unfold lagMartingaleCoeff
  refine memLp_finset_sum_aux Finset.univ fun k _ ↦ memLp_finset_sum_aux Finset.univ fun i _ ↦ ?_
  exact (memLp_centeredRV (hf.memLp_four_time hX i (r + (K - k.1)))).const_mul _

private lemma memLp_two_lagMartingaleDiff [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (u : EuclideanSpace ℝ (Fin K × (Fin m × Fin m))) (r : ℕ) :
    MemLp (lagMartingaleDiff X P f K u r) 2 P := by
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  have hfun : lagMartingaleDiff X P f K u r =
      fun ω ↦ ∑ j : Fin m, lagMartingaleCoeff X P f K u r j ω *
        centeredRV (fun ω' ↦ f j (X (r + K + 1) ω')) P ω :=
    funext (lagMartingaleDiff_eq_sum_coeff_mul X P f K u r)
  rw [hfun]
  refine memLp_finset_sum_aux Finset.univ fun j _ ↦
    (memLp_four_lagMartingaleCoeff K hX hf u r j).mul
      (memLp_centeredRV (hf.memLp_four_time hX j (r + K + 1)))

private lemma indep_future_lagFiltration
    {X : ℕ → Ω → ℝ} (K : ℕ) (hX : IsIIDTimeSeries X P) (hXm : ∀ n, Measurable (X n)) (r : ℕ) :
    Indep (TauCeti.Probability.blockSigma X {r + K + 1}) (lagFiltration X hXm K r) P := by
  refine TauCeti.Probability.indep_blockSigma_of_disjoint hX.iIndepFun hXm ?_
  rw [Set.disjoint_singleton_left]
  simp only [Set.mem_Iic]
  omega

private lemma condExp_lagMartingaleDiff_ae_eq_zero [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hXm : ∀ n, Measurable (X n))
    (hf : HasFiniteFourthMoments X P f)
    (u : EuclideanSpace ℝ (Fin K × (Fin m × Fin m))) (r : ℕ) :
    P[lagMartingaleDiff X P f K u r | lagFiltration X hXm K r] =ᵐ[P] 0 := by
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  have hfun : lagMartingaleDiff X P f K u r =
      fun ω ↦ ∑ j : Fin m, lagMartingaleCoeff X P f K u r j ω *
        centeredRV (fun ω' ↦ f j (X (r + K + 1) ω')) P ω :=
    funext (lagMartingaleDiff_eq_sum_coeff_mul X P f K u r)
  rw [hfun]
  have hint (j : Fin m) :
      Integrable (fun ω ↦ lagMartingaleCoeff X P f K u r j ω *
        centeredRV (fun ω' ↦ f j (X (r + K + 1) ω')) P ω) P :=
    ((memLp_four_lagMartingaleCoeff K hX hf u r j).mul
      (memLp_centeredRV (hf.memLp_four_time hX j (r + K + 1)))).integrable one_le_two
  have hsum := condExp_finset_sum_aux (lagFiltration X hXm K r)
    (s := Finset.univ) (fun j _ ↦ hint j)
  have hzero (j : Fin m) :
      P[fun ω ↦ lagMartingaleCoeff X P f K u r j ω *
          centeredRV (fun ω' ↦ f j (X (r + K + 1) ω')) P ω | lagFiltration X hXm K r] =ᵐ[P] 0 := by
    have hHsm := stronglyMeasurable_lagMartingaleCoeff K hXm hf u r j
    have hYint : Integrable (centeredRV (fun ω' ↦ f j (X (r + K + 1) ω')) P) P :=
      integrable_centeredRV (hf.integrable_time hX j (r + K + 1))
    have hpull := condExp_mul_of_stronglyMeasurable_left hHsm (hint j) hYint
    have hmul_eq : (fun ω ↦ lagMartingaleCoeff X P f K u r j ω *
        centeredRV (fun ω' ↦ f j (X (r + K + 1) ω')) P ω) =
        lagMartingaleCoeff X P f K u r j *
          centeredRV (fun ω' ↦ f j (X (r + K + 1) ω')) P := rfl
    have hind := condExp_indep_eq
      (TauCeti.Probability.blockSigma_le _ fun i _ ↦ hXm i)
      ((lagFiltration X hXm K).le r)
      (stronglyMeasurable_centeredRV_blockSigma hf j (S := {r + K + 1}) (Set.mem_singleton _))
      (indep_future_lagFiltration K hX hXm r)
    filter_upwards [hpull, hind] with ω hω1 hω2
    have hmean : ∫ ω', centeredRV (fun ω'' ↦ f j (X (r + K + 1) ω'')) P ω' ∂P = 0 :=
      integral_centeredRV (hf.integrable_time hX j (r + K + 1))
    simp only [Pi.mul_apply, Pi.zero_apply] at hω1 hω2 ⊢
    rw [hmul_eq, hω1, hω2, hmean, mul_zero]
  have hall : ∀ᵐ ω ∂P, ∀ j : Fin m,
      P[fun ω' ↦ lagMartingaleCoeff X P f K u r j ω' *
          centeredRV (fun ω'' ↦ f j (X (r + K + 1) ω'')) P ω' |
          lagFiltration X hXm K r] ω = 0 :=
    ae_all_iff.mpr hzero
  filter_upwards [hsum, hall] with ω hωs hωj
  rw [hωs]
  simp only [Pi.zero_apply]
  exact Finset.sum_eq_zero fun j _ ↦ hωj j

/-- The scaled lag-product sequence $\xi_{N, r} = N^{-1/2} D_r$ forms a square-integrable
martingale difference array with respect to `lagFiltration`. -/
lemma isMartingaleDiffArray_lagMartingale [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hXm : ∀ n, Measurable (X n))
    (hf : HasFiniteFourthMoments X P f)
    (u : EuclideanSpace ℝ (Fin K × (Fin m × Fin m))) :
    IsMartingaleDiffArray
      (fun N r ω ↦ (√(N : ℝ))⁻¹ * lagMartingaleDiff X P f K u r ω)
      (fun _ ↦ lagFiltration X hXm K) id (fun _ ↦ P) := by
  rw [isMartingaleDiffArray_iff]
  intro N r _
  refine ⟨stronglyMeasurable_const.mul (stronglyMeasurable_lagMartingaleDiff K hXm hf u r),
    (memLp_two_lagMartingaleDiff K hX hf u r).const_mul _,
    ((memLp_two_lagMartingaleDiff K hX hf u r).integrable one_le_two).const_mul _, ?_⟩
  have hmul : P[fun ω ↦ (√(N : ℝ))⁻¹ * lagMartingaleDiff X P f K u r ω |
        lagFiltration X hXm K r] =ᵐ[P]
      fun ω ↦ (√(N : ℝ))⁻¹ * P[lagMartingaleDiff X P f K u r | lagFiltration X hXm K r] ω :=
    condExp_smul (√(N : ℝ))⁻¹ (lagMartingaleDiff X P f K u r) (lagFiltration X hXm K r)
  filter_upwards [hmul, condExp_lagMartingaleDiff_ae_eq_zero K hX hXm hf u r] with ω hω1 hω2
  simp only [Pi.zero_apply] at hω2 ⊢
  rw [hω1, hω2, mul_zero]

private lemma identDistrib_lagMartingaleDiff [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hXm : ∀ n, Measurable (X n))
    (hf : HasFiniteFourthMoments X P f)
    (u : EuclideanSpace ℝ (Fin K × (Fin m × Fin m))) (r : ℕ) :
    IdentDistrib (lagMartingaleDiff X P f K u r) (lagMartingaleDiff X P f K u 0) P P := by
  let T : ℕ → Ω → (Fin (K + 1) → ℝ) := fun s ω l ↦ X (s + 1 + l.1) ω
  have hTm (s : ℕ) : Measurable (T s) := measurable_pi_iff.mpr fun l ↦ hXm _
  have hT_map (s : ℕ) : P.map (T s) = Measure.pi fun _ : Fin (K + 1) ↦ P.map (X 0) := by
    have hinj : Function.Injective (fun l : Fin (K + 1) ↦ s + 1 + l.1) := fun a b h ↦
      Fin.ext (by dsimp at h; omega)
    have hind : iIndepFun (fun l : Fin (K + 1) ↦ X (s + 1 + l.1)) P :=
      hX.iIndepFun.precomp hinj
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun l ↦ (hXm _).aemeasurable).mp hind]
    congr 1; funext l
    exact (hX.identDistrib (s + 1 + l.1)).map_eq
  have hT_id : IdentDistrib (T r) (T 0) P P :=
    ⟨(hTm r).aemeasurable, (hTm 0).aemeasurable, (hT_map r).trans (hT_map 0).symm⟩
  let Φ : (Fin (K + 1) → ℝ) → ℝ := fun x ↦
    ∑ q : Fin K × (Fin m × Fin m),
      u q * (f q.2.1 (x ⟨K - 1 - q.1.1, by omega⟩) - theoreticalMean X P (f q.2.1)) *
        (f q.2.2 (x ⟨K, Nat.lt_succ_self K⟩) - theoreticalMean X P (f q.2.2))
  have hΦ : Measurable Φ := by
    refine Finset.measurable_sum Finset.univ fun q _ ↦ ?_
    have h1 : Measurable (fun x : Fin (K + 1) → ℝ ↦
        f q.2.1 (x ⟨K - 1 - q.1.1, by omega⟩) - theoreticalMean X P (f q.2.1)) :=
      ((hf.measurable q.2.1).comp (measurable_pi_apply _)).sub measurable_const
    have h2 : Measurable (fun x : Fin (K + 1) → ℝ ↦
        f q.2.2 (x ⟨K, Nat.lt_succ_self K⟩) - theoreticalMean X P (f q.2.2)) :=
      ((hf.measurable q.2.2).comp (measurable_pi_apply _)).sub measurable_const
    exact (measurable_const.mul h1).mul h2
  have hcomp (s : ℕ) : lagMartingaleDiff X P f K u s = Φ ∘ T s := by
    ext ω
    unfold lagMartingaleDiff
    simp only [Function.comp_apply, Φ, T]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [centeredRV_comp_eq_sub_theoreticalMean hX hf,
      centeredRV_comp_eq_sub_theoreticalMean hX hf]
    have hidx1 : s + 1 + (K - 1 - q.1.1) = s + (K - q.1.1) := by have := q.1.2; omega
    have hidx2 : s + 1 + K = s + K + 1 := by omega
    rw [hidx1, hidx2]
  rw [hcomp r, hcomp 0]
  exact hT_id.comp hΦ

/-- The scaled lag-product array satisfies the unconditional Lindeberg condition. -/
lemma isUncondLindebergArray_lagMartingale [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hXm : ∀ n, Measurable (X n))
    (hf : HasFiniteFourthMoments X P f)
    (u : EuclideanSpace ℝ (Fin K × (Fin m × Fin m))) :
    IsUncondLindebergArray
      (fun N r ω ↦ (√(N : ℝ))⁻¹ * lagMartingaleDiff X P f K u r ω) id (fun _ ↦ P) := by
  have hc_sq : Tendsto (fun N : ℕ ↦ ∑ _j ∈ Finset.range N, ((√(N : ℝ))⁻¹) ^ 2) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg N), mul_inv_cancel₀ hN0]
  have hinv_sqrt : Tendsto (fun N : ℕ ↦ (√(N : ℝ))⁻¹) atTop (𝓝 0) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
      |>.inv_tendsto_atTop.congr fun N ↦ by
        simp only [Function.comp_apply, Pi.inv_apply, Real.sqrt_eq_rpow]
  have hc_max : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ j < N, |(√(N : ℝ))⁻¹| ≤ ε := by
    intro ε hε
    have hlt := (tendsto_order.mp hinv_sqrt).2 ε hε
    filter_upwards [hlt] with N hN _ _
    rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact hN.le
  have hLind := ProbabilityTheory.isLindebergArray_mul_of_identDistrib
    (memLp_two_lagMartingaleDiff K hX hf u 0)
    (identDistrib_lagMartingaleDiff K hX hXm hf u) hc_sq hc_max
  exact (isLindebergArray_iff_memLp_and_isUncondLindebergArray _ id (fun _ ↦ P)).mp hLind |>.2

private lemma condExp_lagMartingaleDiff_sq_ae_eq [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hXm : ∀ n, Measurable (X n))
    (hf : HasFiniteFourthMoments X P f)
    (u : EuclideanSpace ℝ (Fin K × (Fin m × Fin m))) (r : ℕ) :
    P[fun ω ↦ (lagMartingaleDiff X P f K u r ω) ^ 2 | lagFiltration X hXm K r] =ᵐ[P]
      fun ω ↦ ∑ j₁ : Fin m, ∑ j₂ : Fin m, theoreticalCov X P (f j₁) (f j₂) *
        (lagMartingaleCoeff X P f K u r j₁ ω * lagMartingaleCoeff X P f K u r j₂ ω) := by
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  have hexp : (fun ω ↦ (lagMartingaleDiff X P f K u r ω) ^ 2) =
      fun ω ↦ ∑ p : Fin m × Fin m,
        (lagMartingaleCoeff X P f K u r p.1 ω * lagMartingaleCoeff X P f K u r p.2 ω) *
          (centeredRV (fun ω' ↦ f p.1 (X (r + K + 1) ω')) P ω *
            centeredRV (fun ω' ↦ f p.2 (X (r + K + 1) ω')) P ω) := by
    ext ω
    rw [lagMartingaleDiff_eq_sum_coeff_mul, sq, Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ by ring
  rw [hexp]
  have hint (p : Fin m × Fin m) :
      Integrable (fun ω ↦
        (lagMartingaleCoeff X P f K u r p.1 ω * lagMartingaleCoeff X P f K u r p.2 ω) *
          (centeredRV (fun ω' ↦ f p.1 (X (r + K + 1) ω')) P ω *
            centeredRV (fun ω' ↦ f p.2 (X (r + K + 1) ω')) P ω)) P := by
    have hcoeff : MemLp (fun ω ↦ lagMartingaleCoeff X P f K u r p.1 ω *
        lagMartingaleCoeff X P f K u r p.2 ω) 2 P :=
      (memLp_four_lagMartingaleCoeff K hX hf u r p.1).mul
        (memLp_four_lagMartingaleCoeff K hX hf u r p.2)
    exact hcoeff.integrable_mul
      (memLp_two_centeredRV_mul hX hf p.1 p.2 (r + K + 1) (r + K + 1))
  have hsum := condExp_finset_sum_aux (lagFiltration X hXm K r)
    (s := Finset.univ) (fun p _ ↦ hint p)
  have hterm (p : Fin m × Fin m) :
      P[fun ω ↦ (lagMartingaleCoeff X P f K u r p.1 ω * lagMartingaleCoeff X P f K u r p.2 ω) *
          (centeredRV (fun ω' ↦ f p.1 (X (r + K + 1) ω')) P ω *
            centeredRV (fun ω' ↦ f p.2 (X (r + K + 1) ω')) P ω) |
          lagFiltration X hXm K r] =ᵐ[P]
        fun ω ↦ theoreticalCov X P (f p.1) (f p.2) *
          (lagMartingaleCoeff X P f K u r p.1 ω * lagMartingaleCoeff X P f K u r p.2 ω) := by
    have hHsm : StronglyMeasurable[lagFiltration X hXm K r]
        (fun ω ↦ lagMartingaleCoeff X P f K u r p.1 ω * lagMartingaleCoeff X P f K u r p.2 ω) :=
      (stronglyMeasurable_lagMartingaleCoeff K hXm hf u r p.1).mul
        (stronglyMeasurable_lagMartingaleCoeff K hXm hf u r p.2)
    have hYint : Integrable (fun ω ↦ centeredRV (fun ω' ↦ f p.1 (X (r + K + 1) ω')) P ω *
        centeredRV (fun ω' ↦ f p.2 (X (r + K + 1) ω')) P ω) P :=
      (memLp_two_centeredRV_mul hX hf p.1 p.2 (r + K + 1) (r + K + 1)).integrable one_le_two
    have hpull := condExp_mul_of_stronglyMeasurable_left hHsm (hint p) hYint
    have hmul_eq : (fun ω ↦ (lagMartingaleCoeff X P f K u r p.1 ω *
        lagMartingaleCoeff X P f K u r p.2 ω) *
        (centeredRV (fun ω' ↦ f p.1 (X (r + K + 1) ω')) P ω *
          centeredRV (fun ω' ↦ f p.2 (X (r + K + 1) ω')) P ω)) =
        (fun ω ↦ lagMartingaleCoeff X P f K u r p.1 ω *
          lagMartingaleCoeff X P f K u r p.2 ω) *
        (fun ω ↦ centeredRV (fun ω' ↦ f p.1 (X (r + K + 1) ω')) P ω *
          centeredRV (fun ω' ↦ f p.2 (X (r + K + 1) ω')) P ω) := rfl
    have hYsm : StronglyMeasurable[TauCeti.Probability.blockSigma X {r + K + 1}]
        (fun ω ↦ centeredRV (fun ω' ↦ f p.1 (X (r + K + 1) ω')) P ω *
          centeredRV (fun ω' ↦ f p.2 (X (r + K + 1) ω')) P ω) :=
      (stronglyMeasurable_centeredRV_blockSigma hf p.1 (S := {r + K + 1}) (Set.mem_singleton _)).mul
        (stronglyMeasurable_centeredRV_blockSigma hf p.2 (S := {r + K + 1}) (Set.mem_singleton _))
    have hind := condExp_indep_eq
      (TauCeti.Probability.blockSigma_le _ fun i _ ↦ hXm i)
      ((lagFiltration X hXm K).le r) hYsm (indep_future_lagFiltration K hX hXm r)
    filter_upwards [hpull, hind] with ω hω1 hω2
    have hcov := integral_centeredRV_time_mul_eq hX hf p.1 p.2 (r + K + 1) (r + K + 1)
    simp only [ite_true] at hcov
    simp only [Pi.mul_apply] at hω1 hω2 ⊢
    rw [hmul_eq, hω1, hω2, hcov, mul_comm]
  have hall : ∀ᵐ ω ∂P, ∀ p : Fin m × Fin m,
      P[fun ω' ↦ (lagMartingaleCoeff X P f K u r p.1 ω' * lagMartingaleCoeff X P f K u r p.2 ω') *
          (centeredRV (fun ω'' ↦ f p.1 (X (r + K + 1) ω'')) P ω' *
            centeredRV (fun ω'' ↦ f p.2 (X (r + K + 1) ω'')) P ω') |
          lagFiltration X hXm K r] ω =
        theoreticalCov X P (f p.1) (f p.2) *
          (lagMartingaleCoeff X P f K u r p.1 ω * lagMartingaleCoeff X P f K u r p.2 ω) :=
    ae_all_iff.mpr hterm
  filter_upwards [hsum, hall] with ω hωs hωp
  rw [hωs, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ hωp (j₁, j₂)

private lemma tendsto_measureReal_lagAvg [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (k₁ k₂ : Fin K) (i₁ i₂ : Fin m) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ ↦ P.real {ω | ε ≤
        |(N : ℝ)⁻¹ * (∑ r ∈ Finset.range N,
            centeredRV (fun ω' ↦ f i₁ (X (r + (K - k₁.1)) ω')) P ω *
              centeredRV (fun ω' ↦ f i₂ (X (r + (K - k₂.1)) ω')) P ω) -
          (if k₁ = k₂ then theoreticalCov X P (f i₁) (f i₂) else 0)|})
        atTop (𝓝 0) := by
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [ite_true]
    let g : ℝ → ℝ := fun x ↦ (f i₁ x - theoreticalMean X P (f i₁)) *
      (f i₂ x - theoreticalMean X P (f i₂))
    have hg_meas : Measurable g :=
      ((hf.measurable i₁).sub measurable_const).mul ((hf.measurable i₂).sub measurable_const)
    let W : ℕ → Ω → ℝ := fun r ω ↦ g (X (r + (K - k₁.1)) ω)
    have hWeq (r : ℕ) (ω : Ω) :
        centeredRV (fun ω' ↦ f i₁ (X (r + (K - k₁.1)) ω')) P ω *
          centeredRV (fun ω' ↦ f i₂ (X (r + (K - k₁.1)) ω')) P ω = W r ω := by
      simp only [W, g, centeredRV_comp_eq_sub_theoreticalMean hX hf]
    have hW0_int : Integrable (W 0) P := by
      have := (memLp_two_centeredRV_mul hX hf i₁ i₂ (0 + (K - k₁.1)) (0 + (K - k₁.1))).integrable
        one_le_two
      exact this.congr (.of_forall fun ω ↦ hWeq 0 ω)
    have hW_indep : Pairwise (fun a b ↦ IndepFun (W a) (W b) P) := fun a b hab ↦ by
      simpa only [Function.comp_def, W] using
        (hX.indepFun (by omega : a + (K - k₁.1) ≠ b + (K - k₁.1))).comp hg_meas hg_meas
    have hW_ident (r : ℕ) : IdentDistrib (W r) (W 0) P P :=
      (hX.identDistrib_pair (r + (K - k₁.1)) (0 + (K - k₁.1))).comp hg_meas
    have hW0_mean : ∫ ω, W 0 ω ∂P = theoreticalCov X P (f i₁) (f i₂) := by
      simp_rw [← hWeq 0]
      simpa using integral_centeredRV_time_mul_eq hX hf i₁ i₂ (0 + (K - k₁.1)) (0 + (K - k₁.1))
    have hae : ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ r ∈ Finset.range N, W r ω)
        atTop (𝓝 (theoreticalCov X P (f i₁) (f i₂))) := by
      filter_upwards [ProbabilityTheory.strong_law_ae_real W hW0_int hW_indep hW_ident] with ω hω
      rw [hW0_mean] at hω
      exact hω.congr fun N ↦ div_eq_inv_mul _ _
    have hmeas (N : ℕ) : AEMeasurable (fun ω ↦ (N : ℝ)⁻¹ * ∑ r ∈ Finset.range N, W r ω) P :=
      (Finset.aemeasurable_fun_sum _ fun r _ ↦
        hg_meas.comp_aemeasurable (hX.aemeasurable _)).const_mul _
    intro ε hε
    have hprob := MeasureTheory.tendsto_measureReal_dist_ge_of_tendsto_ae hmeas hae hε
    exact hprob.congr fun N ↦ by
      congr 1; ext ω
      simp only [Set.mem_ofPred_eq, Real.dist_eq, hWeq]
  · simp only [hk, ite_false, sub_zero]
    have hne : K - k₁.1 ≠ K - k₂.1 := by
      have h1 := k₁.2; have h2 := k₂.2
      intro h; exact hk (Fin.ext (by omega))
    have hcore : ∀ (a L : ℕ) (j₁ j₂ : Fin m), 1 ≤ L →
        ∀ ε : ℝ, 0 < ε →
          Tendsto (fun N : ℕ ↦ P.real {ω | ε ≤
            |(N : ℝ)⁻¹ * ∑ r ∈ Finset.range N,
              centeredRV (fun ω' ↦ f j₁ (X (r + a) ω')) P ω *
                centeredRV (fun ω' ↦ f j₂ (X (r + a + L) ω')) P ω|}) atTop (𝓝 0) := by
      intro a L j₁ j₂ hL ε hε
      refine tendsto_measureReal_abs_ge_of_tendsto_integral_sq (.of_forall fun N ↦ ?_) ?_ hε
      · have hmem : MemLp (fun ω ↦ (N : ℝ)⁻¹ * ∑ r ∈ Finset.range N,
            centeredRV (fun ω' ↦ f j₁ (X (r + a) ω')) P ω *
              centeredRV (fun ω' ↦ f j₂ (X (r + a + L) ω')) P ω) 2 P :=
          (memLp_finset_sum_aux _ fun r _ ↦ memLp_two_centeredRV_mul hX hf j₁ j₂ _ _).const_mul _
        exact hmem.integrable_sq
      · have hcalc : ∀ᶠ N : ℕ in atTop,
            (∫ ω, ((N : ℝ)⁻¹ * ∑ r ∈ Finset.range N,
              centeredRV (fun ω' ↦ f j₁ (X (r + a) ω')) P ω *
                centeredRV (fun ω' ↦ f j₂ (X (r + a + L) ω')) P ω) ^ 2 ∂P) =
              (N : ℝ)⁻¹ * (theoreticalCov X P (f j₁) (f j₁) *
                theoreticalCov X P (f j₂) (f j₂)) := by
          filter_upwards [eventually_ge_atTop 1] with N hN
          have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hreindex (ω : Ω) :
              ∑ r ∈ Finset.range N,
                  centeredRV (fun ω' ↦ f j₁ (X (r + a) ω')) P ω *
                    centeredRV (fun ω' ↦ f j₂ (X (r + a + L) ω')) P ω =
                ∑ t ∈ Finset.Ico a (N + a),
                  centeredRV (fun ω' ↦ f j₁ (X t ω')) P ω *
                    centeredRV (fun ω' ↦ f j₂ (X (t + L) ω')) P ω := by
            refine Finset.sum_nbij (fun r ↦ r + a)
              (fun r hr ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩)
              (fun r₁ _ r₂ _ h ↦ by dsimp at h; omega)
              (fun t ht ↦ ⟨t - a, Finset.mem_range.mpr (by
                rcases Finset.mem_Ico.mp ht with ⟨h1, h2⟩; omega), by
                rcases Finset.mem_Ico.mp ht with ⟨h1, _⟩; dsimp; omega⟩)
              (fun _ _ ↦ rfl)
          simp_rw [mul_pow, integral_const_mul, hreindex]
          rw [integral_sum_centeredRV_lag_prod_sq hX hf j₁ j₂ hL (Finset.Ico a (N + a)),
            Nat.card_Ico, Nat.add_sub_cancel]
          field_simp [hN0]
        have hlim : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
            (theoreticalCov X P (f j₁) (f j₁) * theoreticalCov X P (f j₂) (f j₂)))
            atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
            (theoreticalCov X P (f j₁) (f j₁) * theoreticalCov X P (f j₂) (f j₂))
        exact hlim.congr' (hcalc.mono fun _ h ↦ h.symm)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · intro ε hε
      have hL : 1 ≤ (K - k₂.1) - (K - k₁.1) := by omega
      refine (hcore (K - k₁.1) ((K - k₂.1) - (K - k₁.1)) i₁ i₂ hL ε hε).congr fun N ↦ ?_
      congr 1; ext ω
      have hsum_eq :
          ∑ r ∈ Finset.range N,
              centeredRV (fun ω' ↦ f i₁ (X (r + (K - k₁.1)) ω')) P ω *
                centeredRV (fun ω' ↦
                  f i₂ (X (r + (K - k₁.1) + ((K - k₂.1) - (K - k₁.1))) ω')) P ω =
            ∑ r ∈ Finset.range N,
              centeredRV (fun ω' ↦ f i₁ (X (r + (K - k₁.1)) ω')) P ω *
                centeredRV (fun ω' ↦ f i₂ (X (r + (K - k₂.1)) ω')) P ω :=
        Finset.sum_congr rfl fun r _ ↦ by
          have hidx : r + (K - k₁.1) + ((K - k₂.1) - (K - k₁.1)) = r + (K - k₂.1) := by omega
          rw [hidx]
      simp only [Set.mem_ofPred_eq, hsum_eq]
    · intro ε hε
      have hL : 1 ≤ (K - k₁.1) - (K - k₂.1) := by omega
      refine (hcore (K - k₂.1) ((K - k₁.1) - (K - k₂.1)) i₂ i₁ hL ε hε).congr fun N ↦ ?_
      congr 1; ext ω
      have hsum_eq :
          ∑ r ∈ Finset.range N,
              centeredRV (fun ω' ↦ f i₂ (X (r + (K - k₂.1)) ω')) P ω *
                centeredRV (fun ω' ↦
                  f i₁ (X (r + (K - k₂.1) + ((K - k₁.1) - (K - k₂.1))) ω')) P ω =
            ∑ r ∈ Finset.range N,
              centeredRV (fun ω' ↦ f i₁ (X (r + (K - k₁.1)) ω')) P ω *
                centeredRV (fun ω' ↦ f i₂ (X (r + (K - k₂.1)) ω')) P ω :=
        Finset.sum_congr rfl fun r _ ↦ by
          have hidx : r + (K - k₂.1) + ((K - k₁.1) - (K - k₂.1)) = r + (K - k₁.1) := by omega
          rw [hidx, mul_comm]
      simp only [Set.mem_ofPred_eq, hsum_eq]

private lemma quadForm_one_kronecker_limitingCovMatrix
    (X : ℕ → Ω → ℝ) (P : Measure Ω) {m : ℕ} (f : Fin m → ℝ → ℝ) (K : ℕ)
    (u : EuclideanSpace ℝ (Fin K × (Fin m × Fin m))) :
    u.ofLp ⬝ᵥ (((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ limitingCovMatrix X P f).mulVec u.ofLp) =
      ∑ p : (Fin m × Fin m) × ((Fin K × Fin m) × (Fin K × Fin m)),
        (theoreticalCov X P (f p.1.1) (f p.1.2) *
          u (p.2.1.1, (p.2.1.2, p.1.1)) * u (p.2.2.1, (p.2.2.2, p.1.2))) *
          (if p.2.1.1 = p.2.2.1 then theoreticalCov X P (f p.2.1.2) (f p.2.2.2) else 0) := by
  let e : ((Fin K × (Fin m × Fin m)) × (Fin K × (Fin m × Fin m))) ≃
      ((Fin m × Fin m) × ((Fin K × Fin m) × (Fin K × Fin m))) :=
    { toFun := fun q ↦ ((q.1.2.2, q.2.2.2), ((q.1.1, q.1.2.1), (q.2.1, q.2.2.1)))
      invFun := fun p ↦ ((p.2.1.1, (p.2.1.2, p.1.1)), (p.2.2.1, (p.2.2.2, p.1.2)))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hL : u.ofLp ⬝ᵥ
      (((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ limitingCovMatrix X P f).mulVec u.ofLp) =
      ∑ q : (Fin K × (Fin m × Fin m)) × (Fin K × (Fin m × Fin m)),
        u q.1 *
          ((if q.1.1 = q.2.1 then (1 : ℝ) else 0) *
            (theoreticalCov X P (f q.1.2.1) (f q.2.2.1) *
              theoreticalCov X P (f q.1.2.2) (f q.2.2.2))) *
          u q.2 := by
    rw [Fintype.sum_prod_type]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, limitingCovMatrix_apply]
    ring
  rw [hL]
  refine Fintype.sum_equiv e _ _ fun q ↦ ?_
  change u q.1 * ((if q.1.1 = q.2.1 then (1 : ℝ) else 0) *
      (theoreticalCov X P (f q.1.2.1) (f q.2.2.1) *
        theoreticalCov X P (f q.1.2.2) (f q.2.2.2))) * u q.2 =
    (theoreticalCov X P (f q.1.2.2) (f q.2.2.2) * u q.1 * u q.2) *
      (if q.1.1 = q.2.1 then theoreticalCov X P (f q.1.2.1) (f q.2.2.1) else 0)
  split_ifs <;> ring

/-- Univariate martingale central limit theorem for the scaled lag-product sum
$N^{-1/2} \sum_{r=0}^{N-1} D_r$. -/
theorem tendstoInDistribution_lagMartingale_sum [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hXm : ∀ n, Measurable (X n))
    (hf : HasFiniteFourthMoments X P f)
    (u : EuclideanSpace ℝ (Fin K × (Fin m × Fin m)))
    (hZ : HasLaw Z
      (gaussianReal 0
        ⟨u.ofLp ⬝ᵥ
          (((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ limitingCovMatrix X P f).mulVec u.ofLp),
          (posSemidef_one_kronecker_limitingCovMatrix hX hf).dotProduct_mulVec_nonneg u.ofLp⟩)
      P') :
    TendstoInDistribution
      (fun N ω ↦ ∑ r ∈ Finset.range N,
        (√(N : ℝ))⁻¹ * lagMartingaleDiff X P f K u r ω)
      atTop Z (fun _ ↦ P) P' := by
  let ξ : ℕ → ℕ → Ω → ℝ := fun N r ω ↦ (√(N : ℝ))⁻¹ * lagMartingaleDiff X P f K u r ω
  let ℱ : Filtration ℕ ‹MeasurableSpace Ω› := lagFiltration X hXm K
  let v : ℝ≥0 := ⟨u.ofLp ⬝ᵥ
    (((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ limitingCovMatrix X P f).mulVec u.ofLp),
    (posSemidef_one_kronecker_limitingCovMatrix hX hf).dotProduct_mulVec_nonneg u.ofLp⟩
  have hmda : IsMartingaleDiffArray ξ (fun _ ↦ ℱ) id (fun _ ↦ P) :=
    isMartingaleDiffArray_lagMartingale K hX hXm hf u
  have hlind : IsUncondLindebergArray ξ id (fun _ ↦ P) :=
    isUncondLindebergArray_lagMartingale K hX hXm hf u
  have hV_ae : ∀ N : ℕ, rowPredictableQuadVar ξ (fun _ ↦ ℱ) id (fun _ ↦ P) N =ᵐ[P]
      fun ω ↦ ∑ p : (Fin m × Fin m) × ((Fin K × Fin m) × (Fin K × Fin m)),
        (theoreticalCov X P (f p.1.1) (f p.1.2) *
          u (p.2.1.1, (p.2.1.2, p.1.1)) * u (p.2.2.1, (p.2.2.2, p.1.2))) *
          ((N : ℝ)⁻¹ * ∑ r ∈ Finset.range N,
            centeredRV (fun ω' ↦ f p.2.1.2 (X (r + (K - p.2.1.1.1)) ω')) P ω *
              centeredRV (fun ω' ↦ f p.2.2.2 (X (r + (K - p.2.2.1.1)) ω')) P ω) := by
    intro N
    have hstep (r : ℕ) :
        P[fun ω ↦ (ξ N r ω) ^ 2 | ℱ r] =ᵐ[P]
          fun ω ↦ (N : ℝ)⁻¹ * ∑ j₁ : Fin m, ∑ j₂ : Fin m, theoreticalCov X P (f j₁) (f j₂) *
            (lagMartingaleCoeff X P f K u r j₁ ω * lagMartingaleCoeff X P f K u r j₂ ω) := by
      have hsq : (fun ω ↦ (ξ N r ω) ^ 2) =
          fun ω ↦ (N : ℝ)⁻¹ * (lagMartingaleDiff X P f K u r ω) ^ 2 := by
        ext ω
        simp only [ξ, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      rw [hsq]
      have hsmul : P[fun ω ↦ (N : ℝ)⁻¹ * (lagMartingaleDiff X P f K u r ω) ^ 2 | ℱ r] =ᵐ[P]
          fun ω ↦ (N : ℝ)⁻¹ * P[fun ω' ↦ (lagMartingaleDiff X P f K u r ω') ^ 2 | ℱ r] ω :=
        condExp_smul (N : ℝ)⁻¹ (fun ω ↦ (lagMartingaleDiff X P f K u r ω) ^ 2) (ℱ r)
      filter_upwards [hsmul,
        condExp_lagMartingaleDiff_sq_ae_eq K hX hXm hf u r] with ω hω1 hω2
      rw [hω1, hω2]
    have hall : ∀ᵐ ω ∂P, ∀ r ∈ Finset.range N,
        P[fun ω' ↦ (ξ N r ω') ^ 2 | ℱ r] ω =
          (N : ℝ)⁻¹ * ∑ j₁ : Fin m, ∑ j₂ : Fin m, theoreticalCov X P (f j₁) (f j₂) *
            (lagMartingaleCoeff X P f K u r j₁ ω * lagMartingaleCoeff X P f K u r j₂ ω) :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun r _ ↦ hstep r
    filter_upwards [hall] with ω hω
    rw [rowPredictableQuadVar_def]
    simp only [id_eq]
    rw [Finset.sum_congr rfl hω, ← Finset.mul_sum]
    have hexp (r : ℕ) :
        ∑ j₁ : Fin m, ∑ j₂ : Fin m, theoreticalCov X P (f j₁) (f j₂) *
            (lagMartingaleCoeff X P f K u r j₁ ω * lagMartingaleCoeff X P f K u r j₂ ω) =
          ∑ p : (Fin m × Fin m) × ((Fin K × Fin m) × (Fin K × Fin m)),
            (theoreticalCov X P (f p.1.1) (f p.1.2) *
              u (p.2.1.1, (p.2.1.2, p.1.1)) * u (p.2.2.1, (p.2.2.2, p.1.2))) *
              (centeredRV (fun ω' ↦ f p.2.1.2 (X (r + (K - p.2.1.1.1)) ω')) P ω *
                centeredRV (fun ω' ↦ f p.2.2.2 (X (r + (K - p.2.2.1.1)) ω')) P ω) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
      unfold lagMartingaleCoeff
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦
        Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ by ring
    simp_rw [hexp]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.mul_sum]; ring
  have hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ P.real {ω | ε ≤ |rowPredictableQuadVar ξ (fun _ ↦ ℱ) id (fun _ ↦ P) N ω -
        (v : ℝ)|}) atTop (𝓝 0) := by
    have hv_eq : (v : ℝ) = ∑ p : (Fin m × Fin m) × ((Fin K × Fin m) × (Fin K × Fin m)),
        (theoreticalCov X P (f p.1.1) (f p.1.2) *
          u (p.2.1.1, (p.2.1.2, p.1.1)) * u (p.2.2.1, (p.2.2.2, p.1.2))) *
          (if p.2.1.1 = p.2.2.1 then theoreticalCov X P (f p.2.1.2) (f p.2.2.2) else 0) :=
      quadForm_one_kronecker_limitingCovMatrix X P f K u
    rw [hv_eq]
    refine tendsto_measureReal_abs_sub_ge_congr_ae (.of_forall hV_ae) ?_
    refine tendsto_measureReal_abs_sub_ge_sum Finset.univ fun p _ ↦ ?_
    exact tendsto_measureReal_abs_sub_ge_const_mul
      (tendsto_measureReal_lagAvg K hX hf p.2.1.1 p.2.2.1 p.2.1.2 p.2.2.2) _
  exact hmda.tendstoInDistribution_sum_of_uncondLindeberg hV_prob hlind hZ

end LagMartingaleArray

end Papers.arxiv_2203_10405
