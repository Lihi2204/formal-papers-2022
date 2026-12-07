module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Letif Mones, Sean Lovett, "A General
   Stochastic Optimization Framework for Convergence Bidding", arXiv:2210.06543,
   https://arxiv.org/abs/2210.06543. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.DistributionallyRobust.WassersteinTailRisk
public import PaperLib.Probability.Decision.TotalVariationAmbiguity
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Tactic

/-!
# Sample-Based Market Data, Discrete Rockafellar–Uryasev CVaR, and Tail Statistics

Formalization of the historical price sample structure (`MarketSample`, `spread`), discrete
Rockafellar–Uryasev Expected Shortfall (`CVaR`) equivalence with `rvExpectedShortfall`, `finCVaR`,
and order-statistic sums, the conservative floor-sample inequality for `K = ⌊α T⌋`, and the
mean / Expected Shortfall / windfall tail inequalities from Mones and Lovett,
"A General Stochastic Optimization Framework for Convergence Bidding" (`arXiv:2210.06543v4`).

## Main declarations

- **Historical price sample**: `MarketSample`, `spread`, `spread_def`, `spread_apply`.
- **Discrete Rockafellar–Uryasev CVaR**: `IsSampleCVaRFeasible`, `discreteRUObj`,
  `isSampleCVaRFeasible_iff_exists_discreteRUObj_le`, `isSampleCVaRFeasible_add_mul`,
  `isSampleCVaRFeasible_sum`, `discreteRUObj_eq_cvarShiftObj_uniform`,
  `isLeast_range_discreteRUObj_eq_rvExpectedShortfall`,
  `isSampleCVaRFeasible_iff_rvExpectedShortfall_le`, `finCVaR_uniform_eq_sInf_discreteRUObj`,
  `isSampleCVaRFeasible_iff_finCVaR_le`, `isLeast_range_discreteRUObj`,
  `floorSampleCVaR_ge_exactEmpiricalCVaR`, `floorSampleCVaR_eq_exactEmpiricalCVaR_of_eq`,
  `floorSampleCVaR_gt_exactEmpiricalCVaR_fin3`.
- **Empirical and continuous tail statistics (Section III)**: `sampleMeanRevenue`,
  `sampleTailMeanLower`, `sampleWindfall`, `sampleTailMeanLower_eq_of_le`,
  `sampleWindfall_eq_of_le`, `sampleWindfall_eq_sampleTailMeanLower_neg`,
  `neg_sampleTailMeanLower_le_sampleMeanRevenue`, `sampleMeanRevenue_le_sampleWindfall`,
  `rvWindfall`, `integral_le_rvWindfall`, `neg_rvExpectedShortfall_neg_le_integral`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.06543v4`), Sections II-A
(`Δ_t^n = λ_t^n - π_t^n`), II-D (Eq. (6) Rockafellar–Uryasev CVaR constraint with `K = ⌊α T⌋`),
and III (mean, Expected Shortfall, and windfall revenue statistics).

## Formalization Notes

Section II-D specifies `K = ⌊α T⌋` in the discrete Rockafellar–Uryasev Expected Shortfall
constraint (`Eq. (6)`). When `α T` is not an integer, replacing `α T` with `⌊α T⌋` yields a
conservative upper bound on the exact empirical Expected Shortfall
(`floorSampleCVaR_ge_exactEmpiricalCVaR`) which can be strictly greater
(`floorSampleCVaR_gt_exactEmpiricalCVaR_fin3`), with equality when `α T = K`
(`floorSampleCVaR_eq_exactEmpiricalCVaR_of_eq`).
-/

public section

namespace Papers.arxiv_2210_06543

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

/-! ### Market Sample Dataset -/

/-- Historical market price sample dataset with `T` training periods and `N` biddable nodes. -/
@[ext]
structure MarketSample (T N : ℕ) where
  /-- Historical day-ahead locational marginal prices `λ_t^n` for `t : Fin T` and `n : Fin N`. -/
  dayAhead : Fin T → Fin N → ℝ
  /-- Historical real-time locational marginal prices `π_t^n` for `t : Fin T` and `n : Fin N`. -/
  realTime : Fin T → Fin N → ℝ

/-- Nodal spread (delta) price `Δ_t^n = λ_t^n - π_t^n` at sample `t` and node `n`. -/
def spread {T N : ℕ} (M : MarketSample T N) (t : Fin T) (n : Fin N) : ℝ :=
  M.dayAhead t n - M.realTime t n

theorem spread_def {T N : ℕ} (M : MarketSample T N) (t : Fin T) (n : Fin N) :
    spread M t n = M.dayAhead t n - M.realTime t n := by rfl

@[simp, grind =]
theorem spread_apply {T N : ℕ} (M : MarketSample T N) (t : Fin T) (n : Fin N) :
    spread M t n = M.dayAhead t n - M.realTime t n := by rfl

/-! ### Discrete Rockafellar–Uryasev CVaR Characterization -/

/-- Sample-based Rockafellar–Uryasev Expected Shortfall (`CVaR`) feasibility predicate with
positive tail-sample divisor `0 < K`. -/
def IsSampleCVaRFeasible (T : ℕ) (K rho : ℝ) (r : Fin T → ℝ) : Prop :=
  0 < K ∧ ∃ (z : Fin T → ℝ) (tau : ℝ),
    -tau + (∑ t, z t) / K ≤ rho ∧ (∀ t, 0 ≤ z t) ∧ (∀ t, tau - r t ≤ z t)

theorem isSampleCVaRFeasible_def (T : ℕ) (K rho : ℝ) (r : Fin T → ℝ) :
    IsSampleCVaRFeasible T K rho r ↔ 0 < K ∧ ∃ (z : Fin T → ℝ) (tau : ℝ),
      -tau + (∑ t, z t) / K ≤ rho ∧ (∀ t, 0 ≤ z t) ∧ (∀ t, tau - r t ≤ z t) := Iff.rfl

@[grind =]
theorem isSampleCVaRFeasible_iff (T : ℕ) (K rho : ℝ) (r : Fin T → ℝ) :
    IsSampleCVaRFeasible T K rho r ↔ 0 < K ∧ ∃ (z : Fin T → ℝ) (tau : ℝ),
      -tau + (∑ t, z t) / K ≤ rho ∧ (∀ t, 0 ≤ z t) ∧ (∀ t, tau - r t ≤ z t) := Iff.rfl

/-- Discrete Rockafellar–Uryasev objective `-τ + (∑ t : Fin T, max (τ - r t) 0) / K`. -/
noncomputable def discreteRUObj (T : ℕ) (K : ℝ) (r : Fin T → ℝ) (tau : ℝ) : ℝ :=
  -tau + (∑ t, max (tau - r t) 0) / K

theorem discreteRUObj_def (T : ℕ) (K : ℝ) (r : Fin T → ℝ) (tau : ℝ) :
    discreteRUObj T K r tau = -tau + (∑ t, max (tau - r t) 0) / K := by rfl

@[simp, grind =]
theorem discreteRUObj_apply (T : ℕ) (K : ℝ) (r : Fin T → ℝ) (tau : ℝ) :
    discreteRUObj T K r tau = -tau + (∑ t, max (tau - r t) 0) / K := by rfl

/-- For `0 < K`, `IsSampleCVaRFeasible T K rho r ↔ ∃ τ, discreteRUObj T K r τ ≤ ρ`. -/
theorem isSampleCVaRFeasible_iff_exists_discreteRUObj_le {T : ℕ} {K : ℝ} (hK : 0 < K)
    (rho : ℝ) (r : Fin T → ℝ) :
    IsSampleCVaRFeasible T K rho r ↔ ∃ tau : ℝ, discreteRUObj T K r tau ≤ rho := by
  rw [isSampleCVaRFeasible_iff]
  constructor
  · rintro ⟨_, z, tau, hObj, hz0, hzr⟩
    refine ⟨tau, ?_⟩
    rw [discreteRUObj_apply]
    have hsum : ∑ t : Fin T, max (tau - r t) 0 ≤ ∑ t : Fin T, z t :=
      Finset.sum_le_sum fun t _ ↦ max_le (hzr t) (hz0 t)
    linarith [div_le_div_of_nonneg_right hsum hK.le]
  · rintro ⟨tau, hObj⟩
    exact ⟨hK, fun t ↦ max (tau - r t) 0, tau, by simpa [discreteRUObj_apply] using hObj,
      fun _ ↦ le_max_right _ _, fun _ ↦ le_max_left _ _⟩

/-- Nonnegative linear combination closure for `IsSampleCVaRFeasible`. -/
theorem isSampleCVaRFeasible_add_mul {T : ℕ} {K rho₁ rho₂ : ℝ} {r₁ r₂ : Fin T → ℝ}
    (h₁ : IsSampleCVaRFeasible T K rho₁ r₁) (h₂ : IsSampleCVaRFeasible T K rho₂ r₂)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    IsSampleCVaRFeasible T K (c₁ * rho₁ + c₂ * rho₂) (fun t ↦ c₁ * r₁ t + c₂ * r₂ t) := by
  rcases h₁ with ⟨hK, z₁, tau₁, hO₁, hz₁, hr₁⟩
  rcases h₂ with ⟨_, z₂, tau₂, hO₂, hz₂, hr₂⟩
  refine ⟨hK, fun t ↦ c₁ * z₁ t + c₂ * z₂ t, c₁ * tau₁ + c₂ * tau₂, ?_,
    fun t ↦ add_nonneg (mul_nonneg hc₁ (hz₁ t)) (mul_nonneg hc₂ (hz₂ t)),
    fun t ↦ by nlinarith [hr₁ t, hr₂ t]⟩
  rw [(by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] :
    (∑ t, (c₁ * z₁ t + c₂ * z₂ t)) = c₁ * (∑ t, z₁ t) + c₂ * (∑ t, z₂ t))]
  have h1 := mul_le_mul_of_nonneg_left hO₁ hc₁
  have h2 := mul_le_mul_of_nonneg_left hO₂ hc₂
  have hid : -(c₁ * tau₁ + c₂ * tau₂) + (c₁ * ∑ t, z₁ t + c₂ * ∑ t, z₂ t) / K =
      c₁ * (-tau₁ + (∑ t, z₁ t) / K) + c₂ * (-tau₂ + (∑ t, z₂ t) / K) := by ring
  linarith

/-- Finite nonnegative sum closure for `IsSampleCVaRFeasible` with positive divisor `0 < K`. -/
theorem isSampleCVaRFeasible_sum {ι : Type*} (s : Finset ι)
    {T : ℕ} {K : ℝ} (hK : 0 < K) (rho : ι → ℝ) (c : ι → ℝ) (r : ι → Fin T → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hr : ∀ i ∈ s, IsSampleCVaRFeasible T K (rho i) (r i)) :
    IsSampleCVaRFeasible T K (∑ i ∈ s, c i * rho i) (fun t ↦ ∑ i ∈ s, c i * r i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨hK, fun _ ↦ 0, 0, by simp, fun _ ↦ le_rfl, fun _ ↦ by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, (funext fun t ↦ Finset.sum_insert ha :
      (fun t ↦ ∑ i ∈ insert a s, c i * r i t) = (fun t ↦ c a * r a t + ∑ i ∈ s, c i * r i t))]
    simpa only [one_mul] using isSampleCVaRFeasible_add_mul (hr a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hr i (Finset.mem_insert_of_mem hi)))
      (hc a (Finset.mem_insert_self a s)) zero_le_one

/-- Bridge identifying `discreteRUObj T (α * T) r τ` with `ChanceConstrained.cvarShiftObj` under
the empirical uniform distribution on `Fin T`. -/
theorem discreteRUObj_eq_cvarShiftObj_uniform {T : ℕ} (α : ℝ) (r : Fin T → ℝ) (tau : ℝ) :
    discreteRUObj T (α * T) r tau = ChanceConstrained.cvarShiftObj
      (ProbabilityTheory.uniformOn ((Finset.univ : Finset (Fin T)) : Set (Fin T)))
      (fun t ↦ -r t) α tau := by
  have hsum : ∑ t : Fin T, max (-r t + tau) 0 = ∑ t : Fin T, max (tau - r t) 0 :=
    Finset.sum_congr rfl fun t _ ↦ congrArg (max · 0) (add_comm (-r t) tau)
  rw [discreteRUObj_apply, ChanceConstrained.cvarShiftObj_apply, Finset.coe_univ,
    TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul,
    hsum, div_eq_mul_inv, mul_inv]
  ring

/-- For `0 < T` and `α ∈ (0, 1)`, `discreteRUObj T (α * T) r` attains its minimum at
`ProbabilityTheory.rvExpectedShortfall` of `-r` under the empirical uniform law. -/
theorem isLeast_range_discreteRUObj_eq_rvExpectedShortfall {T : ℕ} (hT : 0 < T) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (r : Fin T → ℝ) :
    IsLeast (Set.range (discreteRUObj T (α * T) r))
      (ProbabilityTheory.rvExpectedShortfall
        (ProbabilityTheory.uniformOn ((Finset.univ : Finset (Fin T)) : Set (Fin T)))
        (1 - α) (fun t ↦ -r t)) := by
  have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT
  rw [Finset.coe_univ]
  let P : Measure (Fin T) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin T))
  have : IsProbabilityMeasure P :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hInt : Integrable (fun t ↦ -r t) P := Integrable.of_finite
  have hLeast := ChanceConstrained.isLeast_range_cvarShiftObj hInt hα
  have hEq : ∀ tau : ℝ, discreteRUObj T (α * T) r tau =
      ChanceConstrained.cvarShiftObj P (fun t ↦ -r t) α tau := fun tau ↦ by
    simpa [P, Finset.coe_univ] using discreteRUObj_eq_cvarShiftObj_uniform α r tau
  have hRange : Set.range (discreteRUObj T (α * T) r) =
      Set.range (ChanceConstrained.cvarShiftObj P (fun t ↦ -r t) α) := by
    ext y
    simp only [Set.mem_range]
    constructor
    · rintro ⟨tau, rfl⟩
      exact ⟨tau, (hEq tau).symm⟩
    · rintro ⟨tau, rfl⟩
      exact ⟨tau, hEq tau⟩
  rwa [hRange]

/-- Equivalence between `IsSampleCVaRFeasible T (α * T) rho r` and the measure-theoretic
`ProbabilityTheory.rvExpectedShortfall` bound for `0 < T` and `α ∈ (0, 1)`. -/
theorem isSampleCVaRFeasible_iff_rvExpectedShortfall_le {T : ℕ} (hT : 0 < T) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (rho : ℝ) (r : Fin T → ℝ) :
    IsSampleCVaRFeasible T (α * T) rho r ↔ ProbabilityTheory.rvExpectedShortfall
      (ProbabilityTheory.uniformOn ((Finset.univ : Finset (Fin T)) : Set (Fin T)))
      (1 - α) (fun t ↦ -r t) ≤ rho := by
  rw [isSampleCVaRFeasible_iff_exists_discreteRUObj_le (mul_pos hα.1 (Nat.cast_pos.mpr hT))]
  have hLeast := isLeast_range_discreteRUObj_eq_rvExpectedShortfall hT hα r
  refine ⟨fun ⟨tau, htau⟩ ↦ (hLeast.2 ⟨tau, rfl⟩).trans htau, fun hES ↦ ?_⟩
  rcases hLeast.1 with ⟨tau, htau⟩
  exact ⟨tau, htau.le.trans hES⟩

/-- Bridge identifying `ProbabilityTheory.finCVaR` under `t ↦ (T : ℝ)⁻¹` with
`sInf (Set.range (discreteRUObj T (α * T) r))` for `[NeZero T]` and `α ∈ (0, 1)`. -/
theorem finCVaR_uniform_eq_sInf_discreteRUObj {T : ℕ} [NeZero T] {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (r : Fin T → ℝ) :
    ProbabilityTheory.finCVaR (fun _ : Fin T ↦ (T : ℝ)⁻¹) (1 - α) (fun t ↦ -r t) =
      sInf (Set.range (discreteRUObj T (α * T) r)) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (NeZero.pos T)
  have hq : ProbabilityTheory.IsProbDist (fun _ : Fin T ↦ (T : ℝ)⁻¹) :=
    ⟨fun _ ↦ inv_nonneg.mpr hT_pos.le, by simp [hT_pos.ne']⟩
  rw [ProbabilityTheory.finCVaR_eq_sInf_rockafellarUryasev hq
    ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩ (fun t ↦ -r t)]
  have hsum : ∀ v : ℝ,
      ∑ t, (T : ℝ)⁻¹ * max (-r t - v) 0 = (T : ℝ)⁻¹ * ∑ t, max (-v - r t) 0 :=
    fun v ↦ (Finset.mul_sum _ _ _).symm.trans
      (congrArg ((T : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun t _ ↦ by
        exact congrArg (max · 0) (by ring)))
  congr 1
  ext y
  simp only [Set.mem_range]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨-u, ?_⟩
    rw [discreteRUObj_apply, neg_neg, hsum u, sub_sub_cancel 1 α, div_eq_mul_inv, mul_inv]
    ring
  · rintro ⟨u, rfl⟩
    refine ⟨-u, ?_⟩
    rw [discreteRUObj_apply, hsum (-u), sub_sub_cancel 1 α, neg_neg u, div_eq_mul_inv, mul_inv]
    ring

/-- Equivalence between `IsSampleCVaRFeasible T (α * T) rho r` and the finite-state
`ProbabilityTheory.finCVaR` bound for `[NeZero T]` and `α ∈ (0, 1)`. -/
theorem isSampleCVaRFeasible_iff_finCVaR_le {T : ℕ} [NeZero T] {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (rho : ℝ) (r : Fin T → ℝ) :
    IsSampleCVaRFeasible T (α * T) rho r ↔
      ProbabilityTheory.finCVaR (fun _ : Fin T ↦ (T : ℝ)⁻¹) (1 - α) (fun t ↦ -r t) ≤ rho := by
  rw [isSampleCVaRFeasible_iff_rvExpectedShortfall_le (NeZero.pos T) hα rho r,
    finCVaR_uniform_eq_sInf_discreteRUObj hα r,
    (isLeast_range_discreteRUObj_eq_rvExpectedShortfall (NeZero.pos T) hα r).csInf_eq]

private lemma max_sub_eq_add_max_sub (tau x : ℝ) :
    max (tau - x) 0 = (tau - x) + max (x - tau) 0 := by
  rcases le_total tau x with h | h <;> simp [h]

private lemma sum_fin_split {T K : ℕ} (hKT : K ≤ T) (f : Fin T → ℝ) :
    ∑ i, f i = (∑ k : Fin K, f ⟨k.1, Nat.lt_of_lt_of_le k.2 hKT⟩) +
      (∑ j : Fin (T - K), f ⟨K + j.1, by omega⟩) := by
  let e : Fin K ⊕ Fin (T - K) ≃ Fin T := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hKT))
  rw [← (Fintype.sum_equiv e (fun x ↦ f (e x)) f fun _ ↦ rfl), Fintype.sum_sum_type]
  congr 1

private lemma discreteRUObj_split_identity {T K : ℕ} (hK1 : 1 ≤ K) (hKT : K ≤ T)
    (r : Fin T → ℝ) (tau : ℝ) :
    let s := r ∘ Tuple.sort r
    discreteRUObj T (K : ℝ) r tau =
      -(∑ k : Fin K, s ⟨k.1, Nat.lt_of_lt_of_le k.2 hKT⟩) / (K : ℝ) +
        ((∑ k : Fin K, max (s ⟨k.1, Nat.lt_of_lt_of_le k.2 hKT⟩ - tau) 0) +
          (∑ j : Fin (T - K), max (tau - s ⟨K + j.1, by omega⟩) 0)) / (K : ℝ) := by
  intro s
  have hK_ne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK1).ne'
  rw [discreteRUObj_apply]
  rw [← (Fintype.sum_equiv (Tuple.sort r) (fun i ↦ max (tau - s i) 0)
    (fun t ↦ max (tau - r t) 0) fun _ ↦ rfl), sum_fin_split hKT,
    Finset.sum_congr rfl fun k _ ↦
      max_sub_eq_add_max_sub tau (s ⟨k.1, Nat.lt_of_lt_of_le k.2 hKT⟩)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, add_div, sub_div, mul_div_cancel_left₀ _ hK_ne]
  ring

/-- **Exact order-statistic minimum of the discrete Rockafellar–Uryasev objective**: for
`1 ≤ K ≤ T`, `discreteRUObj T K r` attains its global minimum `-(∑ k : Fin K, r_{(k)}) / K` at
`τ = r_{(K - 1)}`. -/
theorem isLeast_range_discreteRUObj {T K : ℕ} (hK1 : 1 ≤ K) (hKT : K ≤ T)
    (r : Fin T → ℝ) :
    IsLeast (Set.range (discreteRUObj T (K : ℝ) r))
      (-(∑ k : Fin K, r (Tuple.sort r ⟨k.1, Nat.lt_of_lt_of_le k.2 hKT⟩)) / (K : ℝ)) := by
  let s := r ∘ Tuple.sort r
  have hs_mono : Monotone s := Tuple.monotone_sort r
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  refine ⟨⟨s ⟨K - 1, by omega⟩, ?_⟩, ?_⟩
  · rw [discreteRUObj_split_identity hK1 hKT r (s ⟨K - 1, by omega⟩),
      Finset.sum_eq_zero fun k _ ↦
        max_eq_right (sub_nonpos.mpr (hs_mono (Fin.mk_le_mk.mpr (by omega)))),
      Finset.sum_eq_zero fun j _ ↦
        max_eq_right (sub_nonpos.mpr (hs_mono (Fin.mk_le_mk.mpr (by omega)))),
      add_zero, zero_div, add_zero]
    rfl
  · rintro _ ⟨tau, rfl⟩
    rw [discreteRUObj_split_identity hK1 hKT r tau]
    have h1 : 0 ≤ ∑ k : Fin K, max (s ⟨k.1, Nat.lt_of_lt_of_le k.2 hKT⟩ - tau) 0 :=
      Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    have h2 : 0 ≤ ∑ j : Fin (T - K), max (tau - s ⟨K + j.1, by omega⟩) 0 :=
      Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    have hnn := div_nonneg (add_nonneg h1 h2) hK_pos.le
    change -(∑ k : Fin K, s ⟨k.1, Nat.lt_of_lt_of_le k.2 hKT⟩) / (K : ℝ) ≤ _
    linarith

private lemma bddBelow_range_discreteRUObj {T : ℕ} {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {K : ℕ} (hK1 : 1 ≤ K) (hK_eq : K = ⌊α * T⌋₊) (r : Fin T → ℝ) :
    BddBelow (Set.range (discreteRUObj T (α * T) r)) := by
  have hK_le_prod : (K : ℝ) ≤ α * T :=
    hK_eq ▸ Nat.floor_le (mul_nonneg hα.1.le (Nat.cast_nonneg T))
  have hAT_pos : 0 < α * T := lt_of_lt_of_le (Nat.cast_pos.mpr hK1) hK_le_prod
  have hAT_le_T : α * T ≤ (T : ℝ) :=
    (mul_le_mul_of_nonneg_right hα.2 (Nat.cast_nonneg T)).trans_eq (one_mul _)
  refine ⟨min 0 (-(∑ t, r t) / (α * T)), ?_⟩
  rintro _ ⟨tau, rfl⟩
  rw [discreteRUObj_apply]
  by_cases htau : tau < 0
  · have h1 : 0 ≤ ∑ t : Fin T, max (tau - r t) 0 := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    exact (min_le_left _ _).trans (by linarith [div_nonneg h1 hAT_pos.le])
  · have hsum_ge : (T : ℝ) * tau - ∑ t, r t ≤ ∑ t, max (tau - r t) 0 :=
      (by simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] :
        (T : ℝ) * tau - ∑ t, r t = ∑ t, (tau - r t)).trans_le
        (Finset.sum_le_sum fun t _ ↦ le_max_left _ _)
    have hdiv_ge := div_le_div_of_nonneg_right hsum_ge hAT_pos.le
    have hslope := div_nonneg (mul_nonneg (sub_nonneg.mpr hAT_le_T) (not_lt.mp htau)) hAT_pos.le
    have hid : -tau + ((T : ℝ) * tau - ∑ t, r t) / (α * T) =
        -(∑ t, r t) / (α * T) + ((T : ℝ) - α * T) * tau / (α * T) := by
      rw [← sub_eq_zero]
      nth_rw 1 [(mul_div_cancel_left₀ tau hAT_pos.ne').symm]
      simp only [neg_div, sub_div]
      ring
    exact (min_le_right _ _).trans (by linarith)

/-- **Floor-sample CVaR upper bound**: for `α ∈ (0, 1]` and `K = ⌊α * T⌋₊ ≥ 1`,
the floor-sample CVaR `-(∑ k : Fin K, r_{(k)}) / K` is at least the exact empirical CVaR
`sInf (Set.range (discreteRUObj T (α * T) r))`. -/
theorem floorSampleCVaR_ge_exactEmpiricalCVaR {T : ℕ} {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) {K : ℕ} (hK1 : 1 ≤ K) (hK_eq : K = ⌊α * T⌋₊)
    (r : Fin T → ℝ) (hKT : K ≤ T := by
      have hK_le : (K : ℝ) ≤ T := hK_eq ▸
        (Nat.floor_le (mul_nonneg hα.1.le (Nat.cast_nonneg T))).trans
          (by nlinarith [hα.2, Nat.cast_nonneg T])
      exact Nat.cast_le.mp hK_le) :
    -(∑ k : Fin K, r (Tuple.sort r ⟨k.1, Nat.lt_of_lt_of_le k.2 hKT⟩)) / (K : ℝ) ≥
      sInf (Set.range (discreteRUObj T (α * T) r)) := by
  have hK_le_prod : (K : ℝ) ≤ α * T :=
    hK_eq ▸ Nat.floor_le (mul_nonneg hα.1.le (Nat.cast_nonneg T))
  have hAT_le_T : α * T ≤ (T : ℝ) :=
    (mul_le_mul_of_nonneg_right hα.2 (Nat.cast_nonneg T)).trans_eq (one_mul _)
  rcases hKT.eq_or_lt with rfl | hKT_lt
  · rw [le_antisymm hAT_le_T hK_le_prod, (isLeast_range_discreteRUObj hK1 le_rfl r).csInf_eq]
  · let s := r ∘ Tuple.sort r
    have hs_mono : Monotone s := Tuple.monotone_sort r
    let tau1 : ℝ := s ⟨K, hKT_lt⟩
    refine (csInf_le (bddBelow_range_discreteRUObj hα hK1 hK_eq r) ⟨tau1, rfl⟩).trans ?_
    rw [discreteRUObj_apply, ← (Fintype.sum_equiv (Tuple.sort r) (fun i ↦ max (tau1 - s i) 0)
      (fun t ↦ max (tau1 - r t) 0) fun _ ↦ rfl), sum_fin_split hKT,
      (Finset.sum_eq_zero fun j _ ↦
        max_eq_right (sub_nonpos.mpr (hs_mono (Fin.mk_le_mk.mpr (by omega)))) :
        ∑ j : Fin (T - K), max (tau1 - s ⟨K + j.1, by omega⟩) 0 = 0), add_zero]
    have hsum1 : ∑ k : Fin K, max (tau1 - s ⟨k.1, Nat.lt_of_lt_of_le k.2 hKT⟩) 0 =
        (K : ℝ) * tau1 - ∑ k : Fin K, s ⟨k.1, Nat.lt_of_lt_of_le k.2 hKT⟩ := by
      dsimp only [tau1]
      rw [Finset.sum_congr rfl fun k _ ↦
        max_eq_left (sub_nonneg.mpr (hs_mono (Fin.mk_le_mk.mpr (Nat.le_of_lt k.2))))]
      simp [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hsum1]
    set SK : ℝ := ∑ k : Fin K, s ⟨k.1, Nat.lt_of_lt_of_le k.2 hKT⟩
    have hSK_le : SK ≤ (K : ℝ) * tau1 := calc
      SK ≤ ∑ _k : Fin K, tau1 :=
        Finset.sum_le_sum fun k _ ↦ hs_mono (Fin.mk_le_mk.mpr (Nat.le_of_lt k.2))
      _ = (K : ℝ) * tau1 := by simp
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
    have hAT_pos : 0 < α * T := lt_of_lt_of_le hK_pos hK_le_prod
    change -tau1 + ((K : ℝ) * tau1 - SK) / (α * T) ≤ -SK / (K : ℝ)
    rw [le_div_iff₀ hK_pos]
    have hmul := mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hK_le_prod hAT_pos.le)
      (sub_nonneg.mpr hSK_le)
    have hrew : (-tau1 + ((K : ℝ) * tau1 - SK) / (α * T)) * (K : ℝ) =
        -tau1 * (K : ℝ) + ((K : ℝ) * tau1 - SK) * ((K : ℝ) / (α * T)) := by ring
    linarith

/-- When `α * T = K`, floor-sample CVaR equals `sInf (Set.range (discreteRUObj T (α * T) r))`. -/
theorem floorSampleCVaR_eq_exactEmpiricalCVaR_of_eq {T K : ℕ} (hK1 : 1 ≤ K)
    (hKT : K ≤ T) {α : ℝ} (hEq : α * T = K) (r : Fin T → ℝ) :
    -(∑ k : Fin K, r (Tuple.sort r ⟨k.1, Nat.lt_of_lt_of_le k.2 hKT⟩)) / (K : ℝ) =
      sInf (Set.range (discreteRUObj T (α * T) r)) := by
  rw [hEq, (isLeast_range_discreteRUObj hK1 hKT r).csInf_eq]

/-- Counterexample showing strict inequality in `floorSampleCVaR_ge_exactEmpiricalCVaR` when
`α * T` is not an integer (`T = 3`, `α = 1 / 2`, `K = ⌊(1 / 2) * 3⌋₊ = 1`, `r = ![-10, -4, 0]`):
floor-sample CVaR is `10`, strictly exceeding the exact empirical CVaR `≤ 8`. -/
theorem floorSampleCVaR_gt_exactEmpiricalCVaR_fin3 :
    let r : Fin 3 → ℝ := ![-10, -4, 0]
    let K : ℕ := 1
    (K = ⌊(1 / 2 : ℝ) * (3 : ℕ)⌋₊) ∧
      sInf (Set.range (discreteRUObj 3 ((1 / 2 : ℝ) * (3 : ℕ)) r)) <
        -(∑ k : Fin K, r (Tuple.sort r ⟨k.1, by omega⟩)) / (K : ℝ) := by
  intro r K
  have hK_eq : K = ⌊(1 / 2 : ℝ) * (3 : ℕ)⌋₊ := by
    norm_num [K]
    exact Eq.symm (Nat.floor_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩)
  have hα : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hInf : sInf (Set.range (discreteRUObj 3 ((1 / 2 : ℝ) * (3 : ℕ)) r)) ≤ 8 := by
    refine (csInf_le (bddBelow_range_discreteRUObj hα (le_rfl) hK_eq r) ⟨-4, rfl⟩).trans ?_
    rw [discreteRUObj_apply, Fin.sum_univ_three]
    simp [r]
    norm_num
  have hSort0 : r (Tuple.sort r 0) = -10 := by
    have hmono := Tuple.monotone_sort r
    have h0 : r (Tuple.sort r 0) ≤ r 0 := by
      obtain ⟨j, hj⟩ := (Tuple.sort r).surjective 0
      simpa [hj] using hmono (Fin.zero_le j)
    have hGe : (-10 : ℝ) ≤ r (Tuple.sort r 0) := by
      generalize Tuple.sort r 0 = idx
      fin_cases idx <;> simp [r] ; norm_num
    have hr0 : r 0 = -10 := by simp [r]
    linarith [h0, hGe, hr0]
  refine ⟨hK_eq, ?_⟩
  simp only [K, Fin.sum_univ_one, Fin.val_zero, Nat.cast_one, div_one]
  change sInf (Set.range (discreteRUObj 3 ((1 / 2 : ℝ) * (3 : ℕ)) r)) < -r (Tuple.sort r 0)
  rw [hSort0]
  linarith

/-! ### Empirical and Continuous Revenue Tail Statistics (Section III) -/

/-- Sample mean revenue `(∑ t : Fin T, r t) / T`. -/
noncomputable def sampleMeanRevenue {T : ℕ} (r : Fin T → ℝ) : ℝ := (∑ t, r t) / T

theorem sampleMeanRevenue_def {T : ℕ} (r : Fin T → ℝ) :
    sampleMeanRevenue r = (∑ t, r t) / T := by rfl

@[simp, grind =]
theorem sampleMeanRevenue_apply {T : ℕ} (r : Fin T → ℝ) :
    sampleMeanRevenue r = (∑ t, r t) / T := by rfl

/-- Lower-tail sample Expected Shortfall `-(∑ k : Fin K, r_{(k)}) / K`. -/
noncomputable def sampleTailMeanLower {T : ℕ} (K : ℕ) (r : Fin T → ℝ) : ℝ :=
  -(∑ k : Fin K, if h : k.1 < T then r (Tuple.sort r ⟨k.1, h⟩) else 0) / K

theorem sampleTailMeanLower_def {T : ℕ} (K : ℕ) (r : Fin T → ℝ) : sampleTailMeanLower K r =
    -(∑ k : Fin K, if h : k.1 < T then r (Tuple.sort r ⟨k.1, h⟩) else 0) / K := by rfl

/-- Upper-tail sample windfall `(∑ k : Fin K, r_{(T - 1 - k)}) / K`. -/
noncomputable def sampleWindfall {T : ℕ} (K : ℕ) (r : Fin T → ℝ) : ℝ :=
  (∑ k : Fin K, if h : k.1 < T then r (Tuple.sort r (Fin.rev ⟨k.1, h⟩)) else 0) / K

theorem sampleWindfall_def {T : ℕ} (K : ℕ) (r : Fin T → ℝ) : sampleWindfall K r =
    (∑ k : Fin K, if h : k.1 < T then r (Tuple.sort r (Fin.rev ⟨k.1, h⟩)) else 0) / K := by rfl

/-- Explicit order-statistic sum formula for `sampleTailMeanLower` when `K ≤ T`. -/
theorem sampleTailMeanLower_eq_of_le {T K : ℕ} (hKT : K ≤ T) (r : Fin T → ℝ) :
    sampleTailMeanLower K r =
      -(∑ k : Fin K, r (Tuple.sort r ⟨k.1, Nat.lt_of_lt_of_le k.2 hKT⟩)) / K := by
  rw [sampleTailMeanLower_def]
  congr 1
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by
    split_ifs with h
    · rfl
    · exact False.elim (h (by omega))

/-- Explicit order-statistic sum formula for `sampleWindfall` when `K ≤ T`. -/
theorem sampleWindfall_eq_of_le {T K : ℕ} (hKT : K ≤ T) (r : Fin T → ℝ) :
    sampleWindfall K r =
      (∑ k : Fin K, r (Tuple.sort r (Fin.rev ⟨k.1, Nat.lt_of_lt_of_le k.2 hKT⟩))) / K := by
  rw [sampleWindfall_def]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by
    split_ifs with h
    · rfl
    · exact False.elim (h (by omega))

/-- **Windfall–Expected Shortfall Duality**: upper-tail windfall equals lower-tail Expected
Shortfall of negated revenues, `sampleWindfall K r = sampleTailMeanLower K (fun t ↦ -r t)`. -/
theorem sampleWindfall_eq_sampleTailMeanLower_neg {T : ℕ} (K : ℕ) (r : Fin T → ℝ) :
    sampleWindfall K r = sampleTailMeanLower K (fun t ↦ -r t) := by
  let σ1 : Equiv.Perm (Fin T) := Tuple.sort r * Fin.revPerm
  let σ2 : Equiv.Perm (Fin T) := Tuple.sort (fun t ↦ -r t)
  have hAnti1 : Antitone (r ∘ σ1) := fun i j hij ↦
    Tuple.monotone_sort r (Fin.rev_anti hij)
  have hAnti2 : Antitone (r ∘ σ2) := fun i j hij ↦ by
    have hle := Tuple.monotone_sort (fun t ↦ -r t) hij
    dsimp [σ2] at hle ⊢
    linarith
  have hEqPerm := Tuple.unique_antitone hAnti1 hAnti2
  rw [sampleWindfall_def, sampleTailMeanLower_def, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k.1 < T
  · simp only [hk, ↓reduceDIte]
    have hpt := congrFun hEqPerm ⟨k.1, hk⟩
    change r ((Tuple.sort r) (Fin.rev ⟨k.1, hk⟩)) =
      r ((Tuple.sort fun t ↦ -r t) ⟨k.1, hk⟩) at hpt
    linarith
  · simp [hk]

/-- **Lower-Tail Mean vs. Sample Mean Inequality**: for `0 < T`, `1 ≤ K`, and `K ≤ T`,
`-sampleTailMeanLower K r ≤ sampleMeanRevenue r`. -/
theorem neg_sampleTailMeanLower_le_sampleMeanRevenue {T K : ℕ} (hT : 0 < T) (hK1 : 1 ≤ K)
    (hKT : K ≤ T) (r : Fin T → ℝ) :
    -sampleTailMeanLower K r ≤ sampleMeanRevenue r := by
  rw [sampleTailMeanLower_eq_of_le hKT, sampleMeanRevenue_apply, neg_div, neg_neg]
  let s := r ∘ Tuple.sort r
  have hs_mono : Monotone s := Tuple.monotone_sort r
  rw [← (Fintype.sum_equiv (Tuple.sort r) s r fun _ ↦ rfl), sum_fin_split hKT]
  set SK : ℝ := ∑ k : Fin K, s ⟨k.1, Nat.lt_of_lt_of_le k.2 hKT⟩
  set SRem : ℝ := ∑ j : Fin (T - K), s ⟨K + j.1, by omega⟩
  have hSK_le : SK ≤ (K : ℝ) * s ⟨K - 1, by omega⟩ := calc
    SK ≤ ∑ _k : Fin K, s ⟨K - 1, by omega⟩ :=
      Finset.sum_le_sum fun k _ ↦ hs_mono (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt k.2))
    _ = (K : ℝ) * s ⟨K - 1, by omega⟩ := by simp
  have hm_le_SRem : ((T - K : ℕ) : ℝ) * s ⟨K - 1, by omega⟩ ≤ SRem := calc
    ((T - K : ℕ) : ℝ) * s ⟨K - 1, by omega⟩ = ∑ _j : Fin (T - K), s ⟨K - 1, by omega⟩ := by
      simp
    _ ≤ SRem := Finset.sum_le_sum fun j _ ↦ hs_mono (Fin.mk_le_mk.mpr (by omega))
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hcross : (T : ℝ) * SK ≤ (K : ℝ) * (SK + SRem) := by
    have h1 := mul_le_mul_of_nonneg_left hSK_le (Nat.cast_nonneg (T - K))
    have h2 := mul_le_mul_of_nonneg_left hm_le_SRem hK_pos.le
    rw [(by exact_mod_cast (Nat.add_sub_of_le hKT).symm :
      (T : ℝ) = (K : ℝ) + ((T - K : ℕ) : ℝ))]
    linarith
  change SK / (K : ℝ) ≤ (SK + SRem) / (T : ℝ)
  rw [le_div_iff₀ hT_pos, div_mul_eq_mul_div, div_le_iff₀ hK_pos]
  linarith

/-- **Sample Mean vs. Upper-Tail Windfall Inequality**: for `0 < T`, `1 ≤ K`, and `K ≤ T`,
`sampleMeanRevenue r ≤ sampleWindfall K r`. -/
theorem sampleMeanRevenue_le_sampleWindfall {T K : ℕ} (hT : 0 < T) (hK1 : 1 ≤ K)
    (hKT : K ≤ T) (r : Fin T → ℝ) :
    sampleMeanRevenue r ≤ sampleWindfall K r := by
  have hneg := neg_sampleTailMeanLower_le_sampleMeanRevenue hT hK1 hKT (fun t ↦ -r t)
  rw [← sampleWindfall_eq_sampleTailMeanLower_neg, sampleMeanRevenue_apply] at hneg
  simp only [Finset.sum_neg_distrib, neg_div] at hneg
  rw [sampleMeanRevenue_apply]
  linarith

/-- Measure-theoretic upper-tail windfall of a random variable `X` at tail level `α`:
`(1 / α) ∫_{1 - α}^1 q_u(X) du = rvExpectedShortfall P (1 - α) X`. -/
noncomputable def rvWindfall {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (α : ℝ) (X : Ω → ℝ) : ℝ :=
  ProbabilityTheory.rvExpectedShortfall P (1 - α) X

theorem rvWindfall_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    rvWindfall P α X = ProbabilityTheory.rvExpectedShortfall P (1 - α) X := by rfl

@[simp, grind =]
theorem rvWindfall_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    rvWindfall P α X = ProbabilityTheory.rvExpectedShortfall P (1 - α) X := by rfl

/-- For any integrable random variable `X` under probability measure `P` and `α ∈ (0, 1]`,
the expectation `∫ ω, X ω ∂P` is at most the upper-tail windfall `rvWindfall P α X`. -/
theorem integral_le_rvWindfall {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {X : Ω → ℝ} (hX : Integrable X P) :
    ∫ ω, X ω ∂P ≤ rvWindfall P α X := by
  rw [rvWindfall_apply, ProbabilityTheory.rvExpectedShortfall_apply]
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hInt : Integrable id (P.map X) :=
    (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX
  have hExp : ∫ ω, X ω ∂P = ∫ x, x ∂(P.map X) :=
    (integral_map hX.aemeasurable aestronglyMeasurable_id).symm
  rw [hExp]
  exact ProbabilityTheory.integral_le_expectedShortfall hInt
    ⟨sub_nonneg.mpr hα.2, sub_lt_self 1 hα.1⟩

/-- For any integrable random variable `X` under probability measure `P` and `α ∈ (0, 1]`,
the negated lower-tail Expected Shortfall `-rvExpectedShortfall P (1 - α) (-X)` is at most
`∫ ω, X ω ∂P`. -/
theorem neg_rvExpectedShortfall_neg_le_integral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {X : Ω → ℝ} (hX : Integrable X P) :
    -ProbabilityTheory.rvExpectedShortfall P (1 - α) (fun ω ↦ -X ω) ≤ ∫ ω, X ω ∂P := by
  have h := integral_le_rvWindfall P hα hX.neg
  change ∫ ω, -X ω ∂P ≤ rvWindfall P α (fun ω ↦ -X ω) at h
  rw [rvWindfall_apply, integral_neg] at h
  linarith

end Papers.arxiv_2210_06543
