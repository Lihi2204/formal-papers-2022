module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramis Movassagh, Mario Szegedy, Guanyang
   Wang, "Repeated averages on graphs", arXiv:2205.04535, https://arxiv.org/abs/2205.04535, DOI:
   https://doi.org/10.1214/24-aap2050. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04535.SpectralBounds
public import PaperLib.Combinatorics.SpectralGraph.HypercubeLaplacian
public import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.Lattice.Nat

/-!
# Repeated Averages on Graphs: Flow Technique and Path Graph `L¹` Mixing

Formalization of the flow upper-bound technique and its application to the path graph `P_n` from
Movassagh–Szegedy–Wang (`arXiv:2205.04535`), Section 3.2.2:

- `flowEventProb`, `flow_event_prob_bounds` (`eq:flow1`), and `flowEventProb_antitone`:
  probability sandwich `(ε / 2) ℙ[E(t)] ≤ 𝔼[‖v(t) - v̄‖₁] ≤ ε / 2 + 2 ℙ[E(t)]` and antitone
  decay `ℙ[E(t)] ≤ ℙ[E(s)]` for `s ≤ t`.
- `mixingTimeInit_le_of_flow_bound`, `mixingTimeInit_le_of_flow_expect`,
  `mixingTimeInit_le_of_flow`, `mixingTimeInit_le_of_flow_markov`, `mixingTimeL1_le_of_flow`, and
  `mixingTimeL1_le_of_flow_corners` (`prop: flow` and following remark): exact bounds
  `t_{ε, 1}(G, v(0)) ≤ 8 𝔼[F(v(0))] / (ε² C)` and `t_{ε, 1}(G) ≤ 8 E_max / (ε² C)`.
- `pathGraphEdgeEquiv`, `card_edgeFinset_pathGraph`, `pathGraph_edgeFinset_nonempty`,
  `gammaParam_pathGraph_bounds`, `antitone_avgWalk_pathGraph`, `pathFlowStep`, `pathPotential`,
  `pathFlow_tendsto_l1`, `pathGraph_mixingTimeInit_upper`, `pathGraph_mixingTimeInit_lower`,
  `pathGraph_mixingTimeInit_theta`, and `pathGraph_mixingTimeL1_lower` (`prop: L1, path`):
  `t_{ε, 1}(P_n, e₁) ≤ 8 n (n - 1)² / ε²` and `t_{ε, 1}(P_n, e₁) = Θ_ε(n³)`.
-/

namespace Papers.arxiv_2205_04535

open MeasureTheory Filter
open scoped BigOperators Matrix MeasureTheory

public section

variable {V : Type*}

/-! ### `L¹` distance bounds and flow-event probabilities -/

private lemma nonempty_of_edgeFinset_nonempty [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) : Nonempty V := by
  obtain ⟨e, _⟩ := hE
  induction e using Sym2.ind with
  | _ u _ => exact ⟨u⟩

/-- For any vector `v` on a nonempty finite set, `‖v̄‖₁ ≤ ‖v‖₁`. -/
lemma l1Norm_vecMean_le [Fintype V] [Nonempty V] (v : V → ℝ) :
    l1Norm (vecMean v) ≤ l1Norm v := by
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [l1Norm_def, l1Norm_def]
  simp only [vecMean_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, abs_mul,
    abs_inv, abs_of_pos hn]
  rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  exact Finset.abs_sum_le_sum_abs _ _

/-- If `‖v(0)‖₁ ≤ 1`, then `‖v(t) - v̄‖₁ ≤ 2` along every edge sequence. -/
lemma l1Norm_sub_vecMean_le_two_of_l1Norm_le_one [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v₀ : V → ℝ} (hv₀ : l1Norm v₀ ≤ 1)
    (t : ℕ) (ω : ℕ → G.edgeFinset) :
    l1Norm (avgWalk G v₀ t ω - vecMean v₀) ≤ 2 := by
  have h1 : l1Norm (avgWalk G v₀ t ω) ≤ 1 := by
    have hmono := lpNorm_pow_antitone G (le_refl 1) v₀ ω (Nat.zero_le t)
    simp only [avgWalk_zero, lpNorm_one, Real.rpow_one] at hmono
    exact hmono.trans hv₀
  have h2 : l1Norm (vecMean v₀) ≤ 1 := (l1Norm_vecMean_le v₀).trans hv₀
  have hsub : avgWalk G v₀ t ω - vecMean v₀ = avgWalk G v₀ t ω + -vecMean v₀ := sub_eq_add_neg _ _
  calc l1Norm (avgWalk G v₀ t ω - vecMean v₀)
      = l1Norm (avgWalk G v₀ t ω + -vecMean v₀) := by rw [hsub]
    _ ≤ l1Norm (avgWalk G v₀ t ω) + l1Norm (-vecMean v₀) := l1Norm_add_le _ _
    _ = l1Norm (avgWalk G v₀ t ω) + l1Norm (vecMean v₀) := by rw [l1Norm_neg]
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := by norm_num

/-! ### Section 3.2.2: The flow technique (`prop: flow`) -/

/-- Probability `ℙ[E(t)] = ℙ[‖v(t) - v̄‖₁ ≥ ε / 2]` from the proof of `prop: flow`, expressed
as the expectation of the indicator of the length-`t` cylinder event `E(t)`. -/
noncomputable def flowEventProb [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) (ε : ℝ) (t : ℕ) : ℝ :=
  avgExpect G hE (fun ω ↦ if ε / 2 ≤ l1Norm (avgWalk G v₀ t ω - vecMean v₀) then (1 : ℝ) else 0)

lemma flowEventProb_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) (ε : ℝ) (t : ℕ) :
    flowEventProb G hE v₀ ε t =
      avgExpect G hE
        (fun ω ↦ if ε / 2 ≤ l1Norm (avgWalk G v₀ t ω - vecMean v₀) then (1 : ℝ) else 0) := by
  unfold flowEventProb; rfl

/-- Monotone decay `ℙ[E(t)] ≤ ℙ[E(s)]` for `s ≤ t` by `l1Norm_sub_vecMean_antitone`. -/
theorem flowEventProb_antitone [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) (ε : ℝ)
    {s t : ℕ} (hst : s ≤ t) :
    flowEventProb G hE v₀ ε t ≤ flowEventProb G hE v₀ ε s := by
  rw [flowEventProb_def, flowEventProb_def]
  let g₁ : (Fin t → G.edgeFinset) → ℝ :=
    fun σ ↦ if ε / 2 ≤ l1Norm (avgWalkFin G v₀ σ - vecMean v₀) then (1 : ℝ) else 0
  let g₂ : (Fin t → G.edgeFinset) → ℝ :=
    fun σ ↦ if ε / 2 ≤
      l1Norm
        (avgWalkFin G v₀ (fun i : Fin s ↦ σ ⟨i.val, lt_of_lt_of_le i.isLt hst⟩) - vecMean v₀)
    then (1 : ℝ) else 0
  have hle : ∀ σ : Fin t → G.edgeFinset, g₁ σ ≤ g₂ σ := by
    intro σ
    let ω : ℕ → G.edgeFinset :=
      fun k ↦ if hk : k < t then σ ⟨k, hk⟩ else ⟨hE.choose, hE.choose_spec⟩
    have ht_eq : avgWalkFin G v₀ σ = avgWalk G v₀ t ω := by
      rw [avgWalk_eq_avgWalkFin]; congr 1; funext j; simp [ω, j.isLt]
    have hs_eq : avgWalkFin G v₀ (fun i : Fin s ↦ σ ⟨i.val, lt_of_lt_of_le i.isLt hst⟩) =
        avgWalk G v₀ s ω := by
      rw [avgWalk_eq_avgWalkFin]; congr 1; funext j
      simp [ω, lt_of_lt_of_le j.isLt hst]
    dsimp only [g₁, g₂]
    rw [ht_eq, hs_eq]
    by_cases ht : ε / 2 ≤ l1Norm (avgWalk G v₀ t ω - vecMean v₀)
    · have hs : ε / 2 ≤ l1Norm (avgWalk G v₀ s ω - vecMean v₀) :=
        le_trans ht (l1Norm_sub_vecMean_antitone G v₀ ω hst)
      simp only [ht, hs, ↓reduceIte, le_refl]
    · simp only [ht, ↓reduceIte]
      split_ifs <;> norm_num
  have hpre := avgExpect_prefix_mono G hE t hle
  have hlhs : (fun ω : ℕ → G.edgeFinset ↦ g₁ (fun i : Fin t ↦ ω i.val)) =
      fun ω ↦ if ε / 2 ≤ l1Norm (avgWalk G v₀ t ω - vecMean v₀) then (1 : ℝ) else 0 := by
    funext ω; simp only [g₁, avgWalk_eq_avgWalkFin]
  have hrhs : (fun ω : ℕ → G.edgeFinset ↦ g₂ (fun i : Fin t ↦ ω i.val)) =
      fun ω ↦ if ε / 2 ≤ l1Norm (avgWalk G v₀ s ω - vecMean v₀) then (1 : ℝ) else 0 := by
    funext ω; simp only [g₂, avgWalk_eq_avgWalkFin]
  rwa [hlhs, hrhs] at hpre

/-- Equation `eq:flow1`: for `‖v(0)‖₁ ≤ 1` and `ε > 0`,
`(ε / 2) ℙ[E(t)] ≤ 𝔼[‖v(t) - v̄‖₁] ≤ ε / 2 + 2 ℙ[E(t)]`. -/
theorem flow_event_prob_bounds [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) {v₀ : V → ℝ} (hv₀ : l1Norm v₀ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (t : ℕ) :
    (ε / 2) * flowEventProb G hE v₀ ε t ≤
        avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ t ω - vecMean v₀)) ∧
      avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ t ω - vecMean v₀)) ≤
        ε / 2 + 2 * flowEventProb G hE v₀ ε t := by
  have _ : Nonempty V := nonempty_of_edgeFinset_nonempty hE
  rw [flowEventProb_def]
  constructor
  · calc (ε / 2) * avgExpect G hE
            (fun ω ↦ if ε / 2 ≤ l1Norm (avgWalk G v₀ t ω - vecMean v₀) then (1 : ℝ) else 0)
        = avgExpect G hE (fun ω ↦ (ε / 2) *
            if ε / 2 ≤ l1Norm (avgWalk G v₀ t ω - vecMean v₀) then (1 : ℝ) else 0) :=
          (avgExpect_state_smul G hE v₀ t (ε / 2)
            (fun w ↦ if ε / 2 ≤ l1Norm (w - vecMean v₀) then (1 : ℝ) else 0)).symm
      _ ≤ avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ t ω - vecMean v₀)) := by
          refine avgExpect_state_mono G hE v₀ t
            (φ₁ := fun w ↦ (ε / 2) * if ε / 2 ≤ l1Norm (w - vecMean v₀) then (1 : ℝ) else 0)
            (φ₂ := fun w ↦ l1Norm (w - vecMean v₀)) fun w ↦ ?_
          by_cases h : ε / 2 ≤ l1Norm (w - vecMean v₀)
          · simp only [h, ↓reduceIte, mul_one]
          · simp only [h, ↓reduceIte, mul_zero]; exact l1Norm_nonneg _
  · have hbound : ∀ σ : Fin t → G.edgeFinset,
        l1Norm (avgWalkFin G v₀ σ - vecMean v₀) ≤
          ε / 2 + 2 * if ε / 2 ≤ l1Norm (avgWalkFin G v₀ σ - vecMean v₀) then (1 : ℝ) else 0 := by
      intro σ
      let ω : ℕ → G.edgeFinset :=
        fun k ↦ if hk : k < t then σ ⟨k, hk⟩ else ⟨hE.choose, hE.choose_spec⟩
      have hσ : avgWalkFin G v₀ σ = avgWalk G v₀ t ω := by
        rw [avgWalk_eq_avgWalkFin]; congr 1; funext j; simp [ω, j.isLt]
      have hle2 : l1Norm (avgWalkFin G v₀ σ - vecMean v₀) ≤ 2 := by
        rw [hσ]; exact l1Norm_sub_vecMean_le_two_of_l1Norm_le_one G hv₀ t ω
      by_cases h : ε / 2 ≤ l1Norm (avgWalkFin G v₀ σ - vecMean v₀)
      · simp only [h, ↓reduceIte, mul_one]; linarith
      · push Not at h
        simp only [not_le.mpr h, ↓reduceIte, mul_zero, add_zero]
        exact h.le
    have hpre := avgExpect_prefix_mono G hE t hbound
    have hlhs : (fun ω : ℕ → G.edgeFinset ↦ l1Norm (avgWalkFin G v₀ (fun i : Fin t ↦ ω i.val) -
          vecMean v₀)) = fun ω ↦ l1Norm (avgWalk G v₀ t ω - vecMean v₀) := by
      funext ω; rw [← avgWalk_eq_avgWalkFin]
    have hrhs : (fun ω : ℕ → G.edgeFinset ↦ ε / 2 + 2 *
          if ε / 2 ≤ l1Norm (avgWalkFin G v₀ (fun i : Fin t ↦ ω i.val) - vecMean v₀) then
            (1 : ℝ) else 0) =
        fun ω ↦ ε / 2 + 2 *
          if ε / 2 ≤ l1Norm (avgWalk G v₀ t ω - vecMean v₀) then (1 : ℝ) else 0 := by
      funext ω; rw [← avgWalk_eq_avgWalkFin]
    rw [hlhs, hrhs] at hpre
    calc avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ t ω - vecMean v₀))
        ≤ avgExpect G hE (fun ω ↦ ε / 2 + 2 *
            if ε / 2 ≤ l1Norm (avgWalk G v₀ t ω - vecMean v₀) then (1 : ℝ) else 0) := hpre
      _ = avgExpect G hE (fun _ ↦ ε / 2) +
            avgExpect G hE (fun ω ↦ 2 *
              if ε / 2 ≤ l1Norm (avgWalk G v₀ t ω - vecMean v₀) then (1 : ℝ) else 0) :=
          avgExpect_state_add G hE v₀ t (fun _ ↦ ε / 2)
            (fun w ↦ 2 * if ε / 2 ≤ l1Norm (w - vecMean v₀) then (1 : ℝ) else 0)
      _ = ε / 2 + 2 * avgExpect G hE (fun ω ↦
            if ε / 2 ≤ l1Norm (avgWalk G v₀ t ω - vecMean v₀) then (1 : ℝ) else 0) := by
          rw [avgExpect_const, avgExpect_state_smul G hE v₀ t 2
            (fun w ↦ if ε / 2 ≤ l1Norm (w - vecMean v₀) then (1 : ℝ) else 0)]

/-- If nonnegative integrable random variables `F l` have cumulative sums converging in `L¹`
to an integrable `F_tot`, then every finite partial sum of expectations is bounded by
`avgExpect G hE F_tot`. -/
theorem sum_avgExpect_le_of_tendsto_l1 [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty)
    (F : ℕ → (ℕ → G.edgeFinset) → ℝ) (F_tot : (ℕ → G.edgeFinset) → ℝ)
    (hF_nonneg : ∀ l ω, 0 ≤ F l ω)
    (hFl_int : ∀ l : ℕ, Integrable[edgeSeqMeasurableSpace G] (F l) (avgMeasure G hE))
    (hF_int : Integrable[edgeSeqMeasurableSpace G] F_tot (avgMeasure G hE))
    (hF_tendsto : Tendsto (fun k : ℕ ↦
      avgExpect G hE (fun ω ↦ |(∑ l ∈ Finset.range k, F l ω) - F_tot ω|)) atTop (nhds 0))
    (T : ℕ) :
    ∑ l ∈ Finset.range T, avgExpect G hE (F l) ≤ avgExpect G hE F_tot := by
  let _ : MeasurableSpace (ℕ → G.edgeFinset) := edgeSeqMeasurableSpace G
  have hsum_int : ∀ k : ℕ,
      Integrable (fun ω ↦ ∑ l ∈ Finset.range k, F l ω) (avgMeasure G hE) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (hFl_int k)
  have hsum_eq : ∀ k : ℕ,
      avgExpect G hE (fun ω ↦ ∑ l ∈ Finset.range k, F l ω) =
        ∑ l ∈ Finset.range k, avgExpect G hE (F l) := by
    intro k
    induction k with
    | zero =>
      rw [avgExpect_def]
      simp
    | succ k ih =>
      simp only [avgExpect_def] at ih ⊢
      simp_rw [Finset.sum_range_succ]
      rw [integral_add (hsum_int k) (hFl_int k), ih]
  have htend : Tendsto (fun k : ℕ ↦ avgExpect G hE (fun ω ↦ ∑ l ∈ Finset.range k, F l ω))
      atTop (nhds (avgExpect G hE F_tot)) := by
    rw [Metric.tendsto_atTop] at hF_tendsto ⊢
    intro δ hδ
    obtain ⟨N, hN⟩ := hF_tendsto δ hδ
    refine ⟨N, fun k hk ↦ ?_⟩
    have hNk := hN k hk
    rw [Real.dist_eq, sub_zero] at hNk
    rw [Real.dist_eq, avgExpect_def, avgExpect_def, ← integral_sub (hsum_int k) hF_int]
    have habs : |∫ ω, ((∑ l ∈ Finset.range k, F l ω) - F_tot ω) ∂(avgMeasure G hE)| ≤
        ∫ ω, |(∑ l ∈ Finset.range k, F l ω) - F_tot ω| ∂(avgMeasure G hE) :=
      abs_integral_le_integral_abs
    have hnn : 0 ≤ avgExpect G hE (fun ω ↦ |(∑ l ∈ Finset.range k, F l ω) - F_tot ω|) := by
      rw [avgExpect_def]; exact integral_nonneg fun _ ↦ abs_nonneg _
    rw [abs_of_nonneg hnn, avgExpect_def] at hNk
    exact lt_of_le_of_lt habs hNk
  refine ge_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop T] with k hk
  rw [hsum_eq k]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun l _ _ ↦ ?_
  rw [avgExpect_def]
  exact integral_nonneg fun ω ↦ hF_nonneg l ω

private lemma avgExpect_le_eps_at_floor_of_flow [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) {v₀ : V → ℝ} (hv₀ : l1Norm v₀ ≤ 1)
    {C M ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (F : ℕ → (ℕ → G.edgeFinset) → ℝ)
    (hdrift : ∀ l : ℕ,
      C * avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ l ω - vecMean v₀)) ≤
        avgExpect G hE (F l))
    (hsum_le : ∀ t : ℕ, ∑ l ∈ Finset.range t, avgExpect G hE (F l) ≤ M) :
    let s : ℕ := Nat.floor (8 * M / (ε ^ 2 * C))
    avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ s ω - vecMean v₀)) ≤ ε := by
  intro s
  set t : ℕ := s + 1
  have hchain : (t : ℝ) * (ε * C / 2) * flowEventProb G hE v₀ ε s ≤ M := by
    calc (t : ℝ) * (ε * C / 2) * flowEventProb G hE v₀ ε s
        = ∑ _l ∈ Finset.range t, (ε * C / 2) * flowEventProb G hE v₀ ε s := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ l ∈ Finset.range t, (ε * C / 2) * flowEventProb G hE v₀ ε l := by
          refine Finset.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact flowEventProb_antitone G hE v₀ ε (by
            have := Finset.mem_range.mp hl; omega)
      _ ≤ ∑ l ∈ Finset.range t,
            C * avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ l ω - vecMean v₀)) := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          have hfl := (flow_event_prob_bounds G hE hv₀ hε l).1
          have := mul_le_mul_of_nonneg_left hfl hC.le
          linarith
      _ ≤ ∑ l ∈ Finset.range t, avgExpect G hE (F l) :=
          Finset.sum_le_sum fun l _ ↦ hdrift l
      _ ≤ M := hsum_le t
  have ht_gt : 8 * M / (ε ^ 2 * C) < (t : ℝ) := by
    simpa [t, s] using Nat.lt_floor_add_one (8 * M / (ε ^ 2 * C))
  have hM_le : M ≤ (t : ℝ) * (ε * C / 2) * (ε / 4) := by
    have hden : (0 : ℝ) < ε ^ 2 * C := by positivity
    have hmul := mul_le_mul_of_nonneg_right ht_gt.le hden.le
    rw [div_mul_cancel₀ _ hden.ne'] at hmul
    linarith
  have hfac : (0 : ℝ) < (t : ℝ) * (ε * C / 2) := by
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos s)
    positivity
  have hprob_le : flowEventProb G hE v₀ ε s ≤ ε / 4 :=
    le_of_mul_le_mul_left (hchain.trans hM_le) hfac
  have hup := (flow_event_prob_bounds G hE hv₀ hε s).2
  linarith

/-- Finite-horizon expectation bound version of Proposition `prop: flow`: if every partial sum
`∑_{l < t} 𝔼[F(l)] ≤ M` (`M ≥ 0`) and `𝔼[F(l)] ≥ C 𝔼[‖v(l) - v̄‖₁]` for every `l : ℕ`, then
`t_{ε, 1}(G, v(0)) ≤ 8 M / (ε² C)`. -/
theorem mixingTimeInit_le_of_flow_bound [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) {v₀ : V → ℝ} (hv₀ : l1Norm v₀ ≤ 1)
    {C M ε : ℝ} (hC : 0 < C) (hM : 0 ≤ M) (hε : 0 < ε)
    (F : ℕ → (ℕ → G.edgeFinset) → ℝ)
    (hdrift : ∀ l : ℕ,
      C * avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ l ω - vecMean v₀)) ≤
        avgExpect G hE (F l))
    (hsum_le : ∀ t : ℕ, ∑ l ∈ Finset.range t, avgExpect G hE (F l) ≤ M) :
    (mixingTimeInit G hE v₀ ε : ℝ) ≤ 8 * M / (ε ^ 2 * C) := by
  have hmem := avgExpect_le_eps_at_floor_of_flow G hE hv₀ hC hε F hdrift hsum_le
  have hle : mixingTimeInit G hE v₀ ε ≤ Nat.floor (8 * M / (ε ^ 2 * C)) := by
    rw [mixingTimeInit_def]
    exact Nat.sInf_le hmem
  exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (div_nonneg (by positivity) (by positivity)))

/-- Unconditional-expectation `L¹`-limit version of Proposition `prop: flow`: if nonnegative
integrable flows `F l` converge in `L¹` to `F_tot` and satisfy `𝔼[F(l)] ≥ C 𝔼[‖v(l) - v̄‖₁]` for
every `l : ℕ`, then `t_{ε, 1}(G, v(0)) ≤ 8 𝔼[F_tot] / (ε² C)`. -/
theorem mixingTimeInit_le_of_flow_expect [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) {v₀ : V → ℝ} (hv₀ : l1Norm v₀ ≤ 1)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (F : ℕ → (ℕ → G.edgeFinset) → ℝ) (F_tot : (ℕ → G.edgeFinset) → ℝ)
    (hF_nonneg : ∀ l ω, 0 ≤ F l ω)
    (hFl_int : ∀ l : ℕ, Integrable[edgeSeqMeasurableSpace G] (F l) (avgMeasure G hE))
    (hF_int : Integrable[edgeSeqMeasurableSpace G] F_tot (avgMeasure G hE))
    (hF_tendsto : Tendsto (fun k : ℕ ↦
      avgExpect G hE (fun ω ↦ |(∑ l ∈ Finset.range k, F l ω) - F_tot ω|)) atTop (nhds 0))
    (hdrift : ∀ l : ℕ,
      C * avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ l ω - vecMean v₀)) ≤
        avgExpect G hE (F l)) :
    (mixingTimeInit G hE v₀ ε : ℝ) ≤ 8 * avgExpect G hE F_tot / (ε ^ 2 * C) := by
  have hsum := sum_avgExpect_le_of_tendsto_l1 G hE F F_tot hF_nonneg hFl_int hF_int hF_tendsto
  have hEF_nn : 0 ≤ avgExpect G hE F_tot := by simpa using hsum 0
  exact mixingTimeInit_le_of_flow_bound G hE hv₀ hC hEF_nn hε F hdrift hsum

/-- Conditional drift given `v(l) = w` implies the unconditional drift inequality
`C * 𝔼[‖v(l) - v̄‖₁] ≤ 𝔼[F(l)]`. -/
theorem avgExpect_ge_of_cond_drift [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) (C : ℝ) (l : ℕ)
    (g : (Fin (l + 1) → G.edgeFinset) → ℝ)
    (hcond : ∀ w : V → ℝ,
      let fib := Finset.univ.filter (fun σ : Fin l → G.edgeFinset ↦ avgWalkFin G v₀ σ = w)
      fib.Nonempty →
      C * l1Norm (w - vecMean v₀) ≤
        ((fib.card : ℝ) * (G.edgeFinset.card : ℝ))⁻¹ *
          ∑ σ ∈ fib, ∑ e : G.edgeFinset, g (Fin.snoc σ e)) :
    C * avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ l ω - vecMean v₀)) ≤
      avgExpect G hE (fun ω ↦ g (fun i : Fin (l + 1) ↦ ω i.val)) := by
  classical
  have hEpos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  rw [avgExpect_state_eq_finset_avg G hE v₀ l (fun w ↦ l1Norm (w - vecMean v₀)),
    avgExpect_prefix_eq_finset_avg G hE (l + 1) g]
  have hsnoc : ∑ τ : Fin (l + 1) → G.edgeFinset, g τ =
      ∑ σ : Fin l → G.edgeFinset, ∑ e : G.edgeFinset, g (Fin.snoc σ e) := by
    rw [← Fintype.sum_prod_type_right']
    refine Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (l + 1) ↦ G.edgeFinset)).symm
      (fun τ : Fin (l + 1) → G.edgeFinset ↦ g τ)
      (fun p : G.edgeFinset × (Fin l → G.edgeFinset) ↦ g (Fin.snoc p.2 p.1)) ?_
    intro τ
    simp only [Fin.snocEquiv, Equiv.coe_fn_symm_mk]
    congr 1
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp [Fin.init]
  rw [hsnoc]
  let img : Finset (V → ℝ) := Finset.univ.image (avgWalkFin G v₀ (t := l))
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Fin l → G.edgeFinset)),
      avgWalkFin G v₀ σ ∈ img := fun σ hσ ↦ Finset.mem_image_of_mem _ hσ
  have hfib_rhs : ∑ σ : Fin l → G.edgeFinset, ∑ e : G.edgeFinset, g (Fin.snoc σ e) =
      ∑ w ∈ img, ∑ σ ∈ Finset.univ.filter (fun σ : Fin l → G.edgeFinset ↦ avgWalkFin G v₀ σ = w),
        ∑ e : G.edgeFinset, g (Fin.snoc σ e) :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  have hfib_lhs : ∑ σ : Fin l → G.edgeFinset, l1Norm (avgWalkFin G v₀ σ - vecMean v₀) =
      ∑ w ∈ img, ∑ σ ∈ Finset.univ.filter (fun σ : Fin l → G.edgeFinset ↦ avgWalkFin G v₀ σ = w),
        l1Norm (avgWalkFin G v₀ σ - vecMean v₀) :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  have hsum_le : C * (G.edgeFinset.card : ℝ) *
        ∑ σ : Fin l → G.edgeFinset, l1Norm (avgWalkFin G v₀ σ - vecMean v₀) ≤
      ∑ σ : Fin l → G.edgeFinset, ∑ e : G.edgeFinset, g (Fin.snoc σ e) := by
    rw [hfib_lhs, hfib_rhs, Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    obtain ⟨σ₀, _, hσ₀⟩ := Finset.mem_image.mp hw
    set fib := Finset.univ.filter (fun σ : Fin l → G.edgeFinset ↦ avgWalkFin G v₀ σ = w)
    have hfib_ne : fib.Nonempty := ⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ₀⟩⟩
    have hfib_pos : (0 : ℝ) < (fib.card : ℝ) * (G.edgeFinset.card : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hfib_ne)) hEpos
    have hcw := hcond w hfib_ne
    have hmul := mul_le_mul_of_nonneg_left hcw hfib_pos.le
    rw [mul_inv_cancel_left₀ hfib_pos.ne'] at hmul
    have hconst : ∑ σ ∈ fib, l1Norm (avgWalkFin G v₀ σ - vecMean v₀) =
        (fib.card : ℝ) * l1Norm (w - vecMean v₀) := by
      have h1 : ∑ σ ∈ fib, l1Norm (avgWalkFin G v₀ σ - vecMean v₀) =
          ∑ _σ ∈ fib, l1Norm (w - vecMean v₀) :=
        Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
      rw [h1, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    linarith
  have hpow_nn : (0 : ℝ) ≤ (G.edgeFinset.card : ℝ)⁻¹ ^ (l + 1) := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hsum_le hpow_nn
  have hlhs_eq : (G.edgeFinset.card : ℝ)⁻¹ ^ (l + 1) *
        (C * (G.edgeFinset.card : ℝ) *
          ∑ σ : Fin l → G.edgeFinset, l1Norm (avgWalkFin G v₀ σ - vecMean v₀)) =
      C * (((G.edgeFinset.card : ℝ)⁻¹ ^ l) *
        ∑ σ : Fin l → G.edgeFinset, l1Norm (avgWalkFin G v₀ σ - vecMean v₀)) := by
    rw [pow_succ]
    field_simp [hEpos.ne']
  rw [hlhs_eq] at hscaled
  exact hscaled

/-- Proposition `prop: flow` (fixed-initialization conditional form): if `F(l, ·)` depends on the
first `l + 1` edges via `g l`, is nonnegative and integrable, converges in `L¹` to `F_tot`, and
satisfies `𝔼[F(l) | v(l) = w] ≥ C ‖w - v̄‖₁` for every reachable state `w`, then
`t_{ε, 1}(G, v(0)) ≤ 8 𝔼[F_tot] / (ε² C)`. -/
theorem mixingTimeInit_le_of_flow [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) {v₀ : V → ℝ} (hv₀ : l1Norm v₀ ≤ 1)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (g : ∀ l : ℕ, (Fin (l + 1) → G.edgeFinset) → ℝ) (F_tot : (ℕ → G.edgeFinset) → ℝ)
    (hg_nonneg : ∀ l σ, 0 ≤ g l σ)
    (hg_int : ∀ l : ℕ,
      Integrable[edgeSeqMeasurableSpace G]
        (fun ω ↦ g l (fun i : Fin (l + 1) ↦ ω i.val)) (avgMeasure G hE))
    (hF_int : Integrable[edgeSeqMeasurableSpace G] F_tot (avgMeasure G hE))
    (hF_tendsto : Tendsto (fun k : ℕ ↦
      avgExpect G hE (fun ω ↦
        |(∑ l ∈ Finset.range k, g l (fun i : Fin (l + 1) ↦ ω i.val)) - F_tot ω|)) atTop (nhds 0))
    (hcond : ∀ (l : ℕ) (w : V → ℝ),
      let fib := Finset.univ.filter (fun σ : Fin l → G.edgeFinset ↦ avgWalkFin G v₀ σ = w)
      fib.Nonempty →
      C * l1Norm (w - vecMean v₀) ≤
        ((fib.card : ℝ) * (G.edgeFinset.card : ℝ))⁻¹ *
          ∑ σ ∈ fib, ∑ e : G.edgeFinset, g l (Fin.snoc σ e)) :
    (mixingTimeInit G hE v₀ ε : ℝ) ≤ 8 * avgExpect G hE F_tot / (ε ^ 2 * C) :=
  mixingTimeInit_le_of_flow_expect G hE hv₀ hC hε
    (fun l ω ↦ g l (fun i : Fin (l + 1) ↦ ω i.val)) F_tot
    (fun l _ ↦ hg_nonneg l _) hg_int hF_int hF_tendsto
    (fun l ↦ avgExpect_ge_of_cond_drift G hE v₀ C l (g l) (hcond l))

/-- Markov step-flow form of `prop: flow` (Remark following `prop: flow`): if `F_step w e ≥ 0`
depends only on the current state `w` and chosen edge `e`, satisfies the single-step drift bound
on an invariant state predicate `P`, and every partial expected flow sum is bounded by `M ≥ 0`,
then `t_{ε, 1}(G, v(0)) ≤ 8 M / (ε² C)`. -/
theorem mixingTimeInit_le_of_flow_markov [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) {v₀ : V → ℝ} (hv₀ : l1Norm v₀ ≤ 1)
    {C M ε : ℝ} (hC : 0 < C) (hM : 0 ≤ M) (hε : 0 < ε)
    (P : (V → ℝ) → Prop) (hPv₀ : P v₀)
    (hP_step : ∀ {w : V → ℝ}, P w → ∀ e : G.edgeFinset, P (avgStep e.1 w))
    (F_step : (V → ℝ) → G.edgeFinset → ℝ)
    (hsum_le : ∀ t : ℕ,
      ∑ l ∈ Finset.range t, avgExpect G hE (fun ω ↦ F_step (avgWalk G v₀ l ω) (ω l)) ≤ M)
    (hdrift : ∀ w : V → ℝ, P w → vecMean w = vecMean v₀ →
      C * l1Norm (w - vecMean v₀) ≤
        (G.edgeFinset.card : ℝ)⁻¹ * ∑ e : G.edgeFinset, F_step w e) :
    (mixingTimeInit G hE v₀ ε : ℝ) ≤ 8 * M / (ε ^ 2 * C) := by
  let g : ∀ l : ℕ, (Fin (l + 1) → G.edgeFinset) → ℝ :=
    fun l σ ↦ F_step (avgWalkFin G v₀ (fun i : Fin l ↦ σ i.castSucc)) (σ (Fin.last l))
  have hg_eq : ∀ l ω, g l (fun i : Fin (l + 1) ↦ ω i.val) = F_step (avgWalk G v₀ l ω) (ω l) := by
    intro l ω
    simp only [g, Fin.val_last, Fin.val_castSucc, avgWalk_eq_avgWalkFin]
  have hP_fin : ∀ (l : ℕ) (σ : Fin l → G.edgeFinset), P (avgWalkFin G v₀ σ) := by
    intro l
    induction l with
    | zero => intro σ; rw [avgWalkFin_zero]; exact hPv₀
    | succ l ih => intro σ; rw [avgWalkFin_succ]; exact hP_step (ih _) _
  have hmean_fin : ∀ (l : ℕ) (σ : Fin l → G.edgeFinset),
      vecMean (avgWalkFin G v₀ σ) = vecMean v₀ := by
    intro l σ
    let ω : ℕ → G.edgeFinset :=
      fun k ↦ if hk : k < l then σ ⟨k, hk⟩ else ⟨hE.choose, hE.choose_spec⟩
    have hσ : avgWalkFin G v₀ σ = avgWalk G v₀ l ω := by
      rw [avgWalk_eq_avgWalkFin]; congr 1; funext j; simp [ω, j.isLt]
    rw [hσ, vecMean_avgWalk]
  refine mixingTimeInit_le_of_flow_bound G hE hv₀ hC hM hε
    (fun l ω ↦ F_step (avgWalk G v₀ l ω) (ω l)) ?_ hsum_le
  intro l
  rw [← funext (hg_eq l)]
  refine avgExpect_ge_of_cond_drift G hE v₀ C l (g l) ?_
  intro w fib hfib
  have hEpos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  have hfib_pos : (0 : ℝ) < (fib.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hfib)
  obtain ⟨σ₀, hσ₀⟩ := hfib
  have hw_eq : avgWalkFin G v₀ σ₀ = w := (Finset.mem_filter.mp hσ₀).2
  have hPw : P w := hw_eq ▸ hP_fin l σ₀
  have hmw : vecMean w = vecMean v₀ := hw_eq ▸ hmean_fin l σ₀
  have hsnoc_eval : ∀ σ ∈ fib, ∀ e : G.edgeFinset, g l (Fin.snoc σ e) = F_step w e := by
    intro σ hσ e
    have hσw : avgWalkFin G v₀ σ = w := (Finset.mem_filter.mp hσ).2
    simp only [g, Fin.snoc_last, Fin.snoc_castSucc, hσw]
  calc C * l1Norm (w - vecMean v₀)
      ≤ (G.edgeFinset.card : ℝ)⁻¹ * ∑ e : G.edgeFinset, F_step w e := hdrift w hPw hmw
    _ = ((fib.card : ℝ) * (G.edgeFinset.card : ℝ))⁻¹ *
          ((fib.card : ℝ) * ∑ e : G.edgeFinset, F_step w e) := by
        field_simp [hfib_pos.ne', hEpos.ne']
    _ = ((fib.card : ℝ) * (G.edgeFinset.card : ℝ))⁻¹ *
          ∑ σ ∈ fib, ∑ e : G.edgeFinset, g l (Fin.snoc σ e) := by
        congr 1
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun σ hσ ↦ Finset.sum_congr rfl fun e _ ↦
          (hsnoc_eval σ hσ e).symm

/-- Proposition `prop: flow` (uniform `t_{ε, 1}(G)` form): if every initialization `v₀` with
`‖v₀‖₁ ≤ 1` admits a flow with partial expected sums `≤ E_max` and uniform drift constant `C > 0`,
then `t_{ε, 1}(G) ≤ 8 E_max / (ε² C)`. -/
theorem mixingTimeL1_le_of_flow [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty)
    {C E_max ε : ℝ} (hC : 0 < C) (hE_max : 0 ≤ E_max) (hε : 0 < ε)
    (hflow : ∀ v₀ : V → ℝ, l1Norm v₀ ≤ 1 →
      ∃ F : ℕ → (ℕ → G.edgeFinset) → ℝ,
        (∀ l : ℕ, C * avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ l ω - vecMean v₀)) ≤
          avgExpect G hE (F l)) ∧
        (∀ t : ℕ, ∑ l ∈ Finset.range t, avgExpect G hE (F l) ≤ E_max)) :
    (mixingTimeL1 G hE ε : ℝ) ≤ 8 * E_max / (ε ^ 2 * C) := by
  set s : ℕ := Nat.floor (8 * E_max / (ε ^ 2 * C))
  have hmem : ∀ v₀ : V → ℝ, l1Norm v₀ = 1 →
      avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ s ω - vecMean v₀)) ≤ ε := by
    intro v₀ hv₀
    obtain ⟨F, hdrift, hmax⟩ := hflow v₀ hv₀.le
    exact avgExpect_le_eps_at_floor_of_flow G hE hv₀.le hC hε F hdrift hmax
  have hle : mixingTimeL1 G hE ε ≤ s := by
    rw [mixingTimeL1_def]
    exact Nat.sInf_le hmem
  exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (div_nonneg (by positivity) (by positivity)))

/-- Corner-initialization form of `mixingTimeL1_le_of_flow`: by `mixingTimeL1_eq_sInf_corners`,
it suffices to construct the flow for each standard basis corner `stdBasis i`. -/
theorem mixingTimeL1_le_of_flow_corners [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty)
    {C E_max ε : ℝ} (hC : 0 < C) (hE_max : 0 ≤ E_max) (hε : 0 < ε)
    (hflow : ∀ i : V,
      ∃ F : ℕ → (ℕ → G.edgeFinset) → ℝ,
        (∀ l : ℕ,
          C * avgExpect G hE (fun ω ↦ l1Norm (avgWalk G (stdBasis i) l ω - vecMean (stdBasis i))) ≤
            avgExpect G hE (F l)) ∧
        (∀ t : ℕ, ∑ l ∈ Finset.range t, avgExpect G hE (F l) ≤ E_max)) :
    (mixingTimeL1 G hE ε : ℝ) ≤ 8 * E_max / (ε ^ 2 * C) := by
  have _ : Nonempty V := nonempty_of_edgeFinset_nonempty hE
  set s : ℕ := Nat.floor (8 * E_max / (ε ^ 2 * C))
  have hmem : ∀ i : V,
      avgExpect G hE (fun ω ↦ l1Norm (avgWalk G (stdBasis i) s ω - vecMean (stdBasis i))) ≤ ε := by
    intro i
    obtain ⟨F, hdrift, hmax⟩ := hflow i
    exact avgExpect_le_eps_at_floor_of_flow G hE (l1Norm_stdBasis i).le hC hε F hdrift hmax
  have hle : mixingTimeL1 G hE ε ≤ s := by
    rw [mixingTimeL1_eq_sInf_corners]
    exact Nat.sInf_le hmem
  exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (div_nonneg (by positivity) (by positivity)))

/-! ### Section 3.2.2: Path graph `P_n` (`prop: L1, path`) -/

/-- Explicit bijection between `Fin (n - 1)` and the edges of `SimpleGraph.pathGraph n`, sending
`k` to `{k, k + 1}`. -/
def pathGraphEdgeEquiv (n : ℕ) : Fin (n - 1) ≃ (SimpleGraph.pathGraph n).edgeFinset where
  toFun k :=
    ⟨s(⟨k.val, by omega⟩, ⟨k.val + 1, by omega⟩),
      SimpleGraph.mem_edgeFinset.mpr (by simp [SimpleGraph.pathGraph_adj])⟩
  invFun e :=
    ⟨Sym2.lift ⟨fun a b : Fin n ↦ min a.val b.val, fun a b ↦ min_comm a.val b.val⟩ e.1, by
      rcases e with ⟨e, he⟩
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at he
        change min a.val b.val < n - 1
        omega⟩
  left_inv k := by
    apply Fin.ext
    change min k.val (k.val + 1) = k.val
    omega
  right_inv := by
    rintro ⟨e, he⟩
    apply Subtype.ext
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at he
      change s(⟨min a.val b.val, _⟩, ⟨min a.val b.val + 1, _⟩) = s(a, b)
      rcases he with hab | hba
      · have hmin : min a.val b.val = a.val := Nat.min_eq_left (by omega)
        have ha : (⟨min a.val b.val, by omega⟩ : Fin n) = a := Fin.ext hmin
        have hb : (⟨min a.val b.val + 1, by omega⟩ : Fin n) = b :=
          Fin.ext (by dsimp only; omega)
        rw [ha, hb]
      · have hmin : min a.val b.val = b.val := Nat.min_eq_right (by omega)
        have hb : (⟨min a.val b.val, by omega⟩ : Fin n) = b := Fin.ext hmin
        have ha : (⟨min a.val b.val + 1, by omega⟩ : Fin n) = a :=
          Fin.ext (by dsimp only; omega)
        rw [hb, ha, Sym2.eq_swap]

/-- Edge count of the path graph `P_n`: `|E(P_n)| = n - 1`. -/
theorem card_edgeFinset_pathGraph (n : ℕ) : (SimpleGraph.pathGraph n).edgeFinset.card = n - 1 := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (pathGraphEdgeEquiv n), Fintype.card_fin]

/-- For `n ≥ 2`, `SimpleGraph.pathGraph n` has at least one edge. -/
lemma pathGraph_edgeFinset_nonempty {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.pathGraph n).edgeFinset.Nonempty :=
  Finset.card_pos.mp (by rw [card_edgeFinset_pathGraph]; omega)

/-- Two-sided `Θ(n³)` bounds on `gammaParam (SimpleGraph.pathGraph n)` for all `n ≥ 2`:
`(n - 1) n² / π² ≤ γ(P_n) ≤ (n - 1) n² / 4`. -/
theorem gammaParam_pathGraph_bounds {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) - 1) * (n : ℝ) ^ 2 / Real.pi ^ 2 ≤ gammaParam (SimpleGraph.pathGraph n) ∧
      gammaParam (SimpleGraph.pathGraph n) ≤ ((n : ℝ) - 1) * (n : ℝ) ^ 2 / 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcard : ((SimpleGraph.pathGraph n).edgeFinset.card : ℝ) = (n : ℝ) - 1 := by
    rw [card_edgeFinset_pathGraph, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  set x : ℝ := Real.pi / (2 * (n : ℝ))
  have hx0 : 0 < x := div_pos Real.pi_pos (by positivity)
  have hx_le : x ≤ Real.pi / 2 := by
    dsimp only [x]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have hsin_lb : (n : ℝ)⁻¹ ≤ Real.sin x := by
    have h := Real.mul_le_sin hx0.le hx_le
    have hid : 2 / Real.pi * x = (n : ℝ)⁻¹ := by
      dsimp only [x]; field_simp [Real.pi_ne_zero, hn_pos.ne']
    rwa [hid] at h
  have hsin_ub : Real.sin x ≤ x := Real.sin_le hx0.le
  have hlam : (SimpleGraph.pathGraph n).algebraicConnectivity = 4 * Real.sin x ^ 2 :=
    SimpleGraph.algebraicConnectivity_pathGraph hn
  have hlam_lb : 4 / (n : ℝ) ^ 2 ≤ (SimpleGraph.pathGraph n).algebraicConnectivity := by
    rw [hlam]
    have hsq := pow_le_pow_left₀ (by positivity) hsin_lb 2
    rw [inv_pow] at hsq
    calc 4 / (n : ℝ) ^ 2 = 4 * ((n : ℝ) ^ 2)⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ 4 * Real.sin x ^ 2 := by linarith
  have hlam_ub : (SimpleGraph.pathGraph n).algebraicConnectivity ≤ Real.pi ^ 2 / (n : ℝ) ^ 2 := by
    rw [hlam]
    have hsq := pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi hx0.le
      (hx_le.trans (half_le_self Real.pi_pos.le))) hsin_ub 2
    have hid : 4 * x ^ 2 = Real.pi ^ 2 / (n : ℝ) ^ 2 := by
      dsimp only [x]; field_simp [hn_pos.ne']; ring
    linarith
  have hlam_pos : 0 < (SimpleGraph.pathGraph n).algebraicConnectivity :=
    lt_of_lt_of_le (by positivity) hlam_lb
  rw [gammaParam_def, hcard]
  constructor
  · rw [div_le_div_iff₀ (sq_pos_of_pos Real.pi_pos) hlam_pos]
    have hnn : (0 : ℝ) ≤ ((n : ℝ) - 1) * (n : ℝ) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlam_ub hnn
    have hsimp : ((n : ℝ) - 1) * (n : ℝ) ^ 2 * (Real.pi ^ 2 / (n : ℝ) ^ 2) =
        ((n : ℝ) - 1) * Real.pi ^ 2 := by field_simp [hn_pos.ne']
    linarith
  · rw [div_le_div_iff₀ hlam_pos (by norm_num : (0 : ℝ) < 4)]
    have hnn : (0 : ℝ) ≤ ((n : ℝ) - 1) * (n : ℝ) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlam_lb hnn
    have hsimp : ((n : ℝ) - 1) * (n : ℝ) ^ 2 * (4 / (n : ℝ) ^ 2) = ((n : ℝ) - 1) * 4 := by
      field_simp [hn_pos.ne']
    linarith

private lemma antitone_fin_iff_succ {n : ℕ} (v : Fin n → ℝ) :
    Antitone v ↔ ∀ (m : ℕ) (hm : m + 1 < n), v ⟨m + 1, hm⟩ ≤ v ⟨m, by omega⟩ := by
  constructor
  · intro hv m hm
    exact hv (by simp [Fin.le_def])
  · intro hsucc i j hij
    have hle : i.val ≤ j.val := hij
    suffices ∀ (k : ℕ) (hk : k < n), i.val ≤ k → v ⟨k, hk⟩ ≤ v i from this j.val j.isLt hle
    intro k hk hik
    induction k, hik using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      exact (hsucc m hk).trans (ih (by omega))

/-- The leftmost corner vector `stdBasis ⟨0, _⟩` is antitone on `Fin n`. -/
lemma antitone_stdBasis_zero {n : ℕ} (hn : 0 < n) :
    Antitone (stdBasis (⟨0, hn⟩ : Fin n)) := by
  intro i j hij
  have hle : i.val ≤ j.val := hij
  simp only [stdBasis_apply]
  by_cases hj : j = ⟨0, hn⟩
  · have hj0 : j.val = 0 := congrArg Fin.val hj
    have hi : i = ⟨0, hn⟩ := Fin.ext (by omega)
    simp [hi, hj]
  · simp only [hj, ↓reduceIte]
    split_ifs <;> norm_num

/-- Every edge averaging step on `SimpleGraph.pathGraph n` preserves antitonicity. -/
theorem antitone_avgStep_pathGraph {n : ℕ} {v : Fin n → ℝ} (hv : Antitone v)
    (e : (SimpleGraph.pathGraph n).edgeFinset) :
    Antitone (avgStep e.1 v) := by
  obtain ⟨k, rfl⟩ := (pathGraphEdgeEquiv n).surjective e
  rw [antitone_fin_iff_succ]
  intro m hm
  set a : Fin n := ⟨k.val, by omega⟩
  set b : Fin n := ⟨k.val + 1, by omega⟩
  change avgStep s(a, b) v ⟨m + 1, hm⟩ ≤ avgStep s(a, b) v ⟨m, by omega⟩
  have hab : v b ≤ v a := hv (by simp [a, b, Fin.le_def])
  have h1 : (⟨m + 1, hm⟩ : Fin n) = a ↔ m + 1 = k.val := Fin.ext_iff
  have h2 : (⟨m + 1, hm⟩ : Fin n) = b ↔ m = k.val := by simp [b, Fin.ext_iff]
  have h3 : (⟨m, by omega⟩ : Fin n) = a ↔ m = k.val := Fin.ext_iff
  have h4 : (⟨m, by omega⟩ : Fin n) = b ↔ m = k.val + 1 := Fin.ext_iff
  simp only [avgStep_mk, h1, h2, h3, h4]
  by_cases hmk : m = k.val
  · simp [hmk]
  · by_cases hmk1 : m + 1 = k.val
    · have hne1 : m ≠ k.val + 1 := by omega
      simp only [hmk1, true_or, ↓reduceIte, hmk, hne1, or_self]
      have hvm : v a ≤ v ⟨m, by omega⟩ := hv (by simp [a, Fin.le_def]; omega)
      linarith
    · by_cases hmk2 : m = k.val + 1
      · simp only [hmk1, hmk, or_self, ↓reduceIte]
        simp only [hmk2, or_true, ↓reduceIte]
        have hvm : v ⟨k.val + 1 + 1, by omega⟩ ≤ v b := hv (by simp [b, Fin.le_def])
        linarith
      · simp only [hmk1, hmk, hmk2, or_self, ↓reduceIte]
        exact hv (by simp [Fin.le_def])

/-- Starting from `e₁ = stdBasis ⟨0, _⟩`, every state `v(t)` on `P_n` is antitone. -/
theorem antitone_avgWalk_pathGraph {n : ℕ} (hn : 0 < n) (t : ℕ)
    (ω : ℕ → (SimpleGraph.pathGraph n).edgeFinset) :
    Antitone (avgWalk (SimpleGraph.pathGraph n) (stdBasis ⟨0, hn⟩) t ω) := by
  induction t with
  | zero => rw [avgWalk_zero]; exact antitone_stdBasis_zero hn
  | succ t ih => rw [avgWalk_succ]; exact antitone_avgStep_pathGraph ih (ω t)

/-- One-step mass flow across edge `e = {i, j}` of `P_n`: `|v_i - v_j| / 2`. -/
noncomputable def pathFlowStep {n : ℕ} (v : Fin n → ℝ)
    (e : (SimpleGraph.pathGraph n).edgeFinset) : ℝ :=
  Sym2.lift ⟨fun i j : Fin n ↦ |v i - v j| / 2, fun i j : Fin n ↦ by
    dsimp only; rw [abs_sub_comm]⟩ e.1

lemma pathFlowStep_def {n : ℕ} (v : Fin n → ℝ) (e : (SimpleGraph.pathGraph n).edgeFinset) :
    pathFlowStep v e =
      Sym2.lift ⟨fun i j : Fin n ↦ |v i - v j| / 2, fun i j : Fin n ↦ by
        dsimp only; rw [abs_sub_comm]⟩ e.1 := by
  unfold pathFlowStep; rfl

lemma pathFlowStep_nonneg {n : ℕ} (v : Fin n → ℝ) (e : (SimpleGraph.pathGraph n).edgeFinset) :
    0 ≤ pathFlowStep v e := by
  rcases e with ⟨e, _⟩
  induction e using Sym2.ind with
  | _ i j => exact div_nonneg (abs_nonneg _) (by norm_num)

lemma pathFlowStep_equiv_of_antitone {n : ℕ} {v : Fin n → ℝ} (hv : Antitone v) (k : Fin (n - 1)) :
    pathFlowStep v (pathGraphEdgeEquiv n k) =
      (v ⟨k.val, by omega⟩ - v ⟨k.val + 1, by omega⟩) / 2 := by
  change |v ⟨k.val, by omega⟩ - v ⟨k.val + 1, by omega⟩| / 2 = _
  have hle : v ⟨k.val + 1, by omega⟩ ≤ v ⟨k.val, by omega⟩ := hv (by simp [Fin.le_def])
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]

/-- Linear center-of-mass potential `Ψ(v) = ∑_{k=0}^{n-1} k · v_k` on `P_n`. -/
def pathPotential {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, (k.val : ℝ) * v k

lemma pathPotential_def {n : ℕ} (v : Fin n → ℝ) :
    pathPotential v = ∑ k : Fin n, (k.val : ℝ) * v k := by
  unfold pathPotential; rfl

/-- Exact telescoping identity: averaging an edge `e = {k, k + 1}` on an antitone vector increases
`pathPotential` by exactly `pathFlowStep v e`. -/
theorem pathPotential_avgStep_sub {n : ℕ} {v : Fin n → ℝ} (hv : Antitone v)
    (e : (SimpleGraph.pathGraph n).edgeFinset) :
    pathPotential (avgStep e.1 v) - pathPotential v = pathFlowStep v e := by
  obtain ⟨k, rfl⟩ := (pathGraphEdgeEquiv n).surjective e
  rw [pathFlowStep_equiv_of_antitone hv k]
  set a : Fin n := ⟨k.val, by omega⟩
  set b : Fin n := ⟨k.val + 1, by omega⟩
  have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; simp [a, b] at this
  have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  change pathPotential (avgStep s(a, b) v) - pathPotential v = (v a - v b) / 2
  have h1 : pathPotential (avgStep s(a, b) v) =
      (a.val : ℝ) * avgStep s(a, b) v a + (b.val : ℝ) * avgStep s(a, b) v b +
        ∑ j ∈ (Finset.univ.erase a).erase b, (j.val : ℝ) * avgStep s(a, b) v j := by
    rw [pathPotential_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ _ hb_mem, add_assoc]
  have h2 : pathPotential v =
      (a.val : ℝ) * v a + (b.val : ℝ) * v b +
        ∑ j ∈ (Finset.univ.erase a).erase b, (j.val : ℝ) * v j := by
    rw [pathPotential_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ _ hb_mem, add_assoc]
  have hrest : ∑ j ∈ (Finset.univ.erase a).erase b, (j.val : ℝ) * avgStep s(a, b) v j =
      ∑ j ∈ (Finset.univ.erase a).erase b, (j.val : ℝ) * v j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hj
    rw [avgStep_mk_of_ne hj.2.1 hj.1 v]
  rw [h1, h2, hrest, avgStep_mk_left, avgStep_mk_right]
  have hb_val : (b.val : ℝ) = (a.val : ℝ) + 1 := by simp [a, b]
  rw [hb_val]
  ring

/-- Cumulative mass flow up to time `T` equals `pathPotential (v(T))` starting from `e₁`. -/
theorem sum_pathFlowStep_eq_pathPotential {n : ℕ} (hn : 0 < n) (T : ℕ)
    (ω : ℕ → (SimpleGraph.pathGraph n).edgeFinset) :
    ∑ l ∈ Finset.range T,
        pathFlowStep (avgWalk (SimpleGraph.pathGraph n) (stdBasis ⟨0, hn⟩) l ω) (ω l) =
      pathPotential (avgWalk (SimpleGraph.pathGraph n) (stdBasis ⟨0, hn⟩) T ω) := by
  induction T with
  | zero =>
    simp only [Finset.sum_range_zero, avgWalk_zero, pathPotential_def, stdBasis_apply]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = ⟨0, hn⟩
    · subst hk; simp
    · simp [hk]
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, avgWalk_succ]
    have hstep := pathPotential_avgStep_sub (antitone_avgWalk_pathGraph hn T ω) (ω T)
    linarith

private lemma two_mul_sum_fin_val (n : ℕ) :
    2 * ∑ k : Fin n, (k.val : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    linarith

lemma pathPotential_vecMean_stdBasis {n : ℕ} (hn : 0 < n) :
    pathPotential (vecMean (stdBasis (⟨0, hn⟩ : Fin n))) = ((n : ℝ) - 1) / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [pathPotential_def]
  simp only [vecMean_stdBasis, Fintype.card_fin, ← Finset.sum_mul]
  have hsum := two_mul_sum_fin_val n
  have : ∑ k : Fin n, (k.val : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by linarith
  rw [this]
  field_simp [hn_pos.ne']

/-- Exact `L¹` convergence of cumulative mass flow on `P_n` starting from `e₁` to the constant
limit `(n - 1) / 2`. -/
theorem pathFlow_tendsto_l1 {n : ℕ} (hn : 2 ≤ n) :
    let hE := pathGraph_edgeFinset_nonempty hn
    let v₀ : Fin n → ℝ := stdBasis ⟨0, by omega⟩
    Tendsto (fun k : ℕ ↦
      avgExpect (SimpleGraph.pathGraph n) hE (fun ω ↦
        |(∑ l ∈ Finset.range k, pathFlowStep (avgWalk (SimpleGraph.pathGraph n) v₀ l ω) (ω l)) -
          ((n : ℝ) - 1) / 2|)) atTop (nhds 0) := by
  intro hE v₀
  have _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hconn : (SimpleGraph.pathGraph n).Connected :=
    SimpleGraph.connected_pathGraph.mpr (by omega)
  have hle : ∀ k : ℕ,
      avgExpect (SimpleGraph.pathGraph n) hE (fun ω ↦
        |(∑ l ∈ Finset.range k, pathFlowStep (avgWalk (SimpleGraph.pathGraph n) v₀ l ω) (ω l)) -
          ((n : ℝ) - 1) / 2|) ≤
      ((n : ℝ) * Real.sqrt (n : ℝ) * l2Norm (v₀ - vecMean v₀)) *
        (Real.sqrt (1 - (2 * gammaParam (SimpleGraph.pathGraph n))⁻¹)) ^ k := by
    intro k
    have hmono : avgExpect (SimpleGraph.pathGraph n) hE (fun ω ↦
          |(∑ l ∈ Finset.range k, pathFlowStep (avgWalk (SimpleGraph.pathGraph n) v₀ l ω) (ω l)) -
            ((n : ℝ) - 1) / 2|) ≤
        avgExpect (SimpleGraph.pathGraph n) hE (fun ω ↦
          (n : ℝ) * l1Norm (avgWalk (SimpleGraph.pathGraph n) v₀ k ω - vecMean v₀)) := by
      have hlhs : (fun ω : ℕ → (SimpleGraph.pathGraph n).edgeFinset ↦
            |(∑ l ∈ Finset.range k,
                pathFlowStep (avgWalk (SimpleGraph.pathGraph n) v₀ l ω) (ω l)) -
              ((n : ℝ) - 1) / 2|) =
          fun ω ↦ |pathPotential (avgWalk (SimpleGraph.pathGraph n) v₀ k ω) -
            ((n : ℝ) - 1) / 2| := by
        funext ω; rw [sum_pathFlowStep_eq_pathPotential (by omega)]
      rw [hlhs]
      refine avgExpect_state_mono (SimpleGraph.pathGraph n) hE v₀ k
        (φ₁ := fun w ↦ |pathPotential w - ((n : ℝ) - 1) / 2|)
        (φ₂ := fun w ↦ (n : ℝ) * l1Norm (w - vecMean v₀)) fun w ↦ ?_
      rw [← pathPotential_vecMean_stdBasis (by omega : 0 < n), pathPotential_def, pathPotential_def,
        ← Finset.sum_sub_distrib]
      calc |∑ i : Fin n, ((i.val : ℝ) * w i - (i.val : ℝ) * vecMean v₀ i)|
          ≤ ∑ i : Fin n, |(i.val : ℝ) * w i - (i.val : ℝ) * vecMean v₀ i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, (n : ℝ) * |w i - vecMean v₀ i| := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [show (i.val : ℝ) * w i - (i.val : ℝ) * vecMean v₀ i =
              (i.val : ℝ) * (w i - vecMean v₀ i) by ring, abs_mul,
              abs_of_nonneg (Nat.cast_nonneg i.val)]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le) (abs_nonneg _)
        _ = (n : ℝ) * l1Norm (w - vecMean v₀) := by
            rw [← Finset.mul_sum, l1Norm_def]; rfl
    have hrate0 : 0 ≤ 1 - (2 * gammaParam (SimpleGraph.pathGraph n))⁻¹ := by
      have h1 := one_le_two_mul_gammaParam hconn
      have : (2 * gammaParam (SimpleGraph.pathGraph n))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
      linarith
    have hpow_eq : (1 - (2 * gammaParam (SimpleGraph.pathGraph n))⁻¹) ^ ((k : ℝ) / 2) =
        (Real.sqrt (1 - (2 * gammaParam (SimpleGraph.pathGraph n))⁻¹)) ^ k := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hrate0]
      congr 1; ring
    have hl21 := l21_convergence_upper hconn hE v₀ k
    simp only [Fintype.card_fin] at hl21
    calc avgExpect (SimpleGraph.pathGraph n) hE (fun ω ↦
            |(∑ l ∈ Finset.range k,
                pathFlowStep (avgWalk (SimpleGraph.pathGraph n) v₀ l ω) (ω l)) -
              ((n : ℝ) - 1) / 2|)
        ≤ avgExpect (SimpleGraph.pathGraph n) hE (fun ω ↦
            (n : ℝ) * l1Norm (avgWalk (SimpleGraph.pathGraph n) v₀ k ω - vecMean v₀)) := hmono
      _ = (n : ℝ) * avgExpect (SimpleGraph.pathGraph n) hE
            (fun ω ↦ l1Norm (avgWalk (SimpleGraph.pathGraph n) v₀ k ω - vecMean v₀)) :=
          avgExpect_state_smul (SimpleGraph.pathGraph n) hE v₀ k (n : ℝ)
            (fun w ↦ l1Norm (w - vecMean v₀))
      _ ≤ (n : ℝ) * ((1 - (2 * gammaParam (SimpleGraph.pathGraph n))⁻¹) ^ ((k : ℝ) / 2) *
            Real.sqrt (n : ℝ) * l2Norm (v₀ - vecMean v₀)) :=
          mul_le_mul_of_nonneg_left hl21 (Nat.cast_nonneg n)
      _ = ((n : ℝ) * Real.sqrt (n : ℝ) * l2Norm (v₀ - vecMean v₀)) *
            (Real.sqrt (1 - (2 * gammaParam (SimpleGraph.pathGraph n))⁻¹)) ^ k := by
          rw [hpow_eq]; ring
  have hnonneg : ∀ k : ℕ, 0 ≤ avgExpect (SimpleGraph.pathGraph n) hE (fun ω ↦
      |(∑ l ∈ Finset.range k, pathFlowStep (avgWalk (SimpleGraph.pathGraph n) v₀ l ω) (ω l)) -
        ((n : ℝ) - 1) / 2|) := fun k ↦ by
    rw [avgExpect_def]
    exact integral_nonneg fun _ ↦ abs_nonneg _
  have hr_lt : Real.sqrt (1 - (2 * gammaParam (SimpleGraph.pathGraph n))⁻¹) < 1 := by
    have hg : 0 < gammaParam (SimpleGraph.pathGraph n) := gammaParam_pos hconn
    have hlt1 : 1 - (2 * gammaParam (SimpleGraph.pathGraph n))⁻¹ < 1 := by
      have : 0 < (2 * gammaParam (SimpleGraph.pathGraph n))⁻¹ := by positivity
      linarith
    exact Real.sqrt_lt' (by norm_num) |>.mpr (by simpa using hlt1)
  have htend_rhs : Tendsto (fun k : ℕ ↦
      ((n : ℝ) * Real.sqrt (n : ℝ) * l2Norm (v₀ - vecMean v₀)) *
        (Real.sqrt (1 - (2 * gammaParam (SimpleGraph.pathGraph n))⁻¹)) ^ k) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) hr_lt).const_mul _
  exact squeeze_zero hnonneg hle htend_rhs

/-- Conditional drift lower bound on `P_n` (proof of `prop: L1, path`): for every antitone
vector `v : Fin n → ℝ` (`n ≥ 2`),
`((n - 1)⁻¹) ∑_{e ∈ E(P_n)} pathFlowStep v e = (v 0 - v (n - 1)) / (2 (n - 1))` and this is
at least `‖v - v̄‖₁ / (2 n (n - 1))`. -/
theorem pathFlowStep_expect_ge {n : ℕ} (hn : 2 ≤ n) {v : Fin n → ℝ} (hv : Antitone v) :
    (2 * (n : ℝ) * ((n : ℝ) - 1))⁻¹ * l1Norm (v - vecMean v) ≤
      ((SimpleGraph.pathGraph n).edgeFinset.card : ℝ)⁻¹ *
        ∑ e : (SimpleGraph.pathGraph n).edgeFinset, pathFlowStep v e := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcard : ((SimpleGraph.pathGraph n).edgeFinset.card : ℝ) = (n : ℝ) - 1 := by
    rw [card_edgeFinset_pathGraph, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hsum : ∑ e : (SimpleGraph.pathGraph n).edgeFinset, pathFlowStep v e =
      (v ⟨0, by omega⟩ - v ⟨n - 1, by omega⟩) / 2 := by
    rw [← Fintype.sum_equiv (pathGraphEdgeEquiv n) _ _ (fun _ ↦ rfl)]
    simp_rw [pathFlowStep_equiv_of_antitone hv, ← Finset.sum_div]
    congr 1
    let f : ℕ → ℝ := fun k ↦ if hk : k < n then v ⟨k, hk⟩ else 0
    have htele : ∑ k : Fin (n - 1), (v ⟨k.val, by omega⟩ - v ⟨k.val + 1, by omega⟩) =
        ∑ k : Fin (n - 1), (f k.val - f (k.val + 1)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1 : k.val < n := by omega
      have hk2 : k.val + 1 < n := by omega
      simp [f, hk1, hk2]
    rw [htele, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ f k - f (k + 1)) (n - 1),
      Finset.sum_range_sub']
    have h0 : 0 < n := by omega
    have hlast : n - 1 < n := by omega
    simp [f, h0, hlast]
  have hmean_bounds : v ⟨n - 1, by omega⟩ ≤ vecMean v ⟨0, by omega⟩ ∧
      vecMean v ⟨0, by omega⟩ ≤ v ⟨0, by omega⟩ := by
    rw [vecMean_apply, Fintype.card_fin]
    constructor
    · have hle : ∑ _i : Fin n, v ⟨n - 1, by omega⟩ ≤ ∑ i : Fin n, v i :=
        Finset.sum_le_sum fun i _ ↦ hv (by simp [Fin.le_def]; omega)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
      have := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hn_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at this
    · have hle : ∑ i : Fin n, v i ≤ ∑ _i : Fin n, v ⟨0, by omega⟩ :=
        Finset.sum_le_sum fun i _ ↦ hv (by simp [Fin.le_def])
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
      have := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hn_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at this
  have hl1_le : l1Norm (v - vecMean v) ≤ (n : ℝ) * (v ⟨0, by omega⟩ - v ⟨n - 1, by omega⟩) := by
    rw [l1Norm_def]
    calc ∑ i : Fin n, |v i - vecMean v i|
        ≤ ∑ _i : Fin n, (v ⟨0, by omega⟩ - v ⟨n - 1, by omega⟩) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi_lb : v ⟨n - 1, by omega⟩ ≤ v i := hv (by simp [Fin.le_def]; omega)
          have hi_ub : v i ≤ v ⟨0, by omega⟩ := hv (by simp [Fin.le_def])
          have hm_eq : vecMean v i = vecMean v ⟨0, by omega⟩ := by simp [vecMean_apply]
          rw [hm_eq, abs_le]
          constructor <;> linarith [hmean_bounds.1, hmean_bounds.2]
      _ = (n : ℝ) * (v ⟨0, by omega⟩ - v ⟨n - 1, by omega⟩) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hcard, hsum]
  have hmul := mul_le_mul_of_nonneg_left hl1_le
    (by positivity : (0 : ℝ) ≤ (2 * (n : ℝ) * ((n : ℝ) - 1))⁻¹)
  have hrhs :
      (2 * (n : ℝ) * ((n : ℝ) - 1))⁻¹ *
        ((n : ℝ) * (v ⟨0, by omega⟩ - v ⟨n - 1, by omega⟩)) =
      ((n : ℝ) - 1)⁻¹ * ((v ⟨0, by omega⟩ - v ⟨n - 1, by omega⟩) / 2) := by
    field_simp [hn_pos.ne', hnm1.ne']
  linarith

/-- Proposition `prop: L1, path` (explicit upper bound, L1320): for every `n ≥ 2` and `ε > 0`,
`t_{ε, 1}(P_n, e₁) ≤ 8 n (n - 1)² / ε²`. -/
theorem pathGraph_mixingTimeInit_upper {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    let hE := pathGraph_edgeFinset_nonempty hn
    (mixingTimeInit (SimpleGraph.pathGraph n) hE (stdBasis ⟨0, by omega⟩) ε : ℝ) ≤
      8 * (n : ℝ) * ((n : ℝ) - 1) ^ 2 / ε ^ 2 := by
  intro hE
  have hn0 : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  set C : ℝ := (2 * (n : ℝ) * ((n : ℝ) - 1))⁻¹
  have hC : 0 < C := by positivity
  let v₀ : Fin n → ℝ := stdBasis ⟨0, hn0⟩
  have hv₀ : l1Norm v₀ ≤ 1 := (l1Norm_stdBasis _).le
  have hpot0 : pathPotential v₀ = 0 := by
    rw [pathPotential_def]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = ⟨0, hn0⟩
    · subst hk; simp
    · simp [v₀, stdBasis_apply, hk]
  have hsum_expect : ∀ t : ℕ,
      ∑ l ∈ Finset.range t,
          avgExpect (SimpleGraph.pathGraph n) hE
            (fun ω ↦ pathFlowStep (avgWalk (SimpleGraph.pathGraph n) v₀ l ω) (ω l)) =
        avgExpect (SimpleGraph.pathGraph n) hE
          (fun ω ↦ pathPotential (avgWalk (SimpleGraph.pathGraph n) v₀ t ω)) := by
    intro t
    let g_l : Fin t → (Fin t → (SimpleGraph.pathGraph n).edgeFinset) → ℝ :=
      fun l σ ↦ pathFlowStep
        (avgWalkFin (SimpleGraph.pathGraph n) v₀ (fun i : Fin l.val ↦ σ ⟨i.val, by omega⟩))
        (σ l)
    have hpre_l : ∀ l : Fin t,
        (fun ω : ℕ → (SimpleGraph.pathGraph n).edgeFinset ↦
            pathFlowStep (avgWalk (SimpleGraph.pathGraph n) v₀ l.val ω) (ω l.val)) =
          fun ω ↦ g_l l (fun i : Fin t ↦ ω i.val) := by
      intro l; funext ω; dsimp only [g_l]; rw [avgWalk_eq_avgWalkFin]
    have hpre_sum :
        (fun ω : ℕ → (SimpleGraph.pathGraph n).edgeFinset ↦
            ∑ l ∈ Finset.range t,
              pathFlowStep (avgWalk (SimpleGraph.pathGraph n) v₀ l ω) (ω l)) =
          fun ω ↦ (∑ l : Fin t, g_l l (fun i : Fin t ↦ ω i.val)) := by
      funext ω; rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun l _ ↦ congrFun (hpre_l l) ω
    have hlin :
        ∑ l ∈ Finset.range t,
            avgExpect (SimpleGraph.pathGraph n) hE
              (fun ω ↦ pathFlowStep (avgWalk (SimpleGraph.pathGraph n) v₀ l ω) (ω l)) =
          avgExpect (SimpleGraph.pathGraph n) hE
            (fun ω ↦ ∑ l ∈ Finset.range t,
              pathFlowStep (avgWalk (SimpleGraph.pathGraph n) v₀ l ω) (ω l)) := by
      rw [← Fin.sum_univ_eq_sum_range, hpre_sum,
        avgExpect_prefix_eq_finset_avg (SimpleGraph.pathGraph n) hE t
          (fun σ ↦ ∑ l : Fin t, g_l l σ)]
      simp_rw [hpre_l, avgExpect_prefix_eq_finset_avg (SimpleGraph.pathGraph n) hE t (g_l _)]
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [hlin]
    refine congrArg (avgExpect (SimpleGraph.pathGraph n) hE) ?_
    funext ω; rw [sum_pathFlowStep_eq_pathPotential hn0 t ω]
  have hmono : Monotone (fun t : ℕ ↦
      avgExpect (SimpleGraph.pathGraph n) hE
        (fun ω ↦ pathPotential (avgWalk (SimpleGraph.pathGraph n) v₀ t ω))) := by
    refine monotone_nat_of_le_succ fun t ↦ ?_
    rw [← hsum_expect t, ← hsum_expect (t + 1), Finset.sum_range_succ, le_add_iff_nonneg_right]
    let g_t : (Fin (t + 1) → (SimpleGraph.pathGraph n).edgeFinset) → ℝ :=
      fun σ ↦ pathFlowStep
        (avgWalkFin (SimpleGraph.pathGraph n) v₀ (fun i : Fin t ↦ σ i.castSucc))
        (σ (Fin.last t))
    have hpre : (fun ω : ℕ → (SimpleGraph.pathGraph n).edgeFinset ↦
          pathFlowStep (avgWalk (SimpleGraph.pathGraph n) v₀ t ω) (ω t)) =
        fun ω ↦ g_t (fun i : Fin (t + 1) ↦ ω i.val) := by
      funext ω; simp only [g_t, Fin.val_last, Fin.val_castSucc, avgWalk_eq_avgWalkFin]
    rw [hpre, avgExpect_prefix_eq_finset_avg (SimpleGraph.pathGraph n) hE (t + 1) g_t]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ pathFlowStep_nonneg _ _)
  have htend_pot : Tendsto (fun t : ℕ ↦
      avgExpect (SimpleGraph.pathGraph n) hE
        (fun ω ↦ pathPotential (avgWalk (SimpleGraph.pathGraph n) v₀ t ω)))
      atTop (nhds (((n : ℝ) - 1) / 2)) := by
    refine tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (pathFlow_tendsto_l1 hn)
    let g_k : (Fin k → (SimpleGraph.pathGraph n).edgeFinset) → ℝ :=
      fun σ ↦ pathPotential (avgWalkFin (SimpleGraph.pathGraph n) v₀ σ) - ((n : ℝ) - 1) / 2
    have hpot_k : ∀ ω, pathPotential (avgWalk (SimpleGraph.pathGraph n) v₀ k ω) =
        ∑ l ∈ Finset.range k,
          pathFlowStep (avgWalk (SimpleGraph.pathGraph n) v₀ l ω) (ω l) := fun ω ↦ by
      rw [sum_pathFlowStep_eq_pathPotential hn0 k ω]
    have hdiff_eq : avgExpect (SimpleGraph.pathGraph n) hE
          (fun ω ↦ pathPotential (avgWalk (SimpleGraph.pathGraph n) v₀ k ω)) -
          ((n : ℝ) - 1) / 2 =
        avgExpect (SimpleGraph.pathGraph n) hE (fun ω ↦ g_k (fun i : Fin k ↦ ω i.val)) := by
      have hconst_k : avgExpect (SimpleGraph.pathGraph n) hE
            (fun _ : ℕ → (SimpleGraph.pathGraph n).edgeFinset ↦ ((n : ℝ) - 1) / 2) =
          ((n : ℝ) - 1) / 2 :=
        avgExpect_const (SimpleGraph.pathGraph n) hE _
      simp_rw [avgWalk_eq_avgWalkFin]
      rw [← hconst_k,
        avgExpect_prefix_eq_finset_avg (SimpleGraph.pathGraph n) hE k
          (fun σ ↦ pathPotential (avgWalkFin (SimpleGraph.pathGraph n) v₀ σ)),
        avgExpect_prefix_eq_finset_avg (SimpleGraph.pathGraph n) hE k
          (fun _ ↦ ((n : ℝ) - 1) / 2),
        avgExpect_prefix_eq_finset_avg (SimpleGraph.pathGraph n) hE k g_k]
      simp_rw [g_k, Finset.sum_sub_distrib]
      ring
    have habs_eq : avgExpect (SimpleGraph.pathGraph n) hE
          (fun ω ↦ |(∑ l ∈ Finset.range k,
              pathFlowStep (avgWalk (SimpleGraph.pathGraph n) v₀ l ω) (ω l)) -
            ((n : ℝ) - 1) / 2|) =
        avgExpect (SimpleGraph.pathGraph n) hE (fun ω ↦ |g_k (fun i : Fin k ↦ ω i.val)|) := by
      refine congrArg (avgExpect (SimpleGraph.pathGraph n) hE) ?_
      funext ω; rw [← hpot_k ω]; simp only [g_k, avgWalk_eq_avgWalkFin]
    rw [Real.norm_eq_abs, hdiff_eq, habs_eq,
      avgExpect_prefix_eq_finset_avg (SimpleGraph.pathGraph n) hE k g_k,
      avgExpect_prefix_eq_finset_avg (SimpleGraph.pathGraph n) hE k (fun σ ↦ |g_k σ|),
      abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  have hsum_le : ∀ t : ℕ,
      ∑ l ∈ Finset.range t,
          avgExpect (SimpleGraph.pathGraph n) hE
            (fun ω ↦ pathFlowStep (avgWalk (SimpleGraph.pathGraph n) v₀ l ω) (ω l)) ≤
        ((n : ℝ) - 1) / 2 := fun t ↦ by
    rw [hsum_expect t]
    exact ge_of_tendsto htend_pot (eventually_atTop.mpr ⟨t, fun m hm ↦ hmono hm⟩)
  have hbound := mixingTimeInit_le_of_flow_markov (SimpleGraph.pathGraph n) hE hv₀ hC
    (by linarith) hε Antitone (antitone_stdBasis_zero hn0)
    (fun hw e ↦ antitone_avgStep_pathGraph hw e)
    pathFlowStep hsum_le
    (fun w hw hmw ↦ by rw [← hmw]; exact pathFlowStep_expect_ge hn hw)
  have hsimp : 8 * (((n : ℝ) - 1) / 2) / (ε ^ 2 * C) =
      8 * (n : ℝ) * ((n : ℝ) - 1) ^ 2 / ε ^ 2 := by
    dsimp only [C]
    field_simp [hε.ne', hn_pos.ne', hnm1.ne']
  rwa [hsimp] at hbound

private lemma path_lower_bound_of_pow_le {g c ε : ℝ} (hg : 0 < g) (hg1 : 1 ≤ 2 * g)
    (hc : 0 < c) (hε : 0 < ε) (t : ℕ) (hpow : c * (1 - (2 * g)⁻¹) ^ t ≤ ε) :
    (2 * g - 1) * Real.log (c * ε⁻¹) ≤ (t : ℝ) := by
  by_cases hlog : Real.log (c * ε⁻¹) ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) hlog).trans (Nat.cast_nonneg t)
  · push Not at hlog
    by_cases h2g : 2 * g = 1
    · rw [h2g, sub_self, zero_mul]; exact Nat.cast_nonneg t
    · have h2g_gt : 1 < 2 * g := lt_of_le_of_ne hg1 (Ne.symm h2g)
      set x : ℝ := (2 * g)⁻¹
      have hx0 : 0 < x := by positivity
      have hx1 : x < 1 := inv_lt_one_of_one_lt₀ h2g_gt
      have h1mx : 0 < 1 - x := sub_pos.mpr hx1
      have hlog_lb : -(x / (1 - x)) ≤ Real.log (1 - x) := by
        have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mx)
        rw [Real.log_inv] at hinv
        have hsub : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [h1mx.ne']; ring
        rw [hsub] at hinv
        linarith
      have hpow_pos : 0 < c * (1 - x) ^ t := mul_pos hc (pow_pos h1mx t)
      have hlog_le : Real.log (c * (1 - x) ^ t) ≤ Real.log ε := Real.log_le_log hpow_pos hpow
      rw [Real.log_mul hc.ne' (pow_pos h1mx t).ne', Real.log_pow] at hlog_le
      have hlog_ce : Real.log (c * ε⁻¹) = Real.log c - Real.log ε := by
        rw [Real.log_mul hc.ne' (inv_ne_zero hε.ne'), Real.log_inv]; ring
      have hineq : Real.log (c * ε⁻¹) ≤ (t : ℝ) * (x / (1 - x)) := by
        have h1 : Real.log c - Real.log ε ≤ -(t : ℝ) * Real.log (1 - x) := by linarith
        have h2 : -(t : ℝ) * Real.log (1 - x) ≤ (t : ℝ) * (x / (1 - x)) := by
          have := mul_le_mul_of_nonneg_left (show -Real.log (1 - x) ≤ x / (1 - x) by linarith)
            (Nat.cast_nonneg t)
          linarith
        linarith
      have hratio : (1 - x) / x = 2 * g - 1 := by dsimp only [x]; field_simp [hg.ne']
      have hmul := mul_le_mul_of_nonneg_left hineq (div_nonneg h1mx.le hx0.le)
      calc (2 * g - 1) * Real.log (c * ε⁻¹)
          = ((1 - x) / x) * Real.log (c * ε⁻¹) := by rw [hratio]
        _ ≤ ((1 - x) / x) * ((t : ℝ) * (x / (1 - x))) := hmul
        _ = (t : ℝ) := by field_simp [hx0.ne', h1mx.ne']

private lemma pathGraph_mixingTimeInit_attained {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    let hE := pathGraph_edgeFinset_nonempty hn
    let v₀ : Fin n → ℝ := stdBasis ⟨0, by omega⟩
    let t : ℕ := mixingTimeInit (SimpleGraph.pathGraph n) hE v₀ ε
    avgExpect (SimpleGraph.pathGraph n) hE
      (fun ω ↦ l1Norm (avgWalk (SimpleGraph.pathGraph n) v₀ t ω - vecMean v₀)) ≤ ε := by
  intro hE v₀ t
  have _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hconn : (SimpleGraph.pathGraph n).Connected :=
    SimpleGraph.connected_pathGraph.mpr (by omega)
  have hg : 0 < gammaParam (SimpleGraph.pathGraph n) := gammaParam_pos hconn
  have hg1 : 1 ≤ 2 * gammaParam (SimpleGraph.pathGraph n) := one_le_two_mul_gammaParam hconn
  let T1 : ℕ := ⌈4 * gammaParam (SimpleGraph.pathGraph n) *
    Real.log (Real.sqrt (Fintype.card (Fin n) : ℝ) * ε⁻¹)⌉₊
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card (Fin n) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hv_le : l2Norm (v₀ - vecMean v₀) ≤ 1 := by
    calc l2Norm (v₀ - vecMean v₀) ≤ l2Norm v₀ := l2Norm_sub_vecMean_le v₀
      _ = 1 := l2Norm_stdBasis _
  have hrate0 : 0 ≤ 1 - (2 * gammaParam (SimpleGraph.pathGraph n))⁻¹ := by
    have : (2 * gammaParam (SimpleGraph.pathGraph n))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hg1
    linarith
  have hpow_le : (1 - (2 * gammaParam (SimpleGraph.pathGraph n))⁻¹) ^ ((T1 : ℝ) / 2) ≤
      Real.exp (-(T1 : ℝ) / (4 * gammaParam (SimpleGraph.pathGraph n))) := by
    have h1 : 1 - (2 * gammaParam (SimpleGraph.pathGraph n))⁻¹ ≤
        Real.exp (-(2 * gammaParam (SimpleGraph.pathGraph n))⁻¹) := by
      linarith [Real.add_one_le_exp (-(2 * gammaParam (SimpleGraph.pathGraph n))⁻¹)]
    calc (1 - (2 * gammaParam (SimpleGraph.pathGraph n))⁻¹) ^ ((T1 : ℝ) / 2)
        ≤ (Real.exp (-(2 * gammaParam (SimpleGraph.pathGraph n))⁻¹)) ^ ((T1 : ℝ) / 2) :=
          Real.rpow_le_rpow hrate0 h1 (by positivity)
      _ = Real.exp (-(2 * gammaParam (SimpleGraph.pathGraph n))⁻¹ * ((T1 : ℝ) / 2)) :=
          (Real.exp_mul _ _).symm
      _ = Real.exp (-(T1 : ℝ) / (4 * gammaParam (SimpleGraph.pathGraph n))) := by
          congr 1; field_simp [hg.ne']; ring
  have hT1_ge : 4 * gammaParam (SimpleGraph.pathGraph n) *
      Real.log (Real.sqrt (Fintype.card (Fin n) : ℝ) * ε⁻¹) ≤ (T1 : ℝ) := Nat.le_ceil _
  have hexp_le : Real.exp (-(T1 : ℝ) / (4 * gammaParam (SimpleGraph.pathGraph n))) *
      Real.sqrt (Fintype.card (Fin n) : ℝ) ≤ ε := by
    have harg : -(T1 : ℝ) / (4 * gammaParam (SimpleGraph.pathGraph n)) ≤
        Real.log (ε / Real.sqrt (Fintype.card (Fin n) : ℝ)) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * gammaParam (SimpleGraph.pathGraph n))]
      have hinv : Real.log (Real.sqrt (Fintype.card (Fin n) : ℝ) * ε⁻¹) =
          -Real.log (ε / Real.sqrt (Fintype.card (Fin n) : ℝ)) := by
        rw [← Real.log_inv]; congr 1; field_simp [hε.ne', hsqrt_pos.ne']
      nlinarith
    calc Real.exp (-(T1 : ℝ) / (4 * gammaParam (SimpleGraph.pathGraph n))) *
            Real.sqrt (Fintype.card (Fin n) : ℝ)
        ≤ Real.exp (Real.log (ε / Real.sqrt (Fintype.card (Fin n) : ℝ))) *
            Real.sqrt (Fintype.card (Fin n) : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr harg) hsqrt_pos.le
      _ = ε := by rw [Real.exp_log (div_pos hε hsqrt_pos)]; field_simp [hsqrt_pos.ne']
  have hT1_mem : avgExpect (SimpleGraph.pathGraph n) hE
      (fun ω ↦ l1Norm (avgWalk (SimpleGraph.pathGraph n) v₀ T1 ω - vecMean v₀)) ≤ ε := by
    calc avgExpect (SimpleGraph.pathGraph n) hE
            (fun ω ↦ l1Norm (avgWalk (SimpleGraph.pathGraph n) v₀ T1 ω - vecMean v₀))
        ≤ (1 - (2 * gammaParam (SimpleGraph.pathGraph n))⁻¹) ^ ((T1 : ℝ) / 2) *
            Real.sqrt (Fintype.card (Fin n) : ℝ) * l2Norm (v₀ - vecMean v₀) :=
          l21_convergence_upper hconn hE v₀ T1
      _ ≤ (Real.exp (-(T1 : ℝ) / (4 * gammaParam (SimpleGraph.pathGraph n))) *
            Real.sqrt (Fintype.card (Fin n) : ℝ)) * 1 := by
          have := mul_le_mul hpow_le le_rfl hsqrt_pos.le (Real.exp_nonneg _)
          exact mul_le_mul this hv_le (l2Norm_nonneg _) (by positivity)
      _ ≤ ε := by linarith
  have hne : {s : ℕ | avgExpect (SimpleGraph.pathGraph n) hE
      (fun ω ↦ l1Norm (avgWalk (SimpleGraph.pathGraph n) v₀ s ω - vecMean v₀)) ≤ ε}.Nonempty :=
    ⟨T1, hT1_mem⟩
  dsimp only [t]
  rw [mixingTimeInit_def]
  exact Nat.sInf_mem hne

/-- Explicit spectral lower bound on `mixingTimeInit (SimpleGraph.pathGraph n) hE e₁ ε` via the
Fiedler DCT-II eigenvector `u_x = cos(π (2x + 1) / (2n))`. -/
theorem pathGraph_mixingTimeInit_lower {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    let hE := pathGraph_edgeFinset_nonempty hn
    (2 * gammaParam (SimpleGraph.pathGraph n) - 1) *
        Real.log (Real.cos (Real.pi / (2 * (n : ℝ))) * ε⁻¹) ≤
      (mixingTimeInit (SimpleGraph.pathGraph n) hE (stdBasis ⟨0, by omega⟩) ε : ℝ) := by
  intro hE
  have _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hconn : (SimpleGraph.pathGraph n).Connected :=
    SimpleGraph.connected_pathGraph.mpr (by omega)
  have hg : 0 < gammaParam (SimpleGraph.pathGraph n) := gammaParam_pos hconn
  have hg1 : 1 ≤ 2 * gammaParam (SimpleGraph.pathGraph n) := one_le_two_mul_gammaParam hconn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let v₀ : Fin n → ℝ := stdBasis ⟨0, by omega⟩
  let u : Fin n → ℝ := fun x ↦ Real.cos (Real.pi * (2 * (x.val : ℝ) + 1) / (2 * (n : ℝ)))
  have hc_pos : 0 < Real.sqrt (2 / (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hu_eq : u = (Real.sqrt (2 / (n : ℝ)))⁻¹ •
      ⇑(SimpleGraph.pathLaplacianBasis n ⟨1, by omega⟩) := by
    funext x
    simp only [u, Pi.smul_apply, smul_eq_mul, SimpleGraph.pathLaplacianBasis_apply]
    simp only [Nat.one_ne_zero, ↓reduceIte, Nat.cast_one, mul_one]
    rw [inv_mul_cancel_left₀ hc_pos.ne']
  have hu_eig : (SimpleGraph.pathGraph n).lapMatrix ℝ *ᵥ u =
      (SimpleGraph.pathGraph n).algebraicConnectivity • u := by
    rw [hu_eq, Matrix.mulVec_smul, SimpleGraph.lapMatrix_mulVec_pathLaplacianBasis, smul_comm]
    congr 1
    rw [SimpleGraph.algebraicConnectivity_pathGraph hn, SimpleGraph.pathLaplacianEigenvalue_def]
    simp
  have hu_sum : ∑ x : Fin n, u x = 0 := sum_eq_zero_of_lapMatrix_eigenvector hconn hu_eig
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * (n : ℝ))) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · linarith [Real.pi_pos, div_pos Real.pi_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
    · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
  set t : ℕ := mixingTimeInit (SimpleGraph.pathGraph n) hE v₀ ε
  have ht_mem := pathGraph_mixingTimeInit_attained hn hε
  let μ : Fin n → ℝ := fun i ↦
    avgExpect (SimpleGraph.pathGraph n) hE
      (fun ω ↦ avgWalk (SimpleGraph.pathGraph n) (v₀ - vecMean v₀) t ω i)
  have hshift : ∀ ω, avgWalk (SimpleGraph.pathGraph n) v₀ t ω - vecMean v₀ =
      avgWalk (SimpleGraph.pathGraph n) (v₀ - vecMean v₀) t ω := fun ω ↦ by
    rw [avgWalk_sub]
    have hmean : avgWalk (SimpleGraph.pathGraph n) (vecMean v₀) t ω = vecMean v₀ := by
      rw [vecMean_def]; exact avgWalk_const _ _ _ _
    rw [hmean]
  have hjensen : l1Norm μ ≤ avgExpect (SimpleGraph.pathGraph n) hE
      (fun ω ↦ l1Norm (avgWalk (SimpleGraph.pathGraph n) v₀ t ω - vecMean v₀)) := by
    simp_rw [hshift]
    exact l1Norm_expect_le_expect_l1Norm (SimpleGraph.pathGraph n) hE (v₀ - vecMean v₀) t
  have hdot_le : u ⬝ᵥ μ ≤ l1Norm μ := by
    calc u ⬝ᵥ μ = ∑ x : Fin n, u x * μ x := rfl
      _ ≤ ∑ x : Fin n, |u x * μ x| := Finset.sum_le_sum fun x _ ↦ le_abs_self _
      _ ≤ ∑ x : Fin n, |μ x| := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [abs_mul]
          calc |u x| * |μ x| ≤ 1 * |μ x| :=
                mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
            _ = |μ x| := one_mul _
      _ = l1Norm μ := (l1Norm_def μ).symm
  have hμ_eq : μ = (avgMatrix (SimpleGraph.pathGraph n) ^ t) *ᵥ (v₀ - vecMean v₀) := by
    funext i
    exact expect_avgWalk_eq_pow_mulVec (SimpleGraph.pathGraph n) hE (v₀ - vecMean v₀) t i
  have hsymm : (avgMatrix (SimpleGraph.pathGraph n) ^ t).IsSymm :=
    (isSymm_avgMatrix (SimpleGraph.pathGraph n)).pow t
  have hdot_eval : u ⬝ᵥ μ =
      Real.cos (Real.pi / (2 * (n : ℝ))) *
        (1 - (2 * gammaParam (SimpleGraph.pathGraph n))⁻¹) ^ t := by
    rw [hμ_eq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm.eq,
      avgMatrix_pow_mulVec_of_eigenvector hconn hu_eig t, smul_dotProduct, smul_eq_mul,
      dotProduct_sub]
    have hmean_dot : u ⬝ᵥ vecMean v₀ = 0 := by
      rw [vecMean_def]
      calc u ⬝ᵥ (fun _ : Fin n ↦ (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i : Fin n, v₀ i)
          = ∑ x : Fin n, u x * ((Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i : Fin n, v₀ i) := rfl
        _ = (∑ x : Fin n, u x) * ((Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i : Fin n, v₀ i) :=
            (Finset.sum_mul Finset.univ u _).symm
        _ = 0 := by rw [hu_sum, zero_mul]
    have hv0_dot : u ⬝ᵥ v₀ = Real.cos (Real.pi / (2 * (n : ℝ))) := by
      simp [dotProduct, v₀, stdBasis_apply, u]
    rw [hv0_dot, hmean_dot, sub_zero, mul_comm]
  have hpow_le : Real.cos (Real.pi / (2 * (n : ℝ))) *
      (1 - (2 * gammaParam (SimpleGraph.pathGraph n))⁻¹) ^ t ≤ ε := by
    calc Real.cos (Real.pi / (2 * (n : ℝ))) *
            (1 - (2 * gammaParam (SimpleGraph.pathGraph n))⁻¹) ^ t
        = u ⬝ᵥ μ := hdot_eval.symm
      _ ≤ l1Norm μ := hdot_le
      _ ≤ avgExpect (SimpleGraph.pathGraph n) hE
            (fun ω ↦ l1Norm (avgWalk (SimpleGraph.pathGraph n) v₀ t ω - vecMean v₀)) := hjensen
      _ ≤ ε := ht_mem
  exact path_lower_bound_of_pow_le hg hg1 hcos_pos hε t hpow_le

/-- Proposition `prop: L1, path` (`Θ_ε(n³)` form): for every `0 < ε < 1`, there exist constants
`c, C > 0` such that for all `n ≥ 2`, `c n³ ≤ t_{ε, 1}(P_n, e₁) ≤ C n³`. -/
theorem pathGraph_mixingTimeInit_theta {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (hn : 2 ≤ n),
      let hE := pathGraph_edgeFinset_nonempty hn
      c * (n : ℝ) ^ 3 ≤
          (mixingTimeInit (SimpleGraph.pathGraph n) hE (stdBasis ⟨0, by omega⟩) ε : ℝ) ∧
        (mixingTimeInit (SimpleGraph.pathGraph n) hE (stdBasis ⟨0, by omega⟩) ε : ℝ) ≤
          C * (n : ℝ) ^ 3 := by
  let N : ℕ := max 3 (Nat.ceil (Real.pi / Real.sqrt (4 * (1 - ε))) + 1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio_gt : 1 < (1 + ε) / (2 * ε) := by
    rw [one_lt_div (by positivity)]; linarith
  have hlog_pos : 0 < Real.log ((1 + ε) / (2 * ε)) := Real.log_pos hratio_gt
  let c₁ : ℝ := Real.log ((1 + ε) / (2 * ε)) / (2 * Real.pi ^ 2)
  let c₂ : ℝ := ((N : ℝ) ^ 3)⁻¹
  refine ⟨min c₁ c₂, 8 / ε ^ 2, lt_min (by positivity) (by positivity), by positivity, ?_⟩
  intro n hn hE
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · by_cases hnN : N ≤ n
    · have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hnN
      have hconn : (SimpleGraph.pathGraph n).Connected :=
        SimpleGraph.connected_pathGraph.mpr (by omega)
      have hgam1 : 1 ≤ gammaParam (SimpleGraph.pathGraph n) :=
        one_le_gammaParam_of_three_le_card (by simp; omega) hconn
      have hgam_lb : (n : ℝ) ^ 3 / (2 * Real.pi ^ 2) ≤ gammaParam (SimpleGraph.pathGraph n) := by
        have h1 := (gammaParam_pathGraph_bounds hn).1
        have hnm1 : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        calc (n : ℝ) ^ 3 / (2 * Real.pi ^ 2)
            = ((n : ℝ) / 2) * (n : ℝ) ^ 2 / Real.pi ^ 2 := by ring
          _ ≤ ((n : ℝ) - 1) * (n : ℝ) ^ 2 / Real.pi ^ 2 := by gcongr
          _ ≤ gammaParam (SimpleGraph.pathGraph n) := h1
      have hcos_ge : (1 + ε) / 2 ≤ Real.cos (Real.pi / (2 * (n : ℝ))) := by
        have hcos1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi / (2 * (n : ℝ)))
        have hN_ge : Real.pi / Real.sqrt (4 * (1 - ε)) ≤ (n : ℝ) := by
          have h1 : Real.pi / Real.sqrt (4 * (1 - ε)) ≤
              (Nat.ceil (Real.pi / Real.sqrt (4 * (1 - ε))) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil (Real.pi / Real.sqrt (4 * (1 - ε))) : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast le_trans (Nat.le_succ _) (le_max_right _ _)
          have h3 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
          linarith
        have hsq : Real.pi ^ 2 / (4 * (1 - ε)) ≤ (n : ℝ) ^ 2 := by
          have h4pos : 0 < 4 * (1 - ε) := by linarith
          have h := pow_le_pow_left₀ (div_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)) hN_ge 2
          rwa [div_pow, Real.sq_sqrt h4pos.le] at h
        have htail : (Real.pi / (2 * (n : ℝ))) ^ 2 / 2 ≤ (1 - ε) / 2 := by
          have h4pos : 0 < 4 * (1 - ε) := by linarith
          have hmul := mul_le_mul_of_nonneg_right hsq h4pos.le
          rw [div_mul_cancel₀ _ h4pos.ne'] at hmul
          rw [div_pow, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 * (n : ℝ)) ^ 2)]
          linarith
        linarith
      have hlog_ge : Real.log ((1 + ε) / (2 * ε)) ≤
          Real.log (Real.cos (Real.pi / (2 * (n : ℝ))) * ε⁻¹) := by
        refine Real.log_le_log (by positivity) ?_
        have hid : (1 + ε) / (2 * ε) = (1 + ε) / 2 * ε⁻¹ := by field_simp [hε0.ne']
        rw [hid]
        exact mul_le_mul_of_nonneg_right hcos_ge (inv_nonneg.mpr hε0.le)
      have hlb := pathGraph_mixingTimeInit_lower hn hε0
      calc min c₁ c₂ * (n : ℝ) ^ 3 ≤ c₁ * (n : ℝ) ^ 3 := by gcongr; exact min_le_left _ _
        _ = (n : ℝ) ^ 3 / (2 * Real.pi ^ 2) * Real.log ((1 + ε) / (2 * ε)) := by
            dsimp only [c₁]; ring
        _ ≤ (2 * gammaParam (SimpleGraph.pathGraph n) - 1) *
              Real.log (Real.cos (Real.pi / (2 * (n : ℝ))) * ε⁻¹) := by
            refine mul_le_mul (by linarith) hlog_ge hlog_pos.le (by linarith)
        _ ≤ (mixingTimeInit (SimpleGraph.pathGraph n) hE (stdBasis ⟨0, by omega⟩) ε : ℝ) := hlb
    · push Not at hnN
      have hmix1 : 1 ≤ mixingTimeInit (SimpleGraph.pathGraph n) hE (stdBasis ⟨0, by omega⟩) ε := by
        by_contra hlt
        push Not at hlt
        have h0 : mixingTimeInit (SimpleGraph.pathGraph n) hE (stdBasis ⟨0, by omega⟩) ε = 0 := by
          omega
        have hmem0 := pathGraph_mixingTimeInit_attained hn hε0
        dsimp only at hmem0
        rw [h0] at hmem0
        simp_rw [avgWalk_zero] at hmem0
        rw [avgExpect_const] at hmem0
        have hl1_ge1 : 1 ≤ l1Norm (stdBasis (⟨0, by omega⟩ : Fin n) -
            vecMean (stdBasis (⟨0, by omega⟩ : Fin n))) := by
          rw [l1Norm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
          have hterm0 : |(stdBasis (⟨0, by omega⟩ : Fin n) -
              vecMean (stdBasis (⟨0, by omega⟩ : Fin n))) ⟨0, by omega⟩| = 1 - (n : ℝ)⁻¹ := by
            simp only [Pi.sub_apply, stdBasis_apply, ↓reduceIte, vecMean_stdBasis, Fintype.card_fin]
            rw [abs_of_nonneg]
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            have : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
            linarith
          have hrest : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
              |(stdBasis (⟨0, by omega⟩ : Fin n) -
                vecMean (stdBasis (⟨0, by omega⟩ : Fin n))) i| =
              ((n : ℝ) - 1) * (n : ℝ)⁻¹ := by
            have hcongr : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
                |(stdBasis (⟨0, by omega⟩ : Fin n) -
                  vecMean (stdBasis (⟨0, by omega⟩ : Fin n))) i| =
                ∑ _i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), (n : ℝ)⁻¹ := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hne0 : i ≠ ⟨0, by omega⟩ := Finset.ne_of_mem_erase hi
              simp only [Pi.sub_apply, stdBasis_apply, hne0, ↓reduceIte, vecMean_stdBasis,
                Fintype.card_fin, zero_sub, abs_neg, abs_of_pos (inv_pos.mpr hn_pos)]
            rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          rw [hterm0, hrest]
          have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hinv_le : 2 * (n : ℝ)⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one hn_pos]; linarith
          have hid : 1 - (n : ℝ)⁻¹ + ((n : ℝ) - 1) * (n : ℝ)⁻¹ = 2 - 2 * (n : ℝ)⁻¹ := by
            field_simp [hn_pos.ne']; ring
          linarith
        linarith
      have hcast1 : (1 : ℝ) ≤
          (mixingTimeInit (SimpleGraph.pathGraph n) hE (stdBasis ⟨0, by omega⟩) ε : ℝ) := by
        exact_mod_cast hmix1
      have hn_le_N : (n : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 :=
        pow_le_pow_left₀ hn_pos.le (by exact_mod_cast hnN.le) 3
      calc min c₁ c₂ * (n : ℝ) ^ 3 ≤ c₂ * (n : ℝ) ^ 3 := by gcongr; exact min_le_right _ _
        _ ≤ c₂ * (N : ℝ) ^ 3 := by gcongr
        _ = 1 := inv_mul_cancel₀ (pow_pos hN_pos 3).ne'
        _ ≤ (mixingTimeInit (SimpleGraph.pathGraph n) hE (stdBasis ⟨0, by omega⟩) ε : ℝ) := hcast1
  · have hup := pathGraph_mixingTimeInit_upper hn hε0
    have hnm1_nn : 0 ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hnm1_le : (n : ℝ) - 1 ≤ (n : ℝ) := by linarith
    have hsq : ((n : ℝ) - 1) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hnm1_nn hnm1_le 2
    calc (mixingTimeInit (SimpleGraph.pathGraph n) hE (stdBasis ⟨0, by omega⟩) ε : ℝ)
        ≤ 8 * (n : ℝ) * ((n : ℝ) - 1) ^ 2 / ε ^ 2 := hup
      _ ≤ 8 * (n : ℝ) * (n : ℝ) ^ 2 / ε ^ 2 := by gcongr
      _ = 8 / ε ^ 2 * (n : ℝ) ^ 3 := by ring

/-- Matching `Ω_ε(n³)` lower bound on the worst-case `L¹` mixing time `mixingTimeL1` of `P_n`
for all `n ≥ 2` and `0 < ε < 1`. -/
theorem pathGraph_mixingTimeL1_lower {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let hE := pathGraph_edgeFinset_nonempty hn
    (2 * (((n : ℝ) - 1) * (n : ℝ) ^ 2 / Real.pi ^ 2) - 1) * Real.log ε⁻¹ ≤
      (mixingTimeL1 (SimpleGraph.pathGraph n) hE ε : ℝ) := by
  intro hE
  have _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hconn : (SimpleGraph.pathGraph n).Connected :=
    SimpleGraph.connected_pathGraph.mpr (by omega)
  have hlog : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (one_le_inv₀ hε0 |>.mpr hε1.le)
  have hlb := (mixingTimeL1_bounds hconn hE hε0).1
  have hgam := (gammaParam_pathGraph_bounds hn).1
  exact (mul_le_mul_of_nonneg_right (by linarith) hlog).trans hlb

end

end Papers.arxiv_2205_04535
