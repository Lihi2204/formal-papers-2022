module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Sándor Kisfaludi-Bak,
   Marvin Künnemann, Dániel Marx, André Nusser, "Dynamic Time Warping Under Translation:
   Approximation Guided by Space-Filling Curves", arXiv:2203.07898,
   https://arxiv.org/abs/2203.07898. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import Papers.arxiv_2203_07898.DynamicDecider
public import Papers.arxiv_2203_07898.ExactL1
public import Papers.arxiv_2203_07898.LowerBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Main Approximation Algorithm, Corollaries, and Non-Vacuity Witnesses

This module combines the space-filling dynamic approximate decider (`DynamicDecider`) with
`CslibFrontier`'s threshold-probe binary search (`Cslib.Query.lowerBoundQ`) to formalize
Theorem `thm:main` (`main.tex:458-460, 534-544`), Corollaries 1 and 2 (`main.tex:471-481`),
and Introduction Theorem 2 (`main.tex:169-171`) of Bringmann–Kisfaludi-Bak–Künnemann–Marx–Nusser
(`arXiv:2203.07898`).

## Main definitions

* `Papers.arxiv_2203_07898.approxDTWT`:
  the `(1 + ε)`-approximation algorithm for DTW under translation in `(ℝ^d, L_p)` built from
  `dtwDP`, `Cslib.Query.lowerBoundQ`, and `dynamicApproxDecider`.
* `Papers.arxiv_2203_07898.OfflineGridSPTradeoff`:
  parameterized interface for an offline exact dynamic directed-grid shortest-path trade-off
  `U(N) = Õ(N^r)`, `Q(N) = Õ(N^{1 - r})` (`r ∈ [0, 1/2]`), modeling Das et al. `[DPGWN22]`
  (`main.tex:466-469`).

## Main results

* `Papers.arxiv_2203_07898.lowerBound_fuzzy_spec`,
  `Papers.arxiv_2203_07898.cost_lowerBoundQ_le_real`:
  non-monotone (fuzzy) correctness invariant and real-valued query-cost bound for
  `Cslib.Algorithms.Lean.lowerBound` / `Cslib.Query.lowerBoundQ`.
* `Papers.arxiv_2203_07898.main_approx_dtwt`, `Papers.arxiv_2203_07898.main_approx_dtwt_two`
  (`thm:main`, `main.tex:458-460`):
  `(1 + ε)`-approximation in time
  `O_d(U(nm) (nm / ε^d) log^2 (n / ε) + Q(nm) (m / ε^d) log (n / ε))`.
* `Papers.arxiv_2203_07898.corollary_two_dim_approx_dtwt` (`Corollary 1`, `main.tex:471-474`):
  `Õ(n m^{1.5} / ε^2)` in `(ℝ^2, L_p)` given `OfflineGridSPTradeoff`.
* `Papers.arxiv_2203_07898.corollary_d_dim_approx_dtwt` (`Corollary 2`, `main.tex:478-481`):
  `Õ(n m^{1.5} / ε^d)` in `(ℝ^d, L_p)` given `OfflineGridSPTradeoff`.
* `Papers.arxiv_2203_07898.intro_thm2_l2_approx_dtwt` (`Theorem 2`, `main.tex:169-171`):
  `Õ(n^{2.5} / ε^2)` in `(ℝ^2, L_2)` given `OfflineGridSPTradeoff`.
* `Papers.arxiv_2203_07898.nonvacuity_witness_dtwt`:
  concrete non-degenerate intended-domain witness (`n = 3, m = 2` in `ℝ^2`, `dtwt ≥ 3`)
  jointly inhabiting the hypotheses of the main theorems with `dpGridSPSolver`.
-/

public section

namespace Papers.arxiv_2203_07898

open Cslib.Algorithms.Lean (TimeM lowerBound)
open Cslib.Query (ProbeQuery lowerBoundBy lowerBoundQ)
open scoped ENNReal

/-! ### Fuzzy binary search invariant and real-valued query cost (`CslibFrontier`) -/

/-- Unconditional boundary invariant for `Cslib.Algorithms.Lean.lowerBound` without monotonicity:
for any Boolean oracle `t : ℕ → Bool`, the output `k = lowerBound t lo hi` satisfies
`lo ≤ k ≤ max lo hi`, `(k = lo ∨ t (k - 1) = true)`, and `(k = max lo hi ∨ t k = false)`.
This enables binary search with an approximate (fuzzy) decision oracle (`main.tex:181, 543`). -/
theorem lowerBound_fuzzy_spec (t : ℕ → Bool) (lo hi : ℕ) :
    let k := lowerBound t lo hi
    lo ≤ k ∧ k ≤ max lo hi ∧
      (k = lo ∨ t (k - 1) = true) ∧
      (k = max lo hi ∨ t k = false) := by
  fun_induction lowerBound t lo hi with
  | case1 lo hi hlt htm ihR =>
    obtain ⟨h1, h2, h3, h4⟩ := ihR
    have hmax1 : max lo hi = hi := max_eq_right hlt.le
    have hmax2 : max ((lo + hi) / 2 + 1) hi = hi := max_eq_right (by omega)
    rw [hmax2] at h2 h4
    rw [hmax1]
    refine ⟨by omega, h2, ?_, h4⟩
    rcases h3 with heq | ht'
    · right; rw [heq]; simpa using htm
    · exact Or.inr ht'
  | case2 lo hi hlt htm ihL =>
    obtain ⟨h1, h2, h3, h4⟩ := ihL
    have hmax1 : max lo hi = hi := max_eq_right hlt.le
    have hmax2 : max lo ((lo + hi) / 2) = (lo + hi) / 2 := max_eq_right (by omega)
    rw [hmax2] at h2 h4
    rw [hmax1]
    refine ⟨h1, by omega, h3, ?_⟩
    rcases h4 with heq | hf'
    · right; rw [heq]; exact Bool.eq_false_iff.mpr htm
    · exact Or.inr hf'
  | case3 lo hi hle =>
    have hmax : max lo hi = lo := max_eq_left (Nat.not_lt.mp hle)
    rw [hmax]
    exact ⟨le_rfl, le_rfl, Or.inl rfl, Or.inl rfl⟩

private theorem log_two_mul_add_one_le_local {k k' : ℕ} (hpos : 0 < k') (h2 : 2 * k' ≤ k) :
    Nat.log 2 (2 * k') + 1 ≤ Nat.log 2 (2 * k) := by
  rw [← Nat.log_mul_base (by decide) (by omega : 2 * k' ≠ 0)]
  exact Nat.log_mono_right (by omega)

/-- Real-valued weighted query-cost bound for `Cslib.Query.lowerBoundQ`:
if every probe at `m ∈ [lo, hi)` has cost at most `c ≥ 0`, then the total cost of
`lowerBoundQ lo hi` is at most `c * (Nat.log 2 (hi - lo) + 1)`. -/
theorem cost_lowerBoundQ_le_real
    (oracle : {ι : Type} → ProbeQuery ι → ι)
    (weight : {ι : Type} → ProbeQuery ι → ℝ) {c : ℝ} (hc0 : 0 ≤ c)
    {lo hi : ℕ} (hc : ∀ m, lo ≤ m → m < hi → weight (.probe m) ≤ c) :
    (lowerBoundQ lo hi).cost oracle weight ≤ c * ((Nat.log 2 (hi - lo) + 1 : ℕ) : ℝ) := by
  have hmain : (lowerBoundBy ProbeQuery.ask lo hi).cost oracle weight ≤
      c * ((Nat.log 2 (2 * (hi - lo)) : ℕ) : ℝ) := by
    fun_induction lowerBoundBy ProbeQuery.ask lo hi with
    | case1 lo hi hlt ihR ihL =>
      simp only [Cslib.FreeM.cost_bind, Cslib.FreeM.cost_lift,
        ProbeQuery.eval_ask]
      set mid := (lo + hi) / 2
      have hmid_cost : weight (.probe mid) ≤ c := hc mid (by omega) (by omega)
      have hlog : 1 ≤ Nat.log 2 (2 * (hi - lo)) := by
        rw [Nat.mul_comm 2, Nat.log_mul_base (by decide) (by omega)]; omega
      have hstep : ∀ k', 2 * k' ≤ hi - lo →
          c + c * ((Nat.log 2 (2 * k') : ℕ) : ℝ) ≤
            c * ((Nat.log 2 (2 * (hi - lo)) : ℕ) : ℝ) := by
        intro k' h2
        rcases Nat.eq_zero_or_pos k' with rfl | hpos
        · simp only [Nat.log_zero_right, Nat.cast_zero, mul_zero, add_zero]
          have hlog_r : (1 : ℝ) ≤ (Nat.log 2 (2 * (hi - lo)) : ℝ) := by exact_mod_cast hlog
          nlinarith
        · have hle_nat := log_two_mul_add_one_le_local hpos h2
          have hle_r : ((Nat.log 2 (2 * k') : ℕ) : ℝ) + 1 ≤
              ((Nat.log 2 (2 * (hi - lo)) : ℕ) : ℝ) := by exact_mod_cast hle_nat
          nlinarith
      by_cases hb : oracle (.probe mid) = true
      · simp only [hb, ↓reduceIte]
        have hrec := ihR fun m hm1 hm2 => hc m (by omega) hm2
        have hbound := hstep (hi - (mid + 1)) (by omega)
        linarith
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        have hrec := ihL fun m hm1 hm2 => hc m hm1 (by omega)
        have hbound := hstep (mid - lo) (by omega)
        linarith
    | case2 lo hi hle =>
      simp only [Cslib.FreeM.cost_pure]
      positivity
  unfold lowerBoundQ
  rcases Nat.eq_zero_or_pos (hi - lo) with h0 | hpos
  · simp only [h0, Nat.log_zero_right, Nat.cast_zero, mul_zero] at hmain
    have hrhs : 0 ≤ c * ((Nat.log 2 (hi - lo) + 1 : ℕ) : ℝ) := by positivity
    exact hmain.trans hrhs
  · rw [Nat.mul_comm 2, Nat.log_mul_base (by decide) hpos.ne'] at hmain
    exact hmain

/-! ### Main `(1 + ε)`-approximation algorithm (`thm:main`, `main.tex:458-460, 543`) -/

/-- Constant factor `C_main(d)` in the running-time bound of `approxDTWT`. -/
@[expose] noncomputable def mainTimeConst (d : ℕ) : ℝ :=
  3 + 29 * 3 ^ (d + 1) * deciderTimeConst d

/-- The `(1 + ε)`-approximation algorithm for DTW under translation in `(ℝ^d, L_p)`
(`thm:main`, `main.tex:458-460, 543`). Computes the `(n + m)`-approximation `δ₀` via
`dtwDP` at `tauStart`, then runs `Cslib.Query.lowerBoundQ` on the geometric grid
`δ_i = (δ₀ / (n + m)) (1 + ε/3)^i` calling `dynamicApproxDecider` with error `ε/3`. -/
noncomputable def approxDTWT {d n m : ℕ} {p : ℝ≥0∞}
    (hn : 0 < n) (hm : 0 < m) (ds : DynamicGridSPSolver) (ε : ℝ)
    (π : Curve (LpPoint d p) n) (σ : Curve (LpPoint d p) m) : TimeM ℝ ℝ := by
  classical
  let τ₀ := tauStart hn hm π σ
  let δ₀ : ℝ := dtwDP hn hm (fun idx => ‖π idx.1 - translateCurve σ τ₀ idx.2‖)
  if δ₀ ≤ 0 then
    exact ⟨0, 3 * ((n * m : ℕ) : ℝ)⟩
  else
    let α : ℝ := ε / 3
    let L : ℝ := δ₀ / ((n + m : ℕ) : ℝ)
    let M : ℕ := Nat.ceil (Real.log ((n + m : ℕ) : ℝ) / Real.log (1 + α)) + 1
    let δGrid : ℕ → ℝ := fun i => L * (1 + α) ^ i
    let probe : ℕ → Bool := fun i => !(dynamicApproxDecider hn hm ds (δGrid i) α π σ).ret
    let oracle : {ι : Type} → ProbeQuery ι → ι := fun {_} q => ProbeQuery.oracleOf probe q
    let weight : {ι : Type} → ProbeQuery ι → ℝ := fun
      | .probe i => (dynamicApproxDecider hn hm ds (δGrid i) α π σ).time
    let k : ℕ := (lowerBoundQ 0 M).eval oracle
    let searchTime : ℝ := (lowerBoundQ 0 M).cost oracle weight
    exact ⟨(1 + α) * δGrid k, 3 * ((n * m : ℕ) : ℝ) + searchTime⟩

/-- **Theorem `thm:main` (general dimension `d ≥ 1`, `main.tex:458-460, 534-544`)**:
given any dynamic grid shortest-path solver `ds` on `G_DTW^E` with `ds.approxErr ≤ ε / 48`,
`approxDTWT` computes a `(1 + ε)`-approximation to `d_DTW^T(π, σ)` in `(ℝ^d, L_p)` in time
`O_d(U(nm) (nm / ε^d) log^2 (n / ε) + Q(nm) (m / ε^d) log (n / ε))`. -/
theorem main_approx_dtwt {d n m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hd : 0 < d) (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n)
    (ds : DynamicGridSPSolver) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hds : ds.approxErr ≤ ε / 48)
    (π : Curve (LpPoint d p) n) (σ : Curve (LpPoint d p) m) :
    let res := approxDTWT hn hm ds ε π σ
    (dtwt π σ ≤ res.ret ∧ res.ret ≤ (1 + ε) * dtwt π σ) ∧
    res.time ≤ mainTimeConst d *
      (ds.updateTime (n * m) * (((n * m : ℕ) : ℝ) / ε ^ d) * (Real.log ((n : ℝ) / ε) + 1) ^ 2 +
       ds.queryTime (n * m) * ((m : ℝ) / ε ^ d) * (Real.log ((n : ℝ) / ε) + 1)) := by
  classical
  dsimp only
  unfold approxDTWT
  set τ₀ := tauStart hn hm π σ
  set δ₀ : ℝ := dtwDP hn hm (fun idx => ‖π idx.1 - translateCurve σ τ₀ idx.2‖)
  set logTerm : ℝ := Real.log ((n : ℝ) / ε) + 1
  set UTerm : ℝ := ds.updateTime (n * m) * (((n * m : ℕ) : ℝ) / ε ^ d) * logTerm ^ 2
  set QTerm : ℝ := ds.queryTime (n * m) * ((m : ℝ) / ε ^ d) * logTerm
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmn_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hne_ge1 : 1 ≤ (n : ℝ) / ε := (one_le_div hε).mpr (by linarith)
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) / ε) := Real.log_nonneg hne_ge1
  have hL_ge1 : 1 ≤ logTerm := by dsimp [logTerm]; linarith
  have hU_ge1 : 1 ≤ ds.updateTime (n * m) := ds.updateTime_ge_one (n * m)
  have hQ_ge1 : 1 ≤ ds.queryTime (n * m) := ds.queryTime_ge_one (n * m)
  have hεd_le1 : ε ^ d ≤ 1 := pow_le_one₀ hε.le hε1
  have hinv_ge1 : 1 ≤ 1 / ε ^ d := (one_le_div (by positivity)).mpr hεd_le1
  have hUTerm_nn : 0 ≤ UTerm := by dsimp [UTerm]; positivity
  have hQTerm_nn : 0 ≤ QTerm := by dsimp [QTerm]; positivity
  have hdec_nn : 0 ≤ deciderTimeConst d := deciderTimeConst_nonneg d
  have hnm_le_U : ((n * m : ℕ) : ℝ) ≤ UTerm := by
    have h1 : ((n * m : ℕ) : ℝ) ≤ ((n * m : ℕ) : ℝ) / ε ^ d := by
      rw [div_eq_mul_one_div]; exact le_mul_of_one_le_right (by positivity) hinv_ge1
    have h2 : ((n * m : ℕ) : ℝ) / ε ^ d ≤
        ds.updateTime (n * m) * (((n * m : ℕ) : ℝ) / ε ^ d) :=
      le_mul_of_one_le_left (by positivity) hU_ge1
    have hL2 : 1 ≤ logTerm ^ 2 := one_le_pow₀ hL_ge1
    exact (h1.trans h2).trans (le_mul_of_one_le_right (by positivity) hL2)
  have hδ₀_eq : δ₀ = dtw π (translateCurve σ τ₀) := dtwDP_eq_dtw hn hm π (translateCurve σ τ₀)
  have hdtwt_nn : 0 ≤ dtwt π σ := dtwt_nonneg hn hm π σ
  have hdtwt_le_δ₀ : dtwt π σ ≤ δ₀ := by rw [hδ₀_eq]; exact dtwt_le_dtw hn hm π σ τ₀
  have hδ₀_le : δ₀ ≤ ((n + m : ℕ) : ℝ) * dtwt π σ := by
    rw [hδ₀_eq]; exact dtw_tauStart_le hn hm π σ
  dsimp only
  split_ifs with hzero
  · have hd0 : dtwt π σ = 0 := le_antisymm (hdtwt_le_δ₀.trans hzero) hdtwt_nn
    refine ⟨⟨by rw [hd0], by rw [hd0]; simp⟩, ?_⟩
    unfold mainTimeConst
    have h3 : 3 * ((n * m : ℕ) : ℝ) ≤ 3 * (UTerm + QTerm) := by linarith
    have hextra : 0 ≤ 29 * 3 ^ (d + 1) * deciderTimeConst d * (UTerm + QTerm) := by positivity
    linarith
  · have hδ₀_pos : 0 < δ₀ := lt_of_not_ge hzero
    set α : ℝ := ε / 3
    set L : ℝ := δ₀ / ((n + m : ℕ) : ℝ)
    set M : ℕ := Nat.ceil (Real.log ((n + m : ℕ) : ℝ) / Real.log (1 + α)) + 1
    set δGrid : ℕ → ℝ := fun i => L * (1 + α) ^ i
    set probe : ℕ → Bool := fun i => !(dynamicApproxDecider hn hm ds (δGrid i) α π σ).ret
    let oracle : {ι : Type} → ProbeQuery ι → ι := fun {_} q => ProbeQuery.oracleOf probe q
    let weight : {ι : Type} → ProbeQuery ι → ℝ := fun
      | .probe i => (dynamicApproxDecider hn hm ds (δGrid i) α π σ).time
    set k : ℕ := (lowerBoundQ 0 M).eval oracle
    have hα : 0 < α := by dsimp [α]; linarith
    have hα1 : α ≤ 1 := by dsimp [α]; linarith
    have hL_pos : 0 < L := by dsimp [L]; positivity
    have hL_le_dtwt : L ≤ dtwt π σ := by
      dsimp [L]; exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hlog1α_pos : 0 < Real.log (1 + α) := Real.log_pos (by linarith)
    have hδ₀_le_M : δ₀ ≤ δGrid M := by
      have hceil : Real.log ((n + m : ℕ) : ℝ) / Real.log (1 + α) ≤ (M : ℝ) := by
        have h1 := Nat.le_ceil (Real.log ((n + m : ℕ) : ℝ) / Real.log (1 + α))
        have h2 : (Nat.ceil (Real.log ((n + m : ℕ) : ℝ) / Real.log (1 + α)) : ℝ) ≤ (M : ℝ) := by
          dsimp [M]; exact_mod_cast Nat.le_succ _
        exact h1.trans h2
      have hmul : Real.log ((n + m : ℕ) : ℝ) ≤ (M : ℝ) * Real.log (1 + α) :=
        (div_le_iff₀ hlog1α_pos).mp hceil
      have hpow : ((n + m : ℕ) : ℝ) ≤ (1 + α) ^ M := by
        calc ((n + m : ℕ) : ℝ) = Real.exp (Real.log ((n + m : ℕ) : ℝ)) :=
              (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp ((M : ℝ) * Real.log (1 + α)) := Real.exp_le_exp.mpr hmul
          _ = Real.exp (Real.log ((1 + α) ^ M)) := by rw [Real.log_pow]
          _ = (1 + α) ^ M := Real.exp_log (by positivity)
      have hnm_eq : L * ((n + m : ℕ) : ℝ) = δ₀ := div_mul_cancel₀ _ (by positivity)
      dsimp [δGrid]
      calc δ₀ = L * ((n + m : ℕ) : ℝ) := hnm_eq.symm
        _ ≤ L * (1 + α) ^ M := mul_le_mul_of_nonneg_left hpow hL_pos.le
    have hk_eq : k = lowerBound probe 0 M := by
      dsimp [k, oracle]
      rw [Cslib.Query.eval_lowerBoundQ]
      rfl
    have hfuzz := lowerBound_fuzzy_spec probe 0 M
    rw [← hk_eq, max_eq_right (Nat.zero_le M)] at hfuzz
    obtain ⟨_, hk_le_M, hk_left, hk_right⟩ := hfuzz
    have hds_α : ds.approxErr ≤ α / 16 := by dsimp [α]; linarith
    constructor
    · -- Approximation guarantee: `dtwt π σ ≤ (1 + α) * δGrid k ≤ (1 + ε) * dtwt π σ`.
      constructor
      · rcases hk_right with hkM | hpf
        · change dtwt π σ ≤ (1 + α) * δGrid k
          rw [hkM]
          have h1 : δGrid M ≤ (1 + α) * δGrid M :=
            le_mul_of_one_le_left (by dsimp [δGrid]; positivity) (by linarith)
          exact hdtwt_le_δ₀.trans (hδ₀_le_M.trans h1)
        · have hdec_true : (dynamicApproxDecider hn hm ds (δGrid k) α π σ).ret = true := by
            dsimp [probe] at hpf
            cases h : (dynamicApproxDecider hn hm ds (δGrid k) α π σ).ret <;> simp [h] at hpf ⊢
          have hδk : 0 < δGrid k := by dsimp [δGrid]; positivity
          exact (dynamicApproxDecider_spec hd hn hm hmn ds hδk hα hα1 hds_α π σ).1 hdec_true
      · rcases hk_left with hk0 | hpt
        · change (1 + α) * δGrid k ≤ (1 + ε) * dtwt π σ
          rw [hk0]
          have h0 : δGrid 0 = L := by dsimp [δGrid]; ring
          rw [h0]
          exact mul_le_mul (by dsimp [α]; linarith) hL_le_dtwt hL_pos.le (by linarith)
        · have hdec_false :
              (dynamicApproxDecider hn hm ds (δGrid (k - 1)) α π σ).ret = false := by
            dsimp [probe] at hpt
            cases h : (dynamicApproxDecider hn hm ds (δGrid (k - 1)) α π σ).ret <;>
              simp [h] at hpt ⊢
          have hδkm1 : 0 < δGrid (k - 1) := by dsimp [δGrid]; positivity
          have hgt := (dynamicApproxDecider_spec hd hn hm hmn ds hδkm1 hα hα1 hds_α π σ).2
            hdec_false
          have hstep_k : δGrid k ≤ (1 + α) * δGrid (k - 1) := by
            by_cases hk0 : k = 0
            · rw [hk0, Nat.zero_sub]
              exact le_mul_of_one_le_left (by dsimp [δGrid]; positivity) (by linarith)
            · have hk_succ : k = (k - 1) + 1 := by omega
              dsimp [δGrid]
              conv_lhs => rw [hk_succ, pow_succ]
              ring_nf; exact le_rfl
          have hsq : (1 + α) ^ 2 ≤ 1 + ε := by
            have hsq_e : ε ^ 2 ≤ ε := by rw [sq]; exact mul_le_of_le_one_right hε.le hε1
            have hexp : (1 + α) ^ 2 = 1 + 2 / 3 * ε + ε ^ 2 / 9 := by dsimp [α]; ring
            linarith
          change (1 + α) * δGrid k ≤ (1 + ε) * dtwt π σ
          calc (1 + α) * δGrid k
              ≤ (1 + α) * ((1 + α) * δGrid (k - 1)) :=
                mul_le_mul_of_nonneg_left hstep_k (by linarith)
            _ = (1 + α) ^ 2 * δGrid (k - 1) := by ring
            _ ≤ (1 + α) ^ 2 * dtwt π σ := mul_le_mul_of_nonneg_left hgt.le (by positivity)
            _ ≤ (1 + ε) * dtwt π σ := mul_le_mul_of_nonneg_right hsq hdtwt_nn
    · -- Running-time bound.
      set T₁ : ℝ := ds.updateTime (n * m) * (((n * m : ℕ) : ℝ) / ε ^ d) * logTerm
      set T₂ : ℝ := ds.queryTime (n * m) * ((m : ℝ) / ε ^ d)
      set cProbe : ℝ := 3 ^ (d + 1) * deciderTimeConst d * (T₁ + T₂)
      have hcProbe_nn : 0 ≤ cProbe := by dsimp [cProbe, T₁, T₂]; positivity
      have hprobe_cost : ∀ i, 0 ≤ i → i < M → weight (.probe i) ≤ cProbe := fun i _ _ => by
        dsimp [weight]
        have hδi : 0 < δGrid i := by dsimp [δGrid]; positivity
        have hdec := dynamicApproxDecider_time_le hd hn hm hmn ds hδi hα hα1 π σ
        have hαd : α ^ d = ε ^ d / 3 ^ d := by dsimp [α]; rw [div_pow]
        have hlog_α : Real.log ((n : ℝ) / α) + 1 ≤ 3 * logTerm := by
          have hdiv3 : (n : ℝ) / α = 3 * ((n : ℝ) / ε) := by dsimp [α]; field_simp
          rw [hdiv3, Real.log_mul (by norm_num) (by positivity)]
          have hlog3 : Real.log 3 ≤ 2 := by
            linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
          dsimp [logTerm]; linarith
        have hterm1 : ds.updateTime (n * m) * (((n * m : ℕ) : ℝ) / α ^ d) *
            (Real.log ((n : ℝ) / α) + 1) ≤ 3 ^ (d + 1) * T₁ := by
          rw [hαd]
          have hmul3 : ((n * m : ℕ) : ℝ) / (ε ^ d / 3 ^ d) =
              3 ^ d * (((n * m : ℕ) : ℝ) / ε ^ d) := by field_simp
          rw [hmul3]
          calc ds.updateTime (n * m) * (3 ^ d * (((n * m : ℕ) : ℝ) / ε ^ d)) *
                (Real.log ((n : ℝ) / α) + 1)
              ≤ ds.updateTime (n * m) * (3 ^ d * (((n * m : ℕ) : ℝ) / ε ^ d)) * (3 * logTerm) :=
                mul_le_mul_of_nonneg_left hlog_α (by positivity)
            _ = 3 ^ (d + 1) * T₁ := by dsimp [T₁]; rw [pow_succ]; ring
        have hterm2 : ds.queryTime (n * m) * ((m : ℝ) / α ^ d) ≤ 3 ^ (d + 1) * T₂ := by
          rw [hαd]
          have hmul3 : (m : ℝ) / (ε ^ d / 3 ^ d) = 3 ^ d * ((m : ℝ) / ε ^ d) := by field_simp
          rw [hmul3]
          have h3pow : (3 : ℝ) ^ d ≤ 3 ^ (d + 1) := by
            rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) (by norm_num)
          calc ds.queryTime (n * m) * (3 ^ d * ((m : ℝ) / ε ^ d))
              = 3 ^ d * T₂ := by dsimp [T₂]; ring
            _ ≤ 3 ^ (d + 1) * T₂ := mul_le_mul_of_nonneg_right h3pow (by dsimp [T₂]; positivity)
        calc (dynamicApproxDecider hn hm ds (δGrid i) α π σ).time
            ≤ deciderTimeConst d * (3 ^ (d + 1) * T₁ + 3 ^ (d + 1) * T₂) :=
              hdec.trans (mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hdec_nn)
          _ = cProbe := by dsimp [cProbe]; ring
      have hsearch_le : (lowerBoundQ 0 M).cost oracle weight ≤
          cProbe * ((Nat.log 2 M + 1 : ℕ) : ℝ) := by
        simpa [Nat.sub_zero] using cost_lowerBoundQ_le_real oracle weight hcProbe_nn hprobe_cost
      have hlogM_le : ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ 29 * logTerm := by
        have hlog1α_ge : ε / 6 ≤ Real.log (1 + α) := by
          have h := half_mul_le_log_one_add hα hα1
          dsimp [α] at h ⊢; linarith
        have hlognm_le : Real.log ((n + m : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
          have hnm2 : ((n + m : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
            exact_mod_cast (show n + m ≤ 2 * n by omega)
          have h1 := Real.log_le_sub_one_of_pos (show 0 < ((n + m : ℕ) : ℝ) by positivity)
          linarith
        have hratio_le : Real.log ((n + m : ℕ) : ℝ) / Real.log (1 + α) ≤ 12 * ((n : ℝ) / ε) := by
          rw [div_le_iff₀ hlog1α_pos]
          calc Real.log ((n + m : ℕ) : ℝ) ≤ 2 * (n : ℝ) := hlognm_le
            _ = 12 * ((n : ℝ) / ε) * (ε / 6) := by field_simp; ring
            _ ≤ 12 * ((n : ℝ) / ε) * Real.log (1 + α) :=
                mul_le_mul_of_nonneg_left hlog1α_ge (by positivity)
        have hM_le : (M : ℝ) ≤ 14 * ((n : ℝ) / ε) := by
          have h1 : (Nat.ceil (Real.log ((n + m : ℕ) : ℝ) / Real.log (1 + α)) : ℝ) <
              Real.log ((n + m : ℕ) : ℝ) / Real.log (1 + α) + 1 :=
            Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by
              have : (1 : ℝ) ≤ ((n + m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + m by omega)
              exact this)) hlog1α_pos.le)
          have hMeq : (M : ℝ) =
              (Nat.ceil (Real.log ((n + m : ℕ) : ℝ) / Real.log (1 + α)) : ℝ) + 1 := by
            dsimp [M]; exact Nat.cast_succ _
          linarith
        have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
          have h := half_mul_le_log_one_add (ε := 1) (by norm_num) (by norm_num)
          norm_num at h; exact h
        have hpow_M : (2 : ℝ) ^ (Nat.log 2 M) ≤ 14 * ((n : ℝ) / ε) := by
          have hnat : ((2 ^ (Nat.log 2 M) : ℕ) : ℝ) ≤ (M : ℝ) := by
            exact_mod_cast Nat.pow_log_le_self 2 (by dsimp [M]; omega)
          simpa using hnat.trans hM_le
        have hlog_pow : (Nat.log 2 M : ℝ) * Real.log 2 ≤ Real.log (14 * ((n : ℝ) / ε)) := by
          rw [← Real.log_pow]
          exact Real.log_le_log (by positivity) hpow_M
        have hlog14 : Real.log (14 * ((n : ℝ) / ε)) ≤ 14 * logTerm := by
          rw [Real.log_mul (by norm_num) (by positivity)]
          have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 14 by norm_num)
          dsimp [logTerm]; linarith
        have hnat_log_le : (Nat.log 2 M : ℝ) ≤ 28 * logTerm := by
          have hmul : (Nat.log 2 M : ℝ) * (1 / 2) ≤ (Nat.log 2 M : ℝ) * Real.log 2 :=
            mul_le_mul_of_nonneg_left hlog2_ge (Nat.cast_nonneg _)
          linarith
        rw [Nat.cast_add, Nat.cast_one]; linarith
      have hsearch_bound : (lowerBoundQ 0 M).cost oracle weight ≤
          29 * 3 ^ (d + 1) * deciderTimeConst d * (UTerm + QTerm) := by
        calc (lowerBoundQ 0 M).cost oracle weight
            ≤ cProbe * ((Nat.log 2 M + 1 : ℕ) : ℝ) := hsearch_le
          _ ≤ cProbe * (29 * logTerm) := mul_le_mul_of_nonneg_left hlogM_le hcProbe_nn
          _ = 29 * 3 ^ (d + 1) * deciderTimeConst d * (UTerm + QTerm) := by
              dsimp [cProbe, T₁, T₂, UTerm, QTerm]; ring
      unfold mainTimeConst
      linarith

/-- **Theorem `thm:main` in `ℝ^2` (`main.tex:458-460`)**:
given any dynamic grid shortest-path solver `ds` on `G_DTW^E` with `ds.approxErr ≤ ε / 48`,
`approxDTWT` computes a `(1 + ε)`-approximation to `d_DTW^T(π, σ)` in `(ℝ^2, L_p)` in time
`O(U(nm) (nm / ε^2) log^2 (n / ε) + Q(nm) (m / ε^2) log (n / ε))`. -/
theorem main_approx_dtwt_two {n m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n)
    (ds : DynamicGridSPSolver) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hds : ds.approxErr ≤ ε / 48)
    (π : Curve (LpPoint 2 p) n) (σ : Curve (LpPoint 2 p) m) :
    let res := approxDTWT hn hm ds ε π σ
    (dtwt π σ ≤ res.ret ∧ res.ret ≤ (1 + ε) * dtwt π σ) ∧
    res.time ≤ mainTimeConst 2 *
      (ds.updateTime (n * m) * (((n * m : ℕ) : ℝ) / ε ^ 2) * (Real.log ((n : ℝ) / ε) + 1) ^ 2 +
       ds.queryTime (n * m) * ((m : ℝ) / ε ^ 2) * (Real.log ((n : ℝ) / ε) + 1)) :=
  main_approx_dtwt (by decide : 0 < 2) hn hm hmn ds hε hε1 hds π σ

/-! ### Corollaries 1 & 2 and Intro Theorem 2 via `[DPGWN22]` (`main.tex:169-171, 465-481`) -/

/-- Interface for an offline exact dynamic directed-grid shortest-path trade-off with update time
`U(N) = Õ(N^r)` and query time `Q(N) = Õ(N^{1 - r})` for every `r ∈ [0, 1/2]`, modeling the
planar digraph data structure of Das et al. `[DPGWN22]` (`main.tex:466-469`). -/
structure OfflineGridSPTradeoff where
  /-- Leading constant factor `C ≥ 1` in the `Õ(N^r)` / `Õ(N^{1 - r})` bounds. -/
  const : ℝ
  /-- Polylogarithmic exponent `c` in `(log N + 1)^c`. -/
  logExp : ℕ
  /-- Positivity lower bound `const ≥ 1`. -/
  const_ge_one : 1 ≤ const
  /-- Exact dynamic grid shortest-path solver for each trade-off exponent `r ∈ [0, 1/2]`. -/
  solver : (r : ℝ) → 0 ≤ r → r ≤ 1 / 2 → DynamicGridSPSolver
  /-- Exactness (`approxErr = 0`) of every solver in the family (`main.tex:466`). -/
  exact : ∀ (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2), (solver r hr0 hr1).approxErr = 0
  /-- Update time bound `U(N) ≤ C * N^r * (log N + 1)^c`. -/
  updateTime_le : ∀ (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (N : ℕ), 0 < N →
    (solver r hr0 hr1).updateTime N ≤
      const * (N : ℝ) ^ r * (Real.log (N : ℝ) + 1) ^ logExp
  /-- Query time bound `Q(N) ≤ C * N^{1 - r} * (log N + 1)^c`. -/
  queryTime_le : ∀ (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (N : ℕ), 0 < N →
    (solver r hr0 hr1).queryTime N ≤
      const * (N : ℝ) ^ (1 - r) * (Real.log (N : ℝ) + 1) ^ logExp

/-- Unconditional verification that `dpGridSPSolver` matches the `r = 0` endpoint of
`OfflineGridSPTradeoff` with `const = 4`, `logExp = 0`. -/
theorem dpGridSPSolver_endpoint_zero (N : ℕ) (hN : 0 < N) :
    dpGridSPSolver.approxErr = 0 ∧
    dpGridSPSolver.updateTime N ≤ 4 * (N : ℝ) ^ (0 : ℝ) * (Real.log (N : ℝ) + 1) ^ 0 ∧
    dpGridSPSolver.queryTime N ≤ 4 * (N : ℝ) ^ (1 - (0 : ℝ)) * (Real.log (N : ℝ) + 1) ^ 0 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  refine ⟨dpGridSPSolver_approxErr, ?_, ?_⟩
  · rw [dpGridSPSolver_updateTime]; simp
  · rw [dpGridSPSolver_queryTime]; simp only [sub_zero, Real.rpow_one, pow_zero, mul_one]
    linarith

private theorem exists_balanced_exponent {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ∃ (r : ℝ) (_ : 0 ≤ r) (_ : r ≤ 1 / 2),
      (((n * m : ℕ) : ℝ)) ^ r = Real.sqrt (m : ℝ) ∧
      (((n * m : ℕ) : ℝ)) ^ (1 - r) = (n : ℝ) * Real.sqrt (m : ℝ) := by
  set N : ℕ := n * m
  have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  by_cases hN1 : N = 1
  · have hnm1 : n * m = 1 := hN1
    have hn1 : n = 1 := Nat.eq_one_of_mul_eq_one_right hnm1
    have hm1 : m = 1 := Nat.eq_one_of_mul_eq_one_left hnm1
    refine ⟨0, le_rfl, by norm_num, ?_, ?_⟩
    · simp [N, hN1, hm1]
    · simp [N, hN1, hn1, hm1]
  · have hN2 : 2 ≤ N := by
      have : 0 < N := by dsimp [N]; positivity
      omega
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
    have hlogm_le : Real.log (m : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) (by
        dsimp [N]; rw [Nat.cast_mul]
        exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn))
    let r : ℝ := Real.log (m : ℝ) / (2 * Real.log (N : ℝ))
    have hr0 : 0 ≤ r := div_nonneg hlogm_nn (by positivity)
    have hr1 : r ≤ 1 / 2 := by
      dsimp [r]
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hpow_r : (N : ℝ) ^ r = Real.sqrt (m : ℝ) := by
      rw [Real.rpow_def_of_pos hN_pos, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
      congr 1
      dsimp [r]
      field_simp [hlogN_pos.ne']
    have hpow_1mr : (N : ℝ) ^ (1 - r) = (n : ℝ) * Real.sqrt (m : ℝ) := by
      rw [Real.rpow_sub hN_pos, Real.rpow_one, hpow_r]
      have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by positivity)
      rw [div_eq_iff hsqrt_pos.ne']
      calc ((N : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := by dsimp [N]; exact Nat.cast_mul n m
        _ = (n : ℝ) * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by
            rw [Real.mul_self_sqrt (by positivity)]
        _ = (n : ℝ) * Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) := by ring
    exact ⟨r, hr0, hr1, hpow_r, hpow_1mr⟩

/-- **Corollary 2 (`main.tex:478-481`)**:
given an offline exact directed-grid shortest-path trade-off (`[DPGWN22]`), we can
`(1 + ε)`-approximate DTW under translation in `(ℝ^d, L_p)` (`d ≥ 1`, `1 ≤ p ≤ ∞`) in time
`Õ_d(n m^{3/2} / ε^d)`. -/
theorem corollary_d_dim_approx_dtwt {d n m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hd : 0 < d) (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n)
    (trade : OfflineGridSPTradeoff) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (π : Curve (LpPoint d p) n) (σ : Curve (LpPoint d p) m) :
    ∃ res : TimeM ℝ ℝ,
      (dtwt π σ ≤ res.ret ∧ res.ret ≤ (1 + ε) * dtwt π σ) ∧
      res.time ≤ (2 * mainTimeConst d * trade.const * 2 ^ trade.logExp) *
        ((n : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ) / ε ^ d) *
        (Real.log ((n : ℝ) / ε) + 1) ^ (trade.logExp + 2) := by
  obtain ⟨r, hr0, hr1, hNr, hN1r⟩ := exists_balanced_exponent hn hm
  set ds := trade.solver r hr0 hr1
  have hds_err : ds.approxErr ≤ ε / 48 := by
    rw [trade.exact r hr0 hr1]; positivity
  have hmain := main_approx_dtwt hd hn hm hmn ds hε hε1 hds_err π σ
  refine ⟨approxDTWT hn hm ds ε π σ, hmain.1, ?_⟩
  set logTerm : ℝ := Real.log ((n : ℝ) / ε) + 1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmn_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hne_ge1 : 1 ≤ (n : ℝ) / ε := (one_le_div hε).mpr (by linarith)
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) / ε) := Real.log_nonneg hne_ge1
  have hL_ge1 : 1 ≤ logTerm := by dsimp [logTerm]; linarith
  have hnm_pos : 0 < n * m := Nat.mul_pos hn hm
  have hlog_nm : Real.log ((n * m : ℕ) : ℝ) + 1 ≤ 2 * logTerm := by
    have hnm_le : ((n * m : ℕ) : ℝ) ≤ ((n : ℝ) / ε) ^ 2 := by
      have hn_le : (n : ℝ) ≤ (n : ℝ) / ε := le_div_self (by positivity) hε hε1
      have hm_le : (m : ℝ) ≤ (n : ℝ) / ε := hmn_r.trans hn_le
      rw [Nat.cast_mul, sq]
      exact mul_le_mul hn_le hm_le (by positivity) (by positivity)
    have hlog_le : Real.log ((n * m : ℕ) : ℝ) ≤ 2 * Real.log ((n : ℝ) / ε) := by
      calc Real.log ((n * m : ℕ) : ℝ) ≤ Real.log (((n : ℝ) / ε) ^ 2) :=
            Real.log_le_log (by positivity) hnm_le
        _ = 2 * Real.log ((n : ℝ) / ε) := by rw [Real.log_pow]; norm_num
    dsimp [logTerm]; linarith
  have hpow_log : (Real.log ((n * m : ℕ) : ℝ) + 1) ^ trade.logExp ≤
      2 ^ trade.logExp * logTerm ^ trade.logExp := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ ?_ hlog_nm trade.logExp
    have : 0 ≤ Real.log ((n * m : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hnm_pos)
    linarith
  have hU_le : ds.updateTime (n * m) ≤
      trade.const * Real.sqrt (m : ℝ) * (2 ^ trade.logExp * logTerm ^ trade.logExp) := by
    have h1 := trade.updateTime_le r hr0 hr1 (n * m) hnm_pos
    rw [hNr] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hpow_log (by
      have := trade.const_ge_one; positivity))
  have hQ_le : ds.queryTime (n * m) ≤
      trade.const * ((n : ℝ) * Real.sqrt (m : ℝ)) *
        (2 ^ trade.logExp * logTerm ^ trade.logExp) := by
    have h1 := trade.queryTime_le r hr0 hr1 (n * m) hnm_pos
    rw [hN1r] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hpow_log (by
      have := trade.const_ge_one; positivity))
  have hm32 : (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by positivity), Real.rpow_one]
  have hterm1 : ds.updateTime (n * m) * (((n * m : ℕ) : ℝ) / ε ^ d) * logTerm ^ 2 ≤
      (trade.const * 2 ^ trade.logExp) * ((n : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ) / ε ^ d) *
        logTerm ^ (trade.logExp + 2) := by
    calc ds.updateTime (n * m) * (((n * m : ℕ) : ℝ) / ε ^ d) * logTerm ^ 2
        ≤ (trade.const * Real.sqrt (m : ℝ) * (2 ^ trade.logExp * logTerm ^ trade.logExp)) *
            (((n * m : ℕ) : ℝ) / ε ^ d) * logTerm ^ 2 := by
          gcongr
      _ = (trade.const * 2 ^ trade.logExp) *
            ((n : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ)) / ε ^ d) *
            (logTerm ^ trade.logExp * logTerm ^ 2) := by rw [Nat.cast_mul]; ring
      _ = (trade.const * 2 ^ trade.logExp) * ((n : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ) / ε ^ d) *
            logTerm ^ (trade.logExp + 2) := by rw [hm32, ← pow_add]
  have hterm2 : ds.queryTime (n * m) * ((m : ℝ) / ε ^ d) * logTerm ≤
      (trade.const * 2 ^ trade.logExp) * ((n : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ) / ε ^ d) *
        logTerm ^ (trade.logExp + 2) := by
    have hL_le_L2 : logTerm ≤ logTerm ^ 2 := by nlinarith
    calc ds.queryTime (n * m) * ((m : ℝ) / ε ^ d) * logTerm
        ≤ (trade.const * ((n : ℝ) * Real.sqrt (m : ℝ)) *
            (2 ^ trade.logExp * logTerm ^ trade.logExp)) *
            ((m : ℝ) / ε ^ d) * logTerm ^ 2 := by
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right hQ_le (by positivity))
            hL_le_L2 (by positivity) (by have := trade.const_ge_one; positivity)
      _ = (trade.const * 2 ^ trade.logExp) *
            ((n : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ)) / ε ^ d) *
            (logTerm ^ trade.logExp * logTerm ^ 2) := by ring
      _ = (trade.const * 2 ^ trade.logExp) * ((n : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ) / ε ^ d) *
            logTerm ^ (trade.logExp + 2) := by rw [hm32, ← pow_add]
  have hmain_nn : 0 ≤ mainTimeConst d := by
    unfold mainTimeConst
    have hdec : 0 ≤ deciderTimeConst d := deciderTimeConst_nonneg d
    positivity
  calc (approxDTWT hn hm ds ε π σ).time
      ≤ mainTimeConst d *
          (ds.updateTime (n * m) * (((n * m : ℕ) : ℝ) / ε ^ d) * logTerm ^ 2 +
           ds.queryTime (n * m) * ((m : ℝ) / ε ^ d) * logTerm) := hmain.2
    _ ≤ mainTimeConst d *
          ((trade.const * 2 ^ trade.logExp) * ((n : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ) / ε ^ d) *
              logTerm ^ (trade.logExp + 2) +
           (trade.const * 2 ^ trade.logExp) * ((n : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ) / ε ^ d) *
              logTerm ^ (trade.logExp + 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hmain_nn
    _ = (2 * mainTimeConst d * trade.const * 2 ^ trade.logExp) *
          ((n : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ) / ε ^ d) *
          logTerm ^ (trade.logExp + 2) := by ring

/-- **Corollary 1 (`main.tex:471-474`)**:
given an offline exact directed-grid shortest-path trade-off (`[DPGWN22]`), we can
`(1 + ε)`-approximate DTW under translation in `(ℝ^2, L_p)` (`1 ≤ p ≤ ∞`) in time
`Õ(n m^{3/2} / ε^2)`. -/
theorem corollary_two_dim_approx_dtwt {n m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n)
    (trade : OfflineGridSPTradeoff) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (π : Curve (LpPoint 2 p) n) (σ : Curve (LpPoint 2 p) m) :
    ∃ res : TimeM ℝ ℝ,
      (dtwt π σ ≤ res.ret ∧ res.ret ≤ (1 + ε) * dtwt π σ) ∧
      res.time ≤ (2 * mainTimeConst 2 * trade.const * 2 ^ trade.logExp) *
        ((n : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ) / ε ^ 2) *
        (Real.log ((n : ℝ) / ε) + 1) ^ (trade.logExp + 2) :=
  corollary_d_dim_approx_dtwt (by decide : 0 < 2) hn hm hmn trade hε hε1 π σ

/-- **Introduction Theorem 2 (`main.tex:169-171`)**:
for the Euclidean norm (`L_2`) in `ℝ^2` (`EuclideanSpace ℝ (Fin 2)` = `LpPoint 2 2`), given an
offline exact directed-grid shortest-path trade-off (`[DPGWN22]`), we can `(1 + ε)`-approximate
DTW under translation of two `n`-vertex curves in time `Õ(n^{5/2} / ε^2)`. -/
theorem intro_thm2_l2_approx_dtwt {n : ℕ} (hn : 0 < n)
    (trade : OfflineGridSPTradeoff) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (π σ : Curve (LpPoint 2 2) n) :
    ∃ res : TimeM ℝ ℝ,
      (dtwt π σ ≤ res.ret ∧ res.ret ≤ (1 + ε) * dtwt π σ) ∧
      res.time ≤ (2 * mainTimeConst 2 * trade.const * 2 ^ trade.logExp) *
        ((n : ℝ) ^ (5 / 2 : ℝ) / ε ^ 2) *
        (Real.log ((n : ℝ) / ε) + 1) ^ (trade.logExp + 2) := by
  obtain ⟨res, hcorr, htime⟩ := corollary_two_dim_approx_dtwt hn hn le_rfl trade hε hε1 π σ
  have hn52 : (n : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ (5 / 2 : ℝ) := by
    rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one]
  rw [hn52] at htime
  exact ⟨res, hcorr, htime⟩

/-! ### Unconditional non-degenerate non-vacuity witnesses -/

/-- Concrete non-degenerate 3-vertex curve `[(0, 0), (3, 0), (0, 3)]` in `(ℝ^2, L_p)`. -/
def witnessCurvePi (p : ℝ≥0∞) : Curve (LpPoint 2 p) 3
  | ⟨0, _⟩ => WithLp.toLp p ![0, 0]
  | ⟨1, _⟩ => WithLp.toLp p ![3, 0]
  | ⟨2, _⟩ => WithLp.toLp p ![0, 3]

/-- Concrete non-degenerate 2-vertex curve `[(0, 0), (1, 0)]` in `(ℝ^2, L_p)`. -/
def witnessCurveSigma (p : ℝ≥0∞) : Curve (LpPoint 2 p) 2
  | ⟨0, _⟩ => WithLp.toLp p ![0, 0]
  | ⟨1, _⟩ => WithLp.toLp p ![1, 0]

/-- Non-degeneracy: `d_DTW^T(witnessCurvePi p, witnessCurveSigma p) ≥ 3 > 0` for all `1 ≤ p ≤ ∞`. -/
theorem witnessCurves_dtwt_ge_three (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    3 ≤ dtwt (witnessCurvePi p) (witnessCurveSigma p) := by
  refine le_dtwt_of_forall (witnessCurvePi p) (witnessCurveSigma p) fun τ => ?_
  obtain ⟨T, hT⟩ := exists_optimal_traversal (by decide : 0 < 3) (by decide : 0 < 2)
    (witnessCurvePi p) (translateCurve (witnessCurveSigma p) τ)
  rw [← hT]
  have h0 : ((0 : Fin 3), (0 : Fin 2)) ∈ T.cells := by
    have hh := T.valid.head_eq
    have hmem := List.head_mem T.valid.nonempty
    rwa [hh] at hmem
  have h1 : ((2 : Fin 3), (1 : Fin 2)) ∈ T.cells := by
    have hl := T.valid.last_eq
    have hmem := List.getLast_mem T.valid.nonempty
    rwa [hl] at hmem
  have hne : ((0 : Fin 3), (0 : Fin 2)) ≠ ((2 : Fin 3), (1 : Fin 2)) := by decide
  have hsub : ({((0 : Fin 3), (0 : Fin 2)), ((2 : Fin 3), (1 : Fin 2))} : Finset (Fin 3 × Fin 2)) ⊆
      T.cells.toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact List.mem_toFinset.mpr h0
    · exact List.mem_toFinset.mpr h1
  have hcost_ge :
      ‖witnessCurvePi p 0 - (witnessCurveSigma p 0 + τ)‖ +
      ‖witnessCurvePi p 2 - (witnessCurveSigma p 1 + τ)‖ ≤
      traversalCost (witnessCurvePi p) (translateCurve (witnessCurveSigma p) τ) T := by
    rw [traversalCost_eq_sum]
    simp only [translateCurve_apply]
    rw [← List.sum_toFinset _ T.nodup]
    have hpair := Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun q _ _ => norm_nonneg (witnessCurvePi p q.1 - (witnessCurveSigma p q.2 + τ))
    simpa [Finset.sum_pair hne] using hpair
  have htri : ‖(witnessCurvePi p 2 - witnessCurveSigma p 1) -
      (witnessCurvePi p 0 - witnessCurveSigma p 0)‖ ≤
      ‖witnessCurvePi p 0 - (witnessCurveSigma p 0 + τ)‖ +
      ‖witnessCurvePi p 2 - (witnessCurveSigma p 1 + τ)‖ := by
    have heq : (witnessCurvePi p 2 - witnessCurveSigma p 1) -
        (witnessCurvePi p 0 - witnessCurveSigma p 0) =
        (witnessCurvePi p 2 - (witnessCurveSigma p 1 + τ)) -
        (witnessCurvePi p 0 - (witnessCurveSigma p 0 + τ)) := by abel
    rw [heq]
    exact (norm_sub_le _ _).trans (by rw [add_comm])
  have hcoord : (3 : ℝ) ≤
      ‖(witnessCurvePi p 2 - witnessCurveSigma p 1) -
        (witnessCurvePi p 0 - witnessCurveSigma p 0)‖ := by
    have h := abs_apply_le_norm_lp
      ((witnessCurvePi p 2 - witnessCurveSigma p 1) -
        (witnessCurvePi p 0 - witnessCurveSigma p 0)) (1 : Fin 2)
    have hval : ((witnessCurvePi p 2 - witnessCurveSigma p 1) -
        (witnessCurvePi p 0 - witnessCurveSigma p 0)) (1 : Fin 2) = 3 := by
      simp [witnessCurvePi, witnessCurveSigma]
    rw [hval] at h
    simpa using h
  linarith

/-- Unconditional joint non-vacuity witness on intended-domain curves (`n = 3, m = 2` in `ℝ^2`,
`ε = 1/2`, `dpGridSPSolver`) exercising `main_approx_dtwt_two`, `dynamicApproxDecider_spec`,
`exactL1DTWT_correct`, and `dtwt_prependGadget_eq_dtw_lp`. -/
theorem nonvacuity_witness_dtwt :
    let π₂ := witnessCurvePi 2
    let σ₂ := witnessCurveSigma 2
    let res := approxDTWT (by decide : 0 < 3) (by decide : 0 < 2) dpGridSPSolver (1 / 2) π₂ σ₂
    3 ≤ dtwt π₂ σ₂ ∧
    dtwt π₂ σ₂ ≤ res.ret ∧
    res.ret ≤ (1 + 1 / 2) * dtwt π₂ σ₂ ∧
    (exactL1DTWT (by decide : 0 < 3) (by decide : 0 < 2)
      (witnessCurvePi 1) (witnessCurveSigma 1)).ret =
      dtwt (witnessCurvePi 1) (witnessCurveSigma 1) := by
  have hmain := main_approx_dtwt_two (p := 2) (by decide : 0 < 3) (by decide : 0 < 2)
    (by decide : 2 ≤ 3) dpGridSPSolver (ε := 1 / 2) (by norm_num) (by norm_num)
    (by rw [dpGridSPSolver_approxErr]; norm_num) (witnessCurvePi 2) (witnessCurveSigma 2)
  exact ⟨witnessCurves_dtwt_ge_three 2, hmain.1.1, hmain.1.2,
    exactL1DTWT_correct (by decide : 0 < 3) (by decide : 0 < 2) _ _⟩

end Papers.arxiv_2203_07898
