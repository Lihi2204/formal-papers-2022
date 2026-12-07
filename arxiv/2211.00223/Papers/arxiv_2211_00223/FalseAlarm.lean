module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Liang, Venugopal V. Veeravalli,
   "Quickest Change Detection with Leave-one-out Density Estimation", arXiv:2211.00223 (v2),
   https://arxiv.org/abs/2211.00223. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_00223.QCDModel

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi

/-!
# Leave-One-Out CuSum Test and False-Alarm Analysis

This module formalizes Section III-B of Yuchen Liang and
Venugopal V. Veeravalli, *"Quickest Change Detection with Leave-one-out Density Estimation"*
(`arXiv:2211.00223v2`):

1. **Leave-One-Out CuSum Test and Window Schedule**:
   - `looLLR`, `looWindowRange`, `looWindowSum`, `looCusumStat`, `looAuxStoppingTime`,
     `looCusumStoppingTime`, `IsWindowLOOEstimator`, `isWindowLOOEstimator_looKDE`, and
     `isStoppingTime_looCusumStoppingTime` proving that `looCusumStoppingTime` is a genuine
     stopping time with respect to `obsFiltration X hX`.
   - `IsValidWindowSchedule`, `looThreshold`, `exp_looThreshold_div_eight_mul`, and the Remark
     after Lemma III.1 (`tendsto_looThreshold_div_abs_log`).
2. **Single-Sample Ratio Identity, Tartakovsky's ARL Bound, and Lemma III.1**:
   - `integral_exp_looLLR_eq_one` (lines 390–392): single-sample leave-one-out ratio identity.
   - `measureReal_looAuxStoppingTime_le_of_lintegral_prod_le_one`: derives
     `ℙ_∞(τ_k(b) ≤ k + m) ≤ m * exp(-b)` directly from the window e-variable product bound
     `∫⁻ ∏_{i=k}^n (p̂^{n,k}_{-i}(X_i) / p₀(X_i)) ∂P_∞ ≤ 1`.
   - `tartakovsky_block_arl_lower_bound` and `tartakovsky_exp_arl_lower_bound` ([21, Lemma 2.2(ii)],
     lines 395–396), proved unconditionally under standard Lean axioms.
   - Repaired `lemma_fa` and `looCusumStoppingTime_mem_falseAlarmClass`.
3. **Counterexample to Literal Lemma III.1 Without the Window Product Bound**:
   - `exists_lemma_fa_arl_counterexample`: on the infinite i.i.d. space `(ℕ → Fin 30, P_∞)` with
     uniform density `p₀ ≡ 1`, an explicit shift-invariant strictly positive leave-one-out
     estimator `p̂` satisfying `IsWindowLOOEstimator`, `SatisfiesBoundedSupportDensity`, and
     `𝔼_∞[p̂^{n,k}_{-i}(X_i) / p₀(X_i)] = 1` for every window nevertheless violates the literal
     ARL conclusion of Lemma III.1 at `α = 1 / 100`, `m = 1`:
     `𝔼_∞[τ̂(b_α)] ≤ 60 < 100 = α⁻¹`.

## Main declarations

- `Papers.arxiv_2211_00223.looLLR`
- `Papers.arxiv_2211_00223.looWindowRange`
- `Papers.arxiv_2211_00223.looWindowSum`
- `Papers.arxiv_2211_00223.looCusumStat`
- `Papers.arxiv_2211_00223.looAuxStoppingTime`
- `Papers.arxiv_2211_00223.looCusumStoppingTime`
- `Papers.arxiv_2211_00223.IsWindowLOOEstimator`
- `Papers.arxiv_2211_00223.isWindowLOOEstimator_looKDE`
- `Papers.arxiv_2211_00223.isStoppingTime_looCusumStoppingTime`
- `Papers.arxiv_2211_00223.IsValidWindowSchedule`
- `Papers.arxiv_2211_00223.looThreshold`
- `Papers.arxiv_2211_00223.tendsto_looThreshold_div_abs_log`
- `Papers.arxiv_2211_00223.integral_exp_looLLR_eq_one`
- `Papers.arxiv_2211_00223.measureReal_looAuxStoppingTime_le_of_lintegral_prod_le_one`
- `Papers.arxiv_2211_00223.tartakovsky_block_arl_lower_bound`
- `Papers.arxiv_2211_00223.lemma_fa`
- `Papers.arxiv_2211_00223.looCusumStoppingTime_mem_falseAlarmClass`
- `Papers.arxiv_2211_00223.exists_lemma_fa_arl_counterexample`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2211_00223

/-! ### Leave-One-Out CuSum Test, Stopping Time, and Window Schedule -/

section LooCusumDefinitions

variable {Ω α : Type*}

/-- The leave-one-out log-likelihood ratio
`Ẑ^{n,k}_i(ω) = log(p̂^{n,k}_{-i}(ω, X_i(ω)) / p₀(X_i(ω)))` (Eq. (16), `main.tex:330` of
`arXiv:2211.00223v2`). -/
def looLLR (p₀ : α → ℝ) (pHat : ℕ → ℕ → ℕ → Ω → α → ℝ) (X : ℕ → Ω → α)
    (n k i : ℕ) (ω : Ω) : ℝ :=
  Real.log (pHat n k i ω (X i ω) / p₀ (X i ω))

/-- Unfolding lemma for `looLLR`. -/
lemma looLLR_def (p₀ : α → ℝ) (pHat : ℕ → ℕ → ℕ → Ω → α → ℝ) (X : ℕ → Ω → α)
    (n k i : ℕ) (ω : Ω) :
    looLLR p₀ pHat X n k i ω = Real.log (pHat n k i ω (X i ω) / p₀ (X i ω)) := by rfl

/-- The candidate change-point index set `k ∈ [max 1 (n - m), n - 1]` for the window-limited
LOO-CuSum test (Eq. (17), `main.tex:335`). -/
def looWindowRange (m n : ℕ) : Finset ℕ :=
  Finset.Icc (max 1 (n - m)) (n - 1)

/-- Unfolding lemma for `looWindowRange`. -/
lemma looWindowRange_def (m n : ℕ) :
    looWindowRange m n = Finset.Icc (max 1 (n - m)) (n - 1) := by rfl

/-- Membership characterization for `looWindowRange`. -/
lemma mem_looWindowRange_iff {m n k : ℕ} :
    k ∈ looWindowRange m n ↔ max 1 (n - m) ≤ k ∧ k ≤ n - 1 := by
  rw [looWindowRange_def, Finset.mem_Icc]

/-- Any `k ∈ looWindowRange m n` satisfies `1 ≤ k`, `k < n`, `2 ≤ n`, and `n ≤ k + m`. -/
theorem bounds_of_mem_looWindowRange {m n k : ℕ} (hk : k ∈ looWindowRange m n) :
    1 ≤ k ∧ k < n ∧ 2 ≤ n ∧ n ≤ k + m := by
  rw [mem_looWindowRange_iff] at hk
  have hk1 : 1 ≤ k := (le_max_left 1 (n - m)).trans hk.1
  have hknm : n - m ≤ k := (le_max_right 1 (n - m)).trans hk.1
  have hkn1 : k ≤ n - 1 := hk.2
  exact ⟨hk1, by omega, by omega, by omega⟩

/-- The window sum `∑_{i = k}^n Ẑ^{n,k}_i(ω)` of leave-one-out log-likelihood ratios. -/
def looWindowSum (p₀ : α → ℝ) (pHat : ℕ → ℕ → ℕ → Ω → α → ℝ) (X : ℕ → Ω → α)
    (n k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.Icc k n, looLLR p₀ pHat X n k i ω

/-- Unfolding lemma for `looWindowSum`. -/
lemma looWindowSum_def (p₀ : α → ℝ) (pHat : ℕ → ℕ → ℕ → Ω → α → ℝ) (X : ℕ → Ω → α)
    (n k : ℕ) (ω : Ω) :
    looWindowSum p₀ pHat X n k ω = ∑ i ∈ Finset.Icc k n, looLLR p₀ pHat X n k i ω := by rfl

/-- The window-limited LOO-CuSum statistic at time `n`:
`max_{k ∈ looWindowRange m n} ∑_{i = k}^n Ẑ^{n,k}_i(ω)` (or `0` when the range is empty). -/
def looCusumStat (p₀ : α → ℝ) (pHat : ℕ → ℕ → ℕ → Ω → α → ℝ) (X : ℕ → Ω → α)
    (m n : ℕ) (ω : Ω) : ℝ :=
  if h : (looWindowRange m n).Nonempty then
    (looWindowRange m n).sup' h (fun k ↦ looWindowSum p₀ pHat X n k ω)
  else
    0

/-- Unfolding lemma for `looCusumStat`. -/
lemma looCusumStat_def (p₀ : α → ℝ) (pHat : ℕ → ℕ → ℕ → Ω → α → ℝ) (X : ℕ → Ω → α)
    (m n : ℕ) (ω : Ω) :
    looCusumStat p₀ pHat X m n ω =
      if h : (looWindowRange m n).Nonempty then
        (looWindowRange m n).sup' h (fun k ↦ looWindowSum p₀ pHat X n k ω)
      else 0 := by rfl

private lemma sInf_image_natCast_le_iff {S : Set ℕ} {N : ℕ} :
    sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) ≤ (N : WithTop ℕ) ↔ ∃ n ∈ S, n ≤ N := by
  constructor
  · intro hle
    by_contra hnone
    push Not at hnone
    have hgt : ((N + 1 : ℕ) : WithTop ℕ) ≤ sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) := by
      refine le_sInf ?_
      rintro _ ⟨n, hn, rfl⟩
      exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (hnone n hn))
    have hcontr : ((N + 1 : ℕ) : WithTop ℕ) ≤ (N : WithTop ℕ) := hgt.trans hle
    exact Nat.not_succ_le_self N (WithTop.coe_le_coe.mp hcontr)
  · rintro ⟨n, hn, hle⟩
    exact (sInf_le (Set.mem_image_of_mem (Nat.cast : ℕ → WithTop ℕ) hn)).trans
      (WithTop.coe_le_coe.mpr hle)

/-- The auxiliary stopping time `τ_k(b) = inf {n ≥ k + 1 | ∑_{i = k}^n Ẑ^{n,k}_i ≥ b}` from
the proof of Lemma III.1 (`main.tex:379`). -/
def looAuxStoppingTime (p₀ : α → ℝ) (pHat : ℕ → ℕ → ℕ → Ω → α → ℝ) (X : ℕ → Ω → α)
    (k : ℕ) (b : ℝ) (ω : Ω) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | k + 1 ≤ n ∧ b ≤ looWindowSum p₀ pHat X n k ω})

/-- Unfolding lemma for `looAuxStoppingTime`. -/
lemma looAuxStoppingTime_def (p₀ : α → ℝ) (pHat : ℕ → ℕ → ℕ → Ω → α → ℝ) (X : ℕ → Ω → α)
    (k : ℕ) (b : ℝ) (ω : Ω) :
    looAuxStoppingTime p₀ pHat X k b ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) ''
        {n : ℕ | k + 1 ≤ n ∧ b ≤ looWindowSum p₀ pHat X n k ω}) := by rfl

/-- `looAuxStoppingTime p₀ pHat X k b ω ≤ N` iff there exists `n ∈ [k + 1, N]` with
`b ≤ looWindowSum p₀ pHat X n k ω`. -/
theorem looAuxStoppingTime_le_iff {p₀ : α → ℝ} {pHat : ℕ → ℕ → ℕ → Ω → α → ℝ}
    {X : ℕ → Ω → α} {k N : ℕ} {b : ℝ} {ω : Ω} :
    looAuxStoppingTime p₀ pHat X k b ω ≤ (N : WithTop ℕ) ↔
      ∃ n, k + 1 ≤ n ∧ n ≤ N ∧ b ≤ looWindowSum p₀ pHat X n k ω := by
  rw [looAuxStoppingTime_def, sInf_image_natCast_le_iff]
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨n, ⟨h1, h2⟩, h3⟩ ↦ ⟨n, h1, h3, h2⟩, fun ⟨n, h1, h3, h2⟩ ↦ ⟨n, ⟨h1, h2⟩, h3⟩⟩

/-- The leave-one-out (LOO) CuSum stopping rule
`τ̂(b) = inf {n | max_{(n - m)^+ ≤ k ≤ n - 1} ∑_{i = k}^n Ẑ^{n,k}_i ≥ b}`
(Eq. (17), `main.tex:335`). -/
def looCusumStoppingTime (p₀ : α → ℝ) (pHat : ℕ → ℕ → ℕ → Ω → α → ℝ) (X : ℕ → Ω → α)
    (m : ℕ) (b : ℝ) (ω : Ω) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) ''
    {n : ℕ | ∃ k ∈ looWindowRange m n, b ≤ looWindowSum p₀ pHat X n k ω})

/-- Unfolding lemma for `looCusumStoppingTime`. -/
lemma looCusumStoppingTime_def (p₀ : α → ℝ) (pHat : ℕ → ℕ → ℕ → Ω → α → ℝ) (X : ℕ → Ω → α)
    (m : ℕ) (b : ℝ) (ω : Ω) :
    looCusumStoppingTime p₀ pHat X m b ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) ''
        {n : ℕ | ∃ k ∈ looWindowRange m n, b ≤ looWindowSum p₀ pHat X n k ω}) := by rfl

/-- Characterization of `looCusumStoppingTime` via `looCusumStat`. -/
theorem looCusumStoppingTime_eq_sInf_looCusumStat (p₀ : α → ℝ)
    (pHat : ℕ → ℕ → ℕ → Ω → α → ℝ) (X : ℕ → Ω → α) (m : ℕ) (b : ℝ) (ω : Ω) :
    looCusumStoppingTime p₀ pHat X m b ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) ''
        {n : ℕ | (looWindowRange m n).Nonempty ∧ b ≤ looCusumStat p₀ pHat X m n ω}) := by
  rw [looCusumStoppingTime_def]
  congr 2
  ext n
  simp only [Set.mem_ofPred_eq, looCusumStat_def]
  constructor
  · rintro ⟨k, hk, hb⟩
    have hne : (looWindowRange m n).Nonempty := ⟨k, hk⟩
    refine ⟨hne, ?_⟩
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    exact hb.trans (Finset.le_sup' (fun j ↦ looWindowSum p₀ pHat X n j ω) hk)
  · rintro ⟨hne, hb⟩
    rw [dite_eq_left_of_eq_true (eq_true hne), Finset.le_sup'_iff] at hb
    exact hb

/-- Every path of `looCusumStoppingTime` is at least `1` (in fact at least `2`). -/
theorem one_le_looCusumStoppingTime (p₀ : α → ℝ) (pHat : ℕ → ℕ → ℕ → Ω → α → ℝ)
    (X : ℕ → Ω → α) (m : ℕ) (b : ℝ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ looCusumStoppingTime p₀ pHat X m b ω := by
  rw [looCusumStoppingTime_def]
  refine le_sInf ?_
  rintro _ ⟨n, ⟨k, hk, _⟩, rfl⟩
  have hbounds := bounds_of_mem_looWindowRange hk
  exact WithTop.coe_le_coe.mpr (by linarith [hbounds.2.2.1])

/-- `looCusumStoppingTime p₀ pHat X m b ω ≤ N` iff there exist `n ≤ N` and
`k ∈ looWindowRange m n` with `b ≤ looWindowSum p₀ pHat X n k ω`. -/
theorem looCusumStoppingTime_le_iff {p₀ : α → ℝ} {pHat : ℕ → ℕ → ℕ → Ω → α → ℝ}
    {X : ℕ → Ω → α} {m N : ℕ} {b : ℝ} {ω : Ω} :
    looCusumStoppingTime p₀ pHat X m b ω ≤ (N : WithTop ℕ) ↔
      ∃ n ≤ N, ∃ k ∈ looWindowRange m n, b ≤ looWindowSum p₀ pHat X n k ω := by
  rw [looCusumStoppingTime_def, sInf_image_natCast_le_iff]
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨n, hk, hn⟩ ↦ ⟨n, hn, hk⟩, fun ⟨n, hn, hk⟩ ↦ ⟨n, hk, hn⟩⟩

/-- **Structural definition of a shift-invariant window leave-one-out density estimator**
(Section II and Section III-B, lines 105–115 and 329–336 of `arXiv:2211.00223v2`):
for every window `[k, k + L]` and hold-out position `r ∈ Fin (L + 1)`, `pHat (k + L) k (k + r) ω x`
is given by a jointly measurable functional `Φ L r` of the window observations
`(X_{k + j}(ω))_{j : Fin (L + 1)}` that does not depend on the held-out coordinate `r`. -/
def IsWindowLOOEstimator [MeasurableSpace α] (X : ℕ → Ω → α)
    (pHat : ℕ → ℕ → ℕ → Ω → α → ℝ) : Prop :=
  ∃ Φ : (L : ℕ) → Fin (L + 1) → (Fin (L + 1) → α) → α → ℝ,
    (∀ L r, Measurable (Function.uncurry (Φ L r))) ∧
    (∀ L (r : Fin (L + 1)) (u v : Fin (L + 1) → α),
      (∀ j ≠ r, u j = v j) → Φ L r u = Φ L r v) ∧
    (∀ k L (r : Fin (L + 1)) ω x,
      pHat (k + L) k (k + r.1) ω x = Φ L r (fun j ↦ X (k + j.1) ω) x)

/-- Unfolding lemma for `IsWindowLOOEstimator`. -/
lemma isWindowLOOEstimator_def [MeasurableSpace α] (X : ℕ → Ω → α)
    (pHat : ℕ → ℕ → ℕ → Ω → α → ℝ) :
    IsWindowLOOEstimator X pHat =
      (∃ Φ : (L : ℕ) → Fin (L + 1) → (Fin (L + 1) → α) → α → ℝ,
        (∀ L r, Measurable (Function.uncurry (Φ L r))) ∧
        (∀ L (r : Fin (L + 1)) (u v : Fin (L + 1) → α),
          (∀ j ≠ r, u j = v j) → Φ L r u = Φ L r v) ∧
        (∀ k L (r : Fin (L + 1)) ω x,
          pHat (k + L) k (k + r.1) ω x = Φ L r (fun j ↦ X (k + j.1) ω) x)) := by rfl

/-- The paper's leave-one-out kernel density estimator `looKDE K h` applied to an observation
sequence `X : ℕ → Ω → ℝ` satisfies `IsWindowLOOEstimator` for any measurable kernel `K : ℝ → ℝ`
and bandwidth `h : ℝ`. -/
theorem isWindowLOOEstimator_looKDE {K : ℝ → ℝ} (hK : Measurable K) (h : ℝ) (X : ℕ → Ω → ℝ) :
    IsWindowLOOEstimator X (fun n k i ω y ↦ looKDE K h n k i (fun j ↦ X j ω) y) := by
  rw [isWindowLOOEstimator_def]
  let Φ : (L : ℕ) → Fin (L + 1) → (Fin (L + 1) → ℝ) → ℝ → ℝ :=
    fun L r u x ↦ ((L : ℝ) * h)⁻¹ * ∑ j ∈ Finset.univ.erase r, K ((x - u j) / h)
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro L r
    have hsum : Measurable fun p : (Fin (L + 1) → ℝ) × ℝ ↦
        ∑ j ∈ Finset.univ.erase r, K ((p.2 - p.1 j) / h) := by
      refine Finset.measurable_sum _ fun j _ ↦ ?_
      have hsub : Measurable fun p : (Fin (L + 1) → ℝ) × ℝ ↦ p.2 - p.1 j :=
        measurable_snd.sub ((measurable_pi_apply j).comp measurable_fst)
      exact hK.comp (hsub.div_const h)
    exact measurable_const.mul hsum
  · intro L r u v huv
    ext x
    dsimp [Φ]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [huv j (Finset.ne_of_mem_erase hj)]
  · intro k L r ω x
    rw [looKDE_def]
    dsimp [Φ]
    have hsub : k + L - k = L := Nat.add_sub_cancel_left k L
    rw [hsub]
    congr 1
    refine Finset.sum_bij (fun j _ ↦ ⟨j - k, by
      have := Finset.mem_Icc.mp (Finset.mem_of_mem_erase ‹_›); omega⟩) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_erase, Finset.mem_Icc] at hj
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      have h1 : j - k = r.1 := congr_arg Fin.val heq
      exact hj.1 (by omega)
    · intro j₁ hj₁ j₂ hj₂ h
      rw [Finset.mem_erase, Finset.mem_Icc] at hj₁ hj₂
      have h1 : j₁ - k = j₂ - k := congr_arg Fin.val h
      omega
    · intro j hj
      rw [Finset.mem_erase] at hj
      refine ⟨k + j.1, Finset.mem_erase.mpr ⟨?_, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
      · intro heq; exact hj.1 (Fin.ext (by omega))
      · ext; exact Nat.add_sub_cancel_left k j.1
    · intro j hj
      rw [Finset.mem_erase, Finset.mem_Icc] at hj
      rw [Nat.add_sub_cancel' hj.2.1]

/-- For a window LOO estimator `pHat`, `looWindowSum p₀ pHat X n k` is measurable with respect to
the `σ`-algebra `⨆ j ∈ Finset.Icc k n, σ(X j)`. -/
theorem measurable_looWindowSum_window [MeasurableSpace α]
    {p₀ : α → ℝ} (hp₀ : Measurable p₀) {X : ℕ → Ω → α}
    {pHat : ℕ → ℕ → ℕ → Ω → α → ℝ} (hwin : IsWindowLOOEstimator X pHat)
    {k n : ℕ} (hkn : k ≤ n) :
    Measurable[⨆ j ∈ Finset.Icc k n, MeasurableSpace.comap (X j) inferInstance]
      (looWindowSum p₀ pHat X n k) := by
  rw [isWindowLOOEstimator_def] at hwin
  rcases hwin with ⟨Φ, hΦ_meas, _, hΦ_eq⟩
  let mW : MeasurableSpace Ω := ⨆ j ∈ Finset.Icc k n, MeasurableSpace.comap (X j) inferInstance
  have hXj_meas (j : ℕ) (hj : j ∈ Finset.Icc k n) : Measurable[mW] (X j) :=
    measurable_iff_comap_le.mpr (le_biSup (fun t ↦ MeasurableSpace.comap (X t) inferInstance) hj)
  let L := n - k
  have hn_eq : k + L = n := Nat.add_sub_cancel' hkn
  have hvec : Measurable[mW] (fun ω (j : Fin (L + 1)) ↦ X (k + j.1) ω) :=
    Measurable.of_eval fun j ↦ hXj_meas (k + j.1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  change Measurable[mW] (fun ω ↦ ∑ i ∈ Finset.Icc k n, looLLR p₀ pHat X n k i ω)
  refine Finset.measurable_sum (Finset.Icc k n) fun i hi ↦ ?_
  have hi_bounds := Finset.mem_Icc.mp hi
  let r : Fin (L + 1) := ⟨i - k, by omega⟩
  have hi_eq : k + r.1 = i := Nat.add_sub_cancel' hi_bounds.1
  have hfun : looLLR p₀ pHat X n k i =
      fun ω ↦ Real.log (Φ L r (fun j ↦ X (k + j.1) ω) (X i ω) / p₀ (X i ω)) := by
    funext ω
    rw [looLLR_def, ← hn_eq, ← hi_eq, hΦ_eq k L r ω (X (k + r.1) ω)]
  rw [hfun]
  have hXi : Measurable[mW] (X i) := hXj_meas i hi
  have hnum : Measurable[mW] (fun ω ↦ Φ L r (fun j ↦ X (k + j.1) ω) (X i ω)) :=
    (hΦ_meas L r).comp (hvec.prodMk hXi)
  exact Real.measurable_log.comp (hnum.div (hp₀.comp hXi))

/-- For a window LOO estimator `pHat`, `looWindowSum p₀ pHat X n k` (`1 ≤ k ≤ n`) is measurable
with respect to `obsFiltration X hX n`. -/
theorem measurable_looWindowSum_obsFiltration {m0 : MeasurableSpace Ω} [MeasurableSpace α]
    {p₀ : α → ℝ} (hp₀ : Measurable p₀) {X : ℕ → Ω → α} (hX : ∀ i, Measurable (X i))
    {pHat : ℕ → ℕ → ℕ → Ω → α → ℝ} (hwin : IsWindowLOOEstimator X pHat)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Measurable[obsFiltration X hX n] (looWindowSum p₀ pHat X n k) := by
  have hle : (⨆ j ∈ Finset.Icc k n, MeasurableSpace.comap (X j) inferInstance) ≤
      obsFiltration X hX n := by
    rw [obsFiltration_apply]
    exact biSup_mono fun j hj ↦
      Finset.mem_Icc.mpr ⟨hk.trans (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2⟩
  exact (measurable_looWindowSum_window hp₀ hwin hkn).mono hle le_rfl

/-- **Stopping-time property of the LOO-CuSum rule**: for any window LOO estimator `pHat` and
measurable `p₀`, `looCusumStoppingTime p₀ pHat X m b` is a stopping time with respect to
`obsFiltration X hX`. -/
theorem isStoppingTime_looCusumStoppingTime {m0 : MeasurableSpace Ω} [MeasurableSpace α]
    {p₀ : α → ℝ} (hp₀ : Measurable p₀) {X : ℕ → Ω → α} (hX : ∀ i, Measurable (X i))
    {pHat : ℕ → ℕ → ℕ → Ω → α → ℝ} (hwin : IsWindowLOOEstimator X pHat) (m : ℕ) (b : ℝ) :
    IsStoppingTime (obsFiltration X hX) (looCusumStoppingTime p₀ pHat X m b) := by
  intro N
  have hset :
      {ω | looCusumStoppingTime p₀ pHat X m b ω ≤ WithTop.some N} =
        ⋃ n ∈ Finset.range (N + 1), ⋃ k ∈ looWindowRange m n,
          {ω | b ≤ looWindowSum p₀ pHat X n k ω} := by
    ext ω
    change looCusumStoppingTime p₀ pHat X m b ω ≤ (N : WithTop ℕ) ↔ _
    simp only [looCusumStoppingTime_le_iff, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun ⟨n, hn, k, hk, hb⟩ ↦ ⟨n, Nat.lt_succ_of_le hn, k, hk, hb⟩,
      fun ⟨n, hn, k, hk, hb⟩ ↦ ⟨n, Nat.lt_succ_iff.mp hn, k, hk, hb⟩⟩
  rw [hset]
  refine Finset.measurableSet_biUnion (Finset.range (N + 1)) fun n hn ↦ ?_
  refine Finset.measurableSet_biUnion (looWindowRange m n) fun k hk ↦ ?_
  have hb := bounds_of_mem_looWindowRange hk
  have hn_le : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hmeas_n : Measurable[obsFiltration X hX n] (looWindowSum p₀ pHat X n k) :=
    measurable_looWindowSum_obsFiltration hp₀ hX hwin hb.1 hb.2.1.le
  exact (obsFiltration X hX).mono hn_le _ (hmeas_n measurableSet_Ici)

/-- Window size design condition Eq. (18) (`main.tex:338–342` of `arXiv:2211.00223v2`):
for `f > 1` and `I > 0`, `m_α / |log α|` eventually exceeds `f * I⁻¹` and
`log m_α / |log α| → 0` as `α → 0^+`. -/
def IsValidWindowSchedule (m : ℝ → ℕ) (f I : ℝ) : Prop :=
  1 < f ∧ 0 < I ∧
    (∃ c > f * I⁻¹, ∀ᶠ α in 𝓝[>] (0 : ℝ), c ≤ (m α : ℝ) / |Real.log α|) ∧
    Tendsto (fun α : ℝ ↦ Real.log (m α : ℝ) / |Real.log α|) (𝓝[>] (0 : ℝ)) (𝓝 0)

/-- Unfolding lemma for `IsValidWindowSchedule`. -/
lemma isValidWindowSchedule_def (m : ℝ → ℕ) (f I : ℝ) :
    IsValidWindowSchedule m f I =
      (1 < f ∧ 0 < I ∧
        (∃ c > f * I⁻¹, ∀ᶠ α in 𝓝[>] (0 : ℝ), c ≤ (m α : ℝ) / |Real.log α|) ∧
        Tendsto (fun α : ℝ ↦ Real.log (m α : ℝ) / |Real.log α|) (𝓝[>] (0 : ℝ)) (𝓝 0)) := by rfl

/-- The LOO-CuSum threshold rule `b_α = |log α| + log(8 * m_α)`
(Eq. (19), `main.tex:358–360`). -/
def looThreshold (α : ℝ) (m : ℕ) : ℝ :=
  |Real.log α| + Real.log (8 * (m : ℝ))

/-- Unfolding lemma for `looThreshold`. -/
lemma looThreshold_def (α : ℝ) (m : ℕ) :
    looThreshold α m = |Real.log α| + Real.log (8 * (m : ℝ)) := by rfl

/-- For `0 < α ≤ 1` and `1 ≤ m`, `exp(looThreshold α m) / (8 * m) = α⁻¹`. -/
theorem exp_looThreshold_div_eight_mul {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (looThreshold α m) / (8 * (m : ℝ)) = α⁻¹ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h8m_pos : (0 : ℝ) < 8 * (m : ℝ) := by positivity
  have hlog_nonpos : Real.log α ≤ 0 := Real.log_nonpos hα_pos.le hα_le
  rw [looThreshold_def, abs_of_nonpos hlog_nonpos, Real.exp_add, Real.exp_neg,
    Real.exp_log hα_pos, Real.exp_log h8m_pos]
  field_simp [h8m_pos.ne']

/-- **Remark after Lemma III.1** (`main.tex:367–369` of `arXiv:2211.00223v2`): if `m_α` satisfies
Eq. (18) (`main.tex:338`), then `b_α / |log α| → 1` as `α → 0^+` (i.e.
`b_α = |log α| (1 + o(1))`). -/
theorem tendsto_looThreshold_div_abs_log {m : ℝ → ℕ} {f I : ℝ}
    (hm : IsValidWindowSchedule m f I) :
    Tendsto (fun α : ℝ ↦ looThreshold α (m α) / |Real.log α|) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  rw [isValidWindowSchedule_def] at hm
  rcases hm with ⟨hf, hI, ⟨c, hc_gt, hc_ev⟩, hlog_lim⟩
  have hc_pos : 0 < c := (mul_pos (zero_lt_one.trans hf) (inv_pos.mpr hI)).trans hc_gt
  have hlog_atTop : Tendsto (fun α : ℝ ↦ |Real.log α|) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hlog8_lim : Tendsto (fun α : ℝ ↦ Real.log 8 / |Real.log α|) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_atTop
  have htarget : Tendsto
      (fun α : ℝ ↦ 1 + Real.log 8 / |Real.log α| + Real.log (m α : ℝ) / |Real.log α|)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)).add hlog8_lim).add hlog_lim
  refine htarget.congr' ?_
  filter_upwards [hc_ev, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α hα_c hα_Ioo
  have hα_pos : 0 < α := hα_Ioo.1
  have hα_lt_one : α < 1 := hα_Ioo.2.trans (by norm_num)
  have hlog_neg : Real.log α < 0 := Real.log_neg hα_pos hα_lt_one
  have habs_pos : 0 < |Real.log α| := abs_pos.mpr hlog_neg.ne
  have hm_pos : 0 < (m α : ℝ) :=
    (mul_pos hc_pos habs_pos).trans_le ((le_div_iff₀ habs_pos).mp hα_c)
  rw [looThreshold_def, Real.log_mul (by norm_num) hm_pos.ne']
  field_simp [habs_pos.ne']
  ring

end LooCusumDefinitions

/-! ### Single-Sample Ratio Expectation, Tartakovsky's ARL Bound, and Lemma III.1 -/

section LemmaFalseAlarm

variable {Ω α : Type*}

private lemma measureReal_biUnion_finset_le' [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} (s : Finset ι) (A : ι → Set Ω) :
    μ.real (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, μ.real (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hU : (⋃ i ∈ insert a s, A i) = A a ∪ ⋃ i ∈ s, A i := by ext x; simp
    rw [hU, Finset.sum_insert ha]
    have hunion := measureReal_union_le (A a) (⋃ i ∈ s, A i) (μ := μ)
    linarith

private lemma lintegral_finset_sum_eq [MeasurableSpace Ω] (μ : Measure Ω) {ι : Type*}
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫⁻ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Measurable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Measurable (f i) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left hfa, ih hfs]

/-- **Single-sample leave-one-out likelihood ratio identity** (lines 390–392 of
`arXiv:2211.00223v2`): under `P_inf`, if `X_i` has probability density `p₀` with respect to `μ`,
`p̂^{n,k}_{-i}(ω, x) = Φ(Y(ω), x)` where `Y` is independent of `X_i`, and `Φ(y, ·)` integrates to
`1` over `densitySupport p₀` with respect to `μ`, then
`𝔼_∞[exp(Ẑ^{n,k}_i)] = 𝔼_∞[p̂^{n,k}_{-i}(X_i) / p₀(X_i)] = 1`. -/
theorem integral_exp_looLLR_eq_one [MeasurableSpace Ω] [MeasurableSpace α]
    {Γ : Type*} [MeasurableSpace Γ] {P_inf : Measure Ω} [IsProbabilityMeasure P_inf]
    {μ : Measure α} {Y : Ω → Γ} {X_i : Ω → α}
    (hY : Measurable Y) (hX : Measurable X_i) (hindep : IndepFun Y X_i P_inf)
    {p₀ : α → ℝ} (hp₀ : IsDensityWithRespectTo μ p₀)
    (hX_law : P_inf.map X_i = μ.withDensity fun x ↦ ENNReal.ofReal (p₀ x))
    {Φ : Γ → α → ℝ} (hΦ_meas : Measurable (Function.uncurry Φ))
    (hΦ_int_one : ∀ y, ∫ x in densitySupport p₀, Φ y x ∂μ = 1)
    (hint : Integrable (fun ω ↦ Φ (Y ω) (X_i ω) / p₀ (X_i ω)) P_inf) :
    ∫ ω, (Φ (Y ω) (X_i ω) / p₀ (X_i ω)) ∂P_inf = 1 := by
  let g : Γ × α → ℝ := fun z ↦ Φ z.1 z.2 / p₀ z.2
  have hg_meas : StronglyMeasurable g :=
    (hΦ_meas.div (hp₀.measurable.comp measurable_snd)).stronglyMeasurable
  rw [integral_comp_indepFun_withDensity hY hX hindep hp₀.measurable hp₀.nonneg
    hX_law hg_meas hint]
  have hinner (ω : Ω) : ∫ x, p₀ x * g (Y ω, x) ∂μ = 1 := by
    have hcongr : (fun x ↦ p₀ x * (Φ (Y ω) x / p₀ x)) =
        (densitySupport p₀).indicator (fun x ↦ Φ (Y ω) x) := by
      ext x
      by_cases hx : 0 < p₀ x
      · rw [Set.indicator_of_mem (mem_densitySupport_iff.mpr hx), mul_div_cancel₀ _ hx.ne']
      · have hx0 : p₀ x = 0 := le_antisymm (not_lt.mp hx) (hp₀.nonneg x)
        rw [Set.indicator_of_notMem (mt mem_densitySupport_iff.mp hx), hx0, zero_mul]
    dsimp only [g]
    rw [hcongr, integral_indicator (measurableSet_densitySupport hp₀.measurable), hΦ_int_one (Y ω)]
  simp [hinner]

/-- **Window false-alarm event inclusion** (lines 374–375 of `arXiv:2211.00223v2`):
any false alarm of `looCusumStoppingTime p₀ pHat X m b` in `[ν, ν + m)` implies that for some
`k ∈ Ico (max 1 (ν - m)) (ν + m)`, the auxiliary stopping time satisfies `τ_k(b) ≤ k + m`. -/
theorem looCusumStoppingTime_mem_Ico_subset_biUnion_looAuxStoppingTime
    (p₀ : α → ℝ) (pHat : ℕ → ℕ → ℕ → Ω → α → ℝ) (X : ℕ → Ω → α) (ν m : ℕ) (b : ℝ) :
    {ω : Ω | (ν : WithTop ℕ) ≤ looCusumStoppingTime p₀ pHat X m b ω ∧
        looCusumStoppingTime p₀ pHat X m b ω < ((ν + m : ℕ) : WithTop ℕ)} ⊆
      ⋃ k ∈ Finset.Ico (max 1 (ν - m)) (ν + m),
        {ω : Ω | looAuxStoppingTime p₀ pHat X k b ω ≤ ((k + m : ℕ) : WithTop ℕ)} := by
  intro ω ⟨hge, hlt⟩
  have hlt' := hlt
  rw [looCusumStoppingTime_def, sInf_lt_iff] at hlt'
  rcases hlt' with ⟨_, ⟨n, ⟨k, hk_range, hb⟩, rfl⟩, hn_lt⟩
  have hτ_le_n : looCusumStoppingTime p₀ pHat X m b ω ≤ (n : WithTop ℕ) :=
    sInf_le (Set.mem_image_of_mem (Nat.cast : ℕ → WithTop ℕ) ⟨k, hk_range, hb⟩)
  have hν_le_n : ν ≤ n := WithTop.coe_le_coe.mp (hge.trans hτ_le_n)
  have hn_lt_νm : n < ν + m := WithTop.coe_lt_coe.mp hn_lt
  have hk_bounds := bounds_of_mem_looWindowRange hk_range
  rw [Set.mem_iUnion₂]
  refine ⟨k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  exact looAuxStoppingTime_le_iff.mpr ⟨n, by omega, hk_bounds.2.2.2, hb⟩

private lemma measureReal_looWindowSum_ge_le [MeasurableSpace Ω] [MeasurableSpace α]
    {P_inf : Measure Ω} {μ : Measure α}
    {p₀ : α → ℝ} (hp₀ : IsDensityWithRespectTo μ p₀)
    {X : ℕ → Ω → α} (hX : ∀ i, Measurable (X i))
    (hinf_law : ∀ i, 1 ≤ i → P_inf.map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p₀ x))
    {pHat : ℕ → ℕ → ℕ → Ω → α → ℝ} (hwin : IsWindowLOOEstimator X pHat)
    (hpHat_pos : ∀ n k i ω x, 1 ≤ k → k ≤ i → i ≤ n → 0 < p₀ x → 0 < pHat n k i ω x)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (b : ℝ)
    (hprod : ∫⁻ ω, (∏ i ∈ Finset.Icc k n,
      ENNReal.ofReal (pHat n k i ω (X i ω) / p₀ (X i ω))) ∂P_inf ≤ 1) :
    P_inf.real {ω | b ≤ looWindowSum p₀ pHat X n k ω} ≤ Real.exp (-b) := by
  have hsum_meas : Measurable (looWindowSum p₀ pHat X n k) :=
    (measurable_looWindowSum_obsFiltration hp₀.measurable hX hwin hk hkn).mono
      ((obsFiltration X hX).le n) le_rfl
  have hae_pos : ∀ᵐ ω ∂P_inf, ∀ i ∈ Finset.Icc k n, 0 < p₀ (X i ω) := by
    refine (ae_ball_iff (Finset.countable_toSet (Finset.Icc k n))).mpr fun i hi ↦ ?_
    have hi1 : 1 ≤ i := hk.trans (Finset.mem_Icc.mp hi).1
    have hmap : ∀ᵐ x ∂(P_inf.map (X i)), 0 < p₀ x := by
      rw [hinf_law i hi1]
      exact hp₀.ae_mem_densitySupport.mono fun x hx ↦ mem_densitySupport_iff.mp hx
    exact ae_of_ae_map (hX i).aemeasurable hmap
  have hprod_ae :
      (fun ω ↦ ENNReal.ofReal (Real.exp (looWindowSum p₀ pHat X n k ω))) =ᵐ[P_inf]
        fun ω ↦ ∏ i ∈ Finset.Icc k n, ENNReal.ofReal (pHat n k i ω (X i ω) / p₀ (X i ω)) := by
    filter_upwards [hae_pos] with ω hω
    rw [looWindowSum_def, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_Icc.mp hi
    have hp0_pos : 0 < p₀ (X i ω) := hω i hi
    rw [looLLR_def, Real.exp_log (div_pos (hpHat_pos n k i ω (X i ω) hk hi'.1 hi'.2 hp0_pos)
      hp0_pos)]
  have hmarkov :
      ENNReal.ofReal (Real.exp b) * P_inf {ω | b ≤ looWindowSum p₀ pHat X n k ω} ≤ 1 := by
    have hset_eq :
        {ω | b ≤ looWindowSum p₀ pHat X n k ω} =
          {ω | ENNReal.ofReal (Real.exp b) ≤
            ENNReal.ofReal (Real.exp (looWindowSum p₀ pHat X n k ω))} := by
      ext ω
      simp only [Set.mem_ofPred_eq,
        ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp]
    rw [hset_eq]
    calc ENNReal.ofReal (Real.exp b) *
            P_inf {ω | ENNReal.ofReal (Real.exp b) ≤
              ENNReal.ofReal (Real.exp (looWindowSum p₀ pHat X n k ω))}
        ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (looWindowSum p₀ pHat X n k ω)) ∂P_inf :=
          mul_meas_ge_le_lintegral₀
            (Real.measurable_exp.comp hsum_meas).ennreal_ofReal.aemeasurable
            (ENNReal.ofReal (Real.exp b))
      _ = ∫⁻ ω, (∏ i ∈ Finset.Icc k n,
            ENNReal.ofReal (pHat n k i ω (X i ω) / p₀ (X i ω))) ∂P_inf :=
          lintegral_congr_ae hprod_ae
      _ ≤ 1 := hprod
  have hreal := ENNReal.toReal_mono ENNReal.one_ne_top hmarkov
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos b).le, ENNReal.toReal_one] at hreal
  rw [Measure.real_def, Real.exp_neg, ← one_div]
  exact (le_div_iff₀' (Real.exp_pos b)).mpr hreal

/-- **Auxiliary stopping-time tail bound from the window likelihood-ratio product condition**:
if every window `[k, n]` with `k + 1 ≤ n ≤ k + m` satisfies the e-variable product bound
`∫⁻ ω, ∏ i ∈ Icc k n, ENNReal.ofReal (p̂^{n,k}_{-i}(X_i) / p₀(X_i)) ∂P_inf ≤ 1`, then
`P_inf.real {ω | looAuxStoppingTime p₀ pHat X k b ω ≤ k + m} ≤ m * exp (-b)`. -/
theorem measureReal_looAuxStoppingTime_le_of_lintegral_prod_le_one [MeasurableSpace Ω]
    [MeasurableSpace α] {P_inf : Measure Ω} [IsProbabilityMeasure P_inf] {μ : Measure α}
    {p₀ : α → ℝ} (hp₀ : IsDensityWithRespectTo μ p₀)
    {X : ℕ → Ω → α} (hX : ∀ i, Measurable (X i))
    (hinf_law : ∀ i, 1 ≤ i → P_inf.map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p₀ x))
    {pHat : ℕ → ℕ → ℕ → Ω → α → ℝ} (hwin : IsWindowLOOEstimator X pHat)
    (hpHat_pos : ∀ n k i ω x, 1 ≤ k → k ≤ i → i ≤ n → 0 < p₀ x → 0 < pHat n k i ω x)
    {k m : ℕ} (hk : 1 ≤ k) (b : ℝ)
    (hprod : ∀ n ∈ Finset.Icc (k + 1) (k + m),
      ∫⁻ ω, (∏ i ∈ Finset.Icc k n,
        ENNReal.ofReal (pHat n k i ω (X i ω) / p₀ (X i ω))) ∂P_inf ≤ 1) :
    P_inf.real {ω | looAuxStoppingTime p₀ pHat X k b ω ≤ ((k + m : ℕ) : WithTop ℕ)} ≤
      (m : ℝ) * Real.exp (-b) := by
  have hsub :
      {ω | looAuxStoppingTime p₀ pHat X k b ω ≤ ((k + m : ℕ) : WithTop ℕ)} ⊆
        ⋃ n ∈ Finset.Icc (k + 1) (k + m), {ω | b ≤ looWindowSum p₀ pHat X n k ω} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, looAuxStoppingTime_le_iff] at hω
    rcases hω with ⟨n, h1, h2, hb⟩
    exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_Icc.mpr ⟨h1, h2⟩, hb⟩
  calc P_inf.real {ω | looAuxStoppingTime p₀ pHat X k b ω ≤ ((k + m : ℕ) : WithTop ℕ)}
      ≤ P_inf.real (⋃ n ∈ Finset.Icc (k + 1) (k + m),
          {ω | b ≤ looWindowSum p₀ pHat X n k ω}) :=
        measureReal_mono hsub (measure_ne_top P_inf _)
    _ ≤ ∑ n ∈ Finset.Icc (k + 1) (k + m), P_inf.real {ω | b ≤ looWindowSum p₀ pHat X n k ω} :=
        measureReal_biUnion_finset_le' _ _
    _ ≤ ∑ _ ∈ Finset.Icc (k + 1) (k + m), Real.exp (-b) :=
        Finset.sum_le_sum fun n hn ↦ measureReal_looWindowSum_ge_le hp₀ hX hinf_law hwin
          hpHat_pos hk (by have := (Finset.mem_Icc.mp hn).1; omega) b (hprod n hn)
    _ = ((Finset.Icc (k + 1) (k + m)).card : ℝ) * Real.exp (-b) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (m : ℝ) * Real.exp (-b) := by
        rw [Nat.card_Icc]; congr 1; exact_mod_cast (by omega : k + m + 1 - (k + 1) = m)

/-- **Window false-alarm probability upper bound** (line 394 of `arXiv:2211.00223v2`). -/
theorem measureReal_looCusumStoppingTime_window_le [MeasurableSpace Ω] {P_inf : Measure Ω}
    [IsFiniteMeasure P_inf] (p₀ : α → ℝ) (pHat : ℕ → ℕ → ℕ → Ω → α → ℝ) (X : ℕ → Ω → α)
    (ν m : ℕ) (b : ℝ)
    (haux : ∀ k ∈ Finset.Ico (max 1 (ν - m)) (ν + m),
      P_inf.real {ω | looAuxStoppingTime p₀ pHat X k b ω ≤ ((k + m : ℕ) : WithTop ℕ)} ≤
        (m : ℝ) * Real.exp (-b)) :
    P_inf.real {ω | (ν : WithTop ℕ) ≤ looCusumStoppingTime p₀ pHat X m b ω ∧
        looCusumStoppingTime p₀ pHat X m b ω < ((ν + m : ℕ) : WithTop ℕ)} ≤
      2 * (m : ℝ) ^ 2 * Real.exp (-b) := by
  have hsub := looCusumStoppingTime_mem_Ico_subset_biUnion_looAuxStoppingTime p₀ pHat X ν m b
  have hcard : ((Finset.Ico (max 1 (ν - m)) (ν + m)).card : ℝ) ≤ 2 * (m : ℝ) := by
    rw [Nat.card_Ico]
    exact_mod_cast (by omega : (ν + m) - max 1 (ν - m) ≤ 2 * m)
  calc P_inf.real {ω | (ν : WithTop ℕ) ≤ looCusumStoppingTime p₀ pHat X m b ω ∧
          looCusumStoppingTime p₀ pHat X m b ω < ((ν + m : ℕ) : WithTop ℕ)}
      ≤ P_inf.real (⋃ k ∈ Finset.Ico (max 1 (ν - m)) (ν + m),
          {ω | looAuxStoppingTime p₀ pHat X k b ω ≤ ((k + m : ℕ) : WithTop ℕ)}) :=
        measureReal_mono hsub (measure_ne_top P_inf _)
    _ ≤ ∑ k ∈ Finset.Ico (max 1 (ν - m)) (ν + m),
          P_inf.real {ω | looAuxStoppingTime p₀ pHat X k b ω ≤ ((k + m : ℕ) : WithTop ℕ)} :=
        measureReal_biUnion_finset_le' _ _
    _ ≤ ∑ _ ∈ Finset.Ico (max 1 (ν - m)) (ν + m), ((m : ℝ) * Real.exp (-b)) :=
        Finset.sum_le_sum haux
    _ = ((Finset.Ico (max 1 (ν - m)) (ν + m)).card : ℝ) * ((m : ℝ) * Real.exp (-b)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (m : ℝ)) * ((m : ℝ) * Real.exp (-b)) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
    _ = 2 * (m : ℝ) ^ 2 * Real.exp (-b) := by ring

private lemma sum_Icc_indicator_le_toENNReal {m : ℕ} (hm : 1 ≤ m) (M : ℕ) (t : WithTop ℕ) :
    ∑ r ∈ Finset.Icc 1 M,
      {s : WithTop ℕ | ((r * m + 1 : ℕ) : WithTop ℕ) ≤ s}.indicator
        (fun _ ↦ (m : ℝ≥0∞)) t ≤
      ENat.toENNReal t := by
  classical
  cases t with
  | top => exact le_top
  | coe k =>
    have hm_pos : 0 < m := hm
    have hfilter_sub :
        (Finset.Icc 1 M).filter (fun r ↦ r * m + 1 ≤ k) ⊆ Finset.Icc 1 ((k - 1) / m) := by
      intro r hr
      rw [Finset.mem_filter, Finset.mem_Icc] at hr
      rw [Finset.mem_Icc]
      exact ⟨hr.1.1, (Nat.le_div_iff_mul_le hm_pos).mpr (by omega)⟩
    have hcard_Icc : (Finset.Icc 1 ((k - 1) / m)).card = (k - 1) / m := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
    have hcard_le :
        ((Finset.Icc 1 M).filter (fun r ↦ r * m + 1 ≤ k)).card * m ≤ k := by
      calc ((Finset.Icc 1 M).filter (fun r ↦ r * m + 1 ≤ k)).card * m
          ≤ (Finset.Icc 1 ((k - 1) / m)).card * m :=
            Nat.mul_le_mul_right m (Finset.card_le_card hfilter_sub)
        _ = ((k - 1) / m) * m := by rw [hcard_Icc]
        _ ≤ k - 1 := Nat.div_mul_le_self (k - 1) m
        _ ≤ k := Nat.sub_le k 1
    have hsum_eq :
        ∑ r ∈ Finset.Icc 1 M,
          {s : WithTop ℕ | ((r * m + 1 : ℕ) : WithTop ℕ) ≤ s}.indicator
            (fun _ ↦ (m : ℝ≥0∞)) (k : WithTop ℕ) =
          ((((Finset.Icc 1 M).filter (fun r ↦ r * m + 1 ≤ k)).card * m : ℕ) : ℝ≥0∞) := by
      rw [Finset.card_filter, Nat.cast_mul, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases h : r * m + 1 ≤ k
      · have hcoe : ((r * m + 1 : ℕ) : WithTop ℕ) ≤ (k : WithTop ℕ) :=
          WithTop.coe_le_coe.mpr h
        rw [Set.indicator_of_mem hcoe]
        simp [h]
      · have hcoe : ¬ (((r * m + 1 : ℕ) : WithTop ℕ) ≤ (k : WithTop ℕ)) :=
          fun hc ↦ h (WithTop.coe_le_coe.mp hc)
        rw [Set.indicator_of_notMem hcoe]
        simp [h]
    exact hsum_eq.le.trans (Nat.cast_le.mpr hcard_le)

private lemma prefix_lt_subset_biUnion_blocks {τ : Ω → WithTop ℕ}
    (hτ1 : ∀ ω, (1 : WithTop ℕ) ≤ τ ω) {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    {ω : Ω | τ ω < ((r * m + 1 : ℕ) : WithTop ℕ)} ⊆
      ⋃ j ∈ Finset.range r,
        {ω : Ω | ((j * m + 1 : ℕ) : WithTop ℕ) ≤ τ ω ∧
          τ ω < (((j + 1) * m + 1 : ℕ) : WithTop ℕ)} := by
  intro ω hlt
  have hne_top : τ ω ≠ ⊤ := ne_top_of_lt hlt
  have h1 := hτ1 ω
  lift τ ω to ℕ using hne_top with k hk
  have hk1 : 1 ≤ k := WithTop.coe_le_coe.mp (hk ▸ h1)
  have hk_lt : k < r * m + 1 := WithTop.coe_lt_coe.mp (hk ▸ hlt)
  have hm_pos : 0 < m := hm
  let j := (k - 1) / m
  have hj_lt : j < r := (Nat.div_lt_iff_lt_mul hm_pos).mpr (by omega)
  have hj_low : j * m + 1 ≤ k := by
    have : j * m ≤ k - 1 := Nat.div_mul_le_self (k - 1) m
    omega
  have hj_high : k < (j + 1) * m + 1 := by
    have hdiv : k - 1 < (j + 1) * m := by
      calc k - 1 < (k - 1) / m * m + m := Nat.lt_div_mul_add hm_pos
        _ = (j + 1) * m := by dsimp [j]; ring
    omega
  rw [Set.mem_iUnion₂]
  refine ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
  rw [Set.mem_ofPred_eq, ← hk]
  exact ⟨WithTop.coe_le_coe.mpr hj_low, WithTop.coe_lt_coe.mpr hj_high⟩

/-- **Tartakovsky's block-window ARL lower bound** ([21, Lemma 2.2(ii)], lines 395–396 of
`arXiv:2211.00223v2`), proved unconditionally under standard Lean axioms. -/
theorem tartakovsky_block_arl_lower_bound [MeasurableSpace Ω] {P_inf : Measure Ω}
    [IsProbabilityMeasure P_inf] {τ : Ω → WithTop ℕ} (hτ_meas : Measurable τ)
    (hτ1 : ∀ ω, (1 : WithTop ℕ) ≤ τ ω) {m : ℕ} (hm : 1 ≤ m) {q : ℝ}
    (hq_pos : 0 < q) (hq_half : q ≤ 1 / 2)
    (hblock : ∀ ν : ℕ, 1 ≤ ν →
      P_inf.real {ω | (ν : WithTop ℕ) ≤ τ ω ∧ τ ω < ((ν + m : ℕ) : WithTop ℕ)} ≤ q) :
    ENNReal.ofReal ((m : ℝ) / (4 * q)) ≤ preChangeARL P_inf τ := by
  let M : ℕ := ⌊q⁻¹⌋₊
  have hy_ge_two : (2 : ℝ) ≤ q⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hq_pos]
    linarith
  have hM_ge_two : 2 ≤ M := Nat.le_floor hy_ge_two
  have hM_le_y : (M : ℝ) ≤ q⁻¹ := Nat.floor_le (inv_pos.mpr hq_pos).le
  have hy_lt_M1 : q⁻¹ < (M : ℝ) + 1 := Nat.lt_floor_add_one q⁻¹
  have htail (r : ℕ) :
      1 - (r : ℝ) * q ≤ P_inf.real {ω | ((r * m + 1 : ℕ) : WithTop ℕ) ≤ τ ω} := by
    have hlt_le : P_inf.real {ω | τ ω < ((r * m + 1 : ℕ) : WithTop ℕ)} ≤ (r : ℝ) * q := by
      calc P_inf.real {ω | τ ω < ((r * m + 1 : ℕ) : WithTop ℕ)}
          ≤ P_inf.real (⋃ j ∈ Finset.range r,
              {ω | ((j * m + 1 : ℕ) : WithTop ℕ) ≤ τ ω ∧
                τ ω < (((j + 1) * m + 1 : ℕ) : WithTop ℕ)}) :=
            measureReal_mono (prefix_lt_subset_biUnion_blocks hτ1 hm r) (measure_ne_top P_inf _)
        _ ≤ ∑ j ∈ Finset.range r,
              P_inf.real {ω | ((j * m + 1 : ℕ) : WithTop ℕ) ≤ τ ω ∧
                τ ω < (((j + 1) * m + 1 : ℕ) : WithTop ℕ)} :=
            measureReal_biUnion_finset_le' _ _
        _ ≤ ∑ _ ∈ Finset.range r, q := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have heq : (j + 1) * m + 1 = (j * m + 1) + m := by ring
            rw [heq]
            exact hblock (j * m + 1) (Nat.le_add_left 1 (j * m))
        _ = (r : ℝ) * q := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcompl :
        {ω | ((r * m + 1 : ℕ) : WithTop ℕ) ≤ τ ω} =
          {ω | τ ω < ((r * m + 1 : ℕ) : WithTop ℕ)}ᶜ := by
      ext ω; simp
    have hmeas_lt : MeasurableSet {ω | τ ω < ((r * m + 1 : ℕ) : WithTop ℕ)} :=
      hτ_meas measurableSet_Iio
    rw [hcompl, measureReal_compl hmeas_lt, probReal_univ]
    linarith
  have hsum_real :
      (m : ℝ) / (4 * q) ≤ (m : ℝ) * ∑ r ∈ Finset.Icc 1 M, (1 - (r : ℝ) * q) := by
    have hsum_Icc :
        ∑ r ∈ Finset.Icc 1 M, (1 - (r : ℝ) * q) =
          (M : ℝ) - ((M : ℝ) * ((M : ℝ) + 1) / 2) * q := by
      have hrange :
          ∑ r ∈ Finset.Icc 1 M, (r : ℝ) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
        have h1 : Finset.Icc 1 M = (Finset.range (M + 1)).erase 0 := by
          ext k; simp [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]; omega
        have h2 : ∑ r ∈ Finset.range (M + 1), (r : ℝ) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
          have hcast : (((∑ i ∈ Finset.range (M + 1), i) * 2 : ℕ) : ℝ) =
              (((M + 1) * M : ℕ) : ℝ) := by
            rw [Finset.sum_range_id_mul_two (M + 1), Nat.add_sub_cancel]
          push_cast at hcast
          linarith
        rw [h1, Finset.sum_erase_eq_sub (Finset.mem_range.mpr (Nat.zero_lt_succ M))]
        have hzero : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
        linarith
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
        show M + 1 - 1 = M by omega, nsmul_eq_mul, mul_one, ← Finset.sum_mul, hrange]
    rw [hsum_Icc]
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge_two
    have hquad : 1 / (4 * q) ≤ (M : ℝ) - ((M : ℝ) * ((M : ℝ) + 1) / 2) * q := by
      let y := q⁻¹
      have hy_pos : 0 < y := inv_pos.mpr hq_pos
      rw [show q = y⁻¹ from (inv_inv q).symm,
        show 1 / (4 * y⁻¹) = y / 4 by field_simp [hy_pos.ne'],
        show (M : ℝ) - (M : ℝ) * ((M : ℝ) + 1) / 2 * y⁻¹ =
          (2 * (M : ℝ) * y - (M : ℝ) * ((M : ℝ) + 1)) / (2 * y) by field_simp [hy_pos.ne'],
        div_le_div_iff₀ (by norm_num) (by positivity)]
      have h1 : 0 ≤ (M : ℝ) * ((M : ℝ) - 2) := mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ (y - (M : ℝ)) * (3 * (M : ℝ) - y) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    simpa [div_eq_mul_inv, mul_assoc] using mul_le_mul_of_nonneg_left hquad (Nat.cast_nonneg m)
  have hsum_enn :
      ENNReal.ofReal ((m : ℝ) * ∑ r ∈ Finset.Icc 1 M, (1 - (r : ℝ) * q)) ≤
        ∑ r ∈ Finset.Icc 1 M,
          (m : ℝ≥0∞) * P_inf {ω | ((r * m + 1 : ℕ) : WithTop ℕ) ≤ τ ω} := by
    have hterm_nn (r : ℕ) (hr : r ∈ Finset.Icc 1 M) : 0 ≤ 1 - (r : ℝ) * q := by
      have hr_le : (r : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hr).2
      have hMq : (M : ℝ) * q ≤ 1 := by
        calc (M : ℝ) * q ≤ q⁻¹ * q := mul_le_mul_of_nonneg_right hM_le_y hq_pos.le
          _ = 1 := inv_mul_cancel₀ hq_pos.ne'
      nlinarith
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg hterm_nn, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    gcongr
    rw [← ENNReal.ofReal_toReal (measure_ne_top P_inf _)]
    exact ENNReal.ofReal_le_ofReal (htail r)
  have hlint_sum :
      ∑ r ∈ Finset.Icc 1 M,
        (m : ℝ≥0∞) * P_inf {ω | ((r * m + 1 : ℕ) : WithTop ℕ) ≤ τ ω} ≤
        preChangeARL P_inf τ := by
    have hterm_eq (r : ℕ) :
        (m : ℝ≥0∞) * P_inf {ω | ((r * m + 1 : ℕ) : WithTop ℕ) ≤ τ ω} =
          ∫⁻ ω, {s : WithTop ℕ | ((r * m + 1 : ℕ) : WithTop ℕ) ≤ s}.indicator
            (fun _ ↦ (m : ℝ≥0∞)) (τ ω) ∂P_inf := by
      have hmeas_set : MeasurableSet {ω | ((r * m + 1 : ℕ) : WithTop ℕ) ≤ τ ω} :=
        hτ_meas measurableSet_Ici
      have hcomp :
          (fun ω ↦ {s : WithTop ℕ | ((r * m + 1 : ℕ) : WithTop ℕ) ≤ s}.indicator
            (fun _ ↦ (m : ℝ≥0∞)) (τ ω)) =
          {ω | ((r * m + 1 : ℕ) : WithTop ℕ) ≤ τ ω}.indicator (fun _ ↦ (m : ℝ≥0∞)) := by
        ext ω; by_cases h : ((r * m + 1 : ℕ) : WithTop ℕ) ≤ τ ω
        · rw [Set.indicator_of_mem (show τ ω ∈ {s | _ ≤ s} from h),
            Set.indicator_of_mem (show ω ∈ {ω | _ ≤ τ ω} from h)]
        · rw [Set.indicator_of_notMem (show τ ω ∉ {s | _ ≤ s} from h),
            Set.indicator_of_notMem (show ω ∉ {ω | _ ≤ τ ω} from h)]
      rw [hcomp, lintegral_indicator hmeas_set, lintegral_const, Measure.restrict_apply_univ]
    rw [Finset.sum_congr rfl fun r _ ↦ hterm_eq r,
      ← lintegral_finset_sum_eq P_inf (Finset.Icc 1 M)
        (f := fun r ω ↦ {s : WithTop ℕ | ((r * m + 1 : ℕ) : WithTop ℕ) ≤ s}.indicator
          (fun _ ↦ (m : ℝ≥0∞)) (τ ω))
        (fun r _ ↦ (measurable_const.indicator measurableSet_Ici).comp hτ_meas),
      preChangeARL_def]
    exact lintegral_mono fun ω ↦ sum_Icc_indicator_le_toENNReal hm M (τ ω)
  exact (ENNReal.ofReal_le_ofReal hsum_real).trans (hsum_enn.trans hlint_sum)

/-- **Tartakovsky's ARL lower bound (`main.tex:396`)**. -/
theorem tartakovsky_exp_arl_lower_bound [MeasurableSpace Ω] {P_inf : Measure Ω}
    [IsProbabilityMeasure P_inf] {τ : Ω → WithTop ℕ} (hτ_meas : Measurable τ)
    (hτ1 : ∀ ω, (1 : WithTop ℕ) ≤ τ ω) {m : ℕ} (hm : 1 ≤ m) {b : ℝ}
    (hq_half : 2 * (m : ℝ) ^ 2 * Real.exp (-b) ≤ 1 / 2)
    (hblock : ∀ ν : ℕ, 1 ≤ ν →
      P_inf.real {ω | (ν : WithTop ℕ) ≤ τ ω ∧ τ ω < ((ν + m : ℕ) : WithTop ℕ)} ≤
        2 * (m : ℝ) ^ 2 * Real.exp (-b)) :
    ENNReal.ofReal (Real.exp b / (8 * (m : ℝ))) ≤ preChangeARL P_inf τ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 := tartakovsky_block_arl_lower_bound hτ_meas hτ1 hm (by positivity) hq_half hblock
  have hid : (m : ℝ) / (4 * (2 * (m : ℝ) ^ 2 * Real.exp (-b))) =
      Real.exp b / (8 * (m : ℝ)) := by
    rw [Real.exp_neg]; field_simp [hm_pos.ne', (Real.exp_pos b).ne']; ring
  rwa [hid] at h1

private lemma measurable_of_isStoppingTime' {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) : Measurable τ := by
  refine measurable_to_countable' fun x ↦ ?_
  cases x with
  | top =>
    have hpre : τ ⁻¹' {⊤} = (⋃ n : ℕ, {ω | τ ω ≤ (n : WithTop ℕ)})ᶜ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq]
      cases τ ω with
      | top => simp
      | coe k => simp only [WithTop.coe_ne_top, false_iff, not_not]; exact ⟨k, le_rfl⟩
    rw [hpre]; exact (MeasurableSet.iUnion fun n ↦ ℱ.le n _ (hτ.measurableSet_le n)).compl
  | coe n =>
    cases n with
    | zero =>
      have hpre : τ ⁻¹' {WithTop.some 0} = {ω | τ ω ≤ WithTop.some 0} := by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h bot_le⟩
      rw [hpre]; exact ℱ.le 0 _ (hτ.measurableSet_le 0)
    | succ k =>
      have hpre : τ ⁻¹' {WithTop.some (k + 1)} =
          {ω | τ ω ≤ WithTop.some (k + 1)} \ {ω | τ ω ≤ WithTop.some k} := by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
        cases τ ω with
        | top =>
          exact ⟨fun h1 ↦ absurd h1 WithTop.top_ne_coe,
            fun h1 ↦ absurd (WithTop.top_le_iff.mp h1.1) WithTop.coe_ne_top⟩
        | coe m => simp only [WithTop.coe_eq_coe, WithTop.coe_le_coe]; omega
      rw [hpre]
      exact (ℱ.le (k + 1) _ (hτ.measurableSet_le (k + 1))).diff (ℱ.le k _ (hτ.measurableSet_le k))

private lemma sum_range_indicator_gt_le_toENNReal (M : ℕ) (t : WithTop ℕ) :
    ∑ j ∈ Finset.range (M + 1),
      {s : WithTop ℕ | ((j + 1 : ℕ) : WithTop ℕ) < s}.indicator (fun _ ↦ (1 : ℝ≥0∞)) t ≤
      ENat.toENNReal t := by
  classical
  cases t with
  | top => exact le_top
  | coe k =>
    have hfilter_sub :
        (Finset.range (M + 1)).filter (fun j ↦ j + 1 < k) ⊆ Finset.range k := fun j hj ↦
      Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega)
    have hsum_eq :
        ∑ j ∈ Finset.range (M + 1),
          {s : WithTop ℕ | ((j + 1 : ℕ) : WithTop ℕ) < s}.indicator
            (fun _ ↦ (1 : ℝ≥0∞)) (k : WithTop ℕ) =
          ((((Finset.range (M + 1)).filter (fun j ↦ j + 1 < k)).card : ℕ) : ℝ≥0∞) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : j + 1 < k
      · rw [Set.indicator_of_mem (WithTop.coe_lt_coe.mpr h)]; simp [h]
      · have hcoe : ¬ (((j + 1 : ℕ) : WithTop ℕ) < (k : WithTop ℕ)) :=
          fun hc ↦ h (WithTop.coe_lt_coe.mp hc)
        rw [Set.indicator_of_notMem hcoe]; simp [h]
    exact hsum_eq.le.trans (Nat.cast_le.mpr
      ((Finset.card_le_card hfilter_sub).trans (by rw [Finset.card_range])))

private lemma lemma_fa_tail_sum {m0 : MeasurableSpace Ω} [MeasurableSpace α]
    {P_inf : Measure Ω} [IsProbabilityMeasure P_inf] {μ : Measure α}
    {p₀ : α → ℝ} (hp₀ : IsDensityWithRespectTo μ p₀)
    {X : ℕ → Ω → α} (hX : ∀ i, Measurable (X i))
    (hinf_law : ∀ i, 1 ≤ i → P_inf.map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p₀ x))
    {pHat : ℕ → ℕ → ℕ → Ω → α → ℝ} (hwin : IsWindowLOOEstimator X pHat)
    (hpHat_pos : ∀ n k i ω x, 1 ≤ k → k ≤ i → i ≤ n → 0 < p₀ x → 0 < pHat n k i ω x)
    {α_fa : ℝ} (hα_pos : 0 < α_fa) (hα_le : α_fa ≤ 1) {m : ℕ} (hm : 1 ≤ m)
    (hprod : ∀ k n, 1 ≤ k → k + 1 ≤ n → n ≤ k + m →
      ∫⁻ ω, (∏ i ∈ Finset.Icc k n,
        ENNReal.ofReal (pHat n k i ω (X i ω) / p₀ (X i ω))) ∂P_inf ≤ 1) :
    ENNReal.ofReal α_fa⁻¹ ≤
      preChangeARL P_inf (looCusumStoppingTime p₀ pHat X m (looThreshold α_fa m)) := by
  let b := looThreshold α_fa m
  let τ := looCusumStoppingTime p₀ pHat X m b
  have hτ_meas : Measurable τ :=
    measurable_of_isStoppingTime' (isStoppingTime_looCusumStoppingTime hp₀.measurable hX hwin m b)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hexp_neg : (m : ℝ) * Real.exp (-b) = α_fa / 8 := by
    have h1 : Real.exp b = α_fa⁻¹ * (8 * (m : ℝ)) :=
      (div_eq_iff (by positivity)).mp (exp_looThreshold_div_eight_mul hα_pos hα_le hm)
    rw [Real.exp_neg, h1]; field_simp [hm_pos.ne', hα_pos.ne']
  have hle_bound (j : ℕ) :
      P_inf.real {ω | τ ω ≤ ((j + 1 : ℕ) : WithTop ℕ)} ≤ (j : ℝ) * (α_fa / 8) := by
    have hsub : {ω | τ ω ≤ ((j + 1 : ℕ) : WithTop ℕ)} ⊆
        ⋃ n ∈ Finset.Icc 2 (j + 1), ⋃ k ∈ looWindowRange m n,
          {ω | b ≤ looWindowSum p₀ pHat X n k ω} := by
      intro ω hω
      rw [Set.mem_ofPred_eq, looCusumStoppingTime_le_iff] at hω
      rcases hω with ⟨n, hn, k, hk, hb⟩
      exact Set.mem_iUnion₂.mpr
        ⟨n, Finset.mem_Icc.mpr ⟨(bounds_of_mem_looWindowRange hk).2.2.1, hn⟩,
          Set.mem_iUnion₂.mpr ⟨k, hk, hb⟩⟩
    have hinner (n : ℕ) :
        P_inf.real (⋃ k ∈ looWindowRange m n, {ω | b ≤ looWindowSum p₀ pHat X n k ω}) ≤
          (m : ℝ) * Real.exp (-b) := by
      have hcard : ((looWindowRange m n).card : ℝ) ≤ (m : ℝ) := by
        rw [looWindowRange_def, Nat.card_Icc]
        exact_mod_cast (by omega : n - 1 + 1 - max 1 (n - m) ≤ m)
      calc P_inf.real (⋃ k ∈ looWindowRange m n, {ω | b ≤ looWindowSum p₀ pHat X n k ω})
          ≤ ∑ k ∈ looWindowRange m n, P_inf.real {ω | b ≤ looWindowSum p₀ pHat X n k ω} :=
            measureReal_biUnion_finset_le' _ _
        _ ≤ ∑ _ ∈ looWindowRange m n, Real.exp (-b) := Finset.sum_le_sum fun k hk ↦ by
            have hbd := bounds_of_mem_looWindowRange hk
            exact measureReal_looWindowSum_ge_le hp₀ hX hinf_law hwin hpHat_pos hbd.1 hbd.2.1.le b
              (hprod k n hbd.1 (by omega) hbd.2.2.2)
        _ = ((looWindowRange m n).card : ℝ) * Real.exp (-b) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) * Real.exp (-b) := mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    calc P_inf.real {ω | τ ω ≤ ((j + 1 : ℕ) : WithTop ℕ)}
        ≤ P_inf.real (⋃ n ∈ Finset.Icc 2 (j + 1), ⋃ k ∈ looWindowRange m n,
            {ω | b ≤ looWindowSum p₀ pHat X n k ω}) :=
          measureReal_mono hsub (measure_ne_top P_inf _)
      _ ≤ ∑ n ∈ Finset.Icc 2 (j + 1),
            P_inf.real (⋃ k ∈ looWindowRange m n, {ω | b ≤ looWindowSum p₀ pHat X n k ω}) :=
          measureReal_biUnion_finset_le' _ _
      _ ≤ ∑ _ ∈ Finset.Icc 2 (j + 1), ((m : ℝ) * Real.exp (-b)) :=
          Finset.sum_le_sum fun n _ ↦ hinner n
      _ = ((Finset.Icc 2 (j + 1)).card : ℝ) * ((m : ℝ) * Real.exp (-b)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (j : ℝ) * (α_fa / 8) := by
          rw [Nat.card_Icc, hexp_neg, show j + 1 + 1 - 2 = j by omega]
  have hgt_bound (j : ℕ) :
      1 - (j : ℝ) * (α_fa / 8) ≤ P_inf.real {ω | ((j + 1 : ℕ) : WithTop ℕ) < τ ω} := by
    have hcompl :
        {ω | ((j + 1 : ℕ) : WithTop ℕ) < τ ω} = {ω | τ ω ≤ ((j + 1 : ℕ) : WithTop ℕ)}ᶜ := by
      ext ω; simp
    have hmeas_le : MeasurableSet {ω | τ ω ≤ ((j + 1 : ℕ) : WithTop ℕ)} :=
      hτ_meas measurableSet_Iic
    rw [hcompl, measureReal_compl hmeas_le, probReal_univ]
    linarith [hle_bound j]
  let M : ℕ := ⌊8 / α_fa⌋₊
  have hM_le : (M : ℝ) ≤ 8 / α_fa := Nat.floor_le (by positivity)
  have hM_gt : 8 / α_fa < (M : ℝ) + 1 := Nat.lt_floor_add_one (8 / α_fa)
  have hMa : (M : ℝ) * α_fa ≤ 8 := (le_div_iff₀ hα_pos).mp hM_le
  have hsum_real : α_fa⁻¹ ≤ ∑ j ∈ Finset.range (M + 1), (1 - (j : ℝ) * (α_fa / 8)) := by
    have hrange : ∑ j ∈ Finset.range (M + 1), (j : ℝ) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
      have hcast : (((∑ i ∈ Finset.range (M + 1), i) * 2 : ℕ) : ℝ) = (((M + 1) * M : ℕ) : ℝ) := by
        rw [Finset.sum_range_id_mul_two (M + 1), Nat.add_sub_cancel]
      push_cast at hcast; linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← Finset.sum_mul, hrange, Nat.cast_add, Nat.cast_one,
      show ((M : ℝ) + 1) - (M : ℝ) * ((M : ℝ) + 1) / 2 * (α_fa / 8) =
        ((M : ℝ) + 1) * (1 - (M : ℝ) * (α_fa / 16)) by ring]
    have h1 : (1 / 2 : ℝ) ≤ 1 - (M : ℝ) * (α_fa / 16) := by linarith
    have h2 : 4 / α_fa ≤ ((M : ℝ) + 1) * (1 - (M : ℝ) * (α_fa / 16)) :=
      (show 4 / α_fa = (8 / α_fa) * (1 / 2) by ring).trans_le
        (mul_le_mul hM_gt.le h1 (by norm_num) (by positivity))
    have h3 : α_fa⁻¹ ≤ 4 / α_fa := by
      rw [← one_div]; exact div_le_div_of_nonneg_right (by norm_num) hα_pos.le
    exact h3.trans h2
  have hterm_nn (j : ℕ) (hj : j ∈ Finset.range (M + 1)) : 0 ≤ 1 - (j : ℝ) * (α_fa / 8) := by
    have hj_le : (j : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    nlinarith
  have hsum_enn :
      ENNReal.ofReal (∑ j ∈ Finset.range (M + 1), (1 - (j : ℝ) * (α_fa / 8))) ≤
        ∑ j ∈ Finset.range (M + 1), P_inf {ω | ((j + 1 : ℕ) : WithTop ℕ) < τ ω} := by
    rw [ENNReal.ofReal_sum_of_nonneg hterm_nn]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top P_inf _)]
    exact ENNReal.ofReal_le_ofReal (hgt_bound j)
  have hlint_sum :
      ∑ j ∈ Finset.range (M + 1), P_inf {ω | ((j + 1 : ℕ) : WithTop ℕ) < τ ω} ≤
        preChangeARL P_inf τ := by
    have hterm_eq (j : ℕ) :
        P_inf {ω | ((j + 1 : ℕ) : WithTop ℕ) < τ ω} =
          ∫⁻ ω, {s : WithTop ℕ | ((j + 1 : ℕ) : WithTop ℕ) < s}.indicator
            (fun _ ↦ (1 : ℝ≥0∞)) (τ ω) ∂P_inf := by
      have hmeas_gt : MeasurableSet {ω | ((j + 1 : ℕ) : WithTop ℕ) < τ ω} :=
        hτ_meas measurableSet_Ioi
      have hcomp :
          (fun ω ↦ {s : WithTop ℕ | ((j + 1 : ℕ) : WithTop ℕ) < s}.indicator
            (fun _ ↦ (1 : ℝ≥0∞)) (τ ω)) =
          {ω | ((j + 1 : ℕ) : WithTop ℕ) < τ ω}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext ω; by_cases h : ((j + 1 : ℕ) : WithTop ℕ) < τ ω
        · rw [Set.indicator_of_mem (show τ ω ∈ {s | _ < s} from h),
            Set.indicator_of_mem (show ω ∈ {ω | _ < τ ω} from h)]
        · rw [Set.indicator_of_notMem (show τ ω ∉ {s | _ < s} from h),
            Set.indicator_of_notMem (show ω ∉ {ω | _ < τ ω} from h)]
      rw [hcomp, lintegral_indicator hmeas_gt, lintegral_const,
        Measure.restrict_apply_univ, one_mul]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm_eq j,
      ← lintegral_finset_sum_eq P_inf (Finset.range (M + 1))
        (f := fun j ω ↦ {s : WithTop ℕ | ((j + 1 : ℕ) : WithTop ℕ) < s}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (τ ω))
        (fun j _ ↦ (measurable_const.indicator measurableSet_Ioi).comp hτ_meas),
      preChangeARL_def]
    exact lintegral_mono fun ω ↦ sum_range_indicator_gt_le_toENNReal M (τ ω)
  exact (ENNReal.ofReal_le_ofReal hsum_real).trans (hsum_enn.trans hlint_sum)

/-- **Repaired Lemma III.1 (`main.tex:355–398` of `arXiv:2211.00223v2`)**:
for a pre-change probability density `p₀` with respect to `μ`, a window LOO density estimator `pHat`
(`IsWindowLOOEstimator X pHat`) positive on `densitySupport p₀` whose window likelihood ratio
products satisfy the e-variable bound
`∫⁻ ω, ∏ i ∈ Icc k n, ENNReal.ofReal (pHat n k i ω (X i ω) / p₀ (X i ω)) ∂P_inf ≤ 1` for all
`1 ≤ k` and `k + 1 ≤ n ≤ k + m`, choosing `b_α = looThreshold α m = |log α| + log(8 * m)` with
`0 < α ≤ 1` and `1 ≤ m` guarantees `ENNReal.ofReal α⁻¹ ≤ preChangeARL P_inf τ̂(b_α)`.
No auxiliary-stopping-time, measurability, or `α * m ≤ 2` hypotheses are needed. -/
theorem lemma_fa {m0 : MeasurableSpace Ω} [MeasurableSpace α] {P_inf : Measure Ω}
    [IsProbabilityMeasure P_inf] {μ : Measure α}
    {p₀ : α → ℝ} (hp₀ : IsDensityWithRespectTo μ p₀)
    {X : ℕ → Ω → α} (hX : ∀ i, Measurable (X i))
    (hinf_law : ∀ i, 1 ≤ i → P_inf.map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p₀ x))
    {pHat : ℕ → ℕ → ℕ → Ω → α → ℝ} (hwin : IsWindowLOOEstimator X pHat)
    (hpHat_pos : ∀ n k i ω x, 1 ≤ k → k ≤ i → i ≤ n → 0 < p₀ x → 0 < pHat n k i ω x)
    {α_fa : ℝ} (hα_pos : 0 < α_fa) (hα_le : α_fa ≤ 1)
    {m : ℕ} (hm : 1 ≤ m)
    (hprod : ∀ k n, 1 ≤ k → k + 1 ≤ n → n ≤ k + m →
      ∫⁻ ω, (∏ i ∈ Finset.Icc k n,
        ENNReal.ofReal (pHat n k i ω (X i ω) / p₀ (X i ω))) ∂P_inf ≤ 1) :
    ENNReal.ofReal α_fa⁻¹ ≤
      preChangeARL P_inf (looCusumStoppingTime p₀ pHat X m (looThreshold α_fa m)) := by
  by_cases hαm : α_fa * (m : ℝ) ≤ 2
  · let b := looThreshold α_fa m
    have hτ_meas : Measurable (looCusumStoppingTime p₀ pHat X m b) :=
      measurable_of_isStoppingTime' (isStoppingTime_looCusumStoppingTime hp₀.measurable hX hwin m b)
    have hexp_div : Real.exp b / (8 * (m : ℝ)) = α_fa⁻¹ :=
      exp_looThreshold_div_eight_mul hα_pos hα_le hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hexp_neg : Real.exp (-b) = α_fa / (8 * (m : ℝ)) := by
      have h1 : Real.exp b = α_fa⁻¹ * (8 * (m : ℝ)) := (div_eq_iff (by positivity)).mp hexp_div
      rw [Real.exp_neg, h1]; field_simp [hm_pos.ne', hα_pos.ne']
    have hq_half : 2 * (m : ℝ) ^ 2 * Real.exp (-b) ≤ 1 / 2 := by
      rw [hexp_neg, show 2 * (m : ℝ) ^ 2 * (α_fa / (8 * (m : ℝ))) = (α_fa * (m : ℝ)) / 4 by
        field_simp [hm_pos.ne']; ring]
      linarith
    have hblock (ν : ℕ) (_ : 1 ≤ ν) :
        P_inf.real {ω | (ν : WithTop ℕ) ≤ looCusumStoppingTime p₀ pHat X m b ω ∧
            looCusumStoppingTime p₀ pHat X m b ω < ((ν + m : ℕ) : WithTop ℕ)} ≤
          2 * (m : ℝ) ^ 2 * Real.exp (-b) := by
      refine measureReal_looCusumStoppingTime_window_le p₀ pHat X ν m b fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (le_max_left 1 (ν - m)).trans (Finset.mem_Ico.mp hk).1
      exact measureReal_looAuxStoppingTime_le_of_lintegral_prod_le_one hp₀ hX hinf_law hwin
        hpHat_pos hk1 b fun n hn ↦ hprod k n hk1 (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2
    rw [← hexp_div]
    exact tartakovsky_exp_arl_lower_bound hτ_meas
      (one_le_looCusumStoppingTime p₀ pHat X m b) hm hq_half hblock
  · exact lemma_fa_tail_sum hp₀ hX hinf_law hwin hpHat_pos hα_pos hα_le hm hprod

/-- Under the hypotheses of `lemma_fa`, `looCusumStoppingTime p₀ pHat X m (looThreshold α_fa m)`
belongs to `falseAlarmClass (obsFiltration X hX) P_inf α_fa` and has `falseAlarmRate ≤ α_fa`. -/
theorem looCusumStoppingTime_mem_falseAlarmClass {m0 : MeasurableSpace Ω} [MeasurableSpace α]
    {P_inf : Measure Ω} [IsProbabilityMeasure P_inf] {μ : Measure α}
    {p₀ : α → ℝ} (hp₀ : IsDensityWithRespectTo μ p₀)
    {X : ℕ → Ω → α} (hX : ∀ i, Measurable (X i))
    (hinf_law : ∀ i, 1 ≤ i → P_inf.map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p₀ x))
    {pHat : ℕ → ℕ → ℕ → Ω → α → ℝ} (hwin : IsWindowLOOEstimator X pHat)
    (hpHat_pos : ∀ n k i ω x, 1 ≤ k → k ≤ i → i ≤ n → 0 < p₀ x → 0 < pHat n k i ω x)
    {α_fa : ℝ} (hα_pos : 0 < α_fa) (hα_le : α_fa ≤ 1)
    {m : ℕ} (hm : 1 ≤ m)
    (hprod : ∀ k n, 1 ≤ k → k + 1 ≤ n → n ≤ k + m →
      ∫⁻ ω, (∏ i ∈ Finset.Icc k n,
        ENNReal.ofReal (pHat n k i ω (X i ω) / p₀ (X i ω))) ∂P_inf ≤ 1) :
    looCusumStoppingTime p₀ pHat X m (looThreshold α_fa m) ∈
        falseAlarmClass (obsFiltration X hX) P_inf α_fa ∧
      falseAlarmRate P_inf (looCusumStoppingTime p₀ pHat X m (looThreshold α_fa m)) ≤ α_fa := by
  have hmem : looCusumStoppingTime p₀ pHat X m (looThreshold α_fa m) ∈
      falseAlarmClass (obsFiltration X hX) P_inf α_fa :=
    mem_falseAlarmClass_iff.mpr
      ⟨isStoppingTime_looCusumStoppingTime hp₀.measurable hX hwin m (looThreshold α_fa m),
        lemma_fa hp₀ hX hinf_law hwin hpHat_pos hα_pos hα_le hm hprod⟩
  exact ⟨hmem, falseAlarmRate_le_of_mem_falseAlarmClass hα_pos hmem⟩

end LemmaFalseAlarm

/-! ### Strengthened Counterexample for Literal Lemma III.1 ARL Violation -/

section DiscrepancyCounterexample

private noncomputable def unifFin30 : Measure (Fin 30) :=
  ((30 : ℝ≥0∞)⁻¹) • Measure.count

private lemma isProbabilityMeasure_unifFin30 : IsProbabilityMeasure unifFin30 := ⟨by
  rw [unifFin30, smul_apply, smul_eq_mul, Measure.count_univ]
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private lemma integral_unifFin30 (g : Fin 30 → ℝ) :
    ∫ x, g x ∂unifFin30 = (30 : ℝ)⁻¹ * ∑ x : Fin 30, g x := by
  rw [unifFin30, integral_smul_measure, integral_fintype Integrable.of_finite]
  simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]

private lemma toENNReal_le_two_mul_tsum_even (t : WithTop ℕ) :
    ENat.toENNReal t ≤
      ∑' r : ℕ, {s : WithTop ℕ | ((2 * r : ℕ) : WithTop ℕ) < s}.indicator
        (fun _ ↦ (2 : ℝ≥0∞)) t := by
  classical
  cases t with
  | top =>
    have hconst : (fun r : ℕ ↦ {s : WithTop ℕ | ((2 * r : ℕ) : WithTop ℕ) < s}.indicator
        (fun _ ↦ (2 : ℝ≥0∞)) ⊤) = fun _ ↦ (2 : ℝ≥0∞) := by
      ext r; exact Set.indicator_of_mem (WithTop.coe_lt_top (2 * r)) _
    rw [hconst, ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)]; exact le_top
  | coe k =>
    let R : ℕ := (k + 1) / 2
    have hterm (r : ℕ) (hr : r ∈ Finset.range R) :
        {s : WithTop ℕ | ((2 * r : ℕ) : WithTop ℕ) < s}.indicator
          (fun _ ↦ (2 : ℝ≥0∞)) (k : WithTop ℕ) = (2 : ℝ≥0∞) := by
      have hr_lt : 2 * r < k := by have := Finset.mem_range.mp hr; dsimp [R] at this; omega
      exact Set.indicator_of_mem (WithTop.coe_lt_coe.mpr hr_lt) _
    have hsum_eq :
        ∑ r ∈ Finset.range R, {s : WithTop ℕ | ((2 * r : ℕ) : WithTop ℕ) < s}.indicator
            (fun _ ↦ (2 : ℝ≥0∞)) (k : WithTop ℕ) = ((R * 2 : ℕ) : ℝ≥0∞) := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_mul, Nat.cast_ofNat]
    calc ENat.toENNReal (k : WithTop ℕ) = (k : ℝ≥0∞) := ENat.toENNReal_coe k
      _ ≤ ((R * 2 : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr (by dsimp [R]; omega)
      _ = ∑ r ∈ Finset.range R, {s : WithTop ℕ | ((2 * r : ℕ) : WithTop ℕ) < s}.indicator
            (fun _ ↦ (2 : ℝ≥0∞)) (k : WithTop ℕ) := hsum_eq.symm
      _ ≤ _ := sum_le_tsum (Finset.range R)

/-- **Direct counterexample to the literal ARL statement of Lemma III.1
(`main.tex:355–398` of `arXiv:2211.00223v2`)**:
on the infinite i.i.d. probability space `Ω = ℕ → Fin 30` with `μ = unifFin30`,
`P_inf = Measure.infinitePi (fun _ ↦ unifFin30)`, coordinate observations `X i ω = ω i`,
pre-change density `p₀ ≡ 1`, and the strictly positive, bounded, shift-invariant window LOO
density estimator `pHat` that places mass `29` on the partner observation in any 2-sample window
`[k, k + 1]` and `1 / 29` on each of the other `29` states (and `1` on longer windows):
1. `X` is a measurable i.i.d. sequence with marginal density `p₀` w.r.t. `μ`,
2. `IsWindowLOOEstimator X pHat` holds and every `pHat n k i` satisfies
   `SatisfiesBoundedSupportDensity μ p₀ (pHat n k i) (1 / 29) 29`,
3. Every single-sample leave-one-out density ratio satisfies the paper's identity (lines 390–392)
   `∫ ω, pHat n k i ω (X i ω) / p₀ (X i ω) ∂P_inf = 1` for all `k ≤ i ≤ n`,
4. Yet at `α = 1 / 100`, `m = 1` (`α * m = 1 / 100 ≤ 2`), and
   `b_α = looThreshold (1 / 100) 1 = |log(1 / 100)| + log 8 = log 800`,
   the LOO-CuSum stopping time stops with probability `1 / 30` on every independent pair
   `{X_{2r+1}, X_{2r+2}}` (since `2 * log 29 = log 841 > log 800`), giving
   `preChangeARL P_inf (looCusumStoppingTime p₀ pHat X 1 (looThreshold (1 / 100) 1)) ≤ 60 < 100`,
   directly refuting the literal conclusion `𝔼_∞[τ̂(b_α)] ≥ α⁻¹` without the window product
   bound. -/
theorem exists_lemma_fa_arl_counterexample :
    ∃ (P_inf : Measure (ℕ → Fin 30)) (μ : Measure (Fin 30))
      (X : ℕ → (ℕ → Fin 30) → Fin 30) (p₀ : Fin 30 → ℝ)
      (pHat : ℕ → ℕ → ℕ → (ℕ → Fin 30) → Fin 30 → ℝ),
      IsProbabilityMeasure P_inf ∧ IsProbabilityMeasure μ ∧
      (∀ i, Measurable (X i)) ∧
      iIndepFun X P_inf ∧
      IsDensityWithRespectTo μ p₀ ∧
      (∀ i, P_inf.map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p₀ x)) ∧
      IsWindowLOOEstimator X pHat ∧
      (∀ n k i, SatisfiesBoundedSupportDensity μ p₀ (pHat n k i) (1 / 29) 29) ∧
      (∀ n k i, k ≤ i → i ≤ n →
        ∫ ω, (pHat n k i ω (X i ω) / p₀ (X i ω)) ∂P_inf = 1) ∧
      preChangeARL P_inf (looCusumStoppingTime p₀ pHat X 1 (looThreshold (1 / 100) 1)) <
        ENNReal.ofReal ((1 / 100 : ℝ)⁻¹) := by
  have _ : IsProbabilityMeasure unifFin30 := isProbabilityMeasure_unifFin30
  let P_inf : Measure (ℕ → Fin 30) := Measure.infinitePi fun _ ↦ unifFin30
  let X : ℕ → (ℕ → Fin 30) → Fin 30 := fun i ω ↦ ω i
  let p₀ : Fin 30 → ℝ := fun _ ↦ 1
  let pairEst : Fin 30 → Fin 30 → ℝ := fun y x ↦ if x = y then 29 else (29 : ℝ)⁻¹
  let pHat : ℕ → ℕ → ℕ → (ℕ → Fin 30) → Fin 30 → ℝ := fun n k i ω x ↦
    if n = k + 1 then
      if i = k then pairEst (ω (k + 1)) x
      else if i = k + 1 then pairEst (ω k) x
      else 1
    else 1
  have hp₀_dens : IsDensityWithRespectTo unifFin30 p₀ := by
    rw [isDensityWithRespectTo_iff]
    refine ⟨measurable_const, fun _ ↦ zero_le_one, ?_⟩
    rw [integral_unifFin30]; simp [p₀]
  have hpairEst_int (y : Fin 30) : ∫ x, pairEst y x ∂unifFin30 = 1 := by
    rw [integral_unifFin30,
      ← Finset.add_sum_erase Finset.univ (fun x ↦ pairEst y x) (Finset.mem_univ y)]
    have hother : ∑ x ∈ Finset.univ.erase y, pairEst y x = 1 := by
      have hcongr : ∑ x ∈ Finset.univ.erase y, pairEst y x =
          ∑ _ ∈ Finset.univ.erase y, ((29 : ℝ)⁻¹) :=
        Finset.sum_congr rfl fun x hx ↦ by simp [pairEst, Finset.ne_of_mem_erase hx]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [show pairEst y y = 29 by simp [pairEst], hother]; norm_num
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hind : iIndepFun X P_inf := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hlaw : ∀ i, P_inf.map (X i) = unifFin30.withDensity fun x ↦ ENNReal.ofReal (p₀ x) := by
    intro i; rw [Measure.infinitePi_map_eval (fun _ ↦ unifFin30) i]; simp [p₀]
  have hwin : IsWindowLOOEstimator X pHat := by
    rw [isWindowLOOEstimator_def]
    let Φ : (L : ℕ) → Fin (L + 1) → (Fin (L + 1) → Fin 30) → Fin 30 → ℝ := fun L r u x ↦
      if hL : L = 1 then
        if r.1 = 0 then pairEst (u ⟨1, by omega⟩) x else pairEst (u ⟨0, by omega⟩) x
      else 1
    refine ⟨Φ, fun L r ↦ measurable_of_countable _, ?_, ?_⟩
    · intro L r u v huv
      ext x; dsimp [Φ]
      by_cases hL : L = 1
      · subst hL; simp only [↓reduceDIte]; split_ifs with hr0
        · rw [huv ⟨1, by omega⟩ (fun h ↦ by have : (1 : ℕ) = r.1 := congr_arg Fin.val h; omega)]
        · simpa using congr_arg (fun y ↦ pairEst y x)
            (huv ⟨0, by omega⟩ (fun h ↦ by have : (0 : ℕ) = r.1 := congr_arg Fin.val h; omega))
      · simp [hL]
    · intro k L r ω x; dsimp [pHat, Φ, X]
      by_cases hL : L = 1
      · subst hL
        rcases (by omega : r.1 = 0 ∨ r.1 = 1) with hr0 | hr1
        · simp [hr0]
        · simp [hr1]
      · simp [hL]
  have hsupp_eq : densitySupport p₀ = Set.univ := by ext x; simp [densitySupport_def, p₀]
  have hbdd : ∀ n k i, SatisfiesBoundedSupportDensity unifFin30 p₀ (pHat n k i) (1 / 29) 29 := by
    intro n k i; rw [satisfiesBoundedSupportDensity_def]
    refine ⟨by norm_num, hp₀_dens, fun ω ↦ ?_, fun ω ↦ ?_, fun _ _ ↦ by dsimp [p₀]; norm_num,
      fun _ _ _ ↦ by dsimp [pHat, pairEst]; split_ifs <;> norm_num⟩
    · rw [isDensityWithRespectTo_iff]
      refine ⟨measurable_of_countable _,
        fun _ ↦ by dsimp [pHat, pairEst]; split_ifs <;> norm_num, ?_⟩
      dsimp [pHat]; split_ifs <;> first | exact hpairEst_int _ | exact hp₀_dens.integral_eq_one
    · rw [hsupp_eq, setIntegral_univ]
      dsimp [pHat]; split_ifs <;> first | exact hpairEst_int _ | exact hp₀_dens.integral_eq_one
  have hpairEst_int_supp (y : Fin 30) : ∫ x in densitySupport p₀, pairEst y x ∂unifFin30 = 1 := by
    rw [hsupp_eq, setIntegral_univ]; exact hpairEst_int y
  have hsingle_id : ∀ n k i, k ≤ i → i ≤ n →
      ∫ ω, (pHat n k i ω (X i ω) / p₀ (X i ω)) ∂P_inf = 1 := by
    intro n k i hki hin
    rw [show (fun ω ↦ pHat n k i ω (X i ω) / p₀ (X i ω)) = fun ω ↦ pHat n k i ω (X i ω) by
      ext ω; simp [p₀]]
    by_cases hnk : n = k + 1
    · subst hnk
      rcases (by omega : i = k ∨ i = k + 1) with hi_eq | hi_eq
      · subst hi_eq
        rw [show (fun ω ↦ pHat (i + 1) i i ω (X i ω)) =
            fun ω ↦ pairEst (X (i + 1) ω) (X i ω) / p₀ (X i ω) by ext ω; simp [pHat, p₀, X]]
        refine integral_exp_looLLR_eq_one (hX_meas (i + 1)) (hX_meas i) (hind.indepFun (by omega))
          hp₀_dens (hlaw i) (measurable_of_countable _) hpairEst_int_supp ?_
        refine Integrable.mono' (integrable_const (29 : ℝ))
          (((measurable_of_countable (Function.uncurry pairEst)).comp
            ((hX_meas (i + 1)).prodMk (hX_meas i))).div_const 1).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            simp only [p₀, div_one, Real.norm_eq_abs, pairEst]; split_ifs <;> norm_num)
      · subst hi_eq
        rw [show (fun ω ↦ pHat (k + 1) k (k + 1) ω (X (k + 1) ω)) =
            fun ω ↦ pairEst (X k ω) (X (k + 1) ω) / p₀ (X (k + 1) ω) by ext ω; simp [pHat, p₀, X]]
        refine integral_exp_looLLR_eq_one (hX_meas k) (hX_meas (k + 1)) (hind.indepFun (by omega))
          hp₀_dens (hlaw (k + 1)) (measurable_of_countable _) hpairEst_int_supp ?_
        refine Integrable.mono' (integrable_const (29 : ℝ))
          (((measurable_of_countable (Function.uncurry pairEst)).comp
            ((hX_meas k).prodMk (hX_meas (k + 1)))).div_const 1).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            simp only [p₀, div_one, Real.norm_eq_abs, pairEst]; split_ifs <;> norm_num)
    · rw [show (fun ω ↦ pHat n k i ω (X i ω)) = fun _ ↦ 1 by ext ω; simp [pHat, hnk],
        integral_const, probReal_univ, smul_eq_mul, mul_one]
  refine ⟨P_inf, unifFin30, X, p₀, pHat, inferInstance, inferInstance, hX_meas, hind, hp₀_dens,
    hlaw, hwin, hbdd, hsingle_id, ?_⟩
  let b : ℝ := looThreshold (1 / 100) 1
  let τ : (ℕ → Fin 30) → WithTop ℕ := looCusumStoppingTime p₀ pHat X 1 b
  have hτ_meas : Measurable τ := measurable_of_isStoppingTime'
    (isStoppingTime_looCusumStoppingTime measurable_const hX_meas hwin 1 b)
  have hb_lt : b < 2 * Real.log 29 := by
    have hlog_eq : b = Real.log 800 := by
      dsimp [b]
      rw [looThreshold_def, Nat.cast_one,
        abs_of_nonpos (Real.log_nonpos (by norm_num) (by norm_num)),
        one_div, Real.log_inv, neg_neg, mul_one, ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have h2log : 2 * Real.log 29 = Real.log 841 := by
      rw [show (841 : ℝ) = 29 * 29 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring
    rw [hlog_eq, h2log]; exact Real.log_lt_log (by norm_num) (by norm_num)
  let E : ℕ → Set (ℕ → Fin 30) := fun j ↦ {ω | ω (2 * j + 1) ≠ ω (2 * j + 2)}
  have hE_prob (j : ℕ) : P_inf (E j) = 29 / 30 := by
    let Y : (ℕ → Fin 30) → Fin 30 × Fin 30 := fun ω ↦ (ω (2 * j + 1), ω (2 * j + 2))
    have hY_meas : Measurable Y := (hX_meas (2 * j + 1)).prodMk (hX_meas (2 * j + 2))
    have hmap : P_inf.map Y = unifFin30.prod unifFin30 := by
      have hind_pair := (indepFun_iff_map_prod_eq_prod_map_map (hX_meas _).aemeasurable
        (hX_meas _).aemeasurable).mp (hind.indepFun (i := 2 * j + 1) (j := 2 * j + 2) (by omega))
      rw [Measure.infinitePi_map_eval (fun _ ↦ unifFin30),
        Measure.infinitePi_map_eval (fun _ ↦ unifFin30)] at hind_pair
      exact hind_pair
    rw [show E j = Y ⁻¹' {p : Fin 30 × Fin 30 | p.1 ≠ p.2} from rfl,
      ← Measure.map_apply hY_meas MeasurableSet.of_discrete, hmap,
      Measure.prod_apply MeasurableSet.of_discrete]
    have hinner (x : Fin 30) :
        unifFin30 (Prod.mk x ⁻¹' {p : Fin 30 × Fin 30 | p.1 ≠ p.2}) = 29 / 30 := by
      have hset : (Prod.mk x ⁻¹' {p : Fin 30 × Fin 30 | p.1 ≠ p.2} : Set (Fin 30)) =
          (Finset.univ.erase x : Set (Fin 30)) := by ext y; simp [ne_comm]
      rw [hset, unifFin30, smul_apply, smul_eq_mul,
        Measure.count_apply_finset' MeasurableSet.of_discrete,
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
      simp [div_eq_mul_inv, mul_comm]
    simp_rw [hinner]; rw [lintegral_const, measure_univ, mul_one]
  have htail_sub (r : ℕ) :
      {ω | ((2 * r : ℕ) : WithTop ℕ) < τ ω} ⊆ ⋂ j ∈ Finset.range r, E j := by
    intro ω hω
    rw [Set.mem_iInter₂]
    intro j hj heq
    have hj_lt : j < r := Finset.mem_range.mp hj
    have hmem_range : 2 * j + 1 ∈ looWindowRange 1 (2 * j + 2) := by
      rw [mem_looWindowRange_iff]; omega
    have hsum : looWindowSum p₀ pHat X (2 * j + 2) (2 * j + 1) ω = 2 * Real.log 29 := by
      have hIcc : Finset.Icc (2 * j + 1) (2 * j + 2) = {2 * j + 1, 2 * j + 2} := by
        ext t; simp [Finset.mem_Icc]; omega
      have hstep : 2 * j + 2 = (2 * j + 1) + 1 := by omega
      rw [looWindowSum_def, hIcc, Finset.sum_pair (by omega), looLLR_def, looLLR_def]
      simp [pHat, hstep, pairEst, X, heq, p₀]; ring
    have hτ_le : τ ω ≤ ((2 * j + 2 : ℕ) : WithTop ℕ) :=
      looCusumStoppingTime_le_iff.mpr ⟨2 * j + 2, le_rfl, 2 * j + 1, hmem_range, by linarith⟩
    have hlt_nat : 2 * r < 2 * j + 2 := WithTop.coe_lt_coe.mp (lt_of_lt_of_le hω hτ_le)
    omega
  have hE_indep_prod (r : ℕ) : P_inf (⋂ j ∈ Finset.range r, E j) = (29 / 30 : ℝ≥0∞) ^ r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.range_add_one, Finset.set_biInter_insert]
      let mCur : MeasurableSpace (ℕ → Fin 30) :=
        ⨆ i ∈ ({2 * r + 1, 2 * r + 2} : Set ℕ), MeasurableSpace.comap (X i) inferInstance
      let mPrev : MeasurableSpace (ℕ → Fin 30) :=
        ⨆ i ∈ {i : ℕ | i ≤ 2 * r}, MeasurableSpace.comap (X i) inferInstance
      have hind_step : Indep mCur mPrev P_inf := by
        refine indep_iSup_of_disjoint (fun i ↦ (hX_meas i).comap_le) hind ?_
        rw [Set.disjoint_left]; intro i hi1 hi2; rw [Set.mem_ofPred_eq] at hi2
        rcases hi1 with rfl | rfl <;> omega
      have hEr_meas : MeasurableSet[mCur] (E r) := by
        have h1 : Measurable[mCur] (X (2 * r + 1)) := measurable_iff_comap_le.mpr
          (le_biSup (fun i ↦ MeasurableSpace.comap (X i) inferInstance) (Set.mem_insert _ _))
        have h2 : Measurable[mCur] (X (2 * r + 2)) := measurable_iff_comap_le.mpr
          (le_biSup (fun i ↦ MeasurableSpace.comap (X i) inferInstance)
            (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        exact (h1.prodMk h2) (MeasurableSet.of_discrete (s := {p : Fin 30 × Fin 30 | p.1 ≠ p.2}))
      have hprev_meas : MeasurableSet[mPrev] (⋂ j ∈ Finset.range r, E j) := by
        refine Finset.measurableSet_biInter (Finset.range r) fun j hj ↦ ?_
        have hj_lt : j < r := Finset.mem_range.mp hj
        have h1 : Measurable[mPrev] (X (2 * j + 1)) := measurable_iff_comap_le.mpr
          (le_biSup (fun i ↦ MeasurableSpace.comap (X i) inferInstance)
            (show 2 * j + 1 ≤ 2 * r by omega))
        have h2 : Measurable[mPrev] (X (2 * j + 2)) := measurable_iff_comap_le.mpr
          (le_biSup (fun i ↦ MeasurableSpace.comap (X i) inferInstance)
            (show 2 * j + 2 ≤ 2 * r by omega))
        exact (h1.prodMk h2) (MeasurableSet.of_discrete (s := {p : Fin 30 × Fin 30 | p.1 ≠ p.2}))
      rw [(Indep_iff _ _ _).mp hind_step _ _ hEr_meas hprev_meas, hE_prob r, ih, pow_succ']
  have harl_le_60 : preChangeARL P_inf τ ≤ 60 := by
    have hstep1 : preChangeARL P_inf τ ≤
        ∑' r : ℕ, (2 : ℝ≥0∞) * P_inf {ω | ((2 * r : ℕ) : WithTop ℕ) < τ ω} := by
      have hterm (r : ℕ) :
          (2 : ℝ≥0∞) * P_inf {ω | ((2 * r : ℕ) : WithTop ℕ) < τ ω} =
            ∫⁻ ω, {s : WithTop ℕ | ((2 * r : ℕ) : WithTop ℕ) < s}.indicator
              (fun _ ↦ (2 : ℝ≥0∞)) (τ ω) ∂P_inf := by
        have hmeas_lt : MeasurableSet {ω | ((2 * r : ℕ) : WithTop ℕ) < τ ω} :=
          hτ_meas measurableSet_Ioi
        have hcomp :
            (fun ω ↦ {s : WithTop ℕ | ((2 * r : ℕ) : WithTop ℕ) < s}.indicator
              (fun _ ↦ (2 : ℝ≥0∞)) (τ ω)) =
            {ω | ((2 * r : ℕ) : WithTop ℕ) < τ ω}.indicator (fun _ ↦ (2 : ℝ≥0∞)) := by
          ext ω; by_cases h : ((2 * r : ℕ) : WithTop ℕ) < τ ω
          · rw [Set.indicator_of_mem (show τ ω ∈ {s | _ < s} from h),
              Set.indicator_of_mem (show ω ∈ {ω | _ < τ ω} from h)]
          · rw [Set.indicator_of_notMem (show τ ω ∉ {s | _ < s} from h),
              Set.indicator_of_notMem (show ω ∉ {ω | _ < τ ω} from h)]
        rw [hcomp, lintegral_indicator hmeas_lt, lintegral_const, Measure.restrict_apply_univ]
      simp_rw [hterm]
      have hlint_eq :
          ∫⁻ ω, (∑' r : ℕ, {s : WithTop ℕ | ((2 * r : ℕ) : WithTop ℕ) < s}.indicator
            (fun _ ↦ (2 : ℝ≥0∞)) (τ ω)) ∂P_inf =
          ∑' r : ℕ, ∫⁻ ω, {s : WithTop ℕ | ((2 * r : ℕ) : WithTop ℕ) < s}.indicator
            (fun _ ↦ (2 : ℝ≥0∞)) (τ ω) ∂P_inf :=
        lintegral_tsum fun r ↦
          ((measurable_const.indicator measurableSet_Ioi).comp hτ_meas).aemeasurable
      rw [← hlint_eq, preChangeARL_def]
      exact lintegral_mono fun ω ↦ toENNReal_le_two_mul_tsum_even (τ ω)
    have hgeom : ∑' r : ℕ, (29 / 30 : ℝ≥0∞) ^ r = 30 := by
      rw [ENNReal.tsum_geometric]
      have hsub : (1 : ℝ≥0∞) - 29 / 30 = 1 / 30 := by
        have h1 : (29 / 30 : ℝ≥0∞) = ENNReal.ofReal (29 / 30) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
        rw [← ENNReal.ofReal_one, h1, ← ENNReal.ofReal_sub _ (by norm_num),
          show (1 : ℝ) - 29 / 30 = 1 / 30 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num
      rw [hsub]; simp
    calc preChangeARL P_inf τ
        ≤ ∑' r : ℕ, (2 : ℝ≥0∞) * P_inf {ω | ((2 * r : ℕ) : WithTop ℕ) < τ ω} := hstep1
      _ = (2 : ℝ≥0∞) * ∑' r : ℕ, P_inf {ω | ((2 * r : ℕ) : WithTop ℕ) < τ ω} :=
          ENNReal.tsum_mul_left
      _ ≤ (2 : ℝ≥0∞) * ∑' r : ℕ, (29 / 30 : ℝ≥0∞) ^ r := by
          gcongr with r; rw [← hE_indep_prod r]; exact measure_mono (htail_sub r)
      _ = 60 := by rw [hgeom]; norm_num
  exact lt_of_le_of_lt harl_le_60
    (by rw [show ENNReal.ofReal ((1 / 100 : ℝ)⁻¹) = 100 by norm_num]; norm_num)

end DiscrepancyCounterexample

end Papers.arxiv_2211_00223
