module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaki Bhattacharya, Stanislav Volkov,
   "Recurrence and transience of Rademacher series", arXiv:2205.14996,
   https://arxiv.org/abs/2205.14996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.ReflectionPrinciple.RunningMax
public import Mathlib.Probability.CDF
public import Papers.arxiv_2205_14996.Basic

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Zero-Crossings and Running Maxima of $\mathbf{a}$-Walks

This module establishes Proposition `prop:Saty`, Theorem `th:saty`, and Lemma `lem:CLT` from
Section 1 of Bhattacharya and Volkov (`arXiv:2205.14996`):

1. **Stochastic domination of hitting times** (Section 1, Proposition `prop:Saty`;
   `hittingNonposTime_le_srwHittingLeNegTime`, `prob_hittingNonposTime_gt_le`): for non-decreasing
   positive weights $a_k$, the first passage time $\tau$ to $(-\infty, 0]$ from level $A > 0$ is
   stochastically dominated by the simple random walk hitting time $\tilde\tau$ of
   $(-\infty, -\lceil A / a_m\rceil]$.
2. **Infinitely many sign changes** (Section 1, Theorem `th:saty`;
   `ae_frequently_aWalk_pos_and_neg`): for any non-decreasing sequence of positive weights $a_k$,
   the $\mathbf{a}$-walk is both strictly positive and strictly negative infinitely often almost
   surely.
3. **Asymptotic running-maximum tail for simple symmetric random walk** (Section 1,
   Lemma `lem:CLT`; `tendsto_prob_max_srw_ge`): if $L_k \to \infty$, $y_k \to \infty$, and
   $y_k / \sqrt{L_k} \to r > 0$, then $\mathbb{P}(\max_{1 \le i \le L_k} T_i \ge y_k) \to
   2 \mathbb{P}(\eta \ge r) = 2 - 2\Phi(r)$ for $\eta \sim \mathcal{N}(0, 1)$.

## Main declarations

- `Papers.arxiv_2205_14996.shiftedWalk`, `Papers.arxiv_2205_14996.srwWalk`: shifted
  $\mathbf{a}$-walk and simple symmetric random walk block increments.
- `Papers.arxiv_2205_14996.hittingNonposTime`, `Papers.arxiv_2205_14996.srwHittingLeNegTime`:
  first passage times to $(-\infty, 0]$ and $(-\infty, -r]$ in `WithTop ℕ`.
- `Papers.arxiv_2205_14996.hittingNonposTime_le_srwHittingLeNegTime`,
  `Papers.arxiv_2205_14996.prob_hittingNonposTime_gt_le`: pathwise coupling and stochastic
  domination of hitting times (Proposition `prop:Saty`).
- `Papers.arxiv_2205_14996.ae_frequently_aWalk_pos_and_neg`: almost-sure infinitely many
  positive and negative visits for monotone positive weights (Theorem `th:saty`).
- `Papers.arxiv_2205_14996.tendsto_prob_max_srw_ge`: Gaussian limit for the running maximum of
  simple symmetric random walk (Lemma `lem:CLT`).

## Source correspondence

- `main.tex` (`arXiv:2205.14996`, Section 1):
  - Proposition `prop:Saty`: `shiftedWalk`, `srwWalk`, `hittingNonposTime`,
    `srwHittingLeNegTime`, `hittingNonposTime_le_srwHittingLeNegTime`,
    `prob_hittingNonposTime_gt_le`.
  - Theorem `th:saty`: `ae_frequently_aWalk_pos_and_neg`.
  - Lemma `lem:CLT`: `tendsto_prob_max_srw_ge`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2205_14996

/-! ### Proposition `prop:Saty`, Theorem `th:saty`, and Lemma `lem:CLT` -/

section HittingAndRunningMax

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Shifted $\mathbf{a}$-walk starting at level `A` after step `m`:
$A + \sum_{j=0}^{k-1} a_{m+j} X_{m+j}$. -/
def shiftedWalk (a : ℕ → ℝ) (m : ℕ) (A : ℝ) (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  A + ∑ j ∈ Finset.range k, a (m + j) * X (m + j) ω

/-- Definitional unfolding of `shiftedWalk`. -/
theorem shiftedWalk_def (a : ℕ → ℝ) (m : ℕ) (A : ℝ) (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    shiftedWalk a m A X k ω = A + ∑ j ∈ Finset.range k, a (m + j) * X (m + j) ω :=
  rfl

/-- Simple symmetric random walk block increment $\sum_{j=0}^{k-1} X_{m+j}$. -/
def srwWalk (X : ℕ → Ω → ℝ) (m : ℕ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range k, X (m + j) ω

/-- Definitional unfolding of `srwWalk`. -/
theorem srwWalk_def (X : ℕ → Ω → ℝ) (m : ℕ) (k : ℕ) (ω : Ω) :
    srwWalk X m k ω = ∑ j ∈ Finset.range k, X (m + j) ω :=
  rfl

/-- First passage time $\tau = \inf\{k \ge 0 : A + \sum_{j=0}^{k-1} a_{m+j} X_{m+j} \le 0\}$
in `WithTop ℕ`. -/
noncomputable def hittingNonposTime (a : ℕ → ℝ) (m : ℕ) (A : ℝ) (X : ℕ → Ω → ℝ)
    (ω : Ω) : WithTop ℕ :=
  sInf {t : WithTop ℕ | ∃ k : ℕ, (k : WithTop ℕ) = t ∧ shiftedWalk a m A X k ω ≤ 0}

/-- First passage time $\tilde\tau = \inf\{k \ge 0 : \sum_{j=0}^{k-1} X_{m+j} \le -r\}$
in `WithTop ℕ`. -/
noncomputable def srwHittingLeNegTime (X : ℕ → Ω → ℝ) (m : ℕ) (r : ℕ)
    (ω : Ω) : WithTop ℕ :=
  sInf {t : WithTop ℕ | ∃ k : ℕ, (k : WithTop ℕ) = t ∧ srwWalk X m k ω ≤ -(r : ℝ)}

/-- Characterization of `{n < hittingNonposTime a m A X ω}` as strict positivity on `0..n`. -/
theorem lt_hittingNonposTime_iff (a : ℕ → ℝ) (m : ℕ) (A : ℝ) (X : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    (n : WithTop ℕ) < hittingNonposTime a m A X ω ↔
      ∀ k ≤ n, 0 < shiftedWalk a m A X k ω := by
  constructor
  · intro hlt k hkn
    by_contra hle
    have hmem : (k : WithTop ℕ) ∈
        {t : WithTop ℕ | ∃ j : ℕ, (j : WithTop ℕ) = t ∧ shiftedWalk a m A X j ω ≤ 0} :=
      ⟨k, rfl, not_lt.mp hle⟩
    have hle1 : hittingNonposTime a m A X ω ≤ (k : WithTop ℕ) := csInf_le (OrderBot.bddBelow _) hmem
    have hle2 : (k : WithTop ℕ) ≤ (n : WithTop ℕ) := Nat.cast_le.mpr hkn
    exact not_lt_of_ge (hle1.trans hle2) hlt
  · intro hpos
    have hlb : ((n + 1 : ℕ) : WithTop ℕ) ≤ hittingNonposTime a m A X ω := by
      refine le_sInf ?_
      rintro t ⟨k, rfl, hk⟩
      have hgt : n < k := by
        by_contra hle
        exact not_le_of_gt (hpos k (not_lt.mp hle)) hk
      exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt hgt)
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)) hlb

/-- Characterization of `{n < srwHittingLeNegTime X m r ω}` as staying strictly above `-r`
on `0..n`. -/
theorem lt_srwHittingLeNegTime_iff (X : ℕ → Ω → ℝ) (m r n : ℕ) (ω : Ω) :
    (n : WithTop ℕ) < srwHittingLeNegTime X m r ω ↔
      ∀ k ≤ n, -(r : ℝ) < srwWalk X m k ω := by
  constructor
  · intro hlt k hkn
    by_contra hle
    have hmem : (k : WithTop ℕ) ∈
        {t : WithTop ℕ | ∃ j : ℕ, (j : WithTop ℕ) = t ∧ srwWalk X m j ω ≤ -(r : ℝ)} :=
      ⟨k, rfl, not_lt.mp hle⟩
    have hle1 : srwHittingLeNegTime X m r ω ≤ (k : WithTop ℕ) := sInf_le hmem
    have hle2 : (k : WithTop ℕ) ≤ (n : WithTop ℕ) := WithTop.coe_le_coe.mpr hkn
    exact not_lt_of_ge (hle1.trans hle2) hlt
  · intro hgt
    have hlb : ((n + 1 : ℕ) : WithTop ℕ) ≤ srwHittingLeNegTime X m r ω := by
      refine le_sInf ?_
      rintro t ⟨k, rfl, hk⟩
      have hlt_k : n < k := by
        by_contra hle
        exact not_le_of_gt (hgt k (not_lt.mp hle)) hk
      exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt hlt_k)
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)) hlb

private lemma abel_sum_weighted_le {w : ℕ → ℝ} (hw_mono : Monotone w) {y : ℕ → ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hsuff_neg : ∀ j < k, ∑ i ∈ Finset.Ico j k, y i ≤ 0) :
    ∑ j ∈ Finset.range k, w j * y j ≤ w 0 * ∑ i ∈ Finset.range k, y i := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hw_tel : ∀ j : ℕ, w j = w 0 + ∑ r ∈ Finset.range j, (w (r + 1) - w r) := by
    intro j
    induction j with
    | zero => simp
    | succ j ihj => rw [Finset.sum_range_succ, ← add_assoc, ← ihj]; ring
  have h_id : ∑ j ∈ Finset.range (k' + 1), w j * y j =
      w 0 * (∑ i ∈ Finset.range (k' + 1), y i) +
        ∑ r ∈ Finset.range k', (w (r + 1) - w r) * ∑ i ∈ Finset.Ico (r + 1) (k' + 1), y i := by
    calc ∑ j ∈ Finset.range (k' + 1), w j * y j
        = ∑ j ∈ Finset.range (k' + 1),
            (w 0 + ∑ r ∈ Finset.range j, (w (r + 1) - w r)) * y j := by
            refine Finset.sum_congr rfl fun j _ ↦ by rw [← hw_tel j]
      _ = ∑ j ∈ Finset.range (k' + 1),
            (w 0 * y j + ∑ r ∈ Finset.range j, (w (r + 1) - w r) * y j) := by
            refine Finset.sum_congr rfl fun j _ ↦ by rw [add_mul, Finset.sum_mul]
      _ = (∑ j ∈ Finset.range (k' + 1), w 0 * y j) +
            ∑ j ∈ Finset.range (k' + 1), ∑ r ∈ Finset.range j, (w (r + 1) - w r) * y j :=
            Finset.sum_add_distrib
      _ = w 0 * (∑ i ∈ Finset.range (k' + 1), y i) +
            ∑ r ∈ Finset.range k', (w (r + 1) - w r) * ∑ i ∈ Finset.Ico (r + 1) (k' + 1), y i := by
            rw [← Finset.mul_sum]
            congr 1
            have hswap :
                (∑ j ∈ Finset.range (k' + 1), ∑ r ∈ Finset.range j, (w (r + 1) - w r) * y j) =
                  ∑ p ∈ (Finset.range (k' + 1)).sigma Finset.range,
                    (w (p.2 + 1) - w p.2) * y p.1 := Finset.sum_sigma' _ _ _
            have hswap2 :
                (∑ r ∈ Finset.range k', (w (r + 1) - w r) *
                  ∑ i ∈ Finset.Ico (r + 1) (k' + 1), y i) =
                  ∑ q ∈ (Finset.range k').sigma (fun r ↦ Finset.Ico (r + 1) (k' + 1)),
                    (w (q.1 + 1) - w q.1) * y q.2 := by
              simp_rw [Finset.mul_sum]
              exact Finset.sum_sigma' _ _ _
            rw [hswap, hswap2]
            refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
            · intro p hp
              simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
              omega
            · intro p₁ _ p₂ _ h
              obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
              exact Sigma.ext (eq_of_heq h2) (heq_of_eq h1)
            · rintro ⟨q1, q2⟩ hq
              simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hq ⊢
              exact ⟨⟨q2, q1⟩, ⟨by dsimp only; omega, by dsimp only; omega⟩, rfl⟩
            · intro _ _; rfl
  rw [h_id]
  have hnonpos : ∑ r ∈ Finset.range k',
      (w (r + 1) - w r) * ∑ i ∈ Finset.Ico (r + 1) (k' + 1), y i ≤ 0 := by
    refine Finset.sum_nonpos fun r hr ↦ ?_
    have hr_lt : r + 1 < k' + 1 := by simp only [Finset.mem_range] at hr; omega
    exact mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (hw_mono (Nat.le_succ r))) (hsuff_neg (r + 1) hr_lt)
  linarith

/-- Pathwise coupling inequality for Proposition `prop:Saty`: if `a` is non-decreasing with
`a m > 0`, `A > 0`, `r = Nat.ceil (A / a m)`, and `X (m + j) ω ∈ {-1, 1}` for all `j`, then
`hittingNonposTime a m A X ω ≤ srwHittingLeNegTime X m r ω`. -/
theorem hittingNonposTime_le_srwHittingLeNegTime {a : ℕ → ℝ} (ha_mono : Monotone a)
    {m : ℕ} (ham : 0 < a m) {A : ℝ} (hA : 0 < A) {X : ℕ → Ω → ℝ} {ω : Ω}
    (hpm : ∀ j : ℕ, X (m + j) ω = 1 ∨ X (m + j) ω = -1) :
    hittingNonposTime a m A X ω ≤ srwHittingLeNegTime X m (Nat.ceil (A / a m)) ω := by
  classical
  let r : ℕ := Nat.ceil (A / a m)
  have hr_pos : 1 ≤ r := Nat.ceil_pos.mpr (div_pos hA ham)
  refine le_sInf ?_
  rintro t ⟨N, rfl, hN⟩
  have hex : ∃ k : ℕ, k ≤ N ∧ srwWalk X m k ω ≤ -(r : ℝ) := ⟨N, le_rfl, hN⟩
  let k₀ : ℕ := Nat.find hex
  have hk₀_spec : k₀ ≤ N ∧ srwWalk X m k₀ ω ≤ -(r : ℝ) := Nat.find_spec hex
  have hk₀_pos : 1 ≤ k₀ := by
    by_contra h0
    have hk0 : k₀ = 0 := by omega
    have hs0 : srwWalk X m 0 ω = 0 := by simp [srwWalk]
    rw [hk0, hs0] at hk₀_spec
    have : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr_pos
    linarith [hk₀_spec.2]
  have hk₀_min : ∀ j < k₀, -(r : ℝ) < srwWalk X m j ω := by
    intro j hj
    by_contra hle
    exact Nat.find_min hex hj ⟨le_trans (le_of_lt hj) hk₀_spec.1, not_lt.mp hle⟩
  have hwalk_int : ∀ j : ℕ, ∃ z : ℤ, srwWalk X m j ω = (z : ℝ) := by
    intro j
    induction j with
    | zero => exact ⟨0, by simp [srwWalk]⟩
    | succ j ih =>
        obtain ⟨z, hz⟩ := ih
        have hs : srwWalk X m (j + 1) ω = srwWalk X m j ω + X (m + j) ω := by
          simp [srwWalk, Finset.sum_range_succ]
        rcases hpm j with h1 | hm1
        · exact ⟨z + 1, by rw [hs, hz, h1]; push_cast; ring⟩
        · exact ⟨z - 1, by rw [hs, hz, hm1]; push_cast; ring⟩
  have h_eq_neg_r : srwWalk X m k₀ ω = -(r : ℝ) := by
    have hpred := hk₀_min (k₀ - 1) (by omega)
    obtain ⟨z, hz⟩ := hwalk_int (k₀ - 1)
    have hpred_int : -(r : ℤ) + 1 ≤ z := by
      have hlt_z : ((-(r : ℤ) : ℤ) : ℝ) < (z : ℝ) := by
        push_cast; linarith [hpred, hz]
      have : -(r : ℤ) < z := Int.cast_lt.mp hlt_z
      omega
    have hpred_ge : -(r : ℝ) + 1 ≤ srwWalk X m (k₀ - 1) ω := by
      rw [hz]; exact_mod_cast hpred_int
    have hstep : srwWalk X m k₀ ω = srwWalk X m (k₀ - 1) ω + X (m + (k₀ - 1)) ω := by
      have hk_eq : (k₀ - 1) + 1 = k₀ := by omega
      conv_lhs => rw [← hk_eq]
      simp [srwWalk, Finset.sum_range_succ]
    rcases hpm (k₀ - 1) with h1 | hm1
    · rw [h1] at hstep
      linarith [hk₀_spec.2]
    · rw [hm1] at hstep
      linarith [hk₀_spec.2]
  have hsuff_neg : ∀ j < k₀, ∑ i ∈ Finset.Ico j k₀, X (m + i) ω ≤ 0 := by
    intro j hj
    have hsplit := Finset.sum_range_add_sum_Ico (fun i ↦ X (m + i) ω) (le_of_lt hj)
    change srwWalk X m j ω + ∑ i ∈ Finset.Ico j k₀, X (m + i) ω = srwWalk X m k₀ ω at hsplit
    linarith [hk₀_min j hj, h_eq_neg_r]
  have habel := abel_sum_weighted_le (w := fun j ↦ a (m + j))
    (fun i j hij ↦ ha_mono (Nat.add_le_add_left hij m)) hk₀_pos hsuff_neg
  simp only [Nat.add_zero] at habel
  have hceil_le : A ≤ (r : ℝ) * a m := by
    have := (div_le_iff₀ ham).mp (Nat.le_ceil (A / a m))
    linarith
  have hshifted_le : shiftedWalk a m A X k₀ ω ≤ 0 := by
    dsimp [shiftedWalk]
    have hsrw : (∑ i ∈ Finset.range k₀, X (m + i) ω) = -(r : ℝ) := h_eq_neg_r
    rw [hsrw] at habel
    nlinarith
  have hmem : (k₀ : WithTop ℕ) ∈
      {u : WithTop ℕ | ∃ j : ℕ, (j : WithTop ℕ) = u ∧ shiftedWalk a m A X j ω ≤ 0} :=
    ⟨k₀, rfl, hshifted_le⟩
  exact (sInf_le hmem).trans (WithTop.coe_le_coe.mpr hk₀_spec.1)

/-- **Proposition 1 (`prop:Saty`)** (Section 1): for a non-decreasing sequence `a` with
`a m > 0` and any `A > 0`, the hitting time `τ = hittingNonposTime a m A X` is stochastically
dominated by `τ̃ = srwHittingLeNegTime X m ⌈A / a m⌉`: `P.real {n < τ} ≤ P.real {n < τ̃}` for
all `n : ℕ`. -/
theorem prob_hittingNonposTime_gt_le {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {a : ℕ → ℝ} (ha_mono : Monotone a)
    {m : ℕ} (ham : 0 < a m) {A : ℝ} (hA : 0 < A) (n : ℕ) :
    P.real {ω | (n : WithTop ℕ) < hittingNonposTime a m A X ω} ≤
      P.real {ω | (n : WithTop ℕ) < srwHittingLeNegTime X m (Nat.ceil (A / a m)) ω} := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have h_ae : ∀ᵐ ω ∂P, ∀ j : ℕ, X (m + j) ω = 1 ∨ X (m + j) ω = -1 :=
    ae_all_iff.mpr fun j ↦ hX.ae_eq_one_or_neg_one (m + j)
  have h_ae_sub : ∀ᵐ ω ∂P,
      ω ∈ {ω | (n : WithTop ℕ) < hittingNonposTime a m A X ω} →
        ω ∈ {ω | (n : WithTop ℕ) < srwHittingLeNegTime X m (Nat.ceil (A / a m)) ω} := by
    filter_upwards [h_ae] with ω hω hlt
    exact lt_of_lt_of_le hlt (hittingNonposTime_le_srwHittingLeNegTime ha_mono ham hA hω)
  exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae h_ae_sub)

private lemma gaussianReal_std_singleton (c : ℝ) : (gaussianReal 0 1) {c} = 0 :=
  gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton c)

private lemma continuous_gaussianReal_std_Ici :
    Continuous (fun c : ℝ ↦ (gaussianReal 0 1).real (Set.Ici c)) := by
  have h_eq : (fun c : ℝ ↦ (gaussianReal 0 1).real (Set.Ici c)) =
      fun c : ℝ ↦ 1 - cdf (gaussianReal 0 1) c := by
    ext c
    have h_compl : (gaussianReal 0 1).real (Set.Ici c) +
        (gaussianReal 0 1).real (Set.Iio c) = 1 := by
      rw [← measureReal_union (Set.disjoint_left.mpr fun _ hx hy ↦ not_le_of_gt hy hx)
        measurableSet_Iio, Set.Ici_union_Iio, probReal_univ]
    have h_iio : (gaussianReal 0 1).real (Set.Iio c) = (gaussianReal 0 1).real (Set.Iic c) := by
      have : Set.Iic c = Set.Iio c ∪ {c} := (Set.Iio_union_right).symm
      rw [this, measureReal_union (Set.disjoint_singleton_right.mpr (lt_irrefl c))
        (measurableSet_singleton c)]
      simp [Measure.real, gaussianReal_std_singleton]
    rw [cdf_eq_real, ← h_iio]
    linarith
  rw [h_eq]
  refine continuous_const.sub ?_
  rw [continuous_iff_continuousAt]
  intro c
  have hrc : ContinuousWithinAt (cdf (gaussianReal 0 1)) (Set.Ici c) c :=
    (cdf (gaussianReal 0 1)).right_continuous c
  have hlc : ContinuousWithinAt (cdf (gaussianReal 0 1)) (Set.Iic c) c := by
    have hlim : ContinuousWithinAt (cdf (gaussianReal 0 1)) (Set.Iio c) c := by
      have htl := (cdf (gaussianReal 0 1)).mono.tendsto_leftLim c
      have hj : Function.leftLim (cdf (gaussianReal 0 1)) c = cdf (gaussianReal 0 1) c := by
        have hmeas : ENNReal.ofReal (cdf (gaussianReal 0 1) c -
            Function.leftLim (cdf (gaussianReal 0 1)) c) = (gaussianReal 0 1) {c} := by
          rw [← (cdf (gaussianReal 0 1)).measure_singleton c, measure_cdf]
        rw [gaussianReal_std_singleton, ENNReal.ofReal_eq_zero] at hmeas
        have hmono : Function.leftLim (cdf (gaussianReal 0 1)) c ≤ cdf (gaussianReal 0 1) c :=
          (cdf (gaussianReal 0 1)).mono.leftLim_le le_rfl
        linarith
      rwa [hj] at htl
    exact continuousWithinAt_Iio_iff_Iic.mp hlim
  exact continuousAt_iff_continuous_left_right.mpr ⟨hlc, hrc⟩

private lemma tendsto_prob_srw_scaled_ge {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) (m : ℕ) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) (c : ℝ) :
    Tendsto (fun k ↦ P.real {ω | c ≤ srwWalk X m (L k) ω / Real.sqrt (L k)}) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Ici c))) := by
  let w : ℕ → Fin 1 → ℕ → ℝ := fun k _ i ↦ if i < L k then (Real.sqrt (L k))⁻¹ else 0
  have h_cov : ⋃ n : ℕ, (Finset.range n : Set ℕ) = Set.univ := by
    ext i; simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_range, Set.mem_univ, iff_true]
    exact ⟨i + 1, Nat.lt_succ_self i⟩
  have hw_sum : ∀ k (j : Fin 1), Summable fun i ↦ w k j i ^ 2 := fun k _ ↦
    summable_of_ne_finset_zero (s := Finset.range (L k)) fun i hi ↦ by
      rw [Finset.mem_range] at hi; simp [w, hi]
  have hvar : ∀ j : Fin 1, Tendsto (fun k ↦ ∑' i, w k j i ^ 2) atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    intro _
    have h_ev : ∀ᶠ k in atTop, ∑' i, w k 0 i ^ 2 = 1 := by
      filter_upwards [(tendsto_atTop.mp hL) 1] with k hk
      rw [tsum_eq_sum (s := Finset.range (L k)) fun i hi ↦ by
        rw [Finset.mem_range] at hi; simp [w, hi]]
      have hsum : ∑ i ∈ Finset.range (L k), w k 0 i ^ 2 =
          ∑ _ ∈ Finset.range (L k), ((L k : ℝ))⁻¹ := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        simp [w, hi, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hLk_pos : (0 : ℝ) < L k := Nat.cast_pos.mpr (by omega)
      exact mul_inv_cancel₀ hLk_pos.ne'
    exact tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm)
  have hcov : ∀ j l : Fin 1, j ≠ l → Tendsto (fun k ↦ ∑' i, w k j i * w k l i) atTop (𝓝 0) :=
    fun j l hjl ↦ absurd (Subsingleton.elim j l) hjl
  have hmax : ∀ j : Fin 1, ∀ ε > 0, ∀ᶠ k in atTop, ∀ i, |w k j i| ≤ ε := by
    intro _ ε hε
    have h_lim : Tendsto (fun k ↦ (Real.sqrt (L k))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.comp hL))
    filter_upwards [(tendsto_order.mp h_lim).2 ε hε] with k hk i
    dsimp [w]; split_ifs
    · rw [abs_of_nonneg (by positivity)]; exact hk.le
    · simpa using hε.le
  have hport := (tendsto_prob_forall_rademacherSeriesVec_ge 1 Finset.range_mono h_cov
    (fun _ _ ↦ 0) w 0 1 (by norm_num) hw_sum (fun _ ↦ tendsto_const_nhds) hvar hcov hmax c).1
  have hshift : IsRademacherSeq (fun j ω ↦ X (m + j) ω) P :=
    hX.comp_injective fun i j h ↦ by omega
  have h_eq_fn : (fun k ↦ P.real {ω | c ≤ srwWalk X m (L k) ω / Real.sqrt (L k)}) =
      (fun k ↦ (rademacherSeqMeasure ℕ).real
        {ξ : RademacherSeq ℕ |
          ∀ j : Fin 1, c ≤ 0 + rademacherSeries ℕ Finset.range (w k j) ξ}) := by
    ext k
    let S_k : Set (RademacherSeq ℕ) :=
      {ξ | ∀ j : Fin 1, c ≤ 0 + rademacherSeries ℕ Finset.range (w k j) ξ}
    have hS_k_meas : MeasurableSet S_k := by
      have : S_k = {ξ | c ≤ 0 + rademacherSeries ℕ Finset.range (w k 0) ξ} := by
        ext ξ; simp [S_k]
      rw [this]
      exact measurableSet_le measurable_const
        (measurable_const.add (measurable_rademacherSeries ℕ Finset.range (w k 0)))
    have h_series_eq : ∀ ξ : RademacherSeq ℕ,
        rademacherSeries ℕ Finset.range (w k 0) ξ =
          (∑ i ∈ Finset.range (L k), ξ i) / Real.sqrt (L k) := by
      intro ξ
      rw [rademacherSeries_def]
      have h_ev : ∀ᶠ r in atTop, ∑ i ∈ Finset.range r, w k 0 i * ξ i =
          (∑ i ∈ Finset.range (L k), ξ i) / Real.sqrt (L k) := by
        filter_upwards [eventually_ge_atTop (L k)] with r hr
        rw [← Finset.sum_subset (Finset.range_mono hr) fun i _ hi ↦ by
          rw [Finset.mem_range] at hi; simp [w, hi]]
        have hsum : ∑ i ∈ Finset.range (L k), w k 0 i * ξ i =
            ∑ i ∈ Finset.range (L k), (Real.sqrt (L k))⁻¹ * ξ i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi; simp [w, hi]
        rw [hsum, ← Finset.mul_sum, div_eq_inv_mul]
      exact Tendsto.limUnder_eq (tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm))
    have hpre : {ω | c ≤ srwWalk X m (L k) ω / Real.sqrt (L k)} =
        (fun ω (j : ℕ) ↦ X (m + j) ω) ⁻¹' S_k := by
      ext ω
      simp only [S_k, Set.mem_preimage, Set.mem_ofPred_eq, Fin.forall_fin_one, zero_add,
        h_series_eq, srwWalk]
    rw [hpre]
    exact hshift.hasLaw_rademacherSeq.measureReal_eq hS_k_meas
  rw [h_eq_fn]
  simpa using hport

private lemma tendsto_prob_srw_max_ge_nat {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) (m : ℕ) {L M : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    (hM_pos : ∀ᶠ k in atTop, 1 ≤ M k) {r : ℝ}
    (hr : Tendsto (fun k ↦ (M k : ℝ) / Real.sqrt (L k)) atTop (𝓝 r)) :
    Tendsto (fun k ↦ P.real {ω | ∃ i ≤ L k, (M k : ℝ) ≤ srwWalk X m i ω}) atTop
      (𝓝 (2 * (gaussianReal 0 1).real (Set.Ici r))) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hhalf : (half : ℝ) = 1 / 2 := rfl
  let walkZ : (ℕ → Bool) → ℕ → ℤ :=
    fun ξ i ↦ 0 + ∑ j ∈ Finset.range i, TauCeti.Probability.binaryStep (ξ j)
  have hrefl : ∀ k, 1 ≤ L k → 1 ≤ M k →
      P.real {ω | ∃ i ≤ L k, (M k : ℝ) ≤ srwWalk X m i ω} =
        P.real {ω | (M k : ℝ) ≤ srwWalk X m (L k) ω} +
          P.real {ω | ((M k + 1 : ℕ) : ℝ) ≤ srwWalk X m (L k) ω} := by
    intro k _ hMk
    let ξ_map : Ω → ℕ → Bool := fun ω j ↦ decide (X (m + j) ω = 1)
    have hξ_law : HasLaw (fun ω ↦ walkZ (ξ_map ω))
        (TauCeti.Probability.markovChainLaw (Measure.dirac 0)
          (TauCeti.Probability.integerWalk half)) P := by
      have h_bern : HasLaw ξ_map
          (Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.bernoulliMeasure true false half)
          P := by
        have hdec_meas : Measurable (fun x : ℝ ↦ decide (x = 1)) := by
          have heq : (fun x : ℝ ↦ decide (x = 1)) = fun x : ℝ ↦ if x = 1 then true else false := by
            ext x; by_cases hx : x = 1 <;> simp [hx]
          rw [heq]
          exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
            measurable_const measurable_const
        have hind_bern : iIndepFun (fun (j : ℕ) (ω : Ω) ↦ ξ_map ω j) P :=
          (hX.2.1.precomp (fun i j h ↦ by omega)).comp
            (fun _ (x : ℝ) ↦ decide (x = 1)) (fun _ ↦ hdec_meas)
        have hmeas_bern : ∀ j : ℕ, Measurable (fun ω ↦ ξ_map ω j) :=
          fun j ↦ hdec_meas.comp (hX.1 (m + j))
        refine ⟨(measurable_pi_iff.mpr hmeas_bern).aemeasurable, ?_⟩
        rw [ProbabilityTheory.iIndepFun.map_fun_eq_infinitePi_map hmeas_bern hind_bern]
        congr 1; ext j s hs
        have hmap : P.map (fun ω ↦ ξ_map ω j) =
            (P.map (X (m + j))).map (fun x : ℝ ↦ decide (x = 1)) := by
          rw [Measure.map_map hdec_meas (hX.1 (m + j))]
          rfl
        have hhalf_nn : unitInterval.toNNReal half = (1 / 2 : ℝ≥0) := by
          ext; change (1 / 2 : ℝ) = 1 / 2; rfl
        have hsymm_nn : unitInterval.toNNReal (unitInterval.symm half) = (1 / 2 : ℝ≥0) := by
          ext; simp [half, unitInterval.coe_symm_eq]; norm_num
        rw [hmap, hX.2.2 (m + j), TauCeti.Probability.rademacherMeasure_eq,
          ProbabilityTheory.bernoulliMeasure_def, hhalf_nn, hsymm_nn]
        simp only [Measure.map_apply hdec_meas hs, add_apply, smul_apply,
          Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (hdec_meas hs)]
        have hdec_neg : decide ((-1 : ℝ) = 1) = false := by norm_num
        by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;>
          simp [ht, hf, hdec_neg, add_comm]
      exact (TauCeti.Probability.hasLaw_partialSums_binaryStep half 0).comp h_bern
    have h_ae_walk : ∀ᵐ ω ∂P, ∀ i : ℕ, srwWalk X m i ω = (walkZ (ξ_map ω) i : ℝ) := by
      have h_all : ∀ᵐ ω ∂P, ∀ j : ℕ, X (m + j) ω = 1 ∨ X (m + j) ω = -1 :=
        ae_all_iff.mpr fun j ↦ hX.ae_eq_one_or_neg_one (m + j)
      filter_upwards [h_all] with ω hω i
      simp only [srwWalk, walkZ, zero_add, Int.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases hω j with h1 | hm1
      · simp [ξ_map, h1, TauCeti.Probability.binaryStep_true]
      · simp [ξ_map, hm1, show ((-1 : ℝ) = 1) ↔ False by norm_num,
          TauCeti.Probability.binaryStep_false]
    have h1 : P.real {ω | ∃ i ≤ L k, (M k : ℝ) ≤ srwWalk X m i ω} =
        (TauCeti.Probability.markovChainLaw (Measure.dirac 0)
          (TauCeti.Probability.integerWalk half)).real
          {w : ℕ → ℤ | ∃ i ≤ L k, (M k : ℤ) ≤ w i} := by
      have hcongr : P.real {ω | ∃ i ≤ L k, (M k : ℝ) ≤ srwWalk X m i ω} =
          P.real {ω | ∃ i ≤ L k, (M k : ℤ) ≤ walkZ (ξ_map ω) i} := by
        refine measureReal_congr (Filter.eventuallyEqSet_iff.mpr ?_)
        filter_upwards [h_ae_walk] with ω hω
        simp only [hω]
        exact_mod_cast Iff.rfl
      rw [hcongr]
      have hmeas_set : MeasurableSet {w : ℕ → ℤ | ∃ i ≤ L k, (M k : ℤ) ≤ w i} := by
        have : {w : ℕ → ℤ | ∃ i ≤ L k, (M k : ℤ) ≤ w i} =
            ⋃ i ∈ Finset.Iic (L k), (fun w : ℕ → ℤ ↦ w i) ⁻¹' Set.Ici (M k : ℤ) := by
          ext w; simp
        rw [this]
        exact MeasurableSet.biUnion (Finset.Iic (L k)).countable_toSet fun i _ ↦
          (measurable_pi_apply i) MeasurableSet.of_discrete
      exact hξ_law.measureReal_eq hmeas_set
    have h2 : P.real {ω | (M k : ℝ) ≤ srwWalk X m (L k) ω} =
        (TauCeti.Probability.markovChainLaw (Measure.dirac 0)
          (TauCeti.Probability.integerWalk half)).real
          {w : ℕ → ℤ | (M k : ℤ) ≤ w (L k)} := by
      have hcongr : P.real {ω | (M k : ℝ) ≤ srwWalk X m (L k) ω} =
          P.real {ω | (M k : ℤ) ≤ walkZ (ξ_map ω) (L k)} := by
        refine measureReal_congr (Filter.eventuallyEqSet_iff.mpr ?_)
        filter_upwards [h_ae_walk] with ω hω
        simp only [hω]; exact_mod_cast Iff.rfl
      rw [hcongr]
      have hs2 : MeasurableSet {x : ℤ | (M k : ℤ) ≤ x} := MeasurableSet.of_discrete
      exact hξ_law.measureReal_eq ((measurable_pi_apply (L k)) hs2)
    have h3 : P.real {ω | ((M k + 1 : ℕ) : ℝ) ≤ srwWalk X m (L k) ω} =
        (TauCeti.Probability.markovChainLaw (Measure.dirac 0)
          (TauCeti.Probability.integerWalk half)).real
          {w : ℕ → ℤ | (M k : ℤ) < w (L k)} := by
      have hcongr : P.real {ω | ((M k + 1 : ℕ) : ℝ) ≤ srwWalk X m (L k) ω} =
          P.real {ω | (M k : ℤ) < walkZ (ξ_map ω) (L k)} := by
        refine measureReal_congr (Filter.eventuallyEqSet_iff.mpr ?_)
        filter_upwards [h_ae_walk] with ω hω
        simp only [hω]
        norm_cast
      rw [hcongr]
      have hs3 : MeasurableSet {x : ℤ | (M k : ℤ) < x} := MeasurableSet.of_discrete
      exact hξ_law.measureReal_eq ((measurable_pi_apply (L k)) hs3)
    rw [h1, h2, h3]
    exact TauCeti.Probability.integerWalk_markovChainLaw_real_exists_ge hhalf
      (Int.natCast_nonneg (M k)) (L k)
  have h_squeeze : ∀ (N : ℕ → ℕ),
      Tendsto (fun k ↦ (N k : ℝ) / Real.sqrt (L k)) atTop (𝓝 r) →
      Tendsto (fun k ↦ P.real {ω | (N k : ℝ) ≤ srwWalk X m (L k) ω}) atTop
        (𝓝 ((gaussianReal 0 1).real (Set.Ici r))) := by
    intro N hN
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcont := Metric.continuousAt_iff.mp (continuous_gaussianReal_std_Ici.continuousAt (x := r))
      (ε / 2) (half_pos hε)
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont
    have h_low := tendsto_prob_srw_scaled_ge hX m hL (r - δ / 2)
    have h_high := tendsto_prob_srw_scaled_ge hX m hL (r + δ / 2)
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hN (δ / 2) (half_pos hδ_pos)
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp h_low (ε / 2) (half_pos hε)
    obtain ⟨K₃, hK₃⟩ := Metric.tendsto_atTop.mp h_high (ε / 2) (half_pos hε)
    obtain ⟨K₄, hK₄⟩ := eventually_atTop.mp ((tendsto_atTop.mp hL) 1)
    refine ⟨max (max K₁ K₂) (max K₃ K₄), fun k hk ↦ ?_⟩
    have hk1 : K₁ ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk)
    have hk2 : K₂ ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk)
    have hk3 : K₃ ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk)
    have hk4 : K₄ ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)
    have hLk_pos : 0 < Real.sqrt (L k) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by have := hK₄ k hk4; omega))
    have hdist_N := Real.dist_eq _ _ ▸ hK₁ k hk1
    have h_bounds := abs_lt.mp hdist_N
    have h_set_sub1 : {ω | r + δ / 2 ≤ srwWalk X m (L k) ω / Real.sqrt (L k)} ⊆
        {ω | (N k : ℝ) ≤ srwWalk X m (L k) ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have h1 := (le_div_iff₀ hLk_pos).mp hω
      have h2 : (N k : ℝ) < (r + δ / 2) * Real.sqrt (L k) :=
        (div_lt_iff₀ hLk_pos).mp (by linarith [h_bounds.2])
      linarith
    have h_set_sub2 : {ω | (N k : ℝ) ≤ srwWalk X m (L k) ω} ⊆
        {ω | r - δ / 2 ≤ srwWalk X m (L k) ω / Real.sqrt (L k)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [le_div_iff₀ hLk_pos]
      have h2 : (r - δ / 2) * Real.sqrt (L k) < (N k : ℝ) :=
        (lt_div_iff₀ hLk_pos).mp (by linarith [h_bounds.1])
      linarith
    have hm1 := measureReal_mono h_set_sub1 (measure_ne_top P _)
    have hm2 := measureReal_mono h_set_sub2 (measure_ne_top P _)
    have hd_low := abs_lt.mp (Real.dist_eq _ _ ▸ hK₂ k hk2)
    have hd_high := abs_lt.mp (Real.dist_eq _ _ ▸ hK₃ k hk3)
    have hg_low := abs_lt.mp (Real.dist_eq _ _ ▸ hδ (x := r - δ / 2)
      (by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith))
    have hg_high := abs_lt.mp (Real.dist_eq _ _ ▸ hδ (x := r + δ / 2)
      (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith))
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hM1 : Tendsto (fun k ↦ ((M k + 1 : ℕ) : ℝ) / Real.sqrt (L k)) atTop (𝓝 r) := by
    have h_inv : Tendsto (fun k ↦ (1 : ℝ) / Real.sqrt (L k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hL))
    have h_eq : (fun k ↦ ((M k + 1 : ℕ) : ℝ) / Real.sqrt (L k)) =
        fun k ↦ (M k : ℝ) / Real.sqrt (L k) + 1 / Real.sqrt (L k) := by
      ext k; push_cast; ring
    rw [h_eq]; simpa using hr.add h_inv
  have h_sum_lim := (h_squeeze M hr).add (h_squeeze (fun k ↦ M k + 1) hM1)
  have h_ev_eq : ∀ᶠ k in atTop,
      P.real {ω | ∃ i ≤ L k, (M k : ℝ) ≤ srwWalk X m i ω} =
        P.real {ω | (M k : ℝ) ≤ srwWalk X m (L k) ω} +
          P.real {ω | ((M k + 1 : ℕ) : ℝ) ≤ srwWalk X m (L k) ω} := by
    filter_upwards [(tendsto_atTop.mp hL) 1, hM_pos] with k hLk hMk
    exact hrefl k hLk hMk
  rw [two_mul]
  exact h_sum_lim.congr' (h_ev_eq.mono fun _ h ↦ h.symm)

private lemma gaussianReal_std_Ici_zero :
    (gaussianReal 0 1).real (Set.Ici 0) = 1 / 2 := by
  have hsym : (gaussianReal 0 1).real (Set.Iic 0) = (gaussianReal 0 1).real (Set.Ici 0) := by
    have hneg : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici 0 := by
      ext x; simp
    calc (gaussianReal 0 1).real (Set.Iic 0)
        = ((gaussianReal 0 1).map (fun x : ℝ ↦ -x)).real (Set.Iic 0) := by rw [hneg]
      _ = (gaussianReal 0 1).real ((fun x : ℝ ↦ -x) ⁻¹' Set.Iic 0) :=
          map_measureReal_apply measurable_neg measurableSet_Iic
      _ = (gaussianReal 0 1).real (Set.Ici 0) := by rw [hpre]
  have hunion : (gaussianReal 0 1).real (Set.Iic 0) + (gaussianReal 0 1).real (Set.Ici 0) = 1 := by
    have h1 : Set.Iic (0 : ℝ) ∪ Set.Ici 0 = Set.univ := Set.Iic_union_Ici
    have h2 : Set.Iic (0 : ℝ) ∩ Set.Ici 0 = {0} :=
      Set.Iic_inter_Ici.trans (Set.Icc_self (a := (0 : ℝ)))
    have h_add := measureReal_union_add_inter (μ := gaussianReal 0 1)
      (s := Set.Iic (0 : ℝ)) (t := Set.Ici 0) measurableSet_Ici
    rw [h1, h2, probReal_univ] at h_add
    have h0 : (gaussianReal 0 1).real {0} = 0 := by
      simp [Measure.real, gaussianReal_std_singleton]
    linarith
  linarith

/-- **Theorem 2 (`th:saty`)** (Section 1): if `a` is a non-decreasing sequence of positive real
numbers, then almost surely both `{S(n) > 0}` and `{S(n) < 0}` occur for infinitely many `n`. -/
theorem ae_frequently_aWalk_pos_and_neg {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {a : ℕ → ℝ} (ha_mono : Monotone a) (ha_pos : ∀ k, 0 < a k) :
    ∀ᵐ ω ∂P, (∃ᶠ n in atTop, 0 < aWalk a X n ω) ∧ (∃ᶠ n in atTop, aWalk a X n ω < 0) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have h_pos_side : ∀ (Y : ℕ → Ω → ℝ), IsRademacherSeq Y P →
      ∀ᵐ ω ∂P, ∃ᶠ n in atTop, 0 < aWalk a Y n ω := by
    intro Y hY
    simp_rw [Filter.frequently_atTop]
    refine ae_all_iff.mpr fun m ↦ ?_
    let A : ℝ := (∑ i ∈ Finset.range m, a i) + 1
    have hA_pos : 0 < A := by
      have : 0 ≤ ∑ i ∈ Finset.range m, a i := Finset.sum_nonneg fun i _ ↦ (ha_pos i).le
      linarith
    let r : ℕ := Nat.ceil (A / a m)
    have hr_pos : 1 ≤ r := Nat.ceil_pos.mpr (div_pos hA_pos (ha_pos m))
    let Y_neg : ℕ → Ω → ℝ := fun k ω ↦ -Y k ω
    have hY_neg : IsRademacherSeq Y_neg P := hY.neg
    have h_srw_lim :
        Tendsto (fun n : ℕ ↦ P.real {ω | (n : WithTop ℕ) < srwHittingLeNegTime Y_neg m r ω})
          atTop (𝓝 0) := by
      have h_compl : ∀ n : ℕ, P.real {ω | (n : WithTop ℕ) < srwHittingLeNegTime Y_neg m r ω} =
          1 - P.real {ω | ∃ k : ℕ, k ≤ n ∧ (r : ℝ) ≤ srwWalk Y m k ω} := by
        intro n
        have hset : {ω | (n : WithTop ℕ) < srwHittingLeNegTime Y_neg m r ω} =
            {ω | ∃ k : ℕ, k ≤ n ∧ (r : ℝ) ≤ srwWalk Y m k ω}ᶜ := by
          ext ω
          rw [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
            lt_srwHittingLeNegTime_iff]
          push Not
          refine ⟨fun h k hkn ↦ ?_, fun h k hkn ↦ ?_⟩
          · have hk := h k hkn
            dsimp [srwWalk, Y_neg] at hk ⊢
            simp [Finset.sum_neg_distrib] at hk
            linarith
          · have hk := h k hkn
            dsimp [srwWalk, Y_neg] at hk ⊢
            simp [Finset.sum_neg_distrib]
            linarith
        have hmeas : MeasurableSet {ω | ∃ k : ℕ, k ≤ n ∧ (r : ℝ) ≤ srwWalk Y m k ω} := by
          have : {ω | ∃ k : ℕ, k ≤ n ∧ (r : ℝ) ≤ srwWalk Y m k ω} =
              ⋃ k ∈ Finset.Iic n, {ω | (r : ℝ) ≤ srwWalk Y m k ω} := by ext ω; simp
          rw [this]
          exact MeasurableSet.biUnion (Finset.Iic n).countable_toSet fun k _ ↦
            measurableSet_le measurable_const
              (Finset.measurable_sum _ fun j _ ↦ hY.1 (m + j))
        have hsum1 := probReal_add_probReal_compl hmeas (μ := P)
        rw [hset]
        linarith
      simp_rw [h_compl]
      have hlim := tendsto_prob_srw_max_ge_nat hY m tendsto_id
        (Eventually.of_forall fun _ ↦ hr_pos)
        (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
      rw [gaussianReal_std_Ici_zero, mul_one_div, div_self two_ne_zero] at hlim
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
      simpa using hsub
    have h_tau_lim :
        Tendsto (fun n : ℕ ↦ P.real {ω | (n : WithTop ℕ) < hittingNonposTime a m A Y_neg ω})
          atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_srw_lim
        (fun _ ↦ measureReal_nonneg)
        (fun n ↦ prob_hittingNonposTime_gt_le hY_neg ha_mono (ha_pos m) hA_pos n)
    have h_iInter_zero :
        P (⋂ n : ℕ, {ω | (n : WithTop ℕ) < hittingNonposTime a m A Y_neg ω}) = 0 := by
      have hmeas :
          ∀ n : ℕ, MeasurableSet {ω | (n : WithTop ℕ) < hittingNonposTime a m A Y_neg ω} := by
        intro n
        have heq : {ω | (n : WithTop ℕ) < hittingNonposTime a m A Y_neg ω} =
            ⋂ k ∈ Finset.Iic n, {ω | 0 < shiftedWalk a m A Y_neg k ω} := by
          ext ω; simp [lt_hittingNonposTime_iff]
        rw [heq]
        exact MeasurableSet.biInter (Finset.Iic n).countable_toSet fun k _ ↦
          measurableSet_lt measurable_const (measurable_const.add
            (Finset.measurable_sum _ fun j _ ↦ (measurable_const_mul _).comp (hY_neg.1 (m + j))))
      have hanti :
          Antitone (fun n : ℕ ↦ {ω | (n : WithTop ℕ) < hittingNonposTime a m A Y_neg ω}) := by
        intro n₁ n₂ hn ω hω
        exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr hn) hω
      have ht1 := MeasureTheory.tendsto_measure_iInter_atTop
        (fun n ↦ (hmeas n).nullMeasurableSet) hanti ⟨0, measure_ne_top P _⟩
      have ht2 : Tendsto (P ∘ fun n : ℕ ↦ {ω | (n : WithTop ℕ) < hittingNonposTime a m A Y_neg ω})
          atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal h_tau_lim
        simpa [Function.comp_def, Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]
          using this
      exact tendsto_nhds_unique ht1 ht2
    have h_ae_hit : ∀ᵐ ω ∂P, ∃ n : ℕ, ¬ ((n : WithTop ℕ) < hittingNonposTime a m A Y_neg ω) := by
      rw [ae_iff]
      convert h_iInter_zero using 2
      ext ω; simp
    have h_ae_prefix : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range m, |Y i ω| = 1 :=
      (ae_ball_iff (Finset.range m).countable_toSet).mpr fun i _ ↦ hY.ae_abs_eq_one i
    filter_upwards [h_ae_hit, h_ae_prefix] with ω ⟨n, hn⟩ hpref
    rw [lt_hittingNonposTime_iff, not_forall] at hn
    rcases hn with ⟨k, hk_nonpos⟩
    push Not at hk_nonpos
    refine ⟨m + k, Nat.le_add_right m k, ?_⟩
    have h_split : aWalk a Y (m + k) ω =
        aWalk a Y m ω + ∑ j ∈ Finset.range k, a (m + j) * Y (m + j) ω := by
      rw [aWalk_def, ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right m k)]
      congr 1
      refine Finset.sum_bij (fun i hi ↦ i - m)
        (fun i hi ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega)
        (fun i₁ hi₁ i₂ hi₂ h ↦ by simp only [Finset.mem_Ico] at hi₁ hi₂; omega)
        (fun j hj ↦ ⟨m + j, by
          simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega, by omega⟩)
        (fun i hi ↦ by
          simp only [Finset.mem_Ico] at hi
          have hmi : m + (i - m) = i := by omega
          rw [hmi])
    have h_pref_bound : -aWalk a Y m ω ≤ ∑ i ∈ Finset.range m, a i := by
      calc -aWalk a Y m ω
          ≤ |aWalk a Y m ω| := neg_le_abs _
        _ ≤ ∑ i ∈ Finset.range m, |a i * Y i ω| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range m, a i := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [abs_mul, abs_of_pos (ha_pos i), hpref i hi, mul_one]
    have h_shifted : shiftedWalk a m A Y_neg k ω =
        A - ∑ j ∈ Finset.range k, a (m + j) * Y (m + j) ω := by
      simp [shiftedWalk, Y_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
    dsimp [A] at h_shifted
    linarith
  have h1 := h_pos_side X hX
  have h2 := h_pos_side (fun k ω ↦ -X k ω) hX.neg
  filter_upwards [h1, h2] with ω hω1 hω2
  refine ⟨hω1, hω2.mono fun n hn ↦ ?_⟩
  have hneg_walk : aWalk a (fun k ω ↦ -X k ω) n ω = -aWalk a X n ω := by
    rw [aWalk_def, aWalk_def]
    simp [Finset.sum_neg_distrib]
  linarith

/-- **Lemma 2 (`lem:CLT`)** (Section 1): let $T_i = \sum_{j=0}^{i-1} X_j$ be a simple symmetric
random walk. If $L_k \to \infty$, $y_k \to \infty$, and $y_k / \sqrt{L_k} \to r > 0$, then
$\lim_{k \to \infty} \mathbb{P}(\max_{1 \le i \le L_k} T_i \ge y_k) =
2 \mathbb{P}(\eta \ge r) = 2 - 2\Phi(r)$, where $\eta \sim \mathcal{N}(0, 1)$ and $\Phi$ is its
cumulative distribution function. -/
theorem tendsto_prob_max_srw_ge {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    {y : ℕ → ℝ} (hy : Tendsto y atTop atTop) {r : ℝ} (hr : 0 < r)
    (hyr : Tendsto (fun k ↦ y k / Real.sqrt (L k)) atTop (𝓝 r)) :
    Tendsto
      (fun k ↦ P.real {ω | ∃ i ∈ Finset.Icc 1 (L k), y k ≤ aWalk (fun _ ↦ 1) X i ω})
      atTop (𝓝 (2 - 2 * ProbabilityTheory.cdf (gaussianReal 0 1) r)) := by
  let M : ℕ → ℕ := fun k ↦ Nat.ceil (y k)
  have hM_pos : ∀ᶠ k in atTop, 1 ≤ M k := by
    filter_upwards [hyr.eventually (eventually_gt_nhds hr)] with k hk
    have hyk : 0 < y k := by
      by_contra hle
      have hdiv_le : y k / Real.sqrt (L k) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (Real.sqrt_nonneg _)
      linarith
    exact Nat.ceil_pos.mpr hyk
  have hMr : Tendsto (fun k ↦ (M k : ℝ) / Real.sqrt (L k)) atTop (𝓝 r) := by
    have h_low : ∀ᶠ k in atTop, y k / Real.sqrt (L k) ≤ (M k : ℝ) / Real.sqrt (L k) := by
      filter_upwards with k
      exact div_le_div_of_nonneg_right (Nat.le_ceil (y k)) (Real.sqrt_nonneg _)
    have h_high : ∀ᶠ k in atTop,
        (M k : ℝ) / Real.sqrt (L k) ≤ y k / Real.sqrt (L k) + 1 / Real.sqrt (L k) := by
      filter_upwards [(tendsto_atTop.mp hy) 0, (tendsto_atTop.mp hL) 1] with k hyk hLk
      have hLk_pos : 0 < Real.sqrt (L k) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hceil_lt : (M k : ℝ) ≤ y k + 1 := (Nat.ceil_lt_add_one hyk).le
      calc (M k : ℝ) / Real.sqrt (L k)
          ≤ (y k + 1) / Real.sqrt (L k) := div_le_div_of_nonneg_right hceil_lt hLk_pos.le
        _ = y k / Real.sqrt (L k) + 1 / Real.sqrt (L k) := add_div _ _ _
    have h_inv : Tendsto (fun k ↦ (1 : ℝ) / Real.sqrt (L k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hL))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hyr (by simpa using hyr.add h_inv) h_low h_high
  have hlim_nat := tendsto_prob_srw_max_ge_nat hX 0 hL hM_pos hMr
  have h_ae_int : ∀ᵐ ω ∂P, ∀ i : ℕ, ∃ z : ℤ, aWalk (fun _ ↦ 1) X i ω = z := by
    have h_all : ∀ᵐ ω ∂P, ∀ j : ℕ, X j ω = 1 ∨ X j ω = -1 :=
      ae_all_iff.mpr fun j ↦ hX.ae_eq_one_or_neg_one j
    filter_upwards [h_all] with ω hω i
    induction i with
    | zero => exact ⟨0, by simp⟩
    | succ i ih =>
        obtain ⟨z, hz⟩ := ih
        rcases hω i with h1 | hm1
        · exact ⟨z + 1, by simp [hz, h1]⟩
        · exact ⟨z - 1, by simp [hz, hm1]; ring⟩
  have h_ev_congr : ∀ᶠ k in atTop,
      P.real {ω | ∃ i ∈ Finset.Icc 1 (L k), y k ≤ aWalk (fun _ ↦ 1) X i ω} =
        P.real {ω | ∃ i ≤ L k, (M k : ℝ) ≤ srwWalk X 0 i ω} := by
    filter_upwards [(tendsto_atTop.mp hy) 1] with k hyk
    refine measureReal_congr (Filter.eventuallyEqSet_iff.mpr ?_)
    filter_upwards [h_ae_int] with ω hω
    simp only [Finset.mem_Icc, srwWalk, zero_add]
    constructor
    · rintro ⟨i, ⟨_, hiL⟩, hiy⟩
      obtain ⟨z, hz⟩ := hω i
      rw [hz] at hiy
      have hz_nonneg : 0 ≤ z := by
        by_contra hneg
        have hlt : (z : ℝ) < 0 := Int.cast_lt_zero.mpr (not_le.mp hneg)
        linarith
      have hceil : M k ≤ z.toNat :=
        Nat.ceil_le.mpr (by rw [← Int.cast_natCast, Int.toNat_of_nonneg hz_nonneg]; exact hiy)
      have hwalk_eq : aWalk (fun _ ↦ 1) X i ω = ∑ x ∈ Finset.range i, X x ω := by
        simp [aWalk_def]
      refine ⟨i, hiL, ?_⟩
      rw [← hwalk_eq, hz, ← Int.toNat_of_nonneg hz_nonneg, Int.cast_natCast]
      exact Nat.cast_le.mpr hceil
    · rintro ⟨i, hiL, hiM⟩
      have hi_pos : 1 ≤ i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        rw [hi0, Finset.sum_range_zero] at hiM
        have hM_ge1 : (1 : ℝ) ≤ (M k : ℝ) := by exact_mod_cast Nat.ceil_pos.mpr (by linarith)
        linarith
      have hwalk_eq : aWalk (fun _ ↦ 1) X i ω = ∑ x ∈ Finset.range i, X x ω := by
        simp [aWalk_def]
      exact ⟨i, ⟨hi_pos, hiL⟩, by rw [hwalk_eq]; exact le_trans (Nat.le_ceil (y k)) hiM⟩
  have h_rhs_eq : 2 * (gaussianReal 0 1).real (Set.Ici r) =
      2 - 2 * ProbabilityTheory.cdf (gaussianReal 0 1) r := by
    have h_compl : (gaussianReal 0 1).real (Set.Ici r) +
        (gaussianReal 0 1).real (Set.Iio r) = 1 := by
      rw [← measureReal_union (μ := gaussianReal 0 1)
        (Set.disjoint_left.mpr fun _ hx hy ↦ not_le_of_gt hy hx)
        measurableSet_Iio, Set.Ici_union_Iio, probReal_univ]
    have h_iio : (gaussianReal 0 1).real (Set.Iio r) = (gaussianReal 0 1).real (Set.Iic r) := by
      have : Set.Iic r = Set.Iio r ∪ {r} := (Set.Iio_union_right).symm
      rw [this, measureReal_union (μ := gaussianReal 0 1)
        (Set.disjoint_singleton_right.mpr (lt_irrefl r))
        (measurableSet_singleton r)]
      have hzero : (gaussianReal 0 1) {r} = 0 := gaussianReal_std_singleton r
      simp [Measure.real, hzero]
    rw [cdf_eq_real, ← h_iio]
    linarith
  rw [← h_rhs_eq]
  exact hlim_nat.congr' (h_ev_congr.mono fun _ h ↦ h.symm)

end HittingAndRunningMax

end Papers.arxiv_2205_14996
