module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Cohen, Dor Minzer, Shir Peleg, Aaron
   Potechin, and Amnon Ta-Shma, "Expander Random Walks: The General Case and Limitations",
   lipics-icalp-2022-43, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2022.43. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2022_43.PairXorNoise
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 2: Limitations for Constant-Depth Circuits ($\mathrm{AC}^0$) of All Depths $d \ge 3$

This module constructs an explicit read-once alternating merged-gate Tribes language
`altTribesLanguage d` for every depth `d ≥ 3` and proves:
- `altTribesLanguage_mem_AC` and `altTribesLanguage_mem_AC0`: `altTribesLanguage d ∈ AC d ⊆ AC0`
  (AND/OR depth at most `d`, total gate depth at most `d + 1`, linear size `(d + 2) * n + 1`).
- **Theorem 2 (general depth $d \ge 3$)** (`theorem2_ac_lower_bound`): for every $d \ge 3$,
  there exist constants $c_d > 0$ and $N_d \in \mathbb{N}$ such that for all $n \ge N_d$ and
  $\lambda \in (0, 1]$ with $\lambda \ge c_d / (\log_2 n)^{d - 2}$, there exists an explicit simple
  Cayley expander `hypercubeExpander k` with spectral expansion $\le \lambda$ and balanced
  labelling on which `altTribesLanguage d` achieves walk distinguishing error at least `1 / 16`.
- **Theorem 2 (depth $d = 3$)** (`theorem2_depth3`): concrete instantiation at $d = 3$ with
  explicit threshold $\lambda \ge 20 / \log_2 n$.
-/

public section

namespace Papers.lipics_icalp_2022_43

open Finset Cslib Cslib.BitString Cslib.RotationMap Cslib.Circuits Cslib.Circuits.Boolean
open scoped BigOperators

section AlternatingTribes

/-! ### Balanced fan-in and recursive probability amplification -/

/-- For any probability $q \in (0, 1)$, the largest $r \ge 0$ such that $(1 - q)^r \ge 1 / 2$. -/
private noncomputable def balFanIn (q : ℝ) : ℕ :=
  if h : 0 < q ∧ q < 1 then
    Nat.find (p := fun r => (1 - q) ^ (r + 1) < 1 / 2) (by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / q)
      refine ⟨N, ?_⟩
      have h1q : 0 ≤ 1 - q := by linarith
      calc (1 - q) ^ (N + 1) ≤ (Real.exp (-q)) ^ (N + 1) :=
            pow_le_pow_left₀ h1q (Real.one_sub_le_exp_neg q) _
        _ = Real.exp (-((N + 1 : ℕ) : ℝ) * q) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ < Real.exp (-1) := by
            refine Real.exp_lt_exp.mpr ?_
            have hNq : 1 < (N : ℝ) * q := (div_lt_iff₀ h.1).mp hN
            push_cast
            nlinarith
        _ < 1 / 2 := by
            rw [Real.exp_neg, one_div]
            exact inv_strictAnti₀ two_pos
              (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]))
  else 1

private lemma one_div_two_le_pow_balFanIn {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    1 / 2 ≤ (1 - q) ^ balFanIn q := by
  unfold balFanIn
  rw [dite_eq_left ⟨hq0, hq1⟩]
  set r := Nat.find (p := fun r => (1 - q) ^ (r + 1) < 1 / 2) _
  rcases Nat.eq_zero_or_pos r with hr | hr
  · simp [hr]; norm_num
  · rw [← Nat.sub_add_cancel hr]
    exact not_lt.mp (Nat.find_min _ (Nat.sub_lt hr one_pos))

private lemma pow_balFanIn_succ_lt_one_div_two {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (1 - q) ^ (balFanIn q + 1) < 1 / 2 := by
  unfold balFanIn
  rw [dite_eq_left ⟨hq0, hq1⟩]
  exact Nat.find_spec (p := fun r => (1 - q) ^ (r + 1) < 1 / 2) _

private lemma balFanIn_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) :
    1 ≤ balFanIn q := by
  by_contra h
  have h0 : balFanIn q = 0 := by omega
  have hlt := pow_balFanIn_succ_lt_one_div_two hq0 (by linarith)
  rw [h0] at hlt
  simp at hlt
  linarith

private lemma balFanIn_mul_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (balFanIn q : ℝ) * q < 1 := by
  have hge := one_div_two_le_pow_balFanIn hq0 hq1
  have hexp : (1 - q) ^ balFanIn q ≤ Real.exp (-(balFanIn q : ℝ) * q) := by
    calc (1 - q) ^ balFanIn q ≤ (Real.exp (-q)) ^ balFanIn q :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg q) _
      _ = Real.exp (-(balFanIn q : ℝ) * q) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h12 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ two_pos
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have hlt : Real.exp (-1) < Real.exp (-(balFanIn q : ℝ) * q) :=
    lt_of_lt_of_le h12 (hge.trans hexp)
  have := Real.exp_lt_exp.mp hlt
  linarith

private lemma balFanIn_mul_gt_quarter {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 4) :
    1 / 4 < (balFanIn q : ℝ) * q := by
  have hlt := pow_balFanIn_succ_lt_one_div_two hq0 (by linarith)
  have hbern : 1 - ((balFanIn q + 1 : ℕ) : ℝ) * q ≤ (1 - q) ^ (balFanIn q + 1) := by
    have h := one_add_mul_le_pow (a := -q) (by linarith) (balFanIn q + 1)
    simpa [sub_eq_add_neg, mul_neg] using h
  push_cast at hbern
  linarith

private lemma pow_sub_pow_ge {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ r : ℕ, (r : ℝ) * a ^ (r - 1) * (b - a) ≤ b ^ r - a ^ r
  | 0 => by simp
  | 1 => by simp
  | r + 2 => by
    have ih := pow_sub_pow_ge ha hab (r + 1)
    have hba : 0 ≤ b - a := by linarith
    have h1 : b ^ (r + 2) - a ^ (r + 2) =
        b * (b ^ (r + 1) - a ^ (r + 1)) + (b - a) * a ^ (r + 1) := by ring
    rw [h1]
    have h2 : a * (b ^ (r + 1) - a ^ (r + 1)) ≤ b * (b ^ (r + 1) - a ^ (r + 1)) :=
      mul_le_mul_of_nonneg_right hab (sub_nonneg.mpr (pow_le_pow_left₀ ha hab _))
    have h3 : a * (((r + 1 : ℕ) : ℝ) * a ^ r * (b - a)) ≤ a * (b ^ (r + 1) - a ^ (r + 1)) :=
      mul_le_mul_of_nonneg_left (by simpa using ih) ha
    have h4 : ((r + 2 : ℕ) : ℝ) * a ^ (r + 1) * (b - a) =
        a * (((r + 1 : ℕ) : ℝ) * a ^ r * (b - a)) + (b - a) * a ^ (r + 1) := by
      push_cast; rw [pow_succ]; ring
    change ((r + 2 : ℕ) : ℝ) * a ^ (r + 1) * (b - a) ≤ _
    linarith

private lemma one_sub_pow_le_one_sub_half_mul {u : ℝ} {w : ℕ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hwu : (w : ℝ) * u ≤ 1) :
    (1 - u) ^ w ≤ 1 - (w : ℝ) * u / 2 := by
  have h1 : (1 - u) ^ w ≤ Real.exp (-(w : ℝ) * u) := by
    calc (1 - u) ^ w ≤ (Real.exp (-u)) ^ w :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg u) w
      _ = Real.exp (-(w : ℝ) * u) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h2 : Real.exp (-(w : ℝ) * u) ≤ 1 / (1 + (w : ℝ) * u) := by
    rw [neg_mul, Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp ((w : ℝ) * u)])
  have h3 : 1 / (1 + (w : ℝ) * u) ≤ 1 - (w : ℝ) * u / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg w) hu0]
  exact h1.trans (h2.trans h3)

/-- Recursive output probability of the alternating Tribes tree of depth `j` and width `w`
under i.i.d. `Bernoulli(p)` inputs (with fan-ins calibrated at `p = 1 / 2`). -/
private noncomputable def altProb (w : ℕ) (p : ℝ) : ℕ → ℝ
  | 0 => p
  | j + 1 =>
    if j % 2 = 0 then
      1 - (1 - (altProb w p j) ^ w) ^ balFanIn ((altProb w (1 / 2) j) ^ w)
    else
      (1 - (1 - altProb w p j) ^ w) ^ balFanIn ((1 - altProb w (1 / 2) j) ^ w)

/-- Fan-in at stage `j + 1` (calibrated at uniform `p = 1 / 2`). -/
private noncomputable def altFanIn (w j : ℕ) : ℕ :=
  if j % 2 = 0 then balFanIn ((altProb w (1 / 2) j) ^ w)
  else balFanIn ((1 - altProb w (1 / 2) j) ^ w)

/-- Number of input variables (`z_i`) read by a single Stage-`j` alternating Tribes tree. -/
private noncomputable def altLeaves (w : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => altFanIn w j * w * altLeaves w j

private lemma three_quarters_pow_five_le_quarter {w : ℕ} (hw : 5 ≤ w) :
    (3 / 4 : ℝ) ^ w ≤ 1 / 4 := by
  calc (3 / 4 : ℝ) ^ w ≤ (3 / 4 : ℝ) ^ 5 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hw
    _ ≤ 1 / 4 := by norm_num

private lemma altProb_half_bounds {w : ℕ} (hw : 5 ≤ w) :
    ∀ j : ℕ, 1 / 4 ≤ altProb w (1 / 2) j ∧ altProb w (1 / 2) j ≤ 3 / 4
  | 0 => by simp [altProb]; constructor <;> norm_num
  | j + 1 => by
    obtain ⟨hlo, hhi⟩ := altProb_half_bounds hw j
    unfold altProb
    by_cases hev : j % 2 = 0
    · rw [ite_eq_left hev]
      set q := (altProb w (1 / 2) j) ^ w
      have hq0 : 0 < q := pow_pos (by linarith) w
      have hq1 : q ≤ 1 / 4 := (pow_le_pow_left₀ (by linarith) hhi w).trans
        (three_quarters_pow_five_le_quarter hw)
      have hge := one_div_two_le_pow_balFanIn hq0 (by linarith)
      have hlt := pow_balFanIn_succ_lt_one_div_two hq0 (by linarith)
      have hsub : (1 - q) ^ balFanIn q - q ≤ (1 - q) ^ (balFanIn q + 1) := by
        rw [pow_succ]
        have hle1 : (1 - q) ^ balFanIn q ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        nlinarith
      constructor <;> linarith
    · rw [ite_eq_right hev]
      set q := (1 - altProb w (1 / 2) j) ^ w
      have hq0 : 0 < q := pow_pos (by linarith) w
      have hq1 : q ≤ 1 / 4 := (pow_le_pow_left₀ (by linarith) (by linarith) w).trans
        (three_quarters_pow_five_le_quarter hw)
      have hge := one_div_two_le_pow_balFanIn hq0 (by linarith)
      have hlt := pow_balFanIn_succ_lt_one_div_two hq0 (by linarith)
      have hsub : (1 - q) ^ balFanIn q - q ≤ (1 - q) ^ (balFanIn q + 1) := by
        rw [pow_succ]
        have hle1 : (1 - q) ^ balFanIn q ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        nlinarith
      constructor <;> linarith

private lemma altProb_mono_bounds {w : ℕ} (hw : 5 ≤ w) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    ∀ j : ℕ, 0 ≤ altProb w p j ∧ altProb w p j ≤ altProb w (1 / 2) j
  | 0 => ⟨hp0, hp1⟩
  | j + 1 => by
    obtain ⟨hpj0, hpj_le⟩ := altProb_mono_bounds hw hp0 hp1 j
    obtain ⟨hlo, hhi⟩ := altProb_half_bounds hw j
    unfold altProb
    by_cases hev : j % 2 = 0
    · rw [ite_eq_left hev, ite_eq_left hev]
      have hpow : altProb w p j ^ w ≤ altProb w (1 / 2) j ^ w :=
        pow_le_pow_left₀ hpj0 hpj_le w
      have hpow1 : altProb w (1 / 2) j ^ w ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have h1 : (1 - altProb w (1 / 2) j ^ w) ^ balFanIn (altProb w (1 / 2) j ^ w) ≤
          (1 - altProb w p j ^ w) ^ balFanIn (altProb w (1 / 2) j ^ w) :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      have h2 : (1 - altProb w p j ^ w) ^ balFanIn (altProb w (1 / 2) j ^ w) ≤ 1 :=
        pow_le_one₀ (by linarith [pow_nonneg hpj0 w]) (by linarith [pow_nonneg hpj0 w])
      exact ⟨by linarith, by linarith⟩
    · rw [ite_eq_right hev, ite_eq_right hev]
      have hpow : (1 - altProb w (1 / 2) j) ^ w ≤ (1 - altProb w p j) ^ w :=
        pow_le_pow_left₀ (by linarith) (by linarith) w
      have hpow1 : (1 - altProb w p j) ^ w ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      exact ⟨pow_nonneg (by linarith) _, pow_le_pow_left₀ (by linarith) (by linarith) _⟩

/-- One-step gap amplification for the alternating Tribes recursion:
$$\Delta_{j+1} \ge \min\!\left(\frac{1}{16},\, \frac{w}{16}\,\Delta_j\right).$$ -/
private lemma altProb_step_amplify {w : ℕ} (hw : 5 ≤ w) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (j : ℕ) :
    min (1 / 16 : ℝ) (((w : ℝ) / 16) * (altProb w (1 / 2) j - altProb w p j)) ≤
      altProb w (1 / 2) (j + 1) - altProb w p (j + 1) := by
  obtain ⟨hlo, hhi⟩ := altProb_half_bounds hw j
  obtain ⟨hpj0, hpj_le⟩ := altProb_mono_bounds hw hp0 hp1 j
  set a := altProb w (1 / 2) j
  set a' := altProb w p j
  set Δ := a - a'
  have hΔ0 : 0 ≤ Δ := by linarith
  unfold altProb
  by_cases hev : j % 2 = 0
  · rw [ite_eq_left hev, ite_eq_left hev]
    set q := a ^ w
    set q' := a' ^ w
    set r := balFanIn q
    have hq0 : 0 < q := pow_pos (by linarith) w
    have hq1 : q ≤ 1 / 4 := (pow_le_pow_left₀ (by linarith) hhi w).trans
      (three_quarters_pow_five_le_quarter hw)
    have hq'_le : q' ≤ q := pow_le_pow_left₀ hpj0 hpj_le w
    have hq'0 : 0 ≤ q' := pow_nonneg hpj0 w
    have hr_pos : 1 ≤ r := balFanIn_pos hq0 (by linarith)
    have hrq : 1 / 4 < (r : ℝ) * q := balFanIn_mul_gt_quarter hq0 hq1
    have hAr : 1 / 2 ≤ (1 - q) ^ r := one_div_two_le_pow_balFanIn hq0 (by linarith)
    have hArm1 : 1 / 2 ≤ (1 - q) ^ (r - 1) := by
      refine hAr.trans ?_
      have hsplit : r = (r - 1) + 1 := by omega
      conv_lhs => rw [hsplit, pow_succ]
      have hnn : 0 ≤ (1 - q) ^ (r - 1) := pow_nonneg (by linarith) _
      nlinarith
    have hpow_diff : min (1 / 2 : ℝ) ((w : ℝ) * Δ / (2 * a)) * q ≤ q - q' := by
      have ha_pos : 0 < a := by linarith
      set u := Δ / a
      have hu0 : 0 ≤ u := div_nonneg hΔ0 ha_pos.le
      have hu1 : u ≤ 1 := by rw [div_le_one ha_pos]; unfold Δ; linarith
      have hq'_eq : q' = (1 - u) ^ w * q := by
        have hratio : a' = (1 - u) * a := by unfold u Δ; field_simp; ring
        unfold q' q
        rw [hratio, mul_pow]
      rw [hq'_eq]
      by_cases hwu : (w : ℝ) * u ≤ 1
      · have hle := one_sub_pow_le_one_sub_half_mul hu0 hu1 hwu
        have hmin : min (1 / 2 : ℝ) ((w : ℝ) * Δ / (2 * a)) ≤ (w : ℝ) * u / 2 := by
          refine (min_le_right _ _).trans_eq ?_
          unfold u; ring
        have h1 : 1 - (1 - u) ^ w ≥ (w : ℝ) * u / 2 := by linarith
        nlinarith [hq0]
      · push Not at hwu
        have hu_ge : (1 : ℝ) / (w : ℝ) ≤ u := by
          rw [div_le_iff₀ (by positivity)]; linarith
        have hle : (1 - u) ^ w ≤ 1 / 2 := by
          calc (1 - u) ^ w ≤ (1 - (1 : ℝ) / (w : ℝ)) ^ w :=
                pow_le_pow_left₀ (by linarith) (by linarith) w
            _ ≤ (Real.exp (-((1 : ℝ) / (w : ℝ)))) ^ w :=
                pow_le_pow_left₀ (by
                  have : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega : 1 ≤ w)
                  have : (1 : ℝ) / (w : ℝ) ≤ 1 := div_le_one_of_le₀ this (by positivity)
                  linarith) (Real.one_sub_le_exp_neg _) w
            _ = Real.exp (-1) := by
                rw [← Real.exp_nat_mul]; congr 1
                have hw0 : (w : ℝ) ≠ 0 := by positivity
                field_simp
            _ ≤ 1 / 2 := by
                rw [Real.exp_neg, one_div]
                exact (inv_anti₀ two_pos
                  (by linarith [Real.add_one_le_exp (1 : ℝ)]))
        have hmin : min (1 / 2 : ℝ) ((w : ℝ) * Δ / (2 * a)) ≤ 1 / 2 := min_le_left _ _
        nlinarith [hq0]
    have hBrAr := pow_sub_pow_ge (a := 1 - q) (b := 1 - q') (by linarith) (by linarith) r
    have hdiff_eq : (1 - (1 - q) ^ r) - (1 - (1 - q') ^ r) = (1 - q') ^ r - (1 - q) ^ r := by ring
    rw [hdiff_eq]
    have hmin_le : min (1 / 16 : ℝ) (((w : ℝ) / 16) * Δ) ≤
        (1 / 8 : ℝ) * min (1 / 2 : ℝ) ((w : ℝ) * Δ / (2 * a)) := by
      rw [mul_min_of_nonneg _ _ (by norm_num)]
      refine le_min ?_ ?_
      · exact (min_le_left _ _).trans (by norm_num)
      · refine (min_le_right _ _).trans ?_
        have hdiv : ((w : ℝ) / 16) * Δ ≤ (1 / 8 : ℝ) * ((w : ℝ) * Δ / (2 * a)) := by
          have ha_pos : 0 < a := by linarith
          rw [show (1 / 8 : ℝ) * ((w : ℝ) * Δ / (2 * a)) = ((w : ℝ) * Δ / 16) / a by ring]
          rw [le_div_iff₀ ha_pos]
          nlinarith [mul_nonneg (Nat.cast_nonneg w) hΔ0]
        exact hdiv
    have hstep : (1 / 8 : ℝ) * min (1 / 2 : ℝ) ((w : ℝ) * Δ / (2 * a)) ≤
        (r : ℝ) * (1 - q) ^ (r - 1) * (q - q') := by
      have h1 : (1 / 2 : ℝ) * (1 / 4 : ℝ) ≤ (r : ℝ) * (1 - q) ^ (r - 1) * q := by
        have hmul : (1 / 4 : ℝ) * (1 / 2 : ℝ) ≤ ((r : ℝ) * q) * (1 - q) ^ (r - 1) :=
          mul_le_mul hrq.le hArm1 (by norm_num) (by positivity)
        linarith
      have hmin_nn : 0 ≤ min (1 / 2 : ℝ) ((w : ℝ) * Δ / (2 * a)) :=
        le_min (by norm_num) (by positivity)
      calc (1 / 8 : ℝ) * min (1 / 2 : ℝ) ((w : ℝ) * Δ / (2 * a))
          = ((1 / 2 : ℝ) * (1 / 4 : ℝ)) * min (1 / 2 : ℝ) ((w : ℝ) * Δ / (2 * a)) := by ring
        _ ≤ ((r : ℝ) * (1 - q) ^ (r - 1) * q) * min (1 / 2 : ℝ) ((w : ℝ) * Δ / (2 * a)) :=
            mul_le_mul_of_nonneg_right h1 hmin_nn
        _ = (r : ℝ) * (1 - q) ^ (r - 1) * (min (1 / 2 : ℝ) ((w : ℝ) * Δ / (2 * a)) * q) := by ring
        _ ≤ (r : ℝ) * (1 - q) ^ (r - 1) * (q - q') :=
            mul_le_mul_of_nonneg_left hpow_diff (by positivity)
    have hsub_eq : (1 - q') - (1 - q) = q - q' := by ring
    rw [hsub_eq] at hBrAr
    exact hmin_le.trans (hstep.trans hBrAr)
  · rw [ite_eq_right hev, ite_eq_right hev]
    set q := (1 - a) ^ w
    set q' := (1 - a') ^ w
    set r := balFanIn q
    have hq0 : 0 < q := pow_pos (by linarith) w
    have hq1 : q ≤ 1 / 4 := (pow_le_pow_left₀ (by linarith) (by linarith) w).trans
      (three_quarters_pow_five_le_quarter hw)
    have hq_le : q ≤ q' := pow_le_pow_left₀ (by linarith) (by linarith) w
    have hq'1 : q' ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hr_pos : 1 ≤ r := balFanIn_pos hq0 (by linarith)
    have hrq : 1 / 4 < (r : ℝ) * q := balFanIn_mul_gt_quarter hq0 hq1
    have hBr : 1 / 2 ≤ (1 - q) ^ r := one_div_two_le_pow_balFanIn hq0 (by linarith)
    by_cases hAr_small : (1 - q') ^ r ≤ 1 / 4
    · exact (min_le_left _ _).trans (by linarith)
    · push Not at hAr_small
      have hArm1 : 1 / 4 ≤ (1 - q') ^ (r - 1) := by
        refine hAr_small.le.trans ?_
        have hsplit : r = (r - 1) + 1 := by omega
        conv_lhs => rw [hsplit, pow_succ]
        have hnn : 0 ≤ (1 - q') ^ (r - 1) := pow_nonneg (by linarith) _
        have hle1 : 1 - q' ≤ 1 := by linarith [pow_nonneg (by linarith : 0 ≤ 1 - a') w]
        nlinarith
      have hpow_diff : (w : ℝ) * Δ * q ≤ q' - q := by
        have h1a_pos : 0 < 1 - a := by linarith
        have h1a_le1 : 1 - a ≤ 1 := by linarith
        set u := Δ / (1 - a)
        have hu0 : 0 ≤ u := div_nonneg hΔ0 h1a_pos.le
        have hratio : 1 - a' = (1 + u) * (1 - a) := by unfold u Δ; field_simp; ring
        have hbern : 1 + (w : ℝ) * u ≤ (1 + u) ^ w := by
          have := one_add_mul_le_pow (a := u) (by linarith) w
          linarith
        have hq'_eq : q' = (1 + u) ^ w * q := by unfold q' q; rw [hratio, mul_pow]
        rw [hq'_eq]
        have hwu : (w : ℝ) * Δ ≤ (w : ℝ) * u := by
          unfold u
          rw [mul_div_assoc', le_div_iff₀ h1a_pos]
          nlinarith [mul_nonneg (Nat.cast_nonneg w) hΔ0]
        nlinarith [hq0]
      have hBrAr := pow_sub_pow_ge (a := 1 - q') (b := 1 - q) (by linarith) (by linarith) r
      have hsub_eq : (1 - q) - (1 - q') = q' - q := by ring
      rw [hsub_eq] at hBrAr
      refine (min_le_right _ _).trans (le_trans ?_ hBrAr)
      have h1 : (1 / 16 : ℝ) ≤ (r : ℝ) * (1 - q') ^ (r - 1) * q := by
        have hmul : (1 / 4 : ℝ) * (1 / 4 : ℝ) ≤ ((r : ℝ) * q) * (1 - q') ^ (r - 1) :=
          mul_le_mul hrq.le hArm1 (by norm_num) (by positivity)
        linarith
      calc ((w : ℝ) / 16) * Δ
          = (1 / 16 : ℝ) * ((w : ℝ) * Δ) := by ring
        _ ≤ ((r : ℝ) * (1 - q') ^ (r - 1) * q) * ((w : ℝ) * Δ) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (r : ℝ) * (1 - q') ^ (r - 1) * ((w : ℝ) * Δ * q) := by ring
        _ ≤ (r : ℝ) * (1 - q') ^ (r - 1) * (q' - q) :=
            mul_le_mul_of_nonneg_left hpow_diff (by positivity)

/-- Iterated `j`-step gap amplification for the alternating Tribes tree (`16 ≤ w`). -/
private lemma altProb_iter_amplify {w : ℕ} (hw : 16 ≤ w) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    ∀ j : ℕ, min (1 / 16 : ℝ) (((w : ℝ) / 16) ^ j * (1 / 2 - p)) ≤
      altProb w (1 / 2) j - altProb w p j
  | 0 => by simp [altProb]
  | j + 1 => by
    have ih := altProb_iter_amplify hw hp0 hp1 j
    have hstep := altProb_step_amplify (by omega : 5 ≤ w) hp0 hp1 j
    refine le_trans ?_ hstep
    refine le_min (min_le_left _ _) ?_
    have hmul : ((w : ℝ) / 16) * min (1 / 16 : ℝ) (((w : ℝ) / 16) ^ j * (1 / 2 - p)) ≤
        ((w : ℝ) / 16) * (altProb w (1 / 2) j - altProb w p j) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    refine le_trans ?_ hmul
    rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min ?_ ?_
    · refine (min_le_left _ _).trans ?_
      have : (16 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
      linarith
    · refine (min_le_right _ _).trans_eq ?_
      rw [pow_succ]; ring

private lemma altFanIn_pos {w : ℕ} (hw : 5 ≤ w) (j : ℕ) : 1 ≤ altFanIn w j := by
  obtain ⟨hlo, hhi⟩ := altProb_half_bounds hw j
  unfold altFanIn
  by_cases hev : j % 2 = 0
  · rw [ite_eq_left hev]
    exact balFanIn_pos (pow_pos (by linarith) w)
      ((pow_le_pow_left₀ (by linarith) hhi w).trans (three_quarters_pow_five_le_quarter hw) |>.trans
        (by norm_num))
  · rw [ite_eq_right hev]
    exact balFanIn_pos (pow_pos (by linarith) w)
      ((pow_le_pow_left₀ (by linarith) (by linarith) w).trans
        (three_quarters_pow_five_le_quarter hw) |>.trans (by norm_num))

private lemma altLeaves_pos {w : ℕ} (hw : 5 ≤ w) : ∀ j : ℕ, 1 ≤ altLeaves w j
  | 0 => le_rfl
  | j + 1 => by
    unfold altLeaves
    have h1 := altFanIn_pos hw j
    have h2 := altLeaves_pos hw j
    have h12 : 1 ≤ altFanIn w j * w := by simpa using Nat.mul_le_mul h1 (by omega : 1 ≤ w)
    simpa using Nat.mul_le_mul h12 h2

private lemma altFanIn_le_four_pow {w : ℕ} (hw : 5 ≤ w) (j : ℕ) :
    altFanIn w j ≤ 4 ^ w := by
  obtain ⟨hlo, hhi⟩ := altProb_half_bounds hw j
  have hbound : ∀ {q : ℝ}, (1 / 4 : ℝ) ^ w ≤ q → q < 1 → balFanIn q ≤ 4 ^ w := by
    intro q hq_ge hq1
    have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq_ge
    have hlt := balFanIn_mul_lt_one hq0 hq1
    have hreal : (balFanIn q : ℝ) ≤ (4 : ℝ) ^ w := by
      have h1 : (balFanIn q : ℝ) * (1 / 4 : ℝ) ^ w ≤ (balFanIn q : ℝ) * q :=
        mul_le_mul_of_nonneg_left hq_ge (Nat.cast_nonneg _)
      have h2 : (balFanIn q : ℝ) * (1 / 4 : ℝ) ^ w < 1 := lt_of_le_of_lt h1 hlt
      have h4 : (4 : ℝ) ^ w * (1 / 4 : ℝ) ^ w = 1 := by rw [← mul_pow]; norm_num
      have h3 : (balFanIn q : ℝ) * (1 / 4 : ℝ) ^ w < (4 : ℝ) ^ w * (1 / 4 : ℝ) ^ w := by linarith
      exact (lt_of_mul_lt_mul_right h3 (by positivity)).le
    exact_mod_cast hreal
  unfold altFanIn
  by_cases hev : j % 2 = 0
  · rw [ite_eq_left hev]
    exact hbound (pow_le_pow_left₀ (by norm_num) hlo w)
      ((pow_le_pow_left₀ (by linarith) hhi w).trans_lt
        ((three_quarters_pow_five_le_quarter hw).trans_lt (by norm_num)))
  · rw [ite_eq_right hev]
    exact hbound (pow_le_pow_left₀ (by norm_num) (by linarith) w)
      ((pow_le_pow_left₀ (by linarith) (by linarith) w).trans_lt
        ((three_quarters_pow_five_le_quarter hw).trans_lt (by norm_num)))

private lemma altLeaves_le_pow {w : ℕ} (hw : 5 ≤ w) :
    ∀ j : ℕ, altLeaves w j ≤ 2 ^ (3 * j * w)
  | 0 => by simp [altLeaves]
  | j + 1 => by
    have ih := altLeaves_le_pow hw j
    have hr := altFanIn_le_four_pow hw j
    have hw_le : w ≤ 2 ^ w := Nat.le_of_lt (Nat.lt_two_pow_self (n := w))
    unfold altLeaves
    calc altFanIn w j * w * altLeaves w j
        ≤ 4 ^ w * 2 ^ w * 2 ^ (3 * j * w) :=
          Nat.mul_le_mul (Nat.mul_le_mul hr hw_le) ih
      _ = 2 ^ (2 * w) * 2 ^ w * 2 ^ (3 * j * w) := by
          congr 2; rw [pow_mul]; norm_num
      _ = 2 ^ (3 * (j + 1) * w) := by
          rw [← pow_add, ← pow_add]; congr 1; ring

/-! ### Read-once Boolean evaluation and exact Bernoulli probability -/

/-- Read-once Boolean function computed by the Stage-`j` alternating Tribes tree on `altLeaves w j`
bits. -/
private noncomputable def altEval (w : ℕ) : (j : ℕ) → (Fin (altLeaves w j) → Bool) → Bool
  | 0, z => z ⟨0, by simp [altLeaves]⟩
  | j + 1, z =>
    if j % 2 = 0 then
      decide (∃ a : Fin (altFanIn w j), ∀ b : Fin w,
        altEval w j (fun c => z (finProdFinEquiv (finProdFinEquiv (a, b), c))) = true)
    else
      decide (∀ a : Fin (altFanIn w j), ∃ b : Fin w,
        altEval w j (fun c => z (finProdFinEquiv (finProdFinEquiv (a, b), c))) = true)

private lemma bernoulliAverage_finProd {n m : ℕ} (p : ℝ) (g : Fin n → (Fin m → Bool) → ℝ) :
    bernoulliAverage p (fun z : Fin (n * m) → Bool =>
      ∏ a : Fin n, g a (fun b : Fin m => z (finProdFinEquiv (a, b)))) =
      ∏ a : Fin n, bernoulliAverage p (g a) := by
  induction n with
  | zero =>
    simp [bernoulliAverage_const]
  | succ n ih =>
    let splitE : (Fin m ⊕ Fin (n * m)) ≃ Fin ((n + 1) * m) :=
      { toFun := Sum.elim (fun b => finProdFinEquiv (0, b))
          (fun c =>
            finProdFinEquiv ((finProdFinEquiv.symm c).1.succ, (finProdFinEquiv.symm c).2))
        invFun := fun idx =>
          Fin.cases (Sum.inl (finProdFinEquiv.symm idx).2)
            (fun a => Sum.inr (finProdFinEquiv (a, (finProdFinEquiv.symm idx).2)))
            (finProdFinEquiv.symm idx).1
        left_inv := by
          rintro (b | c)
          · simp only [Sum.elim_inl, Equiv.symm_apply_apply, Fin.cases_zero]
          · simp only [Sum.elim_inr, Equiv.symm_apply_apply, Fin.cases_succ,
              Prod.mk.eta, Equiv.apply_symm_apply]
        right_inv := by
          intro idx
          set q := finProdFinEquiv.symm idx
          have hq : idx = finProdFinEquiv q := (Equiv.apply_symm_apply _ _).symm
          rcases q with ⟨a, b⟩
          rw [hq]
          simp only [Equiv.symm_apply_apply]
          refine Fin.cases ?_ (fun a' => ?_) a
          · simp only [Fin.cases_zero, Sum.elim_inl]
          · simp only [Fin.cases_succ, Sum.elim_inr, Equiv.symm_apply_apply] }
    rw [← bernoulliAverage_reindex splitE p, bernoulliAverage_sumElim]
    have hfactor : ∀ (P₁ : Fin m → Bool) (P₂ : Fin (n * m) → Bool),
        (∏ a : Fin (n + 1),
          g a (fun b => (Sum.elim P₁ P₂) (splitE.symm (finProdFinEquiv (a, b))))) =
        g 0 P₁ * ∏ a : Fin n, g a.succ (fun b => P₂ (finProdFinEquiv (a, b))) := by
      intro P₁ P₂
      rw [Fin.prod_univ_succ]
      refine congrArg₂ (· * ·) ?_ ?_
      · congr 1; funext b
        simp only [splitE, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply,
          Fin.cases_zero, Sum.elim_inl]
      · refine Finset.prod_congr rfl fun a _ => ?_
        congr 1; funext b
        simp only [splitE, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply,
          Fin.cases_succ, Sum.elim_inr]
    simp_rw [hfactor, bernoulliAverage_const_mul, ih]
    rw [show (fun P₁ : Fin m → Bool =>
          g 0 P₁ * ∏ a : Fin n, bernoulliAverage p (g a.succ)) =
        fun P₁ => (∏ a : Fin n, bernoulliAverage p (g a.succ)) * g 0 P₁ from
        funext fun _ => mul_comm _ _,
      bernoulliAverage_const_mul, Fin.prod_univ_succ, mul_comm]

private lemma bernoulliAverage_bitVal_altEval (w : ℕ) (p : ℝ) :
    ∀ j : ℕ, bernoulliAverage p (fun z => bitVal ℝ (altEval w j z)) = altProb w p j
  | 0 => by
    change bernoulliAverage p (fun z : Fin 1 → Bool => bitVal ℝ (z 0)) = p
    have hrew : (fun z : Fin 1 → Bool => bitVal ℝ (z 0)) =
        fun z => ∏ i : Fin 1, bitVal ℝ (z i) := funext fun z => by simp
    rw [hrew, bernoulliAverage_prod]
    simp only [Fin.prod_univ_one, bitVal_false, bitVal_true]
    ring
  | j + 1 => by
    have ih := bernoulliAverage_bitVal_altEval w p j
    change bernoulliAverage p (fun z : Fin (altFanIn w j * w * altLeaves w j) → Bool =>
      bitVal ℝ (altEval w (j + 1) z)) = altProb w p (j + 1)
    by_cases hev : j % 2 = 0
    · have hpt : ∀ z : Fin (altFanIn w j * w * altLeaves w j) → Bool,
          bitVal ℝ (altEval w (j + 1) z) =
          1 - ∏ a : Fin (altFanIn w j), (1 - ∏ b : Fin w,
            bitVal ℝ (altEval w j (fun c => z (finProdFinEquiv (finProdFinEquiv (a, b), c))))) := by
        intro z
        simp only [altEval, hev, ite_true]
        have hinner : ∀ a : Fin (altFanIn w j),
            ∏ b : Fin w,
              bitVal ℝ (altEval w j (fun c => z (finProdFinEquiv (finProdFinEquiv (a, b), c)))) =
            if ∀ b : Fin w,
              altEval w j (fun c => z (finProdFinEquiv (finProdFinEquiv (a, b), c))) = true
            then 1 else 0 := fun a => by simp [bitVal, Fintype.prod_boole]
        simp_rw [hinner]
        by_cases h : ∃ a : Fin (altFanIn w j), ∀ b : Fin w,
            altEval w j (fun c => z (finProdFinEquiv (finProdFinEquiv (a, b), c))) = true
        · obtain ⟨a, ha⟩ := h
          rw [decide_eq_true ⟨a, ha⟩, bitVal_true,
            Finset.prod_eq_zero (mem_univ a) (by rw [ite_eq_left ha, sub_self]), sub_zero]
        · rw [decide_eq_false h, bitVal_false,
            Finset.prod_eq_one (fun a _ => by rw [ite_eq_right (fun ha => h ⟨a, ha⟩), sub_zero]),
            sub_self]
      simp_rw [hpt]
      rw [bernoulliAverage_sub, bernoulliAverage_const]
      simp only [altProb, hev, ite_true]
      congr 1
      let assocE : Fin (altFanIn w j * (w * altLeaves w j)) ≃
          Fin (altFanIn w j * w * altLeaves w j) :=
        finCongr (mul_assoc _ _ _).symm
      rw [← bernoulliAverage_reindex assocE p]
      have hre : (fun z : Fin (altFanIn w j * (w * altLeaves w j)) → Bool =>
          ∏ a : Fin (altFanIn w j), (1 - ∏ b : Fin w,
            bitVal ℝ (altEval w j (fun c =>
              z (assocE.symm (finProdFinEquiv (finProdFinEquiv (a, b), c))))))) =
          fun z => ∏ a : Fin (altFanIn w j), (1 - ∏ b : Fin w,
            bitVal ℝ (altEval w j (fun c =>
              z (finProdFinEquiv (a, finProdFinEquiv (b, c)))))) := by
        funext z
        refine Finset.prod_congr rfl fun a _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun b _ => ?_
        congr 1; congr 1; funext c
        congr 1
        apply Fin.ext
        simp [assocE, finCongr, finProdFinEquiv]
        ring
      rw [hre, bernoulliAverage_finProd (n := altFanIn w j) (m := w * altLeaves w j)
        (g := fun _ y =>
          1 - ∏ b : Fin w, bitVal ℝ (altEval w j (fun c => y (finProdFinEquiv (b, c)))))]
      have hblock : bernoulliAverage p (fun y : Fin (w * altLeaves w j) → Bool =>
            1 - ∏ b : Fin w, bitVal ℝ (altEval w j (fun c => y (finProdFinEquiv (b, c))))) =
          1 - altProb w p j ^ w := by
        rw [bernoulliAverage_sub, bernoulliAverage_const,
          bernoulliAverage_finProd (n := w) (m := altLeaves w j)
            (g := fun _ z => bitVal ℝ (altEval w j z))]
        simp [ih]
      simp_rw [hblock, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simp [altFanIn, hev]
    · have hpt : ∀ z : Fin (altFanIn w j * w * altLeaves w j) → Bool,
          bitVal ℝ (altEval w (j + 1) z) =
          ∏ a : Fin (altFanIn w j), (1 - ∏ b : Fin w,
            (1 - bitVal ℝ (altEval w j (fun c =>
              z (finProdFinEquiv (finProdFinEquiv (a, b), c)))))) := by
        intro z
        simp only [altEval, hev, ite_false]
        have hinner : ∀ a : Fin (altFanIn w j),
            ∏ b : Fin w,
              (1 - bitVal ℝ (altEval w j (fun c =>
                z (finProdFinEquiv (finProdFinEquiv (a, b), c))))) =
            if ∀ b : Fin w,
              altEval w j (fun c => z (finProdFinEquiv (finProdFinEquiv (a, b), c))) = false
            then 1 else 0 := fun a => by
          by_cases hall : ∀ b : Fin w,
              altEval w j (fun c => z (finProdFinEquiv (finProdFinEquiv (a, b), c))) = false
          · rw [ite_eq_left hall]
            exact Finset.prod_eq_one fun b _ => by rw [hall b, bitVal_false, sub_zero]
          · rw [ite_eq_right hall]
            push Not at hall
            obtain ⟨b, hb⟩ := hall
            have hbt :
                altEval w j (fun c => z (finProdFinEquiv (finProdFinEquiv (a, b), c))) = true :=
              Bool.eq_true_of_not_eq_false hb
            exact Finset.prod_eq_zero (mem_univ b) (by rw [hbt, bitVal_true, sub_self])
        simp_rw [hinner]
        by_cases h : ∀ a : Fin (altFanIn w j), ∃ b : Fin w,
            altEval w j (fun c => z (finProdFinEquiv (finProdFinEquiv (a, b), c))) = true
        · rw [decide_eq_true h, bitVal_true]
          refine (Finset.prod_eq_one fun a _ => ?_).symm
          obtain ⟨b, hb⟩ := h a
          rw [ite_eq_right (fun hall => by rw [hall b] at hb; cases hb), sub_zero]
        · rw [decide_eq_false h, bitVal_false]
          push Not at h
          obtain ⟨a, ha⟩ := h
          have hall : ∀ b : Fin w,
              altEval w j (fun c => z (finProdFinEquiv (finProdFinEquiv (a, b), c))) = false :=
            fun b => Bool.eq_false_iff.mpr (ha b)
          exact (Finset.prod_eq_zero (mem_univ a) (by rw [ite_eq_left hall, sub_self])).symm
      simp_rw [hpt]
      simp only [altProb, hev, ite_false]
      let assocE : Fin (altFanIn w j * (w * altLeaves w j)) ≃
          Fin (altFanIn w j * w * altLeaves w j) :=
        finCongr (mul_assoc _ _ _).symm
      rw [← bernoulliAverage_reindex assocE p]
      have hre : (fun z : Fin (altFanIn w j * (w * altLeaves w j)) → Bool =>
          ∏ a : Fin (altFanIn w j), (1 - ∏ b : Fin w,
            (1 - bitVal ℝ (altEval w j (fun c =>
              z (assocE.symm (finProdFinEquiv (finProdFinEquiv (a, b), c)))))))) =
          fun z => ∏ a : Fin (altFanIn w j), (1 - ∏ b : Fin w,
            (1 - bitVal ℝ (altEval w j (fun c =>
              z (finProdFinEquiv (a, finProdFinEquiv (b, c))))))) := by
        funext z
        refine Finset.prod_congr rfl fun a _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun b _ => ?_
        congr 1; congr 1; congr 1; funext c
        congr 1
        apply Fin.ext
        simp [assocE, finCongr, finProdFinEquiv]
        ring
      rw [hre, bernoulliAverage_finProd (n := altFanIn w j) (m := w * altLeaves w j)
        (g := fun _ y =>
          1 - ∏ b : Fin w, (1 - bitVal ℝ (altEval w j (fun c => y (finProdFinEquiv (b, c))))))]
      have hblock : bernoulliAverage p (fun y : Fin (w * altLeaves w j) → Bool =>
            1 - ∏ b : Fin w, (1 - bitVal ℝ (altEval w j (fun c => y (finProdFinEquiv (b, c)))))) =
          1 - (1 - altProb w p j) ^ w := by
        rw [bernoulliAverage_sub, bernoulliAverage_const,
          bernoulliAverage_finProd (n := w) (m := altLeaves w j)
            (g := fun _ z => 1 - bitVal ℝ (altEval w j z))]
        have h1 : bernoulliAverage p (fun z => 1 - bitVal ℝ (altEval w j z)) =
            1 - altProb w p j := by
          rw [bernoulliAverage_sub, bernoulliAverage_const, ih]
        simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simp_rw [hblock, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simp [altFanIn, hev]

/-! ### Merged-gate circuit construction (`andOrCost`-depth `≤ j + 2`, total `depth ≤ j + 3`) -/

/-- Number of sibling subcircuits in the merged Stage-`j` representation (`2` clauses at `j = 0`,
`altFanIn w (j - 1)` at `j ≥ 1`). -/
private noncomputable def altSiblings (w : ℕ) : ℕ → ℕ
  | 0 => 2
  | j + 1 => altFanIn w j

/-- Clause 0 of the 2-CNF for `x_{2i} ^^ x_{2i+1}`: `x_{2i} ∨ x_{2i+1}`. -/
private def xorClausePos (n i : ℕ) (hi : 2 * i + 1 < n) : Circuit Unbounded.signature n 1 :=
  Circuit.oneGate (Unbounded.Op.or 2) ![⟨2 * i, by omega⟩, ⟨2 * i + 1, hi⟩]

/-- Clause 1 of the 2-CNF for `x_{2i} ^^ x_{2i+1}`: `¬x_{2i} ∨ ¬x_{2i+1}`. -/
private def xorClauseNeg (n i : ℕ) (hi : 2 * i + 1 < n) : Circuit Unbounded.signature n 1 :=
  (Circuit.oneGate (Unbounded.Op.or 2) (id : Fin 2 → Fin 2)).comp
    (Circuit.pi ![Circuit.oneGate Unbounded.Op.not (fun _ => ⟨2 * i, by omega⟩),
      Circuit.oneGate Unbounded.Op.not (fun _ => ⟨2 * i + 1, hi⟩)])

private lemma eval_xorClausePos {n i : ℕ} (hi : 2 * i + 1 < n) (x : BitString n) :
    (xorClausePos n i hi).eval Unbounded.interpretation x 0 =
      (x ⟨2 * i, by omega⟩ || x ⟨2 * i + 1, hi⟩) := by
  simp [xorClausePos, Fin.exists_fin_two]

private lemma eval_xorClauseNeg {n i : ℕ} (hi : 2 * i + 1 < n) (x : BitString n) :
    (xorClauseNeg n i hi).eval Unbounded.interpretation x 0 =
      (!x ⟨2 * i, by omega⟩ || !x ⟨2 * i + 1, hi⟩) := by
  simp [xorClauseNeg, Fin.exists_fin_two]

private lemma depthWith_xorClausePos {n i : ℕ} (hi : 2 * i + 1 < n) :
    (xorClausePos n i hi).depthWith Unbounded.andOrCost ≤ 1 := by
  simp [xorClausePos]

private lemma depth_xorClausePos {n i : ℕ} (hi : 2 * i + 1 < n) :
    (xorClausePos n i hi).depth ≤ 2 := by
  simp [xorClausePos]

private lemma depthWith_xorClauseNeg {n i : ℕ} (hi : 2 * i + 1 < n) :
    (xorClauseNeg n i hi).depthWith Unbounded.andOrCost ≤ 1 := by
  refine (Circuit.depthWith_comp_le (σ := Unbounded.signature) Unbounded.andOrCost _ _).trans ?_
  have h1 : (Circuit.oneGate (σ := Unbounded.signature) (Unbounded.Op.or 2)
      (id : Fin 2 → Fin 2)).depthWith Unbounded.andOrCost = 1 := by simp
  have h2 : (Circuit.pi ![Circuit.oneGate (σ := Unbounded.signature) Unbounded.Op.not
        (fun _ => ⟨2 * i, by omega⟩),
      Circuit.oneGate (σ := Unbounded.signature) Unbounded.Op.not
        (fun _ => ⟨2 * i + 1, hi⟩)]).depthWith
      Unbounded.andOrCost ≤ 0 := by
    refine Circuit.depthWith_pi_le _ _ fun j => ?_
    fin_cases j <;> simp
  omega

private lemma depth_xorClauseNeg {n i : ℕ} (hi : 2 * i + 1 < n) :
    (xorClauseNeg n i hi).depth ≤ 2 := by
  refine (Circuit.depth_comp_le _ _).trans ?_
  have h1 : (Circuit.oneGate (σ := Unbounded.signature) (Unbounded.Op.or 2)
      (id : Fin 2 → Fin 2)).depth = 1 := by simp
  have h2 : (Circuit.pi ![Circuit.oneGate (σ := Unbounded.signature) Unbounded.Op.not
        (fun _ => ⟨2 * i, by omega⟩),
      Circuit.oneGate (σ := Unbounded.signature) Unbounded.Op.not
        (fun _ => ⟨2 * i + 1, hi⟩)]).depth ≤ 1 := by
    refine Circuit.depth_pi_le _ fun j => ?_
    fin_cases j <;> simp
  omega

private lemma size_xorClausePos {n i : ℕ} (hi : 2 * i + 1 < n) :
    (xorClausePos n i hi).size = 1 := rfl

private lemma size_xorClauseNeg {n i : ℕ} (hi : 2 * i + 1 < n) :
    (xorClauseNeg n i hi).size = 3 := by
  simp [xorClauseNeg, Fin.sum_univ_two]

private lemma altLayer_sub_bound {w n j offset : ℕ}
    (hoff : 2 * (offset + altLeaves w (j + 1)) ≤ n)
    (a : Fin (altFanIn w j)) (b : Fin w) :
    2 * (offset + (a.1 * w + b.1) * altLeaves w j + altLeaves w j) ≤ n := by
  unfold altLeaves at hoff
  have ha : a.1 + 1 ≤ altFanIn w j := a.2
  have hb : b.1 + 1 ≤ w := b.2
  have h1 : a.1 * w + b.1 + 1 ≤ altFanIn w j * w := by
    calc a.1 * w + b.1 + 1 ≤ a.1 * w + w := by omega
      _ = (a.1 + 1) * w := by ring
      _ ≤ altFanIn w j * w := Nat.mul_le_mul_right w ha
  have h2 : (a.1 * w + b.1) * altLeaves w j + altLeaves w j ≤
      altFanIn w j * w * altLeaves w j := by
    have : (a.1 * w + b.1) * altLeaves w j + altLeaves w j =
        (a.1 * w + b.1 + 1) * altLeaves w j := by ring
    rw [this]; exact Nat.mul_le_mul_right _ h1
  omega

/-- Recursive merged-gate circuit family for Stage `j` starting at pair-XOR index `offset`.
Its implicit top connective is `AND` for even `j` and `OR` for odd `j`. -/
private noncomputable def altLayer (w n : ℕ) :
    (j : ℕ) → (offset : ℕ) → (2 * (offset + altLeaves w j) ≤ n) →
    Fin (altSiblings w j) → Circuit Unbounded.signature n 1
  | 0, offset, hoff =>
    ![xorClausePos n offset (by simp [altLeaves] at hoff; omega),
      xorClauseNeg n offset (by simp [altLeaves] at hoff; omega)]
  | j + 1, offset, hoff => fun a =>
    let children : Circuit Unbounded.signature n (w * altSiblings w j) :=
      Circuit.pi fun idx : Fin (w * altSiblings w j) =>
        let q := finProdFinEquiv.symm idx
        altLayer w n j (offset + (a.1 * w + q.1.1) * altLeaves w j)
          (altLayer_sub_bound hoff a q.1) q.2
    if j % 2 = 0 then
      (Circuit.oneGate (σ := Unbounded.signature)
        (Unbounded.Op.and (w * altSiblings w j)) id).comp children
    else
      (Circuit.oneGate (σ := Unbounded.signature)
        (Unbounded.Op.or (w * altSiblings w j)) id).comp children

private lemma altLayer_eval (w n : ℕ) :
    ∀ (j offset : ℕ) (hoff : 2 * (offset + altLeaves w j) ≤ n) (x : BitString n),
      (if j % 2 = 0 then
          decide (∀ s : Fin (altSiblings w j),
            (altLayer w n j offset hoff s).eval Unbounded.interpretation x 0 = true)
        else
          decide (∃ s : Fin (altSiblings w j),
            (altLayer w n j offset hoff s).eval Unbounded.interpretation x 0 = true)) =
      altEval w j (fun c =>
        xor (x ⟨2 * (offset + c.1), by omega⟩) (x ⟨2 * (offset + c.1) + 1, by omega⟩))
  | 0, offset, hoff, x => by
    simp only [Nat.zero_mod, ite_true, altEval, altSiblings, altLayer, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      eval_xorClausePos, eval_xorClauseNeg, add_zero]
    cases x ⟨2 * offset, by simp [altLeaves] at hoff; omega⟩ <;>
      cases x ⟨2 * offset + 1, by simp [altLeaves] at hoff; omega⟩ <;> decide
  | j + 1, offset, hoff, x => by
    have hchild : ∀ (a : Fin (altFanIn w j)) (b : Fin w),
        (fun c : Fin (altLeaves w j) =>
          xor (x ⟨2 * (offset + (a.1 * w + b.1) * altLeaves w j + c.1),
                by have := altLayer_sub_bound hoff a b; omega⟩)
              (x ⟨2 * (offset + (a.1 * w + b.1) * altLeaves w j + c.1) + 1,
                by have := altLayer_sub_bound hoff a b; omega⟩)) =
        fun c : Fin (altLeaves w j) =>
          xor (x ⟨2 * (offset + (finProdFinEquiv (finProdFinEquiv (a, b), c)).1),
                by have hlt : (finProdFinEquiv (finProdFinEquiv (a, b), c)).1 <
                      altLeaves w (j + 1) := (finProdFinEquiv (finProdFinEquiv (a, b), c)).2
                   omega⟩)
              (x ⟨2 * (offset + (finProdFinEquiv (finProdFinEquiv (a, b), c)).1) + 1,
                by have hlt : (finProdFinEquiv (finProdFinEquiv (a, b), c)).1 <
                      altLeaves w (j + 1) := (finProdFinEquiv (finProdFinEquiv (a, b), c)).2
                   omega⟩) := by
      intro a b; funext c
      have hidx : offset + (a.1 * w + b.1) * altLeaves w j + c.1 =
          offset + (finProdFinEquiv (finProdFinEquiv (a, b), c)).1 := by
        simp [finProdFinEquiv]; ring
      congr 1 <;> congr 1 <;> exact Fin.ext (by dsimp; omega)
    by_cases hev : j % 2 = 0
    · have hodd : ¬ ((j + 1) % 2 = 0) := by omega
      rw [ite_eq_right hodd]
      unfold altEval
      rw [ite_eq_left hev]
      refine decide_eq_decide.mpr (exists_congr fun a => ?_)
      simp only [altLayer, hev, ite_true, Circuit.eval_comp, Circuit.eval_oneGate,
        Circuit.eval_pi, Unbounded.interpretation_and, id_eq, decide_eq_true_eq]
      constructor
      · intro hall b
        have ih := altLayer_eval w n j (offset + (a.1 * w + b.1) * altLeaves w j)
          (altLayer_sub_bound hoff a b) x
        rw [ite_eq_left hev, hchild a b] at ih
        rw [← ih, decide_eq_true_eq]
        intro s
        have h := hall (finProdFinEquiv (b, s))
        simpa only [Equiv.symm_apply_apply] using h
      · intro hall idx
        set q := finProdFinEquiv.symm idx
        have ih := altLayer_eval w n j (offset + (a.1 * w + q.1.1) * altLeaves w j)
          (altLayer_sub_bound hoff a q.1) x
        rw [ite_eq_left hev, hchild a q.1] at ih
        have htrue : decide (∀ s, _) = true := ih.trans (hall q.1)
        exact (decide_eq_true_eq.mp htrue) q.2
    · have hev1 : (j + 1) % 2 = 0 := by omega
      rw [ite_eq_left hev1]
      unfold altEval
      rw [ite_eq_right hev]
      refine decide_eq_decide.mpr (forall_congr' fun a => ?_)
      simp only [altLayer, hev, ite_false, Circuit.eval_comp, Circuit.eval_oneGate,
        Circuit.eval_pi, Unbounded.interpretation_or, id_eq, decide_eq_true_eq]
      constructor
      · rintro ⟨idx, hidx⟩
        set q := finProdFinEquiv.symm idx
        refine ⟨q.1, ?_⟩
        have ih := altLayer_eval w n j (offset + (a.1 * w + q.1.1) * altLeaves w j)
          (altLayer_sub_bound hoff a q.1) x
        rw [ite_eq_right hev, hchild a q.1] at ih
        rw [← ih, decide_eq_true_eq]
        exact ⟨q.2, hidx⟩
      · rintro ⟨b, hb⟩
        have ih := altLayer_eval w n j (offset + (a.1 * w + b.1) * altLeaves w j)
          (altLayer_sub_bound hoff a b) x
        rw [ite_eq_right hev, hchild a b] at ih
        obtain ⟨s, hs⟩ := decide_eq_true_eq.mp (ih.trans hb)
        exact ⟨finProdFinEquiv (b, s), by simpa only [Equiv.symm_apply_apply] using hs⟩

private lemma altLayer_depthWith_le (w n : ℕ) :
    ∀ (j offset : ℕ) (hoff : 2 * (offset + altLeaves w j) ≤ n) (s : Fin (altSiblings w j)),
      (altLayer w n j offset hoff s).depthWith Unbounded.andOrCost ≤ j + 1
  | 0, offset, hoff, s => by
    fin_cases s
    · exact depthWith_xorClausePos _
    · exact depthWith_xorClauseNeg _
  | j + 1, offset, hoff, a => by
    unfold altLayer
    dsimp only
    split_ifs
    · refine (Circuit.depthWith_comp_le (σ := Unbounded.signature)
        Unbounded.andOrCost _ _).trans ?_
      have h1 : (Circuit.oneGate (σ := Unbounded.signature)
          (Unbounded.Op.and (w * altSiblings w j)) id).depthWith
          Unbounded.andOrCost = 1 := by simp
      have h2 : (Circuit.pi fun idx : Fin (w * altSiblings w j) =>
          altLayer w n j (offset + (a.1 * w + (finProdFinEquiv.symm idx).1.1) * altLeaves w j)
            (altLayer_sub_bound hoff a (finProdFinEquiv.symm idx).1)
            (finProdFinEquiv.symm idx).2).depthWith Unbounded.andOrCost ≤ j + 1 :=
        Circuit.depthWith_pi_le _ _ fun idx => altLayer_depthWith_le w n j _ _ _
      omega
    · refine (Circuit.depthWith_comp_le (σ := Unbounded.signature)
        Unbounded.andOrCost _ _).trans ?_
      have h1 : (Circuit.oneGate (σ := Unbounded.signature)
          (Unbounded.Op.or (w * altSiblings w j)) id).depthWith
          Unbounded.andOrCost = 1 := by simp
      have h2 : (Circuit.pi fun idx : Fin (w * altSiblings w j) =>
          altLayer w n j (offset + (a.1 * w + (finProdFinEquiv.symm idx).1.1) * altLeaves w j)
            (altLayer_sub_bound hoff a (finProdFinEquiv.symm idx).1)
            (finProdFinEquiv.symm idx).2).depthWith Unbounded.andOrCost ≤ j + 1 :=
        Circuit.depthWith_pi_le _ _ fun idx => altLayer_depthWith_le w n j _ _ _
      omega

private lemma altLayer_depth_le (w n : ℕ) :
    ∀ (j offset : ℕ) (hoff : 2 * (offset + altLeaves w j) ≤ n) (s : Fin (altSiblings w j)),
      (altLayer w n j offset hoff s).depth ≤ j + 2
  | 0, offset, hoff, s => by
    fin_cases s
    · exact depth_xorClausePos _
    · exact depth_xorClauseNeg _
  | j + 1, offset, hoff, a => by
    unfold altLayer
    dsimp only
    split_ifs
    · refine (Circuit.depth_comp_le _ _).trans ?_
      have h1 : (Circuit.oneGate (σ := Unbounded.signature)
          (Unbounded.Op.and (w * altSiblings w j)) id).depth = 1 := by simp
      have h2 : (Circuit.pi fun idx : Fin (w * altSiblings w j) =>
          altLayer w n j (offset + (a.1 * w + (finProdFinEquiv.symm idx).1.1) * altLeaves w j)
            (altLayer_sub_bound hoff a (finProdFinEquiv.symm idx).1)
            (finProdFinEquiv.symm idx).2).depth ≤ j + 2 :=
        Circuit.depth_pi_le _ fun idx => altLayer_depth_le w n j _ _ _
      omega
    · refine (Circuit.depth_comp_le _ _).trans ?_
      have h1 : (Circuit.oneGate (σ := Unbounded.signature)
          (Unbounded.Op.or (w * altSiblings w j)) id).depth = 1 := by simp
      have h2 : (Circuit.pi fun idx : Fin (w * altSiblings w j) =>
          altLayer w n j (offset + (a.1 * w + (finProdFinEquiv.symm idx).1.1) * altLeaves w j)
            (altLayer_sub_bound hoff a (finProdFinEquiv.symm idx).1)
            (finProdFinEquiv.symm idx).2).depth ≤ j + 2 :=
        Circuit.depth_pi_le _ fun idx => altLayer_depth_le w n j _ _ _
      omega

private lemma altLayer_size_sum_le {w : ℕ} (hw : 5 ≤ w) (n : ℕ) :
    ∀ (j offset : ℕ) (hoff : 2 * (offset + altLeaves w j) ≤ n),
      ∑ s : Fin (altSiblings w j), (altLayer w n j offset hoff s).size ≤
        (4 + j) * altLeaves w j
  | 0, offset, hoff => by
    change ∑ s : Fin 2, (altLayer w n 0 offset hoff s).size ≤ 4
    rw [Fin.sum_univ_two]
    simp [altLayer, size_xorClausePos, size_xorClauseNeg]
  | j + 1, offset, hoff => by
    have hterm : ∀ a : Fin (altFanIn w j),
        (altLayer w n (j + 1) offset hoff a).size ≤ (4 + (j + 1)) * (w * altLeaves w j) := by
      intro a
      have hsize : (altLayer w n (j + 1) offset hoff a).size =
          1 + ∑ idx : Fin (w * altSiblings w j),
            (altLayer w n j (offset + (a.1 * w + (finProdFinEquiv.symm idx).1.1) * altLeaves w j)
              (altLayer_sub_bound hoff a (finProdFinEquiv.symm idx).1)
              (finProdFinEquiv.symm idx).2).size := by
        conv_lhs => unfold altLayer
        dsimp only
        split_ifs <;>
          simp only [Circuit.size_comp, Circuit.size_oneGate, Circuit.size_pi, Nat.add_comm]
      rw [hsize, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      have heq : ∑ b : Fin w, ∑ s : Fin (altSiblings w j),
          (altLayer w n j
            (offset + (a.1 * w + (finProdFinEquiv.symm (finProdFinEquiv (b, s))).1.1) *
              altLeaves w j)
            (altLayer_sub_bound hoff a (finProdFinEquiv.symm (finProdFinEquiv (b, s))).1)
            (finProdFinEquiv.symm (finProdFinEquiv (b, s))).2).size =
          ∑ b : Fin w, ∑ s : Fin (altSiblings w j),
            (altLayer w n j (offset + (a.1 * w + b.1) * altLeaves w j)
              (altLayer_sub_bound hoff a b) s).size := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun s _ => ?_
        simp only [Equiv.symm_apply_apply]
      rw [heq]
      have hinner : ∑ b : Fin w, ∑ s : Fin (altSiblings w j),
          (altLayer w n j (offset + (a.1 * w + b.1) * altLeaves w j)
            (altLayer_sub_bound hoff a b) s).size ≤
          ∑ _b : Fin w, (4 + j) * altLeaves w j :=
        Finset.sum_le_sum fun b _ => altLayer_size_sum_le hw n j _ _
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hinner
      have hpos : 1 ≤ w * altLeaves w j := by
        have := altLeaves_pos hw j; nlinarith
      calc 1 + ∑ b : Fin w, ∑ s : Fin (altSiblings w j),
              (altLayer w n j (offset + (a.1 * w + b.1) * altLeaves w j)
                (altLayer_sub_bound hoff a b) s).size
          ≤ 1 + w * ((4 + j) * altLeaves w j) := by omega
        _ ≤ w * altLeaves w j + w * ((4 + j) * altLeaves w j) := by omega
        _ = (4 + (j + 1)) * (w * altLeaves w j) := by ring
    calc ∑ a : Fin (altSiblings w (j + 1)), (altLayer w n (j + 1) offset hoff a).size
        ≤ ∑ _a : Fin (altFanIn w j), (4 + (j + 1)) * (w * altLeaves w j) :=
          Finset.sum_le_sum fun a _ => hterm a
      _ = altFanIn w j * ((4 + (j + 1)) * (w * altLeaves w j)) := by simp
      _ = (4 + (j + 1)) * altLeaves w (j + 1) := by
          rw [show altLeaves w (j + 1) = altFanIn w j * w * altLeaves w j from rfl]; ring

/-- The complete merged-gate circuit of `andOrCost`-depth `≤ j + 2`, total `depth ≤ j + 3`, and
linear size `≤ (4 + j) * n + 1`, computing Stage-`j` alternating Tribes on the first
`altLeaves w j` pair-XORs of `x : BitString n`. -/
private noncomputable def altCircuit (w n j : ℕ) (hle : 2 * altLeaves w j ≤ n) :
    Circuit Unbounded.signature n 1 :=
  let children := Circuit.pi (altLayer w n j 0 (by simpa using hle))
  if j % 2 = 0 then
    (Circuit.oneGate (σ := Unbounded.signature)
      (Unbounded.Op.and (altSiblings w j)) id).comp children
  else
    (Circuit.oneGate (σ := Unbounded.signature)
      (Unbounded.Op.or (altSiblings w j)) id).comp children

private lemma altCircuit_eval (w n j : ℕ) (hle : 2 * altLeaves w j ≤ n) (x : BitString n) :
    (altCircuit w n j hle).eval Unbounded.interpretation x 0 =
      altEval w j (fun c => xor (x ⟨2 * c.1, by omega⟩) (x ⟨2 * c.1 + 1, by omega⟩)) := by
  have hl := altLayer_eval w n j 0 (by simpa using hle) x
  unfold altCircuit; dsimp only
  by_cases hev : j % 2 = 0
  · rw [ite_eq_left hev] at hl
    simpa only [hev, ite_true, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_pi,
      Unbounded.interpretation_and, id_eq, zero_add] using hl
  · rw [ite_eq_right hev] at hl
    simpa only [hev, ite_false, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_pi,
      Unbounded.interpretation_or, id_eq, zero_add] using hl

private lemma altCircuit_depthWith_le (w n j : ℕ) (hle : 2 * altLeaves w j ≤ n) :
    (altCircuit w n j hle).depthWith Unbounded.andOrCost ≤ j + 2 := by
  unfold altCircuit; dsimp only
  have h2 : (Circuit.pi (altLayer w n j 0 (by simpa using hle))).depthWith
      Unbounded.andOrCost ≤ j + 1 :=
    Circuit.depthWith_pi_le _ _ fun s => altLayer_depthWith_le w n j 0 _ s
  split_ifs
  · refine (Circuit.depthWith_comp_le (σ := Unbounded.signature)
      Unbounded.andOrCost _ _).trans ?_
    have h1 : (Circuit.oneGate (σ := Unbounded.signature)
        (Unbounded.Op.and (altSiblings w j)) id).depthWith
        Unbounded.andOrCost = 1 := by simp
    omega
  · refine (Circuit.depthWith_comp_le (σ := Unbounded.signature)
      Unbounded.andOrCost _ _).trans ?_
    have h1 : (Circuit.oneGate (σ := Unbounded.signature)
        (Unbounded.Op.or (altSiblings w j)) id).depthWith
        Unbounded.andOrCost = 1 := by simp
    omega

private lemma altCircuit_depth_le (w n j : ℕ) (hle : 2 * altLeaves w j ≤ n) :
    (altCircuit w n j hle).depth ≤ j + 3 := by
  unfold altCircuit; dsimp only
  have h2 : (Circuit.pi (altLayer w n j 0 (by simpa using hle))).depth ≤ j + 2 :=
    Circuit.depth_pi_le _ fun s => altLayer_depth_le w n j 0 _ s
  split_ifs
  · refine (Circuit.depth_comp_le _ _).trans ?_
    have h1 : (Circuit.oneGate (σ := Unbounded.signature)
        (Unbounded.Op.and (altSiblings w j)) id).depth = 1 := by simp
    omega
  · refine (Circuit.depth_comp_le _ _).trans ?_
    have h1 : (Circuit.oneGate (σ := Unbounded.signature)
        (Unbounded.Op.or (altSiblings w j)) id).depth = 1 := by simp
    omega

private lemma altCircuit_size_le {w : ℕ} (hw : 5 ≤ w) (n j : ℕ) (hle : 2 * altLeaves w j ≤ n) :
    (altCircuit w n j hle).size ≤ (4 + j) * n + 1 := by
  have hsize : (altCircuit w n j hle).size =
      1 + ∑ s : Fin (altSiblings w j), (altLayer w n j 0 (by simpa using hle) s).size := by
    unfold altCircuit; dsimp only
    split_ifs <;>
      simp only [Circuit.size_comp, Circuit.size_oneGate, Circuit.size_pi, Nat.add_comm]
  rw [hsize]
  have hsum := altLayer_size_sum_le hw n j 0 (by simpa using hle)
  have hle' : altLeaves w j ≤ n := by omega
  have : (4 + j) * altLeaves w j ≤ (4 + j) * n := Nat.mul_le_mul_left _ hle'
  omega

/-! ### Uniform depth-`d` alternating Tribes language and Theorem 2 -/

private lemma width_ge_sixteen {d n : ℕ} (hd : 3 ≤ d) (hn : 2 ^ (48 * (d - 2) + 1) ≤ n) :
    16 ≤ (Nat.log 2 (n / 2)) / (3 * (d - 2)) := by
  set m := d - 2
  have hhalf : 2 ^ (48 * m) ≤ n / 2 := by
    have : 2 ^ (48 * m + 1) = 2 * 2 ^ (48 * m) := by rw [pow_succ]; ring
    omega
  have hlog : 48 * m ≤ Nat.log 2 (n / 2) := Nat.le_log_of_pow_le (by norm_num) hhalf
  exact (Nat.le_div_iff_mul_le (by omega : 0 < 3 * m)).mpr (by omega)

private lemma two_mul_altLeaves_le {d n : ℕ} (hd : 3 ≤ d) (hn : 2 ^ (48 * (d - 2) + 1) ≤ n) :
    2 * altLeaves ((Nat.log 2 (n / 2)) / (3 * (d - 2))) (d - 2) ≤ n := by
  set m := d - 2
  set w := (Nat.log 2 (n / 2)) / (3 * m)
  have hw16 : 16 ≤ w := width_ge_sixteen hd hn
  have h1 := altLeaves_le_pow (by omega : 5 ≤ w) m
  have h2 : 3 * m * w ≤ Nat.log 2 (n / 2) := Nat.mul_div_le _ _
  have h3 : 2 ^ (3 * m * w) ≤ n / 2 :=
    (Nat.pow_le_pow_right (by norm_num) h2).trans
      (Nat.pow_log_le_self 2 (by
        have : 2 ^ (48 * m + 1) = 2 * 2 ^ (48 * m) := by rw [pow_succ]; ring
        have : 1 ≤ 2 ^ (48 * m) := Nat.one_le_two_pow
        omega))
  omega

/-- The uniform depth-`d` alternating Tribes language (for `d ≥ 3`). On input length `n` with
`2 ^ (48 * (d - 2) + 1) ≤ n`, it evaluates `altCircuit w n (d - 2)` where
`w = (Nat.log 2 (n / 2)) / (3 * (d - 2))`; on smaller lengths it returns `false`. -/
noncomputable def altTribesLanguage (d : ℕ) : Language Bool :=
  Language.ofSlices fun n x =>
    if h : 3 ≤ d ∧ 2 ^ (48 * (d - 2) + 1) ≤ n then
      (altCircuit ((Nat.log 2 (n / 2)) / (3 * (d - 2))) n (d - 2)
        (two_mul_altLeaves_le h.1 h.2)).eval Unbounded.interpretation x 0
    else false

/-- `altTribesLanguage d` belongs to `AC d` (hence also to `AC0`) for every `d ≥ 3`. -/
theorem altTribesLanguage_mem_AC {d : ℕ} (hd : 3 ≤ d) : altTribesLanguage d ∈ AC d := by
  refine ⟨fun n => (d + 2) * n + 1, by fun_prop, fun n => ?_⟩
  by_cases hn : 2 ^ (48 * (d - 2) + 1) ≤ n
  · let m := d - 2
    let w := (Nat.log 2 (n / 2)) / (3 * m)
    have hw16 : 16 ≤ w := width_ge_sixteen hd hn
    have hw5 : 5 ≤ w := by omega
    have hle : 2 * altLeaves w m ≤ n := two_mul_altLeaves_le hd hn
    refine ⟨altCircuit w n m hle, ?_, ?_, ?_, ?_⟩
    · intro x
      funext j
      rw [Fin.fin_one_eq_zero j]
      simp [single, altTribesLanguage, Language.slice_ofSlices, hd, hn, w, m]
    · exact (altCircuit_depthWith_le w n m hle).trans (by omega)
    · exact (altCircuit_depth_le w n m hle).trans (by omega)
    · exact (altCircuit_size_le hw5 n m hle).trans (by
        have : 4 + m ≤ d + 2 := by omega
        exact Nat.add_le_add_right (Nat.mul_le_mul_right n this) 1)
  · refine ⟨Unbounded.constCircuit (Signature.Hom.id _) false, ?_, ?_, ?_, ?_⟩
    · intro x
      funext j
      rw [Fin.fin_one_eq_zero j]
      simp [single, altTribesLanguage, Language.slice_ofSlices, hn]
    · simp [Unbounded.constCircuit]; omega
    · exact (Unbounded.depth_constCircuit_le (φ := Signature.Hom.id _) false).trans (by omega)
    · simp only [Unbounded.size_constCircuit]; omega

theorem altTribesLanguage_mem_AC0 {d : ℕ} (hd : 3 ≤ d) : altTribesLanguage d ∈ AC0 :=
  AC_subset_AC0 d (altTribesLanguage_mem_AC hd)

/-- Explicit quantitative core of Theorem 2 for every depth `d ≥ 3`. -/
private lemma theorem2_ac_lower_bound_explicit {d : ℕ} (hd : 3 ≤ d)
    {n : ℕ} {lam : ℝ} (hn : 2 ^ (48 * (d - 2) + 1) ≤ n) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hlam_ge : ((1 / 4 : ℝ) * (80 * ((d - 2 : ℕ) : ℝ)) ^ (d - 2)) /
        (Real.logb 2 (n : ℝ)) ^ (d - 2) ≤ lam) :
    ∃ k : ℕ, 2 ≤ k ∧
      (hypercubeExpander k).IsSimple ∧
      (hypercubeExpander k).spectralExpansion ≤ lam ∧
      labelMean (hypercubeVal k) = 0 ∧
      (1 / 16 : ℝ) ≤ walkError (hypercubeExpander k) (hypercubeVal k) n
        (fun x => bitVal ℝ ((altTribesLanguage d).slice n x)) := by
  let m := d - 2
  have hm1 : 1 ≤ m := by omega
  obtain ⟨k, hk2, hlb, hub⟩ := exists_hypercubeExpander hlam0 hlam1
  have : NeZero (hypercubeDegree k) := ⟨(card_hypercubeGenerators_pos hk2).ne'⟩
  have : Nonempty (Fin (hypercubeDegree k)) := ⟨⟨0, card_hypercubeGenerators_pos hk2⟩⟩
  refine ⟨k, hk2, hypercubeExpander_isSimple k,
    (spectralExpansion_hypercubeExpander hk2).trans_le hub, labelMean_hypercubeVal k, ?_⟩
  let w := (Nat.log 2 (n / 2)) / (3 * m)
  have hw16 : 16 ≤ w := width_ge_sixteen hd hn
  have hw5 : 5 ≤ w := by omega
  have hle : 2 * altLeaves w m ≤ n := two_mul_altLeaves_le hd hn
  have hslice : (fun x : Fin n → Bool => bitVal ℝ ((altTribesLanguage d).slice n x)) =
      fun x => pairXor (fun z => bitVal ℝ (altEval w m z))
        (fun i => x (i.castLE hle)) := by
    funext x
    simp only [altTribesLanguage, Language.slice_ofSlices, hd, hn, and_self, dite_true,
      altCircuit_eval, pairXor_apply, Fin.castLE, w, m]
  rw [hslice]
  have hpos_m : 1 ≤ 2 * altLeaves w m := by have := altLeaves_pos hw5 m; omega
  rw [walkError_prefix (hypercubeExpander k) (hypercubeVal k) (labelMean_hypercubeVal k) hle hpos_m]
  rw [claim17_walkError_pairXor (hypercubeExpander k) (hypercubeVal k)
    (labelMean_hypercubeVal k) (hypercubeExpander_walk_val hk2)]
  rw [bernoulliAverage_bitVal_altEval, bernoulliAverage_bitVal_altEval]
  set lam_k := hypercubeLambda k
  have hlam_k0 : 0 ≤ lam_k := by linarith
  have hlam_k1 : lam_k ≤ 1 := hub.trans hlam1
  set p := (1 - lam_k) / 2
  have hp0 : 0 ≤ p := by unfold p; linarith
  have hp1 : p ≤ 1 / 2 := by unfold p; linarith
  have hdiff_nn : 0 ≤ altProb w (1 / 2) m - altProb w p m :=
    sub_nonneg.mpr (altProb_mono_bounds hw5 hp0 hp1 m).2
  rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
  refine le_trans ?_ (altProb_iter_amplify hw16 hp0 hp1 m)
  refine le_min le_rfl ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ 2 ^ (48 * m + 1) := Nat.one_le_two_pow
    exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.logb 2 (n : ℝ) := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
      have : 2 ≤ 2 ^ (48 * m + 1) := by
        have : 1 ≤ 48 * m + 1 := by omega
        exact (by norm_num : 2 = 2 ^ 1).trans_le (Nat.pow_le_pow_right (by norm_num) this)
      exact_mod_cast this.trans hn
    have h1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn2
    linarith
  have hw_lb : Real.logb 2 (n : ℝ) ≤ 5 * (m : ℝ) * (w : ℝ) := by
    have hlt_n : n < 2 ^ (Nat.log 2 (n / 2) + 2) := by
      have h1 : n / 2 < 2 ^ (Nat.log 2 (n / 2) + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) (n / 2)
      have h2 : 2 ^ (Nat.log 2 (n / 2) + 2) = 2 * 2 ^ (Nat.log 2 (n / 2) + 1) := by
        rw [pow_succ]; ring
      omega
    have hlt_nR : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 (n / 2) + 2) := by exact_mod_cast hlt_n
    have hlog_lt : Real.logb 2 (n : ℝ) < ((Nat.log 2 (n / 2) + 2 : ℕ) : ℝ) := by
      have h2 : Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 (n / 2) + 2)) =
          ((Nat.log 2 (n / 2) + 2 : ℕ) : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      rw [← h2]
      exact Real.logb_lt_logb (by norm_num) hn_pos hlt_nR
    have hdiv_lt : Nat.log 2 (n / 2) < 3 * m * (w + 1) := by
      have := Nat.lt_mul_div_succ (Nat.log 2 (n / 2)) (by omega : 0 < 3 * m)
      simpa [w, Nat.mul_comm] using this
    have hnat : Nat.log 2 (n / 2) + 2 ≤ 5 * m * w := by nlinarith
    have hnatR : ((Nat.log 2 (n / 2) + 2 : ℕ) : ℝ) ≤ 5 * (m : ℝ) * (w : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hw_div : Real.logb 2 (n : ℝ) / (80 * (m : ℝ)) ≤ (w : ℝ) / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hpow_ge : (Real.logb 2 (n : ℝ) / (80 * (m : ℝ))) ^ m ≤ ((w : ℝ) / 16) ^ m :=
    pow_le_pow_left₀ (by positivity) hw_div m
  have hhalf_p : 1 / 2 - p = lam_k / 2 := by unfold p; ring
  rw [hhalf_p]
  have hlam_k_ge : (1 / 8 : ℝ) * (80 * (m : ℝ)) ^ m / (Real.logb 2 (n : ℝ)) ^ m ≤ lam_k := by
    have : (1 / 8 : ℝ) * (80 * (m : ℝ)) ^ m / (Real.logb 2 (n : ℝ)) ^ m =
        ((1 / 4 : ℝ) * (80 * (m : ℝ)) ^ m / (Real.logb 2 (n : ℝ)) ^ m) / 2 := by ring
    rw [this]
    exact (div_le_div_of_nonneg_right hlam_ge (by norm_num)).trans hlb
  calc (1 / 16 : ℝ)
      = (Real.logb 2 (n : ℝ) / (80 * (m : ℝ))) ^ m *
          (((1 / 8 : ℝ) * (80 * (m : ℝ)) ^ m / (Real.logb 2 (n : ℝ)) ^ m) / 2) := by
        rw [div_pow]
        have h1 : (Real.logb 2 (n : ℝ)) ^ m ≠ 0 := by positivity
        have h2 : (80 * (m : ℝ)) ^ m ≠ 0 := by positivity
        field_simp
        ring
    _ ≤ ((w : ℝ) / 16) ^ m * (lam_k / 2) :=
        mul_le_mul hpow_ge (div_le_div_of_nonneg_right hlam_k_ge (by norm_num))
          (by positivity) (by positivity)

/-- **Theorem 2 (full general depth $d \ge 3$)**: for every depth $d \ge 3$, there exist explicit
constants $c_d > 0$ and $N_d \in \mathbb{N}$ such that `altTribesLanguage d ∈ AC d` (hence in
`AC0`), and for every walk length $n \ge N_d$ and every $\lambda \in (0, 1]$ satisfying
$$\lambda \ge \frac{c_d}{(\log_2 n)^{d - 2}},$$
there exists an explicit simple Cayley expander $G_k$ (`hypercubeExpander k`) with spectral
expansion $\le \lambda$ and balanced labelling `hypercubeVal k` on which `altTribesLanguage d`
has distinguishing error at least `1 / 16`. -/
theorem theorem2_ac_lower_bound {d : ℕ} (hd : 3 ≤ d) :
    altTribesLanguage d ∈ AC d ∧
    altTribesLanguage d ∈ AC0 ∧
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧
      ∀ {n : ℕ} {lam : ℝ}, N ≤ n → 0 < lam → lam ≤ 1 →
        c / (Real.logb 2 (n : ℝ)) ^ (d - 2) ≤ lam →
        ∃ k : ℕ, 2 ≤ k ∧
          (hypercubeExpander k).IsSimple ∧
          (hypercubeExpander k).spectralExpansion ≤ lam ∧
          labelMean (hypercubeVal k) = 0 ∧
          (1 / 16 : ℝ) ≤ walkError (hypercubeExpander k) (hypercubeVal k) n
            (fun x => bitVal ℝ ((altTribesLanguage d).slice n x)) := by
  have hm1 : 1 ≤ d - 2 := by omega
  refine ⟨altTribesLanguage_mem_AC hd, altTribesLanguage_mem_AC0 hd,
    (1 / 4 : ℝ) * (80 * ((d - 2 : ℕ) : ℝ)) ^ (d - 2), 2 ^ (48 * (d - 2) + 1), by positivity, ?_⟩
  intro n lam hn hlam0 hlam1 hlam_ge
  exact theorem2_ac_lower_bound_explicit hd hn hlam0 hlam1 hlam_ge

/-- **Theorem 2 (depth-3 specialization)**: explicit instantiation of `theorem2_ac_lower_bound`
at $d = 3$, giving `altTribesLanguage 3 ∈ AC 3` with distinguishing error `≥ 1 / 16` whenever
$\lambda \ge 20 / \log_2 n$. -/
theorem theorem2_depth3 :
    altTribesLanguage 3 ∈ AC 3 ∧
    ∃ N : ℕ, ∀ {n : ℕ} {lam : ℝ}, N ≤ n → 0 < lam → lam ≤ 1 →
      20 / Real.logb 2 (n : ℝ) ≤ lam →
      ∃ k : ℕ, 2 ≤ k ∧
        (hypercubeExpander k).IsSimple ∧
        (hypercubeExpander k).spectralExpansion ≤ lam ∧
        labelMean (hypercubeVal k) = 0 ∧
        (1 / 16 : ℝ) ≤ walkError (hypercubeExpander k) (hypercubeVal k) n
          (fun x => bitVal ℝ ((altTribesLanguage 3).slice n x)) := by
  refine ⟨altTribesLanguage_mem_AC le_rfl, 2 ^ 49, ?_⟩
  intro n lam hn hlam0 hlam1 hlam_ge
  refine theorem2_ac_lower_bound_explicit (d := 3) le_rfl hn hlam0 hlam1 ?_
  simpa using (by norm_num; exact hlam_ge :
    ((1 / 4 : ℝ) * (80 * ((1 : ℕ) : ℝ)) ^ 1) / (Real.logb 2 (n : ℝ)) ^ 1 ≤ lam)

end AlternatingTribes

end Papers.lipics_icalp_2022_43
