module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Evangelos Kranakis, Danny
   Krizanc, Oscar Morales-Ponce, "Line Search for an Oblivious Moving Target", arXiv:2211.03686,
   https://arxiv.org/abs/2211.03686. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03686.Defs

import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2211_03686.FullKnowledge

/-!
# The `NoDistance` Model (Section 3)

Formalizes Section 3 (`sec:no_dist`) of
*Line Search for an Oblivious Moving Target* (`arXiv:2211.03686`), where the robot knows the
target's speed `v` but not its initial distance `d ≥ 1` or side:

- Algorithm 3 (`alg:no_dist`, `zigZagAlg`): alternating geometric zig-zag search with expansion
  ratio `a ≥ 0` (reducing to `waitingTrajectory` at `a = 0`).
- Section 3.1 (`sec:no_dist_away`): Theorem 5 (`thm:no_dist_away_upper`, Alpern–Gal), proving both
  the upper bound and the matching cone lower bound `1 + 8 * (1 + v) / (1 - v)^2`.
- Section 3.2 (`sec:no_dist_toward`):
  - Theorem 6 (`thm:contracting`): repaired sharp lower bound `≥ 1 + 1 / v` for all contracting
    trajectories (and hence Algorithm 3 for `0 ≤ a ≤ 1`), paired with a counterexample
    `zigZagAlg_contracting_cr_gt_of_half_lt` showing that exact equality fails for `0 < a ≤ 1` and
    `v > 1 / 2`.
  - Algorithm 4 (`alg:no_dist_toward`, `noDistanceTowardAlg`), Theorem 7
    (`thm:no_dist_toward_upper`), and Theorem 8 (`thm:no_dist_toward_lower`), establishing the
    optimal competitive ratio `1 + 1 / v` for `v ≥ 1 / 3` and `1 + 8 * (1 - v) / (1 + v)^2` for
    `0 < v < 1 / 3`.
-/

public section

namespace Papers.arxiv_2211_03686

open scoped ENNReal

/-! ### Algorithms 3 and 4 -/

/-- Algorithm 3 (`alg:no_dist`): alternating geometric zig-zag search with expansion ratio `a ≥ 0`.
For `a = 0`, this is the waiting algorithm (Section 3.2, line 439); for `a > 0`, round `k` travels
to `(-a)^k` and returns to the origin. -/
noncomputable def zigZagAlg (a : ℝ) (ha : 0 ≤ a) : RobotTrajectory :=
  if a = 0 then waitingTrajectory
  else alternatingTrajectory (fun k ↦ a ^ k) (fun k ↦ pow_nonneg ha k)

/-- Algorithm 4 (`alg:no_dist_toward`): wait at the origin if `v ≥ 1 / 3`, and otherwise execute
Algorithm 3 with expansion ratio `a = 2 * (1 - v) / (1 + v)`. -/
noncomputable def noDistanceTowardAlg (v : ℝ) (hv0 : 0 ≤ v) : RobotTrajectory :=
  if h : 1 / 3 ≤ v then waitingTrajectory
  else zigZagAlg (2 * (1 - v) / (1 + v)) (div_nonneg (by linarith) (by linarith))

/-! ### Geometric series helper for Algorithm 3 -/

private lemma zigZag_startTime_eq {a : ℝ} (ha : 1 < a) (k : ℕ) :
    alternatingStartTime (fun j ↦ a ^ j) k = 2 * (a ^ k - 1) / (a - 1) := by
  have ha1 : a - 1 ≠ 0 := by linarith
  induction k with
  | zero => simp [alternatingStartTime_zero]
  | succ k ih =>
    rw [alternatingStartTime_succ, ih, pow_succ]
    field_simp
    ring

private lemma exists_even_odd_pow_ge {a : ℝ} (ha : 1 < a) (s : Side) (M : ℝ) :
    ∃ k : ℕ, (-1 : ℝ) ^ k = s.sign ∧ M ≤ a ^ k := by
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * (a - 1) ≤ a ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [pow_succ]
      have h1 : (1 + (n : ℝ) * (a - 1)) * a ≤ a ^ n * a :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have h2 : 0 ≤ (n : ℝ) * (a - 1) ^ 2 := by positivity
      nlinarith
  have hpow : ∃ n : ℕ, M ≤ a ^ n := by
    have hpos : 0 < a - 1 := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (M / (a - 1))
    refine ⟨n, ?_⟩
    have h1 : M < (n : ℝ) * (a - 1) := (div_lt_iff₀ hpos).mp hn
    linarith [hbern n]
  obtain ⟨n, hn⟩ := hpow
  cases s with
  | right =>
    refine ⟨2 * n, by simp [pow_mul], ?_⟩
    exact le_trans hn (pow_le_pow_right₀ ha.le (by omega))
  | left =>
    refine ⟨2 * n + 1, by simp [pow_succ, pow_mul], ?_⟩
    exact le_trans hn (pow_le_pow_right₀ ha.le (by omega))

/-! ### Section 3.1: Upper bound for `NoDistance/Away` (Theorem 5, Alpern–Gal) -/

/-- Upper bound of Theorem 5 (`thm:no_dist_away_upper`, Alpern–Gal): Algorithm 3 with expansion
ratio `a = 2 * (1 + v) / (1 - v)` achieves competitive ratio at most `1 + 8 * (1 + v) / (1 - v)^2`
in the `NoDistance/Away` model for `0 ≤ v < 1`. -/
theorem zigZagAlg_away_cr_le {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    crNoDistanceAway (zigZagAlg (2 * (1 + v) / (1 - v)) (div_nonneg (by linarith) (by linarith)))
      v ≤ ENNReal.ofReal (1 + 8 * (1 + v) / (1 - v) ^ 2) := by
  classical
  have h1v : 0 < 1 - v := by linarith
  set a := 2 * (1 + v) / (1 - v)
  have ha1 : 1 < a := by
    rw [one_lt_div h1v]
    linarith
  have ha0 : a ≠ 0 := by linarith
  have ha_sub : a - 1 = (1 + 3 * v) / (1 - v) := by
    simp only [a]; field_simp; ring
  have ha_sub_pos : 0 < a - 1 := by linarith
  have hkey : a * (1 - v) - (1 + v) = 1 + v := by
    simp only [a]; field_simp; ring
  have hcoeff_pos : 0 < (1 + v) / (a - 1) := div_pos (by linarith) ha_sub_pos
  have halg :
      zigZagAlg a (div_nonneg (by linarith) (by linarith)) =
        alternatingTrajectory (fun k ↦ a ^ k) (fun k ↦ pow_nonneg (by linarith) k) := by
    simp [zigZagAlg, ha0]
  rw [halg, crNoDistanceAway_le_iff]
  intro s d hd
  have hd_pos : 0 < d := by linarith
  have hreach_iff : ∀ k : ℕ,
      d + v * (alternatingStartTime (fun j ↦ a ^ j) k + a ^ k) ≤ a ^ k ↔
        d - 2 * v / (a - 1) ≤ a ^ k * ((1 + v) / (a - 1)) := by
    intro k
    rw [zigZag_startTime_eq ha1]
    have hcalc : a ^ k - v * (2 * (a ^ k - 1) / (a - 1) + a ^ k) =
        a ^ k * ((1 + v) / (a - 1)) + 2 * v / (a - 1) := by
      have ha_sub_ne : a - 1 ≠ 0 := ha_sub_pos.ne'
      have hmul : a ^ k * (a * (1 - v) - (1 + v)) = a ^ k * (1 + v) := by rw [hkey]
      field_simp
      linarith
    constructor <;> intro h <;> linarith
  have hex : ∃ k : ℕ, (-1 : ℝ) ^ k = s.sign ∧
      d + v * (alternatingStartTime (fun j ↦ a ^ j) k + a ^ k) ≤ a ^ k := by
    obtain ⟨k, hsign, hpow⟩ := exists_even_odd_pow_ge ha1 s (d / ((1 + v) / (a - 1)))
    refine ⟨k, hsign, (hreach_iff k).mpr ?_⟩
    have h1 : d ≤ a ^ k * ((1 + v) / (a - 1)) := (div_le_iff₀ hcoeff_pos).mp hpow
    have h2 : 0 ≤ 2 * v / (a - 1) := div_nonneg (by linarith) ha_sub_pos.le
    linarith
  set k := Nat.find hex
  have hk_spec : (-1 : ℝ) ^ k = s.sign ∧
      d + v * (alternatingStartTime (fun j ↦ a ^ j) k + a ^ k) ≤ a ^ k := Nat.find_spec hex
  have hcat := alternatingTrajectory_away_catch (fun j ↦ pow_nonneg (by linarith) j)
    hd_pos hv0 hv1 hk_spec.1 hk_spec.2
  refine le_trans hcat (ENNReal.ofReal_le_ofReal ?_)
  cases hk0 : k with
  | zero =>
    rw [alternatingStartTime_zero, zero_div, add_zero]
    have : 0 ≤ 8 * (1 + v) / (1 - v) ^ 2 := by positivity
    linarith
  | succ k1 =>
    cases hk1 : k1 with
    | zero =>
      rw [zero_add, alternatingStartTime_one, pow_zero, mul_one]
      have h2d : 2 / d ≤ 2 := by rw [div_le_iff₀ hd_pos]; linarith
      have h8 : 2 ≤ 8 * (1 + v) / (1 - v) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos h1v)]
        nlinarith
      linarith
    | succ m =>
      have hm_lt : m < k := by omega
      have hm_sign : (-1 : ℝ) ^ m = s.sign := by
        have h := hk_spec.1
        rw [hk0, hk1, pow_succ, pow_succ] at h
        linarith
      have hm_not : ¬ d + v * (alternatingStartTime (fun j ↦ a ^ j) m + a ^ m) ≤ a ^ m := by
        intro hbad
        exact Nat.find_min hex hm_lt ⟨hm_sign, hbad⟩
      have hm_bound : a ^ m * ((1 + v) / (a - 1)) < d := by
        have hnot' : ¬ (d - 2 * v / (a - 1) ≤ a ^ m * ((1 + v) / (a - 1))) := by
          rwa [← hreach_iff m]
        have h2v : 0 ≤ 2 * v / (a - 1) := div_nonneg (by linarith) ha_sub_pos.le
        linarith
      rw [zigZag_startTime_eq ha1]
      have hT_lt : 2 * (a ^ (m + 2) - 1) / (a - 1) < d * (8 * (1 + v) / (1 - v) ^ 2) := by
        have hpow_split : a ^ (m + 2) = a ^ 2 * a ^ m := by ring
        have h1 : 2 * (a ^ (m + 2) - 1) / (a - 1) < 2 * a ^ 2 * a ^ m / (a - 1) := by
          rw [div_lt_div_iff_of_pos_right ha_sub_pos, hpow_split]
          linarith
        have h2 : 2 * a ^ 2 * a ^ m / (a - 1) =
            (2 * a ^ 2 / (1 + v)) * (a ^ m * ((1 + v) / (a - 1))) := by
          field_simp
        have h3 : 2 * a ^ 2 / (1 + v) = 8 * (1 + v) / (1 - v) ^ 2 := by
          simp only [a]; field_simp; ring
        have h4 : 0 < 8 * (1 + v) / (1 - v) ^ 2 := by positivity
        rw [h2, h3] at h1
        nlinarith
      have hdiv : 2 * (a ^ (m + 2) - 1) / (a - 1) / d ≤ 8 * (1 + v) / (1 - v) ^ 2 := by
        rw [div_le_iff₀ hd_pos]
        linarith
      linarith

/-! ### Unified Cone Lower-Bound Engine (Sections 3.1 and 3.2) -/

/-- Upper-envelope sequence `s_n = sup_{u ≥ n + 1} |X(u)| / u` in `[0, 1]`. -/
private noncomputable def coneSlopeSeq (X : RobotTrajectory) (n : ℕ) : ℝ :=
  sSup ((fun u : ℝ ↦ |X.pos u| / u) '' Set.Ici ((n : ℝ) + 1))

private lemma coneSlopeSeq_bddAbove (X : RobotTrajectory) (n : ℕ) :
    BddAbove ((fun u : ℝ ↦ |X.pos u| / u) '' Set.Ici ((n : ℝ) + 1)) := by
  refine ⟨1, ?_⟩
  rintro r ⟨u, hu, rfl⟩
  have hu_pos : 0 < u := by linarith [Set.mem_Ici.mp hu, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [div_le_one hu_pos]
  exact X.abs_pos_le hu_pos.le

private lemma coneSlopeSeq_nonempty (X : RobotTrajectory) (n : ℕ) :
    ((fun u : ℝ ↦ |X.pos u| / u) '' Set.Ici ((n : ℝ) + 1)).Nonempty :=
  ⟨|X.pos ((n : ℝ) + 1)| / ((n : ℝ) + 1), (n : ℝ) + 1, le_rfl, rfl⟩

private lemma coneSlopeSeq_nonneg (X : RobotTrajectory) (n : ℕ) : 0 ≤ coneSlopeSeq X n := by
  have hu_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine le_trans (div_nonneg (abs_nonneg (X.pos ((n : ℝ) + 1))) hu_pos.le) ?_
  exact le_csSup (coneSlopeSeq_bddAbove X n) ⟨(n : ℝ) + 1, le_rfl, rfl⟩

private lemma coneSlopeSeq_le_one (X : RobotTrajectory) (n : ℕ) : coneSlopeSeq X n ≤ 1 := by
  refine csSup_le (coneSlopeSeq_nonempty X n) ?_
  rintro r ⟨u, hu, rfl⟩
  have hu_pos : 0 < u := by linarith [Set.mem_Ici.mp hu, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [div_le_one hu_pos]
  exact X.abs_pos_le hu_pos.le

/-- Asymptotic cone slope `α = limsup_{u → ∞} |X(u)| / u ∈ [0, 1]` (reciprocal of `β` in
Section 3.2). -/
private noncomputable def asymptoticSlope (X : RobotTrajectory) : ℝ :=
  sInf (Set.range (coneSlopeSeq X))

private lemma asymptoticSlope_nonneg (X : RobotTrajectory) : 0 ≤ asymptoticSlope X :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨n, rfl⟩; exact coneSlopeSeq_nonneg X n)

private lemma asymptoticSlope_le_one (X : RobotTrajectory) : asymptoticSlope X ≤ 1 :=
  le_trans (csInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact coneSlopeSeq_nonneg X n⟩ ⟨0, rfl⟩)
    (coneSlopeSeq_le_one X 0)

private lemma exists_cone_bound_of_gt (X : RobotTrajectory) {α_hi : ℝ}
    (hgt : asymptoticSlope X < α_hi) :
    ∃ T : ℝ, 0 < T ∧ ∀ u ≥ T, |X.pos u| ≤ α_hi * u := by
  have hbdd : BddBelow (Set.range (coneSlopeSeq X)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact coneSlopeSeq_nonneg X n⟩
  obtain ⟨r, ⟨n, rfl⟩, hlt⟩ := (csInf_lt_iff hbdd (Set.range_nonempty _)).mp hgt
  refine ⟨(n : ℝ) + 1, by positivity, fun u hu ↦ ?_⟩
  have hu_pos : 0 < u := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hle : |X.pos u| / u ≤ coneSlopeSeq X n :=
    le_csSup (coneSlopeSeq_bddAbove X n) ⟨u, hu, rfl⟩
  exact (div_le_iff₀ hu_pos).mp (le_trans hle hlt.le)

private lemma exists_cone_reach_of_lt (X : RobotTrajectory) {α_lo : ℝ}
    (hlt : α_lo < asymptoticSlope X) (T₀ : ℝ) :
    ∃ t₁ : ℝ, max 1 T₀ ≤ t₁ ∧ α_lo * t₁ ≤ |X.pos t₁| := by
  obtain ⟨n, hn⟩ := exists_nat_ge (max 1 T₀)
  have hbdd : BddBelow (Set.range (coneSlopeSeq X)) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; exact coneSlopeSeq_nonneg X m⟩
  have hlt_n : α_lo < coneSlopeSeq X n :=
    lt_of_lt_of_le hlt (csInf_le hbdd ⟨n, rfl⟩)
  obtain ⟨r, ⟨t₁, ht₁, rfl⟩, hr⟩ :=
    (lt_csSup_iff (coneSlopeSeq_bddAbove X n) (coneSlopeSeq_nonempty X n)).mp hlt_n
  have ht₁_ge : max 1 T₀ ≤ t₁ := by
    have : (n : ℝ) + 1 ≤ t₁ := Set.mem_Ici.mp ht₁
    linarith
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left 1 T₀)) ht₁_ge
  exact ⟨t₁, ht₁_ge, (lt_div_iff₀ ht₁_pos).mp hr |>.le⟩

/-- If `X` has finite `NoDistance` competitive ratio (either `Away` or `Toward`, with `0 ≤ v < 1`),
then `t - |X(t)| → ∞` as `t → ∞`. -/
private lemma sub_abs_pos_eventually_ge_away {X : RobotTrajectory} {v C : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v < 1) (hcr : crNoDistanceAway X v ≤ ENNReal.ofReal C) (M : ℝ) :
    ∃ T : ℝ, ∀ t ≥ T, M ≤ t - |X.pos t| := by
  by_contra hnot
  push Not at hnot
  have hside : (∀ N : ℝ, ∃ t ≥ N, t - M < X.pos t) ∨
      (∀ N : ℝ, ∃ t ≥ N, t - M < -X.pos t) := by
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨N₁, hN₁⟩, ⟨N₂, hN₂⟩⟩ := hboth
    obtain ⟨t, ht, hlt⟩ := hnot (max N₁ N₂)
    have h1 := hN₁ t (le_trans (le_max_left _ _) ht)
    have h2 := hN₂ t (le_trans (le_max_right _ _) ht)
    have habs : |X.pos t| ≤ t - M := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hkill : ∀ Y : RobotTrajectory, crNoDistanceAway Y v ≤ ENNReal.ofReal C →
      (∀ N : ℝ, ∃ t ≥ N, t - M < Y.pos t) → False := by
    intro Y hY hunb
    set d := max 1 (M + 1)
    have hd1 : 1 ≤ d := le_max_left _ _
    have hd_pos : 0 < d := by linarith
    have hfin : meetingTime Y (awayTarget .left d v) < ⊤ :=
      meetingTime_lt_top_of_instanceRatio_le (le_trans (le_crNoDistanceAway Y .left hd1 v) hY)
        (optimalTime_awayTarget .left hd_pos hv0 hv1)
    obtain ⟨u, hu0, _, heq⟩ := exists_meeting_eq_of_lt_top hfin
    obtain ⟨t, htu, hlt⟩ := hunb u
    have hlip := Y.sub_le_of_le' hu0 htu
    have hY_u : u - M < Y.pos u := by linarith
    simp only [awayTarget_pos, Side.sign_left, neg_one_mul] at heq
    have hdM : M + 1 ≤ d := le_max_right _ _
    nlinarith
  rcases hside with hr | hl
  · exact hkill X hcr hr
  · exact hkill X.neg (by simpa [crNoDistanceAway_neg] using hcr) (by simpa using hl)

private lemma sub_abs_pos_eventually_ge_toward {X : RobotTrajectory} {v C : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v < 1) (hcr : crNoDistanceToward X v ≤ ENNReal.ofReal C) (M : ℝ) :
    ∃ T : ℝ, ∀ t ≥ T, M ≤ t - |X.pos t| := by
  by_contra hnot
  push Not at hnot
  have hside : (∀ N : ℝ, ∃ t ≥ N, t - M < X.pos t) ∨
      (∀ N : ℝ, ∃ t ≥ N, t - M < -X.pos t) := by
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨N₁, hN₁⟩, ⟨N₂, hN₂⟩⟩ := hboth
    obtain ⟨t, ht, hlt⟩ := hnot (max N₁ N₂)
    have h1 := hN₁ t (le_trans (le_max_left _ _) ht)
    have h2 := hN₂ t (le_trans (le_max_right _ _) ht)
    have habs : |X.pos t| ≤ t - M := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hkill : ∀ Y : RobotTrajectory, crNoDistanceToward Y v ≤ ENNReal.ofReal C →
      (∀ N : ℝ, ∃ t ≥ N, t - M < Y.pos t) → False := by
    intro Y hY hunb
    set d := max 1 (M + 1)
    have hd1 : 1 ≤ d := le_max_left _ _
    have hd_pos : 0 < d := by linarith
    have hfin : meetingTime Y (towardTarget .left d v) < ⊤ :=
      meetingTime_lt_top_of_instanceRatio_le (le_trans (le_crNoDistanceToward Y .left hd1 v) hY)
        (optimalTime_towardTarget .left hd_pos hv0)
    obtain ⟨u, hu0, _, heq⟩ := exists_meeting_eq_of_lt_top hfin
    obtain ⟨t, htu, hlt⟩ := hunb u
    have hlip := Y.sub_le_of_le' hu0 htu
    have hY_u : u - M < Y.pos u := by linarith
    simp only [towardTarget_pos, Side.sign_left, neg_one_mul] at heq
    have hdM : M + 1 ≤ d := le_max_right _ _
    nlinarith
  rcases hside with hr | hl
  · exact hkill X hcr hr
  · exact hkill X.neg (by simpa [crNoDistanceToward_neg] using hcr) (by simpa using hl)

/-- Core cone inequality for `NoDistance/Away` (`0 ≤ v < 1`): given `0 ≤ α_lo < α`,
`v < α_hi ≤ 1`, and a finite cone threshold `T > 0` with `|X(u)| ≤ α_hi * u` for `u ≥ T`,
any finite competitive ratio `C` satisfies
`1 + (1 + α_hi) * (1 + α_lo) / ((α_hi - v) * (1 - α_lo)) ≤ C`. -/
private lemma cone_ratio_bound_away {X : RobotTrajectory} {v C α_lo α_hi T : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v < 1) (hcr : crNoDistanceAway X v ≤ ENNReal.ofReal C)
    (hlo_lt : α_lo < asymptoticSlope X) (hlo1 : α_lo < 1)
    (hhi_v : v < α_hi) (hT_pos : 0 < T) (hcone : ∀ u ≥ T, |X.pos u| ≤ α_hi * u) :
    1 + (1 + α_hi) * (1 + α_lo) / ((α_hi - v) * (1 - α_lo)) ≤ C := by
  have h1v : 0 < 1 - v := by linarith
  have hα_pos : 0 < α_hi - v := by linarith
  have h1α : 0 < 1 + α_hi := by linarith
  have hcoeff : 0 < (α_hi - v) / (1 + α_hi) := div_pos hα_pos h1α
  set M := (max 1 ((1 + v) * T) + 1) / ((α_hi - v) / (1 + α_hi))
  obtain ⟨T_M, hTM⟩ := sub_abs_pos_eventually_ge_away hv0 hv1 hcr M
  obtain ⟨t₁, ht₁_ge, hreach⟩ := exists_cone_reach_of_lt X hlo_lt (max T T_M)
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) ht₁_ge
  have ht₁_TM : T_M ≤ t₁ := le_trans (le_trans (le_max_right T T_M) (le_max_right 1 _)) ht₁_ge
  have hgap_ge : M ≤ t₁ - |X.pos t₁| := hTM t₁ ht₁_TM
  have hcore : ∀ Y : RobotTrajectory,
      crNoDistanceAway Y v ≤ ENNReal.ofReal C →
      (∀ u ≥ T, |Y.pos u| ≤ α_hi * u) →
      0 ≤ Y.pos t₁ →
      α_lo * t₁ ≤ Y.pos t₁ →
      M ≤ t₁ - Y.pos t₁ →
      1 + (1 + α_hi) * (1 + α_lo) / ((α_hi - v) * (1 - α_lo)) ≤ C := by
    intro Y hY hYcone hY_nonneg hY_reach hY_gap
    set d₀ := (α_hi - v) / (1 + α_hi) * (t₁ - Y.pos t₁)
    have hd₀_gt : max 1 ((1 + v) * T) < d₀ := by
      have h1 : max 1 ((1 + v) * T) + 1 ≤ d₀ := by
        have := mul_le_mul_of_nonneg_left hY_gap hcoeff.le
        simp only [M] at this
        rwa [mul_div_cancel₀ _ hcoeff.ne'] at this
      linarith
    have hd₀_pos : 0 < d₀ := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hd₀_gt.le
    have hC1 : 1 ≤ C := by
      have h1 := one_le_instanceRatio Y (optimalTime_awayTarget .left zero_lt_one hv0 hv1)
        (div_pos zero_lt_one h1v)
      have h2 := le_trans h1 (le_trans (le_crNoDistanceAway Y .left le_rfl v) hY)
      rw [← ENNReal.ofReal_one] at h2
      exact (ENNReal.ofReal_le_ofReal_iff (by
        by_contra hneg
        push Not at hneg
        rw [ENNReal.ofReal_of_nonpos hneg.le] at h2
        exact not_lt_of_ge h2 (ENNReal.ofReal_pos.mpr zero_lt_one))).mp h2
    have hmain_eps : ∀ ε > 0, t₁ + Y.pos t₁ ≤ (C - 1) * (d₀ + ε) := by
      intro ε hε
      set d := d₀ + ε
      have hd1 : 1 ≤ d := by linarith [le_max_left 1 ((1 + v) * T)]
      have hd_T : (1 + v) * T < d := by linarith [le_max_right 1 ((1 + v) * T)]
      have hd_pos : 0 < d := by linarith
      have hrat : instanceRatio Y (awayTarget .left d v) ≤ ENNReal.ofReal C :=
        le_trans (le_crNoDistanceAway Y .left hd1 v) hY
      have hopt := optimalTime_awayTarget .left hd_pos hv0 hv1
      have hfin : meetingTime Y (awayTarget .left d v) < ⊤ :=
        meetingTime_lt_top_of_instanceRatio_le hrat hopt
      obtain ⟨ts, hts0, hmt, heq⟩ := exists_meeting_eq_of_lt_top hfin
      simp only [awayTarget_pos, Side.sign_left, neg_one_mul] at heq
      have hts_gt : t₁ < ts := by
        by_contra hle
        push Not at hle
        set t₀ := (t₁ - Y.pos t₁) / (1 + α_hi)
        have hd₀_eq : d₀ = (α_hi - v) * t₀ := by simp only [d₀, t₀]; ring
        have hlt_pos : -(d + v * ts) < Y.pos ts := by
          by_cases h1 : ts ≤ T
          · have hY_lo : -T ≤ Y.pos ts := by linarith [neg_le_abs (Y.pos ts), Y.abs_pos_le hts0]
            nlinarith
          · push Not at h1
            by_cases h2 : ts ≤ t₀
            · have hY_lo : -(α_hi * ts) ≤ Y.pos ts := by
                linarith [neg_le_abs (Y.pos ts), hYcone ts h1.le]
              nlinarith
            · push Not at h2
              have hY_lo : ts - (t₁ - Y.pos t₁) ≤ Y.pos ts := by
                linarith [Y.sub_le_of_le' hts0 hle]
              have hid : (1 + α_hi) * t₀ = t₁ - Y.pos t₁ := by
                simp only [t₀]; field_simp
              nlinarith
        linarith
      have hlip := Y.sub_le_of_le ht₁_pos.le hts_gt.le
      rw [heq] at hlip
      have hbound_ts : d + t₁ + Y.pos t₁ ≤ (1 - v) * ts := by linarith
      have hts_le : ts / (d / (1 - v)) ≤ C := by
        rw [instanceRatio_eq_of_meetingTime_eq hmt hopt (div_pos hd_pos h1v)] at hrat
        exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hrat
      have h1 : (1 - v) * ts ≤ C * d := by
        have h2 := (div_le_iff₀ (div_pos hd_pos h1v)).mp hts_le
        have h3 : C * (d / (1 - v)) * (1 - v) = C * d := by field_simp
        nlinarith
      linarith
    have hmain : t₁ + Y.pos t₁ ≤ (C - 1) * d₀ := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      set K := max 1 (C - 1)
      have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have h := hmain_eps (δ / K) (div_pos hδ hK_pos)
      have hmul : (C - 1) * (δ / K) ≤ δ := by
        have h1 : (C - 1) / K ≤ 1 := (div_le_one hK_pos).mpr (le_max_right _ _)
        have h2 : (C - 1) * (δ / K) = ((C - 1) / K) * δ := by ring
        nlinarith
      linarith
    have hgap_pos : 0 < t₁ - Y.pos t₁ := by
      have h1 : 0 < M := div_pos (by linarith [le_max_left 1 ((1 + v) * T)]) hcoeff
      linarith
    have hfrac : (1 + α_lo) / (1 - α_lo) ≤ (t₁ + Y.pos t₁) / (t₁ - Y.pos t₁) := by
      rw [div_le_div_iff₀ (by linarith) hgap_pos]
      nlinarith
    have hratio : (1 + α_hi) * (1 + α_lo) / ((α_hi - v) * (1 - α_lo)) ≤ C - 1 := by
      have h1 : (t₁ + Y.pos t₁) / d₀ ≤ C - 1 := (div_le_iff₀ hd₀_pos).mpr (by linarith)
      have h2 : (t₁ + Y.pos t₁) / d₀ =
          (1 + α_hi) / (α_hi - v) * ((t₁ + Y.pos t₁) / (t₁ - Y.pos t₁)) := by
        simp only [d₀]
        field_simp
      have h3 : (1 + α_hi) * (1 + α_lo) / ((α_hi - v) * (1 - α_lo)) =
          (1 + α_hi) / (α_hi - v) * ((1 + α_lo) / (1 - α_lo)) := by
        rw [div_mul_div_comm]
      rw [h3]
      rw [h2] at h1
      exact le_trans (mul_le_mul_of_nonneg_left hfrac (div_nonneg h1α.le hα_pos.le)) h1
    linarith
  rcases le_total 0 (X.pos t₁) with hpos | hneg
  · rw [abs_of_nonneg hpos] at hreach hgap_ge
    exact hcore X hcr hcone hpos hreach hgap_ge
  · rw [abs_of_nonpos hneg] at hreach hgap_ge
    exact hcore X.neg (by simpa [crNoDistanceAway_neg] using hcr)
      (fun u hu ↦ by simpa using hcone u hu) (by simp; linarith) (by simpa using hreach)
      (by simpa using hgap_ge)

/-- Core cone inequality for `NoDistance/Toward` (`0 < v < 1`): given `0 ≤ α_lo < α`,
`0 < α_hi ≤ 1`, and a finite cone threshold `T > 0` with `|X(u)| ≤ α_hi * u` for `u ≥ T`,
any finite competitive ratio `C` satisfies
`1 + (1 + α_hi) * (1 + α_lo) / ((α_hi + v) * (1 - α_lo)) ≤ C`. -/
private lemma cone_ratio_bound_toward {X : RobotTrajectory} {v C α_lo α_hi T : ℝ}
    (hv0 : 0 < v) (hv1 : v < 1) (hcr : crNoDistanceToward X v ≤ ENNReal.ofReal C)
    (hlo_lt : α_lo < asymptoticSlope X) (hlo1 : α_lo < 1)
    (hhi0 : 0 ≤ α_hi) (hcone : ∀ u ≥ T, |X.pos u| ≤ α_hi * u) :
    1 + (1 + α_hi) * (1 + α_lo) / ((α_hi + v) * (1 - α_lo)) ≤ C := by
  have h1v : 0 < 1 + v := by linarith
  have hα_pos : 0 < α_hi + v := by linarith
  have h1α : 0 < 1 + α_hi := by linarith
  have hcoeff : 0 < (α_hi + v) / (1 + α_hi) := div_pos hα_pos h1α
  set M := (max 1 ((1 + v) * T) + 1) / ((α_hi + v) / (1 + α_hi))
  obtain ⟨T_M, hTM⟩ := sub_abs_pos_eventually_ge_toward hv0.le hv1 hcr M
  obtain ⟨t₁, ht₁_ge, hreach⟩ := exists_cone_reach_of_lt X hlo_lt (max T T_M)
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) ht₁_ge
  have ht₁_TM : T_M ≤ t₁ := le_trans (le_trans (le_max_right T T_M) (le_max_right 1 _)) ht₁_ge
  have hgap_ge : M ≤ t₁ - |X.pos t₁| := hTM t₁ ht₁_TM
  have hcore : ∀ Y : RobotTrajectory,
      crNoDistanceToward Y v ≤ ENNReal.ofReal C →
      (∀ u ≥ T, |Y.pos u| ≤ α_hi * u) →
      0 ≤ Y.pos t₁ →
      α_lo * t₁ ≤ Y.pos t₁ →
      M ≤ t₁ - Y.pos t₁ →
      1 + (1 + α_hi) * (1 + α_lo) / ((α_hi + v) * (1 - α_lo)) ≤ C := by
    intro Y hY hYcone hY_nonneg hY_reach hY_gap
    set d₀ := (α_hi + v) / (1 + α_hi) * (t₁ - Y.pos t₁)
    have hd₀_gt : max 1 ((1 + v) * T) < d₀ := by
      have h1 : max 1 ((1 + v) * T) + 1 ≤ d₀ := by
        have := mul_le_mul_of_nonneg_left hY_gap hcoeff.le
        simp only [M] at this
        rwa [mul_div_cancel₀ _ hcoeff.ne'] at this
      linarith
    have hd₀_pos : 0 < d₀ := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hd₀_gt.le
    have hC1 : 1 ≤ C := by
      have h1 := one_le_instanceRatio Y (optimalTime_towardTarget .left zero_lt_one hv0.le)
        (div_pos zero_lt_one h1v)
      have h2 := le_trans h1 (le_trans (le_crNoDistanceToward Y .left le_rfl v) hY)
      rw [← ENNReal.ofReal_one] at h2
      exact (ENNReal.ofReal_le_ofReal_iff (by
        by_contra hneg
        push Not at hneg
        rw [ENNReal.ofReal_of_nonpos hneg.le] at h2
        exact not_lt_of_ge h2 (ENNReal.ofReal_pos.mpr zero_lt_one))).mp h2
    have hmain_eps : ∀ ε > 0, t₁ + Y.pos t₁ ≤ (C - 1) * (d₀ + ε) := by
      intro ε hε
      set d := d₀ + ε
      have hd1 : 1 ≤ d := by linarith [le_max_left 1 ((1 + v) * T)]
      have hd_T : (1 + v) * T < d := by linarith [le_max_right 1 ((1 + v) * T)]
      have hd_pos : 0 < d := by linarith
      have hrat : instanceRatio Y (towardTarget .left d v) ≤ ENNReal.ofReal C :=
        le_trans (le_crNoDistanceToward Y .left hd1 v) hY
      have hopt := optimalTime_towardTarget .left hd_pos hv0.le
      have hfin : meetingTime Y (towardTarget .left d v) < ⊤ :=
        meetingTime_lt_top_of_instanceRatio_le hrat hopt
      obtain ⟨ts, hts0, hmt, heq⟩ := exists_meeting_eq_of_lt_top hfin
      simp only [towardTarget_pos, Side.sign_left, neg_one_mul] at heq
      have hts_gt : t₁ < ts := by
        by_contra hle
        push Not at hle
        set t₀ := (t₁ - Y.pos t₁) / (1 + α_hi)
        have hd₀_eq : d₀ = (α_hi + v) * t₀ := by simp only [d₀, t₀]; ring
        have hlt_pos : -(d - v * ts) < Y.pos ts := by
          by_cases h1 : ts ≤ T
          · have hY_lo : -T ≤ Y.pos ts := by linarith [neg_le_abs (Y.pos ts), Y.abs_pos_le hts0]
            nlinarith
          · push Not at h1
            by_cases h2 : ts ≤ t₀
            · have hY_lo : -(α_hi * ts) ≤ Y.pos ts := by
                linarith [neg_le_abs (Y.pos ts), hYcone ts h1.le]
              nlinarith
            · push Not at h2
              have hY_lo : ts - (t₁ - Y.pos t₁) ≤ Y.pos ts := by
                linarith [Y.sub_le_of_le' hts0 hle]
              have hid : (1 + α_hi) * t₀ = t₁ - Y.pos t₁ := by
                simp only [t₀]; field_simp
              nlinarith
        linarith
      have hlip := Y.sub_le_of_le ht₁_pos.le hts_gt.le
      rw [heq] at hlip
      have hbound_ts : d + t₁ + Y.pos t₁ ≤ (1 + v) * ts := by linarith
      have hts_le : ts / (d / (1 + v)) ≤ C := by
        rw [instanceRatio_eq_of_meetingTime_eq hmt hopt (div_pos hd_pos h1v)] at hrat
        exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hrat
      have h1 : (1 + v) * ts ≤ C * d := by
        have h2 := (div_le_iff₀ (div_pos hd_pos h1v)).mp hts_le
        have h3 : C * (d / (1 + v)) * (1 + v) = C * d := by field_simp
        nlinarith
      linarith
    have hmain : t₁ + Y.pos t₁ ≤ (C - 1) * d₀ := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      set K := max 1 (C - 1)
      have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have h := hmain_eps (δ / K) (div_pos hδ hK_pos)
      have hmul : (C - 1) * (δ / K) ≤ δ := by
        have h1 : (C - 1) / K ≤ 1 := (div_le_one hK_pos).mpr (le_max_right _ _)
        have h2 : (C - 1) * (δ / K) = ((C - 1) / K) * δ := by ring
        nlinarith
      linarith
    have hgap_pos : 0 < t₁ - Y.pos t₁ := by
      have h1 : 0 < M := div_pos (by linarith [le_max_left 1 ((1 + v) * T)]) hcoeff
      linarith
    have hfrac : (1 + α_lo) / (1 - α_lo) ≤ (t₁ + Y.pos t₁) / (t₁ - Y.pos t₁) := by
      rw [div_le_div_iff₀ (by linarith) hgap_pos]
      nlinarith
    have hratio : (1 + α_hi) * (1 + α_lo) / ((α_hi + v) * (1 - α_lo)) ≤ C - 1 := by
      have h1 : (t₁ + Y.pos t₁) / d₀ ≤ C - 1 := (div_le_iff₀ hd₀_pos).mpr (by linarith)
      have h2 : (t₁ + Y.pos t₁) / d₀ =
          (1 + α_hi) / (α_hi + v) * ((t₁ + Y.pos t₁) / (t₁ - Y.pos t₁)) := by
        simp only [d₀]
        field_simp
      have h3 : (1 + α_hi) * (1 + α_lo) / ((α_hi + v) * (1 - α_lo)) =
          (1 + α_hi) / (α_hi + v) * ((1 + α_lo) / (1 - α_lo)) := by
        rw [div_mul_div_comm]
      rw [h3]
      rw [h2] at h1
      exact le_trans (mul_le_mul_of_nonneg_left hfrac (div_nonneg h1α.le hα_pos.le)) h1
    linarith
  rcases le_total 0 (X.pos t₁) with hpos | hneg
  · rw [abs_of_nonneg hpos] at hreach hgap_ge
    exact hcore X hcr hcone hpos hreach hgap_ge
  · rw [abs_of_nonpos hneg] at hreach hgap_ge
    exact hcore X.neg (by simpa [crNoDistanceToward_neg] using hcr)
      (fun u hu ↦ by simpa using hcone u hu) (by simp; linarith) (by simpa using hreach)
      (by simpa using hgap_ge)

/-- Elementary limit-at-`0⁺` helper for quadratic polynomials: if `A + B * δ + D * δ^2 ≤ 0` for
all `0 < δ < δ₀`, then `A ≤ 0`. -/
private lemma nonpos_of_quad_le_zero {A B D δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (h : ∀ δ, 0 < δ → δ < δ₀ → A + B * δ + D * δ ^ 2 ≤ 0) : A ≤ 0 := by
  by_contra hpos
  push Not at hpos
  set M := |B| + |D| * δ₀ + 1
  have hM : 0 < M := by positivity
  set δ := min (δ₀ / 2) (A / (2 * M))
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hpos (by linarith))
  have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_le : δ ≤ A / (2 * M) := min_le_right _ _
  have hbound : |B * δ + D * δ ^ 2| ≤ M * δ := by
    have h1 : |B * δ + D * δ ^ 2| ≤ |B| * δ + |D| * δ ^ 2 := by
      calc
        |B * δ + D * δ ^ 2| ≤ |B * δ| + |D * δ ^ 2| := abs_add_le _ _
        _ = |B| * δ + |D| * δ ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos hδ_pos, abs_of_pos (sq_pos_of_pos hδ_pos)]
    have h2 : |D| * δ ^ 2 ≤ |D| * δ₀ * δ := by
      have : δ ^ 2 ≤ δ₀ * δ := by nlinarith
      have : |D| * δ ^ 2 ≤ |D| * (δ₀ * δ) := mul_le_mul_of_nonneg_left this (abs_nonneg D)
      linarith
    have h3 : |B| * δ + |D| * δ₀ * δ ≤ M * δ := by
      simp only [M]; nlinarith
    linarith
  have hMδ : M * δ ≤ A / 2 := by
    have := (le_div_iff₀ (show 0 < 2 * M by linarith)).mp hδ_le
    linarith
  have hval := h δ hδ_pos hδ_lt
  have hneg : -(M * δ) ≤ B * δ + D * δ ^ 2 := by linarith [neg_le_abs (B * δ + D * δ ^ 2)]
  linarith

/-! ### Section 3.1: Lower bound and optimality for `NoDistance/Away` (Theorem 5, Alpern–Gal) -/

/-- Lower bound of Theorem 5 (`thm:no_dist_away_upper`, Alpern–Gal): every valid trajectory has
competitive ratio at least `1 + 8 * (1 + v) / (1 - v)^2` in the `NoDistance/Away` model for
`0 ≤ v < 1`. -/
theorem noDistanceAway_cr_ge (X : RobotTrajectory) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    ENNReal.ofReal (1 + 8 * (1 + v) / (1 - v) ^ 2) ≤ crNoDistanceAway X v := by
  have h1v : 0 < 1 - v := by linarith
  by_cases htop : crNoDistanceAway X v = ⊤
  · rw [htop]; exact le_top
  set C := (crNoDistanceAway X v).toReal
  have hcr : crNoDistanceAway X v ≤ ENNReal.ofReal C := by
    rw [ENNReal.ofReal_toReal htop]
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  suffices hC : 1 + 8 * (1 + v) / (1 - v) ^ 2 ≤ C by
    exact le_trans (ENNReal.ofReal_le_ofReal hC) (by rw [ENNReal.ofReal_toReal htop])
  set α := asymptoticSlope X
  have hα0 : 0 ≤ α := asymptoticSlope_nonneg X
  have hα1 : α ≤ 1 := asymptoticSlope_le_one X
  -- Exclude α = 1
  have hα_lt_one : α < 1 := by
    by_contra hge
    have hα_eq : α = 1 := le_antisymm hα1 (le_of_not_gt hge)
    set α_lo := 1 - 1 / (2 * (C + 2))
    have hlo0 : 0 ≤ α_lo := by
      have : 1 / (2 * (C + 2)) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have hlo1 : α_lo < 1 := by
      have : 0 < 1 / (2 * (C + 2)) := div_pos zero_lt_one (by linarith)
      linarith
    have hlo_lt : α_lo < asymptoticSlope X := by rw [← hα_eq] at hlo1; exact hlo1
    have hbound := cone_ratio_bound_away hv0 hv1 hcr hlo_lt hlo1 hv1 zero_lt_one
      (fun u hu ↦ by simpa [one_mul] using X.abs_pos_le (by linarith))
    have hbig : C < 1 + (1 + 1) * (1 + α_lo) / ((1 - v) * (1 - α_lo)) := by
      have h1 : 1 - α_lo = 1 / (2 * (C + 2)) := by simp only [α_lo]; ring
      have h2 : 1 ≤ 1 + α_lo := by linarith
      have h3 : (1 - v) * (1 - α_lo) ≤ 1 - α_lo := by nlinarith
      have h4 : 2 / (1 - α_lo) ≤ (1 + 1) * (1 + α_lo) / ((1 - v) * (1 - α_lo)) := by
        rw [div_le_div_iff₀ (by linarith) (mul_pos h1v (by linarith))]
        nlinarith
      have h5 : 2 / (1 - α_lo) = 4 * (C + 2) := by rw [h1]; field_simp; ring
      linarith
    linarith
  -- Exclude α ≤ v
  have hv_lt_α : v < α := by
    by_contra hle
    push Not at hle
    by_cases hv_zero : v = 0
    · have hα_zero : α = 0 := le_antisymm (by linarith) hα0
      set ε := 1 / (C + 2)
      have hε_pos : 0 < ε := div_pos zero_lt_one (by linarith)
      obtain ⟨T, hT_pos, hcone⟩ := exists_cone_bound_of_gt X (show asymptoticSlope X < ε by
        change α < ε; linarith)
      set d := max 1 (T + 1)
      have hd1 : 1 ≤ d := le_max_left _ _
      have hd_pos : 0 < d := by linarith
      have hrat := le_trans (le_crNoDistanceAway X .right hd1 v) hcr
      have hopt := optimalTime_awayTarget .right hd_pos hv0 hv1
      have hfin : meetingTime X (awayTarget .right d v) < ⊤ :=
        meetingTime_lt_top_of_instanceRatio_le hrat hopt
      obtain ⟨ts, hts0, hmt, heq⟩ := exists_meeting_eq_of_lt_top hfin
      simp only [awayTarget_pos, Side.sign_right, one_mul, hv_zero, zero_mul, add_zero] at heq
      have hts_ge_T : T ≤ ts := by
        have habs := X.abs_pos_le hts0
        rw [heq, abs_of_pos hd_pos] at habs
        linarith [le_max_right 1 (T + 1)]
      have hts_ge : d / ε ≤ ts := by
        have h1 := hcone ts hts_ge_T
        rw [heq, abs_of_pos hd_pos] at h1
        exact (div_le_iff₀ hε_pos).mpr (by linarith)
      have hts_le : ts / (d / (1 - v)) ≤ C := by
        rw [instanceRatio_eq_of_meetingTime_eq hmt hopt (div_pos hd_pos h1v)] at hrat
        exact (ENNReal.ofReal_le_ofReal_iff hC0).mp hrat
      rw [hv_zero, sub_zero, div_one] at hts_le
      have h1 : 1 / ε ≤ ts / d := by
        rw [div_le_div_iff₀ hε_pos hd_pos]
        have := (div_le_iff₀ hε_pos).mp hts_ge
        linarith
      have h2 : 1 / ε = C + 2 := by simp only [ε]; field_simp
      linarith
    · have hv_pos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hv_zero)
      by_cases hlt_v : α < v
      · obtain ⟨T, hT_pos, hcone⟩ :=
          exists_cone_bound_of_gt X (show asymptoticSlope X < v from hlt_v)
        set d := max 1 (T + 1)
        have hd1 : 1 ≤ d := le_max_left _ _
        have hd_pos : 0 < d := by linarith
        have hrat := le_trans (le_crNoDistanceAway X .right hd1 v) hcr
        have hopt := optimalTime_awayTarget .right hd_pos hv0 hv1
        have hfin : meetingTime X (awayTarget .right d v) < ⊤ :=
          meetingTime_lt_top_of_instanceRatio_le hrat hopt
        obtain ⟨ts, hts0, hmt, heq⟩ := exists_meeting_eq_of_lt_top hfin
        simp only [awayTarget_pos, Side.sign_right, one_mul] at heq
        by_cases hts_le : ts ≤ T
        · have habs := X.abs_pos_le hts0
          rw [heq, abs_of_pos (by positivity)] at habs
          have : T + 1 ≤ d := le_max_right _ _
          nlinarith
        · push Not at hts_le
          have hc := hcone ts hts_le.le
          rw [heq, abs_of_pos (by positivity)] at hc
          linarith
      · have hα_eq_v : α = v := le_antisymm hle (le_of_not_gt hlt_v)
        set δ := min ((1 - v) / 2) (1 / (C + 2))
        have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos zero_lt_one (by linarith))
        set α_hi := v + δ
        obtain ⟨T, hT_pos, hcone⟩ := exists_cone_bound_of_gt X (show asymptoticSlope X < α_hi by
          change α < v + δ; linarith)
        have hbound := cone_ratio_bound_away hv0 hv1 hcr
          (show v / 2 < asymptoticSlope X by change v / 2 < α; linarith)
          (by linarith) (by linarith : v < α_hi) hT_pos hcone
        have hbig : C < 1 + (1 + α_hi) * (1 + v / 2) / ((α_hi - v) * (1 - v / 2)) := by
          have hsub : α_hi - v = δ := by simp only [α_hi]; ring
          rw [hsub]
          have h1 : 1 / δ ≤ (1 + α_hi) * (1 + v / 2) / (δ * (1 - v / 2)) := by
            rw [div_le_div_iff₀ hδ_pos (mul_pos hδ_pos (by linarith))]
            have hp1 : 1 ≤ (1 + α_hi) * (1 + v / 2) := by nlinarith
            have hp2 : 1 - v / 2 ≤ 1 := by linarith
            nlinarith [mul_le_mul_of_nonneg_right hp1 hδ_pos.le,
              mul_le_mul_of_nonneg_left hp2 hδ_pos.le]
          have h2 : C + 2 ≤ 1 / δ := by
            rw [le_div_iff₀ hδ_pos]
            have hle' : δ ≤ 1 / (C + 2) := min_le_right _ _
            have := (le_div_iff₀ (show 0 < C + 2 by linarith)).mp hle'
            linarith
          linarith
        linarith
  -- Now v < α < 1: pass to δ → 0⁺
  have hmain : 1 + (1 + α) ^ 2 / ((α - v) * (1 - α)) ≤ C := by
    have hdenom : 0 < (α - v) * (1 - α) := mul_pos (by linarith) (by linarith)
    suffices hle : (1 + α) ^ 2 - (C - 1) * ((α - v) * (1 - α)) ≤ 0 by
      have h1 : (1 + α) ^ 2 / ((α - v) * (1 - α)) ≤ C - 1 :=
        (div_le_iff₀ hdenom).mpr (by linarith)
      linarith
    set δ₀ := min (α - v) (1 - α)
    have hδ₀ : 0 < δ₀ := lt_min (by linarith) (by linarith)
    refine nonpos_of_quad_le_zero (A := (1 + α) ^ 2 - (C - 1) * ((α - v) * (1 - α)))
      (B := -(C - 1) * (1 - v)) (D := -(1 + (C - 1))) hδ₀ fun δ hδ hδ_lt ↦ ?_
    have hδ1 : δ < α - v := lt_of_lt_of_le hδ_lt (min_le_left _ _)
    have hδ2 : δ < 1 - α := lt_of_lt_of_le hδ_lt (min_le_right _ _)
    obtain ⟨T, hT_pos, hcone⟩ := exists_cone_bound_of_gt X (show asymptoticSlope X < α + δ by
      change α < α + δ; linarith)
    have hbound := cone_ratio_bound_away hv0 hv1 hcr
      (show α - δ < asymptoticSlope X by change α - δ < α; linarith) (by linarith)
      (by linarith : v < α + δ) hT_pos hcone
    have hd_pos : 0 < (α + δ - v) * (1 - (α - δ)) := mul_pos (by linarith) (by linarith)
    have hmul : (1 + (α + δ)) * (1 + (α - δ)) ≤ (C - 1) * ((α + δ - v) * (1 - (α - δ))) :=
      (div_le_iff₀ hd_pos).mp (by linarith)
    linarith
  have hsos : 8 * (1 + v) / (1 - v) ^ 2 ≤ (1 + α) ^ 2 / ((α - v) * (1 - α)) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos h1v) (mul_pos (by linarith) (by linarith))]
    have hsq : 0 ≤ ((3 + v) * α - (1 + 3 * v)) ^ 2 := sq_nonneg _
    nlinarith
  linarith

/-- Theorem 5 (`thm:no_dist_away_upper`, Alpern–Gal): Algorithm 3 with `a = 2 * (1 + v) / (1 - v)`
achieves the exact optimal competitive ratio `1 + 8 * (1 + v) / (1 - v)^2` in `NoDistance/Away`. -/
theorem noDistanceAway_optimal_cr {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    crNoDistanceAway (zigZagAlg (2 * (1 + v) / (1 - v)) (div_nonneg (by linarith) (by linarith)))
        v = ENNReal.ofReal (1 + 8 * (1 + v) / (1 - v) ^ 2) ∧
      (⨅ X : RobotTrajectory, crNoDistanceAway X v) =
        ENNReal.ofReal (1 + 8 * (1 + v) / (1 - v) ^ 2) :=
  ⟨le_antisymm (zigZagAlg_away_cr_le hv0 hv1) (noDistanceAway_cr_ge _ hv0 hv1),
   le_antisymm
     (iInf_le_of_le _ (zigZagAlg_away_cr_le hv0 hv1))
     (le_iInf fun X ↦ noDistanceAway_cr_ge X hv0 hv1)⟩

/-! ### Section 3.2: Contracting algorithms (Theorem 6) and `NoDistance/Toward` (Theorems 7 & 8) -/

/-- Repaired Theorem 6 (`thm:contracting`): any contracting trajectory (never traveling beyond
some finite bound `B` in at least one direction) has competitive ratio at least `1 + 1 / v` in
`NoDistance/Toward` for every `v > 0`. -/
theorem contracting_crNoDistanceToward_ge {X : RobotTrajectory} (hcon : IsContracting X)
    {v : ℝ} (hv : 0 < v) :
    ENNReal.ofReal (1 + 1 / v) ≤ crNoDistanceToward X v := by
  have h1v : 0 < 1 + v := by linarith
  by_cases htop : crNoDistanceToward X v = ⊤
  · rw [htop]; exact le_top
  set C := (crNoDistanceToward X v).toReal
  have hcr : crNoDistanceToward X v ≤ ENNReal.ofReal C := by rw [ENNReal.ofReal_toReal htop]
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  suffices hC : 1 + 1 / v ≤ C by
    exact le_trans (ENNReal.ofReal_le_ofReal hC) (by rw [ENNReal.ofReal_toReal htop])
  have hside : ∀ Y : RobotTrajectory, crNoDistanceToward Y v ≤ ENNReal.ofReal C →
      (∃ B : ℝ, ∀ t ≥ 0, Y.pos t ≤ B) → 1 + 1 / v ≤ C := by
    intro Y hY ⟨B, hB⟩
    have hB0 : 0 ≤ B := by simpa [Y.pos_zero] using hB 0 le_rfl
    have hfor_d : ∀ d ≥ max 1 (B + 1), (1 - B / d) * (1 + 1 / v) ≤ C := by
      intro d hd
      have hd1 : 1 ≤ d := le_trans (le_max_left _ _) hd
      have hd_pos : 0 < d := by linarith
      have hrat := le_trans (le_crNoDistanceToward Y .right hd1 v) hY
      have hopt := optimalTime_towardTarget .right hd_pos hv.le
      have hfin : meetingTime Y (towardTarget .right d v) < ⊤ :=
        meetingTime_lt_top_of_instanceRatio_le hrat hopt
      obtain ⟨ts, hts0, hmt, heq⟩ := exists_meeting_eq_of_lt_top hfin
      simp only [towardTarget_pos, Side.sign_right, one_mul] at heq
      have hts_ge : (d - B) / v ≤ ts := by
        have := hB ts hts0
        rw [div_le_iff₀ hv]
        linarith
      have hts_le : ts / (d / (1 + v)) ≤ C := by
        rw [instanceRatio_eq_of_meetingTime_eq hmt hopt (div_pos hd_pos h1v)] at hrat
        exact (ENNReal.ofReal_le_ofReal_iff hC0).mp hrat
      have hval : ((d - B) / v) / (d / (1 + v)) = (1 - B / d) * (1 + 1 / v) := by
        field_simp
        ring
      have hmono : ((d - B) / v) / (d / (1 + v)) ≤ ts / (d / (1 + v)) :=
        div_le_div_of_nonneg_right hts_ge (div_pos hd_pos h1v).le
      linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set d := max (max 1 (B + 1)) (B * (1 + 1 / v) / ε + 1)
    have hd_ge : max 1 (B + 1) ≤ d := le_max_left _ _
    have hd_pos : 0 < d := by linarith [le_max_left 1 (B + 1)]
    have h1 := hfor_d d hd_ge
    have h2 : B * (1 + 1 / v) / d ≤ ε := by
      rw [div_le_iff₀ hd_pos]
      have h3 : B * (1 + 1 / v) / ε < d := by
        linarith [le_max_right (max 1 (B + 1)) (B * (1 + 1 / v) / ε + 1)]
      have := (div_lt_iff₀ hε).mp h3
      linarith
    have h3 : (1 - B / d) * (1 + 1 / v) = (1 + 1 / v) - B * (1 + 1 / v) / d := by ring
    linarith
  rcases (isContracting_iff X).mp hcon with hpos | hneg
  · exact hside X hcr hpos
  · obtain ⟨B, hB⟩ := hneg
    exact hside X.neg (by simpa [crNoDistanceToward_neg] using hcr)
      ⟨B, fun t ht ↦ by simp only [RobotTrajectory.neg_pos]; linarith [hB t ht]⟩

/-- Corollary of Theorem 6 (`thm:contracting`): Algorithm 3 with any `0 ≤ a ≤ 1` is contracting
and therefore has competitive ratio at least `1 + 1 / v` in `NoDistance/Toward`. -/
theorem zigZagAlg_contracting_cr_ge {a v : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hv : 0 < v) :
    ENNReal.ofReal (1 + 1 / v) ≤ crNoDistanceToward (zigZagAlg a ha0) v := by
  refine contracting_crNoDistanceToward_ge ?_ hv
  unfold zigZagAlg
  split_ifs with hz
  · exact waitingTrajectory_isContracting
  · exact alternatingTrajectory_isContracting (fun k ↦ pow_nonneg ha0 k) zero_le_one
      (fun k ↦ pow_le_one₀ ha0 ha1)

/-- Counterexample to the literal equality claim in Theorem 6 (`thm:contracting`, `main.tex:442`):
for any `a > 0` (in particular any contracting `0 < a ≤ 1`) and any `v > 1 / 2`, Algorithm 3 on the
left-side unit-distance target `(Side.left, d = 1)` has competitive ratio strictly greater than
`1 + 1 / v` (in fact `3` when `1 / 2 < v < 2`, and `(v + 1) / (v - 1)` when `v ≥ 2`). -/
theorem zigZagAlg_contracting_cr_gt_of_half_lt {a v : ℝ} (ha0 : 0 < a) (hv : 1 / 2 < v) :
    ENNReal.ofReal (1 + 1 / v) < crNoDistanceToward (zigZagAlg a ha0.le) v := by
  have hv_pos : 0 < v := by linarith
  have h1v : 0 < 1 + v := by linarith
  have ha_ne : a ≠ 0 := ha0.ne'
  have halg : zigZagAlg a ha0.le =
      alternatingTrajectory (fun k ↦ a ^ k) (fun k ↦ pow_nonneg ha0.le k) := by
    simp [zigZagAlg, ha_ne]
  rw [halg]
  refine lt_of_lt_of_le ?_ (le_crNoDistanceToward _ .left le_rfl v)
  refine lt_instanceRatio_of_forall_eq (by positivity)
    (optimalTime_towardTarget .left zero_lt_one hv_pos.le) (div_pos zero_lt_one h1v) ?_
  intro t ht0 heq
  simp only [alternatingTrajectory_pos, towardTarget_pos, Side.sign_left, neg_one_mul] at heq
  have hT0 : alternatingStartTime (fun k ↦ a ^ k) 0 = 0 := alternatingStartTime_zero _
  have hT1 : alternatingStartTime (fun k ↦ a ^ k) 1 = 2 := by
    rw [alternatingStartTime_one, pow_zero, mul_one]
  have hopt_val : (1 + 1 / v) * (1 / (1 + v)) = 1 / v := by field_simp; ring
  rw [hopt_val]
  by_cases ht1 : t ≤ 1
  · have hpos : alternatingPos (fun k ↦ a ^ k) t = t := by
      have := alternatingPos_outbound (fun k ↦ pow_nonneg ha0.le k) (k := 0) (t := t)
        (by rw [hT0]; exact ht0) (by rw [hT0, pow_zero]; linarith)
      simpa [hT0] using this
    rw [hpos] at heq
    have hv_gt_one : 1 < v := by nlinarith
    have htv : t = 1 / (v - 1) := by
      have : (v - 1) * t = 1 := by linarith
      field_simp
      linarith
    rw [htv, div_lt_div_iff₀ hv_pos (by linarith)]
    linarith
  · push Not at ht1
    by_cases ht2 : t ≤ 2
    · have hpos : alternatingPos (fun k ↦ a ^ k) t = 2 - t := by
        have := alternatingPos_return (fun k ↦ pow_nonneg ha0.le k) (k := 0) (t := t)
          (by rw [hT0, pow_zero]; linarith) (by rw [hT1]; exact ht2)
        simpa [hT1] using this
      rw [hpos] at heq
      have ht_eq : t = 3 / (1 + v) := by
        have : (1 + v) * t = 3 := by linarith
        field_simp
        linarith
      rw [ht_eq, div_lt_div_iff₀ hv_pos h1v]
      linarith
    · push Not at ht2
      have h1v_lt : 1 / v < 2 := by rw [div_lt_iff₀ hv_pos]; linarith
      linarith

/-- Theorem 7 (`thm:no_dist_toward_upper`): Algorithm 4 achieves competitive ratio at most
`1 + 1 / v` if `v ≥ 1 / 3` and `1 + 8 * (1 - v) / (1 + v)^2` if `0 < v < 1 / 3`. -/
theorem noDistanceTowardAlg_cr_le {v : ℝ} (hv : 0 < v) :
    crNoDistanceToward (noDistanceTowardAlg v hv.le) v ≤
      ENNReal.ofReal (if 1 / 3 ≤ v then 1 + 1 / v else 1 + 8 * (1 - v) / (1 + v) ^ 2) := by
  classical
  by_cases hv3 : 1 / 3 ≤ v
  · simp only [noDistanceTowardAlg, hv3, ↓reduceDIte, ↓reduceIte]
    exact (waitingTrajectory_crNoDistanceToward hv).le
  · simp only [noDistanceTowardAlg, hv3, ↓reduceDIte, ↓reduceIte]
    push Not at hv3
    have hv1 : v < 1 := by linarith
    have h1v : 0 < 1 + v := by linarith
    set a := 2 * (1 - v) / (1 + v)
    have ha1 : 1 < a := by rw [one_lt_div h1v]; linarith
    have ha0 : a ≠ 0 := by linarith
    have ha_sub_pos : 0 < a - 1 := by linarith
    have hkey : (a - 1) + v * (a + 1) = 1 - v := by simp only [a]; field_simp; ring
    have hcoeff_pos : 0 < (1 - v) / (a - 1) := div_pos (by linarith) ha_sub_pos
    have halg : zigZagAlg a (div_nonneg (by linarith) (by linarith)) =
        alternatingTrajectory (fun k ↦ a ^ k) (fun k ↦ pow_nonneg (by linarith) k) := by
      simp [zigZagAlg, ha0]
    rw [halg, crNoDistanceToward_le_iff]
    intro s d hd
    have hd_pos : 0 < d := by linarith
    have hreach_iff : ∀ k : ℕ,
        d ≤ a ^ k + v * (alternatingStartTime (fun j ↦ a ^ j) k + a ^ k) ↔
          d + 2 * v / (a - 1) ≤ a ^ k * ((1 - v) / (a - 1)) := by
      intro k
      rw [zigZag_startTime_eq ha1]
      have hcalc : a ^ k + v * (2 * (a ^ k - 1) / (a - 1) + a ^ k) =
          a ^ k * ((1 - v) / (a - 1)) - 2 * v / (a - 1) := by
        have ha_sub_ne : a - 1 ≠ 0 := ha_sub_pos.ne'
        have hmul : a ^ k * ((a - 1) + v * (a + 1)) = a ^ k * (1 - v) := by rw [hkey]
        field_simp
        linarith
      constructor <;> intro h <;> linarith
    have hex : ∃ k : ℕ, (-1 : ℝ) ^ k = s.sign ∧
        d ≤ a ^ k + v * (alternatingStartTime (fun j ↦ a ^ j) k + a ^ k) := by
      obtain ⟨k, hsign, hpow⟩ := exists_even_odd_pow_ge ha1 s
        ((d + 2 * v / (a - 1)) / ((1 - v) / (a - 1)))
      refine ⟨k, hsign, (hreach_iff k).mpr ?_⟩
      exact (div_le_iff₀ hcoeff_pos).mp hpow
    set k := Nat.find hex
    have hk_spec : (-1 : ℝ) ^ k = s.sign ∧
        d ≤ a ^ k + v * (alternatingStartTime (fun j ↦ a ^ j) k + a ^ k) := Nat.find_spec hex
    have hprev : ∀ m : ℕ, k = m + 1 → v * alternatingStartTime (fun j ↦ a ^ j) m ≤ d := by
      intro m hkm
      cases m with
      | zero =>
        simp only [alternatingStartTime_zero, mul_zero]
        exact hd_pos.le
      | succ p =>
        have hp_lt : p < k := by omega
        have hp_sign : (-1 : ℝ) ^ p = s.sign := by
          have h := hk_spec.1
          rw [hkm, pow_succ, pow_succ] at h
          linarith
        have hp_not : ¬ d ≤ a ^ p + v * (alternatingStartTime (fun j ↦ a ^ j) p + a ^ p) := by
          intro hbad
          exact Nat.find_min hex hp_lt ⟨hp_sign, hbad⟩
        push Not at hp_not
        rw [alternatingStartTime_succ]
        have hp_nonneg : 0 ≤ a ^ p := pow_nonneg (by linarith) p
        nlinarith
    have hcat := alternatingTrajectory_toward_catch (fun j ↦ pow_nonneg (by linarith) j)
      hd_pos hv.le hv1 hk_spec.1 hk_spec.2 hprev
    refine le_trans hcat (ENNReal.ofReal_le_ofReal ?_)
    have h4 : 3 < 8 * (1 - v) / (1 + v) ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos h1v)]
      nlinarith
    cases hk0 : k with
    | zero =>
      rw [alternatingStartTime_zero, zero_div, add_zero]
      linarith
    | succ k1 =>
      cases hk1 : k1 with
      | zero =>
        rw [zero_add, alternatingStartTime_one, pow_zero, mul_one]
        have h2d : 2 / d ≤ 2 := by rw [div_le_iff₀ hd_pos]; linarith
        linarith
      | succ m =>
        have hm_lt : m < k := by omega
        have hm_sign : (-1 : ℝ) ^ m = s.sign := by
          have h := hk_spec.1
          rw [hk0, hk1, pow_succ, pow_succ] at h
          linarith
        have hm_not : ¬ d ≤ a ^ m + v * (alternatingStartTime (fun j ↦ a ^ j) m + a ^ m) := by
          intro hbad
          exact Nat.find_min hex hm_lt ⟨hm_sign, hbad⟩
        have hm_gt : a ^ m * ((1 - v) / (a - 1)) - 2 * v / (a - 1) < d := by
          have hnot' : ¬ (d + 2 * v / (a - 1) ≤ a ^ m * ((1 - v) / (a - 1))) := by
            rwa [← hreach_iff m]
          linarith
        rw [zigZag_startTime_eq ha1]
        have h2a2 : 2 * a ^ 2 / (1 - v) = 8 * (1 - v) / (1 + v) ^ 2 := by
          simp only [a]; field_simp; ring
        have hsq : 4 * a ^ 2 * v / ((a - 1) * (1 - v)) ≤ 2 / (a - 1) := by
          rw [div_le_div_iff₀ (mul_pos ha_sub_pos (by linarith)) ha_sub_pos]
          have h1 : 2 * a ^ 2 * v ≤ 1 - v := by
            have ha_sq : 2 * a ^ 2 * v = 8 * v * (1 - v) ^ 2 / (1 + v) ^ 2 := by
              simp only [a]; field_simp; ring
            rw [ha_sq, div_le_iff₀ (sq_pos_of_pos h1v)]
            have h3v : 0 ≤ (1 - 3 * v) ^ 2 := sq_nonneg _
            nlinarith
          nlinarith
        have hT_le : 2 * (a ^ (m + 2) - 1) / (a - 1) ≤ d * (8 * (1 - v) / (1 + v) ^ 2) := by
          have hpos : 0 < 2 * a ^ 2 / (1 - v) := by rw [h2a2]; positivity
          have hmul := mul_lt_mul_of_pos_left hm_gt hpos
          have hlhs : 2 * a ^ 2 / (1 - v) * (a ^ m * ((1 - v) / (a - 1)) - 2 * v / (a - 1)) =
              2 * a ^ (m + 2) / (a - 1) - 4 * a ^ 2 * v / ((a - 1) * (1 - v)) := by
            have h1v' : 1 - v ≠ 0 := by linarith
            have ha1' : a - 1 ≠ 0 := ha_sub_pos.ne'
            have hpow : a ^ (m + 2) = a ^ 2 * a ^ m := by ring
            rw [hpow]
            field_simp
            ring
          rw [hlhs, h2a2] at hmul
          have hsplit : 2 * (a ^ (m + 2) - 1) / (a - 1) =
              2 * a ^ (m + 2) / (a - 1) - 2 / (a - 1) := by ring
          linarith
        have hdiv : 2 * (a ^ (m + 2) - 1) / (a - 1) / d ≤ 8 * (1 - v) / (1 + v) ^ 2 := by
          rw [div_le_iff₀ hd_pos]
          linarith
        linarith

/-- Theorem 8 (`thm:no_dist_toward_lower`): every online strategy has competitive ratio at least
`1 + 1 / v` when `v ≥ 1 / 3` and at least `1 + 8 * (1 - v) / (1 + v)^2` when `0 < v < 1 / 3` in
`NoDistance/Toward`. -/
theorem noDistanceToward_cr_ge (X : RobotTrajectory) {v : ℝ} (hv : 0 < v) :
    ENNReal.ofReal (if 1 / 3 ≤ v then 1 + 1 / v else 1 + 8 * (1 - v) / (1 + v) ^ 2) ≤
      crNoDistanceToward X v := by
  by_cases hv1 : 1 ≤ v
  · have hv3 : 1 / 3 ≤ v := by linarith
    simp only [hv3, ↓reduceIte]
    exact le_trans (fullKnowledgeToward_cr_ge_of_one_le X zero_lt_one hv1)
      (crFullKnowledgeToward_le_crNoDistanceToward X le_rfl v)
  push Not at hv1
  have h1v : 0 < 1 + v := by linarith
  by_cases htop : crNoDistanceToward X v = ⊤
  · rw [htop]; exact le_top
  set C := (crNoDistanceToward X v).toReal
  have hcr : crNoDistanceToward X v ≤ ENNReal.ofReal C := by rw [ENNReal.ofReal_toReal htop]
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  suffices hC : (if 1 / 3 ≤ v then 1 + 1 / v else 1 + 8 * (1 - v) / (1 + v) ^ 2) ≤ C by
    exact le_trans (ENNReal.ofReal_le_ofReal hC) (by rw [ENNReal.ofReal_toReal htop])
  set α := asymptoticSlope X
  have hα0 : 0 ≤ α := asymptoticSlope_nonneg X
  have hα1 : α ≤ 1 := asymptoticSlope_le_one X
  -- Case 1: α = 0 gives C ≥ 1 + 1 / v (which also dominates 1 + 8(1-v)/(1+v)^2)
  by_cases hα_zero : α = 0
  · have hC_wait : 1 + 1 / v ≤ C := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set δ := min 1 (ε * v ^ 2 / (2 * (1 + v)))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (by positivity) (by linarith))
      obtain ⟨T, hT_pos, hcone⟩ := exists_cone_bound_of_gt X (show asymptoticSlope X < δ by
        change α < δ; linarith)
      set d := max 1 ((1 + v) * T + 1)
      have hd1 : 1 ≤ d := le_max_left _ _
      have hd_pos : 0 < d := by linarith
      have hrat := le_trans (le_crNoDistanceToward X .right hd1 v) hcr
      have hopt := optimalTime_towardTarget .right hd_pos hv.le
      have hfin : meetingTime X (towardTarget .right d v) < ⊤ :=
        meetingTime_lt_top_of_instanceRatio_le hrat hopt
      obtain ⟨ts, hts0, hmt, heq⟩ := exists_meeting_eq_of_lt_top hfin
      simp only [towardTarget_pos, Side.sign_right, one_mul] at heq
      have hts_ge_T : T ≤ ts := by
        by_contra hlt
        push Not at hlt
        have habs := X.abs_pos_le hts0
        rw [heq] at habs
        have h1 : d - v * ts ≤ ts := le_trans (le_abs_self _) habs
        have h2 : (1 + v) * T + 1 ≤ d := le_max_right _ _
        nlinarith
      have hts_ge : d / (v + δ) ≤ ts := by
        have h1 := hcone ts hts_ge_T
        rw [heq] at h1
        have h2 : d - v * ts ≤ δ * ts := le_trans (le_abs_self _) h1
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hts_le : ts / (d / (1 + v)) ≤ C := by
        rw [instanceRatio_eq_of_meetingTime_eq hmt hopt (div_pos hd_pos h1v)] at hrat
        exact (ENNReal.ofReal_le_ofReal_iff hC0).mp hrat
      have hratio_ge : (1 + v) / (v + δ) ≤ C := by
        have h1 : (d / (v + δ)) / (d / (1 + v)) = (1 + v) / (v + δ) := by
          have : v + δ ≠ 0 := by linarith
          field_simp
        have h2 : (d / (v + δ)) / (d / (1 + v)) ≤ ts / (d / (1 + v)) :=
          div_le_div_of_nonneg_right hts_ge (div_pos hd_pos h1v).le
        linarith
      have hgap : (1 + 1 / v) - (1 + v) / (v + δ) ≤ ε := by
        have h1 : (1 + 1 / v) - (1 + v) / (v + δ) = δ * (1 + v) / (v * (v + δ)) := by
          have : v + δ ≠ 0 := by linarith
          field_simp
          ring
        rw [h1, div_le_iff₀ (mul_pos hv (by linarith))]
        have hδ_le : δ ≤ ε * v ^ 2 / (2 * (1 + v)) := min_le_right _ _
        have h2 : δ * (2 * (1 + v)) ≤ ε * v ^ 2 := (le_div_iff₀ (by linarith)).mp hδ_le
        have h3 : 0 ≤ ε * v * δ := by positivity
        nlinarith
      linarith
    split_ifs with hv3
    · exact hC_wait
    · have hdom : 8 * (1 - v) / (1 + v) ^ 2 ≤ 1 / v := by
        rw [div_le_div_iff₀ (sq_pos_of_pos h1v) hv]
        have hsq : 0 ≤ (1 - 3 * v) ^ 2 := sq_nonneg _
        nlinarith
      linarith
  -- Case 2: Exclude α = 1
  have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα_zero)
  have hα_lt_one : α < 1 := by
    by_contra hge
    have hα_eq : α = 1 := le_antisymm hα1 (le_of_not_gt hge)
    set α_lo := 1 - 1 / (2 * (C + 2))
    have hlo0 : 0 ≤ α_lo := by
      have : 1 / (2 * (C + 2)) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have hlo1 : α_lo < 1 := by
      have : 0 < 1 / (2 * (C + 2)) := div_pos zero_lt_one (by linarith)
      linarith
    have hlo_lt : α_lo < asymptoticSlope X := by rw [← hα_eq] at hlo1; exact hlo1
    have hbound := cone_ratio_bound_toward hv hv1 hcr hlo_lt hlo1 zero_le_one
      (fun u hu ↦ by simpa [one_mul] using X.abs_pos_le (by linarith))
    have hbig : C < 1 + (1 + 1) * (1 + α_lo) / ((1 + v) * (1 - α_lo)) := by
      have h1 : 1 - α_lo = 1 / (2 * (C + 2)) := by simp only [α_lo]; ring
      have h2 : 1 / (1 - α_lo) ≤ (1 + 1) * (1 + α_lo) / ((1 + v) * (1 - α_lo)) := by
        rw [div_le_div_iff₀ (by linarith) (mul_pos h1v (by linarith))]
        nlinarith
      have h3 : 1 / (1 - α_lo) = 2 * (C + 2) := by rw [h1]; field_simp
      linarith
    linarith
  -- Case 3: 0 < α < 1, pass to δ → 0⁺
  have hmain : 1 + (1 + α) ^ 2 / ((α + v) * (1 - α)) ≤ C := by
    have hdenom : 0 < (α + v) * (1 - α) := mul_pos (by linarith) (by linarith)
    suffices hle : (1 + α) ^ 2 - (C - 1) * ((α + v) * (1 - α)) ≤ 0 by
      have h1 : (1 + α) ^ 2 / ((α + v) * (1 - α)) ≤ C - 1 :=
        (div_le_iff₀ hdenom).mpr (by linarith)
      linarith
    set δ₀ := min α (1 - α)
    have hδ₀ : 0 < δ₀ := lt_min hα_pos (by linarith)
    refine nonpos_of_quad_le_zero (A := (1 + α) ^ 2 - (C - 1) * ((α + v) * (1 - α)))
      (B := -(C - 1) * (1 + v)) (D := -(1 + (C - 1))) hδ₀ fun δ hδ hδ_lt ↦ ?_
    have hδ1 : δ < α := lt_of_lt_of_le hδ_lt (min_le_left _ _)
    have hδ2 : δ < 1 - α := lt_of_lt_of_le hδ_lt (min_le_right _ _)
    obtain ⟨T, hT_pos, hcone⟩ := exists_cone_bound_of_gt X (show asymptoticSlope X < α + δ by
      change α < α + δ; linarith)
    have hbound := cone_ratio_bound_toward hv hv1 hcr
      (show α - δ < asymptoticSlope X by change α - δ < α; linarith) (by linarith)
      (by linarith : 0 ≤ α + δ) hcone
    have hd_pos : 0 < (α + δ + v) * (1 - (α - δ)) := mul_pos (by linarith) (by linarith)
    have hmul : (1 + (α + δ)) * (1 + (α - δ)) ≤ (C - 1) * ((α + δ + v) * (1 - (α - δ))) :=
      (div_le_iff₀ hd_pos).mp (by linarith)
    linarith
  split_ifs with hv3
  · have hge : 1 / v ≤ (1 + α) ^ 2 / ((α + v) * (1 - α)) := by
      rw [div_le_div_iff₀ hv (mul_pos (by linarith) (by linarith))]
      have hfac : (1 + α) ^ 2 * v - 1 * ((α + v) * (1 - α)) =
          ((1 + v) * α + (3 * v - 1)) * α := by ring
      have hnonneg : 0 ≤ ((1 + v) * α + (3 * v - 1)) * α :=
        mul_nonneg (by nlinarith) hα0
      linarith
    linarith
  · have hsos : 8 * (1 - v) / (1 + v) ^ 2 ≤ (1 + α) ^ 2 / ((α + v) * (1 - α)) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos h1v) (mul_pos (by linarith) (by linarith))]
      have hsq : 0 ≤ ((3 - v) * α - (1 - 3 * v)) ^ 2 := sq_nonneg _
      nlinarith
    linarith

/-- Combined optimality of Algorithm 4 (Theorems 7 and 8): exact competitive ratio and infimum
optimality in `NoDistance/Toward` for all `v > 0`. -/
theorem noDistanceTowardAlg_optimal {v : ℝ} (hv : 0 < v) :
    crNoDistanceToward (noDistanceTowardAlg v hv.le) v =
        ENNReal.ofReal (if 1 / 3 ≤ v then 1 + 1 / v else 1 + 8 * (1 - v) / (1 + v) ^ 2) ∧
      (⨅ X : RobotTrajectory, crNoDistanceToward X v) =
        ENNReal.ofReal (if 1 / 3 ≤ v then 1 + 1 / v else 1 + 8 * (1 - v) / (1 + v) ^ 2) :=
  ⟨le_antisymm (noDistanceTowardAlg_cr_le hv) (noDistanceToward_cr_ge _ hv),
   le_antisymm
     (iInf_le_of_le (noDistanceTowardAlg v hv.le) (noDistanceTowardAlg_cr_le hv))
     (le_iInf fun X ↦ noDistanceToward_cr_ge X hv)⟩

end Papers.arxiv_2211_03686
