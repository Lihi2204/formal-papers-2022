module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Evangelos Kranakis, Danny
   Krizanc, Oscar Morales-Ponce, "Delivery to Safety with Two Cooperating Robots",
   arXiv:2210.04080, https://arxiv.org/abs/2210.04080. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04080.NoAxisVisible

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# 1D Zigzag Round Schedule and Scalar Trajectories (Algorithm 5)

This module defines the expansion constant `zzA = (3 + √17) / 4`, competitive ratio constant
`zzCR = (7 + √17) / 2`, round start times `zzRoundStart`, round index `zzRoundIdx`, delivery round
`zzDelivRound`, and 1D scalar robot/bomb trajectories `zzRobotDist` and `zzBombDist` underlying
Algorithm 5 (`alg:online_noaxis_invisibleboundary`, `main.tex:945-979`) of `arXiv:2210.04080`.

## Main definitions

- `zzA`, `zzCR`: optimal expansion factor `(3 + √17) / 4` and competitive ratio `(7 + √17) / 2`.
- `zzRoundStart`, `zzRoundIdx`, `zzDelivRound`: geometric round schedule and index maps.
- `zzRobotDist`, `zzBombDist`: 1D scalar robot and bomb distances along the search ray.

## Main results

- `zzRobotDist_lip`, `zzBombDist_lip`: `v`-Lipschitz continuity on `[0, ∞)`.
- `zzBombDist_const_of_no_robot`: the bomb remains stationary whenever the robot is not at it.
-/

public section

namespace Papers.arxiv_2210_04080

/-! ### Expansion constant `zzA = (3 + √17) / 4` and round schedule -/

/-- Optimal expansion factor `a = (3 + √17) / 4` of Algorithm 5 (`main.tex:749`). -/
@[expose]
public noncomputable def zzA : ℝ := (3 + Real.sqrt 17) / 4

/-- Competitive ratio upper bound `(7 + √17) / 2` of Algorithm 5 (`main.tex:749`). -/
@[expose]
public noncomputable def zzCR : ℝ := (7 + Real.sqrt 17) / 2

/-- `(√17)^2 = 17`. -/
private lemma sqrt17_sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)

/-- `4 < √17`. -/
private lemma sqrt17_gt_four : (4 : ℝ) < Real.sqrt 17 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

/-- `1 < zzA`. -/
public lemma zzA_gt_one : 1 < zzA := by
  dsimp only [zzA]; linarith [sqrt17_gt_four]

/-- `0 < zzA`. -/
public lemma zzA_pos : 0 < zzA := lt_trans zero_lt_one zzA_gt_one

/-- `0 < zzA - 1`. -/
public lemma zzA_sub_one_pos : 0 < zzA - 1 := sub_pos.mpr zzA_gt_one

/-- Quadratic identity `2 * zzA ^ 2 = 3 * zzA + 1`. -/
public lemma zzA_sq : 2 * zzA ^ 2 = 3 * zzA + 1 := by
  dsimp only [zzA]; nlinarith [sqrt17_sq]

/-- Left balancing identity `2 * zzA + 2 = zzCR`. -/
public lemma zzCR_eq_left : 2 * zzA + 2 = zzCR := by
  dsimp only [zzA, zzCR]; ring

/-- Right balancing identity `2 * zzA / (zzA - 1) + 1 = zzCR`. -/
public lemma zzCR_eq_right : 2 * zzA / (zzA - 1) + 1 = zzCR := by
  have hne : zzA - 1 ≠ 0 := zzA_sub_one_pos.ne'
  rw [← zzCR_eq_left]
  field_simp
  nlinarith [zzA_sq]

/-- `4 < zzCR`. -/
public lemma zzCR_gt_four : 4 < zzCR := by
  rw [← zzCR_eq_left]; linarith [zzA_gt_one]

/-- Cumulative elapsed time from arrival at `S` until the start of zigzag round `n`:
`zzRoundStart v 0 = 0`, `zzRoundStart v 1 = 2 / v` (end of initial wait), and
`zzRoundStart v (n + 1) = zzRoundStart v n + 2 * zzA ^ n / v`. -/
@[expose]
public noncomputable def zzRoundStart (v : ℝ) (n : ℕ) : ℝ :=
  (2 / v) * ((zzA ^ n - 1) / (zzA - 1))

/-- Geometric-series formula for `zzRoundStart`. -/
public lemma zzRoundStart_eq_geom (v : ℝ) (n : ℕ) :
    zzRoundStart v n = (2 / v) * ((zzA ^ n - 1) / (zzA - 1)) := rfl

/-- `zzRoundStart v 0 = 0`. -/
public lemma zzRoundStart_zero (v : ℝ) : zzRoundStart v 0 = 0 := by
  simp [zzRoundStart]

/-- `zzRoundStart v 1 = 2 / v`. -/
public lemma zzRoundStart_one {v : ℝ} : zzRoundStart v 1 = 2 / v := by
  have hne : zzA - 1 ≠ 0 := zzA_sub_one_pos.ne'
  simp [zzRoundStart, div_self hne]

/-- Additive recurrence for `zzRoundStart`. -/
public lemma zzRoundStart_succ {v : ℝ} (n : ℕ) :
    zzRoundStart v (n + 1) = zzRoundStart v n + 2 * zzA ^ n / v := by
  have hne : zzA - 1 ≠ 0 := zzA_sub_one_pos.ne'
  dsimp only [zzRoundStart]
  have h1 : zzA ^ (n + 1) - 1 = (zzA ^ n - 1) + zzA ^ n * (zzA - 1) := by ring
  rw [h1, add_div, mul_div_cancel_right₀ _ hne]
  ring

/-- Affine recurrence for `zzRoundStart`. -/
public lemma zzRoundStart_rec {v : ℝ} (n : ℕ) :
    zzRoundStart v (n + 1) = zzA * zzRoundStart v n + 2 / v := by
  have hne : zzA - 1 ≠ 0 := zzA_sub_one_pos.ne'
  dsimp only [zzRoundStart]
  have h1 : zzA ^ (n + 1) - 1 = zzA * (zzA ^ n - 1) + (zzA - 1) := by ring
  rw [h1, add_div, div_self hne]
  ring

/-- Strict monotonicity of `zzRoundStart v` for `0 < v`. -/
public lemma zzRoundStart_strictMono {v : ℝ} (hv : 0 < v) : StrictMono (zzRoundStart v) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [zzRoundStart_succ]
  have : 0 < 2 * zzA ^ n / v := div_pos (mul_pos two_pos (pow_pos zzA_pos n)) hv
  linarith

/-- Nonnegativity of `zzRoundStart v n` for `0 < v`. -/
public lemma zzRoundStart_nonneg {v : ℝ} (hv : 0 < v) (n : ℕ) : 0 ≤ zzRoundStart v n := by
  rw [← zzRoundStart_zero v]
  exact (zzRoundStart_strictMono hv).monotone (Nat.zero_le n)

/-- Half-round bound `zzRoundStart v k + zzA ^ k / v < zzRoundStart v (k + 1)`. -/
public lemma zzRoundStart_mid_lt {v : ℝ} (hv : 0 < v) (k : ℕ) :
    zzRoundStart v k + zzA ^ k / v < zzRoundStart v (k + 1) := by
  rw [zzRoundStart_succ]
  have h1 : 2 * zzA ^ k / v = zzA ^ k / v + zzA ^ k / v := by ring
  have h2 : 0 < zzA ^ k / v := div_pos (pow_pos zzA_pos k) hv
  linarith

/-- `zzA ^ n` grows unboundedly. -/
public lemma exists_zzA_pow_ge (D : ℝ) : ∃ n : ℕ, 1 ≤ n ∧ D ≤ zzA ^ n := by
  refine ⟨max 1 (Nat.ceil (max 0 ((D - 1) / (zzA - 1)))), le_max_left _ _, ?_⟩
  set N := max 1 (Nat.ceil (max 0 ((D - 1) / (zzA - 1))))
  have hbern : 1 + (N : ℝ) * (zzA - 1) ≤ (1 + (zzA - 1)) ^ N :=
    one_add_mul_le_pow (by linarith [zzA_gt_one]) N
  have h1 : 1 + (zzA - 1) = zzA := by ring
  rw [h1] at hbern
  have hN : (D - 1) / (zzA - 1) ≤ (N : ℝ) := by
    have hle1 : max 0 ((D - 1) / (zzA - 1)) ≤ (Nat.ceil (max 0 ((D - 1) / (zzA - 1))) : ℝ) :=
      Nat.le_ceil _
    have hle2 : (Nat.ceil (max 0 ((D - 1) / (zzA - 1))) : ℝ) ≤ (N : ℝ) :=
      Nat.cast_le.mpr (le_max_right _ _)
    exact (le_max_right 0 _).trans (hle1.trans hle2)
  have hmul := mul_le_mul_of_nonneg_right hN zzA_sub_one_pos.le
  rw [div_mul_cancel₀ _ zzA_sub_one_pos.ne'] at hmul
  linarith

/-- `zzRoundStart v n` grows unboundedly for `0 < v`. -/
public lemma exists_zzRoundStart_ge {v : ℝ} (hv : 0 < v) (t : ℝ) :
    ∃ n : ℕ, t ≤ zzRoundStart v n := by
  obtain ⟨n, _, hn⟩ := exists_zzA_pow_ge (1 + (zzA - 1) * (t * v / 2))
  refine ⟨n, ?_⟩
  dsimp only [zzRoundStart]
  have h1 : (t * v / 2) ≤ (zzA ^ n - 1) / (zzA - 1) := by
    rw [le_div_iff₀ zzA_sub_one_pos]; linarith
  have hmul := mul_le_mul_of_nonneg_left h1 (div_pos two_pos hv).le
  have hL : 2 / v * (t * v / 2) = t := by have hv' : v ≠ 0 := hv.ne'; field_simp
  linarith

/-- Unique round index `k` such that `zzRoundStart v k < s ≤ zzRoundStart v (k + 1)` for `s > 0`.
Returns `0` for `s ≤ 0`. -/
public noncomputable def zzRoundIdx (v s : ℝ) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, s ≤ zzRoundStart v n then Nat.find h - 1 else 0

/-- Interval characterization of `zzRoundIdx v s` for `0 < s`. -/
public lemma zzRoundIdx_spec {v s : ℝ} (hv : 0 < v) (hs : 0 < s) :
    zzRoundStart v (zzRoundIdx v s) < s ∧ s ≤ zzRoundStart v (zzRoundIdx v s + 1) := by
  classical
  have hex : ∃ n : ℕ, s ≤ zzRoundStart v n := exists_zzRoundStart_ge hv s
  have hidx : zzRoundIdx v s = Nat.find hex - 1 := by
    unfold zzRoundIdx; simp only [hex, ↓reduceDIte]
  have hpos : 1 ≤ Nat.find hex := by
    by_contra hlt
    have h0 : Nat.find hex = 0 := by omega
    have hle := Nat.find_spec hex
    rw [h0, zzRoundStart_zero] at hle
    linarith
  rw [hidx, Nat.sub_add_cancel hpos]
  refine ⟨?_, Nat.find_spec hex⟩
  by_contra hle
  have hlt : Nat.find hex - 1 < Nat.find hex := by omega
  exact Nat.find_min hex hlt (not_lt.mp hle)

/-- Uniqueness of `zzRoundIdx v s`. -/
public lemma zzRoundIdx_eq_of_mem {v s : ℝ} {k : ℕ} (hv : 0 < v)
    (hlo : zzRoundStart v k < s) (hhi : s ≤ zzRoundStart v (k + 1)) :
    zzRoundIdx v s = k := by
  have hs : 0 < s := lt_of_le_of_lt (zzRoundStart_nonneg hv k) hlo
  have hspec := zzRoundIdx_spec hv hs
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : zzRoundIdx v s + 1 ≤ k := hlt
    have h1 := (zzRoundStart_strictMono hv).monotone hle
    linarith [hspec.2]
  · have hle : k + 1 ≤ zzRoundIdx v s := hgt
    have h1 := (zzRoundStart_strictMono hv).monotone hle
    linarith [hspec.1]

/-- For `2 / v < s`, `1 ≤ zzRoundIdx v s`. -/
public lemma zzRoundIdx_ge_one {v s : ℝ} (hv : 0 < v) (hs : 2 / v < s) :
    1 ≤ zzRoundIdx v s := by
  have hspec := zzRoundIdx_spec hv (lt_trans (div_pos two_pos hv) hs)
  by_contra hlt
  have h0 : zzRoundIdx v s = 0 := by omega
  have hle := hspec.2
  rw [h0, zero_add, zzRoundStart_one] at hle
  linarith

/-- First round `n ≥ 1` whose turning point `zzA ^ n` reaches or exceeds `D`. -/
public noncomputable def zzDelivRound (D : ℝ) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, 1 ≤ n ∧ D ≤ zzA ^ n then Nat.find h else 1

/-- Minimality specification of `zzDelivRound D`. -/
public lemma zzDelivRound_spec (D : ℝ) :
    1 ≤ zzDelivRound D ∧ D ≤ zzA ^ (zzDelivRound D) ∧
      (∀ m : ℕ, 1 ≤ m → m < zzDelivRound D → zzA ^ m < D) := by
  classical
  have hex : ∃ n : ℕ, 1 ≤ n ∧ D ≤ zzA ^ n := exists_zzA_pow_ge D
  have heq : zzDelivRound D = Nat.find hex := by
    unfold zzDelivRound; simp only [hex, ↓reduceDIte]
  rw [heq]
  have hs := Nat.find_spec hex
  refine ⟨hs.1, hs.2, fun m hm1 hmlt ↦ ?_⟩
  by_contra hle
  exact Nat.find_min hex hmlt ⟨hm1, not_lt.mp hle⟩

/-! ### 1D scalar zigzag robot and bomb distances (for elapsed time `s ≥ 0` after arrival at `S`) -/

/-- Distance from `S` along the search ray of a solo zigzagging robot at elapsed time `s` after
arriving at `S`: stays at `0` during `[0, 2/v]`, then in round `k ≥ 1` walks out to `zzA ^ k`
and back to `0`. -/
public noncomputable def zzRobotDist (v s : ℝ) : ℝ :=
  if s ≤ 2 / v then 0
  else
    let k := zzRoundIdx v s
    let t_k := zzRoundStart v k
    let t_mid := t_k + zzA ^ k / v
    if s ≤ t_mid then v * (s - t_k) else zzA ^ k - v * (s - t_mid)

/-- Distance from `S` along the search ray of the bomb under a solo zigzagging robot at elapsed
time `s` after arrival at `S`. -/
public noncomputable def zzBombDist (v s : ℝ) : ℝ :=
  if s ≤ 2 / v then 0
  else
    let k := zzRoundIdx v s
    let t_k := zzRoundStart v k
    let t_mid := t_k + zzA ^ k / v
    let prev := if k = 1 then 0 else zzA ^ (k - 1)
    if s ≤ t_mid then max prev (v * (s - t_k)) else zzA ^ k

/-- During the initial wait `s ≤ 2 / v`, `zzRobotDist v s = 0`. -/
public lemma zzRobotDist_of_le {v s : ℝ} (hs : s ≤ 2 / v) : zzRobotDist v s = 0 := by
  unfold zzRobotDist; simp [hs]

/-- During the initial wait `s ≤ 2 / v`, `zzBombDist v s = 0`. -/
public lemma zzBombDist_of_le {v s : ℝ} (hs : s ≤ 2 / v) : zzBombDist v s = 0 := by
  unfold zzBombDist; simp [hs]

/-- At every round start `zzRoundStart v n`, the robot is back at `S`. -/
public lemma zzRobotDist_at_roundStart {v : ℝ} (hv : 0 < v) (n : ℕ) :
    zzRobotDist v (zzRoundStart v n) = 0 := by
  cases n with
  | zero => exact zzRobotDist_of_le (by rw [zzRoundStart_zero]; exact (div_pos two_pos hv).le)
  | succ m =>
    cases m with
    | zero => exact zzRobotDist_of_le (by rw [zzRoundStart_one])
    | succ k =>
      have hgt : 2 / v < zzRoundStart v (k + 2) := by
        rw [← zzRoundStart_one (v := v)]
        exact zzRoundStart_strictMono hv (by omega)
      have hidx : zzRoundIdx v (zzRoundStart v (k + 2)) = k + 1 :=
        zzRoundIdx_eq_of_mem hv (zzRoundStart_strictMono hv (by omega)) le_rfl
      unfold zzRobotDist
      simp only [not_le.mpr hgt, hidx, ↓reduceIte]
      have hmid_lt : zzRoundStart v (k + 1) + zzA ^ (k + 1) / v < zzRoundStart v (k + 2) :=
        zzRoundStart_mid_lt hv (k + 1)
      simp only [not_le.mpr hmid_lt, ↓reduceIte]
      rw [zzRoundStart_succ]
      have hv' : v ≠ 0 := hv.ne'
      field_simp; ring

/-- At round start `zzRoundStart v n`, the bomb sits at `0` (if `n ≤ 1`) or `zzA ^ (n - 1)`. -/
public lemma zzBombDist_at_roundStart {v : ℝ} (hv : 0 < v) (n : ℕ) :
    zzBombDist v (zzRoundStart v n) = if n ≤ 1 then 0 else zzA ^ (n - 1) := by
  cases n with
  | zero =>
    simp only [Nat.zero_le, ↓reduceIte]
    exact zzBombDist_of_le (by rw [zzRoundStart_zero]; exact (div_pos two_pos hv).le)
  | succ m =>
    cases m with
    | zero =>
      simp only [le_refl, ↓reduceIte]
      exact zzBombDist_of_le (by rw [zzRoundStart_one])
    | succ k =>
      have hgt : 2 / v < zzRoundStart v (k + 2) := by
        rw [← zzRoundStart_one (v := v)]
        exact zzRoundStart_strictMono hv (by omega)
      have hidx : zzRoundIdx v (zzRoundStart v (k + 2)) = k + 1 :=
        zzRoundIdx_eq_of_mem hv (zzRoundStart_strictMono hv (by omega)) le_rfl
      have hnot : ¬ k + 2 ≤ 1 := by omega
      simp only [hnot, ↓reduceIte, Nat.add_sub_cancel]
      unfold zzBombDist
      simp only [not_le.mpr hgt, hidx, ↓reduceIte]
      have hmid_lt : zzRoundStart v (k + 1) + zzA ^ (k + 1) / v < zzRoundStart v (k + 2) :=
        zzRoundStart_mid_lt hv (k + 1)
      simp only [not_le.mpr hmid_lt, ↓reduceIte]

/-- Formula for `zzRobotDist v s` on round `k ≥ 1`. -/
public lemma zzRobotDist_on_round {v s : ℝ} {k : ℕ} (hv : 0 < v) (hk : 1 ≤ k)
    (hs : s ∈ Set.Icc (zzRoundStart v k) (zzRoundStart v (k + 1))) :
    zzRobotDist v s =
      let t_k := zzRoundStart v k
      let t_mid := t_k + zzA ^ k / v
      if s ≤ t_mid then v * (s - t_k) else zzA ^ k - v * (s - t_mid) := by
  rcases eq_or_lt_of_le hs.1 with rfl | hlt
  · rw [zzRobotDist_at_roundStart hv k]
    have hle : zzRoundStart v k ≤ zzRoundStart v k + zzA ^ k / v := by
      linarith [div_pos (pow_pos zzA_pos k) hv]
    simp [hle]
  · have hgt : 2 / v < s := by
      have h1 : 2 / v ≤ zzRoundStart v k := by
        rw [← zzRoundStart_one (v := v)]
        exact (zzRoundStart_strictMono hv).monotone hk
      linarith
    have hidx : zzRoundIdx v s = k := zzRoundIdx_eq_of_mem hv hlt hs.2
    unfold zzRobotDist
    simp only [not_le.mpr hgt, hidx, ↓reduceIte]

/-- Formula for `zzBombDist v s` on round `k ≥ 1`. -/
public lemma zzBombDist_on_round {v s : ℝ} {k : ℕ} (hv : 0 < v) (hk : 1 ≤ k)
    (hs : s ∈ Set.Icc (zzRoundStart v k) (zzRoundStart v (k + 1))) :
    zzBombDist v s =
      let t_k := zzRoundStart v k
      let t_mid := t_k + zzA ^ k / v
      let prev := if k = 1 then 0 else zzA ^ (k - 1)
      if s ≤ t_mid then max prev (v * (s - t_k)) else zzA ^ k := by
  rcases eq_or_lt_of_le hs.1 with rfl | hlt
  · rw [zzBombDist_at_roundStart hv k]
    have hle : zzRoundStart v k ≤ zzRoundStart v k + zzA ^ k / v := by
      linarith [div_pos (pow_pos zzA_pos k) hv]
    dsimp only
    simp only [hle, sub_self, mul_zero, ↓reduceIte]
    by_cases hk1 : k = 1
    · subst hk1; simp
    · have hnot : ¬ k ≤ 1 := by omega
      simp only [hnot, hk1, ↓reduceIte]
      exact (max_eq_left (pow_pos zzA_pos _).le).symm
  · have hgt : 2 / v < s := by
      have h1 : 2 / v ≤ zzRoundStart v k := by
        rw [← zzRoundStart_one (v := v)]
        exact (zzRoundStart_strictMono hv).monotone hk
      linarith
    have hidx : zzRoundIdx v s = k := zzRoundIdx_eq_of_mem hv hlt hs.2
    unfold zzBombDist
    simp only [not_le.mpr hgt, hidx, ↓reduceIte]

/-- Once `s > 2 / v`, the bomb has strictly positive distance from `S`. -/
public lemma zzBombDist_pos_of_gt {v s : ℝ} (hv : 0 < v) (hs : 2 / v < s) :
    0 < zzBombDist v s := by
  have hk : 1 ≤ zzRoundIdx v s := zzRoundIdx_ge_one hv hs
  have hspec := zzRoundIdx_spec hv (lt_trans (div_pos two_pos hv) hs)
  rw [zzBombDist_on_round hv hk ⟨hspec.1.le, hspec.2⟩]
  dsimp only
  by_cases hm : s ≤ zzRoundStart v (zzRoundIdx v s) + zzA ^ zzRoundIdx v s / v
  · simp only [hm, ↓reduceIte]
    exact lt_of_lt_of_le (mul_pos hv (sub_pos.mpr hspec.1)) (le_max_right _ _)
  · simp only [hm, ↓reduceIte]
    exact pow_pos zzA_pos _

/-- Nonnegativity of `zzRobotDist v s`. -/
public lemma zzRobotDist_nonneg {v s : ℝ} (hv : 0 < v) :
    0 ≤ zzRobotDist v s := by
  rcases le_or_gt s (2 / v) with hle | hgt
  · rw [zzRobotDist_of_le hle]
  · have hk : 1 ≤ zzRoundIdx v s := zzRoundIdx_ge_one hv hgt
    have hspec := zzRoundIdx_spec hv (lt_trans (div_pos two_pos hv) hgt)
    rw [zzRobotDist_on_round hv hk ⟨hspec.1.le, hspec.2⟩]
    dsimp only
    by_cases hm : s ≤ zzRoundStart v (zzRoundIdx v s) + zzA ^ zzRoundIdx v s / v
    · simp only [hm, ↓reduceIte]
      exact mul_nonneg hv.le (sub_nonneg.mpr hspec.1.le)
    · simp only [hm, ↓reduceIte]
      have hle2 : s ≤ zzRoundStart v (zzRoundIdx v s) + 2 * zzA ^ zzRoundIdx v s / v := by
        rw [← zzRoundStart_succ]; exact hspec.2
      have h2eq : 2 * zzA ^ zzRoundIdx v s / v =
          zzA ^ zzRoundIdx v s / v + zzA ^ zzRoundIdx v s / v := by ring
      have h1 : s - (zzRoundStart v (zzRoundIdx v s) + zzA ^ zzRoundIdx v s / v) ≤
          zzA ^ zzRoundIdx v s / v := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hv.le
      rw [mul_div_cancel₀ _ hv.ne'] at h2
      linarith

/-- Nonnegativity of `zzBombDist v s`. -/
public lemma zzBombDist_nonneg {v s : ℝ} (hv : 0 < v) : 0 ≤ zzBombDist v s := by
  rcases le_or_gt s (2 / v) with hle | hgt
  · rw [zzBombDist_of_le hle]
  · exact (zzBombDist_pos_of_gt hv hgt).le

/-- 1D splitting lemma for Lipschitz functions on `[a, b]`. -/
public lemma abs_sub_le_of_split {f : ℝ → ℝ} {a c b L : ℝ}
    (hL : 0 ≤ L)
    (h1 : ∀ t ∈ Set.Icc a c, ∀ t' ∈ Set.Icc a c, |f t - f t'| ≤ L * |t - t'|)
    (h2 : ∀ t ∈ Set.Icc c b, ∀ t' ∈ Set.Icc c b, |f t - f t'| ≤ L * |t - t'|) :
    ∀ t ∈ Set.Icc a b, ∀ t' ∈ Set.Icc a b, |f t - f t'| ≤ L * |t - t'| := by
  intro t ht t' ht'
  rcases le_total t c with htc | hct
  · rcases le_total t' c with ht'c | hct'
    · exact h1 t ⟨ht.1, htc⟩ t' ⟨ht'.1, ht'c⟩
    · have hA := h1 t ⟨ht.1, htc⟩ c ⟨ht.1.trans htc, le_rfl⟩
      have hB := h2 c ⟨le_rfl, hct'.trans ht'.2⟩ t' ⟨hct', ht'.2⟩
      have htri : |f t - f t'| ≤ |f t - f c| + |f c - f t'| := by
        simpa [sub_add_sub_cancel] using abs_add_le (f t - f c) (f c - f t')
      have habs : |t - c| + |c - t'| = |t - t'| := by
        rw [abs_of_nonpos (sub_nonpos.mpr htc), abs_of_nonpos (sub_nonpos.mpr hct'),
          abs_of_nonpos (sub_nonpos.mpr (htc.trans hct'))]; ring
      nlinarith
  · rcases le_total t' c with ht'c | hct'
    · have hA := h2 t ⟨hct, ht.2⟩ c ⟨le_rfl, hct.trans ht.2⟩
      have hB := h1 c ⟨ht'.1.trans ht'c, le_rfl⟩ t' ⟨ht'.1, ht'c⟩
      have htri : |f t - f t'| ≤ |f t - f c| + |f c - f t'| := by
        simpa [sub_add_sub_cancel] using abs_add_le (f t - f c) (f c - f t')
      have habs : |t - c| + |c - t'| = |t - t'| := by
        rw [abs_of_nonneg (sub_nonneg.mpr hct), abs_of_nonneg (sub_nonneg.mpr ht'c),
          abs_of_nonneg (sub_nonneg.mpr (ht'c.trans hct))]; ring
      nlinarith
    · exact h2 t ⟨hct, ht.2⟩ t' ⟨hct', ht'.2⟩

private lemma zzRobotDist_lip_upto {v : ℝ} (hv : 0 < v) :
    ∀ N : ℕ, ∀ s ∈ Set.Icc 0 (zzRoundStart v N), ∀ s' ∈ Set.Icc 0 (zzRoundStart v N),
      |zzRobotDist v s - zzRobotDist v s'| ≤ v * |s - s'| := by
  intro N
  induction N with
  | zero =>
    intro s hs s' hs'
    rw [zzRoundStart_zero] at hs hs'
    have h1 : s = 0 := le_antisymm hs.2 hs.1
    have h2 : s' = 0 := le_antisymm hs'.2 hs'.1
    subst h1; subst h2; simp
  | succ n ih =>
    refine abs_sub_le_of_split hv.le ih ?_
    cases n with
    | zero =>
      intro s hs s' hs'
      rw [zzRoundStart_one] at hs hs'
      rw [zzRobotDist_of_le hs.2, zzRobotDist_of_le hs'.2, sub_self, abs_zero]
      exact mul_nonneg hv.le (abs_nonneg _)
    | succ m =>
      set k := m + 1
      have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le m)
      have hmid_lt : zzRoundStart v k + zzA ^ k / v < zzRoundStart v (k + 1) :=
        zzRoundStart_mid_lt hv k
      have hmid_eq : v * (zzRoundStart v k + zzA ^ k / v - zzRoundStart v k) = zzA ^ k := by
        have hv' : v ≠ 0 := hv.ne'; field_simp; ring
      refine abs_sub_le_of_split (c := zzRoundStart v k + zzA ^ k / v) hv.le ?_ ?_
      · intro s hs s' hs'
        have hs_eq := zzRobotDist_on_round hv hk ⟨hs.1, hs.2.trans hmid_lt.le⟩
        have hs'_eq := zzRobotDist_on_round hv hk ⟨hs'.1, hs'.2.trans hmid_lt.le⟩
        rw [hs_eq, hs'_eq]; dsimp only
        simp only [hs.2, hs'.2, ↓reduceIte]
        have hdiff : v * (s - zzRoundStart v k) - v * (s' - zzRoundStart v k) = v * (s - s') := by
          ring
        rw [hdiff, abs_mul, abs_of_pos hv]
      · intro s hs s' hs'
        have hle : zzRoundStart v k ≤ zzRoundStart v k + zzA ^ k / v := by
          linarith [div_pos (pow_pos zzA_pos k) hv]
        have heq : ∀ x ∈ Set.Icc (zzRoundStart v k + zzA ^ k / v) (zzRoundStart v (k + 1)),
            zzRobotDist v x = zzA ^ k - v * (x - (zzRoundStart v k + zzA ^ k / v)) := by
          intro x hx
          rw [zzRobotDist_on_round hv hk ⟨hle.trans hx.1, hx.2⟩]; dsimp only
          by_cases hm : x ≤ zzRoundStart v k + zzA ^ k / v
          · simp only [hm, ↓reduceIte]
            rw [le_antisymm hm hx.1, hmid_eq]; ring
          · simp only [hm, ↓reduceIte]
        rw [heq s hs, heq s' hs']
        have hdiff : (zzA ^ k - v * (s - (zzRoundStart v k + zzA ^ k / v))) -
            (zzA ^ k - v * (s' - (zzRoundStart v k + zzA ^ k / v))) = -(v * (s - s')) := by ring
        rw [hdiff, abs_neg, abs_mul, abs_of_pos hv]

/-- `zzRobotDist v` is globally `v`-Lipschitz on `[0, ∞)`. -/
public lemma zzRobotDist_lip {v : ℝ} (hv : 0 < v) {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') :
    |zzRobotDist v s - zzRobotDist v s'| ≤ v * |s - s'| := by
  obtain ⟨N, hN⟩ := exists_zzRoundStart_ge hv (max s s')
  exact zzRobotDist_lip_upto hv N s ⟨hs, (le_max_left _ _).trans hN⟩
    s' ⟨hs', (le_max_right _ _).trans hN⟩

private lemma zzBombDist_lip_upto {v : ℝ} (hv : 0 < v) :
    ∀ N : ℕ, ∀ s ∈ Set.Icc 0 (zzRoundStart v N), ∀ s' ∈ Set.Icc 0 (zzRoundStart v N),
      |zzBombDist v s - zzBombDist v s'| ≤ v * |s - s'| := by
  intro N
  induction N with
  | zero =>
    intro s hs s' hs'
    rw [zzRoundStart_zero] at hs hs'
    have h1 : s = 0 := le_antisymm hs.2 hs.1
    have h2 : s' = 0 := le_antisymm hs'.2 hs'.1
    subst h1; subst h2; simp
  | succ n ih =>
    refine abs_sub_le_of_split hv.le ih ?_
    cases n with
    | zero =>
      intro s hs s' hs'
      rw [zzRoundStart_one] at hs hs'
      rw [zzBombDist_of_le hs.2, zzBombDist_of_le hs'.2, sub_self, abs_zero]
      exact mul_nonneg hv.le (abs_nonneg _)
    | succ m =>
      set k := m + 1
      have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le m)
      have hmid_lt : zzRoundStart v k + zzA ^ k / v < zzRoundStart v (k + 1) :=
        zzRoundStart_mid_lt hv k
      have hprev_le : (if k = 1 then (0 : ℝ) else zzA ^ (k - 1)) ≤ zzA ^ k := by
        split_ifs
        · exact (pow_pos zzA_pos k).le
        · exact pow_le_pow_right₀ zzA_gt_one.le (Nat.sub_le k 1)
      have hmid_eq : v * (zzRoundStart v k + zzA ^ k / v - zzRoundStart v k) = zzA ^ k := by
        have hv' : v ≠ 0 := hv.ne'; field_simp; ring
      refine abs_sub_le_of_split (c := zzRoundStart v k + zzA ^ k / v) hv.le ?_ ?_
      · intro s hs s' hs'
        rw [zzBombDist_on_round hv hk ⟨hs.1, hs.2.trans hmid_lt.le⟩,
          zzBombDist_on_round hv hk ⟨hs'.1, hs'.2.trans hmid_lt.le⟩]
        dsimp only
        simp only [hs.2, hs'.2, ↓reduceIte]
        have hm := abs_max_sub_max_le_max (if k = 1 then (0 : ℝ) else zzA ^ (k - 1))
          (v * (s - zzRoundStart v k)) (if k = 1 then (0 : ℝ) else zzA ^ (k - 1))
          (v * (s' - zzRoundStart v k))
        have hdiff : v * (s - zzRoundStart v k) - v * (s' - zzRoundStart v k) = v * (s - s') := by
          ring
        rw [sub_self, abs_zero, hdiff, abs_mul, abs_of_pos hv,
          max_eq_right (mul_nonneg hv.le (abs_nonneg _))] at hm
        exact hm
      · intro s hs s' hs'
        have hle : zzRoundStart v k ≤ zzRoundStart v k + zzA ^ k / v := by
          linarith [div_pos (pow_pos zzA_pos k) hv]
        have heq : ∀ x ∈ Set.Icc (zzRoundStart v k + zzA ^ k / v) (zzRoundStart v (k + 1)),
            zzBombDist v x = zzA ^ k := by
          intro x hx
          rw [zzBombDist_on_round hv hk ⟨hle.trans hx.1, hx.2⟩]; dsimp only
          by_cases hm : x ≤ zzRoundStart v k + zzA ^ k / v
          · simp only [hm, ↓reduceIte]
            rw [le_antisymm hm hx.1, hmid_eq]
            exact max_eq_right hprev_le
          · simp only [hm, ↓reduceIte]
        rw [heq s hs, heq s' hs', sub_self, abs_zero]
        exact mul_nonneg hv.le (abs_nonneg _)

/-- `zzBombDist v` is globally `v`-Lipschitz on `[0, ∞)`. -/
public lemma zzBombDist_lip {v : ℝ} (hv : 0 < v) {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') :
    |zzBombDist v s - zzBombDist v s'| ≤ v * |s - s'| := by
  obtain ⟨N, hN⟩ := exists_zzRoundStart_ge hv (max s s')
  exact zzBombDist_lip_upto hv N s ⟨hs, (le_max_left _ _).trans hN⟩
    s' ⟨hs', (le_max_right _ _).trans hN⟩

private lemma zzBombDist_const_of_no_robot_upto {v : ℝ} (hv : 0 < v) :
    ∀ N : ℕ, ∀ a c, a ∈ Set.Icc 0 (zzRoundStart v N) → c ∈ Set.Icc 0 (zzRoundStart v N) →
      a ≤ c → (∀ m ∈ Set.Ioo a c, zzRobotDist v m ≠ zzBombDist v m) →
      zzBombDist v a = zzBombDist v c := by
  intro N
  induction N with
  | zero =>
    intro a c ha hc _ _
    rw [zzRoundStart_zero] at ha hc
    rw [le_antisymm ha.2 ha.1, le_antisymm hc.2 hc.1]
  | succ n ih =>
    intro a c ha hc hac hno
    set t_n := zzRoundStart v n
    rcases le_total c t_n with hcn | hnc
    · exact ih a c ⟨ha.1, hac.trans hcn⟩ ⟨hc.1, hcn⟩ hac hno
    · rcases le_total a t_n with han | hna
      · have h1 := ih a t_n ⟨ha.1, han⟩ ⟨zzRoundStart_nonneg hv n, le_rfl⟩ han
          fun m hm ↦ hno m ⟨hm.1, hm.2.trans_le hnc⟩
        have h2 : zzBombDist v t_n = zzBombDist v c := by
          cases n with
          | zero =>
            rw [zzRoundStart_one] at hc
            rw [zzBombDist_of_le (by dsimp only [t_n]; rw [zzRoundStart_zero]; positivity),
              zzBombDist_of_le hc.2]
          | succ m =>
            set k := m + 1
            have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le m)
            have hmid_lt : zzRoundStart v k + zzA ^ k / v < zzRoundStart v (k + 1) :=
              zzRoundStart_mid_lt hv k
            let prev := if k = 1 then (0 : ℝ) else zzA ^ (k - 1)
            have hprev_le : prev ≤ zzA ^ k := by
              dsimp only [prev]; split_ifs
              · exact (pow_pos zzA_pos k).le
              · exact pow_le_pow_right₀ zzA_gt_one.le (Nat.sub_le k 1)
            have hprev_nn : 0 ≤ prev := by
              dsimp only [prev]; split_ifs
              · exact le_rfl
              · exact (pow_pos zzA_pos _).le
            have hpick_le : t_n + prev / v ≤ zzRoundStart v k + zzA ^ k / v := by
              dsimp only [t_n]; linarith [div_le_div_of_nonneg_right hprev_le hv.le]
            have hno_past : c ≤ t_n + prev / v := by
              by_contra hgt
              have hc_gt : t_n + prev / v < c := lt_of_not_ge hgt
              let m₀ := (t_n + prev / v + min c (zzRoundStart v k + zzA ^ k / v)) / 2
              have hlt1 : t_n + prev / v < min c (zzRoundStart v k + zzA ^ k / v) := by
                refine lt_min hc_gt ?_
                have hprev_lt : prev < zzA ^ k := by
                  dsimp only [prev]; split_ifs
                  · exact pow_pos zzA_pos k
                  · exact pow_lt_pow_right₀ zzA_gt_one (by omega)
                dsimp only [t_n]; linarith [div_lt_div_of_pos_right hprev_lt hv]
              have hm_gt : t_n + prev / v < m₀ := by dsimp only [m₀]; linarith
              have hm_lt_min : m₀ < min c (zzRoundStart v k + zzA ^ k / v) := by
                dsimp only [m₀]; linarith
              have hm_in : m₀ ∈ Set.Ioo a c :=
                ⟨lt_of_le_of_lt (han.trans (by linarith [div_nonneg hprev_nn hv.le])) hm_gt,
                 lt_of_lt_of_le hm_lt_min (min_le_left _ _)⟩
              have hm_le_mid : m₀ ≤ zzRoundStart v k + zzA ^ k / v :=
                (hm_lt_min.le).trans (min_le_right _ _)
              have hm_ge_tn : t_n ≤ m₀ := by linarith [div_nonneg hprev_nn hv.le]
              have hm_le_end : m₀ ≤ zzRoundStart v (k + 1) := hm_le_mid.trans hmid_lt.le
              refine hno m₀ hm_in ?_
              rw [zzRobotDist_on_round hv hk ⟨hm_ge_tn, hm_le_end⟩,
                zzBombDist_on_round hv hk ⟨hm_ge_tn, hm_le_end⟩]
              dsimp only
              simp only [hm_le_mid, ↓reduceIte]
              have hge_prev : (if k = 1 then (0 : ℝ) else zzA ^ (k - 1)) ≤
                  v * (m₀ - zzRoundStart v k) := by
                have hsub : prev / v < m₀ - zzRoundStart v k := by
                  dsimp only [t_n] at hm_gt; linarith
                have hmul := mul_lt_mul_of_pos_left hsub hv
                rw [mul_div_cancel₀ _ hv.ne'] at hmul
                exact hmul.le
              exact (max_eq_right hge_prev).symm
            rw [zzBombDist_on_round hv hk ⟨le_rfl, (zzRoundStart_strictMono hv).monotone
                (Nat.le_succ k)⟩,
              zzBombDist_on_round hv hk ⟨hnc, hc.2⟩]
            dsimp only
            have htn_le : zzRoundStart v k ≤ zzRoundStart v k + zzA ^ k / v := by
              linarith [div_pos (pow_pos zzA_pos k) hv]
            have hc_le : c ≤ zzRoundStart v k + zzA ^ k / v := hno_past.trans hpick_le
            have hvc_le : v * (c - zzRoundStart v k) ≤
                (if k = 1 then (0 : ℝ) else zzA ^ (k - 1)) := by
              have hsub : c - zzRoundStart v k ≤ prev / v := by
                dsimp only [t_n] at hno_past; linarith
              have hmul := mul_le_mul_of_nonneg_left hsub hv.le
              rwa [mul_div_cancel₀ _ hv.ne'] at hmul
            have hprev_nn' : (0 : ℝ) ≤ (if k = 1 then (0 : ℝ) else zzA ^ (k - 1)) := hprev_nn
            simp only [htn_le, hc_le, sub_self, mul_zero, ↓reduceIte,
              max_eq_left hprev_nn', max_eq_left hvc_le]
        exact h1.trans h2
      · cases n with
        | zero =>
          rw [zzRoundStart_one] at hc
          rw [zzBombDist_of_le (hac.trans hc.2), zzBombDist_of_le hc.2]
        | succ m =>
          set k := m + 1
          have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le m)
          have hmid_lt : zzRoundStart v k + zzA ^ k / v < zzRoundStart v (k + 1) :=
            zzRoundStart_mid_lt hv k
          let prev := if k = 1 then (0 : ℝ) else zzA ^ (k - 1)
          have hprev_le : (if k = 1 then (0 : ℝ) else zzA ^ (k - 1)) ≤ zzA ^ k := by
            split_ifs
            · exact (pow_pos zzA_pos k).le
            · exact pow_le_pow_right₀ zzA_gt_one.le (Nat.sub_le k 1)
          have hprev_lt : prev < zzA ^ k := by
            dsimp only [prev]; split_ifs
            · exact pow_pos zzA_pos k
            · exact pow_lt_pow_right₀ zzA_gt_one (by omega)
          have hpick_lt : t_n + prev / v < zzRoundStart v k + zzA ^ k / v := by
            dsimp only [t_n]; linarith [div_lt_div_of_pos_right hprev_lt hv]
          rcases le_or_gt c (t_n + prev / v) with hle1 | hgt1
          · rw [zzBombDist_on_round hv hk ⟨hna, hac.trans hc.2⟩,
              zzBombDist_on_round hv hk ⟨hnc, hc.2⟩]
            dsimp only
            have ha_le : a ≤ zzRoundStart v k + zzA ^ k / v := (hac.trans hle1).trans hpick_lt.le
            have hc_le : c ≤ zzRoundStart v k + zzA ^ k / v := hle1.trans hpick_lt.le
            have hva : v * (a - zzRoundStart v k) ≤ (if k = 1 then (0 : ℝ) else zzA ^ (k - 1)) := by
              have h1 : a - zzRoundStart v k ≤ prev / v := by
                dsimp only [t_n] at hle1; linarith
              have h2 := mul_le_mul_of_nonneg_left h1 hv.le
              rwa [mul_div_cancel₀ _ hv.ne'] at h2
            have hvc : v * (c - zzRoundStart v k) ≤ (if k = 1 then (0 : ℝ) else zzA ^ (k - 1)) := by
              have h1 : c - zzRoundStart v k ≤ prev / v := by
                dsimp only [t_n] at hle1; linarith
              have h2 := mul_le_mul_of_nonneg_left h1 hv.le
              rwa [mul_div_cancel₀ _ hv.ne'] at h2
            simp only [ha_le, hc_le, ↓reduceIte, max_eq_left hva, max_eq_left hvc]
          · rcases le_or_gt (zzRoundStart v k + zzA ^ k / v) a with hge2 | hlt2
            · have heq : ∀ x ∈ Set.Icc (zzRoundStart v k + zzA ^ k / v) (zzRoundStart v (k + 1)),
                  zzBombDist v x = zzA ^ k := by
                intro x hx
                have hxk : zzRoundStart v k ≤ x := by
                  have hpos := div_pos (pow_pos zzA_pos k) hv; linarith [hx.1]
                rw [zzBombDist_on_round hv hk ⟨hxk, hx.2⟩]
                dsimp only
                by_cases hm : x ≤ zzRoundStart v k + zzA ^ k / v
                · simp only [hm, ↓reduceIte]
                  rw [le_antisymm hm hx.1]
                  have hmid_eq : v * (zzRoundStart v k + zzA ^ k / v - zzRoundStart v k) =
                      zzA ^ k := by have hv' : v ≠ 0 := hv.ne'; field_simp; ring
                  rw [hmid_eq]; exact max_eq_right hprev_le
                · simp only [hm, ↓reduceIte]
              rw [heq a ⟨hge2, hac.trans hc.2⟩, heq c ⟨hge2.trans hac, hc.2⟩]
            · rcases eq_or_lt_of_le hac with rfl | hlt
              · rfl
              · exfalso
                let lo := max a (t_n + prev / v)
                let hi := min c (zzRoundStart v k + zzA ^ k / v)
                have hlohi : lo < hi := by
                  dsimp only [lo, hi]
                  exact max_lt (lt_min hlt hlt2) (lt_min hgt1 hpick_lt)
                let m₀ := (lo + hi) / 2
                have hm_gt_lo : lo < m₀ := by dsimp only [m₀]; linarith
                have hm_lt_hi : m₀ < hi := by dsimp only [m₀]; linarith
                have hm_in : m₀ ∈ Set.Ioo a c :=
                  ⟨lt_of_le_of_lt (le_max_left _ _) hm_gt_lo,
                   lt_of_lt_of_le hm_lt_hi (min_le_left _ _)⟩
                have hm_ge_tn : t_n ≤ m₀ := hna.trans hm_in.1.le
                have hm_le_mid : m₀ ≤ zzRoundStart v k + zzA ^ k / v :=
                  hm_lt_hi.le.trans (min_le_right _ _)
                have hm_le_end : m₀ ≤ zzRoundStart v (k + 1) := hm_le_mid.trans hmid_lt.le
                refine hno m₀ hm_in ?_
                rw [zzRobotDist_on_round hv hk ⟨hm_ge_tn, hm_le_end⟩,
                  zzBombDist_on_round hv hk ⟨hm_ge_tn, hm_le_end⟩]
                dsimp only
                simp only [hm_le_mid, ↓reduceIte]
                have hge_prev : (if k = 1 then (0 : ℝ) else zzA ^ (k - 1)) ≤
                    v * (m₀ - zzRoundStart v k) := by
                  have h1 : t_n + prev / v < m₀ := lt_of_le_of_lt (le_max_right _ _) hm_gt_lo
                  have h2 := mul_lt_mul_of_pos_left (show prev / v < m₀ - zzRoundStart v k by
                    dsimp only [t_n] at h1; linarith) hv
                  rw [mul_div_cancel₀ _ hv.ne'] at h2; exact h2.le
                exact (max_eq_right hge_prev).symm

/-- Whenever `zzRobotDist v m ≠ zzBombDist v m` throughout `(a, c)`, the bomb is stationary on
`[a, c]`. -/
public lemma zzBombDist_const_of_no_robot {v a c : ℝ} (hv : 0 < v) (ha : 0 ≤ a) (hac : a ≤ c)
    (hno : ∀ m ∈ Set.Ioo a c, zzRobotDist v m ≠ zzBombDist v m) :
    zzBombDist v a = zzBombDist v c := by
  obtain ⟨N, hN⟩ := exists_zzRoundStart_ge hv c
  exact zzBombDist_const_of_no_robot_upto hv N a c ⟨ha, hac.trans hN⟩ ⟨ha.trans hac, hN⟩ hac hno

end Papers.arxiv_2210_04080
end
