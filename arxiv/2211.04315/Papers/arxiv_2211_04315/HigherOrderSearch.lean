module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jan Buzek, Junaid Hasan, Jason Liu, Michael Naehrig, and Anthony Vigil, "Finding twin smooth
integers by solving Pell equations", arXiv:2211.04315 (v1), https://arxiv.org/abs/2211.04315.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2211_04315.RosenContinuedFractions
public import Papers.arxiv_2211_04315.PellPolynomials
public import Papers.arxiv_2211_04315.TwinPellCharacterization

/-!
# Higher-Order Twin-Smooth Search (Algorithm 1) and Convergent Bridge

This module formalizes executable evaluation and search for higher-order twin `B`-smooth integers
(Algorithm 1), size bounds on `m_n`, soundness and completeness proofs, kernel verification checks,
and the lower-order continued-fraction convergent bridge from Subsections 3.1–3.2 of Jan Buzek,
Junaid Hasan, Jason Liu, Michael Naehrig, and Anthony Vigil, *"Finding twin smooth integers by
solving Pell equations"*, `arXiv:2211.04315v1`.

## Main declarations

* `Papers.arxiv_2211_04315.pellEvalPair`, `Papers.arxiv_2211_04315.nthLucasAt`,
  `Papers.arxiv_2211_04315.nthTwinCand`: computable evaluators for `p_n(x)`, `|u_n(2w + 1)|`,
  and `(|p_n(2w + 1)| - 1) / 2`.
* `Papers.arxiv_2211_04315.isSmoothNatBool`, `Papers.arxiv_2211_04315.isTwinSmoothBool`, and
  `Papers.arxiv_2211_04315.searchHigherOrderTwinSmooths`: executable search algorithm iterating
  `s ≤ n ≤ (B + 1) / 2` and `1 ≤ w < 2 ^ T` (`T = ⌈(M + 2) / n⌉ - 2`).
* `Papers.arxiv_2211_04315.nthSolution_size_bounds`: size bounds
  `w * v_n(w) ≤ m_n < (w + 1) * v_n(w)` and `4 ^ (n - 1) * w ^ n < m_n` (`n ≥ 2, w ≥ 1`).
* `Papers.arxiv_2211_04315.mem_searchHigherOrderTwinSmooths_sound` and
  `Papers.arxiv_2211_04315.mem_searchHigherOrderTwinSmooths_complete`: soundness and
  completeness of Algorithm 1.
* `Papers.arxiv_2211_04315.searchHigherOrderTwinSmooths_two_seven_ten`,
  `Papers.arxiv_2211_04315.searchHigherOrderTwinSmooths_two_seventeen_ten_mem`, and
  `Papers.arxiv_2211_04315.algorithm1_printed_bound_counterexample`: kernel verification checks
  and counterexample for the threshold `T = ⌈M / n⌉ - 2` and loop bound `w ≤ T`.
* `Papers.arxiv_2211_04315.exists_cfConvergent_twinSmooth_fundSol`: lower-order continued
  fraction bridge connecting `Δ ∈ pellDeltaFinset B` to convergents of `√(2 * Δ)`.

## Source correspondence

Corresponds to `pell-twins.tex` (`arXiv:2211.04315v1`):
* Lemma `\label{lemma:nth_solution_size}` (lines 379–388): `nthSolution_size_bounds`.
* Algorithm 1 (`\label{algorithm}`, lines 417–432) and Table `\label{tbl:m1bounds}` (lines
  393–406): `nthLucasAt`, `nthTwinCand`, `isSmoothNatBool`, `isTwinSmoothBool`,
  `searchHigherOrderTwinSmooths`, `mem_searchHigherOrderTwinSmooths_sound`,
  `mem_searchHigherOrderTwinSmooths_complete`, `algorithm1_printed_bound_counterexample`.
* Subsection 3.2 (lines 460–467): `exists_cfConvergent_twinSmooth_fundSol`.

## Formalization Notes

* In `arXiv:2211.04315v1` Algorithm 1 (lines 421–422), the threshold is printed as
  `T = ⌈M / n⌉ - 2` with loop bound `w ≤ T`, whereas Table 1 (line 400, for `M = 256`) and line
  441 use `T = ⌈(M + 2) / n⌉ - 2` and `1 ≤ w < 2 ^ T` (`algorithm1_printed_bound_counterexample`).
-/

public section

namespace Papers.arxiv_2211_04315

open Polynomial

/-- Evaluates `(p_n(x), u_n(x))` on `ℤ` in `O(n)` steps via structural recursion. -/
def pellEvalPair (x : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let (p, u) := pellEvalPair x n
    (x * p + (x ^ 2 - 1) * u, p + x * u)

/-- Definitional equation for `pellEvalPair` at `0`. -/
@[simp]
theorem pellEvalPair_zero (x : ℤ) : pellEvalPair x 0 = (1, 0) := by
  rfl

/-- Definitional equation for `pellEvalPair` at `n + 1`. -/
@[simp]
theorem pellEvalPair_succ (x : ℤ) (n : ℕ) :
    pellEvalPair x (n + 1) =
      (x * (pellEvalPair x n).1 + (x ^ 2 - 1) * (pellEvalPair x n).2,
        (pellEvalPair x n).1 + x * (pellEvalPair x n).2) := by
  rfl

private theorem pellEvalPair_eq (x : ℤ) (n : ℕ) :
    (pellEvalPair x n).1 = (pellPolyP n).eval x ∧
      (pellEvalPair x n).2 = (pellPolyU n).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    have hp : (pellEvalPair x (k + 2)).1 =
        2 * x * (pellEvalPair x (k + 1)).1 - (pellEvalPair x k).1 := by
      simp only [pellEvalPair_succ]
      ring
    have hu : (pellEvalPair x (k + 2)).2 =
        2 * x * (pellEvalPair x (k + 1)).2 - (pellEvalPair x k).2 := by
      simp only [pellEvalPair_succ]
      ring
    refine ⟨?_, ?_⟩
    · rw [hp, ih0.1, ih1.1, pellPolyP_add_two]
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
    · rw [hu, ih0.2, ih1.2, pellPolyU_add_two]
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X]

private theorem pellEvalPair_pell_eq (x : ℤ) (n : ℕ) :
    (pellEvalPair x n).1 ^ 2 - (x ^ 2 - 1) * (pellEvalPair x n).2 ^ 2 = 1 := by
  induction n with
  | zero => simp [pellEvalPair]
  | succ k ih =>
    simp only [pellEvalPair]
    linear_combination ih

private theorem pellEvalPair_pos_of_three_le {x : ℤ} (hx : 3 ≤ x) (n : ℕ) :
    1 ≤ (pellEvalPair x n).1 ∧ 0 ≤ (pellEvalPair x n).2 ∧
      (pellEvalPair x n).2 ≤ (pellEvalPair x (n + 1)).2 ∧
      (1 ≤ n → 1 ≤ (pellEvalPair x n).2 ∧ 3 ≤ (pellEvalPair x n).1) := by
  induction n with
  | zero =>
    refine ⟨by norm_num [pellEvalPair], by norm_num [pellEvalPair], ?_, fun h ↦ by omega⟩
    simp [pellEvalPair]
  | succ k ih =>
    rcases ih with ⟨hp_ge, hu_nn, hu_le, _⟩
    have hx2 : 8 ≤ x ^ 2 - 1 := by nlinarith
    have hp1 : 3 ≤ (pellEvalPair x (k + 1)).1 := by
      change 3 ≤ x * (pellEvalPair x k).1 + (x ^ 2 - 1) * (pellEvalPair x k).2
      nlinarith
    have hu1 : 1 ≤ (pellEvalPair x (k + 1)).2 := by
      change 1 ≤ (pellEvalPair x k).1 + x * (pellEvalPair x k).2
      nlinarith
    have hu2 : (pellEvalPair x (k + 1)).2 ≤ (pellEvalPair x (k + 2)).2 := by
      change (pellEvalPair x (k + 1)).2 ≤
        (pellEvalPair x (k + 1)).1 + x * (pellEvalPair x (k + 1)).2
      nlinarith
    exact ⟨by omega, by omega, hu2, fun _ ↦ ⟨hu1, hp1⟩⟩

private theorem pellEvalPair_odd_of_odd {x : ℤ} (hx : Odd x) (n : ℕ) :
    Odd (pellEvalPair x n).1 := by
  have hpell := pellEvalPair_pell_eq x n
  rcases hx with ⟨k, rfl⟩
  have hsq : (pellEvalPair (2 * k + 1) n).1 ^ 2 =
      1 + 2 * (2 * k * (k + 1) * (pellEvalPair (2 * k + 1) n).2 ^ 2) := by
    linear_combination hpell
  rcases Int.even_or_odd (pellEvalPair (2 * k + 1) n).1 with ⟨m, hm⟩ | hodd
  · exfalso
    rw [hm] at hsq
    have h2 : (2 : ℤ) ∣ 1 :=
      ⟨2 * m ^ 2 - 2 * k * (k + 1) * (pellEvalPair (2 * k + 1) n).2 ^ 2,
        by linear_combination -hsq⟩
    omega
  · exact hodd

/-- Computable evaluator for `|u_n(2 * w + 1)|`, the absolute value of the `n`-th Lucas factor
evaluated at `2 * w + 1`. -/
def nthLucasAt (n w : ℕ) : ℕ :=
  (pellEvalPair (2 * (w : ℤ) + 1) n).2.natAbs

/-- Definitional equation for `nthLucasAt`. -/
theorem nthLucasAt_def (n w : ℕ) :
    nthLucasAt n w = (pellEvalPair (2 * (w : ℤ) + 1) n).2.natAbs := by
  rfl

/-- Evaluation of `nthLucasAt` in terms of `pellPolyU`. -/
@[simp, grind =]
theorem nthLucasAt_eq_eval (n w : ℕ) :
    nthLucasAt n w = ((pellPolyU n).eval (2 * (w : ℤ) + 1)).natAbs := by
  rw [nthLucasAt_def, (pellEvalPair_eq (2 * (w : ℤ) + 1) n).2]

/-- Computable evaluator for the `n`-th twin-smooth candidate `(|p_n(2 * w + 1)| - 1) / 2`. -/
def nthTwinCand (n w : ℕ) : ℕ :=
  ((pellEvalPair (2 * (w : ℤ) + 1) n).1.natAbs - 1) / 2

/-- Definitional equation for `nthTwinCand`. -/
theorem nthTwinCand_def (n w : ℕ) :
    nthTwinCand n w = ((pellEvalPair (2 * (w : ℤ) + 1) n).1.natAbs - 1) / 2 := by
  rfl

/-- Evaluation of `nthTwinCand` in terms of `pellPolyP`. -/
@[simp, grind =]
theorem nthTwinCand_eq_eval (n w : ℕ) :
    nthTwinCand n w = (((pellPolyP n).eval (2 * (w : ℤ) + 1)).natAbs - 1) / 2 := by
  rw [nthTwinCand_def, (pellEvalPair_eq (2 * (w : ℤ) + 1) n).1]

/-- Repeatedly divides `m` by `d` up to `fuel` steps while `d ∣ m`. -/
def stripDivisor (d : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | fuel + 1, m => if m % d == 0 then stripDivisor d fuel (m / d) else m

/-- Strips all divisors `2 ≤ d ≤ B` from `m` via structural recursion on `B`. -/
def stripUpTo : ℕ → ℕ → ℕ
  | 0, m => m
  | 1, m => m
  | d + 2, m => if m == 1 then 1 else stripUpTo (d + 1) (stripDivisor (d + 2) m m)

private theorem stripDivisor_dvd (d fuel m : ℕ) : stripDivisor d fuel m ∣ m := by
  induction fuel generalizing m with
  | zero => exact dvd_rfl
  | succ k ih =>
    rw [stripDivisor]
    split_ifs with h
    · have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
      exact (ih (m / d)).trans (Nat.div_dvd_of_dvd hdvd)
    · exact dvd_rfl

private theorem stripDivisor_pos {d : ℕ} (hd : 0 < d) (fuel : ℕ) {m : ℕ} (hm : 0 < m) :
    0 < stripDivisor d fuel m := by
  induction fuel generalizing m with
  | zero => exact hm
  | succ k ih =>
    rw [stripDivisor]
    split_ifs with h
    · have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
      exact ih (Nat.div_pos (Nat.le_of_dvd hm hdvd) hd)
    · exact hm

private theorem not_dvd_stripDivisor {d : ℕ} (hd : 2 ≤ d) (fuel : ℕ) {m : ℕ}
    (hm0 : 0 < m) (hmf : m ≤ fuel) : ¬ d ∣ stripDivisor d fuel m := by
  induction fuel generalizing m with
  | zero => omega
  | succ k ih =>
    rw [stripDivisor]
    split_ifs with h
    · have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
      have hpos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm0 hdvd) (by omega)
      have hlt : m / d < m := Nat.div_lt_self hm0 (by omega)
      exact ih hpos (by omega)
    · exact fun hdvd ↦ h (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd))

private theorem prime_dvd_stripDivisor_iff {d p : ℕ} (hp : p.Prime) (hdp : d < p)
    (hd : 0 < d) (fuel m : ℕ) : p ∣ stripDivisor d fuel m ↔ p ∣ m := by
  induction fuel generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [stripDivisor]
    split_ifs with h
    · have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
      rw [ih (m / d)]
      refine ⟨fun hpm ↦ hpm.trans (Nat.div_dvd_of_dvd hdvd), fun hpm ↦ ?_⟩
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdvd
      rcases hp.dvd_mul.mp (hmul ▸ hpm) with hpd | hpdiv
      · have := Nat.le_of_dvd hd hpd
        omega
      · exact hpdiv
    · rfl

private theorem stripUpTo_dvd (B m : ℕ) : stripUpTo B m ∣ m := by
  induction B generalizing m with
  | zero => exact dvd_rfl
  | succ k ih =>
    cases k with
    | zero => exact dvd_rfl
    | succ d =>
      rw [stripUpTo]
      split_ifs with hm1
      · rw [beq_iff_eq.mp hm1]
      · exact (ih _).trans (stripDivisor_dvd (d + 2) m m)

private theorem stripUpTo_pos (B : ℕ) {m : ℕ} (hm : 0 < m) : 0 < stripUpTo B m := by
  induction B generalizing m with
  | zero => exact hm
  | succ k ih =>
    cases k with
    | zero => exact hm
    | succ d =>
      rw [stripUpTo]
      split_ifs
      · exact Nat.zero_lt_one
      · exact ih (stripDivisor_pos (by omega) m hm)

private theorem not_dvd_stripUpTo {B d m : ℕ} (hd2 : 2 ≤ d) (hdB : d ≤ B) (hm : 0 < m) :
    ¬ d ∣ stripUpTo B m := by
  induction B generalizing m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ j =>
      rw [stripUpTo]
      split_ifs
      · intro hd1
        have := Nat.le_of_dvd Nat.zero_lt_one hd1
        omega
      · have hm' : 0 < stripDivisor (j + 2) m m := stripDivisor_pos (by omega) m hm
        rcases eq_or_lt_of_le hdB with rfl | hlt
        · have h1 := not_dvd_stripDivisor hd2 m hm le_rfl
          exact fun hdvd ↦ h1 (hdvd.trans (stripUpTo_dvd (j + 1) _))
        · exact ih (by omega) hm'

private theorem prime_dvd_stripUpTo_iff {B p : ℕ} (hp : p.Prime) (hBp : B < p) (m : ℕ) :
    p ∣ stripUpTo B m ↔ p ∣ m := by
  induction B generalizing m with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ j =>
      rw [stripUpTo]
      split_ifs with hm1
      · rw [beq_iff_eq.mp hm1]
      · rw [ih (by omega), prime_dvd_stripDivisor_iff hp (by omega) (by omega)]

/-- Computable Boolean check for `B`-smoothness of a natural number `m`. -/
def isSmoothNatBool (B m : ℕ) : Bool :=
  m != 0 && stripUpTo B m == 1

/-- Definitional equation for `isSmoothNatBool`. -/
theorem isSmoothNatBool_def (B m : ℕ) :
    isSmoothNatBool B m = (m != 0 && stripUpTo B m == 1) := by
  rfl

/-- Equivalence between `isSmoothNatBool B m = true` and `IsSmoothNat B m`. -/
@[simp, grind =]
theorem isSmoothNatBool_eq_true_iff {B m : ℕ} :
    isSmoothNatBool B m = true ↔ IsSmoothNat B m := by
  rw [isSmoothNat_iff_pos_and_prime_le, isSmoothNatBool_def, Bool.and_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq, Nat.pos_iff_ne_zero]
  refine and_congr_right fun hm0 ↦ ?_
  have hm : 0 < m := Nat.pos_of_ne_zero hm0
  constructor
  · intro h1 p hp hpm
    by_contra! hBp
    have hp_strip : p ∣ stripUpTo B m := (prime_dvd_stripUpTo_iff hp hBp m).mpr hpm
    rw [h1] at hp_strip
    exact hp.ne_one (Nat.dvd_one.mp hp_strip)
  · intro hsmooth
    by_contra! hne1
    have hpos : 0 < stripUpTo B m := stripUpTo_pos B hm
    obtain ⟨p, hp, hp_strip⟩ := Nat.exists_prime_and_dvd hne1
    have hpm : p ∣ m := hp_strip.trans (stripUpTo_dvd B m)
    have hpB : p ≤ B := hsmooth p hp hpm
    exact not_dvd_stripUpTo hp.two_le hpB hm hp_strip

/-- Computable Boolean check for twin `B`-smoothness of `(m, m + 1)`. -/
def isTwinSmoothBool (B m : ℕ) : Bool :=
  isSmoothNatBool B m && isSmoothNatBool B (m + 1)

/-- Definitional equation for `isTwinSmoothBool`. -/
theorem isTwinSmoothBool_def (B m : ℕ) :
    isTwinSmoothBool B m = (isSmoothNatBool B m && isSmoothNatBool B (m + 1)) := by
  rfl

/-- Equivalence between `isTwinSmoothBool B m = true` and `IsTwinSmooth B m`. -/
@[simp, grind =]
theorem isTwinSmoothBool_eq_true_iff {B m : ℕ} :
    isTwinSmoothBool B m = true ↔ IsTwinSmooth B m := by
  rw [isTwinSmooth_iff_and, isTwinSmoothBool_def, Bool.and_eq_true,
    isSmoothNatBool_eq_true_iff, isSmoothNatBool_eq_true_iff]

/-- Executable higher-order search for twin `B`-smooth pairs of size at most `M` bits,
iterating `n ∈ [s, (B + 1) / 2]` and `1 ≤ w < 2 ^ T` with `T = (M + 2 + n - 1) / n - 2`. -/
def searchHigherOrderTwinSmooths (s B M : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc s ((B + 1) / 2)).biUnion fun n ↦
    let T := (M + 2 + n - 1) / n - 2
    ((Finset.Ico 1 (2 ^ T)).filter (fun w ↦
      isTwinSmoothBool B w && isSmoothNatBool B (nthLucasAt n w))).image
      (fun w ↦ (nthTwinCand n w, nthTwinCand n w + 1))

/-- Definitional equation for `searchHigherOrderTwinSmooths`. -/
theorem searchHigherOrderTwinSmooths_def (s B M : ℕ) :
    searchHigherOrderTwinSmooths s B M =
      (Finset.Icc s ((B + 1) / 2)).biUnion fun n ↦
        let T := (M + 2 + n - 1) / n - 2
        ((Finset.Ico 1 (2 ^ T)).filter (fun w ↦
          isTwinSmoothBool B w && isSmoothNatBool B (nthLucasAt n w))).image
          (fun w ↦ (nthTwinCand n w, nthTwinCand n w + 1)) := by
  rfl

/-- Membership characterization of `searchHigherOrderTwinSmooths`. -/
theorem mem_searchHigherOrderTwinSmooths {s B M : ℕ} {p : ℕ × ℕ} :
    p ∈ searchHigherOrderTwinSmooths s B M ↔
      ∃ n ∈ Finset.Icc s ((B + 1) / 2),
        ∃ w ∈ Finset.Ico 1 (2 ^ ((M + 2 + n - 1) / n - 2)),
          IsTwinSmooth B w ∧ IsSmoothNat B (nthLucasAt n w) ∧
            p = (nthTwinCand n w, nthTwinCand n w + 1) := by
  rw [searchHigherOrderTwinSmooths_def, Finset.mem_biUnion]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  rw [Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [Finset.mem_filter, Bool.and_eq_true, isTwinSmoothBool_eq_true_iff,
      isSmoothNatBool_eq_true_iff] at hw
    exact ⟨w, hw.1, hw.2.1, hw.2.2, rfl⟩
  · rintro ⟨w, hw, htw, hlu, rfl⟩
    refine ⟨w, Finset.mem_filter.mpr ⟨hw, ?_⟩, rfl⟩
    rw [Bool.and_eq_true, isTwinSmoothBool_eq_true_iff, isSmoothNatBool_eq_true_iff]
    exact ⟨htw, hlu⟩

private theorem pellEvalPair_two_mul_add_one_eq {n w : ℕ} (hw : 1 ≤ w) (hn : 1 ≤ n) :
    (pellEvalPair (2 * (w : ℤ) + 1) n).1 = 2 * (nthTwinCand n w : ℤ) + 1 ∧
      (pellEvalPair (2 * (w : ℤ) + 1) n).2 = (nthLucasAt n w : ℤ) ∧
      nthTwinCand n w * (nthTwinCand n w + 1) = w * (w + 1) * nthLucasAt n w ^ 2 := by
  set x : ℤ := 2 * (w : ℤ) + 1
  have hx3 : 3 ≤ x := by omega
  obtain ⟨_, hu_nn, _, hge⟩ := pellEvalPair_pos_of_three_le hx3 n
  obtain ⟨hu1, hp3⟩ := hge hn
  have hp_odd : Odd (pellEvalPair x n).1 := pellEvalPair_odd_of_odd ⟨(w : ℤ), by omega⟩ n
  have hp_nat : ((pellEvalPair x n).1.natAbs : ℤ) = (pellEvalPair x n).1 :=
    Int.natAbs_of_nonneg (by omega)
  have hu_nat : ((pellEvalPair x n).2.natAbs : ℤ) = (pellEvalPair x n).2 :=
    Int.natAbs_of_nonneg hu_nn
  have hm_eq : (pellEvalPair x n).1 = 2 * (nthTwinCand n w : ℤ) + 1 := by
    rw [nthTwinCand_def]
    rcases hp_odd with ⟨k, hk⟩
    have hk1 : 1 ≤ k := by omega
    have habs : (pellEvalPair x n).1.natAbs = 2 * k.natAbs + 1 := by omega
    rw [habs]
    omega
  have hu_eq : (pellEvalPair x n).2 = (nthLucasAt n w : ℤ) := by
    rw [nthLucasAt_def, hu_nat]
  have hpell := pellEvalPair_pell_eq x n
  rw [hm_eq, hu_eq] at hpell
  have hmul_z : 4 * ((nthTwinCand n w : ℤ) * ((nthTwinCand n w : ℤ) + 1)) =
      4 * ((w : ℤ) * ((w : ℤ) + 1) * (nthLucasAt n w : ℤ) ^ 2) := by
    have hx_sub : x ^ 2 - 1 = 4 * ((w : ℤ) * ((w : ℤ) + 1)) := by dsimp [x]; ring
    rw [hx_sub] at hpell
    linear_combination hpell
  have hmul : nthTwinCand n w * (nthTwinCand n w + 1) = w * (w + 1) * nthLucasAt n w ^ 2 :=
    Int.ofNat.inj (mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) hmul_z)
  exact ⟨hm_eq, hu_eq, hmul⟩

private theorem four_pow_mul_pow_lt_nthLucasAt {n w : ℕ} (hw : 1 ≤ w) (hn : 2 ≤ n) :
    4 ^ (n - 1) * w ^ (n - 1) < nthLucasAt n w := by
  set x : ℤ := 2 * (w : ℤ) + 1
  have hx3 : 3 ≤ x := by omega
  have hbound_z : ∀ k : ℕ, 2 ≤ k →
      (4 : ℤ) ^ (k - 1) * (w : ℤ) ^ (k - 1) < (pellEvalPair x k).2 := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 1 with rfl | hm1
      · have h2 : (pellEvalPair x 2).2 = 4 * (w : ℤ) + 2 := by
          simp only [pellEvalPair, x]
          ring
        rw [h2]
        simp only [Nat.add_sub_cancel, pow_one]
        omega
      · have hm2 : 2 ≤ m := by omega
        have ihm := ih hm2
        have hstep : (pellEvalPair x (m + 1)).2 =
            2 * x * (pellEvalPair x m).2 - (pellEvalPair x (m - 1)).2 := by
          obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
          simp only [Nat.add_sub_cancel, pellEvalPair]
          ring
        obtain ⟨_, _, hu_le, _⟩ := pellEvalPair_pos_of_three_le hx3 (m - 1)
        have hu_le' : (pellEvalPair x (m - 1)).2 ≤ (pellEvalPair x m).2 := by
          rwa [Nat.sub_add_cancel (by omega)] at hu_le
        have hx_split : 2 * x = 4 * (w : ℤ) + 2 := by dsimp [x]; ring
        have hpow_eq : (4 : ℤ) ^ m * (w : ℤ) ^ m =
            (4 * (w : ℤ)) * ((4 : ℤ) ^ (m - 1) * (w : ℤ) ^ (m - 1)) := by
          have hm_sub : m = (m - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
          conv_lhs => rw [hm_sub, pow_succ', pow_succ']
          ring
        have hw_pos : (0 : ℤ) < 4 * (w : ℤ) := by omega
        have hmul_lt : (4 * (w : ℤ)) * ((4 : ℤ) ^ (m - 1) * (w : ℤ) ^ (m - 1)) <
            (4 * (w : ℤ)) * (pellEvalPair x m).2 :=
          mul_lt_mul_of_pos_left ihm hw_pos
        rw [Nat.add_sub_cancel, hpow_eq, hstep, hx_split]
        linarith
  have hz := hbound_z n hn
  have hu_eq := (pellEvalPair_two_mul_add_one_eq hw (by omega : 1 ≤ n)).2.1
  rw [hu_eq] at hz
  exact_mod_cast hz

/-- Size bounds for the `n`-th twin-smooth candidate `m_n = nthTwinCand n w`: for `1 ≤ w` and
`1 ≤ n`, `w * v_n(w) ≤ m_n < (w + 1) * v_n(w)`, and for `2 ≤ n`, `4 ^ (n - 1) * w ^ n < m_n`. -/
theorem nthSolution_size_bounds {n w : ℕ} (hw : 1 ≤ w) (hn : 1 ≤ n) :
    w * nthLucasAt n w ≤ nthTwinCand n w ∧
      nthTwinCand n w < (w + 1) * nthLucasAt n w ∧
      (2 ≤ n → 4 ^ (n - 1) * w ^ n < nthTwinCand n w) := by
  set m := nthTwinCand n w
  set u := nthLucasAt n w
  have hu_pos : 1 ≤ u := by
    have hz := (pellEvalPair_pos_of_three_le (by omega : 3 ≤ 2 * (w : ℤ) + 1) n).2.2.2 hn
    have hu_eq := (pellEvalPair_two_mul_add_one_eq hw hn).2.1
    omega
  have hmul := (pellEvalPair_two_mul_add_one_eq hw hn).2.2
  have hlo : w * u ≤ m := by
    by_contra! hlt
    have h2 : m + 1 ≤ (w + 1) * u := by nlinarith
    have hprod : m * (m + 1) < (w * u) * ((w + 1) * u) :=
      Nat.mul_lt_mul_of_lt_of_le hlt h2 (by positivity)
    nlinarith
  have hhi : m < (w + 1) * u := by
    by_contra! hle
    have h1 : w * u < m := by nlinarith
    have h2 : (w + 1) * u ≤ m + 1 := by omega
    have hprod : (w * u) * ((w + 1) * u) < m * (m + 1) :=
      Nat.mul_lt_mul_of_lt_of_le h1 h2 (by positivity)
    nlinarith
  refine ⟨hlo, hhi, fun hn2 ↦ ?_⟩
  have hlt_u := four_pow_mul_pow_lt_nthLucasAt hw hn2
  have hpow : 4 ^ (n - 1) * w ^ n = w * (4 ^ (n - 1) * w ^ (n - 1)) := by
    have hn_sub : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    nth_rw 2 [hn_sub]
    rw [pow_succ]
    ring
  rw [hpow]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt_u hw) hlo

private theorem lt_two_pow_searchBound_of_four_pow_mul_pow_lt {M n w : ℕ}
    (hn : 2 ≤ n) (hw : 1 ≤ w) (hlt : 4 ^ (n - 1) * w ^ n < 2 ^ M) :
    w < 2 ^ ((M + 2 + n - 1) / n - 2) := by
  have hn_pos : 0 < n := by omega
  have h4 : 4 ^ (n - 1) = 2 ^ (2 * n - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, show 2 * (n - 1) = 2 * n - 2 by omega]
  have hw_pow : 1 ≤ w ^ n := Nat.one_le_pow n w hw
  have h2_lt : 2 ^ (2 * n - 2) < 2 ^ M := by
    calc 2 ^ (2 * n - 2) = 4 ^ (n - 1) * 1 := by rw [h4, mul_one]
      _ ≤ 4 ^ (n - 1) * w ^ n := Nat.mul_le_mul_left _ hw_pow
      _ < 2 ^ M := hlt
  have hexp_lt : 2 * n - 2 < M := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2_lt
  have h3n : 3 * n ≤ M + 2 + n - 1 := by omega
  have hq3 : 3 ≤ (M + 2 + n - 1) / n := (Nat.le_div_iff_mul_le hn_pos).mpr h3n
  set T : ℕ := (M + 2 + n - 1) / n - 2
  have hT2 : T + 2 = (M + 2 + n - 1) / n := by omega
  have hdiv_ge : M + 2 ≤ n * (T + 2) := by
    rw [hT2]
    have hmod := Nat.div_add_mod (M + 2 + n - 1) n
    have hrem : (M + 2 + n - 1) % n ≤ n - 1 :=
      Nat.le_pred_of_lt (Nat.mod_lt _ hn_pos)
    omega
  have hM_le : M ≤ (2 * n - 2) + n * T := by
    have h1 : M + 2 ≤ n * T + 2 * n := by
      calc M + 2 ≤ n * (T + 2) := hdiv_ge
        _ = n * T + 2 * n := by ring
    omega
  have hpow_le : 2 ^ M ≤ 4 ^ (n - 1) * (2 ^ T) ^ n := by
    calc 2 ^ M ≤ 2 ^ ((2 * n - 2) + n * T) :=
          Nat.pow_le_pow_right (by decide) hM_le
      _ = 2 ^ (2 * n - 2) * 2 ^ (T * n) := by rw [pow_add, mul_comm n T]
      _ = 4 ^ (n - 1) * (2 ^ T) ^ n := by rw [h4, pow_mul]
  have hwn_lt : w ^ n < (2 ^ T) ^ n :=
    Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hlt hpow_le)
  exact (Nat.pow_lt_pow_iff_left hn_pos.ne').mp hwn_lt

/-- Soundness of `searchHigherOrderTwinSmooths`: every pair `(m, m + 1)` returned by
`searchHigherOrderTwinSmooths s B M` is a genuine twin `B`-smooth pair (`IsTwinSmooth B m`) coming
from a `(k * n)`-th Pell solution of `x ^ 2 - 2 * Δ * y ^ 2 = 1` with `Δ ∈ pellDeltaFinset B`,
`1 ≤ k`, and `s ≤ n ≤ k * n ≤ (B + 1) / 2`. -/
theorem mem_searchHigherOrderTwinSmooths_sound {s B M : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ searchHigherOrderTwinSmooths s B M) :
    ∃ m : ℕ, p = (m, m + 1) ∧ IsTwinSmooth B m ∧
      ∃ (Δ : ℕ) (a₁ : Pell.Solution₁ (2 * (Δ : ℤ))) (n k : ℕ),
        Δ ∈ pellDeltaFinset B ∧ Pell.IsFundamental a₁ ∧ 1 ≤ k ∧
          s ≤ n ∧ k * n ≤ (B + 1) / 2 ∧
          (a₁ ^ (k * n)).x = 2 * (m : ℤ) + 1 ∧
          IsSmoothNat B (a₁ ^ (k * n)).y.natAbs := by
  rw [mem_searchHigherOrderTwinSmooths] at hp
  rcases hp with ⟨n, hn_icc, w, hw_ico, hw_twin, hu_sm, rfl⟩
  rw [Finset.mem_Icc] at hn_icc
  rw [Finset.mem_Ico] at hw_ico
  rcases hn_icc with ⟨hsn, hnB⟩
  rcases hw_ico with ⟨hw1, hwT⟩
  have h1_lt_pow : 1 < 2 ^ ((M + 2 + n - 1) / n - 2) := lt_of_le_of_lt hw1 hwT
  have hT_pos : 0 < (M + 2 + n - 1) / n - 2 := by
    by_contra! hT0
    have hT_eq : (M + 2 + n - 1) / n - 2 = 0 := by omega
    rw [hT_eq, pow_zero] at h1_lt_pow
    omega
  have hn1 : 1 ≤ n := by
    by_contra! hn0
    have hn_eq : n = 0 := by omega
    subst hn_eq
    simp at hT_pos
  set m := nthTwinCand n w
  have hpair := pellEvalPair_two_mul_add_one_eq hw1 hn1
  have hm_twin : IsTwinSmooth B m := by
    rw [isTwinSmooth_def, hpair.2.2]
    rw [isTwinSmooth_def] at hw_twin
    exact IsSmoothNat.mul hw_twin (hu_sm.pow 2)
  let t := (twinPellEquiv B).symm ⟨w, mem_twinSmoothSet.mpr hw_twin⟩
  have hx_symm : (t : ℕ × ℕ × ℕ).2.1 = 2 * w + 1 := by simp [t]
  rcases t with ⟨⟨Δ, x, y⟩, ht⟩
  dsimp at hx_symm
  rcases mem_pellTwinTripleSet.mp ht with ⟨hΔ, _, hy_sm, hpell⟩
  have hΔ_pos : 0 < Δ := isSmoothNat_pos (mem_pellDeltaFinset.mp hΔ).2.1
  have hnsq : ¬ IsSquare (2 * (Δ : ℤ)) := not_isSquare_two_mul_of_mem_pellDeltaFinset hΔ
  set a₁ := pellFundSol (2 * (Δ : ℤ)) (by positivity) hnsq
  have ha₁ : Pell.IsFundamental a₁ := pellFundSol_isFundamental (2 * (Δ : ℤ)) (by positivity) hnsq
  have hpell_w : (2 * (w : ℤ) + 1) ^ 2 - 2 * (Δ : ℤ) * (y : ℤ) ^ 2 = 1 := by
    rw [hx_symm] at hpell
    push_cast at hpell
    exact hpell
  let a : Pell.Solution₁ (2 * (Δ : ℤ)) := Pell.Solution₁.mk (2 * (w : ℤ) + 1) (y : ℤ) hpell_w
  have hy_pos : 0 < y := isSmoothNat_pos hy_sm
  obtain ⟨k, ⟨hk1, ha_eq⟩, _⟩ :=
    eq_pellNthSol_of_pos (by positivity) hnsq (by dsimp [a]; omega : 0 < a.x)
      (Int.natCast_pos.mpr hy_pos)
  rw [pellNthSol_def] at ha_eq
  have han_x : (a₁ ^ (k * n)).x = 2 * (m : ℤ) + 1 := by
    rw [pow_mul, ← ha_eq, ← pellNthSol_def, ← pellPolyP_eval_x a n]
    change (pellPolyP n).eval (2 * (w : ℤ) + 1) = 2 * (m : ℤ) + 1
    rw [← (pellEvalPair_eq (2 * (w : ℤ) + 1) n).1]
    exact hpair.1
  have han_y_eq : (a₁ ^ (k * n)).y = (y : ℤ) * (nthLucasAt n w : ℤ) := by
    rw [pow_mul, ← ha_eq, ← pellNthSol_def, pellNthSol_y_eq_mul_pellLucasU, ← pellPolyU_eval]
    change (y : ℤ) * (pellPolyU n).eval (2 * (w : ℤ) + 1) = (y : ℤ) * (nthLucasAt n w : ℤ)
    rw [← (pellEvalPair_eq (2 * (w : ℤ) + 1) n).2, hpair.2.1]
  have han_y_sm : IsSmoothNat B (a₁ ^ (k * n)).y.natAbs := by
    have habs : (a₁ ^ (k * n)).y.natAbs = y * nthLucasAt n w := by
      rw [han_y_eq, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    rw [habs]
    exact hy_sm.mul hu_sm
  have hkn_le : k * n ≤ (B + 1) / 2 :=
    pell_nth_sol_index_le_add_one_div_two ha₁ han_x hm_twin
  exact ⟨m, rfl, hm_twin, Δ, a₁, n, k, hΔ, ha₁, hk1, hsn, hkn_le, han_x, han_y_sm⟩

/-- Completeness of `searchHigherOrderTwinSmooths`: for `1 ≤ s`, if `(m, m + 1)` is a twin
`B`-smooth pair (`IsTwinSmooth B m`) with `m < 2 ^ M` corresponding to an `n`-th solution
(`s ≤ n`) of `x ^ 2 - 2 * Δ * y ^ 2 = 1`, then
`(m, m + 1) ∈ searchHigherOrderTwinSmooths s B M`. -/
theorem mem_searchHigherOrderTwinSmooths_complete {s B M Δ m n : ℕ}
    (hs : 1 ≤ s) (hsn : s ≤ n) (hm : IsTwinSmooth B m) (hmM : m < 2 ^ M)
    {a₁ : Pell.Solution₁ (2 * (Δ : ℤ))} (ha₁ : Pell.IsFundamental a₁)
    (hx : (a₁ ^ n).x = 2 * (m : ℤ) + 1) :
    (m, m + 1) ∈ searchHigherOrderTwinSmooths s B M := by
  have hx1_gt : 1 < a₁.x := ha₁.1
  have hx1_sq : a₁.x ^ 2 = 1 + 2 * ((Δ : ℤ) * a₁.y ^ 2) := by linear_combination a₁.prop
  have hx1_odd : Odd a₁.x := by
    rcases Int.even_or_odd a₁.x with ⟨k, hk⟩ | hodd
    · exfalso
      rw [hk] at hx1_sq
      have h2 : (2 : ℤ) ∣ 1 := ⟨2 * k ^ 2 - (Δ : ℤ) * a₁.y ^ 2, by linear_combination -hx1_sq⟩
      omega
    · exact hodd
  have hx1_3 : 3 ≤ a₁.x := by rcases hx1_odd with ⟨k, hk⟩; omega
  set w : ℕ := (a₁.x.natAbs - 1) / 2
  have hw1 : 1 ≤ w := by omega
  have hx1_eq : a₁.x = 2 * (w : ℤ) + 1 := by rcases hx1_odd with ⟨k, hk⟩; omega
  have hw_twin : IsTwinSmooth B w := isTwinSmooth_fundamental_of_nth_sol ha₁ hx hm
  have hn1 : 1 ≤ n := by omega
  have hnB : n ≤ (B + 1) / 2 := pell_nth_sol_index_le_add_one_div_two ha₁ hx hm
  have hmul := pell_nth_sol_mul_succ_eq a₁ n hx1_eq hx
  have hu_eq : (pellLucasU a₁.x n).natAbs = nthLucasAt n w := by
    rw [nthLucasAt_eq_eval, ← hx1_eq, pellPolyU_eval]
  have hu_dvd : nthLucasAt n w ∣ m * (m + 1) := by
    rw [← hu_eq]
    exact dvd_trans (dvd_pow_self _ two_ne_zero) ⟨w * (w + 1), by rw [hmul]; ring⟩
  have hu_sm : IsSmoothNat B (nthLucasAt n w) := hm.of_dvd hu_dvd
  have hm_eq : nthTwinCand n w = m := by
    rw [nthTwinCand_eq_eval, ← hx1_eq, pellPolyP_eval_x a₁ n, pellNthSol_def, hx]
    omega
  have hwT : w < 2 ^ ((M + 2 + n - 1) / n - 2) := by
    rcases eq_or_lt_of_le hn1 with rfl | hn2_lt
    · have hw_eq : w = m := by
        rw [← hm_eq, nthTwinCand_eq_eval, pellPolyP_one]
        simp only [Polynomial.eval_X]
        omega
      have hexp : (M + 2 + 1 - 1) / 1 - 2 = M := by omega
      rw [hexp, hw_eq]
      exact hmM
    · have hn2 : 2 ≤ n := hn2_lt
      have h4_lt : 4 ^ (n - 1) * w ^ n < m := by
        rw [← hm_eq]
        exact (nthSolution_size_bounds hw1 hn1).2.2 hn2
      exact lt_two_pow_searchBound_of_four_pow_mul_pow_lt hn2 hw1 (lt_trans h4_lt hmM)
  rw [mem_searchHigherOrderTwinSmooths]
  exact ⟨n, Finset.mem_Icc.mpr ⟨hsn, hnB⟩, w, Finset.mem_Ico.mpr ⟨hw1, hwT⟩,
    hw_twin, hu_sm, by rw [hm_eq]⟩

/-- Bitlength form of completeness for `searchHigherOrderTwinSmooths`: if `bitLength m ≤ M`
(with `1 ≤ s ≤ n`), then `(m, m + 1) ∈ searchHigherOrderTwinSmooths s B M`. -/
theorem mem_searchHigherOrderTwinSmooths_complete_of_bitLength {s B M Δ m n : ℕ}
    (hs : 1 ≤ s) (hsn : s ≤ n) (hm : IsTwinSmooth B m) (hbits : bitLength m ≤ M)
    {a₁ : Pell.Solution₁ (2 * (Δ : ℤ))} (ha₁ : Pell.IsFundamental a₁)
    (hx : (a₁ ^ n).x = 2 * (m : ℤ) + 1) :
    (m, m + 1) ∈ searchHigherOrderTwinSmooths s B M := by
  have hm_lt : m < 2 ^ M := by
    have hlog : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide) m
    rw [← bitLength_def] at hlog
    exact lt_of_lt_of_le hlog (Nat.pow_le_pow_right (by decide) hbits)
  exact mem_searchHigherOrderTwinSmooths_complete hs hsn hm hm_lt ha₁ hx

/-- Concrete kernel execution check of `searchHigherOrderTwinSmooths` at `s = 2, B = 7, M = 10`,
finding `(8, 9)` (at `n = 2, w = 1`), `(24, 25)`, `(48, 49)`, `(49, 50)`, `(80, 81)`, and
`(224, 225)`. -/
theorem searchHigherOrderTwinSmooths_two_seven_ten :
    searchHigherOrderTwinSmooths 2 7 10 =
      {(8, 9), (24, 25), (48, 49), (49, 50), (80, 81), (224, 225)} := by
  decide

/-- Concrete kernel execution check at `s = 2, B = 17, M = 10` finding `(288, 289)` at
`n = 2, w = 8` (where `289 = 17 ^ 2` is `17`-smooth). -/
theorem searchHigherOrderTwinSmooths_two_seventeen_ten_mem :
    (288, 289) ∈ searchHigherOrderTwinSmooths 2 17 10 := by
  decide

/-- Counterexample for the search threshold `T = ⌈M / n⌉ - 2` and loop bound `w ≤ T` at
`s = 2, B = 7, M = 6`: for `Δ = 6 ∈ pellDeltaFinset 7` and fundamental solution `a₁ = (7, 2)`
(`w = 3`, twin `7`-smooth pair `(3, 4)`), the second solution `a₁ ^ 2 = (97, 28)` yields the
`6`-bit twin `7`-smooth pair `(48, 49)` (`48 < 2 ^ 6`), which belongs to
`searchHigherOrderTwinSmooths 2 7 6`, whereas across `2 ≤ n ≤ (7 + 1) / 2` no `1 ≤ w` satisfying
`w ≤ ⌈M / n⌉ - 2`, `w < 2 ^ (⌈M / n⌉ - 2)`, or `w ≤ ⌈(M + 2) / n⌉ - 2` produces
`nthTwinCand n w = 48`. -/
theorem algorithm1_printed_bound_counterexample :
    ∃ (Δ : ℕ) (a₁ : Pell.Solution₁ (2 * (Δ : ℤ))),
      Δ ∈ pellDeltaFinset 7 ∧ Pell.IsFundamental a₁ ∧
        a₁.x = 2 * (3 : ℤ) + 1 ∧ (a₁ ^ 2).x = 2 * (48 : ℤ) + 1 ∧
        48 < 2 ^ 6 ∧ IsTwinSmooth 7 48 ∧
        (48, 49) ∈ searchHigherOrderTwinSmooths 2 7 6 ∧
        (∀ n ∈ Finset.Icc 2 ((7 + 1) / 2), ∀ w : ℕ, 1 ≤ w →
          (w ≤ (6 + n - 1) / n - 2 ∨ w < 2 ^ ((6 + n - 1) / n - 2) ∨
            w ≤ (6 + 2 + n - 1) / n - 2) →
            nthTwinCand n w ≠ 48) := by
  have hsq6 : Squarefree (6 : ℕ) := fun x hx ↦ by
    have hle : x ≤ 2 := by have := Nat.le_of_dvd (by decide) hx; nlinarith
    interval_cases x <;> simp_all
  have h6_mem : 6 ∈ pellDeltaFinset 7 :=
    mem_pellDeltaFinset.mpr
      ⟨hsq6,
        (isSmoothNat_of_le (by decide) (by decide : 2 ≤ 7)).mul
          (isSmoothNat_of_le (by decide) (by decide : 3 ≤ 7)),
        by decide⟩
  set a₁ : Pell.Solution₁ (2 * (6 : ℤ)) := Pell.Solution₁.mk 7 2 (by norm_num)
  have ha₁ : Pell.IsFundamental a₁ := by
    refine ⟨by decide, by decide, fun {b} hb ↦ ?_⟩
    by_contra! hlt
    have hax7 : a₁.x = 7 := rfl
    have hbp := b.prop
    have hby2_pos : 0 < b.y ^ 2 := by nlinarith
    have hby_lt2 : b.y < 2 := by nlinarith
    have hby_gt : -2 < b.y := by nlinarith
    have hby_sq1 : b.y ^ 2 = 1 := by interval_cases b.y <;> omega
    rw [hby_sq1] at hbp
    have hbx2 : b.x ^ 2 = 13 := by linear_combination hbp
    have hbx_le : b.x ≤ 6 := by omega
    interval_cases b.x <;> norm_num at hbx2
  have h48_twin : IsTwinSmooth 7 48 := by
    rw [isTwinSmooth_iff_and]
    exact ⟨((isSmoothNat_of_le (by decide) (by decide : 2 ≤ 7)).pow 4).mul
        (isSmoothNat_of_le (by decide) (by decide : 3 ≤ 7)),
      (isSmoothNat_of_le (by decide) (by decide : 7 ≤ 7)).pow 2⟩
  refine ⟨6, a₁, h6_mem, ha₁, rfl, by simp [a₁, sq], by decide, h48_twin, by decide, ?_⟩
  intro n hn w hw1 hcond
  rw [Finset.mem_Icc] at hn
  rcases hn with ⟨hn2, hn4⟩
  interval_cases n
  · have hw_lt : w < 3 := by omega
    interval_cases w <;> decide
  · have hw_lt : w < 2 := by omega
    interval_cases w
    decide
  · omega

/-- Lower-order continued-fraction bridge: for every `Δ ∈ pellDeltaFinset B`, the fundamental
solution `a₁` of `x ^ 2 - 2 * Δ * y ^ 2 = 1` occurs as a convergent
`(cfNum (2 * Δ) i, cfDen (2 * Δ) i)` of `√(2 * Δ)`, and if `a₁.x.natAbs ≤ M` then `i < i₀` for
any cutoff `i₀` with `M < cfNum (2 * Δ) i₀`. -/
theorem exists_cfConvergent_twinSmooth_fundSol {B Δ : ℕ} (hΔ : Δ ∈ pellDeltaFinset B) :
    ∃ (a₁ : Pell.Solution₁ (2 * (Δ : ℤ))) (i : ℕ),
      Pell.IsFundamental a₁ ∧ cfNum (2 * Δ) i = a₁.x.natAbs ∧ cfDen (2 * Δ) i = a₁.y.natAbs ∧
      ∀ M i₀ : ℕ, M < cfNum (2 * Δ) i₀ → a₁.x.natAbs ≤ M → i < i₀ := by
  have hnsq_z : ¬ IsSquare (2 * (Δ : ℤ)) := not_isSquare_two_mul_of_mem_pellDeltaFinset hΔ
  have hnsq : ¬ IsSquare (2 * Δ) := by
    rintro ⟨r, hr⟩
    refine hnsq_z ⟨(r : ℤ), ?_⟩
    exact_mod_cast hr
  have hΔ_pos : 0 < Δ := isSmoothNat_pos (mem_pellDeltaFinset.mp hΔ).2.1
  set a₁ := pellFundSol (2 * (Δ : ℤ)) (by positivity) hnsq_z
  have ha₁ : Pell.IsFundamental a₁ := pellFundSol_isFundamental (2 * (Δ : ℤ)) (by positivity) hnsq_z
  have hx_gt : 1 < a₁.x := ha₁.1
  have hy_gt : 0 < a₁.y := ha₁.2.1
  have hx_pos : 0 < a₁.x.natAbs := Int.natAbs_pos.mpr (by omega)
  have hy_pos : 0 < a₁.y.natAbs := Int.natAbs_pos.mpr (by omega)
  have hpell : (a₁.x.natAbs : ℤ) ^ 2 - ((2 * Δ : ℕ) : ℤ) * (a₁.y.natAbs : ℤ) ^ 2 = 1 := by
    rw [Int.natAbs_sq, Int.natAbs_sq]
    push_cast
    exact a₁.prop
  obtain ⟨i, _, hnum, hden⟩ := exists_cfConvergent_eq_of_pell_sol hnsq hx_pos hy_pos hpell
  refine ⟨a₁, i, ha₁, hnum, hden, fun M i₀ hM hxM ↦ ?_⟩
  exact (cfNum_strictMono hnsq).lt_iff_lt.mp (by omega)

end Papers.arxiv_2211_04315
