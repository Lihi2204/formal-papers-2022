module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gandolfo, Michel Rouleux,
   "Generalized Pell-Fermat equations and Pascal triangle", arXiv:2202.03387,
   https://arxiv.org/abs/2202.03387. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03387.Defs
import Mathlib.Tactic

/-!
# Bounded Diophantine Searches for `(C3)-(C6)`

Verified bounded searches for integer and half-integer solutions of `(C3)-(C6)` (`Section 3`)
using continued-fraction mediants, Worley-type Diophantine bounds, and Pell-Fermat descent.

## Main declarations

- `c3_no_nat_solution_le`, `c3_no_half_solution_le`: `(C3)` for `2 ≤ n ≤ 10 ^ 8`.
- `c4_no_nat_solution_le`, `c4_no_half_solution`: `(C4)` for `2 ≤ n ≤ 10 ^ 8` and `m ∈ ℕ + 1 / 2`.
- `c5_no_nat_solution_le`, `c5_no_half_solution_le`: `(C5)` for `2 ≤ n ≤ 10 ^ 8`.
- `c6_bounded_solutions_n_le`, `c6_nontrivial_unique_le`, `c6_no_half_solution_le`: `(C6)` for
  all `n ≤ 10 ^ 8` and `m ∈ ℕ + 1 / 2`.
- `c6_bounded_solutions`, `c6_bounded_pos_solutions`, `c6_bounded_any_squares`,
  `c6_bounded_half_no_solution`: `(C6)` and `(3.17)` for `v ≤ 10 ^ 8`.

## Source correspondence

- `Rama_bis.tex` Section 1c (`L115-L118`), Section 3a (`L212`, `L225-L226`), Section 3b (`L273`,
  `L282`, `L288`), Section 3c (`L301`), Section 3d (`L310-L312`, `L326-L329`), and Section 5
  (`L402-L403`).
-/

namespace Papers.arxiv_2202_03387

public section

/-! ### General Continued Fraction & Worley Approximation Engine -/

private noncomputable def cfTail (ξ : ℝ) : ℕ → ℝ
  | 0 => ξ | k + 1 => (Int.fract (cfTail ξ k))⁻¹

private def cfPair (a : ℕ → ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (1, 0, 0, 1)
  | k + 1 => let r := cfPair a k; (a k * r.1 + r.2.2.1, a k * r.2.1 + r.2.2.2, r.1, r.2.1)

private def cfP (a : ℕ → ℕ) (k : ℕ) : ℕ := (cfPair a k).1
private def cfQ (a : ℕ → ℕ) (k : ℕ) : ℕ := (cfPair a k).2.1
private def cfP' (a : ℕ → ℕ) (k : ℕ) : ℕ := (cfPair a k).2.2.1
private def cfQ' (a : ℕ → ℕ) (k : ℕ) : ℕ := (cfPair a k).2.2.2
private theorem cfP_succ (a : ℕ → ℕ) (k : ℕ) : cfP a (k + 1) = a k * cfP a k + cfP' a k := rfl
private theorem cfQ_succ (a : ℕ → ℕ) (k : ℕ) : cfQ a (k + 1) = a k * cfQ a k + cfQ' a k := rfl
private theorem cfP'_succ (a : ℕ → ℕ) (k : ℕ) : cfP' a (k + 1) = cfP a k := rfl
private theorem cfQ'_succ (a : ℕ → ℕ) (k : ℕ) : cfQ' a (k + 1) = cfQ a k := rfl

private theorem cfPair_det (a : ℕ → ℕ) (k : ℕ) :
    (cfP a k : ℤ) * cfQ' a k - (cfQ a k : ℤ) * cfP' a k = (-1) ^ k := by
  induction k with
  | zero => simp [cfP, cfQ, cfP', cfQ', cfPair]
  | succ k ih =>
    simp only [cfP_succ, cfQ_succ, cfP'_succ, cfQ'_succ]; push_cast; linear_combination -ih

private theorem cfPair_q_pos_le (a : ℕ → ℕ) (k : ℕ) (ha : ∀ j < k, 1 ≤ a j) (hk : 1 ≤ k) :
    1 ≤ cfQ a k ∧ cfQ' a k ≤ cfQ a k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [cfQ_succ, cfQ'_succ]; rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp [cfQ, cfQ', cfPair]
    · have ha1 := ha k (Nat.lt_succ_self k)
      have hq1 := (ih (fun j hj ↦ ha j (Nat.lt_succ_of_lt hj)) hkpos).1
      exact ⟨by nlinarith only [hq1, ha1], by nlinarith only [hq1, ha1]⟩

private def cfBracket (ξ : ℝ) (a : ℕ → ℕ) (k : ℕ) : Prop :=
  let p := cfP a (k + 1); let q := cfQ a (k + 1)
  let p' := cfP' a (k + 1); let q' := cfQ' a (k + 1)
  if Even k then (p : ℝ) / q < ξ ∧ ξ < ((p + p' : ℕ) : ℝ) / (q + q' : ℕ)
  else ((p + p' : ℕ) : ℝ) / (q + q' : ℕ) < ξ ∧ ξ < (p : ℝ) / q

private theorem cfTail_step {x : ℝ} {n : ℕ} (h1 : (n : ℝ) < x) (h2 : x < n + 1) :
    1 < (Int.fract x)⁻¹ ∧ x = (n : ℝ) + ((Int.fract x)⁻¹)⁻¹ := by
  have hfl : ⌊x⌋ = (n : ℤ) := Int.floor_eq_iff.mpr ⟨by exact_mod_cast h1.le, by exact_mod_cast h2⟩
  have hfr : Int.fract x = x - n := by rw [Int.fract, hfl]; norm_cast
  exact ⟨(one_lt_inv₀ (by linarith : 0 < Int.fract x)).mpr (Int.fract_lt_one x),
    by rw [inv_inv, hfr]; ring⟩

private theorem cfBracket_tail_bounds {ξ t : ℝ} {p q p' q' n b : ℕ}
    (ht : 0 < t) (hq : 1 ≤ q) (hb : 1 ≤ b) (hdet : (p : ℝ) * q' - q * p' = (-1 : ℝ) ^ n)
    (hξ : ξ = (t * p + p') / (t * q + q'))
    (hbr : if Even n then ((b * p + p' : ℕ) : ℝ) / (b * q + q' : ℕ) < ξ ∧
        ξ < (((b + 1) * p + p' : ℕ) : ℝ) / ((b + 1) * q + q' : ℕ)
      else (((b + 1) * p + p' : ℕ) : ℝ) / ((b + 1) * q + q' : ℕ) < ξ ∧
        ξ < ((b * p + p' : ℕ) : ℝ) / (b * q + q' : ℕ)) : (b : ℝ) < t ∧ t < b + 1 := by
  have hd (m : ℕ) (hm : 1 ≤ m) : 0 < (t * q + q') * (m * q + q' : ℕ) ∧
      ξ - ((m * p + p' : ℕ) : ℝ) / (m * q + q' : ℕ) =
        (-1 : ℝ) ^ n * (t - m) / ((t * q + q') * (m * q + q' : ℕ)) :=
    ⟨mul_pos (by positivity) (by exact_mod_cast (by nlinarith only [hm, hq] : 0 < m * q + q')),
      by rw [hξ]; push_cast; field_simp; linear_combination (t - m) * hdet⟩
  obtain ⟨hp0, he0⟩ := hd b hb; obtain ⟨hp1, he1⟩ := hd (b + 1) (by omega)
  split_ifs at hbr with hev
  · have h1 := sub_pos.mpr hbr.1; have h2 := sub_neg.mpr hbr.2
    rw [he0, hev.neg_one_pow, one_mul, div_pos_iff_of_pos_right hp0] at h1
    rw [he1, hev.neg_one_pow, one_mul, div_lt_iff₀ hp1, zero_mul] at h2
    exact ⟨by linarith, by push_cast at h2; linarith⟩
  · have ho := Nat.not_even_iff_odd.mp hev
    have h1 := sub_pos.mpr hbr.1; have h2 := sub_neg.mpr hbr.2
    rw [he1, ho.neg_one_pow, neg_one_mul, div_pos_iff_of_pos_right hp1] at h1
    rw [he0, ho.neg_one_pow, neg_one_mul, div_lt_iff₀ hp0, zero_mul] at h2
    exact ⟨by linarith, by push_cast at h1; linarith⟩

private theorem cf_spec_of_brackets (ξ : ℝ) (a : ℕ → ℕ) (K : ℕ)
    (ha : ∀ j ≤ K, 1 ≤ a j) (hb : ∀ j ≤ K, cfBracket ξ a j) :
    ∀ j ≤ K, ((a j : ℝ) < cfTail ξ j ∧ cfTail ξ j < a j + 1) ∧ 1 < cfTail ξ (j + 1) ∧
      ξ = (cfTail ξ (j + 1) * cfP a (j + 1) + cfP' a (j + 1)) /
        (cfTail ξ (j + 1) * cfQ a (j + 1) + cfQ' a (j + 1)) := by
  intro j hj; induction j with
  | zero =>
    have h0 := hb 0 hj
    simp only [cfBracket, Even.zero, ↓reduceIte, cfP, cfQ, cfP', cfQ', cfPair, mul_one,
      add_zero, mul_zero, zero_add, Nat.cast_one, div_one] at h0 ⊢
    have h02 : ξ < (a 0 : ℝ) + 1 := by simpa using h0.2
    obtain ⟨ht1, hξ⟩ := cfTail_step h0.1 h02; refine ⟨⟨h0.1, h02⟩, ht1, ?_⟩
    have hne : cfTail ξ 1 ≠ 0 := (zero_lt_one.trans ht1).ne'
    change ξ = (a 0 : ℝ) + (cfTail ξ 1)⁻¹ at hξ; nth_rw 1 [hξ]
    rw [Nat.cast_zero, add_zero, eq_div_iff hne, add_mul, inv_mul_cancel₀ hne]; ring
  | succ j ih =>
    obtain ⟨_, ht1, hξ_eq⟩ := ih (Nat.le_of_succ_le hj)
    have hq := cfPair_q_pos_le a (j + 1) (fun i hi ↦ ha i (by omega)) (by omega)
    have hbr := hb (j + 1) hj
    simp only [cfBracket, cfP_succ, cfQ_succ, cfP'_succ, cfQ'_succ, show ∀ m n : ℕ,
      a (j + 1) * m + n + m = (a (j + 1) + 1) * m + n from fun _ _ ↦ by ring] at hbr
    have htb := cfBracket_tail_bounds (zero_lt_one.trans ht1) hq.1 (ha _ hj)
      (by exact_mod_cast cfPair_det a (j + 1)) hξ_eq hbr
    obtain ⟨ht2, ht_eq⟩ := cfTail_step htb.1 htb.2; refine ⟨htb, ht2, ?_⟩
    rw [cfP_succ a (j + 1), cfQ_succ a (j + 1), cfP'_succ a (j + 1), cfQ'_succ a (j + 1)]
    have ht2_pos : 0 < cfTail ξ (j + 2) := zero_lt_one.trans ht2
    have hqR : (0 : ℝ) < cfQ a (j + 1) := by exact_mod_cast hq.1
    change cfTail ξ (j + 1) = (a (j + 1) : ℝ) + (cfTail ξ (j + 2))⁻¹ at ht_eq
    push_cast; nth_rw 1 [hξ_eq]; rw [ht_eq]
    rw [div_eq_div_iff (by positivity) (by positivity)]; field_simp; ring

private theorem exists_cf_interval (a : ℕ → ℕ) (K v : ℕ) (hK : 1 ≤ K)
    (ha : ∀ j < K, 1 ≤ a j) (hv1 : 1 ≤ v) (hvK : v < cfQ a (K + 1)) :
    ∃ k < K, cfQ a (k + 1) ≤ v ∧ v < cfQ a (k + 2) := by
  induction K with
  | zero => omega
  | succ K ih =>
    rcases Nat.eq_zero_or_pos K with rfl | hKpos
    · exact ⟨0, Nat.zero_lt_one, by simp [cfQ, cfPair, hv1], hvK⟩
    · by_cases hle : cfQ a (K + 1) ≤ v
      · exact ⟨K, Nat.lt_succ_self K, hle, hvK⟩
      · exact let ⟨k, hk, h⟩ := ih hKpos (fun j hj ↦ ha j (Nat.lt_succ_of_lt hj)) (by omega)
          ⟨k, Nat.lt_succ_of_lt hk, h⟩

private def listAt (l : List ℕ) (i : ℕ) : ℕ := match l[i]? with | some x => x | none => 1

private def checkCFBracket (N deg : ℕ) (r : ℕ × ℕ × ℕ × ℕ) (k : ℕ) : Bool :=
  let p := r.1; let q := r.2.1; let p' := r.2.2.1; let q' := r.2.2.2
  if k % 2 == 0 then
    decide (p ^ deg < N * q ^ deg) && decide (N * (q + q') ^ deg < (p + p') ^ deg)
  else decide ((p + p') ^ deg < N * (q + q') ^ deg) && decide (N * q ^ deg < p ^ deg)

private theorem rpow_root_pow {N deg : ℕ} (hN : 0 ≤ (N : ℝ)) (hd : 1 ≤ deg) :
    ((N : ℝ) ^ ((1 : ℝ) / deg)) ^ deg = N := by
  have hd_ne : (deg : ℝ) ≠ 0 := by exact_mod_cast (by omega : deg ≠ 0)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN, one_div_mul_cancel hd_ne, Real.rpow_one]

private theorem cfBracket_of_check {N deg : ℕ} (hN : 0 < N) (hd : 1 ≤ deg) (l : List ℕ) (k : ℕ)
    (hq : 0 < cfQ (listAt l) (k + 1))
    (hchk : checkCFBracket N deg (cfPair (listAt l) (k + 1)) k = true) :
    cfBracket ((N : ℝ) ^ ((1 : ℝ) / deg)) (listAt l) k := by
  have hlt1 {p q : ℕ} (hq0 : 0 < q) (h : p ^ deg < N * q ^ deg) :
      (p : ℝ) / q < (N : ℝ) ^ ((1 : ℝ) / deg) := by
    refine lt_of_pow_lt_pow_left₀ deg (by positivity) ?_
    rw [rpow_root_pow (by positivity) hd, div_pow, div_lt_iff₀ (by positivity)]; exact_mod_cast h
  have hlt2 {p q : ℕ} (hq0 : 0 < q) (h : N * q ^ deg < p ^ deg) :
      (N : ℝ) ^ ((1 : ℝ) / deg) < (p : ℝ) / q := by
    refine lt_of_pow_lt_pow_left₀ deg (by positivity) ?_
    rw [rpow_root_pow (by positivity) hd, div_pow, lt_div_iff₀ (by positivity)]; exact_mod_cast h
  have hm : (k % 2 == 0) = true ↔ Even k := by rw [beq_iff_eq, Nat.even_iff]
  simp only [checkCFBracket, cfBracket, cfP, cfQ, cfP', cfQ'] at hchk hq ⊢
  by_cases hev : Even k <;>
    simp only [hm, hev, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk ⊢
  · exact ⟨hlt1 hq hchk.1, hlt2 (Nat.add_pos_left hq _) hchk.2⟩
  · exact ⟨hlt1 (Nat.add_pos_left hq _) hchk.1, hlt2 hq hchk.2⟩

private def worleyHit (p q p' q' ak1 Cnum Cden : ℕ) (s : ℤ) (r : ℕ) : Bool :=
  let uZ : ℤ := (r : ℤ) * p + s * p'; let vZ : ℤ := (r : ℤ) * q + s * q'
  let qnext := ak1 * q + q'
  decide (0 < uZ) && decide ((q : ℤ) ≤ vZ) && decide (vZ < qnext) &&
    decide (Cden * s.natAbs * vZ.natAbs * qnext < Cnum * q * qnext + Cden * vZ.natAbs ^ 2)

private def worleyRow (p q p' q' a1 Cnum Cden : ℕ) (P : ℕ → ℕ → Bool) : Bool :=
  P p q && (([-2, -1, 1, 2] : List ℤ).all fun s ↦
    if Cnum + Cden ≤ Cden * s.natAbs then true else (List.range (a1 + 3)).all fun r ↦
      if worleyHit p q p' q' a1 Cnum Cden s r then
        P ((r : ℤ) * p + s * p').natAbs ((r : ℤ) * q + s * q').natAbs else true)

private def worleyCheck (N deg : ℕ) (l : List ℕ) (K Cnum Cden : ℕ) (P : ℕ → ℕ → Bool) : Bool :=
  decide (1 ≤ listAt l K) && checkCFBracket N deg (cfPair (listAt l) (K + 1)) K &&
    (List.range K).all fun i ↦ let r := cfPair (listAt l) (i + 1)
      decide (1 ≤ listAt l i) && checkCFBracket N deg r i &&
        (decide (Cnum ≤ Cden) || decide (r.2.2.2 < r.2.1)) &&
        worleyRow r.1 r.2.1 r.2.2.1 r.2.2.2 (listAt l (i + 1)) Cnum Cden P

private theorem worley_of_rat {N deg : ℕ} (hN : 0 < N) (hd : 1 ≤ deg)
    {l : List ℕ} {K Cnum Cden : ℕ} {P : ℕ → ℕ → Bool}
    (hK : 1 ≤ K) (hCden : 1 ≤ Cden) (hC : Cnum + Cden ≤ 3 * Cden)
    (hw : worleyCheck N deg l K Cnum Cden P = true) (x y : ℕ) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y)
    (hxK : x < cfQ (listAt l) (K + 1))
    (happrox : |(N : ℝ) ^ ((1 : ℝ) / deg) - (y : ℝ) / x| < ((Cnum : ℝ) / Cden) / (x : ℝ) ^ 2) :
    let g := Nat.gcd y x
    1 ≤ g ∧ x = g * (x / g) ∧ y = g * (y / g) ∧ P (y / g) (x / g) = true := by
  let ξ : ℝ := (N : ℝ) ^ ((1 : ℝ) / deg)
  simp only [worleyCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hw
  rcases hw with ⟨⟨haK, hbrK⟩, hwR⟩
  have ha : ∀ j ≤ K, 1 ≤ listAt l j := fun j hj ↦ by
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt <;> [exact haK; exact (hwR j hlt).1.1.1]
  have hb : ∀ j ≤ K, cfBracket ξ (listAt l) j := fun j hj ↦ by
    have hq := (cfPair_q_pos_le (listAt l) (j + 1) (fun i hi ↦ ha i (by omega)) (by omega)).1
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt <;>
      exact cfBracket_of_check hN hd l j hq (by first | exact hbrK | exact (hwR j hlt).1.1.2)
  let g := Nat.gcd y x; let u := y / g; let v := x / g
  have hg : 1 ≤ g := Nat.gcd_pos_of_pos_right y hx1
  have hx_eq : x = g * v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right y x)).symm
  have hy_eq : y = g * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left y x)).symm
  have hu1 : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd hy1 (Nat.gcd_dvd_left y x)) hg
  have hv1 : 1 ≤ v := Nat.div_pos (Nat.le_of_dvd hx1 (Nat.gcd_dvd_right y x)) hg
  have happrox_v : |ξ - (u : ℝ) / v| < ((Cnum : ℝ) / Cden) / (v : ℝ) ^ 2 := by
    have hg_pos : (0 : ℝ) < g := by exact_mod_cast hg
    have hxy' : (y : ℝ) / x = u / v := by
      rw [show (x : ℝ) = g * v from by exact_mod_cast hx_eq,
        show (y : ℝ) = g * u from by exact_mod_cast hy_eq]; field_simp
    exact (hxy' ▸ happrox).trans_le (by have := Nat.div_le_self x g; gcongr)
  obtain ⟨k, hk, hlo, hhi⟩ := exists_cf_interval (listAt l) K v hK
    (fun j hj ↦ ha j (by omega)) hv1 ((Nat.div_le_self x g).trans_lt hxK)
  change v < listAt l (k + 1) * cfQ (listAt l) (k + 1) + cfQ' (listAt l) (k + 1) at hhi
  obtain ⟨⟨_, hqlt_opt⟩, hw_row⟩ := hwR k hk
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hqlt_opt
  change Cnum ≤ Cden ∨ cfQ' (listAt l) (k + 1) < cfQ (listAt l) (k + 1) at hqlt_opt
  change worleyRow (cfP (listAt l) (k + 1)) (cfQ (listAt l) (k + 1)) (cfP' (listAt l) (k + 1))
    (cfQ' (listAt l) (k + 1)) (listAt l (k + 1)) Cnum Cden P = true at hw_row
  have hsp := cf_spec_of_brackets ξ (listAt l) K ha hb
  have hxk := hsp k (by omega); have hta := (hsp (k + 1) (by omega)).1.1
  have hdet := cfPair_det (listAt l) (k + 1); have ha1 := ha (k + 1) (by omega)
  have hq_pl := cfPair_q_pos_le (listAt l) (k + 1) (fun j hj ↦ ha j (by omega)) (by omega)
  generalize cfP (listAt l) (k + 1) = p at *; generalize cfQ (listAt l) (k + 1) = q at *
  generalize cfP' (listAt l) (k + 1) = p' at *; generalize cfQ' (listAt l) (k + 1) = q' at *
  generalize listAt l (k + 1) = ak1 at *; generalize cfTail ξ (k + 1) = t at *
  rcases Bool.and_eq_true _ _ |>.mp hw_row with ⟨_, hw_s⟩
  let det : ℤ := (-1) ^ (k + 1)
  let r0 : ℤ := det * ((u : ℤ) * q' - (v : ℤ) * p'); let s : ℤ := det * ((v : ℤ) * p - (u : ℤ) * q)
  have hdet2 : det * det = 1 := by
    rcases Nat.even_or_odd (k + 1) with h | h <;> simp [det, h.neg_one_pow]
  have hu_eq : (u : ℤ) = r0 * p + s * p' := by
    dsimp [r0, s]; linear_combination -(u : ℤ) * det * hdet - (u : ℤ) * hdet2
  have hv_eq : (v : ℤ) = r0 * q + s * q' := by
    dsimp [r0, s]; linear_combination -(v : ℤ) * det * hdet - (v : ℤ) * hdet2
  have hs_bound : Cden * s.natAbs * v * (ak1 * q + q') <
      Cnum * q * (ak1 * q + q') + Cden * v ^ 2 := by
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq_pl.1
    have hv_pos : (0 : ℝ) < v := by exact_mod_cast hv1
    have hD_pos : 0 < t * q + q' := by have := hxk.2.1; positivity
    have hqn_pos : (0 : ℝ) < (ak1 * q + q' : ℕ) := by
      exact_mod_cast (by nlinarith only [hq_pl.1, ha1] : 0 < ak1 * q + q')
    have hs_abs : |(s : ℝ)| = (v : ℝ) * q * |(u : ℝ) / v - p / q| := by
      rw [show (s : ℝ) = (-1 : ℝ) ^ (k + 1) * ((v : ℝ) * p - u * q) by
          dsimp [s, det]; push_cast; ring, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_sub_comm, ← abs_of_pos (mul_pos hv_pos hq_pos), ← abs_mul]
      congr 1; field_simp
    have hξ_conv : |ξ - (p : ℝ) / q| < 1 / ((q : ℝ) * (ak1 * q + q' : ℕ)) := by
      rw [show ξ - (p : ℝ) / q = -((-1 : ℝ) ^ (k + 1)) / ((t * q + q') * q) by
          rw [hxk.2.2]; field_simp
          linear_combination -(by exact_mod_cast hdet : (p : ℝ) * q' - q * p' = (-1 : ℝ) ^ (k + 1)),
        abs_div, abs_neg, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (mul_pos hD_pos hq_pos)]
      refine one_div_lt_one_div_of_lt (mul_pos hq_pos hqn_pos) ?_
      have := mul_lt_mul_of_pos_right hta hq_pos; push_cast at *; nlinarith only [this, hq_pos]
    have h2 : |(u : ℝ) / v - p / q| <
        ((Cnum : ℝ) / Cden) / v ^ 2 + 1 / ((q : ℝ) * (ak1 * q + q' : ℕ)) := by
      have := abs_sub_le ((u : ℝ) / v) ξ ((p : ℝ) / q)
      rw [abs_sub_comm ((u : ℝ) / v) ξ] at this; linarith
    have hCden_pos : (0 : ℝ) < Cden := by exact_mod_cast hCden
    have hmul := mul_lt_mul_of_pos_left h2
      (by positivity : 0 < (Cden : ℝ) * v ^ 2 * q * (ak1 * q + q' : ℕ))
    rw [show (Cden : ℝ) * v ^ 2 * q * (ak1 * q + q' : ℕ) * |(u : ℝ) / v - p / q| =
        (Cden : ℝ) * s.natAbs * v * (ak1 * q + q' : ℕ) by
        rw [← Int.cast_natCast s.natAbs, Int.natCast_natAbs, Int.cast_abs, hs_abs]; ring,
      show (Cden : ℝ) * v ^ 2 * q * (ak1 * q + q' : ℕ) *
        (((Cnum : ℝ) / Cden) / v ^ 2 + 1 / ((q : ℝ) * (ak1 * q + q' : ℕ))) =
        (Cnum : ℝ) * q * (ak1 * q + q' : ℕ) + Cden * v ^ 2 by field_simp] at hmul
    exact_mod_cast hmul
  have hs_lt : Cden * s.natAbs < Cnum + Cden := by
    have hq1 := Nat.mul_le_mul_right (ak1 * q + q') hlo
    have hv2 : v ^ 2 ≤ v * (ak1 * q + q') := by rw [sq]; exact Nat.mul_le_mul_left _ hhi.le
    exact Nat.lt_of_mul_lt_mul_right (by nlinarith only [hs_bound, hq1, hv2] :
      Cden * s.natAbs * (v * (ak1 * q + q')) < (Cnum + Cden) * (v * (ak1 * q + q')))
  refine ⟨hg, hx_eq, hy_eq, ?_⟩; change P u v = true
  rcases eq_or_ne s 0 with hs0 | hs_ne
  · rw [hs0, zero_mul, add_zero] at hu_eq hv_eq
    have hr_pos : 0 < r0 := by nlinarith only [hv_eq, hq_pl.1, hv1]
    have hr1 : r0.natAbs = 1 := Nat.eq_one_of_dvd_one
      ((Nat.coprime_div_gcd_div_gcd hg).gcd_eq_one ▸ Nat.dvd_gcd
        (Int.natCast_dvd_natCast.mp ⟨p, by rw [Int.natAbs_of_nonneg hr_pos.le]; exact hu_eq⟩)
        (Int.natCast_dvd_natCast.mp ⟨q, by rw [Int.natAbs_of_nonneg hr_pos.le]; exact hv_eq⟩))
    rw [show r0 = 1 by omega, one_mul] at hu_eq hv_eq
    rwa [show u = p from by exact_mod_cast hu_eq, show v = q from by exact_mod_cast hv_eq]
  · have hs_le2 : s.natAbs ≤ 2 := by
      have := Nat.lt_of_mul_lt_mul_left (hs_lt.trans_le (by rw [mul_comm]; exact hC)); omega
    have hs_chk := (List.all_eq_true.mp hw_s) s
      (by rcases (by omega : s = -2 ∨ s = -1 ∨ s = 1 ∨ s = 2) with h | h | h | h <;> simp [h])
    rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc (by omega)), List.all_eq_true] at hs_chk
    have hr_nn : 0 ≤ r0 := by
      by_contra hlt; have hqZ : (q : ℤ) ≤ v := by exact_mod_cast hlo
      rcases hqlt_opt with hC1 | hqlt
      · have hs1 : s ≤ 1 := by
          have := Nat.lt_of_mul_lt_mul_left (hs_lt.trans_le (by omega : Cnum + Cden ≤ Cden * 2))
          omega
        nlinarith only [hv_eq, hqZ, hq_pl.1, hq_pl.2, hlt, hs1]
      · nlinarith only [hv_eq, hqZ, hq_pl.1, hq_pl.2,
          (by exact_mod_cast hqlt : (q' : ℤ) < q), hlt, (by omega : s ≤ 2)]
    have hr_ub : r0.natAbs < ak1 + 3 := by
      have hvZ : (r0 * q + s * q' : ℤ) < ak1 * q + q' := by rw [← hv_eq]; exact_mod_cast hhi
      have := (by nlinarith only [hvZ, hq_pl.1, hq_pl.2, (by omega : -2 ≤ s), hr_nn] :
        r0 < (ak1 : ℤ) + 3); omega
    have hr_chk := hs_chk r0.natAbs (List.mem_range.mpr hr_ub)
    have hr_cast : (r0.natAbs : ℤ) = r0 := Int.natAbs_of_nonneg hr_nn
    have hif_r : worleyHit p q p' q' ak1 Cnum Cden s r0.natAbs = true := by
      simp only [worleyHit, Bool.and_eq_true, decide_eq_true_eq, hr_cast, ← hu_eq, ← hv_eq,
        Int.natAbs_natCast]
      exact ⟨⟨⟨by exact_mod_cast hu1, by exact_mod_cast hlo⟩, by exact_mod_cast hhi⟩, hs_bound⟩
    rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hif_r hc), hr_cast, ← hu_eq, ← hv_eq,
      Int.natAbs_natCast, Int.natAbs_natCast] at hr_chk; exact hr_chk

private theorem frac_bound_sq {x num D A B Cnum Cden : ℝ} (hx : 0 < x) (hD : 0 < D)
    (hCn : 0 < Cnum) (hCd : 0 < Cden) (hnum : num < A) (hden : B < D)
    (hAB : A * (Cden * x ^ 2) ≤ Cnum * (x * B)) : num / (x * D) < (Cnum / Cden) / x ^ 2 := by
  rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_lt_mul_of_pos_right hnum (by positivity : 0 < Cden * x ^ 2),
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hden hx) hCn]

/-! ### `(C3)` Bounded Search (`2 ≤ n ≤ 10 ^ 8`) -/

private def c3CF : List ℕ := [1, 1, 1, 2, 2, 1, 3, 2, 3, 1, 3, 1, 30, 1, 4, 1, 2, 9, 6, 4]

private def c3RejectPair (a b : ℕ) : Bool :=
  let l : ℤ := 4 * b - a; let c : ℤ := 4 * (b : ℤ) ^ 3 - a ^ 3
  decide (0 < l) && (decide (c ≤ 0) || decide (l < c) ||
    (decide (0 < c) && decide (l < 4 * c) && (decide (c < l) || decide (b < 3))))

private theorem c3_rpow_approx (r : ℝ) (hr_pos : 0 < r) (hr3 : r ^ 3 = 4) (x y : ℕ)
    (hx3 : 3 ≤ x) (hy : 1 ≤ y) (hxy : (y : ℤ) ^ 3 - y = 4 * (x : ℤ) ^ 3 - 4 * x) :
    |r - (y : ℝ) / x| < ((1 : ℕ) : ℝ) / (2 : ℕ) / (x : ℝ) ^ 2 := by
  have hxZ : (3 : ℤ) ≤ x := by exact_mod_cast hx3
  have hx2 : (9 : ℤ) ≤ (x : ℤ) ^ 2 := by nlinarith only [hxZ]
  have hy_lt_4x : y < 4 * x := by
    by_contra hge
    have hfac : (y : ℤ) ^ 3 - y - ((4 * x) ^ 3 - 4 * x) =
        (y - 4 * x) * (y ^ 2 + 4 * x * y + 16 * x ^ 2 - 1) := by ring
    have h0 : 0 ≤ (y - 4 * (x : ℤ)) * (y ^ 2 + 4 * x * y + 16 * x ^ 2 - 1) :=
      mul_nonneg (by omega) (by nlinarith only [hx2, (by omega : (12 : ℤ) ≤ y)])
    nlinarith only [hxy, hfac, h0, hxZ, hx2]
  have h3x_lt_2y : 3 * x < 2 * y := by
    by_contra hle
    have hfac : (3 * (x : ℤ)) ^ 3 - 4 * (3 * x) - ((2 * y) ^ 3 - 4 * (2 * y)) =
        (3 * x - 2 * y) * (9 * x ^ 2 + 6 * x * y + 4 * y ^ 2 - 4) := by ring
    have h0 : 0 ≤ (3 * (x : ℤ) - 2 * y) * (9 * x ^ 2 + 6 * x * y + 4 * y ^ 2 - 4) :=
      mul_nonneg (by omega) (by nlinarith only [hx2])
    have h8 : (2 * (y : ℤ)) ^ 3 - 4 * (2 * y) = 8 * (4 * x ^ 3 - 4 * x) := by
      linear_combination 8 * hxy
    nlinarith only [hfac, h0, h8, hxZ, hx2]
  have hxR_pos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hyR : (y : ℝ) < r * x := lt_of_pow_lt_pow_left₀ 3 (by positivity)
    (by rw [mul_pow, hr3]; exact_mod_cast (by omega : (y : ℤ) ^ 3 < 4 * (x : ℤ) ^ 3))
  have hr_gt : (3 / 2 : ℝ) < r := lt_of_pow_lt_pow_left₀ 3 hr_pos.le (by rw [hr3]; norm_num)
  have hyR_lo : (3 : ℝ) * x < 2 * y := by exact_mod_cast h3x_lt_2y
  let S : ℝ := (r * x) ^ 2 + r * x * y + y ^ 2
  have hden_gt : (27 / 4 : ℝ) * x ^ 2 < S := by
    have : (3 / 2 : ℝ) * x < r * x := mul_lt_mul_of_pos_right hr_gt hxR_pos
    dsimp [S]; nlinarith only [this, hyR_lo, hxR_pos]
  have hS_ne : S ≠ 0 := by dsimp [S]; positivity
  rw [abs_of_pos (by rw [sub_pos, div_lt_iff₀ hxR_pos]; exact hyR),
    show r - (y : ℝ) / x = (4 * x - y) / (x * S) by
      field_simp; dsimp [S]
      linear_combination (x : ℝ) ^ 3 * hr3 - (by exact_mod_cast hxy :
        (y : ℝ) ^ 3 - y = 4 * x ^ 3 - 4 * x)]
  push_cast; exact frac_bound_sq (A := (5 / 2 : ℝ) * x) hxR_pos (by positivity) (by norm_num)
    (by norm_num) (by linarith) hden_gt (by have := pow_pos hxR_pos 3; linarith)

private theorem c3_polyP3_no_nat (x y : ℕ) (hx3 : 3 ≤ x) (hx : x ≤ 10 ^ 8 + 1) (hy : 1 ≤ y)
    (h : polyP3 (x : ℤ) (y : ℤ) = 0) : False := by
  rw [polyP3_apply] at h
  have happrox := c3_rpow_approx ((4 : ℝ) ^ ((1 : ℝ) / 3)) (Real.rpow_pos_of_pos (by norm_num) _)
    (rpow_root_pow (by norm_num) (by norm_num)) x y hx3 hy (by linear_combination -h)
  obtain ⟨hg, hx_eq, hy_eq, hchk⟩ := worley_of_rat (by norm_num) (by norm_num) (by omega)
    (by omega) (by omega) (by decide : worleyCheck 4 3 c3CF 19 1 2 c3RejectPair = true) x y
    (by omega) hy (hx.trans_lt (by decide : 10 ^ 8 + 1 < cfQ (listAt c3CF) 20)) happrox
  set g := Nat.gcd y x; set a := y / g; set b := x / g
  change x = g * b at hx_eq; change y = g * a at hy_eq; change c3RejectPair a b = true at hchk
  have hd_eq : (g : ℤ) ^ 2 * (4 * (b : ℤ) ^ 3 - a ^ 3) = 4 * b - a := by
    have hsub : (g : ℤ) * ((g : ℤ) ^ 2 * (4 * (b : ℤ) ^ 3 - a ^ 3) - (4 * b - a)) = 0 := by
      rw [show (x : ℤ) = g * b from by exact_mod_cast hx_eq,
        show (y : ℤ) = g * a from by exact_mod_cast hy_eq] at h; linear_combination h
    rcases mul_eq_zero.mp hsub with h0 | h0 <;> [omega; linear_combination h0]
  simp only [c3RejectPair, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
  have hgsq : (1 : ℤ) ≤ (g : ℤ) ^ 2 := by zify at hg; nlinarith only [hg]
  rcases hchk with ⟨hl, ((hc0 | hlt) | ⟨⟨hc0, hl4⟩, hopt⟩)⟩
  · nlinarith only [hd_eq, hl, hc0, sq_nonneg (g : ℤ)]
  · nlinarith only [hd_eq, hl, hlt, hgsq]
  · rcases (by omega : g = 1 ∨ 2 ≤ g) with hg1 | hg2
    · rw [hg1, one_mul] at hx_eq; rw [hg1] at hd_eq
      simp only [Nat.cast_one, one_pow, one_mul] at hd_eq; rcases hopt with hcl | hb3 <;> omega
    · have hg4 : (4 : ℤ) ≤ (g : ℤ) ^ 2 := by zify at hg2; nlinarith only [hg2]
      nlinarith only [hd_eq, hc0, hl4, hg4]

/-- Nonexistence of natural-number solutions `(m, n)` to `(C3)` with `2 ≤ n ≤ 10 ^ 8`. -/
theorem c3_no_nat_solution_le (m n : ℕ) (hn2 : 2 ≤ n) (hn : n ≤ 10 ^ 8) : ¬ IsEqCkNat 3 m n := by
  intro h; rw [isEqCkNat_three_iff (R := ℚ), isEqC3_iff_polyP3, polyP3_apply] at h
  exact c3_polyP3_no_nat (n + 1) (2 * m + 1) (by omega) (by omega) (by omega)
    (by rw [polyP3_apply]; exact_mod_cast h)

/-- Nonexistence of half-integer solutions `(p + 1/2, n)` to `(C3)` with `2 ≤ n ≤ 10 ^ 8`. -/
theorem c3_no_half_solution_le (p n : ℕ) (hn2 : 2 ≤ n) (hn : n ≤ 10 ^ 8) :
    ¬ IsEqC3 ((p : ℝ) + 1 / 2) n := by
  intro h; rw [isEqC3_iff_polyP3, polyP3_apply] at h
  exact c3_polyP3_no_nat (n + 1) (2 * p + 2) (by omega) (by omega) (by omega) (by
    exact_mod_cast (by rw [polyP3_apply]; push_cast; linear_combination h :
      ((polyP3 ((n + 1 : ℕ) : ℤ) ((2 * p + 2 : ℕ) : ℤ) : ℤ) : ℝ) = 0))

/-! ### `(C4)` Pell-Fermat Descent & Half-Integer Congruence -/

private def c4Seq : ℕ → ℕ × ℕ
  | 0 => (4, 1) | α + 1 => let r := c4Seq α; (3 * r.1 + 8 * r.2, r.1 + 3 * r.2)

private theorem c4_descent (v u : ℕ) (hv : 1 ≤ v) (hu : 1 ≤ u)
    (heq : (u : ℤ) ^ 2 = 8 * (v : ℤ) ^ 2 + 8) : ∃ α, (u, v) = c4Seq α := by
  induction v using Nat.strong_induction_on generalizing u with
  | ind v ih =>
    rcases (by omega : v = 1 ∨ v = 2 ∨ 3 ≤ v) with rfl | rfl | hv3
    · exact ⟨0, by rw [show u = 4 by zify at *; nlinarith only [heq, hu]]; rfl⟩
    · norm_num at heq
      rcases (by omega : u ≤ 6 ∨ 7 ≤ u) with h | h <;> (zify at *; nlinarith only [heq, h])
    · have h2v : 2 * v < u := by by_contra h; zify at *; nlinarith only [heq, h, hu, hv3]
      have h3v : u < 3 * v := by by_contra h; zify at *; nlinarith only [heq, h, hu, hv3]
      have h8v : 8 * v < 3 * u := by by_contra h; zify at *; nlinarith only [heq, h, hu, hv3]
      have heq' : ((3 * u - 8 * v : ℕ) : ℤ) ^ 2 = 8 * ((3 * v - u : ℕ) : ℤ) ^ 2 + 8 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; linear_combination heq
      obtain ⟨α, hα⟩ := ih (3 * v - u) (by omega) (3 * u - 8 * v) (by omega) (by omega) heq'
      exact ⟨α + 1, by simp only [c4Seq, ← hα]; ext <;> dsimp <;> omega⟩

private theorem c4Seq_fst_mono (α β : ℕ) (h : α ≤ β) : (c4Seq α).1 ≤ (c4Seq β).1 :=
  Nat.le_induction le_rfl (fun _ _ ih ↦ ih.trans (by simp [c4Seq]; omega)) β h

private def c4Sqs : List ℕ :=
  [26, 62, 151, 365, 883, 2132, 5147, 12428, 30003, 72435, 174875, 422187, 1019249, 2460686,
   5940622, 14341932, 34624488, 83590909]

/-- Nonexistence of natural-number solutions `(m, n)` to `(C4)` with `2 ≤ n ≤ 10 ^ 8`. -/
theorem c4_no_nat_solution_le (m n : ℕ) (hn2 : 2 ≤ n) (hn : n ≤ 10 ^ 8) : ¬ IsEqCkNat 4 m n := by
  intro h; rw [isEqCkNat_four_iff (R := ℚ), isEqC4_iff_polyP4, polyP4_eq_zero_iff_pell] at h
  set u : ℕ := (2 * n + 3) ^ 2 - 5; set v : ℕ := 2 * (m + 1) ^ 2 - 1
  have hu6 : 6 ≤ (2 * n + 3) ^ 2 := by nlinarith only [hn2]
  have hv1_sq : 1 ≤ 2 * (m + 1) ^ 2 := by have := Nat.one_le_pow 2 (m + 1) (by omega); omega
  have heq : (u : ℤ) ^ 2 = 8 * (v : ℤ) ^ 2 + 8 := by
    exact_mod_cast (by
      dsimp [u, v]; rw [Nat.cast_sub (by omega : 5 ≤ _), Nat.cast_sub hv1_sq]; push_cast; exact h :
      ((u : ℤ) : ℚ) ^ 2 = 8 * ((v : ℤ) : ℚ) ^ 2 + 8)
  obtain ⟨α, hα⟩ := c4_descent v u (by dsimp [v]; omega) (by dsimp [u]; omega) heq
  have hu_le : u ≤ (2 * 10 ^ 8 + 3) ^ 2 - 5 := by
    have := Nat.pow_le_pow_left (by omega : 2 * n + 3 ≤ 2 * 10 ^ 8 + 3) 2; dsimp [u]; omega
  have hα_lt : α < 21 := by
    by_contra hge; have h21 : (2 * 10 ^ 8 + 3) ^ 2 - 5 < (c4Seq 21).1 := by decide
    have := c4Seq_fst_mono 21 α (not_lt.mp hge); have := congrArg Prod.fst hα; omega
  rcases (by omega : α ≤ 1 ∨ α = 2 ∨ (3 ≤ α ∧ α < 21)) with hα1 | rfl | ⟨hα3, hα21⟩
  · have : (2 * n + 3) ^ 2 ≤ 25 := by
      have := c4Seq_fst_mono α 1 hα1; have := congrArg Prod.fst hα; dsimp [u, c4Seq] at *; omega
    nlinarith only [this, hn2]
  · have hsq : (m + 1) ^ 2 = 21 := by
      have := congrArg Prod.snd hα; dsimp [v, c4Seq] at this; omega
    rcases (by omega : m ≤ 3 ∨ 4 ≤ m) with h1 | h1 <;> nlinarith only [hsq, h1]
  · have hchk : (List.range 18).all (fun i ↦ let u0 := (c4Seq (i + 3)).1 + 5
        let s := c4Sqs.getD i 0; decide (s * s < u0) && decide (u0 < (s + 1) * (s + 1))) = true :=
      by decide
    have hc := (List.all_eq_true.mp hchk) (α - 3) (List.mem_range.mpr (by omega))
    simp only [Nat.sub_add_cancel hα3, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hu_eq : (c4Seq α).1 + 5 = (2 * n + 3) ^ 2 := by
      have := congrArg Prod.fst hα; dsimp [u] at this; omega
    rcases (by omega : 2 * n + 3 ≤ c4Sqs.getD (α - 3) 0 ∨
        c4Sqs.getD (α - 3) 0 + 1 ≤ 2 * n + 3) with hx | hx <;>
      nlinarith only [hu_eq, hc.1, hc.2, hx]

/-- Unconditional nonexistence of half-integer solutions `(p + 1/2, n)` to `(C4)`. -/
theorem c4_no_half_solution (p n : ℕ) : ¬ IsEqC4 ((p : ℝ) + 1 / 2) n := by
  intro h; rw [isEqC4_iff_polyP4, polyP4_eq_zero_iff_pell] at h
  have hze : ((2 * (n : ℤ) + 3) ^ 2 - 5) ^ 2 = 2 * ((2 * (p : ℤ) + 3) ^ 2 - 2) ^ 2 + 8 := by
    exact_mod_cast (by push_cast; linear_combination h :
      (((2 * (n : ℤ) + 3) ^ 2 - 5) ^ 2 : ℝ) = 2 * ((2 * (p : ℤ) + 3) ^ 2 - 2) ^ 2 + 8)
  have hk : ((2 * (n : ℤ) + 3) ^ 2 - 5) = 2 * (2 * (n : ℤ) ^ 2 + 6 * n + 2) := by ring
  have hl : ((2 * (p : ℤ) + 3) ^ 2 - 2) = 2 * (2 * (p : ℤ) ^ 2 + 6 * p + 3) + 1 := by ring
  have hmod := congrArg (· % 4) hze; rw [hk, hl] at hmod; ring_nf at hmod; omega

/-! ### `(C5)` Bounded Search (`2 ≤ n ≤ 10 ^ 8`) -/

private def c5CF : List ℕ := [1, 1, 2, 1, 6, 3, 1, 1, 1, 12, 2, 2, 6, 1, 1, 1, 3, 105]

private def c5CheckD (A B C0 : ℤ) (b : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if 0 < (d : ℤ) ^ 2 * A + B && 0 < C0 then true
    else if d * b < 8 || A * (d : ℤ) ^ 4 + B * (d : ℤ) ^ 2 + C0 != 0 then
      c5CheckD A B C0 b fuel (d + 1)
    else false

private def c5RejectPair (a b : ℕ) : Bool :=
  let aZ : ℤ := a; let bZ : ℤ := b
  decide (16 * bZ ^ 5 - aZ ^ 5 ≤ 0) ||
    c5CheckD (16 * bZ ^ 5 - aZ ^ 5) (10 * aZ ^ 3 - 80 * bZ ^ 3) (64 * bZ - 9 * aZ) b 10 1

private theorem c5_checkD_false {A B C0 : ℤ} {b d fuel : ℕ} (hA : 0 < A) (hd : 1 ≤ d)
    (hx : 8 ≤ d * b) (heq : A * (d : ℤ) ^ 4 + B * (d : ℤ) ^ 2 + C0 = 0)
    (hchk : c5CheckD A B C0 b fuel 1 = true) : False := by
  suffices ∀ k lo : ℕ, 1 ≤ lo → lo ≤ d → c5CheckD A B C0 b k lo = true → False from
    this fuel 1 (by omega) hd hchk
  intro k; induction k with
  | zero => intro _ _ _ h; simp [c5CheckD] at h
  | succ k ih =>
    intro lo hlo1 hlo_d hk
    simp only [c5CheckD, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hk
    split_ifs at hk with hpos hmiss
    · have : (lo : ℤ) ^ 2 ≤ (d : ℤ) ^ 2 := by nlinarith only [hlo1, hlo_d]
      have h1 : 0 < (d : ℤ) ^ 2 * A + B := by nlinarith only [hpos.1, hA, this]
      nlinarith only [hpos.2, h1, hd, heq]
    · rcases (by omega : lo = d ∨ lo + 1 ≤ d) with rfl | hlt
      · rcases hmiss with _ | hne <;> [omega; exact hne heq]
      · exact ih (lo + 1) (by omega) hlt hk

private theorem quintic_mono {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {c d z1 z2 : R} (hd : 0 ≤ d) (hz : 0 ≤ z1) (hc1 : c ≤ z1 ^ 2) (h12 : z1 ≤ z2) :
    z1 ^ 5 - c * z1 ^ 3 + d * z1 ≤ z2 ^ 5 - c * z2 ^ 3 + d * z2 := by
  have hc2 : 0 ≤ z2 ^ 2 - c := sub_nonneg.mpr (hc1.trans (pow_le_pow_left₀ hz h12 2))
  have h2 : 0 ≤ z2 := hz.trans h12
  linarith [mul_nonneg (sub_nonneg.mpr h12) (by positivity :
    0 ≤ (z2 ^ 2 + z2 * z1 + z1 ^ 2) * (z2 ^ 2 - c) + z2 * z1 ^ 3 + z1 ^ 4 + d),
    show (z2 ^ 5 - c * z2 ^ 3 + d * z2) - (z1 ^ 5 - c * z1 ^ 3 + d * z1) =
      (z2 - z1) * ((z2 ^ 2 + z2 * z1 + z1 ^ 2) * (z2 ^ 2 - c) + z2 * z1 ^ 3 + z1 ^ 4 + d) by
      ring]

private theorem c5_rpow_bounds (r : ℝ) (hr_pos : 0 < r) (hr5 : r ^ 5 = 16) (x y : ℕ)
    (hx8 : 8 ≤ x) (hy : 1 ≤ y)
    (hxy : (y : ℤ) ^ 5 - 10 * y ^ 3 + 9 * y = 16 * (x : ℤ) ^ 5 - 80 * x ^ 3 + 64 * x) :
    (y : ℝ) < r * x ∧ |r - (y : ℝ) / x| < ((7 : ℕ) : ℝ) / (10 : ℕ) / (x : ℝ) ^ 2 := by
  have hxZ : (8 : ℤ) ≤ x := by exact_mod_cast hx8
  have hy4 : 4 ≤ y := by
    by_contra hle
    have h1 : (y : ℤ) ^ 5 - 10 * y ^ 3 + 9 * y ≤ 0 := by interval_cases y <;> norm_num
    have h2 : 0 < 16 * (x : ℤ) * (x ^ 2 - 1) * (x ^ 2 - 4) :=
      mul_pos (mul_pos (by omega) (by nlinarith only [hxZ])) (by nlinarith only [hxZ])
    linarith [show 16 * (x : ℤ) ^ 5 - 80 * x ^ 3 + 64 * x =
      16 * x * (x ^ 2 - 1) * (x ^ 2 - 4) by ring]
  let c : ℝ := 12 / 7
  have hr_lo : c < r := lt_of_pow_lt_pow_left₀ 5 hr_pos.le (by rw [hr5]; dsimp [c]; norm_num)
  have hr_hi : r < (7 / 4 : ℝ) := lt_of_pow_lt_pow_left₀ 5 (by norm_num) (by rw [hr5]; norm_num)
  have hxR_pos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hxyR : (y : ℝ) ^ 5 - 10 * y ^ 3 + 9 * y = 16 * (x : ℝ) ^ 5 - 80 * x ^ 3 + 64 * x := by
    exact_mod_cast hxy
  have hyR_lo : c * x < y := by
    by_contra hle; have h4 : (4 : ℝ) ≤ y := by exact_mod_cast hy4
    have hm := quintic_mono (by norm_num : (0 : ℝ) ≤ 9) (by positivity)
      (by nlinarith only [h4] : (10 : ℝ) ≤ (y : ℝ) ^ 2) (not_lt.mp hle)
    have hx2 : (64 : ℝ) ≤ x ^ 2 := by exact_mod_cast (by nlinarith only [hxZ] : (64 : ℤ) ≤ x ^ 2)
    have hP : 0 < x * ((16 - c ^ 5) * x ^ 4 - (80 - 10 * c ^ 3) * x ^ 2 + (64 - 9 * c)) :=
      mul_pos hxR_pos (by dsimp [c] at *; nlinarith only [hx2, sq_pos_of_pos hxR_pos])
    linarith [show 16 * (x : ℝ) ^ 5 - 80 * x ^ 3 + 64 * x -
      ((c * x) ^ 5 - 10 * (c * x) ^ 3 + 9 * (c * x)) =
      x * ((16 - c ^ 5) * x ^ 4 - (80 - 10 * c ^ 3) * x ^ 2 + (64 - 9 * c)) by ring]
  have hyR_hi : (y : ℝ) < r * x := by
    by_contra hle; have hxR8 : (8 : ℝ) ≤ x := by exact_mod_cast hx8
    have h1 : 4 ≤ r * x := by dsimp [c] at hr_lo; nlinarith only [hr_lo, hxR8]
    have hg_mono := quintic_mono (by norm_num : (0 : ℝ) ≤ 9) (by linarith)
      (by nlinarith only [h1] : (10 : ℝ) ≤ (r * x) ^ 2) (not_lt.mp hle)
    have hr3 : r ^ 3 < 6 := by
      have := pow_lt_pow_left₀ hr_hi hr_pos.le (by norm_num : 3 ≠ 0); norm_num at this; linarith
    have hr3_mul : 10 * (r * x) ^ 3 < 60 * x ^ 3 := by
      rw [mul_pow]; nlinarith only [hr3, pow_pos hxR_pos 3]
    have hx64 : (64 : ℝ) * x ≤ x ^ 3 :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hxR8] : (64 : ℝ) ≤ x ^ 2) hxR_pos.le
    have hrx5 : (r * x) ^ 5 = 16 * x ^ 5 := by rw [mul_pow, hr5]
    linarith [pow_pos hxR_pos 3]
  refine ⟨hyR_hi, ?_⟩
  let S : ℝ := (r * x) ^ 4 + (r * x) ^ 3 * y + (r * x) ^ 2 * y ^ 2 + r * x * y ^ 3 + y ^ 4
  have hnum : 80 * (x : ℝ) ^ 3 - 10 * y ^ 3 - 64 * x + 9 * y < 30 * x ^ 3 := by
    have h9y : 9 * (y : ℝ) < 64 * x := by nlinarith only [hyR_hi, hr_hi, hxR_pos]
    have hy3 : c ^ 3 * x ^ 3 < y ^ 3 := by
      have := pow_lt_pow_left₀ hyR_lo (by dsimp [c]; positivity) (by norm_num : 3 ≠ 0)
      rw [mul_pow] at this; exact this
    dsimp [c] at hy3; nlinarith only [h9y, hy3, pow_pos hxR_pos 3]
  have hden : 43 * (x : ℝ) ^ 4 < S := by
    have ha : c * x < r * x := mul_lt_mul_of_pos_right hr_lo hxR_pos
    have h43 : (43 : ℝ) * x ^ 4 ≤ 5 * (c * x) ^ 4 := by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by dsimp [c]; norm_num) (pow_pos hxR_pos 4).le
    dsimp [S]; linarith [show (c * x) ^ 4 < (r * x) ^ 4 by gcongr,
      show (c * x) ^ 3 * (c * x) < (r * x) ^ 3 * y by gcongr,
      show (c * x) ^ 2 * (c * x) ^ 2 < (r * x) ^ 2 * y ^ 2 by gcongr,
      show (c * x) * (c * x) ^ 3 < r * x * y ^ 3 by gcongr, show (c * x) ^ 4 < y ^ 4 by gcongr]
  have hden_ne : S ≠ 0 := by dsimp [S]; positivity
  rw [abs_of_pos (by rw [sub_pos, div_lt_iff₀ hxR_pos]; exact hyR_hi),
    show r - (y : ℝ) / x = (80 * x ^ 3 - 10 * y ^ 3 - 64 * x + 9 * y) / (x * S) by
      field_simp; dsimp [S]; linear_combination (x : ℝ) ^ 5 * hr5 - hxyR]
  push_cast; exact frac_bound_sq (A := 30 * x ^ 3) hxR_pos (by positivity) (by norm_num)
    (by norm_num) hnum hden (by have := pow_pos hxR_pos 5; linarith)

private theorem c5_polyP5_no_nat (x y : ℕ) (hx4 : 4 ≤ x) (hx : x ≤ 10 ^ 8 + 2) (hy : 1 ≤ y)
    (h : polyP5 (x : ℤ) (y : ℤ) = 0) : False := by
  rw [polyP5_apply] at h
  have hxy : (y : ℤ) ^ 5 - 10 * y ^ 3 + 9 * y = 16 * (x : ℤ) ^ 5 - 80 * x ^ 3 + 64 * x := by
    linear_combination -h
  rcases (by omega : x ≤ 7 ∨ 8 ≤ x) with hx7 | hx8
  · have hy13 : y ≤ 13 := by
      by_contra hge
      have hm := quintic_mono (by norm_num : (0 : ℤ) ≤ 9) (by norm_num)
        (by norm_num : (10 : ℤ) ≤ 14 ^ 2) (by omega : (14 : ℤ) ≤ y)
      have hx3 : 0 ≤ (x : ℤ) ^ 3 := by positivity
      have hpow : (x : ℤ) ^ 5 ≤ 7 ^ 5 := pow_le_pow_left₀ (by omega) (by exact_mod_cast hx7) 5
      linarith
    have hN : 16 * x ^ 5 + 10 * y ^ 3 + 64 * x = y ^ 5 + 80 * x ^ 3 + 9 * y := by
      exact_mod_cast (by push_cast; linear_combination h :
        ((16 * x ^ 5 + 10 * y ^ 3 + 64 * x : ℕ) : ℤ) = (y ^ 5 + 80 * x ^ 3 + 9 * y : ℕ))
    have hall : (List.range 8).all (fun x0 ↦ (List.range 14).all (fun y0 ↦
        decide (x0 < 4) ||
        (16 * x0 ^ 5 + 10 * y0 ^ 3 + 64 * x0 != y0 ^ 5 + 80 * x0 ^ 3 + 9 * y0))) = true := by
      decide
    have h2 := (List.all_eq_true.mp ((List.all_eq_true.mp hall) x (List.mem_range.mpr (by omega))))
      y (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h2; omega
  · let r : ℝ := (16 : ℝ) ^ ((1 : ℝ) / 5)
    have hr5 : r ^ 5 = 16 := rpow_root_pow (by norm_num) (by norm_num)
    obtain ⟨hy_lt_rx, happrox⟩ :=
      c5_rpow_bounds r (Real.rpow_pos_of_pos (by norm_num) _) hr5 x y hx8 hy hxy
    obtain ⟨hg, hx_eq, hy_eq, hchk⟩ := worley_of_rat (by norm_num) (by norm_num)
      (by omega) (by omega) (by omega)
      (by decide : worleyCheck 16 5 c5CF 17 7 10 c5RejectPair = true) x y (by omega) hy
      (hx.trans_lt (by decide : 10 ^ 8 + 2 < cfQ (listAt c5CF) 18)) happrox
    set g := Nat.gcd y x; set a := y / g; set b := x / g
    change x = g * b at hx_eq; change y = g * a at hy_eq; change c5RejectPair a b = true at hchk
    have hpoly_g : (g : ℤ) * ((16 * (b : ℤ) ^ 5 - a ^ 5) * (g : ℤ) ^ 4 +
        (10 * (a : ℤ) ^ 3 - 80 * b ^ 3) * (g : ℤ) ^ 2 + (64 * b - 9 * a)) = 0 := by
      rw [show (x : ℤ) = g * b from by exact_mod_cast hx_eq,
        show (y : ℤ) = g * a from by exact_mod_cast hy_eq] at h; linear_combination h
    have hA_pos : 0 < 16 * (b : ℤ) ^ 5 - a ^ 5 := by
      have hg_pos : (0 : ℝ) < g := by exact_mod_cast hg
      have h5 : (a : ℝ) < r * b := by
        refine lt_of_mul_lt_mul_left ?_ hg_pos.le
        calc (g : ℝ) * a = y := by exact_mod_cast hy_eq.symm
          _ < r * x := hy_lt_rx
          _ = g * (r * b) := by rw [show (x : ℝ) = g * b from by exact_mod_cast hx_eq]; ring
      have ha5 := pow_lt_pow_left₀ h5 (by positivity) (by norm_num : 5 ≠ 0)
      rw [mul_pow, hr5] at ha5; exact_mod_cast (by linarith : (0 : ℝ) < 16 * (b : ℝ) ^ 5 - a ^ 5)
    rcases mul_eq_zero.mp hpoly_g with hg0 | heq_g
    · omega
    · simp only [c5RejectPair, Bool.or_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with hA0 | hD
      · omega
      · exact c5_checkD_false hA_pos hg (by rw [← hx_eq]; exact hx8) heq_g hD

/-- Nonexistence of natural-number solutions `(m, n)` to `(C5)` with `2 ≤ n ≤ 10 ^ 8`. -/
theorem c5_no_nat_solution_le (m n : ℕ) (hn2 : 2 ≤ n) (hn : n ≤ 10 ^ 8) : ¬ IsEqCkNat 5 m n := by
  intro h; rw [isEqCkNat_five_iff (R := ℚ), isEqC5_iff_polyP5, polyP5_apply] at h
  exact c5_polyP5_no_nat (n + 2) (2 * m + 3) (by omega) (by omega) (by omega)
    (by rw [polyP5_apply]; exact_mod_cast h)

/-- Nonexistence of half-integer solutions `(p + 1/2, n)` to `(C5)` with `2 ≤ n ≤ 10 ^ 8`. -/
theorem c5_no_half_solution_le (p n : ℕ) (hn2 : 2 ≤ n) (hn : n ≤ 10 ^ 8) :
    ¬ IsEqC5 ((p : ℝ) + 1 / 2) n := by
  intro h; rw [isEqC5_iff_polyP5, polyP5_apply] at h
  exact c5_polyP5_no_nat (n + 2) (2 * p + 4) (by omega) (by omega) (by omega) (by
    exact_mod_cast (by rw [polyP5_apply]; push_cast; linear_combination h :
      ((polyP5 ((n + 2 : ℕ) : ℤ) ((2 * p + 4 : ℕ) : ℤ) : ℤ) : ℝ) = 0))

/-! ### `(C6)` Bounded Search (`v ≤ 10 ^ 8` and `n ≤ 10 ^ 8`) -/

private def c6CF : List ℕ := [1, 8, 6, 31, 1, 2, 2, 2, 10, 3, 1, 9, 1, 2, 8]

private def c6RejectPair (a b : ℕ) : Bool :=
  ([1, 3, 5, 15] : List ℕ).all fun g ↦
    let x : ℤ := g * a; let y : ℤ := g * b
    decide (g * b < 25) ||
      decide (x ^ 6 - 2 * y ^ 6 - 35 * x ^ 4 + 40 * y ^ 4 + 259 * x ^ 2 - 128 * y ^ 2 - 225 ≠ 0)

private theorem c6_cubic_mono {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {u1 u2 : R} (h1 : 25 ≤ u1) (h12 : u1 ≤ u2) :
    u1 ^ 3 - 35 * u1 ^ 2 + 259 * u1 ≤ u2 ^ 3 - 35 * u2 ^ 2 + 259 * u2 := by
  let d1 := u1 - 25; let d2 := u2 - 25
  have hd1 : 0 ≤ d1 := sub_nonneg.mpr h1; have hd2 : 0 ≤ d2 := sub_nonneg.mpr (h1.trans h12)
  linarith [mul_nonneg (sub_nonneg.mpr h12)
    (by positivity : 0 ≤ d2 ^ 2 + d2 * d1 + d1 ^ 2 + 40 * (d2 + d1) + 384),
    show (u2 ^ 3 - 35 * u2 ^ 2 + 259 * u2) - (u1 ^ 3 - 35 * u1 ^ 2 + 259 * u1) =
      (u2 - u1) * (d2 ^ 2 + d2 * d1 + d1 ^ 2 + 40 * (d2 + d1) + 384) by dsimp [d1, d2]; ring]

private theorem c6_rpow_approx (r : ℝ) (hr_pos : 0 < r) (hr6 : r ^ 6 = 2)
    (x y : ℕ) (hx : 5 ≤ x) (hy25 : 25 ≤ y)
    (hxy : (x : ℤ) ^ 6 - 35 * x ^ 4 + 259 * x ^ 2 =
      2 * (y : ℤ) ^ 6 - 40 * y ^ 4 + 128 * y ^ 2 + 225) :
    |r - (x : ℝ) / y| < ((5 : ℕ) : ℝ) / (3 : ℕ) / (y : ℝ) ^ 2 := by
  have hr_lo : (11 / 10 : ℝ) < r := lt_of_pow_lt_pow_left₀ 6 hr_pos.le (by rw [hr6]; norm_num)
  have hr_hi : r < (9 / 8 : ℝ) := lt_of_pow_lt_pow_left₀ 6 (by norm_num) (by rw [hr6]; norm_num)
  have hyR25 : (25 : ℝ) ≤ y := by exact_mod_cast hy25
  have hyR_pos : (0 : ℝ) < y := by positivity
  have hxyR : (x : ℝ) ^ 6 - 35 * x ^ 4 + 259 * x ^ 2 =
      2 * (y : ℝ) ^ 6 - 40 * y ^ 4 + 128 * y ^ 2 + 225 := by exact_mod_cast hxy
  have hcub : ∀ z : ℝ, z ^ 6 - 35 * z ^ 4 + 259 * z ^ 2 =
      (z ^ 2) ^ 3 - 35 * (z ^ 2) ^ 2 + 259 * (z ^ 2) := fun z ↦ by ring
  have hy2 : (625 : ℝ) ≤ y ^ 2 := by nlinarith only [hyR25]
  have hxR_lo : r * y < x := by
    by_contra hle; have hx5 : (5 : ℝ) ≤ x := by exact_mod_cast hx
    have hm := c6_cubic_mono (by nlinarith only [hx5] : (25 : ℝ) ≤ (x : ℝ) ^ 2)
      (pow_le_pow_left₀ (by positivity) (not_lt.mp hle) 2)
    have hr4 : (14641 / 10000 : ℝ) < r ^ 4 := by
      have := pow_lt_pow_left₀ hr_lo (by positivity) (by norm_num : 4 ≠ 0)
      norm_num at this; linarith
    have hr2 : r ^ 2 < (81 / 64 : ℝ) := by
      have := pow_lt_pow_left₀ hr_hi hr_pos.le (by norm_num : 2 ≠ 0); norm_num at this; linarith
    have hry6 : (r * y) ^ 6 = 2 * y ^ 6 := by rw [mul_pow, hr6]
    have hry4 : 11 * (y : ℝ) ^ 4 < (35 * r ^ 4 - 40) * y ^ 4 :=
      mul_lt_mul_of_pos_right (by linarith) (pow_pos hyR_pos 4)
    have hry2 : (259 * r ^ 2 - 128) * (y : ℝ) ^ 2 < 200 * y ^ 2 :=
      mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_pos hyR_pos)
    have hy42 : 200 * (y : ℝ) ^ 2 < 11 * y ^ 4 := by nlinarith only [hy2, sq_pos_of_pos hyR_pos]
    linarith [hcub x, hcub (r * y), show (r * y) ^ 4 = r ^ 4 * y ^ 4 by ring,
      show (r * y) ^ 2 = r ^ 2 * y ^ 2 by ring]
  have hxR_hi : (x : ℝ) < (9 / 8 : ℝ) * y := by
    by_contra hle
    have hm := c6_cubic_mono (by nlinarith only [hyR25] : (25 : ℝ) ≤ ((9 / 8 : ℝ) * y) ^ 2)
      (pow_le_pow_left₀ (by positivity) (not_lt.mp hle) 2)
    have hdif : 8 ^ 6 * (((9 / 8 : ℝ) * y) ^ 6 - 35 * ((9 / 8 : ℝ) * y) ^ 4 +
        259 * ((9 / 8 : ℝ) * y) ^ 2 - (2 * y ^ 6 - 40 * y ^ 4 + 128 * y ^ 2 + 225)) =
        7153 * y ^ 6 - 4210880 * y ^ 4 + 52375552 * y ^ 2 - 58982400 := by ring
    have hy4 : 625 * (y : ℝ) ^ 4 ≤ y ^ 6 := by nlinarith only [hy2, pow_pos hyR_pos 4]
    have h0 : 0 < 7153 * (y : ℝ) ^ 6 - 4210880 * y ^ 4 + 52375552 * y ^ 2 - 58982400 := by
      nlinarith only [hy4, hy2, pow_pos hyR_pos 4, sq_nonneg (y : ℝ)]
    linarith [hcub ((9 / 8 : ℝ) * y), hcub x]
  let S : ℝ := x ^ 5 + x ^ 4 * (r * y) + x ^ 3 * (r * y) ^ 2 +
    x ^ 2 * (r * y) ^ 3 + x * (r * y) ^ 4 + (r * y) ^ 5
  have hnum : (x : ℝ) ^ 6 - 2 * y ^ 6 < (161 / 10 : ℝ) * y ^ 4 := by
    have hr_lt_x : (y : ℝ) < x := by nlinarith only [hr_lo, hxR_lo, hyR_pos]
    have h259 : 0 < 259 * (x : ℝ) ^ 2 - 128 * y ^ 2 - 225 := by nlinarith only [hr_lt_x, hyR25]
    have hx4 : (x : ℝ) ^ 4 < (9 / 8 : ℝ) ^ 4 * y ^ 4 := by
      have := pow_lt_pow_left₀ hxR_hi (by positivity) (by norm_num : 4 ≠ 0)
      rw [mul_pow] at this; exact this
    nlinarith only [hxyR, h259, hx4, pow_pos hyR_pos 4]
  have hden : (966 / 100 : ℝ) * y ^ 5 < S := by
    let b : ℝ := (11 / 10 : ℝ) * y
    have hb : b < r * y := mul_lt_mul_of_pos_right hr_lo hyR_pos
    have ha : b < x := hb.trans hxR_lo; have hb_nn : 0 ≤ b := by dsimp [b]; positivity
    have h966 : (966 / 100 : ℝ) * y ^ 5 ≤ 6 * b ^ 5 := by
      dsimp [b]; rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (pow_pos hyR_pos 5).le
    dsimp [S]; linarith [show b ^ 5 < (x : ℝ) ^ 5 by gcongr,
      show b ^ 4 * b < x ^ 4 * (r * y) by gcongr,
      show b ^ 3 * b ^ 2 < x ^ 3 * (r * y) ^ 2 by gcongr,
      show b ^ 2 * b ^ 3 < x ^ 2 * (r * y) ^ 3 by gcongr,
      show b * b ^ 4 < x * (r * y) ^ 4 by gcongr, show b ^ 5 < (r * y) ^ 5 by gcongr]
  have hden_ne : S ≠ 0 := by dsimp [S]; positivity
  rw [abs_of_neg (by rw [sub_neg, lt_div_iff₀ hyR_pos]; exact hxR_lo), neg_sub,
    show (x : ℝ) / y - r = ((x : ℝ) ^ 6 - 2 * y ^ 6) / (y * S) by
      field_simp; dsimp [S]; linear_combination -(y : ℝ) ^ 6 * hr6]
  have hAB1 : ((161 / 10 : ℝ) * y ^ 4) * (3 * y ^ 2) = 483 / 10 * y ^ 6 := by ring
  have hAB2 : (5 : ℝ) * (y * ((966 / 100 : ℝ) * y ^ 5)) = 483 / 10 * y ^ 6 := by ring
  push_cast; exact frac_bound_sq (A := (161 / 10 : ℝ) * y ^ 4) hyR_pos (by positivity) (by norm_num)
    (by norm_num) hnum hden (by linarith [hAB1, hAB2])

private theorem c6_y_lt_x (x y : ℕ) (hx : 5 ≤ x) (hy25 : 25 ≤ y)
    (h : polyP6 (x : ℤ) (y : ℤ) = 0) : y < x := by
  by_contra hle
  have hxy : x ≤ y := not_lt.mp hle
  have hx25 : (25 : ℤ) ≤ (x : ℤ) ^ 2 := by zify at hx; nlinarith only [hx]
  have hxy2 : (x : ℤ) ^ 2 ≤ (y : ℤ) ^ 2 := by
    have : (x : ℤ) ≤ y := by exact_mod_cast hxy
    nlinarith only [this, hx]
  have hm := c6_cubic_mono hx25 hxy2
  have hy25Z : (25 : ℤ) ≤ y := by exact_mod_cast hy25
  have hy2 : (625 : ℤ) ≤ (y : ℤ) ^ 2 := by nlinarith only [hy25Z]
  have hy4 : (625 : ℤ) * (y : ℤ) ^ 2 ≤ (y : ℤ) ^ 4 := by nlinarith only [hy2]
  have hy6 : (625 : ℤ) * (y : ℤ) ^ 4 ≤ (y : ℤ) ^ 6 := by nlinarith only [hy2, hy4]
  rw [polyP6_apply] at h
  have hcub : ∀ z : ℤ, z ^ 6 - 35 * z ^ 4 + 259 * z ^ 2 =
      (z ^ 2) ^ 3 - 35 * (z ^ 2) ^ 2 + 259 * (z ^ 2) := fun z ↦ by ring
  linarith [hcub (x : ℤ), hcub (y : ℤ)]

private theorem c6_polyP6_classify (x y : ℕ) (hx : 5 ≤ x) (hy4 : 4 ≤ y)
    (hy : y ≤ 2 * 10 ^ 8 + 5) (h : polyP6 (x : ℤ) (y : ℤ) = 0) :
    (x = 5 ∧ y = 4) ∨ (x = 7 ∧ y = 6) ∨ (x = 27 ∧ y = 24) := by
  rw [polyP6_apply] at h
  have hxy : (x : ℤ) ^ 6 - 35 * x ^ 4 + 259 * x ^ 2 =
      2 * (y : ℤ) ^ 6 - 40 * y ^ 4 + 128 * y ^ 2 + 225 := by linear_combination h
  rcases (by omega : y ≤ 24 ∨ 25 ≤ y) with hy24 | hy25
  · have hx28 : x < 28 := by
      by_contra hle
      have hm := c6_cubic_mono (by norm_num : (25 : ℤ) ≤ 28 ^ 2)
        (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast not_lt.mp hle : (28 : ℤ) ≤ x) 2)
      have hy6 : (y : ℤ) ^ 6 ≤ 24 ^ 6 := pow_le_pow_left₀ (by omega) (by exact_mod_cast hy24) 6
      have hy2 : (y : ℤ) ^ 2 ≤ 24 ^ 2 := pow_le_pow_left₀ (by omega) (by exact_mod_cast hy24) 2
      have hy4_nn : 0 ≤ (y : ℤ) ^ 4 := by positivity
      linarith [show (x : ℤ) ^ 6 - 35 * x ^ 4 + 259 * x ^ 2 =
        (x ^ 2) ^ 3 - 35 * (x ^ 2) ^ 2 + 259 * (x ^ 2) by ring]
    have hN : x ^ 6 + 40 * y ^ 4 + 259 * x ^ 2 = 2 * y ^ 6 + 35 * x ^ 4 + 128 * y ^ 2 + 225 := by
      exact_mod_cast (by push_cast; linear_combination h :
        ((x ^ 6 + 40 * y ^ 4 + 259 * x ^ 2 : ℕ) : ℤ) =
          (2 * y ^ 6 + 35 * x ^ 4 + 128 * y ^ 2 + 225 : ℕ))
    have hsols : (List.range 25).all (fun y0 ↦ decide (y0 < 4) || (List.range 28).all (fun x0 ↦
        decide (x0 < 5) ||
        (x0 ^ 6 + 40 * y0 ^ 4 + 259 * x0 ^ 2 != 2 * y0 ^ 6 + 35 * x0 ^ 4 + 128 * y0 ^ 2 + 225) ||
        decide ((x0 = 5 ∧ y0 = 4) ∨ (x0 = 7 ∧ y0 = 6) ∨ (x0 = 27 ∧ y0 = 24)))) = true := by
      decide
    have h1 := (List.all_eq_true.mp hsols) y (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at h1
    rcases h1.resolve_left (by omega) x (List.mem_range.mpr hx28) with ((hx5 | hne) | hok) <;>
      [omega; exact absurd hN hne; exact hok]
  · exfalso
    have happrox := c6_rpow_approx ((2 : ℝ) ^ ((1 : ℝ) / 6)) (Real.rpow_pos_of_pos (by norm_num) _)
      (rpow_root_pow (by norm_num) (by norm_num)) x y hx hy25 hxy
    obtain ⟨hg, hy_eq, hx_eq, hchk⟩ := worley_of_rat (by norm_num) (by norm_num)
      (by omega) (by omega) (by omega)
      (by decide : worleyCheck 2 6 c6CF 14 5 3 c6RejectPair = true) y x (by omega) (by omega)
      (hy.trans_lt (by decide : 2 * 10 ^ 8 + 5 < cfQ (listAt c6CF) 15)) happrox
    set g := Nat.gcd x y; set a := x / g; set b := y / g
    change x = g * a at hx_eq; change y = g * b at hy_eq; change c6RejectPair a b = true at hchk
    have hg_sq : g ^ 2 ∣ 225 := by
      have hg2Z : (g : ℤ) ^ 2 ∣ 225 := ⟨(g : ℤ) ^ 4 * (a ^ 6 - 2 * b ^ 6) - 35 * g ^ 2 * a ^ 4 +
          40 * g ^ 2 * b ^ 4 + 259 * a ^ 2 - 128 * b ^ 2, by
        rw [show (x : ℤ) = g * a from by exact_mod_cast hx_eq,
          show (y : ℤ) = g * b from by exact_mod_cast hy_eq] at h; linear_combination -h⟩
      exact Int.natCast_dvd_natCast.mp (by exact_mod_cast hg2Z)
    have hg_mem : g ∈ ([1, 3, 5, 15] : List ℕ) := by
      have hg_le15 : g ≤ 15 := by have := Nat.le_of_dvd (by norm_num) hg_sq; nlinarith only [this]
      have hdiv : (List.range 16).all (fun g0 ↦
          decide (¬ (g0 ^ 2 ∣ 225)) || decide (g0 ∈ ([1, 3, 5, 15] : List ℕ))) = true := by decide
      have hmem := (List.all_eq_true.mp hdiv) g (List.mem_range.mpr (by omega))
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hmem
      exact hmem.resolve_left (fun hc ↦ hc hg_sq)
    simp only [c6RejectPair, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk g hg_mem with hy_small | hne
    · rw [← hy_eq] at hy_small; omega
    · rw [← show (x : ℤ) = g * a from by exact_mod_cast hx_eq,
        ← show (y : ℤ) = g * b from by exact_mod_cast hy_eq] at hne; exact hne h

private theorem c6_polyP6_classify_of_x_le (x y : ℕ) (hx : 5 ≤ x) (hy4 : 4 ≤ y)
    (hx_ub : x ≤ 2 * 10 ^ 8 + 5) (h : polyP6 (x : ℤ) (y : ℤ) = 0) :
    (x = 5 ∧ y = 4) ∨ (x = 7 ∧ y = 6) ∨ (x = 27 ∧ y = 24) := by
  have hy_ub : y ≤ 2 * 10 ^ 8 + 5 := by
    rcases (by omega : y ≤ 24 ∨ 25 ≤ y) with hy24 | hy25
    · omega
    · exact (c6_y_lt_x x y hx hy25 h).le.trans hx_ub
  exact c6_polyP6_classify x y hx hy4 hy_ub h

/-- Complete classification of natural-number solutions `(m, n)` to `(C6)` for all `n ≤ 10 ^ 8`. -/
theorem c6_bounded_solutions_n_le (m n : ℕ) (hn : n ≤ 10 ^ 8) :
    IsEqCkNat 6 m n ↔ (n = 0 ∧ m = 0) ∨ (n = 1 ∧ m = 1) ∨ (n = 11 ∧ m = 10) := by
  constructor
  · intro h; rw [isEqCkNat_six_iff (R := ℚ), isEqC6_iff_polyP6, polyP6_apply] at h
    rcases c6_polyP6_classify_of_x_le (2 * n + 5) (2 * m + 4) (by omega) (by omega) (by omega)
      (by rw [polyP6_apply]; exact_mod_cast h) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> (rw [isEqCkNat_def]; decide)

/-- Unique nontrivial solution `(m, n) = (10, 11)` to `(C6)` in `m, n ≥ 2`, `n ≤ 10 ^ 8`, and
refutation of the claim at `Rama_bis.tex:311-312` of at least two nontrivial solutions in that
range after excluding `(0, 0)` and `(1, 1)`. -/
theorem c6_nontrivial_unique_le :
    (∃! p : ℕ × ℕ, 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ p.2 ≤ 10 ^ 8 ∧ IsEqCkNat 6 p.1 p.2) ∧
      ¬ ∃ p₁ p₂ : ℕ × ℕ, p₁ ≠ p₂ ∧
        2 ≤ p₁.1 ∧ 2 ≤ p₁.2 ∧ p₁.2 ≤ 10 ^ 8 ∧ IsEqCkNat 6 p₁.1 p₁.2 ∧
        2 ≤ p₂.1 ∧ 2 ≤ p₂.2 ∧ p₂.2 ≤ 10 ^ 8 ∧ IsEqCkNat 6 p₂.1 p₂.2 := by
  have huniq : ∀ p : ℕ × ℕ,
      (2 ≤ p.1 ∧ 2 ≤ p.2 ∧ p.2 ≤ 10 ^ 8 ∧ IsEqCkNat 6 p.1 p.2) ↔ p = (10, 11) := by
    rintro ⟨m, n⟩
    constructor
    · rintro ⟨hm, hn2, hn, h⟩
      rcases (c6_bounded_solutions_n_le m n hn).mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · rfl
    · rintro h; cases h; refine ⟨by omega, by omega, by omega, ?_⟩
      rw [isEqCkNat_def]; decide
  refine ⟨⟨(10, 11), (huniq (10, 11)).mpr rfl, fun p hp ↦ (huniq p).mp hp⟩, ?_⟩
  rintro ⟨p₁, p₂, hne, hm1, hn1, hn1b, heq1, hm2, hn2, hn2b, heq2⟩
  have e1 := (huniq p₁).mp ⟨hm1, hn1, hn1b, heq1⟩
  have e2 := (huniq p₂).mp ⟨hm2, hn2, hn2b, heq2⟩
  exact hne (e1.trans e2.symm)

/-- Complete classification of natural-number solutions `(m, n)` to `(C6)` with
`(2 * m + 4) ^ 2 ≤ 10 ^ 8`. -/
theorem c6_bounded_solutions (m n : ℕ) (hv : (2 * m + 4) ^ 2 ≤ 10 ^ 8) :
    IsEqCkNat 6 m n ↔ (n = 0 ∧ m = 0) ∨ (n = 1 ∧ m = 1) ∨ (n = 11 ∧ m = 10) := by
  constructor
  · intro h; rw [isEqCkNat_six_iff (R := ℚ), isEqC6_iff_polyP6, polyP6_apply] at h
    have hy : 2 * m + 4 ≤ 2 * 10 ^ 8 + 5 := by nlinarith only [hv]
    rcases c6_polyP6_classify (2 * n + 5) (2 * m + 4) (by omega) (by omega) hy
      (by rw [polyP6_apply]; exact_mod_cast h) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> (rw [isEqCkNat_def]; decide)

/-- Classification of positive natural-number solutions `(m, n)` to `(C6)` with
`(2 * m + 4) ^ 2 ≤ 10 ^ 8`, yielding only `(m, n) = (1, 1)` and `(10, 11)`. -/
theorem c6_bounded_pos_solutions (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hv : (2 * m + 4) ^ 2 ≤ 10 ^ 8) :
    IsEqCkNat 6 m n ↔ (n = 1 ∧ m = 1) ∨ (n = 11 ∧ m = 10) := by
  rw [c6_bounded_solutions m n hv]; omega

/-- Complete classification of all integer squares `(u, v) = (x ^ 2, y ^ 2)` (`x, y : ℕ`,
`v ≤ 10 ^ 8`) solving `(3.17)`: besides the boundary roots `{1, 3, 5} × {0, 2, 4}`, the only
solutions are `(x, y) = (7, 6)` (`(u, v) = (49, 36)`) and `(27, 24)` (`(729, 576)`). -/
theorem c6_bounded_any_squares (x y : ℕ) (hv : y ^ 2 ≤ 10 ^ 8)
    (h : polyC6Reduced ((x : ℤ) ^ 2) ((y : ℤ) ^ 2) = 0) :
    (x ∈ ([1, 3, 5] : List ℕ) ∧ y ∈ ([0, 2, 4] : List ℕ)) ∨
      (x = 7 ∧ y = 6) ∨ (x = 27 ∧ y = 24) := by
  rw [← polyP6_eq_polyC6Reduced] at h
  rcases (by omega : y ≤ 3 ∨ 4 ≤ y) with hy3 | hy4
  · rw [polyP6_eq_polyC6Reduced] at h
    have hfac : ((x : ℤ) ^ 2 - 1) * ((x : ℤ) ^ 2 - 9) * ((x : ℤ) ^ 2 - 25) =
        2 * (y : ℤ) ^ 2 * ((y : ℤ) ^ 2 - 4) * ((y : ℤ) ^ 2 - 16) := by
      have h0 : polyC6Reduced ((x : ℤ) ^ 2) ((y : ℤ) ^ 2) =
          ((x : ℤ) ^ 2 - 1) * ((x : ℤ) ^ 2 - 9) * ((x : ℤ) ^ 2 - 25) -
            2 * (y : ℤ) ^ 2 * ((y : ℤ) ^ 2 - 4) * ((y : ℤ) ^ 2 - 16) := by
        rw [polyC6Reduced_apply]; ring
      linarith
    rcases (by omega : x ≤ 5 ∨ 6 ≤ x) with hx5 | hx6
    · interval_cases y <;> interval_cases x <;> simp_all
    · have h1 : (35 : ℤ) ≤ (x : ℤ) ^ 2 - 1 := by zify at hx6; nlinarith only [hx6]
      have h2 : (27 : ℤ) ≤ (x : ℤ) ^ 2 - 9 := by zify at hx6; nlinarith only [hx6]
      have h3 : (11 : ℤ) ≤ (x : ℤ) ^ 2 - 25 := by zify at hx6; nlinarith only [hx6]
      have h12 : (945 : ℤ) ≤ ((x : ℤ) ^ 2 - 1) * ((x : ℤ) ^ 2 - 9) := by nlinarith only [h1, h2]
      have hL : (1000 : ℤ) < ((x : ℤ) ^ 2 - 1) * ((x : ℤ) ^ 2 - 9) * ((x : ℤ) ^ 2 - 25) := by
        nlinarith only [h12, h3]
      have hR : 2 * (y : ℤ) ^ 2 * ((y : ℤ) ^ 2 - 4) * ((y : ℤ) ^ 2 - 16) ≤ 1000 := by
        interval_cases y <;> norm_num
      linarith
  · rcases (by omega : x ≤ 4 ∨ 5 ≤ x) with hx4 | hx5
    · rw [polyP6_eq_polyC6Reduced] at h
      have hfac : ((x : ℤ) ^ 2 - 1) * ((x : ℤ) ^ 2 - 9) * ((x : ℤ) ^ 2 - 25) =
          2 * (y : ℤ) ^ 2 * ((y : ℤ) ^ 2 - 4) * ((y : ℤ) ^ 2 - 16) := by
        have h0 : polyC6Reduced ((x : ℤ) ^ 2) ((y : ℤ) ^ 2) =
            ((x : ℤ) ^ 2 - 1) * ((x : ℤ) ^ 2 - 9) * ((x : ℤ) ^ 2 - 25) -
              2 * (y : ℤ) ^ 2 * ((y : ℤ) ^ 2 - 4) * ((y : ℤ) ^ 2 - 16) := by
          rw [polyC6Reduced_apply]; ring
        linarith
      have hRHS_even : (2 : ℤ) ∣ 2 * (y : ℤ) ^ 2 * ((y : ℤ) ^ 2 - 4) * ((y : ℤ) ^ 2 - 16) :=
        ⟨(y : ℤ) ^ 2 * ((y : ℤ) ^ 2 - 4) * ((y : ℤ) ^ 2 - 16), by ring⟩
      interval_cases x
      · rw [← hfac] at hRHS_even; norm_num at hRHS_even
      · have hy_sq : (y : ℤ) ^ 2 = 16 := by
          norm_num at hfac
          rcases hfac with (rfl | h4) | h16
          · omega
          · exfalso; nlinarith only [h4, show (4 : ℤ) ≤ y by omega]
          · exact sub_eq_zero.mp h16
        left; refine ⟨by simp, ?_⟩
        rw [show y = 4 by nlinarith only [hy_sq]]; simp
      · rw [← hfac] at hRHS_even; norm_num at hRHS_even
      · have hy_sq : (y : ℤ) ^ 2 = 16 := by
          norm_num at hfac
          rcases hfac with (rfl | h4) | h16
          · omega
          · exfalso; nlinarith only [h4, show (4 : ℤ) ≤ y by omega]
          · exact sub_eq_zero.mp h16
        left; refine ⟨by simp, ?_⟩
        rw [show y = 4 by nlinarith only [hy_sq]]; simp
      · rw [← hfac] at hRHS_even; norm_num at hRHS_even
    · have hy_ub : y ≤ 2 * 10 ^ 8 + 5 := by nlinarith only [hv]
      rcases c6_polyP6_classify x y hx5 hy4 hy_ub h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; simp
      · right; left; exact ⟨rfl, rfl⟩
      · right; right; exact ⟨rfl, rfl⟩

/-- Nonexistence of half-integer solutions `(p + 1/2, n)` to `(C6)` for all `n ≤ 10 ^ 8`. -/
theorem c6_no_half_solution_le (p n : ℕ) (hn : n ≤ 10 ^ 8) :
    ¬ IsEqC6 ((p : ℝ) + 1 / 2) n := by
  intro h; rw [isEqC6_iff_polyP6, polyP6_apply] at h
  have hR : ((polyP6 ((2 * n + 5 : ℕ) : ℤ) ((2 * p + 5 : ℕ) : ℤ) : ℤ) : ℝ) = 0 := by
    rw [polyP6_apply]; push_cast; linear_combination h
  rcases c6_polyP6_classify_of_x_le (2 * n + 5) (2 * p + 5) (by omega) (by omega) (by omega)
    (by exact_mod_cast hR) with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

/-- Nonexistence of half-integer solutions `(p + 1/2, n)` to `(C6)` with
`(2 * p + 5) ^ 2 ≤ 10 ^ 8`. -/
theorem c6_bounded_half_no_solution (p n : ℕ) (hv : (2 * p + 5) ^ 2 ≤ 10 ^ 8) :
    ¬ IsEqC6 ((p : ℝ) + 1 / 2) n := by
  intro h; rw [isEqC6_iff_polyP6, polyP6_apply] at h
  have hR : ((polyP6 ((2 * n + 5 : ℕ) : ℤ) ((2 * p + 5 : ℕ) : ℤ) : ℤ) : ℝ) = 0 := by
    rw [polyP6_apply]; push_cast; linear_combination h
  have hy : 2 * p + 5 ≤ 2 * 10 ^ 8 + 5 := by nlinarith only [hv]
  rcases c6_polyP6_classify (2 * n + 5) (2 * p + 5) (by omega) (by omega) hy
    (by exact_mod_cast hR) with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

end

end Papers.arxiv_2202_03387
