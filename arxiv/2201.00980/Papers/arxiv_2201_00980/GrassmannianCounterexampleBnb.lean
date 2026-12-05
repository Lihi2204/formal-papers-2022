module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Discrete and Continuous
   Welch Bounds for Banach Spaces with Applications", Journal of Classical Analysis, Vol. 22,
   No. 2 (2023), 81-111, arXiv:2201.00980 (https://arxiv.org/abs/2201.00980),
   DOI: https://doi.org/10.7153/jca-2023-22-07. Original paper copyright (c) 2022 the author(s),
   licensed under CC-BY-4.0 (http://creativecommons.org/licenses/by/4.0/), provided without
   warranties (https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Papers.arxiv_2201_00980.GrassmannianCounterexampleDefs

import Papers.arxiv_2201_00980.GrassmannianCounterexampleBnbBounds
import Papers.arxiv_2201_00980.GrassmannianCounterexampleBnbData

/-!
# Global Branch-and-Bound Refutation Outside `ceInUBnb`

Soundness proof bridging the fixed-point kernel certificates in `GrassmannianCounterexampleBnbData`
and the analytic second-order Taylor bounds in `GrassmannianCounterexampleBnbBounds`, establishing
`bnb_refutes_outside_ceInUBnb` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2201_00980

/-! ### Section 1: Fixed-point integer arithmetic soundness -/

private lemma bnbSN_pos : (0 : ℝ) < (bnbSN : ℝ) := by norm_num [bnbSN]
private lemma bnbSN_val : (bnbSN : ℝ) = 4294967296 := by norm_num [bnbSN]

private lemma bnbBindI_eq {α : Type} (x : Int) (k : Int → α) : bnbBindI x k = k x := by
  cases x <;> rfl

private lemma bnbBindN_eq {α : Type} (x : Nat) (k : Nat → α) : bnbBindN x k = k x := by
  cases x <;> rfl

private lemma bnbBindE_eq {α : Type} (e : BnbEval1D) (k : BnbEval1D → α) : bnbBindE e k = k e := by
  cases e; rfl

private lemma bnbIneg_eq (a : Int) : bnbIneg a = -a := by
  cases a with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

private lemma bnbIadd_eq (a b : Int) : bnbIadd a b = a + b := by
  cases a <;> cases b <;> rfl

private lemma bnbIsub_eq (a b : Int) : bnbIsub a b = a - b := by
  change bnbIadd a (bnbIneg b) = a - b
  rw [bnbIadd_eq, bnbIneg_eq]; rfl

private lemma bnbImul_eq (a b : Int) : bnbImul a b = a * b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => rfl
    | negSucc n =>
      cases m with
      | zero => change (0 : Int) = Int.ofNat 0 * Int.negSucc n; simp
      | succ m =>
        have hpos : 1 ≤ (m + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos n)
        change Int.negSucc ((m + 1) * (n + 1) - 1) = _
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]
        rw [Nat.cast_sub hpos]; push_cast; ring
  | negSucc m =>
    cases b with
    | ofNat n =>
      cases n with
      | zero => change (0 : Int) = Int.negSucc m * Int.ofNat 0; simp
      | succ n =>
        have hpos : 1 ≤ (m + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos n)
        change Int.negSucc ((m + 1) * (n + 1) - 1) = _
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]
        rw [Nat.cast_sub hpos]; push_cast; ring
    | negSucc n =>
      change Int.ofNat ((m + 1) * (n + 1)) = _
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; push_cast; ring

private lemma bnbIabsNat_eq (a : Int) : (bnbIabsNat a : ℝ) = |(a : ℝ)| := by
  cases a with
  | ofNat n => change (n : ℝ) = |(Int.ofNat n : ℝ)|; simp
  | negSucc n =>
    change ((n + 1 : Nat) : ℝ) = |(Int.negSucc n : ℝ)|
    simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
    rw [abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) n])]; ring

private lemma bnbIlt_true {a b : Int} (h : bnbIlt a b = true) : (a : ℝ) < (b : ℝ) := by
  have hi : a < b := by
    cases a with
    | ofNat m =>
      cases b with
      | ofNat n =>
        change Nat.ble (m + 1) n = true at h
        simp only [Nat.ble_eq] at h
        exact Int.ofNat_lt.mpr (by omega)
      | negSucc n => change false = true at h; exact absurd h (by decide)
    | negSucc m =>
      cases b with
      | ofNat n => simp only [Int.negSucc_eq, Int.ofNat_eq_natCast]; omega
      | negSucc n =>
        change Nat.ble (n + 1) m = true at h
        simp only [Nat.ble_eq] at h
        simp only [Int.negSucc_eq]; omega
  exact_mod_cast hi

private lemma bnbS2N_eq_sq : (bnbS2N : ℝ) = (bnbSN : ℝ) ^ 2 := by
  exact_mod_cast (by decide : bnbS2N = bnbSN ^ 2)

private lemma bnbS2N_pos : 0 < bnbS2N := by decide

private lemma bnbFdiv_real_bound (x : Int) {d : Nat} (hd : 0 < d) :
    |(x : ℝ) / (d : ℝ) - (bnbFdiv x d : ℝ)| ≤ 1 := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add]
  cases x with
  | ofNat n =>
    have h1 : (n / d) * d ≤ n := Nat.div_mul_le_self n d
    have h2 : n < (n / d) * d + d := Nat.lt_div_mul_add (a := n) hd
    have h1R : ((n / d : Nat) : ℝ) * d ≤ n := by exact_mod_cast h1
    have h2R : (n : ℝ) ≤ ((n / d : Nat) : ℝ) * d + d := by exact_mod_cast le_of_lt h2
    simp only [bnbFdiv, Int.ofNat_eq_natCast, Int.cast_natCast]
    constructor
    · rw [le_div_iff₀ hdR]; linarith
    · rw [div_le_iff₀ hdR]; linarith
  | negSucc n =>
    have h1 : (n / d) * d ≤ n := Nat.div_mul_le_self n d
    have h2 : n + 1 ≤ (n / d) * d + d := Nat.lt_div_mul_add (a := n) hd
    have h1R : ((n / d : Nat) : ℝ) * d ≤ n := by exact_mod_cast h1
    have h2R : (n : ℝ) + 1 ≤ ((n / d : Nat) : ℝ) * d + d := by exact_mod_cast h2
    simp only [bnbFdiv, Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
    constructor
    · rw [le_div_iff₀ hdR]; linarith
    · rw [div_le_iff₀ hdR]; linarith

private lemma bnbNatCdiv_ge (x : Nat) {d : Nat} (hd : 0 < d) :
    (x : ℝ) / (d : ℝ) ≤ (bnbNatCdiv x d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hdR]
  have h : x ≤ ((x + d - 1) / d) * d := by
    have hdm := Nat.div_add_mod (x + d - 1) d
    have hm := Nat.mod_lt (x + d - 1) hd
    rw [mul_comm] at hdm
    omega
  exact_mod_cast h

/-- Fixed-point approximation predicate `|x - a / 2^32| ≤ e / 2^32`. -/
private def BnbApprox (x : ℝ) (a : Int) (e : ℝ) : Prop :=
  |x - (a : ℝ) / (bnbSN : ℝ)| ≤ e / (bnbSN : ℝ)

private lemma approx_mono {x : ℝ} {a : Int} {e e' : ℝ}
    (h : BnbApprox x a e) (he : e ≤ e') : BnbApprox x a e' :=
  h.trans (div_le_div_of_nonneg_right he bnbSN_pos.le)

private lemma approx_nonneg {x e : ℝ} {a : Int} (h : BnbApprox x a e) : 0 ≤ e := by
  have h1 : 0 ≤ e / (bnbSN : ℝ) := (abs_nonneg _).trans h
  nlinarith [mul_nonneg bnbSN_pos.le h1, div_mul_cancel₀ e bnbSN_pos.ne']

private lemma approx_add {x y ex ey : ℝ} {ax ay : Int}
    (hx : BnbApprox x ax ex) (hy : BnbApprox y ay ey) :
    BnbApprox (x + y) (bnbIadd ax ay) (ex + ey) := by
  unfold BnbApprox at *
  rw [bnbIadd_eq, Int.cast_add, add_div]
  have heq : x + y - ((ax : ℝ) / bnbSN + (ay : ℝ) / bnbSN) =
      (x - (ax : ℝ) / bnbSN) + (y - (ay : ℝ) / bnbSN) := by ring
  rw [heq, add_div]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

private lemma approx_sub {x y ex ey : ℝ} {ax ay : Int}
    (hx : BnbApprox x ax ex) (hy : BnbApprox y ay ey) :
    BnbApprox (x - y) (bnbIsub ax ay) (ex + ey) := by
  unfold BnbApprox at *
  rw [bnbIsub_eq, Int.cast_sub, sub_div]
  have heq : x - y - ((ax : ℝ) / bnbSN - (ay : ℝ) / bnbSN) =
      (x - (ax : ℝ) / bnbSN) - (y - (ay : ℝ) / bnbSN) := by ring
  rw [heq, add_div]
  exact (abs_sub _ _).trans (add_le_add hx hy)

private lemma approx_neg {x ex : ℝ} {ax : Int}
    (hx : BnbApprox x ax ex) : BnbApprox (-x) (bnbIneg ax) ex := by
  unfold BnbApprox at *
  rw [bnbIneg_eq, Int.cast_neg, neg_div]
  have heq : -x - -((ax : ℝ) / bnbSN) = -(x - (ax : ℝ) / bnbSN) := by ring
  rw [heq, abs_neg]; exact hx

private lemma approx_scale (k : Int) {x ex : ℝ} {ax : Int}
    (hx : BnbApprox x ax ex) : BnbApprox ((k : ℝ) * x) (bnbImul k ax) (|(k : ℝ)| * ex) := by
  unfold BnbApprox at *
  rw [bnbImul_eq, Int.cast_mul, mul_div_assoc, ← mul_sub, abs_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

private lemma approx_div_nat {x ex : ℝ} {ax : Int} {d : Nat} (hd : 0 < d)
    (hx : BnbApprox x ax ex) : BnbApprox (x / (d : ℝ)) (bnbFdiv ax d) (ex / d + 1) := by
  unfold BnbApprox at *
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hS : (0 : ℝ) < (bnbSN : ℝ) := bnbSN_pos
  have hsplit : x / d - (bnbFdiv ax d : ℝ) / bnbSN =
      (x - (ax : ℝ) / bnbSN) / d + ((ax : ℝ) / d - (bnbFdiv ax d : ℝ)) / bnbSN := by
    field_simp [hdR.ne', hS.ne']; ring
  rw [hsplit]
  have h1 : |(x - (ax : ℝ) / bnbSN) / d| ≤ (ex / d) / bnbSN := by
    rw [abs_div, abs_of_pos hdR, div_right_comm]
    exact div_le_div_of_nonneg_right hx hdR.le
  have h2 : |((ax : ℝ) / d - (bnbFdiv ax d : ℝ)) / bnbSN| ≤ 1 / bnbSN := by
    rw [abs_div, abs_of_pos hS]
    exact div_le_div_of_nonneg_right (bnbFdiv_real_bound ax hd) hS.le
  calc _ ≤ |(x - (ax : ℝ) / bnbSN) / d| + |((ax : ℝ) / d - (bnbFdiv ax d : ℝ)) / bnbSN| :=
        abs_add_le _ _
    _ ≤ (ex / d) / bnbSN + 1 / bnbSN := add_le_add h1 h2
    _ = (ex / d + 1) / bnbSN := by ring

private lemma approx_fmul {x y mx my ex ey e : ℝ} {ax ay : Int}
    (hx : BnbApprox x ax ex) (hy : BnbApprox y ay ey)
    (hmx : |x| ≤ mx) (hmy : |y| ≤ my)
    (he : mx * ey + my * ex + ex * ey / (bnbSN : ℝ) + 1 ≤ e) :
    BnbApprox (x * y) (bnbFmul ax ay) e := by
  have hex0 := approx_nonneg hx
  unfold BnbApprox at *
  have hS : (0 : ℝ) < (bnbSN : ℝ) := bnbSN_pos
  have hay_bound : |(ay : ℝ) / bnbSN| ≤ my + ey / bnbSN := by
    have := abs_sub_abs_le_abs_sub ((ay : ℝ) / bnbSN) y
    rw [abs_sub_comm] at this; linarith
  have hprod : |x * y - ((ax : ℝ) * (ay : ℝ)) / ((bnbSN : ℝ) * (bnbSN : ℝ))| ≤
      (mx * ey + my * ex + ex * ey / bnbSN) / bnbSN := by
    have heq : x * y - ((ax : ℝ) * (ay : ℝ)) / ((bnbSN : ℝ) * (bnbSN : ℝ)) =
        x * (y - (ay : ℝ) / bnbSN) + (x - (ax : ℝ) / bnbSN) * ((ay : ℝ) / bnbSN) := by
      field_simp [hS.ne']; ring
    rw [heq]
    have h1 : |x * (y - (ay : ℝ) / bnbSN)| ≤ mx * (ey / bnbSN) := by
      rw [abs_mul]; exact mul_le_mul hmx hy (abs_nonneg _) ((abs_nonneg x).trans hmx)
    have h2 : |(x - (ax : ℝ) / bnbSN) * ((ay : ℝ) / bnbSN)| ≤
        (ex / bnbSN) * (my + ey / bnbSN) := by
      rw [abs_mul]; exact mul_le_mul hx hay_bound (abs_nonneg _) (div_nonneg hex0 hS.le)
    calc _ ≤ |x * (y - (ay : ℝ) / bnbSN)| + |(x - (ax : ℝ) / bnbSN) * ((ay : ℝ) / bnbSN)| :=
          abs_add_le _ _
      _ ≤ mx * (ey / bnbSN) + (ex / bnbSN) * (my + ey / bnbSN) := add_le_add h1 h2
      _ = (mx * ey + my * ex + ex * ey / bnbSN) / bnbSN := by ring
  have hround : |((ax : ℝ) * (ay : ℝ)) / ((bnbSN : ℝ) * (bnbSN : ℝ)) -
      (bnbFmul ax ay : ℝ) / bnbSN| ≤ 1 / bnbSN := by
    change |((ax : ℝ) * (ay : ℝ)) / ((bnbSN : ℝ) * (bnbSN : ℝ)) -
      (bnbFdiv (bnbImul ax ay) bnbSN : ℝ) / bnbSN| ≤ 1 / bnbSN
    have h1 := bnbFdiv_real_bound (bnbImul ax ay) (by decide : 0 < bnbSN)
    have hdiv : ((ax : ℝ) * (ay : ℝ)) / ((bnbSN : ℝ) * (bnbSN : ℝ)) -
        (bnbFdiv (bnbImul ax ay) bnbSN : ℝ) / bnbSN =
        (((bnbImul ax ay : Int) : ℝ) / bnbSN - (bnbFdiv (bnbImul ax ay) bnbSN : ℝ)) / bnbSN := by
      rw [bnbImul_eq, Int.cast_mul]; field_simp [hS.ne']
    rw [hdiv, abs_div, abs_of_pos hS]
    exact div_le_div_of_nonneg_right h1 hS.le
  calc |x * y - (bnbFmul ax ay : ℝ) / bnbSN|
      = |(x * y - ((ax : ℝ) * (ay : ℝ)) / ((bnbSN : ℝ) * (bnbSN : ℝ))) +
         (((ax : ℝ) * (ay : ℝ)) / ((bnbSN : ℝ) * (bnbSN : ℝ)) - (bnbFmul ax ay : ℝ) / bnbSN)| := by
        ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ (mx * ey + my * ex + ex * ey / bnbSN) / bnbSN + 1 / bnbSN := add_le_add hprod hround
    _ = (mx * ey + my * ex + ex * ey / bnbSN + 1) / bnbSN := by ring
    _ ≤ e / bnbSN := div_le_div_of_nonneg_right he hS.le

private lemma approx_inv_pos {x ex : ℝ} {ax : Int}
    (hx : BnbApprox x ax ex) (hx_lo : (21 : ℝ) / 25 ≤ x) (hex : ex ≤ 100) :
    ∃ gn : Nat, ax = Int.ofNat gn ∧ BnbApprox (1 / x) (Int.ofNat (bnbS2N / gn)) (2 * ex + 1) := by
  unfold BnbApprox at *
  have hS : (0 : ℝ) < (bnbSN : ℝ) := bnbSN_pos
  have hax_lo : (83 : ℝ) / 100 ≤ (ax : ℝ) / bnbSN := by
    have h1 := (abs_le.mp hx).2
    have h2 : ex / (bnbSN : ℝ) ≤ 100 / 4294967296 := by
      rw [bnbSN_val]; exact div_le_div_of_nonneg_right hex (by norm_num)
    linarith
  have hax_pos : (0 : ℝ) < (ax : ℝ) := (div_pos_iff_of_pos_right hS).mp (by linarith)
  cases ax with
  | negSucc n =>
    exfalso
    have : (Int.negSucc n : ℝ) < 0 := by
      simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  | ofNat gn =>
    refine ⟨gn, rfl, ?_⟩
    have hgn_pos : 0 < gn := by
      by_contra h0; have : gn = 0 := by omega
      subst this; simp at hax_pos
    have hgnR : (0 : ℝ) < (gn : ℝ) := by exact_mod_cast hgn_pos
    have hS2 : (bnbS2N : ℝ) = (bnbSN : ℝ) * (bnbSN : ℝ) := by rw [bnbS2N_eq_sq, sq]
    have hprod_ge : (1 : ℝ) / 2 ≤ x * ((gn : ℝ) / bnbSN) := by
      have : (83 : ℝ) / 100 ≤ (gn : ℝ) / bnbSN := by simpa using hax_lo
      nlinarith
    have hinv_diff : |1 / x - (bnbSN : ℝ) / (gn : ℝ)| ≤ (2 * ex) / bnbSN := by
      have heq : 1 / x - (bnbSN : ℝ) / (gn : ℝ) =
          -((x - (gn : ℝ) / bnbSN) / (x * ((gn : ℝ) / bnbSN))) := by
        have hx0 : x ≠ 0 := by linarith
        field_simp [hx0, hgnR.ne', hS.ne']; ring
      rw [heq, abs_neg, abs_div, abs_of_pos (by linarith : 0 < x * ((gn : ℝ) / bnbSN))]
      have h1 : |x - (gn : ℝ) / bnbSN| ≤ ex / bnbSN := by simpa using hx
      have hnum := div_le_div_of_nonneg_right h1 (by linarith : 0 ≤ x * ((gn : ℝ) / bnbSN))
      have hex0 : 0 ≤ ex / bnbSN := (abs_nonneg _).trans h1
      have hle := hnum.trans (div_le_div_of_nonneg_left hex0 (by norm_num) hprod_ge)
      calc |x - (gn : ℝ) / bnbSN| / (x * ((gn : ℝ) / bnbSN))
          ≤ ex / bnbSN / (1 / 2) := hle
        _ = (2 * ex) / bnbSN := by ring
    have hdiv_bound :
        |(bnbSN : ℝ) / (gn : ℝ) - ((bnbS2N / gn : Nat) : ℝ) / bnbSN| ≤ 1 / bnbSN := by
      have h1 := bnbFdiv_real_bound (Int.ofNat bnbS2N) hgn_pos
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at h1
      have heq : (bnbSN : ℝ) / (gn : ℝ) - ((bnbS2N / gn : Nat) : ℝ) / bnbSN =
          ((bnbS2N : ℝ) / (gn : ℝ) - ((bnbS2N / gn : Nat) : ℝ)) / bnbSN := by
        rw [hS2]; field_simp [hgnR.ne', hS.ne']
      rw [heq, abs_div, abs_of_pos hS]
      exact div_le_div_of_nonneg_right h1 hS.le
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    calc |1 / x - ((bnbS2N / gn : Nat) : ℝ) / bnbSN|
        = |(1 / x - (bnbSN : ℝ) / (gn : ℝ)) +
           ((bnbSN : ℝ) / (gn : ℝ) - ((bnbS2N / gn : Nat) : ℝ) / bnbSN)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ (2 * ex) / bnbSN + 1 / bnbSN := add_le_add hinv_diff hdiv_bound
      _ = (2 * ex + 1) / bnbSN := by ring

private lemma approx_abs_lb {x e : ℝ} {a : Int} (h : BnbApprox x a e) :
    (bnbIabsNat a : ℝ) / bnbSN - e / bnbSN ≤ |x| := by
  unfold BnbApprox at h
  rw [bnbIabsNat_eq]
  have h1 := abs_sub_abs_le_abs_sub ((a : ℝ) / bnbSN) x
  rw [abs_sub_comm, abs_div, abs_of_pos bnbSN_pos] at h1
  linarith

private lemma approx_abs_ub {x e : ℝ} {a : Int} (h : BnbApprox x a e) :
    |x| ≤ ((bnbIabsNat a : ℝ) + e) / bnbSN := by
  unfold BnbApprox at h
  rw [bnbIabsNat_eq, add_div]
  have h1 := abs_sub_abs_le_abs_sub x ((a : ℝ) / bnbSN)
  rw [abs_div, abs_of_pos bnbSN_pos] at h1
  linarith

/-! ### Section 2: Soundness of `bnbEval1d`, `bnbCheckPairOk`, `bnbCheckDetOk`, `bnbCheckBox` -/

/-- Specification predicate for a cached `BnbEval1D` record at `(h, u)`. -/
private def Eval1DSound (h : Bool) (u : ℝ) (v : BnbEval1D) : Prop :=
  BnbApprox (ceU1u h u) v.u1 18 ∧
  BnbApprox (ceU2u h u) v.u2 18 ∧
  BnbApprox (ceDU1u h u) v.du1 195 ∧
  BnbApprox (ceDU2u h u) v.du2 195 ∧
  BnbApprox (ceP1u h u) v.p1 47 ∧
  BnbApprox (ceP2u h u) v.p2 47 ∧
  BnbApprox (ceDP1u h u) v.dp1 536 ∧
  BnbApprox (ceDP2u h u) v.dp2 536

private lemma approx_cos_two {θ e e' : ℝ} {c s : Int}
    (hc : BnbApprox (Real.cos θ) c e) (hs : BnbApprox (Real.sin θ) s e)
    (he : 2 * (2 * e + e * e / (bnbSN : ℝ) + 1) ≤ e') :
    BnbApprox (Real.cos (2 * θ)) (bnbIsub (bnbFmul c c) (bnbFmul s s)) e' := by
  have heq : Real.cos (2 * θ) = Real.cos θ * Real.cos θ - Real.sin θ * Real.sin θ := by
    rw [Real.cos_two_mul']; ring
  rw [heq]
  have h1 := approx_fmul hc hc (Real.abs_cos_le_one θ) (Real.abs_cos_le_one θ)
    (by linarith : 1 * e + 1 * e + e * e / (bnbSN : ℝ) + 1 ≤ 2 * e + e * e / (bnbSN : ℝ) + 1)
  have h2 := approx_fmul hs hs (Real.abs_sin_le_one θ) (Real.abs_sin_le_one θ)
    (by linarith : 1 * e + 1 * e + e * e / (bnbSN : ℝ) + 1 ≤ 2 * e + e * e / (bnbSN : ℝ) + 1)
  exact approx_mono (approx_sub h1 h2) (by linarith)

private lemma approx_sin_two {θ e e' : ℝ} {c s : Int}
    (hc : BnbApprox (Real.cos θ) c e) (hs : BnbApprox (Real.sin θ) s e)
    (he : 2 * (2 * e + e * e / (bnbSN : ℝ) + 1) ≤ e') :
    BnbApprox (Real.sin (2 * θ)) (bnbImul 2 (bnbFmul s c)) e' := by
  have heq : Real.sin (2 * θ) = ((2 : Int) : ℝ) * (Real.sin θ * Real.cos θ) := by
    rw [Real.sin_two_mul]; norm_num; ring
  rw [heq]
  have h1 := approx_fmul hs hc (Real.abs_sin_le_one θ) (Real.abs_cos_le_one θ)
    (by linarith : 1 * e + 1 * e + e * e / (bnbSN : ℝ) + 1 ≤ 2 * e + e * e / (bnbSN : ℝ) + 1)
  exact approx_mono (approx_scale 2 h1) (by norm_num; linarith)

private lemma approx_cos_add {a b ea eb e' : ℝ} {ca sa cb sb : Int}
    (hca : BnbApprox (Real.cos a) ca ea) (hsa : BnbApprox (Real.sin a) sa ea)
    (hcb : BnbApprox (Real.cos b) cb eb) (hsb : BnbApprox (Real.sin b) sb eb)
    (he : 2 * (ea + eb + ea * eb / (bnbSN : ℝ) + 1) ≤ e') :
    BnbApprox (Real.cos (a + b)) (bnbIsub (bnbFmul ca cb) (bnbFmul sa sb)) e' := by
  rw [Real.cos_add]
  have h1 := approx_fmul hca hcb (Real.abs_cos_le_one a) (Real.abs_cos_le_one b)
    (by linarith : 1 * eb + 1 * ea + ea * eb / (bnbSN : ℝ) + 1 ≤
      ea + eb + ea * eb / (bnbSN : ℝ) + 1)
  have h2 := approx_fmul hsa hsb (Real.abs_sin_le_one a) (Real.abs_sin_le_one b)
    (by linarith : 1 * eb + 1 * ea + ea * eb / (bnbSN : ℝ) + 1 ≤
      ea + eb + ea * eb / (bnbSN : ℝ) + 1)
  exact approx_mono (approx_sub h1 h2) (by linarith)

private lemma approx_sin_add {a b ea eb e' : ℝ} {ca sa cb sb : Int}
    (hca : BnbApprox (Real.cos a) ca ea) (hsa : BnbApprox (Real.sin a) sa ea)
    (hcb : BnbApprox (Real.cos b) cb eb) (hsb : BnbApprox (Real.sin b) sb eb)
    (he : 2 * (ea + eb + ea * eb / (bnbSN : ℝ) + 1) ≤ e') :
    BnbApprox (Real.sin (a + b)) (bnbIadd (bnbFmul sa cb) (bnbFmul ca sb)) e' := by
  rw [Real.sin_add]
  have h1 := approx_fmul hsa hcb (Real.abs_sin_le_one a) (Real.abs_cos_le_one b)
    (by linarith : 1 * eb + 1 * ea + ea * eb / (bnbSN : ℝ) + 1 ≤
      ea + eb + ea * eb / (bnbSN : ℝ) + 1)
  have h2 := approx_fmul hca hsb (Real.abs_cos_le_one a) (Real.abs_sin_le_one b)
    (by linarith : 1 * eb + 1 * ea + ea * eb / (bnbSN : ℝ) + 1 ≤
      ea + eb + ea * eb / (bnbSN : ℝ) + 1)
  exact approx_mono (approx_add h1 h2) (by linarith)

private lemma bnbEval1d_sound (h : Bool) {m : Nat} (hm : m ≤ bnbSN) :
    Eval1DSound h ((m : ℝ) / (bnbSN : ℝ)) (bnbEval1d h m) := by
  set u : ℝ := (m : ℝ) / (bnbSN : ℝ)
  set φ : ℝ := ceHalfPhi h u
  set tN : Nat := if h then bnbSN - m else m
  have htN_le : tN ≤ bnbSN := by cases h <;> simp [tN]; omega
  have htR : (tN : ℝ) / (bnbSN : ℝ) = if h then 1 - u else u := by
    have hS0 : (bnbSN : ℝ) ≠ 0 := bnbSN_pos.ne'
    cases h with
    | false => simp [tN, u]
    | true => simp only [tN, ↓reduceIte, Nat.cast_sub hm, u]; field_simp [hS0]
  set t : ℝ := if h then 1 - u else u
  set denN : Nat := bnbS2N + tN * tN
  have hdenN_pos : 0 < denN := Nat.add_pos_left bnbS2N_pos _
  have hS2 : (bnbS2N : ℝ) = (bnbSN : ℝ) ^ 2 := bnbS2N_eq_sq
  have ht_eq : (tN : ℝ) = t * (bnbSN : ℝ) := by rw [← htR, div_mul_cancel₀ _ bnbSN_pos.ne']
  have hdenR : (denN : ℝ) = (bnbSN : ℝ) ^ 2 * (1 + t ^ 2) := by
    simp only [denN, Nat.cast_add, Nat.cast_mul, hS2, ht_eq]; ring
  have ht2_le : tN * tN ≤ bnbS2N := by
    have h1 : tN * tN ≤ bnbSN * bnbSN := Nat.mul_le_mul htN_le htN_le
    have h2 : bnbSN * bnbSN = bnbS2N := by decide
    omega
  set cNat : Nat := ((bnbS2N - tN * tN) * bnbSN) / denN
  set cI : Int := if h then bnbIneg (Int.ofNat cNat) else Int.ofNat cNat
  set sI : Int := Int.ofNat ((2 * bnbS2N * tN) / denN)
  set dphiI : Int := Int.ofNat ((2 * bnbS2N * bnbSN) / denN)
  have hS0 : (bnbSN : ℝ) ≠ 0 := bnbSN_pos.ne'
  have h1t : 1 + t ^ 2 ≠ 0 := by positivity
  have h_cNat : BnbApprox ((1 - t ^ 2) / (1 + t ^ 2)) (Int.ofNat cNat) 1 := by
    unfold BnbApprox
    have h1 := bnbFdiv_real_bound (Int.ofNat ((bnbS2N - tN * tN) * bnbSN)) hdenN_pos
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at h1
    have hsub : ((bnbS2N - tN * tN : Nat) : ℝ) = (bnbSN : ℝ) ^ 2 * (1 - t ^ 2) := by
      rw [Nat.cast_sub ht2_le, Nat.cast_mul, hS2, ht_eq]; ring
    have heq : (1 - t ^ 2) / (1 + t ^ 2) - (cNat : ℝ) / (bnbSN : ℝ) =
        (((bnbS2N - tN * tN) * bnbSN : Nat) / (denN : ℝ) - (cNat : ℝ)) / (bnbSN : ℝ) := by
      rw [Nat.cast_mul, hsub, hdenR]; field_simp [hS0, h1t]
    rw [Int.ofNat_eq_natCast, Int.cast_natCast, heq, abs_div, abs_of_pos bnbSN_pos]
    exact div_le_div_of_nonneg_right h1 bnbSN_pos.le
  have hc : BnbApprox (Real.cos φ) cI 1 := by
    have hcos : Real.cos φ =
        if h then -((1 - t ^ 2) / (1 + t ^ 2)) else (1 - t ^ 2) / (1 + t ^ 2) := cos_ceHalfPhi h u
    rw [hcos]
    cases h with
    | false => simpa [cI] using h_cNat
    | true => simpa [cI] using approx_neg h_cNat
  have hs : BnbApprox (Real.sin φ) sI 1 := by
    unfold BnbApprox
    have h1 := bnbFdiv_real_bound (Int.ofNat (2 * bnbS2N * tN)) hdenN_pos
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at h1
    have hsin : Real.sin φ = 2 * t / (1 + t ^ 2) := sin_ceHalfPhi h u
    have heq : Real.sin φ - (sI : ℝ) / (bnbSN : ℝ) =
        ((2 * bnbS2N * tN : Nat) / (denN : ℝ) - ((2 * bnbS2N * tN / denN : Nat) : ℝ)) /
          (bnbSN : ℝ) := by
      have hnum : ((2 * bnbS2N * tN : Nat) : ℝ) = 2 * (bnbSN : ℝ) ^ 3 * t := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, hS2, ht_eq]; ring
      rw [hsin]
      simp only [sI, Int.ofNat_eq_natCast, Int.cast_natCast]
      rw [hnum, hdenR]; field_simp [hS0, h1t]
    rw [heq, abs_div, abs_of_pos bnbSN_pos]
    exact div_le_div_of_nonneg_right h1 bnbSN_pos.le
  have hdphi : BnbApprox (ceHalfPhi' h u) dphiI 1 := by
    unfold BnbApprox
    have h1 := bnbFdiv_real_bound (Int.ofNat (2 * bnbS2N * bnbSN)) hdenN_pos
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at h1
    have heq : ceHalfPhi' h u - (dphiI : ℝ) / (bnbSN : ℝ) =
        ((2 * bnbS2N * bnbSN : Nat) / (denN : ℝ) - ((2 * bnbS2N * bnbSN / denN : Nat) : ℝ)) /
          (bnbSN : ℝ) := by
      have hnum : ((2 * bnbS2N * bnbSN : Nat) : ℝ) = 2 * (bnbSN : ℝ) ^ 3 := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, hS2]; ring
      have hdp : ceHalfPhi' h u = 2 / (1 + t ^ 2) := ceHalfPhi'_def h u
      rw [hdp]
      simp only [dphiI, Int.ofNat_eq_natCast, Int.cast_natCast]
      rw [hnum, hdenR]; field_simp [hS0, h1t]
    rw [heq, abs_div, abs_of_pos bnbSN_pos]
    exact div_le_div_of_nonneg_right h1 bnbSN_pos.le
  -- Harmonics via 4 compact helpers:
  have hc2 := approx_cos_two hc hs (by rw [bnbSN_val]; norm_num : _ ≤ (8 : ℝ))
  have hs2 := approx_sin_two hc hs (by rw [bnbSN_val]; norm_num : _ ≤ (8 : ℝ))
  have hc4 := approx_cos_two hc2 hs2 (by rw [bnbSN_val]; norm_num : _ ≤ (36 : ℝ))
  rw [show 2 * (2 * φ) = 4 * φ by ring] at hc4
  have hs4 := approx_sin_two hc2 hs2 (by rw [bnbSN_val]; norm_num : _ ≤ (36 : ℝ))
  rw [show 2 * (2 * φ) = 4 * φ by ring] at hs4
  have hc6 := approx_cos_add hc4 hs4 hc2 hs2 (by rw [bnbSN_val]; norm_num : _ ≤ (92 : ℝ))
  rw [show 4 * φ + 2 * φ = 6 * φ by ring] at hc6
  have hs6 := approx_sin_add hc4 hs4 hc2 hs2 (by rw [bnbSN_val]; norm_num : _ ≤ (92 : ℝ))
  rw [show 4 * φ + 2 * φ = 6 * φ by ring] at hs6
  have hc8 := approx_cos_two hc4 hs4 (by rw [bnbSN_val]; norm_num : _ ≤ (148 : ℝ))
  rw [show 2 * (4 * φ) = 8 * φ by ring] at hc8
  have hs8 := approx_sin_two hc4 hs4 (by rw [bnbSN_val]; norm_num : _ ≤ (148 : ℝ))
  rw [show 2 * (4 * φ) = 8 * φ by ring] at hs8
  have hc10 := approx_cos_add hc8 hs8 hc2 hs2 (by rw [bnbSN_val]; norm_num : _ ≤ (316 : ℝ))
  rw [show 8 * φ + 2 * φ = 10 * φ by ring] at hc10
  have hs10 := approx_sin_add hc8 hs8 hc2 hs2 (by rw [bnbSN_val]; norm_num : _ ≤ (316 : ℝ))
  rw [show 8 * φ + 2 * φ = 10 * φ by ring] at hs10
  have h500 : BnbApprox (500 : ℝ) 2147483648000 0 := by
    unfold BnbApprox; rw [bnbSN_val]; norm_num
  have hG := approx_mono (approx_div_nat (by norm_num : 0 < 500) (approx_add h500
    (approx_add (approx_scale 55 hc2) (approx_add (approx_add hc4 (approx_scale 11 hs4))
    (approx_add (approx_add (approx_scale (-4) hc6) (approx_scale (-4) hs6))
    (approx_add (approx_add (approx_scale (-2) hc8) (approx_neg hs8))
                (approx_add (approx_neg hc10) hs10))))))) (by norm_num : _ ≤ (7 : ℝ))
  rw [show (500 + (((55 : Int) : ℝ) * Real.cos (2 * φ) + ((Real.cos (4 * φ) +
      ((11 : Int) : ℝ) * Real.sin (4 * φ)) + (((((-4 : Int) : ℝ) * Real.cos (6 * φ) +
      ((-4 : Int) : ℝ) * Real.sin (6 * φ)) + ((((-2 : Int) : ℝ) * Real.cos (8 * φ) +
      -Real.sin (8 * φ)) + (-Real.cos (10 * φ) + Real.sin (10 * φ)))))))) / (500 : Nat) =
      ceG φ by rw [ceG_def]; push_cast; ring] at hG
  have hG1 := approx_mono (approx_div_nat (by norm_num : 0 < 500) (approx_add
    (approx_scale (-110) hs2)
    (approx_add (approx_add (approx_scale (-4) hs4) (approx_scale 44 hc4))
    (approx_add (approx_add (approx_scale 24 hs6) (approx_scale (-24) hc6))
    (approx_add (approx_add (approx_scale 16 hs8) (approx_scale (-8) hc8))
                (approx_add (approx_scale 10 hs10) (approx_scale 10 hc10)))))))
    (by norm_num : _ ≤ (35 : ℝ))
  rw [show (((-110 : Int) : ℝ) * Real.sin (2 * φ) +
      ((((-4 : Int) : ℝ) * Real.sin (4 * φ) + ((44 : Int) : ℝ) * Real.cos (4 * φ)) +
      ((((24 : Int) : ℝ) * Real.sin (6 * φ) + ((-24 : Int) : ℝ) * Real.cos (6 * φ)) +
      ((((16 : Int) : ℝ) * Real.sin (8 * φ) + ((-8 : Int) : ℝ) * Real.cos (8 * φ)) +
      (((10 : Int) : ℝ) * Real.sin (10 * φ) + ((10 : Int) : ℝ) * Real.cos (10 * φ)))))) /
      (500 : Nat) = ceG' φ by rw [ceG'_def]; push_cast; ring] at hG1
  have hG2 := approx_mono (approx_div_nat (by norm_num : 0 < 500) (approx_add
    (approx_scale (-220) hc2)
    (approx_add (approx_add (approx_scale (-16) hc4) (approx_scale (-176) hs4))
    (approx_add (approx_add (approx_scale 144 hc6) (approx_scale 144 hs6))
    (approx_add (approx_add (approx_scale 128 hc8) (approx_scale 64 hs8))
                (approx_add (approx_scale 100 hc10) (approx_scale (-100) hs10)))))))
    (by norm_num : _ ≤ (255 : ℝ))
  rw [show (((-220 : Int) : ℝ) * Real.cos (2 * φ) +
      ((((-16 : Int) : ℝ) * Real.cos (4 * φ) + ((-176 : Int) : ℝ) * Real.sin (4 * φ)) +
      ((((144 : Int) : ℝ) * Real.cos (6 * φ) + ((144 : Int) : ℝ) * Real.sin (6 * φ)) +
      ((((128 : Int) : ℝ) * Real.cos (8 * φ) + ((64 : Int) : ℝ) * Real.sin (8 * φ)) +
      (((100 : Int) : ℝ) * Real.cos (10 * φ) + ((-100 : Int) : ℝ) * Real.sin (10 * φ)))))) /
      (500 : Nat) = ceG'' φ by rw [ceG''_def]; push_cast; ring] at hG2
  obtain ⟨gn, hgn, hinvG⟩ := approx_inv_pos hG (ceG_bounds φ).1 (by norm_num)
  rw [hgn] at hG
  have habs_G : |ceG φ| ≤ 29 / 25 := by
    rw [abs_of_pos (by linarith [(ceG_bounds φ).1])]; exact (ceG_bounds φ).2
  have habs_invG : |1 / ceG φ| ≤ 6 / 5 := by
    have hGp : (0 : ℝ) < ceG φ := by linarith [(ceG_bounds φ).1]
    rw [abs_of_pos (by positivity), div_le_iff₀ hGp]; linarith [(ceG_bounds φ).1]
  have habs_dphi : |ceHalfPhi' h u| ≤ 2 := by
    rw [abs_of_pos (ceHalfPhi'_bounds h u).1]; exact (ceHalfPhi'_bounds h u).2
  have habs_dphiInvG : |ceHalfPhi' h u * (1 / ceG φ)| ≤ 12 / 5 := by
    rw [abs_mul]
    exact (mul_le_mul habs_dphi habs_invG (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hu1 := approx_fmul hc hinvG (Real.abs_cos_le_one φ) habs_invG
    (by rw [bnbSN_val]; norm_num : _ ≤ (18 : ℝ))
  rw [← div_eq_mul_one_div, ← ceU1u_eq] at hu1
  have hu2 := approx_fmul hs hinvG (Real.abs_sin_le_one φ) habs_invG
    (by rw [bnbSN_val]; norm_num : _ ≤ (18 : ℝ))
  rw [← div_eq_mul_one_div, ← ceU2u_eq] at hu2
  have hdphiInvG := approx_fmul hdphi hinvG habs_dphi habs_invG
    (by rw [bnbSN_val]; norm_num : _ ≤ (33 : ℝ))
  have habs_u1 : |ceU1u h u| ≤ 6 / 5 := by
    have := norm_sq_ceUu h u; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (ceU2u h u)]
  have habs_u2 : |ceU2u h u| ≤ 6 / 5 := by
    have := norm_sq_ceUu h u; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (ceU1u h u)]
  have hdu1_term := approx_neg (approx_add
    (approx_fmul hG1 hu1 (abs_ceG'_le φ) habs_u1 (by rw [bnbSN_val]; norm_num : _ ≤ (52 : ℝ))) hs)
  have hdu1_term_abs : |-(ceG' φ * ceU1u h u + Real.sin φ)| ≤ 2 := by
    rw [abs_neg]
    have h1 : |ceG' φ * ceU1u h u| ≤ (9 / 20) * (6 / 5) := by
      rw [abs_mul]; exact mul_le_mul (abs_ceG'_le φ) habs_u1 (abs_nonneg _) (by norm_num)
    exact (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_one φ])
  have hdu1 := approx_fmul hdu1_term hdphiInvG hdu1_term_abs habs_dphiInvG
    (by rw [bnbSN_val]; norm_num : _ ≤ (195 : ℝ))
  rw [← ceDU1u_eq] at hdu1
  have hdu2_term := approx_sub hc
    (approx_fmul hG1 hu2 (abs_ceG'_le φ) habs_u2 (by rw [bnbSN_val]; norm_num : _ ≤ (52 : ℝ)))
  have hdu2_term_abs : |Real.cos φ - ceG' φ * ceU2u h u| ≤ 2 := by
    have h1 : |ceG' φ * ceU2u h u| ≤ (9 / 20) * (6 / 5) := by
      rw [abs_mul]; exact mul_le_mul (abs_ceG'_le φ) habs_u2 (abs_nonneg _) (by norm_num)
    exact (abs_sub _ _).trans (by linarith [Real.abs_cos_le_one φ])
  have hdu2 := approx_fmul hdu2_term hdphiInvG hdu2_term_abs habs_dphiInvG
    (by rw [bnbSN_val]; norm_num : _ ≤ (195 : ℝ))
  rw [← ceDU2u_eq] at hdu2
  have hp1 := approx_mono (approx_sub
    (approx_fmul hG hc habs_G (Real.abs_cos_le_one φ) (by rw [bnbSN_val]; norm_num : _ ≤ (10 : ℝ)))
    (approx_fmul hG1 hs (abs_ceG'_le φ) (Real.abs_sin_le_one φ)
      (by rw [bnbSN_val]; norm_num : _ ≤ (37 : ℝ)))) (by norm_num : _ ≤ (47 : ℝ))
  rw [← ceP1u_eq] at hp1
  have hp2 := approx_mono (approx_add
    (approx_fmul hG hs habs_G (Real.abs_sin_le_one φ) (by rw [bnbSN_val]; norm_num : _ ≤ (10 : ℝ)))
    (approx_fmul hG1 hc (abs_ceG'_le φ) (Real.abs_cos_le_one φ)
      (by rw [bnbSN_val]; norm_num : _ ≤ (37 : ℝ)))) (by norm_num : _ ≤ (47 : ℝ))
  rw [← ceP2u_eq] at hp2
  have hgg2 := approx_add hG hG2
  have hdp1_prod := approx_neg (approx_fmul hgg2 hs (abs_ceG_add_ceG''_le φ)
    (Real.abs_sin_le_one φ) (by rw [bnbSN_val]; norm_num : _ ≤ (266 : ℝ)))
  have hdp1_prod_abs : |-((ceG φ + ceG'' φ) * Real.sin φ)| ≤ 133 / 50 := by
    rw [abs_neg, abs_mul]
    exact (mul_le_mul (abs_ceG_add_ceG''_le φ) (Real.abs_sin_le_one φ)
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hdp1 := approx_fmul hdp1_prod hdphi hdp1_prod_abs habs_dphi
    (by rw [bnbSN_val]; norm_num : _ ≤ (536 : ℝ))
  rw [← ceDP1u_eq] at hdp1
  have hdp2_prod := approx_fmul hgg2 hc (abs_ceG_add_ceG''_le φ) (Real.abs_cos_le_one φ)
    (by rw [bnbSN_val]; norm_num : _ ≤ (266 : ℝ))
  have hdp2_prod_abs : |(ceG φ + ceG'' φ) * Real.cos φ| ≤ 133 / 50 := by
    rw [abs_mul]
    exact (mul_le_mul (abs_ceG_add_ceG''_le φ) (Real.abs_cos_le_one φ)
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hdp2 := approx_fmul hdp2_prod hdphi hdp2_prod_abs habs_dphi
    (by rw [bnbSN_val]; norm_num : _ ≤ (536 : ℝ))
  rw [← ceDP2u_eq] at hdp2
  have hEv : bnbEval1d h m =
      bnbBindN (if h then bnbSN - m else m) fun t =>
      bnbBindN (t * t) fun t2 =>
      bnbBindN (bnbS2N + t2) fun den =>
      let cNat : Nat := ((bnbS2N - t2) * bnbSN) / den
      bnbBindI (if h then bnbIneg (Int.ofNat cNat) else Int.ofNat cNat) fun c =>
      bnbBindI (Int.ofNat ((2 * bnbS2N * t) / den)) fun s =>
      bnbBindI (Int.ofNat ((2 * bnbS2N * bnbSN) / den)) fun dphi =>
      bnbBindI (bnbIsub (bnbFmul c c) (bnbFmul s s)) fun c2 =>
      bnbBindI (bnbImul 2 (bnbFmul s c)) fun s2 =>
      bnbBindI (bnbIsub (bnbFmul c2 c2) (bnbFmul s2 s2)) fun c4 =>
      bnbBindI (bnbImul 2 (bnbFmul s2 c2)) fun s4 =>
      bnbBindI (bnbIsub (bnbFmul c4 c2) (bnbFmul s4 s2)) fun c6 =>
      bnbBindI (bnbIadd (bnbFmul s4 c2) (bnbFmul c4 s2)) fun s6 =>
      bnbBindI (bnbIsub (bnbFmul c4 c4) (bnbFmul s4 s4)) fun c8 =>
      bnbBindI (bnbImul 2 (bnbFmul s4 c4)) fun s8 =>
      bnbBindI (bnbIsub (bnbFmul c8 c2) (bnbFmul s8 s2)) fun c10 =>
      bnbBindI (bnbIadd (bnbFmul s8 c2) (bnbFmul c8 s2)) fun s10 =>
      let g500 := bnbIadd 2147483648000
        (bnbIadd (bnbImul 55 c2) (bnbIadd (bnbIadd c4 (bnbImul 11 s4))
        (bnbIadd (bnbIadd (bnbImul (-4) c6) (bnbImul (-4) s6))
        (bnbIadd (bnbIadd (bnbImul (-2) c8) (bnbIneg s8))
                 (bnbIadd (bnbIneg c10) s10)))))
      bnbBindI (bnbFdiv g500 500) fun g =>
      let g1_500 := bnbIadd (bnbImul (-110) s2)
        (bnbIadd (bnbIadd (bnbImul (-4) s4) (bnbImul 44 c4))
        (bnbIadd (bnbIadd (bnbImul 24 s6) (bnbImul (-24) c6))
        (bnbIadd (bnbIadd (bnbImul 16 s8) (bnbImul (-8) c8))
                 (bnbIadd (bnbImul 10 s10) (bnbImul 10 c10)))))
      bnbBindI (bnbFdiv g1_500 500) fun g1 =>
      let g2_500 := bnbIadd (bnbImul (-220) c2)
        (bnbIadd (bnbIadd (bnbImul (-16) c4) (bnbImul (-176) s4))
        (bnbIadd (bnbIadd (bnbImul 144 c6) (bnbImul 144 s6))
        (bnbIadd (bnbIadd (bnbImul 128 c8) (bnbImul 64 s8))
                 (bnbIadd (bnbImul 100 c10) (bnbImul (-100) s10)))))
      bnbBindI (bnbFdiv g2_500 500) fun g2 =>
      let invG0 : Int := match g with
        | Int.ofNat gn => Int.ofNat (bnbS2N / gn)
        | Int.negSucc _ => 0
      bnbBindI invG0 fun invG =>
      bnbBindI (bnbFmul c invG) fun u1 =>
      bnbBindI (bnbFmul s invG) fun u2 =>
      bnbBindI (bnbFmul dphi invG) fun dphiInvG =>
      bnbBindI (bnbFmul (bnbIneg (bnbIadd (bnbFmul g1 u1) s)) dphiInvG) fun du1 =>
      bnbBindI (bnbFmul (bnbIsub c (bnbFmul g1 u2)) dphiInvG) fun du2 =>
      bnbBindI (bnbIsub (bnbFmul g c) (bnbFmul g1 s)) fun p1 =>
      bnbBindI (bnbIadd (bnbFmul g s) (bnbFmul g1 c)) fun p2 =>
      bnbBindI (bnbIadd g g2) fun gg2 =>
      bnbBindI (bnbFmul (bnbIneg (bnbFmul gg2 s)) dphi) fun dp1 =>
      bnbBindI (bnbFmul (bnbFmul gg2 c) dphi) fun dp2 =>
      ⟨u1, u2, du1, du2, p1, p2, dp1, dp2⟩ := rfl
  rw [hEv]
  simp only [bnbBindN_eq, bnbBindI_eq]
  dsimp only [cI, sI, cNat, denN, tN] at hgn
  simp only [hgn]
  exact ⟨hu1, hu2, hdu1, hdu2, hp1, hp2, hdp1, hdp2⟩

private lemma approx_pair_vals {hi hj : Bool} {mi mj : ℝ} {vi vj : BnbEval1D}
    (hvi : Eval1DSound hi mi vi) (hvj : Eval1DSound hj mj vj) :
    BnbApprox (ceAu hi hj mi mj) (bnbIadd (bnbFmul vi.p1 vj.u1) (bnbFmul vi.p2 vj.u2)) 160 ∧
    BnbApprox (ceDA1u hi hj mi mj) (bnbIadd (bnbFmul vi.dp1 vj.u1) (bnbFmul vi.dp2 vj.u2)) 1484 ∧
    BnbApprox (ceDA2u hi hj mi mj) (bnbIadd (bnbFmul vi.p1 vj.du1) (bnbFmul vi.p2 vj.du2)) 828 := by
  have hp1 : |ceP1u hi mi| ≤ 5 / 4 := by
    have := norm_sq_cePu hi mi; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (ceP2u hi mi)]
  have hp2 : |ceP2u hi mi| ≤ 5 / 4 := by
    have := norm_sq_cePu hi mi; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (ceP1u hi mi)]
  have hdp1 : |ceDP1u hi mi| ≤ 27 / 5 := by
    have := norm_sq_ceDPu hi mi; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (ceDP2u hi mi)]
  have hdp2 : |ceDP2u hi mi| ≤ 27 / 5 := by
    have := norm_sq_ceDPu hi mi; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (ceDP1u hi mi)]
  have hu1 : |ceU1u hj mj| ≤ 6 / 5 := by
    have := norm_sq_ceUu hj mj; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (ceU2u hj mj)]
  have hu2 : |ceU2u hj mj| ≤ 6 / 5 := by
    have := norm_sq_ceUu hj mj; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (ceU1u hj mj)]
  have hdu1 : |ceDU1u hj mj| ≤ 18 / 5 := by
    have := norm_sq_ceDUu hj mj; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (ceDU2u hj mj)]
  have hdu2 : |ceDU2u hj mj| ≤ 18 / 5 := by
    have := norm_sq_ceDUu hj mj; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (ceDU1u hj mj)]
  refine ⟨?_, ?_, ?_⟩
  · rw [ceAu_eq]
    exact approx_mono (approx_add
      (approx_fmul hvi.2.2.2.2.1 hvj.1 hp1 hu1 (by rw [bnbSN_val]; norm_num : _ ≤ (80 : ℝ)))
      (approx_fmul hvi.2.2.2.2.2.1 hvj.2.1 hp2 hu2 (by rw [bnbSN_val]; norm_num : _ ≤ (80 : ℝ))))
      (by norm_num)
  · rw [ceDA1u_eq]
    exact approx_mono (approx_add
      (approx_fmul hvi.2.2.2.2.2.2.1 hvj.1 hdp1 hu1 (by rw [bnbSN_val]; norm_num : _ ≤ (742 : ℝ)))
      (approx_fmul hvi.2.2.2.2.2.2.2 hvj.2.1 hdp2 hu2 (by rw [bnbSN_val]; norm_num : _ ≤
        (742 : ℝ))))
      (by norm_num)
  · rw [ceDA2u_eq]
    exact approx_mono (approx_add
      (approx_fmul hvi.2.2.2.2.1 hvj.2.2.1 hp1 hdu1 (by rw [bnbSN_val]; norm_num : _ ≤ (414 : ℝ)))
      (approx_fmul hvi.2.2.2.2.2.1 hvj.2.2.2.1 hp2 hdu2 (by rw [bnbSN_val]; norm_num : _ ≤
        (414 : ℝ))))
      (by norm_num)

private lemma bnbCheckPairOk_sound {hi hj : Bool} {mi mj ui uj : ℝ}
    {vi vj : BnbEval1D} {ri rj : Nat}
    (hvi : Eval1DSound hi mi vi) (hvj : Eval1DSound hj mj vj)
    (hmi : mi ∈ Set.Icc (0 : ℝ) 1) (hmj : mj ∈ Set.Icc (0 : ℝ) 1)
    (hui : ui ∈ Set.Icc (0 : ℝ) 1) (huj : uj ∈ Set.Icc (0 : ℝ) 1)
    (hri : |ui - mi| ≤ (ri : ℝ) / (bnbSN : ℝ)) (hrj : |uj - mj| ≤ (rj : ℝ) / (bnbSN : ℝ))
    (hok : bnbCheckPairOk vi vj ri rj = true) :
    ceMCap < |ceAu hi hj ui uj| := by
  obtain ⟨hA, hdA1, hdA2⟩ := approx_pair_vals hvi hvj
  set a := bnbIadd (bnbFmul vi.p1 vj.u1) (bnbFmul vi.p2 vj.u2)
  set da1 := bnbIadd (bnbFmul vi.dp1 vj.u1) (bnbFmul vi.dp2 vj.u2)
  set da2 := bnbIadd (bnbFmul vi.p1 vj.du1) (bnbFmul vi.p2 vj.du2)
  set rem := bnbNatCdiv (26 * ri * ri + 20 * ri * rj + 17 * rj * rj) bnbSN
  set lin := bnbNatCdiv ((bnbIabsNat da1 + 1500) * ri + (bnbIabsNat da2 + 900) * rj) bnbSN
  change Nat.ble (229926779224065 + (lin + rem + 160) * 100000) (bnbIabsNat a * 100000) = true
    at hok
  simp only [Nat.ble_eq] at hok
  have hS_pos : 0 < bnbSN := by decide
  have hA_lb := approx_abs_lb hA
  have hdA1_ub := approx_abs_ub (approx_mono hdA1 (by norm_num : (1484 : ℝ) ≤ 1500))
  have hdA2_ub := approx_abs_ub (approx_mono hdA2 (by norm_num : (828 : ℝ) ≤ 900))
  have hlin_ub : |ceDA1u hi hj mi mj| * ((ri : ℝ) / bnbSN) +
      |ceDA2u hi hj mi mj| * ((rj : ℝ) / bnbSN) ≤ (lin : ℝ) / bnbSN := by
    have h1 := mul_le_mul_of_nonneg_right hdA1_ub (by positivity : 0 ≤ (ri : ℝ) / bnbSN)
    have h2 := mul_le_mul_of_nonneg_right hdA2_ub (by positivity : 0 ≤ (rj : ℝ) / bnbSN)
    have hc := bnbNatCdiv_ge ((bnbIabsNat da1 + 1500) * ri + (bnbIabsNat da2 + 900) * rj) hS_pos
    have hcast : (((bnbIabsNat da1 + 1500) * ri + (bnbIabsNat da2 + 900) * rj : Nat) : ℝ) =
        ((bnbIabsNat da1 : ℝ) + 1500) * (ri : ℝ) + ((bnbIabsNat da2 : ℝ) + 900) * (rj : ℝ) := by
      push_cast; ring
    rw [hcast] at hc
    calc _ ≤ (((bnbIabsNat da1 : ℝ) + 1500) / bnbSN) * ((ri : ℝ) / bnbSN) +
          (((bnbIabsNat da2 : ℝ) + 900) / bnbSN) * ((rj : ℝ) / bnbSN) := add_le_add h1 h2
      _ = ((((bnbIabsNat da1 : ℝ) + 1500) * (ri : ℝ) +
            ((bnbIabsNat da2 : ℝ) + 900) * (rj : ℝ)) / bnbSN) / bnbSN := by ring
      _ ≤ (lin : ℝ) / bnbSN := div_le_div_of_nonneg_right hc bnbSN_pos.le
  have hrem_ub : 26 * ((ri : ℝ) / bnbSN) ^ 2 + 20 * ((ri : ℝ) / bnbSN) * ((rj : ℝ) / bnbSN) +
      17 * ((rj : ℝ) / bnbSN) ^ 2 ≤ (rem : ℝ) / bnbSN := by
    have hc := bnbNatCdiv_ge (26 * ri * ri + 20 * ri * rj + 17 * rj * rj) hS_pos
    have hcast : ((26 * ri * ri + 20 * ri * rj + 17 * rj * rj : Nat) : ℝ) =
        26 * (ri : ℝ) ^ 2 + 20 * (ri : ℝ) * (rj : ℝ) + 17 * (rj : ℝ) ^ 2 := by
      push_cast; ring
    rw [hcast] at hc
    calc _ = ((26 * (ri : ℝ) ^ 2 + 20 * (ri : ℝ) * (rj : ℝ) + 17 * (rj : ℝ) ^ 2) / bnbSN) /
            bnbSN := by ring
      _ ≤ (rem : ℝ) / bnbSN := div_le_div_of_nonneg_right hc bnbSN_pos.le
  have htay := ceAu_taylor_bound hi hj hmi hmj hui huj hri hrj
  have habs_diff := abs_sub_abs_le_abs_sub (ceAu hi hj mi mj) (ceAu hi hj ui uj)
  rw [abs_sub_comm] at habs_diff
  have hokR : (229926779224065 : ℝ) + ((lin : ℝ) + (rem : ℝ) + 160) * 100000 ≤
      (bnbIabsNat a : ℝ) * 100000 := by exact_mod_cast hok
  have hmcap_lt : ceMCap < ((bnbIabsNat a : ℝ) - (lin : ℝ) - (rem : ℝ) - 160) / bnbSN := by
    rw [ceMCap_eq, div_lt_div_iff₀ (by norm_num) bnbSN_pos, bnbSN_val]; linarith
  have hlb : ((bnbIabsNat a : ℝ) - (lin : ℝ) - (rem : ℝ) - 160) / bnbSN =
      (bnbIabsNat a : ℝ) / bnbSN - 160 / bnbSN - (lin : ℝ) / bnbSN - (rem : ℝ) / bnbSN := by ring
  linarith

private lemma approx_dd_comp {ha hb hc : Bool} {ma mb mc : ℝ}
    {a1 b1 a2 b2 da1 db2 dc1 dd2 : Int}
    (hA1 : BnbApprox (ceAu ha hb ma mb) a1 160) (hB1 : BnbApprox (ceAu hb ha mb ma) b1 160)
    (hA2 : BnbApprox (ceAu ha hc ma mc) a2 160) (hB2 : BnbApprox (ceAu hc ha mc ma) b2 160)
    (hdA1 : BnbApprox (ceDA1u ha hb ma mb) da1 1484)
    (hdB2 : BnbApprox (ceDA2u hb ha mb ma) db2 828)
    (hdC1 : BnbApprox (ceDA1u ha hc ma mc) dc1 1484)
    (hdD2 : BnbApprox (ceDA2u hc ha mc ma) dd2 828) :
    BnbApprox
      (-((ceDA1u ha hb ma mb * ceAu hb ha mb ma + ceAu ha hb ma mb * ceDA2u hb ha mb ma) +
         (ceDA1u ha hc ma mc * ceAu hc ha mc ma + ceAu ha hc ma mc * ceDA2u hc ha mc ma)))
      (bnbIneg (bnbIadd (bnbIadd (bnbFmul da1 b1) (bnbFmul a1 db2))
                        (bnbIadd (bnbFmul dc1 b2) (bnbFmul a2 dd2)))) 10500 := by
  have t1 := approx_fmul hdA1 hB1 (abs_ceDA1u_le _ _ _ _) (abs_ceAu_le _ _ _ _)
    (by rw [bnbSN_val]; norm_num : _ ≤ (3268 : ℝ))
  have t2 := approx_fmul hA1 hdB2 (abs_ceAu_le _ _ _ _) (abs_ceDA2u_le _ _ _ _)
    (by rw [bnbSN_val]; norm_num : _ ≤ (1964 : ℝ))
  have t3 := approx_fmul hdC1 hB2 (abs_ceDA1u_le _ _ _ _) (abs_ceAu_le _ _ _ _)
    (by rw [bnbSN_val]; norm_num : _ ≤ (3268 : ℝ))
  have t4 := approx_fmul hA2 hdD2 (abs_ceAu_le _ _ _ _) (abs_ceDA2u_le _ _ _ _)
    (by rw [bnbSN_val]; norm_num : _ ≤ (1964 : ℝ))
  exact approx_mono (approx_neg (approx_add (approx_add t1 t2) (approx_add t3 t4))) (by norm_num)

private lemma bnbCheckDetOk_sound {h0 h1 h2 : Bool}
    {m0 m1 m2 u0 u1 u2 : ℝ} {v0 v1 v2 : BnbEval1D} {r0 r1 r2 : Nat}
    (hv0 : Eval1DSound h0 m0 v0) (hv1 : Eval1DSound h1 m1 v1) (hv2 : Eval1DSound h2 m2 v2)
    (hm0 : m0 ∈ Set.Icc (0 : ℝ) 1) (hm1 : m1 ∈ Set.Icc (0 : ℝ) 1) (hm2 : m2 ∈ Set.Icc (0 : ℝ) 1)
    (hu0 : u0 ∈ Set.Icc (0 : ℝ) 1) (hu1 : u1 ∈ Set.Icc (0 : ℝ) 1) (hu2 : u2 ∈ Set.Icc (0 : ℝ) 1)
    (hr0 : |u0 - m0| ≤ (r0 : ℝ) / (bnbSN : ℝ))
    (hr1 : |u1 - m1| ≤ (r1 : ℝ) / (bnbSN : ℝ))
    (hr2 : |u2 - m2| ≤ (r2 : ℝ) / (bnbSN : ℝ))
    (hok : bnbCheckDetOk v0 v1 v2 r0 r1 r2 = true) :
    (9 : ℝ) / 4 <
      3 - (ceAu h0 h1 u0 u1 * ceAu h1 h0 u1 u0 +
           ceAu h0 h2 u0 u2 * ceAu h2 h0 u2 u0 +
           ceAu h1 h2 u1 u2 * ceAu h2 h1 u2 u1) := by
  have hS_pos : 0 < bnbSN := by decide
  obtain ⟨hA01, hdA01_1, hdA01_2⟩ := approx_pair_vals hv0 hv1
  obtain ⟨hA10, hdA10_1, hdA10_2⟩ := approx_pair_vals hv1 hv0
  obtain ⟨hA02, hdA02_1, hdA02_2⟩ := approx_pair_vals hv0 hv2
  obtain ⟨hA20, hdA20_1, hdA20_2⟩ := approx_pair_vals hv2 hv0
  obtain ⟨hA12, hdA12_1, hdA12_2⟩ := approx_pair_vals hv1 hv2
  obtain ⟨hA21, hdA21_1, hdA21_2⟩ := approx_pair_vals hv2 hv1
  have hDetEq : bnbCheckDetOk v0 v1 v2 r0 r1 r2 =
      bnbBindI (bnbIadd (bnbFmul v0.p1 v1.u1) (bnbFmul v0.p2 v1.u2)) fun a01 =>
      bnbBindI (bnbIadd (bnbFmul v1.p1 v0.u1) (bnbFmul v1.p2 v0.u2)) fun a10 =>
      bnbBindI (bnbIadd (bnbFmul v0.p1 v2.u1) (bnbFmul v0.p2 v2.u2)) fun a02 =>
      bnbBindI (bnbIadd (bnbFmul v2.p1 v0.u1) (bnbFmul v2.p2 v0.u2)) fun a20 =>
      bnbBindI (bnbIadd (bnbFmul v1.p1 v2.u1) (bnbFmul v1.p2 v2.u2)) fun a12 =>
      bnbBindI (bnbIadd (bnbFmul v2.p1 v1.u1) (bnbFmul v2.p2 v1.u2)) fun a21 =>
      let da01_1 := bnbIadd (bnbFmul v0.dp1 v1.u1) (bnbFmul v0.dp2 v1.u2)
      let da01_2 := bnbIadd (bnbFmul v0.p1 v1.du1) (bnbFmul v0.p2 v1.du2)
      let da10_1 := bnbIadd (bnbFmul v1.dp1 v0.u1) (bnbFmul v1.dp2 v0.u2)
      let da10_2 := bnbIadd (bnbFmul v1.p1 v0.du1) (bnbFmul v1.p2 v0.du2)
      let da02_1 := bnbIadd (bnbFmul v0.dp1 v2.u1) (bnbFmul v0.dp2 v2.u2)
      let da02_2 := bnbIadd (bnbFmul v0.p1 v2.du1) (bnbFmul v0.p2 v2.du2)
      let da20_1 := bnbIadd (bnbFmul v2.dp1 v0.u1) (bnbFmul v2.dp2 v0.u2)
      let da20_2 := bnbIadd (bnbFmul v2.p1 v0.du1) (bnbFmul v2.p2 v0.du2)
      let da12_1 := bnbIadd (bnbFmul v1.dp1 v2.u1) (bnbFmul v1.dp2 v2.u2)
      let da12_2 := bnbIadd (bnbFmul v1.p1 v2.du1) (bnbFmul v1.p2 v2.du2)
      let da21_1 := bnbIadd (bnbFmul v2.dp1 v1.u1) (bnbFmul v2.dp2 v1.u2)
      let da21_2 := bnbIadd (bnbFmul v2.p1 v1.du1) (bnbFmul v2.p2 v1.du2)
      let det := bnbIsub 12884901888
        (bnbIadd (bnbIadd (bnbFmul a01 a10) (bnbFmul a02 a20)) (bnbFmul a12 a21))
      let dd0 := bnbIneg (bnbIadd (bnbIadd (bnbFmul da01_1 a10) (bnbFmul a01 da10_2))
                                  (bnbIadd (bnbFmul da02_1 a20) (bnbFmul a02 da20_2)))
      let dd1 := bnbIneg (bnbIadd (bnbIadd (bnbFmul da10_1 a01) (bnbFmul a10 da01_2))
                                  (bnbIadd (bnbFmul da12_1 a21) (bnbFmul a12 da21_2)))
      let dd2 := bnbIneg (bnbIadd (bnbIadd (bnbFmul da20_1 a02) (bnbFmul a20 da02_2))
                                  (bnbIadd (bnbFmul da21_1 a12) (bnbFmul a21 da12_2)))
      let remDet := bnbNatCdiv
        (188 * (r0 * r0 + r1 * r1 + r2 * r2) +
         123 * (r0 * r1 + r0 * r2 + r1 * r2)) bnbSN
      let linDet := bnbNatCdiv
        ((bnbIabsNat dd0 + 10500) * r0 + (bnbIabsNat dd1 + 10500) * r1 +
         (bnbIabsNat dd2 + 10500) * r2) bnbSN
      bnbIlt 38654705664 (bnbImul (bnbIsub det (Int.ofNat (linDet + remDet + 1450))) 4) := rfl
  rw [hDetEq] at hok
  simp only [bnbBindI_eq] at hok
  set a01 := bnbIadd (bnbFmul v0.p1 v1.u1) (bnbFmul v0.p2 v1.u2)
  set a10 := bnbIadd (bnbFmul v1.p1 v0.u1) (bnbFmul v1.p2 v0.u2)
  set a02 := bnbIadd (bnbFmul v0.p1 v2.u1) (bnbFmul v0.p2 v2.u2)
  set a20 := bnbIadd (bnbFmul v2.p1 v0.u1) (bnbFmul v2.p2 v0.u2)
  set a12 := bnbIadd (bnbFmul v1.p1 v2.u1) (bnbFmul v1.p2 v2.u2)
  set a21 := bnbIadd (bnbFmul v2.p1 v1.u1) (bnbFmul v2.p2 v1.u2)
  set da01_1 := bnbIadd (bnbFmul v0.dp1 v1.u1) (bnbFmul v0.dp2 v1.u2)
  set da01_2 := bnbIadd (bnbFmul v0.p1 v1.du1) (bnbFmul v0.p2 v1.du2)
  set da10_1 := bnbIadd (bnbFmul v1.dp1 v0.u1) (bnbFmul v1.dp2 v0.u2)
  set da10_2 := bnbIadd (bnbFmul v1.p1 v0.du1) (bnbFmul v1.p2 v0.du2)
  set da02_1 := bnbIadd (bnbFmul v0.dp1 v2.u1) (bnbFmul v0.dp2 v2.u2)
  set da02_2 := bnbIadd (bnbFmul v0.p1 v2.du1) (bnbFmul v0.p2 v2.du2)
  set da20_1 := bnbIadd (bnbFmul v2.dp1 v0.u1) (bnbFmul v2.dp2 v0.u2)
  set da20_2 := bnbIadd (bnbFmul v2.p1 v0.du1) (bnbFmul v2.p2 v0.du2)
  set da12_1 := bnbIadd (bnbFmul v1.dp1 v2.u1) (bnbFmul v1.dp2 v2.u2)
  set da12_2 := bnbIadd (bnbFmul v1.p1 v2.du1) (bnbFmul v1.p2 v2.du2)
  set da21_1 := bnbIadd (bnbFmul v2.dp1 v1.u1) (bnbFmul v2.dp2 v1.u2)
  set da21_2 := bnbIadd (bnbFmul v2.p1 v1.du1) (bnbFmul v2.p2 v1.du2)
  set detI := bnbIsub 12884901888
    (bnbIadd (bnbIadd (bnbFmul a01 a10) (bnbFmul a02 a20)) (bnbFmul a12 a21))
  set dd0I := bnbIneg (bnbIadd (bnbIadd (bnbFmul da01_1 a10) (bnbFmul a01 da10_2))
                               (bnbIadd (bnbFmul da02_1 a20) (bnbFmul a02 da20_2)))
  set dd1I := bnbIneg (bnbIadd (bnbIadd (bnbFmul da10_1 a01) (bnbFmul a10 da01_2))
                               (bnbIadd (bnbFmul da12_1 a21) (bnbFmul a12 da21_2)))
  set dd2I := bnbIneg (bnbIadd (bnbIadd (bnbFmul da20_1 a02) (bnbFmul a20 da02_2))
                               (bnbIadd (bnbFmul da21_1 a12) (bnbFmul a21 da12_2)))
  set remDet := bnbNatCdiv
    (188 * (r0 * r0 + r1 * r1 + r2 * r2) + 123 * (r0 * r1 + r0 * r2 + r1 * r2)) bnbSN
  set linDet := bnbNatCdiv
    ((bnbIabsNat dd0I + 10500) * r0 + (bnbIabsNat dd1I + 10500) * r1 +
     (bnbIabsNat dd2I + 10500) * r2) bnbSN
  have h3 : BnbApprox (3 : ℝ) 12884901888 0 := by unfold BnbApprox; rw [bnbSN_val]; norm_num
  have hdetA : BnbApprox
      (3 - (ceAu h0 h1 m0 m1 * ceAu h1 h0 m1 m0 + ceAu h0 h2 m0 m2 * ceAu h2 h0 m2 m0 +
            ceAu h1 h2 m1 m2 * ceAu h2 h1 m2 m1)) detI 1450 := by
    have hp01 := approx_fmul hA01 hA10 (abs_ceAu_le _ _ _ _) (abs_ceAu_le _ _ _ _)
      (by rw [bnbSN_val]; norm_num : _ ≤ (483 : ℝ))
    have hp02 := approx_fmul hA02 hA20 (abs_ceAu_le _ _ _ _) (abs_ceAu_le _ _ _ _)
      (by rw [bnbSN_val]; norm_num : _ ≤ (483 : ℝ))
    have hp12 := approx_fmul hA12 hA21 (abs_ceAu_le _ _ _ _) (abs_ceAu_le _ _ _ _)
      (by rw [bnbSN_val]; norm_num : _ ≤ (483 : ℝ))
    exact approx_mono (approx_sub h3 (approx_add (approx_add hp01 hp02) hp12)) (by norm_num)
  have hdd0A := approx_dd_comp hA01 hA10 hA02 hA20 hdA01_1 hdA10_2 hdA02_1 hdA20_2
  have hdd1A := approx_dd_comp hA10 hA01 hA12 hA21 hdA10_1 hdA01_2 hdA12_1 hdA21_2
  have hdd2A := approx_dd_comp hA20 hA02 hA21 hA12 hdA20_1 hdA02_2 hdA21_1 hdA12_2
  have hlin_ub :
      |-((ceDA1u h0 h1 m0 m1 * ceAu h1 h0 m1 m0 + ceAu h0 h1 m0 m1 * ceDA2u h1 h0 m1 m0) +
         (ceDA1u h0 h2 m0 m2 * ceAu h2 h0 m2 m0 + ceAu h0 h2 m0 m2 * ceDA2u h2 h0 m2 m0))| *
        ((r0 : ℝ) / bnbSN) +
      |-((ceDA1u h1 h0 m1 m0 * ceAu h0 h1 m0 m1 + ceAu h1 h0 m1 m0 * ceDA2u h0 h1 m0 m1) +
         (ceDA1u h1 h2 m1 m2 * ceAu h2 h1 m2 m1 + ceAu h1 h2 m1 m2 * ceDA2u h2 h1 m2 m1))| *
        ((r1 : ℝ) / bnbSN) +
      |-((ceDA1u h2 h0 m2 m0 * ceAu h0 h2 m0 m2 + ceAu h2 h0 m2 m0 * ceDA2u h0 h2 m0 m2) +
         (ceDA1u h2 h1 m2 m1 * ceAu h1 h2 m1 m2 + ceAu h2 h1 m2 m1 * ceDA2u h1 h2 m1 m2))| *
        ((r2 : ℝ) / bnbSN) ≤ (linDet : ℝ) / bnbSN := by
    have h0' := mul_le_mul_of_nonneg_right (approx_abs_ub hdd0A) (by positivity : 0 ≤
      (r0 : ℝ) / bnbSN)
    have h1' := mul_le_mul_of_nonneg_right (approx_abs_ub hdd1A) (by positivity : 0 ≤
      (r1 : ℝ) / bnbSN)
    have h2' := mul_le_mul_of_nonneg_right (approx_abs_ub hdd2A) (by positivity : 0 ≤
      (r2 : ℝ) / bnbSN)
    have hc := bnbNatCdiv_ge ((bnbIabsNat dd0I + 10500) * r0 + (bnbIabsNat dd1I + 10500) * r1 +
      (bnbIabsNat dd2I + 10500) * r2) hS_pos
    have hcast : (((bnbIabsNat dd0I + 10500) * r0 + (bnbIabsNat dd1I + 10500) * r1 +
        (bnbIabsNat dd2I + 10500) * r2 : Nat) : ℝ) =
        ((bnbIabsNat dd0I : ℝ) + 10500) * (r0 : ℝ) + ((bnbIabsNat dd1I : ℝ) + 10500) * (r1 : ℝ) +
        ((bnbIabsNat dd2I : ℝ) + 10500) * (r2 : ℝ) := by push_cast; ring
    rw [hcast] at hc
    calc _ ≤ _ := add_le_add (add_le_add h0' h1') h2'
      _ = ((((bnbIabsNat dd0I : ℝ) + 10500) * (r0 : ℝ) +
            ((bnbIabsNat dd1I : ℝ) + 10500) * (r1 : ℝ) +
            ((bnbIabsNat dd2I : ℝ) + 10500) * (r2 : ℝ)) / bnbSN) / bnbSN := by ring
      _ ≤ (linDet : ℝ) / bnbSN := div_le_div_of_nonneg_right hc bnbSN_pos.le
  have hrem_ub :
      188 * (((r0 : ℝ) / bnbSN) ^ 2 + ((r1 : ℝ) / bnbSN) ^ 2 + ((r2 : ℝ) / bnbSN) ^ 2) +
      123 * (((r0 : ℝ) / bnbSN) * ((r1 : ℝ) / bnbSN) + ((r0 : ℝ) / bnbSN) * ((r2 : ℝ) / bnbSN) +
             ((r1 : ℝ) / bnbSN) * ((r2 : ℝ) / bnbSN)) ≤ (remDet : ℝ) / bnbSN := by
    have hc := bnbNatCdiv_ge
      (188 * (r0 * r0 + r1 * r1 + r2 * r2) + 123 * (r0 * r1 + r0 * r2 + r1 * r2)) hS_pos
    have hcast : ((188 * (r0 * r0 + r1 * r1 + r2 * r2) +
        123 * (r0 * r1 + r0 * r2 + r1 * r2) : Nat) : ℝ) =
        188 * ((r0 : ℝ) ^ 2 + (r1 : ℝ) ^ 2 + (r2 : ℝ) ^ 2) +
        123 * ((r0 : ℝ) * (r1 : ℝ) + (r0 : ℝ) * (r2 : ℝ) + (r1 : ℝ) * (r2 : ℝ)) := by
      push_cast; ring
    rw [hcast] at hc
    calc _ = ((188 * ((r0 : ℝ) ^ 2 + (r1 : ℝ) ^ 2 + (r2 : ℝ) ^ 2) +
               123 * ((r0 : ℝ) * (r1 : ℝ) + (r0 : ℝ) * (r2 : ℝ) + (r1 : ℝ) * (r2 : ℝ))) / bnbSN) /
               bnbSN := by ring
      _ ≤ (remDet : ℝ) / bnbSN := div_le_div_of_nonneg_right hc bnbSN_pos.le
  have hlt := bnbIlt_true hok
  rw [bnbImul_eq, bnbIsub_eq] at hlt
  simp only [Int.ofNat_eq_natCast] at hlt
  push_cast at hlt
  have htay := ceDetS_taylor_bound (h0 := h0) (h1 := h1) (h2 := h2) hm0 hm1 hm2 hu0 hu1 hu2
    hr0 hr1 hr2
  have hdet_lb : (detI : ℝ) / bnbSN - 1450 / bnbSN ≤
      3 - (ceAu h0 h1 m0 m1 * ceAu h1 h0 m1 m0 + ceAu h0 h2 m0 m2 * ceAu h2 h0 m2 m0 +
           ceAu h1 h2 m1 m2 * ceAu h2 h1 m2 m1) := by
    unfold BnbApprox at hdetA; linarith [(abs_le.mp hdetA).1]
  have h94 : (9 : ℝ) / 4 < ((detI : ℝ) - ((linDet : ℝ) + (remDet : ℝ) + 1450)) / bnbSN := by
    rw [div_lt_div_iff₀ (by norm_num) bnbSN_pos, bnbSN_val]; linarith
  have hcomb : ((detI : ℝ) - ((linDet : ℝ) + (remDet : ℝ) + 1450)) / bnbSN =
      (detI : ℝ) / bnbSN - 1450 / bnbSN - (linDet : ℝ) / bnbSN - (remDet : ℝ) / bnbSN := by ring
  linarith

private lemma box_mid_rad {lo hi : Nat} {x : ℝ}
    (hle : lo ≤ hi) (hhi : hi ≤ bnbSN)
    (hx_lo : (lo : ℝ) / (bnbSN : ℝ) ≤ x) (hx_hi : x ≤ (hi : ℝ) / (bnbSN : ℝ)) :
    let m := (lo + hi) / 2
    let r := (hi - lo + 1) / 2
    m ≤ bnbSN ∧
    ((m : ℝ) / (bnbSN : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ∧
    |x - (m : ℝ) / (bnbSN : ℝ)| ≤ (r : ℝ) / (bnbSN : ℝ) := by
  intro m r
  have hm_le : m ≤ bnbSN := by omega
  have h1R : (m : ℝ) - (r : ℝ) ≤ (lo : ℝ) := by
    have : (m : ℝ) ≤ (lo : ℝ) + (r : ℝ) := by exact_mod_cast (by omega : m ≤ lo + r)
    linarith
  have h2R : (hi : ℝ) ≤ (m : ℝ) + (r : ℝ) := by exact_mod_cast (by omega : hi ≤ m + r)
  refine ⟨hm_le, ⟨by positivity, (div_le_one bnbSN_pos).mpr (by exact_mod_cast hm_le)⟩, ?_⟩
  rw [abs_le]
  constructor
  · have := div_le_div_of_nonneg_right h1R bnbSN_pos.le; rw [sub_div] at this; linarith
  · have := div_le_div_of_nonneg_right h2R bnbSN_pos.le; rw [add_div] at this; linarith

private lemma ceAu_eq_ceA (hi hj : Bool) (ui uj : ℝ) :
    ceAu hi hj ui uj = ceA (ceHalfPhi hi ui) (ceHalfPhi hj uj) := by
  rw [ceAu_eq, ceA_def, ceP1u_eq, ceP2u_eq, ceU1u_eq, ceU2u_eq,
    cePsi_fst, cePsi_snd, ceU_fst, ceU_snd]

private lemma pair_lt_offDiagMax {h : Fin 3 → Bool} {u : Fin 3 → ℝ} {i j : Fin 3} (hij : i ≠ j)
    (hlt : ceMCap < |ceAu (h i) (h j) (u i) (u j)|) :
    ceMCap < discreteOffDiagMax (by decide : 1 < 3)
      (fun a b ↦ |ceA (ceHalfPhi (h a) (u a)) (ceHalfPhi (h b) (u b))|) := by
  rw [ceAu_eq_ceA] at hlt
  exact hlt.trans_le (le_discreteOffDiagMax (by decide : 1 < 3)
    (fun a b ↦ |ceA (ceHalfPhi (h a) (u a)) (ceHalfPhi (h b) (u b))|) hij)

private lemma bnbCheckNode_sound {h : Fin 3 → Bool} {u : Fin 3 → ℝ} {useDet : Bool}
    {lo0 hi0 lo1 hi1 lo2 hi2 : Nat} {v0 v1 v2 : BnbEval1D}
    (hle0 : lo0 ≤ hi0) (hhi0 : hi0 ≤ bnbSN)
    (hle1 : lo1 ≤ hi1) (hhi1 : hi1 ≤ bnbSN)
    (hle2 : lo2 ≤ hi2) (hhi2 : hi2 ≤ bnbSN)
    (hu0 : (lo0 : ℝ) / bnbSN ≤ u 0 ∧ u 0 ≤ (hi0 : ℝ) / bnbSN)
    (hu1 : (lo1 : ℝ) / bnbSN ≤ u 1 ∧ u 1 ≤ (hi1 : ℝ) / bnbSN)
    (hu2 : (lo2 : ℝ) / bnbSN ≤ u 2 ∧ u 2 ≤ (hi2 : ℝ) / bnbSN)
    (hv0 : Eval1DSound (h 0) (((lo0 + hi0) / 2 : Nat) / (bnbSN : ℝ)) v0)
    (hv1 : Eval1DSound (h 1) (((lo1 + hi1) / 2 : Nat) / (bnbSN : ℝ)) v1)
    (hv2 : Eval1DSound (h 2) (((lo2 + hi2) / 2 : Nat) / (bnbSN : ℝ)) v2)
    (hmono : ∀ i j : Fin 3, i < j → h i = h j → u i ≤ u j)
    (hdet_le : ceDetS (fun i ↦ ceHalfPhi (h i) (u i)) ≤ 9 / 4)
    (hok : bnbCheckNode (h 0) (h 1) (h 2) useDet lo0 hi0 lo1 hi1 lo2 hi2 v0 v1 v2 = true) :
    ceMCap < discreteOffDiagMax (by decide : 1 < 3)
      (fun j k ↦ |ceA (ceHalfPhi (h j) (u j)) (ceHalfPhi (h k) (u k))|) := by
  change (if h 0 == h 1 && Nat.ble (hi1 + 1) lo0 then true
    else if h 1 == h 2 && Nat.ble (hi2 + 1) lo1 then true
    else if h 0 == h 2 && Nat.ble (hi2 + 1) lo0 then true
    else
      let r0 := (hi0 - lo0 + 1) / 2
      let r1 := (hi1 - lo1 + 1) / 2
      let r2 := (hi2 - lo2 + 1) / 2
      if bnbCheckPairOk v0 v1 r0 r1 then true else
      if bnbCheckPairOk v1 v0 r1 r0 then true else
      if bnbCheckPairOk v0 v2 r0 r2 then true else
      if bnbCheckPairOk v2 v0 r2 r0 then true else
      if bnbCheckPairOk v1 v2 r1 r2 then true else
      if bnbCheckPairOk v2 v1 r2 r1 then true else
      if useDet then bnbCheckDetOk v0 v1 v2 r0 r1 r2 else false) = true at hok
  by_cases hm01 : (h 0 == h 1 && Nat.ble (hi1 + 1) lo0) = true
  · exfalso; simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hm01
    have hlt : (hi1 : ℝ) < (lo0 : ℝ) := by exact_mod_cast (by omega : hi1 < lo0)
    have := div_lt_div_of_pos_right hlt bnbSN_pos
    linarith [hmono 0 1 (by decide) hm01.1, hu0.1, hu1.2]
  simp only [hm01, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hm12 : (h 1 == h 2 && Nat.ble (hi2 + 1) lo1) = true
  · exfalso; simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hm12
    have hlt : (hi2 : ℝ) < (lo1 : ℝ) := by exact_mod_cast (by omega : hi2 < lo1)
    have := div_lt_div_of_pos_right hlt bnbSN_pos
    linarith [hmono 1 2 (by decide) hm12.1, hu1.1, hu2.2]
  simp only [hm12, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hm02 : (h 0 == h 2 && Nat.ble (hi2 + 1) lo0) = true
  · exfalso; simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hm02
    have hlt : (hi2 : ℝ) < (lo0 : ℝ) := by exact_mod_cast (by omega : hi2 < lo0)
    have := div_lt_div_of_pos_right hlt bnbSN_pos
    linarith [hmono 0 2 (by decide) hm02.1, hu0.1, hu2.2]
  simp only [hm02, Bool.false_eq_true, ↓reduceIte] at hok
  have hu0I : u 0 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hu0.1, show (0 : ℝ) ≤ (lo0 : ℝ) / bnbSN by positivity],
     hu0.2.trans ((div_le_one bnbSN_pos).mpr (by exact_mod_cast hhi0))⟩
  have hu1I : u 1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hu1.1, show (0 : ℝ) ≤ (lo1 : ℝ) / bnbSN by positivity],
     hu1.2.trans ((div_le_one bnbSN_pos).mpr (by exact_mod_cast hhi1))⟩
  have hu2I : u 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hu2.1, show (0 : ℝ) ≤ (lo2 : ℝ) / bnbSN by positivity],
     hu2.2.trans ((div_le_one bnbSN_pos).mpr (by exact_mod_cast hhi2))⟩
  obtain ⟨_, hm0I, hr0⟩ := box_mid_rad hle0 hhi0 hu0.1 hu0.2
  obtain ⟨_, hm1I, hr1⟩ := box_mid_rad hle1 hhi1 hu1.1 hu1.2
  obtain ⟨_, hm2I, hr2⟩ := box_mid_rad hle2 hhi2 hu2.1 hu2.2
  by_cases hp01 : bnbCheckPairOk v0 v1 ((hi0 - lo0 + 1) / 2) ((hi1 - lo1 + 1) / 2) = true
  · exact pair_lt_offDiagMax (i := 0) (j := 1) (by decide)
      (bnbCheckPairOk_sound hv0 hv1 hm0I hm1I hu0I hu1I hr0 hr1 hp01)
  simp only [hp01, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hp10 : bnbCheckPairOk v1 v0 ((hi1 - lo1 + 1) / 2) ((hi0 - lo0 + 1) / 2) = true
  · exact pair_lt_offDiagMax (i := 1) (j := 0) (by decide)
      (bnbCheckPairOk_sound hv1 hv0 hm1I hm0I hu1I hu0I hr1 hr0 hp10)
  simp only [hp10, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hp02 : bnbCheckPairOk v0 v2 ((hi0 - lo0 + 1) / 2) ((hi2 - lo2 + 1) / 2) = true
  · exact pair_lt_offDiagMax (i := 0) (j := 2) (by decide)
      (bnbCheckPairOk_sound hv0 hv2 hm0I hm2I hu0I hu2I hr0 hr2 hp02)
  simp only [hp02, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hp20 : bnbCheckPairOk v2 v0 ((hi2 - lo2 + 1) / 2) ((hi0 - lo0 + 1) / 2) = true
  · exact pair_lt_offDiagMax (i := 2) (j := 0) (by decide)
      (bnbCheckPairOk_sound hv2 hv0 hm2I hm0I hu2I hu0I hr2 hr0 hp20)
  simp only [hp20, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hp12 : bnbCheckPairOk v1 v2 ((hi1 - lo1 + 1) / 2) ((hi2 - lo2 + 1) / 2) = true
  · exact pair_lt_offDiagMax (i := 1) (j := 2) (by decide)
      (bnbCheckPairOk_sound hv1 hv2 hm1I hm2I hu1I hu2I hr1 hr2 hp12)
  simp only [hp12, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hp21 : bnbCheckPairOk v2 v1 ((hi2 - lo2 + 1) / 2) ((hi1 - lo1 + 1) / 2) = true
  · exact pair_lt_offDiagMax (i := 2) (j := 1) (by decide)
      (bnbCheckPairOk_sound hv2 hv1 hm2I hm1I hu2I hu1I hr2 hr1 hp21)
  simp only [hp21, Bool.false_eq_true, ↓reduceIte] at hok
  cases useDet
  · simp at hok
  · exfalso
    simp only [↓reduceIte] at hok
    have hgt := bnbCheckDetOk_sound hv0 hv1 hv2 hm0I hm1I hm2I hu0I hu1I hu2I hr0 hr1 hr2 hok
    rw [ceDetS_def] at hdet_le
    simp only [ceAu_eq_ceA] at hgt
    linarith

private lemma bnbCheckBoxAux_sound {h : Fin 3 → Bool} {u : Fin 3 → ℝ} {useDet : Bool} :
    ∀ (fuel : Nat) {lo0 hi0 lo1 hi1 lo2 hi2 : Nat} {v0 v1 v2 : BnbEval1D},
    lo0 ≤ hi0 → hi0 ≤ bnbSN → lo1 ≤ hi1 → hi1 ≤ bnbSN → lo2 ≤ hi2 → hi2 ≤ bnbSN →
    ((lo0 : ℝ) / bnbSN ≤ u 0 ∧ u 0 ≤ (hi0 : ℝ) / bnbSN) →
    ((lo1 : ℝ) / bnbSN ≤ u 1 ∧ u 1 ≤ (hi1 : ℝ) / bnbSN) →
    ((lo2 : ℝ) / bnbSN ≤ u 2 ∧ u 2 ≤ (hi2 : ℝ) / bnbSN) →
    Eval1DSound (h 0) (((lo0 + hi0) / 2 : Nat) / (bnbSN : ℝ)) v0 →
    Eval1DSound (h 1) (((lo1 + hi1) / 2 : Nat) / (bnbSN : ℝ)) v1 →
    Eval1DSound (h 2) (((lo2 + hi2) / 2 : Nat) / (bnbSN : ℝ)) v2 →
    (∀ i j : Fin 3, i < j → h i = h j → u i ≤ u j) →
    ceDetS (fun i ↦ ceHalfPhi (h i) (u i)) ≤ 9 / 4 →
    bnbCheckBoxAux (h 0) (h 1) (h 2) useDet fuel lo0 hi0 lo1 hi1 lo2 hi2 v0 v1 v2 = true →
    ceMCap < discreteOffDiagMax (by decide : 1 < 3)
      (fun j k ↦ |ceA (ceHalfPhi (h j) (u j)) (ceHalfPhi (h k) (u k))|)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hok => by
    simp [bnbCheckBoxAux] at hok
  | fuel + 1, lo0, hi0, lo1, hi1, lo2, hi2, v0, v1, v2,
      hle0, hhi0, hle1, hhi1, hle2, hhi2, hu0, hu1, hu2, hv0, hv1, hv2, hmono, hdet_le, hok => by
    unfold bnbCheckBoxAux at hok
    by_cases hnd : bnbCheckNode (h 0) (h 1) (h 2) useDet lo0 hi0 lo1 hi1 lo2 hi2 v0 v1 v2 = true
    · exact bnbCheckNode_sound hle0 hhi0 hle1 hhi1 hle2 hhi2 hu0 hu1 hu2 hv0 hv1 hv2
        hmono hdet_le hnd
    · simp only [hnd, Bool.false_eq_true, ↓reduceIte, bnbBindE_eq] at hok
      set r0 := (hi0 - lo0 + 1) / 2
      set r1 := (hi1 - lo1 + 1) / 2
      set r2 := (hi2 - lo2 + 1) / 2
      by_cases hs0 : (Nat.ble r1 r0 && Nat.ble r2 r0) = true
      · simp only [hs0, ↓reduceIte] at hok
        set m0 := (lo0 + hi0) / 2
        by_cases hL : bnbCheckBoxAux (h 0) (h 1) (h 2) useDet fuel lo0 m0 lo1 hi1 lo2 hi2
            (bnbEval1d (h 0) ((lo0 + m0) / 2)) v1 v2 = true
        · simp only [hL, ↓reduceIte] at hok
          rcases le_total (u 0) ((m0 : ℝ) / bnbSN) with huL | huR
          · exact bnbCheckBoxAux_sound fuel (by omega) (by omega) hle1 hhi1 hle2 hhi2
              ⟨hu0.1, huL⟩ hu1 hu2 (bnbEval1d_sound (h 0) (by omega)) hv1 hv2 hmono hdet_le hL
          · exact bnbCheckBoxAux_sound fuel (by omega) hhi0 hle1 hhi1 hle2 hhi2
              ⟨huR, hu0.2⟩ hu1 hu2 (bnbEval1d_sound (h 0) (by omega)) hv1 hv2 hmono hdet_le hok
        · simp only [hL, Bool.false_eq_true, ↓reduceIte] at hok
      · simp only [hs0, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases hs1 : Nat.ble r2 r1 = true
        · simp only [hs1, ↓reduceIte] at hok
          set m1 := (lo1 + hi1) / 2
          by_cases hL : bnbCheckBoxAux (h 0) (h 1) (h 2) useDet fuel lo0 hi0 lo1 m1 lo2 hi2
              v0 (bnbEval1d (h 1) ((lo1 + m1) / 2)) v2 = true
          · simp only [hL, ↓reduceIte] at hok
            rcases le_total (u 1) ((m1 : ℝ) / bnbSN) with huL | huR
            · exact bnbCheckBoxAux_sound fuel hle0 hhi0 (by omega) (by omega) hle2 hhi2
                hu0 ⟨hu1.1, huL⟩ hu2 hv0 (bnbEval1d_sound (h 1) (by omega)) hv2 hmono hdet_le hL
            · exact bnbCheckBoxAux_sound fuel hle0 hhi0 (by omega) hhi1 hle2 hhi2
                hu0 ⟨huR, hu1.2⟩ hu2 hv0 (bnbEval1d_sound (h 1) (by omega)) hv2 hmono hdet_le hok
          · simp only [hL, Bool.false_eq_true, ↓reduceIte] at hok
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte] at hok
          set m2 := (lo2 + hi2) / 2
          by_cases hL : bnbCheckBoxAux (h 0) (h 1) (h 2) useDet fuel lo0 hi0 lo1 hi1 lo2 m2
              v0 v1 (bnbEval1d (h 2) ((lo2 + m2) / 2)) = true
          · simp only [hL, ↓reduceIte] at hok
            rcases le_total (u 2) ((m2 : ℝ) / bnbSN) with huL | huR
            · exact bnbCheckBoxAux_sound fuel hle0 hhi0 hle1 hhi1 (by omega) (by omega)
                hu0 hu1 ⟨hu2.1, huL⟩ hv0 hv1 (bnbEval1d_sound (h 2) (by omega)) hmono hdet_le hL
            · exact bnbCheckBoxAux_sound fuel hle0 hhi0 hle1 hhi1 (by omega) hhi2
                hu0 hu1 ⟨huR, hu2.2⟩ hv0 hv1 (bnbEval1d_sound (h 2) (by omega)) hmono hdet_le hok
          · simp only [hL, Bool.false_eq_true, ↓reduceIte] at hok

private lemma bnbCheckBox_sound {h : Fin 3 → Bool} {u : Fin 3 → ℝ} {useDet : Bool} {fuel : Nat}
    {lo0 hi0 lo1 hi1 lo2 hi2 : Nat}
    (hle0 : lo0 ≤ hi0) (hhi0 : hi0 ≤ bnbSN)
    (hle1 : lo1 ≤ hi1) (hhi1 : hi1 ≤ bnbSN)
    (hle2 : lo2 ≤ hi2) (hhi2 : hi2 ≤ bnbSN)
    (hu0 : (lo0 : ℝ) / bnbSN ≤ u 0 ∧ u 0 ≤ (hi0 : ℝ) / bnbSN)
    (hu1 : (lo1 : ℝ) / bnbSN ≤ u 1 ∧ u 1 ≤ (hi1 : ℝ) / bnbSN)
    (hu2 : (lo2 : ℝ) / bnbSN ≤ u 2 ∧ u 2 ≤ (hi2 : ℝ) / bnbSN)
    (hmono : ∀ i j : Fin 3, i < j → h i = h j → u i ≤ u j)
    (hdet_le : ceDetS (fun i ↦ ceHalfPhi (h i) (u i)) ≤ 9 / 4)
    (hok : bnbCheckBox (h 0) (h 1) (h 2) useDet fuel lo0 hi0 lo1 hi1 lo2 hi2 = true) :
    ceMCap < discreteOffDiagMax (by decide : 1 < 3)
      (fun j k ↦ |ceA (ceHalfPhi (h j) (u j)) (ceHalfPhi (h k) (u k))|) := by
  change bnbBindE (bnbEval1d (h 0) ((lo0 + hi0) / 2)) (fun v0 =>
    bnbBindE (bnbEval1d (h 1) ((lo1 + hi1) / 2)) (fun v1 =>
    bnbBindE (bnbEval1d (h 2) ((lo2 + hi2) / 2)) (fun v2 =>
      bnbCheckBoxAux (h 0) (h 1) (h 2) useDet fuel lo0 hi0 lo1 hi1 lo2 hi2 v0 v1 v2))) = true
    at hok
  simp only [bnbBindE_eq] at hok
  exact bnbCheckBoxAux_sound fuel hle0 hhi0 hle1 hhi1 hle2 hhi2 hu0 hu1 hu2
    (bnbEval1d_sound (h 0) (by omega))
    (bnbEval1d_sound (h 1) (by omega))
    (bnbEval1d_sound (h 2) (by omega))
    hmono hdet_le hok

/-! ### Section 3: Global branch-and-bound refutation outside `ceInUBnb` -/

/-- Global branch-and-bound refutation outside `ceInUBnb`: every ordered half-circle triple
`(h, u) ∈ [0, 1]³ \ ceInUBnb` with `ceDetS ≤ 9 / 4` has off-diagonal Gram maximum strictly
exceeding `ceMCap`. -/
theorem bnb_refutes_outside_ceInUBnb {h : Fin 3 → Bool} {u : Fin 3 → ℝ}
    (hh : h = ![false, false, false] ∨ h = ![false, false, true] ∨
      h = ![false, true, true] ∨ h = ![true, true, true])
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    (hmono : ∀ i j : Fin 3, i < j → h i = h j → u i ≤ u j)
    (hnot : ¬ ceInUBnb h u)
    (hdet_pos : 0 < ceDetS (fun i ↦ ceHalfPhi (h i) (u i)))
    (hdet_le : ceDetS (fun i ↦ ceHalfPhi (h i) (u i)) ≤ 9 / 4) :
    ceMCap < discreteOffDiagMax (by decide : 1 < 3)
      (fun j k ↦ |ceA (ceHalfPhi (h j) (u j)) (ceHalfPhi (h k) (u k))|) := by
  have hu0 : ((0 : Nat) : ℝ) / bnbSN ≤ u 0 ∧ u 0 ≤ (bnbSN : ℝ) / bnbSN := by
    simp only [Nat.cast_zero, zero_div, div_self bnbSN_pos.ne']; exact hu 0
  have hu1 : ((0 : Nat) : ℝ) / bnbSN ≤ u 1 ∧ u 1 ≤ (bnbSN : ℝ) / bnbSN := by
    simp only [Nat.cast_zero, zero_div, div_self bnbSN_pos.ne']; exact hu 1
  have hu2 : ((0 : Nat) : ℝ) / bnbSN ≤ u 2 ∧ u 2 ≤ (bnbSN : ℝ) / bnbSN := by
    simp only [Nat.cast_zero, zero_div, div_self bnbSN_pos.ne']; exact hu 2
  rcases hh with rfl | rfl | rfl | rfl
  · exact bnbCheckBox_sound (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hu0 hu1 hu2 hmono hdet_le bnbCert_fff
  · rcases le_total (u 0) (((bnbSN / 2 : Nat) : ℝ) / bnbSN) with hL | hR
    · exact bnbCheckBox_sound (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) ⟨hu0.1, hL⟩ hu1 hu2 hmono hdet_le bnbCert_fft_L
    · exact bnbCheckBox_sound (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) ⟨hR, hu0.2⟩ hu1 hu2 hmono hdet_le bnbCert_fft_R
  · have hnot_box : ¬ (∀ i : Fin 3, |u i - ceUCenter i| ≤ (3 : ℝ) / 4096) := fun hall ↦
      hnot (ceInUBnb_iff.mpr ⟨rfl, hall⟩)
    have ha0_eq : ((2473 * 1048576 : Nat) : ℝ) / bnbSN = 2473 / 4096 := by rw [bnbSN_val]; norm_num
    have hb0_eq : ((2479 * 1048576 : Nat) : ℝ) / bnbSN = 2479 / 4096 := by rw [bnbSN_val]; norm_num
    have ha1_eq : ((1553 * 1048576 : Nat) : ℝ) / bnbSN = 1553 / 4096 := by rw [bnbSN_val]; norm_num
    have hb1_eq : ((1559 * 1048576 : Nat) : ℝ) / bnbSN = 1559 / 4096 := by rw [bnbSN_val]; norm_num
    have ha2_eq : ((3986 * 1048576 : Nat) : ℝ) / bnbSN = 3986 / 4096 := by rw [bnbSN_val]; norm_num
    have hb2_eq : ((3992 * 1048576 : Nat) : ℝ) / bnbSN = 3992 / 4096 := by rw [bnbSN_val]; norm_num
    by_cases h0L : u 0 ≤ ((2473 * 1048576 : Nat) : ℝ) / bnbSN
    · rcases le_total (u 0) (((2400 * 1048576 : Nat) : ℝ) / bnbSN) with hfar | hnear
      · exact bnbCheckBox_sound (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) ⟨hu0.1, hfar⟩ hu1 hu2 hmono hdet_le bnbCert_ftt_0L_far
      · rcases le_total (u 1) (((1553 * 1048576 : Nat) : ℝ) / bnbSN) with h1L | h1ge
        · rcases le_total (u 2) (((3840 * 1048576 : Nat) : ℝ) / bnbSN) with h2L | h2R
          · exact bnbCheckBox_sound (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) ⟨hnear, h0L⟩ ⟨hu1.1, h1L⟩ ⟨hu2.1, h2L⟩
              hmono hdet_le bnbCert_ftt_0L_1L_L
          · exact bnbCheckBox_sound (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) ⟨hnear, h0L⟩ ⟨hu1.1, h1L⟩ ⟨h2R, hu2.2⟩
              hmono hdet_le bnbCert_ftt_0L_1L_R
        · rcases le_total (u 1) (((1559 * 1048576 : Nat) : ℝ) / bnbSN) with h1M | h1R
          · exact bnbCheckBox_sound (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) ⟨hnear, h0L⟩ ⟨h1ge, h1M⟩ hu2
              hmono hdet_le bnbCert_ftt_0L_1M
          · exact bnbCheckBox_sound (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) ⟨hnear, h0L⟩ ⟨h1R, hu1.2⟩ hu2
              hmono hdet_le bnbCert_ftt_0L_1R
    · by_cases h0R : ((2479 * 1048576 : Nat) : ℝ) / bnbSN ≤ u 0
      · rcases le_total (((2560 * 1048576 : Nat) : ℝ) / bnbSN) (u 0) with hfar | hnear
        · exact bnbCheckBox_sound (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) ⟨hfar, hu0.2⟩ hu1 hu2 hmono hdet_le bnbCert_ftt_0R_far
        · rcases le_total (u 1) (((1553 * 1048576 : Nat) : ℝ) / bnbSN) with h1L | h1ge
          · rcases le_total (u 2) (((3840 * 1048576 : Nat) : ℝ) / bnbSN) with h2L | h2R
            · exact bnbCheckBox_sound (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) ⟨h0R, hnear⟩ ⟨hu1.1, h1L⟩ ⟨hu2.1, h2L⟩
                hmono hdet_le bnbCert_ftt_0R_1L_L
            · exact bnbCheckBox_sound (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) ⟨h0R, hnear⟩ ⟨hu1.1, h1L⟩ ⟨h2R, hu2.2⟩
                hmono hdet_le bnbCert_ftt_0R_1L_R
          · rcases le_total (u 1) (((1559 * 1048576 : Nat) : ℝ) / bnbSN) with h1M | h1R
            · exact bnbCheckBox_sound (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) ⟨h0R, hnear⟩ ⟨h1ge, h1M⟩ hu2
                hmono hdet_le bnbCert_ftt_0R_1M
            · rcases le_total (u 2) (((3840 * 1048576 : Nat) : ℝ) / bnbSN) with h2L | h2R
              · exact bnbCheckBox_sound (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) ⟨h0R, hnear⟩ ⟨h1R, hu1.2⟩ ⟨hu2.1, h2L⟩
                  hmono hdet_le bnbCert_ftt_0R_1R_L
              · rcases le_total (u 1) (((1600 * 1048576 : Nat) : ℝ) / bnbSN) with h1RL | h1RR
                · exact bnbCheckBox_sound (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) ⟨h0R, hnear⟩ ⟨h1R, h1RL⟩ ⟨h2R, hu2.2⟩
                    hmono hdet_le bnbCert_ftt_0R_1R_RL
                · exact bnbCheckBox_sound (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) ⟨h0R, hnear⟩ ⟨h1RR, hu1.2⟩ ⟨h2R, hu2.2⟩
                    hmono hdet_le bnbCert_ftt_0R_1R_RR
      · have h0M : ((2473 * 1048576 : Nat) : ℝ) / bnbSN ≤ u 0 ∧
            u 0 ≤ ((2479 * 1048576 : Nat) : ℝ) / bnbSN := ⟨le_of_not_ge h0L, le_of_not_ge h0R⟩
        by_cases h1L : u 1 ≤ ((1553 * 1048576 : Nat) : ℝ) / bnbSN
        · rcases le_total (u 2) (((3840 * 1048576 : Nat) : ℝ) / bnbSN) with h2L | h2R
          · exact bnbCheckBox_sound (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) h0M ⟨hu1.1, h1L⟩ ⟨hu2.1, h2L⟩
              hmono hdet_le bnbCert_ftt_1L_L
          · exact bnbCheckBox_sound (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) h0M ⟨hu1.1, h1L⟩ ⟨h2R, hu2.2⟩
              hmono hdet_le bnbCert_ftt_1L_R
        · by_cases h1R : ((1559 * 1048576 : Nat) : ℝ) / bnbSN ≤ u 1
          · rcases le_total (u 2) (((3840 * 1048576 : Nat) : ℝ) / bnbSN) with h2L | h2R
            · exact bnbCheckBox_sound (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) h0M ⟨h1R, hu1.2⟩ ⟨hu2.1, h2L⟩
                hmono hdet_le bnbCert_ftt_1R_L
            · rcases le_total (u 1) (((1600 * 1048576 : Nat) : ℝ) / bnbSN) with h1RL | h1RR
              · exact bnbCheckBox_sound (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) h0M ⟨h1R, h1RL⟩ ⟨h2R, hu2.2⟩
                  hmono hdet_le bnbCert_ftt_1R_RL
              · exact bnbCheckBox_sound (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) h0M ⟨h1RR, hu1.2⟩ ⟨h2R, hu2.2⟩
                  hmono hdet_le bnbCert_ftt_1R_RR
          · have h1M : ((1553 * 1048576 : Nat) : ℝ) / bnbSN ≤ u 1 ∧
                u 1 ≤ ((1559 * 1048576 : Nat) : ℝ) / bnbSN := ⟨le_of_not_ge h1L, le_of_not_ge h1R⟩
            by_cases h2L : u 2 ≤ ((3986 * 1048576 : Nat) : ℝ) / bnbSN
            · exact bnbCheckBox_sound (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) h0M h1M ⟨hu2.1, h2L⟩ hmono hdet_le bnbCert_ftt_2L
            · by_cases h2R : ((3992 * 1048576 : Nat) : ℝ) / bnbSN ≤ u 2
              · exact bnbCheckBox_sound (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) h0M h1M ⟨h2R, hu2.2⟩ hmono hdet_le bnbCert_ftt_2R
              · exfalso
                apply hnot_box
                intro i
                rw [ceUCenter_def]
                match i with
                | ⟨0, _⟩ =>
                  change |u 0 - ![((619 : ℝ) / 1024), (389 : ℝ) / 1024, (3989 : ℝ) / 4096] 0| ≤ _
                  simp only [Matrix.cons_val_zero, abs_le]
                  constructor <;> linarith [h0M.1, h0M.2, ha0_eq, hb0_eq]
                | ⟨1, _⟩ =>
                  change |u 1 - ![((619 : ℝ) / 1024), (389 : ℝ) / 1024, (3989 : ℝ) / 4096] 1| ≤ _
                  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, abs_le]
                  constructor <;> linarith [h1M.1, h1M.2, ha1_eq, hb1_eq]
                | ⟨2, _⟩ =>
                  change |u 2 - ![((619 : ℝ) / 1024), (389 : ℝ) / 1024, (3989 : ℝ) / 4096] 2| ≤ _
                  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, abs_le]
                  have h2lo : (3986 : ℝ) / 4096 ≤ u 2 := by linarith [le_of_not_ge h2L, ha2_eq]
                  have h2hi : u 2 ≤ (3992 : ℝ) / 4096 := by linarith [le_of_not_ge h2R, hb2_eq]
                  constructor <;> linarith
  · exact bnbCheckBox_sound (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hu0 hu1 hu2 hmono hdet_le bnbCert_ttt

end Papers.arxiv_2201_00980
