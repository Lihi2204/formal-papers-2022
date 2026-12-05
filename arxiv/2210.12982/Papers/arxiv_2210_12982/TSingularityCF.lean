module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Perling, "Unfocused notes on the
   Markoff equation and T-Singularities", arXiv:2210.12982, https://arxiv.org/abs/2210.12982.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12982.Continuants
public import Papers.arxiv_2210_12982.TSingularities
public import Papers.arxiv_2210_12982.TWeights

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continued Fractions of Markoff T-Singularities and Mutation Juxtaposition

Formalization of Section 7, Part IA (`\label{finalchapter}`, lines 1738–1845) of Markus Perling,
*Unfocused notes on the Markoff equation and T-Singularities* (`arXiv:2210.12982v1`), under
standard Lean axioms.

## Main declarations & source correspondence

- Canonical T-singularity continued fractions: `isCanonicalCF_canonicalCFNat`,
  `cfNat_canonicalCFNat`, `canonicalCFNat_eq_of_isCanonicalCF`, `tSingCF`, `tSingCFE`, `tSingCFF`,
  `tSingCF_eq_tSingCFF_leftMut`, `tSingCF_eq_tSingCFE_rightMut`, `tSingCF_rootTriple`.
- Appending `8` and boundary shifts: `append8`, `tSingCF_append8`,
  `continuant_tSingCF_period_left`, `continuant_tSingCF_append_eight_rev`,
  `continuant_tSingCF_period_right`.
- Juxtaposition mutation law: `juxtaposeCF`, `cfNat_juxtaposeCF_tSingCF`,
  `tSingCF_eq_juxtaposeCF`, `tSingCF_leftMut`, `tSingCF_rightMut`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_12982

open GenContFract (continuant continuantMatrix simpStepMatrix)

/-! ### 1. Canonical Continued Fractions and `tSingCF` on `RegularMarkoffTriple` -/

/-- Any canonical finite continued fraction `l` evaluating to `q` equals `canonicalCFNat q`. -/
theorem canonicalCFNat_eq_of_isCanonicalCF {q : ℚ} {l : List ℕ}
    (hl : IsCanonicalCF l) (heval : cfNat l = q) : canonicalCFNat q = l := by
  subst heval
  induction l with
  | nil => exact absurd rfl hl.1
  | cons a rest ih =>
    cases rest with
    | nil =>
      rw [cfNat_singleton, canonicalCFNat_def, Int.floor_natCast, Int.cast_natCast, sub_self,
        ite_eq_left rfl, Int.toNat_natCast]
    | cons b tl =>
      have hb : 0 < b := hl.2.1 b (by simp)
      have htail := isCanonicalCF_tail_of_cons hl
      have h1lt : 1 < cfNat (b :: tl) := by
        cases tl with
        | nil =>
          rcases hl.2.2 with hlen | hlast
          · simp at hlen
          · simpa using (by exact_mod_cast (by simpa using hlast (by simp) : 2 ≤ b) : (1 : ℚ) < b)
        | cons _ _ => exact one_lt_cfNat_of_two_le_length (by simp) htail.2.1
      have hcf_eq : cfNat (a :: b :: tl) = (a : ℚ) + (cfNat (b :: tl))⁻¹ :=
        cfNat_cons_cons_of_pos a hb fun x hx ↦ htail.2.1 x (by simp [hx])
      have hfl : ⌊cfNat (a :: b :: tl)⌋ = (a : ℤ) := by
        rw [hcf_eq, Int.floor_eq_iff, Int.cast_natCast]
        exact ⟨by linarith [inv_pos.mpr (zero_lt_one.trans h1lt)],
          by linarith [(inv_lt_one₀ (zero_lt_one.trans h1lt)).mpr h1lt]⟩
      have hsub : cfNat (a :: b :: tl) - (⌊cfNat (a :: b :: tl)⌋ : ℚ) =
          (cfNat (b :: tl))⁻¹ := by rw [hfl, hcf_eq, Int.cast_natCast]; ring
      have hne : cfNat (a :: b :: tl) - (⌊cfNat (a :: b :: tl)⌋ : ℚ) ≠ 0 := by
        rw [hsub]; exact inv_ne_zero (zero_lt_one.trans h1lt).ne'
      rw [canonicalCFNat_def, ite_eq_right hne, hsub, inv_inv, hfl, Int.toNat_natCast,
        ih htail]

/-- For any rational `q ≥ 1`, `canonicalCFNat q` is a canonical finite continued fraction. -/
theorem isCanonicalCF_canonicalCFNat {q : ℚ} (hq : 1 ≤ q) : IsCanonicalCF (canonicalCFNat q) := by
  obtain ⟨l, hl, heq⟩ := exists_isCanonicalCF_of_one_le hq
  rwa [canonicalCFNat_eq_of_isCanonicalCF hl heq]

/-- For any rational `q ≥ 1`, `canonicalCFNat q` evaluates under `cfNat` to `q`. -/
theorem cfNat_canonicalCFNat {q : ℚ} (hq : 1 ≤ q) : cfNat (canonicalCFNat q) = q := by
  obtain ⟨l, hl, heq⟩ := exists_isCanonicalCF_of_one_le hq
  rwa [canonicalCFNat_eq_of_isCanonicalCF hl heq]

private lemma continuant_coe_rat (l : List ℕ) : (continuant l : ℚ) = ((continuant l : ℕ) : ℚ) := by
  have hm : (do let a ← l; pure (a : ℚ)) = l.map (Nat.cast : ℕ → ℚ) := by
    induction l with
    | nil => rfl
    | cons a r ih => change (a : ℚ) :: (do let x ← r; pure (x : ℚ)) = _; rw [ih]; rfl
  change continuant (do let a ← l; pure (a : ℚ)) = _; rw [hm, continuant_map_natCast]

private lemma getLast_eq_getLast! {α : Type*} [Inhabited α] {l : List α} (hl : l ≠ []) :
    l.getLast hl = l.getLast! := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b ys => exact ih (List.cons_ne_nil b ys)

private lemma getLast!_snoc {α : Type*} [Inhabited α] (l : List α) (a : α) :
    (l ++ [a]).getLast! = a := by
  induction l with | nil => rfl | cons _ xs _ => cases xs <;> simp [List.getLast!]

private lemma dropLast_append_getLast! {α : Type*} [Inhabited α] {l : List α} (hl : l ≠ []) :
    l.dropLast ++ [l.getLast!] = l := by
  rw [← getLast_eq_getLast! hl, List.dropLast_append_getLast hl]

private lemma coprime_sq_mul_sub_one_nat {n k : ℕ} (hk : 0 < k) (hn : 2 ≤ n) :
    Nat.Coprime (n ^ 2) (n * k - 1) := by
  refine Nat.Coprime.pow_left 2 (Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp ?_))
  have hg := Nat.dvd_sub (dvd_mul_of_dvd_left (Nat.gcd_dvd_left n (n * k - 1)) k)
    (Nat.gcd_dvd_right n (n * k - 1))
  rwa [show n * k - (n * k - 1) = 1 from by have := Nat.mul_pos (by omega : 0 < n) hk; omega] at hg

private lemma sq_cf_continuants {x w : ℤ} (hw : 0 < w) (hxw : w < x - w) {a : List ℕ}
    (ha_ne : a ≠ []) (ha_pos : ∀ y ∈ a, 0 < y) (ha_last : 2 ≤ a.getLast!)
    (ha_cf : cfNat a = (x : ℚ) ^ 2 / (x * w - 1)) :
    continuant a = x.natAbs ^ 2 ∧ continuant a.tail = x.natAbs * w.natAbs - 1 ∧
      continuant a.dropLast = x.natAbs * w.natAbs + 1 := by
  set n := x.natAbs; set k := w.natAbs
  have hn_eq : (n : ℤ) = x := Int.natAbs_of_nonneg (by omega)
  have hk_eq : (k : ℤ) = w := Int.natAbs_of_nonneg hw.le
  have hk : 0 < k := by omega
  have hkn : k < n - k := by omega
  have hnk : 3 ≤ n * k := by
    have hn3 : 3 ≤ n := by omega
    exact (by omega : 3 ≤ n * 1).trans (Nat.mul_le_mul_left n hk)
  have hxQ : (n : ℚ) = (x : ℚ) := by rw [← Int.cast_natCast, hn_eq]
  have hwQ : (k : ℚ) = (w : ℚ) := by rw [← Int.cast_natCast, hk_eq]
  have hq : cfNat a = ((n ^ 2 : ℕ) : ℚ) / ((n * k - 1 : ℕ) : ℚ) := by
    rw [ha_cf, Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_mul, Nat.cast_one, hxQ, hwQ]
  obtain ⟨hK, hKt⟩ := (cfNat_eq_div_iff_continuant (fun y hy ↦ ha_pos y (List.mem_of_mem_tail hy))
    (by omega : 0 < n * k - 1) (coprime_sq_mul_sub_one_nat hk (by omega))).mp hq
  have hdiv : (n : ℚ) ^ 2 / (n * k - 1) = (continuant a : ℚ) / (continuant a.tail : ℚ) := by
    rw [continuant_coe_rat, continuant_coe_rat, ← cfNat_def, ha_cf, hxQ, hwQ]
  have hrev_rat := contfracevenodd_ii hk hkn ha_ne ha_pos ha_last hdiv
  have hrev_cf : cfNat a.reverse = ((n ^ 2 : ℕ) : ℚ) / ((n * k + 1 : ℕ) : ℚ) := by
    rw [cfNat_def, ← continuant_coe_rat, ← continuant_coe_rat, ← hrev_rat]; push_cast; rfl
  have hcop_plus : Nat.Coprime (n ^ 2) (n * k + 1) := by
    refine Nat.Coprime.pow_left 2 (Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp ?_))
    have hg := Nat.dvd_sub (Nat.gcd_dvd_right n (n * k + 1))
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left n (n * k + 1)) k)
    rwa [show n * k + 1 - n * k = 1 by omega] at hg
  have h := (cfNat_eq_div_iff_continuant
    (fun y hy ↦ ha_pos y (List.mem_reverse.mp (List.mem_of_mem_tail hy)))
    (by omega : 0 < n * k + 1) hcop_plus).mp hrev_cf
  have htail_rev : continuant a.reverse.tail = continuant a.dropLast := by
    rcases a.eq_nil_or_concat with rfl | ⟨r, z, rfl⟩
    · exact absurd rfl ha_ne
    · simp [List.concat_eq_append, GenContFract.continuant_reverse]
  exact ⟨hK, hKt, htail_rev ▸ h.2⟩

private lemma sq_div_canonicalCFNat_props {x w : ℤ} (hw : 0 < w) (hxw : w < x - w) :
    IsCanonicalCF (canonicalCFNat ((x : ℚ) ^ 2 / (x * w - 1))) ∧
      cfNat (canonicalCFNat ((x : ℚ) ^ 2 / (x * w - 1))) = (x : ℚ) ^ 2 / (x * w - 1) ∧
      continuant (canonicalCFNat ((x : ℚ) ^ 2 / (x * w - 1))) = x.natAbs ^ 2 ∧
      continuant (canonicalCFNat ((x : ℚ) ^ 2 / (x * w - 1))).tail = x.natAbs * w.natAbs - 1 ∧
      continuant (canonicalCFNat ((x : ℚ) ^ 2 / (x * w - 1))).dropLast =
        x.natAbs * w.natAbs + 1 ∧
      Even (canonicalCFNat ((x : ℚ) ^ 2 / (x * w - 1))).length ∧
      2 ≤ (canonicalCFNat ((x : ℚ) ^ 2 / (x * w - 1))).length ∧
      canonicalCFNat ((x : ℚ) ^ 2 / (x * w - 1)) ≠ [] ∧
      2 ≤ (canonicalCFNat ((x : ℚ) ^ 2 / (x * w - 1))).head! ∧
      2 ≤ (canonicalCFNat ((x : ℚ) ^ 2 / (x * w - 1))).getLast! ∧
      (∀ y ∈ canonicalCFNat ((x : ℚ) ^ 2 / (x * w - 1)), 0 < y) := by
  set n := x.natAbs; set k := w.natAbs
  have hn_eq : (n : ℤ) = x := Int.natAbs_of_nonneg (by omega)
  have hk_eq : (k : ℤ) = w := Int.natAbs_of_nonneg hw.le
  obtain ⟨s, a, hs1, hlen, hpos, hhead, hlast, hdiv⟩ :=
    contfracevenodd_i (show 0 < k by omega) (show k < n - k by omega)
  have ha_ne : a ≠ [] := fun h0 ↦ by rw [h0] at hlen; simp at hlen; omega
  have ha_cf : cfNat a = (x : ℚ) ^ 2 / (x * w - 1) := by
    rw [cfNat_def, ← continuant_coe_rat, ← continuant_coe_rat, ← hdiv,
      ← Int.cast_natCast n, ← Int.cast_natCast k, hn_eq, hk_eq]
  have ha_can : IsCanonicalCF a :=
    ⟨ha_ne, hpos, Or.inr fun h ↦ by rw [getLast_eq_getLast! h]; exact hlast⟩
  rw [canonicalCFNat_eq_of_isCanonicalCF ha_can ha_cf]
  obtain ⟨hK, hKt, hKd⟩ := sq_cf_continuants hw hxw ha_ne hpos hlast ha_cf
  exact ⟨ha_can, ha_cf, hK, hKt, hKd, ⟨s, by omega⟩, by omega, ha_ne, hhead, hlast, hpos⟩

/-- Canonical finite continued fraction expansion of `g² / (g w_g - 1)` for `T`. -/
def tSingCF (T : RegularMarkoffTriple) : List ℕ :=
  canonicalCFNat ((T.g : ℚ) ^ 2 / (T.g * T.wG - 1))
/-- Defining equation for `tSingCF`. -/
theorem tSingCF_def (T : RegularMarkoffTriple) :
    tSingCF T = canonicalCFNat ((T.g : ℚ) ^ 2 / (T.g * T.wG - 1)) := rfl
/-- Expression of `tSingCF T` via `T.g.natAbs` and `T.wG.natAbs`. -/
theorem tSingCF_eq_canonicalCFNat_natAbs (T : RegularMarkoffTriple) :
    tSingCF T = canonicalCFNat
      (((T.g.natAbs ^ 2 : ℕ) : ℚ) / ((T.g.natAbs * T.wG.natAbs - 1 : ℕ) : ℚ)) := by
  have hg : (T.g.natAbs : ℤ) = T.g := Int.natAbs_of_nonneg T.g_pos.le
  have hw : (T.wG.natAbs : ℤ) = T.wG := Int.natAbs_of_nonneg T.wG_bounds.1.le
  have h1 : 1 ≤ T.g.natAbs * T.wG.natAbs :=
    Nat.mul_pos (Int.natAbs_pos.mpr T.g_pos.ne') (Int.natAbs_pos.mpr T.wG_bounds.1.ne')
  rw [tSingCF_def]; congr 1
  rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_mul, ← Int.cast_natCast T.g.natAbs,
    ← Int.cast_natCast T.wG.natAbs, hg, hw]; ring
/-- Canonical finite continued fraction expansion of `e² / (e w_e - 1)` (for `1 < T.e`). -/
def tSingCFE (T : RegularMarkoffTriple) : List ℕ :=
  canonicalCFNat ((T.e : ℚ) ^ 2 / (T.e * T.wE - 1))
/-- Defining equation for `tSingCFE`. -/
theorem tSingCFE_def (T : RegularMarkoffTriple) :
    tSingCFE T = canonicalCFNat ((T.e : ℚ) ^ 2 / (T.e * T.wE - 1)) := rfl
/-- Canonical finite continued fraction expansion of `f² / (f w_f - 1)` (for `2 < T.f`). -/
def tSingCFF (T : RegularMarkoffTriple) : List ℕ :=
  canonicalCFNat ((T.f : ℚ) ^ 2 / (T.f * T.wF - 1))
/-- Defining equation for `tSingCFF`. -/
theorem tSingCFF_def (T : RegularMarkoffTriple) :
    tSingCFF T = canonicalCFNat ((T.f : ℚ) ^ 2 / (T.f * T.wF - 1)) := rfl

/-- Every `tSingCF T` is a canonical finite continued fraction. -/
theorem isCanonicalCF_tSingCF (T : RegularMarkoffTriple) : IsCanonicalCF (tSingCF T) :=
  (sq_div_canonicalCFNat_props T.wG_bounds.1 (tcofactor_lemma T).2.2.2.2.1).1
/-- Rational evaluation `cfNat (tSingCF T) = g² / (g w_g - 1)`. -/
theorem cfNat_tSingCF (T : RegularMarkoffTriple) :
    cfNat (tSingCF T) = (T.g : ℚ) ^ 2 / (T.g * T.wG - 1) :=
  (sq_div_canonicalCFNat_props T.wG_bounds.1 (tcofactor_lemma T).2.2.2.2.1).2.1
/-- Numerator continuant `K(tSingCF T) = g²`. -/
theorem continuant_tSingCF (T : RegularMarkoffTriple) :
    continuant (tSingCF T) = T.g.natAbs ^ 2 :=
  (sq_div_canonicalCFNat_props T.wG_bounds.1 (tcofactor_lemma T).2.2.2.2.1).2.2.1
/-- Tail continuant `K((tSingCF T).tail) = g w_g - 1`. -/
theorem continuant_tSingCF_tail (T : RegularMarkoffTriple) :
    continuant (tSingCF T).tail = T.g.natAbs * T.wG.natAbs - 1 :=
  (sq_div_canonicalCFNat_props T.wG_bounds.1 (tcofactor_lemma T).2.2.2.2.1).2.2.2.1
/-- `dropLast` continuant `K((tSingCF T).dropLast) = g w_g + 1`. -/
theorem continuant_tSingCF_dropLast (T : RegularMarkoffTriple) :
    continuant (tSingCF T).dropLast = T.g.natAbs * T.wG.natAbs + 1 :=
  (sq_div_canonicalCFNat_props T.wG_bounds.1 (tcofactor_lemma T).2.2.2.2.1).2.2.2.2.1
/-- The length of `tSingCF T` is even. -/
theorem even_length_tSingCF (T : RegularMarkoffTriple) : Even (tSingCF T).length :=
  (sq_div_canonicalCFNat_props T.wG_bounds.1 (tcofactor_lemma T).2.2.2.2.1).2.2.2.2.2.1
/-- The length of `tSingCF T` is at least `2`. -/
theorem two_le_length_tSingCF (T : RegularMarkoffTriple) : 2 ≤ (tSingCF T).length :=
  (sq_div_canonicalCFNat_props T.wG_bounds.1 (tcofactor_lemma T).2.2.2.2.1).2.2.2.2.2.2.1
/-- `tSingCF T` is nonempty. -/
theorem tSingCF_ne_nil (T : RegularMarkoffTriple) : tSingCF T ≠ [] :=
  (sq_div_canonicalCFNat_props T.wG_bounds.1 (tcofactor_lemma T).2.2.2.2.1).2.2.2.2.2.2.2.1
/-- First partial quotient of `tSingCF T` is at least `2`. -/
theorem two_le_head!_tSingCF (T : RegularMarkoffTriple) : 2 ≤ (tSingCF T).head! :=
  (sq_div_canonicalCFNat_props T.wG_bounds.1 (tcofactor_lemma T).2.2.2.2.1).2.2.2.2.2.2.2.2.1
/-- Last partial quotient of `tSingCF T` is at least `2`. -/
theorem two_le_getLast!_tSingCF (T : RegularMarkoffTriple) : 2 ≤ (tSingCF T).getLast! :=
  (sq_div_canonicalCFNat_props T.wG_bounds.1 (tcofactor_lemma T).2.2.2.2.1).2.2.2.2.2.2.2.2.2.1
/-- Every entry of `tSingCF T` is strictly positive. -/
theorem pos_of_mem_tSingCF (T : RegularMarkoffTriple) : ∀ x ∈ tSingCF T, 0 < x :=
  (sq_div_canonicalCFNat_props T.wG_bounds.1 (tcofactor_lemma T).2.2.2.2.1).2.2.2.2.2.2.2.2.2.2

/-- Left mutation shifts `tSingCF T` into `tSingCFF T.leftMut`. -/
theorem tSingCF_eq_tSingCFF_leftMut (T : RegularMarkoffTriple) :
    tSingCF T = tSingCFF T.leftMut := by simp [tSingCF_def, tSingCFF_def, (tcofactor_lemma T).1.2.1]
/-- Right mutation shifts `tSingCF T` into `tSingCFE T.rightMut`. -/
theorem tSingCF_eq_tSingCFE_rightMut (T : RegularMarkoffTriple) :
    tSingCF T = tSingCFE T.rightMut := by
  simp [tSingCF_def, tSingCFE_def, (tcofactor_lemma T).2.1.2.1]
/-- Left mutation preserves `tSingCFE`. -/
@[simp] theorem tSingCFE_leftMut (T : RegularMarkoffTriple) : tSingCFE T.leftMut = tSingCFE T := by
  simp [tSingCFE_def, (tcofactor_lemma T).1.1]
/-- Right mutation preserves `tSingCFF`. -/
@[simp] theorem tSingCFF_rightMut (T : RegularMarkoffTriple) :
    tSingCFF T.rightMut = tSingCFF T := by simp [tSingCFF_def, (tcofactor_lemma T).2.1.1]

/-- Explicit value `tSingCF rootTriple = [6, 4]` at the root `(1, 5, 2)`. -/
theorem tSingCF_rootTriple : tSingCF RegularMarkoffTriple.rootTriple = [6, 4] := by
  have hw1 : RegularMarkoffTriple.rootTriple.wG = 1 := by
    have h := (fibonacci_pell_t_weights (n := 2) le_rfl).1
    simpa [List.replicate_zero, markoffAt_nil, show fibInt 1 = 1 from rfl] using h.2.2.2.2.1
  refine canonicalCFNat_eq_of_isCanonicalCF ⟨by simp, by decide, Or.inr fun _ ↦ by norm_num⟩ ?_
  rw [hw1]; norm_num [cfNat_def]

/-! ### 2. Appending `8` and Boundary Continuant Shifts -/

private lemma continuantMatrix_of_sq_cf {g w v : ℤ} (hw : 0 < w) (hwg : w < g - w)
    (hsq : w ^ 2 = -9 + v * g) {a : List ℕ} (ha_ne : a ≠ []) (ha_pos : ∀ x ∈ a, 0 < x)
    (ha_even : Even a.length) (ha_last : 2 ≤ a.getLast!)
    (ha_cf : (g : ℚ) ^ 2 / (g * w - 1) = cfNat a) :
    2 ≤ a.length ∧
      continuantMatrix (a.map (Nat.cast : ℕ → ℤ)) 0 0 = g ^ 2 ∧
      continuantMatrix (a.map (Nat.cast : ℕ → ℤ)) 1 0 = g * w - 1 ∧
      continuantMatrix (a.map (Nat.cast : ℕ → ℤ)) 0 1 = g * w + 1 ∧
      continuantMatrix (a.map (Nat.cast : ℕ → ℤ)) 1 1 = g * v - 9 := by
  obtain ⟨hK, hKt, hKd⟩ := sq_cf_continuants hw hwg ha_ne ha_pos ha_last ha_cf.symm
  have hn_eq : (g.natAbs : ℤ) = g := Int.natAbs_of_nonneg (by omega)
  have hk_eq : (w.natAbs : ℤ) = w := Int.natAbs_of_nonneg hw.le
  have hnk : 1 ≤ g.natAbs * w.natAbs := Nat.mul_pos (by omega) (by omega)
  have hlen2 : 2 ≤ a.length := by
    obtain ⟨s, hs⟩ := ha_even; have := List.length_pos_of_ne_nil ha_ne; omega
  have hneZ : a.map (Nat.cast : ℕ → ℤ) ≠ [] := by simp [ha_ne]
  have hM00 : continuantMatrix (a.map (Nat.cast : ℕ → ℤ)) 0 0 = g ^ 2 := by
    rw [GenContFract.continuantMatrix_zero_zero, continuant_map_natCast, hK, Nat.cast_pow, hn_eq]
  have hM10 : continuantMatrix (a.map (Nat.cast : ℕ → ℤ)) 1 0 = g * w - 1 := by
    rw [GenContFract.continuantMatrix_one_zero_eq_tail hneZ, ← List.map_tail,
      continuant_map_natCast, hKt, Nat.cast_sub hnk, Nat.cast_mul, hn_eq, hk_eq]; ring
  have hM01 : continuantMatrix (a.map (Nat.cast : ℕ → ℤ)) 0 1 = g * w + 1 := by
    rw [GenContFract.continuantMatrix_zero_one_eq_dropLast hneZ, ← List.map_dropLast,
      continuant_map_natCast, hKd, Nat.cast_add, Nat.cast_mul, hn_eq, hk_eq]; ring
  have hdet := GenContFract.det_continuantMatrix (a.map (Nat.cast : ℕ → ℤ))
  rw [Matrix.det_fin_two, List.length_map, ha_even.neg_one_pow, hM00, hM10, hM01] at hdet
  have hM11 : continuantMatrix (a.map (Nat.cast : ℕ → ℤ)) 1 1 = g * v - 9 :=
    mul_left_cancel₀ (pow_ne_zero 2 (by omega : g ≠ 0))
      (by linear_combination hdet + g ^ 2 * hsq)
  exact ⟨hlen2, hM00, hM10, hM01, hM11⟩

/-- Inner continuant `K((tSingCF T).tail.dropLast) = g v_g - 9` in `ℤ`. -/
theorem continuant_tSingCF_tail_dropLast (T : RegularMarkoffTriple) :
    ((continuant (tSingCF T).tail.dropLast : ℕ) : ℤ) = T.g * T.vG - 9 := by
  obtain ⟨hlen2, _, _, _, hM11⟩ := continuantMatrix_of_sq_cf T.wG_bounds.1
    (tcofactor_lemma T).2.2.2.2.1 T.wG_sq (tSingCF_ne_nil T) (pos_of_mem_tSingCF T)
    (even_length_tSingCF T) (two_le_getLast!_tSingCF T) (cfNat_tSingCF T).symm
  obtain ⟨x, r, hx⟩ := List.exists_cons_of_ne_nil (tSingCF_ne_nil T)
  have hr_ne : r ≠ [] := fun h0 ↦ by rw [hx, h0] at hlen2; simp at hlen2
  rw [hx, List.tail_cons, ← continuant_map_natCast (R := ℤ), List.map_dropLast,
    ← GenContFract.continuantMatrix_zero_one_eq_dropLast (by simp [hr_ne])]
  have h11 : continuantMatrix ((tSingCF T).map (Nat.cast : ℕ → ℤ)) 1 1 =
      continuantMatrix (r.map (Nat.cast : ℕ → ℤ)) 0 1 := by
    rw [hx, List.map_cons, GenContFract.continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]
    simp
  exact h11.symm.trans hM11

private lemma split_first_last {a : List ℕ} (hlen : 2 ≤ a.length) :
    a = [a.head!] ++ a.tail.dropLast ++ [a.getLast!] := by
  match a with
  | [] | [_] => simp at hlen
  | x :: y :: rest =>
    have hd := dropLast_append_getLast! (List.cons_ne_nil y rest)
    have hlast : (x :: y :: rest).getLast! = (y :: rest).getLast! := by simp [List.getLast!]
    simp only [List.head!_cons, List.tail_cons, hlast, List.cons_append]
    exact congrArg (x :: ·) hd.symm

private lemma cfNat_of_continuantMatrix_eq {l : List ℕ} (hl : l ≠ []) {P Q : ℤ}
    (h00 : continuantMatrix (l.map (Nat.cast : ℕ → ℤ)) 0 0 = P)
    (h10 : continuantMatrix (l.map (Nat.cast : ℕ → ℤ)) 1 0 = Q) :
    ((continuant l : ℕ) : ℤ) = P ∧ ((continuant l.tail : ℕ) : ℤ) = Q ∧
      cfNat l = (P : ℚ) / Q := by
  have hK : ((continuant l : ℕ) : ℤ) = P := by
    rw [← continuant_map_natCast (R := ℤ), ← GenContFract.continuantMatrix_zero_zero, h00]
  have hKt : ((continuant l.tail : ℕ) : ℤ) = Q := by
    rw [← continuant_map_natCast (R := ℤ), List.map_tail,
      ← GenContFract.continuantMatrix_one_zero_eq_tail (by simp [hl]), h10]
  exact ⟨hK, hKt, by rw [← cfRat_map_natCast, cfRat_def, ← List.map_tail, continuant_map_natCast,
    continuant_map_natCast, hK, hKt]⟩

private def matL1 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 0], ![1, -1]]
private def matR9 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![9, 1], ![-1, 0]]

private lemma continuantMatrix_one_sub {u : ℕ} (hu : 2 ≤ u) :
    continuantMatrix ([1, u - 1].map (Nat.cast : ℕ → ℤ)) = matL1 * simpStepMatrix (u : ℤ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matL1, Matrix.mul_apply, Fin.sum_univ_two,
      show ((u - 1 : ℕ) : ℤ) = (u : ℤ) - 1 by omega]; ring

private lemma append8_matrices {a : List ℕ} (hlen : 2 ≤ a.length) (hhead : 2 ≤ a.head!)
    (hlast : 2 ≤ a.getLast!) :
    continuantMatrix ((a ++ [8]).map (Nat.cast : ℕ → ℤ)) =
      continuantMatrix (a.map (Nat.cast : ℕ → ℤ)) * simpStepMatrix (8 : ℤ) ∧
    continuantMatrix ((a.dropLast ++ [a.getLast! - 1, 1, 8]).map (Nat.cast : ℕ → ℤ)) =
      continuantMatrix (a.map (Nat.cast : ℕ → ℤ)) * matR9 ∧
    continuantMatrix (([1, a.head! - 1] ++ a.tail ++ [8]).map (Nat.cast : ℕ → ℤ)) =
      matL1 * continuantMatrix (a.map (Nat.cast : ℕ → ℤ)) * simpStepMatrix (8 : ℤ) ∧
    continuantMatrix
        (([1, a.head! - 1] ++ a.tail.dropLast ++ [a.getLast! - 1, 1, 8]).map (Nat.cast : ℕ → ℤ)) =
      matL1 * continuantMatrix (a.map (Nat.cast : ℕ → ℤ)) * matR9 ∧
    continuantMatrix ((a.reverse ++ [8]).map (Nat.cast : ℕ → ℤ)) =
      (continuantMatrix (a.map (Nat.cast : ℕ → ℤ))).transpose * simpStepMatrix (8 : ℤ) ∧
    continuantMatrix ((a.reverse.dropLast ++ [a.head! - 1, 1, 8]).map (Nat.cast : ℕ → ℤ)) =
      (continuantMatrix (a.map (Nat.cast : ℕ → ℤ))).transpose * matR9 ∧
    continuantMatrix (([1, a.getLast! - 1] ++ a.reverse.tail ++ [8]).map (Nat.cast : ℕ → ℤ)) =
      matL1 * (continuantMatrix (a.map (Nat.cast : ℕ → ℤ))).transpose * simpStepMatrix (8 : ℤ) ∧
    continuantMatrix
        (([1, a.getLast! - 1] ++ a.reverse.tail.dropLast ++ [a.head! - 1, 1, 8]).map
          (Nat.cast : ℕ → ℤ)) =
      matL1 * (continuantMatrix (a.map (Nat.cast : ℕ → ℤ))).transpose * matR9 := by
  set x := a.head!; set z := a.getLast!; set m := a.tail.dropLast
  have ha_sp : a = [x] ++ m ++ [z] := split_first_last hlen
  have hdrop : a.dropLast = [x] ++ m := by
    conv_lhs => rw [ha_sp]
    rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
  have htail : a.tail = m ++ [z] := by conv_lhs => rw [ha_sp]; simp
  have harev : a.reverse = [z] ++ m.reverse ++ [x] := by
    conv_lhs => rw [ha_sp]
    simp only [List.reverse_append, List.reverse_singleton]
    rw [← List.append_assoc]
  have hrev_drop : a.reverse.dropLast = [z] ++ m.reverse := by
    rw [harev, List.dropLast_append_of_ne_nil (by simp),
      List.dropLast_singleton, List.append_nil]
  have hrev_tail : a.reverse.tail = m.reverse ++ [x] := by rw [harev]; simp
  have hrev_td : a.reverse.tail.dropLast = m.reverse := by rw [hrev_tail]; simp
  have hR : ∀ u : ℕ, 2 ≤ u → continuantMatrix ([u - 1, 1, 8].map (Nat.cast : ℕ → ℤ)) =
      simpStepMatrix (u : ℤ) * matR9 := fun u hu ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matR9, Matrix.mul_apply, Fin.sum_univ_two,
        show ((u - 1 : ℕ) : ℤ) = (u : ℤ) - 1 by omega]; ring
  have hA : continuantMatrix (a.map (Nat.cast : ℕ → ℤ)) =
      simpStepMatrix (x : ℤ) * continuantMatrix (m.map (Nat.cast : ℕ → ℤ)) *
        simpStepMatrix (z : ℤ) := by
    conv_lhs => rw [ha_sp]
    rw [List.map_append, List.map_append, GenContFract.continuantMatrix_append,
      GenContFract.continuantMatrix_append]; simp [Matrix.mul_assoc]
  have hAT : (continuantMatrix (a.map (Nat.cast : ℕ → ℤ))).transpose =
      simpStepMatrix (z : ℤ) * continuantMatrix (m.reverse.map (Nat.cast : ℕ → ℤ)) *
        simpStepMatrix (x : ℤ) := by
    rw [GenContFract.transpose_continuantMatrix, ← List.map_reverse, harev]
    simp [GenContFract.continuantMatrix_append, Matrix.mul_assoc]
  refine ⟨by simp [GenContFract.continuantMatrix_append], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdrop, List.map_append, GenContFract.continuantMatrix_append, hR z hlast, hA]
    simp [Matrix.mul_assoc]
  · rw [htail, List.map_append, List.map_append, GenContFract.continuantMatrix_append,
      GenContFract.continuantMatrix_append, continuantMatrix_one_sub hhead, hA]
    simp [Matrix.mul_assoc]
  · rw [List.map_append, List.map_append, GenContFract.continuantMatrix_append,
      GenContFract.continuantMatrix_append, continuantMatrix_one_sub hhead, hR z hlast, hA]
    simp [Matrix.mul_assoc]
  · rw [List.map_append, GenContFract.continuantMatrix_append, List.map_reverse,
      ← GenContFract.transpose_continuantMatrix, List.map_singleton,
      GenContFract.continuantMatrix_singleton]; norm_num
  · rw [hrev_drop, List.map_append, GenContFract.continuantMatrix_append, hR x hhead,
      hAT]; simp [Matrix.mul_assoc]
  · rw [hrev_tail, List.map_append, List.map_append,
      GenContFract.continuantMatrix_append, GenContFract.continuantMatrix_append,
      continuantMatrix_one_sub hlast, hAT]; simp [Matrix.mul_assoc]
  · rw [hrev_td, List.map_append, List.map_append, GenContFract.continuantMatrix_append,
      GenContFract.continuantMatrix_append, continuantMatrix_one_sub hlast, hR x hhead, hAT]
    simp [Matrix.mul_assoc]

private lemma mul_col_entries (B : Matrix (Fin 2) (Fin 2) ℤ) :
    (B * simpStepMatrix (8 : ℤ)) 0 0 = 8 * B 0 0 + B 0 1 ∧
    (B * simpStepMatrix (8 : ℤ)) 1 0 = 8 * B 1 0 + B 1 1 ∧
    (B * matR9) 0 0 = 9 * B 0 0 - B 0 1 ∧
    (B * matR9) 1 0 = 9 * B 1 0 - B 1 1 ∧
    (matL1 * B * simpStepMatrix (8 : ℤ)) 0 0 = 8 * B 0 0 + B 0 1 ∧
    (matL1 * B * simpStepMatrix (8 : ℤ)) 1 0 = 8 * B 0 0 + B 0 1 - 8 * B 1 0 - B 1 1 ∧
    (matL1 * B * matR9) 0 0 = 9 * B 0 0 - B 0 1 ∧
    (matL1 * B * matR9) 1 0 = 9 * B 0 0 - B 0 1 - 9 * B 1 0 + B 1 1 ∧
    (B * matR9) 0 1 = B 0 0 ∧
    (B * matR9) 1 1 = B 1 0 := by
  simp only [matL1, matR9, Matrix.mul_apply, Fin.sum_univ_two,
    GenContFract.simpStepMatrix_zero_zero, GenContFract.simpStepMatrix_one_zero,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- All eight continued-fraction identities obtained by appending `8` and shifting endpoints of an
even-length continued fraction `a` of `g² / (g w - 1)` (`0 < w < g - w`, `w² = -9 + v g`). -/
theorem append8 {g w v : ℤ} (hw : 0 < w) (hwg : w < g - w) (hsq : w ^ 2 = -9 + v * g)
    {a : List ℕ} (ha_cf : (g : ℚ) ^ 2 / (g * w - 1) = cfNat a) (ha_even : Even a.length)
    (ha_ne : a ≠ []) (ha_pos : ∀ x ∈ a, 0 < x) (ha_head : 2 ≤ a.head!)
    (ha_last : 2 ≤ a.getLast!) :
    let W := g - w; let V := v + g - 2 * w
    cfNat (a ++ [8]) = (9 * g ^ 2 - g * W + 1 : ℚ) / (8 * g * w + g * v - 17) ∧
    cfNat (a.dropLast ++ [a.getLast! - 1, 1, 8]) =
      (9 * g ^ 2 - g * w - 1 : ℚ) / (9 * g * w - g * v) ∧
    cfNat ([1, a.head! - 1] ++ a.tail ++ [8]) =
      (9 * g ^ 2 - g * W + 1 : ℚ) / (9 * g * W - g * V + 18) ∧
    cfNat ([1, a.head! - 1] ++ a.tail.dropLast ++ [a.getLast! - 1, 1, 8]) =
      (9 * g ^ 2 - g * w - 1 : ℚ) / (8 * g * W + g * V - 1) ∧
    cfNat (a.reverse ++ [8]) = (9 * g ^ 2 - g * W - 1 : ℚ) / (8 * g * w + g * v - 1) ∧
    cfNat (a.reverse.dropLast ++ [a.head! - 1, 1, 8]) =
      (9 * g ^ 2 - g * w + 1 : ℚ) / (9 * g * w - g * v + 18) ∧
    cfNat ([1, a.getLast! - 1] ++ a.reverse.tail ++ [8]) =
      (9 * g ^ 2 - g * W - 1 : ℚ) / (9 * g * W - g * V) ∧
    cfNat ([1, a.getLast! - 1] ++ a.reverse.tail.dropLast ++ [a.head! - 1, 1, 8]) =
      (9 * g ^ 2 - g * w + 1 : ℚ) / (8 * g * W + g * V - 17) := by
  obtain ⟨hlen, h00, h10, h01, h11⟩ :=
    continuantMatrix_of_sq_cf hw hwg hsq ha_ne ha_pos ha_even ha_last ha_cf
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := append8_matrices hlen ha_head ha_last
  obtain ⟨a10, a11, a20, a21, a30, a31, a40, a41, _, _⟩ :=
    mul_col_entries (continuantMatrix (a.map (Nat.cast : ℕ → ℤ)))
  obtain ⟨t10, t11, t20, t21, t30, t31, t40, t41, _, _⟩ :=
    mul_col_entries (continuantMatrix (a.map (Nat.cast : ℕ → ℤ))).transpose
  simp only [h00, h10, h01, h11] at a10 a11 a20 a21 a30 a31 a40 a41
  simp only [Matrix.transpose_apply, h00, h10, h01, h11] at t10 t11 t20 t21 t30 t31 t40 t41
  have ev : ∀ {l : List ℕ} (hl : l ≠ []) (P Q : ℤ),
      continuantMatrix (l.map (Nat.cast : ℕ → ℤ)) 0 0 = P →
      continuantMatrix (l.map (Nat.cast : ℕ → ℤ)) 1 0 = Q →
      cfNat l = (P : ℚ) / Q := fun hl _ _ hp hq ↦ (cfNat_of_continuantMatrix_eq hl hp hq).2.2
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ev (by simp) (9 * g ^ 2 - g * (g - w) + 1) (8 * g * w + g * v - 17)
      (by rw [m1, a10]; ring) (by rw [m1, a11]; ring)]; push_cast; rfl
  · rw [ev (by simp) (9 * g ^ 2 - g * w - 1) (9 * g * w - g * v)
      (by rw [m2, a20]; ring) (by rw [m2, a21]; ring)]; push_cast; rfl
  · rw [ev (by simp) (9 * g ^ 2 - g * (g - w) + 1) (9 * g * (g - w) - g * (v + g - 2 * w) + 18)
      (by rw [m3, a30]; ring) (by rw [m3, a31]; ring)]; push_cast; rfl
  · rw [ev (by simp) (9 * g ^ 2 - g * w - 1) (8 * g * (g - w) + g * (v + g - 2 * w) - 1)
      (by rw [m4, a40]; ring) (by rw [m4, a41]; ring)]; push_cast; rfl
  · rw [ev (by simp) (9 * g ^ 2 - g * (g - w) - 1) (8 * g * w + g * v - 1)
      (by rw [m5, t10]; ring) (by rw [m5, t11]; ring)]; push_cast; rfl
  · rw [ev (by simp) (9 * g ^ 2 - g * w + 1) (9 * g * w - g * v + 18)
      (by rw [m6, t20]; ring) (by rw [m6, t21]; ring)]; push_cast; rfl
  · rw [ev (by simp) (9 * g ^ 2 - g * (g - w) - 1) (9 * g * (g - w) - g * (v + g - 2 * w))
      (by rw [m7, t30]; ring) (by rw [m7, t31]; ring)]; push_cast; rfl
  · rw [ev (by simp) (9 * g ^ 2 - g * w + 1) (8 * g * (g - w) + g * (v + g - 2 * w) - 17)
      (by rw [m8, t40]; ring) (by rw [m8, t41]; ring)]; push_cast; rfl

/-- Specialization of all eight `append8` identities directly to `a = tSingCF T`. -/
theorem tSingCF_append8 (T : RegularMarkoffTriple) :
    let a := tSingCF T; let g := T.g; let w := T.wG; let v := T.vG
    let W := g - w; let V := v + g - 2 * w
    cfNat (a ++ [8]) = (9 * g ^ 2 - g * W + 1 : ℚ) / (8 * g * w + g * v - 17) ∧
    cfNat (a.dropLast ++ [a.getLast! - 1, 1, 8]) =
      (9 * g ^ 2 - g * w - 1 : ℚ) / (9 * g * w - g * v) ∧
    cfNat ([1, a.head! - 1] ++ a.tail ++ [8]) =
      (9 * g ^ 2 - g * W + 1 : ℚ) / (9 * g * W - g * V + 18) ∧
    cfNat ([1, a.head! - 1] ++ a.tail.dropLast ++ [a.getLast! - 1, 1, 8]) =
      (9 * g ^ 2 - g * w - 1 : ℚ) / (8 * g * W + g * V - 1) ∧
    cfNat (a.reverse ++ [8]) = (9 * g ^ 2 - g * W - 1 : ℚ) / (8 * g * w + g * v - 1) ∧
    cfNat (a.reverse.dropLast ++ [a.head! - 1, 1, 8]) =
      (9 * g ^ 2 - g * w + 1 : ℚ) / (9 * g * w - g * v + 18) ∧
    cfNat ([1, a.getLast! - 1] ++ a.reverse.tail ++ [8]) =
      (9 * g ^ 2 - g * W - 1 : ℚ) / (9 * g * W - g * V) ∧
    cfNat ([1, a.getLast! - 1] ++ a.reverse.tail.dropLast ++ [a.head! - 1, 1, 8]) =
      (9 * g ^ 2 - g * w + 1 : ℚ) / (8 * g * W + g * V - 17) :=
  append8 T.wG_bounds.1 (tcofactor_lemma T).2.2.2.2.1 T.wG_sq (cfNat_tSingCF T).symm
    (even_length_tSingCF T) (tSingCF_ne_nil T) (pos_of_mem_tSingCF T)
    (two_le_head!_tSingCF T) (two_le_getLast!_tSingCF T)

/-- Exact continuants of `a.dropLast ++ [a.getLast! - 1, 1, 8]` for `a = tSingCF T`. -/
theorem continuant_tSingCF_period_left (T : RegularMarkoffTriple) :
    let p := (tSingCF T).dropLast ++ [(tSingCF T).getLast! - 1, 1, 8]
    ((continuant p : ℕ) : ℤ) = 9 * T.g ^ 2 - T.g * T.wG - 1 ∧
      ((continuant p.tail : ℕ) : ℤ) = 9 * T.g * T.wG - T.g * T.vG ∧
      ((continuant p.dropLast : ℕ) : ℤ) = T.g ^ 2 ∧
      ((continuant p.tail.dropLast : ℕ) : ℤ) = T.g * T.wG - 1 := by
  obtain ⟨hlen, h00, h10, h01, h11⟩ := continuantMatrix_of_sq_cf T.wG_bounds.1
    (tcofactor_lemma T).2.2.2.2.1 T.wG_sq (tSingCF_ne_nil T) (pos_of_mem_tSingCF T)
    (even_length_tSingCF T) (two_le_getLast!_tSingCF T) (cfNat_tSingCF T).symm
  have m2 := (append8_matrices hlen (two_le_head!_tSingCF T) (two_le_getLast!_tSingCF T)).2.1
  obtain ⟨_, _, a20, a21, _, _, _, _, a01, a11'⟩ :=
    mul_col_entries (continuantMatrix ((tSingCF T).map (Nat.cast : ℕ → ℤ)))
  simp only [h00, h10, h01, h11] at a20 a21 a01 a11'
  set p := (tSingCF T).dropLast ++ [(tSingCF T).getLast! - 1, 1, 8]
  have hp_ne : p ≠ [] := by simp [p]
  obtain ⟨x, r, hx⟩ := List.exists_cons_of_ne_nil hp_ne
  have hr_ne : r ≠ [] := fun h0 ↦ by have := congrArg List.length hx; simp [p, h0] at this
  have hc := cfNat_of_continuantMatrix_eq hp_ne (m2.symm ▸ a20) (m2.symm ▸ a21)
  refine ⟨by linear_combination hc.1, by linear_combination hc.2.1, ?_, ?_⟩
  · rw [← continuant_map_natCast (R := ℤ), List.map_dropLast,
      ← GenContFract.continuantMatrix_zero_one_eq_dropLast (by simp [hp_ne]), m2, a01]
  · rw [hx, List.tail_cons, ← continuant_map_natCast (R := ℤ), List.map_dropLast,
      ← GenContFract.continuantMatrix_zero_one_eq_dropLast (by simp [hr_ne])]
    have h11_eq : continuantMatrix (p.map (Nat.cast : ℕ → ℤ)) 1 1 =
        continuantMatrix (r.map (Nat.cast : ℕ → ℤ)) 0 1 := by
      rw [hx, List.map_cons, GenContFract.continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]
      simp
    rw [← h11_eq, m2, a11']

/-- Exact continuants of `a.reverse ++ [8]` for `(g, w, v)` as in `append8`. -/
theorem continuant_tSingCF_append_eight_rev {g w v : ℤ} (hw : 0 < w) (hwg : w < g - w)
    (hsq : w ^ 2 = -9 + v * g) {a : List ℕ} (ha_ne : a ≠ []) (ha_pos : ∀ x ∈ a, 0 < x)
    (ha_even : Even a.length) (ha_head : 2 ≤ a.head!) (ha_last : 2 ≤ a.getLast!)
    (ha_cf : (g : ℚ) ^ 2 / (g * w - 1) = cfNat a) :
    ((continuant (a.reverse ++ [8]) : ℕ) : ℤ) = 9 * g ^ 2 - g * (g - w) - 1 ∧
      ((continuant (a.reverse ++ [8]).tail : ℕ) : ℤ) = 8 * g * w + g * v - 1 := by
  obtain ⟨hlen, h00, h10, h01, h11⟩ :=
    continuantMatrix_of_sq_cf hw hwg hsq ha_ne ha_pos ha_even ha_last ha_cf
  have m5 := (append8_matrices hlen ha_head ha_last).2.2.2.2.1
  obtain ⟨t10, t11, _, _, _, _, _, _, _, _⟩ :=
    mul_col_entries (continuantMatrix (a.map (Nat.cast : ℕ → ℤ))).transpose
  simp only [Matrix.transpose_apply, h00, h10, h01, h11] at t10 t11
  have hc := cfNat_of_continuantMatrix_eq (l := a.reverse ++ [8]) (by simp)
    (m5.symm ▸ t10) (m5.symm ▸ t11)
  exact ⟨by linear_combination hc.1, by linear_combination hc.2.1⟩

/-- Exact continuants of `[1, a.getLast! - 1] ++ a.reverse.tail ++ [8]` for `a = tSingCF T`. -/
theorem continuant_tSingCF_period_right (T : RegularMarkoffTriple) :
    let a := tSingCF T; let p := [1, a.getLast! - 1] ++ a.reverse.tail ++ [8]
    ((continuant p : ℕ) : ℤ) = 9 * T.g ^ 2 - T.g * (T.g - T.wG) - 1 ∧
      ((continuant p.tail : ℕ) : ℤ) =
        9 * T.g * (T.g - T.wG) - T.g * (T.vG + T.g - 2 * T.wG) := by
  obtain ⟨hlen, h00, h10, h01, h11⟩ := continuantMatrix_of_sq_cf T.wG_bounds.1
    (tcofactor_lemma T).2.2.2.2.1 T.wG_sq (tSingCF_ne_nil T) (pos_of_mem_tSingCF T)
    (even_length_tSingCF T) (two_le_getLast!_tSingCF T) (cfNat_tSingCF T).symm
  have m7 := (append8_matrices hlen (two_le_head!_tSingCF T)
    (two_le_getLast!_tSingCF T)).2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, t30, t31, _, _, _, _⟩ :=
    mul_col_entries (continuantMatrix ((tSingCF T).map (Nat.cast : ℕ → ℤ))).transpose
  simp only [Matrix.transpose_apply, h00, h10, h01, h11] at t30 t31
  have hc := cfNat_of_continuantMatrix_eq
    (l := [1, (tSingCF T).getLast! - 1] ++ (tSingCF T).reverse.tail ++ [8]) (by simp)
    (m7.symm ▸ t30) (m7.symm ▸ t31)
  exact ⟨by linear_combination hc.1, by linear_combination hc.2.1⟩

/-! ### 3. Juxtaposition Mutation Law -/

/-- Juxtaposition `[a_{2s}, ..., a_1, 8, 1, b_{2t} - 1, b_{2t - 1}, ..., b_1]` of `a` and `b`. -/
def juxtaposeCF (a b : List ℕ) : List ℕ :=
  a.reverse ++ [8, 1, b.getLast! - 1] ++ b.reverse.tail
/-- Defining equation for `juxtaposeCF`. -/
theorem juxtaposeCF_def (a b : List ℕ) :
    juxtaposeCF a b = a.reverse ++ [8, 1, b.getLast! - 1] ++ b.reverse.tail := rfl

private lemma isCanonicalCF_juxtaposeCF {a b : List ℕ} (ha_pos : ∀ x ∈ a, 0 < x)
    (hb_len : 2 ≤ b.length) (hb_pos : ∀ x ∈ b, 0 < x) (hb_head : 2 ≤ b.head!)
    (hb_last : 2 ≤ b.getLast!) : IsCanonicalCF (juxtaposeCF a b) := by
  have hb_sp := split_first_last hb_len
  have hbrev_tail : b.reverse.tail = b.tail.dropLast.reverse ++ [b.head!] := by
    conv_lhs => rw [hb_sp]
    simp [List.reverse_append]
  have hj_eq : juxtaposeCF a b =
      (a.reverse ++ [8, 1, b.getLast! - 1] ++ b.tail.dropLast.reverse) ++ [b.head!] := by
    simp [juxtaposeCF_def, hbrev_tail, List.append_assoc]
  refine ⟨by rw [hj_eq]; simp, fun x hx ↦ ?_, Or.inr fun h ↦ ?_⟩
  · rw [hj_eq] at hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_reverse] at hx
    rcases hx with (((hx | (rfl | rfl | rfl)) | hx) | rfl)
    · exact ha_pos x hx
    · omega
    · omega
    · omega
    · exact hb_pos x (List.mem_of_mem_tail (List.dropLast_subset _ hx))
    · omega
  · rw [getLast_eq_getLast! h, hj_eq, getLast!_snoc]; exact hb_head

/-- Rational identity `cfNat (juxtaposeCF (tSingCFE T) (tSingCFF T)) = g² / (g w_g - 1)` when
`1 < T.e` and `2 < T.f`. -/
theorem cfNat_juxtaposeCF_tSingCF {T : RegularMarkoffTriple} (he : 1 < T.e) (hf : 2 < T.f) :
    cfNat (juxtaposeCF (tSingCFE T) (tSingCFF T)) = (T.g : ℚ) ^ 2 / (T.g * T.wG - 1) := by
  have hE := sq_div_canonicalCFNat_props (T.wE_bounds_of_one_lt_e he).1 (tcofactor_lemma T).2.2.2.1
  have hF := sq_div_canonicalCFNat_props T.wF_bounds.1 ((tcofactor_lemma T).2.2.2.2.2 hf)
  rw [← tSingCFE_def] at hE; rw [← tSingCFF_def] at hF
  obtain ⟨_, hE_cf, _, _, _, hE_ev, hE_len, hE_ne, hE_hd, hE_lt, hE_pos⟩ := hE
  obtain ⟨_, hF_cf, _, _, _, hF_ev, hF_len, hF_ne, hF_hd, hF_lt, hF_pos⟩ := hF
  obtain ⟨_, hE00, hE10, hE01, hE11⟩ :=
    continuantMatrix_of_sq_cf (T.wE_bounds_of_one_lt_e he).1 (tcofactor_lemma T).2.2.2.1 T.wE_sq
      hE_ne hE_pos hE_ev hE_lt hE_cf.symm
  obtain ⟨_, hF00, hF10, hF01, _⟩ :=
    continuantMatrix_of_sq_cf T.wF_bounds.1 ((tcofactor_lemma T).2.2.2.2.2 hf) T.wF_sq
      hF_ne hF_pos hF_ev hF_lt hF_cf.symm
  set a := tSingCFE T; set b := tSingCFF T
  have mE5 := (append8_matrices hE_len hE_hd hE_lt).2.2.2.2.1
  have hFb_sp := split_first_last hF_len
  have hbrev_tail : b.reverse.tail = b.tail.dropLast.reverse ++ [b.head!] := by
    conv_lhs => rw [hFb_sp]
    simp [List.reverse_append]
  have hAT_F : (continuantMatrix (b.map (Nat.cast : ℕ → ℤ))).transpose =
      simpStepMatrix (b.getLast! : ℤ) *
        continuantMatrix (b.tail.dropLast.reverse.map (Nat.cast : ℕ → ℤ)) *
        simpStepMatrix (b.head! : ℤ) := by
    rw [GenContFract.transpose_continuantMatrix, ← List.map_reverse]
    have hbrev : b.reverse = [b.getLast!] ++ b.tail.dropLast.reverse ++ [b.head!] := by
      conv_lhs => rw [hFb_sp]
      simp [List.reverse_append]
    rw [hbrev]; simp [GenContFract.continuantMatrix_append, Matrix.mul_assoc]
  have mF_R : continuantMatrix (([1, b.getLast! - 1] ++ b.reverse.tail).map (Nat.cast : ℕ → ℤ)) =
      matL1 * (continuantMatrix (b.map (Nat.cast : ℕ → ℤ))).transpose := by
    rw [hbrev_tail, List.map_append, List.map_append, GenContFract.continuantMatrix_append,
      GenContFract.continuantMatrix_append, continuantMatrix_one_sub hF_lt, hAT_F]
    simp [Matrix.mul_assoc]
  have hj_split : juxtaposeCF a b = (a.reverse ++ [8]) ++ ([1, b.getLast! - 1] ++ b.reverse.tail) :=
    by simp [juxtaposeCF_def, List.append_assoc]
  have hM : continuantMatrix ((juxtaposeCF a b).map (Nat.cast : ℕ → ℤ)) =
      (continuantMatrix (a.map (Nat.cast : ℕ → ℤ))).transpose * simpStepMatrix 8 *
        (matL1 * (continuantMatrix (b.map (Nat.cast : ℕ → ℤ))).transpose) := by
    rw [hj_split, List.map_append, GenContFract.continuantMatrix_append, mE5, mF_R]
  have hc := t_cofactor_lemma T
  have hP : continuantMatrix ((juxtaposeCF a b).map (Nat.cast : ℕ → ℤ)) 0 0 = T.g ^ 2 := by
    rw [hM]; simp only [matL1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      GenContFract.simpStepMatrix_zero_zero, GenContFract.simpStepMatrix_zero_one,
      GenContFract.simpStepMatrix_one_zero, GenContFract.simpStepMatrix_one_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hE00, hE10, hF00, hF01]
    linear_combination -T.markoff_eq - T.e * T.f * hc.1.2.2 - 3 * T.e * T.f * T.parentG_def
  have hQ : continuantMatrix ((juxtaposeCF a b).map (Nat.cast : ℕ → ℤ)) 1 0 = T.g * T.wG - 1 := by
    rw [hM]; simp only [matL1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      GenContFract.simpStepMatrix_zero_zero, GenContFract.simpStepMatrix_zero_one,
      GenContFract.simpStepMatrix_one_zero, GenContFract.simpStepMatrix_one_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hE01, hE11, hF00, hF01]
    linear_combination T.e * T.f * hc.2.2.1 + hc.2.1 - T.wG * T.parentG_def
  rw [(cfNat_of_continuantMatrix_eq (by rw [hj_split]; simp) hP hQ).2.2]; push_cast; rfl

/-- Exact list identity `tSingCF T = juxtaposeCF (tSingCFE T) (tSingCFF T)` when `1 < T.e` and
`2 < T.f`. -/
theorem tSingCF_eq_juxtaposeCF {T : RegularMarkoffTriple} (he : 1 < T.e) (hf : 2 < T.f) :
    tSingCF T = juxtaposeCF (tSingCFE T) (tSingCFF T) := by
  have hE := sq_div_canonicalCFNat_props (T.wE_bounds_of_one_lt_e he).1 (tcofactor_lemma T).2.2.2.1
  have hF := sq_div_canonicalCFNat_props T.wF_bounds.1 ((tcofactor_lemma T).2.2.2.2.2 hf)
  rw [← tSingCFE_def] at hE; rw [← tSingCFF_def] at hF
  exact cfNat_inj_of_isCanonicalCF (isCanonicalCF_tSingCF T)
    (isCanonicalCF_juxtaposeCF hE.2.2.2.2.2.2.2.2.2.2 hF.2.2.2.2.2.2.1
      hF.2.2.2.2.2.2.2.2.2.2 hF.2.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.2.1)
    ((cfNat_tSingCF T).trans (cfNat_juxtaposeCF_tSingCF he hf).symm)

/-- Left mutation rule for `tSingCF` when `1 < T.e`. -/
theorem tSingCF_leftMut {T : RegularMarkoffTriple} (he : 1 < T.e) :
    tSingCF T.leftMut = juxtaposeCF (tSingCFE T) (tSingCF T) := by
  have hf' : 2 < T.leftMut.f := by rw [RegularMarkoffTriple.leftMut_f]; linarith [T.five_le_g]
  rw [tSingCF_eq_juxtaposeCF (by simpa using he) hf', tSingCFE_leftMut,
    ← tSingCF_eq_tSingCFF_leftMut]

/-- Right mutation rule for `tSingCF` when `2 < T.f`. -/
theorem tSingCF_rightMut {T : RegularMarkoffTriple} (hf : 2 < T.f) :
    tSingCF T.rightMut = juxtaposeCF (tSingCF T) (tSingCFF T) := by
  have he' : 1 < T.rightMut.e := by rw [RegularMarkoffTriple.rightMut_e]; linarith [T.five_le_g]
  rw [tSingCF_eq_juxtaposeCF he' (by simpa using hf), ← tSingCF_eq_tSingCFE_rightMut,
    tSingCFF_rightMut]

end Papers.arxiv_2210_12982
