module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elchin Hasanalizade, "Sums of Fibonacci
   numbers close to a power of 2", arXiv:2206.10356v1, https://arxiv.org/abs/2206.10356v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10356.Defs
public import PaperLib.NumberTheory.DiophantineApproximation.DujellaPetho

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Certified Rational Bounds, Continued Fraction Prefix of `γ`, and Dujella–Pethő Certificates

Certifies `< 10^{-70}` rational bounds for `√5`, `Real.log 2`, `Real.log 5`,
`Real.log Real.goldenRatio`, and `γ = Real.log 2 / Real.log φ`, the 68-term continued-fraction
prefix of `γ`, and the Dujella–Pethő and Legendre bounds of Section 3.2 (`arXiv:2206.10356v1`),
under standard Lean axioms (`decide`, no `native_decide`, no `megatheorem`).

## Source correspondence

Formalizes Section 3.2 numerical continued-fraction, Dujella–Pethő, and Legendre bounds of
`main.tex`.
-/

public section

namespace Papers.arxiv_2206_10356

/-! ### Elementary Helpers -/

private lemma le_nat_ceil_mul (a b : ℕ) (hb : 0 < b) : a ≤ ((a + (b - 1)) / b) * b := by
  have := Nat.mod_lt (a + (b - 1)) hb; have h := Nat.div_add_mod (a + (b - 1)) b
  rw [Nat.mul_comm] at h; omega
private lemma nat_div_le_div {a d : ℕ} {x : ℝ} (hd : 0 < d) (ha : (a : ℝ) ≤ x) :
    ((a / d : ℕ) : ℝ) ≤ x / d :=
  ((le_div_iff₀ (Nat.cast_pos.mpr hd)).mpr (by exact_mod_cast Nat.div_mul_le_self a d)).trans
    (div_le_div_of_nonneg_right ha (Nat.cast_nonneg d))
private lemma div_le_nat_ceil_div {b d : ℕ} {x : ℝ} (hd : 0 < d) (hb : x ≤ b) :
    x / d ≤ (((b + (d - 1)) / d : ℕ) : ℝ) :=
  (div_le_div_of_nonneg_right hb (Nat.cast_nonneg d)).trans
    ((div_le_iff₀ (Nat.cast_pos.mpr hd)).mpr (by exact_mod_cast le_nat_ceil_mul b d hd))
private lemma nat_div_le_rat_div {S a b c : ℕ} (hS : 0 < S) (hb : 0 < b) (hc : c = (S * a) / b) :
    (c : ℝ) / S ≤ (a : ℝ) / b :=
  (div_le_div_iff₀ (Nat.cast_pos.mpr hS) (Nat.cast_pos.mpr hb)).mpr
    (by rw [hc, mul_comm (a : ℝ) S]; exact_mod_cast Nat.div_mul_le_self _ _)
private lemma rat_div_le_nat_ceil_div {S a b c : ℕ} (hS : 0 < S) (hb : 0 < b)
    (hc : c = (S * a + (b - 1)) / b) : (a : ℝ) / b ≤ (c : ℝ) / S :=
  (div_le_div_iff₀ (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hS)).mpr
    (by rw [hc, mul_comm (a : ℝ) S]; exact_mod_cast le_nat_ceil_mul _ _ hb)
private def fibLucasLoop : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, f0, _, l0, _ => (f0, l0)
  | n + 1, f0, f1, l0, l1 => fibLucasLoop n f1 (f0 + f1) l1 (l0 + l1)
private lemma fib_lucas_of_loop {n f l : ℕ} (h : fibLucasLoop n 0 1 2 1 = (f, l)) :
    Nat.fib n = f ∧ Nat.lucas n = l := by
  have aux : ∀ m k, fibLucasLoop m (Nat.fib k) (Nat.fib (k + 1)) (Nat.lucas k)
      (Nat.lucas (k + 1)) = (Nat.fib (k + m), Nat.lucas (k + m)) := by
    intro m
    induction m with
    | zero => intro k; rfl
    | succ m ih =>
      intro k
      dsimp only [fibLucasLoop]
      rw [← Nat.fib_add_two, ← Nat.lucas_add_two, ih (k + 1), add_assoc, Nat.add_comm 1 m]
  have h0 := aux n 0
  rw [Nat.fib_zero, Nat.fib_one, Nat.lucas_zero, Nat.lucas_one, Nat.zero_add, h] at h0
  obtain ⟨hf, hl⟩ := Prod.mk.inj h0
  exact ⟨hf.symm, hl.symm⟩
private lemma rat_sqrt5_bounds {S lo hi : ℕ} (hS : 0 < S)
    (hlo : lo * lo < 5 * S * S) (hhi : 5 * S * S < hi * hi) :
    (lo : ℝ) / S < Real.sqrt 5 ∧ Real.sqrt 5 < (hi : ℝ) / S := by
  have hS2 : (0 : ℝ) < (S : ℝ) ^ 2 := by positivity
  have h1 : (lo : ℝ) * lo < 5 * S * S := by exact_mod_cast hlo
  have h2 : 5 * (S : ℝ) * S < hi * hi := by exact_mod_cast hhi
  refine ⟨lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_, lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_⟩
  · rw [div_pow, Real.sq_sqrt (by norm_num), div_lt_iff₀ hS2]
    simp only [sq]; linarith
  · rw [div_pow, Real.sq_sqrt (by norm_num), lt_div_iff₀ hS2]
    simp only [sq]; linarith
private lemma rat_div_le_interval {a b : ℝ} {Sa S aLo aHi bLo bHi cLo cHi : ℕ}
    (hSa : 0 < Sa) (hS : 0 < S) (hbPos : 0 < b) (hbLo : 0 < bLo) (hbHi : 0 < bHi)
    (ha1 : (aLo : ℝ) / Sa ≤ a) (ha2 : a ≤ (aHi : ℝ) / Sa) (hb1 : (bLo : ℝ) / Sa ≤ b)
    (hb2 : b ≤ (bHi : ℝ) / Sa) (hcLo : cLo = (S * aLo) / bHi)
    (hcHi : cHi = (S * aHi + (bLo - 1)) / bLo) :
    (cLo : ℝ) / S ≤ a / b ∧ a / b ≤ (cHi : ℝ) / S := by
  have hSr : (0 : ℝ) < Sa := Nat.cast_pos.mpr hSa
  rw [div_le_iff₀ hSr] at ha1 hb1; rw [le_div_iff₀ hSr] at ha2 hb2
  exact ⟨(nat_div_le_rat_div hS hbHi hcLo).trans ((div_le_div_iff₀ (Nat.cast_pos.mpr hbHi)
      hbPos).mpr (le_of_mul_le_mul_right (by nlinarith [(Nat.cast_nonneg aLo : (0 : ℝ) ≤ _)]) hSr)),
    ((div_le_div_iff₀ hbPos (Nat.cast_pos.mpr hbLo)).mpr
      (le_of_mul_le_mul_right (by nlinarith) hSr)).trans (rat_div_le_nat_ceil_div hS hbLo hcHi)⟩

/-! ### Fixed-Scale Rational Interval Logarithm -/

private def logDivScaledAux (p2 q2 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, ahi, slo, shi => (slo, shi + (ahi * q2 + (q2 - p2 - 1)) / (q2 - p2))
  | rem + 1, i, alo, ahi, slo, shi =>
      let d := 2 * i + 1
      logDivScaledAux p2 q2 rem (i + 1) ((alo * p2) / q2) ((ahi * p2 + (q2 - 1)) / q2)
        (slo + alo / d) (shi + (ahi + 2 * i) / d)
private def logDivScaled (p q n S : ℕ) : ℕ × ℕ :=
  logDivScaledAux (p * p) (q * q) n 0 ((2 * S * p) / q) ((2 * S * p + (q - 1)) / q) 0 0
private noncomputable def oddLogSum (x : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, x ^ (2 * j + 1) / (2 * j + 1 : ℝ)
private lemma logDivScaledAux_sound {p q S : ℕ} (hpq : p < q) :
    ∀ (rem i alo ahi slo shi : ℕ),
      (alo : ℝ) ≤ 2 * S * ((p : ℝ) / q) ^ (2 * i + 1) →
      2 * S * ((p : ℝ) / q) ^ (2 * i + 1) ≤ ahi →
      (slo : ℝ) ≤ 2 * S * oddLogSum ((p : ℝ) / q) i →
      2 * S * oddLogSum ((p : ℝ) / q) i ≤ shi →
      let res := logDivScaledAux (p * p) (q * q) rem i alo ahi slo shi
      (res.1 : ℝ) ≤ 2 * S * oddLogSum ((p : ℝ) / q) (i + rem) ∧
        2 * S * (oddLogSum ((p : ℝ) / q) (i + rem) +
          ((p : ℝ) / q) ^ (2 * (i + rem) + 1) / (1 - ((p : ℝ) / q) ^ 2)) ≤ res.2 := by
  intro rem; have hq_pos : 0 < q := by omega
  have hq2 := Nat.mul_pos hq_pos hq_pos
  have hqp := Nat.sub_pos_of_lt (Nat.mul_self_lt_mul_self hpq)
  have h1mx : 1 - ((p : ℝ) / q) ^ 2 = ((q * q - p * p : ℕ) : ℝ) / ((q * q : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.mul_self_le_mul_self hpq.le)]; push_cast
    field_simp [(Nat.cast_ne_zero.mpr hq_pos.ne')]
  induction rem with
  | zero =>
    intro i alo ahi slo shi _ hahi hslo _; dsimp only [logDivScaledAux]; rw [Nat.add_zero]
    have hc := div_le_nat_ceil_div hqp (le_rfl : ((ahi * (q * q) : ℕ) : ℝ) ≤ _)
    have ht : 2 * (S : ℝ) * (((p : ℝ) / q) ^ (2 * i + 1) / (1 - ((p : ℝ) / q) ^ 2)) ≤
        ((ahi * (q * q) : ℕ) : ℝ) / ((q * q - p * p : ℕ) : ℝ) := by
      rw [← mul_div_assoc, h1mx, div_div_eq_mul_div, Nat.cast_mul ahi (q * q)]; gcongr
    rw [Nat.cast_add, mul_add]; exact ⟨hslo, by linarith⟩
  | succ rem ih =>
    intro i alo ahi slo shi halo hahi hslo hshi; dsimp only [logDivScaledAux]
    have hdp : 0 < 2 * i + 1 := by omega
    have hdc : ((2 * i + 1 : ℕ) : ℝ) = 2 * i + 1 := by push_cast; ring
    have htl := nat_div_le_div hdp halo; rw [hdc, mul_div_assoc] at htl
    have hth := div_le_nat_ceil_div hdp hahi
    rw [show 2 * i + 1 - 1 = 2 * i by omega, hdc, mul_div_assoc] at hth
    have hstep : 2 * (S : ℝ) * ((p : ℝ) / q) ^ (2 * i + 1) * ((p * p : ℕ) : ℝ) /
        ((q * q : ℕ) : ℝ) = 2 * S * ((p : ℝ) / q) ^ (2 * (i + 1) + 1) := by
      rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by omega, pow_add]; push_cast; ring
    have hsum : oddLogSum ((p : ℝ) / q) (i + 1) =
        oddLogSum ((p : ℝ) / q) i + ((p : ℝ) / q) ^ (2 * i + 1) / (2 * (i : ℝ) + 1) := by
      simp [oddLogSum, Finset.sum_range_succ]
    simpa [show i + 1 + rem = i + (rem + 1) by omega] using ih (i + 1) _ _ _ _
      ((nat_div_le_div hq2 (by rw [Nat.cast_mul alo (p * p)]; gcongr)).trans_eq hstep)
      (hstep.symm.trans_le (div_le_nat_ceil_div hq2 (by rw [Nat.cast_mul ahi (p * p)]; gcongr)))
      (by rw [hsum, mul_add, Nat.cast_add]; linarith)
      (by rw [hsum, mul_add, Nat.cast_add]; linarith)
private lemma logDivScaled_bounds {p q n S : ℕ} (hpq : p < q) (hS : 0 < S) :
    ((logDivScaled p q n S).1 : ℝ) / S ≤ Real.log ((1 + (p : ℝ) / q) / (1 - (p : ℝ) / q)) ∧
      Real.log ((1 + (p : ℝ) / q) / (1 - (p : ℝ) / q)) ≤ ((logDivScaled p q n S).2 : ℝ) / S := by
  have hqp : 0 < q := by omega
  have hSp : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hx1 : (p : ℝ) / q < 1 := (div_lt_one (Nat.cast_pos.mpr hqp)).mpr (by exact_mod_cast hpq)
  have haux := logDivScaledAux_sound (S := S) hpq n 0 _ _ 0 0
    (by simpa [Nat.cast_mul, mul_div_assoc] using nat_div_le_div hqp (le_rfl : ((2*S*p:ℕ):ℝ) ≤ _))
    (by simpa [Nat.cast_mul, mul_div_assoc] using
      div_le_nat_ceil_div hqp (le_rfl : ((2*S*p:ℕ):ℝ) ≤ _))
    (by simp [oddLogSum]) (by simp [oddLogSum])
  change ((logDivScaled p q n S).1 : ℝ) ≤ _ ∧ _ ≤ ((logDivScaled p q n S).2 : ℝ) at haux
  simp only [Nat.zero_add, oddLogSum] at haux
  have hlb := mul_le_mul_of_nonneg_left
    (Real.sum_range_le_log_div (by positivity) hx1 n) (by positivity : (0 : ℝ) ≤ 2 * S)
  have hub := mul_le_mul_of_nonneg_left
    (Real.log_div_le_sum_range_add (by positivity) hx1 n) (by positivity : (0 : ℝ) ≤ 2 * S)
  exact ⟨(div_le_iff₀ hSp).mpr (by linarith), (le_div_iff₀ hSp).mpr (by linarith)⟩
private def sumLogDivList (S : ℕ) : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (0, 0)
  | (d, n) :: xs =>
      let a := logDivScaled 1 d n S; let b := sumLogDivList S xs; (a.1 + b.1, a.2 + b.2)
private def prodFracList : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (1, 1)
  | (d, _) :: xs => let p := prodFracList xs; ((d + 1) * p.1, (d - 1) * p.2)
private lemma sumLogDivList_sound {S : ℕ} (hS : 0 < S) :
    ∀ xs : List (ℕ × ℕ), (∀ p ∈ xs, 1 < p.1) →
      0 < (prodFracList xs).1 ∧ 0 < (prodFracList xs).2 ∧
        ((sumLogDivList S xs).1 : ℝ) / S ≤
            Real.log (((prodFracList xs).1 : ℝ) / ((prodFracList xs).2 : ℝ)) ∧
          Real.log (((prodFracList xs).1 : ℝ) / ((prodFracList xs).2 : ℝ)) ≤
            ((sumLogDivList S xs).2 : ℝ) / S := by
  intro xs hxs; induction xs with
  | nil => simp [prodFracList, sumLogDivList]
  | cons p xs ih =>
    have hd : 1 < p.1 := hxs p List.mem_cons_self
    obtain ⟨hp1, hp2, hlo, hhi⟩ := ih (fun q hq ↦ hxs q (List.mem_cons_of_mem _ hq))
    have hb := logDivScaled_bounds (n := p.2) hd hS; rw [Nat.cast_one] at hb
    have h1x : (0 : ℝ) < (1 + (1 : ℝ) / p.1) / (1 - (1 : ℝ) / p.1) := div_pos (by positivity)
      (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by exact_mod_cast hd)))
    have hpeq : (((p.1 + 1) * (prodFracList xs).1 : ℕ) : ℝ) /
        (((p.1 - 1) * (prodFracList xs).2 : ℕ) : ℝ) = ((1 + (1 : ℝ) / p.1) /
          (1 - (1 : ℝ) / p.1)) * (((prodFracList xs).1 : ℝ) / ((prodFracList xs).2 : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ p.1),
        Nat.cast_one]; field_simp [(Nat.cast_ne_zero.mpr (by omega : p.1 ≠ 0))]
    refine ⟨Nat.mul_pos (by omega) hp1, Nat.mul_pos (by omega) hp2, ?_, ?_⟩ <;>
    · dsimp only [prodFracList, sumLogDivList]; rw [Nat.cast_add, add_div, hpeq,
        Real.log_mul h1x.ne' (div_pos (Nat.cast_pos.mpr hp1) (Nat.cast_pos.mpr hp2)).ne']
      linarith [hb.1, hb.2]

/-! ### High-Precision Rational Enclosures (`< 10^{-70}`) -/

private def scale80 : ℕ := 10 ^ 80
private lemma scale80_pos : 0 < scale80 := by rw [scale80]; positivity
private lemma cast80_eq (n : ℕ) : (((n : ℚ) / 10 ^ 80 : ℚ) : ℝ) = (n : ℝ) / scale80 := by
  rw [scale80]; push_cast; norm_num
private lemma width80_lt {lo hi : ℕ} (hle : lo ≤ hi) (hw : hi - lo < 10 ^ 10) :
    (hi : ℚ) / 10 ^ 80 - (lo : ℚ) / 10 ^ 80 < 1 / 10 ^ 70 := by
  rw [← sub_div, div_lt_div_iff₀ (by positivity) (by positivity), ← Nat.cast_sub hle]
  have hq : ((hi - lo : ℕ) : ℚ) < 10 ^ 10 := by exact_mod_cast hw
  nlinarith
private def s5NumLo80 : ℕ :=
  223606797749978969640917366873127623544061835961152572427089724541052092563780489
private def s5NumHi80 : ℕ :=
  223606797749978969640917366873127623544061835961152572427089724541052092563780490
private lemma sqrt5_80_bounds :
    (s5NumLo80 : ℝ) / scale80 < Real.sqrt 5 ∧ Real.sqrt 5 < (s5NumHi80 : ℝ) / scale80 :=
  rat_sqrt5_bounds scale80_pos (by decide : s5NumLo80 * s5NumLo80 < 5 * scale80 * scale80)
    (by decide : 5 * scale80 * scale80 < s5NumHi80 * s5NumHi80)

/-- Certified `10^{-80}` rational lower bound for `√5`. -/
def sqrt5Lo : ℚ := (s5NumLo80 : ℚ) / 10 ^ 80
/-- Certified `10^{-80}` rational upper bound for `√5`. -/
def sqrt5Hi : ℚ := (s5NumHi80 : ℚ) / 10 ^ 80
theorem sqrt5Lo_def : sqrt5Lo =
    (223606797749978969640917366873127623544061835961152572427089724541052092563780489 : ℚ) /
      10 ^ 80 := by rfl
theorem sqrt5Hi_def : sqrt5Hi =
    (223606797749978969640917366873127623544061835961152572427089724541052092563780490 : ℚ) /
      10 ^ 80 := by rfl
theorem sqrt5Lo_lt_sqrt_five : (sqrt5Lo : ℝ) < Real.sqrt 5 :=
  sqrt5Lo_def ▸ (cast80_eq s5NumLo80).symm ▸ sqrt5_80_bounds.1
theorem sqrt_five_lt_sqrt5Hi : Real.sqrt 5 < (sqrt5Hi : ℝ) :=
  sqrt5Hi_def ▸ (cast80_eq s5NumHi80).symm ▸ sqrt5_80_bounds.2
theorem sqrt5_width_lt : sqrt5Hi - sqrt5Lo < 1 / 10 ^ 70 :=
  sqrt5Hi_def ▸ sqrt5Lo_def ▸ width80_lt (by decide) (by decide)

private def l31 := logDivScaled 1 31 28 scale80
private def l49 := logDivScaled 1 49 25 scale80
private def l161 := logDivScaled 1 161 19 scale80
private def log2NumLo80 : ℕ :=
  69314718055994530941723212145817656807550013436025525412068000949339362196969280
private def log2NumHi80 : ℕ :=
  69314718055994530941723212145817656807550013436025525412068000949339362196969690
private def log5NumLo80 : ℕ :=
  160943791243410037460075933322618763952560135426851772191264789147417898770765332
private def log5NumHi80 : ℕ :=
  160943791243410037460075933322618763952560135426851772191264789147417898770766285
private lemma log_machin_bounds (c1 c2 c3 : ℕ) {lo hi : ℕ} {x : ℝ}
    (hx : x = (16 / 15 : ℝ) ^ c1 * (25 / 24 : ℝ) ^ c2 * (81 / 80 : ℝ) ^ c3)
    (hlo : lo < c1 * l31.1 + c2 * l49.1 + c3 * l161.1)
    (hhi : c1 * l31.2 + c2 * l49.2 + c3 * l161.2 < hi) :
    (lo : ℝ) / scale80 < Real.log x ∧ Real.log x < (hi : ℝ) / scale80 := by
  have b1 := logDivScaled_bounds (n := 28) (by decide : 1 < 31) scale80_pos
  have b2 := logDivScaled_bounds (n := 25) (by decide : 1 < 49) scale80_pos
  have b3 := logDivScaled_bounds (n := 19) (by decide : 1 < 161) scale80_pos
  norm_num at b1 b2 b3; have hS : (0 : ℝ) < scale80 := Nat.cast_pos.mpr scale80_pos
  have ⟨hld, hhd⟩ : (lo : ℝ) / scale80 < ((c1 * l31.1 + c2 * l49.1 + c3 * l161.1 : ℕ) : ℝ) / scale80
      ∧ ((c1 * l31.2 + c2 * l49.2 + c3 * l161.2 : ℕ) : ℝ) / scale80 < hi / scale80 :=
    ⟨div_lt_div_of_pos_right ((Nat.cast_lt (α := ℝ)).mpr hlo) hS,
      div_lt_div_of_pos_right ((Nat.cast_lt (α := ℝ)).mpr hhi) hS⟩
  push_cast at hld hhd; simp only [add_div, mul_div_assoc] at hld hhd
  rw [hx, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  exact ⟨hld.trans_le (by gcongr; exacts [b1.1, b2.1, b3.1]),
    (by gcongr; exacts [b1.2, b2.2, b3.2] : _ ≤ _).trans_lt hhd⟩
private lemma log2_80_bounds :
    (log2NumLo80 : ℝ) / scale80 < Real.log 2 ∧ Real.log 2 < (log2NumHi80 : ℝ) / scale80 :=
  log_machin_bounds 7 5 3 (by norm_num) (by decide) (by decide)
private lemma log5_80_bounds :
    (log5NumLo80 : ℝ) / scale80 < Real.log 5 ∧ Real.log 5 < (log5NumHi80 : ℝ) / scale80 :=
  log_machin_bounds 16 12 7 (by norm_num) (by decide) (by decide)

/-- Certified `10^{-80}` rational lower bound for `Real.log 2`. -/
def log2Lo : ℚ := (log2NumLo80 : ℚ) / 10 ^ 80
/-- Certified `10^{-80}` rational upper bound for `Real.log 2`. -/
def log2Hi : ℚ := (log2NumHi80 : ℚ) / 10 ^ 80
theorem log2Lo_def : log2Lo =
    (69314718055994530941723212145817656807550013436025525412068000949339362196969280 : ℚ) /
      10 ^ 80 := by rfl
theorem log2Hi_def : log2Hi =
    (69314718055994530941723212145817656807550013436025525412068000949339362196969690 : ℚ) /
      10 ^ 80 := by rfl
theorem log2Lo_lt_log_two : (log2Lo : ℝ) < Real.log 2 :=
  log2Lo_def ▸ (cast80_eq log2NumLo80).symm ▸ log2_80_bounds.1
theorem log_two_lt_log2Hi : Real.log 2 < (log2Hi : ℝ) :=
  log2Hi_def ▸ (cast80_eq log2NumHi80).symm ▸ log2_80_bounds.2
theorem log2_width_lt : log2Hi - log2Lo < 1 / 10 ^ 70 :=
  log2Hi_def ▸ log2Lo_def ▸ width80_lt (by decide) (by decide)

/-- Certified `10^{-80}` rational lower bound for `Real.log 5`. -/
def log5Lo : ℚ := (log5NumLo80 : ℚ) / 10 ^ 80
/-- Certified `10^{-80}` rational upper bound for `Real.log 5`. -/
def log5Hi : ℚ := (log5NumHi80 : ℚ) / 10 ^ 80
theorem log5Lo_def : log5Lo =
    (160943791243410037460075933322618763952560135426851772191264789147417898770765332 : ℚ) /
      10 ^ 80 := by rfl
theorem log5Hi_def : log5Hi =
    (160943791243410037460075933322618763952560135426851772191264789147417898770766285 : ℚ) /
      10 ^ 80 := by rfl
theorem log5Lo_lt_log_five : (log5Lo : ℝ) < Real.log 5 :=
  log5Lo_def ▸ (cast80_eq log5NumLo80).symm ▸ log5_80_bounds.1
theorem log_five_lt_log5Hi : Real.log 5 < (log5Hi : ℝ) :=
  log5Hi_def ▸ (cast80_eq log5NumHi80).symm ▸ log5_80_bounds.2
theorem log5_width_lt : log5Hi - log5Lo < 1 / 10 ^ 70 :=
  log5Hi_def ▸ log5Lo_def ▸ width80_lt (by decide) (by decide)

private def phiMachinList : List (ℕ × ℕ) :=
  [(179, 18), (57315, 8), (5942430147, 4), (63880869269980199811, 2),
   (7382174064825413278881373989667617052419, 1)]
private def phiProd : ℕ × ℕ := prodFracList phiMachinList
private def phiListBnd : ℕ × ℕ := sumLogDivList scale80 phiMachinList
private def phiCNum : ℕ := 8 * phiProd.1
private def phiCDen : ℕ := 5 * phiProd.2
private def phiCorrLo80 : ℕ :=
  (scale80 * (phiCDen * (scale80 + s5NumLo80) - 2 * scale80 * phiCNum)) /
    (phiCDen * (scale80 + s5NumLo80))
private def phiCorrHi80 : ℕ :=
  (scale80 * (phiCDen * (scale80 + s5NumHi80) - 2 * scale80 * phiCNum) +
    (2 * scale80 * phiCNum - 1)) / (2 * scale80 * phiCNum)
private def logPhiNumLo80 : ℕ :=
  48121182505960344749775891342436842313518433438566051966101816884016386760821077
private def logPhiNumHi80 : ℕ :=
  48121182505960344749775891342436842313518433438566051966101816884016386760823307
private lemma logPhi_checks :
    2 * scale80 * phiCNum < phiCDen * (scale80 + s5NumLo80) ∧ 0 < phiCNum ∧ 0 < phiCDen ∧
      s5NumLo80 ≤ s5NumHi80 ∧
      logPhiNumLo80 = 3 * log2NumLo80 + phiListBnd.1 + phiCorrLo80 - log5NumHi80 - 1 ∧
      log5NumHi80 + 1 ≤ 3 * log2NumLo80 + phiListBnd.1 + phiCorrLo80 ∧
      logPhiNumHi80 = 3 * log2NumHi80 + phiListBnd.2 + phiCorrHi80 - log5NumLo80 + 1 ∧
      log5NumLo80 ≤ 3 * log2NumHi80 + phiListBnd.2 + phiCorrHi80 := by decide
private lemma logPhi_80_bounds :
    (logPhiNumLo80 : ℝ) / scale80 < Real.log Real.goldenRatio ∧
      Real.log Real.goldenRatio < (logPhiNumHi80 : ℝ) / scale80 := by
  obtain ⟨hp1, hp2, hb_lo, hb_hi⟩ := sumLogDivList_sound scale80_pos phiMachinList (by decide)
  change (phiListBnd.1 : ℝ) / scale80 ≤ Real.log ((phiProd.1 : ℝ) / phiProd.2) at hb_lo
  change Real.log ((phiProd.1 : ℝ) / phiProd.2) ≤ (phiListBnd.2 : ℝ) / scale80 at hb_hi
  obtain ⟨hchk, hNp, hDp, _, hlo_n, hlo_s, hhi_n, hhi_s⟩ := logPhi_checks
  have hS : (0 : ℝ) < scale80 := Nat.cast_pos.mpr scale80_pos
  have hcN : (0 : ℝ) < phiCNum := Nat.cast_pos.mpr hNp
  have hcD : (0 : ℝ) < phiCDen := Nat.cast_pos.mpr hDp
  set y : ℝ := Real.goldenRatio / ((phiCNum : ℝ) / phiCDen); have hy_pos : 0 < y := by positivity
  have hphi_lo : (scale80 : ℝ) + s5NumLo80 < 2 * scale80 * Real.goldenRatio := by
    rw [Real.goldenRatio]; linarith [(div_lt_iff₀ hS).mp sqrt5_80_bounds.1]
  have hphi_hi : 2 * scale80 * Real.goldenRatio < (scale80 : ℝ) + s5NumHi80 := by
    rw [Real.goldenRatio]; linarith [(lt_div_iff₀ hS).mp sqrt5_80_bounds.2]
  have hcorr_lo : (phiCorrLo80 : ℝ) / scale80 ≤ Real.log y := by
    have h1 := nat_div_le_rat_div scale80_pos
      (Nat.mul_pos hDp (Nat.add_pos_left scale80_pos _)) (rfl : phiCorrLo80 = _)
    rw [Nat.cast_sub hchk.le] at h1; push_cast at h1; rw [sub_div, div_self (by positivity)] at h1
    have hyi : y⁻¹ < (2 * scale80 * phiCNum : ℝ) / (phiCDen * (scale80 + s5NumLo80)) := by
      rw [show y⁻¹ = phiCNum / ((phiCDen : ℝ) * Real.goldenRatio) by
          dsimp [y]; field_simp [Real.goldenRatio_ne_zero],
        div_lt_div_iff₀ (mul_pos hcD Real.goldenRatio_pos) (by positivity)]
      nlinarith [mul_lt_mul_of_pos_right hphi_lo (mul_pos hcN hcD)]
    linarith [Real.one_sub_inv_le_log_of_pos hy_pos]
  have hcorr_hi : Real.log y ≤ (phiCorrHi80 : ℝ) / scale80 := by
    have h2 := rat_div_le_nat_ceil_div scale80_pos
      (Nat.mul_pos (Nat.mul_pos (by omega : 0 < 2) scale80_pos) hNp) (rfl : phiCorrHi80 = _)
    rw [Nat.cast_sub (by nlinarith : 2 * scale80 * phiCNum ≤ phiCDen * (scale80 + s5NumHi80))]
      at h2
    push_cast at h2; rw [sub_div, div_self (by positivity)] at h2
    have hyt : y < (phiCDen * (scale80 + s5NumHi80) : ℝ) / (2 * scale80 * phiCNum) := by
      dsimp [y]; rw [div_div_eq_mul_div, div_lt_div_iff₀ hcN (by positivity)]
      nlinarith [mul_lt_mul_of_pos_right hphi_hi (mul_pos hcD hcN)]
    linarith [Real.log_le_sub_one_of_pos hy_pos]
  have hphiC : Real.log Real.goldenRatio =
      3 * Real.log 2 - Real.log 5 + Real.log ((phiProd.1 : ℝ) / phiProd.2) + Real.log y := by
    have hpp : (0 : ℝ) < (phiProd.1 : ℝ) / phiProd.2 :=
      div_pos (Nat.cast_pos.mpr hp1) (Nat.cast_pos.mpr hp2)
    rw [show Real.goldenRatio = ((phiCNum : ℝ) / phiCDen) * y by
        dsimp [y]; field_simp [hcN.ne', hcD.ne'],
      Real.log_mul (div_ne_zero hcN.ne' hcD.ne') hy_pos.ne',
      show (phiCNum : ℝ) / phiCDen = ((8 : ℝ) / 5) * ((phiProd.1 : ℝ) / phiProd.2) by
        rw [phiCNum, phiCDen]; push_cast; ring, Real.log_mul (by norm_num) hpp.ne',
      Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have hlo_r : (logPhiNumLo80 : ℝ) =
      3 * log2NumLo80 + phiListBnd.1 + phiCorrLo80 - log5NumHi80 - 1 := by
    rw [hlo_n, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hhi_r : (logPhiNumHi80 : ℝ) =
      3 * log2NumHi80 + phiListBnd.2 + phiCorrHi80 - log5NumLo80 + 1 := by
    rw [hhi_n, Nat.cast_add, Nat.cast_sub hhi_s]; push_cast; ring
  change (logPhiNumLo80 : ℝ) / scale80 < _ ∧ _ < (logPhiNumHi80 : ℝ) / scale80
  have hinvS : (0 : ℝ) < 1 / scale80 := div_pos one_pos hS
  rw [hlo_r, hhi_r, hphiC]; constructor <;>
  · simp only [add_div, sub_div, mul_div_assoc]
    linarith [log2_80_bounds.1, log2_80_bounds.2, log5_80_bounds.1, log5_80_bounds.2, hinvS]

/-- Certified `10^{-80}` rational lower bound for `Real.log Real.goldenRatio`. -/
def logPhiLo : ℚ := (logPhiNumLo80 : ℚ) / 10 ^ 80
/-- Certified `10^{-80}` rational upper bound for `Real.log Real.goldenRatio`. -/
def logPhiHi : ℚ := (logPhiNumHi80 : ℚ) / 10 ^ 80
theorem logPhiLo_def : logPhiLo =
    (48121182505960344749775891342436842313518433438566051966101816884016386760821077 : ℚ) /
      10 ^ 80 := by rfl
theorem logPhiHi_def : logPhiHi =
    (48121182505960344749775891342436842313518433438566051966101816884016386760823307 : ℚ) /
      10 ^ 80 := by rfl
theorem logPhiLo_lt_log_goldenRatio : (logPhiLo : ℝ) < Real.log Real.goldenRatio :=
  logPhiLo_def ▸ (cast80_eq logPhiNumLo80).symm ▸ logPhi_80_bounds.1
theorem log_goldenRatio_lt_logPhiHi : Real.log Real.goldenRatio < (logPhiHi : ℝ) :=
  logPhiHi_def ▸ (cast80_eq logPhiNumHi80).symm ▸ logPhi_80_bounds.2
theorem logPhi_width_lt : logPhiHi - logPhiLo < 1 / 10 ^ 70 :=
  logPhiHi_def ▸ logPhiLo_def ▸ width80_lt (by decide) (by decide)

/-! ### Rational Enclosure and 68-Term Continued Fraction Prefix of `γ` -/

/-- Common denominator `10^{72}` for the certified rational enclosure of `γ`. -/
def gammaDen : ℕ := 10 ^ 72
/-- Numerator of the certified lower rational bound for `γ = log 2 / log φ`. -/
def gammaNumLo : ℕ := 1440420090412556479017551499587863802458604142684056081645441729566513284
/-- Numerator of the certified upper rational bound for `γ = log 2 / log φ`. -/
def gammaNumHi : ℕ := 1440420090412556479017551499587863802458604142684056081645441729566513285
theorem gammaDen_def : gammaDen = 10 ^ 72 := by rfl
theorem gammaNumLo_def : gammaNumLo =
    1440420090412556479017551499587863802458604142684056081645441729566513284 := by rfl
theorem gammaNumHi_def : gammaNumHi =
    1440420090412556479017551499587863802458604142684056081645441729566513285 := by rfl
theorem gammaDen_pos : 0 < gammaDen := by rw [gammaDen_def]; positivity
private lemma logPhiNum80_pos : 0 < logPhiNumLo80 ∧ 0 < logPhiNumHi80 := by decide
private lemma gamma_rat_bounds :
    (gammaNumLo : ℝ) / gammaDen < gamma ∧ gamma < (gammaNumHi : ℝ) / gammaDen := by
  rw [gamma_def]; have hS : (0 : ℝ) < scale80 := Nat.cast_pos.mpr scale80_pos
  have hp : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have h1 := (div_lt_iff₀ hS).mp log2_80_bounds.1; have h2 := (lt_div_iff₀ hS).mp log2_80_bounds.2
  have h3 := (div_lt_iff₀ hS).mp logPhi_80_bounds.1
  have h4 := (lt_div_iff₀ hS).mp logPhi_80_bounds.2
  have hL : (0 : ℝ) < logPhiNumLo80 := Nat.cast_pos.mpr logPhiNum80_pos.1
  have hH : (0 : ℝ) < logPhiNumHi80 := Nat.cast_pos.mpr logPhiNum80_pos.2
  refine ⟨(nat_div_le_rat_div gammaDen_pos logPhiNum80_pos.2 (a := log2NumLo80)
      (by decide)).trans_lt ((div_lt_div_iff₀ hH hp).mpr (lt_of_mul_lt_mul_right
        (by nlinarith [(Nat.cast_nonneg log2NumLo80 : (0 : ℝ) ≤ _)]) hS.le)),
    ((div_lt_div_iff₀ hp hL).mpr (lt_of_mul_lt_mul_right (by nlinarith) hS.le)).trans_le
      (rat_div_le_nat_ceil_div gammaDen_pos logPhiNum80_pos.1 (a := log2NumHi80) (by decide))⟩
theorem gamma_gt_rat : (gammaNumLo : ℝ) / gammaDen < gamma := gamma_rat_bounds.1
theorem gamma_lt_rat : gamma < (gammaNumHi : ℝ) / gammaDen := gamma_rat_bounds.2
theorem gamma_width_lt :
    (gammaNumHi : ℚ) / gammaDen - (gammaNumLo : ℚ) / gammaDen < 1 / 10 ^ 70 := by
  rw [gammaNumHi_def, gammaNumLo_def, gammaDen_def]; norm_num

/-- The first 68 partial quotients `[a_0, …, a_{67}]` of the regular continued fraction of `γ`. -/
def gammaCFPrefix : List ℕ :=
  [1, 2, 3, 1, 2, 3, 2, 4, 2, 1, 2, 11, 2, 1, 11, 1, 1, 134, 2, 2, 2, 1, 4, 1, 1, 3, 1, 7, 1, 13,
   1, 3, 5, 1, 1, 1, 8, 1, 3, 4, 1, 1, 1, 3, 4, 1, 3, 1, 4, 1, 4, 1, 3, 40, 1, 1, 5, 4, 3, 3, 1,
   3, 1, 2, 6, 1, 1, 2]
theorem gammaCFPrefix_def : gammaCFPrefix =
    [1, 2, 3, 1, 2, 3, 2, 4, 2, 1, 2, 11, 2, 1, 11, 1, 1, 134, 2, 2, 2, 1, 4, 1, 1, 3, 1, 7, 1,
     13, 1, 3, 5, 1, 1, 1, 8, 1, 3, 4, 1, 1, 1, 3, 4, 1, 3, 1, 4, 1, 4, 1, 3, 40, 1, 1, 5, 4, 3,
     3, 1, 3, 1, 2, 6, 1, 1, 2] := by rfl
theorem gammaCFPrefix_length : gammaCFPrefix.length = 68 := by decide
theorem checkCFPrefix_gamma :
    Dynamics.checkCFPrefix gammaNumLo gammaDen gammaNumHi gammaDen gammaCFPrefix = true := by
  decide
theorem convergent_den_gamma_eq (k : ℕ) :
    ((gamma.convergent k).den : ℕ) = Dynamics.convDen gamma k :=
  Dynamics.den_convergent_eq_convDen irrational_gamma k
private lemma convDen_gamma_of_cfDen {k q : ℕ} (hk : k < gammaCFPrefix.length)
    (hq : Dynamics.cfDenOfList gammaCFPrefix k = q) : Dynamics.convDen gamma k = q := by
  rw [Dynamics.convDen_eq_cfDenOfList_of_checkCFPrefix checkCFPrefix_gamma
    gammaDen_pos gammaDen_pos gamma_gt_rat gamma_lt_rat hk, hq]
theorem convDen_gamma_9_eq : Dynamics.convDen gamma 9 = 2761 :=
  convDen_gamma_of_cfDen (by decide) (by decide)
theorem convDen_gamma_35_eq : Dynamics.convDen gamma 35 = 6298851569562081 :=
  convDen_gamma_of_cfDen (by decide) (by decide)
theorem convDen_gamma_36_eq : Dynamics.convDen gamma 36 = 54471843954966727 :=
  convDen_gamma_of_cfDen (by decide) (by decide)
theorem convDen_gamma_41_eq : Dynamics.convDen gamma 41 = 2252596765806035975 :=
  convDen_gamma_of_cfDen (by decide) (by decide)
theorem convDen_gamma_67_eq : Dynamics.convDen gamma 67 = 506642617699397667695263997821 :=
  convDen_gamma_of_cfDen (by decide) (by decide)
theorem sup_cfPartQuotNat_gamma_36_eq :
    (Finset.range 37).sup (Dynamics.cfPartQuotNat gamma) = 134 := by
  rw [Dynamics.sup_cfPartQuotNat_eq_of_checkCFPrefix checkCFPrefix_gamma
    gammaDen_pos gammaDen_pos gamma_gt_rat gamma_lt_rat (by decide)]; decide

/-! ### Inhomogeneous Constants `mu1`, `phiT`, `muT` -/

/-- The inhomogeneous constant `μ₁ = log(√5) / log φ = (log 5 / 2) / log φ`. -/
noncomputable def mu1 : ℝ := (Real.log 5 / 2) / Real.log Real.goldenRatio
theorem mu1_def : mu1 = (Real.log 5 / 2) / Real.log Real.goldenRatio := by rfl
theorem mu1_eq_log_sqrt_five : mu1 = Real.log (Real.sqrt 5) / Real.log Real.goldenRatio := by
  rw [mu1_def, Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]; ring
/-- The auxiliary parameter `φ(t) = √5 / (1 + φ ^ (-t))`. -/
noncomputable def phiT (t : ℕ) : ℝ := Real.sqrt 5 / (1 + Real.goldenRatio ^ (-(t : ℤ)))
theorem phiT_def : phiT = fun t : ℕ ↦ Real.sqrt 5 / (1 + Real.goldenRatio ^ (-(t : ℤ))) := by rfl
theorem phiT_apply (t : ℕ) : phiT t = Real.sqrt 5 / (1 + Real.goldenRatio ^ (-(t : ℤ))) := by rfl
/-- The inhomogeneous parameter `μ_t = log(φ(t)) / log φ`. -/
noncomputable def muT (t : ℕ) : ℝ := Real.log (phiT t) / Real.log Real.goldenRatio
theorem muT_def : muT = fun t : ℕ ↦ Real.log (phiT t) / Real.log Real.goldenRatio := by rfl
theorem muT_apply (t : ℕ) : muT t = Real.log (phiT t) / Real.log Real.goldenRatio := by rfl
theorem muT_two : muT 2 = 1 := by
  rw [muT_apply, phiT_apply]; have hne := Real.goldenRatio_ne_zero
  have hinv : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := mul_left_cancel₀ hne
    (by rw [mul_inv_cancel₀ hne, mul_sub, mul_one, ← sq, Real.goldenRatio_sq]; ring)
  rw [show Real.sqrt 5 / (1 + Real.goldenRatio ^ (-((2 : ℕ) : ℤ))) = Real.goldenRatio by
      rw [zpow_neg, zpow_natCast, div_eq_iff (by positivity),
        show Real.sqrt 5 = 2 * Real.goldenRatio - 1 by rw [Real.goldenRatio]; ring,
        mul_add, mul_one, sq, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, hinv]; ring,
    div_self (ne_of_gt (Real.log_pos Real.one_lt_goldenRatio))]
theorem muT_six : muT 6 = 3 - gamma := by
  rw [muT_apply, phiT_apply, gamma_def]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hphi3 : Real.goldenRatio ^ 3 = 2 + Real.sqrt 5 := by
    rw [Real.goldenRatio]; ring_nf
    rw [show Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 by ring, h5]; ring
  have hphi6 : Real.goldenRatio ^ 6 = 9 + 4 * Real.sqrt 5 := by
    rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hphi3]; ring_nf; rw [h5]; ring
  have hinv : (9 + 4 * Real.sqrt 5)⁻¹ = 9 - 4 * Real.sqrt 5 :=
    inv_eq_of_mul_eq_one_right (by nlinarith)
  rw [show Real.sqrt 5 / (1 + Real.goldenRatio ^ (-((6 : ℕ) : ℤ))) = Real.goldenRatio ^ 3 / 2 by
      rw [zpow_neg, zpow_natCast, hphi6, hphi3, div_eq_iff (by positivity), hinv]; nlinarith,
    Real.log_div (by positivity) (by norm_num), Real.log_pow]
  push_cast; field_simp [(ne_of_gt (Real.log_pos Real.one_lt_goldenRatio))]

/-! ### Dujella–Pethő Interval Certificates -/

private def natAbsDiff (a b : ℕ) : ℕ := if a ≤ b then b - a else a - b
private lemma natAbsDiff_cast (a b : ℕ) : (natAbsDiff a b : ℝ) = |(a : ℝ) - b| := by
  rw [natAbsDiff]; split_ifs with h
  · rw [Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h)), neg_sub]
  · rw [Nat.cast_sub (by omega), abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega)))]
private lemma abs_sub_int_le_distInt_of_le_half {y : ℝ} {m : ℤ} (hm : |y - m| ≤ 1 / 2) :
    |y - m| ≤ Real.distInt y := by
  rw [Real.distInt_def]; by_cases hkm : round y = m
  · rw [hkm]
  · have h1 : (1 : ℝ) ≤ |(round y : ℝ) - m| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hkm)
    have h2 := abs_sub_le (round y : ℝ) y m; rw [abs_sub_comm (round y : ℝ) y] at h2; linarith
private lemma distInt_le_of_nat_interval {q S lo hi : ℕ} {x : ℝ} (hS : 0 < S)
    (hlo : (lo : ℝ) / S ≤ x) (hhi : x ≤ (hi : ℝ) / S) (m : ℕ) :
    Real.distInt ((q : ℝ) * x) ≤
      ((max (natAbsDiff (q * lo) (m * S)) (natAbsDiff (q * hi) (m * S)) : ℕ) : ℝ) / S := by
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hb : ∀ u : ℕ, |((u : ℕ) : ℝ) / S - m| = (natAbsDiff u (m * S) : ℝ) / S := fun u ↦ by
    rw [← mul_div_cancel_right₀ (m : ℝ) hS_pos.ne', ← sub_div, abs_div, abs_of_pos hS_pos,
      ← Nat.cast_mul, ← natAbsDiff_cast]
  have hd1 := abs_le.mp ((hb (q * lo)).trans_le (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (le_max_left _ (natAbsDiff (q * hi) (m * S)))) hS_pos.le))
  have hd2 := abs_le.mp ((hb (q * hi)).trans_le (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (le_max_right (natAbsDiff (q * lo) (m * S)) _)) hS_pos.le))
  have hql : ((q * lo : ℕ) : ℝ) / S ≤ q * x := by push_cast; rw [mul_div_assoc]; gcongr
  have hqh : (q : ℝ) * x ≤ ((q * hi : ℕ) : ℝ) / S := by push_cast; rw [mul_div_assoc]; gcongr
  exact (Real.distInt_le_abs_sub_int ((q : ℝ) * x) m).trans
    (by rw [Int.cast_natCast]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
private lemma le_distInt_of_nat_interval {q S lo hi : ℕ} {x : ℝ} (hS : 0 < S)
    (hlo : (lo : ℝ) / S ≤ x) (hhi : x ≤ (hi : ℝ) / S) (m : ℕ)
    (h1 : 2 * natAbsDiff (q * lo) (m * S) ≤ S) (h2 : 2 * natAbsDiff (q * hi) (m * S) ≤ S)
    (hside : m * S ≤ q * lo ∨ q * hi ≤ m * S) :
    (min (natAbsDiff (q * lo) (m * S)) (natAbsDiff (q * hi) (m * S)) : ℝ) / S ≤
      Real.distInt ((q : ℝ) * x) := by
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hm_c : ((m : ℤ) : ℝ) = ((m * S : ℕ) : ℝ) / S := by push_cast; field_simp [hS_pos.ne']
  have hb : ∀ u : ℕ, 2 * natAbsDiff u (m * S) ≤ S → |((u : ℕ) : ℝ) / S - (m : ℤ)| ≤ 1 / 2 :=
    fun u hu ↦ by
      rw [hm_c, ← sub_div, abs_div, abs_of_pos hS_pos, ← natAbsDiff_cast,
        div_le_div_iff₀ hS_pos (by norm_num : (0 : ℝ) < 2), one_mul, mul_comm]; exact_mod_cast hu
  have hd1 := abs_le.mp (hb (q * lo) h1); have hd2 := abs_le.mp (hb (q * hi) h2)
  have hql : ((q * lo : ℕ) : ℝ) / S ≤ q * x := by push_cast; rw [mul_div_assoc]; gcongr
  have hqh : (q : ℝ) * x ≤ ((q * hi : ℕ) : ℝ) / S := by push_cast; rw [mul_div_assoc]; gcongr
  refine le_trans ?_ (abs_sub_int_le_distInt_of_le_half
    (abs_le.mpr ⟨by linarith, by linarith⟩ : |(q : ℝ) * x - (m : ℤ)| ≤ 1 / 2))
  rw [div_le_iff₀ hS_pos, ← abs_of_pos hS_pos, ← abs_mul, sub_mul, hm_c,
    div_mul_cancel₀ _ hS_pos.ne']
  have hql' := (div_le_iff₀ hS_pos).mp hql; have hqh' := (le_div_iff₀ hS_pos).mp hqh
  rcases hside with hL | hR
  · refine (min_le_left _ _).trans ?_
    rw [natAbsDiff_cast, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hL))]
    linarith [le_abs_self ((q : ℝ) * x * S - ((m * S : ℕ) : ℝ))]
  · refine (min_le_right _ _).trans ?_
    rw [natAbsDiff_cast, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hR)),
      abs_sub_comm]; linarith [le_abs_self (((m * S : ℕ) : ℝ) - (q : ℝ) * x * S)]
private def distGammaMax (q G gLo gHi : ℕ) : ℕ :=
  let m := (q * (gLo + gHi) + G) / (2 * G)
  max (natAbsDiff (q * gLo) (m * G)) (natAbsDiff (q * gHi) (m * G))
private lemma le_ceil_mul_gammaDen {M q S mDgHi : ℕ}
    (hmDg : mDgHi = (M * distGammaMax q gammaDen gammaNumLo gammaNumHi * S + (gammaDen - 1)) /
      gammaDen) : M * distGammaMax q gammaDen gammaNumLo gammaNumHi * S ≤ mDgHi * gammaDen := by
  subst hmDg; exact le_nat_ceil_mul _ _ gammaDen_pos
private def dpEpsNum (q Smu muLo muHi mDgHi : ℕ) : ℕ :=
  let m := (q * (muLo + muHi) + Smu) / (2 * Smu)
  min (natAbsDiff (q * muLo) (m * Smu)) (natAbsDiff (q * muHi) (m * Smu)) - mDgHi
private def checkDPDist (q Smu muLo muHi mDgHi : ℕ) : Bool :=
  let m := (q * (muLo + muHi) + Smu) / (2 * Smu)
  let d1 := natAbsDiff (q * muLo) (m * Smu); let d2 := natAbsDiff (q * muHi) (m * Smu)
  2 * d1 ≤ Smu && 2 * d2 ≤ Smu && (m * Smu ≤ q * muLo || q * muHi ≤ m * Smu) && mDgHi < min d1 d2
private lemma dp_X_lt {q M Smu muLo muHi mDgHi num den : ℕ} {μ A : ℝ}
    (hq : 1 ≤ q) (hS : 0 < Smu) (hden : 0 < den) (hlo : (muLo : ℝ) / Smu ≤ μ)
    (hhi : μ ≤ (muHi : ℝ) / Smu) (hA_pos : 0 < A) (hA_lt : A < (num : ℝ) / den)
    (hmDg : M * distGammaMax q gammaDen gammaNumLo gammaNumHi * Smu ≤ mDgHi * gammaDen)
    (hchk : checkDPDist q Smu muLo muHi mDgHi = true) :
    let ε := Real.distInt ((q : ℝ) * μ) - M * Real.distInt ((q : ℝ) * gamma)
    0 < ε ∧ A * q / ε < (num : ℝ) * q * Smu / ((den : ℝ) * dpEpsNum q Smu muLo muHi mDgHi) := by
  dsimp only [checkDPDist] at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨h1, h2⟩, hside⟩, hlt⟩
  have hS_pos : (0 : ℝ) < Smu := Nat.cast_pos.mpr hS
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hmu := le_distInt_of_nat_interval hS hlo hhi _ h1 h2 hside
  have hM : (M : ℝ) * Real.distInt ((q : ℝ) * gamma) ≤ (mDgHi : ℝ) / Smu :=
    (mul_le_mul_of_nonneg_left (distInt_le_of_nat_interval (q := q) gammaDen_pos gamma_gt_rat.le
      gamma_lt_rat.le ((q * (gammaNumLo + gammaNumHi) + gammaDen) / (2 * gammaDen)))
      (Nat.cast_nonneg M)).trans (by
        rw [mul_div_assoc', div_le_div_iff₀ (Nat.cast_pos.mpr gammaDen_pos) hS_pos]
        exact_mod_cast hmDg)
  have heps_n : (0 : ℝ) < dpEpsNum q Smu muLo muHi mDgHi := by
    dsimp only [dpEpsNum]; rw [Nat.cast_sub hlt.le]; exact sub_pos.mpr (Nat.cast_lt.mpr hlt)
  have heps_lo : (dpEpsNum q Smu muLo muHi mDgHi : ℝ) / Smu ≤
      Real.distInt ((q : ℝ) * μ) - M * Real.distInt ((q : ℝ) * gamma) := by
    dsimp only [dpEpsNum]; rw [Nat.cast_sub hlt.le, sub_div]; push_cast; linarith
  have heps := div_pos heps_n hS_pos
  refine ⟨heps.trans_le heps_lo, ?_⟩
  calc A * q / _ ≤ A * q / ((dpEpsNum q Smu muLo muHi mDgHi : ℝ) / Smu) :=
        div_le_div_of_nonneg_left (mul_pos hA_pos hq_pos).le heps heps_lo
    _ < ((num : ℝ) / den * q) / ((dpEpsNum q Smu muLo muHi mDgHi : ℝ) / Smu) :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hA_lt hq_pos) heps
    _ = _ := by field_simp [hS_pos.ne', (Nat.cast_pos.mpr hden).ne', heps_n.ne']
private lemma dujella_petho_phi_cert {q M Smu muLo muHi mDgHi N fN lN : ℕ} {μ : ℝ}
    (hq : 1 ≤ q) (hS : 0 < Smu) (hf : Nat.fib N = fN) (hl : Nat.lucas N = lN)
    (hlo : (muLo : ℝ) / Smu ≤ μ) (hhi : μ ≤ (muHi : ℝ) / Smu)
    (hmDg : M * distGammaMax q gammaDen gammaNumLo gammaNumHi * Smu ≤ mDgHi * gammaDen)
    (hchk : checkDPDist q Smu muLo muHi mDgHi = true)
    (hpow : 2 * 3 * s5NumHi80 * q * Smu * scale80 <
      logPhiNumLo80 * dpEpsNum q Smu muLo muHi mDgHi * (lN * scale80 + fN * s5NumLo80)) :
    0 < Real.distInt ((q : ℝ) * μ) - M * Real.distInt ((q : ℝ) * gamma) ∧
      Real.log ((3 * Real.sqrt 5 / Real.log Real.goldenRatio) * q /
          (Real.distInt ((q : ℝ) * μ) - M * Real.distInt ((q : ℝ) * gamma))) /
        Real.log Real.goldenRatio < N := by
  have hlp : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hS80 : (0 : ℝ) < scale80 := Nat.cast_pos.mpr scale80_pos
  have hlphi : (0 : ℝ) < logPhiNumLo80 := Nat.cast_pos.mpr logPhiNum80_pos.1
  have hA_lt : 3 * Real.sqrt 5 / Real.log Real.goldenRatio <
      ((3 * s5NumHi80 : ℕ) : ℝ) / logPhiNumLo80 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, div_lt_div_iff₀ hlp hlphi]
    nlinarith [(lt_div_iff₀ hS80).mp sqrt5_80_bounds.2,
      (div_lt_iff₀ hS80).mp logPhi_80_bounds.1, show 0 < 3 * Real.sqrt 5 * scale80 by positivity]
  obtain ⟨hε, hX⟩ := dp_X_lt hq hS logPhiNum80_pos.1 hlo hhi (by positivity) hA_lt hmDg hchk
  have hphi_pow : ((lN * scale80 + fN * s5NumLo80 : ℕ) : ℝ) / (2 * scale80) ≤
      Real.goldenRatio ^ N := by
    have h2m := two_mul_goldenRatio_pow_eq_lucas_add_fib_sqrt_five N; rw [hf, hl] at h2m
    rw [div_le_iff₀ (by positivity)]; push_cast
    nlinarith [(div_lt_iff₀ hS80).mp sqrt5_80_bounds.1, (Nat.cast_nonneg fN : (0 : ℝ) ≤ fN)]
  have heps : 0 < dpEpsNum q Smu muLo muHi mDgHi := by
    by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hpow
  have hrat : ((3 * s5NumHi80 : ℕ) : ℝ) * q * Smu /
        ((logPhiNumLo80 : ℝ) * dpEpsNum q Smu muLo muHi mDgHi) <
      ((lN * scale80 + fN * s5NumLo80 : ℕ) : ℝ) / (2 * scale80) := by
    rw [div_lt_div_iff₀ (mul_pos hlphi (Nat.cast_pos.mpr heps)) (by positivity)]
    have hpow' : ((2 * 3 * s5NumHi80 * q * Smu * scale80 : ℕ) : ℝ) < ((logPhiNumLo80 *
      dpEpsNum q Smu muLo muHi mDgHi * (lN * scale80 + fN * s5NumLo80) : ℕ) : ℝ) := by
      exact_mod_cast hpow
    push_cast at hpow' ⊢; linarith
  have hlog := Real.log_lt_log (by positivity) ((hX.trans hrat).trans_le hphi_pow)
  rw [Real.log_pow] at hlog; exact ⟨hε, (div_lt_iff₀ hlp).mpr hlog⟩
private lemma dujella_petho_sqrt2_cert {q M Smu muLo muHi mDgHi Sphi lpLo N : ℕ} {μ : ℝ}
    (hq : 1 ≤ q) (hS : 0 < Smu) (hSphi : 0 < Sphi) (hlpLo : 0 < lpLo)
    (hlo : (muLo : ℝ) / Smu ≤ μ) (hhi : μ ≤ (muHi : ℝ) / Smu)
    (hphi_lo : (lpLo : ℝ) / Sphi < Real.log Real.goldenRatio)
    (hmDg : M * distGammaMax q gammaDen gammaNumLo gammaNumHi * Smu ≤ mDgHi * gammaDen)
    (hchk : checkDPDist q Smu muLo muHi mDgHi = true)
    (hpow : (4 * q * Smu * Sphi) ^ 2 < 2 ^ N * (lpLo * dpEpsNum q Smu muLo muHi mDgHi) ^ 2) :
    0 < Real.distInt ((q : ℝ) * μ) - M * Real.distInt ((q : ℝ) * gamma) ∧
      Real.log ((4 / Real.log Real.goldenRatio) * q /
          (Real.distInt ((q : ℝ) * μ) - M * Real.distInt ((q : ℝ) * gamma))) /
        Real.log (Real.sqrt 2) < N := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlp : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hA_lt : 4 / Real.log Real.goldenRatio < ((4 * Sphi : ℕ) : ℝ) / lpLo := by
    rw [Nat.cast_mul, Nat.cast_ofNat, div_lt_div_iff₀ hlp (Nat.cast_pos.mpr hlpLo)]
    linarith [(div_lt_iff₀ (Nat.cast_pos.mpr hSphi)).mp hphi_lo]
  obtain ⟨hε, hX⟩ := dp_X_lt hq hS hlpLo hlo hhi (by positivity) hA_lt hmDg hchk
  have hX_pos : 0 < (4 / Real.log Real.goldenRatio) * q /
      (Real.distInt ((q : ℝ) * μ) - M * Real.distInt ((q : ℝ) * gamma)) := by positivity
  have heps : 0 < dpEpsNum q Smu muLo muHi mDgHi := by
    by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hpow
  have h2 : (((4 * Sphi : ℕ) : ℝ) * q * Smu /
        ((lpLo : ℝ) * dpEpsNum q Smu muLo muHi mDgHi)) ^ 2 < (2 : ℝ) ^ N := by
    rw [div_pow, div_lt_iff₀
      (pow_pos (mul_pos (Nat.cast_pos.mpr hlpLo) (Nat.cast_pos.mpr heps)) 2)]
    have h0 : (((4 * q * Smu * Sphi) ^ 2 : ℕ) : ℝ) <
        ((2 ^ N * (lpLo * dpEpsNum q Smu muLo muHi mDgHi) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hpow
    rw [show ((4 * Sphi : ℕ) : ℝ) * q * Smu = 4 * q * Smu * Sphi by push_cast; ring]
    push_cast at h0; exact h0
  have hlog := Real.log_lt_log (pow_pos hX_pos 2)
    ((pow_lt_pow_left₀ hX hX_pos.le (by norm_num : 2 ≠ 0)).trans h2)
  rw [Real.log_pow, Real.log_pow, show Real.log (Real.sqrt 2) = Real.log 2 / 2 by
    rw [Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]; ring, div_div_eq_mul_div,
    div_lt_iff₀ hl2] at *; push_cast at hlog; exact ⟨hε, by linarith⟩
private def scale40 : ℕ := 10 ^ 40
private lemma scale40_pos : 0 < scale40 := by rw [scale40]; positivity
private def mu1NumLo40 : ℕ := 16722759381845547461703191263944365539284
private def mu1NumHi40 : ℕ := 16722759381845547461703191263944365539285
private lemma mu1_scale40_bounds :
    (mu1NumLo40 : ℝ) / scale40 ≤ mu1 ∧ mu1 ≤ (mu1NumHi40 : ℝ) / scale40 := by
  rw [mu1_def, show (Real.log 5 / 2) / Real.log Real.goldenRatio =
    Real.log 5 / (2 * Real.log Real.goldenRatio) by ring]
  exact rat_div_le_interval scale80_pos scale40_pos
    (mul_pos (by norm_num) (Real.log_pos Real.one_lt_goldenRatio))
    (Nat.mul_pos (by norm_num) logPhiNum80_pos.1) (Nat.mul_pos (by norm_num) logPhiNum80_pos.2)
    (bLo := 2 * logPhiNumLo80) (bHi := 2 * logPhiNumHi80)
    log5_80_bounds.1.le log5_80_bounds.2.le
    (by push_cast; rw [mul_div_assoc]; linarith [logPhi_80_bounds.1])
    (by push_cast; rw [mul_div_assoc]; linarith [logPhi_80_bounds.2]) (by decide) (by decide)
private lemma mu1_dp_phi_cert {k q M mDgHi N fN lN : ℕ}
    (hk : Dynamics.convDen gamma k = q) (hq : 1 ≤ q)
    (hfl : fibLucasLoop N 0 1 2 1 = (fN, lN))
    (hmDg : mDgHi = (M * distGammaMax q gammaDen gammaNumLo gammaNumHi * scale40 +
      (gammaDen - 1)) / gammaDen)
    (hchk : checkDPDist q scale40 mu1NumLo40 mu1NumHi40 mDgHi = true)
    (hpow : 2 * 3 * s5NumHi80 * q * scale40 * scale80 <
      logPhiNumLo80 * dpEpsNum q scale40 mu1NumLo40 mu1NumHi40 mDgHi *
        (lN * scale80 + fN * s5NumLo80)) :
    0 < Real.distInt (((gamma.convergent k).den : ℝ) * mu1) -
          (M : ℝ) * Real.distInt (((gamma.convergent k).den : ℝ) * gamma) ∧
      Real.log ((3 * Real.sqrt 5 / Real.log Real.goldenRatio) * ((gamma.convergent k).den : ℝ) /
          (Real.distInt (((gamma.convergent k).den : ℝ) * mu1) -
            (M : ℝ) * Real.distInt (((gamma.convergent k).den : ℝ) * gamma))) /
        Real.log Real.goldenRatio < N := by
  obtain ⟨hf, hl⟩ := fib_lucas_of_loop hfl; rw [convergent_den_gamma_eq k, hk]
  exact dujella_petho_phi_cert hq scale40_pos hf hl mu1_scale40_bounds.1 mu1_scale40_bounds.2
    (le_ceil_mul_gammaDen hmDg) hchk hpow

/-- Step 1 Dujella–Pethő certificate at `q_{67}` with `M = 4.5 × 10^{28}` (`< 158`). -/
theorem step1_dp_bound :
    0 < Real.distInt (((gamma.convergent 67).den : ℝ) * mu1) -
          (4.5e28 : ℝ) * Real.distInt (((gamma.convergent 67).den : ℝ) * gamma) ∧
      Real.log ((3 * Real.sqrt 5 / Real.log Real.goldenRatio) * ((gamma.convergent 67).den : ℝ) /
          (Real.distInt (((gamma.convergent 67).den : ℝ) * mu1) -
            (4.5e28 : ℝ) * Real.distInt (((gamma.convergent 67).den : ℝ) * gamma))) /
        Real.log Real.goldenRatio < 158 := by
  rw [show (4.5e28 : ℝ) = ((45 * 10 ^ 27 : ℕ) : ℝ) by norm_num]
  exact mu1_dp_phi_cert (mDgHi := 31189339272035309968388689563977305401)
    (fN := 468340976726457153752543329995929) (lN := 1047242260609005124742719414204203)
    convDen_gamma_67_eq (by decide) (by decide) (by decide) (by decide) (by decide)
/-- Step 1b Dujella–Pethő certificate at `q_9 = 2761` with `M = 362` (`< 27`). -/
theorem step1b_dp_bound :
    0 < Real.distInt (((gamma.convergent 9).den : ℝ) * mu1) -
          (362 : ℝ) * Real.distInt (((gamma.convergent 9).den : ℝ) * gamma) ∧
      Real.log ((3 * Real.sqrt 5 / Real.log Real.goldenRatio) * ((gamma.convergent 9).den : ℝ) /
          (Real.distInt (((gamma.convergent 9).den : ℝ) * mu1) -
            (362 : ℝ) * Real.distInt (((gamma.convergent 9).den : ℝ) * gamma))) /
        Real.log Real.goldenRatio < 27 := by
  rw [show (362 : ℝ) = ((362 : ℕ) : ℝ) by norm_num]
  exact mu1_dp_phi_cert (mDgHi := 471942772252385795920889227109910694143)
    (fN := 196418) (lN := 439204)
    convDen_gamma_9_eq (by decide) (by decide) (by decide) (by decide) (by decide)
/-- Single-Fibonacci Dujella–Pethő certificate at `q_{41}` with `M = 3 × 10^{14}` (`< 131`). -/
theorem single_fib_dp_bound :
    0 < Real.distInt (((gamma.convergent 41).den : ℝ) * mu1) -
          (3e14 : ℝ) * Real.distInt (((gamma.convergent 41).den : ℝ) * gamma) ∧
      Real.log ((4 / Real.log Real.goldenRatio) * ((gamma.convergent 41).den : ℝ) /
          (Real.distInt (((gamma.convergent 41).den : ℝ) * mu1) -
            (3e14 : ℝ) * Real.distInt (((gamma.convergent 41).den : ℝ) * gamma))) /
        Real.log (Real.sqrt 2) < 131 := by
  rw [convergent_den_gamma_eq 41, convDen_gamma_41_eq,
    show (3e14 : ℝ) = ((3 * 10 ^ 14 : ℕ) : ℝ) by norm_num]
  exact dujella_petho_sqrt2_cert (mDgHi := 714400090777105398358559466776112287)
    (by decide) scale40_pos scale80_pos logPhiNum80_pos.1 mu1_scale40_bounds.1
    mu1_scale40_bounds.2 logPhi_80_bounds.1 (le_ceil_mul_gammaDen (by decide))
    (by decide) (by decide)

/-! ### Step 2 Batch Certificate (`1 ≤ t ≤ 158`, `t ≠ 2, 6`) -/

private def scale30 : ℕ := 1000000000000000000000000000000
private def pow2_141 : ℕ := 2787593149816327892691964784081045188247552
private def s5Lo30 : ℕ := 2236067977499789696409173668731
private def s5Hi30 : ℕ := 2236067977499789696409173668732
private def log5Lo30 : ℕ := 1609437912434100374600759333226
private def log5Hi30 : ℕ := 1609437912434100374600759333227
private def logPhiLo30 : ℕ := 481211825059603447497758913424
private def logPhiHi30 : ℕ := 481211825059603447497758913425
private def q41Val : ℕ := 2252596765806035975
private def m2Val : ℕ := 13 * 10 ^ 15
private def m2DgHi30 : ℕ := 3095733726700790059553757690
private lemma scale30_pos : 0 < scale30 := by decide
private lemma scale30_checks :
    scale30 = 10 ^ 30 ∧ pow2_141 = 2 ^ 141 ∧
      s5Lo30 * s5Lo30 < 5 * scale30 * scale30 ∧ 5 * scale30 * scale30 < s5Hi30 * s5Hi30 ∧
      0 < logPhiLo30 ∧ 0 < logPhiHi30 ∧
      log5Lo30 = log5NumLo80 / 10 ^ 50 ∧ log5Hi30 = log5NumHi80 / 10 ^ 50 + 1 ∧
      logPhiLo30 = logPhiNumLo80 / 10 ^ 50 ∧ logPhiHi30 = logPhiNumHi80 / 10 ^ 50 + 1 ∧
      m2DgHi30 = (m2Val * distGammaMax q41Val gammaDen gammaNumLo gammaNumHi * scale30 +
        (gammaDen - 1)) / gammaDen := by decide
private lemma scale30_of_scale80 {x : ℝ} {xLo80 xHi80 xLo30 xHi30 : ℕ}
    (hx1 : (xLo80 : ℝ) / scale80 < x) (hx2 : x < (xHi80 : ℝ) / scale80)
    (hlo : xLo30 = xLo80 / 10 ^ 50) (hhi : xHi30 = xHi80 / 10 ^ 50 + 1) :
    (xLo30 : ℝ) / scale30 < x ∧ x < (xHi30 : ℝ) / scale30 := by
  have hS30 : (0 : ℝ) < scale30 := Nat.cast_pos.mpr scale30_pos
  have h50 : (0 : ℝ) < ((10 ^ 50 : ℕ) : ℝ) := by positivity
  have hpow : (scale80 : ℝ) = scale30 * (10 ^ 50 : ℕ) := by
    rw [scale80, scale30_checks.1]; push_cast; ring
  have h1 : (xLo30 : ℝ) * (10 ^ 50 : ℕ) ≤ xLo80 := by
    rw [hlo]; exact_mod_cast Nat.div_mul_le_self _ _
  have h2 : (xHi80 : ℝ) < xHi30 * (10 ^ 50 : ℕ) := by
    rw [hhi]
    exact_mod_cast (by rw [Nat.add_mul, one_mul]; exact Nat.lt_div_mul_add (by norm_num))
  rw [hpow] at hx1 hx2
  exact ⟨((div_le_div_iff₀ hS30 (mul_pos hS30 h50)).mpr (by nlinarith)).trans_lt hx1,
    hx2.trans ((div_lt_div_iff₀ (mul_pos hS30 h50) hS30).mpr (by nlinarith))⟩
private def step2N (t : ℕ) : ℕ :=
  if t ≤ 5 then 22 else if t ≤ 15 then 10 else if t ≤ 45 then 4 else 2
private def step2LogLo (t f l : ℕ) : ℕ :=
  (logDivScaled scale30 (l * scale30 + f * s5Hi30 + scale30) (step2N t) scale30).1
private def step2LogHi (t f l : ℕ) : ℕ :=
  (logDivScaled scale30 (l * scale30 + f * s5Lo30 + scale30) (step2N t) scale30).2
private def checkStep2One (t f l : ℕ) : Bool :=
  if t == 2 || t == 6 then true
  else
    let bLo := step2LogLo t f l; let bHi := step2LogHi t f l
    let muLo := (scale30 * (log5Lo30 / 2 - bHi)) / logPhiHi30
    let muHi := (scale30 * ((log5Hi30 + 1) / 2 - bLo) + (logPhiLo30 - 1)) / logPhiLo30
    bHi ≤ log5Lo30 / 2 && bLo ≤ (log5Hi30 + 1) / 2 &&
      checkDPDist q41Val scale30 muLo muHi m2DgHi30
      && (4 * q41Val * scale30 * scale30) ^ 2 <
        pow2_141 * (logPhiLo30 * dpEpsNum q41Val scale30 muLo muHi m2DgHi30) ^ 2
private def checkStep2Loop : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | rem + 1, t, fCurr, fNext, lCurr, lNext =>
      checkStep2One t fCurr lCurr &&
        checkStep2Loop rem (t + 1) fNext (fCurr + fNext) lNext (lCurr + lNext)
private lemma checkStep2Loop_sound :
    ∀ (rem t fCurr fNext lCurr lNext : ℕ), checkStep2Loop rem t fCurr fNext lCurr lNext = true →
      fCurr = Nat.fib t → fNext = Nat.fib (t + 1) →
      lCurr = Nat.lucas t → lNext = Nat.lucas (t + 1) →
      ∀ k : ℕ, t ≤ k → k < t + rem → checkStep2One k (Nat.fib k) (Nat.lucas k) = true := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ _ _ _ _ k h1 h2; omega
  | succ rem ih =>
    intro t fCurr fNext lCurr lNext hloop hf0 hf1 hl0 hl1 k htk hkt
    dsimp only [checkStep2Loop] at hloop; rw [Bool.and_eq_true] at hloop
    rcases eq_or_lt_of_le htk with rfl | hgt
    · exact hf0 ▸ hl0 ▸ hloop.1
    · exact ih (t + 1) fNext (fCurr + fNext) lNext (lCurr + lNext) hloop.2
        hf1 (by rw [hf0, hf1, Nat.fib_add_two]) hl1 (by rw [hl0, hl1, Nat.lucas_add_two])
        k (by omega) (by omega)
private lemma checkStep2Loop_1 : checkStep2Loop 79 1 1 1 1 3 = true := by decide
private lemma checkStep2Loop_2 : checkStep2Loop 79 80 23416728348467685 37889062373143906
    52361396397820127 84722519070079276 = true := by decide
private lemma step2LogLo_eq (t f l : ℕ) : step2LogLo t f l =
    (logDivScaled scale30 (l * scale30 + f * s5Hi30 + scale30) (step2N t) scale30).1 := rfl
private lemma step2LogHi_eq (t f l : ℕ) : step2LogHi t f l =
    (logDivScaled scale30 (l * scale30 + f * s5Lo30 + scale30) (step2N t) scale30).2 := rfl
private lemma log_one_add_goldenRatio_zpow_bounds {t : ℕ} (ht1 : 1 ≤ t) :
    (step2LogLo t (Nat.fib t) (Nat.lucas t) : ℝ) / scale30 ≤
        Real.log (1 + Real.goldenRatio ^ (-(t : ℤ))) ∧
      Real.log (1 + Real.goldenRatio ^ (-(t : ℤ))) ≤
        (step2LogHi t (Nat.fib t) (Nat.lucas t) : ℝ) / scale30 := by
  rw [step2LogLo_eq, step2LogHi_eq]
  have hS : (0 : ℝ) < scale30 := Nat.cast_pos.mpr scale30_pos
  have hfib : (0 : ℝ) < Nat.fib t := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have huLo : 0 < Nat.lucas t * scale30 + Nat.fib t * s5Lo30 :=
    Nat.add_pos_left (Nat.mul_pos (Nat.lucas_pos t) scale30_pos) _
  have huHi : 0 < Nat.lucas t * scale30 + Nat.fib t * s5Hi30 :=
    Nat.add_pos_left (Nat.mul_pos (Nat.lucas_pos t) scale30_pos) _
  have bLo := logDivScaled_bounds (n := step2N t)
    (Nat.lt_add_of_pos_left (n := scale30) huHi) scale30_pos
  have bHi := logDivScaled_bounds (n := step2N t)
    (Nat.lt_add_of_pos_left (n := scale30) huLo) scale30_pos
  let u : ℝ := (Nat.lucas t : ℝ) + Nat.fib t * Real.sqrt 5
  have hphi : 1 + Real.goldenRatio ^ (-(t : ℤ)) = 1 + 2 / u := by
    have h2m := two_mul_goldenRatio_pow_eq_lucas_add_fib_sqrt_five t
    rw [zpow_neg, zpow_natCast, show (Real.goldenRatio ^ t)⁻¹ = 2 / u by
      dsimp [u]; rw [← h2m]; field_simp [pow_ne_zero t Real.goldenRatio_ne_zero]]
  have hs5 := rat_sqrt5_bounds scale30_pos scale30_checks.2.2.1 scale30_checks.2.2.2.1
  have hfrac : ∀ {v : ℕ}, 0 < v →
      (1 + (scale30 : ℝ) / (v + scale30 : ℕ)) / (1 - (scale30 : ℝ) / (v + scale30 : ℕ)) =
        1 + 2 / ((v : ℝ) / scale30) := fun {v} hv ↦ by
    have hv_r : (0 : ℝ) < v := Nat.cast_pos.mpr hv
    push_cast; field_simp [hv_r.ne', hS.ne', (add_pos hv_r hS).ne']; ring
  rw [hfrac huHi] at bLo; rw [hfrac huLo] at bHi
  have hulo : ((Nat.lucas t * scale30 + Nat.fib t * s5Lo30 : ℕ) : ℝ) / scale30 < u := by
    dsimp [u]; push_cast; rw [add_div, mul_div_cancel_right₀ _ hS.ne', mul_div_assoc]
    linarith [mul_lt_mul_of_pos_left hs5.1 hfib]
  have huhi : u < ((Nat.lucas t * scale30 + Nat.fib t * s5Hi30 : ℕ) : ℝ) / scale30 := by
    dsimp [u]; push_cast; rw [add_div, mul_div_cancel_right₀ _ hS.ne', mul_div_assoc]
    linarith [mul_lt_mul_of_pos_left hs5.2 hfib]
  rw [hphi]; constructor
  · exact bLo.1.trans (Real.log_lt_log (by positivity)
      (by linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) (by positivity) huhi])).le
  · exact (Real.log_lt_log (by positivity) (by
      linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2)
        (div_pos (Nat.cast_pos.mpr huLo) hS) hulo])).le.trans bHi.2
private lemma step2_one_cert {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≠ 2) (ht6 : t ≠ 6)
    (hchk : checkStep2One t (Nat.fib t) (Nat.lucas t) = true) :
    0 < Real.distInt ((q41Val : ℝ) * muT t) -
          (m2Val : ℝ) * Real.distInt ((q41Val : ℝ) * gamma) ∧
      Real.log ((4 / Real.log Real.goldenRatio) * q41Val /
          (Real.distInt ((q41Val : ℝ) * muT t) -
            (m2Val : ℝ) * Real.distInt ((q41Val : ℝ) * gamma))) /
        Real.log (Real.sqrt 2) < 141 := by
  dsimp only [checkStep2One] at hchk
  simp only [show (t == 2 || t == 6) = false by simp [ht2, ht6], Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hle_lo, hle_hi⟩, hdp⟩, hpow⟩
  obtain ⟨_, hp141, _, _, hlpLo_pos, hlpHi_pos, hl5l, hl5h, hlpl, hlph, hm2⟩ := scale30_checks
  rw [hp141] at hpow
  have hb := log_one_add_goldenRatio_zpow_bounds ht1
  have hl5 := scale30_of_scale80 log5_80_bounds.1 log5_80_bounds.2 hl5l hl5h
  have hlphi := scale30_of_scale80 logPhi_80_bounds.1 logPhi_80_bounds.2 hlpl hlph
  have hS30 : (0 : ℝ) < scale30 := Nat.cast_pos.mpr scale30_pos
  have hnum_lo : ((log5Lo30 / 2 - step2LogHi t (Nat.fib t) (Nat.lucas t) : ℕ) : ℝ) / scale30 ≤
      Real.log 5 / 2 - Real.log (1 + Real.goldenRatio ^ (-(t : ℤ))) := by
    rw [Nat.cast_sub hle_lo, sub_div]
    have hd := div_le_div_of_nonneg_right
      (nat_div_le_div (by norm_num : 0 < 2) (le_rfl : (log5Lo30 : ℝ) ≤ _)) hS30.le
    rw [Nat.cast_ofNat, div_right_comm] at hd; linarith [hl5.1, hb.2]
  have hnum_hi : Real.log 5 / 2 - Real.log (1 + Real.goldenRatio ^ (-(t : ℤ))) ≤
      (((log5Hi30 + 1) / 2 - step2LogLo t (Nat.fib t) (Nat.lucas t) : ℕ) : ℝ) / scale30 := by
    rw [Nat.cast_sub hle_hi, sub_div]
    have hd := div_le_div_of_nonneg_right
      (by simpa using div_le_nat_ceil_div (by norm_num : 0 < 2) (le_rfl : (log5Hi30 : ℝ) ≤ _))
      hS30.le
    rw [div_right_comm] at hd; linarith [hl5.2, hb.1]
  have hmu := rat_div_le_interval scale30_pos scale30_pos (Real.log_pos Real.one_lt_goldenRatio)
    hlpLo_pos hlpHi_pos hnum_lo hnum_hi hlphi.1.le hlphi.2.le rfl rfl
  rw [← show muT t = (Real.log 5 / 2 - Real.log (1 + Real.goldenRatio ^ (-(t : ℤ)))) /
      Real.log Real.goldenRatio by rw [muT_apply, phiT_apply, Real.log_div (by positivity)
        (by positivity), Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]; ring] at hmu
  exact dujella_petho_sqrt2_cert (by decide) scale30_pos scale30_pos hlpLo_pos hmu.1 hmu.2
    hlphi.1 (le_ceil_mul_gammaDen hm2) hdp hpow

/-- Step 2 Dujella–Pethő batch certificate at `q_{41}` with `M = 1.3 × 10^{16}` for all
`t ∈ {1, …, 158} \ {2, 6}` (reduces exponent `a` below `141`). -/
theorem step2_dp_bound {t : ℕ} (ht1 : 1 ≤ t) (ht158 : t ≤ 158) (ht2 : t ≠ 2) (ht6 : t ≠ 6) :
    0 < Real.distInt (((gamma.convergent 41).den : ℝ) * muT t) -
          (1.3e16 : ℝ) * Real.distInt (((gamma.convergent 41).den : ℝ) * gamma) ∧
      Real.log ((4 / Real.log Real.goldenRatio) * ((gamma.convergent 41).den : ℝ) /
          (Real.distInt (((gamma.convergent 41).den : ℝ) * muT t) -
            (1.3e16 : ℝ) * Real.distInt (((gamma.convergent 41).den : ℝ) * gamma))) /
        Real.log (Real.sqrt 2) < 141 := by
  rw [convergent_den_gamma_eq 41, convDen_gamma_41_eq,
    show (1.3e16 : ℝ) = ((m2Val : ℕ) : ℝ) by rw [m2Val]; norm_num]
  by_cases ht80 : t < 80
  · exact step2_one_cert ht1 ht2 ht6 (checkStep2Loop_sound 79 1 1 1 1 3 checkStep2Loop_1
      (by simp) (by simp) (by simp) Nat.lucas_two.symm t ht1 ht80)
  · have h80 := fib_lucas_of_loop
      (by decide : fibLucasLoop 80 0 1 2 1 = (23416728348467685, 52361396397820127))
    have h81 := fib_lucas_of_loop
      (by decide : fibLucasLoop 81 0 1 2 1 = (37889062373143906, 84722519070079276))
    exact step2_one_cert ht1 ht2 ht6 (checkStep2Loop_sound 79 80 _ _ _ _ checkStep2Loop_2
      h80.1.symm h81.1.symm h80.2.symm h81.2.symm t (by omega) (by omega))

/-! ### Legendre Reduction Bounds for `t = 2, 6` -/

private lemma nat_sq_1200_lt_two_pow {s : ℕ} (hs : 169 ≤ s) : (1200 * s) ^ 2 < 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    calc (1200 * (k + 1)) ^ 2 < 2 * (1200 * k) ^ 2 := by nlinarith
      _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      _ = 2 ^ (k + 1) := by rw [pow_succ']
private lemma rpow_half_lt_of_legendre {w s : ℕ} {C : ℝ} (hs1 : 1 ≤ s)
    (hleg : 1 / (136 * (s : ℝ)) < C * (2 : ℝ) ^ (-(w : ℝ) / 2)) :
    (2 : ℝ) ^ ((w : ℝ) / 2) < C * (136 * (s : ℝ)) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  rw [show -(w : ℝ) / 2 = -((w : ℝ) / 2) by ring, Real.rpow_neg (by norm_num), ← div_eq_mul_inv,
    div_lt_div_iff₀ (by positivity) (by positivity)] at hleg; simpa using hleg

/-- Contradiction to Legendre's inequality `1 / (136 * s) < (4 / log φ) * 2 ^ (-s / 2)` for all
`s ≥ 169`. -/
theorem not_legendre_two_pow_half_lt_of_ge_169 {s : ℕ} (hs : 169 ≤ s) :
    ¬ 1 / (136 * (s : ℝ)) < (4 / Real.log Real.goldenRatio) * (2 : ℝ) ^ (-(s : ℝ) / 2) := by
  intro hlt
  have hcoef : 4 / Real.log Real.goldenRatio < (1200 : ℝ) / 136 := by
    rw [div_lt_div_iff₀ (Real.log_pos Real.one_lt_goldenRatio) (by norm_num)]
    linarith [log_goldenRatio_gt]
  have hs_pos : (0 : ℝ) < 136 * s := by
    have : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega); positivity
  have h2 : (2 : ℝ) ^ ((s : ℝ) / 2) < 1200 * s := by
    linarith [rpow_half_lt_of_legendre (by omega) hlt, mul_lt_mul_of_pos_right hcoef hs_pos,
      show (1200 : ℝ) / 136 * (136 * s) = 1200 * s by ring]
  have hsq := pow_lt_pow_left₀ h2 (by positivity) (by norm_num : 2 ≠ 0)
  have hpow_eq : ((2 : ℝ) ^ ((s : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ s := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((s : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num),
      show (s : ℝ) / 2 * (2 : ℕ) = s by push_cast; ring, Real.rpow_natCast]
  have hnat_r : ((1200 * s) ^ 2 : ℝ) < (2 : ℝ) ^ s := by exact_mod_cast nat_sq_1200_lt_two_pow hs
  linarith
/-- Contradiction to Legendre's inequality `1 / (136 * a) < (4 / log φ) * 2 ^ (-a / 2)` for all
`a ≥ 170`. -/
theorem not_legendre_two_pow_half_lt_of_ge_170 {a : ℕ} (ha : 170 ≤ a) :
    ¬ 1 / (136 * (a : ℝ)) < (4 / Real.log Real.goldenRatio) * (2 : ℝ) ^ (-(a : ℝ) / 2) :=
  not_legendre_two_pow_half_lt_of_ge_169 (by omega)
/-- Quantitative Legendre bound: if `1 ≤ s < 1.3 × 10^{16}` and
`1 / (136 * s) < (4 / log φ) * 2 ^ (-a / 2)`, then `a < 128`. -/
theorem a_lt_128_of_legendre {a s : ℕ} (hs1 : 1 ≤ s) (hs_lt : (s : ℝ) < (1.3e16 : ℝ))
    (hleg : 1 / (136 * (s : ℝ)) < (4 / Real.log Real.goldenRatio) * (2 : ℝ) ^ (-(a : ℝ) / 2)) :
    a < 128 := by
  have hcoef : 4 / Real.log Real.goldenRatio < (4 : ℝ) / 0.4812 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) log_goldenRatio_gt
  have hbound : (2 : ℝ) ^ ((a : ℝ) / 2) < (2 : ℝ) ^ (64 : ℝ) :=
    (rpow_half_lt_of_legendre hs1 hleg).trans ((by nlinarith : (4 / Real.log Real.goldenRatio) *
      (136 * s) < ((4 : ℝ) / 0.4812) * (136 * (1.3e16 : ℝ))).trans (by norm_num))
  have hexp : (a : ℝ) / 2 < 64 := by
    by_contra! hge; linarith [Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hge]
  exact_mod_cast (by linarith : (a : ℝ) < 128)
/-- Equations (3.12)–(3.13) consequence of Legendre's bound: under `IsFibSumCloseToPowTwo n m a`,
`2 ≤ n`, `1 ≤ s < 1.3 × 10^{16}`, and `1 / (136 * s) < (4 / log φ) * 2 ^ (-a / 2)`, we have
`n < 187`. -/
theorem n_lt_187_of_legendre {n m a s : ℕ} (hsol : IsFibSumCloseToPowTwo n m a) (hn : 2 ≤ n)
    (hs1 : 1 ≤ s) (hs_lt : (s : ℝ) < (1.3e16 : ℝ))
    (hleg : 1 / (136 * (s : ℝ)) < (4 / Real.log Real.goldenRatio) * (2 : ℝ) ^ (-(a : ℝ) / 2)) :
    n < 187 := by
  have ha127 : a ≤ 127 := Nat.lt_succ_iff.mp (a_lt_128_of_legendre hs1 hs_lt hleg)
  have hgt := a_gt_eq7 hsol hn; have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog038 : -7 * Real.log 2 < 5 * Real.log 0.38 := by
    have h1 := Real.log_lt_log (by norm_num : (0 : ℝ) < (2 : ℝ) ^ (-7 : ℤ))
      (by norm_num : (2 : ℝ) ^ (-7 : ℤ) < (0.38 : ℝ) ^ 5)
    rw [Real.log_zpow, Real.log_pow] at h1; simpa using h1
  have hdiv038 : (-7 : ℝ) / 5 < Real.log 0.38 / Real.log 2 := by
    rw [div_lt_div_iff₀ (by norm_num) hlog2_pos]; linarith
  have hmul := mul_le_mul_of_nonneg_left log_goldenRatio_div_log_two_gt.le (Nat.cast_nonneg n)
  have ha_r : (a : ℝ) ≤ 127 := by exact_mod_cast ha127
  exact_mod_cast (by linarith : (n : ℝ) < 187)

end Papers.arxiv_2206_10356
