module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Marrero and Eduardo J. Acuña T.,
   "Primal Conjecture in Matrix E_\phi^9", arXiv:2205.09212 (v2),
   https://arxiv.org/abs/2205.09212 (DOI: 10.5281/zenodo.6595095). Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.Nat.Digits.Div
import Mathlib.Tactic

/-!
# Signed Digital Sum, Novem Digital Roots, Marrero Criterion, and Primal Classes

This module formalizes the foundational arithmetic of Paul Marrero and Eduardo J. Acuña T.,
*Primal Conjecture in Matrix $E_\phi^9$* (`main.tex`,
`arXiv:2205.09212v2`), covering the signed base-10 digit sum, the set of primal numbers
$D = [-9, 9] \cap \mathbb{Z}$, the positive and negative novem digital roots, the total signed
digital root, the Marrero fixed-point criterion (Theorem M), worked numerical examples, and
primal congruence classes modulo $9$.

## Main declarations

- `Papers.arxiv_2205_09212.digitSum`: signed base-10 digit sum on $\mathbb{Z}$.
- `Papers.arxiv_2205_09212.primalNumbers`: the set $D = [-9, 9] \cap \mathbb{Z}$ of primal
  numbers, characterized as the fixed points of `digitSum` via `digitSum_eq_self_iff`.
- `Papers.arxiv_2205_09212.novemDigitalRoot`: the positive novem digital root
  $\Phi_9(v) = v - 9 \lfloor (v - 1) / 9 \rfloor$.
- `Papers.arxiv_2205_09212.negNovemDigitalRoot`, `Papers.arxiv_2205_09212.negNovemFloor`:
  the negative digital root novem $\mho_{-9}(v) = \mathrm{fmod}(v + 1, -9) - 1$ and the negative
  novem floor function $\hat{\mho}_{-9}(v) = v - (-9) \lfloor (v + 1) / (-9) \rfloor$, proved
  equal for all integers in `negNovemDigitalRoot_eq_negNovemFloor`.
- `Papers.arxiv_2205_09212.signedDigitalRoot`: total signed digital root on $\mathbb{Z}$.
- `Papers.arxiv_2205_09212.exists_iterate_digitSum_eq_signedDigitalRoot`,
  `Papers.arxiv_2205_09212.marrero_criterion`,
  `Papers.arxiv_2205_09212.marrero_criterion_unique_eq`: Theorem M (Marrero criterion), proving
  that iterating the signed digit sum stabilizes at a unique primal number equal to
  `signedDigitalRoot v`.
- `Papers.arxiv_2205_09212.marrero_proof_step_counterexample`: machine-checked witness
  showing that the intermediate claim $1 \in \{b \mid \phi^1(v) - b = 0\}$ fails at $v = 2$.
- `Papers.arxiv_2205_09212.example_primal_72`, `example_primal_179`, `example_primal_9211`,
  `example_primal_neg_14`, `example_primal_neg_927`: verified primal-number examples.
- `Papers.arxiv_2205_09212.primalClass`: the congruence class $\Phi^z = \{v \in \mathbb{Z} \mid
  z \equiv v \pmod 9\}$.

## Source correspondence

- Section 1.2, Eq. (1) (, lines 79–82): `novemDigitalRoot`.
- Section 2, Theorem M (, lines 96–114):
  `exists_iterate_digitSum_eq_signedDigitalRoot`, `marrero_criterion`,
  `marrero_criterion_fixedPoint`, `marrero_criterion_unique_eq`,
  `marrero_criterion_pos_eq_novemDigitalRoot`, `marrero_criterion_neg_eq_negNovemFloor`,
  `marrero_proof_step_counterexample`.
- Section 3.1 (lines 149–171): `primalNumbers`, `digitSum_eq_self_iff`, `setOf_digitSum_eq_self`,
  `signedDigitalRoot_eq_zero_iff`, `example_primal_72`, `example_primal_179`,
  `example_primal_9211`, `example_primal_neg_14`, `example_primal_neg_927`.
- Section 3.3 (lines 197–228): `primalClass`, `mem_primalClass_iff`, `primalClass_eq_iff`,
  `primalClass_nine_eq_zero`, `primalClass_neg_nine_eq_nine`, `mem_primalClass_iff_zmod`.
- Section 5, Eqs. (4)–(5) (, , lines 240–255):
  `negNovemDigitalRoot`, `negNovemFloor`, `negNovemDigitalRoot_eq_negNovemFloor`.

## Formalization notes

- In Section 2.2 (line 106 of `arXiv:2205.09212v2`), the existence proof of Theorem M asserts that
  $1$ lies in $\{b \mid \phi^k(v) - b = 0\}$ for $k = 1$ and arbitrary $v \in \mathbb{Z}$. For
  $v = 2$, $\phi^1(2) - 1 = 1 \neq 0$, as recorded in `marrero_proof_step_counterexample`. The
  statement of Theorem M itself holds unconditionally and is proved in `marrero_criterion` by
  well-founded descent on $|v|$.
-/

public section

namespace Papers.arxiv_2205_09212

/-! ### Signed base-10 digit sum and primal numbers -/

/-- The signed base-10 digit sum of an integer `v`: for `v ≥ 0` it is the sum of the base-10
digits of `v`, and for `v < 0` it is the negated sum of the base-10 digits of `-v`. -/
def digitSum (v : ℤ) : ℤ :=
  if 0 ≤ v then ((Nat.digits 10 v.toNat).sum : ℤ)
  else -((Nat.digits 10 (-v).toNat).sum : ℤ)

/-- The set $D = [-9, 9] \cap \mathbb{Z}$ of primal numbers (the fixed points of `digitSum`). -/
def primalNumbers : Set ℤ := Set.Icc (-9) 9

theorem digitSum_def (v : ℤ) :
    digitSum v = if 0 ≤ v then ((Nat.digits 10 v.toNat).sum : ℤ)
      else -((Nat.digits 10 (-v).toNat).sum : ℤ) := by rfl

theorem primalNumbers_def : primalNumbers = Set.Icc (-9 : ℤ) 9 := by rfl

@[simp, grind =]
theorem mem_primalNumbers_iff (d : ℤ) : d ∈ primalNumbers ↔ -9 ≤ d ∧ d ≤ 9 := Iff.rfl

@[simp]
theorem digitSum_zero : digitSum 0 = 0 := by
  simp [digitSum]

@[simp]
theorem digitSum_natCast (n : ℕ) : digitSum (n : ℤ) = ((Nat.digits 10 n).sum : ℤ) := by
  simp [digitSum]

@[simp]
theorem digitSum_neg (v : ℤ) : digitSum (-v) = -digitSum v := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · have hpos : 0 ≤ -v := by omega
    have hnot : ¬ (0 ≤ v) := by omega
    rw [digitSum_def, digitSum_def, ite_eq_left hpos, ite_eq_right hnot, neg_neg]
  · simp
  · have hpos : 0 ≤ v := by omega
    have hnot : ¬ (0 ≤ -v) := by omega
    rw [digitSum_def, digitSum_def, ite_eq_right hnot, ite_eq_left hpos, neg_neg]

private lemma sum_digits_ten_pos {n : ℕ} (hn : 0 < n) : 0 < (Nat.digits 10 n).sum := by
  have hne : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hn)
  have hlast_ne : (Nat.digits 10 n).getLast hne ≠ 0 :=
    Nat.getLast_digit_ne_zero 10 (Nat.ne_of_gt hn)
  have hlast_mem : (Nat.digits 10 n).getLast hne ∈ Nat.digits 10 n := List.getLast_mem hne
  have hle : (Nat.digits 10 n).getLast hne ≤ (Nat.digits 10 n).sum :=
    List.le_sum_of_mem hlast_mem
  omega

private lemma sum_digits_ten_eq_self {n : ℕ} (hn : n ≤ 9) : (Nat.digits 10 n).sum = n := by
  rcases eq_or_ne n 0 with rfl | hne
  · simp
  · rw [Nat.digits_of_lt 10 n hne (by omega)]
    simp

private lemma sum_digits_ten_lt_self {n : ℕ} (hn : 9 < n) : (Nat.digits 10 n).sum < n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hpos : 0 < n := by omega
    rw [Nat.digits_of_two_le_of_pos (by omega) hpos, List.sum_cons]
    have hq_pos : 0 < n / 10 := by omega
    have hq_lt : n / 10 < n := Nat.div_lt_self hpos (by omega)
    by_cases hq9 : 9 < n / 10
    · have hih := ih (n / 10) hq_lt hq9
      omega
    · have hsum_q : (Nat.digits 10 (n / 10)).sum = n / 10 :=
        sum_digits_ten_eq_self (by omega)
      omega

/-- The signed digit sum of a positive integer is positive. -/
theorem digitSum_pos_of_pos {v : ℤ} (hv : 0 < v) : 0 < digitSum v := by
  have hnonneg : 0 ≤ v := le_of_lt hv
  rw [digitSum_def, ite_eq_left hnonneg]
  exact_mod_cast sum_digits_ten_pos (by omega : 0 < v.toNat)

/-- The signed digit sum of a negative integer is negative. -/
theorem digitSum_neg_of_neg {v : ℤ} (hv : v < 0) : digitSum v < 0 := by
  have hpos : 0 < -v := by omega
  have h := digitSum_pos_of_pos hpos
  rw [digitSum_neg] at h
  omega

/-- Every integer is congruent modulo $9$ to its signed base-10 digit sum. -/
theorem digitSum_modEq_nine (v : ℤ) : digitSum v ≡ v [ZMOD 9] := by
  by_cases hv : 0 ≤ v
  · rw [digitSum_def, ite_eq_left hv]
    have hnat : v.toNat ≡ (Nat.digits 10 v.toNat).sum [MOD 9] :=
      Nat.modEq_nine_digits_sum v.toNat
    have hint : ((v.toNat : ℤ) ≡ ((Nat.digits 10 v.toNat).sum : ℤ) [ZMOD 9]) := by
      exact_mod_cast hnat
    have hcast : (v.toNat : ℤ) = v := Int.toNat_of_nonneg hv
    rw [hcast] at hint
    exact hint.symm
  · rw [digitSum_def, ite_eq_right hv]
    have hnat : (-v).toNat ≡ (Nat.digits 10 (-v).toNat).sum [MOD 9] :=
      Nat.modEq_nine_digits_sum (-v).toNat
    have hint : (((-v).toNat : ℤ) ≡ ((Nat.digits 10 (-v).toNat).sum : ℤ) [ZMOD 9]) := by
      exact_mod_cast hnat
    have hcast : ((-v).toNat : ℤ) = -v := Int.toNat_of_nonneg (by omega)
    rw [hcast] at hint
    have hneg : -((Nat.digits 10 (-v).toNat).sum : ℤ) ≡ -(-v) [ZMOD 9] := hint.symm.neg
    simpa using hneg

/-- Every primal number $d \in [-9, 9]$ is fixed by `digitSum`. -/
theorem digitSum_eq_self_of_mem_primalNumbers {d : ℤ} (hd : d ∈ primalNumbers) :
    digitSum d = d := by
  rw [mem_primalNumbers_iff] at hd
  by_cases h0 : 0 ≤ d
  · rw [digitSum_def, ite_eq_left h0]
    have hsum : (Nat.digits 10 d.toNat).sum = d.toNat := sum_digits_ten_eq_self (by omega)
    rw [hsum, Int.toNat_of_nonneg h0]
  · rw [digitSum_def, ite_eq_right h0]
    have hsum : (Nat.digits 10 (-d).toNat).sum = (-d).toNat := sum_digits_ten_eq_self (by omega)
    rw [hsum, Int.toNat_of_nonneg (by omega)]
    omega

/-- Any integer with $|v| > 9$ strictly decreases in absolute value under `digitSum`. -/
theorem abs_digitSum_lt_of_nine_lt_abs {v : ℤ} (hv : 9 < |v|) : |digitSum v| < |v| := by
  by_cases h0 : 0 ≤ v
  · have hv9 : 9 < v := by rw [abs_of_nonneg h0] at hv; exact hv
    have hpos : 0 < digitSum v := digitSum_pos_of_pos (by omega)
    rw [abs_of_pos hpos, abs_of_nonneg h0, digitSum_def, ite_eq_left h0]
    have hlt := sum_digits_ten_lt_self (by omega : 9 < v.toNat)
    omega
  · have hv9 : 9 < -v := by rw [abs_of_neg (by omega)] at hv; exact hv
    have hneg : digitSum v < 0 := digitSum_neg_of_neg (by omega)
    rw [abs_of_neg hneg, abs_of_neg (by omega), digitSum_def, ite_eq_right h0, neg_neg]
    have hlt := sum_digits_ten_lt_self (by omega : 9 < (-v).toNat)
    omega

/-- An integer is a fixed point of `digitSum` if and only if it belongs to `primalNumbers`. -/
theorem digitSum_eq_self_iff (d : ℤ) : digitSum d = d ↔ d ∈ primalNumbers := by
  constructor
  · intro h
    by_contra hnot
    rw [mem_primalNumbers_iff] at hnot
    have habs : 9 < |d| := by
      rcases le_or_gt 0 d with h0 | h0
      · rw [abs_of_nonneg h0]; omega
      · rw [abs_of_neg h0]; omega
    have hlt := abs_digitSum_lt_of_nine_lt_abs habs
    rw [h] at hlt
    exact lt_irrefl _ hlt
  · exact digitSum_eq_self_of_mem_primalNumbers

/-- The set of fixed points of `digitSum` on $\mathbb{Z}$ equals `primalNumbers`. -/
theorem setOf_digitSum_eq_self : {d : ℤ | digitSum d = d} = primalNumbers := by
  ext d
  exact digitSum_eq_self_iff d

/-! ### Positive novem digital root -/

/-- The positive novem digital root $\Phi_9(v) = v - 9 \lfloor (v - 1) / 9 \rfloor$, mapping every
integer into $\{1, \dots, 9\}$ while preserving congruence modulo $9$. -/
def novemDigitalRoot (v : ℤ) : ℤ :=
  v - 9 * ⌊((v - 1 : ℤ) : ℚ) / 9⌋

theorem novemDigitalRoot_def (v : ℤ) :
    novemDigitalRoot v = v - 9 * ⌊((v - 1 : ℤ) : ℚ) / 9⌋ := by rfl

private lemma floor_intCast_div_nine (a : ℤ) : ⌊(a : ℚ) / 9⌋ = a / 9 := by
  rw [Int.floor_eq_iff]
  have h1 : 9 * (a / 9) ≤ a := by omega
  have h2 : a < 9 * (a / 9) + 9 := by omega
  constructor
  · have hq : ((9 * (a / 9) : ℤ) : ℚ) ≤ (a : ℚ) := by exact_mod_cast h1
    push_cast at hq
    linarith
  · have hq : (a : ℚ) < ((9 * (a / 9) + 9 : ℤ) : ℚ) := by exact_mod_cast h2
    push_cast at hq
    linarith

/-- Integer-division form of the positive novem digital root:
$\Phi_9(v) = v - 9 \cdot ((v - 1) / 9)$. -/
theorem novemDigitalRoot_eq_ediv (v : ℤ) :
    novemDigitalRoot v = v - 9 * ((v - 1) / 9) := by
  rw [novemDigitalRoot_def, floor_intCast_div_nine]

/-- The positive novem digital root always lies in $\{1, \dots, 9\}$. -/
theorem novemDigitalRoot_mem_Icc (v : ℤ) :
    1 ≤ novemDigitalRoot v ∧ novemDigitalRoot v ≤ 9 := by
  rw [novemDigitalRoot_eq_ediv]
  omega

/-- The positive novem digital root is always strictly positive. -/
theorem novemDigitalRoot_pos (v : ℤ) : 0 < novemDigitalRoot v := by
  have := (novemDigitalRoot_mem_Icc v).1
  omega

/-- Every integer is congruent modulo $9$ to its positive novem digital root. -/
theorem novemDigitalRoot_modEq_nine (v : ℤ) : novemDigitalRoot v ≡ v [ZMOD 9] := by
  rw [novemDigitalRoot_eq_ediv, Int.modEq_iff_dvd]
  refine ⟨(v - 1) / 9, ?_⟩
  ring

/-- The positive novem digital root fixes every integer in $\{1, \dots, 9\}$. -/
theorem novemDigitalRoot_eq_self {v : ℤ} (h1 : 1 ≤ v) (h9 : v ≤ 9) :
    novemDigitalRoot v = v := by
  rw [novemDigitalRoot_eq_ediv]
  omega

/-- Two integers have the same positive novem digital root if and only if they are congruent
modulo $9$. -/
theorem novemDigitalRoot_eq_iff_modEq (a b : ℤ) :
    novemDigitalRoot a = novemDigitalRoot b ↔ a ≡ b [ZMOD 9] := by
  constructor
  · intro h
    exact (novemDigitalRoot_modEq_nine a).symm.trans (h ▸ novemDigitalRoot_modEq_nine b)
  · intro h
    have hcongr : novemDigitalRoot a ≡ novemDigitalRoot b [ZMOD 9] :=
      (novemDigitalRoot_modEq_nine a).trans (h.trans (novemDigitalRoot_modEq_nine b).symm)
    rw [Int.modEq_iff_dvd] at hcongr
    obtain ⟨k, hk⟩ := hcongr
    have ha := novemDigitalRoot_mem_Icc a
    have hb := novemDigitalRoot_mem_Icc b
    omega

@[simp]
theorem novemDigitalRoot_idempotent (v : ℤ) :
    novemDigitalRoot (novemDigitalRoot v) = novemDigitalRoot v := by
  have h := novemDigitalRoot_mem_Icc v
  exact novemDigitalRoot_eq_self h.1 h.2

@[simp]
theorem novemDigitalRoot_add_nine_mul (v k : ℤ) :
    novemDigitalRoot (v + 9 * k) = novemDigitalRoot v := by
  rw [novemDigitalRoot_eq_iff_modEq, Int.modEq_iff_dvd]
  exact ⟨-k, by ring⟩

@[simp]
theorem novemDigitalRoot_zero : novemDigitalRoot 0 = 9 := by
  rw [novemDigitalRoot_eq_ediv]
  omega

@[simp]
theorem novemDigitalRoot_nine : novemDigitalRoot 9 = 9 :=
  novemDigitalRoot_eq_self (by omega) (by omega)

/-! ### Negative digital root novem and negative novem floor function -/

/-- The negative digital root novem $\mho_{-9}(v) = \mathrm{fmod}(v + 1, -9) - 1$. -/
def negNovemDigitalRoot (v : ℤ) : ℤ :=
  Int.fmod (v + 1) (-9) - 1

/-- The negative novem floor function
$\hat{\mho}_{-9}(v) = v - (-9) \lfloor (v + 1) / (-9) \rfloor$, mapping every integer into
$\{-9, \dots, -1\}$ while preserving congruence modulo $9$. -/
def negNovemFloor (v : ℤ) : ℤ :=
  v - (-9) * ⌊((v + 1 : ℤ) : ℚ) / (-9 : ℚ)⌋

theorem negNovemDigitalRoot_def (v : ℤ) :
    negNovemDigitalRoot v = Int.fmod (v + 1) (-9) - 1 := by rfl

theorem negNovemFloor_def (v : ℤ) :
    negNovemFloor v = v - (-9) * ⌊((v + 1 : ℤ) : ℚ) / (-9 : ℚ)⌋ := by rfl

private lemma floor_intCast_div_neg_nine (a : ℤ) :
    ⌊(a : ℚ) / (-9 : ℚ)⌋ = (-a) / 9 := by
  have hdiv : (a : ℚ) / (-9 : ℚ) = ((-a : ℤ) : ℚ) / 9 := by
    push_cast
    ring
  rw [hdiv, floor_intCast_div_nine]

private lemma negNovemFloor_eq_ediv (v : ℤ) :
    negNovemFloor v = v + 9 * ((-v - 1) / 9) := by
  rw [negNovemFloor_def, floor_intCast_div_neg_nine]
  have hneg : -(v + 1) = -v - 1 := by ring
  rw [hneg]
  ring

/-- The negative novem floor function is the odd reflection of the positive novem digital root:
$\hat{\mho}_{-9}(v) = -\Phi_9(-v)$. -/
theorem negNovemFloor_eq_neg_novemDigitalRoot_neg (v : ℤ) :
    negNovemFloor v = -novemDigitalRoot (-v) := by
  rw [negNovemFloor_eq_ediv, novemDigitalRoot_eq_ediv]
  ring

/-- The negative digital root novem $\mho_{-9}(v)$ agrees with the negative novem floor function
$\hat{\mho}_{-9}(v)$ for every integer $v$. -/
theorem negNovemDigitalRoot_eq_negNovemFloor (v : ℤ) :
    negNovemDigitalRoot v = negNovemFloor v := by
  rw [negNovemDigitalRoot_def, negNovemFloor_eq_ediv, Int.fmod_def]
  have hfdiv : Int.fdiv (v + 1) (-9) = (-v - 1) / 9 := by
    have h1 : Int.fdiv (-(v + 1)) (-(-9)) = Int.fdiv (v + 1) (-9) :=
      Int.neg_fdiv_neg (v + 1) (-9)
    have h2 : Int.fdiv (-(v + 1)) 9 = (-(v + 1)) / 9 :=
      Int.fdiv_eq_ediv_of_nonneg (-(v + 1)) (by omega)
    have h3 : -(v + 1) = -v - 1 := by ring
    have h4 : (-(-9) : ℤ) = 9 := by norm_num
    rw [h4] at h1
    rw [← h1, h2, h3]
  rw [hfdiv]
  ring

/-- The negative novem floor function always lies in $\{-9, \dots, -1\}$. -/
theorem negNovemFloor_mem_Icc (v : ℤ) :
    -9 ≤ negNovemFloor v ∧ negNovemFloor v ≤ -1 := by
  rw [negNovemFloor_eq_neg_novemDigitalRoot_neg]
  have h := novemDigitalRoot_mem_Icc (-v)
  omega

/-- The negative novem floor function is always strictly negative. -/
theorem negNovemFloor_neg (v : ℤ) : negNovemFloor v < 0 := by
  have := (negNovemFloor_mem_Icc v).2
  omega

/-- Every integer is congruent modulo $9$ to its negative novem floor value. -/
theorem negNovemFloor_modEq_nine (v : ℤ) : negNovemFloor v ≡ v [ZMOD 9] := by
  rw [negNovemFloor_eq_neg_novemDigitalRoot_neg]
  have h := (novemDigitalRoot_modEq_nine (-v)).neg
  simpa using h

/-- The negative novem floor function fixes every integer in $\{-9, \dots, -1\}$. -/
theorem negNovemFloor_eq_self {v : ℤ} (h1 : -9 ≤ v) (h9 : v ≤ -1) :
    negNovemFloor v = v := by
  rw [negNovemFloor_eq_neg_novemDigitalRoot_neg,
    novemDigitalRoot_eq_self (by omega) (by omega), neg_neg]

/-- Two integers have the same negative novem floor value if and only if they are congruent
modulo $9$. -/
theorem negNovemFloor_eq_iff_modEq (a b : ℤ) :
    negNovemFloor a = negNovemFloor b ↔ a ≡ b [ZMOD 9] := by
  rw [negNovemFloor_eq_neg_novemDigitalRoot_neg, negNovemFloor_eq_neg_novemDigitalRoot_neg,
    neg_inj, novemDigitalRoot_eq_iff_modEq, Int.neg_modEq_neg]

@[simp]
theorem negNovemFloor_idempotent (v : ℤ) :
    negNovemFloor (negNovemFloor v) = negNovemFloor v := by
  have h := negNovemFloor_mem_Icc v
  exact negNovemFloor_eq_self h.1 h.2

@[simp]
theorem negNovemFloor_sub_nine_mul (v k : ℤ) :
    negNovemFloor (v - 9 * k) = negNovemFloor v := by
  rw [negNovemFloor_eq_iff_modEq, Int.modEq_iff_dvd]
  exact ⟨k, by ring⟩

/-! ### Total signed digital root and Theorem M (Marrero criterion) -/

/-- The total signed digital root on $\mathbb{Z}$: `novemDigitalRoot v` for $v > 0$,
`negNovemFloor v` for $v < 0$, and $0$ for $v = 0$. -/
def signedDigitalRoot (v : ℤ) : ℤ :=
  if 0 < v then novemDigitalRoot v else if v < 0 then negNovemFloor v else 0

theorem signedDigitalRoot_def (v : ℤ) :
    signedDigitalRoot v =
      if 0 < v then novemDigitalRoot v else if v < 0 then negNovemFloor v else 0 := by rfl

theorem signedDigitalRoot_of_pos {v : ℤ} (hv : 0 < v) :
    signedDigitalRoot v = novemDigitalRoot v := by
  rw [signedDigitalRoot_def, ite_eq_left hv]

theorem signedDigitalRoot_of_neg {v : ℤ} (hv : v < 0) :
    signedDigitalRoot v = negNovemFloor v := by
  rw [signedDigitalRoot_def, ite_eq_right (by omega), ite_eq_left hv]

@[simp]
theorem signedDigitalRoot_zero : signedDigitalRoot 0 = 0 := by
  rw [signedDigitalRoot_def]
  simp

/-- The signed digital root of an integer vanishes if and only if the integer is zero. -/
theorem signedDigitalRoot_eq_zero_iff (v : ℤ) : signedDigitalRoot v = 0 ↔ v = 0 := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · rw [signedDigitalRoot_of_neg hv]
    have hneg := negNovemFloor_neg v
    omega
  · simp
  · rw [signedDigitalRoot_of_pos hv]
    have hpos := novemDigitalRoot_pos v
    omega

@[simp]
theorem signedDigitalRoot_neg (v : ℤ) : signedDigitalRoot (-v) = -signedDigitalRoot v := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · rw [signedDigitalRoot_of_neg hv, signedDigitalRoot_of_pos (by omega),
      negNovemFloor_eq_neg_novemDigitalRoot_neg, neg_neg]
  · simp
  · rw [signedDigitalRoot_of_pos hv, signedDigitalRoot_of_neg (by omega),
      negNovemFloor_eq_neg_novemDigitalRoot_neg, neg_neg]

/-- The signed digital root of any integer belongs to `primalNumbers`. -/
theorem signedDigitalRoot_mem_primalNumbers (v : ℤ) : signedDigitalRoot v ∈ primalNumbers := by
  rw [mem_primalNumbers_iff]
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · rw [signedDigitalRoot_of_neg hv]
    have h := negNovemFloor_mem_Icc v
    omega
  · simp
  · rw [signedDigitalRoot_of_pos hv]
    have h := novemDigitalRoot_mem_Icc v
    omega

/-- Every integer is congruent modulo $9$ to its signed digital root. -/
theorem signedDigitalRoot_modEq_nine (v : ℤ) : signedDigitalRoot v ≡ v [ZMOD 9] := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · rw [signedDigitalRoot_of_neg hv]
    exact negNovemFloor_modEq_nine v
  · simp
  · rw [signedDigitalRoot_of_pos hv]
    exact novemDigitalRoot_modEq_nine v

/-- Every primal number $d \in [-9, 9]$ is fixed by `signedDigitalRoot`. -/
theorem signedDigitalRoot_eq_self_of_mem_primalNumbers {d : ℤ} (hd : d ∈ primalNumbers) :
    signedDigitalRoot d = d := by
  rw [mem_primalNumbers_iff] at hd
  rcases lt_trichotomy d 0 with hlt | rfl | hgt
  · rw [signedDigitalRoot_of_neg hlt]
    exact negNovemFloor_eq_self hd.1 (by omega)
  · simp
  · rw [signedDigitalRoot_of_pos hgt]
    exact novemDigitalRoot_eq_self (by omega) hd.2

@[simp]
theorem signedDigitalRoot_digitSum (v : ℤ) :
    signedDigitalRoot (digitSum v) = signedDigitalRoot v := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · have hneg : digitSum v < 0 := digitSum_neg_of_neg hv
    rw [signedDigitalRoot_of_neg hneg, signedDigitalRoot_of_neg hv,
      negNovemFloor_eq_iff_modEq]
    exact digitSum_modEq_nine v
  · simp
  · have hpos : 0 < digitSum v := digitSum_pos_of_pos hv
    rw [signedDigitalRoot_of_pos hpos, signedDigitalRoot_of_pos hv,
      novemDigitalRoot_eq_iff_modEq]
    exact digitSum_modEq_nine v

@[simp]
theorem signedDigitalRoot_iterate_digitSum (k : ℕ) (v : ℤ) :
    signedDigitalRoot (digitSum^[k] v) = signedDigitalRoot v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, signedDigitalRoot_digitSum]

private lemma iterate_digitSum_eq_of_mem_primalNumbers {d : ℤ} (hd : d ∈ primalNumbers) :
    ∀ n : ℕ, digitSum^[n] d = d := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, digitSum_eq_self_of_mem_primalNumbers hd]

private lemma exists_iterate_digitSum_mem_primalNumbers (v : ℤ) :
    ∃ k : ℕ, digitSum^[k] v ∈ primalNumbers := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, |v|.toNat = n := ⟨|v|.toNat, rfl⟩
  induction n using Nat.strongRecOn generalizing v with
  | ind n ih =>
    by_cases hmem : v ∈ primalNumbers
    · exact ⟨0, hmem⟩
    · rw [mem_primalNumbers_iff] at hmem
      have habs : 9 < |v| := by
        rcases le_or_gt 0 v with h0 | h0
        · rw [abs_of_nonneg h0]; omega
        · rw [abs_of_neg h0]; omega
      have hlt : |digitSum v| < |v| := abs_digitSum_lt_of_nine_lt_abs habs
      have hlt_nat : |digitSum v|.toNat < n := by omega
      obtain ⟨k, hk⟩ := ih |digitSum v|.toNat hlt_nat (digitSum v) rfl
      refine ⟨k + 1, ?_⟩
      rwa [Function.iterate_succ_apply]

/-- Iterating `digitSum` on any integer $v$ eventually stabilizes at `signedDigitalRoot v`. -/
theorem exists_iterate_digitSum_eq_signedDigitalRoot (v : ℤ) :
    ∃ k : ℕ, ∀ m : ℕ, k ≤ m → digitSum^[m] v = signedDigitalRoot v := by
  obtain ⟨k, hk⟩ := exists_iterate_digitSum_mem_primalNumbers v
  refine ⟨k, fun m hm ↦ ?_⟩
  have heq : digitSum^[k] v = signedDigitalRoot v := by
    calc digitSum^[k] v
        = signedDigitalRoot (digitSum^[k] v) :=
          (signedDigitalRoot_eq_self_of_mem_primalNumbers hk).symm
      _ = signedDigitalRoot v := signedDigitalRoot_iterate_digitSum k v
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm, Function.iterate_add_apply, heq]
  exact iterate_digitSum_eq_of_mem_primalNumbers (signedDigitalRoot_mem_primalNumbers v) r

/-- **Marrero Criterion**: for every integer $v$, there is a unique primal number
$d \in D = [-9, 9] \cap \mathbb{Z}$ such that $\phi^k(v) - d = 0$ for some $k \in \mathbb{N}$. -/
theorem marrero_criterion (v : ℤ) :
    ∃! d : ℤ, d ∈ primalNumbers ∧ ∃ k : ℕ, digitSum^[k] v - d = 0 := by
  obtain ⟨k, hk⟩ := exists_iterate_digitSum_eq_signedDigitalRoot v
  refine ⟨signedDigitalRoot v, ⟨signedDigitalRoot_mem_primalNumbers v, k, ?_⟩, ?_⟩
  · rw [hk k le_rfl, sub_self]
  · rintro d ⟨hd, m, hm⟩
    have hmd : digitSum^[m] v = d := sub_eq_zero.mp hm
    calc d = signedDigitalRoot d := (signedDigitalRoot_eq_self_of_mem_primalNumbers hd).symm
      _ = signedDigitalRoot (digitSum^[m] v) := by rw [hmd]
      _ = signedDigitalRoot v := signedDigitalRoot_iterate_digitSum m v

/-- Fixed-point form of the Marrero criterion: for every integer $v$, there is a unique integer $d$
fixed by `digitSum` such that $\phi^k(v) - d = 0$ for some $k \in \mathbb{N}$. -/
theorem marrero_criterion_fixedPoint (v : ℤ) :
    ∃! d : ℤ, digitSum d = d ∧ ∃ k : ℕ, digitSum^[k] v - d = 0 := by
  simpa only [digitSum_eq_self_iff] using marrero_criterion v

/-- Any primal number $d$ reached by iterating `digitSum` on $v$ equals `signedDigitalRoot v`. -/
theorem marrero_criterion_unique_eq {v d : ℤ} (hd : d ∈ primalNumbers) {k : ℕ}
    (hk : digitSum^[k] v - d = 0) : d = signedDigitalRoot v := by
  have hmd : digitSum^[k] v = d := sub_eq_zero.mp hk
  calc d = signedDigitalRoot d := (signedDigitalRoot_eq_self_of_mem_primalNumbers hd).symm
    _ = signedDigitalRoot (digitSum^[k] v) := by rw [hmd]
    _ = signedDigitalRoot v := signedDigitalRoot_iterate_digitSum k v

/-- For a positive integer $v$, the unique primal number reached by iterating `digitSum` equals
the positive novem digital root $\Phi_9(v)$. -/
theorem marrero_criterion_pos_eq_novemDigitalRoot {v : ℤ} (hv : 0 < v) {d : ℤ}
    (hd : d ∈ primalNumbers) {k : ℕ} (hk : digitSum^[k] v - d = 0) :
    d = novemDigitalRoot v := by
  rw [marrero_criterion_unique_eq hd hk, signedDigitalRoot_of_pos hv]

/-- For a negative integer $v$, the unique primal number reached by iterating `digitSum` equals
the negative novem floor value $\hat{\mho}_{-9}(v)$. -/
theorem marrero_criterion_neg_eq_negNovemFloor {v : ℤ} (hv : v < 0) {d : ℤ}
    (hd : d ∈ primalNumbers) {k : ℕ} (hk : digitSum^[k] v - d = 0) :
    d = negNovemFloor v := by
  rw [marrero_criterion_unique_eq hd hk, signedDigitalRoot_of_neg hv]

/-- Counterexample to the intermediate claim in the existence argument of the Marrero criterion
asserting that $1$ satisfies $\phi^1(v) - 1 = 0$ for arbitrary $v \in \mathbb{Z}$: at $v = 2$,
$\phi^1(2) - 1 = 1 \neq 0$. -/
theorem marrero_proof_step_counterexample : digitSum^[1] 2 - 1 ≠ 0 := by
  have h2 : digitSum 2 = 2 :=
    digitSum_eq_self_of_mem_primalNumbers (by simp)
  rw [Function.iterate_one, h2]
  omega

/-! ### Worked examples of primal numbers -/

/-- The primal number of $72$ is $9$, reached in one digit-sum step. -/
theorem example_primal_72 : signedDigitalRoot 72 = 9 ∧ digitSum 72 = 9 := by
  have h1 : digitSum 72 = 9 := by decide
  refine ⟨?_, h1⟩
  rw [signedDigitalRoot_of_pos (by omega), novemDigitalRoot_eq_ediv]
  omega

/-- The primal number of $179$ is $8$, reached in two digit-sum steps. -/
theorem example_primal_179 : signedDigitalRoot 179 = 8 ∧ digitSum^[2] 179 = 8 := by
  have h2 : digitSum^[2] 179 = 8 := by decide
  refine ⟨?_, h2⟩
  rw [signedDigitalRoot_of_pos (by omega), novemDigitalRoot_eq_ediv]
  omega

/-- The primal number of $9211$ is $4$, reached in two digit-sum steps. -/
theorem example_primal_9211 : signedDigitalRoot 9211 = 4 ∧ digitSum^[2] 9211 = 4 := by
  have h2 : digitSum^[2] 9211 = 4 := by decide
  refine ⟨?_, h2⟩
  rw [signedDigitalRoot_of_pos (by omega), novemDigitalRoot_eq_ediv]
  omega

/-- The primal number of $-14$ is $-5$, reached in one digit-sum step. -/
theorem example_primal_neg_14 : signedDigitalRoot (-14) = -5 ∧ digitSum (-14) = -5 := by
  have h1 : digitSum (-14) = -5 := by decide
  refine ⟨?_, h1⟩
  rw [signedDigitalRoot_of_neg (by omega), negNovemFloor_eq_ediv]
  omega

/-- The primal number of $-927$ is $-9$, reached in two digit-sum steps. -/
theorem example_primal_neg_927 : signedDigitalRoot (-927) = -9 ∧ digitSum^[2] (-927) = -9 := by
  have h2 : digitSum^[2] (-927) = -9 := by decide
  refine ⟨?_, h2⟩
  rw [signedDigitalRoot_of_neg (by omega), negNovemFloor_eq_ediv]
  omega

/-! ### Primal classes modulo 9 -/

/-- The primal class $\Phi^z = \{v \in \mathbb{Z} \mid z \equiv v \pmod 9\}$ of an integer $z$. -/
def primalClass (z : ℤ) : Set ℤ := {v : ℤ | z ≡ v [ZMOD 9]}

theorem primalClass_def (z : ℤ) : primalClass z = {v : ℤ | z ≡ v [ZMOD 9]} := by rfl

@[simp, grind =]
theorem mem_primalClass_iff (z v : ℤ) : v ∈ primalClass z ↔ z ≡ v [ZMOD 9] := Iff.rfl

theorem self_mem_primalClass (z : ℤ) : z ∈ primalClass z := Int.ModEq.refl z

@[simp, grind =]
theorem primalClass_eq_iff (a b : ℤ) : primalClass a = primalClass b ↔ a ≡ b [ZMOD 9] := by
  constructor
  · intro h
    have hb : b ∈ primalClass a := h.symm ▸ self_mem_primalClass b
    exact (mem_primalClass_iff a b).mp hb
  · intro h
    ext v
    simp only [mem_primalClass_iff]
    exact ⟨fun ha ↦ h.symm.trans ha, fun hb ↦ h.trans hb⟩

/-- The primal classes of $9$ and $0$ coincide modulo $9$. -/
theorem primalClass_nine_eq_zero : primalClass 9 = primalClass 0 := by
  rw [primalClass_eq_iff]
  decide

/-- The primal classes of $-9$ and $9$ coincide modulo $9$. -/
theorem primalClass_neg_nine_eq_nine : primalClass (-9) = primalClass 9 := by
  rw [primalClass_eq_iff]
  decide

/-- Every integer's signed digital root belongs to its primal class. -/
theorem signedDigitalRoot_mem_primalClass (v : ℤ) : signedDigitalRoot v ∈ primalClass v :=
  (signedDigitalRoot_modEq_nine v).symm

/-- Every integer's positive novem digital root belongs to its primal class. -/
theorem novemDigitalRoot_mem_primalClass (v : ℤ) : novemDigitalRoot v ∈ primalClass v :=
  (novemDigitalRoot_modEq_nine v).symm

/-- Every integer's negative novem floor value belongs to its primal class. -/
theorem negNovemFloor_mem_primalClass (v : ℤ) : negNovemFloor v ∈ primalClass v :=
  (negNovemFloor_modEq_nine v).symm

/-- Membership in a primal class is equivalent to equality in $\mathbb{Z}/9\mathbb{Z}$. -/
theorem mem_primalClass_iff_zmod (z v : ℤ) :
    v ∈ primalClass z ↔ (z : ZMod 9) = (v : ZMod 9) := by
  rw [mem_primalClass_iff]
  exact (ZMod.intCast_eq_intCast_iff z v 9).symm

end Papers.arxiv_2205_09212
