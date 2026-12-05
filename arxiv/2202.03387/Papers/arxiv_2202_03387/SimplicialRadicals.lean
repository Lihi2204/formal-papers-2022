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
public import PaperLib.Analysis.Real.CardanoCubic
import Mathlib.Tactic

/-!
# Simplicial Radical Resolutions and Quartile Equations

Cardano radical resolutions, sharp validity domains, counterexamples to unrestricted positivity
claims, corrected quartile polynomial reductions, and universal non-integrality proofs for
Daniel Gandolfo and Michel Rouleux, "Generalized Pell-Fermat equations and Pascal triangle"
(`arXiv:2202.03387`).

## Main declarations

- `(C3)` (`Rama_bis.tex:188-226`): `isEqC3_trivial_pairs`, `prop3_1_radicand_neg_at_zero`,
  `prop3_1_three_roots_at_zero`, `c3A`, `c3B`, `c3Sol`, `prop3_1_repaired`, `c3HalfSol`,
  `signedCbrt_sq_eq_rpow_two_thirds`, `c3HalfSol_inverse_check`.
- `(C6)` (`Rama_bis.tex:305-325`): `isEqC6_trivial_pairs`, `c6A`, `c6B`, `c6Sol`,
  `prop3_3_counterexample`, `prop3_3_repaired`, `prop3_3_pos_unique_of_26_le`.
- Section 4 quartiles (`Rama_bis.tex:332-398`): `q13Sol`, `q33Sol`, `prop4_1_q13`,
  `prop4_1_q33`, `q14_paper_formula_false`, `q34_paper_formula_false`,
  `q36_index_shift_counterexample`, and universal non-integrality theorems.
-/

namespace Papers.arxiv_2202_03387

public section

/-! ### Common Helpers -/

private lemma cardanoRoot_scaled_sqrt {p q d k rad : ℝ} (hp : p ≠ 0) (hd : 0 < d)
    (hk : 0 ≤ k) (hΔ : Real.depressedCubicDiscriminant p q ≤ 0) (hrad : 0 ≤ rad)
    (hR : Real.depressedCubicRadicand p q = rad / k ^ 2) :
    Real.cardanoRoot p q =
      (-p * d) / (3 * Real.signedCbrt (d ^ 3 * (-q / 2) + (d ^ 3 / k) * Real.sqrt rad)) +
      Real.signedCbrt (d ^ 3 * (-q / 2) + (d ^ 3 / k) * Real.sqrt rad) / d := by
  have hR0 := (Real.depressedCubicRadicand_nonneg_iff_discriminant_nonpos p q).mpr hΔ
  set s := Real.sqrt (Real.depressedCubicRadicand p q)
  set a := -q / 2 + s
  have ha_ne : a ≠ 0 := by
    intro ha
    have hs : s = q / 2 := by dsimp [a] at ha; linarith
    have hs2 : s ^ 2 = Real.depressedCubicRadicand p q := Real.sq_sqrt hR0
    rw [hs, Real.depressedCubicRadicand_def] at hs2
    exact hp ((pow_eq_zero_iff (by decide : 3 ≠ 0)).mp (by linarith : p ^ 3 = 0))
  have hu_ne : Real.signedCbrt a ≠ 0 := mt Real.signedCbrt_eq_zero_iff.mp ha_ne
  have hprod : a * (-q / 2 - s) = (-p / 3) ^ 3 := by
    have : a * (-q / 2 - s) = q ^ 2 / 4 - s ^ 2 := by dsimp [a]; ring
    rw [this, Real.sq_sqrt hR0, Real.depressedCubicRadicand_def]; ring
  have huv : Real.signedCbrt a * Real.signedCbrt (-q / 2 - s) = -p / 3 := by
    rw [← Real.signedCbrt_mul, hprod, Real.signedCbrt_cube]
  have hv : Real.signedCbrt (-q / 2 - s) = (-p / 3) / Real.signedCbrt a :=
    (eq_div_iff hu_ne).mpr (by linear_combination huv)
  have hs_eq : s = Real.sqrt rad / k := by
    change Real.sqrt (Real.depressedCubicRadicand p q) = Real.sqrt rad / k
    rw [hR, Real.sqrt_div hrad, Real.sqrt_sq hk]
  have ha_scaled : d ^ 3 * a = d ^ 3 * (-q / 2) + (d ^ 3 / k) * Real.sqrt rad := by
    change d ^ 3 * (-q / 2 + s) = _; rw [hs_eq]; ring
  have hscaled : Real.signedCbrt (d ^ 3 * a) = d * Real.signedCbrt a := by
    rw [Real.signedCbrt_mul, Real.signedCbrt_cube]
  rw [← ha_scaled, hscaled, Real.cardanoRoot_def, hv]
  change Real.signedCbrt a + (-p / 3) / Real.signedCbrt a =
    (-p * d) / (3 * (d * Real.signedCbrt a)) + (d * Real.signedCbrt a) / d
  field_simp [hd.ne', hu_ne]; ring

private lemma existsUnique_of_iff_add_eq {P : ℝ → Prop} {c r : ℝ}
    (h : ∀ x : ℝ, P x ↔ x + c = r) :
    (∃! x : ℝ, P x) ∧ ∀ x : ℝ, P x ↔ x + c = r :=
  ⟨⟨r - c, (h _).mpr (by ring), fun x hx ↦ by linarith [(h x).mp hx]⟩, h⟩

private lemma prod4_eq_zero_iff {R : Type*} [Field R] [CharZero R] (n : R) :
    4 * n * (n + 1) * (n + 2) = 0 ↔ n = 0 ∨ n = -1 ∨ n = -2 := by
  have h4 : (4 : R) ≠ 0 := by norm_num
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · rcases mul_eq_zero.mp h1 with h3 | h4'
      · exact Or.inl ((mul_eq_zero.mp h3).resolve_left h4)
      · exact Or.inr (Or.inl (by linear_combination h4'))
    · exact Or.inr (Or.inr (by linear_combination h2))
  · rintro (rfl | rfl | rfl) <;> ring

/-! ### Section 3a: Tetrahedral Equation `(C3)` and Cardano Resolution -/

/-- Trivial non-negative integer solutions `(0, 0)` and `(1, 1)` of `(C3)`. -/
theorem isEqC3_trivial_pairs : IsEqCkNat 3 0 0 ∧ IsEqCkNat 3 1 1 := by
  simp only [isEqCkNat_def]; decide

/-- The trivial solution `(1, 1)` satisfies `IsEqC3` over any field of characteristic zero. -/
theorem isEqC3_one_one {R : Type*} [Field R] [CharZero R] : IsEqC3 (1 : R) 1 := by
  rw [isEqC3_iff_polyP3, polyP3_apply]; norm_num

/-- Characterization of `(C3)` solutions for `m = 0` over any characteristic-zero field. -/
theorem isEqC3_zero_iff {R : Type*} [Field R] [CharZero R] (n : R) :
    IsEqC3 (0 : R) n ↔ n = 0 ∨ n = -1 ∨ n = -2 := by
  rw [isEqC3_iff_polyP3, polyP3_apply, ← prod4_eq_zero_iff]
  constructor <;> intro h <;> linear_combination h

/-- Characterization of `(C3)` solutions for `m = -1` over any characteristic-zero field. -/
theorem isEqC3_neg_one_iff {R : Type*} [Field R] [CharZero R] (n : R) :
    IsEqC3 (-1 : R) n ↔ n = 0 ∨ n = -1 ∨ n = -2 := by
  rw [isEqC3_iff_polyP3, polyP3_apply, ← prod4_eq_zero_iff]
  constructor <;> intro h <;> linear_combination h

/-- Characterization of `(C3)` solutions for `m = -1/2` over any characteristic-zero field. -/
theorem isEqC3_neg_half_iff {R : Type*} [Field R] [CharZero R] (n : R) :
    IsEqC3 (-1 / 2 : R) n ↔ n = 0 ∨ n = -1 ∨ n = -2 := by
  rw [isEqC3_iff_polyP3, polyP3_apply, ← prod4_eq_zero_iff]
  constructor <;> intro h <;> linear_combination h

/-- Constant term `q` of the depressed cubic `(n + 1)^3 - (n + 1) + q = 0` for `(C3)`. -/
def qDepC3 (m : ℝ) : ℝ := -(2 * (m + 1) ^ 3 - 3 * (m + 1) ^ 2 + (m + 1))

@[simp] theorem qDepC3_apply (m : ℝ) :
    qDepC3 m = -(2 * (m + 1) ^ 3 - 3 * (m + 1) ^ 2 + (m + 1)) := by rw [qDepC3]

/-- The radical parameter `A(m) = 27(m+1) - 81(m+1)^2 + 54(m+1)^3` for `(C3)`. -/
def c3A (m : ℝ) : ℝ := 27 * (m + 1) - 81 * (m + 1) ^ 2 + 54 * (m + 1) ^ 3

theorem c3A_def : c3A = fun m : ℝ ↦ 27 * (m + 1) - 81 * (m + 1) ^ 2 + 54 * (m + 1) ^ 3 := by
  funext m; rw [c3A]

@[simp] theorem c3A_apply (m : ℝ) :
    c3A m = 27 * (m + 1) - 81 * (m + 1) ^ 2 + 54 * (m + 1) ^ 3 := by rw [c3A]

/-- The square-root term `B(m)` in Cardano's formula for `(C3)`. -/
noncomputable def c3B (m : ℝ) : ℝ :=
  Real.sqrt (-108 + 729 * (m + 1 - 3 * (m + 1) ^ 2 + 2 * (m + 1) ^ 3) ^ 2)

theorem c3B_def : c3B = fun m : ℝ ↦
    Real.sqrt (-108 + 729 * (m + 1 - 3 * (m + 1) ^ 2 + 2 * (m + 1) ^ 3) ^ 2) := by
  funext m; rw [c3B]

@[simp] theorem c3B_apply (m : ℝ) :
    c3B m = Real.sqrt (-108 + 729 * (m + 1 - 3 * (m + 1) ^ 2 + 2 * (m + 1) ^ 3) ^ 2) := by
  rw [c3B]

/-- Explicit Cardano radical formula `c3Sol m` for `n + 1` solving `(C3)`. -/
noncomputable def c3Sol (m : ℝ) : ℝ :=
  (2 : ℝ) ^ ((1 : ℝ) / 3) / Real.signedCbrt (c3A m + c3B m) +
    Real.signedCbrt (c3A m + c3B m) / (3 * (2 : ℝ) ^ ((1 : ℝ) / 3))

theorem c3Sol_def : c3Sol = fun m : ℝ ↦
    (2 : ℝ) ^ ((1 : ℝ) / 3) / Real.signedCbrt (c3A m + c3B m) +
      Real.signedCbrt (c3A m + c3B m) / (3 * (2 : ℝ) ^ ((1 : ℝ) / 3)) := by
  funext m; rw [c3Sol]

@[simp] theorem c3Sol_apply (m : ℝ) : c3Sol m =
    (2 : ℝ) ^ ((1 : ℝ) / 3) / Real.signedCbrt (c3A m + c3B m) +
      Real.signedCbrt (c3A m + c3B m) / (3 * (2 : ℝ) ^ ((1 : ℝ) / 3)) := by rw [c3Sol]

/-- Equivalence between `(C3)` and `depressedCubic (-1) (qDepC3 m) (n + 1) = 0`. -/
theorem isEqC3_iff_depressedCubic (m n : ℝ) :
    IsEqC3 m n ↔ Real.depressedCubic (-1) (qDepC3 m) (n + 1) = 0 := by
  rw [isEqC3_iff_polyP3, polyP3_apply, Real.depressedCubic_def, qDepC3_apply]
  constructor <;> intro h
  · linear_combination (1 / 4 : ℝ) * h
  · linear_combination 4 * h

/-- Exact proportionality between the `(C3)` radicand and the depressed cubic discriminant. -/
theorem c3_radicand_eq_neg_discriminant (m : ℝ) :
    -108 + 729 * qDepC3 m ^ 2 = -27 * Real.depressedCubicDiscriminant (-1) (qDepC3 m) := by
  rw [Real.depressedCubicDiscriminant_def, qDepC3_apply]; ring

/-- Sharp negativity criterion for the `(C3)` depressed cubic discriminant. -/
theorem c3_discriminant_neg_iff (m : ℝ) :
    Real.depressedCubicDiscriminant (-1) (qDepC3 m) < 0 ↔
      4 < 27 * ((m + 1) - 3 * (m + 1) ^ 2 + 2 * (m + 1) ^ 3) ^ 2 := by
  rw [Real.depressedCubicDiscriminant_def, qDepC3_apply]; constructor <;> intro h <;> linarith

/-- The square-root radicand in the `(C3)` formula is negative at `m = 0` (`m + 1 = 1 > 0`). -/
theorem prop3_1_radicand_neg_at_zero :
    -108 + 729 * ((0 + 1 : ℝ) - 3 * (0 + 1) ^ 2 + 2 * (0 + 1) ^ 3) ^ 2 < 0 := by norm_num

/-- At `m = 0` (`m + 1 = 1 > 0`), `(C3)` admits three distinct real roots `-2, -1, 0`. -/
theorem prop3_1_three_roots_at_zero :
    IsEqC3 (0 : ℝ) (-2) ∧ IsEqC3 (0 : ℝ) (-1) ∧ IsEqC3 (0 : ℝ) 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [isEqC3_zero_iff] <;> simp

/-- At `m = -1 / 4` (`m + 1 = 3 / 4 > 0`), the radicand in `(3.3)` is strictly negative and
even the totalized real expression `c3Sol (-1 / 4) - 1` fails `(C3)`. -/
theorem prop3_1_formula_false_at_neg_quarter :
    0 < (-1 / 4 : ℝ) + 1 ∧
      -108 + 729 * ((-1 / 4 + 1 : ℝ) - 3 * (-1 / 4 + 1) ^ 2 + 2 * (-1 / 4 + 1) ^ 3) ^ 2 < 0 ∧
      ¬ IsEqC3 (-1 / 4 : ℝ) (c3Sol (-1 / 4) - 1) := by
  refine ⟨by norm_num, by norm_num, fun h ↦ ?_⟩
  rw [isEqC3_iff_depressedCubic, sub_add_cancel, Real.depressedCubic_def, qDepC3_apply] at h
  have hB : c3B (-1 / 4) = 0 := by
    rw [c3B_apply]; exact Real.sqrt_eq_zero_of_nonpos (by norm_num)
  have hA : c3A (-1 / 4) = -81 / 32 := by rw [c3A_apply]; norm_num
  set r2 : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have hr2 : r2 ^ 3 = 2 := by
    dsimp [r2]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hr2_ne : r2 ≠ 0 := by dsimp [r2]; positivity
  set t : ℝ := Real.signedCbrt (-81 / 32 : ℝ)
  have ht3 : t ^ 3 = -81 / 32 := Real.signedCbrt_pow_three _
  have ht_ne : t ≠ 0 := mt Real.signedCbrt_eq_zero_iff.mp (by norm_num)
  have hsol : c3Sol (-1 / 4) = r2 / t + t / (3 * r2) := by
    rw [c3Sol_apply, hA, hB, add_zero]
  have hid : (r2 / t + t / (3 * r2)) ^ 3 + -1 * (r2 / t + t / (3 * r2)) +
      -(2 * (-1 / 4 + 1 : ℝ) ^ 3 - 3 * (-1 / 4 + 1) ^ 2 + (-1 / 4 + 1)) =
      (r2 ^ 3 / t ^ 3 + t ^ 3 / (27 * r2 ^ 3) + 3 / 32) := by
    field_simp [ht_ne, hr2_ne]; ring
  rw [hsol, hid, hr2, ht3] at h
  norm_num at h

/-- For `2 ≤ m + 1`, `(m + 1) - 3(m + 1)^2 + 2(m + 1)^3` is strictly positive. -/
theorem c3_poly_pos_of_two_le {m : ℝ} (hm : 2 ≤ m + 1) :
    0 < (m + 1) - 3 * (m + 1) ^ 2 + 2 * (m + 1) ^ 3 := by
  have h1 : 2 ≤ (m + 1) * ((m + 1) - 1) := by nlinarith
  have h2 : 0 < (m + 1) * ((m + 1) - 1) * (2 * (m + 1) - 1) := by nlinarith
  linarith

/-- For `2 ≤ m + 1`, the sharp threshold `4 < 27 * ((m+1) - 3(m+1)^2 + 2(m+1)^3)^2` holds. -/
theorem c3_threshold_of_two_le {m : ℝ} (hm : 2 ≤ m + 1) :
    4 < 27 * ((m + 1) - 3 * (m + 1) ^ 2 + 2 * (m + 1) ^ 3) ^ 2 := by
  have h1 : 2 ≤ (m + 1) * ((m + 1) - 1) := by nlinarith
  have h2 : 6 ≤ (m + 1) * ((m + 1) - 1) * (2 * (m + 1) - 1) := by nlinarith
  nlinarith

/-- For `2 ≤ m + 1`, `c3A m + c3B m` is strictly positive. -/
theorem c3A_add_c3B_pos_of_two_le {m : ℝ} (hm : 2 ≤ m + 1) : 0 < c3A m + c3B m := by
  have hpos : 0 < c3A m := by rw [c3A_apply]; have := c3_poly_pos_of_two_le hm; linarith
  have hsqrt : 0 ≤ c3B m := by rw [c3B_apply]; exact Real.sqrt_nonneg _
  linarith

/-- Under the sharp discriminant threshold, `c3Sol m` equals `Real.cardanoRoot (-1) (qDepC3 m)`. -/
theorem c3Sol_eq_cardanoRoot {m : ℝ}
    (hm : 4 < 27 * ((m + 1) - 3 * (m + 1) ^ 2 + 2 * (m + 1) ^ 3) ^ 2) :
    c3Sol m = Real.cardanoRoot (-1) (qDepC3 m) := by
  have hΔ := (c3_discriminant_neg_iff m).mpr hm
  set d : ℝ := 3 * (2 : ℝ) ^ ((1 : ℝ) / 3)
  have hd3 : d ^ 3 = 54 := by
    have h2 : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    calc d ^ 3 = 27 * ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by dsimp [d]; ring
      _ = 54 := by rw [h2]; norm_num
  have hcard := cardanoRoot_scaled_sqrt (p := -1) (q := qDepC3 m) (d := d) (k := 54)
    (rad := -108 + 729 * (m + 1 - 3 * (m + 1) ^ 2 + 2 * (m + 1) ^ 3) ^ 2)
    (by norm_num) (by positivity) (by norm_num) hΔ.le (by linarith)
    (by rw [Real.depressedCubicRadicand_def, qDepC3_apply]; ring)
  have hAB : d ^ 3 * (-qDepC3 m / 2) + d ^ 3 / 54 *
      Real.sqrt (-108 + 729 * (m + 1 - 3 * (m + 1) ^ 2 + 2 * (m + 1) ^ 3) ^ 2) =
      c3A m + c3B m := by rw [hd3, qDepC3_apply, c3A_apply, c3B_apply]; ring
  rw [hAB] at hcard; rw [hcard, c3Sol_apply]
  have hterm : -(-1 : ℝ) * d / (3 * Real.signedCbrt (c3A m + c3B m)) =
      (2 : ℝ) ^ ((1 : ℝ) / 3) / Real.signedCbrt (c3A m + c3B m) := by dsimp [d]; ring
  rw [hterm]

/-- Sharp repair of the `(C3)` Cardano resolution under the negative-discriminant threshold. -/
theorem prop3_1_repaired {m : ℝ}
    (hm : 4 < 27 * ((m + 1) - 3 * (m + 1) ^ 2 + 2 * (m + 1) ^ 3) ^ 2) :
    (∃! n : ℝ, IsEqC3 m n) ∧ ∀ n : ℝ, IsEqC3 m n ↔ n + 1 = c3Sol m :=
  existsUnique_of_iff_add_eq fun n ↦ by
    rw [isEqC3_iff_depressedCubic,
      Real.depressedCubic_eq_zero_iff_eq_cardanoRoot_of_discriminant_neg
        ((c3_discriminant_neg_iff m).mpr hm),
      c3Sol_eq_cardanoRoot hm]

/-- Unique `(C3)` solution formula whenever `2 ≤ m + 1`. -/
theorem isEqC3_iff_eq_c3Sol_of_two_le {m : ℝ} (hm : 2 ≤ m + 1) :
    (∃! n : ℝ, IsEqC3 m n) ∧ ∀ n : ℝ, IsEqC3 m n ↔ n + 1 = c3Sol m :=
  prop3_1_repaired (c3_threshold_of_two_le hm)

/-- Half-integer `(C3)` Cardano formula for `q = (2p - 1)(2p)(2p + 1)`. -/
noncomputable def c3HalfSol (q : ℝ) : ℝ :=
  (4 + 3 * Real.signedCbrt (q + Real.sqrt (-64 / 27 + q ^ 2)) ^ 2) /
    (6 * Real.signedCbrt (q + Real.sqrt (-64 / 27 + q ^ 2)))

@[simp] theorem c3HalfSol_apply (q : ℝ) : c3HalfSol q =
    (4 + 3 * Real.signedCbrt (q + Real.sqrt (-64 / 27 + q ^ 2)) ^ 2) /
      (6 * Real.signedCbrt (q + Real.sqrt (-64 / 27 + q ^ 2))) := by rw [c3HalfSol]

/-- On nonnegative inputs, `Real.signedCbrt x ^ 2` agrees with `x ^ (2 / 3 : ℝ)`. -/
theorem signedCbrt_sq_eq_rpow_two_thirds {x : ℝ} (hx : 0 ≤ x) :
    Real.signedCbrt x ^ 2 = x ^ ((2 : ℝ) / 3) := by
  rw [Real.signedCbrt_of_nonneg hx, ← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- Equality between `c3HalfSol q` and `Real.cardanoRoot (-1) (-q / 4)` when `64 / 27 < q ^ 2`. -/
theorem c3HalfSol_eq_cardano {q : ℝ} (hq : 64 / 27 < q ^ 2) :
    c3HalfSol q = Real.cardanoRoot (-1) (-q / 4) := by
  have hΔ : Real.depressedCubicDiscriminant (-1) (-q / 4) < 0 := by
    rw [Real.depressedCubicDiscriminant_def]; linarith
  have hcard := cardanoRoot_scaled_sqrt (p := -1) (q := -q / 4) (d := 2) (k := 8)
    (rad := -64 / 27 + q ^ 2) (by norm_num) (by norm_num) (by norm_num) hΔ.le (by linarith)
    (by rw [Real.depressedCubicRadicand_def]; ring)
  have hAB : (2 : ℝ) ^ 3 * (-(-q / 4) / 2) + (2 : ℝ) ^ 3 / 8 * Real.sqrt (-64 / 27 + q ^ 2) =
      q + Real.sqrt (-64 / 27 + q ^ 2) := by ring
  have hs_ne : Real.signedCbrt (q + Real.sqrt (-64 / 27 + q ^ 2)) ≠ 0 := by
    intro hz
    have hsq : Real.sqrt (-64 / 27 + q ^ 2) = -q := by
      linarith [Real.signedCbrt_eq_zero_iff.mp hz]
    have hsq2 := congrArg (fun x : ℝ ↦ x ^ 2) hsq
    rw [Real.sq_sqrt (by linarith)] at hsq2; linarith
  rw [hAB] at hcard; rw [hcard, c3HalfSol_apply]; field_simp [hs_ne]; ring

/-- Half-integer `(C3)` resolution under the sharp discriminant threshold `64 / 27 < q^2`. -/
theorem isEqC3_half_iff_c3HalfSol {p : ℝ}
    (hp : 64 / 27 < ((2 * p - 1) * (2 * p) * (2 * p + 1)) ^ 2) :
    (∃! n : ℝ, IsEqC3 (p - 1 / 2) n) ∧ ∀ n : ℝ, IsEqC3 (p - 1 / 2) n ↔
      n + 1 = c3HalfSol ((2 * p - 1) * (2 * p) * (2 * p + 1)) := by
  set q := (2 * p - 1) * (2 * p) * (2 * p + 1)
  have hΔ : Real.depressedCubicDiscriminant (-1) (-q / 4) < 0 := by
    rw [Real.depressedCubicDiscriminant_def]; linarith
  refine existsUnique_of_iff_add_eq fun n ↦ ?_
  have heq : IsEqC3 (p - 1 / 2) n ↔ Real.depressedCubic (-1) (-q / 4) (n + 1) = 0 := by
    rw [isEqC3_half_iff, Real.depressedCubic_def]
    constructor <;> intro h
    · linear_combination (1 / 4 : ℝ) * h
    · linear_combination 4 * h
  rw [heq, Real.depressedCubic_eq_zero_iff_eq_cardanoRoot_of_discriminant_neg hΔ,
    c3HalfSol_eq_cardano hp]

/-- Half-integer `(C3)` resolution for all `1 ≤ p`. -/
theorem isEqC3_half_of_one_le {p : ℝ} (hp : 1 ≤ p) :
    (∃! n : ℝ, IsEqC3 (p - 1 / 2) n) ∧ ∀ n : ℝ, IsEqC3 (p - 1 / 2) n ↔
      n + 1 = c3HalfSol ((2 * p - 1) * (2 * p) * (2 * p + 1)) := by
  have h1 : 2 ≤ (2 * p - 1) * (2 * p) := by nlinarith
  have hge : 6 ≤ (2 * p - 1) * (2 * p) * (2 * p + 1) := by nlinarith
  exact isEqC3_half_iff_c3HalfSol (by nlinarith)

/-- Inverse check: evaluating `c3HalfSol` at `q = 4n(n+1)(n+2)` recovers `n + 1` for `1 ≤ n`. -/
theorem c3HalfSol_inverse_check {n : ℝ} (hn : 1 ≤ n) :
    c3HalfSol (4 * n * (n + 1) * (n + 2)) = n + 1 := by
  set q := 4 * n * (n + 1) * (n + 2)
  have h1 : 8 ≤ 4 * n * (n + 1) := by nlinarith
  have hq : 24 ≤ q := by dsimp [q]; nlinarith
  have hq2 : 64 / 27 < q ^ 2 := by nlinarith
  have hΔ : Real.depressedCubicDiscriminant (-1) (-q / 4) < 0 := by
    rw [Real.depressedCubicDiscriminant_def]; linarith
  have hroot : Real.depressedCubic (-1) (-q / 4) (n + 1) = 0 := by
    rw [Real.depressedCubic_def]; dsimp [q]; ring
  rw [c3HalfSol_eq_cardano hq2]
  exact ((Real.depressedCubic_eq_zero_iff_eq_cardanoRoot_of_discriminant_neg hΔ _).mp hroot).symm

/-! ### Section 3d: `6`-Simplicial Equation `(C6)` and Cardano Resolution -/

/-- Factored form `(u - 1)(u - 9)(u - 25) - 2v(v - 4)(v - 16)` of `polyC6Reduced u v`. -/
theorem polyC6Reduced_eq_factored {R : Type*} [CommRing R] (u v : R) :
    polyC6Reduced u v = (u - 1) * (u - 9) * (u - 25) - 2 * v * (v - 4) * (v - 16) := by
  rw [polyC6Reduced_apply]; ring

/-- Equivalence between `(C6)` and `polyC6Reduced ((2n+5)^2) ((2m+4)^2) = 0`. -/
theorem isEqC6_iff_polyC6Reduced {R : Type*} [Field R] [CharZero R] (m n : R) :
    IsEqC6 m n ↔ polyC6Reduced ((2 * n + 5) ^ 2) ((2 * m + 4) ^ 2) = 0 := by
  rw [isEqC6_iff_polyP6, polyP6_eq_polyC6Reduced]

/-- Integer solutions `(0, 0)`, `(1, 1)`, and `(10, 11)` of `(C6)`. -/
theorem isEqC6_trivial_pairs : IsEqCkNat 6 0 0 ∧ IsEqCkNat 6 1 1 ∧ IsEqCkNat 6 10 11 := by
  simp only [isEqCkNat_def]; decide

/-- Boundary zero-roots `{1, 9, 25} × {0, 4, 16}` of `polyC6Reduced`. -/
theorem polyC6Reduced_boundary_roots {R : Type*} [CommRing R] {u v : R}
    (hu : u = 1 ∨ u = 9 ∨ u = 25) (hv : v = 0 ∨ v = 4 ∨ v = 16) :
    polyC6Reduced u v = 0 := by
  rw [polyC6Reduced_eq_factored]
  have h1 : (u - 1) * (u - 9) * (u - 25) = 0 := by rcases hu with rfl | rfl | rfl <;> ring
  have h2 : 2 * v * (v - 4) * (v - 16) = 0 := by rcases hv with rfl | rfl | rfl <;> ring
  rw [h1, h2, sub_zero]

/-- Constant term `q` of the depressed cubic for `(C6)` under `v = w + 20 / 3`. -/
noncomputable def qDepC6 (u : ℝ) : ℝ := -(2885 + 27 * u * (259 + (-35 + u) * u)) / 54

@[simp] theorem qDepC6_apply (u : ℝ) :
    qDepC6 u = -(2885 + 27 * u * (259 + (-35 + u) * u)) / 54 := by rw [qDepC6]

/-- Radical parameter `A(u)` in Cardano's formula for `(C6)`. -/
def c6A (u : ℝ) : ℝ := 5770 + 13986 * u - 1890 * u ^ 2 + 54 * u ^ 3

@[simp] theorem c6A_apply (u : ℝ) :
    c6A u = 5770 + 13986 * u - 1890 * u ^ 2 + 54 * u ^ 3 := by rw [c6A]

/-- Square-root term `B(u)` in Cardano's formula for `(C6)`. -/
noncomputable def c6B (u : ℝ) : ℝ :=
  2 * Real.sqrt (-143982592 + (2885 + 27 * u * (259 + (-35 + u) * u)) ^ 2)

@[simp] theorem c6B_apply (u : ℝ) : c6B u =
    2 * Real.sqrt (-143982592 + (2885 + 27 * u * (259 + (-35 + u) * u)) ^ 2) := by rw [c6B]

/-- Explicit Cardano radical formula `c6Sol u` for `v` solving `polyC6Reduced u v = 0`. -/
noncomputable def c6Sol (u : ℝ) : ℝ :=
  20 / 3 + 416 / (3 * Real.signedCbrt (c6A u + c6B u)) + Real.signedCbrt (c6A u + c6B u) / 6

@[simp] theorem c6Sol_apply (u : ℝ) : c6Sol u =
    20 / 3 + 416 / (3 * Real.signedCbrt (c6A u + c6B u)) +
      Real.signedCbrt (c6A u + c6B u) / 6 := by rw [c6Sol]

/-- Counterexample refuting unconditional uniqueness and positivity of the `(C6)` radical
formula at `u = 1 > 0`. -/
theorem prop3_3_counterexample :
    0 < (1 : ℝ) ∧ polyC6Reduced (1 : ℝ) 4 = 0 ∧ polyC6Reduced (1 : ℝ) 16 = 0 ∧
      (4 : ℝ) ≠ 16 ∧
      -143982592 + (2885 + 27 * (1 : ℝ) * (259 + (-35 + 1) * 1)) ^ 2 < 0 := by
  refine ⟨by norm_num, ?_, ?_, by norm_num, by norm_num⟩
  · exact polyC6Reduced_boundary_roots (Or.inl rfl) (Or.inr (Or.inl rfl))
  · exact polyC6Reduced_boundary_roots (Or.inl rfl) (Or.inr (Or.inr rfl))

/-- At `u = 25`, the square-root radicand in the `(C6)` Cardano formula is also negative. -/
theorem prop3_3_radicand_neg_at_25 :
    -143982592 + (2885 + 27 * (25 : ℝ) * (259 + (-35 + 25) * 25)) ^ 2 < 0 := by norm_num

/-- Depressed cubic shift `v = w + 20 / 3` for `polyC6Reduced u v`. -/
theorem polyC6Reduced_shift (u w : ℝ) :
    polyC6Reduced u (w + 20 / 3) = -2 * Real.depressedCubic (-208 / 3) (qDepC6 u) w := by
  rw [polyC6Reduced_apply, Real.depressedCubic_def, qDepC6_apply]; ring

/-- Sharp negativity criterion for the `(C6)` depressed cubic discriminant. -/
theorem c6_discriminant_neg_iff (u : ℝ) :
    Real.depressedCubicDiscriminant (-208 / 3) (qDepC6 u) < 0 ↔
      143982592 < (2885 + 27 * u * (259 + (-35 + u) * u)) ^ 2 := by
  rw [Real.depressedCubicDiscriminant_def, qDepC6_apply]; constructor <;> intro h <;> linarith

/-- Under the sharp discriminant threshold, `c6Sol u` equals `20 / 3 + cardanoRoot`. -/
theorem c6Sol_eq_cardanoRoot {u : ℝ}
    (hu : 143982592 < (2885 + 27 * u * (259 + (-35 + u) * u)) ^ 2) :
    c6Sol u = 20 / 3 + Real.cardanoRoot (-208 / 3) (qDepC6 u) := by
  have hΔ := (c6_discriminant_neg_iff u).mpr hu
  have hcard := cardanoRoot_scaled_sqrt (p := -208 / 3) (q := qDepC6 u) (d := 6) (k := 108)
    (rad := -143982592 + (2885 + 27 * u * (259 + (-35 + u) * u)) ^ 2)
    (by norm_num) (by norm_num) (by norm_num) hΔ.le (by linarith)
    (by rw [Real.depressedCubicRadicand_def, qDepC6_apply]; ring)
  have hAB : (6 : ℝ) ^ 3 * (-qDepC6 u / 2) + (6 : ℝ) ^ 3 / 108 *
      Real.sqrt (-143982592 + (2885 + 27 * u * (259 + (-35 + u) * u)) ^ 2) =
      c6A u + c6B u := by rw [qDepC6_apply, c6A_apply, c6B_apply]; ring
  rw [hAB] at hcard; rw [hcard, c6Sol_apply]; ring

/-- Sharp repair of the `(C6)` Cardano resolution under the negative-discriminant threshold. -/
theorem prop3_3_repaired {u : ℝ}
    (hu : 143982592 < (2885 + 27 * u * (259 + (-35 + u) * u)) ^ 2) :
    (∃! v : ℝ, polyC6Reduced u v = 0) ∧ ∀ v : ℝ, polyC6Reduced u v = 0 ↔ v = c6Sol u := by
  have hΔ := (c6_discriminant_neg_iff u).mpr hu
  have h := existsUnique_of_iff_add_eq (P := fun v ↦ polyC6Reduced u v = 0)
    (c := -(20 / 3)) (r := c6Sol u - 20 / 3) fun v ↦ by
      have hshift : polyC6Reduced u v =
          -2 * Real.depressedCubic (-208 / 3) (qDepC6 u) (v - 20 / 3) := by
        simpa [sub_add_cancel] using polyC6Reduced_shift u (v - 20 / 3)
      rw [hshift, mul_eq_zero, or_iff_right_of_imp (fun h ↦ by norm_num at h),
        Real.depressedCubic_eq_zero_iff_eq_cardanoRoot_of_discriminant_neg hΔ,
        c6Sol_eq_cardanoRoot hu]
      constructor <;> intro h' <;> linarith
  exact ⟨h.1, fun v ↦ ⟨fun hv ↦ by linarith [(h.2 v).mp hv], fun hv ↦ (h.2 v).mpr (by linarith)⟩⟩

/-- For `26 ≤ u`, the cubic factor `(u - 1)(u - 9)(u - 25)` is strictly positive. -/
theorem c6_poly_pos_of_26_le {u : ℝ} (hu : 26 ≤ u) : 0 < (u - 1) * (u - 9) * (u - 25) := by
  have h1 : 0 < (u - 1) * (u - 9) := by nlinarith
  nlinarith

/-- For `26 ≤ u`, the `(C6)` discriminant threshold holds strictly. -/
theorem c6_threshold_of_26_le {u : ℝ} (hu : 26 ≤ u) :
    143982592 < (2885 + 27 * u * (259 + (-35 + u) * u)) ^ 2 := by
  have h1 : 425 ≤ (u - 1) * (u - 9) := by nlinarith
  have hlow : 425 ≤ (u - 1) * (u - 9) * (u - 25) := by nlinarith
  have hid : 2885 + 27 * u * (259 + (-35 + u) * u) =
      27 * ((u - 1) * (u - 9) * (u - 25)) + 8960 := by ring
  nlinarith

/-- For `26 ≤ u`, the unique real root `c6Sol u` is strictly positive. -/
theorem c6Sol_pos_of_26_le {u : ℝ} (hu : 26 ≤ u) : 0 < c6Sol u := by
  have hroot := ((prop3_3_repaired (c6_threshold_of_26_le hu)).2 (c6Sol u)).mpr rfl
  rw [polyC6Reduced_eq_factored] at hroot
  have hpos := c6_poly_pos_of_26_le hu
  by_contra hle
  have hle' : c6Sol u ≤ 0 := le_of_not_gt hle
  have h1 : 0 ≤ c6Sol u * (c6Sol u - 4) := by nlinarith
  have h2v : 2 * c6Sol u * (c6Sol u - 4) * (c6Sol u - 16) ≤ 0 := by nlinarith
  linarith

/-- For `26 ≤ u`, `polyC6Reduced u v = 0` has a unique positive real solution `v`. -/
theorem prop3_3_pos_unique_of_26_le {u : ℝ} (hu : 26 ≤ u) :
    ∃! v : ℝ, 0 < v ∧ polyC6Reduced u v = 0 := by
  have hrep := prop3_3_repaired (c6_threshold_of_26_le hu)
  exact ⟨c6Sol u, ⟨c6Sol_pos_of_26_le hu, (hrep.2 _).mpr rfl⟩,
    fun v ⟨_, hv⟩ ↦ (hrep.2 v).mp hv⟩

/-! ### Section 4: Quartiles `(Q13)`, `(Q33)`, `(Q14)`, `(Q34)`, `(Q36)` -/

/-- Depressed cubic constant term `q` for `(Q13)` under `m + 1 = k + 1/4`. -/
noncomputable def q13Param (k : ℝ) : ℝ := -(4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) + 3) / 8

@[simp] theorem q13Param_apply (k : ℝ) :
    q13Param k = -(4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) + 3) / 8 := by rw [q13Param]

/-- Depressed cubic constant term `q` for `(Q33)` under `m + 1 = k - 1/4`. -/
noncomputable def q33Param (k : ℝ) : ℝ := -(4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) - 3) / 24

@[simp] theorem q33Param_apply (k : ℝ) :
    q33Param k = -(4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) - 3) / 24 := by rw [q33Param]

/-- Explicit Cardano radical formula `q13Sol k` for `n + 1` in `(Q13)`. -/
noncomputable def q13Sol (k : ℝ) : ℝ :=
  4 / Real.signedCbrt (108 * (4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) + 3) +
      12 * Real.sqrt (81 * (4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) + 3) ^ 2 - 768)) +
    Real.signedCbrt (108 * (4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) + 3) +
      12 * Real.sqrt (81 * (4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) + 3) ^ 2 - 768)) / 12

@[simp] theorem q13Sol_apply (k : ℝ) : q13Sol k =
    4 / Real.signedCbrt (108 * (4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) + 3) +
        12 * Real.sqrt (81 * (4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) + 3) ^ 2 - 768)) +
      Real.signedCbrt (108 * (4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) + 3) +
        12 * Real.sqrt (81 * (4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) + 3) ^ 2 - 768)) / 12 := by
  rw [q13Sol]

/-- Explicit Cardano radical formula `q33Sol k` for `n + 1` in `(Q33)`. -/
noncomputable def q33Sol (k : ℝ) : ℝ :=
  4 / Real.signedCbrt (36 * (4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) - 3) +
      12 * Real.sqrt (9 * (4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) - 3) ^ 2 - 768)) +
    Real.signedCbrt (36 * (4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) - 3) +
      12 * Real.sqrt (9 * (4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) - 3) ^ 2 - 768)) / 12

@[simp] theorem q33Sol_apply (k : ℝ) : q33Sol k =
    4 / Real.signedCbrt (36 * (4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) - 3) +
        12 * Real.sqrt (9 * (4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) - 3) ^ 2 - 768)) +
      Real.signedCbrt (36 * (4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) - 3) +
        12 * Real.sqrt (9 * (4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) - 3) ^ 2 - 768)) / 12 := by
  rw [q33Sol]

/-- Equivalence between `(4.1)` and `depressedCubic (-1) (q13Param k) (n + 1) = 0`. -/
theorem four_one_iff_depressedCubic (k n : ℝ) :
    8 * (n + 1) ^ 3 = 4 * (2 * k - 1) ^ 3 + 8 * (n + 1) - 7 * (2 * k - 1) + 3 ↔
      Real.depressedCubic (-1) (q13Param k) (n + 1) = 0 := by
  rw [Real.depressedCubic_def, q13Param_apply]
  constructor <;> intro h
  · linear_combination (1 / 8 : ℝ) * h
  · linear_combination 8 * h

/-- Equivalence between `(4.2)` and `depressedCubic (-1) (q33Param k) (n + 1) = 0`. -/
theorem four_two_iff_depressedCubic (k n : ℝ) :
    24 * (n + 1) ^ 3 = 4 * (2 * k - 1) ^ 3 + 24 * (n + 1) - 7 * (2 * k - 1) - 3 ↔
      Real.depressedCubic (-1) (q33Param k) (n + 1) = 0 := by
  rw [Real.depressedCubic_def, q33Param_apply]
  constructor <;> intro h
  · linear_combination (1 / 24 : ℝ) * h
  · linear_combination 24 * h

/-- For `2 ≤ k`, the depressed cubic discriminant of `(Q13)` is strictly negative. -/
theorem q13_discriminant_neg {k : ℝ} (hk : 2 ≤ k) :
    Real.depressedCubicDiscriminant (-1) (q13Param k) < 0 := by
  rw [Real.depressedCubicDiscriminant_def, q13Param_apply]
  have h1 : 10 ≤ ((2 * k - 1) - 1) * (2 * (2 * k - 1) - 1) := by nlinarith
  have h2 : 90 ≤ ((2 * k - 1) - 1) * (2 * (2 * k - 1) - 1) * (2 * (2 * k - 1) + 3) := by
    nlinarith
  have hfac : 4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) + 3 =
      ((2 * k - 1) - 1) * (2 * (2 * k - 1) - 1) * (2 * (2 * k - 1) + 3) := by ring
  nlinarith

/-- For `2 ≤ k`, the depressed cubic discriminant of `(Q33)` is strictly negative. -/
theorem q33_discriminant_neg {k : ℝ} (hk : 2 ≤ k) :
    Real.depressedCubicDiscriminant (-1) (q33Param k) < 0 := by
  rw [Real.depressedCubicDiscriminant_def, q33Param_apply]
  have h1 : 28 ≤ ((2 * k - 1) + 1) * (2 * (2 * k - 1) + 1) := by nlinarith
  have h2 : 84 ≤ ((2 * k - 1) + 1) * (2 * (2 * k - 1) + 1) * (2 * (2 * k - 1) - 3) := by
    nlinarith
  have hfac : 4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) - 3 =
      ((2 * k - 1) + 1) * (2 * (2 * k - 1) + 1) * (2 * (2 * k - 1) - 3) := by ring
  nlinarith

/-- For `2 ≤ k`, `q13Sol k` equals `Real.cardanoRoot (-1) (q13Param k)`. -/
theorem q13Sol_eq_cardanoRoot {k : ℝ} (hk : 2 ≤ k) :
    q13Sol k = Real.cardanoRoot (-1) (q13Param k) := by
  have hΔ := q13_discriminant_neg hk
  have hrad : 0 ≤ 81 * (4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) + 3) ^ 2 - 768 := by
    rw [Real.depressedCubicDiscriminant_def, q13Param_apply] at hΔ; linarith
  have hcard := cardanoRoot_scaled_sqrt (p := -1) (q := q13Param k) (d := 12) (k := 144)
    (rad := 81 * (4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) + 3) ^ 2 - 768)
    (by norm_num) (by norm_num) (by norm_num) hΔ.le hrad
    (by rw [Real.depressedCubicRadicand_def, q13Param_apply]; ring)
  have hAB : (12 : ℝ) ^ 3 * (-q13Param k / 2) + (12 : ℝ) ^ 3 / 144 *
      Real.sqrt (81 * (4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) + 3) ^ 2 - 768) =
      108 * (4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) + 3) +
        12 * Real.sqrt (81 * (4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) + 3) ^ 2 - 768) := by
    rw [q13Param_apply]; ring
  rw [hAB] at hcard; rw [hcard, q13Sol_apply]; ring

/-- For `2 ≤ k`, `q33Sol k` equals `Real.cardanoRoot (-1) (q33Param k)`. -/
theorem q33Sol_eq_cardanoRoot {k : ℝ} (hk : 2 ≤ k) :
    q33Sol k = Real.cardanoRoot (-1) (q33Param k) := by
  have hΔ := q33_discriminant_neg hk
  have hrad : 0 ≤ 9 * (4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) - 3) ^ 2 - 768 := by
    rw [Real.depressedCubicDiscriminant_def, q33Param_apply] at hΔ; linarith
  have hcard := cardanoRoot_scaled_sqrt (p := -1) (q := q33Param k) (d := 12) (k := 144)
    (rad := 9 * (4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) - 3) ^ 2 - 768)
    (by norm_num) (by norm_num) (by norm_num) hΔ.le hrad
    (by rw [Real.depressedCubicRadicand_def, q33Param_apply]; ring)
  have hAB : (12 : ℝ) ^ 3 * (-q33Param k / 2) + (12 : ℝ) ^ 3 / 144 *
      Real.sqrt (9 * (4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) - 3) ^ 2 - 768) =
      36 * (4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) - 3) +
        12 * Real.sqrt (9 * (4 * (2 * k - 1) ^ 3 - 7 * (2 * k - 1) - 3) ^ 2 - 768) := by
    rw [q33Param_apply]; ring
  rw [hAB] at hcard; rw [hcard, q33Sol_apply]; ring

/-- Cardano resolution of `(Q13)` for `2 ≤ k`. -/
theorem prop4_1_q13 {k : ℝ} (hk : 2 ≤ k) :
    (∃! n : ℝ, IsEqQ13 (k - 3 / 4) n) ∧ ∀ n : ℝ, IsEqQ13 (k - 3 / 4) n ↔ n + 1 = q13Sol k :=
  existsUnique_of_iff_add_eq fun n ↦ by
    rw [isEqQ13_iff_four_one, four_one_iff_depressedCubic,
      Real.depressedCubic_eq_zero_iff_eq_cardanoRoot_of_discriminant_neg (q13_discriminant_neg hk),
      q13Sol_eq_cardanoRoot hk]

/-- Cardano resolution of `(Q33)` for `2 ≤ k`. -/
theorem prop4_1_q33 {k : ℝ} (hk : 2 ≤ k) :
    (∃! n : ℝ, IsEqQ33 (k - 5 / 4) n) ∧ ∀ n : ℝ, IsEqQ33 (k - 5 / 4) n ↔ n + 1 = q33Sol k :=
  existsUnique_of_iff_add_eq fun n ↦ by
    rw [isEqQ33_iff_four_two, four_two_iff_depressedCubic,
      Real.depressedCubic_eq_zero_iff_eq_cardanoRoot_of_discriminant_neg (q33_discriminant_neg hk),
      q33Sol_eq_cardanoRoot hk]

/-- At `k = 1`, `(4.1)` reduces to `n(n+1)(n+2) = 0` and admits three real roots `-2, -1, 0`. -/
theorem four_one_three_roots_at_one :
    IsEqQ13 (1 - 3 / 4 : ℝ) (-2) ∧ IsEqQ13 (1 - 3 / 4 : ℝ) (-1) ∧ IsEqQ13 (1 - 3 / 4 : ℝ) 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [isEqQ13_iff_four_one] <;> norm_num

/-- Disproof of the unedited polynomial reductions claimed for `(Q14)`. -/
theorem q14_paper_formula_false :
    (IsEqQ14 (0 : ℝ) 0 ∧ (2 * (0 : ℝ) + 3) ^ 4 - 10 * (2 * (0 : ℝ) + 3) ^ 2 + 9 ≠
      4 * (2 * (0 : ℝ) + 3 / 2) ^ 4 + 106 * (2 * (0 : ℝ) + 3 / 2) ^ 2 +
        2772 * (2 * (0 : ℝ) + 3 / 2) + 23409 / 4) ∧
    (IsEqQ14 ((9 / 4 : ℝ) - 9 / 4) 0 ∧ (2 * (0 : ℝ) + 3) ^ 4 - 10 * (2 * (0 : ℝ) + 3) ^ 2 ≠
      4 * (2 * (9 / 4 : ℝ) - 3) ^ 4 + 106 * (2 * (9 / 4 : ℝ) - 3) ^ 2 +
        2772 * (2 * (9 / 4 : ℝ) - 3) + 23409 / 4) ∧
    (4 * (2 * (2 : ℝ) - 3) ^ 4 + 106 * (2 * (2 : ℝ) - 3) ^ 2 + 2772 * (2 * (2 : ℝ) - 3) +
        23409 / 4 ≠
      4 * (2 * (2 : ℝ) - 3) ^ 4 - 22 * (2 * (2 : ℝ) - 3) ^ 2 +
        12 * (2 * (2 : ℝ) - 3) + 9 / 4) := by
  refine ⟨⟨?_, by norm_num⟩, ⟨?_, by norm_num⟩, by norm_num⟩ <;>
    rw [isEqQ14_iff_repaired] <;> norm_num

/-- Repaired polynomial reduction for `(Q14)` under `m + 2 = k - 1/4` (`m = k - 9/4`). -/
theorem isEqQ14_iff_four_ten_sub {R : Type*} [Field R] [CharZero R] (k n : R) :
    IsEqQ14 (k - 9 / 4) n ↔ (2 * n + 3) ^ 4 - 10 * (2 * n + 3) ^ 2 =
      4 * (2 * k - 3) ^ 4 - 22 * (2 * k - 3) ^ 2 + 12 * (2 * k - 3) + 9 / 4 := by
  rw [isEqQ14_iff_repaired]; constructor <;> intro h <;> linear_combination h

/-- Repaired polynomial reduction for `(Q14)` under `m + 2 = k + 1/4` (`m = k - 7/4`). -/
theorem isEqQ14_iff_four_ten_add {R : Type*} [Field R] [CharZero R] (k n : R) :
    IsEqQ14 (k - 7 / 4) n ↔ (2 * n + 3) ^ 4 - 10 * (2 * n + 3) ^ 2 =
      4 * (2 * k - 2) ^ 4 - 22 * (2 * k - 2) ^ 2 + 12 * (2 * k - 2) + 9 / 4 := by
  rw [isEqQ14_iff_repaired]; constructor <;> intro h <;> linear_combination h

private lemma q14_no_int_z (z n : ℤ) :
    (2 * (n : ℝ) + 3) ^ 4 - 10 * (2 * (n : ℝ) + 3) ^ 2 ≠
      4 * (z : ℝ) ^ 4 - 22 * (z : ℝ) ^ 2 + 12 * (z : ℝ) + 9 / 4 := by
  intro h
  have h4 : ((4 * ((2 * n + 3) ^ 4 - 10 * (2 * n + 3) ^ 2) : ℤ) : ℝ) =
      ((4 * (4 * z ^ 4 - 22 * z ^ 2 + 12 * z) + 9 : ℤ) : ℝ) := by
    push_cast; linear_combination 4 * h
  have hz := Int.cast_inj.mp h4; omega

/-- Universal non-integrality for `(Q14)` with `m = k - 9/4`. -/
theorem isEqQ14_no_int_sub (k n : ℤ) : ¬ IsEqQ14 ((k : ℝ) - 9 / 4) n := by
  intro h; rw [isEqQ14_iff_four_ten_sub] at h
  exact q14_no_int_z (2 * k - 3) n (by push_cast; exact h)

/-- Universal non-integrality for `(Q14)` with `m = k - 7/4`. -/
theorem isEqQ14_no_int_add (k n : ℤ) : ¬ IsEqQ14 ((k : ℝ) - 7 / 4) n := by
  intro h; rw [isEqQ14_iff_four_ten_add] at h
  exact q14_no_int_z (2 * k - 2) n (by push_cast; exact h)

/-- Disproof of the unedited constant terms `-27/8` and `-81` claimed for `(Q34)`. -/
theorem q34_paper_formula_false :
    (IsEqQ34 (0 : ℝ) 0 ∧ 3 * ((2 * (0 : ℝ) + 3) ^ 4 - 10 * (2 * (0 : ℝ) + 3) ^ 2 + 9) ≠
      4 * ((2 * (0 : ℝ) + 5 / 2) ^ 4 - (11 / 2) * (2 * (0 : ℝ) + 5 / 2) ^ 2 -
        3 * (2 * (0 : ℝ) + 5 / 2) - 27 / 8)) ∧
    (IsEqQ34 ((7 / 4 : ℝ) - 7 / 4) 0 ∧ 6 * (2 * (0 : ℝ) + 3) ^ 4 - 60 * (2 * (0 : ℝ) + 3) ^ 2 ≠
      8 * (2 * (7 / 4 : ℝ) - 1) ^ 4 - 44 * (2 * (7 / 4 : ℝ) - 1) ^ 2 -
        24 * (2 * (7 / 4 : ℝ) - 1) - 81) ∧
    (8 * (2 * (1 : ℝ) - 1) ^ 4 - 44 * (2 * (1 : ℝ) - 1) ^ 2 - 24 * (2 * (1 : ℝ) - 1) - 81 ≠
      8 * (2 * (1 : ℝ) - 1) ^ 4 - 44 * (2 * (1 : ℝ) - 1) ^ 2 -
        24 * (2 * (1 : ℝ) - 1) - 63 / 2) := by
  refine ⟨⟨?_, by norm_num⟩, ⟨?_, by norm_num⟩, by norm_num⟩ <;>
    rw [isEqQ34_iff_repaired] <;> norm_num

/-- Repaired polynomial reduction for `(Q34)` under `m + 2 = k + 1/4` (`m = k - 7/4`). -/
theorem isEqQ34_iff_four_eleven_add {R : Type*} [Field R] [CharZero R] (k n : R) :
    IsEqQ34 (k - 7 / 4) n ↔ 6 * (2 * n + 3) ^ 4 - 60 * (2 * n + 3) ^ 2 =
      8 * (2 * k - 1) ^ 4 - 44 * (2 * k - 1) ^ 2 - 24 * (2 * k - 1) - 63 / 2 := by
  rw [isEqQ34_iff_repaired]; constructor <;> intro h
  · linear_combination 2 * h
  · linear_combination (1 / 2 : R) * h

/-- Repaired polynomial reduction for `(Q34)` under `m + 2 = k - 1/4` (`m = k - 9/4`). -/
theorem isEqQ34_iff_four_eleven_sub {R : Type*} [Field R] [CharZero R] (k n : R) :
    IsEqQ34 (k - 9 / 4) n ↔ 6 * (2 * n + 3) ^ 4 - 60 * (2 * n + 3) ^ 2 =
      8 * (2 * k - 2) ^ 4 - 44 * (2 * k - 2) ^ 2 - 24 * (2 * k - 2) - 63 / 2 := by
  rw [isEqQ34_iff_repaired]; constructor <;> intro h
  · linear_combination 2 * h
  · linear_combination (1 / 2 : R) * h

private lemma q34_no_int_z (z n : ℤ) :
    6 * (2 * (n : ℝ) + 3) ^ 4 - 60 * (2 * (n : ℝ) + 3) ^ 2 ≠
      8 * (z : ℝ) ^ 4 - 44 * (z : ℝ) ^ 2 - 24 * (z : ℝ) - 63 / 2 := by
  intro h
  have h2 : ((12 * (2 * n + 3) ^ 4 - 120 * (2 * n + 3) ^ 2 : ℤ) : ℝ) =
      ((16 * z ^ 4 - 88 * z ^ 2 - 48 * z - 63 : ℤ) : ℝ) := by
    push_cast; linear_combination 2 * h
  have hz := Int.cast_inj.mp h2; omega

/-- Universal non-integrality for `(Q34)` with `m = k - 7/4`. -/
theorem isEqQ34_no_int_add (k n : ℤ) : ¬ IsEqQ34 ((k : ℝ) - 7 / 4) n := by
  intro h; rw [isEqQ34_iff_four_eleven_add] at h
  exact q34_no_int_z (2 * k - 1) n (by push_cast; exact h)

/-- Universal non-integrality for `(Q34)` with `m = k - 9/4`. -/
theorem isEqQ34_no_int_sub (k n : ℤ) : ¬ IsEqQ34 ((k : ℝ) - 9 / 4) n := by
  intro h; rw [isEqQ34_iff_four_eleven_sub] at h
  exact q34_no_int_z (2 * k - 2) n (by push_cast; exact h)

/-- Counterexample showing the index shift `m + 8 = k + 1/4` (`m = k - 31/4`) does not match
`(4.12)` for `(Q36)` at `(k, n) = (0, 0)` or as an equivalence at `(31/4, 0)`. -/
theorem q36_index_shift_counterexample :
    (138240 * (Ring.choose ((0 : ℝ) + 5) 6 -
        (4 / 3 * Ring.choose ((0 : ℝ) - 31 / 4 + 4) 6 +
          Ring.choose ((0 : ℝ) - 31 / 4 + 4) 5)) ≠
      (3 * (2 * (0 : ℝ) + 5) ^ 6 - 105 * (2 * (0 : ℝ) + 5) ^ 4 + 777 * (2 * (0 : ℝ) + 5) ^ 2) -
        (4 * (2 * (0 : ℝ) - 3) ^ 6 - 95 * (2 * (0 : ℝ) - 3) ^ 4 -
          60 * (2 * (0 : ℝ) - 3) ^ 3 + (1939 / 4) * (2 * (0 : ℝ) - 3) ^ 2 +
          (1500 / 4) * (2 * (0 : ℝ) - 3) + 6075 / 16)) ∧
    (IsEqQ36 ((31 / 4 : ℝ) - 31 / 4) 0 ∧
      3 * (2 * (0 : ℝ) + 5) ^ 6 - 105 * (2 * (0 : ℝ) + 5) ^ 4 + 777 * (2 * (0 : ℝ) + 5) ^ 2 ≠
        4 * (2 * (31 / 4 : ℝ) - 3) ^ 6 - 95 * (2 * (31 / 4 : ℝ) - 3) ^ 4 -
          60 * (2 * (31 / 4 : ℝ) - 3) ^ 3 + (1939 / 4) * (2 * (31 / 4 : ℝ) - 3) ^ 2 +
          (1500 / 4) * (2 * (31 / 4 : ℝ) - 3) + 6075 / 16) := by
  refine ⟨?_, ⟨?_, by norm_num⟩⟩
  · simp only [ringChoose_five, ringChoose_six]; norm_num
  · rw [isEqQ36_iff_expanded]; norm_num

/-- Repaired polynomial reduction for `(Q36)` under `m + 4 = k - 1/4` (`m = k - 17/4`). -/
theorem isEqQ36_iff_four_twelve_sub {R : Type*} [Field R] [CharZero R] (k n : R) :
    IsEqQ36 (k - 17 / 4) n ↔
      3 * (2 * n + 5) ^ 6 - 105 * (2 * n + 5) ^ 4 + 777 * (2 * n + 5) ^ 2 =
        4 * (2 * k - 4) ^ 6 - 95 * (2 * k - 4) ^ 4 - 60 * (2 * k - 4) ^ 3 +
          (1939 / 4 : R) * (2 * k - 4) ^ 2 + (1500 / 4 : R) * (2 * k - 4) + 6075 / 16 := by
  rw [isEqQ36_iff_expanded]; constructor <;> intro h <;> linear_combination h

private lemma q36_no_int_z (z n : ℤ) :
    3 * (2 * (n : ℝ) + 5) ^ 6 - 105 * (2 * (n : ℝ) + 5) ^ 4 + 777 * (2 * (n : ℝ) + 5) ^ 2 ≠
      4 * (z : ℝ) ^ 6 - 95 * (z : ℝ) ^ 4 - 60 * (z : ℝ) ^ 3 + (1939 / 4 : ℝ) * (z : ℝ) ^ 2 +
        (1500 / 4 : ℝ) * (z : ℝ) + 6075 / 16 := by
  intro h
  have h16 : ((16 * (3 * (2 * n + 5) ^ 6 - 105 * (2 * n + 5) ^ 4 +
      777 * (2 * n + 5) ^ 2) : ℤ) : ℝ) =
      ((64 * z ^ 6 - 1520 * z ^ 4 - 960 * z ^ 3 + 7756 * z ^ 2 + 6000 * z + 6075 : ℤ) : ℝ) := by
    push_cast; linear_combination 16 * h
  have hz := Int.cast_inj.mp h16; omega

/-- Universal non-integrality for `(Q36)` under `m + 4 = k + 1/4` (`m = k - 15/4`). -/
theorem isEqQ36_no_int_add (k n : ℤ) : ¬ IsEqQ36 ((k : ℝ) - 15 / 4) n := by
  intro h; rw [isEqQ36_iff_four_twelve] at h
  exact q36_no_int_z (2 * k - 3) n (by push_cast; exact h)

/-- Universal non-integrality for `(Q36)` under `m + 4 = k - 1/4` (`m = k - 17/4`). -/
theorem isEqQ36_no_int_sub (k n : ℤ) : ¬ IsEqQ36 ((k : ℝ) - 17 / 4) n := by
  intro h; rw [isEqQ36_iff_four_twelve_sub] at h
  exact q36_no_int_z (2 * k - 4) n (by push_cast; exact h)

end

end Papers.arxiv_2202_03387
