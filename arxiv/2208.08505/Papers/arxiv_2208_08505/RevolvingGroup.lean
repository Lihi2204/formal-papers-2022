module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiko Kawamura, Tobey Mathis,
   "$\Delta$-revolving sequences and self-similar sets in the plane", arXiv:2208.08505,
   https://arxiv.org/abs/2208.08505. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Cayley
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Group.Subgroup.Finsupp
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Revolving Angles, Generator Sets, and the Revolving Group

This module formalizes the group-theoretic and angle-theoretic foundations of $\Delta$-revolving
sequences:

1. **Unit-circle embeddings of real angles**: `Papers.arxiv_2208_08505.angleUnit` embeds `θ : ℝ`
   into `ℂˣ` via `Complex.exp ((θ : ℂ) * Complex.I)`, with algebraic, norm, and unit-kernel
   characterizations.
2. **Revolving angles and orders**: `Papers.arxiv_2208_08505.IsRevolvingAngle` formalizes
   nonzero angles in `(-π, π]` that are rational multiples of `2π`, and
   `Papers.arxiv_2208_08505.revolvingOrder` records the multiplicative order of `angleUnit θ` in
   `ℂˣ`, equal to the reduced denominator of `θ / (2π)`.
3. **Generator sets, the revolving group, and its Cayley digraph**:
   `Papers.arxiv_2208_08505.IsGeneratorSet`, `Papers.arxiv_2208_08505.revolvingSubgroup`,
   `Papers.arxiv_2208_08505.revolvingGroup`, coefficient-bounded power parametrizations,
   finiteness, exact cardinality equal to the LCM of generator orders, and the Cayley digraph
   `Papers.arxiv_2208_08505.revolvingCayleyDigraph`.
4. **Concrete witnesses**: explicit verification for `π / 3`, the 6-element revolving group of
   `{0, π, 2π / 3}`, and non-generator failure for `{0, 2π / 3, 0}`.

## Main declarations

- `Papers.arxiv_2208_08505.angleUnit`, `Papers.arxiv_2208_08505.val_angleUnit`,
  `Papers.arxiv_2208_08505.angleUnit_zero`, `Papers.arxiv_2208_08505.angleUnit_add`,
  `Papers.arxiv_2208_08505.angleUnit_pow`, `Papers.arxiv_2208_08505.angleUnit_zpow`,
  `Papers.arxiv_2208_08505.norm_angleUnit`, `Papers.arxiv_2208_08505.angleUnit_eq_one_iff`
- `Papers.arxiv_2208_08505.IsRevolvingAngle`,
  `Papers.arxiv_2208_08505.isRevolvingAngle_iff_exists_rat`
- `Papers.arxiv_2208_08505.revolvingOrder`, `Papers.arxiv_2208_08505.revolvingOrder_pos_of_rat`,
  `Papers.arxiv_2208_08505.revolvingOrder_eq_of_coprime`,
  `Papers.arxiv_2208_08505.revolvingOrder_eq_of_abs_coprime`,
  `Papers.arxiv_2208_08505.two_le_revolvingOrder_of_isRevolvingAngle`,
  `Papers.arxiv_2208_08505.angleUnit_pow_revolvingOrder`,
  `Papers.arxiv_2208_08505.exp_mul_revolvingOrder`
- `Papers.arxiv_2208_08505.IsGeneratorSet`, `Papers.arxiv_2208_08505.IsGeneratorSet.theta_zero`,
  `Papers.arxiv_2208_08505.IsGeneratorSet.injective`,
  `Papers.arxiv_2208_08505.IsGeneratorSet.exists_rat`,
  `Papers.arxiv_2208_08505.isGeneratorSet_of_mem_Ioc`,
  `Papers.arxiv_2208_08505.IsGeneratorSet.revolvingOrder_zero`,
  `Papers.arxiv_2208_08505.IsGeneratorSet.revolvingOrder_pos`
- `Papers.arxiv_2208_08505.revolvingSubgroup`, `Papers.arxiv_2208_08505.revolvingGroup`,
  `Papers.arxiv_2208_08505.one_mem_revolvingGroup`,
  `Papers.arxiv_2208_08505.mul_mem_revolvingGroup`,
  `Papers.arxiv_2208_08505.inv_mem_revolvingGroup`,
  `Papers.arxiv_2208_08505.exp_angle_mem_revolvingGroup`,
  `Papers.arxiv_2208_08505.zero_notMem_revolvingGroup`,
  `Papers.arxiv_2208_08505.norm_eq_one_of_mem_revolvingGroup`,
  `Papers.arxiv_2208_08505.mem_revolvingGroup_iff_exists_coeff`,
  `Papers.arxiv_2208_08505.mem_revolvingGroup_iff_exists_coeff_zero`,
  `Papers.arxiv_2208_08505.mem_revolvingGroup_iff_exists_coeff_erase_zero`,
  `Papers.arxiv_2208_08505.finite_revolvingSubgroup`,
  `Papers.arxiv_2208_08505.finite_revolvingGroup`,
  `Papers.arxiv_2208_08505.natCard_revolvingSubgroup_eq_lcm`,
  `Papers.arxiv_2208_08505.ncard_revolvingGroup_eq_lcm`,
  `Papers.arxiv_2208_08505.ncard_revolvingGroup_eq_lcm_erase_zero`,
  `Papers.arxiv_2208_08505.ncard_revolvingGroup_eq_lcm_of_coprime`
- `Papers.arxiv_2208_08505.revolvingCayleyDigraph`,
  `Papers.arxiv_2208_08505.revolvingCayleyDigraph_adj`
- `Papers.arxiv_2208_08505.isRevolvingAngle_pi_div_three`,
  `Papers.arxiv_2208_08505.revolvingOrder_pi_div_three`,
  `Papers.arxiv_2208_08505.example27Angles`,
  `Papers.arxiv_2208_08505.isGeneratorSet_example27Angles`,
  `Papers.arxiv_2208_08505.ncard_revolvingGroup_example27Angles`,
  `Papers.arxiv_2208_08505.revolvingGroup_example27Angles_eq`,
  `Papers.arxiv_2208_08505.not_isGeneratorSet_terdragon`

## Source correspondence

- `arXiv:2208.08505v1` (§2 `\label{delta-revolving sequences}`, §3 line 371
  `\label{th:maintheorem}`):
  - Revolving angle & `π / 3`: `Papers.arxiv_2208_08505.IsRevolvingAngle`,
    `Papers.arxiv_2208_08505.isRevolvingAngle_iff_exists_rat`,
    `Papers.arxiv_2208_08505.isRevolvingAngle_pi_div_three`,
    `Papers.arxiv_2208_08505.revolvingOrder_pi_div_three`.
  - Generator set & Terdragon: `Papers.arxiv_2208_08505.IsGeneratorSet`,
    `Papers.arxiv_2208_08505.isGeneratorSet_of_mem_Ioc`,
    `Papers.arxiv_2208_08505.not_isGeneratorSet_terdragon`.
  - Revolving group, `0 ∉ Δ`, `|\Delta| = \mathrm{lcm}(|p_1|, \dots, |p_{m-1}|)`, & Cayley digraph:
    `Papers.arxiv_2208_08505.revolvingSubgroup`, `Papers.arxiv_2208_08505.revolvingGroup`,
    `Papers.arxiv_2208_08505.zero_notMem_revolvingGroup`,
    `Papers.arxiv_2208_08505.mem_revolvingGroup_iff_exists_coeff`,
    `Papers.arxiv_2208_08505.mem_revolvingGroup_iff_exists_coeff_zero`,
    `Papers.arxiv_2208_08505.mem_revolvingGroup_iff_exists_coeff_erase_zero`,
    `Papers.arxiv_2208_08505.ncard_revolvingGroup_eq_lcm`,
    `Papers.arxiv_2208_08505.ncard_revolvingGroup_eq_lcm_erase_zero`,
    `Papers.arxiv_2208_08505.ncard_revolvingGroup_eq_lcm_of_coprime`,
    `Papers.arxiv_2208_08505.revolvingCayleyDigraph`,
    `Papers.arxiv_2208_08505.revolvingCayleyDigraph_adj`.
  - Concrete 6-element example `{0, π, 2π / 3}`: `Papers.arxiv_2208_08505.example27Angles`,
    `Papers.arxiv_2208_08505.isGeneratorSet_example27Angles`,
    `Papers.arxiv_2208_08505.ncard_revolvingGroup_example27Angles`,
    `Papers.arxiv_2208_08505.revolvingGroup_example27Angles_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_08505

open Digraph

section AngleUnit

/-- The unit complex number `exp (i * θ)` associated to a real angle `θ`, viewed in `ℂˣ`. -/
noncomputable def angleUnit (θ : ℝ) : ℂˣ :=
  Units.mk0 (Complex.exp ((θ : ℂ) * Complex.I)) (Complex.exp_ne_zero _)

/-- Definitional unfolding of `Papers.arxiv_2208_08505.angleUnit`. -/
lemma angleUnit_def (θ : ℝ) :
    angleUnit θ = Units.mk0 (Complex.exp ((θ : ℂ) * Complex.I)) (Complex.exp_ne_zero _) :=
  angleUnit.eq_1 θ

/-- Coercion of `angleUnit θ` to `ℂ` equals `Complex.exp ((θ : ℂ) * Complex.I)`. -/
@[simp, grind =] theorem val_angleUnit (θ : ℝ) :
    (angleUnit θ : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [angleUnit_def]; rfl

/-- The angle `0` maps to `1 : ℂˣ`. -/
@[simp] theorem angleUnit_zero : angleUnit 0 = 1 := by
  ext
  simp

/-- Angle addition corresponds to multiplication in `ℂˣ`. -/
@[simp] theorem angleUnit_add (θ₁ θ₂ : ℝ) :
    angleUnit (θ₁ + θ₂) = angleUnit θ₁ * angleUnit θ₂ := by
  ext
  simp [add_mul, Complex.exp_add]

/-- Natural-number powers of `angleUnit θ` scale the angle by `n`. -/
theorem angleUnit_pow (θ : ℝ) (n : ℕ) : angleUnit θ ^ n = angleUnit ((n : ℝ) * θ) := by
  ext
  simp [← Complex.exp_nat_mul, mul_assoc]

/-- Integer powers of `angleUnit θ` scale the angle by `k`. -/
theorem angleUnit_zpow (θ : ℝ) (k : ℤ) : angleUnit θ ^ k = angleUnit ((k : ℝ) * θ) := by
  ext
  simp [← Complex.exp_int_mul, mul_assoc]

/-- Every `angleUnit θ` lies on the unit circle in `ℂ`. -/
theorem norm_angleUnit (θ : ℝ) : ‖(angleUnit θ : ℂ)‖ = 1 := by
  rw [val_angleUnit, Complex.norm_exp_ofReal_mul_I]

/-- `angleUnit θ` equals `1` if and only if `θ` is an integer multiple of `2 * Real.pi`. -/
theorem angleUnit_eq_one_iff (θ : ℝ) :
    angleUnit θ = 1 ↔ ∃ k : ℤ, θ = 2 * Real.pi * k := by
  rw [← Units.val_eq_one, val_angleUnit, Complex.exp_eq_one_iff]
  refine exists_congr fun k ↦ ?_
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  constructor
  · intro h
    have h' : (θ : ℂ) = (k : ℂ) * (2 * Real.pi) := by
      apply mul_right_cancel₀ hI
      simpa [mul_assoc] using h
    exact Complex.ofReal_injective (by simpa [mul_comm, mul_left_comm, mul_assoc] using h')
  · rintro rfl
    push_cast
    ring

end AngleUnit

section RevolvingAngle

/-- A real angle `θ` is a revolving angle if `θ ∈ (-π, π]`, `θ ≠ 0`, and `|θ| = 2π * q / p` for
coprime positive natural numbers `q` and `p`. -/
def IsRevolvingAngle (θ : ℝ) : Prop :=
  θ ∈ Set.Ioc (-Real.pi) Real.pi ∧ θ ≠ 0 ∧
    ∃ (q p : ℕ), 0 < q ∧ 0 < p ∧ Nat.Coprime q p ∧
      |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2208_08505.IsRevolvingAngle`. -/
lemma isRevolvingAngle_def (θ : ℝ) :
    IsRevolvingAngle θ =
      (θ ∈ Set.Ioc (-Real.pi) Real.pi ∧ θ ≠ 0 ∧
        ∃ (q p : ℕ), 0 < q ∧ 0 < p ∧ Nat.Coprime q p ∧
          |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ)) :=
  IsRevolvingAngle.eq_1 θ

/-- Characterization of `Papers.arxiv_2208_08505.IsRevolvingAngle`. -/
@[simp, grind =] theorem isRevolvingAngle_iff (θ : ℝ) :
    IsRevolvingAngle θ ↔
      θ ∈ Set.Ioc (-Real.pi) Real.pi ∧ θ ≠ 0 ∧
        ∃ (q p : ℕ), 0 < q ∧ 0 < p ∧ Nat.Coprime q p ∧
          |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ) := by rw [isRevolvingAngle_def]

/-- A real angle `θ` is a revolving angle if and only if `θ ∈ (-π, π]`, `θ ≠ 0`, and `θ` is a
rational multiple of `2 * Real.pi`. -/
theorem isRevolvingAngle_iff_exists_rat (θ : ℝ) :
    IsRevolvingAngle θ ↔
      θ ∈ Set.Ioc (-Real.pi) Real.pi ∧ θ ≠ 0 ∧ ∃ q : ℚ, θ = 2 * Real.pi * (q : ℝ) := by
  refine ⟨fun ⟨hmem, hne, q, p, _, hp, _, habs⟩ ↦ ⟨hmem, hne, ?_⟩, ?_⟩
  · rcases le_or_gt 0 θ with h0 | h0
    · refine ⟨(q : ℚ) / p, ?_⟩
      rw [← abs_of_nonneg h0, habs]
      push_cast
      ring
    · refine ⟨-((q : ℚ) / p), ?_⟩
      have hθ : θ = -|θ| := by rw [abs_of_neg h0, neg_neg]
      rw [hθ, habs]
      push_cast
      ring
  · rintro ⟨hmem, hne, r, rfl⟩
    refine ⟨hmem, hne, |r|.num.natAbs, |r|.den, ?_, |r|.pos, |r|.reduced, ?_⟩
    · have hr0 : r ≠ 0 := by
        intro h0
        apply hne
        simp [h0]
      exact Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (abs_ne_zero.mpr hr0))
    · have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      have hnum_int : ((|r|.num.natAbs : ℤ)) = |r|.num :=
        Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (abs_nonneg r))
      have hnum : (|r|.num.natAbs : ℝ) = (|r|.num : ℝ) := by
        rw [← Int.cast_natCast (|r|.num.natAbs), hnum_int]
      rw [abs_mul, abs_of_nonneg hpi, ← Rat.cast_abs, Rat.cast_def, hnum]
      ring

end RevolvingAngle

section RevolvingOrder

/-- The multiplicative order of `angleUnit θ` in `ℂˣ`. -/
noncomputable def revolvingOrder (θ : ℝ) : ℕ :=
  orderOf (angleUnit θ)

/-- Definitional unfolding of `Papers.arxiv_2208_08505.revolvingOrder`. -/
lemma revolvingOrder_def (θ : ℝ) : revolvingOrder θ = orderOf (angleUnit θ) :=
  revolvingOrder.eq_1 θ

/-- If `θ = 2π * q / p` with `0 < p` and `Nat.Coprime q.natAbs p`, then
`revolvingOrder θ = p`. -/
theorem revolvingOrder_eq_of_coprime {θ : ℝ} {q : ℤ} {p : ℕ} (hp : 0 < p)
    (hcop : Nat.Coprime q.natAbs p) (hθ : θ = 2 * Real.pi * (q : ℝ) / (p : ℝ)) :
    revolvingOrder θ = p := by
  rw [revolvingOrder, orderOf_eq_iff hp]
  refine ⟨?_, fun m hm hm0 ↦ ?_⟩
  · rw [angleUnit_pow, angleUnit_eq_one_iff]
    refine ⟨q, ?_⟩
    rw [hθ]
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    field_simp [hp0]
  · rw [angleUnit_pow]
    intro h
    obtain ⟨k, hk⟩ := (angleUnit_eq_one_iff _).mp h
    rw [hθ] at hk
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hreal : (m : ℝ) * (q : ℝ) = (k : ℝ) * (p : ℝ) := by
      have hk' : 2 * Real.pi * ((m : ℝ) * (q : ℝ) / (p : ℝ)) = 2 * Real.pi * (k : ℝ) := by
        simpa [mul_div_assoc, mul_left_comm, mul_assoc] using hk
      have hdiv := mul_left_cancel₀ hpi hk'
      exact (div_eq_iff hp0).mp hdiv
    have hint : (m : ℤ) * q = k * (p : ℤ) := by
      exact_mod_cast hreal
    have hdvd_int : (p : ℤ) ∣ (m : ℤ) * q := ⟨k, by linarith⟩
    have hdvd_nat : p ∣ m * q.natAbs := by
      have hnat := Int.natCast_dvd.mp hdvd_int
      simpa [Int.natAbs_mul] using hnat
    have hdvd_m : p ∣ m := hcop.symm.dvd_of_dvd_mul_right hdvd_nat
    exact absurd (Nat.le_of_dvd hm0 hdvd_m) (not_le_of_gt hm)

/-- If `|θ| = 2π * q / p` with `0 < p` and `Nat.Coprime q p`, then `revolvingOrder θ = p`. -/
theorem revolvingOrder_eq_of_abs_coprime {θ : ℝ} {q p : ℕ} (hp : 0 < p)
    (hcop : Nat.Coprime q p) (hθ : |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ)) :
    revolvingOrder θ = p := by
  rcases le_or_gt 0 θ with h0 | h0
  · refine revolvingOrder_eq_of_coprime (q := (q : ℤ)) hp (by simpa using hcop) ?_
    rw [← abs_of_nonneg h0, hθ]; norm_cast
  · refine revolvingOrder_eq_of_coprime (q := -(q : ℤ)) hp (by simpa using hcop) ?_
    have hneg : θ = -|θ| := by rw [abs_of_neg h0, neg_neg]
    rw [hneg, hθ]; push_cast; ring

/-- Any rational multiple of `2 * Real.pi` has positive `revolvingOrder`. -/
theorem revolvingOrder_pos_of_rat {θ : ℝ} (hθ : ∃ q : ℚ, θ = 2 * Real.pi * (q : ℝ)) :
    0 < revolvingOrder θ := by
  obtain ⟨q, rfl⟩ := hθ
  have hcast : 2 * Real.pi * (q : ℝ) = 2 * Real.pi * (q.num : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def]
    ring
  rw [revolvingOrder_eq_of_coprime q.pos q.reduced hcast]
  exact q.pos

/-- Every revolving angle has `revolvingOrder` at least `2`. -/
theorem two_le_revolvingOrder_of_isRevolvingAngle {θ : ℝ} (hθ : IsRevolvingAngle θ) :
    2 ≤ revolvingOrder θ := by
  obtain ⟨hmem, _, q, p, hq, hp, hcop, habs⟩ := hθ
  rw [revolvingOrder_eq_of_abs_coprime hp hcop habs]
  have hle_pi : |θ| ≤ Real.pi := abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
  rw [habs] at hle_pi
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2q_le_p_real : (2 * q : ℝ) ≤ p := by
    have hmul : 2 * Real.pi * (q : ℝ) ≤ Real.pi * (p : ℝ) := (div_le_iff₀ hp_pos).mp hle_pi
    nlinarith
  have h2q_le_p : 2 * q ≤ p := by exact_mod_cast h2q_le_p_real
  omega

/-- Raising `angleUnit θ` to `revolvingOrder θ` yields `1`. -/
theorem angleUnit_pow_revolvingOrder (θ : ℝ) :
    angleUnit θ ^ revolvingOrder θ = 1 :=
  pow_orderOf_eq_one _

/-- Multiplying `θ` by `revolvingOrder θ` gives an exponential equal to `1`. -/
theorem exp_mul_revolvingOrder (θ : ℝ) :
    Complex.exp ((revolvingOrder θ : ℂ) * θ * Complex.I) = 1 := by
  have h := congrArg (fun u : ℂˣ ↦ (u : ℂ)) (angleUnit_pow_revolvingOrder θ)
  rw [angleUnit_pow, val_angleUnit, Units.val_one] at h
  simpa [mul_assoc] using h

end RevolvingOrder

section GeneratorSet

/-- A finite tuple `θ : Fin m → ℝ` (`m > 0`) is a generator set if `θ 0 = 0`, the unit-circle
images `exp (i * θ j)` are pairwise distinct, and each `θ j` is a rational multiple of `2π`. -/
def IsGeneratorSet {m : ℕ} [NeZero m] (θ : Fin m → ℝ) : Prop :=
  θ 0 = 0 ∧
    Function.Injective (fun j ↦ Complex.exp ((θ j : ℂ) * Complex.I)) ∧
    ∀ j : Fin m, ∃ q : ℚ, θ j = 2 * Real.pi * (q : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2208_08505.IsGeneratorSet`. -/
lemma isGeneratorSet_def {m : ℕ} [NeZero m] (θ : Fin m → ℝ) :
    IsGeneratorSet θ =
      (θ 0 = 0 ∧
        Function.Injective (fun j ↦ Complex.exp ((θ j : ℂ) * Complex.I)) ∧
        ∀ j : Fin m, ∃ q : ℚ, θ j = 2 * Real.pi * (q : ℝ)) :=
  IsGeneratorSet.eq_1 θ

/-- Characterization of `Papers.arxiv_2208_08505.IsGeneratorSet`. -/
@[simp, grind =] theorem isGeneratorSet_iff {m : ℕ} [NeZero m] (θ : Fin m → ℝ) :
    IsGeneratorSet θ ↔
      θ 0 = 0 ∧
        Function.Injective (fun j ↦ Complex.exp ((θ j : ℂ) * Complex.I)) ∧
        ∀ j : Fin m, ∃ q : ℚ, θ j = 2 * Real.pi * (q : ℝ) := by rw [isGeneratorSet_def]

/-- The zeroth angle of a generator set is `0`. -/
theorem IsGeneratorSet.theta_zero {m : ℕ} [NeZero m] {θ : Fin m → ℝ}
    (h : IsGeneratorSet θ) : θ 0 = 0 :=
  h.1

/-- The unit-circle exponentials of a generator set are pairwise distinct. -/
theorem IsGeneratorSet.injective {m : ℕ} [NeZero m] {θ : Fin m → ℝ}
    (h : IsGeneratorSet θ) :
    Function.Injective (fun j ↦ Complex.exp ((θ j : ℂ) * Complex.I)) :=
  h.2.1

/-- Every angle in a generator set is a rational multiple of `2 * Real.pi`. -/
theorem IsGeneratorSet.exists_rat {m : ℕ} [NeZero m] {θ : Fin m → ℝ}
    (h : IsGeneratorSet θ) (j : Fin m) :
    ∃ q : ℚ, θ j = 2 * Real.pi * (q : ℝ) :=
  h.2.2 j

/-- An injective tuple of angles in `(-π, π]` starting at `0` whose remaining entries are revolving
angles forms a generator set. -/
theorem isGeneratorSet_of_mem_Ioc {m : ℕ} [NeZero m] {θ : Fin m → ℝ}
    (h0 : θ 0 = 0) (hinj : Function.Injective θ)
    (hmem : ∀ j : Fin m, θ j ∈ Set.Ioc (-Real.pi) Real.pi)
    (hrev : ∀ j : Fin m, j ≠ 0 → IsRevolvingAngle (θ j)) :
    IsGeneratorSet θ := by
  refine ⟨h0, ?_, fun j ↦ ?_⟩
  · intro j k hjk
    have hinj_circle : Set.InjOn Circle.exp (Set.Ioc (-Real.pi) Real.pi) :=
      Circle.exp_injOn_Ioc (by linarith)
    have hcircle : Circle.exp (θ j) = Circle.exp (θ k) := Circle.ext hjk
    exact hinj (hinj_circle (hmem j) (hmem k) hcircle)
  · by_cases hj : j = 0
    · subst hj; exact ⟨0, by simp [h0]⟩
    · exact ((isRevolvingAngle_iff_exists_rat (θ j)).mp (hrev j hj)).2.2

/-- The zeroth angle of a generator set has `revolvingOrder` equal to `1`. -/
theorem IsGeneratorSet.revolvingOrder_zero {m : ℕ} [NeZero m] {θ : Fin m → ℝ}
    (h : IsGeneratorSet θ) : revolvingOrder (θ 0) = 1 := by
  rw [revolvingOrder, h.theta_zero, angleUnit_zero, orderOf_one]

/-- Every angle in a generator set has positive `revolvingOrder`. -/
theorem IsGeneratorSet.revolvingOrder_pos {m : ℕ} [NeZero m] {θ : Fin m → ℝ}
    (h : IsGeneratorSet θ) (j : Fin m) : 0 < revolvingOrder (θ j) :=
  revolvingOrder_pos_of_rat (h.exists_rat j)

end GeneratorSet

section RevolvingGroup

/-- The subgroup of `ℂˣ` generated by the unit-circle elements `angleUnit (θ j)`. -/
noncomputable def revolvingSubgroup {m : ℕ} (θ : Fin m → ℝ) : Subgroup ℂˣ :=
  Subgroup.closure (Set.range fun j : Fin m ↦ angleUnit (θ j))

/-- Definitional unfolding of `Papers.arxiv_2208_08505.revolvingSubgroup`. -/
lemma revolvingSubgroup_def {m : ℕ} (θ : Fin m → ℝ) :
    revolvingSubgroup θ = Subgroup.closure (Set.range fun j : Fin m ↦ angleUnit (θ j)) :=
  revolvingSubgroup.eq_1 θ

/-- The revolving group `Δ ⊆ ℂ` generated by `θ`, defined as the image of `revolvingSubgroup θ`
in `ℂ`. -/
noncomputable def revolvingGroup {m : ℕ} (θ : Fin m → ℝ) : Set ℂ :=
  ((↑) : ℂˣ → ℂ) '' (revolvingSubgroup θ : Set ℂˣ)

/-- Definitional unfolding of `Papers.arxiv_2208_08505.revolvingGroup`. -/
lemma revolvingGroup_def {m : ℕ} (θ : Fin m → ℝ) :
    revolvingGroup θ = ((↑) : ℂˣ → ℂ) '' (revolvingSubgroup θ : Set ℂˣ) :=
  revolvingGroup.eq_1 θ

/-- Membership in `revolvingGroup θ` means being the coercion of an element of
`revolvingSubgroup θ`. -/
theorem mem_revolvingGroup_iff {m : ℕ} {θ : Fin m → ℝ} {z : ℂ} :
    z ∈ revolvingGroup θ ↔ ∃ u ∈ revolvingSubgroup θ, (u : ℂ) = z := by
  rw [revolvingGroup_def]; rfl

/-- `1 : ℂ` belongs to `revolvingGroup θ`. -/
theorem one_mem_revolvingGroup {m : ℕ} (θ : Fin m → ℝ) : (1 : ℂ) ∈ revolvingGroup θ :=
  ⟨1, (revolvingSubgroup θ).one_mem, Units.val_one⟩

/-- `revolvingGroup θ` is closed under multiplication. -/
theorem mul_mem_revolvingGroup {m : ℕ} {θ : Fin m → ℝ} {z₁ z₂ : ℂ}
    (h₁ : z₁ ∈ revolvingGroup θ) (h₂ : z₂ ∈ revolvingGroup θ) :
    z₁ * z₂ ∈ revolvingGroup θ := by
  obtain ⟨u₁, hu₁, rfl⟩ := h₁
  obtain ⟨u₂, hu₂, rfl⟩ := h₂
  exact ⟨u₁ * u₂, (revolvingSubgroup θ).mul_mem hu₁ hu₂, Units.val_mul u₁ u₂⟩

/-- `revolvingGroup θ` is closed under inversion. -/
theorem inv_mem_revolvingGroup {m : ℕ} {θ : Fin m → ℝ} {z : ℂ}
    (h : z ∈ revolvingGroup θ) : z⁻¹ ∈ revolvingGroup θ := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨u⁻¹, (revolvingSubgroup θ).inv_mem hu, Units.val_inv_eq_inv_val u⟩

/-- Every generator exponential `exp (i * θ j)` belongs to `revolvingGroup θ`. -/
theorem exp_angle_mem_revolvingGroup {m : ℕ} (θ : Fin m → ℝ) (j : Fin m) :
    Complex.exp ((θ j : ℂ) * Complex.I) ∈ revolvingGroup θ :=
  ⟨angleUnit (θ j), Subgroup.subset_closure ⟨j, rfl⟩, val_angleUnit (θ j)⟩

/-- `0` never belongs to `revolvingGroup θ`. -/
theorem zero_notMem_revolvingGroup {m : ℕ} (θ : Fin m → ℝ) : (0 : ℂ) ∉ revolvingGroup θ := by
  rintro ⟨u, _, hu⟩
  exact u.ne_zero hu

/-- Every element of `revolvingGroup θ` has complex norm `1`. -/
theorem norm_eq_one_of_mem_revolvingGroup {m : ℕ} {θ : Fin m → ℝ} {z : ℂ}
    (hz : z ∈ revolvingGroup θ) : ‖z‖ = 1 := by
  obtain ⟨u, hu, rfl⟩ := hz
  have hnorm : ∀ x ∈ revolvingSubgroup θ, ‖(x : ℂ)‖ = 1 := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem _ h =>
      obtain ⟨j, rfl⟩ := h
      exact norm_angleUnit (θ j)
    | one => simp
    | mul x y _ _ hx hy => simp [hx, hy]
    | inv x _ hx => simp [hx]
  exact hnorm u hu

private lemma val_prod_angleUnit_pow {m : ℕ} (θ : Fin m → ℝ) (k : Fin m → ℕ) :
    ((∏ j : Fin m, angleUnit (θ j) ^ k j : ℂˣ) : ℂ) =
      Complex.exp (∑ j : Fin m, (k j : ℂ) * θ j * Complex.I) := by
  rw [← Units.coeHom_apply, map_prod]
  simp [Complex.exp_sum, ← Complex.exp_nat_mul, mul_assoc]

/-- Under rational-angle hypotheses, elements of `revolvingGroup θ` are precisely exponentials
`exp (i * ∑ j, k j * θ j)` with `0 ≤ k j < revolvingOrder (θ j)`. -/
theorem mem_revolvingGroup_iff_exists_coeff {m : ℕ} {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, ∃ q : ℚ, θ j = 2 * Real.pi * (q : ℝ)) {z : ℂ} :
    z ∈ revolvingGroup θ ↔
      ∃ k : Fin m → ℕ, (∀ j, k j < revolvingOrder (θ j)) ∧
        z = Complex.exp (∑ j : Fin m, (k j : ℂ) * θ j * Complex.I) := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨a, ha⟩ := (Subgroup.mem_closure_range_iff_of_fintype).mp hu
    refine ⟨fun j ↦ (a j % (revolvingOrder (θ j) : ℤ)).toNat, fun j ↦ ?_, ?_⟩
    · have hpos : 0 < revolvingOrder (θ j) := revolvingOrder_pos_of_rat (hθ j)
      have hpos_z : (0 : ℤ) < revolvingOrder (θ j) := Int.natCast_pos.mpr hpos
      have hlt : a j % (revolvingOrder (θ j) : ℤ) < revolvingOrder (θ j) :=
        Int.emod_lt_of_pos _ hpos_z
      have hnn : 0 ≤ a j % (revolvingOrder (θ j) : ℤ) :=
        Int.emod_nonneg _ hpos_z.ne'
      exact Int.ofNat_lt.mp (by rwa [Int.toNat_of_nonneg hnn])
    · rw [← val_prod_angleUnit_pow]
      congr 1
      rw [ha]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hpos : 0 < revolvingOrder (θ j) := revolvingOrder_pos_of_rat (hθ j)
      have hnn : 0 ≤ a j % (revolvingOrder (θ j) : ℤ) :=
        Int.emod_nonneg _ (Int.natCast_pos.mpr hpos).ne'
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
      exact (zpow_mod_orderOf (angleUnit (θ j)) (a j)).symm
  · rintro ⟨k, _, rfl⟩
    refine ⟨∏ j : Fin m, angleUnit (θ j) ^ k j, ?_, val_prod_angleUnit_pow θ k⟩
    exact Submonoid.prod_mem (revolvingSubgroup θ).toSubmonoid fun j _ ↦
      (revolvingSubgroup θ).pow_mem (Subgroup.subset_closure ⟨j, rfl⟩) _

/-- Variant of `mem_revolvingGroup_iff_exists_coeff` fixing `k 0 = 0` when `θ 0 = 0`. -/
theorem mem_revolvingGroup_iff_exists_coeff_zero {m : ℕ} [NeZero m] {θ : Fin m → ℝ}
    (h0 : θ 0 = 0) (hθ : ∀ j : Fin m, ∃ q : ℚ, θ j = 2 * Real.pi * (q : ℝ)) {z : ℂ} :
    z ∈ revolvingGroup θ ↔
      ∃ k : Fin m → ℕ, k 0 = 0 ∧ (∀ j, k j < revolvingOrder (θ j)) ∧
        z = Complex.exp (∑ j : Fin m, (k j : ℂ) * θ j * Complex.I) := by
  rw [mem_revolvingGroup_iff_exists_coeff hθ]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hord0 : revolvingOrder (θ 0) = 1 := by
      rw [revolvingOrder, h0, angleUnit_zero, orderOf_one]
    have hk0 : k 0 = 0 := Nat.lt_one_iff.mp (hord0 ▸ hk 0)
    exact ⟨k, hk0, hk, rfl⟩
  · rintro ⟨k, _, hk, rfl⟩
    exact ⟨k, hk, rfl⟩

/-- Variant of `mem_revolvingGroup_iff_exists_coeff` summing over `Finset.univ.erase 0` when
`θ 0 = 0`. -/
theorem mem_revolvingGroup_iff_exists_coeff_erase_zero {m : ℕ} [NeZero m] {θ : Fin m → ℝ}
    (h0 : θ 0 = 0) (hθ : ∀ j : Fin m, ∃ q : ℚ, θ j = 2 * Real.pi * (q : ℝ)) {z : ℂ} :
    z ∈ revolvingGroup θ ↔
      ∃ k : Fin m → ℕ, (∀ j, k j < revolvingOrder (θ j)) ∧
        z = Complex.exp (∑ j ∈ Finset.univ.erase 0, (k j : ℂ) * θ j * Complex.I) := by
  rw [mem_revolvingGroup_iff_exists_coeff hθ]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin m)), h0]; simp

/-- When each angle is a rational multiple of `2π`, `revolvingSubgroup θ` is finite. -/
theorem finite_revolvingSubgroup {m : ℕ} {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, ∃ q : ℚ, θ j = 2 * Real.pi * (q : ℝ)) :
    Finite (revolvingSubgroup θ) := by
  let f : ((j : Fin m) → Fin (revolvingOrder (θ j))) → ℂˣ :=
    fun k ↦ ∏ j : Fin m, angleUnit (θ j) ^ (k j : ℕ)
  have hsub : (revolvingSubgroup θ : Set ℂˣ) ⊆ Set.range f := by
    intro u hu
    have hu_mem : (u : ℂ) ∈ revolvingGroup θ := ⟨u, hu, rfl⟩
    obtain ⟨k, hk, hval⟩ := (mem_revolvingGroup_iff_exists_coeff hθ).mp hu_mem
    have hval' : (u : ℂ) = ((f fun j ↦ ⟨k j, hk j⟩ : ℂˣ) : ℂ) := by
      simpa [f] using hval.trans (val_prod_angleUnit_pow θ k).symm
    exact ⟨fun j ↦ ⟨k j, hk j⟩, Units.val_injective hval'.symm⟩
  exact ((Set.finite_range f).subset hsub).to_subtype

/-- When each angle is a rational multiple of `2π`, `revolvingGroup θ` is a finite set. -/
theorem finite_revolvingGroup {m : ℕ} {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, ∃ q : ℚ, θ j = 2 * Real.pi * (q : ℝ)) :
    (revolvingGroup θ).Finite := by
  have : Finite (revolvingSubgroup θ) := finite_revolvingSubgroup hθ
  exact (Set.finite_coe_iff.mp this).image _

private lemma exponent_revolvingSubgroup_eq_lcm {m : ℕ} {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, ∃ q : ℚ, θ j = 2 * Real.pi * (q : ℝ)) :
    Monoid.exponent (revolvingSubgroup θ) =
      Finset.univ.lcm (fun j : Fin m ↦ revolvingOrder (θ j)) := by
  have : Finite (revolvingSubgroup θ) := finite_revolvingSubgroup hθ
  set L : ℕ := Finset.univ.lcm (fun j : Fin m ↦ revolvingOrder (θ j))
  refine Nat.dvd_antisymm ?_ ?_
  · rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    rintro ⟨x, hx⟩
    apply Subtype.ext
    rw [OneMemClass.coe_one, SubmonoidClass.coe_pow]
    induction hx using Subgroup.closure_induction with
    | mem _ h =>
      obtain ⟨j, rfl⟩ := h
      have hdvd : revolvingOrder (θ j) ∣ L := Finset.dvd_lcm (Finset.mem_univ j)
      exact orderOf_dvd_iff_pow_eq_one.mp hdvd
    | one => simp
    | mul a b _ _ ha hb => rw [mul_pow, ha, hb, one_mul]
    | inv a _ ha => rw [inv_pow, ha, inv_one]
  · refine Finset.lcm_dvd fun j _ ↦ ?_
    let g : revolvingSubgroup θ := ⟨angleUnit (θ j), Subgroup.subset_closure ⟨j, rfl⟩⟩
    have hord : revolvingOrder (θ j) = orderOf g := by
      rw [revolvingOrder, ← Subgroup.orderOf_coe g]
    rw [hord]
    exact Monoid.order_dvd_exponent g

/-- The cardinality of `revolvingSubgroup θ` equals the LCM of the orders of the generating
angles when all angles are rational multiples of `2π`. -/
theorem natCard_revolvingSubgroup_eq_lcm {m : ℕ} {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, ∃ q : ℚ, θ j = 2 * Real.pi * (q : ℝ)) :
    Nat.card (revolvingSubgroup θ) = Finset.univ.lcm (fun j : Fin m ↦ revolvingOrder (θ j)) := by
  have : Finite (revolvingSubgroup θ) := finite_revolvingSubgroup hθ
  have : IsCyclic (revolvingSubgroup θ) := isCyclic_subgroup_units (revolvingSubgroup θ)
  rw [← IsCyclic.exponent_eq_card, exponent_revolvingSubgroup_eq_lcm hθ]

/-- The cardinality of `revolvingGroup θ` equals the LCM of the orders of the generating angles
when all angles are rational multiples of `2π`. -/
theorem ncard_revolvingGroup_eq_lcm {m : ℕ} {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, ∃ q : ℚ, θ j = 2 * Real.pi * (q : ℝ)) :
    (revolvingGroup θ).ncard = Finset.univ.lcm (fun j : Fin m ↦ revolvingOrder (θ j)) := by
  rw [revolvingGroup_def, Set.ncard_image_of_injective _ Units.val_injective,
    ← Nat.card_coe_set_eq, SetLike.coe_sort_coe, natCard_revolvingSubgroup_eq_lcm hθ]

private lemma lcm_erase_zero_eq {m : ℕ} [NeZero m] {θ : Fin m → ℝ} (h0 : θ 0 = 0) :
    Finset.univ.lcm (fun j : Fin m ↦ revolvingOrder (θ j)) =
      (Finset.univ.erase 0).lcm (fun j : Fin m ↦ revolvingOrder (θ j)) := by
  have hord0 : revolvingOrder (θ 0) = 1 := by rw [revolvingOrder, h0, angleUnit_zero, orderOf_one]
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ (0 : Fin m))]
  rw [Finset.lcm_insert, hord0]
  exact Nat.lcm_one_left _

/-- When `θ 0 = 0`, the cardinality of `revolvingSubgroup θ` equals the LCM over nonzero indices
`j ≠ 0`. -/
theorem natCard_revolvingSubgroup_eq_lcm_erase_zero {m : ℕ} [NeZero m] {θ : Fin m → ℝ}
    (h0 : θ 0 = 0) (hθ : ∀ j : Fin m, ∃ q : ℚ, θ j = 2 * Real.pi * (q : ℝ)) :
    Nat.card (revolvingSubgroup θ) =
      (Finset.univ.erase 0).lcm (fun j : Fin m ↦ revolvingOrder (θ j)) := by
  rw [natCard_revolvingSubgroup_eq_lcm hθ, lcm_erase_zero_eq h0]

/-- When `θ 0 = 0`, the cardinality of `revolvingGroup θ` equals the LCM over nonzero indices
`j ≠ 0`. -/
theorem ncard_revolvingGroup_eq_lcm_erase_zero {m : ℕ} [NeZero m] {θ : Fin m → ℝ}
    (h0 : θ 0 = 0) (hθ : ∀ j : Fin m, ∃ q : ℚ, θ j = 2 * Real.pi * (q : ℝ)) :
    (revolvingGroup θ).ncard =
      (Finset.univ.erase 0).lcm (fun j : Fin m ↦ revolvingOrder (θ j)) := by
  rw [ncard_revolvingGroup_eq_lcm hθ, lcm_erase_zero_eq h0]

/-- When `θ 0 = 0` and `θ j = 2π * q j / p j` in lowest terms with `0 < p j`, the cardinality of
`revolvingGroup θ` equals the LCM of `p j` over `j ∈ Finset.univ.erase 0`. -/
theorem ncard_revolvingGroup_eq_lcm_of_coprime {m : ℕ} [NeZero m] {θ : Fin m → ℝ}
    {q : Fin m → ℤ} {p : Fin m → ℕ} (h0 : θ 0 = 0) (hp : ∀ j, 0 < p j)
    (hcop : ∀ j, Nat.Coprime (q j).natAbs (p j))
    (hθ : ∀ j, θ j = 2 * Real.pi * (q j : ℝ) / (p j : ℝ)) :
    (revolvingGroup θ).ncard = (Finset.univ.erase 0).lcm p := by
  have hrat : ∀ j : Fin m, ∃ r : ℚ, θ j = 2 * Real.pi * (r : ℝ) := fun j ↦
    ⟨(q j : ℚ) / (p j : ℚ), by rw [hθ j]; push_cast; ring⟩
  rw [ncard_revolvingGroup_eq_lcm_erase_zero h0 hrat]
  exact Finset.lcm_congr rfl fun j _ ↦ revolvingOrder_eq_of_coprime (hp j) (hcop j) (hθ j)

end RevolvingGroup

section CayleyDigraph

/-- The right-action Cayley digraph of `revolvingSubgroup θ` with connection set given by the
generators `angleUnit (θ j)`. -/
noncomputable def revolvingCayleyDigraph {m : ℕ} (θ : Fin m → ℝ) :
    Digraph (revolvingSubgroup θ) :=
  cayley (revolvingSubgroup θ)
    (Set.range fun j : Fin m ↦
      ⟨angleUnit (θ j), revolvingSubgroup_def θ ▸ Subgroup.subset_closure ⟨j, rfl⟩⟩)

/-- Definitional unfolding of `Papers.arxiv_2208_08505.revolvingCayleyDigraph`. -/
lemma revolvingCayleyDigraph_def {m : ℕ} (θ : Fin m → ℝ) :
    revolvingCayleyDigraph θ =
      cayley (revolvingSubgroup θ)
        (Set.range fun j : Fin m ↦
          ⟨angleUnit (θ j), revolvingSubgroup_def θ ▸ Subgroup.subset_closure ⟨j, rfl⟩⟩) :=
  revolvingCayleyDigraph.eq_1 θ

/-- Adjacency characterization for `revolvingCayleyDigraph θ`: there is a directed arc from `x`
to `y` if and only if `((y : ℂˣ) : ℂ) = ((x : ℂˣ) : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)`
for some `j`. -/
theorem revolvingCayleyDigraph_adj {m : ℕ} (θ : Fin m → ℝ) (x y : revolvingSubgroup θ) :
    (revolvingCayleyDigraph θ).Adj x y ↔
      ∃ j : Fin m, ((y : ℂˣ) : ℂ) = ((x : ℂˣ) : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I) := by
  rw [revolvingCayleyDigraph_def, cayley_adj]
  refine exists_congr fun j ↦ ?_
  rw [eq_comm, inv_mul_eq_iff_eq_mul, Subtype.ext_iff, Subgroup.coe_mul, ← Units.val_inj,
    Units.val_mul, val_angleUnit]

/-- The Cayley digraph `revolvingCayleyDigraph θ` is vertex-transitive. -/
theorem isVertexTransitive_revolvingCayleyDigraph {m : ℕ} (θ : Fin m → ℝ) :
    (revolvingCayleyDigraph θ).IsVertexTransitive :=
  isVertexTransitive_cayley _ _

/-- When `θ 0 = 0`, `revolvingCayleyDigraph θ` is reflexive (every vertex has a self-loop). -/
theorem isReflexive_revolvingCayleyDigraph_of_zero {m : ℕ} [NeZero m] {θ : Fin m → ℝ}
    (h0 : θ 0 = 0) : (revolvingCayleyDigraph θ).IsReflexive := by
  rw [revolvingCayleyDigraph_def, isReflexive_cayley_iff]
  refine ⟨0, Subtype.ext ?_⟩
  simp [h0]

end CayleyDigraph

section Witnesses

/-- `π / 3` is a revolving angle. -/
theorem isRevolvingAngle_pi_div_three : IsRevolvingAngle (Real.pi / 3) := by
  refine ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by positivity,
    1, 6, by decide, by decide, by decide, ?_⟩
  rw [abs_of_pos (by positivity)]; push_cast; ring

/-- `π / 3` has `revolvingOrder` equal to `6`. -/
theorem revolvingOrder_pi_div_three : revolvingOrder (Real.pi / 3) = 6 := by
  refine revolvingOrder_eq_of_coprime (q := 1) (p := 6) (by decide) (by decide) ?_
  push_cast; ring

/-- The concrete generator tuple `![0, π, 2π / 3]`. -/
noncomputable def example27Angles : Fin 3 → ℝ :=
  ![0, Real.pi, 2 * Real.pi / 3]

/-- Definitional unfolding of `Papers.arxiv_2208_08505.example27Angles`. -/
lemma example27Angles_def : example27Angles = ![0, Real.pi, 2 * Real.pi / 3] :=
  example27Angles.eq_1

/-- `example27Angles` is a generator set. -/
theorem isGeneratorSet_example27Angles : IsGeneratorSet example27Angles := by
  have h0 : example27Angles 0 = 0 := by rw [example27Angles_def]; rfl
  have h1 : example27Angles 1 = Real.pi := by rw [example27Angles_def]; rfl
  have h2 : example27Angles 2 = 2 * Real.pi / 3 := by rw [example27Angles_def]; rfl
  refine isGeneratorSet_of_mem_Ioc h0 ?_ ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;>
      simp only [h0, h1, h2] at hij <;> linarith [Real.pi_pos]
  · intro j; fin_cases j <;> dsimp <;> simp only [h0, h1, h2, Set.mem_Ioc]
    · exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_nonneg⟩
    · exact ⟨by linarith [Real.pi_pos], le_rfl⟩
    · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · intro j hj; fin_cases j <;> dsimp at hj ⊢
    · exact absurd rfl hj
    · rw [h1]
      refine ⟨⟨by linarith [Real.pi_pos], le_rfl⟩, Real.pi_ne_zero,
        1, 2, by decide, by decide, by decide, ?_⟩
      rw [abs_of_pos Real.pi_pos]; push_cast; ring
    · rw [h2]
      refine ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by positivity,
        1, 3, by decide, by decide, by decide, ?_⟩
      rw [abs_of_pos (by positivity)]; push_cast; ring

private lemma revolvingOrder_example27Angles_one : revolvingOrder (example27Angles 1) = 2 := by
  refine revolvingOrder_eq_of_coprime (q := 1) (p := 2) (by decide) (by decide) ?_
  simp [example27Angles]

private lemma revolvingOrder_example27Angles_two : revolvingOrder (example27Angles 2) = 3 := by
  refine revolvingOrder_eq_of_coprime (q := 1) (p := 3) (by decide) (by decide) ?_
  simp [example27Angles]

private lemma example27Angles_rat (j : Fin 3) : ∃ q : ℚ, example27Angles j =
    2 * Real.pi * (q : ℝ) :=
  isGeneratorSet_example27Angles.exists_rat j

/-- The revolving group generated by `example27Angles` has `6` elements. -/
theorem ncard_revolvingGroup_example27Angles : (revolvingGroup example27Angles).ncard = 6 := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [ncard_revolvingGroup_eq_lcm example27Angles_rat, huniv]
  simp only [Finset.lcm_insert, Finset.lcm_singleton, normalize_eq, Fin.isValue,
    isGeneratorSet_example27Angles.revolvingOrder_zero, revolvingOrder_example27Angles_one,
    revolvingOrder_example27Angles_two]
  decide

/-- Explicit 6-element enumeration of `revolvingGroup example27Angles`. -/
theorem revolvingGroup_example27Angles_eq :
    revolvingGroup example27Angles =
      {1,
       Complex.exp ((Real.pi : ℂ) * Complex.I),
       Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I),
       Complex.exp ((4 * Real.pi / 3 : ℂ) * Complex.I),
       Complex.exp ((Real.pi + 2 * Real.pi / 3 : ℂ) * Complex.I),
       Complex.exp ((Real.pi + 4 * Real.pi / 3 : ℂ) * Complex.I)} := by
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨k, hk0, hk, rfl⟩ :=
      (mem_revolvingGroup_iff_exists_coeff_zero rfl example27Angles_rat).mp hz
    have hk1 : k 1 < 2 := by simpa [revolvingOrder_example27Angles_one] using hk 1
    have hk2 : k 2 < 3 := by simpa [revolvingOrder_example27Angles_two] using hk 2
    rw [Fin.sum_univ_three, hk0]
    simp only [CharP.cast_eq_zero, zero_mul, zero_add, example27Angles,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    interval_cases h1 : k 1 <;> interval_cases h2 : k 2 <;> simp <;> ring_nf <;> simp
  · intro z hz
    rw [mem_revolvingGroup_iff_exists_coeff_zero rfl example27Angles_rat]
    have h1 : revolvingOrder (example27Angles 1) = 2 := revolvingOrder_example27Angles_one
    have h2 : revolvingOrder (example27Angles 2) = 3 := revolvingOrder_example27Angles_two
    have h0 : revolvingOrder (example27Angles 0) = 1 :=
      isGeneratorSet_example27Angles.revolvingOrder_zero
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨![0, 0, 0], rfl, fun j ↦ ?_, by simp [Fin.sum_univ_three, example27Angles]⟩
      fin_cases j <;> simp [h0, h1, h2]
    · refine ⟨![0, 1, 0], rfl, fun j ↦ ?_, by simp [Fin.sum_univ_three, example27Angles]⟩
      fin_cases j <;> simp [h0, h1, h2]
    · refine ⟨![0, 0, 1], rfl, fun j ↦ ?_, by simp [Fin.sum_univ_three, example27Angles]⟩
      fin_cases j <;> simp [h0, h1, h2]
    · refine ⟨![0, 0, 2], rfl, fun j ↦ ?_, by simp [Fin.sum_univ_three, example27Angles]; ring_nf⟩
      fin_cases j <;> simp [h0, h1, h2]
    · refine ⟨![0, 1, 1], rfl, fun j ↦ ?_, by simp [Fin.sum_univ_three, example27Angles]; ring_nf⟩
      fin_cases j <;> simp [h0, h1, h2]
    · refine ⟨![0, 1, 2], rfl, fun j ↦ ?_, by simp [Fin.sum_univ_three, example27Angles]; ring_nf⟩
      fin_cases j <;> simp [h0, h1, h2]

/-- The Terdragon angle tuple `![0, 2π / 3, 0]` is not a generator set because angle `0` is
repeated. -/
theorem not_isGeneratorSet_terdragon : ¬ IsGeneratorSet ![0, 2 * Real.pi / 3, 0] :=
  fun h ↦ absurd (h.2.1 (by simp) : (0 : Fin 3) = 2) (by decide)

end Witnesses

end Papers.arxiv_2208_08505
