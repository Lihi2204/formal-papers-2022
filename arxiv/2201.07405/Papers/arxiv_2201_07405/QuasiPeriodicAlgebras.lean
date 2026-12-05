module

public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2201_07405.Basic

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Quasi-Periodic Sequence Banach Algebras, Diophantine Frequencies, and Periodic BV Potentials

Abstract construction of quasi-periodic sequence Banach algebras `𝔟(𝔉, ω)` from
translation-invariant function Banach algebras `𝔉`, Diophantine frequency vectors, and the
concrete Banach algebra `ℑ` (`PeriodicBV`) of `1`-periodic functions of bounded variation together
with the sawtooth potential `x ↦ fract x` and repaired Lemma 2.12 (`\label{Pos}`, plus
counterexample to the literal unit constant).

## Main declarations

- **Distance to integers and Diophantine frequencies**:
  `Papers.«arxiv-2201.07405».distToInt`, `Papers.«arxiv-2201.07405».distToInt_eq_min_fract`,
  `Papers.«arxiv-2201.07405».two_mul_distToInt_le_abs_sin_pi`,
  `Papers.«arxiv-2201.07405».latticeDot`,
  `Papers.«arxiv-2201.07405».IsDiophantineFreq`,
  `Papers.«arxiv-2201.07405».isDiophantineFreq_goldenRatio_fin1`,
  `Papers.«arxiv-2201.07405».not_isDiophantineFreq_zero_fin1`.
- **Translation-invariant function Banach algebras and quotient sequence algebra**:
  `Papers.«arxiv-2201.07405».TransInvFunBanachAlgebra`, `Papers.«arxiv-2201.07405».norm_toFun_le`,
  `Papers.«arxiv-2201.07405».quasiPeriodicKernel`,
  `Papers.«arxiv-2201.07405».isClosed_quasiPeriodicKernel`,
  `Papers.«arxiv-2201.07405».QuasiPeriodicSeqAlgebra`,
  `Papers.«arxiv-2201.07405».exists_lift_norm_le_two_mul`,
  `Papers.«arxiv-2201.07405».isDistalSeq_of_funDistal`.
- **Periodic bounded-variation Banach algebra `ℑ` and sawtooth potential**:
  `Papers.«arxiv-2201.07405».PeriodicBV`, `Papers.«arxiv-2201.07405».poschel_fract_distal`,
  `Papers.«arxiv-2201.07405».not_poschel_fract_unit_const`.

## Source correspondence

- `main.tex`:
  - Section 2.6, Corollary 2.7 (`\label{mthm5}`) setup and Eq. `\eqref{DC}`:
    `TransInvFunBanachAlgebra`, `quasiPeriodicKernel`, `QuasiPeriodicSeqAlgebra`,
    `exists_lift_norm_le_two_mul`, `isDistalSeq_of_funDistal`.
  - Section 2.6, Eq. `\eqref{DC1}`: `distToInt`, `latticeDot`, `IsDiophantineFreq`.
  - Section 2.6, Example 2.11 (`\mathfrak{I}`) and Lemma 2.12 (`\label{Pos}`, lines 616–644):
    `PeriodicBV`, `poschel_fract_distal`, `not_poschel_fract_unit_const`.

## Formalization notes

- In Lemma 2.12 (`\label{Pos}`, Section 2.6, Example 2.11, lines 639–644), the inequality
  `‖(f - σ_{i·ω} f)⁻¹‖_ℑ ≤ γ⁻¹ |i|^τ` is claimed with leading constant `1` for `f(x) = x mod 1`
  and `‖h‖_ℑ = sup |h| + ‖h‖_{BV}`. Because `(f - σ_θ f)⁻¹` takes the two values `1 / fract θ` and
  `-1 / (1 - fract θ)` on `[0, 1)` with two jumps across `0` and `fract θ`, its total variation on
  `[0, 1]` alone is `2 * (1 / fract θ + 1 / (1 - fract θ))`, which exceeds `1 / distToInt θ` by a
  factor `> 2` (and the full `ℑ`-norm can be up to `5 / distToInt θ`). This is refuted by
  `not_poschel_fract_unit_const` at `d = 1`, `τ = 1`, `γ = 1 / 3`, `ω = (1 + √5) / 2`, `i = 1`.
  The repaired bound `‖(f - σ_{i·ω} f)⁻¹‖_ℑ ≤ 5 * γ⁻¹ * ‖i‖ ^ τ` is proved in
  `poschel_fract_distal` (leaving all downstream localization statements unchanged up to scaling
  `γ ↦ γ / 5`).
-/

@[expose] public section

open scoped ENNReal Topology

namespace Papers.arxiv_2201_07405

/-! ### 1. Distance to integers and Diophantine frequencies -/

section Diophantine

/-- Distance `‖x‖_{ℝ/ℤ} = ⨅ k : ℤ, |x - k|` from a real number `x` to the nearest integer. -/
noncomputable def distToInt (x : ℝ) : ℝ := ⨅ k : ℤ, |x - (k : ℝ)|

theorem distToInt_def (x : ℝ) : distToInt x = ⨅ k : ℤ, |x - (k : ℝ)| := rfl

private lemma bddBelow_range_abs_sub_int (x : ℝ) :
    BddBelow (Set.range fun k : ℤ ↦ |x - (k : ℝ)|) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; exact abs_nonneg _⟩

theorem distToInt_le_abs_sub_int (x : ℝ) (k : ℤ) : distToInt x ≤ |x - (k : ℝ)| :=
  ciInf_le (bddBelow_range_abs_sub_int x) k

@[simp] theorem distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x :=
  le_ciInf fun _ ↦ abs_nonneg _

/-- Exact formula `distToInt x = min (Int.fract x) (1 - Int.fract x)`. -/
theorem distToInt_eq_min_fract (x : ℝ) : distToInt x = min (Int.fract x) (1 - Int.fract x) := by
  set n : ℤ := ⌊x⌋
  have hfr0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hfr1 : Int.fract x < 1 := Int.fract_lt_one x
  apply le_antisymm
  · refine le_min ?_ ?_
    · calc distToInt x ≤ |x - (n : ℝ)| := distToInt_le_abs_sub_int x n
        _ = |Int.fract x| := by rw [Int.fract]
        _ = Int.fract x := abs_of_nonneg hfr0
    · calc distToInt x ≤ |x - ((n + 1 : ℤ) : ℝ)| := distToInt_le_abs_sub_int x (n + 1)
        _ = |Int.fract x - 1| := by
            have : x - ((n + 1 : ℤ) : ℝ) = Int.fract x - 1 := by
              rw [Int.fract]; push_cast; ring
            rw [this]
        _ = 1 - Int.fract x := by rw [abs_of_neg (by linarith)]; ring
  · refine le_ciInf fun k ↦ ?_
    rcases le_or_gt k n with hkn | hnk
    · have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      have h1 : Int.fract x ≤ x - (k : ℝ) := by rw [Int.fract]; linarith
      exact (min_le_left _ _).trans (h1.trans (le_abs_self _))
    · have hk_ge : ((n + 1 : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hnk
      push_cast at hk_ge
      have h2 : 1 - Int.fract x ≤ (k : ℝ) - x := by rw [Int.fract]; linarith
      exact (min_le_right _ _).trans (h2.trans (by rw [abs_sub_comm]; exact le_abs_self _))

theorem distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := by
  rw [distToInt_eq_min_fract]
  rcases le_total (Int.fract x) (1 / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

@[simp, grind =] theorem distToInt_add_int (x : ℝ) (m : ℤ) :
    distToInt (x + (m : ℝ)) = distToInt x := by
  rw [distToInt_eq_min_fract, distToInt_eq_min_fract, Int.fract_add_intCast]

@[simp, grind =] theorem distToInt_sub_int (x : ℝ) (m : ℤ) :
    distToInt (x - (m : ℝ)) = distToInt x := by
  rw [sub_eq_add_neg, ← Int.cast_neg, distToInt_add_int]

@[simp, grind =] theorem distToInt_neg (x : ℝ) : distToInt (-x) = distToInt x := by
  apply le_antisymm
  · refine le_ciInf fun k ↦ ?_
    have h := distToInt_le_abs_sub_int (-x) (-k)
    have heq : |-x - ((-k : ℤ) : ℝ)| = |x - (k : ℝ)| := by
      push_cast; rw [← abs_neg]; ring_nf
    exact h.trans_eq heq
  · refine le_ciInf fun k ↦ ?_
    have h := distToInt_le_abs_sub_int x (-k)
    have heq : |x - ((-k : ℤ) : ℝ)| = |-x - (k : ℝ)| := by
      push_cast; rw [← abs_neg]; ring_nf
    exact h.trans_eq heq

@[simp, grind =] theorem distToInt_intCast (k : ℤ) : distToInt (k : ℝ) = 0 := by
  rw [distToInt_eq_min_fract, Int.fract_intCast]; simp

@[simp, grind =] theorem distToInt_zero : distToInt 0 = 0 := by
  simpa using distToInt_intCast 0

theorem distToInt_eq_zero_iff (x : ℝ) : distToInt x = 0 ↔ ∃ k : ℤ, x = (k : ℝ) := by
  rw [distToInt_eq_min_fract]
  constructor
  · intro h
    have hmin : Int.fract x = 0 ∨ 1 - Int.fract x = 0 := by
      rcases min_choice (Int.fract x) (1 - Int.fract x) with hm | hm
      · left; linarith
      · right; linarith
    rcases hmin with h0 | h1
    · exact ⟨⌊x⌋, by have := Int.fract_eq_zero_iff.mp h0; linarith [Int.fract_add_floor x]⟩
    · linarith [Int.fract_lt_one x]
  · rintro ⟨k, rfl⟩; simp

private lemma abs_sin_add_int_mul_pi (y : ℝ) (n : ℤ) :
    |Real.sin (y + (n : ℝ) * Real.pi)| = |Real.sin y| := by
  rw [Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

/-- Jordan's inequality on `ℝ/ℤ`: `2 * distToInt x ≤ |Real.sin (π * x)|`. -/
theorem two_mul_distToInt_le_abs_sin_pi (x : ℝ) :
    2 * distToInt x ≤ |Real.sin (Real.pi * x)| := by
  set n : ℤ := ⌊x⌋
  set t : ℝ := Int.fract x
  have ht0 : 0 ≤ t := Int.fract_nonneg x
  have ht1 : t < 1 := Int.fract_lt_one x
  have hx : x = t + (n : ℝ) := (Int.fract_add_floor x).symm
  have hsin : |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * t)| := by
    rw [hx, mul_add, mul_comm Real.pi (n : ℝ), abs_sin_add_int_mul_pi]
  rw [hsin, distToInt_eq_min_fract]
  rcases le_total t (1 / 2) with h | h
  · rw [min_eq_left (by linarith)]
    have hle : 2 / Real.pi * (Real.pi * t) ≤ Real.sin (Real.pi * t) :=
      Real.mul_le_sin (by positivity) (by nlinarith [Real.pi_pos])
    have hpi : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp [Real.pi_ne_zero]
    rw [hpi] at hle
    exact hle.trans (le_abs_self _)
  · rw [min_eq_right (by linarith)]
    have hsin' : Real.sin (Real.pi * t) = Real.sin (Real.pi * (1 - t)) := by
      rw [mul_sub, mul_one, Real.sin_pi_sub]
    rw [hsin']
    have hle : 2 / Real.pi * (Real.pi * (1 - t)) ≤ Real.sin (Real.pi * (1 - t)) :=
      Real.mul_le_sin (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hpi : 2 / Real.pi * (Real.pi * (1 - t)) = 2 * (1 - t) := by
      field_simp [Real.pi_ne_zero]
    rw [hpi] at hle
    exact hle.trans (le_abs_self _)

/-- Lattice pairing `i · ω = ∑ v, (i v : ℝ) * ω v` between `i : Fin d → ℤ` and `ω : Fin d → ℝ`. -/
def latticeDot {d : ℕ} (i : Fin d → ℤ) (ω : Fin d → ℝ) : ℝ :=
  ∑ v : Fin d, (i v : ℝ) * ω v

theorem latticeDot_def {d : ℕ} (i : Fin d → ℤ) (ω : Fin d → ℝ) :
    latticeDot i ω = ∑ v : Fin d, (i v : ℝ) * ω v := rfl

@[simp, grind =] theorem latticeDot_zero {d : ℕ} (ω : Fin d → ℝ) :
    latticeDot (0 : Fin d → ℤ) ω = 0 := by simp [latticeDot]

@[simp, grind =] theorem latticeDot_add {d : ℕ} (i j : Fin d → ℤ) (ω : Fin d → ℝ) :
    latticeDot (i + j) ω = latticeDot i ω + latticeDot j ω := by
  simp only [latticeDot, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

@[simp, grind =] theorem latticeDot_sub {d : ℕ} (i j : Fin d → ℤ) (ω : Fin d → ℝ) :
    latticeDot (i - j) ω = latticeDot i ω - latticeDot j ω := by
  simp only [latticeDot, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

@[simp, grind =] theorem latticeDot_neg {d : ℕ} (i : Fin d → ℤ) (ω : Fin d → ℝ) :
    latticeDot (-i) ω = -latticeDot i ω := by
  simp only [latticeDot, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

@[grind =] theorem latticeDot_smul {d : ℕ} (c : ℤ) (i : Fin d → ℤ) (ω : Fin d → ℝ) :
    latticeDot (c • i) ω = (c : ℝ) * latticeDot i ω := by
  simp only [latticeDot, Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, Finset.mul_sum]

/-- A frequency vector `ω : Fin d → ℝ` is `(τ, γ)`-Diophantine if `0 < τ`, `0 < γ`, and
`γ / ‖i‖ ^ τ ≤ distToInt (latticeDot i ω)` for all nonzero `i : Fin d → ℤ`. -/
def IsDiophantineFreq {d : ℕ} (τ γ : ℝ) (ω : Fin d → ℝ) : Prop :=
  0 < τ ∧ 0 < γ ∧ ∀ i : Fin d → ℤ, i ≠ 0 → γ / ‖i‖ ^ τ ≤ distToInt (latticeDot i ω)

theorem isDiophantineFreq_def {d : ℕ} (τ γ : ℝ) (ω : Fin d → ℝ) :
    IsDiophantineFreq τ γ ω =
      (0 < τ ∧ 0 < γ ∧ ∀ i : Fin d → ℤ, i ≠ 0 → γ / ‖i‖ ^ τ ≤ distToInt (latticeDot i ω)) := rfl

@[simp, grind =] theorem isDiophantineFreq_iff {d : ℕ} (τ γ : ℝ) (ω : Fin d → ℝ) :
    IsDiophantineFreq τ γ ω ↔
      0 < τ ∧ 0 < γ ∧ ∀ i : Fin d → ℤ, i ≠ 0 → γ / ‖i‖ ^ τ ≤ distToInt (latticeDot i ω) :=
  Iff.rfl

/-- Positive witness: the golden ratio `(1 + √5) / 2` is `(1, 1 / 3)`-Diophantine for `d = 1`. -/
theorem isDiophantineFreq_goldenRatio_fin1 :
    IsDiophantineFreq 1 (1 / 3) (fun _ : Fin 1 ↦ (1 + Real.sqrt 5) / 2) := by
  refine ⟨zero_lt_one, by norm_num, fun i hi ↦ ?_⟩
  set φ : ℝ := (1 + Real.sqrt 5) / 2
  have hq_ne : i 0 ≠ 0 := fun h0 ↦ hi (by ext v; fin_cases v; exact h0)
  have hnorm_i : ‖i‖ = |(i 0 : ℝ)| := by
    rw [Pi.norm_def, Finset.univ_unique]
    simp [Int.norm_eq_abs]
  have hdot : latticeDot i (fun _ : Fin 1 ↦ φ) = (i 0 : ℝ) * φ := by
    simp [latticeDot, Finset.univ_unique]
  rw [hdot, hnorm_i, Real.rpow_one]
  refine le_ciInf fun p ↦ ?_
  have hq_abs_pos : 0 < |(i 0 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hq_ne)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hphi_sq : φ ^ 2 = φ + 1 := by dsimp [φ]; nlinarith [hsq5]
  by_cases hbig : 1 / 3 ≤ |(i 0 : ℝ) * φ - (p : ℝ)|
  · have h1le : (1 : ℝ) ≤ |(i 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hq_ne
    have hdiv : (1 / 3 : ℝ) / |(i 0 : ℝ)| ≤ 1 / 3 := div_le_self (by norm_num) h1le
    exact hdiv.trans hbig
  · push Not at hbig
    set q : ℤ := i 0
    have hint_ne : p ^ 2 - p * q - q ^ 2 ≠ 0 := by
      intro h0
      have h0r : ((p : ℝ) - (q : ℝ) * φ) * ((p : ℝ) - (q : ℝ) * (1 - φ)) = 0 := by
        have hid : ((p : ℝ) - (q : ℝ) * φ) * ((p : ℝ) - (q : ℝ) * (1 - φ)) =
            ((p ^ 2 - p * q - q ^ 2 : ℤ) : ℝ) := by
          push_cast; nlinarith [hphi_sq]
        rw [hid, h0, Int.cast_zero]
      have hfactor : (p : ℝ) = (q : ℝ) * φ ∨ (p : ℝ) = (q : ℝ) * (1 - φ) := by
        rcases mul_eq_zero.mp h0r with h1 | h2
        · left; linarith
        · right; linarith
      have hrat : Real.sqrt 5 = ((2 * p - q : ℤ) : ℝ) / (q : ℝ) ∨
          Real.sqrt 5 = ((q - 2 * p : ℤ) : ℝ) / (q : ℝ) := by
        have hq0 : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq_ne
        rcases hfactor with h1 | h2
        · left; push_cast; field_simp [hq0]; dsimp [φ] at h1; linarith
        · right; push_cast; field_simp [hq0]; dsimp [φ] at h2; linarith
      have hsq_eq : ∀ m : ℤ, Real.sqrt 5 ≠ (m : ℝ) / (q : ℝ) := by
        intro m hm
        have hq0 : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq_ne
        have hmq : (m : ℝ) = (q : ℝ) * Real.sqrt 5 := by
          have := congrArg (fun t ↦ (q : ℝ) * t) hm
          field_simp [hq0] at this; linarith
        have hsq_r : (m : ℝ) ^ 2 = 5 * (q : ℝ) ^ 2 := by
          calc (m : ℝ) ^ 2 = ((q : ℝ) * Real.sqrt 5) ^ 2 := by rw [hmq]
            _ = (q : ℝ) ^ 2 * Real.sqrt 5 ^ 2 := by ring
            _ = 5 * (q : ℝ) ^ 2 := by rw [hsq5]; ring
        have hsq_z : m ^ 2 = 5 * q ^ 2 := by exact_mod_cast hsq_r
        have hnat : m.natAbs ^ 2 = 5 * q.natAbs ^ 2 := by
          have h1 : ((m.natAbs ^ 2 : ℕ) : ℤ) = ((5 * q.natAbs ^ 2 : ℕ) : ℤ) := by
            push_cast; rw [sq_abs, sq_abs]; exact hsq_z
          exact_mod_cast h1
        have hq_nat_pos : 0 < q.natAbs := Int.natAbs_pos.mpr hq_ne
        have hpad : Nat.factorization (m.natAbs ^ 2) 5 = Nat.factorization (5 * q.natAbs ^ 2) 5 :=
          congrArg (fun n ↦ n.factorization 5) hnat
        have h5prime : Nat.Prime 5 := by decide
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          Nat.factorization_mul (by norm_num) (pow_ne_zero 2 (Nat.ne_of_gt hq_nat_pos)),
          Finsupp.add_apply, Nat.Prime.factorization_self h5prime,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hpad
        omega
      rcases hrat with h1 | h2
      · exact hsq_eq _ h1
      · exact hsq_eq _ h2
    have hnorm_ge : (1 : ℝ) ≤ |((p ^ 2 - p * q - q ^ 2 : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs hint_ne
    have hprod : |((p ^ 2 - p * q - q ^ 2 : ℤ) : ℝ)| =
        |(q : ℝ) * φ - (p : ℝ)| * |(p : ℝ) - (q : ℝ) * (1 - φ)| := by
      have hid : ((p ^ 2 - p * q - q ^ 2 : ℤ) : ℝ) =
          -((q : ℝ) * φ - (p : ℝ)) * ((p : ℝ) - (q : ℝ) * (1 - φ)) := by
        push_cast; nlinarith [hphi_sq]
      rw [hid, abs_mul, abs_neg]
    have hother : |(p : ℝ) - (q : ℝ) * (1 - φ)| ≤ 3 * |(q : ℝ)| := by
      have hdecomp : (p : ℝ) - (q : ℝ) * (1 - φ) =
          ((p : ℝ) - (q : ℝ) * φ) + (q : ℝ) * Real.sqrt 5 := by dsimp [φ]; ring
      rw [hdecomp]
      have h1 : |(p : ℝ) - (q : ℝ) * φ| < 1 / 3 := by rwa [abs_sub_comm]
      have h2 : |(q : ℝ) * Real.sqrt 5| = |(q : ℝ)| * Real.sqrt 5 := by
        rw [abs_mul, abs_of_pos hsqrt5_pos]
      have hq1 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq_ne
      have hsqrt_le : Real.sqrt 5 ≤ 8 / 3 := by
        nlinarith [hsq5, hsqrt5_pos]
      calc |((p : ℝ) - (q : ℝ) * φ) + (q : ℝ) * Real.sqrt 5|
          ≤ |(p : ℝ) - (q : ℝ) * φ| + |(q : ℝ) * Real.sqrt 5| := abs_add_le _ _
        _ ≤ 1 / 3 + |(q : ℝ)| * Real.sqrt 5 := by rw [h2]; linarith
        _ ≤ 3 * |(q : ℝ)| := by nlinarith
    have hmul : (1 : ℝ) ≤ |(q : ℝ) * φ - (p : ℝ)| * (3 * |(q : ℝ)|) := by
      rw [hprod] at hnorm_ge
      exact hnorm_ge.trans (mul_le_mul_of_nonneg_left hother (abs_nonneg _))
    rw [div_le_iff₀ hq_abs_pos]
    linarith

/-- Negative witness: `ω = 0` is not `(τ, γ)`-Diophantine for any `τ, γ`. -/
theorem not_isDiophantineFreq_zero_fin1 (τ γ : ℝ) :
    ¬ IsDiophantineFreq τ γ (0 : Fin 1 → ℝ) := by
  rintro ⟨_, hγ, h⟩
  let i : Fin 1 → ℤ := fun _ ↦ 1
  have hi : i ≠ 0 := fun h0 ↦ by
    have := congrFun h0 0; norm_num [i] at this
  have hle := h i hi
  have hdot : latticeDot i (0 : Fin 1 → ℝ) = 0 := by simp [latticeDot]
  rw [hdot, distToInt_zero] at hle
  have hpos : 0 < γ / ‖i‖ ^ τ :=
    div_pos hγ (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (one_le_norm_of_ne_zero hi)) τ)
  linarith

end Diophantine

/-! ### 2. Translation-invariant function Banach algebras and quotient sequence algebras -/

/-- A commutative unital complex Banach algebra `F` embedded faithfully into `ℝ → ℂ` with an
isometric translation action `(σ_t f)(x) = f(x - t)`. -/
class TransInvFunBanachAlgebra (F : Type*) [NormedCommRing F] [NormedAlgebra ℂ F]
    [CompleteSpace F] [NormOneClass F] where
  /-- Pointwise function evaluation as a unital `ℂ`-algebra homomorphism. -/
  toFun : F →ₐ[ℂ] (ℝ → ℂ)
  /-- Function evaluation separates elements of `F`. -/
  toFun_inj : ∀ {f₁ f₂ : F}, (∀ x, toFun f₁ x = toFun f₂ x) → f₁ = f₂
  /-- Translation endomorphism `σ_t` on `F` for each real shift `t : ℝ`. -/
  shift : ℝ → F →ₐ[ℂ] F
  /-- Pointwise formula `(σ_t f)(x) = f(x - t)` for translations. -/
  toFun_shift : ∀ (t : ℝ) (f : F) (x : ℝ), toFun (shift t f) x = toFun f (x - t)
  /-- Isometric translation invariance `‖σ_t f‖ = ‖f‖`. -/
  norm_shift : ∀ (t : ℝ) (f : F), ‖shift t f‖ = ‖f‖

section TransInvFunAPI

variable {F : Type*} [NormedCommRing F] [NormedAlgebra ℂ F] [CompleteSpace F] [NormOneClass F]
  [TransInvFunBanachAlgebra F]

@[simp, grind =] theorem toFun_shift_apply (t : ℝ) (f : F) (x : ℝ) :
    TransInvFunBanachAlgebra.toFun (TransInvFunBanachAlgebra.shift t f) x =
      TransInvFunBanachAlgebra.toFun f (x - t) := TransInvFunBanachAlgebra.toFun_shift t f x

@[simp, grind =] theorem norm_fun_shift_eq (t : ℝ) (f : F) :
    ‖TransInvFunBanachAlgebra.shift t f‖ = ‖f‖ := TransInvFunBanachAlgebra.norm_shift t f

@[simp, grind =] theorem fun_shift_zero (f : F) :
    TransInvFunBanachAlgebra.shift (0 : ℝ) f = f :=
  TransInvFunBanachAlgebra.toFun_inj fun x ↦ by
    rw [TransInvFunBanachAlgebra.toFun_shift, sub_zero]

@[simp, grind =] theorem fun_shift_add (t₁ t₂ : ℝ) (f : F) :
    TransInvFunBanachAlgebra.shift (t₁ + t₂) f =
      TransInvFunBanachAlgebra.shift t₁ (TransInvFunBanachAlgebra.shift t₂ f) :=
  TransInvFunBanachAlgebra.toFun_inj fun x ↦ by
    rw [TransInvFunBanachAlgebra.toFun_shift, TransInvFunBanachAlgebra.toFun_shift,
      TransInvFunBanachAlgebra.toFun_shift, sub_sub]

/-- Uniform pointwise bound: every value `|(toFun f) x|` is bounded by `‖f‖`. -/
theorem norm_toFun_le (f : F) (x : ℝ) : ‖TransInvFunBanachAlgebra.toFun f x‖ ≤ ‖f‖ := by
  by_contra! hlt
  set z : ℂ := TransInvFunBanachAlgebra.toFun f x
  have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt (norm_nonneg f) hlt
  have hnorm_lt : ‖z⁻¹ • f‖ < 1 := calc
    ‖z⁻¹ • f‖ ≤ ‖z⁻¹‖ * ‖f‖ := norm_smul_le z⁻¹ f
    _ = ‖z‖⁻¹ * ‖f‖ := by rw [norm_inv]
    _ < ‖z‖⁻¹ * ‖z‖ := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hz_pos)
    _ = 1 := inv_mul_cancel₀ hz_pos.ne'
  let ev : F →+* ℂ := (Pi.evalRingHom (fun _ : ℝ ↦ ℂ) x).comp
    (TransInvFunBanachAlgebra.toFun (F := F)).toRingHom
  have hev_unit : IsUnit (ev (1 - z⁻¹ • f)) := (isUnit_one_sub_of_norm_lt_one hnorm_lt).map ev
  have hev_zero : ev (1 - z⁻¹ • f) = 0 := by
    change TransInvFunBanachAlgebra.toFun (1 - z⁻¹ • f) x = 0
    rw [map_sub, map_one, map_smul, Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
    change 1 - z⁻¹ * z = 0; rw [inv_mul_cancel₀ (norm_pos_iff.mp hz_pos), sub_self]
  rw [hev_zero] at hev_unit; exact not_isUnit_zero hev_unit

end TransInvFunAPI

section QuasiPeriodicDefs

/-- The evaluation homomorphism `f ↦ (i ↦ (toFun f) (i · ω))` from `F` to `(Fin d → ℤ) → ℂ`. -/
def quasiPeriodicEval {d : ℕ} (F : Type*) [NormedCommRing F] [NormedAlgebra ℂ F] [CompleteSpace F]
    [NormOneClass F] [TransInvFunBanachAlgebra F] (ω : Fin d → ℝ) :
    F →ₐ[ℂ] (Fin d → ℤ) → ℂ where
  toFun f i := TransInvFunBanachAlgebra.toFun f (latticeDot i ω)
  map_one' := by ext i; simp
  map_mul' f g := by ext i; simp
  map_zero' := by ext i; simp
  map_add' f g := by ext i; simp
  commutes' c := by ext i; simp

/-- The ideal of elements of `F` vanishing on all quasi-periodic lattice points `i · ω`. -/
def quasiPeriodicKernel {d : ℕ} (F : Type*) [NormedCommRing F] [NormedAlgebra ℂ F]
    [CompleteSpace F] [NormOneClass F] [TransInvFunBanachAlgebra F] (ω : Fin d → ℝ) : Ideal F :=
  RingHom.ker (quasiPeriodicEval F ω).toRingHom

/-- The quotient sequence Banach algebra `𝔟(F, ω) = F ⧸ quasiPeriodicKernel F ω`. -/
abbrev QuasiPeriodicSeqAlgebra (d : ℕ) (F : Type*) [NormedCommRing F] [NormedAlgebra ℂ F]
    [CompleteSpace F] [NormOneClass F] [TransInvFunBanachAlgebra F] (ω : Fin d → ℝ) : Type _ :=
  F ⧸ quasiPeriodicKernel F ω

end QuasiPeriodicDefs

section QuasiPeriodicAPI

variable {F : Type*} [NormedCommRing F] [NormedAlgebra ℂ F] [CompleteSpace F] [NormOneClass F]
  [TransInvFunBanachAlgebra F]

@[simp, grind =] theorem quasiPeriodicEval_apply {d : ℕ} (ω : Fin d → ℝ) (f : F)
    (i : Fin d → ℤ) :
    quasiPeriodicEval F ω f i = TransInvFunBanachAlgebra.toFun f (latticeDot i ω) := rfl

theorem quasiPeriodicKernel_def {d : ℕ} (ω : Fin d → ℝ) :
    quasiPeriodicKernel F ω = RingHom.ker (quasiPeriodicEval F ω).toRingHom := rfl

@[simp, grind =] theorem mem_quasiPeriodicKernel_iff {d : ℕ} (ω : Fin d → ℝ) (f : F) :
    f ∈ quasiPeriodicKernel F ω ↔
      ∀ i : Fin d → ℤ, TransInvFunBanachAlgebra.toFun f (latticeDot i ω) = 0 := by
  change quasiPeriodicEval F ω f = 0 ↔ _
  exact funext_iff

/-- The quasi-periodic kernel ideal is closed in `F`. -/
theorem isClosed_quasiPeriodicKernel {d : ℕ} (ω : Fin d → ℝ) :
    IsClosed (quasiPeriodicKernel F ω : Set F) := by
  have heq : (quasiPeriodicKernel F ω : Set F) =
      ⋂ i : Fin d → ℤ, {f : F | TransInvFunBanachAlgebra.toFun f (latticeDot i ω) = 0} := by
    ext f; simp [mem_quasiPeriodicKernel_iff]
  rw [heq]
  refine isClosed_iInter fun i ↦ ?_
  let evL : F →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun f ↦ TransInvFunBanachAlgebra.toFun f (latticeDot i ω)
      map_add' := fun f g ↦ by simp
      map_smul' := fun c f ↦ by simp }
    1 (fun f ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
      norm_toFun_le f (latticeDot i ω))
  exact isClosed_singleton.preimage evL.continuous

instance instIsClosedQuasiPeriodicKernel {d : ℕ} (ω : Fin d → ℝ) :
    IsClosed (quasiPeriodicKernel F ω : Set F) := isClosed_quasiPeriodicKernel ω

instance instNormOneClassQuasiPeriodicSeqAlgebra {d : ℕ} (ω : Fin d → ℝ) :
    NormOneClass (QuasiPeriodicSeqAlgebra d F ω) where
  norm_one := by
    apply le_antisymm
    · have h := Ideal.Quotient.norm_mk_le (quasiPeriodicKernel F ω) (1 : F)
      simpa only [map_one, norm_one] using h
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨f, hf, hfnorm⟩ := Ideal.Quotient.norm_mk_lt (1 : QuasiPeriodicSeqAlgebra d F ω) hε
      have h1 : TransInvFunBanachAlgebra.toFun f (latticeDot (0 : Fin d → ℤ) ω) = 1 := by
        have hker : f - 1 ∈ quasiPeriodicKernel F ω := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, hf, sub_self]
        have h0 := (mem_quasiPeriodicKernel_iff ω (f - 1)).mp hker 0
        simp only [map_sub, map_one, Pi.sub_apply, Pi.one_apply, sub_eq_zero] at h0
        exact h0
      have hle : (1 : ℝ) ≤ ‖f‖ := by
        calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
          _ = ‖TransInvFunBanachAlgebra.toFun f (latticeDot (0 : Fin d → ℤ) ω)‖ := by rw [h1]
          _ ≤ ‖f‖ := norm_toFun_le f _
      linarith

/-- Translation `σ_j` on `F ⧸ quasiPeriodicKernel F ω` induced by `shift (j · ω)` on `F`. -/
noncomputable def quasiPeriodicShift {d : ℕ} (ω : Fin d → ℝ) (j : Fin d → ℤ) :
    QuasiPeriodicSeqAlgebra d F ω →ₐ[ℂ] QuasiPeriodicSeqAlgebra d F ω :=
  Ideal.Quotient.liftₐ (quasiPeriodicKernel F ω)
    ((Ideal.Quotient.mkₐ ℂ (quasiPeriodicKernel F ω)).comp
      (TransInvFunBanachAlgebra.shift (latticeDot j ω)))
    (fun f hf ↦ by
      change Ideal.Quotient.mk (quasiPeriodicKernel F ω)
        (TransInvFunBanachAlgebra.shift (latticeDot j ω) f) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, mem_quasiPeriodicKernel_iff]
      intro i
      rw [toFun_shift_apply, ← latticeDot_sub]
      exact (mem_quasiPeriodicKernel_iff ω f).mp hf (i - j))

@[simp, grind =] theorem quasiPeriodicShift_mk {d : ℕ} (ω : Fin d → ℝ) (j : Fin d → ℤ) (f : F) :
    quasiPeriodicShift ω j (Ideal.Quotient.mk (quasiPeriodicKernel F ω) f) =
      Ideal.Quotient.mk (quasiPeriodicKernel F ω)
        (TransInvFunBanachAlgebra.shift (latticeDot j ω) f) := rfl

private lemma norm_quasiPeriodicShift_le {d : ℕ} (ω : Fin d → ℝ) (j : Fin d → ℤ)
    (q : QuasiPeriodicSeqAlgebra d F ω) :
    ‖quasiPeriodicShift ω j q‖ ≤ ‖q‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨f, rfl, hfnorm⟩ := Ideal.Quotient.norm_mk_lt q hε
  calc ‖quasiPeriodicShift ω j (Ideal.Quotient.mk (quasiPeriodicKernel F ω) f)‖
      = ‖Ideal.Quotient.mk (quasiPeriodicKernel F ω)
          (TransInvFunBanachAlgebra.shift (latticeDot j ω) f)‖ := rfl
    _ ≤ ‖TransInvFunBanachAlgebra.shift (latticeDot j ω) f‖ := Ideal.Quotient.norm_mk_le _ _
    _ = ‖f‖ := norm_fun_shift_eq _ _
    _ ≤ ‖Ideal.Quotient.mk (quasiPeriodicKernel F ω) f‖ + ε := hfnorm.le

/-- `QuasiPeriodicSeqAlgebra d F ω` is a translation-invariant sequence Banach algebra. -/
noncomputable instance instTransInvSeqBanachAlgebraQuasiPeriodic {d : ℕ} (ω : Fin d → ℝ) :
    TransInvSeqBanachAlgebra d (QuasiPeriodicSeqAlgebra d F ω) where
  toSeq := Ideal.Quotient.liftₐ (quasiPeriodicKernel F ω) (quasiPeriodicEval F ω)
    (fun f hf ↦ hf)
  toSeq_inj := by
    intro q₁ q₂ h
    obtain ⟨f₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
    obtain ⟨f₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
    rw [Ideal.Quotient.eq, mem_quasiPeriodicKernel_iff]
    intro i
    have hi := h i
    change TransInvFunBanachAlgebra.toFun f₁ (latticeDot i ω) =
      TransInvFunBanachAlgebra.toFun f₂ (latticeDot i ω) at hi
    simp [hi]
  shift := quasiPeriodicShift ω
  toSeq_shift j q i := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    change TransInvFunBanachAlgebra.toFun (TransInvFunBanachAlgebra.shift (latticeDot j ω) f)
        (latticeDot i ω) = TransInvFunBanachAlgebra.toFun f (latticeDot (i - j) ω)
    rw [toFun_shift_apply, latticeDot_sub]
  norm_shift j q := by
    apply le_antisymm (norm_quasiPeriodicShift_le ω j q)
    have hinv : quasiPeriodicShift ω (-j) (quasiPeriodicShift ω j q) = q := by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      simp only [quasiPeriodicShift_mk, ← fun_shift_add, latticeDot_neg, neg_add_cancel,
        fun_shift_zero]
    calc ‖q‖ = ‖quasiPeriodicShift ω (-j) (quasiPeriodicShift ω j q)‖ := by rw [hinv]
      _ ≤ ‖quasiPeriodicShift ω j q‖ := norm_quasiPeriodicShift_le ω (-j) _

@[simp, grind =] theorem toSeq_mk_quasiPeriodic {d : ℕ} (ω : Fin d → ℝ) (f : F) (i : Fin d → ℤ) :
    TransInvSeqBanachAlgebra.toSeq (Ideal.Quotient.mk (quasiPeriodicKernel F ω) f) i =
      TransInvFunBanachAlgebra.toFun f (latticeDot i ω) := rfl

/-- Every quotient element `q : QuasiPeriodicSeqAlgebra d F ω` lifts to an element `f : F` of norm
at most `2 * ‖q‖`. -/
theorem exists_lift_norm_le_two_mul {d : ℕ} (ω : Fin d → ℝ)
    (q : QuasiPeriodicSeqAlgebra d F ω) :
    ∃ f : F, Ideal.Quotient.mk (quasiPeriodicKernel F ω) f = q ∧ ‖f‖ ≤ 2 * ‖q‖ := by
  by_cases hq : q = 0
  · subst hq; exact ⟨0, map_zero _, by simp⟩
  · have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
    obtain ⟨f, hf, hfnorm⟩ := Ideal.Quotient.norm_mk_lt q hqpos
    exact ⟨f, hf, by linarith⟩

/-- A function `f : ℝ → ℂ` satisfying the distal resolvent bound in `F` induces a `(τ, γ)`-distal
sequence `i ↦ f (i · ω)` in `QuasiPeriodicSeqAlgebra d F ω`. -/
theorem isDistalSeq_of_funDistal {d : ℕ} (ω : Fin d → ℝ) {τ γ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    {f : ℝ → ℂ}
    (hf : ∀ i : Fin d → ℤ, i ≠ 0 →
      (∀ x : ℝ, f x - f (x - latticeDot i ω) ≠ 0) ∧
        ∃ b : F, (∀ x : ℝ, TransInvFunBanachAlgebra.toFun b x = (f x - f (x - latticeDot i ω))⁻¹) ∧
          ‖b‖ ≤ γ⁻¹ * ‖i‖ ^ τ) :
    IsDistalSeq (QuasiPeriodicSeqAlgebra d F ω) τ γ (fun i ↦ f (latticeDot i ω)) := by
  refine ⟨hτ, hγ, fun k hk ↦ ?_⟩
  obtain ⟨hne, b, hb_eq, hb_norm⟩ := hf k hk
  refine ⟨fun i ↦ ?_, Ideal.Quotient.mk (quasiPeriodicKernel F ω) b, fun i ↦ ?_, ?_⟩
  · dsimp only; rw [latticeDot_sub]; exact hne (latticeDot i ω)
  · dsimp only; rw [toSeq_mk_quasiPeriodic, hb_eq (latticeDot i ω), latticeDot_sub]
  · exact (Ideal.Quotient.norm_mk_le _ b).trans hb_norm

end QuasiPeriodicAPI

/-! ### 3. Periodic bounded-variation Banach algebra `ℑ` and sawtooth potential -/

section PeriodicBVSpace

/-- A `1`-periodic complex-valued function on `ℝ` of bounded variation on `[0, 1]`. -/
@[ext]
structure PeriodicBV where
  /-- The underlying function `ℝ → ℂ`. -/
  toFun : ℝ → ℂ
  /-- Periodicity `f (x + 1) = f x`. -/
  periodic : Function.Periodic toFun 1
  /-- Bounded variation on `[0, 1]`. -/
  boundedVariation : BoundedVariationOn toFun (Set.Icc 0 1)

private lemma eVariationOn_add_le {f g : ℝ → ℂ} {s : Set ℝ} :
    eVariationOn (f + g) s ≤ eVariationOn f s + eVariationOn g s := by
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  calc ∑ i ∈ Finset.range n, edist ((f + g) (u (i + 1))) ((f + g) (u i))
      ≤ ∑ i ∈ Finset.range n, (edist (f (u (i + 1))) (f (u i)) +
          edist (g (u (i + 1))) (g (u i))) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [Pi.add_apply, eDist_eq_eNorm_sub]
        have h : f (u (i + 1)) + g (u (i + 1)) - (f (u i) + g (u i)) =
            (f (u (i + 1)) - f (u i)) + (g (u (i + 1)) - g (u i)) := by ring
        rw [h]; exact eNorm_add_le _ _
    _ = (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) +
          ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) := Finset.sum_add_distrib
    _ ≤ eVariationOn f s + eVariationOn g s :=
        add_le_add (eVariationOn.sum_le hu hus) (eVariationOn.sum_le hu hus)

private lemma eVariationOn_neg_eq {f : ℝ → ℂ} {s : Set ℝ} :
    eVariationOn (-f) s = eVariationOn f s := by
  dsimp only [eVariationOn]
  refine iSup_congr fun ⟨n, u, hu, hus⟩ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.neg_apply, eDist_eq_eNorm_sub]
  rw [show -f (u (i + 1)) - -f (u i) = -(f (u (i + 1)) - f (u i)) by ring, eNorm_neg]

private lemma eVariationOn_const_smul_eq (c : ℂ) (f : ℝ → ℂ) (s : Set ℝ) :
    eVariationOn (c • f) s = ‖c‖ₑ * eVariationOn f s := by
  by_cases hc : c = 0
  · subst hc
    have h0 : (0 : ℂ) • f = fun _ ↦ 0 := by ext; simp
    rw [h0, eNorm_zero, zero_mul]
    exact eVariationOn.constant_on (fun _ ⟨_, _, hx⟩ _ ⟨_, _, hy⟩ ↦ by rw [← hx, ← hy])
  · apply le_antisymm
    · refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
      have hterm : ∑ i ∈ Finset.range n, edist ((c • f) (u (i + 1))) ((c • f) (u i)) =
          ‖c‖ₑ * ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul, eDist_eq_eNorm_sub, ← mul_sub, eNorm_mul]
      rw [hterm]
      exact mul_le_mul_right (eVariationOn.sum_le hu hus) ‖c‖ₑ
    · have hle : eVariationOn f s = eVariationOn (c⁻¹ • (c • f)) s := by
        congr 1; ext x; simp [hc]
      have h1 : eVariationOn (c⁻¹ • (c • f)) s ≤ ‖c⁻¹‖ₑ * eVariationOn (c • f) s := by
        refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
        have hterm : ∑ i ∈ Finset.range n, edist ((c⁻¹ • (c • f)) (u (i + 1)))
              ((c⁻¹ • (c • f)) (u i)) =
            ‖c⁻¹‖ₑ * ∑ i ∈ Finset.range n, edist ((c • f) (u (i + 1))) ((c • f) (u i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul, eDist_eq_eNorm_sub, ← mul_sub, eNorm_mul]
        rw [hterm]
        exact mul_le_mul_right (eVariationOn.sum_le hu hus) ‖c⁻¹‖ₑ
      have hmul := mul_le_mul_right (hle.le.trans h1) ‖c‖ₑ
      rw [← mul_assoc, ← eNorm_mul, mul_inv_cancel₀ hc, eNorm_one, one_mul] at hmul
      exact hmul

private lemma eVariationOn_mul_le_of_bdd {f g : ℝ → ℂ} {s : Set ℝ} {C D : ℝ≥0∞}
    (hf : ∀ x ∈ s, ‖f x‖ₑ ≤ C) (hg : ∀ x ∈ s, ‖g x‖ₑ ≤ D) :
    eVariationOn (f * g) s ≤ C * eVariationOn g s + D * eVariationOn f s := by
  simpa using eVariationOn_smul_le (𝕜 := ℂ) hf hg

private lemma PeriodicBV.bddAbove_range_norm (f : PeriodicBV) :
    BddAbove (Set.range fun x : ℝ ↦ ‖f.toFun x‖) := by
  refine ⟨‖f.toFun 0‖ + (eVariationOn f.toFun (Set.Icc 0 1)).toReal, ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  have hfr_mem : Int.fract x ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hper : f.toFun x = f.toFun (Int.fract x) := by
    have hx : x = Int.fract x + (⌊x⌋ : ℝ) * 1 := by
      rw [mul_one, Int.fract_add_floor]
    conv_lhs => rw [hx]
    exact f.periodic.int_mul ⌊x⌋ (Int.fract x)
  rw [hper]
  have hdist : dist (f.toFun (Int.fract x)) (f.toFun 0) ≤
      (eVariationOn f.toFun (Set.Icc 0 1)).toReal :=
    f.boundedVariation.dist_le hfr_mem h0_mem
  rw [dist_eq_norm] at hdist
  have htri : ‖f.toFun (Int.fract x)‖ ≤ ‖f.toFun 0‖ + ‖f.toFun (Int.fract x) - f.toFun 0‖ := by
    calc ‖f.toFun (Int.fract x)‖ = ‖f.toFun 0 + (f.toFun (Int.fract x) - f.toFun 0)‖ := by
          congr 1; ring
      _ ≤ ‖f.toFun 0‖ + ‖f.toFun (Int.fract x) - f.toFun 0‖ := norm_add_le _ _
  linarith

private lemma PeriodicBV.norm_apply_le_iSup (f : PeriodicBV) (x : ℝ) :
    ‖f.toFun x‖ ≤ ⨆ y : ℝ, ‖f.toFun y‖ :=
  le_ciSup f.bddAbove_range_norm x

private lemma PeriodicBV.iSup_nonneg (f : PeriodicBV) : 0 ≤ ⨆ y : ℝ, ‖f.toFun y‖ :=
  (norm_nonneg (f.toFun 0)).trans (f.norm_apply_le_iSup 0)

instance instZeroPeriodicBV : Zero PeriodicBV where
  zero := ⟨0, fun _ ↦ rfl, by
    change eVariationOn (0 : ℝ → ℂ) (Set.Icc 0 1) ≠ ⊤
    rw [eVariationOn.constant_on (fun _ ⟨_, _, hx⟩ _ ⟨_, _, hy⟩ ↦ by rw [← hx, ← hy]; rfl)]
    exact ENNReal.zero_ne_top⟩

instance instOnePeriodicBV : One PeriodicBV where
  one := ⟨1, fun _ ↦ rfl, by
    change eVariationOn (1 : ℝ → ℂ) (Set.Icc 0 1) ≠ ⊤
    rw [eVariationOn.constant_on (fun _ ⟨_, _, hx⟩ _ ⟨_, _, hy⟩ ↦ by rw [← hx, ← hy]; rfl)]
    exact ENNReal.zero_ne_top⟩

instance instAddPeriodicBV : Add PeriodicBV where
  add f g := ⟨f.toFun + g.toFun, fun x ↦ by simp [f.periodic x, g.periodic x], by
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨f.boundedVariation, g.boundedVariation⟩)
      eVariationOn_add_le⟩

instance instNegPeriodicBV : Neg PeriodicBV where
  neg f := ⟨-f.toFun, fun x ↦ by simp [f.periodic x], by
    change eVariationOn (-f.toFun) (Set.Icc 0 1) ≠ ⊤
    rw [eVariationOn_neg_eq]; exact f.boundedVariation⟩

instance instSubPeriodicBV : Sub PeriodicBV where
  sub f g := ⟨f.toFun - g.toFun, fun x ↦ by simp [f.periodic x, g.periodic x], by
    change eVariationOn (f.toFun - g.toFun) (Set.Icc 0 1) ≠ ⊤
    rw [sub_eq_add_neg]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨f.boundedVariation, ?_⟩)
      eVariationOn_add_le
    rw [eVariationOn_neg_eq]; exact g.boundedVariation⟩

instance instMulPeriodicBV : Mul PeriodicBV where
  mul f g := ⟨f.toFun * g.toFun, fun x ↦ by simp [f.periodic x, g.periodic x],
    BoundedVariationOn.smul (𝕜 := ℂ) f.boundedVariation g.boundedVariation⟩

instance instSMulComplexPeriodicBV : SMul ℂ PeriodicBV where
  smul c f := ⟨c • f.toFun, fun x ↦ by simp [f.periodic x], by
    change eVariationOn (c • f.toFun) (Set.Icc 0 1) ≠ ⊤
    rw [eVariationOn_const_smul_eq]
    exact ENNReal.mul_ne_top eNorm_ne_top f.boundedVariation⟩

@[simp, grind =] theorem PeriodicBV.toFun_zero (x : ℝ) : (0 : PeriodicBV).toFun x = 0 := rfl
@[simp, grind =] theorem PeriodicBV.toFun_one (x : ℝ) : (1 : PeriodicBV).toFun x = 1 := rfl
@[simp, grind =] theorem PeriodicBV.toFun_add (f g : PeriodicBV) (x : ℝ) :
    (f + g).toFun x = f.toFun x + g.toFun x := rfl
@[simp, grind =] theorem PeriodicBV.toFun_sub (f g : PeriodicBV) (x : ℝ) :
    (f - g).toFun x = f.toFun x - g.toFun x := rfl
@[simp, grind =] theorem PeriodicBV.toFun_neg (f : PeriodicBV) (x : ℝ) :
    (-f).toFun x = -f.toFun x := rfl
@[simp, grind =] theorem PeriodicBV.toFun_mul (f g : PeriodicBV) (x : ℝ) :
    (f * g).toFun x = f.toFun x * g.toFun x := rfl
@[simp, grind =] theorem PeriodicBV.toFun_smul (c : ℂ) (f : PeriodicBV) (x : ℝ) :
    (c • f).toFun x = c * f.toFun x := rfl

instance instCommRingPeriodicBV : CommRing PeriodicBV where
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  add_assoc _ _ _ := PeriodicBV.ext (add_assoc _ _ _)
  zero_add _ := PeriodicBV.ext (zero_add _)
  add_zero _ := PeriodicBV.ext (add_zero _)
  add_comm _ _ := PeriodicBV.ext (add_comm _ _)
  neg_add_cancel _ := PeriodicBV.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := PeriodicBV.ext (sub_eq_add_neg _ _)
  mul_assoc _ _ _ := PeriodicBV.ext (mul_assoc _ _ _)
  one_mul _ := PeriodicBV.ext (one_mul _)
  mul_one _ := PeriodicBV.ext (mul_one _)
  mul_comm _ _ := PeriodicBV.ext (mul_comm _ _)
  left_distrib _ _ _ := PeriodicBV.ext (left_distrib _ _ _)
  right_distrib _ _ _ := PeriodicBV.ext (right_distrib _ _ _)
  zero_mul _ := PeriodicBV.ext (zero_mul _)
  mul_zero _ := PeriodicBV.ext (mul_zero _)

instance instModuleComplexPeriodicBV : Module ℂ PeriodicBV where
  one_smul _ := PeriodicBV.ext (by ext x; simp)
  mul_smul _ _ _ := PeriodicBV.ext (by ext x; simp [mul_assoc])
  smul_zero _ := PeriodicBV.ext (by ext x; simp)
  smul_add _ _ _ := PeriodicBV.ext (by ext x; simp [mul_add])
  add_smul _ _ _ := PeriodicBV.ext (by ext x; simp [add_mul])
  zero_smul _ := PeriodicBV.ext (by ext x; simp)

instance instAlgebraComplexPeriodicBV : Algebra ℂ PeriodicBV where
  algebraMap :=
    { toFun := fun c ↦ ⟨fun _ ↦ c, fun _ ↦ rfl, by
        change eVariationOn (fun _ : ℝ ↦ c) (Set.Icc 0 1) ≠ ⊤
        rw [eVariationOn.constant_on (fun _ ⟨_, _, hx⟩ _ ⟨_, _, hy⟩ ↦ by rw [← hx, ← hy])]
        exact ENNReal.zero_ne_top⟩
      map_one' := PeriodicBV.ext rfl
      map_mul' := fun _ _ ↦ PeriodicBV.ext rfl
      map_zero' := PeriodicBV.ext rfl
      map_add' := fun _ _ ↦ PeriodicBV.ext rfl }
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := PeriodicBV.ext (by ext x; rfl)

@[simp, grind =] theorem PeriodicBV.toFun_algebraMap (c : ℂ) (x : ℝ) :
    (algebraMap ℂ PeriodicBV c).toFun x = c := rfl

/-- The norm `‖f‖_ℑ = sup_{x ∈ ℝ} |f(x)| + V_0^1(f)` on `PeriodicBV`. -/
noncomputable instance instNormPeriodicBV : Norm PeriodicBV where
  norm f := (⨆ x : ℝ, ‖f.toFun x‖) + (eVariationOn f.toFun (Set.Icc 0 1)).toReal

theorem PeriodicBV.norm_def (f : PeriodicBV) :
    ‖f‖ = (⨆ x : ℝ, ‖f.toFun x‖) + (eVariationOn f.toFun (Set.Icc 0 1)).toReal := rfl

/-- The `NormedSpace.Core` proposition for `PeriodicBV` under `‖f‖_ℑ = sup |f| + V_0^1(f)`. -/
theorem PeriodicBV.normCore : NormedSpace.Core ℂ PeriodicBV where
  norm_nonneg f := by exact add_nonneg f.iSup_nonneg ENNReal.toReal_nonneg
  norm_eq_zero_iff f := by
    rw [PeriodicBV.norm_def]
    constructor
    · intro h
      have hsup0 : (⨆ x : ℝ, ‖f.toFun x‖) = 0 := by
        have h1 := f.iSup_nonneg
        have h2 : 0 ≤ (eVariationOn f.toFun (Set.Icc 0 1)).toReal := ENNReal.toReal_nonneg
        linarith
      ext x
      have hx : ‖f.toFun x‖ ≤ 0 := (f.norm_apply_le_iSup x).trans_eq hsup0
      exact norm_eq_zero.mp (le_antisymm hx (norm_nonneg _))
    · rintro rfl
      have hvar : eVariationOn (0 : PeriodicBV).toFun (Set.Icc 0 1) = 0 :=
        eVariationOn.constant_on (fun _ ⟨_, _, hx⟩ _ ⟨_, _, hy⟩ ↦ by rw [← hx, ← hy]; rfl)
      rw [hvar]; simp
  norm_smul c f := by
    rw [PeriodicBV.norm_def, PeriodicBV.norm_def]
    have hsup : (⨆ x : ℝ, ‖(c • f).toFun x‖) = ‖c‖ * ⨆ x : ℝ, ‖f.toFun x‖ := by
      have hfun : (fun x : ℝ ↦ ‖(c • f).toFun x‖) = fun x ↦ ‖c‖ * ‖f.toFun x‖ := by
        ext x; exact norm_mul c (f.toFun x)
      rw [hfun, Real.mul_iSup_of_nonneg (norm_nonneg c)]
    have hvar : (eVariationOn (c • f).toFun (Set.Icc 0 1)).toReal =
        ‖c‖ * (eVariationOn f.toFun (Set.Icc 0 1)).toReal := by
      change (eVariationOn (c • f.toFun) (Set.Icc 0 1)).toReal = _
      rw [eVariationOn_const_smul_eq, ENNReal.toReal_mul, toReal_eNorm]
    rw [hsup, hvar, mul_add]
  norm_triangle f g := by
    rw [PeriodicBV.norm_def, PeriodicBV.norm_def, PeriodicBV.norm_def]
    have hsup : (⨆ x : ℝ, ‖(f + g).toFun x‖) ≤
        (⨆ x : ℝ, ‖f.toFun x‖) + ⨆ x : ℝ, ‖g.toFun x‖ :=
      ciSup_le fun x ↦ (norm_add_le (f.toFun x) (g.toFun x)).trans
        (add_le_add (f.norm_apply_le_iSup x) (g.norm_apply_le_iSup x))
    have hvar : (eVariationOn (f + g).toFun (Set.Icc 0 1)).toReal ≤
        (eVariationOn f.toFun (Set.Icc 0 1)).toReal +
          (eVariationOn g.toFun (Set.Icc 0 1)).toReal := by
      calc (eVariationOn (f + g).toFun (Set.Icc 0 1)).toReal
          ≤ (eVariationOn f.toFun (Set.Icc 0 1) + eVariationOn g.toFun (Set.Icc 0 1)).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨f.boundedVariation, g.boundedVariation⟩)
              eVariationOn_add_le
        _ = (eVariationOn f.toFun (Set.Icc 0 1)).toReal +
              (eVariationOn g.toFun (Set.Icc 0 1)).toReal :=
            ENNReal.toReal_add f.boundedVariation g.boundedVariation
    linarith

/-- `PeriodicBV` is a normed additive commutative group under `‖f‖_ℑ = sup |f| + V_0^1(f)`. -/
noncomputable instance instNormedAddCommGroupPeriodicBV : NormedAddCommGroup PeriodicBV :=
  NormedAddCommGroup.ofCore PeriodicBV.normCore

/-- `PeriodicBV` is a commutative normed ring under `‖f‖_ℑ = sup |f| + V_0^1(f)`. -/
noncomputable instance instNormedCommRingPeriodicBV : NormedCommRing PeriodicBV where
  __ := instCommRingPeriodicBV
  __ := instNormedAddCommGroupPeriodicBV
  norm_mul_le f g := by
    set Mf := ⨆ x : ℝ, ‖f.toFun x‖
    set Mg := ⨆ x : ℝ, ‖g.toFun x‖
    set Vf := (eVariationOn f.toFun (Set.Icc 0 1)).toReal
    set Vg := (eVariationOn g.toFun (Set.Icc 0 1)).toReal
    have hMf : 0 ≤ Mf := f.iSup_nonneg
    have hMg : 0 ≤ Mg := g.iSup_nonneg
    have hVf : 0 ≤ Vf := ENNReal.toReal_nonneg
    have hVg : 0 ≤ Vg := ENNReal.toReal_nonneg
    have hsup : (⨆ x : ℝ, ‖(f * g).toFun x‖) ≤ Mf * Mg :=
      ciSup_le fun x ↦ by
        rw [PeriodicBV.toFun_mul, norm_mul]
        exact mul_le_mul (f.norm_apply_le_iSup x) (g.norm_apply_le_iSup x) (norm_nonneg _) hMf
    have hvar_e : eVariationOn (f * g).toFun (Set.Icc 0 1) ≤
        ENNReal.ofReal Mf * eVariationOn g.toFun (Set.Icc 0 1) +
          ENNReal.ofReal Mg * eVariationOn f.toFun (Set.Icc 0 1) := by
      refine eVariationOn_mul_le_of_bdd (fun x _ ↦ ?_) (fun x _ ↦ ?_)
      · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (f.norm_apply_le_iSup x)
      · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (g.norm_apply_le_iSup x)
    have hvar : (eVariationOn (f * g).toFun (Set.Icc 0 1)).toReal ≤ Mf * Vg + Mg * Vf := by
      have hne1 : ENNReal.ofReal Mf * eVariationOn g.toFun (Set.Icc 0 1) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top g.boundedVariation
      have hne2 : ENNReal.ofReal Mg * eVariationOn f.toFun (Set.Icc 0 1) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top f.boundedVariation
      calc (eVariationOn (f * g).toFun (Set.Icc 0 1)).toReal
          ≤ (ENNReal.ofReal Mf * eVariationOn g.toFun (Set.Icc 0 1) +
              ENNReal.ofReal Mg * eVariationOn f.toFun (Set.Icc 0 1)).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) hvar_e
        _ = Mf * Vg + Mg * Vf := by
            rw [ENNReal.toReal_add hne1 hne2, ENNReal.toReal_mul, ENNReal.toReal_mul,
              ENNReal.toReal_ofReal hMf, ENNReal.toReal_ofReal hMg]
    rw [PeriodicBV.norm_def, PeriodicBV.norm_def, PeriodicBV.norm_def]
    nlinarith

instance instNormOneClassPeriodicBV : NormOneClass PeriodicBV where
  norm_one := by
    rw [PeriodicBV.norm_def]
    have hsup : (⨆ x : ℝ, ‖(1 : PeriodicBV).toFun x‖) = 1 := by simp
    have hvar : eVariationOn (1 : PeriodicBV).toFun (Set.Icc 0 1) = 0 :=
      eVariationOn.constant_on (fun _ ⟨_, _, hx⟩ _ ⟨_, _, hy⟩ ↦ by
        rw [← hx, ← hy, PeriodicBV.toFun_one, PeriodicBV.toFun_one])
    rw [hsup, hvar]; simp

noncomputable instance instNormedSpaceComplexPeriodicBV : NormedSpace ℂ PeriodicBV :=
  NormedSpace.ofCore PeriodicBV.normCore

noncomputable instance instNormedAlgebraComplexPeriodicBV : NormedAlgebra ℂ PeriodicBV where
  __ := instAlgebraComplexPeriodicBV
  __ := instNormedSpaceComplexPeriodicBV

private lemma PeriodicBV.norm_toFun_le_norm (f : PeriodicBV) (x : ℝ) : ‖f.toFun x‖ ≤ ‖f‖ := by
  rw [PeriodicBV.norm_def]
  linarith [f.norm_apply_le_iSup x, (ENNReal.toReal_nonneg :
    0 ≤ (eVariationOn f.toFun (Set.Icc 0 1)).toReal)]

/-- `PeriodicBV` is a Banach space (complete under `‖f‖_ℑ = sup |f| + V_0^1(f)`). -/
instance instCompleteSpacePeriodicBV : CompleteSpace PeriodicBV := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt_cauchy : ∀ x : ℝ, CauchySeq fun n ↦ (u n).toFun x := fun x ↦ by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hle : ‖(u m).toFun x - (u n).toFun x‖ ≤ ‖u m - u n‖ :=
      PeriodicBV.norm_toFun_le_norm (u m - u n) x
    have hmn : ‖u m - u n‖ < ε := by simpa only [dist_eq_norm] using hN m hm n hn
    rw [dist_eq_norm]
    exact hle.trans_lt hmn
  choose g hg using fun x ↦ cauchySeq_tendsto_of_complete (hpt_cauchy x)
  have hper : Function.Periodic g 1 := fun x ↦ by
    have h1 : Filter.Tendsto (fun n ↦ (u n).toFun (x + 1)) Filter.atTop (𝓝 (g (x + 1))) :=
      hg (x + 1)
    have h2 : Filter.Tendsto (fun n ↦ (u n).toFun (x + 1)) Filter.atTop (𝓝 (g x)) := by
      have heq : (fun n ↦ (u n).toFun (x + 1)) = fun n ↦ (u n).toFun x :=
        funext fun n ↦ (u n).periodic x
      rw [heq]; exact hg x
    exact tendsto_nhds_unique h1 h2
  have hvar_sub : ∀ (m : ℕ) (B : ℝ), 0 ≤ B → (∀ k ≥ m, ‖u k - u m‖ ≤ B) →
      eVariationOn (fun x ↦ g x - (u m).toFun x) (Set.Icc 0 1) ≤ ENNReal.ofReal B := by
    intro m B _ hbd
    refine iSup_le fun ⟨r, s, hs_mono, hs_mem⟩ ↦ ?_
    have htend : Filter.Tendsto
        (fun k ↦ ∑ i ∈ Finset.range r,
          edist ((u k - u m).toFun (s (i + 1))) ((u k - u m).toFun (s i)))
        Filter.atTop
        (𝓝 (∑ i ∈ Finset.range r,
          edist (g (s (i + 1)) - (u m).toFun (s (i + 1))) (g (s i) - (u m).toFun (s i)))) := by
      refine tendsto_finsetSum _ fun i _ ↦ ?_
      exact Filter.Tendsto.edist ((hg (s (i + 1))).sub tendsto_const_nhds)
        ((hg (s i)).sub tendsto_const_nhds)
    refine le_of_tendsto htend ?_
    filter_upwards [Filter.eventually_ge_atTop m] with k hk
    have hsum_le : ∑ i ∈ Finset.range r,
        edist ((u k - u m).toFun (s (i + 1))) ((u k - u m).toFun (s i)) ≤
        eVariationOn (u k - u m).toFun (Set.Icc 0 1) :=
      eVariationOn.sum_le hs_mono hs_mem
    have hvar_le : eVariationOn (u k - u m).toFun (Set.Icc 0 1) ≤ ENNReal.ofReal B := by
      have hreal : (eVariationOn (u k - u m).toFun (Set.Icc 0 1)).toReal ≤ B := by
        have h1 : (eVariationOn (u k - u m).toFun (Set.Icc 0 1)).toReal ≤ ‖u k - u m‖ := by
          rw [PeriodicBV.norm_def]; linarith [(u k - u m).iSup_nonneg]
        exact h1.trans (hbd k hk)
      rw [← ENNReal.ofReal_toReal (u k - u m).boundedVariation]
      exact ENNReal.ofReal_le_ofReal hreal
    exact hsum_le.trans hvar_le
  have hbv : BoundedVariationOn g (Set.Icc 0 1) := by
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu 1 zero_lt_one
    have hsub := hvar_sub N 1 zero_le_one fun k hk ↦ by
      have := hN k hk N le_rfl; rw [dist_eq_norm] at this; exact this.le
    have hge : g = (fun x ↦ g x - (u N).toFun x) + (u N).toFun := by ext x; simp
    change eVariationOn g (Set.Icc 0 1) ≠ ⊤
    rw [hge]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsub, (u N).boundedVariation⟩)
      eVariationOn_add_le
  let G : PeriodicBV := ⟨g, hper, hbv⟩
  refine ⟨G, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.cauchySeq_iff] at hu
  obtain ⟨N, hN⟩ := hu (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hbd : ∀ k ≥ n, ‖u k - u n‖ ≤ ε / 3 := fun k hk ↦ by
    have := hN k (hn.trans hk) n hn; rw [dist_eq_norm] at this; exact this.le
  have hsup : (⨆ x : ℝ, ‖(u n - G).toFun x‖) ≤ ε / 3 := by
    refine ciSup_le fun x ↦ ?_
    have htend : Filter.Tendsto (fun k ↦ ‖(u n).toFun x - (u k).toFun x‖)
        Filter.atTop (𝓝 ‖(u n - G).toFun x‖) :=
      (tendsto_const_nhds.sub (hg x)).norm
    refine le_of_tendsto htend ?_
    filter_upwards [Filter.eventually_ge_atTop n] with k hk
    calc ‖(u n).toFun x - (u k).toFun x‖ = ‖(u k - u n).toFun x‖ := by
          rw [PeriodicBV.toFun_sub, norm_sub_rev]
      _ ≤ ‖u k - u n‖ := PeriodicBV.norm_toFun_le_norm (u k - u n) x
      _ ≤ ε / 3 := hbd k hk
  have hvar_e : eVariationOn (u n - G).toFun (Set.Icc 0 1) ≤ ENNReal.ofReal (ε / 3) := by
    have hneg : (u n - G).toFun = -(fun x ↦ g x - (u n).toFun x) := by ext x; simp [G]
    rw [hneg, eVariationOn_neg_eq]
    exact hvar_sub n (ε / 3) (by positivity) hbd
  have hvar : (eVariationOn (u n - G).toFun (Set.Icc 0 1)).toReal ≤ ε / 3 := by
    calc (eVariationOn (u n - G).toFun (Set.Icc 0 1)).toReal
        ≤ (ENNReal.ofReal (ε / 3)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvar_e
      _ = ε / 3 := ENNReal.toReal_ofReal (by positivity)
  rw [PeriodicBV.norm_def]
  linarith

private lemma eVariationOn_shift_Icc_of_periodic {f : ℝ → ℂ} (hper : Function.Periodic f 1)
    (t : ℝ) :
    eVariationOn (fun x ↦ f (x - t)) (Set.Icc 0 1) = eVariationOn f (Set.Icc 0 1) := by
  set a : ℝ := Int.fract (-t)
  have ha0 : 0 ≤ a := Int.fract_nonneg (-t)
  have ha1 : a < 1 := Int.fract_lt_one (-t)
  have hshift_eq : ∀ x : ℝ, f (x - t) = f (x + a) := fun x ↦ by
    have h1 : x - t = (x + a) + (⌊-t⌋ : ℝ) * 1 := by
      rw [mul_one]; dsimp [a]; linarith [Int.fract_add_floor (-t)]
    rw [h1, hper.int_mul ⌊-t⌋ (x + a)]
  have hcongr : eVariationOn (fun x ↦ f (x - t)) (Set.Icc 0 1) =
      eVariationOn (fun x ↦ f (x + a)) (Set.Icc 0 1) :=
    eVariationOn.congr fun x _ ↦ hshift_eq x
  rw [hcongr]
  have hcomp : eVariationOn (fun x ↦ f (x + a)) (Set.Icc 0 1) =
      eVariationOn f (Set.Icc a (a + 1)) := by
    have hmono : MonotoneOn (fun x : ℝ ↦ x + a) (Set.Icc 0 1) := fun _ _ _ _ h ↦ by linarith
    have himg : (fun x : ℝ ↦ x + a) '' Set.Icc (0 : ℝ) 1 = Set.Icc a (a + 1) := by
      ext y; constructor
      · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨hy0, hy1⟩; exact ⟨y - a, ⟨by linarith, by linarith⟩, by ring⟩
    have h := eVariationOn.comp_eq_of_monotoneOn f (fun x : ℝ ↦ x + a) hmono
    simpa only [Function.comp_def, himg] using h
  rw [hcomp]
  have hsplit1 : eVariationOn f (Set.Icc a 1) + eVariationOn f (Set.Icc 1 (a + 1)) =
      eVariationOn f (Set.Icc a (a + 1)) := by
    have h := eVariationOn.Icc_add_Icc f (s := Set.univ) (a := a) (b := 1) (c := a + 1)
      ha1.le (by linarith) trivial
    simpa only [Set.univ_inter] using h
  have hsplit2 : eVariationOn f (Set.Icc 0 a) + eVariationOn f (Set.Icc a 1) =
      eVariationOn f (Set.Icc 0 1) := by
    have h := eVariationOn.Icc_add_Icc f (s := Set.univ) (a := 0) (b := a) (c := 1)
      ha0 ha1.le trivial
    simpa only [Set.univ_inter] using h
  have hper_seg : eVariationOn f (Set.Icc 1 (a + 1)) = eVariationOn f (Set.Icc 0 a) := by
    have hmono : MonotoneOn (fun x : ℝ ↦ x + 1) (Set.Icc 0 a) := fun _ _ _ _ h ↦ by linarith
    have himg : (fun x : ℝ ↦ x + 1) '' Set.Icc (0 : ℝ) a = Set.Icc 1 (a + 1) := by
      ext y; constructor
      · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨hy0, hy1⟩; exact ⟨y - 1, ⟨by linarith, by linarith⟩, by ring⟩
    have h := eVariationOn.comp_eq_of_monotoneOn f (fun x : ℝ ↦ x + 1) hmono
    have heq : (f ∘ fun x : ℝ ↦ x + 1) = f := funext hper
    rw [heq, himg] at h
    exact h.symm
  rw [← hsplit1, hper_seg, add_comm, hsplit2]

/-- `PeriodicBV` is a translation-invariant function Banach algebra. -/
noncomputable instance instTransInvFunBanachAlgebraPeriodicBV :
    TransInvFunBanachAlgebra PeriodicBV where
  toFun :=
    { toFun := fun f ↦ f.toFun
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  toFun_inj h := PeriodicBV.ext (funext h)
  shift t :=
    { toFun := fun f ↦ ⟨fun x ↦ f.toFun (x - t),
        fun x ↦ by
          dsimp only
          have : x + 1 - t = (x - t) + 1 := by ring
          rw [this, f.periodic (x - t)],
        by
          change eVariationOn (fun x ↦ f.toFun (x - t)) (Set.Icc 0 1) ≠ ⊤
          rw [eVariationOn_shift_Icc_of_periodic f.periodic t]
          exact f.boundedVariation⟩
      map_one' := PeriodicBV.ext rfl
      map_mul' := fun _ _ ↦ PeriodicBV.ext rfl
      map_zero' := PeriodicBV.ext rfl
      map_add' := fun _ _ ↦ PeriodicBV.ext rfl
      commutes' := fun _ ↦ PeriodicBV.ext rfl }
  toFun_shift _ _ _ := rfl
  norm_shift t f := by
    rw [PeriodicBV.norm_def, PeriodicBV.norm_def]
    have hsup : (⨆ x : ℝ, ‖f.toFun (x - t)‖) = ⨆ x : ℝ, ‖f.toFun x‖ := by
      apply le_antisymm
      · exact ciSup_le fun x ↦ f.norm_apply_le_iSup (x - t)
      · refine ciSup_le fun x ↦ ?_
        have hbd : BddAbove (Set.range fun y : ℝ ↦ ‖f.toFun (y - t)‖) := by
          obtain ⟨M, hM⟩ := f.bddAbove_range_norm
          exact ⟨M, by rintro _ ⟨y, rfl⟩; exact hM ⟨y - t, rfl⟩⟩
        have hx : ‖f.toFun x‖ = ‖f.toFun ((x + t) - t)‖ := by rw [add_sub_cancel_right]
        rw [hx]; exact le_ciSup hbd (x + t)
    change (⨆ x : ℝ, ‖f.toFun (x - t)‖) +
        (eVariationOn (fun x ↦ f.toFun (x - t)) (Set.Icc 0 1)).toReal = _
    rw [hsup, eVariationOn_shift_Icc_of_periodic f.periodic t]

@[simp, grind =] theorem toFun_periodicBV_apply (f : PeriodicBV) (x : ℝ) :
    TransInvFunBanachAlgebra.toFun f x = f.toFun x := rfl

private lemma fract_sub_fract_eq {x θ : ℝ} :
    Int.fract x - Int.fract (x - θ) =
      if Int.fract θ ≤ Int.fract x then Int.fract θ else Int.fract θ - 1 := by
  set fx := Int.fract x
  set ft := Int.fract θ
  have hfx0 : 0 ≤ fx := Int.fract_nonneg x
  have hfx1 : fx < 1 := Int.fract_lt_one x
  have hft0 : 0 ≤ ft := Int.fract_nonneg θ
  have hft1 : ft < 1 := Int.fract_lt_one θ
  have hdiff : x - θ = (fx - ft) + ((⌊x⌋ - ⌊θ⌋ : ℤ) : ℝ) := by
    push_cast; dsimp [fx, ft]; linarith [Int.fract_add_floor x, Int.fract_add_floor θ]
  rw [hdiff, Int.fract_add_intCast]
  split_ifs with h
  · have hfr : Int.fract (fx - ft) = fx - ft :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hfr]; ring
  · push Not at h
    have h1 : fx - ft = (fx - ft + 1) + ((-1 : ℤ) : ℝ) := by push_cast; ring
    rw [h1, Int.fract_add_intCast]
    have hfr : Int.fract (fx - ft + 1) = fx - ft + 1 :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hfr]; ring

private lemma eVariationOn_step_segment {F : ℝ → ℂ} {p q : ℝ} (hpq : p < q) {c_lo c_hi : ℂ}
    (hlo : ∀ x ∈ Set.Ico p q, F x = c_lo) (hhi : F q = c_hi) :
    eVariationOn F (Set.Icc p q) = edist c_lo c_hi := by
  apply le_antisymm
  · refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
    have hconst : ∀ i, u i < q → F (u i) = c_lo := fun i hi ↦ hlo (u i) ⟨(hus i).1, hi⟩
    have hq_eq : ∀ i, u i = q → F (u i) = c_hi := fun i hi ↦ by rw [hi]; exact hhi
    by_cases hreach : ∃ j < n, q ≤ u (j + 1)
    · classical
      let j₀ := Nat.find hreach
      have hj₀ : j₀ < n ∧ q ≤ u (j₀ + 1) := Nat.find_spec hreach
      have hlt : ∀ j < j₀, u (j + 1) < q := fun j hj ↦
        not_le.mp fun hle ↦ Nat.find_min hreach hj ⟨hj.trans hj₀.1, hle⟩
      have hterm : ∀ i ∈ Finset.range n, i ≠ j₀ → edist (F (u (i + 1))) (F (u i)) = 0 := by
        intro i hi hne
        rw [Finset.mem_range] at hi
        rcases lt_or_gt_of_ne hne with hilt | higt
        · have h1 : u (i + 1) < q := hlt i hilt
          have h2 : u i < q := (hu (Nat.le_succ i)).trans_lt h1
          rw [hconst _ h1, hconst _ h2, edist_self]
        · have h1 : u i = q := le_antisymm (hus i).2 (hj₀.2.trans (hu (Nat.succ_le_of_lt higt)))
          have h2 : u (i + 1) = q := le_antisymm (hus (i + 1)).2
            (hj₀.2.trans (hu (Nat.le_trans (Nat.succ_le_of_lt higt) (Nat.le_succ i))))
          rw [hq_eq _ h2, hq_eq _ h1, edist_self]
      rw [Finset.sum_eq_single j₀ (fun i hi hne ↦ hterm i hi hne)
        (fun h ↦ absurd (Finset.mem_range.mpr hj₀.1) h)]
      have htop : u (j₀ + 1) = q := le_antisymm (hus (j₀ + 1)).2 hj₀.2
      rw [hq_eq _ htop]
      rcases lt_or_eq_of_le (hus j₀).2 with hlt0 | heq0
      · rw [hconst _ hlt0, edist_comm]
      · rw [hq_eq _ heq0, edist_self]; exact zero_le
    · push Not at hreach
      have hzero : ∀ i ∈ Finset.range n, edist (F (u (i + 1))) (F (u i)) = 0 := by
        intro i hi
        have h1 : u (i + 1) < q := hreach i (Finset.mem_range.mp hi)
        have h2 : u i < q := (hu (Nat.le_succ i)).trans_lt h1
        rw [hconst _ h1, hconst _ h2, edist_self]
      rw [Finset.sum_eq_zero hzero]; exact zero_le
  · rw [← hlo p ⟨le_rfl, hpq⟩, ← hhi]
    exact eVariationOn.edist_le F ⟨le_rfl, hpq.le⟩ ⟨hpq.le, le_rfl⟩

private lemma eVariationOn_two_value_step {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (c₁ c₂ : ℂ) :
    eVariationOn (fun x : ℝ ↦ if a ≤ Int.fract x then c₁ else c₂) (Set.Icc 0 1) =
      2 * edist c₁ c₂ := by
  set F : ℝ → ℂ := fun x ↦ if a ≤ Int.fract x then c₁ else c₂
  have hFa : F a = c₁ := by simp [F, Int.fract_eq_self.mpr ⟨ha0.le, ha1⟩]
  have hF1 : F 1 = c₂ := by simp [F, ha0.not_ge]
  have hIco1 : ∀ x ∈ Set.Ico (0 : ℝ) a, F x = c₂ := fun x ⟨hx0, hxa⟩ ↦ by
    simp [F, Int.fract_eq_self.mpr ⟨hx0, hxa.trans ha1⟩, hxa.not_ge]
  have hIco2 : ∀ x ∈ Set.Ico a 1, F x = c₁ := fun x ⟨hxa, hx1⟩ ↦ by
    simp [F, Int.fract_eq_self.mpr ⟨ha0.le.trans hxa, hx1⟩, hxa]
  have hsplit : eVariationOn F (Set.Icc 0 a) + eVariationOn F (Set.Icc a 1) =
      eVariationOn F (Set.Icc 0 1) := by
    have h := eVariationOn.Icc_add_Icc F (s := Set.univ) (a := 0) (b := a) (c := 1)
      ha0.le ha1.le trivial
    simpa only [Set.univ_inter] using h
  have hseg1 : eVariationOn F (Set.Icc 0 a) = edist c₂ c₁ :=
    eVariationOn_step_segment ha0 hIco1 hFa
  have hseg2 : eVariationOn F (Set.Icc a 1) = edist c₁ c₂ :=
    eVariationOn_step_segment ha1 hIco2 hF1
  rw [← hsplit, hseg1, hseg2, edist_comm c₂ c₁, two_mul]

private lemma periodicBV_fract_inv_norm {θ : ℝ} (hθ : 0 < distToInt θ) :
    ∃ h : PeriodicBV,
      (∀ x : ℝ, h.toFun x = (((Int.fract x : ℝ) : ℂ) - ((Int.fract (x - θ) : ℝ) : ℂ))⁻¹) ∧
      ‖h‖ = (distToInt θ)⁻¹ + 2 * ((Int.fract θ)⁻¹ + (1 - Int.fract θ)⁻¹) := by
  set a : ℝ := Int.fract θ
  have ha0 : 0 < a := by
    have hmin := distToInt_eq_min_fract θ
    linarith [min_le_left a (1 - a)]
  have ha1 : a < 1 := Int.fract_lt_one θ
  have h1a : 0 < 1 - a := by linarith
  set c₁ : ℂ := ((a : ℂ))⁻¹
  set c₂ : ℂ := ((a - 1 : ℝ) : ℂ)⁻¹
  let F : ℝ → ℂ := fun x ↦ if a ≤ Int.fract x then c₁ else c₂
  have hFeq : ∀ x : ℝ, F x = (((Int.fract x : ℝ) : ℂ) - ((Int.fract (x - θ) : ℝ) : ℂ))⁻¹ := by
    intro x
    have hd : ((Int.fract x : ℝ) : ℂ) - ((Int.fract (x - θ) : ℝ) : ℂ) =
        ((Int.fract x - Int.fract (x - θ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hd, fract_sub_fract_eq]
    dsimp [F, c₁, c₂]
    split_ifs <;> rfl
  have hper : Function.Periodic F 1 := fun x ↦ by
    dsimp [F]; rw [show x + 1 = x + ((1 : ℤ) : ℝ) by norm_num, Int.fract_add_intCast]
  have hvar : eVariationOn F (Set.Icc 0 1) = 2 * edist c₁ c₂ :=
    eVariationOn_two_value_step ha0 ha1 c₁ c₂
  have hbv : BoundedVariationOn F (Set.Icc 0 1) := by
    change eVariationOn F (Set.Icc 0 1) ≠ ⊤
    rw [hvar]
    exact ENNReal.mul_ne_top (by simp) (edist_ne_top c₁ c₂)
  let h : PeriodicBV := ⟨F, hper, hbv⟩
  refine ⟨h, hFeq, ?_⟩
  have hc1_norm : ‖c₁‖ = a⁻¹ := by
    dsimp [c₁]; rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  have hc2_norm : ‖c₂‖ = (1 - a)⁻¹ := by
    dsimp [c₂]
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring_nf
  have hsup : (⨆ x : ℝ, ‖F x‖) = (distToInt θ)⁻¹ := by
    have hmax : max a⁻¹ (1 - a)⁻¹ = (distToInt θ)⁻¹ := by
      rw [distToInt_eq_min_fract]
      rcases le_total a (1 - a) with hle | hle
      · rw [min_eq_left hle, max_eq_left ((inv_le_inv₀ h1a ha0).mpr hle)]
      · rw [min_eq_right hle, max_eq_right ((inv_le_inv₀ ha0 h1a).mpr hle)]
    rw [← hmax]
    apply le_antisymm
    · refine ciSup_le fun x ↦ ?_
      dsimp [F]; split_ifs
      · rw [hc1_norm]; exact le_max_left _ _
      · rw [hc2_norm]; exact le_max_right _ _
    · refine max_le ?_ ?_
      · have : ‖F a‖ = a⁻¹ := by
          have hFa : F a = c₁ := by simp [F, Int.fract_eq_self.mpr ⟨ha0.le, ha1⟩]
          rw [hFa, hc1_norm]
        rw [← this]; exact h.norm_apply_le_iSup a
      · have : ‖F 0‖ = (1 - a)⁻¹ := by
          have hF0 : F 0 = c₂ := by simp [F, ha0.not_ge]
          rw [hF0, hc2_norm]
        rw [← this]; exact h.norm_apply_le_iSup 0
  have hdist : dist c₁ c₂ = a⁻¹ + (1 - a)⁻¹ := by
    have hreal : a⁻¹ - (a - 1)⁻¹ = a⁻¹ + (1 - a)⁻¹ := by
      have hneg : (a - 1)⁻¹ = -(1 - a)⁻¹ := by
        rw [show a - 1 = -(1 - a) by ring, inv_neg]
      rw [hneg, sub_neg_eq_add]
    have hsub : c₁ - c₂ = ((a⁻¹ + (1 - a)⁻¹ : ℝ) : ℂ) := by
      dsimp [c₁, c₂]
      rw [← hreal]
      push_cast; rfl
    rw [dist_eq_norm, hsub, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hvar_real : (eVariationOn F (Set.Icc 0 1)).toReal = 2 * (a⁻¹ + (1 - a)⁻¹) := by
    rw [hvar, ENNReal.toReal_mul, ENNReal.toReal_ofNat, edist_dist,
      ENNReal.toReal_ofReal dist_nonneg, hdist]
  rw [PeriodicBV.norm_def]
  change (⨆ x : ℝ, ‖F x‖) + (eVariationOn F (Set.Icc 0 1)).toReal = _
  rw [hsup, hvar_real]

/-- Distality of the periodic sawtooth potential in `PeriodicBV`: for a `(τ, γ)`-Diophantine
frequency vector `ω`, the sawtooth potential `f x = ((Int.fract x : ℝ) : ℂ)` satisfies the distal
resolvent bound in `PeriodicBV` with explicit constant `5`. -/
theorem poschel_fract_distal {d : ℕ} {τ γ : ℝ} {ω : Fin d → ℝ}
    (hω : IsDiophantineFreq τ γ ω) :
    ∀ i : Fin d → ℤ, i ≠ 0 →
      (∀ x : ℝ, ((Int.fract x : ℝ) : ℂ) - ((Int.fract (x - latticeDot i ω) : ℝ) : ℂ) ≠ 0) ∧
        ∃ h : PeriodicBV,
          (∀ x : ℝ,
            h.toFun x = (((Int.fract x : ℝ) : ℂ) - ((Int.fract (x - latticeDot i ω) : ℝ) : ℂ))⁻¹) ∧
          ‖h‖ ≤ 5 * γ⁻¹ * ‖i‖ ^ τ := by
  intro i hi
  set θ : ℝ := latticeDot i ω
  have hdist_ge : γ / ‖i‖ ^ τ ≤ distToInt θ := hω.2.2 i hi
  have hi_pos : 0 < ‖i‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_of_ne_zero hi)
  have hdist_pos : 0 < distToInt θ :=
    lt_of_lt_of_le (div_pos hω.2.1 (Real.rpow_pos_of_pos hi_pos τ)) hdist_ge
  have ha0 : 0 < Int.fract θ := by
    rw [distToInt_eq_min_fract] at hdist_pos
    exact lt_of_lt_of_le hdist_pos (min_le_left _ _)
  have ha1 : Int.fract θ < 1 := Int.fract_lt_one θ
  have h1a : 0 < 1 - Int.fract θ := by linarith
  refine ⟨fun x ↦ ?_, ?_⟩
  · have hd : ((Int.fract x : ℝ) : ℂ) - ((Int.fract (x - θ) : ℝ) : ℂ) =
        ((Int.fract x - Int.fract (x - θ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hd, fract_sub_fract_eq]
    split_ifs
    · exact Complex.ofReal_ne_zero.mpr ha0.ne'
    · exact Complex.ofReal_ne_zero.mpr (by linarith)
  · obtain ⟨h, h_eq, h_norm⟩ := periodicBV_fract_inv_norm hdist_pos
    refine ⟨h, h_eq, ?_⟩
    have hinv_a : (Int.fract θ)⁻¹ ≤ (distToInt θ)⁻¹ :=
      (inv_le_inv₀ ha0 hdist_pos).mpr (by rw [distToInt_eq_min_fract]; exact min_le_left _ _)
    have hinv_1a : (1 - Int.fract θ)⁻¹ ≤ (distToInt θ)⁻¹ :=
      (inv_le_inv₀ h1a hdist_pos).mpr (by rw [distToInt_eq_min_fract]; exact min_le_right _ _)
    have hinv_dist : (distToInt θ)⁻¹ ≤ γ⁻¹ * ‖i‖ ^ τ := by
      have h1 := (inv_le_inv₀ hdist_pos (div_pos hω.2.1 (Real.rpow_pos_of_pos hi_pos τ))).mpr
        hdist_ge
      rwa [inv_div, div_eq_mul_inv, mul_comm] at h1
    rw [h_norm]
    linarith

/-- Counterexample showing that the unit constant `1` in the `PeriodicBV` sawtooth resolvent bound
fails for the golden-ratio `(1, 1 / 3)`-Diophantine frequency at `i = 1`. -/
theorem not_poschel_fract_unit_const :
    let ω : Fin 1 → ℝ := fun _ ↦ (1 + Real.sqrt 5) / 2
    let i : Fin 1 → ℤ := fun _ ↦ 1
    IsDiophantineFreq 1 (1 / 3) ω ∧ i ≠ 0 ∧
      ∀ h : PeriodicBV,
        (∀ x : ℝ,
          h.toFun x = (((Int.fract x : ℝ) : ℂ) - ((Int.fract (x - latticeDot i ω) : ℝ) : ℂ))⁻¹) →
        ¬ ‖h‖ ≤ (1 / 3 : ℝ)⁻¹ * ‖i‖ ^ (1 : ℝ) := by
  intro ω i
  have hω : IsDiophantineFreq 1 (1 / 3) ω := isDiophantineFreq_goldenRatio_fin1
  have hi : i ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num [i] at this
  refine ⟨hω, hi, fun h hh hle ↦ ?_⟩
  have hdist_pos : 0 < distToInt (latticeDot i ω) :=
    lt_of_lt_of_le (div_pos (by norm_num) (by
      rw [Real.rpow_one]; exact lt_of_lt_of_le zero_lt_one (one_le_norm_of_ne_zero hi)))
      (hω.2.2 i hi)
  obtain ⟨h', hh', hnorm'⟩ := periodicBV_fract_inv_norm hdist_pos
  have heq : h = h' := PeriodicBV.ext (funext fun x ↦ (hh x).trans (hh' x).symm)
  rw [heq, hnorm'] at hle
  have hnorm_i : ‖i‖ = 1 := by
    rw [Pi.norm_def, Finset.univ_unique]; simp [i]
  rw [hnorm_i, Real.rpow_one] at hle
  have ha_pos : 0 < Int.fract (latticeDot i ω) := by
    rw [distToInt_eq_min_fract] at hdist_pos
    exact lt_of_lt_of_le hdist_pos (min_le_left _ _)
  have ha_lt1 : Int.fract (latticeDot i ω) < 1 := Int.fract_lt_one _
  have h1a_pos : 0 < 1 - Int.fract (latticeDot i ω) := by linarith
  have hsum_ge4 : 4 ≤ (Int.fract (latticeDot i ω))⁻¹ + (1 - Int.fract (latticeDot i ω))⁻¹ := by
    have h1 : 4 * (Int.fract (latticeDot i ω) * (1 - Int.fract (latticeDot i ω))) ≤ 1 := by
      nlinarith [sq_nonneg (2 * Int.fract (latticeDot i ω) - 1)]
    have h2 : (Int.fract (latticeDot i ω))⁻¹ + (1 - Int.fract (latticeDot i ω))⁻¹ =
        (Int.fract (latticeDot i ω) * (1 - Int.fract (latticeDot i ω)))⁻¹ := by
      field_simp [ha_pos.ne', h1a_pos.ne']; ring
    rw [h2]
    have hprod_pos : 0 < Int.fract (latticeDot i ω) * (1 - Int.fract (latticeDot i ω)) :=
      mul_pos ha_pos h1a_pos
    rw [le_inv_comm₀ (by norm_num) hprod_pos]
    linarith
  have hdist_inv_ge2 : (2 : ℝ) ≤ (distToInt (latticeDot i ω))⁻¹ := by
    have := (inv_le_inv₀ (by norm_num : (0 : ℝ) < 1 / 2) hdist_pos).mpr (distToInt_le_half _)
    norm_num at this; exact this
  norm_num at hle
  linarith

/-- `PeriodicBV` is nontrivial (`0 ≠ 1`). -/
instance instNontrivialPeriodicBV : Nontrivial PeriodicBV :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one' ℂ (congrFun (congrArg PeriodicBV.toFun h) 0)⟩⟩

/-- Positive `[Nontrivial]` witness for `TransInvFunBanachAlgebra PeriodicBV` and its isometric
translation action. -/
theorem exists_transInvFunBanachAlgebra_shift_isometry_witness :
    Nontrivial PeriodicBV ∧ ∃ f : PeriodicBV, f ≠ 0 ∧
      ∀ t : ℝ, ‖TransInvFunBanachAlgebra.shift t f‖ = ‖f‖ :=
  ⟨inferInstance, 1, one_ne_zero, fun t ↦ norm_fun_shift_eq t 1⟩

/-- Negative witness on `PeriodicBV`: a non-unit scalar multiple of a shift violates isometry. -/
theorem exists_non_isometric_fun_shift_periodicBV :
    ∃ T : PeriodicBV →L[ℂ] PeriodicBV,
      (∃ t : ℝ, ∀ f : PeriodicBV, ∀ x : ℝ, (T f).toFun x = 2 * f.toFun (x - t)) ∧
        ¬ ∀ f : PeriodicBV, ‖T f‖ = ‖f‖ := by
  let T : PeriodicBV →L[ℂ] PeriodicBV := LinearMap.mkContinuous
    { toFun := fun f ↦ (2 : ℂ) • TransInvFunBanachAlgebra.shift (1 : ℝ) f
      map_add' := fun f g ↦ by rw [map_add, smul_add]
      map_smul' := fun c f ↦ by
        simp only [map_smul, RingHom.id_apply, smul_comm c (2 : ℂ)] }
    2 (fun f ↦ by
      change ‖(2 : ℂ) • TransInvFunBanachAlgebra.shift (1 : ℝ) f‖ ≤ 2 * ‖f‖
      rw [norm_smul, norm_fun_shift_eq]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2])
  refine ⟨T, ⟨1, fun f x ↦ rfl⟩, fun hiso ↦ ?_⟩
  have h1 := hiso 1
  have hT1 : T 1 = (2 : ℂ) • (1 : PeriodicBV) := by
    change (2 : ℂ) • TransInvFunBanachAlgebra.shift (1 : ℝ) (1 : PeriodicBV) =
      (2 : ℂ) • (1 : PeriodicBV)
    rw [map_one]
  rw [hT1, norm_smul, norm_one, mul_one] at h1
  norm_num at h1

end PeriodicBVSpace

end Papers.arxiv_2201_07405
