module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Joshua Cooper, Erin Hanna, and Hays Whitlatch, "Positive-Definite Matrices over Finite Fields",
arXiv:2202.04012 (v1), https://arxiv.org/abs/2202.04012. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Mul
public import Mathlib.FieldTheory.Perfect
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.Tactic.FinCases

/-!
# Positive Elements and Definite Fields

This module formalizes the foundational theory of quadratic forms over finite fields, positive
elements, definite fields, and the complete classification of finite definite fields.

## Main declarations

- `Matrix.exists_ne_zero_dotProduct_mulVec_eq_zero`: every quadratic form $v \mapsto v^T A v$
  in $n \ge 3$ variables over a finite field has a nontrivial zero.
- `Field.IsPositive`: predicate asserting that an element $x$ of a field $F$ equals $\mu^2$ for
  some nonzero $\mu \in F$, together with algebraic closure lemmas (`Field.isPositive_one`,
  `Field.not_isPositive_zero`, `Field.IsPositive.mul`, `Field.IsPositive.inv`,
  `Field.IsPositive.div`, `Field.IsPositive.pow`, `Field.IsPositive.prod`,
  `Field.isPositive_real_iff`, `Field.isPositive_iff_ne_zero_of_charTwo`).
- `Field.IsPositiveSqrt`: predicate asserting that $\mu$ is a positive square root of $x$.
- `Field.IsDefinite`: class characterizing fields in which every positive element admits a
  positive square root, with a chosen positive square root `Field.posSqrt`.
- Concrete examples and instances: `Field.not_isPositive_two_zmod_three`,
  `Field.isPositive_two_zmod_seven`, `Field.isDefinite_real`, `Field.isDefinite_zmod_three`,
  `Field.not_isDefinite_zmod_five`, `Field.instIsDefiniteReal`, `Field.instIsDefiniteZModTwo`,
  `Field.instIsDefiniteZModThree`, `Field.instIsDefiniteZModSeven`.
- Legendre symbol characterizations: `Field.legendreSym_eq_one_iff_isPositive`,
  `Field.legendreSym_neg_one_of_mod_four_eq_one`,
  `Field.legendreSym_neg_one_of_mod_four_eq_three`, `Field.legendreSym_neg_one_mod_four`,
  `Field.isDefinite_zmod_iff_mod_four_eq_three`.
- Classification of finite definite fields: `Field.isDefinite_of_surjective_sq`,
  `Field.isDefinite_of_perfectField_charTwo`, `Field.isDefinite_finite_iff_card`,
  `Field.isDefinite_finite_iff`.

## Source correspondence

Formalizes Section 2 of Cooper, Hanna, and Whitlatch, *Positive-Definite Matrices over Finite
Fields* (`arXiv:2202.04012v1`):

- Proposition 1 (Section 2): `Matrix.exists_ne_zero_dotProduct_mulVec_eq_zero`.
- Definition 3 (Section 2): `Field.IsPositive`, `Field.IsPositiveSqrt`.
- Definition 4 (Section 2): `Field.IsDefinite`, `Field.posSqrt`.
- Remark 1 and Examples 2–4 (Section 2): `Field.not_isPositive_two_zmod_three`,
  `Field.isPositive_two_zmod_seven`, `Field.isDefinite_real`, `Field.isDefinite_zmod_three`,
  `Field.not_isDefinite_zmod_five`.
- Definition 5, Lemma 1, and prime-field characterization (Section 2):
  `Field.legendreSym_eq_one_iff_isPositive`,
  `Field.legendreSym_neg_one_of_mod_four_eq_one`,
  `Field.legendreSym_neg_one_of_mod_four_eq_three`, `Field.legendreSym_neg_one_mod_four`,
  `Field.isDefinite_zmod_iff_mod_four_eq_three`.
- Theorem 1 and characteristic-2 remark (Section 2):
  `Field.isDefinite_of_surjective_sq`, `Field.isDefinite_of_perfectField_charTwo`,
  `Field.isDefinite_finite_iff_card`, `Field.isDefinite_finite_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2202_04012

section QuadraticForms

namespace Matrix

open _root_.Matrix

/-- Over any finite field $F$ and for any $n \ge 3$ and $n \times n$ matrix $A \in M_n(F)$,
there exists a nonzero vector $v \in F^n$ such that $v^T A v = 0$. -/
theorem exists_ne_zero_dotProduct_mulVec_eq_zero {F : Type*} [Field F] [Finite F]
    {n : ℕ} (hn : 3 ≤ n) (A : Matrix (Fin n) (Fin n) F) :
    ∃ v : Fin n → F, v ≠ 0 ∧ v ⬝ᵥ (A *ᵥ v) = 0 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  let f : MvPolynomial (Fin n) F :=
    ∑ i : Fin n, ∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X i * MvPolynomial.X j
  have hf_eval : ∀ v : Fin n → F, MvPolynomial.eval v f = v ⬝ᵥ (A *ᵥ v) := by
    intro v
    simp only [f, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, dotProduct, mulVec,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hf_deg : f.totalDegree ≤ 2 := by
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
    calc
      (MvPolynomial.C (A i j) * MvPolynomial.X i * MvPolynomial.X j).totalDegree
          ≤ (MvPolynomial.C (A i j) * MvPolynomial.X i).totalDegree +
            (MvPolynomial.X j : MvPolynomial (Fin n) F).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ (MvPolynomial.C (A i j) : MvPolynomial (Fin n) F).totalDegree +
            (MvPolynomial.X i : MvPolynomial (Fin n) F).totalDegree +
            (MvPolynomial.X j : MvPolynomial (Fin n) F).totalDegree :=
        Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _
      _ = 2 := by
        simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  have hf_lt : f.totalDegree < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    omega
  have hdvd : ringChar F ∣ Fintype.card {v : Fin n → F // MvPolynomial.eval v f = 0} :=
    char_dvd_card_solutions (ringChar F) hf_lt
  have hzero_sol : MvPolynomial.eval (0 : Fin n → F) f = 0 := by
    rw [hf_eval]
    simp
  have hcard_pos : 0 < Fintype.card {v : Fin n → F // MvPolynomial.eval v f = 0} :=
    Fintype.card_pos_iff.mpr ⟨⟨0, hzero_sol⟩⟩
  have hprime : Nat.Prime (ringChar F) := CharP.char_is_prime F (ringChar F)
  have hcard_ge : 2 ≤ Fintype.card {v : Fin n → F // MvPolynomial.eval v f = 0} :=
    le_trans hprime.two_le (Nat.le_of_dvd hcard_pos hdvd)
  have hcard_gt : 1 < Fintype.card {v : Fin n → F // MvPolynomial.eval v f = 0} := by omega
  obtain ⟨⟨v, hv⟩, ⟨w, hw⟩, hvw⟩ := Fintype.exists_pair_of_one_lt_card hcard_gt
  by_cases hv0 : v = 0
  · refine ⟨w, ?_, ?_⟩
    · intro hw0
      apply hvw
      exact Subtype.ext (hv0.trans hw0.symm)
    · rwa [← hf_eval]
  · exact ⟨v, hv0, (hf_eval v).symm.trans hv⟩

end Matrix

end QuadraticForms

section PositiveElements

namespace Field

variable {F : Type*} [Field F]

/-- An element $x$ of a field $F$ is *positive* if $x = \mu^2$ for some nonzero $\mu \in F$. -/
def IsPositive (x : F) : Prop :=
  ∃ μ : F, μ ≠ 0 ∧ x = μ ^ 2

lemma isPositive_def (x : F) : IsPositive x = ∃ μ : F, μ ≠ 0 ∧ x = μ ^ 2 := rfl

@[grind =]
lemma isPositive_iff (x : F) : IsPositive x ↔ ∃ μ : F, μ ≠ 0 ∧ x = μ ^ 2 := Iff.rfl

/-- Every positive element of a field is nonzero. -/
lemma IsPositive.ne_zero {x : F} (hx : IsPositive x) : x ≠ 0 := by
  obtain ⟨μ, hμ, rfl⟩ := hx
  exact pow_ne_zero 2 hμ

/-- Every positive element of a field is a square. -/
lemma IsPositive.isSquare {x : F} (hx : IsPositive x) : IsSquare x := by
  obtain ⟨μ, -, rfl⟩ := hx
  exact ⟨μ, pow_two μ⟩

/-- An element of a field is positive if and only if it is a nonzero square. -/
lemma isPositive_iff_isSquare_and_ne_zero {x : F} : IsPositive x ↔ IsSquare x ∧ x ≠ 0 := by
  constructor
  · intro hx
    exact ⟨hx.isSquare, hx.ne_zero⟩
  · rintro ⟨⟨μ, rfl⟩, hne⟩
    have hμ : μ ≠ 0 := by
      rintro rfl
      simp at hne
    exact ⟨μ, hμ, (pow_two μ).symm⟩

/-- The multiplicative identity $1$ is positive in every field. -/
@[simp]
lemma isPositive_one : IsPositive (1 : F) :=
  ⟨1, one_ne_zero, by simp⟩

/-- Zero is never positive in a field. -/
@[simp]
lemma not_isPositive_zero : ¬IsPositive (0 : F) :=
  fun h ↦ h.ne_zero rfl

/-- The square of any nonzero element in a field is positive. -/
lemma isPositive_sq_of_ne_zero {μ : F} (hμ : μ ≠ 0) : IsPositive (μ ^ 2) :=
  ⟨μ, hμ, rfl⟩

/-- The product of two positive elements in a field is positive. -/
lemma IsPositive.mul {x y : F} (hx : IsPositive x) (hy : IsPositive y) : IsPositive (x * y) := by
  obtain ⟨μ, hμ, rfl⟩ := hx
  obtain ⟨ν, hν, rfl⟩ := hy
  exact ⟨μ * ν, mul_ne_zero hμ hν, by ring⟩

/-- The multiplicative inverse of a positive element in a field is positive. -/
lemma IsPositive.inv {x : F} (hx : IsPositive x) : IsPositive x⁻¹ := by
  obtain ⟨μ, hμ, rfl⟩ := hx
  exact ⟨μ⁻¹, inv_ne_zero hμ, by rw [inv_pow]⟩

/-- The quotient of two positive elements in a field is positive. -/
lemma IsPositive.div {x y : F} (hx : IsPositive x) (hy : IsPositive y) : IsPositive (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

/-- Any natural power of a positive element in a field is positive. -/
lemma IsPositive.pow {x : F} (hx : IsPositive x) (k : ℕ) : IsPositive (x ^ k) := by
  obtain ⟨μ, hμ, rfl⟩ := hx
  exact ⟨μ ^ k, pow_ne_zero k hμ, by rw [← pow_mul, mul_comm, pow_mul]⟩

/-- A finite product of positive elements in a field is positive. -/
lemma IsPositive.prod {ι : Type*} (s : Finset ι) {f : ι → F}
    (hf : ∀ i ∈ s, IsPositive (f i)) : IsPositive (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact isPositive_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Over $\mathbb{R}$, algebraic positivity coincides with strict positivity $0 < x$. -/
@[simp, grind =]
lemma isPositive_real_iff (x : ℝ) : IsPositive x ↔ 0 < x := by
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    exact sq_pos_of_ne_zero hμ
  · intro hx
    refine ⟨Real.sqrt x, (Real.sqrt_pos.mpr hx).ne', ?_⟩
    exact (Real.sq_sqrt hx.le).symm

/-- Over a finite field of characteristic $2$, an element is positive if and only if it is
nonzero. -/
lemma isPositive_iff_ne_zero_of_charTwo [Finite F] [CharP F 2] {x : F} :
    IsPositive x ↔ x ≠ 0 := by
  rw [isPositive_iff_isSquare_and_ne_zero]
  exact ⟨fun h ↦ h.2, fun hx ↦ ⟨isSquare_of_charTwo' x, hx⟩⟩

/-- An element $\mu \in F$ is a *positive square root* of $x \in F$ if $\mu$ is positive and
$x = \mu^2$. -/
def IsPositiveSqrt (x μ : F) : Prop :=
  IsPositive μ ∧ x = μ ^ 2

lemma isPositiveSqrt_def (x μ : F) : IsPositiveSqrt x μ = (IsPositive μ ∧ x = μ ^ 2) := rfl

@[simp, grind =]
lemma isPositiveSqrt_iff (x μ : F) : IsPositiveSqrt x μ ↔ IsPositive μ ∧ x = μ ^ 2 := Iff.rfl

/-- Any element admitting a positive square root is itself positive. -/
lemma IsPositiveSqrt.isPositive {x μ : F} (h : IsPositiveSqrt x μ) : IsPositive x :=
  ⟨μ, h.1.ne_zero, h.2⟩

end Field

end PositiveElements

section DefiniteFields

namespace Field

/-- A field $F$ is *definite* if every positive element of $F$ has a positive square root. -/
class IsDefinite (F : Type*) [Field F] : Prop where
  /-- Every positive element of $F$ has a positive square root. -/
  exists_positive_sqrt : ∀ ⦃x : F⦄, IsPositive x → ∃ μ : F, IsPositive μ ∧ x = μ ^ 2

section DefiniteAPI

variable {F : Type*} [Field F]

@[grind =]
lemma isDefinite_iff :
    IsDefinite F ↔ ∀ ⦃x : F⦄, IsPositive x → ∃ μ : F, IsPositive μ ∧ x = μ ^ 2 :=
  ⟨fun h ↦ h.exists_positive_sqrt, fun h ↦ ⟨h⟩⟩

/-- In a definite field, every positive element has a positive square root. -/
lemma IsDefinite.exists_isPositiveSqrt [IsDefinite F] {x : F} (hx : IsPositive x) :
    ∃ μ : F, IsPositiveSqrt x μ :=
  IsDefinite.exists_positive_sqrt hx

/-- A chosen positive square root of a positive element $x$ in a definite field $F$. -/
noncomputable def posSqrt [IsDefinite F] {x : F} (hx : IsPositive x) : F :=
  (IsDefinite.exists_positive_sqrt hx).choose

lemma posSqrt_def [IsDefinite F] {x : F} (hx : IsPositive x) :
    posSqrt hx = (IsDefinite.exists_positive_sqrt hx).choose := rfl

/-- The chosen positive square root `Field.posSqrt hx` is positive. -/
@[simp]
lemma posSqrt_isPositive [IsDefinite F] {x : F} (hx : IsPositive x) :
    IsPositive (posSqrt hx) :=
  (IsDefinite.exists_positive_sqrt hx).choose_spec.1

/-- The square of `Field.posSqrt hx` equals `x`. -/
@[simp, grind =]
lemma posSqrt_sq [IsDefinite F] {x : F} (hx : IsPositive x) :
    posSqrt hx ^ 2 = x :=
  (IsDefinite.exists_positive_sqrt hx).choose_spec.2.symm

/-- Multiplying `Field.posSqrt hx` by itself recovers `x`. -/
@[simp, grind =]
lemma posSqrt_mul_self [IsDefinite F] {x : F} (hx : IsPositive x) :
    posSqrt hx * posSqrt hx = x := by
  rw [← pow_two, posSqrt_sq hx]

/-- The chosen positive square root `Field.posSqrt hx` is nonzero. -/
lemma posSqrt_ne_zero [IsDefinite F] {x : F} (hx : IsPositive x) :
    posSqrt hx ≠ 0 :=
  (posSqrt_isPositive hx).ne_zero

/-- The chosen element `Field.posSqrt hx` is a positive square root of `x`. -/
lemma posSqrt_isPositiveSqrt [IsDefinite F] {x : F} (hx : IsPositive x) :
    IsPositiveSqrt x (posSqrt hx) :=
  ⟨posSqrt_isPositive hx, (posSqrt_sq hx).symm⟩

end DefiniteAPI

section Examples

/-- Instance witnessing that $5$ is prime, endowing `ZMod 5` with its field structure. -/
instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Instance witnessing that $7$ is prime, endowing `ZMod 7` with its field structure. -/
instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- In $\mathbb{F}_3$, the element $2$ is not positive. -/
theorem not_isPositive_two_zmod_three : ¬IsPositive (2 : ZMod 3) := by
  rintro ⟨μ, -, hμ⟩
  fin_cases μ <;> exact absurd hμ (by decide)

/-- In $\mathbb{F}_7$, the element $2$ is positive (since $2 = 3^2$). -/
theorem isPositive_two_zmod_seven : IsPositive (2 : ZMod 7) :=
  ⟨3, by decide, by decide⟩

/-- The field of real numbers $\mathbb{R}$ is definite. -/
theorem isDefinite_real : IsDefinite ℝ where
  exists_positive_sqrt := by
    intro x hx
    rw [isPositive_real_iff] at hx
    refine ⟨Real.sqrt x, ?_, (Real.sq_sqrt hx.le).symm⟩
    rw [isPositive_real_iff]
    exact Real.sqrt_pos.mpr hx

/-- Instance witnessing that $\mathbb{R}$ is a definite field. -/
instance instIsDefiniteReal : IsDefinite ℝ :=
  isDefinite_real

/-- The finite field $\mathbb{F}_3$ is definite. -/
theorem isDefinite_zmod_three : IsDefinite (ZMod 3) where
  exists_positive_sqrt := by
    intro x hx
    obtain ⟨μ, hμ, rfl⟩ := hx
    fin_cases μ
    · exact absurd rfl hμ
    · exact ⟨1, isPositive_one, by decide⟩
    · exact ⟨1, isPositive_one, by decide⟩

/-- The finite field $\mathbb{F}_5$ is not definite: $4 = 2^2$ is positive, yet neither
square root $2$ nor $3$ of $4$ is positive. -/
theorem not_isDefinite_zmod_five : ¬IsDefinite (ZMod 5) := by
  intro h
  have h4 : IsPositive (4 : ZMod 5) := ⟨2, by decide, by decide⟩
  obtain ⟨μ, ⟨ν, hν, hμν⟩, hμ4⟩ := h.exists_positive_sqrt h4
  rw [hμν] at hμ4
  fin_cases ν
  · exact hν rfl
  · exact absurd hμ4 (by decide)
  · exact absurd hμ4 (by decide)
  · exact absurd hμ4 (by decide)
  · exact absurd hμ4 (by decide)

end Examples

section LegendreSymbol

/-- For a prime $p$ and an integer $a$, the Legendre symbol $\left(\frac{a}{p}\right)$ equals
$1$ if and only if $a \bmod p$ is positive in $\mathbb{F}_p$. -/
theorem legendreSym_eq_one_iff_isPositive (p : ℕ) [Fact p.Prime] (a : ℤ) :
    legendreSym p a = 1 ↔ IsPositive (a : ZMod p) := by
  by_cases ha : (a : ZMod p) = 0
  · rw [ha, (legendreSym.eq_zero_iff p a).mpr ha]
    exact ⟨fun h ↦ by omega, fun h ↦ absurd h not_isPositive_zero⟩
  · rw [legendreSym.eq_one_iff p ha, isPositive_iff_isSquare_and_ne_zero]
    exact ⟨fun h ↦ ⟨h, ha⟩, fun h ↦ h.1⟩

/-- If $p$ is a prime with $p \equiv 1 \pmod 4$, then $\left(\frac{-1}{p}\right) = 1$. -/
theorem legendreSym_neg_one_of_mod_four_eq_one (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    legendreSym p (-1) = 1 := by
  have hp2 : p ≠ 2 := by omega
  rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_one_mod_four hp]

/-- If $p$ is a prime with $p \equiv 3 \pmod 4$, then $\left(\frac{-1}{p}\right) = -1$. -/
theorem legendreSym_neg_one_of_mod_four_eq_three (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    legendreSym p (-1) = -1 := by
  have hp2 : p ≠ 2 := by omega
  rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four hp]

/-- For an odd prime $p$, the Legendre symbol $\left(\frac{-1}{p}\right)$ equals $1$ if
$p \equiv 1 \pmod 4$ and $-1$ if $p \equiv 3 \pmod 4$. -/
theorem legendreSym_neg_one_mod_four (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p (-1) = if p % 4 = 1 then 1 else -1 := by
  have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd Fact.out).resolve_left hp
  rw [legendreSym.at_neg_one hp, ZMod.χ₄_nat_eq_if_mod_four]
  simp [hodd]

/-- For an odd prime $p$, the prime field $\mathbb{F}_p$ is definite if and only if
$p \equiv 3 \pmod 4$. -/
theorem isDefinite_zmod_iff_mod_four_eq_three (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    IsDefinite (ZMod p) ↔ p % 4 = 3 := by
  have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd Fact.out).resolve_left hp
  constructor
  · intro hdef
    by_contra hne
    have hchar : ringChar (ZMod p) ≠ 2 := by
      rwa [ZMod.ringChar_zmod_n]
    obtain ⟨b, hb_nsq⟩ := FiniteField.exists_nonsquare (F := ZMod p) hchar
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact hb_nsq IsSquare.zero
    have ha_pos : IsPositive (b ^ 2) := isPositive_sq_of_ne_zero hb0
    obtain ⟨μ, hμ_pos, hμ_sq⟩ := hdef.exists_positive_sqrt ha_pos
    have hμ_cases : μ = b ∨ μ = -b := sq_eq_sq_iff_eq_or_eq_neg.mp hμ_sq.symm
    rcases hμ_cases with rfl | rfl
    · exact hb_nsq hμ_pos.isSquare
    · have hneg1 : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr hne
      have hneg1_pos : IsPositive (-1 : ZMod p) :=
        isPositive_iff_isSquare_and_ne_zero.mpr ⟨hneg1, neg_ne_zero.mpr one_ne_zero⟩
      have hb_pos : IsPositive b := by
        simpa using hneg1_pos.mul hμ_pos
      exact hb_nsq hb_pos.isSquare
  · intro hmod3
    refine ⟨fun x hx ↦ ?_⟩
    obtain ⟨μ, hμ, rfl⟩ := hx
    have hμ_int : ((μ.val : ℤ) : ZMod p) = μ := by simp
    have hneg_int : ((-(μ.val : ℤ) : ℤ) : ZMod p) = -μ := by simp
    have hleg_neg : legendreSym p (-(μ.val : ℤ)) = -legendreSym p (μ.val : ℤ) := by
      rw [neg_eq_neg_one_mul, legendreSym.mul, legendreSym_neg_one_of_mod_four_eq_three p hmod3,
        neg_one_mul]
    have hμ_nz : ((μ.val : ℤ) : ZMod p) ≠ 0 := by rwa [hμ_int]
    rcases legendreSym.eq_one_or_neg_one p hμ_nz with h1 | hm1
    · refine ⟨μ, ?_, rfl⟩
      rw [← hμ_int]
      exact (legendreSym_eq_one_iff_isPositive p (μ.val : ℤ)).mp h1
    · refine ⟨-μ, ?_, by ring⟩
      rw [← hneg_int]
      apply (legendreSym_eq_one_iff_isPositive p (-(μ.val : ℤ))).mp
      rw [hleg_neg, hm1]
      ring

end LegendreSymbol

section Classification

/-- Every field in which squaring `x ↦ x ^ 2` is surjective is definite. -/
theorem isDefinite_of_surjective_sq {F : Type*} [Field F]
    (hsurj : Function.Surjective (fun x : F ↦ x ^ 2)) : IsDefinite F where
  exists_positive_sqrt := by
    intro x hx
    obtain ⟨μ, hμ_sq⟩ := hsurj x
    dsimp only at hμ_sq
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero] at hμ_sq
      exact hx.ne_zero hμ_sq.symm
    obtain ⟨ν, hν_sq⟩ := hsurj μ
    dsimp only at hν_sq
    have hν0 : ν ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero] at hν_sq
      exact hμ0 hν_sq.symm
    exact ⟨μ, ⟨ν, hν0, hν_sq.symm⟩, hμ_sq.symm⟩

/-- Every perfect field of characteristic $2$ is definite. -/
theorem isDefinite_of_perfectField_charTwo (F : Type*) [Field F] [CharP F 2] [PerfectField F] :
    IsDefinite F := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : ExpChar F 2 := ExpChar.prime Nat.prime_two
  let _ : PerfectRing F 2 := PerfectField.toPerfectRing 2
  exact isDefinite_of_surjective_sq (PerfectRing.bijective_frobenius (R := F) (p := 2)).surjective

private lemma mod_four_pow_iff {p k : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    p ^ k % 4 = 3 ↔ p % 4 = 3 ∧ Odd k := by
  have hodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
  have hcases : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hcases with h1 | h3
  · have hpow : p ^ k % 4 = 1 := by
      rw [Nat.pow_mod, h1, one_pow]
      norm_num
    constructor
    · intro h
      omega
    · rintro ⟨h, -⟩
      omega
  · have hpow : ∀ m : ℕ, p ^ m % 4 = if Odd m then 3 else 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Nat.mul_mod, ih, h3]
        by_cases hm : Odd m
        · have hnot : ¬Odd (m + 1) := by
            rw [Nat.odd_add_one]
            exact not_not.mpr hm
          simp [hm, hnot]
        · have hsucc : Odd (m + 1) := by
            rw [Nat.odd_add_one]
            exact hm
          simp [hm, hsucc]
    rw [hpow k]
    by_cases hko : Odd k
    · simp [hko, h3]
    · simp [hko]

/-- A finite field $F$ is definite if and only if $\mathrm{char}(F) = 2$ or
$|F| \equiv 3 \pmod 4$. -/
theorem isDefinite_finite_iff_card (F : Type*) [Field F] [Finite F] :
    IsDefinite F ↔ ringChar F = 2 ∨ Nat.card F % 4 = 3 := by
  have : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  by_cases hchar : ringChar F = 2
  · have : CharP F 2 := ringChar.of_eq hchar
    have hdef : IsDefinite F :=
      isDefinite_of_surjective_sq fun x ↦ by
        obtain ⟨y, hy⟩ := isSquare_of_charTwo' x
        exact ⟨y, by dsimp only; rw [pow_two, hy]⟩
    exact ⟨fun _ ↦ Or.inl hchar, fun _ ↦ hdef⟩
  · constructor
    · intro hdef
      right
      by_contra hne
      have hneg1_sq : IsSquare (-1 : F) := FiniteField.isSquare_neg_one_iff.mpr hne
      have hneg1_pos : IsPositive (-1 : F) :=
        isPositive_iff_isSquare_and_ne_zero.mpr ⟨hneg1_sq, neg_ne_zero.mpr one_ne_zero⟩
      obtain ⟨b, hb_nsq⟩ := FiniteField.exists_nonsquare (F := F) hchar
      have hb0 : b ≠ 0 := by
        rintro rfl
        exact hb_nsq IsSquare.zero
      obtain ⟨μ, hμ_pos, hμ_sq⟩ := hdef.exists_positive_sqrt (isPositive_sq_of_ne_zero hb0)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hμ_sq.symm with rfl | rfl
      · exact hb_nsq hμ_pos.isSquare
      · have hb_pos : IsPositive b := by
          simpa using hneg1_pos.mul hμ_pos
        exact hb_nsq hb_pos.isSquare
    · rintro (h2 | hmod3)
      · exact absurd h2 hchar
      · refine ⟨fun x hx ↦ ?_⟩
        obtain ⟨μ, hμ, rfl⟩ := hx
        by_cases hμ_sq : IsSquare μ
        · exact ⟨μ, isPositive_iff_isSquare_and_ne_zero.mpr ⟨hμ_sq, hμ⟩, rfl⟩
        · have hneg1_nsq : ¬IsSquare (-1 : F) := by
            rw [FiniteField.isSquare_neg_one_iff]
            exact not_not.mpr hmod3
          classical
          have hq_neg1 : quadraticChar F (-1) = -1 :=
            quadraticChar_neg_one_iff_not_isSquare.mpr hneg1_nsq
          have hq_μ : quadraticChar F μ = -1 :=
            quadraticChar_neg_one_iff_not_isSquare.mpr hμ_sq
          have hq_negμ : quadraticChar F (-μ) = 1 := by
            rw [neg_eq_neg_one_mul, map_mul, hq_neg1, hq_μ]
            ring
          have hnegμ_sq : IsSquare (-μ) :=
            (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr hμ)).mp hq_negμ
          exact ⟨-μ, isPositive_iff_isSquare_and_ne_zero.mpr ⟨hnegμ_sq, neg_ne_zero.mpr hμ⟩,
            by ring⟩

/-- A finite field $F$ is definite if and only if $\mathrm{char}(F) = 2$ or $|F| = p^k$ for a
prime $p \equiv 3 \pmod 4$ and a positive odd integer $k$. -/
theorem isDefinite_finite_iff (F : Type*) [Field F] [Finite F] :
    IsDefinite F ↔
      ringChar F = 2 ∨
        ∃ (p k : ℕ), Nat.Prime p ∧ p % 4 = 3 ∧ Odd k ∧ 0 < k ∧ Nat.card F = p ^ k := by
  have : Fintype F := Fintype.ofFinite F
  rw [isDefinite_finite_iff_card]
  simp_rw [Nat.card_eq_fintype_card]
  obtain ⟨k, hp, hcard⟩ := FiniteField.card F (ringChar F)
  constructor
  · rintro (h2 | hmod3)
    · exact Or.inl h2
    · right
      have hp2 : ringChar F ≠ 2 := by
        intro h2
        have heven : Fintype.card F % 2 = 0 := FiniteField.even_card_of_char_two h2
        omega
      have hk_pos : 0 < (k : ℕ) := k.pos
      have hcard' : Fintype.card F = (ringChar F) ^ (k : ℕ) := hcard
      rw [hcard'] at hmod3
      obtain ⟨hp3, hk_odd⟩ := (mod_four_pow_iff hp hp2).mp hmod3
      exact ⟨ringChar F, k, hp, hp3, hk_odd, hk_pos, hcard'⟩
  · rintro (h2 | ⟨p, m, hp', hp3, hm_odd, -, hcard'⟩)
    · exact Or.inl h2
    · right
      have hp2 : p ≠ 2 := by omega
      rw [hcard']
      exact (mod_four_pow_iff hp' hp2).mpr ⟨hp3, hm_odd⟩

/-- Instance witnessing that $\mathbb{F}_2$ is a definite field. -/
instance instIsDefiniteZModTwo : IsDefinite (ZMod 2) :=
  (isDefinite_finite_iff_card (ZMod 2)).mpr (Or.inl (ZMod.ringChar_zmod_n 2))

/-- Instance witnessing that $\mathbb{F}_3$ is a definite field. -/
instance instIsDefiniteZModThree : IsDefinite (ZMod 3) :=
  isDefinite_zmod_three

/-- Instance witnessing that $\mathbb{F}_7$ is a definite field. -/
instance instIsDefiniteZModSeven : IsDefinite (ZMod 7) :=
  (isDefinite_finite_iff_card (ZMod 7)).mpr (Or.inr (by rw [Nat.card_zmod]))

end Classification

end Field

end DefiniteFields

end Papers.arxiv_2202_04012
