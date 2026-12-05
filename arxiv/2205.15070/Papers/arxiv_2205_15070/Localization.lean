module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Anbarloei, "Krasner (m,n)-hyperring of
   fractions", arXiv:2205.15070, https://arxiv.org/abs/2205.15070. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Hyperstructure.NAry.Morphism

import PaperLib.Algebra.Hyperstructure.NAry.FromBinary
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Construction of the Krasner $(m, n)$-Hyperring of Fractions

This module formalizes the localization relation (`fracRel`, `fracSetoid`), the quotient
hyperring of fractions (`HyperringFrac`, `mkFrac`) with its canonical `CommKrasnerNAryHyperring`
structure for all `m, n ≥ 2`, the fundamental fraction identities (`lemma_11_part1` through
`lemma_11_part4_of_le`), and the natural localization homomorphism (`naturalMap`,
`naturalMapHom`) from Section 3 of M. Anbarloei, *"Krasner $(m,n)$-hyperring of fractions"*
(`arXiv:2205.15070`, dated 2022-05-30 in `SOURCE_LICENSE.txt`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_15070

open NAryHyperstructure

/-! ### Localization Equivalence Relation (`fracRel`, `fracSetoid`) -/

section Relation
variable {R : Type*} {m n : ℕ} [CommKrasnerNAryHyperring R m n]

/-- Localization relation on `R × S`: `(r, s) ~ (r', s')` when some `t ∈ S` annihilates an
element of `add2 (mul2 r s') (-(mul2 r' s))` under multiplication by `t`. -/
def fracRel (S : NAryMultSubset R m n) (p q : R × S) : Prop :=
  ∃ t ∈ S, (0 : R) ∈ NAryOp.liftSlot HasNAryMul.mulN
    ⟨1, by have := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n); omega⟩
    (NAryTuple.pair (KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)) t 0 1)
    (add2 (m := m) (mul2 (m := m) (n := n) p.1 q.2.1) (-(mul2 (m := m) (n := n) q.1 p.2.1)))

/-- Biconditional unfolding of `fracRel`. -/
theorem fracRel_iff {S : NAryMultSubset R m n} {p q : R × S} :
    fracRel S p q ↔
      ∃ t ∈ S, (0 : R) ∈ NAryOp.liftSlot HasNAryMul.mulN
        ⟨1, by have := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n); omega⟩
        (NAryTuple.pair (KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)) t 0 1)
        (add2 (m := m) (mul2 (m := m) (n := n) p.1 q.2.1)
          (-(mul2 (m := m) (n := n) q.1 p.2.1))) := by exact Iff.rfl

/-- Characterization of `fracRel` via binary slice multiplication `mul2`. -/
theorem fracRel_iff_mul2 {S : NAryMultSubset R m n} {p q : R × S} :
    fracRel S p q ↔
      ∃ t ∈ S, mul2 (m := m) (n := n) t (mul2 (m := m) (n := n) p.1 q.2.1) =
        mul2 (m := m) (n := n) t (mul2 (m := m) (n := n) q.1 p.2.1) := by
  have hn := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)
  rw [fracRel_iff]; refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  have hfun :
      (fun y ↦ HasNAryMul.mulN (Function.update (NAryTuple.pair hn t 0 1) ⟨1, by omega⟩ y)) =
        (mul2 (m := m) (n := n) t ·) := by funext y; rw [NAryTuple.update_pair_one, ← mul2_def]
  rw [NAryOp.liftSlot_def, hfun, mul2_add2, mul2_neg, zero_mem_add2_neg_iff]

/-- The relation `fracRel S` is an equivalence relation on `R × S`. -/
theorem fracRel_equivalence (S : NAryMultSubset R m n) :
    Equivalence (fracRel (R := R) (m := m) (n := n) S) where
  refl _ := fracRel_iff_mul2.mpr ⟨1, S.one_mem, rfl⟩
  symm h := by
    obtain ⟨t, ht, heq⟩ := fracRel_iff_mul2.mp h; exact fracRel_iff_mul2.mpr ⟨t, ht, heq.symm⟩
  trans {p q u} hpq hqu := by
    obtain ⟨t₁, ht₁, h₁⟩ := fracRel_iff_mul2.mp hpq
    obtain ⟨t₂, ht₂, h₂⟩ := fracRel_iff_mul2.mp hqu
    refine fracRel_iff_mul2.mpr ⟨mul2 (m := m) (n := n) (mul2 (m := m) (n := n) t₁ t₂) q.2.1,
      S.mul2_mem (S.mul2_mem ht₁ ht₂) q.2.2, ?_⟩
    let b : R → BinarySlice R m n := BinarySlice.mk
    have h₁' : b t₁ * (b p.1 * b q.2.1) = b t₁ * (b q.1 * b p.2.1) := BinarySlice.ext h₁
    have h₂' : b t₂ * (b q.1 * b u.2.1) = b t₂ * (b u.1 * b q.2.1) := BinarySlice.ext h₂
    refine congrArg BinarySlice.val (show (b t₁ * b t₂ * b q.2.1) * (b p.1 * b u.2.1) =
        (b t₁ * b t₂ * b q.2.1) * (b u.1 * b p.2.1) from ?_)
    calc (b t₁ * b t₂ * b q.2.1) * (b p.1 * b u.2.1)
      _ = b t₂ * (b t₁ * (b p.1 * b q.2.1)) * b u.2.1 := by ac_rfl
      _ = b t₁ * b p.2.1 * (b t₂ * (b q.1 * b u.2.1)) := by rw [h₁']; ac_rfl
      _ = (b t₁ * b t₂ * b q.2.1) * (b u.1 * b p.2.1) := by rw [h₂']; ac_rfl

/-- The setoid on `R × S` induced by `fracRel S`. -/
def fracSetoid (S : NAryMultSubset R m n) : Setoid (R × S) := ⟨fracRel S, fracRel_equivalence S⟩
end Relation

/-! ### Fraction Carrier `HyperringFrac` and Constructor `mkFrac` -/

/-- The Krasner `(m, n)`-hyperring of fractions `S⁻¹R` of `R` at `S`. -/
def HyperringFrac (R : Type*) (m n : ℕ) [CommKrasnerNAryHyperring R m n]
    (S : NAryMultSubset R m n) : Type _ := Quotient (fracSetoid (R := R) (m := m) (n := n) S)

section LocalizationTheory
variable {R : Type*} {m n : ℕ} [CommKrasnerNAryHyperring R m n]

/-- Formal fraction `r / s` in `HyperringFrac R m n S`. -/
def mkFrac (S : NAryMultSubset R m n) (r : R) (s : S) : HyperringFrac R m n S :=
  Quotient.mk (fracSetoid S) (r, s)
/-- Every element of `HyperringFrac R m n S` is of the form `mkFrac S r s`. -/
theorem mkFrac_surjective (S : NAryMultSubset R m n) (x : HyperringFrac R m n S) :
    ∃ (r : R) (s : S), mkFrac S r s = x := by
  obtain ⟨⟨r, s⟩, rfl⟩ := Quotient.exists_rep x; exact ⟨r, s, rfl⟩
/-- Induction principle for `HyperringFrac R m n S` along `mkFrac`. -/
theorem HyperringFrac.ind {S : NAryMultSubset R m n} {p : HyperringFrac R m n S → Prop}
    (h : ∀ r (s : S), p (mkFrac S r s)) (x : HyperringFrac R m n S) : p x :=
  Quotient.ind (fun ⟨r, s⟩ ↦ h r s) x
/-- Two fractions `mkFrac S r₁ s₁` and `mkFrac S r₂ s₂` are equal iff `fracRel S` holds. -/
theorem mkFrac_eq_iff {S : NAryMultSubset R m n} {r₁ r₂ : R} {s₁ s₂ : S} :
    mkFrac S r₁ s₁ = mkFrac S r₂ s₂ ↔ fracRel S (r₁, s₁) (r₂, s₂) := Quotient.eq
/-- Characterization of equality of fractions in terms of binary slice multiplication `mul2`. -/
theorem mkFrac_eq_iff_mul2 {S : NAryMultSubset R m n} {r₁ r₂ : R} {s₁ s₂ : S} :
    mkFrac S r₁ s₁ = mkFrac S r₂ s₂ ↔
      ∃ t ∈ S, mul2 (m := m) (n := n) t (mul2 (m := m) (n := n) r₁ s₂.1) =
        mul2 (m := m) (n := n) t (mul2 (m := m) (n := n) r₂ s₁.1) :=
  mkFrac_eq_iff.trans fracRel_iff_mul2
/-- Cancelling a common left factor `t ∈ S` from numerator and denominator of a fraction. -/
theorem mkFrac_mul_cancel {S : NAryMultSubset R m n} {t r : R} {s : S} (ht : t ∈ S) :
    mkFrac S (mul2 (m := m) (n := n) t r) ⟨mul2 (m := m) (n := n) t s.1, S.mul2_mem ht s.2⟩ =
      mkFrac S r s := by
  refine mkFrac_eq_iff_mul2.mpr ⟨1, S.one_mem, ?_⟩
  let b : R → BinarySlice R m n := BinarySlice.mk
  exact congrArg BinarySlice.val
    (by ac_rfl : b 1 * ((b t * b r) * b s.1) = b 1 * (b r * (b t * b s.1)))
/-- Cancelling a common right factor `t ∈ S` from numerator and denominator of a fraction. -/
theorem mkFrac_mul_cancel_right {S : NAryMultSubset R m n} {r t : R} {s : S} (ht : t ∈ S) :
    mkFrac S (mul2 (m := m) (n := n) r t) ⟨mul2 (m := m) (n := n) s.1 t, S.mul2_mem s.2 ht⟩ =
      mkFrac S r s := by
  simpa only [mul2_comm t] using mkFrac_mul_cancel (S := S) (r := r) (s := s) ht

/-! ### Canonical `CommKrasnerNAryHyperring` Structure on `HyperringFrac` -/

/-- Additive scalar zero `0 / 1` of `HyperringFrac R m n S`. -/
instance instZeroHyperringFrac (S : NAryMultSubset R m n) : Zero (HyperringFrac R m n S) where
  zero := mkFrac S 0 ⟨1, S.one_mem⟩
/-- Multiplicative scalar identity `1 / 1` of `HyperringFrac R m n S`. -/
instance instOneHyperringFrac (S : NAryMultSubset R m n) : One (HyperringFrac R m n S) where
  one := mkFrac S 1 ⟨1, S.one_mem⟩
/-- Unary negation operation `-(r / s) = (-r) / s` on `HyperringFrac R m n S`. -/
def HyperringFrac.neg (S : NAryMultSubset R m n) :
    HyperringFrac R m n S → HyperringFrac R m n S :=
  Quotient.lift (fun p : R × S ↦ mkFrac S (-p.1) p.2) fun _ _ hpq ↦ by
    obtain ⟨t, ht, h⟩ := fracRel_iff_mul2.mp hpq
    exact mkFrac_eq_iff_mul2.mpr ⟨t, ht, by rw [neg_mul2, mul2_neg, neg_mul2, mul2_neg, h]⟩
/-- Unary negation instance on `HyperringFrac R m n S`. -/
instance instNegHyperringFrac (S : NAryMultSubset R m n) : Neg (HyperringFrac R m n S) where
  neg := HyperringFrac.neg S
/-- Explicit representation `0 = 0 / 1` in `HyperringFrac R m n S`. -/
theorem zero_eq_mkFrac (S : NAryMultSubset R m n) :
    (0 : HyperringFrac R m n S) = mkFrac S 0 ⟨1, S.one_mem⟩ := by rfl
/-- Explicit representation `1 = 1 / 1` in `HyperringFrac R m n S`. -/
theorem one_eq_mkFrac (S : NAryMultSubset R m n) :
    (1 : HyperringFrac R m n S) = mkFrac S 1 ⟨1, S.one_mem⟩ := by rfl
/-- Evaluation of negation on `mkFrac`. -/
@[simp] theorem neg_mkFrac (S : NAryMultSubset R m n) (r : R) (s : S) :
    -(mkFrac S r s) = mkFrac S (-r) s := by rfl

private lemma mkFrac_zero_denom (S : NAryMultSubset R m n) (s : S) : mkFrac S 0 s = 0 := by
  rw [zero_eq_mkFrac]
  simpa only [mul2_zero, mul2_one] using
    mkFrac_mul_cancel (S := S) (r := 0) (s := ⟨1, S.one_mem⟩) s.2
private def binHAddAux (S : NAryMultSubset R m n) (p q : R × S) : Set (HyperringFrac R m n S) :=
  (fun w ↦ mkFrac S w ⟨mul2 (m := m) (n := n) p.2.1 q.2.1, S.mul2_mem p.2.2 q.2.2⟩) ''
    add2 (m := m) (mul2 (m := m) (n := n) p.1 q.2.1) (mul2 (m := m) (n := n) q.1 p.2.1)
private lemma binHAddAux_subset (S : NAryMultSubset R m n) {p₁ p₂ q₁ q₂ : R × S}
    (hp : fracRel S p₁ q₁) (hq : fracRel S p₂ q₂) : binHAddAux S p₁ p₂ ⊆ binHAddAux S q₁ q₂ := by
  obtain ⟨t₁, ht₁, h₁⟩ := fracRel_iff_mul2.mp hp; obtain ⟨t₂, ht₂, h₂⟩ := fracRel_iff_mul2.mp hq
  rintro _ ⟨w, hw, rfl⟩
  let b : R → BinarySlice R m n := BinarySlice.mk
  have h₁' : b t₁ * (b p₁.1 * b q₁.2.1) = b t₁ * (b q₁.1 * b p₁.2.1) := BinarySlice.ext h₁
  have h₂' : b t₂ * (b p₂.1 * b q₂.2.1) = b t₂ * (b q₂.1 * b p₂.2.1) := BinarySlice.ext h₂
  have hmul : (b t₁ * b t₂ * (b q₁.2.1 * b q₂.2.1)) * b w ∈
      ((b t₁ * b t₂ * (b q₁.2.1 * b q₂.2.1)) * ·) ''
        HyperAdd.hadd (b p₁.1 * b p₂.2.1) (b p₂.1 * b p₁.2.1) :=
    ⟨b w, BinarySlice.mem_hadd_iff.mpr hw, rfl⟩
  have hsum₁ : (b t₁ * b t₂ * (b q₁.2.1 * b q₂.2.1)) * (b p₁.1 * b p₂.2.1) =
      (b t₁ * b t₂ * (b p₁.2.1 * b p₂.2.1)) * (b q₁.1 * b q₂.2.1) := by
    calc (b t₁ * b t₂ * (b q₁.2.1 * b q₂.2.1)) * (b p₁.1 * b p₂.2.1)
      _ = b t₂ * b p₂.2.1 * b q₂.2.1 * (b t₁ * (b p₁.1 * b q₁.2.1)) := by ac_rfl
      _ = (b t₁ * b t₂ * (b p₁.2.1 * b p₂.2.1)) * (b q₁.1 * b q₂.2.1) := by rw [h₁']; ac_rfl
  have hsum₂ : (b t₁ * b t₂ * (b q₁.2.1 * b q₂.2.1)) * (b p₂.1 * b p₁.2.1) =
      (b t₁ * b t₂ * (b p₁.2.1 * b p₂.2.1)) * (b q₂.1 * b q₁.2.1) := by
    calc (b t₁ * b t₂ * (b q₁.2.1 * b q₂.2.1)) * (b p₂.1 * b p₁.2.1)
      _ = b t₁ * b p₁.2.1 * b q₁.2.1 * (b t₂ * (b p₂.1 * b q₂.2.1)) := by ac_rfl
      _ = (b t₁ * b t₂ * (b p₁.2.1 * b p₂.2.1)) * (b q₂.1 * b q₁.2.1) := by rw [h₂']; ac_rfl
  rw [NonUnitalKrasnerHyperring.mul_hadd, hsum₁, hsum₂,
    ← NonUnitalKrasnerHyperring.mul_hadd] at hmul
  rcases hmul with ⟨W', hW', hWW'⟩
  have hgoal : (b t₁ * b t₂) * (b w * (b q₁.2.1 * b q₂.2.1)) =
      (b t₁ * b t₂) * (W' * (b p₁.2.1 * b p₂.2.1)) := by
    calc (b t₁ * b t₂) * (b w * (b q₁.2.1 * b q₂.2.1))
      _ = (b t₁ * b t₂ * (b q₁.2.1 * b q₂.2.1)) * b w := by ac_rfl
      _ = (b t₁ * b t₂) * (W' * (b p₁.2.1 * b p₂.2.1)) := by rw [← hWW']; ac_rfl
  exact ⟨W'.val, BinarySlice.mem_hadd_iff.mp hW', (mkFrac_eq_iff_mul2.mpr
    ⟨mul2 (m := m) (n := n) t₁ t₂, S.mul2_mem ht₁ ht₂, congrArg BinarySlice.val hgoal⟩).symm⟩
private def binHAdd (S : NAryMultSubset R m n) :
    HyperringFrac R m n S → HyperringFrac R m n S → Set (HyperringFrac R m n S) :=
  Quotient.lift₂ (binHAddAux S) fun _ _ _ _ hp hq ↦
    Set.Subset.antisymm (binHAddAux_subset S hp hq)
      (binHAddAux_subset S ((fracRel_equivalence S).symm hp) ((fracRel_equivalence S).symm hq))
private lemma binHAdd_same_denom (S : NAryMultSubset R m n) (r₁ r₂ : R) (s : S) :
    binHAdd S (mkFrac S r₁ s) (mkFrac S r₂ s) =
      (fun u ↦ mkFrac S u s) '' add2 (m := m) r₁ r₂ := by
  change binHAddAux S (r₁, s) (r₂, s) = _
  simp only [binHAddAux, ← add2_mul2, Set.image_image]
  congr 1; funext u; exact mkFrac_mul_cancel_right s.2
private def binMulAux (S : NAryMultSubset R m n) (p q : R × S) : HyperringFrac R m n S :=
  mkFrac S (mul2 (m := m) (n := n) p.1 q.1)
    ⟨mul2 (m := m) (n := n) p.2.1 q.2.1, S.mul2_mem p.2.2 q.2.2⟩
private lemma binMulAux_congr (S : NAryMultSubset R m n) (p₁ p₂ q₁ q₂ : R × S)
    (hp : (fracSetoid S).r p₁ q₁) (hq : (fracSetoid S).r p₂ q₂) :
    binMulAux S p₁ p₂ = binMulAux S q₁ q₂ := by
  obtain ⟨t₁, ht₁, h₁⟩ := fracRel_iff_mul2.mp hp; obtain ⟨t₂, ht₂, h₂⟩ := fracRel_iff_mul2.mp hq
  refine mkFrac_eq_iff_mul2.mpr ⟨mul2 (m := m) (n := n) t₁ t₂, S.mul2_mem ht₁ ht₂, ?_⟩
  let b : R → BinarySlice R m n := BinarySlice.mk
  have h₁' : b t₁ * (b p₁.1 * b q₁.2.1) = b t₁ * (b q₁.1 * b p₁.2.1) := BinarySlice.ext h₁
  have h₂' : b t₂ * (b p₂.1 * b q₂.2.1) = b t₂ * (b q₂.1 * b p₂.2.1) := BinarySlice.ext h₂
  refine congrArg BinarySlice.val (show
      (b t₁ * b t₂) * ((b p₁.1 * b p₂.1) * (b q₁.2.1 * b q₂.2.1)) =
      (b t₁ * b t₂) * ((b q₁.1 * b q₂.1) * (b p₁.2.1 * b p₂.2.1)) from ?_)
  calc (b t₁ * b t₂) * ((b p₁.1 * b p₂.1) * (b q₁.2.1 * b q₂.2.1))
    _ = (b t₁ * (b p₁.1 * b q₁.2.1)) * (b t₂ * (b p₂.1 * b q₂.2.1)) := by ac_rfl
    _ = (b t₁ * b t₂) * ((b q₁.1 * b q₂.1) * (b p₁.2.1 * b p₂.2.1)) := by rw [h₁', h₂']; ac_rfl
private def binMul (S : NAryMultSubset R m n) :
    HyperringFrac R m n S → HyperringFrac R m n S → HyperringFrac R m n S :=
  Quotient.lift₂ (binMulAux S) (binMulAux_congr S)
private lemma binMul_comm (S : NAryMultSubset R m n) (a b : HyperringFrac R m n S) :
    binMul S a b = binMul S b a := by
  obtain ⟨r₁, s₁, rfl⟩ := mkFrac_surjective S a; obtain ⟨r₂, s₂, rfl⟩ := mkFrac_surjective S b
  exact congrArg₂ (mkFrac S) (mul2_comm r₁ r₂) (Subtype.ext (mul2_comm s₁.1 s₂.1))
private lemma binMul_zero_left (S : NAryMultSubset R m n) (a : HyperringFrac R m n S) :
    binMul S 0 a = 0 := by
  obtain ⟨r, s, rfl⟩ := mkFrac_surjective S a
  change mkFrac S (mul2 0 r) ⟨mul2 1 s.1, _⟩ = 0; rw [zero_mul2]; exact mkFrac_zero_denom S _
private lemma binMul_hadd (S : NAryMultSubset R m n) (x y z : HyperringFrac R m n S) :
    (binMul S x ·) '' binHAdd S y z = binHAdd S (binMul S x y) (binMul S x z) := by
  obtain ⟨r₁, s₁, rfl⟩ := mkFrac_surjective S x; obtain ⟨r₂, s₂, rfl⟩ := mkFrac_surjective S y
  obtain ⟨r₃, s₃, rfl⟩ := mkFrac_surjective S z
  let d : S := ⟨mul2 (m := m) (n := n) s₂.1 s₃.1, S.mul2_mem s₂.2 s₃.2⟩
  rw [(mkFrac_mul_cancel_right s₃.2 (r := r₂)).symm,
    (mkFrac_mul_cancel s₂.2 (r := r₃) (s := s₃)).symm, binHAdd_same_denom, Set.image_image]
  change (fun u ↦ mkFrac S (mul2 r₁ u) ⟨mul2 s₁.1 d.1, S.mul2_mem s₁.2 d.2⟩) ''
      add2 (mul2 r₂ s₃.1) (mul2 s₂.1 r₃) =
    binHAdd S (mkFrac S (mul2 r₁ (mul2 r₂ s₃.1)) ⟨mul2 s₁.1 d.1, S.mul2_mem s₁.2 d.2⟩)
      (mkFrac S (mul2 r₁ (mul2 s₂.1 r₃)) ⟨mul2 s₁.1 d.1, S.mul2_mem s₁.2 d.2⟩)
  rw [binHAdd_same_denom, ← mul2_add2, Set.image_image]
@[instance_reducible]
private def binCommKrasnerHyperring (S : NAryMultSubset R m n) :
    CommKrasnerHyperring (HyperringFrac R m n S) :=
  let _ : HyperAdd (HyperringFrac R m n S) := ⟨binHAdd S⟩
  let _ : Mul (HyperringFrac R m n S) := ⟨binMul S⟩
  { hadd_nonempty := fun x y ↦ by
      obtain ⟨r₁, s₁, rfl⟩ := mkFrac_surjective S x; obtain ⟨r₂, s₂, rfl⟩ := mkFrac_surjective S y
      exact (add2_nonempty (m := m) _ _).image _
    hadd_assoc := fun a b c ↦ by
      obtain ⟨r₁, s₁, rfl⟩ := mkFrac_surjective S a; obtain ⟨r₂, s₂, rfl⟩ := mkFrac_surjective S b
      obtain ⟨r₃, s₃, rfl⟩ := mkFrac_surjective S c
      let d : S := ⟨mul2 (m := m) (n := n) s₁.1 (mul2 (m := m) (n := n) s₂.1 s₃.1),
        S.mul2_mem s₁.2 (S.mul2_mem s₂.2 s₃.2)⟩
      let a' : R := mul2 (m := m) (n := n) (mul2 (m := m) (n := n) s₂.1 s₃.1) r₁
      let b' : R := mul2 (m := m) (n := n) (mul2 (m := m) (n := n) s₁.1 s₃.1) r₂
      let c' : R := mul2 (m := m) (n := n) (mul2 (m := m) (n := n) s₁.1 s₂.1) r₃
      have ha : mkFrac S r₁ s₁ = mkFrac S a' d :=
        (mkFrac_mul_cancel (S.mul2_mem s₂.2 s₃.2) (r := r₁) (s := s₁)).symm.trans
          (congrArg (mkFrac S a') (Subtype.ext (mul2_comm (mul2 s₂.1 s₃.1) s₁.1)))
      have hb : mkFrac S r₂ s₂ = mkFrac S b' d := by
        refine (mkFrac_mul_cancel (S.mul2_mem s₁.2 s₃.2) (r := r₂) (s := s₂)).symm.trans
          (congrArg (mkFrac S b') (Subtype.ext ?_))
        let bs : R → BinarySlice R m n := BinarySlice.mk
        exact congrArg BinarySlice.val (by ac_rfl : bs s₁.1 * bs s₃.1 * bs s₂.1 = _)
      have hc : mkFrac S r₃ s₃ = mkFrac S c' d :=
        (mkFrac_mul_cancel (S.mul2_mem s₁.2 s₂.2) (r := r₃) (s := s₃)).symm.trans
          (congrArg (mkFrac S c') (Subtype.ext (mul2_assoc s₁.1 s₂.1 s₃.1)))
      rw [ha, hb, hc]; ext z; simp only [mem_haddRight_iff, mem_haddLeft_iff]
      change (∃ w ∈ binHAdd S (mkFrac S a' d) (mkFrac S b' d), z ∈ binHAdd S w (mkFrac S c' d)) ↔
        ∃ w ∈ binHAdd S (mkFrac S b' d) (mkFrac S c' d), z ∈ binHAdd S (mkFrac S a' d) w
      rw [binHAdd_same_denom, binHAdd_same_denom]; have hassoc := add2_assoc (m := m) a' b' c'
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, hz⟩; rw [binHAdd_same_denom] at hz; rcases hz with ⟨v, hv, rfl⟩
        rcases Set.mem_iUnion₂.mp (hassoc ▸ Set.mem_biUnion hu hv) with ⟨w, hw, hvw⟩
        exact ⟨mkFrac S w d, ⟨w, hw, rfl⟩, by rw [binHAdd_same_denom]; exact ⟨v, hvw, rfl⟩⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, hz⟩; rw [binHAdd_same_denom] at hz; rcases hz with ⟨v, hv, rfl⟩
        rcases Set.mem_iUnion₂.mp (hassoc.symm ▸ Set.mem_biUnion hu hv) with ⟨w, hw, hvw⟩
        exact ⟨mkFrac S w d, ⟨w, hw, rfl⟩, by rw [binHAdd_same_denom]; exact ⟨v, hvw, rfl⟩⟩
    zero_hadd := fun x ↦ by
      obtain ⟨r, s, rfl⟩ := mkFrac_surjective S x
      change binHAdd S 0 (mkFrac S r s) = {mkFrac S r s}
      rw [← mkFrac_zero_denom S s, binHAdd_same_denom, zero_add2, Set.image_singleton]
    hadd_zero := fun x ↦ by
      obtain ⟨r, s, rfl⟩ := mkFrac_surjective S x
      change binHAdd S (mkFrac S r s) 0 = {mkFrac S r s}
      rw [← mkFrac_zero_denom S s, binHAdd_same_denom, add2_zero, Set.image_singleton]
    mem_hadd_rev := fun {x y z} hz ↦ by
      obtain ⟨r₁, s₁, rfl⟩ := mkFrac_surjective S x; obtain ⟨r₂, s₂, rfl⟩ := mkFrac_surjective S y
      let d : S := ⟨mul2 (m := m) (n := n) s₁.1 s₂.1, S.mul2_mem s₁.2 s₂.2⟩
      rw [(mkFrac_mul_cancel_right s₂.2 (r := r₁)).symm,
        (mkFrac_mul_cancel s₁.2 (r := r₂) (s := s₂)).symm] at hz ⊢
      change z ∈ binHAdd S _ _ at hz; rw [binHAdd_same_denom] at hz; rcases hz with ⟨u, hu, rfl⟩
      obtain ⟨hrev₁, hrev₂⟩ := mem_add2_rev (m := m) hu
      exact ⟨by change mkFrac S _ d ∈ binHAdd S _ (-_); rw [neg_mkFrac, binHAdd_same_denom]
                exact ⟨_, hrev₁, rfl⟩,
             by change mkFrac S _ d ∈ binHAdd S (-_) _; rw [neg_mkFrac, binHAdd_same_denom]
                exact ⟨_, hrev₂, rfl⟩⟩
    hadd_comm := fun x y ↦ by
      obtain ⟨r₁, s₁, rfl⟩ := mkFrac_surjective S x; obtain ⟨r₂, s₂, rfl⟩ := mkFrac_surjective S y
      change binHAddAux S (r₁, s₁) (r₂, s₂) = binHAddAux S (r₂, s₂) (r₁, s₁)
      simp only [binHAddAux, add2_comm (mul2 r₁ s₂.1)]
      congr 1; funext w; exact congrArg (mkFrac S w) (Subtype.ext (mul2_comm s₁.1 s₂.1))
    mul_assoc := fun a b c ↦ by
      obtain ⟨r₁, s₁, rfl⟩ := mkFrac_surjective S a; obtain ⟨r₂, s₂, rfl⟩ := mkFrac_surjective S b
      obtain ⟨r₃, s₃, rfl⟩ := mkFrac_surjective S c
      exact congrArg₂ (mkFrac S) (mul2_assoc r₁ r₂ r₃) (Subtype.ext (mul2_assoc s₁.1 s₂.1 s₃.1))
    zero_mul := binMul_zero_left S
    mul_zero := fun a ↦ (binMul_comm S a 0).trans (binMul_zero_left S a)
    one_mul := fun a ↦ by
      obtain ⟨r, s, rfl⟩ := mkFrac_surjective S a
      exact congrArg₂ (mkFrac S) (one_mul2 r) (Subtype.ext (one_mul2 s.1))
    mul_one := fun a ↦ by
      obtain ⟨r, s, rfl⟩ := mkFrac_surjective S a
      exact congrArg₂ (mkFrac S) (mul2_one r) (Subtype.ext (mul2_one s.1))
    mul_comm := binMul_comm S
    mul_hadd := binMul_hadd S
    hadd_mul := fun x y z ↦ by
      change (binMul S · z) '' binHAdd S x y = binHAdd S (binMul S x z) (binMul S y z)
      simpa only [binMul_comm S _ z] using binMul_hadd S z x y }

/-- Canonical `m`-ary hyperaddition operation on `HyperringFrac R m n S`. -/
def HyperringFrac.haddN (S : NAryMultSubset R m n)
    (v : Fin m → HyperringFrac R m n S) : Set (HyperringFrac R m n S) :=
  let _ := binCommKrasnerHyperring S; haddList (List.ofFn v)
/-- Canonical `n`-ary multiplication operation on `HyperringFrac R m n S`. -/
def HyperringFrac.mulN (S : NAryMultSubset R m n)
    (v : Fin n → HyperringFrac R m n S) : HyperringFrac R m n S :=
  let _ := binCommKrasnerHyperring S; ∏ i : Fin n, v i
/-- Canonical `m`-ary hyperaddition instance on `HyperringFrac R m n S`. -/
instance instHasNAryHyperAddHyperringFrac (S : NAryMultSubset R m n) :
    HasNAryHyperAdd (HyperringFrac R m n S) m := ⟨HyperringFrac.haddN S⟩
/-- Canonical `n`-ary multiplication instance on `HyperringFrac R m n S`. -/
instance instHasNAryMulHyperringFrac (S : NAryMultSubset R m n) :
    HasNAryMul (HyperringFrac R m n S) n := ⟨HyperringFrac.mulN S⟩
@[instance_reducible]
private def naryInstAux (S : NAryMultSubset R m n) :
    CommKrasnerNAryHyperring (HyperringFrac R m n S) m n :=
  @ofCommKrasnerHyperring (HyperringFrac R m n S) (binCommKrasnerHyperring S) m n
    (CanonicalNAryHypergroup.two_le (H := R) (m := m))
    (KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n))
private lemma haddN_eq_naryInstAux (S : NAryMultSubset R m n) :
    @HasNAryHyperAdd.haddN (HyperringFrac R m n S) m (instHasNAryHyperAddHyperringFrac S) =
      @HasNAryHyperAdd.haddN (HyperringFrac R m n S) m (naryInstAux S).toHasNAryHyperAdd := by
  let _ := binCommKrasnerHyperring S; funext v
  exact (ofCommKrasnerHyperring_haddN (CanonicalNAryHypergroup.two_le (H := R) (m := m))
    (KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)) v).symm
private lemma mulN_eq_naryInstAux (S : NAryMultSubset R m n) :
    @HasNAryMul.mulN (HyperringFrac R m n S) n (instHasNAryMulHyperringFrac S) =
      @HasNAryMul.mulN (HyperringFrac R m n S) n (naryInstAux S).toHasNAryMul := by
  let _ := binCommKrasnerHyperring S; funext v
  exact (ofCommKrasnerHyperring_mulN (CanonicalNAryHypergroup.two_le (H := R) (m := m))
    (KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)) v).symm
private lemma haddN_pair_eq_binHAdd (S : NAryMultSubset R m n) (x y : HyperringFrac R m n S) :
    HasNAryHyperAdd.haddN
        (NAryTuple.pair (CanonicalNAryHypergroup.two_le (H := R) (m := m)) x y 0) =
      binHAdd S x y := by
  let _ := binCommKrasnerHyperring S; have hm := CanonicalNAryHypergroup.two_le (H := R) (m := m)
  change haddList (List.ofFn (NAryTuple.pair hm x y 0)) = binHAdd S x y
  have hcons : List.ofFn (NAryTuple.pair hm x y 0) = x :: y :: List.replicate (m - 2) 0 := by
    apply List.ext_getElem; · simp; omega
    · intro idx _ _; obtain _ | _ | j := idx <;> simp [show 2 ≤ _ + 2 by omega]
  have hrep : ∀ k : ℕ, haddList (List.replicate k (0 : HyperringFrac R m n S)) = {0} := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [List.replicate_succ, Polygroup.haddList_cons, ih]; simp
  rw [hcons, Polygroup.haddList_cons, Polygroup.haddList_cons, hrep]; simp; rfl
private lemma reversible_aux (S : NAryMultSubset R m n) {x : HyperringFrac R m n S}
    {v : Fin m → HyperringFrac R m n S} (i : Fin m) (hx : x ∈ HasNAryHyperAdd.haddN v) :
    v i ∈ HasNAryHyperAdd.haddN (Function.update (fun j ↦ -(v j)) i x) := by
  have hm := CanonicalNAryHypergroup.two_le (H := R) (m := m)
  have hcomm_prop : NAryHyperop.IsComm
      (HasNAryHyperAdd.haddN (H := HyperringFrac R m n S) (m := m)) := by
    rw [haddN_eq_naryInstAux]; exact (naryInstAux S).haddN_comm
  have hcomm := NAryHyperop.isComm_iff.mp hcomm_prop
  let σ : Equiv.Perm (Fin m) := Equiv.swap ⟨0, by omega⟩ i
  rw [← hcomm σ v] at hx; rw [← hcomm σ]; let _ := binCommKrasnerHyperring S
  change x ∈ haddList (List.ofFn (v ∘ σ)) at hx
  change v i ∈ haddList (List.ofFn (Function.update (fun j ↦ -(v j)) i x ∘ σ))
  have hcons1 : List.ofFn (v ∘ σ) =
      v i :: List.ofFn (fun k : Fin (m - 1) ↦ v (σ ⟨k.1 + 1, by omega⟩)) := by
    apply List.ext_getElem; · simp; omega
    · intro idx _ _; cases idx <;> simp [σ]
  have hcons2 : List.ofFn (Function.update (fun j ↦ -(v j)) i x ∘ σ) =
      x :: List.ofFn (fun k : Fin (m - 1) ↦ -(v (σ ⟨k.1 + 1, by omega⟩))) := by
    apply List.ext_getElem; · simp; omega
    · intro idx h1 _; cases idx with
      | zero => simp [σ]
      | succ j =>
        have hne : σ ⟨j + 1, by simpa using h1⟩ ≠ i := fun h ↦ by
          have hv := congrArg Fin.val (σ.injective
            (h.trans (Equiv.swap_apply_left ⟨0, by omega⟩ i).symm))
          simp at hv
        simp [hne]
  rw [hcons1, Polygroup.haddList_cons, mem_haddLeft_iff] at hx; rcases hx with ⟨s, hs, hxs⟩
  rw [hcons2, Polygroup.haddList_cons, mem_haddLeft_iff]
  refine ⟨-s, ?_, (Polygroup.mem_hadd_rev hxs).1⟩
  have hmap : List.ofFn (fun k : Fin (m - 1) ↦ -(v (σ ⟨k.1 + 1, by omega⟩))) =
      (List.ofFn (fun k : Fin (m - 1) ↦ v (σ ⟨k.1 + 1, by omega⟩))).map (- ·) := by
    rw [List.map_ofFn]; rfl
  rw [hmap, ← AddCanonicalHypergroup.image_neg_haddList]; exact ⟨s, hs, rfl⟩
@[instance_reducible]
private def canonHypergroupAux (S : NAryMultSubset R m n) :
    CanonicalNAryHypergroup (HyperringFrac R m n S) m :=
  CanonicalNAryHypergroup.mkOfAxioms (HyperringFrac R m n S) m
    (CanonicalNAryHypergroup.two_le (H := R) (m := m))
    (by rw [haddN_eq_naryInstAux]; exact (naryInstAux S).haddN_nonempty)
    (by rw [haddN_eq_naryInstAux]; exact (naryInstAux S).haddN_assoc)
    (by rw [haddN_eq_naryInstAux]; exact (naryInstAux S).haddN_comm)
    (fun x ↦ by let _ := binCommKrasnerHyperring S
                rw [← NAryTuple.pair_eq_single, haddN_pair_eq_binHAdd S x 0]
                exact Polygroup.hadd_zero x)
    (fun x ↦ by let _ := binCommKrasnerHyperring S; rw [haddN_pair_eq_binHAdd S x (-x)]
                exact Polygroup.zero_mem_hadd_neg x)
    (fun {x y} h ↦ by let _ := binCommKrasnerHyperring S; rw [haddN_pair_eq_binHAdd S x y] at h
                      exact Polygroup.zero_mem_hadd_iff.mp h)
    (fun i hx ↦ reversible_aux S i hx)
private lemma mulN_comm_aux (S : NAryMultSubset R m n) :
    NAryOp.IsComm (HasNAryMul.mulN (R := HyperringFrac R m n S) (n := n)) := by
  rw [mulN_eq_naryInstAux]; exact (naryInstAux S).mulN_comm
/-- Canonical commutative unital Krasner `(m, n)`-hyperring structure on `HyperringFrac R m n S`. -/
instance instCommKrasnerNAryHyperringHyperringFrac (S : NAryMultSubset R m n) :
    CommKrasnerNAryHyperring (HyperringFrac R m n S) m n where
  two_le := CanonicalNAryHypergroup.two_le (H := R) (m := m)
  haddN_nonempty := by exact (canonHypergroupAux S).haddN_nonempty
  haddN_assoc := by exact (canonHypergroupAux S).haddN_assoc
  haddN_comm := by exact (canonHypergroupAux S).haddN_comm
  haddN_reproductive := by exact (canonHypergroupAux S).haddN_reproductive
  haddN_zero := by exact (canonHypergroupAux S).haddN_zero
  zero_mem_haddN_neg := by exact (canonHypergroupAux S).zero_mem_haddN_neg
  eq_neg_of_zero_mem_haddN := by exact (canonHypergroupAux S).eq_neg_of_zero_mem_haddN
  reversible := by exact (canonHypergroupAux S).reversible
  two_le_mul := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)
  mulN_assoc := by rw [mulN_eq_naryInstAux]; exact (naryInstAux S).mulN_assoc
  mulN_haddN := by rw [haddN_eq_naryInstAux, mulN_eq_naryInstAux]; exact (naryInstAux S).mulN_haddN
  mulN_zero := by
    have hn := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)
    refine NAryOp.IsComm.isZero_of_zero_slot (mulN_comm_aux S) (by omega) fun a ↦ ?_
    let _ := binCommKrasnerHyperring S; let i₀ : Fin n := ⟨0, by omega⟩
    change (∏ k : Fin n, Function.update a i₀ 0 k) = 0
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self, zero_mul]
  mulN_one := by
    have hn := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)
    refine NAryOp.IsComm.isScalarId_of_zero_slot (mulN_comm_aux S) (by omega) fun x ↦ ?_
    let _ := binCommKrasnerHyperring S; let i₀ : Fin n := ⟨0, by omega⟩
    change (∏ k : Fin n, Function.update (fun _ ↦ (1 : HyperringFrac R m n S)) i₀ x k) = x
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self,
      Finset.prod_eq_one fun k hk ↦ Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _, mul_one]
  mulN_comm := by exact mulN_comm_aux S

private lemma binFinsetProd_mkFrac {ι : Type*} (S : NAryMultSubset R m n) (t : Finset ι)
    (r : ι → R) (s : ι → S) :
    @Finset.prod ι (HyperringFrac R m n S) (binCommKrasnerHyperring S).toCommMonoid t
        (fun i ↦ mkFrac S (r i) (s i)) =
      mkFrac S (∏ i ∈ t, BinarySlice.mk (m := m) (n := n) (r i)).val
        ⟨(∏ i ∈ t, BinarySlice.mk (m := m) (n := n) (s i).1).val,
          S.finset_prod_mem t fun i _ ↦ (s i).2⟩ := by
  let _ := binCommKrasnerHyperring S; classical
  induction t using Finset.induction_on with
  | empty => simp [one_eq_mkFrac]
  | insert a u ha ih =>
    rw [Finset.prod_insert ha, ih]; change binMulAux S (r a, s a) _ = _
    simp only [binMulAux, Finset.prod_insert ha, BinarySlice.val_mul]
private lemma binHaddList_same_denom (S : NAryMultSubset R m n) (d : S) (l : List R) :
    @haddList (HyperringFrac R m n S) (binCommKrasnerHyperring S).toHyperAdd _
        (l.map fun a ↦ mkFrac S a d) =
      (fun w ↦ mkFrac S w d) ''
        (BinarySlice.val '' haddList (l.map fun a ↦ BinarySlice.mk (m := m) (n := n) a)) := by
  let _ := binCommKrasnerHyperring S
  induction l with
  | nil => simp [mkFrac_zero_denom S d]
  | cons a xs ih =>
    rw [List.map_cons, List.map_cons, Polygroup.haddList_cons, Polygroup.haddList_cons]
    ext z; simp only [mem_haddLeft_iff, Set.mem_image, BinarySlice.mem_hadd_iff]
    constructor
    · rintro ⟨y, hy, hzy⟩; rw [ih] at hy; rcases hy with ⟨_, ⟨b', hb', rfl⟩, rfl⟩
      change z ∈ binHAdd S (mkFrac S a d) (mkFrac S b'.val d) at hzy
      rw [binHAdd_same_denom] at hzy; rcases hzy with ⟨w, hw, rfl⟩
      exact ⟨w, ⟨⟨w⟩, ⟨b', hb', hw⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w', ⟨b', hb', hwb⟩, rfl⟩, rfl⟩
      refine ⟨mkFrac S b'.val d, by rw [ih]; exact ⟨b'.val, ⟨b', hb', rfl⟩, rfl⟩, ?_⟩
      change mkFrac S w'.val d ∈ binHAdd S (mkFrac S a d) (mkFrac S b'.val d)
      rw [binHAdd_same_denom]; exact ⟨w'.val, hwb, rfl⟩

/-- Evaluation of `m`-ary hyperaddition `haddN` on fractions `mkFrac` for all `m, n ≥ 2`. -/
theorem haddN_mkFrac (S : NAryMultSubset R m n) (r : Fin m → R) (s : Fin m → S) :
    HasNAryHyperAdd.haddN (fun i : Fin m ↦ mkFrac S (r i) (s i)) =
      (fun w ↦ mkFrac S w
        ⟨(∏ j : Fin m, BinarySlice.mk (m := m) (n := n) (s j).1).val,
          S.finset_prod_mem Finset.univ fun j _ ↦ (s j).2⟩) ''
        HasNAryHyperAdd.haddN (fun i : Fin m ↦
          mul2 (m := m) (n := n) (r i)
            (∏ j ∈ Finset.univ.erase i, BinarySlice.mk (m := m) (n := n) (s j).1).val) := by
  let d : S := ⟨(∏ j : Fin m, BinarySlice.mk (m := m) (n := n) (s j).1).val,
    S.finset_prod_mem Finset.univ fun j _ ↦ (s j).2⟩
  let u : Fin m → R := fun i ↦ mul2 (m := m) (n := n) (r i)
    (∏ j ∈ Finset.univ.erase i, BinarySlice.mk (m := m) (n := n) (s j).1).val
  have hfrac : (fun i : Fin m ↦ mkFrac S (r i) (s i)) = fun i ↦ mkFrac S (u i) d := funext fun i ↦
    (mkFrac_mul_cancel_right (S := S) (r := r i) (s := s i)
      (S.finset_prod_mem (Finset.univ.erase i) fun j _ ↦ (s j).2)).symm.trans
      (congrArg (mkFrac S (u i)) (Subtype.ext (congrArg BinarySlice.val
        (Finset.mul_prod_erase Finset.univ
          (fun j : Fin m ↦ BinarySlice.mk (m := m) (n := n) (s j).1) (Finset.mem_univ i)))))
  change @haddList (HyperringFrac R m n S) (binCommKrasnerHyperring S).toHyperAdd _
    (List.ofFn fun i : Fin m ↦ mkFrac S (r i) (s i)) = _
  rw [hfrac, haddN_eq_haddList (m := m) (n := n)]
  have hmap₁ : List.ofFn (fun i : Fin m ↦ mkFrac S (u i) d) =
      (List.ofFn u).map (fun a ↦ mkFrac S a d) := by rw [List.map_ofFn]; rfl
  have hmap₂ : List.ofFn (fun i : Fin m ↦ BinarySlice.mk (m := m) (n := n) (u i)) =
      (List.ofFn u).map (fun a ↦ BinarySlice.mk (m := m) (n := n) a) := by rw [List.map_ofFn]; rfl
  rw [hmap₁, hmap₂]; exact binHaddList_same_denom S d (List.ofFn u)
/-- Evaluation of `n`-ary multiplication `mulN` on fractions `mkFrac`. -/
theorem mulN_mkFrac (S : NAryMultSubset R m n) (r : Fin n → R) (s : Fin n → S) :
    HasNAryMul.mulN (fun i : Fin n ↦ mkFrac S (r i) (s i)) =
      mkFrac S (HasNAryMul.mulN r)
        ⟨HasNAryMul.mulN (fun i ↦ (s i).1), S.mulN_mem fun i ↦ (s i).2⟩ := by
  change @Finset.prod (Fin n) (HyperringFrac R m n S) (binCommKrasnerHyperring S).toCommMonoid
    Finset.univ (fun i ↦ mkFrac S (r i) (s i)) = _
  rw [binFinsetProd_mkFrac]
  exact congrArg₂ (mkFrac S) (mulN_eq_finset_prod (m := m) (n := n) r).symm
    (Subtype.ext (mulN_eq_finset_prod (m := m) (n := n) (fun i ↦ (s i).1)).symm)
/-- Evaluation of binary slice hyperaddition `add2` on fractions `mkFrac`. -/
theorem add2_mkFrac (S : NAryMultSubset R m n) (r₁ r₂ : R) (s₁ s₂ : S) :
    add2 (m := m) (mkFrac S r₁ s₁) (mkFrac S r₂ s₂) =
      (fun w ↦ mkFrac S w ⟨mul2 (m := m) (n := n) s₁.1 s₂.1, S.mul2_mem s₁.2 s₂.2⟩) ''
        add2 (m := m) (mul2 (m := m) (n := n) r₁ s₂.1) (mul2 (m := m) (n := n) r₂ s₁.1) := by
  rw [add2_def, haddN_pair_eq_binHAdd]; rfl
/-- Evaluation of binary slice multiplication `mul2` on fractions `mkFrac`. -/
theorem mul2_mkFrac (S : NAryMultSubset R m n) (r₁ r₂ : R) (s₁ s₂ : S) :
    mul2 (m := m) (n := n) (mkFrac S r₁ s₁) (mkFrac S r₂ s₂) =
      mkFrac S (mul2 (m := m) (n := n) r₁ r₂)
        ⟨mul2 (m := m) (n := n) s₁.1 s₂.1, S.mul2_mem s₁.2 s₂.2⟩ := by
  have hn := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)
  have hpair : NAryTuple.pair hn (mkFrac S r₁ s₁) (mkFrac S r₂ s₂) 1 =
      fun i : Fin n ↦ mkFrac S (NAryTuple.pair hn r₁ r₂ 1 i)
        (NAryTuple.pair hn s₁ s₂ ⟨1, S.one_mem⟩ i) := by
    funext ⟨k, hk⟩; obtain _ | _ | k := k <;> simp [one_eq_mkFrac, show 2 ≤ _ + 2 by omega]
  rw [mul2_def, hpair, mulN_mkFrac]; refine congrArg₂ (mkFrac S) (mul2_def r₁ r₂).symm ?_
  apply Subtype.ext; dsimp only; rw [mul2_def]; congr 1
  funext ⟨k, hk⟩; obtain _ | _ | k := k <;> simp [show 2 ≤ _ + 2 by omega]
/-- Evaluation of finite products in `BinarySlice (HyperringFrac R m n S) m n`. -/
theorem finset_prod_mkFrac {ι : Type*} (S : NAryMultSubset R m n) (t : Finset ι)
    (r : ι → R) (s : ι → S) :
    (∏ i ∈ t, BinarySlice.mk (m := m) (n := n) (mkFrac S (r i) (s i))).val =
      mkFrac S (∏ i ∈ t, BinarySlice.mk (m := m) (n := n) (r i)).val
        ⟨(∏ i ∈ t, BinarySlice.mk (m := m) (n := n) (s i).1).val,
          S.finset_prod_mem t fun i _ ↦ (s i).2⟩ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [one_eq_mkFrac]
  | insert a u ha ih =>
    rw [Finset.prod_insert ha, BinarySlice.val_mul, BinarySlice.val_mk, ih, mul2_mkFrac]
    exact congrArg₂ (mkFrac S) (by simp [Finset.prod_insert ha])
      (Subtype.ext (by simp [Finset.prod_insert ha]))
/-- Evaluation of powers in `BinarySlice (HyperringFrac R m n S) m n`. -/
theorem pow_mkFrac (S : NAryMultSubset R m n) (r : R) (s : S) (k : ℕ) :
    ((BinarySlice.mk (m := m) (n := n) (mkFrac S r s)) ^ k).val =
      mkFrac S ((BinarySlice.mk (m := m) (n := n) r) ^ k).val
        ⟨((BinarySlice.mk (m := m) (n := n) s.1) ^ k).val, S.pow_mem s.2 k⟩ := by
  induction k with
  | zero => simp [one_eq_mkFrac]
  | succ k ih => rw [pow_succ, BinarySlice.val_mul, BinarySlice.val_mk, ih, mul2_mkFrac]; rfl
/-- Right-padded `mulN` formula for `m`-ary hyperaddition on `S⁻¹R` when `m ≤ n`. -/
theorem haddN_mkFrac_of_le (S : NAryMultSubset R m n) (hmn : m ≤ n)
    (r : Fin m → R) (s : Fin m → S) :
    HasNAryHyperAdd.haddN (fun i : Fin m ↦ mkFrac S (r i) (s i)) =
      (fun w ↦ mkFrac S w ⟨HasNAryMul.mulN (NAryTuple.padConst hmn 1 (fun j : Fin m ↦ (s j).1)),
        S.mulN_padConst_mem hmn fun j ↦ (s j).2⟩) ''
        HasNAryHyperAdd.haddN (fun i : Fin m ↦ HasNAryMul.mulN
          (NAryTuple.padConst hmn 1 (Function.update (fun j : Fin m ↦ (s j).1) i (r i)))) := by
  rw [haddN_mkFrac, show (⟨(∏ j : Fin m, BinarySlice.mk (m := m) (n := n) (s j).1).val,
      S.finset_prod_mem Finset.univ fun j _ ↦ (s j).2⟩ : S) =
    ⟨HasNAryMul.mulN (NAryTuple.padConst hmn 1 (fun j : Fin m ↦ (s j).1)),
      S.mulN_padConst_mem hmn fun j ↦ (s j).2⟩ from
    Subtype.ext (mulN_padConst_eq_finset_prod (m := m) (n := n) hmn (fun j ↦ (s j).1)).symm]
  congr 1; congr 1; funext i; rw [mulN_padConst_eq_finset_prod (m := m) (n := n) hmn]
  have herase := (Finset.mul_prod_erase Finset.univ (fun j : Fin m ↦ BinarySlice.mk (m := m)
    (n := n) (Function.update (fun k : Fin m ↦ (s k).1) i (r i) j)) (Finset.mem_univ i)).symm
  have hprod_eq : (∏ j ∈ Finset.univ.erase i, BinarySlice.mk (m := m) (n := n)
      (Function.update (fun k : Fin m ↦ (s k).1) i (r i) j)) =
      ∏ j ∈ Finset.univ.erase i, BinarySlice.mk (m := m) (n := n) (s j).1 :=
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [Function.update_self, hprod_eq] at herase; exact (congrArg BinarySlice.val herase).symm

/-! ### Fundamental Fraction Identities -/

/-- For every `s ∈ S`, `0 / 1 = 0 / s = 0` in `HyperringFrac R m n S`. -/
theorem lemma_11_part1 (S : NAryMultSubset R m n) (s : S) :
    mkFrac S 0 ⟨1, S.one_mem⟩ = mkFrac S 0 s ∧ mkFrac S 0 s = 0 :=
  ⟨(zero_eq_mkFrac S).symm.trans (mkFrac_zero_denom S s).symm, mkFrac_zero_denom S s⟩
/-- Characterization `r / s = 0 ↔ ∃ t ∈ S, mulN (t, r, 1, …, 1) = 0`. -/
theorem lemma_11_part2 {S : NAryMultSubset R m n} {r : R} {s : S} :
    mkFrac S r s = 0 ↔ ∃ t ∈ S,
      HasNAryMul.mulN (NAryTuple.pair
        (KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)) t r 1) = 0 := by
  rw [zero_eq_mkFrac, mkFrac_eq_iff_mul2]; refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  rw [mul2_one, zero_mul2, mul2_zero, mul2_def]
/-- For every `s ∈ S`, `s / s = 1 / 1 = 1` in `HyperringFrac R m n S`. -/
theorem lemma_11_part3 (S : NAryMultSubset R m n) (s : S) :
    mkFrac S s.1 s = mkFrac S 1 ⟨1, S.one_mem⟩ ∧ mkFrac S 1 ⟨1, S.one_mem⟩ = 1 :=
  ⟨by simpa only [mul2_one] using mkFrac_mul_cancel (S := S) (r := 1) (s := ⟨1, S.one_mem⟩) s.2,
   (one_eq_mkFrac S).symm⟩
/-- Power cancellation `(r ⊙ s^(m-1)) / (s' ⊙ s^(m-1)) = g(r, 1^{(n-1)}) / g(s', 1^{(n-1)})`. -/
theorem lemma_11_part4 (S : NAryMultSubset R m n) (r : R) (s s' : S) :
    mkFrac S (mul2 (m := m) (n := n) r ((BinarySlice.mk (m := m) (n := n) s.1) ^ (m - 1)).val)
        ⟨mul2 (m := m) (n := n) s'.1 ((BinarySlice.mk (m := m) (n := n) s.1) ^ (m - 1)).val,
          S.mul2_mem s'.2 (S.pow_mem s.2 (m - 1))⟩ =
      mkFrac S (HasNAryMul.mulN (NAryTuple.single
          (KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)) r 1))
        ⟨HasNAryMul.mulN (NAryTuple.single
          (KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)) s'.1 1),
          by rw [KrasnerNAryHyperring.mulN_single_one]; exact s'.2⟩ := by
  rw [mkFrac_mul_cancel_right (S.pow_mem s.2 (m - 1))]
  exact congrArg₂ (mkFrac S) (KrasnerNAryHyperring.mulN_single_one r).symm
    (Subtype.ext (KrasnerNAryHyperring.mulN_single_one s'.1).symm)
private lemma mulN_padConst_single_eq (hmn : m ≤ n) (x y : R) :
    HasNAryMul.mulN (NAryTuple.padConst hmn 1
        (NAryTuple.single (CanonicalNAryHypergroup.two_le (H := R) (m := m)) x y)) =
      mul2 (m := m) (n := n) x ((BinarySlice.mk (m := m) (n := n) y) ^ (m - 1)).val := by
  have hm := CanonicalNAryHypergroup.two_le (H := R) (m := m)
  let i₀ : Fin m := ⟨0, by omega⟩
  rw [mulN_padConst_eq_finset_prod (m := m) (n := n) hmn,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), NAryTuple.single_zero]
  have hrest : (∏ j ∈ Finset.univ.erase i₀,
      BinarySlice.mk (m := m) (n := n) (NAryTuple.single hm x y j)) =
      (BinarySlice.mk (m := m) (n := n) y) ^ (m - 1) := by
    rw [Finset.prod_congr rfl fun j hj ↦ by
      rw [NAryTuple.single_of_ne_zero hm x y (fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0))],
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      Fintype.card_fin]
  rw [hrest, BinarySlice.val_mul, BinarySlice.val_mk]
/-- Right-padded `m ≤ n` form of power cancellation. -/
theorem lemma_11_part4_of_le (S : NAryMultSubset R m n) (hmn : m ≤ n) (r : R) (s s' : S) :
    mkFrac S (HasNAryMul.mulN (NAryTuple.padConst hmn 1
          (NAryTuple.single (CanonicalNAryHypergroup.two_le (H := R) (m := m)) r s.1)))
        ⟨HasNAryMul.mulN (NAryTuple.padConst hmn 1
          (NAryTuple.single (CanonicalNAryHypergroup.two_le (H := R) (m := m)) s'.1 s.1)),
          S.mulN_padConst_mem hmn fun i ↦ by
            by_cases h0 : i.1 = 0
            · rw [show i = ⟨0, by have := CanonicalNAryHypergroup.two_le (H := R) (m := m); omega⟩
                from Fin.ext h0, NAryTuple.single_zero]; exact s'.2
            · rw [NAryTuple.single_of_ne_zero _ _ _ h0]; exact s.2⟩ =
      mkFrac S (HasNAryMul.mulN (NAryTuple.single
          (KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)) r 1))
        ⟨HasNAryMul.mulN (NAryTuple.single
          (KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)) s'.1 1),
          by rw [KrasnerNAryHyperring.mulN_single_one]; exact s'.2⟩ :=
  (congrArg₂ (mkFrac S) (mulN_padConst_single_eq hmn r s.1)
    (Subtype.ext (mulN_padConst_single_eq hmn s'.1 s.1))).trans (lemma_11_part4 S r s s')

/-! ### Natural Localization Map and Homomorphism -/

/-- The natural localization map `φ : R → S⁻¹R` sending `r` to `r / 1`. -/
def naturalMap (S : NAryMultSubset R m n) (r : R) : HyperringFrac R m n S :=
  mkFrac S r ⟨1, S.one_mem⟩
/-- Evaluation of `naturalMap S` on `r : R`. -/
theorem naturalMap_apply (S : NAryMultSubset R m n) (r : R) :
    naturalMap S r = mkFrac S r ⟨1, S.one_mem⟩ := by rfl
/-- The natural map `φ : R → S⁻¹R` bundled as a strong homomorphism of Krasner
`(m, n)`-hyperrings. -/
def naturalMapHom (S : NAryMultSubset R m n) :
    NAryHyperringHom R (HyperringFrac R m n S) m n where
  toFun := naturalMap S
  map_haddN' x := by
    simp only [Function.comp_def, naturalMap_apply]; rw [haddN_mkFrac]
    have hdenom : (⟨(∏ _j : Fin m, BinarySlice.mk (m := m) (n := n) (1 : R)).val,
        S.finset_prod_mem Finset.univ fun _ _ ↦ S.one_mem⟩ : S) = ⟨1, S.one_mem⟩ := by
      apply Subtype.ext; change (∏ _j : Fin m, (1 : BinarySlice R m n)).val = 1
      rw [Finset.prod_const_one, BinarySlice.val_one]
    rw [hdenom]; congr 1; congr 1; funext i
    change x i = mul2 (m := m) (n := n) (x i)
      (∏ _j ∈ Finset.univ.erase i, (1 : BinarySlice R m n)).val
    rw [Finset.prod_const_one, BinarySlice.val_one, mul2_one]
  map_mulN' x := by
    simp only [Function.comp_def, naturalMap_apply]
    rw [mulN_mkFrac]; congr 1; exact Subtype.ext KrasnerNAryHyperring.mulN_const_one.symm
/-- Evaluation of `naturalMapHom S` on `r : R`. -/
@[simp] lemma naturalMapHom_apply (S : NAryMultSubset R m n) (r : R) :
    naturalMapHom S r = mkFrac S r ⟨1, S.one_mem⟩ := by rfl
/-- Preservation of `0` by `naturalMapHom S`. -/
@[simp high] lemma naturalMapHom_zero (S : NAryMultSubset R m n) :
    naturalMapHom S 0 = 0 := (zero_eq_mkFrac S).symm
/-- Preservation of `1` by `naturalMapHom S`. -/
@[simp high] lemma naturalMapHom_one (S : NAryMultSubset R m n) :
    naturalMapHom S 1 = 1 := (one_eq_mkFrac S).symm
end LocalizationTheory
end Papers.arxiv_2205_15070
end
