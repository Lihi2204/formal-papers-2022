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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Coprime.Basic
public import Papers.arxiv_2205_09212.DigitalRoot

import Mathlib.Tactic

/-!
# Acuña's Theorem and the Macro Primal Ring

This module formalizes Sections 8–10 of Paul Marrero and Eduardo J. Acuña T.,
*Primal Conjecture in Matrix $E_\phi^9$* (`main.tex`,
`arXiv:2205.09212v2`), covering Acuña's congruence theorem (Section 8) and the group Macro
Primal $\zeta_\phi$ together with its commutative ring structure, explicit ring isomorphism with
$\mathbb{Z}/9\mathbb{Z}$, and cardinality (Sections 9–10). The Section 12 arithmetic tables
(addition, subtraction, modular division, multiplication, and powers) are formalized in
`Papers.arxiv_2205_09212.Tables`.

## Main declarations

- `Papers.arxiv_2205_09212.acuna_add`, `Papers.arxiv_2205_09212.acuna_sub`,
  `Papers.arxiv_2205_09212.acuna_mul`, `Papers.arxiv_2205_09212.acuna_div_of_coprime`,
  `Papers.arxiv_2205_09212.acuna_div_counterexample`: Acuña's theorem on modular congruence of
  operations between representatives of primal classes, together with class-closure forms
  `add_mem_primalClass_add`, `sub_mem_primalClass_sub`, and `mul_mem_primalClass_mul`.
- `Papers.arxiv_2205_09212.macroPrimalSet`,
  `Papers.arxiv_2205_09212.macroPrimalSet_eq_image_primalNumbers`,
  `Papers.arxiv_2205_09212.MacroPrimal`: the nine-element collection $\zeta_\phi$ of primal
  congruence classes modulo $9$, equipped with `MacroPrimal.ofInt`, `MacroPrimal.rep`, algebraic
  operations, and `MacroPrimal.instCommRing`.
- `Papers.arxiv_2205_09212.macroPrimal_add_assoc`,
  `Papers.arxiv_2205_09212.macroPrimal_zero_eq_nine`,
  `Papers.arxiv_2205_09212.macroPrimal_zero_eq_neg_nine`,
  `Papers.arxiv_2205_09212.macroPrimal_add_nine`,
  `Papers.arxiv_2205_09212.macroPrimal_add_neg_nine`,
  `Papers.arxiv_2205_09212.macroPrimal_add_neg_ofInt`,
  `Papers.arxiv_2205_09212.macroPrimal_add_right_cancel`: group and ring laws in `MacroPrimal`.
- `Papers.arxiv_2205_09212.macroPrimalRingEquivZMod`,
  `Papers.arxiv_2205_09212.fintypeCard_macroPrimal`,
  `Papers.arxiv_2205_09212.natCard_macroPrimal`: explicit ring isomorphism
  `MacroPrimal ≃+* ZMod 9` and cardinality proofs.

## Source correspondence

- Section 8 (, lines 364–416): `acuna_add`, `acuna_sub`, `acuna_mul`,
  `add_mem_primalClass_add`, `sub_mem_primalClass_sub`, `mul_mem_primalClass_mul`,
  `acuna_div_of_coprime`, `acuna_div_counterexample`.
- Sections 9–10 (lines 418–626): `macroPrimalSet`, `macroPrimalSet_eq_image_primalNumbers`,
  `MacroPrimal`, `MacroPrimal.instCommRing`, `macroPrimal_add_assoc`,
  `macroPrimal_ofInt_zero_eq_nine`, `macroPrimal_zero_eq_nine`, `macroPrimal_zero_eq_neg_nine`,
  `macroPrimal_add_nine`, `macroPrimal_add_neg_nine`, `macroPrimal_add_neg_ofInt`,
  `macroPrimal_add_right_cancel`, `macroPrimalRingEquivZMod`, `fintypeCard_macroPrimal`,
  `natCard_macroPrimal`.
- Section 12 arithmetic tables are split into `Papers.arxiv_2205_09212.Tables`.

## Formalization notes

- Section 8.1 (line 369 of `arXiv:2205.09212v2`) includes unrestricted division `/` among the
  operations satisfying Acuña's congruence theorem. When the divisor is divisible by $3$,
  integer division does not preserve congruence modulo $9$, as shown by
  `acuna_div_counterexample` ($12, 3 \in \Phi^3$ with $12 / 3 = 4 \not\equiv 1 = 3 / 3 \pmod 9$).
  The repaired statement under `IsCoprime b 9` is proved in `acuna_div_of_coprime`.
-/

public section

namespace Papers.arxiv_2205_09212

/-! ### Acuña's Theorem -/

/-- **Acuña's Theorem (addition)**: sums of representatives of two primal classes are congruent
modulo $9$ regardless of sign. -/
theorem acuna_add {a b va vb za zb : ℤ} (hva : va ∈ primalClass a) (hza : za ∈ primalClass a)
    (hvb : vb ∈ primalClass b) (hzb : zb ∈ primalClass b) : za + zb ≡ va + vb [ZMOD 9] := by
  rw [mem_primalClass_iff] at hva hza hvb hzb
  exact (hza.symm.trans hva).add (hzb.symm.trans hvb)

/-- **Acuña's Theorem (subtraction)**: differences of representatives of two primal classes are
congruent modulo $9$ regardless of sign. -/
theorem acuna_sub {a b va vb za zb : ℤ} (hva : va ∈ primalClass a) (hza : za ∈ primalClass a)
    (hvb : vb ∈ primalClass b) (hzb : zb ∈ primalClass b) : za - zb ≡ va - vb [ZMOD 9] := by
  rw [mem_primalClass_iff] at hva hza hvb hzb
  exact (hza.symm.trans hva).sub (hzb.symm.trans hvb)

/-- **Acuña's Theorem (multiplication)**: products of representatives of two primal classes are
congruent modulo $9$ regardless of sign. -/
theorem acuna_mul {a b va vb za zb : ℤ} (hva : va ∈ primalClass a) (hza : za ∈ primalClass a)
    (hvb : vb ∈ primalClass b) (hzb : zb ∈ primalClass b) : za * zb ≡ va * vb [ZMOD 9] := by
  rw [mem_primalClass_iff] at hva hza hvb hzb
  exact (hza.symm.trans hva).mul (hzb.symm.trans hvb)

/-- Class closure for addition: adding elements of $\Phi^a$ and $\Phi^b$ yields an element of
$\Phi^{a + b}$. -/
theorem add_mem_primalClass_add {a b va vb : ℤ} (hva : va ∈ primalClass a)
    (hvb : vb ∈ primalClass b) : va + vb ∈ primalClass (a + b) := by
  rw [mem_primalClass_iff] at hva hvb ⊢; exact hva.add hvb

/-- Class closure for subtraction: subtracting an element of $\Phi^b$ from an element of $\Phi^a$
yields an element of $\Phi^{a - b}$. -/
theorem sub_mem_primalClass_sub {a b va vb : ℤ} (hva : va ∈ primalClass a)
    (hvb : vb ∈ primalClass b) : va - vb ∈ primalClass (a - b) := by
  rw [mem_primalClass_iff] at hva hvb ⊢; exact hva.sub hvb

/-- Class closure for multiplication: multiplying elements of $\Phi^a$ and $\Phi^b$ yields an
element of $\Phi^{a \cdot b}$. -/
theorem mul_mem_primalClass_mul {a b va vb : ℤ} (hva : va ∈ primalClass a)
    (hvb : vb ∈ primalClass b) : va * vb ∈ primalClass (a * b) := by
  rw [mem_primalClass_iff] at hva hvb ⊢; exact hva.mul hvb

/-- **Acuña's Theorem (coprime division)**: when the divisor class representative `b` is coprime
to $9$, exact quotients of representatives from $\Phi^a$ by $\Phi^b$ remain congruent modulo $9$. -/
theorem acuna_div_of_coprime {a b va vb za zb qa qz : ℤ} (hcop : IsCoprime b 9)
    (hva : va ∈ primalClass a) (hza : za ∈ primalClass a)
    (hvb : vb ∈ primalClass b) (hzb : zb ∈ primalClass b)
    (hqa : vb * qa = va) (hqz : zb * qz = za) : qz ≡ qa [ZMOD 9] := by
  rw [mem_primalClass_iff] at hva hza hvb hzb
  have hcongr : b * qz ≡ b * qa [ZMOD 9] := by
    calc b * qz ≡ zb * qz [ZMOD 9] := hzb.mul_right qz
      _ = za := hqz
      _ ≡ a [ZMOD 9] := hza.symm
      _ ≡ va [ZMOD 9] := hva
      _ = vb * qa := hqa.symm
      _ ≡ b * qa [ZMOD 9] := hvb.symm.mul_right qa
  have hz : ((b : ZMod 9) * (qz : ZMod 9)) = (b : ZMod 9) * (qa : ZMod 9) := by
    exact_mod_cast (ZMod.intCast_eq_intCast_iff (b * qz) (b * qa) 9).mpr hcongr
  have hu : IsUnit (b : ZMod 9) := (ZMod.isUnit_intCast_iff_isCoprime b 9).mpr hcop.symm
  exact (ZMod.intCast_eq_intCast_iff qz qa 9).mp (hu.mul_left_cancel hz)

/-- Counterexample showing that Acuña's congruence fails for unrestricted integer division when the
divisor is divisible by $3$: $12, 3 \in \Phi^3$ with $3 \mid 12$ and $3 \mid 3$, yet
$12 / 3 = 4 \not\equiv 1 = 3 / 3 \pmod 9$. -/
theorem acuna_div_counterexample :
    (12 : ℤ) ≡ 3 [ZMOD 9] ∧ (3 : ℤ) ≡ 3 [ZMOD 9] ∧ (3 : ℤ) ∣ 12 ∧ (3 : ℤ) ∣ 3 ∧
      ¬((12 / 3 : ℤ) ≡ 3 / 3 [ZMOD 9]) :=
  ⟨by decide, by decide, ⟨4, by norm_num⟩, ⟨1, by norm_num⟩, by decide⟩

/-! ### Group Macro Primal and commutative ring structure -/

/-- The macro primal set $\zeta_\phi = \{\Phi^z \mid z \in \mathbb{Z}\}$ of all primal
congruence classes modulo $9$. -/
@[expose] def macroPrimalSet : Set (Set ℤ) := Set.range primalClass

theorem macroPrimalSet_def : macroPrimalSet = Set.range primalClass := by rfl

/-- The macro primal set $\zeta_\phi$ coincides with the image of `primalNumbers` under
`primalClass`. -/
theorem macroPrimalSet_eq_image_primalNumbers :
    macroPrimalSet = primalClass '' primalNumbers := by
  ext s
  simp only [macroPrimalSet_def, Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨novemDigitalRoot z, ?_, ?_⟩
    · rw [mem_primalNumbers_iff]
      have h := novemDigitalRoot_mem_Icc z
      omega
    · rw [primalClass_eq_iff]
      exact novemDigitalRoot_modEq_nine z
  · rintro ⟨d, _, rfl⟩
    exact ⟨d, rfl⟩

/-- The type $\zeta_\phi$ of primal congruence classes modulo $9$. -/
@[expose] def MacroPrimal : Type := {s : Set ℤ // s ∈ macroPrimalSet}

theorem macroPrimal_def : MacroPrimal = {s : Set ℤ // s ∈ macroPrimalSet} := by rfl

namespace MacroPrimal

/-- The underlying set of integers of an element of `MacroPrimal`. -/
def carrier (x : MacroPrimal) : Set ℤ := x.1

theorem carrier_def (x : MacroPrimal) : x.carrier = x.1 := by rfl

/-- Every element of `MacroPrimal` is the primal class of some integer representative. -/
theorem exists_rep (x : MacroPrimal) : ∃ z : ℤ, x.carrier = primalClass z := by
  obtain ⟨z, hz⟩ := x.2
  exact ⟨z, hz.symm⟩

/-- Extensionality for `MacroPrimal`: elements with equal underlying sets are equal. -/
@[ext]
theorem ext {x y : MacroPrimal} (h : x.carrier = y.carrier) : x = y := by
  exact Subtype.ext h

/-- The primal class $\Phi^z$ as an element of `MacroPrimal`. -/
def ofInt (z : ℤ) : MacroPrimal := ⟨primalClass z, ⟨z, rfl⟩⟩

theorem ofInt_def (z : ℤ) : ofInt z = ⟨primalClass z, ⟨z, rfl⟩⟩ := by rfl

@[simp]
theorem carrier_ofInt (z : ℤ) : (ofInt z).carrier = primalClass z := by rfl

@[simp, grind =]
theorem ofInt_eq_iff (a b : ℤ) : ofInt a = ofInt b ↔ a ≡ b [ZMOD 9] := by
  constructor
  · intro h
    exact (primalClass_eq_iff a b).mp (congrArg carrier h)
  · intro h
    exact ext ((primalClass_eq_iff a b).mpr h)

/-- The canonical map `ℤ → MacroPrimal` is surjective. -/
theorem ofInt_surjective : Function.Surjective ofInt := by
  intro x
  obtain ⟨z, hz⟩ := x.exists_rep
  exact ⟨z, ext hz.symm⟩

/-- Chosen integer representative of a primal class in `MacroPrimal`. -/
noncomputable def rep (x : MacroPrimal) : ℤ := x.exists_rep.choose

theorem rep_def (x : MacroPrimal) : x.rep = x.exists_rep.choose := by rfl

/-- The primal class of `x.rep` equals `x.carrier`. -/
theorem carrier_rep (x : MacroPrimal) : primalClass x.rep = x.carrier := by
  exact x.exists_rep.choose_spec.symm

@[simp]
theorem ofInt_rep (x : MacroPrimal) : ofInt x.rep = x := by
  exact ext x.carrier_rep

/-- Any chosen representative of `ofInt z` is congruent to `z` modulo $9$. -/
theorem rep_ofInt_modEq (z : ℤ) : (ofInt z).rep ≡ z [ZMOD 9] := by
  exact (ofInt_eq_iff (ofInt z).rep z).mp (ofInt_rep (ofInt z))

/-- Zero element $\Phi^0 = \Phi^9$ of `MacroPrimal`. -/
instance instZero : Zero MacroPrimal := ⟨ofInt 0⟩

/-- Multiplicative identity $\Phi^1$ of `MacroPrimal`. -/
instance instOne : One MacroPrimal := ⟨ofInt 1⟩

/-- Addition on `MacroPrimal` via integer representatives modulo $9$. -/
noncomputable instance instAdd : Add MacroPrimal := ⟨fun x y ↦ ofInt (x.rep + y.rep)⟩

/-- Additive negation on `MacroPrimal` via integer representatives modulo $9$. -/
noncomputable instance instNeg : Neg MacroPrimal := ⟨fun x ↦ ofInt (-x.rep)⟩

/-- Subtraction on `MacroPrimal` via integer representatives modulo $9$. -/
noncomputable instance instSub : Sub MacroPrimal := ⟨fun x y ↦ ofInt (x.rep - y.rep)⟩

/-- Multiplication on `MacroPrimal` via integer representatives modulo $9$. -/
noncomputable instance instMul : Mul MacroPrimal := ⟨fun x y ↦ ofInt (x.rep * y.rep)⟩

/-- Natural-number scalar multiplication on `MacroPrimal`. -/
noncomputable instance instNSMul : SMul ℕ MacroPrimal := ⟨fun n x ↦ ofInt ((n : ℤ) * x.rep)⟩

/-- Integer scalar multiplication on `MacroPrimal`. -/
noncomputable instance instZSMul : SMul ℤ MacroPrimal := ⟨fun k x ↦ ofInt (k * x.rep)⟩

/-- Natural-number power operation on `MacroPrimal`. -/
noncomputable instance instNPow : Pow MacroPrimal ℕ := ⟨fun x n ↦ ofInt (x.rep ^ n)⟩

/-- Natural-number cast into `MacroPrimal`. -/
instance instNatCast : NatCast MacroPrimal := ⟨fun n ↦ ofInt (n : ℤ)⟩

/-- Integer cast into `MacroPrimal`. -/
instance instIntCast : IntCast MacroPrimal := ⟨fun z ↦ ofInt z⟩

/-- Compatibility of `ofInt` with zero. -/
theorem ofInt_zero : ofInt 0 = 0 := by rfl

/-- Compatibility of `ofInt` with one. -/
theorem ofInt_one : ofInt 1 = 1 := by rfl

/-- Compatibility of `ofInt` with addition. -/
theorem ofInt_add (a b : ℤ) : ofInt (a + b) = ofInt a + ofInt b := by
  change ofInt (a + b) = ofInt ((ofInt a).rep + (ofInt b).rep)
  rw [ofInt_eq_iff]; exact ((rep_ofInt_modEq a).add (rep_ofInt_modEq b)).symm

/-- Compatibility of `ofInt` with multiplication. -/
theorem ofInt_mul (a b : ℤ) : ofInt (a * b) = ofInt a * ofInt b := by
  change ofInt (a * b) = ofInt ((ofInt a).rep * (ofInt b).rep)
  rw [ofInt_eq_iff]; exact ((rep_ofInt_modEq a).mul (rep_ofInt_modEq b)).symm

/-- Compatibility of `ofInt` with negation. -/
theorem ofInt_neg (a : ℤ) : ofInt (-a) = -ofInt a := by
  change ofInt (-a) = ofInt (-(ofInt a).rep)
  rw [ofInt_eq_iff]; exact (rep_ofInt_modEq a).neg.symm

/-- Compatibility of `ofInt` with subtraction. -/
theorem ofInt_sub (a b : ℤ) : ofInt (a - b) = ofInt a - ofInt b := by
  change ofInt (a - b) = ofInt ((ofInt a).rep - (ofInt b).rep)
  rw [ofInt_eq_iff]; exact ((rep_ofInt_modEq a).sub (rep_ofInt_modEq b)).symm

/-- Compatibility of `ofInt` with natural-number scalar multiplication. -/
theorem ofInt_nsmul (n : ℕ) (a : ℤ) : ofInt (n • a) = n • ofInt a := by
  change ofInt ((n : ℤ) * a) = ofInt ((n : ℤ) * (ofInt a).rep)
  rw [ofInt_eq_iff]; exact ((Int.ModEq.refl (n : ℤ)).mul (rep_ofInt_modEq a)).symm

/-- Compatibility of `ofInt` with integer scalar multiplication. -/
theorem ofInt_zsmul (k a : ℤ) : ofInt (k • a) = k • ofInt a := by
  change ofInt (k * a) = ofInt (k * (ofInt a).rep)
  rw [ofInt_eq_iff]; exact ((Int.ModEq.refl k).mul (rep_ofInt_modEq a)).symm

/-- Compatibility of `ofInt` with natural casts. -/
theorem ofInt_natCast (n : ℕ) : ofInt (n : ℤ) = (n : MacroPrimal) := by rfl

/-- Compatibility of `ofInt` with integer casts. -/
theorem ofInt_intCast (z : ℤ) : ofInt z = (z : MacroPrimal) := by rfl

/-- Compatibility of `ofInt` with natural powers. -/
theorem ofInt_pow (a : ℤ) (n : ℕ) : ofInt (a ^ n) = ofInt a ^ n := by
  change ofInt (a ^ n) = ofInt ((ofInt a).rep ^ n)
  rw [ofInt_eq_iff]; exact ((rep_ofInt_modEq a).pow n).symm

/-- Commutative ring structure on `MacroPrimal`, induced by integer arithmetic modulo $9$. -/
noncomputable instance instCommRing : CommRing MacroPrimal :=
  ofInt_surjective.commRing ofInt ofInt_zero ofInt_one ofInt_add ofInt_mul ofInt_neg ofInt_sub
    ofInt_nsmul ofInt_zsmul ofInt_pow ofInt_natCast ofInt_intCast

/-- Default element `0` witnessing that `MacroPrimal` is inhabited. -/
instance instInhabited : Inhabited MacroPrimal := ⟨0⟩

/-- `MacroPrimal` is nontrivial since $\Phi^0 \neq \Phi^1$. -/
instance instNontrivial : Nontrivial MacroPrimal := by
  refine ⟨⟨0, 1, ?_⟩⟩
  rw [← ofInt_zero, ← ofInt_one, ne_eq, ofInt_eq_iff]
  decide

end MacroPrimal

/-- Associativity of addition in `MacroPrimal`. -/
theorem macroPrimal_add_assoc (x y z : MacroPrimal) : (x + y) + z = x + (y + z) := by
  exact add_assoc x y z

/-- The null class `MacroPrimal.ofInt 0` coincides with `MacroPrimal.ofInt 9`. -/
theorem macroPrimal_ofInt_zero_eq_nine : MacroPrimal.ofInt 0 = MacroPrimal.ofInt 9 := by
  rw [MacroPrimal.ofInt_eq_iff]; decide

/-- The additive neutral element of `MacroPrimal` is $\Phi^9$. -/
theorem macroPrimal_zero_eq_nine : (0 : MacroPrimal) = MacroPrimal.ofInt 9 := by
  exact macroPrimal_ofInt_zero_eq_nine

/-- The additive neutral element of `MacroPrimal` is $\Phi^{-9}$. -/
theorem macroPrimal_zero_eq_neg_nine : (0 : MacroPrimal) = MacroPrimal.ofInt (-9) := by
  rw [← MacroPrimal.ofInt_zero, MacroPrimal.ofInt_eq_iff]; decide

/-- Adding $\Phi^9$ leaves any element of `MacroPrimal` unchanged. -/
theorem macroPrimal_add_nine (x : MacroPrimal) : x + MacroPrimal.ofInt 9 = x := by
  rw [← macroPrimal_zero_eq_nine, add_zero]

/-- Adding $\Phi^{-9}$ leaves any element of `MacroPrimal` unchanged. -/
theorem macroPrimal_add_neg_nine (x : MacroPrimal) : x + MacroPrimal.ofInt (-9) = x := by
  rw [← macroPrimal_zero_eq_neg_nine, add_zero]

/-- Opposite element law in `MacroPrimal`: $\Phi^a + \Phi^{-a} = \Phi^9$. -/
theorem macroPrimal_add_neg_ofInt (a : ℤ) :
    MacroPrimal.ofInt a + MacroPrimal.ofInt (-a) = MacroPrimal.ofInt 9 := by
  rw [← MacroPrimal.ofInt_add, add_neg_cancel, macroPrimal_ofInt_zero_eq_nine]

/-- Right cancellation law for addition in `MacroPrimal`. -/
theorem macroPrimal_add_right_cancel {x y z : MacroPrimal} (h : x + z = y + z) : x = y := by
  exact add_right_cancel h

private lemma zmod_rep_ofInt (z : ℤ) : ((MacroPrimal.ofInt z).rep : ZMod 9) = (z : ZMod 9) :=
  (ZMod.intCast_eq_intCast_iff _ z 9).mpr (MacroPrimal.rep_ofInt_modEq z)

/-- Explicit ring isomorphism between `MacroPrimal` and `ZMod 9`. -/
noncomputable def macroPrimalRingEquivZMod : MacroPrimal ≃+* ZMod 9 where
  toFun x := (x.rep : ZMod 9)
  invFun z := MacroPrimal.ofInt (ZMod.val z : ℤ)
  left_inv x := by
    have hz : (((x.rep : ZMod 9).val : ℤ) : ZMod 9) = (x.rep : ZMod 9) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hmod : ((ZMod.val (x.rep : ZMod 9) : ℤ)) ≡ x.rep [ZMOD 9] :=
      (ZMod.intCast_eq_intCast_iff _ _ 9).mp hz
    calc MacroPrimal.ofInt (ZMod.val (x.rep : ZMod 9) : ℤ)
        = MacroPrimal.ofInt x.rep := (MacroPrimal.ofInt_eq_iff _ _).mpr hmod
      _ = x := MacroPrimal.ofInt_rep x
  right_inv z := by
    dsimp only
    rw [zmod_rep_ofInt, Int.cast_natCast, ZMod.natCast_zmod_val]
  map_mul' x y := by
    rcases MacroPrimal.ofInt_surjective x with ⟨a, rfl⟩
    rcases MacroPrimal.ofInt_surjective y with ⟨b, rfl⟩
    rw [← MacroPrimal.ofInt_mul, zmod_rep_ofInt, zmod_rep_ofInt, zmod_rep_ofInt, Int.cast_mul]
  map_add' x y := by
    rcases MacroPrimal.ofInt_surjective x with ⟨a, rfl⟩
    rcases MacroPrimal.ofInt_surjective y with ⟨b, rfl⟩
    rw [← MacroPrimal.ofInt_add, zmod_rep_ofInt, zmod_rep_ofInt, zmod_rep_ofInt, Int.cast_add]

theorem macroPrimalRingEquivZMod_apply (x : MacroPrimal) :
    macroPrimalRingEquivZMod x = (x.rep : ZMod 9) := by rfl

theorem macroPrimalRingEquivZMod_symm_apply (z : ZMod 9) :
    macroPrimalRingEquivZMod.symm z = MacroPrimal.ofInt (ZMod.val z : ℤ) := by rfl

@[simp]
theorem macroPrimalRingEquivZMod_ofInt (z : ℤ) :
    macroPrimalRingEquivZMod (MacroPrimal.ofInt z) = (z : ZMod 9) := by
  exact zmod_rep_ofInt z

/-- Evaluating `macroPrimalRingEquivZMod.symm` on an integer cast `(z : ZMod 9)` yields
`MacroPrimal.ofInt z`. -/
theorem macroPrimalRingEquivZMod_symm_intCast (z : ℤ) :
    macroPrimalRingEquivZMod.symm (z : ZMod 9) = MacroPrimal.ofInt z := by
  rw [macroPrimalRingEquivZMod_symm_apply, MacroPrimal.ofInt_eq_iff]
  apply (ZMod.intCast_eq_intCast_iff _ z 9).mp
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- `Fintype` instance on `MacroPrimal` transferred from `ZMod 9`. -/
noncomputable instance instFintypeMacroPrimal : Fintype MacroPrimal :=
  Fintype.ofEquiv (ZMod 9) macroPrimalRingEquivZMod.symm.toEquiv

/-- The finite cardinality of `MacroPrimal` is $9$. -/
theorem fintypeCard_macroPrimal : Fintype.card MacroPrimal = 9 := by
  rw [Fintype.card_congr macroPrimalRingEquivZMod.toEquiv, ZMod.card]

/-- The cardinality `Nat.card MacroPrimal` is $9$. -/
theorem natCard_macroPrimal : Nat.card MacroPrimal = 9 := by
  rw [Nat.card_eq_fintype_card, fintypeCard_macroPrimal]

end Papers.arxiv_2205_09212
