module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Göloğlu, Lukas Kölsch, "Counting the
   number of non-isotopic Taniguchi semifields", arXiv:2207.13497,
   https://arxiv.org/abs/2207.13497. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import PaperLib.Algebra.NonAssociative.Division
public import PaperLib.NumberTheory.Cyclotomic.Zsigmondy

/-!
# Finite Pre-Semifields, Isotopisms, and Taniguchi Pre-Semifields

Foundational definitions and algebraic properties from Sections 1–2 of Faruk Göloğlu and
Lukas Kölsch, *Counting the number of non-isotopic Taniguchi semifields* (`arXiv:2207.13497`):

1. **Finite pre-semifields, semifields, Kaplansky's trick, and autotopism groups**: we define
   `IsPresemifield` and `IsSemifield` on finite nonassociative rings, bridge `IsPresemifield` to
   `NonAssocRing.IsDivisionRing` via Schafer's finite-dimensional criterion, formalize Kaplansky's
   trick (`KaplanskySemifield`, `KaplanskySemifield.isSemifield`, `KaplanskySemifield.areIsotopic`)
   converting any pre-semifield into an isotopic unital semifield, and equip
   `Autotopism R P := NonAssocRing.Isotopy R P P` with its componentwise composition group
   structure and faithful embedding into `(P ≃ₗ[R] P) × (P ≃ₗ[R] P) × (P ≃ₗ[R] P)`.
2. **Taniguchi pre-semifields $T(q, \alpha, a, b)$**: we formalize the admissible parameter
   predicate `IsTaniguchiParam`, both the original Taniguchi multiplication (`TaniguchiOrigMul`)
   and its isotopic normal form (`TaniguchiMul`, Eq. `(eq:tanidef)`), prove they are Albert
   isotopic over $\mathbb{F}_p$, and prove that every `TaniguchiMul` has no zero divisors and is
   therefore a finite pre-semifield.
3. **Parameter normalizations and dual isotopy**: we prove the $a = 1$ normalization for
   $a \neq 0$ and Proposition `\label{prop:minus}` (`taniguchi_isotopic_dual`), establishing an
   explicit Albert isotopy between $T(q, \alpha, a, b)$ and
   $T(\overline{q}, 1/\alpha^{q^2}, a(\alpha^{q-1}/b), \alpha^{q^2-1}/b)$ together with parameter
   admissibility.

## Main declarations

- `IsPresemifield`, `IsSemifield`, `IsPresemifield.isDivisionRing`: finite pre-semifields,
  semifields, and equivalence with `NonAssocRing.IsDivisionRing` over `ZMod p`.
- `KaplanskySemifield`, `KaplanskySemifield.isSemifield`, `KaplanskySemifield.areIsotopic`,
  `exists_isotopic_kaplanskySemifield`: Kaplansky's trick producing a unital semifield isotopic to a
  given finite pre-semifield.
- `Autotopism`, `instGroupAutotopism`, `Autotopism.toGLProd`, `Autotopism.toGLProd_injective`:
  autotopism group $\mathrm{Aut}(\mathbb{P})$ of a nonassociative algebra.
- `IsTaniguchiParam`, `TaniguchiMul`, `TaniguchiOrigMul`,
  `taniguchiOrigMul_areIsotopic_taniguchiMul`, `TaniguchiMul.noZeroDivisors_of_param`,
  `TaniguchiMul.isPresemifield`: Taniguchi pre-semifields, isotopy with Taniguchi's original
  construction, and absence of zero divisors.
- `isTaniguchiParam_one_of_ne_zero`, `taniguchi_areIsotopic_one_of_ne_zero`,
  `IsTaniguchiParam.dual`, `taniguchi_isotopy_dual`, `taniguchi_areIsotopic_dual`: $a = 1$
  reduction and dual isotopy $k \leftrightarrow m - k$.

## Source correspondence

- `taniguchi_sf_final_faruk.tex`:
  - Section 1 (axioms `(S1)`–`(S4)`, Kaplansky's trick, isotopism, autotopism group):
    `IsPresemifield`, `IsSemifield`, `IsPresemifield.isDivisionRing`, `KaplanskySemifield`,
    `KaplanskySemifield.isSemifield`, `KaplanskySemifield.areIsotopic`, `Autotopism`,
    `instGroupAutotopism`, `Autotopism.toGLProd`.
  - Section 2 (`\label{sec:setup}`, Eq. `\eqref{eq:tanidef}`): `IsTaniguchiParam`,
    `TaniguchiOrigMul`, `TaniguchiMul`, `taniguchiOrigMul_areIsotopic_taniguchiMul`,
    `TaniguchiMul.noZeroDivisors_of_param`, `TaniguchiMul.isPresemifield`,
    `taniguchi_areIsotopic_one_of_ne_zero`.
  - Proposition `\label{prop:minus}`: `IsTaniguchiParam.dual`, `taniguchi_isotopy_dual`,
    `taniguchi_areIsotopic_dual`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_13497

/-! ### 1. Finite Pre-Semifields, Semifields, and Autotopism Groups -/

section Presemifields

/-- A finite *pre-semifield* is a finite nontrivial nonassociative ring `(P, +, *)` with no zero
divisors (axioms `(S1)`–`(S3)`). -/
def IsPresemifield (P : Type*) [NonUnitalNonAssocRing P] : Prop :=
  Finite P ∧ Nontrivial P ∧ NoZeroDivisors P

/-- Characterization of `IsPresemifield`. -/
@[simp, grind =]
theorem isPresemifield_iff (P : Type*) [NonUnitalNonAssocRing P] :
    IsPresemifield P ↔ Finite P ∧ Nontrivial P ∧ NoZeroDivisors P :=
  Iff.rfl

/-- A finite *semifield* is a finite nontrivial unital nonassociative ring `(S, +, *, 1)` with no
zero divisors (axioms `(S1)`–`(S4)`). -/
def IsSemifield (S : Type*) [NonAssocRing S] : Prop :=
  Finite S ∧ Nontrivial S ∧ NoZeroDivisors S

/-- Characterization of `IsSemifield`. -/
@[simp, grind =]
theorem isSemifield_iff (S : Type*) [NonAssocRing S] :
    IsSemifield S ↔ Finite S ∧ Nontrivial S ∧ NoZeroDivisors S :=
  Iff.rfl

/-- Every finite pre-semifield over a prime field `ZMod p` is a two-sided nonassociative division
ring in the sense of `NonAssocRing.IsDivisionRing`. -/
theorem IsPresemifield.isDivisionRing {p : ℕ} [Fact (Nat.Prime p)] {P : Type*}
    [NonUnitalNonAssocRing P] [Module (ZMod p) P] [IsScalarTower (ZMod p) P P]
    [SMulCommClass (ZMod p) P P] (hP : IsPresemifield P) : NonAssocRing.IsDivisionRing P := by
  rcases hP with ⟨hfin, hnt, hnz⟩
  have : Finite P := hfin
  have : Nontrivial P := hnt
  exact (NonAssocRing.isDivisionRing_iff_noZeroDivisors (F := ZMod p) (A := P)).mpr hnz

/-- Carrier `P` equipped with Kaplansky's trick multiplication centered at a nonzero `e : P`:
`x ⋆ y = R_e⁻¹ x * L_e⁻¹ y`, yielding a unital semifield with identity `e * e`. -/
@[ext]
structure KaplanskySemifield (P : Type*) (e : P) where
  /-- Underlying element of `P`. -/
  toOrig : P

namespace KaplanskySemifield

section Additive

variable {P : Type*} {e : P}

instance [AddCommGroup P] : AddCommGroup (KaplanskySemifield P e) where
  add x y := ⟨x.toOrig + y.toOrig⟩
  add_assoc x y z := by ext; exact add_assoc _ _ _
  zero := ⟨0⟩
  zero_add x := by ext; exact zero_add _
  add_zero x := by ext; exact add_zero _
  nsmul n x := ⟨n • x.toOrig⟩
  nsmul_zero x := by ext; exact zero_nsmul _
  nsmul_succ n x := by ext; exact succ_nsmul _ _
  neg x := ⟨-x.toOrig⟩
  zsmul n x := ⟨n • x.toOrig⟩
  zsmul_zero' x := by ext; exact zero_zsmul _
  zsmul_succ' n x := by
    ext
    change ((n + 1 : ℤ) • x.toOrig) = (n : ℤ) • x.toOrig + x.toOrig
    rw [add_zsmul, one_zsmul]
  zsmul_neg' n x := by
    ext
    change (Int.negSucc n • x.toOrig) = -(((n + 1 : ℕ) : ℤ) • x.toOrig)
    rw [Int.negSucc_eq, neg_smul, Nat.cast_add, Nat.cast_one]
  neg_add_cancel x := by ext; exact neg_add_cancel _
  add_comm x y := by ext; exact add_comm _ _

instance [Finite P] : Finite (KaplanskySemifield P e) :=
  Finite.of_equiv P ⟨fun x ↦ ⟨x⟩, KaplanskySemifield.toOrig, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance [Nontrivial P] : Nontrivial (KaplanskySemifield P e) :=
  Equiv.nontrivial ⟨KaplanskySemifield.toOrig, fun x ↦ ⟨x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance {R : Type*} [Semiring R] [AddCommGroup P] [Module R P] :
    Module R (KaplanskySemifield P e) where
  smul r x := ⟨r • x.toOrig⟩
  one_smul x := by ext; exact one_smul _ _
  mul_smul r s x := by ext; exact mul_smul _ _ _
  smul_zero r := by ext; exact smul_zero _
  smul_add r x y := by ext; exact smul_add _ _ _
  add_smul r s x := by ext; exact add_smul _ _ _
  zero_smul x := by ext; exact zero_smul _ _

@[simp, grind =] theorem toOrig_zero [AddCommGroup P] :
    (0 : KaplanskySemifield P e).toOrig = 0 := rfl
@[simp, grind =] theorem toOrig_add [AddCommGroup P] (x y : KaplanskySemifield P e) :
    (x + y).toOrig = x.toOrig + y.toOrig := rfl
@[simp, grind =] theorem toOrig_neg [AddCommGroup P] (x : KaplanskySemifield P e) :
    (-x).toOrig = -x.toOrig := rfl
@[simp, grind =] theorem toOrig_smul {R : Type*} [Semiring R] [AddCommGroup P] [Module R P]
    (r : R) (x : KaplanskySemifield P e) :
    (r • x).toOrig = r • x.toOrig := rfl

end Additive

section DivisionRingStructure

variable {P : Type*} [NonUnitalNonAssocRing P] [NonAssocRing.IsDivisionRing P]
  (e : P) [he : Fact (e ≠ 0)]

/-- Additive bijection `x ↦ x * e` on a nonassociative division ring for `e ≠ 0`. -/
noncomputable def mulRightEquiv : P ≃+ P :=
  AddEquiv.ofBijective
    ({ toFun := fun x ↦ x * e
       map_zero' := zero_mul e
       map_add' := fun _ _ ↦ add_mul _ _ _ } : P →+ P)
    (NonAssocRing.IsRightDivisionRing.bijective_mul_right e he.out)

/-- Additive bijection `x ↦ e * x` on a nonassociative division ring for `e ≠ 0`. -/
noncomputable def mulLeftEquiv : P ≃+ P :=
  AddEquiv.ofBijective
    ({ toFun := fun x ↦ e * x
       map_zero' := mul_zero e
       map_add' := fun _ _ ↦ mul_add _ _ _ } : P →+ P)
    (NonAssocRing.IsLeftDivisionRing.bijective_mul_left e he.out)

@[simp, grind =] theorem mulRightEquiv_apply (x : P) : mulRightEquiv e x = x * e := rfl
@[simp, grind =] theorem mulLeftEquiv_apply (x : P) : mulLeftEquiv e x = e * x := rfl

noncomputable instance instNonAssocRing : NonAssocRing (KaplanskySemifield P e) where
  toAddCommGroup := inferInstance
  mul x y := ⟨(mulRightEquiv e).symm x.toOrig * (mulLeftEquiv e).symm y.toOrig⟩
  one := ⟨e * e⟩
  left_distrib x y z := by
    ext
    change (mulRightEquiv e).symm x.toOrig * (mulLeftEquiv e).symm (y.toOrig + z.toOrig) =
      (mulRightEquiv e).symm x.toOrig * (mulLeftEquiv e).symm y.toOrig +
      (mulRightEquiv e).symm x.toOrig * (mulLeftEquiv e).symm z.toOrig
    rw [map_add, mul_add]
  right_distrib x y z := by
    ext
    change (mulRightEquiv e).symm (x.toOrig + y.toOrig) * (mulLeftEquiv e).symm z.toOrig =
      (mulRightEquiv e).symm x.toOrig * (mulLeftEquiv e).symm z.toOrig +
      (mulRightEquiv e).symm y.toOrig * (mulLeftEquiv e).symm z.toOrig
    rw [map_add, add_mul]
  zero_mul x := by
    ext
    change (mulRightEquiv e).symm 0 * (mulLeftEquiv e).symm x.toOrig = 0
    rw [map_zero, zero_mul]
  mul_zero x := by
    ext
    change (mulRightEquiv e).symm x.toOrig * (mulLeftEquiv e).symm 0 = 0
    rw [map_zero, mul_zero]
  one_mul x := by
    ext
    have hr : (mulRightEquiv e).symm (e * e) = e :=
      (mulRightEquiv e).symm_apply_eq.mpr rfl
    have hl : e * (mulLeftEquiv e).symm x.toOrig = x.toOrig :=
      (mulLeftEquiv e).apply_symm_apply x.toOrig
    change (mulRightEquiv e).symm (e * e) * (mulLeftEquiv e).symm x.toOrig = x.toOrig
    rw [hr, hl]
  mul_one x := by
    ext
    have hl : (mulLeftEquiv e).symm (e * e) = e :=
      (mulLeftEquiv e).symm_apply_eq.mpr rfl
    have hr : (mulRightEquiv e).symm x.toOrig * e = x.toOrig :=
      (mulRightEquiv e).apply_symm_apply x.toOrig
    change (mulRightEquiv e).symm x.toOrig * (mulLeftEquiv e).symm (e * e) = x.toOrig
    rw [hl, hr]
  natCast n := ⟨n • (e * e)⟩
  natCast_zero := by ext; simp
  natCast_succ n := by ext; change (n + 1) • (e * e) = n • (e * e) + e * e; rw [succ_nsmul]
  intCast z := ⟨z • (e * e)⟩
  intCast_ofNat n := by ext; exact natCast_zsmul _ _
  intCast_negSucc n := by
    ext
    change (Int.negSucc n • (e * e)) = -((n + 1) • (e * e))
    rw [Int.negSucc_eq, neg_smul, ← Nat.cast_add_one, natCast_zsmul]

@[simp, grind =] theorem toOrig_mul (x y : KaplanskySemifield P e) :
    (x * y).toOrig = (mulRightEquiv e).symm x.toOrig * (mulLeftEquiv e).symm y.toOrig := rfl

@[simp, grind =] theorem toOrig_one : (1 : KaplanskySemifield P e).toOrig = e * e := rfl

instance instNoZeroDivisors : NoZeroDivisors (KaplanskySemifield P e) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    have hmul : (mulRightEquiv e).symm x.toOrig * (mulLeftEquiv e).symm y.toOrig = 0 :=
      congrArg KaplanskySemifield.toOrig hxy
    rcases eq_zero_or_eq_zero_of_mul_eq_zero hmul with hx | hy
    · left; ext; simpa using congrArg (mulRightEquiv e) hx
    · right; ext; simpa using congrArg (mulLeftEquiv e) hy

instance instIsScalarTower {R : Type*} [Semiring R] [Module R P] [IsScalarTower R P P] :
    IsScalarTower R (KaplanskySemifield P e) (KaplanskySemifield P e) where
  smul_assoc r x y := by
    ext
    simp only [smul_eq_mul, toOrig_mul, toOrig_smul]
    have hsm : (mulRightEquiv e).symm (r • x.toOrig) = r • (mulRightEquiv e).symm x.toOrig := by
      apply (mulRightEquiv e).injective
      calc
        (mulRightEquiv e) ((mulRightEquiv e).symm (r • x.toOrig))
          = r • x.toOrig := (mulRightEquiv e).apply_symm_apply _
        _ = r • ((mulRightEquiv e) ((mulRightEquiv e).symm x.toOrig)) := by
            rw [(mulRightEquiv e).apply_symm_apply]
        _ = r • ((mulRightEquiv e).symm x.toOrig * e) := rfl
        _ = (r • (mulRightEquiv e).symm x.toOrig) * e := (smul_mul_assoc _ _ _).symm
        _ = (mulRightEquiv e) (r • (mulRightEquiv e).symm x.toOrig) := rfl
    rw [hsm, smul_mul_assoc]

instance instSMulCommClass {R : Type*} [Semiring R] [Module R P] [SMulCommClass R P P] :
    SMulCommClass R (KaplanskySemifield P e) (KaplanskySemifield P e) where
  smul_comm r x y := by
    ext
    simp only [smul_eq_mul, toOrig_mul, toOrig_smul]
    have hsm : (mulLeftEquiv e).symm (r • y.toOrig) = r • (mulLeftEquiv e).symm y.toOrig := by
      apply (mulLeftEquiv e).injective
      calc
        (mulLeftEquiv e) ((mulLeftEquiv e).symm (r • y.toOrig))
          = r • y.toOrig := (mulLeftEquiv e).apply_symm_apply _
        _ = r • ((mulLeftEquiv e) ((mulLeftEquiv e).symm y.toOrig)) := by
            rw [(mulLeftEquiv e).apply_symm_apply]
        _ = r • (e * (mulLeftEquiv e).symm y.toOrig) := rfl
        _ = e * (r • (mulLeftEquiv e).symm y.toOrig) := (mul_smul_comm _ _ _).symm
        _ = (mulLeftEquiv e) (r • (mulLeftEquiv e).symm y.toOrig) := rfl
    rw [hsm, mul_smul_comm]

/-- Kaplansky's trick converts any finite pre-semifield `(P, +, *)` (at any `e ≠ 0`) into a
genuine unital finite semifield `KaplanskySemifield P e`. -/
theorem isSemifield [Finite P] : IsSemifield (KaplanskySemifield P e) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Explicit Albert isotopy `(N, L, M) = (id, (· * e), (e * ·))` from `P` to
`KaplanskySemifield P e` over any scalar ring `R` making `P` an `R`-algebra. -/
noncomputable def toIsotopy (R : Type*) [Semiring R] [Module R P] [IsScalarTower R P P]
    [SMulCommClass R P P] : NonAssocRing.Isotopy R P (KaplanskySemifield P e) where
  left :=
    { toFun := fun x ↦ ⟨mulRightEquiv e x⟩
      invFun := fun x ↦ (mulRightEquiv e).symm x.toOrig
      left_inv := fun x ↦ (mulRightEquiv e).symm_apply_apply x
      right_inv := fun x ↦ by ext; exact (mulRightEquiv e).apply_symm_apply x.toOrig
      map_add' := fun x y ↦ by ext; exact map_add (mulRightEquiv e) x y
      map_smul' := fun r x ↦ by
        ext
        simp only [RingHom.id_apply, toOrig_smul, mulRightEquiv_apply, smul_mul_assoc] }
  right :=
    { toFun := fun y ↦ ⟨mulLeftEquiv e y⟩
      invFun := fun y ↦ (mulLeftEquiv e).symm y.toOrig
      left_inv := fun y ↦ (mulLeftEquiv e).symm_apply_apply y
      right_inv := fun y ↦ by ext; exact (mulLeftEquiv e).apply_symm_apply y.toOrig
      map_add' := fun x y ↦ by ext; exact map_add (mulLeftEquiv e) x y
      map_smul' := fun r x ↦ by
        ext
        simp only [RingHom.id_apply, toOrig_smul, mulLeftEquiv_apply, mul_smul_comm] }
  out :=
    { toFun := fun z ↦ ⟨z⟩
      invFun := fun z ↦ z.toOrig
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_mul' x y := by
    ext
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, toOrig_mul,
      AddEquiv.symm_apply_apply]

/-- Every nonassociative division algebra `P` is Albert isotopic to `KaplanskySemifield P e`. -/
theorem areIsotopic (R : Type*) [Semiring R] [Module R P] [IsScalarTower R P P]
    [SMulCommClass R P P] : NonAssocRing.AreIsotopic R P (KaplanskySemifield P e) :=
  ⟨toIsotopy e R⟩

end DivisionRingStructure

end KaplanskySemifield

/-- Every finite pre-semifield over `ZMod p` can be converted via Kaplansky's trick to an isotopic
unital finite semifield (Section 1). -/
theorem exists_isotopic_kaplanskySemifield {p : ℕ} [Fact (Nat.Prime p)] {P : Type*}
    [NonUnitalNonAssocRing P] [Module (ZMod p) P] [IsScalarTower (ZMod p) P P]
    [SMulCommClass (ZMod p) P P] (hP : IsPresemifield P) :
    ∃ (e : P) (_ : e ≠ 0) (_ : NonAssocRing.IsDivisionRing P) (_ : Fact (e ≠ 0)),
      IsSemifield (KaplanskySemifield P e) ∧
        NonAssocRing.AreIsotopic (ZMod p) P (KaplanskySemifield P e) := by
  have : NonAssocRing.IsDivisionRing P := hP.isDivisionRing (p := p)
  have : Nontrivial P := hP.2.1
  have : Finite P := hP.1
  obtain ⟨e, he⟩ := exists_ne (0 : P)
  have : Fact (e ≠ 0) := ⟨he⟩
  exact ⟨e, he, inferInstance, ⟨he⟩, KaplanskySemifield.isSemifield e,
    KaplanskySemifield.areIsotopic e (ZMod p)⟩

end Presemifields

section AutotopismGroup

/-- An *autotopism* of a nonassociative `R`-algebra `P` is a self-Albert isotopy
`NonAssocRing.Isotopy R P P`. -/
abbrev Autotopism (R P : Type*) [Semiring R] [AddCommMonoid P] [Mul P] [Module R P] :=
  NonAssocRing.Isotopy R P P

variable {R P : Type*} [Semiring R] [AddCommMonoid P] [Mul P] [Module R P]

/-- Group structure on `Autotopism R P` under componentwise composition
`(γ₁ * γ₂) = γ₂.trans γ₁`, i.e., `(N₁ ∘ N₂, L₁ ∘ L₂, M₁ ∘ M₂)`. -/
instance instGroupAutotopism : Group (Autotopism R P) where
  mul γ₁ γ₂ := γ₂.trans γ₁
  one := NonAssocRing.Isotopy.refl R P
  inv γ := γ.symm
  mul_assoc _ _ _ := NonAssocRing.Isotopy.ext rfl rfl rfl
  one_mul _ := NonAssocRing.Isotopy.ext rfl rfl rfl
  mul_one _ := NonAssocRing.Isotopy.ext rfl rfl rfl
  inv_mul_cancel γ := NonAssocRing.Isotopy.ext
    (LinearEquiv.ext fun x ↦ γ.left.symm_apply_apply x)
    (LinearEquiv.ext fun x ↦ γ.right.symm_apply_apply x)
    (LinearEquiv.ext fun x ↦ γ.out.symm_apply_apply x)

@[simp, grind =] theorem autotopism_one_out :
    (1 : Autotopism R P).out = LinearEquiv.refl R P := rfl
@[simp, grind =] theorem autotopism_one_left :
    (1 : Autotopism R P).left = LinearEquiv.refl R P := rfl
@[simp, grind =] theorem autotopism_one_right :
    (1 : Autotopism R P).right = LinearEquiv.refl R P := rfl

@[simp, grind =] theorem autotopism_mul_out (γ₁ γ₂ : Autotopism R P) :
    (γ₁ * γ₂).out = γ₂.out.trans γ₁.out := rfl
@[simp, grind =] theorem autotopism_mul_left (γ₁ γ₂ : Autotopism R P) :
    (γ₁ * γ₂).left = γ₂.left.trans γ₁.left := rfl
@[simp, grind =] theorem autotopism_mul_right (γ₁ γ₂ : Autotopism R P) :
    (γ₁ * γ₂).right = γ₂.right.trans γ₁.right := rfl

@[simp, grind =] theorem autotopism_inv_out (γ : Autotopism R P) :
    γ⁻¹.out = γ.out.symm := rfl
@[simp, grind =] theorem autotopism_inv_left (γ : Autotopism R P) :
    γ⁻¹.left = γ.left.symm := rfl
@[simp, grind =] theorem autotopism_inv_right (γ : Autotopism R P) :
    γ⁻¹.right = γ.right.symm := rfl

/-- Canonical group monomorphism embedding `Autotopism R P` into
`(P ≃ₗ[R] P) × (P ≃ₗ[R] P) × (P ≃ₗ[R] P)` via `γ ↦ (γ.out, γ.left, γ.right)`. -/
def Autotopism.toGLProd :
    Autotopism R P →* (P ≃ₗ[R] P) × (P ≃ₗ[R] P) × (P ≃ₗ[R] P) where
  toFun γ := (γ.out, γ.left, γ.right)
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =] theorem Autotopism.toGLProd_apply (γ : Autotopism R P) :
    γ.toGLProd = (γ.out, γ.left, γ.right) := rfl

/-- `Autotopism.toGLProd` is injective. -/
theorem Autotopism.toGLProd_injective :
    Function.Injective (Autotopism.toGLProd (R := R) (P := P)) := by
  intro γ₁ γ₂ h
  rcases Prod.mk.inj h with ⟨hout, hrest⟩
  rcases Prod.mk.inj hrest with ⟨hleft, hright⟩
  exact NonAssocRing.Isotopy.ext hleft hright hout

end AutotopismGroup

/-! ### 2. Taniguchi Pre-Semifield Parameters and Carriers -/

section TaniguchiDefs

/-- Admissible parameters `(p, m, k, α, a, b)` over a finite field `F` of order `p ^ m` for a
Taniguchi pre-semifield $T(p^k, \alpha, a, b)$: `p` is prime, `0 < m`, `|F| = p ^ m`,
`1 ≤ k ≤ m - 1`, `2 * k ≠ m`, `-α` is not a `(p ^ k - 1)`-st power in `F`, and the projective
polynomial $x^{p^k + 1} + a x + b$ has no roots in `F`. -/
def IsTaniguchiParam (p m k : ℕ) (F : Type*) [Field F] [Fintype F] (α a b : F) : Prop :=
  Nat.Prime p ∧ 0 < m ∧ Fintype.card F = p ^ m ∧
  1 ≤ k ∧ k ≤ m - 1 ∧ 2 * k ≠ m ∧
  (∀ c : F, c ^ (p ^ k - 1) ≠ -α) ∧
  (∀ x : F, x ^ (p ^ k + 1) + a * x + b ≠ 0)

namespace IsTaniguchiParam

variable {p m k : ℕ} {F : Type*} [Field F] [Fintype F] {α a b : F}

theorem prime (h : IsTaniguchiParam p m k F α a b) : Nat.Prime p := h.1
theorem pos_m (h : IsTaniguchiParam p m k F α a b) : 0 < m := h.2.1
theorem card_eq (h : IsTaniguchiParam p m k F α a b) : Fintype.card F = p ^ m := h.2.2.1
theorem one_le_k (h : IsTaniguchiParam p m k F α a b) : 1 ≤ k := h.2.2.2.1
theorem k_le_sub_one (h : IsTaniguchiParam p m k F α a b) : k ≤ m - 1 := h.2.2.2.2.1
theorem two_mul_k_ne (h : IsTaniguchiParam p m k F α a b) : 2 * k ≠ m := h.2.2.2.2.2.1
theorem not_pow_sub_one (h : IsTaniguchiParam p m k F α a b) (c : F) :
    c ^ (p ^ k - 1) ≠ -α := h.2.2.2.2.2.2.1 c
theorem projPoly_ne_zero (h : IsTaniguchiParam p m k F α a b) (x : F) :
    x ^ (p ^ k + 1) + a * x + b ≠ 0 := h.2.2.2.2.2.2.2 x

/-- Admissible Taniguchi parameters satisfy `k < m`. -/
theorem k_lt_m (h : IsTaniguchiParam p m k F α a b) : k < m := by
  have h1 := h.pos_m
  have h2 := h.k_le_sub_one
  omega

/-- Admissible Taniguchi parameters require `3 ≤ m`. -/
theorem three_le_m (h : IsTaniguchiParam p m k F α a b) : 3 ≤ m := by
  have h1 := h.one_le_k
  have h2 := h.k_le_sub_one
  have h3 := h.two_mul_k_ne
  omega

/-- For admissible Taniguchi parameters, `α ≠ 0`. -/
theorem alpha_ne_zero (h : IsTaniguchiParam p m k F α a b) : α ≠ 0 := by
  intro hα
  have hp_gt : 1 < p ^ k := Nat.one_lt_pow (by have := h.one_le_k; omega) h.prime.one_lt
  have h0 := h.not_pow_sub_one 0
  rw [zero_pow (by omega), hα, neg_zero] at h0
  exact h0 rfl

/-- For admissible Taniguchi parameters, `b ≠ 0`. -/
theorem b_ne_zero (h : IsTaniguchiParam p m k F α a b) : b ≠ 0 := by
  have h0 := h.projPoly_ne_zero 0
  have hpos : p ^ k + 1 ≠ 0 := by omega
  rwa [zero_pow hpos, mul_zero, zero_add, zero_add] at h0

/-- A `Fact (Nat.Prime p)` instance extracted from `IsTaniguchiParam`. -/
theorem fact_prime (h : IsTaniguchiParam p m k F α a b) : Fact (Nat.Prime p) := ⟨h.prime⟩

/-- Characteristic `p` of `F` extracted from `IsTaniguchiParam`. -/
theorem charP (h : IsTaniguchiParam p m k F α a b) : CharP F p := by
  obtain ⟨n, hq, hcard⟩ := FiniteField.card F (ringChar F)
  have hpn : p ^ m = (ringChar F) ^ (n : ℕ) := h.card_eq.symm.trans hcard
  have hdvd : p ∣ (ringChar F) ^ (n : ℕ) := hpn ▸ dvd_pow_self p (by have := h.pos_m; omega)
  have hpq : p = ringChar F :=
    ((hq.dvd_iff_eq h.prime.ne_one).mp (h.prime.dvd_of_dvd_pow hdvd)).symm
  rw [hpq]
  exact ringChar.charP F

/-- Frobenius identity `(x + y) ^ (p ^ r) = x ^ (p ^ r) + y ^ (p ^ r)` in `F`. -/
theorem add_pow_prime_pow (h : IsTaniguchiParam p m k F α a b) (r : ℕ) (x y : F) :
    (x + y) ^ (p ^ r) = x ^ (p ^ r) + y ^ (p ^ r) := by
  have := h.fact_prime
  have := h.charP
  exact add_pow_char_pow x y p r

/-- Iterated Frobenius identity `x ^ (p ^ m) = x` in `F`. -/
theorem pow_prime_pow_m (h : IsTaniguchiParam p m k F α a b) (x : F) :
    x ^ (p ^ m) = x := by
  rw [← h.card_eq]
  exact FiniteField.pow_card x

/-- Iterated Frobenius identity `x ^ (p ^ (c * m)) = x` in `F`. -/
theorem pow_prime_pow_mul_m (h : IsTaniguchiParam p m k F α a b) (c : ℕ) (x : F) :
    x ^ (p ^ (c * m)) = x := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.succ_mul, pow_add, pow_mul, ih, h.pow_prime_pow_m]

/-- Sign invariance `(-x) ^ (p ^ r) = -(x ^ (p ^ r))` in characteristic `p`. -/
theorem neg_pow_prime_pow (h : IsTaniguchiParam p m k F α a b) (r : ℕ) (x : F) :
    (-x) ^ (p ^ r) = -(x ^ (p ^ r)) := by
  rcases h.prime.eq_two_or_odd with hp2 | hodd
  · subst hp2
    rw [@CharTwo.neg_eq F _ h.charP, @CharTwo.neg_eq F _ h.charP]
  · exact (Odd.pow (Nat.odd_iff.mpr hodd) (n := r)).neg_pow x

/-- Even-exponent sign invariance `(-x) ^ (p ^ r + 1) = x ^ (p ^ r + 1)` in characteristic `p`. -/
theorem neg_pow_prime_pow_add_one (h : IsTaniguchiParam p m k F α a b) (r : ℕ) (x : F) :
    (-x) ^ (p ^ r + 1) = x ^ (p ^ r + 1) := by
  rw [pow_succ, h.neg_pow_prime_pow]
  ring

end IsTaniguchiParam

private lemma zmod_cast_pow_prime_pow {p : ℕ} [Fact (Nat.Prime p)] {F : Type*} [Field F]
    [CharP F p] (r : ℕ) (c : ZMod p) : (ZMod.cast c : F) ^ (p ^ r) = (ZMod.cast c : F) := by
  have hc : c ^ (p ^ r) = c := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
  calc
    (ZMod.cast c : F) ^ (p ^ r)
        = ZMod.castHom dvd_rfl F (c ^ (p ^ r)) := by rw [map_pow]; rfl
    _ = ZMod.cast c := by rw [hc]; rfl

/-- `ZMod p`-linear Frobenius automorphism `x ↦ x ^ (p ^ r)` on a finite field `F` of
characteristic `p` and order `p ^ m`. -/
def frobeniusPowLinearEquiv {p m : ℕ} [Fact (Nat.Prime p)] (F : Type*) [Field F]
    [Fintype F] [CharP F p] [Algebra (ZMod p) F] (hcard : Fintype.card F = p ^ m) (hm : 0 < m)
    (r : ℕ) : F ≃ₗ[ZMod p] F where
  toFun x := x ^ (p ^ r)
  invFun x := x ^ (p ^ (m - r % m))
  left_inv x := by
    have hpow_m : ∀ z : F, z ^ (p ^ m) = z := fun z ↦ by rw [← hcard]; exact FiniteField.pow_card z
    have hmod : x ^ (p ^ r) = x ^ (p ^ (r % m)) := by
      conv_lhs => rw [← Nat.div_add_mod r m]
      rw [pow_add, mul_comm (p ^ (m * (r / m))), pow_mul]
      have hmul_m : ∀ c : ℕ, ∀ z : F, z ^ (p ^ (m * c)) = z := by
        intro c z; induction c with
        | zero => simp
        | succ c ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hpow_m]
      rw [hmul_m]
    change (x ^ (p ^ r)) ^ (p ^ (m - r % m)) = x
    rw [hmod, ← pow_mul, ← pow_add, Nat.add_sub_cancel' (Nat.mod_lt r hm).le, hpow_m]
  right_inv x := by
    have hpow_m : ∀ z : F, z ^ (p ^ m) = z := fun z ↦ by rw [← hcard]; exact FiniteField.pow_card z
    have hmod : ∀ z : F, z ^ (p ^ r) = z ^ (p ^ (r % m)) := by
      intro z
      conv_lhs => rw [← Nat.div_add_mod r m]
      rw [pow_add, mul_comm (p ^ (m * (r / m))), pow_mul]
      have hmul_m : ∀ c : ℕ, ∀ w : F, w ^ (p ^ (m * c)) = w := by
        intro c w; induction c with
        | zero => simp
        | succ c ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hpow_m]
      rw [hmul_m]
    change (x ^ (p ^ (m - r % m))) ^ (p ^ r) = x
    rw [hmod, ← pow_mul, ← pow_add, Nat.sub_add_cancel (Nat.mod_lt r hm).le, hpow_m]
  map_add' x y := add_pow_char_pow x y p r
  map_smul' c x := by
    have halg : algebraMap (ZMod p) F c = (ZMod.algebra F p).algebraMap c := by
      congr 1; exact Subsingleton.elim _ _
    simp only [Algebra.smul_def, halg, mul_pow, RingHom.id_apply]
    exact congrArg (· * x ^ (p ^ r)) (zmod_cast_pow_prime_pow (F := F) r c)

@[simp, grind =] theorem frobeniusPowLinearEquiv_apply {p m : ℕ} [Fact (Nat.Prime p)] (F : Type*)
    [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F] (hcard : Fintype.card F = p ^ m)
    (hm : 0 < m) (r : ℕ) (x : F) :
    frobeniusPowLinearEquiv F hcard hm r x = x ^ (p ^ r) := rfl

/-- Carrier `F × F` equipped with the isotopic Taniguchi pre-semifield multiplication
`T(p^k, α, a, b)` from Eq. `(eq:tanidef)`:
`(x, y) ∘ (u, v) = (x^q u + α^(q^2) x u^q - a(x v^q - α^q u y^q) - b(y^q v + α y v^q),`
`x v^(q^2) + y^(q^2) u)`. -/
@[ext]
structure TaniguchiMul (F : Type*) (p k : ℕ) (α a b : F) where
  /-- Underlying pair `(x, y) ∈ F × F`. -/
  toProd : F × F

namespace TaniguchiMul

variable {F : Type*} {p k : ℕ} {α a b : F}

instance [AddCommGroup F] : AddCommGroup (TaniguchiMul F p k α a b) where
  add z₁ z₂ := ⟨z₁.toProd + z₂.toProd⟩
  add_assoc z₁ z₂ z₃ := by ext <;> exact add_assoc _ _ _
  zero := ⟨0⟩
  zero_add z := by ext <;> exact zero_add _
  add_zero z := by ext <;> exact add_zero _
  nsmul n z := ⟨n • z.toProd⟩
  nsmul_zero z := by ext <;> exact zero_nsmul _
  nsmul_succ n z := by ext <;> exact succ_nsmul _ _
  neg z := ⟨-z.toProd⟩
  zsmul n z := ⟨n • z.toProd⟩
  zsmul_zero' z := by ext <;> exact zero_zsmul _
  zsmul_succ' n z := by
    ext
    · change ((n + 1 : ℤ) • z.toProd.1) = (n : ℤ) • z.toProd.1 + z.toProd.1
      rw [add_zsmul, one_zsmul]
    · change ((n + 1 : ℤ) • z.toProd.2) = (n : ℤ) • z.toProd.2 + z.toProd.2
      rw [add_zsmul, one_zsmul]
  zsmul_neg' n z := by
    ext
    · change (Int.negSucc n • z.toProd.1) = -(((n + 1 : ℕ) : ℤ) • z.toProd.1)
      rw [Int.negSucc_eq, neg_smul, Nat.cast_add, Nat.cast_one]
    · change (Int.negSucc n • z.toProd.2) = -(((n + 1 : ℕ) : ℤ) • z.toProd.2)
      rw [Int.negSucc_eq, neg_smul, Nat.cast_add, Nat.cast_one]
  neg_add_cancel z := by ext <;> exact neg_add_cancel _
  add_comm z₁ z₂ := by ext <;> exact add_comm _ _

instance [Ring F] [Nontrivial F] : Nontrivial (TaniguchiMul F p k α a b) where
  exists_pair_ne := ⟨⟨(0, 0)⟩, ⟨(1, 0)⟩, fun h ↦ zero_ne_one (congrArg (fun z ↦ z.toProd.1) h)⟩

instance [Fintype F] : Fintype (TaniguchiMul F p k α a b) :=
  Fintype.ofEquiv (F × F) ⟨fun z ↦ ⟨z⟩, TaniguchiMul.toProd, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance {R : Type*} [Semiring R] [AddCommGroup F] [Module R F] :
    Module R (TaniguchiMul F p k α a b) where
  smul r z := ⟨r • z.toProd⟩
  one_smul z := by ext <;> exact one_smul _ _
  mul_smul r s z := by ext <;> exact mul_smul _ _ _
  smul_zero r := by ext <;> exact smul_zero _
  smul_add r z₁ z₂ := by ext <;> exact smul_add _ _ _
  add_smul r s z := by ext <;> exact add_smul _ _ _
  zero_smul z := by ext <;> exact zero_smul _ _

/-- `R`-linear equivalence identifying `TaniguchiMul F p k α a b` with `F × F`. -/
def toProdLinearEquiv (R : Type*) [Semiring R] [AddCommGroup F] [Module R F] :
    TaniguchiMul F p k α a b ≃ₗ[R] (F × F) where
  toFun := TaniguchiMul.toProd
  invFun z := ⟨z⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem toProdLinearEquiv_apply (R : Type*) [Semiring R] [AddCommGroup F]
    [Module R F] (z : TaniguchiMul F p k α a b) :
    toProdLinearEquiv R z = z.toProd := rfl
@[simp, grind =] theorem toProdLinearEquiv_symm_apply (R : Type*) [Semiring R] [AddCommGroup F]
    [Module R F] (z : F × F) :
    (toProdLinearEquiv (F := F) (p := p) (k := k) (α := α) (a := a) (b := b) R).symm z =
      ⟨z⟩ := rfl

@[simp, grind =] theorem toProd_zero [AddCommGroup F] :
    (0 : TaniguchiMul F p k α a b).toProd = 0 := rfl
@[simp, grind =] theorem toProd_add [AddCommGroup F] (z₁ z₂ : TaniguchiMul F p k α a b) :
    (z₁ + z₂).toProd = z₁.toProd + z₂.toProd := rfl
@[simp, grind =] theorem toProd_neg [AddCommGroup F] (z : TaniguchiMul F p k α a b) :
    (-z).toProd = -z.toProd := rfl
@[simp, grind =] theorem toProd_sub [AddCommGroup F] (z₁ z₂ : TaniguchiMul F p k α a b) :
    (z₁ - z₂).toProd = z₁.toProd - z₂.toProd := by
  rw [sub_eq_add_neg, toProd_add, toProd_neg, sub_eq_add_neg]
@[simp, grind =] theorem toProd_smul {R : Type*} [Semiring R] [AddCommGroup F] [Module R F]
    (r : R) (z : TaniguchiMul F p k α a b) :
    (r • z).toProd = r • z.toProd := rfl

instance [CommRing F] : Mul (TaniguchiMul F p k α a b) where
  mul z₁ z₂ :=
    let x := z₁.toProd.1
    let y := z₁.toProd.2
    let u := z₂.toProd.1
    let v := z₂.toProd.2
    let q := p ^ k
    let q2 := p ^ (2 * k)
    ⟨(x ^ q * u + α ^ q2 * x * u ^ q - a * (x * v ^ q - α ^ q * u * y ^ q) -
        b * (y ^ q * v + α * y * v ^ q),
      x * v ^ q2 + y ^ q2 * u)⟩

theorem mul_def [CommRing F] (z₁ z₂ : TaniguchiMul F p k α a b) :
    z₁ * z₂ =
      ⟨(z₁.toProd.1 ^ (p ^ k) * z₂.toProd.1 +
          α ^ (p ^ (2 * k)) * z₁.toProd.1 * z₂.toProd.1 ^ (p ^ k) -
          a * (z₁.toProd.1 * z₂.toProd.2 ^ (p ^ k) -
            α ^ (p ^ k) * z₂.toProd.1 * z₁.toProd.2 ^ (p ^ k)) -
          b * (z₁.toProd.2 ^ (p ^ k) * z₂.toProd.2 + α * z₁.toProd.2 * z₂.toProd.2 ^ (p ^ k)),
        z₁.toProd.1 * z₂.toProd.2 ^ (p ^ (2 * k)) +
          z₁.toProd.2 ^ (p ^ (2 * k)) * z₂.toProd.1)⟩ :=
  rfl

@[simp, grind =] theorem toProd_mul_fst [CommRing F] (z₁ z₂ : TaniguchiMul F p k α a b) :
    (z₁ * z₂).toProd.1 =
      z₁.toProd.1 ^ (p ^ k) * z₂.toProd.1 +
        α ^ (p ^ (2 * k)) * z₁.toProd.1 * z₂.toProd.1 ^ (p ^ k) -
        a * (z₁.toProd.1 * z₂.toProd.2 ^ (p ^ k) -
          α ^ (p ^ k) * z₂.toProd.1 * z₁.toProd.2 ^ (p ^ k)) -
        b * (z₁.toProd.2 ^ (p ^ k) * z₂.toProd.2 + α * z₁.toProd.2 * z₂.toProd.2 ^ (p ^ k)) :=
  rfl

@[simp, grind =] theorem toProd_mul_snd [CommRing F] (z₁ z₂ : TaniguchiMul F p k α a b) :
    (z₁ * z₂).toProd.2 =
      z₁.toProd.1 * z₂.toProd.2 ^ (p ^ (2 * k)) +
        z₁.toProd.2 ^ (p ^ (2 * k)) * z₂.toProd.1 :=
  rfl

/-- Non-unital nonassociative ring structure on `TaniguchiMul F p k α a b` over a field `F` of
characteristic `p`. -/
instance instNonUnitalNonAssocRing [Field F] [Fact (Nat.Prime p)] [CharP F p] :
    NonUnitalNonAssocRing (TaniguchiMul F p k α a b) where
  toAddCommGroup := inferInstance
  left_distrib z₁ z₂ z₃ := by
    ext
    · simp only [toProd_mul_fst, toProd_add, Prod.fst_add, Prod.snd_add, add_pow_char_pow]
      ring
    · simp only [toProd_mul_snd, toProd_add, Prod.fst_add, Prod.snd_add, add_pow_char_pow]
      ring
  right_distrib z₁ z₂ z₃ := by
    ext
    · simp only [toProd_mul_fst, toProd_add, Prod.fst_add, Prod.snd_add, add_pow_char_pow]
      ring
    · simp only [toProd_mul_snd, toProd_add, Prod.fst_add, Prod.snd_add, add_pow_char_pow]
      ring
  zero_mul z := by
    have hq : p ^ k ≠ 0 := pow_ne_zero k (Fact.out : Nat.Prime p).ne_zero
    have hq2 : p ^ (2 * k) ≠ 0 := pow_ne_zero (2 * k) (Fact.out : Nat.Prime p).ne_zero
    ext <;> simp [zero_pow hq, zero_pow hq2]
  mul_zero z := by
    have hq : p ^ k ≠ 0 := pow_ne_zero k (Fact.out : Nat.Prime p).ne_zero
    have hq2 : p ^ (2 * k) ≠ 0 := pow_ne_zero (2 * k) (Fact.out : Nat.Prime p).ne_zero
    ext <;> simp [zero_pow hq, zero_pow hq2]

instance instIsScalarTowerZMod [Field F] [Fact (Nat.Prime p)] [CharP F p] [Algebra (ZMod p) F] :
    IsScalarTower (ZMod p) (TaniguchiMul F p k α a b) (TaniguchiMul F p k α a b) where
  smul_assoc r z₁ z₂ := by
    have hr : (algebraMap (ZMod p) F r) ^ (p ^ k) = algebraMap (ZMod p) F r := by
      have h : ∀ n : ℕ, r ^ (p ^ n) = r := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
      rw [← map_pow, h k]
    have hr2 : (algebraMap (ZMod p) F r) ^ (p ^ (2 * k)) = algebraMap (ZMod p) F r := by
      have h : ∀ n : ℕ, r ^ (p ^ n) = r := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
      rw [← map_pow, h (2 * k)]
    ext
    · simp only [smul_eq_mul, toProd_smul, toProd_mul_fst, Prod.smul_fst, Prod.smul_snd]
      simp only [Algebra.smul_def, mul_pow, hr]
      ring
    · simp only [smul_eq_mul, toProd_smul, toProd_mul_snd, Prod.smul_fst, Prod.smul_snd]
      simp only [Algebra.smul_def, mul_pow, hr2]
      ring

instance instSMulCommClassZMod [Field F] [Fact (Nat.Prime p)] [CharP F p] [Algebra (ZMod p) F] :
    SMulCommClass (ZMod p) (TaniguchiMul F p k α a b) (TaniguchiMul F p k α a b) where
  smul_comm r z₁ z₂ := by
    have hr : (algebraMap (ZMod p) F r) ^ (p ^ k) = algebraMap (ZMod p) F r := by
      have h : ∀ n : ℕ, r ^ (p ^ n) = r := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
      rw [← map_pow, h k]
    have hr2 : (algebraMap (ZMod p) F r) ^ (p ^ (2 * k)) = algebraMap (ZMod p) F r := by
      have h : ∀ n : ℕ, r ^ (p ^ n) = r := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
      rw [← map_pow, h (2 * k)]
    ext
    · simp only [smul_eq_mul, toProd_smul, toProd_mul_fst, Prod.smul_fst, Prod.smul_snd]
      simp only [Algebra.smul_def, mul_pow, hr]
      ring
    · simp only [smul_eq_mul, toProd_smul, toProd_mul_snd, Prod.smul_fst, Prod.smul_snd]
      simp only [Algebra.smul_def, mul_pow, hr2]
      ring

/-- Every `TaniguchiMul F p k α a b` with admissible parameters `IsTaniguchiParam p m k F α a b`
has no zero divisors. -/
theorem noZeroDivisors_of_param {m : ℕ} [Field F] [Fintype F]
    (hp : IsTaniguchiParam p m k F α a b) :
    NoZeroDivisors (TaniguchiMul F p k α a b) := by
  refine ⟨fun {z₁ z₂} hmul ↦ ?_⟩
  by_cases hz₂ : z₂ = 0
  · exact Or.inr hz₂
  left
  rcases z₁ with ⟨⟨x, y⟩⟩
  rcases z₂ with ⟨⟨u, v⟩⟩
  have h1 : x ^ (p ^ k) * u + α ^ (p ^ (2 * k)) * x * u ^ (p ^ k) -
      a * (x * v ^ (p ^ k) - α ^ (p ^ k) * u * y ^ (p ^ k)) -
      b * (y ^ (p ^ k) * v + α * y * v ^ (p ^ k)) = 0 :=
    congrArg (fun z ↦ z.toProd.1) hmul
  have h2 : x * v ^ (p ^ (2 * k)) + y ^ (p ^ (2 * k)) * u = 0 :=
    congrArg (fun z ↦ z.toProd.2) hmul
  have hq_pos : 0 < p ^ k := Nat.pow_pos hp.prime.pos
  have hq2_pos : 0 < p ^ (2 * k) := Nat.pow_pos hp.prime.pos
  by_cases hv : v = 0
  · have hu : u ≠ 0 := fun hu0 ↦ hz₂ (by ext <;> simp [hu0, hv])
    rw [hv, zero_pow hq2_pos.ne', mul_zero, zero_add] at h2
    have hy : y = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h2).resolve_right hu)
    rw [hy, hv, zero_pow hq_pos.ne'] at h1
    simp only [mul_zero, sub_zero, add_zero] at h1
    have hx : x = 0 := by
      by_contra hx0
      have hxu : (x / u) ^ (p ^ k - 1) = -α ^ (p ^ (2 * k)) := by
        have hmul_eq : x ^ (p ^ k) * u = -(α ^ (p ^ (2 * k)) * x * u ^ (p ^ k)) :=
          eq_neg_of_add_eq_zero_left h1
        have hpow_split : x ^ (p ^ k) = x ^ (p ^ k - 1) * x := by
          rw [← pow_succ, Nat.sub_add_cancel hq_pos]
        have hpow_u : u ^ (p ^ k) = u ^ (p ^ k - 1) * u := by
          rw [← pow_succ, Nat.sub_add_cancel hq_pos]
        rw [div_pow, div_eq_iff (pow_ne_zero _ hu)]
        apply mul_right_cancel₀ hx0
        apply mul_right_cancel₀ hu
        calc
          x ^ (p ^ k - 1) * x * u = x ^ (p ^ k) * u := by rw [hpow_split]
          _ = -(α ^ (p ^ (2 * k)) * x * u ^ (p ^ k)) := hmul_eq
          _ = -α ^ (p ^ (2 * k)) * (u ^ (p ^ k - 1) * u) * x := by rw [hpow_u]; ring
          _ = -α ^ (p ^ (2 * k)) * u ^ (p ^ k - 1) * x * u := by ring
      have h2k_le : 2 * k ≤ 2 * m := by have := hp.k_le_sub_one; omega
      let c := (x / u) ^ (p ^ (2 * m - 2 * k))
      have hc : c ^ (p ^ k - 1) = -α := by
        have hexp : p ^ (2 * k) * p ^ (2 * m - 2 * k) = p ^ (2 * m) := by
          rw [← pow_add, Nat.add_sub_cancel' h2k_le]
        calc
          c ^ (p ^ k - 1)
              = ((x / u) ^ (p ^ k - 1)) ^ (p ^ (2 * m - 2 * k)) := by
                dsimp [c]; rw [← pow_mul, mul_comm, pow_mul]
          _ = (-α ^ (p ^ (2 * k))) ^ (p ^ (2 * m - 2 * k)) := by rw [hxu]
          _ = -((α ^ (p ^ (2 * k))) ^ (p ^ (2 * m - 2 * k))) :=
                hp.neg_pow_prime_pow (2 * m - 2 * k) _
          _ = -(α ^ (p ^ (2 * k) * p ^ (2 * m - 2 * k))) := by rw [← pow_mul]
          _ = -(α ^ (p ^ (2 * m))) := by rw [hexp]
          _ = -α := by rw [hp.pow_prime_pow_mul_m 2 α]
      exact hp.not_pow_sub_one c hc
    ext <;> simp [hx, hy]
  · have hq3 : p ^ (3 * k) = p ^ (2 * k) * p ^ k := by
      rw [← pow_add, show 2 * k + k = 3 * k by omega]
    have hq2_sq : p ^ (2 * k) = p ^ k * p ^ k := by
      rw [← pow_add, two_mul]
    have hq_q2 : p ^ k * p ^ (2 * k) = p ^ (3 * k) := by rw [hq3, mul_comm]
    let s := y / v
    let t := u / v
    have hy_eq : y = s * v := (div_mul_cancel₀ y hv).symm
    have hu_eq : u = t * v := (div_mul_cancel₀ u hv).symm
    have hx_eq : x = -s ^ (p ^ (2 * k)) * t * v := by
      have hx_div : x = -(y ^ (p ^ (2 * k)) * u) / v ^ (p ^ (2 * k)) :=
        eq_div_of_mul_eq (pow_ne_zero _ hv) (eq_neg_of_add_eq_zero_left h2)
      rw [hx_div, hy_eq, hu_eq, mul_pow, div_eq_iff (pow_ne_zero _ hv)]
      ring
    by_cases hs : s = 0
    · have hy0 : y = 0 := by rw [hy_eq, hs, zero_mul]
      have hx0 : x = 0 := by rw [hx_eq, hs, zero_pow hq2_pos.ne', neg_zero, zero_mul, zero_mul]
      ext <;> simp [hx0, hy0]
    · exfalso
      let A := s ^ (p ^ k - 1) + α
      have hA : A ≠ 0 := by
        intro hA0
        exact hp.not_pow_sub_one s (eq_neg_of_add_eq_zero_left hA0)
      have hsA : s ^ (p ^ k) + α * s = s * A := by
        dsimp [A]
        rw [mul_add, ← pow_succ', Nat.sub_add_cancel hq_pos]
        ring
      have hsA_q : s ^ (p ^ (2 * k)) + α ^ (p ^ k) * s ^ (p ^ k) = s ^ (p ^ k) * A ^ (p ^ k) := by
        have h := congrArg (fun z : F ↦ z ^ (p ^ k)) hsA
        rw [hp.add_pow_prime_pow k, mul_pow, mul_pow, ← pow_mul, ← hq2_sq] at h
        exact h
      have hsA_q2 :
          s ^ (p ^ (3 * k)) + α ^ (p ^ (2 * k)) * s ^ (p ^ (2 * k)) =
            s ^ (p ^ (2 * k)) * A ^ (p ^ (2 * k)) := by
        have h := congrArg (fun z : F ↦ z ^ (p ^ k)) hsA_q
        rw [hp.add_pow_prime_pow k, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
          ← pow_mul, ← hq3, ← hq2_sq] at h
        exact h
      have hxq : x ^ (p ^ k) = -s ^ (p ^ (3 * k)) * t ^ (p ^ k) * v ^ (p ^ k) := by
        have h1' : x = -(s ^ (p ^ (2 * k)) * t * v) := by rw [hx_eq]; ring
        rw [h1', hp.neg_pow_prime_pow k, mul_pow, mul_pow, ← pow_mul, ← hq3]
        ring
      have hbig : -v ^ (p ^ k + 1) * A *
          (t ^ (p ^ k + 1) * s ^ (p ^ (2 * k)) * A ^ (p ^ (2 * k) - 1) -
            a * t * s ^ (p ^ k) * A ^ (p ^ k - 1) + b * s) = 0 := by
        have hA_q : A ^ (p ^ k) = A * A ^ (p ^ k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hq_pos]
        have hA_q2 : A ^ (p ^ (2 * k)) = A * A ^ (p ^ (2 * k) - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hq2_pos]
        have hv_q : v ^ (p ^ k + 1) = v ^ (p ^ k) * v := pow_succ v (p ^ k)
        have ht_q : t ^ (p ^ k + 1) = t ^ (p ^ k) * t := pow_succ t (p ^ k)
        calc
          -v ^ (p ^ k + 1) * A *
              (t ^ (p ^ k + 1) * s ^ (p ^ (2 * k)) * A ^ (p ^ (2 * k) - 1) -
                a * t * s ^ (p ^ k) * A ^ (p ^ k - 1) + b * s)
              = -v ^ (p ^ k + 1) * t ^ (p ^ k + 1) *
                  (s ^ (p ^ (2 * k)) * (A * A ^ (p ^ (2 * k) - 1))) +
                  a * t * v ^ (p ^ k + 1) * (s ^ (p ^ k) * (A * A ^ (p ^ k - 1))) -
                  b * v ^ (p ^ k + 1) * (s * A) := by ring
          _ = -v ^ (p ^ k + 1) * t ^ (p ^ k + 1) * (s ^ (p ^ (2 * k)) * A ^ (p ^ (2 * k))) +
                a * t * v ^ (p ^ k + 1) * (s ^ (p ^ k) * A ^ (p ^ k)) -
                b * v ^ (p ^ k + 1) * (s * A) := by rw [← hA_q2, ← hA_q]
          _ = -v ^ (p ^ k + 1) * t ^ (p ^ k + 1) *
                (s ^ (p ^ (3 * k)) + α ^ (p ^ (2 * k)) * s ^ (p ^ (2 * k))) +
                a * t * v ^ (p ^ k + 1) * (s ^ (p ^ (2 * k)) + α ^ (p ^ k) * s ^ (p ^ k)) -
                b * v ^ (p ^ k + 1) * (s ^ (p ^ k) + α * s) := by rw [hsA_q2, hsA_q, hsA]
          _ = x ^ (p ^ k) * u + α ^ (p ^ (2 * k)) * x * u ^ (p ^ k) -
                a * (x * v ^ (p ^ k) - α ^ (p ^ k) * u * y ^ (p ^ k)) -
                b * (y ^ (p ^ k) * v + α * y * v ^ (p ^ k)) := by
              rw [hxq, hx_eq, hy_eq, hu_eq, hv_q, ht_q, mul_pow, mul_pow]
              ring
          _ = 0 := h1
      have hfactor : t ^ (p ^ k + 1) * s ^ (p ^ (2 * k)) * A ^ (p ^ (2 * k) - 1) -
          a * t * s ^ (p ^ k) * A ^ (p ^ k - 1) + b * s = 0 := by
        have hnz : -v ^ (p ^ k + 1) * A ≠ 0 :=
          mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hv)) hA
        exact (mul_eq_zero.mp hbig).resolve_left hnz
      let w := -t * s ^ (p ^ k - 1) * A ^ (p ^ k - 1)
      have hw_root : s * (w ^ (p ^ k + 1) + a * w + b) = 0 := by
        have h1_w : w = -(t * s ^ (p ^ k - 1) * A ^ (p ^ k - 1)) := by dsimp [w]; ring
        have hw_pow : w ^ (p ^ k + 1) =
            t ^ (p ^ k + 1) * (s ^ (p ^ k - 1)) ^ (p ^ k + 1) *
              (A ^ (p ^ k - 1)) ^ (p ^ k + 1) := by
          rw [h1_w, hp.neg_pow_prime_pow_add_one k, mul_pow, mul_pow]
        have hsub_mul : (p ^ k - 1) * (p ^ k + 1) = p ^ (2 * k) - 1 := by
          have h1' : (p ^ k - 1) * (p ^ k + 1) = p ^ k * p ^ k - 1 := by
            rw [Nat.sub_mul, one_mul, Nat.mul_add, mul_one]; omega
          rw [h1', ← pow_add, two_mul]
        have hs_exp : s * (s ^ (p ^ k - 1)) ^ (p ^ k + 1) = s ^ (p ^ (2 * k)) := by
          calc
            s * (s ^ (p ^ k - 1)) ^ (p ^ k + 1)
                = s ^ 1 * s ^ ((p ^ k - 1) * (p ^ k + 1)) := by rw [pow_one, ← pow_mul]
            _ = s ^ (1 + (p ^ k - 1) * (p ^ k + 1)) := by rw [← pow_add]
            _ = s ^ (1 + (p ^ (2 * k) - 1)) := by rw [hsub_mul]
            _ = s ^ (p ^ (2 * k)) := by rw [Nat.add_sub_cancel' hq2_pos]
        have hA_exp : (A ^ (p ^ k - 1)) ^ (p ^ k + 1) = A ^ (p ^ (2 * k) - 1) := by
          rw [← pow_mul, hsub_mul]
        have hs_mid : s * (a * w) = -a * t * s ^ (p ^ k) * A ^ (p ^ k - 1) := by
          dsimp [w]
          calc
            s * (a * (-t * s ^ (p ^ k - 1) * A ^ (p ^ k - 1)))
                = -a * t * (s * s ^ (p ^ k - 1)) * A ^ (p ^ k - 1) := by ring
            _ = -a * t * s ^ (p ^ k) * A ^ (p ^ k - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hq_pos]
        calc
          s * (w ^ (p ^ k + 1) + a * w + b)
              = s * w ^ (p ^ k + 1) + s * (a * w) + b * s := by ring
          _ = t ^ (p ^ k + 1) * (s * (s ^ (p ^ k - 1)) ^ (p ^ k + 1)) *
                (A ^ (p ^ k - 1)) ^ (p ^ k + 1) +
                (-a * t * s ^ (p ^ k) * A ^ (p ^ k - 1)) + b * s := by
              rw [hw_pow, hs_mid]; ring
          _ = t ^ (p ^ k + 1) * s ^ (p ^ (2 * k)) * A ^ (p ^ (2 * k) - 1) -
                a * t * s ^ (p ^ k) * A ^ (p ^ k - 1) + b * s := by
              rw [hs_exp, hA_exp]; ring
          _ = 0 := hfactor
      exact hp.projPoly_ne_zero w ((mul_eq_zero.mp hw_root).resolve_left hs)

/-- Every `TaniguchiMul F p k α a b` with admissible parameters `IsTaniguchiParam p m k F α a b`
is a finite pre-semifield. -/
theorem isPresemifield {m : ℕ} [Field F] [Fintype F] [Fact (Nat.Prime p)] [CharP F p]
    (hp : IsTaniguchiParam p m k F α a b) :
    IsPresemifield (TaniguchiMul F p k α a b) :=
  ⟨inferInstance, inferInstance, noZeroDivisors_of_param hp⟩

end TaniguchiMul

/-- Original Taniguchi pre-semifield multiplication on `F × F` prior to the Frobenius change of
variables (Section 2, display before Eq. `(eq:tanidef)`):
`(x, y) * (u, v) = ((x^q u + α x u^q)^(q^2) - a(x^q v - α u^q y)^q - b(y^q v + α y v^q),`
`x v + y u)`. -/
@[ext]
structure TaniguchiOrigMul (F : Type*) (p k : ℕ) (α a b : F) where
  /-- Underlying pair `(x, y) ∈ F × F`. -/
  toProd : F × F

namespace TaniguchiOrigMul

variable {F : Type*} {p k : ℕ} {α a b : F}

instance [AddCommGroup F] : AddCommGroup (TaniguchiOrigMul F p k α a b) where
  add z₁ z₂ := ⟨z₁.toProd + z₂.toProd⟩
  add_assoc z₁ z₂ z₃ := by ext <;> exact add_assoc _ _ _
  zero := ⟨0⟩
  zero_add z := by ext <;> exact zero_add _
  add_zero z := by ext <;> exact add_zero _
  nsmul n z := ⟨n • z.toProd⟩
  nsmul_zero z := by ext <;> exact zero_nsmul _
  nsmul_succ n z := by ext <;> exact succ_nsmul _ _
  neg z := ⟨-z.toProd⟩
  zsmul n z := ⟨n • z.toProd⟩
  zsmul_zero' z := by ext <;> exact zero_zsmul _
  zsmul_succ' n z := by
    ext
    · change ((n + 1 : ℤ) • z.toProd.1) = (n : ℤ) • z.toProd.1 + z.toProd.1
      rw [add_zsmul, one_zsmul]
    · change ((n + 1 : ℤ) • z.toProd.2) = (n : ℤ) • z.toProd.2 + z.toProd.2
      rw [add_zsmul, one_zsmul]
  zsmul_neg' n z := by
    ext
    · change (Int.negSucc n • z.toProd.1) = -(((n + 1 : ℕ) : ℤ) • z.toProd.1)
      rw [Int.negSucc_eq, neg_smul, Nat.cast_add, Nat.cast_one]
    · change (Int.negSucc n • z.toProd.2) = -(((n + 1 : ℕ) : ℤ) • z.toProd.2)
      rw [Int.negSucc_eq, neg_smul, Nat.cast_add, Nat.cast_one]
  neg_add_cancel z := by ext <;> exact neg_add_cancel _
  add_comm z₁ z₂ := by ext <;> exact add_comm _ _

instance {R : Type*} [Semiring R] [AddCommGroup F] [Module R F] :
    Module R (TaniguchiOrigMul F p k α a b) where
  smul r z := ⟨r • z.toProd⟩
  one_smul z := by ext <;> exact one_smul _ _
  mul_smul r s z := by ext <;> exact mul_smul _ _ _
  smul_zero r := by ext <;> exact smul_zero _
  smul_add r z₁ z₂ := by ext <;> exact smul_add _ _ _
  add_smul r s z := by ext <;> exact add_smul _ _ _
  zero_smul z := by ext <;> exact zero_smul _ _

@[simp, grind =] theorem toProd_add [AddCommGroup F] (z₁ z₂ : TaniguchiOrigMul F p k α a b) :
    (z₁ + z₂).toProd = z₁.toProd + z₂.toProd := rfl
@[simp, grind =] theorem toProd_smul {R : Type*} [Semiring R] [AddCommGroup F] [Module R F]
    (r : R) (z : TaniguchiOrigMul F p k α a b) :
    (r • z).toProd = r • z.toProd := rfl

instance [CommRing F] : Mul (TaniguchiOrigMul F p k α a b) where
  mul z₁ z₂ :=
    let x := z₁.toProd.1
    let y := z₁.toProd.2
    let u := z₂.toProd.1
    let v := z₂.toProd.2
    let q := p ^ k
    let q2 := p ^ (2 * k)
    ⟨((x ^ q * u + α * x * u ^ q) ^ q2 - a * (x ^ q * v - α * u ^ q * y) ^ q -
        b * (y ^ q * v + α * y * v ^ q),
      x * v + y * u)⟩

@[simp, grind =] theorem toProd_mul_fst [CommRing F] (z₁ z₂ : TaniguchiOrigMul F p k α a b) :
    (z₁ * z₂).toProd.1 =
      (z₁.toProd.1 ^ (p ^ k) * z₂.toProd.1 + α * z₁.toProd.1 * z₂.toProd.1 ^ (p ^ k)) ^
          (p ^ (2 * k)) -
        a * (z₁.toProd.1 ^ (p ^ k) * z₂.toProd.2 - α * z₂.toProd.1 ^ (p ^ k) * z₁.toProd.2) ^
          (p ^ k) -
        b * (z₁.toProd.2 ^ (p ^ k) * z₂.toProd.2 + α * z₁.toProd.2 * z₂.toProd.2 ^ (p ^ k)) :=
  rfl

@[simp, grind =] theorem toProd_mul_snd [CommRing F] (z₁ z₂ : TaniguchiOrigMul F p k α a b) :
    (z₁ * z₂).toProd.2 = z₁.toProd.1 * z₂.toProd.2 + z₁.toProd.2 * z₂.toProd.1 :=
  rfl

end TaniguchiOrigMul

/-- The original Taniguchi multiplication `TaniguchiOrigMul` and the normal form `TaniguchiMul`
from Eq. `(eq:tanidef)` are Albert isotopic over `ZMod p`. -/
theorem taniguchiOrigMul_areIsotopic_taniguchiMul {p m k : ℕ} {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] {α a b : F} (hp : IsTaniguchiParam p m k F α a b) :
    NonAssocRing.AreIsotopic (ZMod p) (TaniguchiOrigMul F p k α a b)
      (TaniguchiMul F p k α a b) := by
  have := hp.fact_prime
  have := hp.charP
  let φ := frobeniusPowLinearEquiv F hp.card_eq hp.pos_m (2 * k)
  let L : TaniguchiOrigMul F p k α a b ≃ₗ[ZMod p] TaniguchiMul F p k α a b :=
    { toFun := fun z ↦ ⟨(φ z.toProd.1, z.toProd.2)⟩
      invFun := fun z ↦ ⟨(φ.symm z.toProd.1, z.toProd.2)⟩
      left_inv := fun z ↦ by ext <;> simp
      right_inv := fun z ↦ by ext <;> simp
      map_add' := fun z₁ z₂ ↦ by ext <;> simp
      map_smul' := fun c z ↦ by ext <;> simp }
  let N : TaniguchiOrigMul F p k α a b ≃ₗ[ZMod p] TaniguchiMul F p k α a b :=
    { toFun := fun z ↦ ⟨(z.toProd.1, φ z.toProd.2)⟩
      invFun := fun z ↦ ⟨(z.toProd.1, φ.symm z.toProd.2)⟩
      left_inv := fun z ↦ by ext <;> simp
      right_inv := fun z ↦ by ext <;> simp
      map_add' := fun z₁ z₂ ↦ by ext <;> simp
      map_smul' := fun c z ↦ by ext <;> simp }
  refine ⟨{ left := L, right := L, out := N, map_mul' := ?_ }⟩
  rintro ⟨⟨x, y⟩⟩ ⟨⟨u, v⟩⟩
  have hq_q2 : ∀ z : F, (z ^ (p ^ k)) ^ (p ^ (2 * k)) = (z ^ (p ^ (2 * k))) ^ (p ^ k) := by
    intro z; rw [← pow_mul, mul_comm, pow_mul]
  ext
  · dsimp only [L, N, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [TaniguchiMul.toProd_mul_fst, TaniguchiOrigMul.toProd_mul_fst]
    dsimp [φ]
    have hterm1 : (x ^ (p ^ k) * u + α * x * u ^ (p ^ k)) ^ (p ^ (2 * k)) =
        (x ^ (p ^ (2 * k))) ^ (p ^ k) * u ^ (p ^ (2 * k)) +
          α ^ (p ^ (2 * k)) * x ^ (p ^ (2 * k)) * (u ^ (p ^ (2 * k))) ^ (p ^ k) := by
      rw [hp.add_pow_prime_pow (2 * k), mul_pow, mul_pow, mul_pow, hq_q2 x, hq_q2 u]
    have hterm2 : (x ^ (p ^ k) * v - α * u ^ (p ^ k) * y) ^ (p ^ k) =
        x ^ (p ^ (2 * k)) * v ^ (p ^ k) - α ^ (p ^ k) * u ^ (p ^ (2 * k)) * y ^ (p ^ k) := by
      rw [sub_eq_add_neg, hp.add_pow_prime_pow k, hp.neg_pow_prime_pow k, mul_pow, mul_pow,
        mul_pow, ← pow_mul, ← pow_mul, ← pow_add, two_mul, sub_eq_add_neg]
    rw [hterm1, hterm2]
  · dsimp only [L, N, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [TaniguchiMul.toProd_mul_snd, TaniguchiOrigMul.toProd_mul_snd]
    dsimp [φ]
    rw [hp.add_pow_prime_pow (2 * k), mul_pow, mul_pow]

/-! ### 3. Parameter Normalizations and Dual Isotopy (`Proposition prop:minus`) -/

section NormalizationAndDual

variable {p m k : ℕ} {F : Type*} [Field F] [Fintype F] {α a b : F}

/-- When `a ≠ 0`, setting `δ = a ^ (p ^ (m - k))` so `δ ^ (p ^ k) = a`, rescaling
`(α, a, b) ↦ (α, 1, b / δ ^ (p ^ k + 1))` preserves parameter admissibility. -/
theorem isTaniguchiParam_one_of_ne_zero (hp : IsTaniguchiParam p m k F α a b) (ha : a ≠ 0) :
    IsTaniguchiParam p m k F α 1 (b / (a ^ (p ^ (m - k))) ^ (p ^ k + 1)) := by
  let δ := a ^ (p ^ (m - k))
  have hδ : δ ≠ 0 := pow_ne_zero _ ha
  have hδq : δ ^ (p ^ k) = a := by
    have hk_le : k ≤ m := by have := hp.k_le_sub_one; omega
    dsimp [δ]
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hk_le, hp.pow_prime_pow_m]
  refine ⟨hp.prime, hp.pos_m, hp.card_eq, hp.one_le_k, hp.k_le_sub_one, hp.two_mul_k_ne,
    hp.not_pow_sub_one, fun x hroot ↦ ?_⟩
  have hδ_pow : δ ^ (p ^ k + 1) ≠ 0 := pow_ne_zero _ hδ
  have hmul := congrArg (fun z : F ↦ δ ^ (p ^ k + 1) * z) hroot
  simp only [mul_zero] at hmul
  have hexp : (δ * x) ^ (p ^ k + 1) + a * (δ * x) + b = 0 := by
    calc
      (δ * x) ^ (p ^ k + 1) + a * (δ * x) + b
          = δ ^ (p ^ k + 1) * x ^ (p ^ k + 1) + (δ ^ (p ^ k) * δ) * x +
              δ ^ (p ^ k + 1) * (b / δ ^ (p ^ k + 1)) := by
            rw [mul_pow, hδq, mul_div_cancel₀ _ hδ_pow]; ring
      _ = δ ^ (p ^ k + 1) * (x ^ (p ^ k + 1) + 1 * x + b / δ ^ (p ^ k + 1)) := by
            rw [pow_succ]; ring
      _ = 0 := hmul
  exact hp.projPoly_ne_zero (δ * x) hexp

/-- When `a ≠ 0`, `T(p^k, α, a, b)` is Albert isotopic over `ZMod p` to
`T(p^k, α, 1, b / (a ^ (p ^ (m - k))) ^ (p ^ k + 1))` (Section 2, parameter normalization). -/
theorem taniguchi_areIsotopic_one_of_ne_zero [Algebra (ZMod p) F]
    (hp : IsTaniguchiParam p m k F α a b) (ha : a ≠ 0) :
    NonAssocRing.AreIsotopic (ZMod p) (TaniguchiMul F p k α a b)
      (TaniguchiMul F p k α 1 (b / (a ^ (p ^ (m - k))) ^ (p ^ k + 1))) := by
  have := hp.fact_prime
  let δ := a ^ (p ^ (m - k))
  have hδ : δ ≠ 0 := pow_ne_zero _ ha
  have hδq : δ ^ (p ^ k) = a := by
    have hk_le : k ≤ m := by have := hp.k_le_sub_one; omega
    dsimp [δ]
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hk_le, hp.pow_prime_pow_m]
  have hδq2 : (δ ^ (p ^ (2 * k))) ≠ 0 := pow_ne_zero _ hδ
  let L : TaniguchiMul F p k α a b ≃ₗ[ZMod p]
      TaniguchiMul F p k α 1 (b / δ ^ (p ^ k + 1)) :=
    { toFun := fun z ↦ ⟨(z.toProd.1, δ * z.toProd.2)⟩
      invFun := fun z ↦ ⟨(z.toProd.1, δ⁻¹ * z.toProd.2)⟩
      left_inv := fun z ↦ by ext <;> simp [hδ]
      right_inv := fun z ↦ by ext <;> simp [hδ]
      map_add' := fun z₁ z₂ ↦ by ext <;> simp [mul_add]
      map_smul' := fun c z ↦ by ext <;> simp [Algebra.smul_def]; ring }
  let N : TaniguchiMul F p k α a b ≃ₗ[ZMod p]
      TaniguchiMul F p k α 1 (b / δ ^ (p ^ k + 1)) :=
    { toFun := fun z ↦ ⟨(z.toProd.1, δ ^ (p ^ (2 * k)) * z.toProd.2)⟩
      invFun := fun z ↦ ⟨(z.toProd.1, (δ ^ (p ^ (2 * k)))⁻¹ * z.toProd.2)⟩
      left_inv := fun z ↦ by ext <;> simp [hδq2]
      right_inv := fun z ↦ by ext <;> simp [hδq2]
      map_add' := fun z₁ z₂ ↦ by ext <;> simp [mul_add]
      map_smul' := fun c z ↦ by ext <;> simp [Algebra.smul_def]; ring }
  refine ⟨{ left := L, right := L, out := N, map_mul' := ?_ }⟩
  rintro ⟨⟨x, y⟩⟩ ⟨⟨u, v⟩⟩
  have hδ_pow : δ ^ (p ^ k + 1) ≠ 0 := pow_ne_zero _ hδ
  ext
  · dsimp only [L, N, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [TaniguchiMul.toProd_mul_fst]
    have h1 : 1 * (x * (δ * v) ^ (p ^ k) - α ^ (p ^ k) * u * (δ * y) ^ (p ^ k)) =
        a * (x * v ^ (p ^ k) - α ^ (p ^ k) * u * y ^ (p ^ k)) := by
      rw [mul_pow, mul_pow, hδq]; ring
    have h2 : (b / δ ^ (p ^ k + 1)) *
        ((δ * y) ^ (p ^ k) * (δ * v) + α * (δ * y) * (δ * v) ^ (p ^ k)) =
        b * (y ^ (p ^ k) * v + α * y * v ^ (p ^ k)) := by
      have hfactor : (δ * y) ^ (p ^ k) * (δ * v) + α * (δ * y) * (δ * v) ^ (p ^ k) =
          δ ^ (p ^ k + 1) * (y ^ (p ^ k) * v + α * y * v ^ (p ^ k)) := by
        rw [mul_pow, mul_pow, pow_succ]; ring
      rw [hfactor, ← mul_assoc, div_mul_cancel₀ _ hδ_pow]
    rw [h1, h2]
  · dsimp only [L, N, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [TaniguchiMul.toProd_mul_snd]
    rw [mul_pow, mul_pow]; ring

/-- Dual parameter admissibility (`Proposition prop:minus`): if `(p, m, k, α, a, b)` are admissible
Taniguchi parameters, then `(p, m, m - k, 1 / α ^ (p ^ (2 * k)), a * (α ^ (p ^ k - 1) / b),`
`α ^ (p ^ (2 * k) - 1) / b)` are also admissible Taniguchi parameters. -/
theorem IsTaniguchiParam.dual (hp : IsTaniguchiParam p m k F α a b) :
    IsTaniguchiParam p m (m - k) F (1 / α ^ (p ^ (2 * k)))
      (a * (α ^ (p ^ k - 1) / b)) (α ^ (p ^ (2 * k) - 1) / b) := by
  have hk1 := hp.one_le_k
  have hkm := hp.k_le_sub_one
  have h2k := hp.two_mul_k_ne
  have hk_le : k ≤ m := by omega
  have hα := hp.alpha_ne_zero
  have hb := hp.b_ne_zero
  have hq_pos : 0 < p ^ k := Nat.pow_pos hp.prime.pos
  have hq2_pos : 0 < p ^ (2 * k) := Nat.pow_pos hp.prime.pos
  have hqb_pos : 0 < p ^ (m - k) := Nat.pow_pos hp.prime.pos
  have hm_sub_le : m - k ≤ m - 1 := by omega
  have h2_mul_sub : 2 * (m - k) ≠ m := by omega
  refine ⟨hp.prime, hp.pos_m, hp.card_eq, by omega, hm_sub_le, h2_mul_sub, ?_, ?_⟩
  · intro c hc
    have hqb_gt : 1 < p ^ (m - k) := Nat.one_lt_pow (by omega) hp.prime.one_lt
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, zero_pow (by omega)] at hc
      exact neg_ne_zero.mpr (div_ne_zero one_ne_zero (pow_ne_zero _ hα)) hc.symm
    let d := (c ^ (p ^ (m - k)) / α ^ (p ^ k)) ^ (p ^ (m - k))
    have hd : d ^ (p ^ k - 1) = -α := by
      have hck_pow : (c ^ (p ^ k - 1)) ^ (p ^ (m - k)) = -(α ^ (p ^ (2 * k))) := by
        have hsub_eq : p ^ (m - k) * (p ^ k - 1) + (p ^ (m - k) - 1) = p ^ m - 1 := by
          have hm_ge : p ^ (m - k) ≤ p ^ m := Nat.pow_le_pow_right hp.prime.pos (by omega)
          have hmul_eq : p ^ (m - k) * p ^ k = p ^ m := by
            rw [← pow_add, Nat.sub_add_cancel hk_le]
          rw [Nat.mul_sub_one, hmul_eq]
          omega
        have hprod : (c ^ (p ^ k - 1)) ^ (p ^ (m - k)) * c ^ (p ^ (m - k) - 1) = 1 := by
          apply mul_right_cancel₀ hc_ne
          rw [one_mul, ← pow_mul, mul_comm (p ^ k - 1), ← pow_add, hsub_eq, ← pow_succ,
            Nat.sub_add_cancel (Nat.pow_pos hp.prime.pos), hp.pow_prime_pow_m]
        rw [hc, one_div, ← inv_neg] at hprod
        exact eq_of_mul_inv_eq_one hprod
      have hα_sub : α ^ (p ^ (2 * k)) / α ^ (p ^ k * (p ^ k - 1)) = α ^ (p ^ k) := by
        have hexp : p ^ k * (p ^ k - 1) + p ^ k = p ^ (2 * k) := by
          rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hq_pos), ← pow_add,
            two_mul]
        rw [div_eq_iff (pow_ne_zero _ hα), ← pow_add, add_comm, hexp]
      have hd1 : (c ^ (p ^ (m - k)) / α ^ (p ^ k)) ^ (p ^ k - 1) = -α ^ (p ^ k) := by
        rw [div_pow, ← pow_mul, mul_comm (p ^ (m - k)), pow_mul, hck_pow, ← pow_mul, neg_div,
          hα_sub]
      dsimp [d]
      rw [← pow_mul, mul_comm (p ^ (m - k)), pow_mul, hd1, hp.neg_pow_prime_pow (m - k), ← pow_mul,
        ← pow_add, Nat.add_sub_cancel' hk_le, hp.pow_prime_pow_m]
    exact hp.not_pow_sub_one d hd
  · intro x hroot
    by_cases hx0 : x = 0
    · rw [hx0, zero_pow (by omega), mul_zero, zero_add, zero_add] at hroot
      exact div_ne_zero (pow_ne_zero _ hα) hb hroot
    · let z := α ^ (p ^ k - 1) / x ^ (p ^ (m - k))
      have hz_root : z ^ (p ^ k + 1) + a * z + b = 0 := by
        have hxm : x ^ (p ^ m) = x := hp.pow_prime_pow_m x
        have hmk : p ^ (m - k) * p ^ k = p ^ m := by rw [← pow_add, Nat.sub_add_cancel hk_le]
        have hx_exp : (x ^ (p ^ (m - k))) ^ (p ^ k + 1) = x * x ^ (p ^ (m - k)) := by
          rw [← pow_mul, mul_add, mul_one, pow_add, hmk, hxm]
        have hα_exp1 : (α ^ (p ^ k - 1)) ^ (p ^ k + 1) = α ^ (p ^ (2 * k) - 1) := by
          have hexp : (p ^ k - 1) * (p ^ k + 1) = p ^ (2 * k) - 1 := by
            have h1' : (p ^ k - 1) * (p ^ k + 1) = p ^ k * p ^ k - 1 := by
              rw [Nat.sub_mul, one_mul, Nat.mul_add, mul_one]; omega
            rw [h1', ← pow_add, two_mul]
          rw [← pow_mul, hexp]
        have hxm1 : x ^ (p ^ (m - k) + 1) = x ^ (p ^ (m - k)) * x := pow_succ x (p ^ (m - k))
        have hmul := congrArg (fun w : F ↦ b * w) hroot
        simp only [mul_zero] at hmul
        rw [hxm1] at hmul
        dsimp [z]
        rw [div_pow, hx_exp, hα_exp1]
        have hx_pow_ne : x ^ (p ^ (m - k)) ≠ 0 := pow_ne_zero _ hx0
        calc
          α ^ (p ^ (2 * k) - 1) / (x * x ^ (p ^ (m - k))) +
              a * (α ^ (p ^ k - 1) / x ^ (p ^ (m - k))) + b
              = (b * (x ^ (p ^ (m - k)) * x + a * (α ^ (p ^ k - 1) / b) * x +
                  α ^ (p ^ (2 * k) - 1) / b)) / (x * x ^ (p ^ (m - k))) := by
                  field_simp [hb, hx0, hx_pow_ne]
                  ring
          _ = 0 := by rw [hmul, zero_div]
      exact hp.projPoly_ne_zero z hz_root

/-- Explicit Albert isotopy (`Proposition prop:minus`) from `T(p^k, α, a, b)` to the dual
Taniguchi pre-semifield `T(p^(m-k), 1 / α ^ (p ^ (2 * k)), a * (α ^ (p ^ k - 1) / b),`
`α ^ (p ^ (2 * k) - 1) / b)`. -/
noncomputable def taniguchi_isotopy_dual [Algebra (ZMod p) F]
    (hp : IsTaniguchiParam p m k F α a b) :
    NonAssocRing.Isotopy (ZMod p) (TaniguchiMul F p k α a b)
      (TaniguchiMul F p (m - k) (1 / α ^ (p ^ (2 * k)))
        (a * (α ^ (p ^ k - 1) / b)) (α ^ (p ^ (2 * k) - 1) / b)) := by
  have := hp.fact_prime
  have := hp.charP
  have hα := hp.alpha_ne_zero
  have hb := hp.b_ne_zero
  have hk_le : k ≤ m := by have := hp.k_le_sub_one; omega
  let φk := frobeniusPowLinearEquiv F hp.card_eq hp.pos_m k
  let φb := frobeniusPowLinearEquiv F hp.card_eq hp.pos_m (m - k)
  let c₀ := (-b * α)⁻¹
  have hc₀ : c₀ ≠ 0 := inv_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb) hα)
  let L : TaniguchiMul F p k α a b ≃ₗ[ZMod p]
      TaniguchiMul F p (m - k) (1 / α ^ (p ^ (2 * k)))
        (a * (α ^ (p ^ k - 1) / b)) (α ^ (p ^ (2 * k) - 1) / b) :=
    { toFun := fun z ↦ ⟨(φk z.toProd.2, φk z.toProd.1)⟩
      invFun := fun z ↦ ⟨(φk.symm z.toProd.2, φk.symm z.toProd.1)⟩
      left_inv := fun z ↦ by ext <;> simp
      right_inv := fun z ↦ by ext <;> simp
      map_add' := fun z₁ z₂ ↦ by ext <;> simp
      map_smul' := fun c z ↦ by ext <;> simp }
  let N : TaniguchiMul F p k α a b ≃ₗ[ZMod p]
      TaniguchiMul F p (m - k) (1 / α ^ (p ^ (2 * k)))
        (a * (α ^ (p ^ k - 1) / b)) (α ^ (p ^ (2 * k) - 1) / b) :=
    { toFun := fun z ↦ ⟨(c₀ * z.toProd.1, φb z.toProd.2)⟩
      invFun := fun z ↦ ⟨(c₀⁻¹ * z.toProd.1, φb.symm z.toProd.2)⟩
      left_inv := fun z ↦ by ext <;> simp [hc₀]
      right_inv := fun z ↦ by ext <;> simp [hc₀]
      map_add' := fun z₁ z₂ ↦ by ext <;> simp [mul_add]
      map_smul' := fun c z ↦ by
        ext
        · simp [Algebra.smul_def]; ring
        · exact map_smul φb c z.toProd.2 }
  refine { left := L, right := L, out := N, map_mul' := ?_ }
  rintro ⟨⟨x, y⟩⟩ ⟨⟨u, v⟩⟩
  have hq_qb : ∀ z : F, (z ^ (p ^ k)) ^ (p ^ (m - k)) = z := fun z ↦ by
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hk_le, hp.pow_prime_pow_m]
  have hq2_qb2 : ∀ z : F, (z ^ (p ^ (2 * k))) ^ (p ^ (2 * (m - k))) = z := fun z ↦ by
    have hexp : 2 * k + 2 * (m - k) = 2 * m := by omega
    rw [← pow_mul, ← pow_add, hexp, hp.pow_prime_pow_mul_m 2]
  have hq2_qb : ∀ z : F, (z ^ (p ^ (2 * k))) ^ (p ^ (m - k)) = z ^ (p ^ k) := fun z ↦ by
    have hexp : 2 * k + (m - k) = m + k := by omega
    rw [← pow_mul, ← pow_add, hexp, pow_add, pow_mul, hp.pow_prime_pow_m]
  have hq_qb2 : ∀ z : F, (z ^ (p ^ k)) ^ (p ^ (2 * (m - k))) = z ^ (p ^ (m - k)) := fun z ↦ by
    have hexp : k + 2 * (m - k) = m + (m - k) := by omega
    rw [← pow_mul, ← pow_add, hexp, pow_add, pow_mul, hp.pow_prime_pow_m]
  have hq_pos : 0 < p ^ k := Nat.pow_pos hp.prime.pos
  have hq2_pos : 0 < p ^ (2 * k) := Nat.pow_pos hp.prime.pos
  have hα_split : α ^ (p ^ (2 * k)) = α * α ^ (p ^ (2 * k) - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hq2_pos]
  have hαk_split : α ^ (p ^ k) = α * α ^ (p ^ k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hq_pos]
  ext
  · dsimp only [L, N, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [TaniguchiMul.toProd_mul_fst]
    dsimp [φk, φb]
    have hα_inv1 : (1 / α ^ (p ^ (2 * k))) ^ (p ^ (2 * (m - k))) = α⁻¹ := by
      rw [one_div, inv_pow, hq2_qb2]
    have hα_inv2 : (1 / α ^ (p ^ (2 * k))) ^ (p ^ (m - k)) = (α ^ (p ^ k))⁻¹ := by
      rw [one_div, inv_pow, hq2_qb]
    rw [hq_qb y, hq_qb v, hq_qb u, hq_qb x, hα_inv1, hα_inv2]
    dsimp [c₀]
    rw [hα_split, hαk_split]
    field_simp [hb, hα, pow_ne_zero _ hα]
    ring
  · dsimp only [L, N, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [TaniguchiMul.toProd_mul_snd]
    dsimp [φk, φb]
    rw [hp.add_pow_prime_pow (m - k), mul_pow, mul_pow, hq2_qb v, hq2_qb y, hq_qb2 u,
      hq_qb2 x, add_comm]

/-- Dual isotopy (`Proposition prop:minus`): every Taniguchi pre-semifield `T(p^k, α, a, b)` is
Albert isotopic over `ZMod p` to
`T(p^(m-k), 1 / α ^ (p ^ (2 * k)), a * (α ^ (p ^ k - 1) / b), α ^ (p ^ (2 * k) - 1) / b)`. -/
theorem taniguchi_areIsotopic_dual [Algebra (ZMod p) F] (hp : IsTaniguchiParam p m k F α a b) :
    NonAssocRing.AreIsotopic (ZMod p) (TaniguchiMul F p k α a b)
      (TaniguchiMul F p (m - k) (1 / α ^ (p ^ (2 * k)))
        (a * (α ^ (p ^ k - 1) / b)) (α ^ (p ^ (2 * k) - 1) / b)) :=
  ⟨taniguchi_isotopy_dual hp⟩

end NormalizationAndDual

end TaniguchiDefs

end Papers.arxiv_2207_13497
