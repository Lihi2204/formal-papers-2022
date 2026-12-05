module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Rybołowicz and Carlos
   Zapata-Carratalá, "Biunit pairs in semiheaps and associated semigroups", arXiv:2209.07203
   (2022-09-15), https://arxiv.org/abs/2209.07203. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_07203.BiunitPairShifts
public import Papers.arxiv_2209_07203.Preliminaries

import Mathlib.Algebra.Group.Ext

/-!
# Biunit-Pair Monoids and the Main Bijective-Switch Correspondence

Formalization of the main correspondence theorems of Section 3 (`\label{sec:main}`) of
B. Rybołowicz and C. Zapata-Carratalá, *Biunit pairs in semiheaps and associated semigroups*,
`arXiv:2209.07203v1` (2022-09-15), inside `namespace Papers.«arxiv-2209.07203»`.

## Main declarations

- **Retract switch monoid of a biunit pair**:
  `Papers.«arxiv-2209.07203».IsBiunitPair.isSwitch_middleShiftSelfRight`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.br_eq_retract_middleShiftSelfRight`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.retractMonoid`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.retractMonoid_mul`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.retractMonoid_one`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.retractMonoid_toSemigroup`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.br_eq_retractMonoid_middleShift`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.middleShiftSelfRight_apply_left`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.middleShiftSelfRight_bijective`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.unitLeft`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.val_unitLeft`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.inv_unitLeft`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.isUnit_left`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.eq_of_middleShiftSelfRight_eq_right`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.middleShiftSelfRight_self_eq_iff`,
  `Papers.«arxiv-2209.07203».int_addSemiheap_biunitPair_one_negOne`,
  `Papers.«arxiv-2209.07203».exists_isBiunitPair_middleShift_ne`.
- **Change-of-basepoint isomorphism across biunit pairs**:
  `Papers.«arxiv-2209.07203».IsBiunitPair.retractMonoidEquiv`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.retractMonoidEquiv_apply`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.retractMonoidEquiv_symm_apply`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.retractMonoidEquiv_one`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.leftShiftEquiv`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.leftShiftEquiv_apply`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.leftShiftEquiv_symm_apply`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.leftShift_comp_middleShiftSelfRight`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.equiv_mul_middleShiftSelfRight`,
  `Papers.«arxiv-2209.07203».erratum_retract_middle_swap_ne`.
- **Main theorem and canonical correspondence**:
  `Papers.«arxiv-2209.07203».IsSwitch.bijective_iff_exists_map_eq_one`,
  `Papers.«arxiv-2209.07203».IsSwitch.isBiunitPair_switchTernar_of_map_eq_one`,
  `Papers.«arxiv-2209.07203».IsSwitch.isBiunitPair_switchTernar`,
  `Papers.«arxiv-2209.07203».IsSwitch.isBiunitPair_switchTernar_equiv`,
  `Papers.«arxiv-2209.07203».main_theorem`,
  `Papers.«arxiv-2209.07203».biunitPairEquivSwitchMonoid`,
  `Papers.«arxiv-2209.07203».biunitPairEquivSwitchMonoid_apply`,
  `Papers.«arxiv-2209.07203».biunitPairEquivSwitchMonoid_symm_apply`,
  `Papers.«arxiv-2209.07203».biunitPairEquivSwitchMonoid_symm_apply_of_eq_one`,
  `Papers.«arxiv-2209.07203».biunitPairEquivSwitchMonoid_compat_biunitEquivStarMonoid`,
  `Papers.«arxiv-2209.07203».int_biunitPairEquivSwitchMonoid_addSemiheap_one_negOne`,
  `Papers.«arxiv-2209.07203».biunitPairEquivSwitchMonoid_permFin3_roundTrip`.

## Source correspondence

`Biunitpairs_arxiv.tex` (`arXiv:2209.07203v1`, `\label{sec:main}`,
lines 950–955 and 1036–1118):
- `\label{lem:mainproof1}`: `Papers.«arxiv-2209.07203».IsBiunitPair.isSwitch_middleShiftSelfRight`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.br_eq_retract_middleShiftSelfRight`.
- `\label{cor:mainproof2}`: `Papers.«arxiv-2209.07203».IsBiunitPair.retractMonoid`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.retractMonoid_mul`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.retractMonoid_one`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.middleShiftSelfRight_apply_left`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.middleShiftSelfRight_bijective`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.unitLeft`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.isUnit_left`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.eq_of_middleShiftSelfRight_eq_right`,
  `Papers.«arxiv-2209.07203».int_addSemiheap_biunitPair_one_negOne`,
  `Papers.«arxiv-2209.07203».exists_isBiunitPair_middleShift_ne`.
- Basepoint-change Proposition (lines 1050–1075, and unproved draft duplicate at lines 950–955):
  `Papers.«arxiv-2209.07203».IsBiunitPair.retractMonoidEquiv`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.leftShiftEquiv`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.leftShift_comp_middleShiftSelfRight`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.equiv_mul_middleShiftSelfRight`,
  `Papers.«arxiv-2209.07203».erratum_retract_middle_swap_ne`.
- `\label{thm:main}`: `Papers.«arxiv-2209.07203».main_theorem`,
  `Papers.«arxiv-2209.07203».IsSwitch.isBiunitPair_switchTernar`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.retractMonoid`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.isSwitch_middleShiftSelfRight`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.middleShiftSelfRight_bijective`.
- `\label{correspondence}`: `Papers.«arxiv-2209.07203».biunitPairEquivSwitchMonoid`,
  `Papers.«arxiv-2209.07203».biunitPairEquivSwitchMonoid_compat_biunitEquivStarMonoid`, and
  concrete witnesses on `Int.addSemiheap` and `Equiv.Perm (Fin 3)`.
-/

public section

universe u

namespace Papers.arxiv_2209_07203

/-! ### Section 1: Switch Monoid Associated to a Biunit Pair -/

namespace IsBiunitPair

section MainProof

variable {S : Type*} [Semiheap S] {a b : S} (h : IsBiunitPair a b)

include h in
/-- For a biunit pair `(a, b)` in a semiheap `S`, the middle shift `μ_{bb}(y) = ⁅b, y, b⁆` is a
switch for the `a`-retract semigroup `Semiheap.retractSemigroup S a`. -/
theorem isSwitch_middleShiftSelfRight :
    @IsSwitch S (Semiheap.retractSemigroup S a).toMul (Ternar.middleShift b b) :=
  isSwitch_middleShift_retract fun x ↦ by
    rw [h.symm.1 x, h.1 x, h.symm.2 x, h.2 x]
    exact ⟨rfl, rfl, rfl⟩

include h in
/-- Reconstruction of the semiheap bracket from the `a`-retract operation and `μ_{bb}` for a
biunit pair `(a, b)`: `⁅x, y, z⁆ = ⁅⁅x, a, μ_{bb}(y)⁆, a, z⁆`. -/
theorem br_eq_retract_middleShiftSelfRight (x y z : S) :
    Ternar.br x y z = Ternar.br (Ternar.br x a (Ternar.middleShift b b y)) a z := by
  calc Ternar.br x y z
    _ = Ternar.br x y (Ternar.br b a z) := by rw [h.symm.1 z]
    _ = Ternar.br (Ternar.br x y b) a z := (Semiheap.br_assoc_right x y b a z).symm
    _ = Ternar.br (Ternar.br (Ternar.br x a b) y b) a z := by rw [h.2 x]
    _ = Ternar.br (Ternar.br x a (Ternar.br b y b)) a z := by
        rw [Semiheap.br_assoc_right x a b y b]
    _ = Ternar.br (Ternar.br x a (Ternar.middleShift b b y)) a z := by
        rw [Ternar.middleShift_apply]

/-- For a biunit pair `(a, b)` in a semiheap `S`, the `a`-retract multiplication `x * y = ⁅x, a, y⁆`
and identity `b` form a monoid structure on `S`. -/
@[expose, instance_reducible]
def retractMonoid : Monoid S where
  mul := Ternar.retract a
  mul_assoc x y z := by
    change Ternar.br (Ternar.br x a y) a z = Ternar.br x a (Ternar.br y a z)
    exact Semiheap.br_assoc_right x a y a z
  one := b
  one_mul x := h.symm.1 x
  mul_one x := h.2 x

/-- Multiplication in `IsBiunitPair.retractMonoid` is `⁅x, a, y⁆`. -/
theorem retractMonoid_mul (x y : S) : h.retractMonoid.mul x y = Ternar.br x a y := rfl

/-- Identity element of `IsBiunitPair.retractMonoid` is `b`. -/
theorem retractMonoid_one : h.retractMonoid.one = b := rfl

/-- The underlying semigroup of `IsBiunitPair.retractMonoid` is
`Semiheap.retractSemigroup S a`. -/
theorem retractMonoid_toSemigroup :
    h.retractMonoid.toSemigroup = Semiheap.retractSemigroup S a := rfl

/-- Bracket recovery in terms of multiplication in `IsBiunitPair.retractMonoid`:
`⁅x, y, z⁆ = (x * μ_{bb}(y)) * z`. -/
theorem br_eq_retractMonoid_middleShift (x y z : S) :
    Ternar.br x y z = h.retractMonoid.mul (h.retractMonoid.mul x (Ternar.middleShift b b y)) z :=
  h.br_eq_retract_middleShiftSelfRight x y z

include h in
/-- In the `a`-retract monoid of a biunit pair `(a, b)`, `μ_{bb}(a) = b` (the monoid identity). -/
theorem middleShiftSelfRight_apply_left : Ternar.middleShift b b a = b := by
  rw [Ternar.middleShift_apply]
  exact h.2 b

include h in
/-- For a biunit pair `(a, b)` in a semiheap `S`, `μ_{bb}` is bijective. -/
theorem middleShiftSelfRight_bijective : Function.Bijective (Ternar.middleShift b b) :=
  h.middleShiftEquivSelfRight.bijective

/-- The left element `a` of a biunit pair `(a, b)` as a unit in `h.retractMonoid` with inverse
`⁅b, b, b⁆`. -/
@[expose]
def unitLeft : @Units S h.retractMonoid :=
  @IsSwitch.unitOfMapEqOne S h.retractMonoid (Ternar.middleShift b b)
    h.isSwitch_middleShiftSelfRight a h.middleShiftSelfRight_apply_left

@[simp, grind =]
theorem val_unitLeft : @Units.val S h.retractMonoid h.unitLeft = a := rfl

@[grind =]
theorem inv_unitLeft : @Units.inv S h.retractMonoid h.unitLeft = Ternar.br b b b := rfl

/-- The left element `a` of a biunit pair `(a, b)` is invertible in `h.retractMonoid`. -/
theorem isUnit_left : @IsUnit S h.retractMonoid a := ⟨h.unitLeft, rfl⟩

/-- When `μ_{bb}(b) = b`, the inverse of `a` in `h.retractMonoid` equals `b`, `a = b`, and `a` is
a biunit element. -/
theorem eq_of_middleShiftSelfRight_eq_right (hb : Ternar.middleShift b b b = b) :
    @Units.inv S h.retractMonoid h.unitLeft = b ∧ a = b ∧ Semiheap.IsBiunit a := by
  have hinv : @Units.inv S h.retractMonoid h.unitLeft = b := by
    rw [inv_unitLeft, ← Ternar.middleShift_apply b b b]
    exact hb
  have hab : a = b := by
    have hmul : h.retractMonoid.mul (@Units.val S h.retractMonoid h.unitLeft)
        (@Units.inv S h.retractMonoid h.unitLeft) = b :=
      @Units.val_inv S h.retractMonoid h.unitLeft
    rw [val_unitLeft, hinv, retractMonoid_mul, h.2 a] at hmul
    exact hmul
  have hbi : Semiheap.IsBiunit a := by
    rw [← hab] at h
    exact h
  exact ⟨hinv, hab, hbi⟩

include h in
/-- Characterization `μ_{bb}(b) = b ↔ a = b` for a biunit pair `(a, b)`. -/
theorem middleShiftSelfRight_self_eq_iff : Ternar.middleShift b b b = b ↔ a = b := by
  refine ⟨fun hb ↦ (h.eq_of_middleShiftSelfRight_eq_right hb).2.1, fun hab ↦ ?_⟩
  subst hab
  rw [Ternar.middleShift_apply]
  exact h.2 a

end MainProof

end IsBiunitPair

/-- Concrete witness in `Int.addSemiheap` showing that `(1, -1)` is a biunit pair with
`μ_{-1, -1}(-1) = -3 ≠ -1`. -/
theorem int_addSemiheap_biunitPair_one_negOne :
    @IsBiunitPair ℤ Int.addSemiheap.toTernar 1 (-1) ∧
      @Ternar.middleShift ℤ Int.addSemiheap.toTernar (-1) (-1) (-1) ≠ (-1 : ℤ) := by
  refine ⟨⟨fun x ↦ ?_, fun x ↦ ?_⟩, ?_⟩
  · rw [Int.addSemiheap_br]; omega
  · rw [Int.addSemiheap_br]; omega
  · rw [@Ternar.middleShift_apply ℤ Int.addSemiheap.toTernar, Int.addSemiheap_br]; omega

/-- Non-abelian witness on `Equiv.Perm (Fin 3)` (with switch `x ↦ swap 0 1 * x⁻¹` and biunit
pair `(swap 0 1, 1)`) showing that `μ_{bb}(b) ≠ b` in general. -/
theorem exists_isBiunitPair_middleShift_ne :
    ∃ (S : Type) (s : Semiheap S) (a b : S),
      @IsBiunitPair S s.toTernar a b ∧ @Ternar.middleShift S s.toTernar b b b ≠ b := by
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let φ : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) := fun x ↦ c * x⁻¹
  have hc_sq : c * c = 1 := Equiv.swap_mul_self 0 1
  have hc_inv : c⁻¹ = c := Equiv.swap_inv 0 1
  have hφ : IsSwitch φ := by
    intro x y z
    simp only [φ, mul_inv_rev, inv_inv, hc_inv, mul_assoc]
  let s : Semiheap (Equiv.Perm (Fin 3)) := hφ.semiheap
  have hab : @IsBiunitPair (Equiv.Perm (Fin 3)) s.toTernar c 1 := by
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [hφ.semiheap_br]; simp [φ, hc_sq]
    · rw [hφ.semiheap_br]; simp [φ]
  refine ⟨Equiv.Perm (Fin 3), s, c, 1, hab, fun hEq ↦ ?_⟩
  rw [@Ternar.middleShift_apply (Equiv.Perm (Fin 3)) s.toTernar, hφ.semiheap_br] at hEq
  simp only [φ, inv_one, mul_one, one_mul] at hEq
  have h0 := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) hEq
  have h01 : (1 : Fin 3) = 0 := by simp [c] at h0
  exact absurd h01 (by decide)

/-! ### Section 2: Isomorphism Between Retract Monoids of Two Biunit Pairs -/

namespace IsBiunitPair

section ChangeBasepoint

variable {S : Type*} [Semiheap S] {a b c d : S} (hab : IsBiunitPair a b) (hcd : IsBiunitPair c d)

/-- Any two biunit pairs `(a, b)` and `(c, d)` in a semiheap `S` yield isomorphic retract monoids
via `λ_{da}(x) = ⁅d, a, x⁆` with inverse `λ_{bc}(y) = ⁅b, c, y⁆`. -/
@[expose]
def retractMonoidEquiv :
    @MulEquiv S S hab.retractMonoid.toMul hcd.retractMonoid.toMul :=
  let eqv : S ≃ S :=
    { toFun := Ternar.leftShift d a
      invFun := Ternar.leftShift b c
      left_inv := fun x ↦ by
        simp only [Ternar.leftShift_apply]
        calc Ternar.br b c (Ternar.br d a x)
          _ = Ternar.br (Ternar.br b c d) a x := (Semiheap.br_assoc_right b c d a x).symm
          _ = Ternar.br b a x := by rw [hcd.2 b]
          _ = x := hab.symm.1 x
      right_inv := fun x ↦ by
        simp only [Ternar.leftShift_apply]
        calc Ternar.br d a (Ternar.br b c x)
          _ = Ternar.br (Ternar.br d a b) c x := (Semiheap.br_assoc_right d a b c x).symm
          _ = Ternar.br d c x := by rw [hab.2 d]
          _ = x := hcd.symm.1 x }
  @MulEquiv.mk S S hab.retractMonoid.toMul hcd.retractMonoid.toMul eqv fun x y ↦ by
    change Ternar.leftShift d a (Ternar.br x a y) =
      Ternar.br (Ternar.leftShift d a x) c (Ternar.leftShift d a y)
    simp only [Ternar.leftShift_apply]
    calc Ternar.br d a (Ternar.br x a y)
      _ = Ternar.br d a (Ternar.br (Ternar.br x c d) a y) := by rw [hcd.2 x]
      _ = Ternar.br d a (Ternar.br x c (Ternar.br d a y)) := by
          rw [Semiheap.br_assoc_right x c d a y]
      _ = Ternar.br (Ternar.br d a x) c (Ternar.br d a y) :=
          (Semiheap.br_assoc_right d a x c (Ternar.br d a y)).symm

@[simp, grind =]
theorem retractMonoidEquiv_apply (x : S) :
    (hab.retractMonoidEquiv hcd) x = Ternar.br d a x := rfl

@[simp, grind =]
theorem retractMonoidEquiv_symm_apply (x : S) :
    (@MulEquiv.symm S S hab.retractMonoid.toMul hcd.retractMonoid.toMul
      (hab.retractMonoidEquiv hcd)) x = Ternar.br b c x := rfl

/-- `retractMonoidEquiv` maps the identity `b` of `hab.retractMonoid` to the identity `d` of
`hcd.retractMonoid`. -/
theorem retractMonoidEquiv_one : (hab.retractMonoidEquiv hcd) b = d := by
  rw [retractMonoidEquiv_apply]
  exact hab.2 d

/-- The permutation `λ_{ad}(x) = ⁅a, d, x⁆` induced by two biunit pairs `(a, b)` and `(c, d)`,
with inverse `λ_{cb}`. -/
@[expose]
def leftShiftEquiv : Equiv.Perm S where
  toFun := Ternar.leftShift a d
  invFun := Ternar.leftShift c b
  left_inv x := by
    simp only [Ternar.leftShift_apply]
    calc Ternar.br c b (Ternar.br a d x)
      _ = Ternar.br (Ternar.br c b a) d x := (Semiheap.br_assoc_right c b a d x).symm
      _ = Ternar.br c d x := by rw [hab.symm.2 c]
      _ = x := hcd.1 x
  right_inv x := by
    simp only [Ternar.leftShift_apply]
    calc Ternar.br a d (Ternar.br c b x)
      _ = Ternar.br (Ternar.br a d c) b x := (Semiheap.br_assoc_right a d c b x).symm
      _ = Ternar.br a b x := by rw [hcd.symm.2 a]
      _ = x := hab.1 x

@[simp, grind =]
theorem leftShiftEquiv_apply (x : S) :
    (hab.leftShiftEquiv hcd) x = Ternar.br a d x := rfl

@[simp, grind =]
theorem leftShiftEquiv_symm_apply (x : S) :
    (hab.leftShiftEquiv hcd).symm x = Ternar.br c b x := rfl

/-- Pointwise intertwining relation between `λ_{da}` and the switches `μ_{bb}` and `μ_{dd}`:
`λ_{da}(μ_{bb}(x)) = μ_{dd}(λ_{ad}⁻¹(x))`. -/
theorem leftShift_comp_middleShiftSelfRight (x : S) :
    Ternar.leftShift d a (Ternar.middleShift b b x) =
      Ternar.middleShift d d ((hab.leftShiftEquiv hcd).symm x) := by
  simp only [Ternar.leftShift_apply, Ternar.middleShift_apply, leftShiftEquiv_symm_apply]
  calc Ternar.br d a (Ternar.br b x b)
    _ = Ternar.br (Ternar.br d a b) x b := (Semiheap.br_assoc_right d a b x b).symm
    _ = Ternar.br d x b := by rw [hab.2 d]
    _ = Ternar.br d x (Ternar.br b c d) := by rw [hcd.2 b]
    _ = Ternar.br d (Ternar.br c b x) d := (Semiheap.br_assoc_mid_right d x b c d).symm

/-- Permutation-group identity `λ_{da} * μ_{bb} = μ_{dd} * λ_{ad}⁻¹` relating the switches of
two biunit pairs `(a, b)` and `(c, d)`. -/
theorem equiv_mul_middleShiftSelfRight :
    ((@MulEquiv.toEquiv S S hab.retractMonoid.toMul hcd.retractMonoid.toMul
      (hab.retractMonoidEquiv hcd)) : Equiv.Perm S) * hab.middleShiftEquivSelfRight =
      hcd.middleShiftEquivSelfRight * (hab.leftShiftEquiv hcd)⁻¹ := by
  ext x
  exact hab.leftShift_comp_middleShiftSelfRight hcd x

end ChangeBasepoint

end IsBiunitPair

/-- Counterexample in `Int.addSemiheap` showing that `λ_{da}(x ⬝_c y) ≠ λ_{da}(x ⬝_a y)` in
general, confirming the typo `⬝_c` on the right-hand side of line 1061 in `arXiv:2209.07203v1`. -/
theorem erratum_retract_middle_swap_ne :
    let _ := Int.addSemiheap
    ∃ a b c d x y : ℤ,
      IsBiunitPair a b ∧ IsBiunitPair c d ∧
        Ternar.leftShift d a (Ternar.br x c y) ≠ Ternar.leftShift d a (Ternar.br x a y) := by
  let _ := Int.addSemiheap
  refine ⟨0, 0, 1, -1, 0, 0, ⟨fun z ↦ ?_, fun z ↦ ?_⟩, ⟨fun z ↦ ?_, fun z ↦ ?_⟩, ?_⟩
  · rw [Int.addSemiheap_br]; omega
  · rw [Int.addSemiheap_br]; omega
  · rw [Int.addSemiheap_br]; omega
  · rw [Int.addSemiheap_br]; omega
  · simp only [Ternar.leftShift_apply, Int.addSemiheap_br]; omega

/-! ### Section 3: Main Theorem and Canonical Bijective-Switch Correspondence -/

namespace IsSwitch

section MainTheorem

/-- On a monoid `S`, a switch `φ : S → S` is bijective if and only if `1` lies in its image. -/
theorem bijective_iff_exists_map_eq_one {S : Type*} [Monoid S] {φ : S → S} (hφ : IsSwitch φ) :
    Function.Bijective φ ↔ ∃ u : S, φ u = 1 :=
  ⟨fun hbij ↦ hbij.2 1, fun ⟨_, hu⟩ ↦ hφ.bijective_of_map_eq_one hu⟩

/-- Given a switch `φ` on a monoid `S` and `u : S` with `φ u = 1`, `(u, 1)` is a two-sided
biunit pair in `hφ.semiheap`. -/
theorem isBiunitPair_switchTernar_of_map_eq_one {S : Type*} [Monoid S] {φ : S → S}
    (hφ : IsSwitch φ) {u : S} (hu : φ u = 1) :
    @IsBiunitPair S hφ.semiheap.toTernar u 1 := by
  refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
  · rw [hφ.semiheap_br, hφ.mul_map_one_eq_one hu, one_mul]
  · rw [hφ.semiheap_br, hu, mul_one, mul_one]

/-- For any bijective switch `φ` on a monoid `S`, `(φ⁻¹ 1, 1)` is a two-sided biunit pair in the
induced semiheap `hφ.semiheap`. -/
theorem isBiunitPair_switchTernar {S : Type*} [Monoid S] {φ : S → S} (hφ : IsSwitch φ)
    (hbij : Function.Bijective φ) :
    @IsBiunitPair S hφ.semiheap.toTernar ((Equiv.ofBijective φ hbij).symm 1) 1 :=
  hφ.isBiunitPair_switchTernar_of_map_eq_one ((Equiv.ofBijective φ hbij).apply_symm_apply 1)

/-- For an equivalence `φ : S ≃ S` that is a switch on a monoid `S`, `(φ.symm 1, 1)` is a
two-sided biunit pair in `hφ.semiheap`. -/
theorem isBiunitPair_switchTernar_equiv {S : Type*} [Monoid S] {φ : S ≃ S}
    (hφ : IsSwitch (φ : S → S)) :
    @IsBiunitPair S hφ.semiheap.toTernar (φ.symm 1) 1 :=
  hφ.isBiunitPair_switchTernar_of_map_eq_one (φ.apply_symm_apply 1)

end MainTheorem

end IsSwitch

/-- **Main Theorem (`\label{thm:main}`)**:
1. For any monoid `S` and bijective switch `φ : S → S`, `((Equiv.ofBijective φ hbij).symm 1, 1)` is
   a two-sided biunit pair in `hφ.semiheap`.
2. For any semiheap `S` and two-sided biunit pair `(a, b)` in `S`, `μ_{bb} = Ternar.middleShift b b`
   is a bijective switch for the retract monoid `hab.retractMonoid` (with identity `b`). -/
theorem main_theorem :
    (∀ (S : Type u) [Monoid S] (φ : S → S) (hφ : IsSwitch φ)
      (hbij : Function.Bijective φ),
      @IsBiunitPair S hφ.semiheap.toTernar ((Equiv.ofBijective φ hbij).symm 1) 1) ∧
    (∀ (S : Type u) [Semiheap S] (a b : S) (hab : IsBiunitPair a b),
      hab.retractMonoid.one = b ∧
      @IsSwitch S hab.retractMonoid.toMul (Ternar.middleShift b b) ∧
      Function.Bijective (Ternar.middleShift b b)) :=
  ⟨fun _ _ _ hφ hbij ↦ hφ.isBiunitPair_switchTernar hbij,
   fun _ _ _ _ hab ↦
     ⟨hab.retractMonoid_one, hab.isSwitch_middleShiftSelfRight, hab.middleShiftSelfRight_bijective⟩⟩

/-- **Main Correspondence (`\label{correspondence}`, `arXiv:2209.07203v1`)**: canonical bijection
between semiheaps on `S` equipped with a chosen biunit pair and monoids on `S` equipped with a
bijective switch. -/
@[expose]
noncomputable def biunitPairEquivSwitchMonoid (S : Type*) :
    ((s : Semiheap S) × { p : S × S // @IsBiunitPair S s.toTernar p.1 p.2 }) ≃
      ((m : Monoid S) ×
        { φ : S → S // @IsSwitch S m.toMul φ ∧ Function.Bijective φ }) where
  toFun p :=
    ⟨@IsBiunitPair.retractMonoid S p.1 p.2.1.1 p.2.1.2 p.2.2,
      ⟨@Ternar.middleShift S p.1.toTernar p.2.1.2 p.2.1.2,
        @IsBiunitPair.isSwitch_middleShiftSelfRight S p.1 p.2.1.1 p.2.1.2 p.2.2,
        @IsBiunitPair.middleShiftSelfRight_bijective S p.1 p.2.1.1 p.2.1.2 p.2.2⟩⟩
  invFun q :=
    ⟨@IsSwitch.semiheap S q.1.toSemigroup q.2.1 q.2.2.1,
      ⟨((Equiv.ofBijective q.2.1 q.2.2.2).symm q.1.one, q.1.one),
        @IsSwitch.isBiunitPair_switchTernar S q.1 q.2.1 q.2.2.1 q.2.2.2⟩⟩
  left_inv p := by
    rcases p with ⟨s, ⟨⟨a, b⟩, hab⟩⟩
    have hs : @IsSwitch.semiheap S
        (@IsBiunitPair.retractMonoid S s a b hab).toSemigroup
        (@Ternar.middleShift S s.toTernar b b)
        (@IsBiunitPair.isSwitch_middleShiftSelfRight S s a b hab) = s := by
      refine Semiheap.ext fun x y z ↦ ?_
      change @Ternar.br S s.toTernar
        (@Ternar.br S s.toTernar x a (@Ternar.middleShift S s.toTernar b b y)) a z =
        @Ternar.br S s.toTernar x y z
      exact (@IsBiunitPair.br_eq_retract_middleShiftSelfRight S s a b hab x y z).symm
    let eqv : S ≃ S :=
      Equiv.ofBijective (@Ternar.middleShift S s.toTernar b b)
        (@IsBiunitPair.middleShiftSelfRight_bijective S s a b hab)
    have hp1 : eqv.symm (@IsBiunitPair.retractMonoid S s a b hab).one = a := by
      refine eqv.injective ((eqv.apply_symm_apply _).trans ?_)
      change b = @Ternar.middleShift S s.toTernar b b a
      exact (@IsBiunitPair.middleShiftSelfRight_apply_left S s a b hab).symm
    have hpair : (eqv.symm (@IsBiunitPair.retractMonoid S s a b hab).one,
        (@IsBiunitPair.retractMonoid S s a b hab).one) = (a, b) :=
      Prod.ext hp1 rfl
    have hsub : ∀ {s₁ s₂ : Semiheap S}, s₁ = s₂ →
        ∀ {p₁ p₂ : S × S}, p₁ = p₂ →
        ∀ (h₁ : @IsBiunitPair S s₁.toTernar p₁.1 p₁.2)
          (h₂ : @IsBiunitPair S s₂.toTernar p₂.1 p₂.2),
        HEq (⟨p₁, h₁⟩ : { p : S × S // @IsBiunitPair S s₁.toTernar p.1 p.2 })
          (⟨p₂, h₂⟩ : { p : S × S // @IsBiunitPair S s₂.toTernar p.1 p.2 }) := by
      rintro s₁ _ rfl p₁ _ rfl h₁ h₂
      rfl
    exact Sigma.ext hs (hsub hs hpair _ _)
  right_inv q := by
    rcases q with ⟨m, ⟨φ, hφ, hbij⟩⟩
    let eqv : S ≃ S := Equiv.ofBijective φ hbij
    let u : S := eqv.symm m.one
    have hu : φ u = m.one := eqv.apply_symm_apply m.one
    have hm : @IsBiunitPair.retractMonoid S (@IsSwitch.semiheap S m.toSemigroup φ hφ)
        u m.one (@IsSwitch.isBiunitPair_switchTernar S m φ hφ hbij) = m := by
      refine Monoid.ext (funext fun x ↦ funext fun y ↦ ?_)
      change m.mul (m.mul x (φ u)) y = m.mul x y
      have hmul1 : m.mul x (φ u) = x := by
        rw [hu]
        exact @mul_one S m.toMulOneClass x
      rw [hmul1]
    have hfn : @Ternar.middleShift S
        (@IsSwitch.semiheap S m.toSemigroup φ hφ).toTernar m.one m.one = φ := by
      funext x
      change m.mul (m.mul m.one (φ x)) m.one = φ x
      have h1 : m.mul m.one (φ x) = φ x := @one_mul S m.toMulOneClass (φ x)
      have h2 : m.mul (φ x) m.one = φ x := @mul_one S m.toMulOneClass (φ x)
      rw [h1, h2]
    have hsub : ∀ {m₁ m₂ : Monoid S}, m₁ = m₂ →
        ∀ {φ₁ φ₂ : S → S}, φ₁ = φ₂ →
        ∀ (h₁ : @IsSwitch S m₁.toMul φ₁ ∧ Function.Bijective φ₁)
          (h₂ : @IsSwitch S m₂.toMul φ₂ ∧ Function.Bijective φ₂),
        HEq
          (⟨φ₁, h₁⟩ : { f : S → S // @IsSwitch S m₁.toMul f ∧ Function.Bijective f })
          (⟨φ₂, h₂⟩ :
            { f : S → S // @IsSwitch S m₂.toMul f ∧ Function.Bijective f }) := by
      rintro m₁ _ rfl φ₁ _ rfl h₁ h₂
      rfl
    exact Sigma.ext hm (hsub hm hfn _ _)

@[simp]
theorem biunitPairEquivSwitchMonoid_apply (S : Type*) (s : Semiheap S) (a b : S)
    (hab : @IsBiunitPair S s.toTernar a b) :
    biunitPairEquivSwitchMonoid S ⟨s, ⟨(a, b), hab⟩⟩ =
      ⟨@IsBiunitPair.retractMonoid S s a b hab,
        ⟨@Ternar.middleShift S s.toTernar b b,
          @IsBiunitPair.isSwitch_middleShiftSelfRight S s a b hab,
          @IsBiunitPair.middleShiftSelfRight_bijective S s a b hab⟩⟩ := rfl

@[simp]
theorem biunitPairEquivSwitchMonoid_symm_apply (S : Type*) (m : Monoid S)
    (p : { φ : S → S // @IsSwitch S m.toMul φ ∧ Function.Bijective φ }) :
    (biunitPairEquivSwitchMonoid S).symm ⟨m, p⟩ =
      ⟨@IsSwitch.semiheap S m.toSemigroup p.1 p.2.1,
        ⟨((Equiv.ofBijective p.1 p.2.2).symm m.one, m.one),
          @IsSwitch.isBiunitPair_switchTernar S m p.1 p.2.1 p.2.2⟩⟩ := rfl

/-- Evaluation of `(biunitPairEquivSwitchMonoid S).symm` when an explicit preimage `u` of `1`
under `φ` is supplied. -/
theorem biunitPairEquivSwitchMonoid_symm_apply_of_eq_one (S : Type*) (m : Monoid S)
    (φ : S → S) (hφ : @IsSwitch S m.toMul φ) {u : S} (hu : φ u = m.one) :
    let hbij := @IsSwitch.bijective_of_map_eq_one S m φ hφ u hu
    (biunitPairEquivSwitchMonoid S).symm ⟨m, ⟨φ, hφ, hbij⟩⟩ =
      ⟨@IsSwitch.semiheap S m.toSemigroup φ hφ,
        ⟨(u, m.one),
          @IsSwitch.isBiunitPair_switchTernar_of_map_eq_one S m φ hφ u hu⟩⟩ := by
  intro hbij
  rw [biunitPairEquivSwitchMonoid_symm_apply S m ⟨φ, hφ, hbij⟩]
  have hu_eq : (Equiv.ofBijective φ hbij).symm m.one = u :=
    hbij.1 (((Equiv.ofBijective φ hbij).apply_symm_apply m.one).trans hu.symm)
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Prod.ext hu_eq rfl)))

/-- Compatibility of `biunitPairEquivSwitchMonoid` with Wagner's bijection
`Semiheap.biunitEquivStarMonoid`: restricting to diagonal biunit pairs `(e, e)` (biunits `e`) and
involuted monoids `(m, sm)` reproduces `Semiheap.biunitEquivStarMonoid`. -/
theorem biunitPairEquivSwitchMonoid_compat_biunitEquivStarMonoid (S : Type*) :
    (∀ (s : Semiheap S) (e : S) (he : @Semiheap.IsBiunit S s.toTernar e),
      (biunitPairEquivSwitchMonoid S ⟨s, ⟨(e, e), he⟩⟩).1 =
        (Semiheap.biunitEquivStarMonoid S ⟨s, ⟨e, he⟩⟩).1 ∧
      (biunitPairEquivSwitchMonoid S ⟨s, ⟨(e, e), he⟩⟩).2.1 =
        @Star.star S (Semiheap.biunitEquivStarMonoid S ⟨s, ⟨e, he⟩⟩).2.toStar) ∧
    (∀ (m : Monoid S) (sm : @StarMul S m.toMul),
      let hsw := @starMul_isSwitch S m.toSemigroup sm
      let hbij : Function.Bijective (@Star.star S sm.toStar) :=
        (@star_involutive S sm.toInvolutiveStar).bijective
      ((biunitPairEquivSwitchMonoid S).symm ⟨m, ⟨@Star.star S sm.toStar, hsw, hbij⟩⟩).1 =
        ((Semiheap.biunitEquivStarMonoid S).symm ⟨m, sm⟩).1 ∧
      ((biunitPairEquivSwitchMonoid S).symm ⟨m, ⟨@Star.star S sm.toStar, hsw, hbij⟩⟩).2.1 =
        (m.one, m.one)) := by
  refine ⟨fun s e he ↦ ⟨?_, rfl⟩, fun m sm ↦ ⟨?_, ?_⟩⟩
  · exact Monoid.ext rfl
  · refine Semiheap.ext fun a b c ↦ ?_
    let hsw := @starMul_isSwitch S m.toSemigroup sm
    let hbij : Function.Bijective (@Star.star S sm.toStar) :=
      (@star_involutive S sm.toInvolutiveStar).bijective
    rw [biunitPairEquivSwitchMonoid_symm_apply S m ⟨@Star.star S sm.toStar, hsw, hbij⟩,
      Semiheap.biunitEquivStarMonoid_symm_apply]
  · have h1 : @Star.star S sm.toStar m.one = m.one := @star_one S m.toMulOneClass sm
    have heq := biunitPairEquivSwitchMonoid_symm_apply_of_eq_one S m (@Star.star S sm.toStar)
      (@starMul_isSwitch S m.toSemigroup sm) h1
    exact congrArg (fun p ↦ p.2.1) heq

section ConcreteCorrespondenceWitnesses

/-- Evaluation of `biunitPairEquivSwitchMonoid` on `Int.addSemiheap` at `(1, -1)`. -/
theorem int_biunitPairEquivSwitchMonoid_addSemiheap_one_negOne :
    let hab := int_addSemiheap_biunitPair_one_negOne.1
    let res := biunitPairEquivSwitchMonoid ℤ ⟨Int.addSemiheap, ⟨(1, -1), hab⟩⟩
    res.1.one = (-1 : ℤ) ∧
    (∀ x y : ℤ, res.1.mul x y = x + 1 + y) ∧
    (∀ x : ℤ, res.2.1 x = x - 2) ∧
    (biunitPairEquivSwitchMonoid ℤ).symm res =
      ⟨Int.addSemiheap, ⟨(1, -1), hab⟩⟩ := by
  intro hab res
  refine ⟨rfl, fun x y ↦ rfl, fun x ↦ ?_,
    (biunitPairEquivSwitchMonoid ℤ).symm_apply_apply _⟩
  change (-1 : ℤ) + x + (-1) = x - 2
  omega

/-- Concrete non-abelian, non-involuted switch monoid witness on `Equiv.Perm (Fin 3)` with
`φ x = swap 0 1 * x⁻¹`, realizing `(swap 0 1, 1)` as the induced biunit pair and recovering `φ`
via `(biunitPairEquivSwitchMonoid (Equiv.Perm (Fin 3))).symm` and forward evaluation. -/
theorem biunitPairEquivSwitchMonoid_permFin3_roundTrip :
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let φ : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) := fun x ↦ c * x⁻¹
    have hc_sq : c * c = 1 := Equiv.swap_mul_self 0 1
    have hc_inv : c⁻¹ = c := Equiv.swap_inv 0 1
    have hφ : IsSwitch φ := fun x y z ↦ by
      simp only [φ, mul_inv_rev, inv_inv, hc_inv, mul_assoc]
    have hu : φ c = 1 := by
      dsimp only [φ]
      rw [hc_inv, hc_sq]
    let hbij := hφ.bijective_of_map_eq_one hu
    let lhs := (biunitPairEquivSwitchMonoid (Equiv.Perm (Fin 3))).symm
      ⟨inferInstance, ⟨φ, hφ, hbij⟩⟩
    lhs.2.1 = (c, 1) ∧
    (∀ x y : Equiv.Perm (Fin 3),
      (biunitPairEquivSwitchMonoid (Equiv.Perm (Fin 3)) lhs).1.mul x y = x * y) ∧
    (∀ x : Equiv.Perm (Fin 3),
      (biunitPairEquivSwitchMonoid (Equiv.Perm (Fin 3)) lhs).2.1 x = φ x) ∧
    φ 1 ≠ 1 := by
  intro c φ hc_sq hc_inv hφ hu hbij lhs
  have hlhs : lhs = ⟨hφ.semiheap, ⟨(c, 1), hφ.isBiunitPair_switchTernar_of_map_eq_one hu⟩⟩ :=
    biunitPairEquivSwitchMonoid_symm_apply_of_eq_one (Equiv.Perm (Fin 3)) inferInstance
      φ hφ hu
  have hright := (biunitPairEquivSwitchMonoid (Equiv.Perm (Fin 3))).apply_symm_apply
    ⟨inferInstance, ⟨φ, hφ, hbij⟩⟩
  refine ⟨by rw [hlhs], fun x y ↦ ?_, fun x ↦ ?_, fun h1 ↦ ?_⟩
  · rw [hright]
    rfl
  · rw [hright]
  · simp only [φ, inv_one, mul_one] at h1
    have h0 := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) h1
    simp [c] at h0

end ConcreteCorrespondenceWitnesses

end Papers.arxiv_2209_07203
