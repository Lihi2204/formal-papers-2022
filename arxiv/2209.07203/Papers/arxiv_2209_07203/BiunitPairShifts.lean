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

public import Mathlib.Algebra.Group.Opposite
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2209_07203.BiunitPairs

/-!
# Biunit Pair Shift Subgroups, Anti-Morphisms, and Subsemiheaps

Formalization of Sections 6–8 of the biunit-pair development in Section 3 (`\label{sec:main}`) of
B. Rybołowicz and C. Zapata-Carratalá, *Biunit pairs in semiheaps and associated semigroups*,
`arXiv:2209.07203v1` (2022-09-15), inside `namespace Papers.«arxiv-2209.07203»`.

## Main declarations

- **Shift subgroup `U` and warp equivalences (`\label{lem:bicurryings}`, `\label{cor:warpequiv}`)**:
  `Papers.«arxiv-2209.07203».IsBiunitPair.middleShiftEquivSelfLeft`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.middleShiftEquivSelfRight`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.middleShiftEquivLeftRight`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.middleShiftEquivRightLeft`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.shiftSubgroup`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.rightShiftEquivSelfLeft`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.rightShiftEquivSelfRight`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.leftShiftEquivSelfLeft`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.leftShiftEquivSelfRight`, shift factorizations,
  mixed-shift identities, `Papers.«arxiv-2209.07203».exists_middleShift_comp_ne_leftShift`, and
  warp equivalences (`Papers.«arxiv-2209.07203».IsBiunitPair.warpEquiv_leftShift_self_left`,
  `warpEquiv_leftShift_self_right`, `warpEquiv_rightShift_self_left`,
  `warpEquiv_rightShift_self_right`).
- **Retract anti-automorphisms and anti-isomorphisms (lines 995–1014)**:
  `Papers.«arxiv-2209.07203».IsBiunitPair.middleShiftLeftRight_map_retract_left`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.middleShiftLeftRight_map_retract_right`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.middleShiftSelfLeft_map_retract`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.antiAutLeftLeft`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.antiAutLeftRight`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.antiAutRightLeft`,
  `Papers.«arxiv-2209.07203».IsBiunitPair.antiAutRightRight`, and
  `Papers.«arxiv-2209.07203».IsBiunitPair.antiIsoSelfLeft`.
- **Subsemiheaps of biunit pairs (`\label{lem:biunit:subset}`, lines 1018–1033)**:
  `Papers.«arxiv-2209.07203».IsLeftBiunitPair.br`,
  `Papers.«arxiv-2209.07203».IsRightBiunitPair.br`, `Papers.«arxiv-2209.07203».IsBiunitPair.br`,
  `Papers.«arxiv-2209.07203».biunitPairSubsemiheap`,
  `Papers.«arxiv-2209.07203».biunitPairElementsSubsemiheap`, and the one-sided counterexamples
  `Papers.«arxiv-2209.07203».erratum_leftBiunitPairs_not_closed`,
  `Papers.«arxiv-2209.07203».erratum_rightBiunitPairs_not_closed`.

## Source correspondence

`Biunitpairs_arxiv.tex` (`arXiv:2209.07203v1`, `\label{sec:main}`,
lines 961–1033):
- `\label{lem:bicurryings}`: middle-shift permutations (`middleShiftEquivSelfLeft`,
  `middleShiftEquivSelfRight`, `middleShiftEquivLeftRight`, `middleShiftEquivRightLeft`),
  subgroup `shiftSubgroup`, and right/left shift permutations (`rightShiftEquivSelfLeft`,
  `rightShiftEquivSelfRight`, `leftShiftEquivSelfLeft`, `leftShiftEquivSelfRight`).
- `\label{cor:warpequiv}`: factorizations `rightShiftEquivSelfLeft_eq_mul_left`,
  `rightShiftEquivSelfLeft_eq_mul_right`, `leftShiftEquivSelfLeft_eq_mul_left`,
  `leftShiftEquivSelfLeft_eq_mul_right`, membership in `shiftSubgroup`, mixed-shift identities, and
  warp equivalences `warpEquiv_leftShift_self_left` through `warpEquiv_rightShift_self_right`.
- Anti-automorphism lemma (lines 995–1014): `middleShiftLeftRight_map_retract_left`,
  `middleShiftLeftRight_map_retract_right`, `middleShiftSelfLeft_map_retract`, `antiAutLeftLeft`,
  `antiAutLeftRight`, `antiAutRightLeft`, `antiAutRightRight`, `antiIsoSelfLeft`.
- `\label{lem:biunit:subset}` and corollary (lines 1018–1033): `IsLeftBiunitPair.br`,
  `IsRightBiunitPair.br`, `IsBiunitPair.br`, `biunitPairSubsemiheap`,
  `biunitPairElementsSubsemiheap`, `erratum_leftBiunitPairs_not_closed`,
  `erratum_rightBiunitPairs_not_closed`.
-/

public section

namespace Papers.arxiv_2209_07203

/-! ### Section 6: Shift Subgroup `U` and Warp Equivalences -/

namespace IsBiunitPair

section ShiftSubgroup

variable {S : Type*} [Semiheap S] {a b : S} (h : IsBiunitPair a b)

include h

/-- The middle-shift permutation `μ_{aa}(x) = ⁅a, x, a⁆` induced by a biunit pair `(a, b)`,
with inverse `μ_{bb}`. -/
@[expose]
def middleShiftEquivSelfLeft : Equiv.Perm S where
  toFun := Ternar.middleShift a a
  invFun := Ternar.middleShift b b
  left_inv x := by
    simp only [Ternar.middleShift_apply]
    rw [← Semiheap.br_assoc_left b a x a b, h.symm.1 x, h.2 x]
  right_inv x := by
    simp only [Ternar.middleShift_apply]
    rw [← Semiheap.br_assoc_left a b x b a, h.1 x, h.symm.2 x]

/-- The middle-shift permutation `μ_{bb}(x) = ⁅b, x, b⁆` induced by a biunit pair `(a, b)`,
inverse to `μ_{aa}`. -/
@[expose]
def middleShiftEquivSelfRight : Equiv.Perm S :=
  h.symm.middleShiftEquivSelfLeft

/-- The involutive middle-shift permutation `μ_{ab}(x) = ⁅a, x, b⁆` induced by `(a, b)`. -/
@[expose]
def middleShiftEquivLeftRight : Equiv.Perm S where
  toFun := Ternar.middleShift a b
  invFun := Ternar.middleShift a b
  left_inv x := by
    simp only [Ternar.middleShift_apply]
    rw [← Semiheap.br_assoc_left a b x a b, h.1 x, h.2 x]
  right_inv x := by
    simp only [Ternar.middleShift_apply]
    rw [← Semiheap.br_assoc_left a b x a b, h.1 x, h.2 x]

/-- The involutive middle-shift permutation `μ_{ba}(x) = ⁅b, x, a⁆` induced by `(a, b)`. -/
@[expose]
def middleShiftEquivRightLeft : Equiv.Perm S :=
  h.symm.middleShiftEquivLeftRight

@[simp, grind =] theorem middleShiftEquivSelfLeft_apply (x : S) :
    h.middleShiftEquivSelfLeft x = Ternar.br a x a := rfl
@[simp, grind =] theorem middleShiftEquivSelfRight_apply (x : S) :
    h.middleShiftEquivSelfRight x = Ternar.br b x b := rfl
@[simp, grind =] theorem middleShiftEquivLeftRight_apply (x : S) :
    h.middleShiftEquivLeftRight x = Ternar.br a x b := rfl
@[simp, grind =] theorem middleShiftEquivRightLeft_apply (x : S) :
    h.middleShiftEquivRightLeft x = Ternar.br b x a := rfl

@[simp] theorem middleShiftEquivSelfLeft_inv :
    (h.middleShiftEquivSelfLeft)⁻¹ = h.middleShiftEquivSelfRight := by ext x; rfl
@[simp] theorem middleShiftEquivSelfRight_inv :
    (h.middleShiftEquivSelfRight)⁻¹ = h.middleShiftEquivSelfLeft := by ext x; rfl

/-- `μ_{ab}` is involutive in `Equiv.Perm S`: `μ_{ab} * μ_{ab} = 1`. -/
@[simp] theorem middleShiftEquivLeftRight_mul_self :
    h.middleShiftEquivLeftRight * h.middleShiftEquivLeftRight = 1 := by
  ext x; rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  exact h.middleShiftEquivLeftRight.left_inv x

/-- `μ_{ba}` is involutive in `Equiv.Perm S`: `μ_{ba} * μ_{ba} = 1`. -/
@[simp] theorem middleShiftEquivRightLeft_mul_self :
    h.middleShiftEquivRightLeft * h.middleShiftEquivRightLeft = 1 :=
  h.symm.middleShiftEquivLeftRight_mul_self

/-- The subgroup `U = ⟨Id, μ_{aa}, μ_{bb}, μ_{ab}, μ_{ba}⟩` of `Equiv.Perm S` generated by the
middle shifts of a biunit pair `(a, b)`. -/
@[expose]
def shiftSubgroup : Subgroup (Equiv.Perm S) :=
  Subgroup.closure
    { (1 : Equiv.Perm S), h.middleShiftEquivSelfLeft, h.middleShiftEquivSelfRight,
      h.middleShiftEquivLeftRight, h.middleShiftEquivRightLeft }

/-- Definitional unfolding of `IsBiunitPair.shiftSubgroup`. -/
theorem shiftSubgroup_def :
    h.shiftSubgroup =
      Subgroup.closure
        { (1 : Equiv.Perm S), h.middleShiftEquivSelfLeft, h.middleShiftEquivSelfRight,
          h.middleShiftEquivLeftRight, h.middleShiftEquivRightLeft } := rfl

/-- `μ_{aa}` belongs to `h.shiftSubgroup`. -/
theorem middleShiftEquivSelfLeft_mem : h.middleShiftEquivSelfLeft ∈ h.shiftSubgroup :=
  Subgroup.subset_closure (by simp)
/-- `μ_{bb}` belongs to `h.shiftSubgroup`. -/
theorem middleShiftEquivSelfRight_mem : h.middleShiftEquivSelfRight ∈ h.shiftSubgroup :=
  Subgroup.subset_closure (by simp)
/-- `μ_{ab}` belongs to `h.shiftSubgroup`. -/
theorem middleShiftEquivLeftRight_mem : h.middleShiftEquivLeftRight ∈ h.shiftSubgroup :=
  Subgroup.subset_closure (by simp)
/-- `μ_{ba}` belongs to `h.shiftSubgroup`. -/
theorem middleShiftEquivRightLeft_mem : h.middleShiftEquivRightLeft ∈ h.shiftSubgroup :=
  Subgroup.subset_closure (by simp)

private theorem rightShift_self_eq_middle_comp (x : S) :
    Ternar.br x a a = Ternar.br a (Ternar.br a x b) a := by
  rw [← Semiheap.br_assoc_left a b x a a, h.1 x]

private theorem rightShift_self_eq_middle_comp' (x : S) :
    Ternar.br x a a = Ternar.br b (Ternar.br a x a) a := by
  rw [← Semiheap.br_assoc_left b a x a a, h.symm.1 x]

private theorem leftShift_self_eq_middle_comp (x : S) :
    Ternar.br a a x = Ternar.br a (Ternar.br a x a) b := by
  rw [Semiheap.br_assoc_mid_right a a x a b, h.2 x]

private theorem leftShift_self_eq_middle_comp' (x : S) :
    Ternar.br a a x = Ternar.br a (Ternar.br b x a) a := by
  rw [Semiheap.br_assoc_mid_right a a x b a, h.symm.2 x]

/-- The right-shift permutation `ρ_{aa}(x) = ⁅x, a, a⁆`, with inverse `ρ_{bb}`. -/
@[expose]
def rightShiftEquivSelfLeft : Equiv.Perm S where
  toFun := Ternar.rightShift a a
  invFun := Ternar.rightShift b b
  left_inv x := by
    simp only [Ternar.rightShift_apply]
    calc Ternar.br (Ternar.br x a a) b b
      _ = Ternar.br (Ternar.br a (Ternar.br a x b) a) b b := by
          rw [rightShift_self_eq_middle_comp h x]
      _ = Ternar.br a (Ternar.br b (Ternar.br a (Ternar.br a x b) a) b) b :=
          rightShift_self_eq_middle_comp' h.symm _
      _ = Ternar.br a (Ternar.br a x b) b := by
          rw [show Ternar.br b (Ternar.br a (Ternar.br a x b) a) b = Ternar.br a x b from
            h.middleShiftEquivSelfLeft.left_inv _]
      _ = x := h.middleShiftEquivLeftRight.left_inv x
  right_inv x := by
    simp only [Ternar.rightShift_apply]
    calc Ternar.br (Ternar.br x b b) a a
      _ = Ternar.br (Ternar.br b (Ternar.br b x a) b) a a := by
          rw [rightShift_self_eq_middle_comp h.symm x]
      _ = Ternar.br b (Ternar.br a (Ternar.br b (Ternar.br b x a) b) a) a :=
          rightShift_self_eq_middle_comp' h _
      _ = Ternar.br b (Ternar.br b x a) a := by
          rw [show Ternar.br a (Ternar.br b (Ternar.br b x a) b) a = Ternar.br b x a from
            h.middleShiftEquivSelfLeft.right_inv _]
      _ = x := h.middleShiftEquivRightLeft.left_inv x

/-- The right-shift permutation `ρ_{bb}(x) = ⁅x, b, b⁆`, inverse to `ρ_{aa}`. -/
@[expose]
def rightShiftEquivSelfRight : Equiv.Perm S :=
  h.symm.rightShiftEquivSelfLeft

/-- The left-shift permutation `λ_{aa}(x) = ⁅a, a, x⁆`, with inverse `λ_{bb}`. -/
@[expose]
def leftShiftEquivSelfLeft : Equiv.Perm S where
  toFun := Ternar.leftShift a a
  invFun := Ternar.leftShift b b
  left_inv x := by
    simp only [Ternar.leftShift_apply]
    calc Ternar.br b b (Ternar.br a a x)
      _ = Ternar.br b b (Ternar.br a (Ternar.br a x a) b) := by
          rw [leftShift_self_eq_middle_comp h x]
      _ = Ternar.br b (Ternar.br a (Ternar.br a (Ternar.br a x a) b) b) b :=
          leftShift_self_eq_middle_comp' h.symm _
      _ = Ternar.br b (Ternar.br a x a) b := by
          rw [show Ternar.br a (Ternar.br a (Ternar.br a x a) b) b = Ternar.br a x a from
            h.middleShiftEquivLeftRight.left_inv _]
      _ = x := h.middleShiftEquivSelfLeft.left_inv x
  right_inv x := by
    simp only [Ternar.leftShift_apply]
    calc Ternar.br a a (Ternar.br b b x)
      _ = Ternar.br a a (Ternar.br b (Ternar.br a x b) b) := by
          rw [leftShift_self_eq_middle_comp' h.symm x]
      _ = Ternar.br a (Ternar.br a (Ternar.br b (Ternar.br a x b) b) a) b :=
          leftShift_self_eq_middle_comp h _
      _ = Ternar.br a (Ternar.br a x b) b := by
          rw [show Ternar.br a (Ternar.br b (Ternar.br a x b) b) a = Ternar.br a x b from
            h.middleShiftEquivSelfLeft.right_inv _]
      _ = x := h.middleShiftEquivLeftRight.left_inv x

/-- The left-shift permutation `λ_{bb}(x) = ⁅b, b, x⁆`, inverse to `λ_{aa}`. -/
@[expose]
def leftShiftEquivSelfRight : Equiv.Perm S :=
  h.symm.leftShiftEquivSelfLeft

@[simp, grind =] theorem rightShiftEquivSelfLeft_apply (x : S) :
    h.rightShiftEquivSelfLeft x = Ternar.br x a a := rfl
@[simp, grind =] theorem rightShiftEquivSelfRight_apply (x : S) :
    h.rightShiftEquivSelfRight x = Ternar.br x b b := rfl
@[simp, grind =] theorem leftShiftEquivSelfLeft_apply (x : S) :
    h.leftShiftEquivSelfLeft x = Ternar.br a a x := rfl
@[simp, grind =] theorem leftShiftEquivSelfRight_apply (x : S) :
    h.leftShiftEquivSelfRight x = Ternar.br b b x := rfl

@[simp] theorem rightShiftEquivSelfLeft_inv :
    (h.rightShiftEquivSelfLeft)⁻¹ = h.rightShiftEquivSelfRight := by ext x; rfl
@[simp] theorem rightShiftEquivSelfRight_inv :
    (h.rightShiftEquivSelfRight)⁻¹ = h.rightShiftEquivSelfLeft := by ext x; rfl
@[simp] theorem leftShiftEquivSelfLeft_inv :
    (h.leftShiftEquivSelfLeft)⁻¹ = h.leftShiftEquivSelfRight := by ext x; rfl
@[simp] theorem leftShiftEquivSelfRight_inv :
    (h.leftShiftEquivSelfRight)⁻¹ = h.leftShiftEquivSelfLeft := by ext x; rfl

/-- Factorization `ρ_{aa} = μ_{aa} ∘ μ_{ab}`. -/
theorem rightShiftEquivSelfLeft_eq_mul_left :
    h.rightShiftEquivSelfLeft = h.middleShiftEquivSelfLeft * h.middleShiftEquivLeftRight := by
  ext x; exact rightShift_self_eq_middle_comp h x
/-- Factorization `ρ_{aa} = μ_{ba} ∘ μ_{aa}`. -/
theorem rightShiftEquivSelfLeft_eq_mul_right :
    h.rightShiftEquivSelfLeft = h.middleShiftEquivRightLeft * h.middleShiftEquivSelfLeft := by
  ext x; exact rightShift_self_eq_middle_comp' h x
/-- Factorization `ρ_{bb} = μ_{bb} ∘ μ_{ba}`. -/
theorem rightShiftEquivSelfRight_eq_mul_left :
    h.rightShiftEquivSelfRight = h.middleShiftEquivSelfRight * h.middleShiftEquivRightLeft :=
  rightShiftEquivSelfLeft_eq_mul_left h.symm
/-- Factorization `ρ_{bb} = μ_{ab} ∘ μ_{bb}`. -/
theorem rightShiftEquivSelfRight_eq_mul_right :
    h.rightShiftEquivSelfRight = h.middleShiftEquivLeftRight * h.middleShiftEquivSelfRight :=
  rightShiftEquivSelfLeft_eq_mul_right h.symm

/-- Factorization `λ_{aa} = μ_{ab} ∘ μ_{aa}`. -/
theorem leftShiftEquivSelfLeft_eq_mul_left :
    h.leftShiftEquivSelfLeft = h.middleShiftEquivLeftRight * h.middleShiftEquivSelfLeft := by
  ext x; exact leftShift_self_eq_middle_comp h x
/-- Factorization `λ_{aa} = μ_{aa} ∘ μ_{ba}`. -/
theorem leftShiftEquivSelfLeft_eq_mul_right :
    h.leftShiftEquivSelfLeft = h.middleShiftEquivSelfLeft * h.middleShiftEquivRightLeft := by
  ext x; exact leftShift_self_eq_middle_comp' h x
/-- Factorization `λ_{bb} = μ_{ba} ∘ μ_{bb}`. -/
theorem leftShiftEquivSelfRight_eq_mul_left :
    h.leftShiftEquivSelfRight = h.middleShiftEquivRightLeft * h.middleShiftEquivSelfRight :=
  leftShiftEquivSelfLeft_eq_mul_left h.symm
/-- Factorization `λ_{bb} = μ_{bb} ∘ μ_{ab}`. -/
theorem leftShiftEquivSelfRight_eq_mul_right :
    h.leftShiftEquivSelfRight = h.middleShiftEquivSelfRight * h.middleShiftEquivLeftRight :=
  leftShiftEquivSelfLeft_eq_mul_right h.symm

/-- `ρ_{aa}` belongs to `h.shiftSubgroup`. -/
theorem rightShiftEquivSelfLeft_mem : h.rightShiftEquivSelfLeft ∈ h.shiftSubgroup := by
  rw [rightShiftEquivSelfLeft_eq_mul_left]
  exact Subgroup.mul_mem _ h.middleShiftEquivSelfLeft_mem h.middleShiftEquivLeftRight_mem
/-- `ρ_{bb}` belongs to `h.shiftSubgroup`. -/
theorem rightShiftEquivSelfRight_mem : h.rightShiftEquivSelfRight ∈ h.shiftSubgroup := by
  rw [rightShiftEquivSelfRight_eq_mul_left]
  exact Subgroup.mul_mem _ h.middleShiftEquivSelfRight_mem h.middleShiftEquivRightLeft_mem
/-- `λ_{aa}` belongs to `h.shiftSubgroup`. -/
theorem leftShiftEquivSelfLeft_mem : h.leftShiftEquivSelfLeft ∈ h.shiftSubgroup := by
  rw [leftShiftEquivSelfLeft_eq_mul_left]
  exact Subgroup.mul_mem _ h.middleShiftEquivLeftRight_mem h.middleShiftEquivSelfLeft_mem
/-- `λ_{bb}` belongs to `h.shiftSubgroup`. -/
theorem leftShiftEquivSelfRight_mem : h.leftShiftEquivSelfRight ∈ h.shiftSubgroup := by
  rw [leftShiftEquivSelfRight_eq_mul_left]
  exact Subgroup.mul_mem _ h.middleShiftEquivRightLeft_mem h.middleShiftEquivSelfRight_mem

/-- The mixed left shift `λ_{ab}` equals the identity map `id`. -/
theorem leftShift_leftRight_eq : Ternar.leftShift a b = _root_.id := funext h.1
/-- The mixed left shift `λ_{ba}` equals the identity map `id`. -/
theorem leftShift_rightLeft_eq : Ternar.leftShift b a = _root_.id := funext h.symm.1
/-- The mixed right shift `ρ_{ab}` equals the identity map `id`. -/
theorem rightShift_leftRight_eq : Ternar.rightShift a b = _root_.id := funext h.2
/-- The mixed right shift `ρ_{ba}` equals the identity map `id`. -/
theorem rightShift_rightLeft_eq : Ternar.rightShift b a = _root_.id := funext h.symm.2

/-- `S` is warp equivalent to `S_{λ_{aa}}`. -/
theorem warpEquiv_leftShift_self_left :
    WarpEquiv ‹Semiheap S› (isWarp_leftShift_self a).toSemiheap :=
  Relation.ReflTransGen.single
    ⟨h.leftShiftEquivSelfLeft, show IsWarp (h.leftShiftEquivSelfLeft : S → S) from
      isWarp_leftShift_self a, Semiheap.ext fun _ _ _ ↦ rfl⟩

/-- `S` is warp equivalent to `S_{λ_{bb}}`. -/
theorem warpEquiv_leftShift_self_right :
    WarpEquiv ‹Semiheap S› (isWarp_leftShift_self b).toSemiheap :=
  h.symm.warpEquiv_leftShift_self_left

/-- `S` is warp equivalent to `S_{ρ_{aa}}`. -/
theorem warpEquiv_rightShift_self_left :
    WarpEquiv ‹Semiheap S› (isWarp_rightShift_self a).toSemiheap :=
  Relation.ReflTransGen.single
    ⟨h.rightShiftEquivSelfLeft, show IsWarp (h.rightShiftEquivSelfLeft : S → S) from
      isWarp_rightShift_self a, Semiheap.ext fun _ _ _ ↦ rfl⟩

/-- `S` is warp equivalent to `S_{ρ_{bb}}`. -/
theorem warpEquiv_rightShift_self_right :
    WarpEquiv ‹Semiheap S› (isWarp_rightShift_self b).toSemiheap :=
  h.symm.warpEquiv_rightShift_self_left

end ShiftSubgroup

end IsBiunitPair

/-- Witness on `Equiv.Perm (Fin 3)` (equipped with the switch `x ↦ swap 0 1 * x⁻¹` and biunit pair
`(swap 0 1, 1)`) showing that `μ_{aa} ∘ μ_{ab} ≠ λ_{aa}` in general, confirming the composition
order `λ_{aa} = μ_{ab} ∘ μ_{aa}` in `IsBiunitPair.leftShiftEquivSelfLeft_eq_mul_left`. -/
theorem exists_middleShift_comp_ne_leftShift :
    ∃ (S : Type) (s : Semiheap S) (a b : S),
      @IsBiunitPair S s.toTernar a b ∧
        @Ternar.middleShift S s.toTernar a a ∘ @Ternar.middleShift S s.toTernar a b ≠
          @Ternar.leftShift S s.toTernar a a := by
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
  refine ⟨Equiv.Perm (Fin 3), s, c, 1, hab, fun hcomp ↦ ?_⟩
  let x₀ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hx := congrArg (fun f : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) ↦ f x₀ 0) hcomp
  simp only [Function.comp_apply] at hx
  rw [@Ternar.middleShift_apply (Equiv.Perm (Fin 3)) s.toTernar,
    @Ternar.middleShift_apply (Equiv.Perm (Fin 3)) s.toTernar,
    @Ternar.leftShift_apply (Equiv.Perm (Fin 3)) s.toTernar] at hx
  change s.br c (s.br c x₀ 1) c 0 = s.br c c x₀ 0 at hx
  have hbr : ∀ u v w : Equiv.Perm (Fin 3), s.br u v w = u * (c * v⁻¹) * w := fun _ _ _ ↦ rfl
  simp only [hbr, mul_inv_rev, inv_inv, mul_one, hc_inv, mul_assoc] at hx
  have hx' : (x₀ * c) 0 = (c * x₀) 0 := by
    simpa only [Equiv.Perm.one_apply, ← mul_assoc, hc_sq, one_mul, mul_one] using hx
  have hfin : (2 : Fin 3) = 1 := by
    simp only [c, x₀, Equiv.Perm.mul_apply, Equiv.swap_apply_def] at hx'
    exact hx'
  exact absurd hfin (by decide)

/-! ### Section 7: Anti-Automorphisms and Anti-Isomorphisms on Retract Semigroups -/

namespace IsBiunitPair

section AntiMorphisms

variable {S : Type*} [Semiheap S] {a b : S} (h : IsBiunitPair a b)

include h

/-- `μ_{ab}` is an anti-endomorphism of the `a`-retract semigroup `Semiheap.retractSemigroup S a`:
`μ_{ab}(x ⬝_a y) = μ_{ab}(y) ⬝_a μ_{ab}(x)`. -/
theorem middleShiftLeftRight_map_retract_left (x y : S) :
    Ternar.middleShift a b (Ternar.br x a y) =
      Ternar.br (Ternar.middleShift a b y) a (Ternar.middleShift a b x) := by
  simp only [Ternar.middleShift_apply]
  calc Ternar.br a (Ternar.br x a y) b
    _ = Ternar.br a y (Ternar.br a x b) := Semiheap.br_assoc_mid_right a y a x b
    _ = Ternar.br a (Ternar.br a b y) (Ternar.br a x b) := by rw [h.1 y]
    _ = Ternar.br (Ternar.br a y b) a (Ternar.br a x b) :=
        (Semiheap.br_assoc_left a y b a (Ternar.br a x b)).symm

/-- `μ_{ab}` is an anti-endomorphism of the `b`-retract semigroup `Semiheap.retractSemigroup S b`:
`μ_{ab}(x ⬝_b y) = μ_{ab}(y) ⬝_b μ_{ab}(x)`. -/
theorem middleShiftLeftRight_map_retract_right (x y : S) :
    Ternar.middleShift a b (Ternar.br x b y) =
      Ternar.br (Ternar.middleShift a b y) b (Ternar.middleShift a b x) := by
  simp only [Ternar.middleShift_apply]
  calc Ternar.br a (Ternar.br x b y) b
    _ = Ternar.br a y (Ternar.br b x b) := Semiheap.br_assoc_mid_right a y b x b
    _ = Ternar.br a y (Ternar.br (Ternar.br b b a) x b) := by rw [h.symm.2 b]
    _ = Ternar.br a y (Ternar.br b b (Ternar.br a x b)) := by
        rw [Semiheap.br_assoc_right b b a x b]
    _ = Ternar.br (Ternar.br a y b) b (Ternar.br a x b) :=
        (Semiheap.br_assoc_right a y b b (Ternar.br a x b)).symm

/-- `μ_{aa}` is an anti-homomorphism from `(S, ⬝_a)` to `(S, ⬝_b)`:
`μ_{aa}(x ⬝_a y) = μ_{aa}(y) ⬝_b μ_{aa}(x)`. -/
theorem middleShiftSelfLeft_map_retract (x y : S) :
    Ternar.middleShift a a (Ternar.br x a y) =
      Ternar.br (Ternar.middleShift a a y) b (Ternar.middleShift a a x) := by
  simp only [Ternar.middleShift_apply]
  calc Ternar.br a (Ternar.br x a y) a
    _ = Ternar.br a (Ternar.br x (Ternar.br a b a) y) a := by rw [h.1 a]
    _ = Ternar.br (Ternar.br a y (Ternar.br a b a)) x a :=
        (Semiheap.br_assoc_left a y (Ternar.br a b a) x a).symm
    _ = Ternar.br (Ternar.br (Ternar.br a y a) b a) x a := by
        rw [← Semiheap.br_assoc_right a y a b a]
    _ = Ternar.br (Ternar.br a y a) b (Ternar.br a x a) :=
        Semiheap.br_assoc_right (Ternar.br a y a) b a x a

/-- `μ_{ab}` as an involutive anti-automorphism of `Semiheap.retractSemigroup S a`. -/
@[expose]
def antiAutLeftLeft :
    @MulEquiv S Sᵐᵒᵖ (Semiheap.retractSemigroup S a).toMul
      (@MulOpposite.instMul S (Semiheap.retractSemigroup S a).toMul) :=
  @MulEquiv.mk S Sᵐᵒᵖ (Semiheap.retractSemigroup S a).toMul
    (@MulOpposite.instMul S (Semiheap.retractSemigroup S a).toMul)
    (h.middleShiftEquivLeftRight.trans MulOpposite.opEquiv)
    (fun x y ↦ by
      change MulOpposite.op
          (Ternar.middleShift a b ((Semiheap.retractSemigroup S a).mul x y)) =
        @Mul.mul Sᵐᵒᵖ (@MulOpposite.instMul S (Semiheap.retractSemigroup S a).toMul)
          (MulOpposite.op (Ternar.middleShift a b x))
          (MulOpposite.op (Ternar.middleShift a b y))
      rw [Semiheap.retractSemigroup_mul, middleShiftLeftRight_map_retract_left h x y]
      exact @MulOpposite.op_mul S (Semiheap.retractSemigroup S a).toMul
        (Ternar.middleShift a b y) (Ternar.middleShift a b x))

@[simp] theorem antiAutLeftLeft_apply (x : S) :
    h.antiAutLeftLeft x = MulOpposite.op (Ternar.br a x b) := rfl

/-- `μ_{ba}` as an involutive anti-automorphism of `Semiheap.retractSemigroup S a`. -/
@[expose]
def antiAutLeftRight :
    @MulEquiv S Sᵐᵒᵖ (Semiheap.retractSemigroup S a).toMul
      (@MulOpposite.instMul S (Semiheap.retractSemigroup S a).toMul) :=
  @MulEquiv.mk S Sᵐᵒᵖ (Semiheap.retractSemigroup S a).toMul
    (@MulOpposite.instMul S (Semiheap.retractSemigroup S a).toMul)
    (h.middleShiftEquivRightLeft.trans MulOpposite.opEquiv)
    (fun x y ↦ by
      change MulOpposite.op
          (Ternar.middleShift b a ((Semiheap.retractSemigroup S a).mul x y)) =
        @Mul.mul Sᵐᵒᵖ (@MulOpposite.instMul S (Semiheap.retractSemigroup S a).toMul)
          (MulOpposite.op (Ternar.middleShift b a x))
          (MulOpposite.op (Ternar.middleShift b a y))
      rw [Semiheap.retractSemigroup_mul, middleShiftLeftRight_map_retract_right h.symm x y]
      exact @MulOpposite.op_mul S (Semiheap.retractSemigroup S a).toMul
        (Ternar.middleShift b a y) (Ternar.middleShift b a x))

@[simp] theorem antiAutLeftRight_apply (x : S) :
    h.antiAutLeftRight x = MulOpposite.op (Ternar.br b x a) := rfl

/-- `μ_{ab}` as an involutive anti-automorphism of `Semiheap.retractSemigroup S b`. -/
@[expose]
def antiAutRightLeft :
    @MulEquiv S Sᵐᵒᵖ (Semiheap.retractSemigroup S b).toMul
      (@MulOpposite.instMul S (Semiheap.retractSemigroup S b).toMul) :=
  h.symm.antiAutLeftRight

@[simp] theorem antiAutRightLeft_apply (x : S) :
    h.antiAutRightLeft x = MulOpposite.op (Ternar.br a x b) := rfl

/-- `μ_{ba}` as an involutive anti-automorphism of `Semiheap.retractSemigroup S b`. -/
@[expose]
def antiAutRightRight :
    @MulEquiv S Sᵐᵒᵖ (Semiheap.retractSemigroup S b).toMul
      (@MulOpposite.instMul S (Semiheap.retractSemigroup S b).toMul) :=
  h.symm.antiAutLeftLeft

@[simp] theorem antiAutRightRight_apply (x : S) :
    h.antiAutRightRight x = MulOpposite.op (Ternar.br b x a) := rfl

/-- `μ_{aa}` as an anti-isomorphism from `Semiheap.retractSemigroup S a` to
`Semiheap.retractSemigroup S b`. -/
@[expose]
def antiIsoSelfLeft :
    @MulEquiv S Sᵐᵒᵖ (Semiheap.retractSemigroup S a).toMul
      (@MulOpposite.instMul S (Semiheap.retractSemigroup S b).toMul) :=
  @MulEquiv.mk S Sᵐᵒᵖ (Semiheap.retractSemigroup S a).toMul
    (@MulOpposite.instMul S (Semiheap.retractSemigroup S b).toMul)
    (h.middleShiftEquivSelfLeft.trans MulOpposite.opEquiv)
    (fun x y ↦ by
      change MulOpposite.op
          (Ternar.middleShift a a ((Semiheap.retractSemigroup S a).mul x y)) =
        @Mul.mul Sᵐᵒᵖ (@MulOpposite.instMul S (Semiheap.retractSemigroup S b).toMul)
          (MulOpposite.op (Ternar.middleShift a a x))
          (MulOpposite.op (Ternar.middleShift a a y))
      rw [Semiheap.retractSemigroup_mul, middleShiftSelfLeft_map_retract h x y]
      exact @MulOpposite.op_mul S (Semiheap.retractSemigroup S b).toMul
        (Ternar.middleShift a a y) (Ternar.middleShift a a x))

@[simp] theorem antiIsoSelfLeft_apply (x : S) :
    h.antiIsoSelfLeft x = MulOpposite.op (Ternar.br a x a) := rfl

end AntiMorphisms

end IsBiunitPair

/-! ### Section 8: Subsemiheaps of Biunit Pairs and One-Sided Counterexamples -/

section Subsemiheaps

variable {S : Type*} [Semiheap S]

/-- Closure of left biunit pairs under `[a, c, e], [b, d, g]` when `(c, d)` is a right biunit
pair. -/
theorem IsLeftBiunitPair.br {a b c d e g : S} (hab : IsLeftBiunitPair a b)
    (hcd : IsRightBiunitPair c d) (heg : IsLeftBiunitPair e g) :
    IsLeftBiunitPair (Ternar.br a c e) (Ternar.br b d g) := by
  intro x
  calc Ternar.br (Ternar.br a c e) (Ternar.br b d g) x
    _ = Ternar.br (Ternar.br (Ternar.br a c e) g d) b x :=
        (Semiheap.br_assoc_left (Ternar.br a c e) g d b x).symm
    _ = Ternar.br (Ternar.br a c (Ternar.br e g d)) b x := by
        rw [Semiheap.br_assoc_right a c e g d]
    _ = Ternar.br (Ternar.br a c d) b x := by rw [heg d]
    _ = Ternar.br a (Ternar.br b d c) x := Semiheap.br_assoc_left a c d b x
    _ = Ternar.br a b x := by rw [hcd.symm b]
    _ = x := hab x

/-- Closure of right biunit pairs under `[a, c, e], [b, d, g]` when `(c, d)` is a left biunit
pair. -/
theorem IsRightBiunitPair.br {a b c d e g : S} (hab : IsRightBiunitPair a b)
    (hcd : IsLeftBiunitPair c d) (heg : IsRightBiunitPair e g) :
    IsRightBiunitPair (Ternar.br a c e) (Ternar.br b d g) := by
  intro x
  calc Ternar.br x (Ternar.br a c e) (Ternar.br b d g)
    _ = Ternar.br (Ternar.br x (Ternar.br a c e) b) d g :=
        (Semiheap.br_assoc_right x (Ternar.br a c e) b d g).symm
    _ = Ternar.br (Ternar.br x e (Ternar.br c a b)) d g := by
        rw [Semiheap.br_assoc_mid_right x e c a b]
    _ = Ternar.br (Ternar.br x e c) d g := by rw [hab c]
    _ = Ternar.br x e (Ternar.br c d g) := Semiheap.br_assoc_right x e c d g
    _ = Ternar.br x e g := by rw [hcd g]
    _ = x := heg x

/-- Closure of two-sided biunit pairs under the coordinatewise ternary bracket on `S × S`. -/
theorem IsBiunitPair.br {a b c d e g : S} (hab : IsBiunitPair a b) (hcd : IsBiunitPair c d)
    (heg : IsBiunitPair e g) :
    IsBiunitPair (Ternar.br a c e) (Ternar.br b d g) :=
  ⟨hab.1.br hcd.2 heg.1, hab.2.br hcd.1 heg.2⟩

variable (S)

/-- The subsemiheap of `S × S` consisting of all two-sided biunit pairs in `S`. -/
@[expose]
def biunitPairSubsemiheap : Subsemiheap (S × S) where
  carrier := { p : S × S | IsBiunitPair p.1 p.2 }
  br_mem' := fun ha hb hc ↦ IsBiunitPair.br ha hb hc

@[simp, grind =] theorem mem_biunitPairSubsemiheap (p : S × S) :
    p ∈ biunitPairSubsemiheap S ↔ IsBiunitPair p.1 p.2 := Iff.rfl

/-- The subsemiheap of `S` consisting of all elements belonging to a two-sided biunit pair. -/
@[expose]
def biunitPairElementsSubsemiheap : Subsemiheap S where
  carrier := { a : S | ∃ b : S, IsBiunitPair a b }
  br_mem' := by
    rintro a c e ⟨b, hab⟩ ⟨d, hcd⟩ ⟨g, heg⟩
    exact ⟨Ternar.br b d g, hab.br hcd heg⟩

@[simp, grind =] theorem mem_biunitPairElementsSubsemiheap (a : S) :
    a ∈ biunitPairElementsSubsemiheap S ↔ ∃ b : S, IsBiunitPair a b := Iff.rfl

end Subsemiheaps

section SetRelCounterexamples

open scoped SetRel

private def natSuccRel : SetRel ℕ ℕ := { p : ℕ × ℕ | p.1 + 1 = p.2 }

private theorem mem_natSuccRel (a b : ℕ) : (a, b) ∈ natSuccRel ↔ a + 1 = b := Iff.rfl

private lemma natSuccRel_comp_inv : natSuccRel ○ natSuccRel.inv = SetRel.id := by
  ext ⟨a, c⟩
  simp only [SetRel.mem_comp, SetRel.mem_inv, SetRel.mem_id, mem_natSuccRel]
  exact ⟨fun ⟨b, hab, hcb⟩ ↦ by omega, fun h ↦ ⟨a + 1, rfl, by omega⟩⟩

/-- Counterexample in `SetRel.semiheap ℕ ℕ` showing that left biunit pairs need not form a
subsemiheap of `S × S`: with `s = {(n, n + 1)}`, `(s⁻¹, s⁻¹)` and `(s⁻¹ ○ s⁻¹, s⁻¹ ○ s⁻¹)` are
left biunit pairs, yet `[s⁻¹, s⁻¹ ○ s⁻¹, s⁻¹] = s⁻¹ ○ s` does not form a left biunit pair with
itself. -/
theorem erratum_leftBiunitPairs_not_closed :
    let _ := SetRel.semiheap ℕ ℕ
    ∃ p₁ p₂ p₃ : SetRel ℕ ℕ × SetRel ℕ ℕ,
      IsLeftBiunitPair p₁.1 p₁.2 ∧ IsLeftBiunitPair p₂.1 p₂.2 ∧ IsLeftBiunitPair p₃.1 p₃.2 ∧
        ¬ IsLeftBiunitPair (Ternar.br p₁ p₂ p₃).1 (Ternar.br p₁ p₂ p₃).2 := by
  let _ := SetRel.semiheap ℕ ℕ
  let s1 := natSuccRel.inv
  let s2 := natSuccRel.inv ○ natSuccRel.inv
  have h1 : IsLeftBiunitPair s1 s1 := fun X ↦ by
    rw [SetRel.semiheap_br]; dsimp only [s1]
    rw [SetRel.inv_inv, SetRel.comp_assoc, natSuccRel_comp_inv, SetRel.comp_id]
  have h2 : IsLeftBiunitPair s2 s2 := fun X ↦ by
    rw [SetRel.semiheap_br]; dsimp only [s2]
    rw [SetRel.inv_comp, SetRel.inv_inv, SetRel.comp_assoc, SetRel.comp_assoc,
      ← SetRel.comp_assoc natSuccRel natSuccRel.inv natSuccRel.inv, natSuccRel_comp_inv,
      SetRel.id_comp, natSuccRel_comp_inv, SetRel.comp_id]
  refine ⟨(s1, s1), (s2, s2), (s1, s1), h1, h2, h1, fun hbr ↦ ?_⟩
  have hval := hbr SetRel.id
  rw [Prod.fst_br, Prod.snd_br, SetRel.semiheap_br, SetRel.semiheap_br] at hval
  have heval : s1 ○ s2.inv ○ s1 = natSuccRel.inv ○ natSuccRel := by
    dsimp only [s1, s2]
    rw [SetRel.inv_comp, SetRel.inv_inv, SetRel.comp_assoc natSuccRel.inv,
      SetRel.comp_assoc natSuccRel, natSuccRel_comp_inv, SetRel.comp_id]
  rw [heval] at hval
  have hmem : ((0, 0) : ℕ × ℕ) ∈
      SetRel.id ○ (natSuccRel.inv ○ natSuccRel).inv ○ (natSuccRel.inv ○ natSuccRel) := by
    rw [hval]; exact SetRel.mem_id.mpr rfl
  rw [SetRel.id_comp, SetRel.inv_comp, SetRel.inv_inv] at hmem
  rcases SetRel.mem_comp.mp hmem with ⟨b, h0b, _⟩
  rcases SetRel.mem_comp.mp h0b with ⟨c, hc0, _⟩
  simp only [SetRel.mem_inv, mem_natSuccRel] at hc0
  omega

/-- Counterexample in `SetRel.semiheap ℕ ℕ` showing that right biunit pairs need not form a
subsemiheap of `S × S`: with `s = {(n, n + 1)}`, `(s, s)` and `(s ○ s, s ○ s)` are right biunit
pairs, yet `[s, s ○ s, s] = s⁻¹ ○ s` does not form a right biunit pair with itself. -/
theorem erratum_rightBiunitPairs_not_closed :
    let _ := SetRel.semiheap ℕ ℕ
    ∃ p₁ p₂ p₃ : SetRel ℕ ℕ × SetRel ℕ ℕ,
      IsRightBiunitPair p₁.1 p₁.2 ∧ IsRightBiunitPair p₂.1 p₂.2 ∧ IsRightBiunitPair p₃.1 p₃.2 ∧
        ¬ IsRightBiunitPair (Ternar.br p₁ p₂ p₃).1 (Ternar.br p₁ p₂ p₃).2 := by
  let _ := SetRel.semiheap ℕ ℕ
  let s := natSuccRel
  let ss := natSuccRel ○ natSuccRel
  have h1 : IsRightBiunitPair s s := fun X ↦ by
    rw [SetRel.semiheap_br]; dsimp only [s]
    rw [natSuccRel_comp_inv, SetRel.id_comp]
  have h2 : IsRightBiunitPair ss ss := fun X ↦ by
    rw [SetRel.semiheap_br]; dsimp only [ss]
    rw [SetRel.inv_comp, SetRel.comp_assoc natSuccRel,
      ← SetRel.comp_assoc natSuccRel natSuccRel.inv, natSuccRel_comp_inv, SetRel.id_comp,
      natSuccRel_comp_inv, SetRel.id_comp]
  refine ⟨(s, s), (ss, ss), (s, s), h1, h2, h1, fun hbr ↦ ?_⟩
  have hval := hbr SetRel.id
  rw [Prod.fst_br, Prod.snd_br, SetRel.semiheap_br, SetRel.semiheap_br] at hval
  have heval : s ○ ss.inv ○ s = natSuccRel.inv ○ natSuccRel := by
    dsimp only [s, ss]
    rw [SetRel.inv_comp, ← SetRel.comp_assoc natSuccRel natSuccRel.inv, natSuccRel_comp_inv,
      SetRel.id_comp]
  rw [heval] at hval
  have hmem : ((0, 0) : ℕ × ℕ) ∈
      (natSuccRel.inv ○ natSuccRel) ○ (natSuccRel.inv ○ natSuccRel).inv ○ SetRel.id := by
    rw [hval]; exact SetRel.mem_id.mpr rfl
  rw [SetRel.comp_id] at hmem
  rcases SetRel.mem_comp.mp hmem with ⟨b, h0b, _⟩
  rcases SetRel.mem_comp.mp h0b with ⟨c, hc0, _⟩
  simp only [SetRel.mem_inv, mem_natSuccRel] at hc0
  omega

end SetRelCounterexamples

end Papers.arxiv_2209_07203
