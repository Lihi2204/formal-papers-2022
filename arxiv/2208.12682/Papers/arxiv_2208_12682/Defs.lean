module

/- Source paper attribution (adapted work):
Title: Saturation of multidimensional 0-1 matrices
Authors: Shen-Fu Tsai
Source: arXiv:2208.12682 (v1), https://arxiv.org/abs/2208.12682v1
Copyright: Copyright (c) 2022 Shen-Fu Tsai
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Lattice.Nat

/-!
# Core Definitions for Multidimensional 0-1 Matrix Saturation

Foundational definitions and `@[simp]` API for Shen-Fu Tsai,
*Saturation of multidimensional 0-1 matrices* (`arXiv:2208.12682v1`):
`ZeroOneMatrix`, `GridEmb`, `zeroMatrix`, `onesMatrix`, `identityMatrix`, `weight`, `IsNonzero`,
`flipEntry`, `submatrix`, `IsCopy`, `Contains`, `Avoids`, `IntroducesNewCopy`,
`PotentiallyMatches`, `IsSaturating`, `IsSemisaturating`, `diagConcat`, `CrossSection`,
`ex`, `sat`, `ssat`, `exUnif`, `satUnif`, and `ssatUnif`.
-/

namespace Papers.arxiv_2208_12682

public section

open scoped Finset

/-- A `d`-dimensional `n₁ × ⋯ × n_d` 0-1 matrix, represented as a `Bool`-valued grid function on
`∀ i : Fin d, Fin (n i)`, where `true` denotes a `1`-entry and `false` denotes a `0`-entry. -/
abbrev ZeroOneMatrix {d : ℕ} (n : Fin d → ℕ) : Type :=
  (∀ i : Fin d, Fin (n i)) → Bool

/-- A coordinatewise strictly increasing grid embedding from an `l₁ × ⋯ × l_d` index grid into an
`n₁ × ⋯ × n_d` index grid. -/
abbrev GridEmb {d : ℕ} (l n : Fin d → ℕ) : Type :=
  ∀ i : Fin d, Fin (l i) ↪o Fin (n i)

namespace GridEmb

/-- Evaluates a coordinate grid embedding `φ : GridEmb l n` pointwise on `y`. -/
@[expose] def applyPoint {d : ℕ} {l n : Fin d → ℕ} (φ : GridEmb l n) (y : ∀ i : Fin d, Fin (l i)) :
    ∀ i : Fin d, Fin (n i) :=
  fun i ↦ φ i (y i)

theorem applyPoint_def {d : ℕ} {l n : Fin d → ℕ} (φ : GridEmb l n)
    (y : ∀ i : Fin d, Fin (l i)) :
    φ.applyPoint y = fun i ↦ φ i (y i) :=
  rfl

@[simp, grind =]
theorem applyPoint_apply {d : ℕ} {l n : Fin d → ℕ} (φ : GridEmb l n)
    (y : ∀ i : Fin d, Fin (l i)) (i : Fin d) :
    φ.applyPoint y i = φ i (y i) :=
  rfl

end GridEmb

namespace ZeroOneMatrix

section Basic

variable {d : ℕ} {n : Fin d → ℕ}

/-- The all-`0` (`false`) `d`-dimensional 0-1 matrix of shape `n`. -/
@[expose] def zeroMatrix (n : Fin d → ℕ) : ZeroOneMatrix n :=
  fun _ ↦ false

theorem zeroMatrix_def (n : Fin d → ℕ) : zeroMatrix n = fun _ ↦ false :=
  rfl

@[simp, grind =]
theorem zeroMatrix_apply (x : ∀ i : Fin d, Fin (n i)) : zeroMatrix n x = false :=
  rfl

/-- The all-`1` (`true`) `d`-dimensional 0-1 matrix of shape `n`. -/
@[expose] def onesMatrix (n : Fin d → ℕ) : ZeroOneMatrix n :=
  fun _ ↦ true

theorem onesMatrix_def (n : Fin d → ℕ) : onesMatrix n = fun _ ↦ true :=
  rfl

@[simp, grind =]
theorem onesMatrix_apply (x : ∀ i : Fin d, Fin (n i)) : onesMatrix n x = true :=
  rfl

/-- The `d`-dimensional `m × ⋯ × m` identity 0-1 matrix, whose entry at `x` is `true` if and only
if all coordinates of `x` are equal. -/
@[expose] def identityMatrix (d m : ℕ) : ZeroOneMatrix (fun _ : Fin d ↦ m) :=
  fun x ↦ decide (∀ i j : Fin d, x i = x j)

theorem identityMatrix_def (d m : ℕ) :
    identityMatrix d m = fun x ↦ decide (∀ i j : Fin d, x i = x j) :=
  rfl

@[simp, grind =]
theorem identityMatrix_apply_eq_true {d m : ℕ} (x : Fin d → Fin m) :
    identityMatrix d m x = true ↔ ∀ i j : Fin d, x i = x j := by
  simp [identityMatrix]

/-- The weight of a 0-1 matrix `M`, defined as the number of `1`-entries (`M x = true`). -/
@[expose] def weight (M : ZeroOneMatrix n) : ℕ :=
  #(Finset.univ.filter fun x ↦ M x = true)

theorem weight_def (M : ZeroOneMatrix n) :
    weight M = #(Finset.univ.filter fun x ↦ M x = true) :=
  rfl

/-- A 0-1 matrix `M` is nonzero if it has at least one `1`-entry (`M x = true`). -/
@[expose] def IsNonzero (M : ZeroOneMatrix n) : Prop :=
  ∃ x, M x = true

theorem isNonzero_def (M : ZeroOneMatrix n) : IsNonzero M ↔ ∃ x, M x = true :=
  Iff.rfl

@[simp, grind =]
theorem isNonzero_iff {M : ZeroOneMatrix n} : IsNonzero M ↔ ∃ x, M x = true :=
  Iff.rfl

/-- Sets entry `z` of `M` to `true` (`1`), leaving all other entries unchanged. -/
@[expose] def flipEntry (M : ZeroOneMatrix n) (z : ∀ i : Fin d, Fin (n i)) : ZeroOneMatrix n :=
  Function.update M z true

theorem flipEntry_def (M : ZeroOneMatrix n) (z : ∀ i : Fin d, Fin (n i)) :
    flipEntry M z = Function.update M z true :=
  rfl

@[simp, grind =]
theorem flipEntry_self (M : ZeroOneMatrix n) (z : ∀ i : Fin d, Fin (n i)) :
    flipEntry M z z = true := by
  simp [flipEntry]

end Basic

section Containment

variable {d : ℕ} {l n : Fin d → ℕ}

/-- The `l₁ × ⋯ × l_d` submatrix of `M` induced by a coordinate grid embedding `φ : GridEmb l n`. -/
@[expose] def submatrix (M : ZeroOneMatrix n) (φ : GridEmb l n) : ZeroOneMatrix l :=
  fun y ↦ M (φ.applyPoint y)

theorem submatrix_def (M : ZeroOneMatrix n) (φ : GridEmb l n) :
    submatrix M φ = fun y ↦ M (φ.applyPoint y) :=
  rfl

@[simp, grind =]
theorem submatrix_apply (M : ZeroOneMatrix n) (φ : GridEmb l n) (y : ∀ i : Fin d, Fin (l i)) :
    submatrix M φ y = M (φ.applyPoint y) :=
  rfl

/-- A grid embedding `φ : GridEmb l n` realizes a copy of pattern `P` in `M` if every `1`-entry of
`P` maps to a `1`-entry of `M`. -/
@[expose] def IsCopy (M : ZeroOneMatrix n) (P : ZeroOneMatrix l) (φ : GridEmb l n) : Prop :=
  ∀ y, P y = true → M (φ.applyPoint y) = true

theorem isCopy_def (M : ZeroOneMatrix n) (P : ZeroOneMatrix l) (φ : GridEmb l n) :
    IsCopy M P φ ↔ ∀ y, P y = true → M (φ.applyPoint y) = true :=
  Iff.rfl

@[simp, grind =]
theorem isCopy_iff {M : ZeroOneMatrix n} {P : ZeroOneMatrix l} {φ : GridEmb l n} :
    IsCopy M P φ ↔ ∀ y, P y = true → M (φ.applyPoint y) = true :=
  Iff.rfl

instance instDecidableIsCopy (M : ZeroOneMatrix n) (P : ZeroOneMatrix l) (φ : GridEmb l n) :
    Decidable (IsCopy M P φ) :=
  inferInstanceAs (Decidable (∀ y, P y = true → M (φ.applyPoint y) = true))

/-- A 0-1 matrix `M` contains a pattern `P` if some grid embedding realizes a copy of `P` in `M`. -/
@[expose] def Contains (M : ZeroOneMatrix n) (P : ZeroOneMatrix l) : Prop :=
  ∃ φ : GridEmb l n, IsCopy M P φ

theorem contains_def (M : ZeroOneMatrix n) (P : ZeroOneMatrix l) :
    Contains M P ↔ ∃ φ : GridEmb l n, IsCopy M P φ :=
  Iff.rfl

@[simp, grind =]
theorem contains_iff {M : ZeroOneMatrix n} {P : ZeroOneMatrix l} :
    Contains M P ↔ ∃ φ : GridEmb l n, IsCopy M P φ :=
  Iff.rfl

instance instDecidableContains (M : ZeroOneMatrix n) (P : ZeroOneMatrix l) :
    Decidable (Contains M P) :=
  decidable_of_iff
    (∃ f : ∀ i : Fin d, Fin (l i) → Fin (n i),
      (∀ i, StrictMono (f i)) ∧ ∀ y, P y = true → M (fun i ↦ f i (y i)) = true)
    ⟨fun ⟨f, hf, hcopy⟩ ↦ ⟨fun i ↦ OrderEmbedding.ofStrictMono (f i) (hf i), hcopy⟩,
      fun ⟨φ, hcopy⟩ ↦ ⟨fun i ↦ φ i, fun i ↦ (φ i).strictMono, hcopy⟩⟩

/-- A 0-1 matrix `M` avoids a pattern `P` if `M` does not contain `P`. -/
@[expose] def Avoids (M : ZeroOneMatrix n) (P : ZeroOneMatrix l) : Prop :=
  ¬ Contains M P

theorem avoids_def (M : ZeroOneMatrix n) (P : ZeroOneMatrix l) :
    Avoids M P ↔ ¬ Contains M P :=
  Iff.rfl

@[simp, grind =]
theorem avoids_iff {M : ZeroOneMatrix n} {P : ZeroOneMatrix l} :
    Avoids M P ↔ ¬ Contains M P :=
  Iff.rfl

instance instDecidableAvoids (M : ZeroOneMatrix n) (P : ZeroOneMatrix l) :
    Decidable (Avoids M P) :=
  inferInstanceAs (Decidable (¬ Contains M P))

/-- Flipping coordinate `z` in `M` introduces a new copy of `P` at `φ` if `φ` is a copy of `P`
in `flipEntry M z` that was not already a copy of `P` in `M`. -/
@[expose] def IntroducesNewCopy (M : ZeroOneMatrix n) (P : ZeroOneMatrix l)
    (z : ∀ i : Fin d, Fin (n i)) (φ : GridEmb l n) : Prop :=
  IsCopy (flipEntry M z) P φ ∧ ¬ IsCopy M P φ

theorem introducesNewCopy_def (M : ZeroOneMatrix n) (P : ZeroOneMatrix l)
    (z : ∀ i : Fin d, Fin (n i)) (φ : GridEmb l n) :
    IntroducesNewCopy M P z φ ↔ IsCopy (flipEntry M z) P φ ∧ ¬ IsCopy M P φ :=
  Iff.rfl

/-- A `0`-entry `z` of `M` potentially matches a `1`-entry `o` of `P` if flipping `z` to `1`
introduces a new copy of `P` in which `o` maps to `z`. -/
@[expose] def PotentiallyMatches (M : ZeroOneMatrix n) (P : ZeroOneMatrix l)
    (z : ∀ i : Fin d, Fin (n i)) (o : ∀ i : Fin d, Fin (l i)) : Prop :=
  M z = false ∧ P o = true ∧ ∃ φ : GridEmb l n, φ.applyPoint o = z ∧ IntroducesNewCopy M P z φ

theorem potentiallyMatches_def (M : ZeroOneMatrix n) (P : ZeroOneMatrix l)
    (z : ∀ i : Fin d, Fin (n i)) (o : ∀ i : Fin d, Fin (l i)) :
    PotentiallyMatches M P z o ↔
      M z = false ∧ P o = true ∧
        ∃ φ : GridEmb l n, φ.applyPoint o = z ∧ IntroducesNewCopy M P z φ :=
  Iff.rfl

/-- A 0-1 matrix `M` is saturating for `P` if `M` avoids `P` and flipping any `0`-entry of `M` to
`1` produces a matrix containing `P`. -/
@[expose] def IsSaturating (M : ZeroOneMatrix n) (P : ZeroOneMatrix l) : Prop :=
  Avoids M P ∧ ∀ z, M z = false → Contains (flipEntry M z) P

theorem isSaturating_def (M : ZeroOneMatrix n) (P : ZeroOneMatrix l) :
    IsSaturating M P ↔ Avoids M P ∧ ∀ z, M z = false → Contains (flipEntry M z) P :=
  Iff.rfl

instance instDecidableIsSaturating (M : ZeroOneMatrix n) (P : ZeroOneMatrix l) :
    Decidable (IsSaturating M P) :=
  inferInstanceAs (Decidable (Avoids M P ∧ ∀ z, M z = false → Contains (flipEntry M z) P))

/-- A 0-1 matrix `M` is semisaturating for `P` if flipping any `0`-entry of `M` to `1` introduces
a new copy of `P` (regardless of whether `M` already contains `P`). -/
@[expose] def IsSemisaturating (M : ZeroOneMatrix n) (P : ZeroOneMatrix l) : Prop :=
  ∀ z, M z = false → ∃ φ : GridEmb l n, IntroducesNewCopy M P z φ

theorem isSemisaturating_def (M : ZeroOneMatrix n) (P : ZeroOneMatrix l) :
    IsSemisaturating M P ↔ ∀ z, M z = false → ∃ φ : GridEmb l n, IntroducesNewCopy M P z φ :=
  Iff.rfl

instance instDecidableIsSemisaturating (M : ZeroOneMatrix n) (P : ZeroOneMatrix l) :
    Decidable (IsSemisaturating M P) :=
  decidable_of_iff
    (∀ z, M z = false →
      ∃ f : ∀ i : Fin d, Fin (l i) → Fin (n i),
        (∀ i, StrictMono (f i)) ∧
          (∀ y, P y = true → flipEntry M z (fun i ↦ f i (y i)) = true) ∧
          ¬ ∀ y, P y = true → M (fun i ↦ f i (y i)) = true)
    ⟨fun h z hz ↦ by
      obtain ⟨f, hf, hc1, hc2⟩ := h z hz
      exact ⟨fun i ↦ OrderEmbedding.ofStrictMono (f i) (hf i), hc1, hc2⟩,
    fun h z hz ↦ by
      obtain ⟨φ, hc1, hc2⟩ := h z hz
      exact ⟨fun i ↦ φ i, fun i ↦ (φ i).strictMono, hc1, hc2⟩⟩

end Containment

section DiagConcat

variable {d : ℕ} {l k : Fin d → ℕ}

/-- The diagonal concatenation of an `l₁ × ⋯ × l_d` 0-1 matrix `A` and a `k₁ × ⋯ × k_d` 0-1
matrix `B`, placing `A` in `(x i : ℕ) < l i`, `B` in `l i ≤ (x i : ℕ)`, and `false` elsewhere. -/
@[expose] def diagConcat (A : ZeroOneMatrix l) (B : ZeroOneMatrix k) :
    ZeroOneMatrix (fun i ↦ l i + k i) :=
  fun x ↦
    if h₁ : ∀ i, (x i : ℕ) < l i then
      A fun i ↦ ⟨x i, h₁ i⟩
    else if h₂ : ∀ i, l i ≤ (x i : ℕ) then
      B fun i ↦ ⟨(x i : ℕ) - l i, Nat.sub_lt_left_of_lt_add (h₂ i) (x i).isLt⟩
    else
      false

theorem diagConcat_def (A : ZeroOneMatrix l) (B : ZeroOneMatrix k) :
    diagConcat A B = fun x ↦
      if h₁ : ∀ i, (x i : ℕ) < l i then
        A fun i ↦ ⟨x i, h₁ i⟩
      else if h₂ : ∀ i, l i ≤ (x i : ℕ) then
        B fun i ↦ ⟨(x i : ℕ) - l i, Nat.sub_lt_left_of_lt_add (h₂ i) (x i).isLt⟩
      else
        false :=
  rfl

@[simp, grind =]
theorem diagConcat_apply_left (A : ZeroOneMatrix l) (B : ZeroOneMatrix k)
    {x : ∀ i : Fin d, Fin (l i + k i)} (h : ∀ i, (x i : ℕ) < l i) :
    diagConcat A B x = A fun i ↦ ⟨x i, h i⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

end DiagConcat

end ZeroOneMatrix

/-- A coordinate cross section of a `d`-dimensional `n₁ × ⋯ × n_d` matrix grid, determined by a
finset `fixedDims` of fixed coordinate axes and prescribed values `fixedVal` on those axes. -/
@[ext]
structure CrossSection {d : ℕ} (n : Fin d → ℕ) : Type where
  /-- The subset of coordinate axes fixed along the cross section. -/
  fixedDims : Finset (Fin d)
  /-- The prescribed coordinate value along each fixed axis `i ∈ fixedDims`. -/
  fixedVal : ∀ i : fixedDims, Fin (n i.1)

namespace CrossSection

section Basic

variable {d : ℕ} {n : Fin d → ℕ}

/-- The dimension of a cross section `L`, equal to the number `d - #L.fixedDims` of free
coordinate axes. -/
@[expose] def dim (L : CrossSection n) : ℕ :=
  d - #L.fixedDims

theorem dim_def (L : CrossSection n) : L.dim = d - #L.fixedDims :=
  rfl

/-- Grid point membership in a cross section: `x ∈ L` holds when `x` agrees with `L.fixedVal` on
every axis in `L.fixedDims`. -/
instance instMembership : Membership (∀ i : Fin d, Fin (n i)) (CrossSection n) where
  mem L x := ∀ i : L.fixedDims, x i.1 = L.fixedVal i

theorem mem_iff {L : CrossSection n} {x : ∀ i : Fin d, Fin (n i)} :
    x ∈ L ↔ ∀ i : L.fixedDims, x i.1 = L.fixedVal i :=
  Iff.rfl

instance instDecidableMem (x : ∀ i : Fin d, Fin (n i)) (L : CrossSection n) :
    Decidable (x ∈ L) :=
  inferInstanceAs (Decidable (∀ i : L.fixedDims, x i.1 = L.fixedVal i))

/-- The finite set of all grid coordinates belonging to a cross section `L`. -/
@[expose] def toFinset (L : CrossSection n) : Finset (∀ i : Fin d, Fin (n i)) :=
  Finset.univ.filter (· ∈ L)

theorem toFinset_def (L : CrossSection n) :
    L.toFinset = Finset.univ.filter (· ∈ L) :=
  rfl

@[simp, grind =]
theorem mem_toFinset {L : CrossSection n} {x : ∀ i : Fin d, Fin (n i)} :
    x ∈ L.toFinset ↔ x ∈ L := by
  simp [toFinset]

/-- A cross section `L` is a face if every fixed axis `i ∈ L.fixedDims` is pinned to either its
first coordinate (`0`) or its last coordinate (`n i - 1`, written
`(L.fixedVal i : ℕ) + 1 = n i`). -/
@[expose] def IsFace (L : CrossSection n) : Prop :=
  ∀ i : L.fixedDims, (L.fixedVal i : ℕ) = 0 ∨ (L.fixedVal i : ℕ) + 1 = n i.1

theorem isFace_def (L : CrossSection n) :
    L.IsFace ↔ ∀ i : L.fixedDims, (L.fixedVal i : ℕ) = 0 ∨ (L.fixedVal i : ℕ) + 1 = n i.1 := by
  exact (Iff.rfl : L.IsFace ↔ _)

@[simp, grind =]
theorem isFace_iff {L : CrossSection n} :
    L.IsFace ↔ ∀ i : L.fixedDims, (L.fixedVal i : ℕ) = 0 ∨ (L.fixedVal i : ℕ) + 1 = n i.1 :=
  Iff.rfl

/-- Two cross sections `H` and `L` are orthogonal when their sets of fixed coordinate axes are
disjoint. -/
@[expose] def IsOrthogonal (H L : CrossSection n) : Prop :=
  Disjoint H.fixedDims L.fixedDims

theorem isOrthogonal_def (H L : CrossSection n) :
    H.IsOrthogonal L ↔ Disjoint H.fixedDims L.fixedDims :=
  Iff.rfl

@[simp, grind =]
theorem isOrthogonal_iff {H L : CrossSection n} :
    H.IsOrthogonal L ↔ Disjoint H.fixedDims L.fixedDims :=
  Iff.rfl

/-- The `(d - 1)`-dimensional coordinate hyperplane fixing axis `j` to `c : Fin (n j)`. -/
@[expose] def hyperplane (j : Fin d) (c : Fin (n j)) : CrossSection n where
  fixedDims := {j}
  fixedVal i := Fin.cast (congrArg n (Finset.mem_singleton.mp i.2).symm) c

theorem hyperplane_def (j : Fin d) (c : Fin (n j)) :
    hyperplane j c =
      ⟨{j}, fun i ↦ Fin.cast (congrArg n (Finset.mem_singleton.mp i.2).symm) c⟩ :=
  rfl

@[simp, grind =]
theorem mem_hyperplane {j : Fin d} {c : Fin (n j)} {x : ∀ i : Fin d, Fin (n i)} :
    x ∈ hyperplane j c ↔ x j = c := by
  rw [mem_iff]
  constructor
  · intro h
    simpa [hyperplane] using h ⟨j, Finset.mem_singleton_self j⟩
  · intro h ⟨i, hi⟩
    obtain rfl := Finset.mem_singleton.mp hi
    simpa [hyperplane] using h

/-- The `1`-dimensional `i`-row passing through `x₀`, fixing every coordinate axis `j ≠ i` to
`x₀ j`. -/
@[expose] def iRow (i : Fin d) (x₀ : ∀ j : Fin d, Fin (n j)) : CrossSection n where
  fixedDims := {i}ᶜ
  fixedVal j := x₀ j.1

theorem iRow_def (i : Fin d) (x₀ : ∀ j : Fin d, Fin (n j)) :
    iRow i x₀ = ⟨{i}ᶜ, fun j ↦ x₀ j.1⟩ :=
  rfl

@[simp, grind =]
theorem mem_iRow {i : Fin d} {x₀ x : ∀ j : Fin d, Fin (n j)} :
    x ∈ iRow i x₀ ↔ ∀ j ≠ i, x j = x₀ j := by
  rw [mem_iff]
  constructor
  · intro h j hj
    exact h ⟨j, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hj)⟩
  · intro h ⟨j, hj⟩
    exact h j (Finset.notMem_singleton.mp (Finset.mem_compl.mp hj))

end Basic

end CrossSection

namespace ZeroOneMatrix

section ExtremalDefs

/-- The extremal function `ex(n₁, …, n_d; P)`, defined as the maximum weight of an
`n₁ × ⋯ × n_d` 0-1 matrix avoiding `P`. -/
@[expose] noncomputable def ex {d : ℕ} (n : Fin d → ℕ) {l : Fin d → ℕ} (P : ZeroOneMatrix l) :
    ℕ :=
  sSup (weight '' {M : ZeroOneMatrix n | Avoids M P})

theorem ex_def {d : ℕ} (n : Fin d → ℕ) {l : Fin d → ℕ} (P : ZeroOneMatrix l) :
    ex n P = sSup (weight '' {M : ZeroOneMatrix n | Avoids M P}) :=
  rfl

/-- The saturation function `sat(n₁, …, n_d; P)`, defined as the minimum weight of an
`n₁ × ⋯ × n_d` 0-1 matrix saturating for `P`. -/
@[expose] noncomputable def sat {d : ℕ} (n : Fin d → ℕ) {l : Fin d → ℕ} (P : ZeroOneMatrix l) :
    ℕ :=
  sInf (weight '' {M : ZeroOneMatrix n | IsSaturating M P})

theorem sat_def {d : ℕ} (n : Fin d → ℕ) {l : Fin d → ℕ} (P : ZeroOneMatrix l) :
    sat n P = sInf (weight '' {M : ZeroOneMatrix n | IsSaturating M P}) :=
  rfl

/-- The semisaturation function `ssat(n₁, …, n_d; P)`, defined as the minimum weight of an
`n₁ × ⋯ × n_d` 0-1 matrix semisaturating for `P`. -/
@[expose] noncomputable def ssat {d : ℕ} (n : Fin d → ℕ) {l : Fin d → ℕ} (P : ZeroOneMatrix l) :
    ℕ :=
  sInf (weight '' {M : ZeroOneMatrix n | IsSemisaturating M P})

theorem ssat_def {d : ℕ} (n : Fin d → ℕ) {l : Fin d → ℕ} (P : ZeroOneMatrix l) :
    ssat n P = sInf (weight '' {M : ZeroOneMatrix n | IsSemisaturating M P}) :=
  rfl

/-- Uniform-grid extremal function `ex(m; P, d) := ex(m, …, m; P)`. -/
@[expose] noncomputable def exUnif {d : ℕ} (m : ℕ) {l : Fin d → ℕ} (P : ZeroOneMatrix l) : ℕ :=
  ex (fun _ : Fin d ↦ m) P

theorem exUnif_def {d : ℕ} (m : ℕ) {l : Fin d → ℕ} (P : ZeroOneMatrix l) :
    exUnif m P = ex (fun _ : Fin d ↦ m) P :=
  rfl

/-- Uniform-grid saturation function `sat(m; P, d) := sat(m, …, m; P)`. -/
@[expose] noncomputable def satUnif {d : ℕ} (m : ℕ) {l : Fin d → ℕ} (P : ZeroOneMatrix l) : ℕ :=
  sat (fun _ : Fin d ↦ m) P

theorem satUnif_def {d : ℕ} (m : ℕ) {l : Fin d → ℕ} (P : ZeroOneMatrix l) :
    satUnif m P = sat (fun _ : Fin d ↦ m) P :=
  rfl

/-- Uniform-grid semisaturation function `ssat(m; P, d) := ssat(m, …, m; P)`. -/
@[expose] noncomputable def ssatUnif {d : ℕ} (m : ℕ) {l : Fin d → ℕ} (P : ZeroOneMatrix l) :
    ℕ :=
  ssat (fun _ : Fin d ↦ m) P

theorem ssatUnif_def {d : ℕ} (m : ℕ) {l : Fin d → ℕ} (P : ZeroOneMatrix l) :
    ssatUnif m P = ssat (fun _ : Fin d ↦ m) P :=
  rfl

end ExtremalDefs

end ZeroOneMatrix

end

end Papers.arxiv_2208_12682
