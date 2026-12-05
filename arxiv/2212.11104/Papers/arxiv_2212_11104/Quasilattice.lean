module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fiammetta Battaglia, Elisa Prato,
   "Generalized Laurent monomials in nonrational toric geometry", arXiv:2212.11104,
   https://arxiv.org/abs/2212.11104, DOI: https://doi.org/10.1090/conm/794/15927. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Group.Units

import Mathlib.Basic.Countable.Small
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Quasilattices, Quasitori, and Local Quasifold Models

Section 1 foundations for Battaglia–Prato's nonrational toric geometry (`arXiv:2212.11104`):

- **Quasilattices (`IsQuasilattice`)**: finitely generated `ℤ`-submodules `Q` of a real vector
  space `E` that span `E` over `ℝ`, equivalent to the `ℤ`-span of a finite `ℝ`-spanning set,
  countable, and discrete (equivalently a `ℤ`-lattice `IsZLattice ℝ Q`) if and only if generated
  by an `ℝ`-basis of `E`.
- **Complex and real torus exponential maps (`torusExp`, `realTorusExp`)**: the group
  homomorphism `z ↦ (exp (2πi z_j))_j` from `ℂ^m` onto `(ℂ*)^m = (Fin m → ℂ)ˣ` with kernel `ℤ^m`,
  and its restriction to `ℝ^m → (S¹)^m`.
- **Quasitori and one-chart local quasifold models**: `RealQuasitorus Q = E ⧸ Q`,
  `ComplexQuasitorus Q = ℂ^n ⧸ Q`, `expQuasilattice Q = exp(Q) ≤ (S¹)^n`,
  `LocalQuasifoldModel n Γ = ℂ^n / Γ`, and `LocalQuasitorusModel n Γ = (ℂ*)^n / Γ`, together with
  open-quotient-map properties for the orbit projections.

## Main declarations

- `Papers.arxiv_2212_11104.IsQuasilattice`, `isQuasilattice_iff_exists_finset_span`,
  `IsQuasilattice.countable`, `isQuasilattice_discrete_iff_exists_basis`,
  `IsQuasilattice.isZLattice`.
- `Papers.arxiv_2212_11104.ofRealVec`, `complexifyQuasilattice`, `RealQuasitorus`,
  `ComplexQuasitorus`.
- `Papers.arxiv_2212_11104.torusExp`, `torusExpHom`, `torusExp_eq_one_iff`,
  `torusExp_surjective`, `continuous_torusExp`, `expQuotientEquiv`.
- `Papers.arxiv_2212_11104.realTorusExp`, `realTorusExpHom`, `unitTorusSubgroup`,
  `realExpQuotientEquiv`.
- `Papers.arxiv_2212_11104.expQuasilattice`, `countable_expQuasilattice`,
  `LocalQuasifoldModel`, `LocalQuasitorusModel`, `isOpenQuotientMap_localQuasifoldMk`.

## Source correspondence

Compiled source: `laurent.tex` (`arXiv:2212.11104`).
- Section 1 (`\label{laurent}`, lines 344–362): quasilattices, lattice criterion, exponential
  mapping, countable subgroup `Γ = exp(Q)`, and local quasifold model `ℂ^n / Γ`.
- Section 2.2 (lines 451–456): real and complex quasitori `ℝ^n / Q` and `ℂ^n / Q`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2212_11104

/-! ### 1. Quasilattices -/

section Quasilattice

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A **quasilattice** in a real vector space `E` is a finitely generated `ℤ`-submodule `Q` whose
`ℝ`-linear span is all of `E` (equivalently, the `ℤ`-span of a finite `ℝ`-spanning subset). -/
def IsQuasilattice (Q : Submodule ℤ E) : Prop :=
  Q.FG ∧ Submodule.span ℝ (Q : Set E) = ⊤

/-- Definitional unfolding of `IsQuasilattice`. -/
theorem isQuasilattice_def (Q : Submodule ℤ E) :
    IsQuasilattice Q = (Q.FG ∧ Submodule.span ℝ (Q : Set E) = ⊤) := by rfl

/-- Characterization of `IsQuasilattice`. -/
@[simp]
theorem isQuasilattice_iff {Q : Submodule ℤ E} :
    IsQuasilattice Q ↔ Q.FG ∧ Submodule.span ℝ (Q : Set E) = ⊤ := by rfl

/-- Every quasilattice is finitely generated as a `ℤ`-submodule. -/
theorem IsQuasilattice.fg {Q : Submodule ℤ E} (hQ : IsQuasilattice Q) : Q.FG := hQ.1

/-- Every quasilattice spans the ambient real vector space over `ℝ`. -/
theorem IsQuasilattice.span_real_eq_top {Q : Submodule ℤ E} (hQ : IsQuasilattice Q) :
    Submodule.span ℝ (Q : Set E) = ⊤ := hQ.2

/-- A `ℤ`-submodule `Q` of `E` is a quasilattice if and only if it is the `ℤ`-span of a finite
subset of `E` that spans `E` over `ℝ`. -/
theorem isQuasilattice_iff_exists_finset_span {Q : Submodule ℤ E} :
    IsQuasilattice Q ↔
      ∃ s : Finset E, Submodule.span ℝ (s : Set E) = ⊤ ∧ Q = Submodule.span ℤ (s : Set E) := by
  constructor
  · rintro ⟨⟨s, hs⟩, hspan⟩
    refine ⟨s, ?_, hs.symm⟩
    refine top_unique ?_
    rw [← hspan, Submodule.span_le]
    intro x hx
    have hx' : x ∈ Submodule.span ℤ (s : Set E) := hs ▸ hx
    exact Submodule.span_subset_span ℤ ℝ (s : Set E) hx'
  · rintro ⟨s, hspan, rfl⟩
    refine ⟨⟨s, rfl⟩, top_unique ?_⟩
    rw [← hspan]
    exact Submodule.span_mono Submodule.subset_span

/-- Every quasilattice is countable. -/
theorem IsQuasilattice.countable {Q : Submodule ℤ E} (hQ : IsQuasilattice Q) : Countable Q := by
  have hfg : Q.toAddSubgroup.FG := (Submodule.fg_iff_addSubgroup_fg Q).mp hQ.fg
  obtain ⟨k, f, hf⟩ := AddSubgroup.fg_iff_exists_fin_addMonoidHom.mp hfg
  let g : (Fin k → ℤ) → Q := fun v ↦
    ⟨f v, by rw [← Submodule.mem_toAddSubgroup, ← hf]; exact ⟨v, rfl⟩⟩
  have hg : Function.Surjective g := by
    rintro ⟨x, hx⟩
    have hx' : x ∈ f.range := by rwa [hf, Submodule.mem_toAddSubgroup]
    obtain ⟨v, rfl⟩ := hx'
    exact ⟨v, rfl⟩
  exact hg.countable

end Quasilattice

section QuasilatticeNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A discrete quasilattice is a `ℤ`-lattice in the sense of Mathlib's `IsZLattice ℝ`. -/
theorem IsQuasilattice.isZLattice {Q : Submodule ℤ E} (hQ : IsQuasilattice Q)
    [DiscreteTopology Q] : IsZLattice ℝ Q :=
  ⟨hQ.span_real_eq_top⟩

/-- A quasilattice `Q` in a finite-dimensional real normed space `E` is a discrete lattice if and
only if it is generated over `ℤ` by an `ℝ`-basis of `E`. -/
theorem isQuasilattice_discrete_iff_exists_basis [FiniteDimensional ℝ E] {Q : Submodule ℤ E}
    (hQ : IsQuasilattice Q) :
    DiscreteTopology Q ↔
      ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
        Q = Submodule.span ℤ (Set.range b) := by
  constructor
  · intro hdisc
    have _ : IsZLattice ℝ Q := hQ.isZLattice
    have hrank : Module.finrank ℤ Q = Module.finrank ℝ E := ZLattice.rank ℝ Q
    let bZ : Module.Basis (Fin (Module.finrank ℝ E)) ℤ Q :=
      (Module.Free.chooseBasis ℤ Q).reindex
        ((Fintype.equivFin _).trans (finCongr (by rw [← Module.finrank_eq_card_chooseBasisIndex,
          hrank])))
    refine ⟨bZ.ofZLatticeBasis ℝ Q, (bZ.ofZLatticeBasis_span ℝ).symm⟩
  · rintro ⟨b, rfl⟩
    infer_instance

end QuasilatticeNormed

/-! ### 2. Complexification and Quasitori -/

section Quasitori

/-- Real-linear embedding of `EuclideanSpace ℝ (Fin n)` into `Fin n → ℂ` as real vectors. -/
noncomputable def ofRealVec {n : ℕ} : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin n → ℂ) where
  toFun x i := (x i : ℂ)
  map_add' x y := funext fun i ↦ by simp
  map_smul' r x := funext fun i ↦ by simp [Complex.real_smul]

/-- Coordinate evaluation of `ofRealVec`. -/
@[simp]
theorem ofRealVec_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ofRealVec x i = (x i : ℂ) := by rfl

/-- `ofRealVec` is injective. -/
theorem ofRealVec_injective {n : ℕ} : Function.Injective (ofRealVec (n := n)) := by
  intro x y h
  ext i
  exact Complex.ofReal_injective (congrFun h i)

/-- The image of a `ℤ`-submodule `Q ⊆ ℝ^n` inside `ℂ^n` via `ofRealVec`. -/
noncomputable def complexifyQuasilattice {n : ℕ}
    (Q : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : AddSubgroup (Fin n → ℂ) :=
  Q.toAddSubgroup.map ofRealVec.toAddMonoidHom

/-- Definitional unfolding of `complexifyQuasilattice`. -/
theorem complexifyQuasilattice_def {n : ℕ} (Q : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    complexifyQuasilattice Q = Q.toAddSubgroup.map ofRealVec.toAddMonoidHom := by rfl

/-- Membership in `complexifyQuasilattice Q`. -/
@[simp]
theorem mem_complexifyQuasilattice_iff {n : ℕ}
    {Q : Submodule ℤ (EuclideanSpace ℝ (Fin n))} {z : Fin n → ℂ} :
    z ∈ complexifyQuasilattice Q ↔ ∃ x ∈ Q, ofRealVec x = z := by rfl

/-- The **real quasitorus** `E / Q` associated to a quasilattice `Q ⊆ E`. -/
abbrev RealQuasitorus {E : Type*} [AddCommGroup E] (Q : Submodule ℤ E) :=
  E ⧸ Q.toAddSubgroup

/-- The **complex quasitorus** `ℂ^n / Q` associated to a quasilattice `Q ⊆ ℝ^n`. -/
abbrev ComplexQuasitorus {n : ℕ} (Q : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :=
  (Fin n → ℂ) ⧸ complexifyQuasilattice Q

end Quasitori

/-! ### 3. Complex and Real Torus Exponential Maps -/

section TorusExp

variable {ι : Type*}

/-- The coordinatewise exponential map `exp : ℂ^ι → (ℂ*)^ι`,
`(z_j) ↦ (exp (2πi z_j))_j`. -/
noncomputable def torusExp (z : ι → ℂ) : (ι → ℂ)ˣ where
  val j := Complex.exp (2 * ↑Real.pi * Complex.I * z j)
  inv j := Complex.exp (-(2 * ↑Real.pi * Complex.I * z j))
  val_inv := funext fun j ↦ by
    change Complex.exp _ * Complex.exp _ = 1
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  inv_val := funext fun j ↦ by
    change Complex.exp _ * Complex.exp _ = 1
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

/-- Coordinate value of `torusExp z`. -/
@[simp]
theorem torusExp_coe_apply (z : ι → ℂ) (j : ι) :
    (torusExp z : ι → ℂ) j = Complex.exp (2 * ↑Real.pi * Complex.I * z j) := by rfl

/-- Coordinate value of `(torusExp z)⁻¹`. -/
@[simp]
theorem torusExp_inv_coe_apply (z : ι → ℂ) (j : ι) :
    (((torusExp z)⁻¹ : (ι → ℂ)ˣ) : ι → ℂ) j =
      Complex.exp (-(2 * ↑Real.pi * Complex.I * z j)) := by rfl

/-- `torusExp 0 = 1`. -/
@[simp]
theorem torusExp_zero : torusExp (0 : ι → ℂ) = 1 := by
  ext j
  simp

/-- Additivity of `torusExp`. -/
@[simp]
theorem torusExp_add (z w : ι → ℂ) : torusExp (z + w) = torusExp z * torusExp w := by
  ext j
  simp [mul_add, Complex.exp_add]

/-- Negation under `torusExp`. -/
@[simp]
theorem torusExp_neg (z : ι → ℂ) : torusExp (-z) = (torusExp z)⁻¹ := by
  ext j
  simp

/-- Subtraction under `torusExp`. -/
@[simp]
theorem torusExp_sub (z w : ι → ℂ) : torusExp (z - w) = torusExp z * (torusExp w)⁻¹ := by
  rw [sub_eq_add_neg, torusExp_add, torusExp_neg]

/-- `torusExp` bundled as a group homomorphism `Multiplicative (ι → ℂ) →* (ι → ℂ)ˣ`. -/
noncomputable def torusExpHom (ι : Type*) : Multiplicative (ι → ℂ) →* (ι → ℂ)ˣ where
  toFun z := torusExp (Multiplicative.toAdd z)
  map_one' := torusExp_zero
  map_mul' _ _ := torusExp_add _ _

/-- Evaluation of `torusExpHom`. -/
@[simp]
theorem torusExpHom_apply (z : Multiplicative (ι → ℂ)) :
    torusExpHom ι z = torusExp (Multiplicative.toAdd z) := by rfl

/-- Integer scaling under `torusExp`. -/
theorem torusExp_zsmul (k : ℤ) (z : ι → ℂ) : torusExp (k • z) = (torusExp z) ^ k := by
  have h := map_zpow (torusExpHom ι) (Multiplicative.ofAdd z) k
  simpa using h

/-- `torusExp z = 1` if and only if every coordinate of `z` is an integer. -/
theorem torusExp_eq_one_iff {z : ι → ℂ} :
    torusExp z = 1 ↔ ∀ j, ∃ k : ℤ, z j = k := by
  have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · intro h j
    have hj : Complex.exp (2 * ↑Real.pi * Complex.I * z j) = 1 := by
      have := congrFun (congrArg Units.val h) j
      simpa using this
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hj
    refine ⟨k, ?_⟩
    apply mul_left_cancel₀ h2piI
    rw [hk]
    ring
  · intro h
    ext j
    obtain ⟨k, hk⟩ := h j
    simp only [torusExp_coe_apply, Units.val_one, Pi.one_apply, hk]
    rw [Complex.exp_eq_one_iff]
    exact ⟨k, by ring⟩

/-- Two vectors have the same exponential if and only if their difference is integer-valued. -/
theorem torusExp_eq_iff {z w : ι → ℂ} :
    torusExp z = torusExp w ↔ ∀ j, ∃ k : ℤ, z j - w j = k := by
  rw [← mul_inv_eq_one, ← torusExp_sub, torusExp_eq_one_iff]
  rfl

/-- `torusExp` is surjective onto `(ι → ℂ)ˣ`. -/
theorem torusExp_surjective (ι : Type*) : Function.Surjective (torusExp (ι := ι)) := by
  intro u
  have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine ⟨fun j ↦ Complex.log ((u : ι → ℂ) j) / (2 * ↑Real.pi * Complex.I), ?_⟩
  ext j
  have huj : (u : ι → ℂ) j ≠ 0 := by
    have hmul : (u : ι → ℂ) j * (((u⁻¹ : (ι → ℂ)ˣ) : ι → ℂ) j) = 1 :=
      congrFun u.val_inv j
    exact left_ne_zero_of_mul_eq_one hmul
  simp only [torusExp_coe_apply]
  rw [mul_div_cancel₀ _ h2piI, Complex.exp_log huj]

/-- `torusExp` viewed as a map into `ι → ℂ` is continuous. -/
theorem continuous_torusExp_coe : Continuous (fun z : ι → ℂ ↦ (torusExp z : ι → ℂ)) := by
  refine continuous_pi fun j ↦ ?_
  change Continuous fun z : ι → ℂ ↦ Complex.exp (2 * ↑Real.pi * Complex.I * z j)
  fun_prop

/-- `torusExp : (ι → ℂ) → (ι → ℂ)ˣ` is continuous. -/
theorem continuous_torusExp : Continuous (torusExp (ι := ι)) := by
  rw [Units.continuous_iff]
  refine ⟨continuous_torusExp_coe, ?_⟩
  refine continuous_pi fun j ↦ ?_
  change Continuous fun z : ι → ℂ ↦ Complex.exp (-(2 * ↑Real.pi * Complex.I * z j))
  fun_prop

/-- The integer lattice `ℤ^ι ⊆ ℂ^ι`. -/
def intLattice (ι : Type*) : AddSubgroup (ι → ℂ) where
  carrier := {z | ∀ j, ∃ k : ℤ, z j = k}
  add_mem' := by
    rintro a b ha hb j
    obtain ⟨ka, hka⟩ := ha j
    obtain ⟨kb, hkb⟩ := hb j
    exact ⟨ka + kb, by simp [hka, hkb]⟩
  zero_mem' j := ⟨0, by simp⟩
  neg_mem' := by
    rintro a ha j
    obtain ⟨ka, hka⟩ := ha j
    exact ⟨-ka, by simp [hka]⟩

/-- Membership in `intLattice ι`. -/
@[simp]
theorem mem_intLattice_iff {z : ι → ℂ} : z ∈ intLattice ι ↔ ∀ j, ∃ k : ℤ, z j = k := by rfl

/-- The kernel of `torusExpHom ι` is `intLattice ι`. -/
theorem ker_torusExpHom :
    (torusExpHom ι).ker = (intLattice ι).toSubgroup := by
  ext z
  exact torusExp_eq_one_iff

/-- Group isomorphism `ℂ^ι / ℤ^ι ≃* (ℂ*)^ι` induced by `torusExp`. -/
noncomputable def expQuotientEquiv (ι : Type*) :
    Multiplicative ((ι → ℂ) ⧸ intLattice ι) ≃* (ι → ℂ)ˣ :=
  (QuotientGroup.quotientMulEquivOfEq ker_torusExpHom.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (torusExpHom ι) (torusExp_surjective ι))

/-- Evaluation of `expQuotientEquiv` on a coset representative. -/
@[simp]
theorem expQuotientEquiv_mk (z : ι → ℂ) :
    expQuotientEquiv ι (Multiplicative.ofAdd (QuotientAddGroup.mk z)) = torusExp z := by rfl

/-- Restriction of `torusExp` to real vectors `ℝ^ι → (ℂ*)^ι`. -/
noncomputable def realTorusExp (x : ι → ℝ) : (ι → ℂ)ˣ :=
  torusExp (fun j ↦ (x j : ℂ))

/-- Coordinate value of `realTorusExp x`. -/
@[simp]
theorem realTorusExp_coe_apply (x : ι → ℝ) (j : ι) :
    (realTorusExp x : ι → ℂ) j = Complex.exp (2 * ↑Real.pi * Complex.I * (x j : ℂ)) := by rfl

/-- `realTorusExp 0 = 1`. -/
@[simp]
theorem realTorusExp_zero : realTorusExp (0 : ι → ℝ) = 1 := by
  ext j
  simp

/-- Additivity of `realTorusExp`. -/
@[simp]
theorem realTorusExp_add (x y : ι → ℝ) :
    realTorusExp (x + y) = realTorusExp x * realTorusExp y := by
  ext j
  simp [mul_add, Complex.exp_add]

/-- Negation under `realTorusExp`. -/
@[simp]
theorem realTorusExp_neg (x : ι → ℝ) : realTorusExp (-x) = (realTorusExp x)⁻¹ := by
  ext j
  simp [realTorusExp]

/-- `realTorusExp` bundled as a group homomorphism `Multiplicative (ι → ℝ) →* (ι → ℂ)ˣ`. -/
noncomputable def realTorusExpHom (ι : Type*) : Multiplicative (ι → ℝ) →* (ι → ℂ)ˣ where
  toFun x := realTorusExp (Multiplicative.toAdd x)
  map_one' := realTorusExp_zero
  map_mul' _ _ := realTorusExp_add _ _

/-- Evaluation of `realTorusExpHom`. -/
@[simp]
theorem realTorusExpHom_apply (x : Multiplicative (ι → ℝ)) :
    realTorusExpHom ι x = realTorusExp (Multiplicative.toAdd x) := by rfl

/-- Integer scaling under `realTorusExp`. -/
theorem realTorusExp_zsmul (k : ℤ) (x : ι → ℝ) :
    realTorusExp (k • x) = (realTorusExp x) ^ k := by
  have h := map_zpow (realTorusExpHom ι) (Multiplicative.ofAdd x) k
  simpa using h

/-- `realTorusExp x = 1` if and only if every coordinate of `x` is an integer. -/
theorem realTorusExp_eq_one_iff {x : ι → ℝ} :
    realTorusExp x = 1 ↔ ∀ j, ∃ k : ℤ, x j = k := by
  rw [realTorusExp, torusExp_eq_one_iff]
  constructor
  · intro h j
    obtain ⟨k, hk⟩ := h j
    exact ⟨k, Complex.ofReal_injective (by simpa using hk)⟩
  · intro h j
    obtain ⟨k, hk⟩ := h j
    exact ⟨k, by simp [hk]⟩

/-- Every coordinate of `realTorusExp x` lies on the unit circle `S¹`. -/
theorem norm_realTorusExp_apply (x : ι → ℝ) (j : ι) :
    ‖(realTorusExp x : ι → ℂ) j‖ = 1 := by
  rw [realTorusExp_coe_apply]
  have h : (2 * ↑Real.pi * Complex.I * (x j : ℂ)) = ((2 * Real.pi * x j : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- The compact torus subgroup `(S¹)^ι ≤ (ℂ*)^ι` of coordinatewise unit-modulus elements. -/
def unitTorusSubgroup (ι : Type*) : Subgroup (ι → ℂ)ˣ where
  carrier := {u | ∀ j, ‖(u : ι → ℂ) j‖ = 1}
  mul_mem' := by
    intro a b ha hb j
    simp [ha j, hb j]
  one_mem' j := by simp
  inv_mem' := by
    intro a ha j
    have hmul : (a : ι → ℂ) j * (((a⁻¹ : (ι → ℂ)ˣ) : ι → ℂ) j) = 1 := congrFun a.val_inv j
    have hnorm : ‖(a : ι → ℂ) j‖ * ‖(((a⁻¹ : (ι → ℂ)ˣ) : ι → ℂ) j)‖ = 1 := by
      rw [← norm_mul, hmul, norm_one]
    rw [ha j, one_mul] at hnorm
    exact hnorm

/-- Membership in `unitTorusSubgroup ι`. -/
@[simp]
theorem mem_unitTorusSubgroup_iff {u : (ι → ℂ)ˣ} :
    u ∈ unitTorusSubgroup ι ↔ ∀ j, ‖(u : ι → ℂ) j‖ = 1 := by rfl

/-- `realTorusExp x` always lies in `unitTorusSubgroup ι`. -/
theorem realTorusExp_mem_unitTorusSubgroup (x : ι → ℝ) :
    realTorusExp x ∈ unitTorusSubgroup ι :=
  norm_realTorusExp_apply x

/-- An element of `(ℂ*)^ι` lies in `(S¹)^ι` if and only if it is in the image of `realTorusExp`. -/
theorem mem_unitTorusSubgroup_iff_exists_realTorusExp {u : (ι → ℂ)ˣ} :
    u ∈ unitTorusSubgroup ι ↔ ∃ x : ι → ℝ, realTorusExp x = u := by
  constructor
  · intro hu
    refine ⟨fun j ↦ Complex.arg ((u : ι → ℂ) j) / (2 * Real.pi), ?_⟩
    ext j
    simp only [realTorusExp_coe_apply]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have harg :
        2 * ↑Real.pi * Complex.I * ((Complex.arg ((u : ι → ℂ) j) / (2 * Real.pi) : ℝ) : ℂ) =
          (Complex.arg ((u : ι → ℂ) j) : ℂ) * Complex.I := by
      push_cast
      have h2piC : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast h2pi
      field_simp [h2piC]
    rw [harg]
    have hpolar := Complex.norm_mul_exp_arg_mul_I ((u : ι → ℂ) j)
    rw [hu j, Complex.ofReal_one, one_mul] at hpolar
    exact hpolar
  · rintro ⟨x, rfl⟩
    exact realTorusExp_mem_unitTorusSubgroup x

/-- The real integer lattice `ℤ^ι ⊆ ℝ^ι`. -/
def realIntLattice (ι : Type*) : AddSubgroup (ι → ℝ) where
  carrier := {x | ∀ j, ∃ k : ℤ, x j = k}
  add_mem' := by
    rintro a b ha hb j
    obtain ⟨ka, hka⟩ := ha j
    obtain ⟨kb, hkb⟩ := hb j
    exact ⟨ka + kb, by simp [hka, hkb]⟩
  zero_mem' j := ⟨0, by simp⟩
  neg_mem' := by
    rintro a ha j
    obtain ⟨ka, hka⟩ := ha j
    exact ⟨-ka, by simp [hka]⟩

/-- Membership in `realIntLattice ι`. -/
@[simp]
theorem mem_realIntLattice_iff {x : ι → ℝ} : x ∈ realIntLattice ι ↔ ∀ j, ∃ k : ℤ, x j = k := by
  rfl

/-- Group homomorphism `Multiplicative (ι → ℝ) →* unitTorusSubgroup ι` given by `realTorusExp`. -/
noncomputable def realTorusExpUnitHom (ι : Type*) :
    Multiplicative (ι → ℝ) →* unitTorusSubgroup ι :=
  (realTorusExpHom ι).codRestrict (unitTorusSubgroup ι) fun x ↦
    realTorusExp_mem_unitTorusSubgroup (Multiplicative.toAdd x)

/-- Group isomorphism `ℝ^ι / ℤ^ι ≃* (S¹)^ι` induced by `realTorusExp`. -/
noncomputable def realExpQuotientEquiv (ι : Type*) :
    Multiplicative ((ι → ℝ) ⧸ realIntLattice ι) ≃* unitTorusSubgroup ι := by
  have hker : (realTorusExpUnitHom ι).ker = (realIntLattice ι).toSubgroup := by
    ext x
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    exact realTorusExp_eq_one_iff
  have hsurj : Function.Surjective (realTorusExpUnitHom ι) := by
    rintro ⟨u, hu⟩
    obtain ⟨x, hx⟩ := mem_unitTorusSubgroup_iff_exists_realTorusExp.mp hu
    exact ⟨Multiplicative.ofAdd x, Subtype.ext hx⟩
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (realTorusExpUnitHom ι) hsurj)

/-- Evaluation of `realExpQuotientEquiv` on a coset representative. -/
@[simp]
theorem realExpQuotientEquiv_mk (x : ι → ℝ) :
    ((realExpQuotientEquiv ι (Multiplicative.ofAdd (QuotientAddGroup.mk x))) : (ι → ℂ)ˣ) =
      realTorusExp x := by rfl

end TorusExp

/-! ### 4. Countable Subgroups `Γ = exp(Q)` and Local Quasifold Models -/

section LocalModels

/-- The subgroup `Γ = exp(Q) ≤ (S¹)^n ≤ (ℂ*)^n` associated to a quasilattice `Q ⊆ ℝ^n`. -/
noncomputable def expQuasilattice {n : ℕ}
    (Q : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : Subgroup (Fin n → ℂ)ˣ where
  carrier := {u | ∃ x ∈ Q, realTorusExp (WithLp.ofLp x) = u}
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, Q.add_mem hx hy, by simp [realTorusExp_add]⟩
  one_mem' := ⟨0, Q.zero_mem, by simp⟩
  inv_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, Q.neg_mem hx, by simp [realTorusExp_neg]⟩

/-- Membership in `expQuasilattice Q`. -/
@[simp]
theorem mem_expQuasilattice_iff {n : ℕ}
    {Q : Submodule ℤ (EuclideanSpace ℝ (Fin n))} {u : (Fin n → ℂ)ˣ} :
    u ∈ expQuasilattice Q ↔ ∃ x ∈ Q, realTorusExp (WithLp.ofLp x) = u := by rfl

/-- `exp(Q)` is a subgroup of `(S¹)^n`. -/
theorem expQuasilattice_le_unitTorusSubgroup {n : ℕ}
    (Q : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    expQuasilattice Q ≤ unitTorusSubgroup (Fin n) := by
  rintro u ⟨x, _, rfl⟩
  exact realTorusExp_mem_unitTorusSubgroup (WithLp.ofLp x)

/-- For any quasilattice `Q ⊆ ℝ^n`, the subgroup `Γ = exp(Q)` is countable. -/
theorem countable_expQuasilattice {n : ℕ} {Q : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    (hQ : IsQuasilattice Q) : Countable (expQuasilattice Q) := by
  have _ : Countable Q := hQ.countable
  let f : Q → expQuasilattice Q := fun x ↦ ⟨realTorusExp (WithLp.ofLp x.1), x.1, x.2, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨u, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  exact hf.countable

/-- The one-chart complex quasifold local model `ℂ^n / Γ` for a subgroup `Γ ≤ (ℂ*)^n`. -/
abbrev LocalQuasifoldModel (n : ℕ) (Γ : Subgroup (Fin n → ℂ)ˣ) :=
  MulAction.orbitRel.Quotient Γ (Fin n → ℂ)

/-- The torus orbit space `(ℂ*)^n / Γ` for a subgroup `Γ ≤ (ℂ*)^n`. -/
abbrev LocalQuasitorusModel (n : ℕ) (Γ : Subgroup (Fin n → ℂ)ˣ) :=
  MulAction.orbitRel.Quotient Γ (Fin n → ℂ)ˣ

/-- The orbit projection `ℂ^n → ℂ^n / Γ` is an open quotient map. -/
theorem isOpenQuotientMap_localQuasifoldMk {n : ℕ} (Γ : Subgroup (Fin n → ℂ)ˣ) :
    IsOpenQuotientMap (Quotient.mk'' : (Fin n → ℂ) → LocalQuasifoldModel n Γ) := by
  refine ⟨Quotient.mk''_surjective, continuous_quotient_mk', ?_⟩
  exact isOpenMap_quotient_mk'_mul

/-- Equality of two classes in `LocalQuasifoldModel n Γ` holds iff their representatives lie in
the same `Γ`-orbit. -/
theorem localQuasifoldModel_mk_eq_iff {n : ℕ} {Γ : Subgroup (Fin n → ℂ)ˣ} {z w : Fin n → ℂ} :
    (Quotient.mk'' z : LocalQuasifoldModel n Γ) = Quotient.mk'' w ↔
      ∃ γ ∈ Γ, (γ : Fin n → ℂ) * w = z := by
  rw [Quotient.eq'']
  simp [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, Subgroup.smul_def, Units.smul_def]

/-- Equality of two classes in `LocalQuasitorusModel n Γ` holds iff their representatives differ
by an element of `Γ`. -/
theorem localQuasitorusModel_mk_eq_iff {n : ℕ} {Γ : Subgroup (Fin n → ℂ)ˣ} {z w : (Fin n → ℂ)ˣ} :
    (Quotient.mk'' z : LocalQuasitorusModel n Γ) = Quotient.mk'' w ↔
      ∃ γ ∈ Γ, γ * w = z := by
  rw [Quotient.eq'']
  simp [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, Subgroup.smul_def]

end LocalModels

end Papers.arxiv_2212_11104
