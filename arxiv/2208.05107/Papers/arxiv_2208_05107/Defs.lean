module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwang Cao, Gaojun Luo, "Fractional revival
   on abelian Cayley graphs", arXiv:2208.05107 (v1), https://arxiv.org/abs/2208.05107. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Fourier.FiniteAbelian
public import PaperLib.Combinatorics.SpectralGraph.AbelianCayleyWalk
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.GroupTheory.Exponent
public import Mathlib.RingTheory.Multiplicity

import Mathlib.GroupTheory.OrderOfElement

/-!
# Core Definitions for Fractional Revival on Abelian Cayley Graphs

This module establishes the shared definitions and foundational algebraic APIs for the
formalization of Xiwang Cao and Gaojun Luo, *"Fractional revival on abelian Cayley graphs"*,
`arXiv:2208.05107v1`, proved under standard Lean axioms on top of canonical `Mathlib` and
`PaperLib` spectral-graph and finite-abelian Fourier carriers.

## Main declarations

- **Proper fractional revival & Cayley translations**: `HasProperFractionalRevivalAt`,
  `properFractionalRevivalTimeSet`, `HasProperFractionalRevival`, `addCayleyTranslateIso`,
  `addCayleyTranslateIso_apply`, `addCayleyTranslateIso_zero_and_comp_and_injective`, and basic
  symmetry/time-reversal/isomorphism lemmas.
- **Permutation matrices**: `permMatrix`, `IsPermMatrix`, and characterizations of symmetric,
  involutive, fixed-point-free permutation matrices.
- **Order-two character partition and spectral GCD invariants**: `charSet0`, `charSet1`,
  `charFinset0`, `charFinset1`, `cayleyDeg`, `intCayleyEig`, `spectralGcd0`, `spectralGcd1`,
  `spectralGcd`, and partition/cardinality/basepoint-independence lemmas.
- **Abelian bent, class, and plateaued functions**: `IsAbelianBent`, `IsClassFunctionOver`,
  `IsPlateauedMod`, `IsPlateauedOver`.
- **Boolean, bent, and semi-bent functions on finite fields and $\mathbb{F}_2^n$**:
  `boolSupportSet`, `boolSupportEquiv`, `fieldWalshTransform`, `vecWalshTransform`,
  `IsRPlateauedVecBool`, `IsBentFieldBool`, `IsSemiBentFieldBool`, `IsBentVecBool`,
  `IsSemiBentVecBool`, `bentDualField`, `bentDualVec`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.05107v1`):
- `\label{f-1}`, `\label{f-2}`, `main.tex:170`, and standing assumption at `main.tex:268`:
  `SimpleGraph.HasFractionalRevivalAt`, `SimpleGraph.fractionalRevivalTimeSet`,
  `HasProperFractionalRevivalAt`, `properFractionalRevivalTimeSet`, `HasProperFractionalRevival`,
  `addCayleyTranslateIso`, `addCayleyTranslateIso_zero_and_comp_and_injective`.
- `main.tex:224-229` (`\label{lem-1}` matrix carrier): `permMatrix`, `IsPermMatrix`.
- `\label{f-12}` (`main.tex:299-302`): `charSet0`, `charSet1`, `charFinset0`, `charFinset1`.
- `\label{f-19}` (`main.tex:411-413`): `cayleyDeg`, `intCayleyEig`, `spectralGcd0`,
  `spectralGcd1`, `spectralGcd`.
- `main.tex:737-746` (Definitions 3.1–3.2), `\label{f-161}` (`main.tex:759-762`, Definition 3.3),
  `\label{defn-3.4}` / `\label{f-162}` (`main.tex:782-786`, Definition 3.5): `IsAbelianBent`,
  `IsRPlateauedVecBool`, `IsClassFunctionOver`, `IsPlateauedMod`, `IsPlateauedOver`.
- `main.tex:980-1007`: `boolSupportSet`, `boolSupportEquiv`, `fieldWalshTransform`,
  `vecWalshTransform`, `IsBentFieldBool`, `IsSemiBentFieldBool`, `IsBentVecBool`,
  `IsSemiBentVecBool`, `bentDualField`, `bentDualVec`.

## Mathematical Discrepancies and Repairs

None in definitions; statement discrepancies in downstream results are documented in the
corresponding modules and in `README.md#formalization-notes`.
-/

public section

open scoped Matrix Polynomial Pointwise

namespace Papers.arxiv_2208_05107

/-! ### 1. Proper Fractional Revival (`α ≠ 0` and `β ≠ 0`) -/

section ProperFractionalRevival

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite simple graph `G` exhibits **proper `(α, β)`-fractional revival** from `x` to `y` at
time `t` if `α ≠ 0` and `G.HasFractionalRevivalAt α β x y t` holds (so both `α` and `β` are
nonzero, excluding the degenerate `α = 0` perfect-state-transfer boundary). -/
def HasProperFractionalRevivalAt (G : SimpleGraph V) [DecidableRel G.Adj]
    (α β : ℂ) (x y : V) (t : ℝ) : Prop :=
  α ≠ 0 ∧ G.HasFractionalRevivalAt α β x y t

theorem hasProperFractionalRevivalAt_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (α β : ℂ) (x y : V) (t : ℝ) :
    HasProperFractionalRevivalAt G α β x y t ↔
      α ≠ 0 ∧ G.HasFractionalRevivalAt α β x y t := by rfl

@[simp, grind =]
theorem hasProperFractionalRevivalAt_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (α β : ℂ) (x y : V) (t : ℝ) :
    HasProperFractionalRevivalAt G α β x y t ↔
      α ≠ 0 ∧ G.HasFractionalRevivalAt α β x y t := by rfl

/-- Entrywise characterization of `HasProperFractionalRevivalAt`. -/
theorem hasProperFractionalRevivalAt_iff_entries (G : SimpleGraph V) [DecidableRel G.Adj]
    (α β : ℂ) (x y : V) (t : ℝ) :
    HasProperFractionalRevivalAt G α β x y t ↔
      x ≠ y ∧ α ≠ 0 ∧ β ≠ 0 ∧ ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧
        G.quantumWalk t x x = α ∧ G.quantumWalk t x y = β := by
  rw [hasProperFractionalRevivalAt_def, G.hasFractionalRevivalAt_iff_entries]
  tauto

/-- The set of positive times `t > 0` at which `G` exhibits proper fractional revival from `x` to
`y`. -/
def properFractionalRevivalTimeSet (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Set ℝ :=
  {t : ℝ | 0 < t ∧ ∃ α β : ℂ, HasProperFractionalRevivalAt G α β x y t}

theorem properFractionalRevivalTimeSet_def (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    properFractionalRevivalTimeSet G x y =
      {t : ℝ | 0 < t ∧ ∃ α β : ℂ, HasProperFractionalRevivalAt G α β x y t} := by rfl

@[simp, grind =]
theorem mem_properFractionalRevivalTimeSet_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (t : ℝ) :
    t ∈ properFractionalRevivalTimeSet G x y ↔
      0 < t ∧ ∃ α β : ℂ, HasProperFractionalRevivalAt G α β x y t := by
  rw [properFractionalRevivalTimeSet_def, Set.mem_ofPred_eq]

/-- `G` exhibits **proper fractional revival** between `x` and `y` if proper `(α, β)`-fractional
revival occurs at some positive time `t > 0`. -/
def HasProperFractionalRevival (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∃ α β : ℂ, HasProperFractionalRevivalAt G α β x y t

theorem hasProperFractionalRevival_def (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    HasProperFractionalRevival G x y ↔
      ∃ t : ℝ, 0 < t ∧ ∃ α β : ℂ, HasProperFractionalRevivalAt G α β x y t := by rfl

/-- Proper fractional revival holds if and only if `properFractionalRevivalTimeSet G x y` is
nonempty. -/
theorem hasProperFractionalRevival_iff_nonempty_timeSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) :
    HasProperFractionalRevival G x y ↔ (properFractionalRevivalTimeSet G x y).Nonempty := by
  simp only [hasProperFractionalRevival_def, Set.Nonempty, mem_properFractionalRevivalTimeSet_iff]

/-- Proper fractional revival at time `t` implies fractional revival at time `t`. -/
theorem HasProperFractionalRevivalAt.hasFractionalRevivalAt {G : SimpleGraph V}
    [DecidableRel G.Adj] {α β : ℂ} {x y : V} {t : ℝ}
    (h : HasProperFractionalRevivalAt G α β x y t) : G.HasFractionalRevivalAt α β x y t := h.2

/-- Proper fractional revival implies fractional revival. -/
theorem HasProperFractionalRevival.hasFractionalRevival {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} (h : HasProperFractionalRevival G x y) : G.HasFractionalRevival x y := by
  obtain ⟨t, ht, α, β, hfr⟩ := h
  rw [G.hasFractionalRevival_def]
  exact ⟨t, ht, α, β, hfr.2⟩

/-- Time reversal preserves `HasProperFractionalRevivalAt` with conjugated amplitudes. -/
theorem HasProperFractionalRevivalAt.neg_time {G : SimpleGraph V} [DecidableRel G.Adj]
    {α β : ℂ} {x y : V} {t : ℝ} (h : HasProperFractionalRevivalAt G α β x y t) :
    HasProperFractionalRevivalAt G (star α) (star β) x y (-t) :=
  ⟨star_ne_zero.mpr h.1, h.2.neg_time⟩

/-- Proper fractional revival at any real time is equivalent to proper fractional revival at a
positive time. -/
theorem hasProperFractionalRevival_iff_exists_real_time (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) :
    (∃ t : ℝ, ∃ α β : ℂ, HasProperFractionalRevivalAt G α β x y t) ↔
      HasProperFractionalRevival G x y := by
  constructor
  · rintro ⟨t, α, β, hfr⟩
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · exact ⟨-t, neg_pos.mpr hlt, star α, star β, hfr.neg_time⟩
    · exact False.elim (hfr.2.t_ne_zero rfl)
    · exact ⟨t, hgt, α, β, hfr⟩
  · rintro ⟨t, -, α, β, hfr⟩
    exact ⟨t, α, β, hfr⟩

/-- On an abelian Cayley graph, `HasProperFractionalRevivalAt` is symmetric in `x` and `y`. -/
theorem HasProperFractionalRevivalAt.addCayley_symm {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {S : Set G} [DecidableRel (SimpleGraph.addCayley S).Adj]
    {α β : ℂ} {x y : G} {t : ℝ}
    (h : HasProperFractionalRevivalAt (SimpleGraph.addCayley S) α β x y t) :
    HasProperFractionalRevivalAt (SimpleGraph.addCayley S) α β y x t :=
  ⟨h.1, h.2.addCayley_symm⟩

/-- Graph isomorphisms preserve `HasProperFractionalRevivalAt`. -/
theorem hasProperFractionalRevivalAt_iso_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (α β : ℂ) (x y : V) (t : ℝ) :
    HasProperFractionalRevivalAt H α β (e x) (e y) t ↔
      HasProperFractionalRevivalAt G α β x y t := by
  rw [hasProperFractionalRevivalAt_def, hasProperFractionalRevivalAt_def,
    e.hasFractionalRevivalAt_iff]

/-- Graph isomorphisms preserve `HasProperFractionalRevival`. -/
theorem hasProperFractionalRevival_iso_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (x y : V) :
    HasProperFractionalRevival H (e x) (e y) ↔ HasProperFractionalRevival G x y := by
  simp only [hasProperFractionalRevival_def, hasProperFractionalRevivalAt_iso_iff]

end ProperFractionalRevival

section CayleyTranslationAutomorphisms

/-- Right-translation graph automorphism `x ↦ x + z` of `SimpleGraph.addCayley S`. -/
def addCayleyTranslateIso {G : Type*} [AddCommGroup G] (S : Set G) (z : G) :
    SimpleGraph.addCayley S ≃g SimpleGraph.addCayley S where
  toEquiv := Equiv.addRight z
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_addRight, SimpleGraph.addCayley_adj_iff_sub_mem_addCayleyAdjSet,
      add_sub_add_right_eq_sub]

/-- Pointwise evaluation of `addCayleyTranslateIso`. -/
@[simp, grind =]
theorem addCayleyTranslateIso_apply {G : Type*} [AddCommGroup G] (S : Set G) (z x : G) :
    addCayleyTranslateIso S z x = x + z := by rfl

/-- Faithful group action of `G` by graph automorphisms on `SimpleGraph.addCayley S`: `0` acts as
`refl`, `z₁ + z₂` acts as composition, and `z ↦ addCayleyTranslateIso S z` is injective. -/
theorem addCayleyTranslateIso_zero_and_comp_and_injective {G : Type*} [AddCommGroup G]
    (S : Set G) :
    addCayleyTranslateIso S (0 : G) = SimpleGraph.Iso.refl ∧
      (∀ z₁ z₂ : G, (addCayleyTranslateIso S z₂).comp (addCayleyTranslateIso S z₁) =
        addCayleyTranslateIso S (z₁ + z₂)) ∧
      Function.Injective (addCayleyTranslateIso S) := by
  refine ⟨?_, fun z₁ z₂ ↦ ?_, fun z₁ z₂ h ↦ ?_⟩
  · ext x; simp
  · ext x; simp [add_assoc]
  · simpa using DFunLike.congr_fun h 0

end CayleyTranslationAutomorphisms

/-! ### 2. Permutation Matrices -/

section PermutationMatricesBasic

variable {V : Type*} [DecidableEq V]

/-- The complex permutation matrix associated to a bijection `σ : Equiv.Perm V`, with `(u, v)`-entry
equal to `1` when `v = σ u` and `0` otherwise. -/
def permMatrix (σ : Equiv.Perm V) : Matrix V V ℂ :=
  Matrix.of fun u v ↦ if v = σ u then 1 else 0

theorem permMatrix_def (σ : Equiv.Perm V) :
    permMatrix σ = Matrix.of fun u v ↦ if v = σ u then (1 : ℂ) else 0 := by rfl

@[simp, grind =]
theorem permMatrix_apply (σ : Equiv.Perm V) (u v : V) :
    permMatrix σ u v = if v = σ u then 1 else 0 := by rfl

/-- Identity permutation gives the identity matrix. -/
@[simp]
theorem permMatrix_one : permMatrix (1 : Equiv.Perm V) = 1 := by
  ext u v
  simp [permMatrix_apply, Matrix.one_apply, eq_comm]

/-- Transpose of a permutation matrix corresponds to `σ⁻¹`. -/
theorem permMatrix_transpose (σ : Equiv.Perm V) :
    (permMatrix σ).transpose = permMatrix σ⁻¹ := by
  ext u v
  simp only [Matrix.transpose_apply, permMatrix_apply]
  have heq : (u = σ v) ↔ (v = σ⁻¹ u) := ⟨fun h ↦ by simp [h], fun h ↦ by simp [h]⟩
  by_cases h : u = σ v
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc,
      ite_eq_left_iff.mpr fun hc ↦ absurd (heq.mp h) hc]
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h,
      ite_eq_right_iff.mpr fun hc ↦ absurd (heq.mpr hc) h]

/-- Entrywise conjugate of a permutation matrix is itself. -/
theorem permMatrix_map_star (σ : Equiv.Perm V) :
    (permMatrix σ).map star = permMatrix σ := by
  ext u v
  simp only [Matrix.map_apply, permMatrix_apply]
  split_ifs <;> simp

/-- Conjugate transpose of a permutation matrix equals its transpose. -/
theorem permMatrix_conjTranspose (σ : Equiv.Perm V) :
    (permMatrix σ)ᴴ = permMatrix σ⁻¹ := by
  rw [Matrix.conjTranspose, permMatrix_transpose, permMatrix_map_star]

/-- A matrix `Q : Matrix V V ℂ` is a **permutation matrix** if `Q = permMatrix σ` for some
`σ : Equiv.Perm V`. -/
def IsPermMatrix (Q : Matrix V V ℂ) : Prop :=
  ∃ σ : Equiv.Perm V, Q = permMatrix σ

theorem isPermMatrix_def (Q : Matrix V V ℂ) :
    IsPermMatrix Q ↔ ∃ σ : Equiv.Perm V, Q = permMatrix σ := by rfl

@[simp, grind =]
theorem isPermMatrix_iff (Q : Matrix V V ℂ) :
    IsPermMatrix Q ↔ ∃ σ : Equiv.Perm V, Q = permMatrix σ := by rfl

/-- `permMatrix σ` is symmetric if and only if `σ` is an involution (`∀ u, σ (σ u) = u`). -/
theorem permMatrix_transpose_eq_self_iff (σ : Equiv.Perm V) :
    (permMatrix σ).transpose = permMatrix σ ↔ ∀ u : V, σ (σ u) = u := by
  rw [permMatrix_transpose]
  constructor
  · intro h u
    have hu := congrArg (fun M : Matrix V V ℂ ↦ M (σ u) u) h
    simp only [permMatrix_apply] at hu
    have hinv_u : u = σ⁻¹ (σ u) := (σ.symm_apply_apply u).symm
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hinv_u hc] at hu
    by_contra hne
    rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc.symm hne] at hu
    exact one_ne_zero hu
  · intro h
    have hinv : σ⁻¹ = σ := by
      ext u
      exact σ.injective (by simp [h u])
    rw [hinv]

/-- `permMatrix σ` has zero diagonal if and only if `σ` has no fixed points. -/
theorem permMatrix_diag_eq_zero_iff (σ : Equiv.Perm V) :
    (∀ u : V, permMatrix σ u u = 0) ↔ ∀ u : V, σ u ≠ u := by
  constructor
  · intro h u heq
    have hu := h u
    simp [permMatrix_apply, heq] at hu
  · intro h u
    simp [permMatrix_apply, (h u).symm]

end PermutationMatricesBasic

section PermutationMatricesFintype

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Multiplication of permutation matrices: `permMatrix σ * permMatrix τ = permMatrix (τ * σ)`. -/
theorem permMatrix_mul (σ τ : Equiv.Perm V) :
    permMatrix σ * permMatrix τ = permMatrix (τ * σ) := by
  ext u w
  rw [Matrix.mul_apply, permMatrix_apply]
  have hterm (x : V) :
      permMatrix σ u x * permMatrix τ x w = if x = σ u then permMatrix τ (σ u) w else 0 := by
    by_cases hx : x = σ u
    · subst hx; simp [permMatrix_apply]
    · simp [permMatrix_apply, hx]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ (σ u)]
  by_cases hw : w = τ (σ u) <;> simp [permMatrix_apply, Equiv.Perm.mul_apply, hw]

/-- `permMatrix σ ^ 2 = 1` if and only if `σ` is an involution (`∀ u, σ (σ u) = u`). -/
theorem permMatrix_sq_eq_one_iff (σ : Equiv.Perm V) :
    permMatrix σ ^ 2 = 1 ↔ ∀ u : V, σ (σ u) = u := by
  rw [sq, permMatrix_mul]
  constructor
  · intro h u
    have hu := congrArg (fun M : Matrix V V ℂ ↦ M u u) h
    rw [permMatrix_apply, Matrix.one_apply_eq] at hu
    split_ifs at hu with heq
    · simpa [Equiv.Perm.mul_apply] using heq.symm
    · exact False.elim (zero_ne_one hu)
  · intro h
    have hmul : σ * σ = 1 := by
      ext u
      exact h u
    rw [hmul, permMatrix_one]

end PermutationMatricesFintype

/-! ### 3. Order-Two Character Partition and Spectral GCD Invariants -/

section CharacterSetsGeneral

variable {G : Type*} [AddCommGroup G]

/-- The set `G₀(a) = {χ ∈ Ĝ | χ(a) = 1}` of complex additive characters trivial at `a`. -/
def charSet0 (a : G) : Set (AddChar G ℂ) :=
  {χ : AddChar G ℂ | χ a = 1}

theorem charSet0_def (a : G) : charSet0 a = {χ : AddChar G ℂ | χ a = 1} := by rfl

@[simp, grind =]
theorem mem_charSet0_iff (a : G) (χ : AddChar G ℂ) :
    χ ∈ charSet0 a ↔ χ a = 1 := by rfl

/-- The set `G₁(a) = {χ ∈ Ĝ | χ(a) = -1}` of complex additive characters sending `a` to `-1`. -/
def charSet1 (a : G) : Set (AddChar G ℂ) :=
  {χ : AddChar G ℂ | χ a = -1}

theorem charSet1_def (a : G) : charSet1 a = {χ : AddChar G ℂ | χ a = -1} := by rfl

@[simp, grind =]
theorem mem_charSet1_iff (a : G) (χ : AddChar G ℂ) :
    χ ∈ charSet1 a ↔ χ a = -1 := by rfl

/-- If `2 • a = 0`, every complex additive character sends `a` to `1` or `-1`. -/
theorem addChar_apply_eq_one_or_neg_one_of_two_nsmul {a : G} (ha : 2 • a = 0)
    (χ : AddChar G ℂ) : χ a = 1 ∨ χ a = -1 := by
  have hsq : χ a ^ 2 = 1 := by
    rw [← χ.map_nsmul_eq_pow, ha, χ.map_zero_eq_one]
  have hfac : (χ a - 1) * (χ a + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h2)

/-- An element `a : G` has additive order `2` if and only if `a ≠ 0` and `2 • a = 0`. -/
theorem addOrderOf_eq_two_iff {a : G} :
    addOrderOf a = 2 ↔ a ≠ 0 ∧ 2 • a = 0 := by
  constructor
  · intro h
    refine ⟨?_, h ▸ addOrderOf_nsmul_eq_zero a⟩
    intro ha0
    subst ha0
    simp at h
  · rintro ⟨hne, h2⟩
    have hdvd : addOrderOf a ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2
    have hle : addOrderOf a ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hne0 : addOrderOf a ≠ 0 := fun h0 ↦ by simp [h0] at hdvd
    have hne1 : addOrderOf a ≠ 1 := fun h1 ↦ by
      have h1a := addOrderOf_nsmul_eq_zero a
      rw [h1, one_nsmul] at h1a
      exact hne h1a
    omega

end CharacterSetsGeneral

section CharacterPartitionAndSpectralGcd

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Finite-set version of `charSet0 a`. -/
noncomputable def charFinset0 (a : G) : Finset (AddChar G ℂ) :=
  let _ := Classical.decPred (fun χ : AddChar G ℂ ↦ χ a = 1)
  Finset.univ.filter (fun χ ↦ χ a = 1)

theorem charFinset0_def (a : G) :
    charFinset0 a =
      (let _ := Classical.decPred (fun χ : AddChar G ℂ ↦ χ a = 1)
       Finset.univ.filter (fun χ ↦ χ a = 1)) := by rfl

@[simp, grind =]
theorem mem_charFinset0_iff (a : G) (χ : AddChar G ℂ) :
    χ ∈ charFinset0 a ↔ χ a = 1 := by
  rw [charFinset0_def]
  exact @Finset.mem_filter _ _ (Classical.decPred _) _ _ |>.trans (by simp)

/-- Finite-set version of `charSet1 a`. -/
noncomputable def charFinset1 (a : G) : Finset (AddChar G ℂ) :=
  let _ := Classical.decPred (fun χ : AddChar G ℂ ↦ χ a = -1)
  Finset.univ.filter (fun χ ↦ χ a = -1)

theorem charFinset1_def (a : G) :
    charFinset1 a =
      (let _ := Classical.decPred (fun χ : AddChar G ℂ ↦ χ a = -1)
       Finset.univ.filter (fun χ ↦ χ a = -1)) := by rfl

@[simp, grind =]
theorem mem_charFinset1_iff (a : G) (χ : AddChar G ℂ) :
    χ ∈ charFinset1 a ↔ χ a = -1 := by
  rw [charFinset1_def]
  exact @Finset.mem_filter _ _ (Classical.decPred _) _ _ |>.trans (by simp)

/-- The trivial character `0` always belongs to `charFinset0 a`. -/
theorem zero_mem_charFinset0 (a : G) : (0 : AddChar G ℂ) ∈ charFinset0 a := by
  simp

/-- `charFinset0 a` and `charFinset1 a` are always disjoint. -/
theorem disjoint_charFinset0_charFinset1 (a : G) :
    Disjoint (charFinset0 a) (charFinset1 a) := by
  rw [Finset.disjoint_left]
  intro χ h0 h1
  rw [mem_charFinset0_iff] at h0
  rw [mem_charFinset1_iff] at h1
  have h1neg : (1 : ℂ) = -1 := h0.symm.trans h1
  norm_num at h1neg

/-- When `2 • a = 0`, `AddChar G ℂ` is partitioned into `charFinset0 a` and `charFinset1 a`. -/
theorem charFinset0_union_charFinset1_of_two_nsmul [DecidableEq (AddChar G ℂ)] {a : G}
    (ha : 2 • a = 0) :
    charFinset0 a ∪ charFinset1 a = Finset.univ := by
  ext χ
  simp only [Finset.mem_union, mem_charFinset0_iff, mem_charFinset1_iff, Finset.mem_univ, iff_true]
  exact addChar_apply_eq_one_or_neg_one_of_two_nsmul ha χ

/-- When `addOrderOf a = 2`, both `charFinset0 a` and `charFinset1 a` have cardinality
`Fintype.card G / 2`, `2 ∣ Fintype.card G`, and `charFinset1 a` is nonempty. -/
theorem card_charFinset0_and_charFinset1_of_addOrderOf_eq_two {a : G} (ha : addOrderOf a = 2) :
    (charFinset0 a).card = Fintype.card G / 2 ∧
      (charFinset1 a).card = Fintype.card G / 2 ∧
      2 ∣ Fintype.card G ∧
      (charFinset1 a).Nonempty := by
  classical
  obtain ⟨hne, h2⟩ := addOrderOf_eq_two_iff.mp ha
  have hunion := charFinset0_union_charFinset1_of_two_nsmul h2
  have hdisj := disjoint_charFinset0_charFinset1 a
  have hcard_sum : (charFinset0 a).card + (charFinset1 a).card = Fintype.card G := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, AddChar.card_eq]
  have hsum_zero : ∑ χ : AddChar G ℂ, χ a = 0 := by
    rw [AddChar.sum_apply_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  have hsum_split : ∑ χ : AddChar G ℂ, χ a =
      ((charFinset0 a).card : ℂ) - ((charFinset1 a).card : ℂ) := by
    rw [← hunion, Finset.sum_union hdisj]
    have hs0 : ∑ χ ∈ charFinset0 a, χ a = ((charFinset0 a).card : ℂ) := by
      rw [Finset.sum_congr rfl fun χ hχ ↦ (mem_charFinset0_iff a χ).mp hχ]
      simp
    have hs1 : ∑ χ ∈ charFinset1 a, χ a = -((charFinset1 a).card : ℂ) := by
      rw [Finset.sum_congr rfl fun χ hχ ↦ (mem_charFinset1_iff a χ).mp hχ]
      simp
    rw [hs0, hs1, sub_eq_add_neg]
  have hcards_eq_c : ((charFinset0 a).card : ℂ) = ((charFinset1 a).card : ℂ) :=
    sub_eq_zero.mp (hsum_split.symm.trans hsum_zero)
  have hcards_eq : (charFinset0 a).card = (charFinset1 a).card := Nat.cast_injective hcards_eq_c
  have hcard_pos : 0 < (charFinset0 a).card := Finset.card_pos.mpr ⟨0, zero_mem_charFinset0 a⟩
  refine ⟨by omega, by omega, ⟨(charFinset0 a).card, by omega⟩,
    Finset.card_pos.mp (hcards_eq ▸ hcard_pos)⟩

/-- Effective degree `d = |addCayleyAdjSet S|` of the simple Cayley graph `SimpleGraph.addCayley S`.
When `S` is symmetric (`-S = S`) and loopless (`0 ∉ S`), `cayleyDeg S = |S|`. -/
noncomputable def cayleyDeg (S : Set G) : ℕ :=
  let _ := Classical.decPred (· ∈ SimpleGraph.addCayleyAdjSet S)
  (Finset.univ.filter (· ∈ SimpleGraph.addCayleyAdjSet S)).card

theorem cayleyDeg_def (S : Set G) :
    cayleyDeg S =
      (let _ := Classical.decPred (· ∈ SimpleGraph.addCayleyAdjSet S)
       (Finset.univ.filter (· ∈ SimpleGraph.addCayleyAdjSet S)).card) := by rfl

/-- At the trivial character `0`, `addCayleyAdjEig S 0 = cayleyDeg S`. -/
theorem addCayleyAdjEig_zero_eq_cayleyDeg (S : Set G) :
    SimpleGraph.addCayleyAdjEig S 0 = (cayleyDeg S : ℝ) := by
  let _ := Classical.decPred (· ∈ SimpleGraph.addCayleyAdjSet S)
  rw [SimpleGraph.addCayleyAdjEig_zero_char, cayleyDeg_def]

/-- For a symmetric, loopless finite connection set `T : Finset G`,
`cayleyDeg (T : Set G) = T.card`. -/
theorem cayleyDeg_finset {T : Finset G} (hSymm : ∀ s ∈ T, -s ∈ T) (h0 : (0 : G) ∉ T) :
    cayleyDeg (T : Set G) = T.card := by
  have hset_symm : -(T : Set G) = (T : Set G) := by
    ext s
    exact ⟨fun hs ↦ by simpa using hSymm (-s) (Set.mem_neg.mp hs),
      fun hs ↦ Set.mem_neg.mpr (hSymm s hs)⟩
  let _ := Classical.decPred (· ∈ SimpleGraph.addCayleyAdjSet (T : Set G))
  have hfilter : Finset.univ.filter (· ∈ SimpleGraph.addCayleyAdjSet (T : Set G)) = T := by
    ext s
    simp [SimpleGraph.addCayleyAdjSet_eq_of_neg_eq hset_symm (Finset.mem_coe.not.mpr h0)]
  change (Finset.univ.filter (· ∈ SimpleGraph.addCayleyAdjSet (T : Set G))).card = T.card
  rw [hfilter]

/-- Integer part `⌊addCayleyAdjEig S χ⌋` of the character eigenvalue of `SimpleGraph.addCayley S`;
coincides with the exact integer eigenvalue whenever `(addCayley S).IsIntegral` holds. -/
noncomputable def intCayleyEig (S : Set G) (χ : AddChar G ℂ) : ℤ :=
  ⌊SimpleGraph.addCayleyAdjEig S χ⌋

theorem intCayleyEig_def (S : Set G) (χ : AddChar G ℂ) :
    intCayleyEig S χ = ⌊SimpleGraph.addCayleyAdjEig S χ⌋ := by rfl

/-- If `SimpleGraph.addCayleyAdjEig S χ = (k : ℝ)` for `k : ℤ`, then `intCayleyEig S χ = k`. -/
theorem intCayleyEig_eq_of_coe_eq {S : Set G} {χ : AddChar G ℂ} {k : ℤ}
    (hk : (k : ℝ) = SimpleGraph.addCayleyAdjEig S χ) :
    intCayleyEig S χ = k := by
  rw [intCayleyEig_def, ← hk, Int.floor_intCast]

/-- On an integral Cayley graph `SimpleGraph.addCayley S`,
`(intCayleyEig S χ : ℝ) = SimpleGraph.addCayleyAdjEig S χ` for every character `χ`. -/
theorem coe_intCayleyEig [DecidableEq G] {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj]
    (hInt : (SimpleGraph.addCayley S).IsIntegral) (χ : AddChar G ℂ) :
    (intCayleyEig S χ : ℝ) = SimpleGraph.addCayleyAdjEig S χ := by
  obtain ⟨k, hk⟩ := (SimpleGraph.isIntegral_addCayley_iff S).mp hInt χ
  rw [intCayleyEig_eq_of_coe_eq hk, hk]

/-- At the trivial character `0`, `intCayleyEig S 0 = cayleyDeg S`. -/
@[simp]
theorem intCayleyEig_zero (S : Set G) :
    intCayleyEig S 0 = (cayleyDeg S : ℤ) := by
  rw [intCayleyEig_def, addCayleyAdjEig_zero_eq_cayleyDeg]
  exact_mod_cast Int.floor_natCast (cayleyDeg S)

/-- The spectral GCD invariant `M₀ = gcd { |d - λ_χ| : χ ∈ G₀(a) }` on `charFinset0 a`. -/
noncomputable def spectralGcd0 (S : Set G) (a : G) : ℕ :=
  (charFinset0 a).gcd fun χ ↦ ((cayleyDeg S : ℤ) - intCayleyEig S χ).natAbs

theorem spectralGcd0_def (S : Set G) (a : G) :
    spectralGcd0 S a =
      (charFinset0 a).gcd fun χ ↦ ((cayleyDeg S : ℤ) - intCayleyEig S χ).natAbs := by rfl

/-- The basepoint-free spectral GCD invariant
`M₁ = gcd { |λ_{χ₁} - λ_{χ₂}| : χ₁, χ₂ ∈ G₁(a) }` on `charFinset1 a`. -/
noncomputable def spectralGcd1 (S : Set G) (a : G) : ℕ :=
  (charFinset1 a ×ˢ charFinset1 a).gcd fun p ↦ (intCayleyEig S p.1 - intCayleyEig S p.2).natAbs

theorem spectralGcd1_def (S : Set G) (a : G) :
    spectralGcd1 S a =
      (charFinset1 a ×ˢ charFinset1 a).gcd fun p ↦
        (intCayleyEig S p.1 - intCayleyEig S p.2).natAbs := by rfl

/-- Basepoint independence of `spectralGcd1`: for any fixed character `χ₁ ∈ charFinset1 a`,
`spectralGcd1 S a` equals `gcd { |λ_{χ₁} - λ_χ| : χ ∈ G₁(a) }`. -/
theorem spectralGcd1_eq_gcd_of_mem (S : Set G) {a : G} {χ₁ : AddChar G ℂ}
    (hχ₁ : χ₁ ∈ charFinset1 a) :
    spectralGcd1 S a =
      (charFinset1 a).gcd fun χ ↦ (intCayleyEig S χ₁ - intCayleyEig S χ).natAbs := by
  rw [spectralGcd1_def]
  apply Nat.dvd_antisymm
  · refine Finset.dvd_gcd fun χ hχ ↦ ?_
    have hmem : (χ₁, χ) ∈ charFinset1 a ×ˢ charFinset1 a := Finset.mem_product.mpr ⟨hχ₁, hχ⟩
    exact Finset.gcd_dvd (f := fun p : AddChar G ℂ × AddChar G ℂ ↦
      (intCayleyEig S p.1 - intCayleyEig S p.2).natAbs) hmem
  · refine Finset.dvd_gcd fun p hp ↦ ?_
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    set g := (charFinset1 a).gcd fun χ ↦ (intCayleyEig S χ₁ - intCayleyEig S χ).natAbs
    have hd1 : (g : ℤ) ∣ intCayleyEig S χ₁ - intCayleyEig S p.1 :=
      Int.natCast_dvd.mpr (Finset.gcd_dvd hp1)
    have hd2 : (g : ℤ) ∣ intCayleyEig S χ₁ - intCayleyEig S p.2 :=
      Int.natCast_dvd.mpr (Finset.gcd_dvd hp2)
    have hdiff : intCayleyEig S p.1 - intCayleyEig S p.2 =
        (intCayleyEig S χ₁ - intCayleyEig S p.2) - (intCayleyEig S χ₁ - intCayleyEig S p.1) := by
      ring
    exact Int.natCast_dvd.mp (hdiff ▸ dvd_sub hd2 hd1)

/-- The combined spectral GCD invariant `M = gcd(M₀, M₁)` associated to `S` and `a : G`. -/
noncomputable def spectralGcd (S : Set G) (a : G) : ℕ :=
  Nat.gcd (spectralGcd0 S a) (spectralGcd1 S a)

theorem spectralGcd_def (S : Set G) (a : G) :
    spectralGcd S a = Nat.gcd (spectralGcd0 S a) (spectralGcd1 S a) := by rfl

/-- `(spectralGcd S a : ℤ)` divides `(cayleyDeg S : ℤ) - intCayleyEig S χ` for every
`χ ∈ charFinset0 a`. -/
theorem spectralGcd_dvd_deg_sub_eig {S : Set G} {a : G} {χ : AddChar G ℂ}
    (hχ : χ ∈ charFinset0 a) :
    (spectralGcd S a : ℤ) ∣ (cayleyDeg S : ℤ) - intCayleyEig S χ := by
  refine dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) ?_
  rw [spectralGcd0_def]
  exact Int.natCast_dvd.mpr (Finset.gcd_dvd hχ)

/-- `(spectralGcd S a : ℤ)` divides `intCayleyEig S χ₁ - intCayleyEig S χ₂` for all
`χ₁, χ₂ ∈ charFinset1 a`. -/
theorem spectralGcd_dvd_eig_sub_eig {S : Set G} {a : G} {χ₁ χ₂ : AddChar G ℂ}
    (h₁ : χ₁ ∈ charFinset1 a) (h₂ : χ₂ ∈ charFinset1 a) :
    (spectralGcd S a : ℤ) ∣ intCayleyEig S χ₁ - intCayleyEig S χ₂ := by
  refine dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) ?_
  rw [spectralGcd1_def]
  have hmem : (χ₁, χ₂) ∈ charFinset1 a ×ˢ charFinset1 a := Finset.mem_product.mpr ⟨h₁, h₂⟩
  exact Int.natCast_dvd.mpr (Finset.gcd_dvd
    (f := fun p : AddChar G ℂ × AddChar G ℂ ↦
      (intCayleyEig S p.1 - intCayleyEig S p.2).natAbs) hmem)

end CharacterPartitionAndSpectralGcd

/-! ### 4. Bent, Class, and Plateaued Functions over Finite Abelian Groups -/

section ClassFunctionDefs

variable {G : Type*} [AddCommGroup G]

/-- A function `f : G → ℂ` is a **class function** over an abelian group `G` of exponent `e` if
`f` is integer-valued (`∀ x, f x ∈ range (ℤ → ℂ)`) and `f (ℓ • x) = f x` for every natural number
`ℓ` coprime to `AddMonoid.exponent G` and every `x : G`. -/
def IsClassFunctionOver (f : G → ℂ) : Prop :=
  (∀ x : G, f x ∈ (Int.castRingHom ℂ).range) ∧
    ∀ ℓ : ℕ, ℓ.Coprime (AddMonoid.exponent G) → ∀ x : G, f (ℓ • x) = f x

theorem isClassFunctionOver_def (f : G → ℂ) :
    IsClassFunctionOver f ↔
      (∀ x : G, f x ∈ (Int.castRingHom ℂ).range) ∧
        ∀ ℓ : ℕ, ℓ.Coprime (AddMonoid.exponent G) → ∀ x : G, f (ℓ • x) = f x := by rfl

@[simp, grind =]
theorem isClassFunctionOver_iff (f : G → ℂ) :
    IsClassFunctionOver f ↔
      (∀ x : G, f x ∈ (Int.castRingHom ℂ).range) ∧
        ∀ ℓ : ℕ, ℓ.Coprime (AddMonoid.exponent G) → ∀ x : G, f (ℓ • x) = f x := by rfl

/-- Equivalence of `IsClassFunctionOver f` on a finite abelian group `G` with invariance under
units `(ZMod e)ˣ` where `e = AddMonoid.exponent G`. -/
theorem isClassFunctionOver_iff_units [Finite G] (f : G → ℂ) :
    IsClassFunctionOver f ↔
      (∀ x : G, f x ∈ (Int.castRingHom ℂ).range) ∧
        ∀ u : (ZMod (AddMonoid.exponent G))ˣ, ∀ x : G,
          f ((u : ZMod (AddMonoid.exponent G)).val • x) = f x := by
  cases nonempty_fintype G
  have hexp_pos : 0 < AddMonoid.exponent G :=
    AddMonoid.exponent_pos_of_exists (Fintype.card G) Fintype.card_pos fun g ↦
      card_nsmul_eq_zero
  let _ : NeZero (AddMonoid.exponent G) := ⟨hexp_pos.ne'⟩
  rw [isClassFunctionOver_def]
  refine and_congr_right fun _ ↦ ⟨fun h u x ↦ ?_, fun h ℓ hcop x ↦ ?_⟩
  · exact h (u : ZMod (AddMonoid.exponent G)).val (ZMod.val_coe_unit_coprime u) x
  · let u : (ZMod (AddMonoid.exponent G))ˣ := ZMod.unitOfCoprime ℓ hcop
    have hu : (u : ZMod (AddMonoid.exponent G)).val = ℓ % AddMonoid.exponent G := by
      change (ℓ : ZMod (AddMonoid.exponent G)).val = ℓ % AddMonoid.exponent G
      exact ZMod.val_natCast (n := AddMonoid.exponent G) ℓ
    have hsmul : (ℓ % AddMonoid.exponent G) • x = ℓ • x := by
      have hdiv := Nat.div_add_mod ℓ (AddMonoid.exponent G)
      conv_rhs =>
        rw [← hdiv, add_nsmul, mul_comm, mul_nsmul, AddMonoid.exponent_nsmul_eq_zero, zero_add]
    rw [← hsmul, ← hu]
    exact h u x

end ClassFunctionDefs

section AbelianPlateauedDefs

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A complex-valued function `f : G → ℂ` on a finite abelian group `G` is **bent** if
`‖AddChar.dft f χ‖ = √|G|` for every character `χ : AddChar G ℂ`. -/
def IsAbelianBent (f : G → ℂ) : Prop :=
  ∀ χ : AddChar G ℂ, ‖AddChar.dft f χ‖ = Real.sqrt (Fintype.card G)

theorem isAbelianBent_def (f : G → ℂ) :
    IsAbelianBent f ↔ ∀ χ : AddChar G ℂ, ‖AddChar.dft f χ‖ = Real.sqrt (Fintype.card G) := by rfl

@[simp, grind =]
theorem isAbelianBent_iff (f : G → ℂ) :
    IsAbelianBent f ↔ ∀ χ : AddChar G ℂ, ‖AddChar.dft f χ‖ = Real.sqrt (Fintype.card G) := by rfl

/-- Auxiliary congruence predicate: every Fourier value `AddChar.dft f χ` equals `(k : ℂ)` modulo
`(p ^ r : ℂ)` for some fixed `k : ℕ`. -/
def IsPlateauedMod (p r : ℕ) (f : G → ℂ) : Prop :=
  ∃ k : ℕ, ∀ χ : AddChar G ℂ, ∃ m : ℤ, AddChar.dft f χ = (k : ℂ) + ((p : ℂ) ^ r) * (m : ℂ)

theorem isPlateauedMod_def (p r : ℕ) (f : G → ℂ) :
    IsPlateauedMod p r f ↔
      ∃ k : ℕ, ∀ χ : AddChar G ℂ, ∃ m : ℤ,
        AddChar.dft f χ = (k : ℂ) + ((p : ℂ) ^ r) * (m : ℂ) := by rfl

/-- A class function `f : G → ℂ` over a finite abelian group `G` is **`p ^ r`-plateaued** (for a
prime `p` and `r : ℕ`) if `IsPlateauedMod p r f` holds and `r` is the greatest non-negative integer
with that congruence property (`¬ IsPlateauedMod p (r + 1) f`). -/
def IsPlateauedOver (p r : ℕ) (f : G → ℂ) : Prop :=
  p.Prime ∧ IsClassFunctionOver f ∧ IsPlateauedMod p r f ∧ ¬ IsPlateauedMod p (r + 1) f

theorem isPlateauedOver_def (p r : ℕ) (f : G → ℂ) :
    IsPlateauedOver p r f ↔
      p.Prime ∧ IsClassFunctionOver f ∧ IsPlateauedMod p r f ∧ ¬ IsPlateauedMod p (r + 1) f := by
  rfl

@[simp, grind =]
theorem isPlateauedOver_iff (p r : ℕ) (f : G → ℂ) :
    IsPlateauedOver p r f ↔
      p.Prime ∧ IsClassFunctionOver f ∧ IsPlateauedMod p r f ∧ ¬ IsPlateauedMod p (r + 1) f := by
  rfl

end AbelianPlateauedDefs

/-! ### 5. Boolean, Bent, and Semi-Bent Functions on Finite Fields and `(Fin n → ZMod 2)` -/

section BooleanAndBentDefs

attribute [local instance] ZMod.algebra

/-- The support `{x | f x = 1}` of a `ZMod 2`-valued Boolean function on an arbitrary domain `α`. -/
def boolSupportSet {α : Type*} (f : α → ZMod 2) : Set α :=
  {x : α | f x = 1}

theorem boolSupportSet_def {α : Type*} (f : α → ZMod 2) :
    boolSupportSet f = {x : α | f x = 1} := by rfl

@[simp, grind =]
theorem mem_boolSupportSet_iff {α : Type*} (f : α → ZMod 2) (x : α) :
    x ∈ boolSupportSet f ↔ f x = 1 := by rfl

/-- Finite-set support `{x | f x = 1}` of a `ZMod 2`-valued Boolean function on a finite type `α`.
-/
def boolSupportFinset {α : Type*} [Fintype α] (f : α → ZMod 2) : Finset α :=
  Finset.univ.filter fun x ↦ f x = 1

theorem boolSupportFinset_def {α : Type*} [Fintype α] (f : α → ZMod 2) :
    boolSupportFinset f = Finset.univ.filter fun x ↦ f x = 1 := by rfl

@[simp, grind =]
theorem mem_boolSupportFinset_iff {α : Type*} [Fintype α] (f : α → ZMod 2) (x : α) :
    x ∈ boolSupportFinset f ↔ f x = 1 := by
  simp [boolSupportFinset_def]

@[simp]
theorem coe_boolSupportFinset {α : Type*} [Fintype α] (f : α → ZMod 2) :
    (boolSupportFinset f : Set α) = boolSupportSet f := by
  ext x
  simp

/-- Bijection `(α → ZMod 2) ≃ Set α` identifying every `ZMod 2`-valued Boolean function with its
support `boolSupportSet f = {x | f x = 1}`. -/
noncomputable def boolSupportEquiv (α : Type*) : (α → ZMod 2) ≃ Set α where
  toFun := boolSupportSet
  invFun S x := S.indicator (fun _ ↦ 1) x
  left_inv f := funext fun x ↦ by
    dsimp
    by_cases hx : f x = 1
    · rw [Set.indicator_of_mem ((mem_boolSupportSet_iff f x).mpr hx), hx]
    · rw [Set.indicator_of_notMem (mt (mem_boolSupportSet_iff f x).mp hx),
        (by decide : ∀ v : ZMod 2, v ≠ 1 → v = 0) (f x) hx]
  right_inv S := Set.ext fun x ↦ by
    by_cases hx : x ∈ S <;> simp [mem_boolSupportSet_iff, hx]

/-- Application of `boolSupportEquiv` equals `boolSupportSet`. -/
@[simp, grind =]
theorem boolSupportEquiv_apply {α : Type*} (f : α → ZMod 2) :
    boolSupportEquiv α f = boolSupportSet f := by rfl

/-- Integer-valued Walsh-Hadamard transform of a Boolean function `f : Fq → ZMod 2` on a finite
field `Fq` of characteristic `2`:
`Ŵ_f(a) = ∑ x : Fq, (-1) ^ (f(x) + Tr_{Fq/𝔽₂}(a x)).val`. -/
noncomputable def fieldWalshTransform {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2]
    (f : Fq → ZMod 2) (a : Fq) : ℤ :=
  ∑ x : Fq, (-1 : ℤ) ^ (f x + Algebra.trace (ZMod 2) Fq (a * x)).val

theorem fieldWalshTransform_def {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2]
    (f : Fq → ZMod 2) :
    fieldWalshTransform f =
      fun a : Fq ↦ ∑ x : Fq, (-1 : ℤ) ^ (f x + Algebra.trace (ZMod 2) Fq (a * x)).val := by rfl

@[simp, grind =]
theorem fieldWalshTransform_apply {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2]
    (f : Fq → ZMod 2) (a : Fq) :
    fieldWalshTransform f a =
      ∑ x : Fq, (-1 : ℤ) ^ (f x + Algebra.trace (ZMod 2) Fq (a * x)).val := by rfl

/-- Integer-valued Walsh-Hadamard transform of an `n`-variable Boolean function
`f : (Fin n → ZMod 2) → ZMod 2`:
`Ŵ_f(a) = ∑ x : Fin n → ZMod 2, (-1) ^ (f(x) + a · x).val`. -/
def vecWalshTransform {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (a : Fin n → ZMod 2) : ℤ :=
  ∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (f x + dotProduct a x).val

theorem vecWalshTransform_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    vecWalshTransform f =
      fun a : Fin n → ZMod 2 ↦ ∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (f x + dotProduct a x).val := by
  rfl

@[simp, grind =]
theorem vecWalshTransform_apply {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (a : Fin n → ZMod 2) :
    vecWalshTransform f a =
      ∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (f x + dotProduct a x).val := by rfl

/-- An `n`-variable Boolean function `f : (Fin n → ZMod 2) → ZMod 2` is **`r`-plateaued**
(`r : ℕ`, with `Even (n + r)`) if every Walsh coefficient `vecWalshTransform f a` belongs to
`{0, 2 ^ ((n + r) / 2), -(2 ^ ((n + r) / 2))}`. -/
def IsRPlateauedVecBool {n : ℕ} (r : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  Even (n + r) ∧ ∀ a : Fin n → ZMod 2,
    vecWalshTransform f a = 0 ∨
      vecWalshTransform f a = (2 : ℤ) ^ ((n + r) / 2) ∨
      vecWalshTransform f a = -((2 : ℤ) ^ ((n + r) / 2))

theorem isRPlateauedVecBool_def {n : ℕ} (r : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) :
    IsRPlateauedVecBool r f ↔
      Even (n + r) ∧ ∀ a : Fin n → ZMod 2,
        vecWalshTransform f a = 0 ∨
          vecWalshTransform f a = (2 : ℤ) ^ ((n + r) / 2) ∨
          vecWalshTransform f a = -((2 : ℤ) ^ ((n + r) / 2)) := by rfl

/-- A Boolean function `f : Fq → ZMod 2` on a finite field `Fq` of characteristic `2` and even
dimension `2 * k` (`k ≥ 1`) over `ZMod 2` is **bent** if `fieldWalshTransform f a ∈ {± 2 ^ k}` for
every `a : Fq`. -/
def IsBentFieldBool {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2] (k : ℕ)
    (f : Fq → ZMod 2) : Prop :=
  1 ≤ k ∧ Module.finrank (ZMod 2) Fq = 2 * k ∧
    ∀ a : Fq, fieldWalshTransform f a = (2 : ℤ) ^ k ∨ fieldWalshTransform f a = -((2 : ℤ) ^ k)

theorem isBentFieldBool_def {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2] (k : ℕ)
    (f : Fq → ZMod 2) :
    IsBentFieldBool k f ↔
      1 ≤ k ∧ Module.finrank (ZMod 2) Fq = 2 * k ∧
        ∀ a : Fq, fieldWalshTransform f a = (2 : ℤ) ^ k ∨
          fieldWalshTransform f a = -((2 : ℤ) ^ k) := by rfl

/-- A Boolean function `f : Fq → ZMod 2` on a finite field `Fq` of characteristic `2` and even
dimension `2 * k` (`k ≥ 1`) over `ZMod 2` is **semi-bent** (`2`-plateaued) if
`fieldWalshTransform f a ∈ {0, ± 2 ^ (k + 1)}` for every `a : Fq`. -/
def IsSemiBentFieldBool {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2] (k : ℕ)
    (f : Fq → ZMod 2) : Prop :=
  1 ≤ k ∧ Module.finrank (ZMod 2) Fq = 2 * k ∧
    ∀ a : Fq, fieldWalshTransform f a = 0 ∨
      fieldWalshTransform f a = (2 : ℤ) ^ (k + 1) ∨
      fieldWalshTransform f a = -((2 : ℤ) ^ (k + 1))

theorem isSemiBentFieldBool_def {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2] (k : ℕ)
    (f : Fq → ZMod 2) :
    IsSemiBentFieldBool k f ↔
      1 ≤ k ∧ Module.finrank (ZMod 2) Fq = 2 * k ∧
        ∀ a : Fq, fieldWalshTransform f a = 0 ∨
          fieldWalshTransform f a = (2 : ℤ) ^ (k + 1) ∨
          fieldWalshTransform f a = -((2 : ℤ) ^ (k + 1)) := by rfl

/-- Dual Boolean function `f̃ : Fq → ZMod 2` of `f : Fq → ZMod 2` at half-dimension `k`, taking
value `1` when `fieldWalshTransform f x = -(2 ^ k)` and `0` otherwise (so
`fieldWalshTransform f x = 2 ^ k * (-1) ^ (bentDualField k f x).val` whenever `f` is bent). -/
noncomputable def bentDualField {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2] (k : ℕ)
    (f : Fq → ZMod 2) (x : Fq) : ZMod 2 :=
  if fieldWalshTransform f x = -((2 : ℤ) ^ k) then 1 else 0

theorem bentDualField_def {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2] (k : ℕ)
    (f : Fq → ZMod 2) :
    bentDualField k f =
      fun x : Fq ↦ if fieldWalshTransform f x = -((2 : ℤ) ^ k) then 1 else 0 := by rfl

@[simp, grind =]
theorem bentDualField_apply {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2] (k : ℕ)
    (f : Fq → ZMod 2) (x : Fq) :
    bentDualField k f x = if fieldWalshTransform f x = -((2 : ℤ) ^ k) then 1 else 0 := by rfl

/-- A Boolean function `f : (Fin (2 * k) → ZMod 2) → ZMod 2` is **bent** (`k ≥ 1`) if
`vecWalshTransform f a ∈ {± 2 ^ k}` for every `a : Fin (2 * k) → ZMod 2`. -/
def IsBentVecBool {k : ℕ} (f : (Fin (2 * k) → ZMod 2) → ZMod 2) : Prop :=
  1 ≤ k ∧ ∀ a : Fin (2 * k) → ZMod 2,
    vecWalshTransform f a = (2 : ℤ) ^ k ∨ vecWalshTransform f a = -((2 : ℤ) ^ k)

theorem isBentVecBool_def {k : ℕ} (f : (Fin (2 * k) → ZMod 2) → ZMod 2) :
    IsBentVecBool f ↔
      1 ≤ k ∧ ∀ a : Fin (2 * k) → ZMod 2,
        vecWalshTransform f a = (2 : ℤ) ^ k ∨ vecWalshTransform f a = -((2 : ℤ) ^ k) := by rfl

@[simp, grind =]
theorem isBentVecBool_iff {k : ℕ} (f : (Fin (2 * k) → ZMod 2) → ZMod 2) :
    IsBentVecBool f ↔
      1 ≤ k ∧ ∀ a : Fin (2 * k) → ZMod 2,
        vecWalshTransform f a = (2 : ℤ) ^ k ∨ vecWalshTransform f a = -((2 : ℤ) ^ k) := by rfl

/-- A Boolean function `f : (Fin (2 * k) → ZMod 2) → ZMod 2` is **semi-bent** (`k ≥ 1`) if
`vecWalshTransform f a ∈ {0, ± 2 ^ (k + 1)}` for every `a : Fin (2 * k) → ZMod 2`. -/
def IsSemiBentVecBool {k : ℕ} (f : (Fin (2 * k) → ZMod 2) → ZMod 2) : Prop :=
  1 ≤ k ∧ ∀ a : Fin (2 * k) → ZMod 2,
    vecWalshTransform f a = 0 ∨
      vecWalshTransform f a = (2 : ℤ) ^ (k + 1) ∨
      vecWalshTransform f a = -((2 : ℤ) ^ (k + 1))

theorem isSemiBentVecBool_def {k : ℕ} (f : (Fin (2 * k) → ZMod 2) → ZMod 2) :
    IsSemiBentVecBool f ↔
      1 ≤ k ∧ ∀ a : Fin (2 * k) → ZMod 2,
        vecWalshTransform f a = 0 ∨
          vecWalshTransform f a = (2 : ℤ) ^ (k + 1) ∨
          vecWalshTransform f a = -((2 : ℤ) ^ (k + 1)) := by rfl

@[simp, grind =]
theorem isSemiBentVecBool_iff {k : ℕ} (f : (Fin (2 * k) → ZMod 2) → ZMod 2) :
    IsSemiBentVecBool f ↔
      1 ≤ k ∧ ∀ a : Fin (2 * k) → ZMod 2,
        vecWalshTransform f a = 0 ∨
          vecWalshTransform f a = (2 : ℤ) ^ (k + 1) ∨
          vecWalshTransform f a = -((2 : ℤ) ^ (k + 1)) := by rfl

/-- Coordinate dual Boolean function `f̃ : (Fin (2 * k) → ZMod 2) → ZMod 2` of `f`, satisfying
`vecWalshTransform f x = 2 ^ k * (-1) ^ (bentDualVec f x).val` whenever `f` is bent. -/
def bentDualVec {k : ℕ} (f : (Fin (2 * k) → ZMod 2) → ZMod 2) (x : Fin (2 * k) → ZMod 2) :
    ZMod 2 :=
  if vecWalshTransform f x = -((2 : ℤ) ^ k) then 1 else 0

theorem bentDualVec_def {k : ℕ} (f : (Fin (2 * k) → ZMod 2) → ZMod 2) :
    bentDualVec f = fun x ↦ if vecWalshTransform f x = -((2 : ℤ) ^ k) then 1 else 0 := by rfl

@[simp, grind =]
theorem bentDualVec_apply {k : ℕ} (f : (Fin (2 * k) → ZMod 2) → ZMod 2)
    (x : Fin (2 * k) → ZMod 2) :
    bentDualVec f x = if vecWalshTransform f x = -((2 : ℤ) ^ k) then 1 else 0 := by rfl

end BooleanAndBentDefs

end Papers.arxiv_2208_05107
