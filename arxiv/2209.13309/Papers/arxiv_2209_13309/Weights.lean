module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. G. Styrt, "Elements of a Lie algebra
   acting nilpotently in all its representations", arXiv:2209.13309,
   https://arxiv.org/abs/2209.13309. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.LieTheorem
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.Solvable
public import TauCeti.Algebra.Lie.Basic

/-!
# Weight subspaces, Lie's theorem, and irreducible action of the radical

This module formalizes the weight-subspace definitions, Theorem 3, and Corollaries 1–3 from §2 of
O. G. Styrt, *"Elements of a Lie algebra acting nilpotently in all its representations"*
(`arXiv:2209.13309`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_13309.weightSubspace`: the weight subspace `V_ξ(a)` of a subspace `a ≤ g`
  for a linear functional `ξ : Module.Dual k a`.
* `Papers.arxiv_2209_13309.weightSet`: the set `P_a` of weights `ξ : Module.Dual k a` with
  `V_ξ(a) ≠ ⊥`.
* `Papers.arxiv_2209_13309.weightSet_top_nonempty_of_isSolvable`: for a solvable Lie algebra
  over an algebraically closed field of characteristic zero, every nonzero finite-dimensional
  representation has a nonempty weight set (`P_g ≠ ∅`).
* `Papers.arxiv_2209_13309.apply_lie_eq_zero_of_mem_weightSet`: for an ideal `a` of `g` and
  `ξ ∈ P_a`, every bracket `[b, x]` (`b ∈ g`, `x ∈ a`) lies in `ker ξ`.
* `Papers.arxiv_2209_13309.lie_mem_weightSubspace`: for an ideal `a` of `g`, `V_ξ(a)` is
  `g`-invariant.
* `Papers.arxiv_2209_13309.exists_toEnd_eq_smul_id_of_mem_radical`: on a finite-dimensional
  irreducible representation over an algebraically closed field of characteristic zero, the radical
  acts by scalar multiples of the identity.
* `Papers.arxiv_2209_13309.toEnd_eq_zero_of_mem_radical_inf_derivedSeries`: on a
  finite-dimensional irreducible representation over an algebraically closed field of characteristic
  zero, `(rad g) ⊓ [g, g]` acts by zero.

## Source correspondence

* Section 2, definitions of `V_ξ(a)` and `P_a` (lines 669–672): `weightSubspace`, `weightSet`.
* Section 2, Theorem 3:
  - item (i): `weightSet_top_nonempty_of_isSolvable`;
  - item (ii): `apply_lie_eq_zero_of_mem_weightSet`, `lieIdeal_bracket_le_ker_of_mem_weightSet`.
* Section 2, Corollary 1: `lie_mem_weightSubspace`, `weightLieSubmodule`.
* Section 2, Corollary 2 (unlabelled): `exists_toEnd_eq_smul_id_of_mem_radical`.
* Section 2, Corollary 3: `toEnd_eq_zero_of_mem_radical_inf_derivedSeries`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_13309

open LieModule Module

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Weight subspaces and sets of weights -/

section WeightDefs

variable (k : Type*) [Field k] (g : Type*) [LieRing g] [LieAlgebra k g]
variable (V : Type*) [AddCommGroup V] [Module k V] [LieRingModule g V] [LieModule k g V]

/-- Weight subspace `V_ξ(a)` of a `g`-module `V` relative to a subspace `a ≤ g` and a linear
functional `ξ : Module.Dual k a`. -/
def weightSubspace (a : Submodule k g) (ξ : Module.Dual k a) : Submodule k V where
  carrier := {v : V | ∀ x : a, ⁅(x : g), v⁆ = ξ x • v}
  zero_mem' x := by simp
  add_mem' {u v} hu hv x := by rw [lie_add, hu x, hv x, smul_add]
  smul_mem' c {v} hv x := by rw [lie_smul, hv x, smul_comm]

/-- Set of `a`-weights `P_a` on a `g`-module `V`: linear functionals `ξ : Module.Dual k a` for
which `weightSubspace k g V a ξ ≠ ⊥`. -/
def weightSet (a : Submodule k g) : Set (Module.Dual k a) :=
  {ξ : Module.Dual k a | weightSubspace k g V a ξ ≠ ⊥}

variable {k g V}

@[simp, grind =]
theorem mem_weightSubspace {a : Submodule k g} {ξ : Module.Dual k a} {v : V} :
    v ∈ weightSubspace k g V a ξ ↔ ∀ x : a, ⁅(x : g), v⁆ = ξ x • v :=
  Iff.rfl

@[simp, grind =]
theorem mem_weightSet {a : Submodule k g} {ξ : Module.Dual k a} :
    ξ ∈ weightSet k g V a ↔ weightSubspace k g V a ξ ≠ ⊥ :=
  Iff.rfl

/-- For a Lie subalgebra `a ≤ g`, `weightSubspace` coincides as a `k`-submodule with Mathlib's
`LieModule.weightSpace` for `a` acting on `V`. -/
@[simp]
theorem weightSubspace_coe_lieSubalgebra (a : LieSubalgebra k g) (ξ : Module.Dual k a) :
    weightSubspace k g V a.toSubmodule ξ =
      (LieModule.weightSpace (L := a) V (ξ : a → k)).toSubmodule := by
  ext v
  simp only [mem_weightSubspace, LieSubmodule.mem_toSubmodule, LieModule.mem_weightSpace]
  rfl

/-- For a Lie subalgebra `a ≤ g`, `ξ` lies in `weightSet` iff `LieModule.weightSpace V ξ` is
nontrivial. -/
@[simp]
theorem mem_weightSet_lieSubalgebra_iff (a : LieSubalgebra k g) (ξ : Module.Dual k a) :
    ξ ∈ weightSet k g V a.toSubmodule ↔ Nontrivial (LieModule.weightSpace (L := a) V ξ) := by
  rw [mem_weightSet, LieSubmodule.nontrivial_iff_ne_bot k a V, ne_eq, ne_eq,
    ← LieSubmodule.toSubmodule_inj, LieSubmodule.bot_toSubmodule,
    ← weightSubspace_coe_lieSubalgebra]

/-- An ideal weight space for `a : LieIdeal k g` coincides with `weightSubspace k g V a`. -/
@[simp]
theorem weightSubspace_coe_lieIdeal (a : LieIdeal k g) (ξ : Module.Dual k a) :
    weightSubspace k g V a.toSubmodule ξ =
      (LieModule.weightSpace (L := a) V (ξ : a → k)).toSubmodule :=
  weightSubspace_coe_lieSubalgebra a.toLieSubalgebra ξ

end WeightDefs

/-! ### Theorem 3: Lie's theorem and vanishing of weights on `[g, a]` -/

section Theorem3

variable {k : Type*} [Field k] [CharZero k]
variable {g : Type*} [LieRing g] [LieAlgebra k g]
variable {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule g V] [LieModule k g V]

/-- For a solvable Lie algebra `g` over an algebraically closed field of characteristic zero and
any nontrivial finite-dimensional `g`-module `V`, the set of `g`-weights on `V` is nonempty. -/
theorem weightSet_top_nonempty_of_isSolvable [IsAlgClosed k] [LieAlgebra.IsSolvable g]
    [FiniteDimensional k V] [Nontrivial V] :
    (weightSet k g V (⊤ : LieSubalgebra k g).toSubmodule).Nonempty := by
  obtain ⟨ξ, hξ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable k g V
  refine ⟨ξ.comp (LieSubalgebra.topEquiv (R := k) (L := g)).toLinearMap, ?_⟩
  rw [mem_weightSet_lieSubalgebra_iff]
  have hneq : LieModule.weightSpace (L := (⊤ : LieSubalgebra k g)) V
      (ξ.comp (LieSubalgebra.topEquiv (R := k) (L := g)).toLinearMap) =
      (LieModule.weightSpace (L := g) V ξ).restr (⊤ : LieSubalgebra k g) := by
    ext v
    simp [LieModule.mem_weightSpace, LieSubalgebra.topEquiv]
  rw [hneq]
  obtain ⟨w, hw⟩ := exists_ne (0 : LieModule.weightSpace (L := g) V ξ)
  exact nontrivial_of_ne ⟨w.1, w.2⟩ 0 fun h => hw (Subtype.ext (congrArg Subtype.val h))

/-- Over a field of characteristic zero, for any finite-dimensional `g`-module `V`, any Lie ideal
`a` of `g`, any `a`-weight `ξ ∈ weightSet k g V a.toSubmodule`, any `b : g`, and any `x : a`, we
have `ξ ⟨⁅b, x⁆, _⟩ = 0`. -/
theorem apply_lie_eq_zero_of_mem_weightSet [FiniteDimensional k V]
    (a : LieIdeal k g) {ξ : Module.Dual k a} (hξ : ξ ∈ weightSet k g V a.toSubmodule)
    (b : g) (x : a) :
    ξ ⟨⁅b, (x : g)⁆, a.lie_mem x.2⟩ = 0 := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hξ
  have hv' : v ∈ LieModule.weightSpaceOfIsLieTower (L := g) k V (ξ : a → k) := by
    change v ∈ (LieModule.weightSpace (L := a) V (ξ : a → k)).toSubmodule
    rwa [← weightSubspace_coe_lieIdeal]
  have hbv : ⁅b, v⁆ ∈ LieModule.weightSpaceOfIsLieTower (L := g) k V (ξ : a → k) :=
    (LieModule.weightSpaceOfIsLieTower (L := g) k V (ξ : a → k)).lie_mem hv'
  have h1 : ⁅(x : g), ⁅b, v⁆⁆ = ξ x • ⁅b, v⁆ := by
    change ⁅b, v⁆ ∈ (LieModule.weightSpace (L := a) V (ξ : a → k)).toSubmodule at hbv
    rw [← weightSubspace_coe_lieIdeal, mem_weightSubspace] at hbv
    exact hbv x
  have h2 : ⁅(x : g), ⁅b, v⁆⁆ =
      -ξ ⟨⁅b, (x : g)⁆, a.lie_mem x.2⟩ • v + ξ x • ⁅b, v⁆ := by
    have hjac : ⁅(x : g), ⁅b, v⁆⁆ = ⁅⁅(x : g), b⁆, v⁆ + ⁅b, ⁅(x : g), v⁆⁆ :=
      leibniz_lie _ _ _
    have hskew : ⁅⁅(x : g), b⁆, v⁆ = -ξ ⟨⁅b, (x : g)⁆, a.lie_mem x.2⟩ • v := by
      rw [← lie_skew (x : g) b, neg_lie, neg_smul]
      congr 1
      exact mem_weightSubspace.mp hv ⟨⁅b, (x : g)⁆, a.lie_mem x.2⟩
    have hxv : ⁅b, ⁅(x : g), v⁆⁆ = ξ x • ⁅b, v⁆ := by
      rw [mem_weightSubspace.mp hv x, lie_smul]
    rw [hjac, hskew, hxv]
  have hsmul : ξ ⟨⁅b, (x : g)⁆, a.lie_mem x.2⟩ • v = 0 := by
    have heq := h1.symm.trans h2
    rw [add_comm, left_eq_add, neg_smul, neg_eq_zero] at heq
    exact heq
  exact (smul_eq_zero.mp hsmul).resolve_right hv0

/-- Over a field of characteristic zero, for any finite-dimensional `g`-module `V`, any Lie ideal
`a` of `g`, and any `ξ ∈ weightSet k g V a.toSubmodule`, the linear span of brackets `[b, x]`
(`b : g`, `x : a`) is contained in `LinearMap.ker ξ`. -/
theorem lieIdeal_bracket_le_ker_of_mem_weightSet [FiniteDimensional k V]
    (a : LieIdeal k g) {ξ : Module.Dual k a} (hξ : ξ ∈ weightSet k g V a.toSubmodule) :
    Submodule.span k {y : a | ∃ (b : g) (x : a), (y : g) = ⁅b, (x : g)⁆} ≤ LinearMap.ker ξ := by
  rw [Submodule.span_le]
  rintro y ⟨b, x, hy⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  have hy_eq : y = ⟨⁅b, (x : g)⁆, a.lie_mem x.2⟩ := Subtype.ext hy
  rw [hy_eq]
  exact apply_lie_eq_zero_of_mem_weightSet a hξ b x

/-! ### Corollaries 1–3 -/

/-- Over a field of characteristic zero, for any finite-dimensional `g`-module `V`, any Lie ideal
`a` of `g`, and any `ξ : Module.Dual k a`, the weight subspace
`weightSubspace k g V a.toSubmodule ξ` is `g`-invariant. -/
theorem lie_mem_weightSubspace [FiniteDimensional k V]
    (a : LieIdeal k g) (ξ : Module.Dual k a) (b : g) {v : V}
    (hv : v ∈ weightSubspace k g V a.toSubmodule ξ) :
    ⁅b, v⁆ ∈ weightSubspace k g V a.toSubmodule ξ := by
  by_cases hξ : ξ ∈ weightSet k g V a.toSubmodule
  · rw [mem_weightSubspace]
    intro x
    let a₀ : a := ⟨⁅b, (x : g)⁆, a.lie_mem x.2⟩
    have ha₀ : ξ a₀ = 0 := apply_lie_eq_zero_of_mem_weightSet a hξ b x
    have hjac : ⁅(x : g), ⁅b, v⁆⁆ = ⁅⁅(x : g), b⁆, v⁆ + ⁅b, ⁅(x : g), v⁆⁆ :=
      leibniz_lie (x : g) b v
    have hskew : ⁅⁅(x : g), b⁆, v⁆ = 0 := by
      rw [← lie_skew (x : g) b, neg_lie, neg_eq_zero]
      change ⁅(a₀ : g), v⁆ = 0
      rw [mem_weightSubspace.mp hv a₀, ha₀, zero_smul]
    rw [hjac, hskew, zero_add, mem_weightSubspace.mp hv x, lie_smul]
  · have hbot : weightSubspace k g V a.toSubmodule ξ = ⊥ := not_not.mp hξ
    rw [hbot, Submodule.mem_bot] at hv ⊢
    rw [hv, lie_zero]

/-- Over a field of characteristic zero, the weight subspace
`weightSubspace k g V a.toSubmodule ξ` of a finite-dimensional `g`-module `V` for a Lie ideal `a`,
packaged as a `g`-Lie submodule. -/
@[expose] def weightLieSubmodule [FiniteDimensional k V]
    (a : LieIdeal k g) (ξ : Module.Dual k a) : LieSubmodule k g V where
  toSubmodule := weightSubspace k g V a.toSubmodule ξ
  lie_mem {_ _} hv := lie_mem_weightSubspace a ξ _ hv

@[simp]
theorem weightLieSubmodule_toSubmodule [FiniteDimensional k V]
    (a : LieIdeal k g) (ξ : Module.Dual k a) :
    (weightLieSubmodule (V := V) a ξ : Submodule k V) = weightSubspace k g V a.toSubmodule ξ :=
  rfl

/-- On a finite-dimensional irreducible representation `V` of a finite-dimensional Lie algebra `g`
over an algebraically closed field of characteristic zero, every element of `LieAlgebra.radical k g`
acts by a scalar multiple of the identity. -/
theorem exists_toEnd_eq_smul_id_of_mem_radical [IsAlgClosed k] [FiniteDimensional k g]
    [FiniteDimensional k V] [LieModule.IsIrreducible k g V]
    {x : g} (hx : x ∈ LieAlgebra.radical k g) :
    ∃ c : k, LieModule.toEnd k g V x = c • (1 : Module.End k V) := by
  have hsolv : LieAlgebra.IsSolvable (LieAlgebra.radical k g) := inferInstance
  have hnt : Nontrivial V := LieModule.nontrivial_of_isIrreducible k g V
  obtain ⟨ξ, hξ⟩ := weightSet_top_nonempty_of_isSolvable
    (k := k) (g := LieAlgebra.radical k g) (V := V)
  let ξ' : Module.Dual k (LieAlgebra.radical k g) :=
    ξ.comp (LieSubalgebra.topEquiv
      (R := k) (L := LieAlgebra.radical k g)).symm.toLinearEquiv.toLinearMap
  have hξ' : ξ' ∈ weightSet k g V (LieAlgebra.radical k g).toSubmodule := by
    intro hbot
    apply hξ
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hv' : v ∈ weightSubspace k g V (LieAlgebra.radical k g).toSubmodule ξ' := by
      rw [mem_weightSubspace]
      intro y
      let y' : LieAlgebra.radical k g := ⟨y.1, y.2⟩
      exact mem_weightSubspace.mp hv ⟨y', LieSubalgebra.mem_top y'⟩
    rwa [hbot, Submodule.mem_bot] at hv'
  let W : LieSubmodule k g V := weightLieSubmodule (LieAlgebra.radical k g) ξ'
  have hW_ne : W ≠ ⊥ := by
    intro hbot
    apply hξ'
    rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.bot_toSubmodule] at hbot
    exact hbot
  have hW_top : W = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top W).resolve_left hW_ne
  refine ⟨ξ' ⟨x, hx⟩, LinearMap.ext fun v => ?_⟩
  have hvW : v ∈ W := by rw [hW_top]; exact LieSubmodule.mem_top v
  change ⁅x, v⁆ = ξ' ⟨x, hx⟩ • v
  exact mem_weightSubspace.mp hvW ⟨x, hx⟩

/-- On a finite-dimensional irreducible representation `V` of a finite-dimensional Lie algebra `g`
over an algebraically closed field of characteristic zero, every element of
`LieAlgebra.radical k g ⊓ LieAlgebra.derivedSeries k g 1` acts by zero. -/
theorem toEnd_eq_zero_of_mem_radical_inf_derivedSeries [IsAlgClosed k] [FiniteDimensional k g]
    [FiniteDimensional k V] [LieModule.IsIrreducible k g V]
    {x : g} (hx : x ∈ LieAlgebra.radical k g ⊓ LieAlgebra.derivedSeries k g 1) :
    LieModule.toEnd k g V x = 0 := by
  obtain ⟨hx_rad, hx_der⟩ := hx
  obtain ⟨c, hc⟩ := exists_toEnd_eq_smul_id_of_mem_radical (V := V) hx_rad
  have htrace_zero : (LieModule.toEnd k g V x).trace k V = 0 := by
    have hker : LieAlgebra.derivedSeries k g 1 ≤
        (LinearMap.trace k V ∘ₗ (LieModule.toEnd k g V).toLinearMap).ker := by
      rw [LieAlgebra.coe_derivedSeries_one_eq k g, Submodule.span_le]
      rintro - ⟨a, b, rfl⟩
      simp [LinearMap.trace_lie]
    have hx' : x ∈ (LieAlgebra.derivedSeries k g 1 : Submodule k g) := hx_der
    simpa using LinearMap.mem_ker.mp (hker hx')
  rw [hc, map_smul, LinearMap.trace_one, smul_eq_mul] at htrace_zero
  have hnt : Nontrivial V := LieModule.nontrivial_of_isIrreducible k g V
  have hpos : (Module.finrank k V : k) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hc0 : c = 0 := (mul_eq_zero.mp htrace_zero).resolve_right hpos
  rw [hc, hc0, zero_smul]

end Theorem3

end Papers.arxiv_2209_13309
