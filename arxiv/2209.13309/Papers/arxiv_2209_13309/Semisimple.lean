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

public import Mathlib.Algebra.Lie.CartanCriterion
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.Algebra.Lie.NonUnitalNonAssocAlgebra
public import TauCeti.Algebra.Lie.GeneralLinear.AdNilpotent
public import TauCeti.Algebra.Lie.GeneralLinear.Radical
public import TauCeti.Algebra.Lie.Killing.AdNilpotent
public import TauCeti.Algebra.Lie.Solvable.Basic
public import Papers.arxiv_2209_13309.Derivations

/-!
# Semisimple Lie algebras, nilpotent elements, and linear operators

This module formalizes the semisimple Killing-form orthogonality results (Lemma 2, Theorem 2)
and the `gl(V)` / `sl(V)` nilpotence characterization from §2 of
O. G. Styrt, *"Elements of a Lie algebra acting nilpotently in all its representations"*
(`arXiv:2209.13309`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_13309.nilpotentSet`: the nilpotent cone `N_h` of elements `e : h` whose
  adjoint operator `LieAlgebra.ad k h e` is nilpotent.
* `Papers.arxiv_2209_13309.orthogonal_ker_ad_eq_range_ad`: for any element `a` of a
  finite-dimensional semisimple Lie algebra `h` over a field of characteristic zero, the
  Killing-orthogonal complement of `z_h(a)` equals `[a, h]`.
* `Papers.arxiv_2209_13309.killingForm_eq_zero_of_mem_nilpotentSet_of_lie_eq_zero`: Lemma 2,
  every `e ∈ N_h` is Killing-orthogonal to its centralizer `z_h(e)`.
* `Papers.arxiv_2209_13309.mem_nilpotentSet_iff_mem_range_ad`: Theorem 2, for any `e : h`,
  `e ∈ N_h ↔ e ∈ [e, h]` (equivalently `∃ a, e = ⁅e, a⁆`).
* `Papers.arxiv_2209_13309.traceZeroEnd`: the special linear Lie ideal `sl(V)` inside
  `gl(V) = Module.End k V`.
* `Papers.arxiv_2209_13309.isNilpotent_iff_mem_traceZeroEnd_and_mem_nilpotentSet`: for
  `X : Module.End k V`, `IsNilpotent X` iff `X ∈ sl(V)` and its adjoint on `sl(V)` is nilpotent.
* `Papers.arxiv_2209_13309.range_ad_end_le_traceZeroEnd` and
  `Papers.arxiv_2209_13309.range_ad_end_eq_map_traceZeroEnd`: for `X : Module.End k V`,
  `[X, gl(V)] = [X, sl(V)] ⊆ sl(V)`.
* `Papers.arxiv_2209_13309.isNilpotent_end_iff_mem_range_ad`: for `X : Module.End k V`,
  `IsNilpotent X ↔ X ∈ [X, gl(V)]`.

## Source correspondence

* Section 1 & Section 2, nilpotent cone `N_h`: `nilpotentSet`, `mem_nilpotentSet`.
* Section 2, `(z(a))^\perp = [a, h]` (lines 645–646): `orthogonal_ker_ad_eq_range_ad`.
* Section 2, Lemma 2:
  `killingForm_eq_zero_of_mem_nilpotentSet_of_lie_eq_zero`.
* Section 2, Theorem 2: `mem_nilpotentSet_iff_mem_range_ad`,
  `mem_nilpotentSet_iff_exists_lie_eq`.
* Section 2, `sl(V)` and `gl(V)` characterization (lines 663–665):
  `traceZeroEnd`, `isKilling_traceZeroEnd`, `isSimple_traceZeroEnd`,
  `isNilpotent_iff_mem_traceZeroEnd_and_mem_nilpotentSet`,
  `range_ad_end_le_traceZeroEnd`, `mem_range_ad_end_iff_exists_traceZero`,
  `range_ad_end_eq_map_traceZeroEnd`, `isNilpotent_end_iff_mem_range_ad`,
  `isNilpotent_end_iff_exists_lie_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_13309

open LieAlgebra Module

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Nilpotent cone and Killing-form orthogonality in semisimple Lie algebras -/

section Semisimple

variable (k h : Type*) [Field k] [LieRing h] [LieAlgebra k h]

/-- The set `N_h` of nilpotent elements of a Lie algebra `h`: elements `e` whose adjoint
operator `LieAlgebra.ad k h e` is nilpotent. -/
def nilpotentSet : Set h :=
  {e : h | IsNilpotent (LieAlgebra.ad k h e)}

variable {k h}

@[simp, grind =]
theorem mem_nilpotentSet {e : h} : e ∈ nilpotentSet k h ↔ IsNilpotent (LieAlgebra.ad k h e) :=
  Iff.rfl

variable [CharZero k] [FiniteDimensional k h] [LieAlgebra.IsSemisimple k h]

/-- Over a field of characteristic zero, the Killing-orthogonal complement of `z_h(a) = ker (ad a)`
in a finite-dimensional semisimple Lie algebra equals `[a, h]`. -/
theorem orthogonal_ker_ad_eq_range_ad (a : h) :
    (killingForm k h).orthogonal (LinearMap.ker (LieAlgebra.ad k h a)) =
      LinearMap.range (LieAlgebra.ad k h a) :=
  (TauCeti.range_ad_eq_orthogonal_ker_ad a).symm

omit [CharZero k] [FiniteDimensional k h] [LieAlgebra.IsSemisimple k h] in
/-- For any Lie algebra `h` over a field `k`, any element `e ∈ nilpotentSet k h` is
Killing-orthogonal to every element `a : h` satisfying `⁅a, e⁆ = 0`. -/
theorem killingForm_eq_zero_of_mem_nilpotentSet_of_lie_eq_zero
    {e a : h} (he : e ∈ nilpotentSet k h) (ha : ⁅a, e⁆ = 0) :
    killingForm k h e a = 0 := by
  have hea : ⁅e, a⁆ = 0 := by rw [← lie_skew, ha, neg_zero]
  exact TauCeti.killingForm_eq_zero_of_isNilpotent_ad_of_lie_eq_zero (mem_nilpotentSet.mp he) hea

omit [LieAlgebra.IsSemisimple k h] in
private lemma isNilpotent_ad_of_exists_lie_eq [IsAlgClosed k] {e a : h} (h_eq : e = ⁅a, e⁆) :
    IsNilpotent (LieAlgebra.ad k h e) := by
  let d : TauCeti.derivationLieAlgebra k (CommutatorRing h) :=
    ⟨LieAlgebra.ad k h a, TauCeti.ad_mem_derivationLieAlgebra_commutatorRing a⟩
  let ec : CommutatorRing h := e
  have he_eig : ec ∈ (d : Module.End k (CommutatorRing h)).eigenspace (1 : k) := by
    rw [Module.End.mem_eigenspace_iff]
    change ⁅a, e⁆ = (1 : k) • e
    rw [one_smul, ← h_eq]
  have he_gen : ec ∈
      (d : Module.End k (CommutatorRing h)).maxGenEigenspace (1 : k) :=
    Module.End.eigenspace_le_maxGenEigenspace he_eig
  have : FiniteDimensional k (CommutatorRing h) := ‹FiniteDimensional k h›
  have hchar : ringChar k = 0 ∨ Module.finrank k (CommutatorRing h) < ringChar k :=
    Or.inl (ringChar.eq_zero)
  have hmul : IsNilpotent (LinearMap.mul k (CommutatorRing h) ec) :=
    isNilpotent_mul_of_mem_maxGenEigenspace hchar (one_ne_zero) he_gen
  have had_eq : LieAlgebra.ad k h e =
      LinearMap.mul k (CommutatorRing h) ec := by
    ext x
    rfl
  rwa [had_eq]

/-- For an element `e` of a finite-dimensional semisimple Lie algebra `h` over an algebraically
closed field of characteristic zero, `e ∈ nilpotentSet k h` if and only if
`e ∈ LinearMap.range (LieAlgebra.ad k h e)`. -/
theorem mem_nilpotentSet_iff_mem_range_ad [IsAlgClosed k] {e : h} :
    e ∈ nilpotentSet k h ↔ e ∈ LinearMap.range (LieAlgebra.ad k h e) := by
  constructor
  · intro he
    rw [← orthogonal_ker_ad_eq_range_ad e]
    intro a ha
    have hae : ⁅a, e⁆ = 0 := by
      have hea : ⁅e, a⁆ = 0 := LinearMap.mem_ker.mp ha
      rw [← lie_skew, hea, neg_zero]
    change LieModule.traceForm k h h a e = 0
    rw [LieModule.traceForm_comm]
    exact killingForm_eq_zero_of_mem_nilpotentSet_of_lie_eq_zero he hae
  · rintro ⟨a, ha⟩
    have h_eq : e = ⁅(-a), e⁆ := by
      rw [neg_lie, ← lie_skew a e, neg_neg]
      exact ha.symm
    exact isNilpotent_ad_of_exists_lie_eq h_eq

/-- For an element `e` of a finite-dimensional semisimple Lie algebra `h` over an algebraically
closed field of characteristic zero, `e ∈ nilpotentSet k h` if and only if there exists `a : h`
with `e = ⁅e, a⁆`. -/
theorem mem_nilpotentSet_iff_exists_lie_eq [IsAlgClosed k] {e : h} :
    e ∈ nilpotentSet k h ↔ ∃ a : h, e = ⁅e, a⁆ := by
  rw [mem_nilpotentSet_iff_mem_range_ad]
  exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩

end Semisimple

/-! ### Characterization of nilpotent endomorphisms in `gl(V)` via `sl(V)` -/

section EndNilpotence

variable (k V : Type*) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- The special linear Lie ideal `sl(V)` of trace-zero linear endomorphisms in
`gl(V) = Module.End k V`. -/
def traceZeroEnd : LieIdeal k (Module.End k V) where
  carrier := {X : Module.End k V | X.trace k V = 0}
  add_mem' {X Y} hX hY := by
    change (X + Y).trace k V = 0
    rw [map_add, hX, hY, add_zero]
  zero_mem' := by
    change (0 : Module.End k V).trace k V = 0
    exact map_zero _
  smul_mem' c X hX := by
    change (c • X).trace k V = 0
    rw [map_smul, hX, smul_zero]
  lie_mem {X Y} _ := by
    change (⁅X, Y⁆ : Module.End k V).trace k V = 0
    exact LinearMap.trace_lie X Y

variable {k V}

omit [FiniteDimensional k V] in
@[simp, grind =]
theorem mem_traceZeroEnd {X : Module.End k V} :
    X ∈ traceZeroEnd k V ↔ X.trace k V = 0 :=
  Iff.rfl

private noncomputable def endEquivMatrix :
    Module.End k V ≃ₗ⁅k⁆ Matrix (Fin (Module.finrank k V)) (Fin (Module.finrank k V)) k :=
  ((Module.finBasis k V).equivFun.lieConj).trans lieEquivMatrix'

private noncomputable def traceZeroEndEquivSl :
    traceZeroEnd k V ≃ₗ⁅k⁆
      LieAlgebra.SpecialLinear.sl (Fin (Module.finrank k V)) k := by
  let e := endEquivMatrix (k := k) (V := V)
  refine
    { toFun := fun X => ⟨e X.1, by
        rw [LieAlgebra.SpecialLinear.mem_sl_iff]
        have htr : (e X.1).trace = X.1.trace k V := by
          change (LinearMap.toMatrix (Pi.basisFun k _) (Pi.basisFun k _)
            ((Module.finBasis k V).equivFun.conj X.1)).trace = X.1.trace k V
          rw [← LinearMap.trace_eq_matrix_trace]
          exact LinearMap.trace_conj' X.1 (Module.finBasis k V).equivFun
        rw [htr]
        exact X.2⟩
      invFun := fun A => ⟨e.symm A.1, by
        rw [mem_traceZeroEnd]
        have htr : (e.symm A.1).trace k V = A.1.trace := by
          have h := congrArg Matrix.trace (e.apply_symm_apply A.1)
          have htr1 : (e (e.symm A.1)).trace = (e.symm A.1).trace k V := by
            change (LinearMap.toMatrix (Pi.basisFun k _) (Pi.basisFun k _)
              ((Module.finBasis k V).equivFun.conj (e.symm A.1))).trace =
                (e.symm A.1).trace k V
            rw [← LinearMap.trace_eq_matrix_trace]
            exact LinearMap.trace_conj' (e.symm A.1) (Module.finBasis k V).equivFun
          rw [htr1] at h
          exact h
        rw [htr]
        exact (LieAlgebra.SpecialLinear.mem_sl_iff).mp A.2⟩
      map_add' := fun X Y => Subtype.ext (e.map_add X.1 Y.1)
      map_smul' := fun c X => Subtype.ext (e.map_smul c X.1)
      map_lie' := fun {X Y} => Subtype.ext (e.map_lie X.1 Y.1)
      left_inv := fun X => Subtype.ext (e.left_inv X.1)
      right_inv := fun A => Subtype.ext (e.right_inv A.1) }

private lemma traceZeroEnd_hasTrivialRadical [CharZero k] :
    LieAlgebra.HasTrivialRadical k (traceZeroEnd k V) :=
  LieAlgebra.hasTrivialRadical_of_equiv (traceZeroEndEquivSl (k := k) (V := V)).symm

/-- For any finite-dimensional vector space `V` over a field of characteristic zero, `sl(V)` is
Killing (hence semisimple). -/
instance isKilling_traceZeroEnd [CharZero k] :
    LieAlgebra.IsKilling k (traceZeroEnd k V) := by
  have : LieAlgebra.HasTrivialRadical k (traceZeroEnd k V) :=
    traceZeroEnd_hasTrivialRadical
  infer_instance

private lemma isSimple_sl [CharZero k] (n : Type*) [DecidableEq n] [Fintype n]
    (hn : 2 ≤ Fintype.card n) :
    LieAlgebra.IsSimple k (LieAlgebra.SpecialLinear.sl n k) := by
  have : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hcard : (Fintype.card n : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnot_ab : ¬ IsLieAbelian (LieAlgebra.SpecialLinear.sl n k) := by
    intro hab
    have hns : ¬ LieAlgebra.IsSolvable (TauCeti.slIdeal k n) :=
      TauCeti.not_isSolvable_slIdeal (R := k) (n := n) (isUnit_iff_ne_zero.mpr two_ne_zero)
    have hsolv : LieAlgebra.IsSolvable (LieAlgebra.SpecialLinear.sl n k) := inferInstance
    rw [← TauCeti.slIdeal_toLieSubalgebra_eq_sl k n] at hsolv
    exact hns hsolv
  refine ⟨fun I => ?_, hnot_ab⟩
  rcases eq_or_ne I ⊥ with hbot | hbot
  · exact Or.inl hbot
  · right
    have hbot' : I.toSubmodule ≠ ⊥ := fun h => hbot (LieSubmodule.toSubmodule_injective h)
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot'
    let f : I →ₗ⁅k⁆ Matrix n n k := (LieAlgebra.SpecialLinear.sl n k).incl.comp I.incl
    have hf : f.IsIdealMorphism := by
      rw [LieHom.isIdealMorphism_iff]
      intro A y
      obtain ⟨X, _, rfl⟩ :=
        TauCeti.exists_sl_add_smul_one_eq (fun _ => IsUnit.mk0 _ hcard) A
      refine ⟨⟨⁅X, (y : LieAlgebra.SpecialLinear.sl n k)⁆, I.lie_mem y.property⟩, ?_⟩
      simp [f, LieRing.of_associative_ring_bracket, add_mul, mul_add]
    have hx_not_center : (x : Matrix n n k) ∉ LieAlgebra.center k (Matrix n n k) := by
      intro hcent
      obtain ⟨r, hr⟩ := TauCeti.mem_center_matrix_iff.mp hcent
      have htr : (x : Matrix n n k).trace = 0 :=
        (LieAlgebra.SpecialLinear.mem_sl_iff).mp x.property
      rw [hr, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_comm] at htr
      have hr0 : r = 0 := (mul_eq_zero.mp htr).resolve_left hcard
      apply hx0
      apply Subtype.ext
      rw [hr, hr0, zero_smul, ZeroMemClass.coe_zero]
    have hsl_le : TauCeti.slIdeal k n ≤ f.idealRange :=
      TauCeti.slIdeal_le_of_notMem_center f.idealRange two_ne_zero
        (f.mem_idealRange ⟨x, hxI⟩) hx_not_center
    refine eq_top_iff.mpr fun y _ => ?_
    have hy_mem : (y : Matrix n n k) ∈ f.idealRange :=
      hsl_le (TauCeti.mem_slIdeal_iff.mpr ((LieAlgebra.SpecialLinear.mem_sl_iff).mp y.property))
    rw [← LieIdeal.mem_toLieSubalgebra, hf.eq] at hy_mem
    obtain ⟨z, hz⟩ := hy_mem
    have hzy : (z : LieAlgebra.SpecialLinear.sl n k) = y := Subtype.ext hz
    rw [← hzy]
    exact z.property

private lemma isSimple_of_equiv {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra k L₁]
    [LieRing L₂] [LieAlgebra k L₂] (e : L₁ ≃ₗ⁅k⁆ L₂) (h₁ : LieAlgebra.IsSimple k L₁) :
    LieAlgebra.IsSimple k L₂ := by
  refine ⟨fun I => ?_, fun hab => h₁.non_abelian ((lie_abelian_iff_equiv_lie_abelian e).mpr hab)⟩
  let I' : LieIdeal k L₁ :=
    { carrier := e ⁻¹' (I : Set L₂)
      add_mem' := fun ha hb => by
        simp only [Set.mem_preimage, SetLike.mem_coe, map_add] at ha hb ⊢
        exact I.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun c _ ha => by
        simp only [Set.mem_preimage, SetLike.mem_coe, map_smul] at ha ⊢
        exact I.smul_mem c ha
      lie_mem := fun {x y} hy => by
        simp only [Set.mem_preimage, SetLike.mem_coe, LieEquiv.map_lie] at hy ⊢
        exact I.lie_mem hy }
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top I' with hbot | htop
  · left
    refine eq_bot_iff.mpr fun y hy => ?_
    have hy' : e.symm y ∈ I' := by
      change e (e.symm y) ∈ (I : Set L₂)
      simpa using hy
    rw [hbot, LieSubmodule.mem_bot] at hy'
    simpa using congrArg e hy'
  · right
    refine eq_top_iff.mpr fun y _ => ?_
    have hy' : e.symm y ∈ I' := by
      rw [htop]
      exact LieSubmodule.mem_top _
    change e (e.symm y) ∈ (I : Set L₂) at hy'
    simpa using hy'

/-- For a finite-dimensional vector space `V` with `2 ≤ Module.finrank k V` over a field of
characteristic zero, `traceZeroEnd k V` is a simple Lie algebra. -/
theorem isSimple_traceZeroEnd [CharZero k] (hdim : 2 ≤ Module.finrank k V) :
    LieAlgebra.IsSimple k (traceZeroEnd k V) :=
  isSimple_of_equiv (traceZeroEndEquivSl (k := k) (V := V)).symm
    (isSimple_sl (Fin (Module.finrank k V)) (by simpa using hdim))

/-- For an endomorphism `X : Module.End k V` of a finite-dimensional vector space `V` over a field
of characteristic zero, `X` is nilpotent if and only if `X ∈ traceZeroEnd k V` and its adjoint
operator on `traceZeroEnd k V` is nilpotent. -/
theorem isNilpotent_iff_mem_traceZeroEnd_and_mem_nilpotentSet [CharZero k]
    (X : Module.End k V) :
    IsNilpotent X ↔ ∃ hX : X ∈ traceZeroEnd k V, (⟨X, hX⟩ : traceZeroEnd k V) ∈
      nilpotentSet k (traceZeroEnd k V) := by
  let e := endEquivMatrix (k := k) (V := V)
  let ea : Module.End k V ≃ₐ[k]
      Matrix (Fin (Module.finrank k V)) (Fin (Module.finrank k V)) k :=
    ((Module.finBasis k V).equivFun.conjAlgEquiv (R := k)).trans
      (Matrix.toLinAlgEquiv' (R := k) (n := Fin (Module.finrank k V))).symm
  let esl := traceZeroEndEquivSl (k := k) (V := V)
  have hnil_mat : IsNilpotent X ↔ IsNilpotent (e X) :=
    (IsNilpotent.map_iff ea.injective).symm
  constructor
  · intro hX
    have htr : X ∈ traceZeroEnd k V := by
      rw [mem_traceZeroEnd]
      exact (LinearMap.isNilpotent_trace_of_isNilpotent hX).eq_zero
    refine ⟨htr, ?_⟩
    rw [mem_nilpotentSet]
    have hM : IsNilpotent (e X) := hnil_mat.mp hX
    have h_ad_sl : IsNilpotent
        (LieAlgebra.ad k (LieAlgebra.SpecialLinear.sl (Fin (Module.finrank k V)) k)
          (esl ⟨X, htr⟩)) := by
      rw [TauCeti.isNilpotent_ad_sl_iff (fun _ => Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
      exact hM
    rw [← conj_ad_apply] at h_ad_sl
    exact (IsNilpotent.map_iff esl.toLinearEquiv.conjRingEquiv.injective).mp h_ad_sl
  · rintro ⟨hX, had⟩
    rw [mem_nilpotentSet] at had
    have h_ad_sl : IsNilpotent
        (LieAlgebra.ad k (LieAlgebra.SpecialLinear.sl (Fin (Module.finrank k V)) k)
          (esl ⟨X, hX⟩)) := by
      rw [← conj_ad_apply]
      exact (IsNilpotent.map_iff esl.toLinearEquiv.conjRingEquiv.injective).mpr had
    have hM : IsNilpotent (e X) :=
      (TauCeti.isNilpotent_ad_sl_iff (fun _ => Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).mp
        h_ad_sl
    exact hnil_mat.mpr hM

omit [FiniteDimensional k V] in
/-- For every `X : Module.End k V`, `LinearMap.range (LieAlgebra.ad k (Module.End k V) X)` is
contained in `traceZeroEnd k V` (every commutator has zero trace). -/
theorem range_ad_end_le_traceZeroEnd (X : Module.End k V) :
    LinearMap.range (LieAlgebra.ad k (Module.End k V) X) ≤ (traceZeroEnd k V).toSubmodule := by
  rintro _ ⟨Y, rfl⟩
  change (⁅X, Y⁆ : Module.End k V).trace k V = 0
  exact LinearMap.trace_lie X Y

/-- For every `X : Module.End k V` on a finite-dimensional vector space `V` over a field of
characteristic zero, a commutator `⁅X, Y⁆` with `Y : Module.End k V` equals `⁅X, Y₀⁆` for some
`Y₀ ∈ traceZeroEnd k V`. -/
theorem mem_range_ad_end_iff_exists_traceZero [CharZero k] (X Z : Module.End k V) :
    Z ∈ LinearMap.range (LieAlgebra.ad k (Module.End k V) X) ↔
      ∃ Y ∈ traceZeroEnd k V, ⁅X, Y⁆ = Z := by
  constructor
  · rintro ⟨Y, rfl⟩
    rcases Nat.eq_zero_or_pos (Module.finrank k V) with h0 | hpos
    · have : Subsingleton V := Module.finrank_zero_iff.mp h0
      refine ⟨0, (traceZeroEnd k V).zero_mem, ?_⟩
      simp [Subsingleton.elim Y 0]
    · let c : k := Y.trace k V / (Module.finrank k V : k)
      let Y0 : Module.End k V := Y - c • (1 : Module.End k V)
      have htr0 : Y0 ∈ traceZeroEnd k V := by
        rw [mem_traceZeroEnd]
        simp only [Y0, map_sub, map_smul, LinearMap.trace_one, smul_eq_mul, c]
        have hposk : (Module.finrank k V : k) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
        field_simp [hposk]
        ring
      refine ⟨Y0, htr0, ?_⟩
      have h1 : ⁅X, (1 : Module.End k V)⁆ = 0 := by
        rw [LieRing.of_associative_ring_bracket, mul_one, one_mul, sub_self]
      simp only [Y0, lie_sub, lie_smul, h1, smul_zero, sub_zero]
      rfl
  · rintro ⟨Y, _, rfl⟩
    exact ⟨Y, rfl⟩

/-- For every `X : Module.End k V` on a finite-dimensional vector space `V` over a field of
characteristic zero, `LinearMap.range (LieAlgebra.ad k (Module.End k V) X)` coincides with the
image of `traceZeroEnd k V` under `LieAlgebra.ad k (Module.End k V) X`. -/
theorem range_ad_end_eq_map_traceZeroEnd [CharZero k] (X : Module.End k V) :
    LinearMap.range (LieAlgebra.ad k (Module.End k V) X) =
      Submodule.map (LieAlgebra.ad k (Module.End k V) X) (traceZeroEnd k V).toSubmodule := by
  ext Z
  rw [mem_range_ad_end_iff_exists_traceZero, Submodule.mem_map]
  rfl

/-- For a linear endomorphism `X : Module.End k V` of a finite-dimensional vector space `V` over an
algebraically closed field of characteristic zero, `X` is nilpotent if and only if
`X ∈ LinearMap.range (LieAlgebra.ad k (Module.End k V) X)`. -/
theorem isNilpotent_end_iff_mem_range_ad [CharZero k] [IsAlgClosed k] (X : Module.End k V) :
    IsNilpotent X ↔ X ∈ LinearMap.range (LieAlgebra.ad k (Module.End k V) X) := by
  constructor
  · intro hX
    obtain ⟨hXsl, hXnil⟩ :=
      (isNilpotent_iff_mem_traceZeroEnd_and_mem_nilpotentSet X).mp hX
    obtain ⟨Y, hY⟩ := mem_nilpotentSet_iff_exists_lie_eq.mp hXnil
    refine ⟨Y.1, ?_⟩
    exact congrArg Subtype.val hY.symm
  · intro hX
    have hXsl : X ∈ traceZeroEnd k V := by
      obtain ⟨Y, hY⟩ := hX
      rw [← hY, mem_traceZeroEnd]
      exact LinearMap.trace_lie X Y
    obtain ⟨Y, hYsl, hY⟩ := (mem_range_ad_end_iff_exists_traceZero X X).mp hX
    have h_sl_nil : (⟨X, hXsl⟩ : traceZeroEnd k V) ∈ nilpotentSet k (traceZeroEnd k V) := by
      rw [mem_nilpotentSet_iff_exists_lie_eq]
      exact ⟨⟨Y, hYsl⟩, Subtype.ext hY.symm⟩
    exact (isNilpotent_iff_mem_traceZeroEnd_and_mem_nilpotentSet X).mpr ⟨hXsl, h_sl_nil⟩

/-- For a linear endomorphism `X : Module.End k V` of a finite-dimensional vector space `V` over an
algebraically closed field of characteristic zero, `X` is nilpotent if and only if there exists
`Y : Module.End k V` with `X = ⁅X, Y⁆`. -/
theorem isNilpotent_end_iff_exists_lie_eq [CharZero k] [IsAlgClosed k] (X : Module.End k V) :
    IsNilpotent X ↔ ∃ Y : Module.End k V, X = ⁅X, Y⁆ := by
  rw [isNilpotent_end_iff_mem_range_ad]
  exact ⟨fun ⟨Y, hY⟩ => ⟨Y, hY.symm⟩, fun ⟨Y, hY⟩ => ⟨Y, hY.symm⟩⟩

end EndNilpotence

end Papers.arxiv_2209_13309
