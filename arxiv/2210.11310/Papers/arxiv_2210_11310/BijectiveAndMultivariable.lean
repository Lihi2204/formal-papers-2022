module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Algebraic And\^o
   Dilation", arXiv:2210.11310, https://arxiv.org/abs/2210.11310 (DOI:
   10.2298/FIL2322401M). Original paper copyright (c) 2022 K. Mahesh Krishna, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Module
public import Papers.arxiv_2210_11310.Defs

/-!
# Bijective and Multivariable Algebraic And\^o Dilations (`arXiv:2210.11310`)

This module formalizes the bijective and multivariable algebraic And\^o dilation questions from
K. Mahesh Krishna, *Algebraic And\^o Dilation* (`ANDO.tex`) and
constructs an explicit affirmative resolution over arbitrary rings `[Ring R] [AddCommGroup V]
[Module R V]` via bilateral coordinate shifts conjugated by a non-negative history shear on
`⨁ _ : (Fin d → ℤ), V`.

## Main declarations

* **Open question predicates**:
  - `Papers.arxiv_2210_11310.KrishnaJohnsonBijectiveAndoQuestion`,
    `Papers.arxiv_2210_11310.krishnaJohnsonBijectiveAndoQuestion_def`,
    `Papers.arxiv_2210_11310.krishnaJohnsonBijectiveAndoQuestion_iff`.
  - `Papers.arxiv_2210_11310.MultivariableAlgebraicAndoQuestion`,
    `Papers.arxiv_2210_11310.multivariableAlgebraicAndoQuestion_def`,
    `Papers.arxiv_2210_11310.multivariableAlgebraicAndoQuestion_iff`.
  - `Papers.arxiv_2210_11310.MultivariableBijectiveAndoQuestion`,
    `Papers.arxiv_2210_11310.multivariableBijectiveAndoQuestion_def`,
    `Papers.arxiv_2210_11310.multivariableBijectiveAndoQuestion_iff`.
* **Bilateral shift and history-shear conjugation on `⨁ _ : (Fin d → ℤ), V`**:
  - `Papers.arxiv_2210_11310.bilateralShift`,
    `Papers.arxiv_2210_11310.bilateralShift_lof`,
    `Papers.arxiv_2210_11310.bilateralShift_symm_lof`,
    `Papers.arxiv_2210_11310.bilateralShift_comm`,
    `Papers.arxiv_2210_11310.pow_bilateralShift_lof`,
    `Papers.arxiv_2210_11310.compPowTuple_bilateralShift_lof`.
  - `Papers.arxiv_2210_11310.tupleHistoryMap`,
    `Papers.arxiv_2210_11310.tupleHistoryMap_def`,
    `Papers.arxiv_2210_11310.tupleHistoryMap_lof`,
    `Papers.arxiv_2210_11310.tupleHistoryMap_lof_zero`,
    `Papers.arxiv_2210_11310.tupleHistoryMap_lof_nat`.
  - `Papers.arxiv_2210_11310.tupleShearEquiv`,
    `Papers.arxiv_2210_11310.tupleShearEquiv_lof`,
    `Papers.arxiv_2210_11310.tupleShearEquiv_symm_lof`,
    `Papers.arxiv_2210_11310.tupleShearEquiv_lof_zero`,
    `Papers.arxiv_2210_11310.tupleShearEquiv_symm_lof_zero`,
    `Papers.arxiv_2210_11310.component_zero_comp_tupleShearEquiv`.
  - `Papers.arxiv_2210_11310.bijectiveTupleOp`,
    `Papers.arxiv_2210_11310.bijectiveTupleOp_def`,
    `Papers.arxiv_2210_11310.bijective_bijectiveTupleOp`,
    `Papers.arxiv_2210_11310.bijectiveTupleOp_comm`.
* **Affirmative resolutions and concrete multivariable witness**:
  - `Papers.arxiv_2210_11310.isAlgebraicBijectiveTupleDilation_bijectiveTupleOp`.
  - `Papers.arxiv_2210_11310.multivariable_bijective_ando_dilation`.
  - `Papers.arxiv_2210_11310.multivariable_algebraic_ando_dilation`.
  - `Papers.arxiv_2210_11310.krishnaJohnson_bijective_ando_dilation`.
  - `Papers.arxiv_2210_11310.upperToeplitzFin2`,
    `Papers.arxiv_2210_11310.upperToeplitzFin2_def`,
    `Papers.arxiv_2210_11310.upperToeplitzFin2_apply`,
    `Papers.arxiv_2210_11310.upperToeplitzFin2_comp`,
    `Papers.arxiv_2210_11310.multivariable_bijective_witness_fin2_rat`.

## Source correspondence

* `ANDO.tex` (`arXiv:2210.11310`):
  - Section 1 (`\label{KJQUESTION}`, Question 1.2):
    `KrishnaJohnsonBijectiveAndoQuestion`, `krishnaJohnson_bijective_ando_dilation`.
  - Section 2 (Question 2.3 `(iv)` and `(v)`):
    `MultivariableAlgebraicAndoQuestion`, `MultivariableBijectiveAndoQuestion`,
    `multivariable_algebraic_ando_dilation`, `multivariable_bijective_ando_dilation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_11310

open scoped DirectSum

universe u v

section QuestionStatements

/-- The Krishna--Johnson bijective algebraic And\^o dilation question: every commuting pair
`T, S : V →ₗ[R] V` of `R`-linear endomorphisms admits a commuting pair of bijective `R`-linear
endomorphisms `U, Vop : W →ₗ[R] W` on an `R`-module `W : Type u` dilating `(T, S)` via an
inclusion `I : V →ₗ[R] W` and projection `P : W →ₗ[R] V` for both bivariate powers and all finite
words in `(U, Vop)`. -/
def KrishnaJohnsonBijectiveAndoQuestion (R : Type v) (V : Type u)
    [Ring R] [AddCommGroup V] [Module R V] : Prop :=
  ∀ T S : V →ₗ[R] V, T ∘ₗ S = S ∘ₗ T →
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module R W) (I : V →ₗ[R] W) (P : W →ₗ[R] V)
      (U Vop : W →ₗ[R] W),
      IsAlgebraicBijectiveAndoDilation T S I P U Vop ∧
        ∀ l : List (Fin 2), P ∘ₗ (l.map ![U, Vop]).prod ∘ₗ I = (l.map ![T, S]).prod

/-- Equational unfolding of `KrishnaJohnsonBijectiveAndoQuestion`. -/
theorem krishnaJohnsonBijectiveAndoQuestion_def (R : Type v) (V : Type u)
    [Ring R] [AddCommGroup V] [Module R V] :
    KrishnaJohnsonBijectiveAndoQuestion R V =
      (∀ T S : V →ₗ[R] V, T ∘ₗ S = S ∘ₗ T →
        ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module R W) (I : V →ₗ[R] W) (P : W →ₗ[R] V)
          (U Vop : W →ₗ[R] W),
          IsAlgebraicBijectiveAndoDilation T S I P U Vop ∧
            ∀ l : List (Fin 2), P ∘ₗ (l.map ![U, Vop]).prod ∘ₗ I = (l.map ![T, S]).prod) :=
  rfl

/-- Unfolding equivalence for `KrishnaJohnsonBijectiveAndoQuestion`. -/
@[simp, grind =]
theorem krishnaJohnsonBijectiveAndoQuestion_iff {R : Type v} {V : Type u}
    [Ring R] [AddCommGroup V] [Module R V] :
    KrishnaJohnsonBijectiveAndoQuestion R V ↔
      ∀ T S : V →ₗ[R] V, T ∘ₗ S = S ∘ₗ T →
        ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module R W) (I : V →ₗ[R] W) (P : W →ₗ[R] V)
          (U Vop : W →ₗ[R] W),
          IsAlgebraicBijectiveAndoDilation T S I P U Vop ∧
            ∀ l : List (Fin 2), P ∘ₗ (l.map ![U, Vop]).prod ∘ₗ I = (l.map ![T, S]).prod :=
  Iff.rfl

/-- The multivariable algebraic And\^o dilation question: every `d`-tuple of pairwise commuting
`R`-linear endomorphisms `T : Fin d → (V →ₗ[R] V)` admits an algebraic tuple dilation on an
`R`-module `W : Type u` matching both ordered power products and all finite words. -/
def MultivariableAlgebraicAndoQuestion (R : Type v) (V : Type u)
    [Ring R] [AddCommGroup V] [Module R V] : Prop :=
  ∀ (d : ℕ) (T : Fin d → (V →ₗ[R] V)), (∀ i j, T i ∘ₗ T j = T j ∘ₗ T i) →
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module R W) (I : V →ₗ[R] W) (P : W →ₗ[R] V)
      (U : Fin d → (W →ₗ[R] W)),
      IsAlgebraicTupleDilation T I P U ∧
        ∀ l : List (Fin d), P ∘ₗ (l.map U).prod ∘ₗ I = (l.map T).prod

/-- Equational unfolding of `MultivariableAlgebraicAndoQuestion`. -/
theorem multivariableAlgebraicAndoQuestion_def (R : Type v) (V : Type u)
    [Ring R] [AddCommGroup V] [Module R V] :
    MultivariableAlgebraicAndoQuestion R V =
      (∀ (d : ℕ) (T : Fin d → (V →ₗ[R] V)), (∀ i j, T i ∘ₗ T j = T j ∘ₗ T i) →
        ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module R W) (I : V →ₗ[R] W) (P : W →ₗ[R] V)
          (U : Fin d → (W →ₗ[R] W)),
          IsAlgebraicTupleDilation T I P U ∧
            ∀ l : List (Fin d), P ∘ₗ (l.map U).prod ∘ₗ I = (l.map T).prod) :=
  rfl

/-- Unfolding equivalence for `MultivariableAlgebraicAndoQuestion`. -/
@[simp, grind =]
theorem multivariableAlgebraicAndoQuestion_iff {R : Type v} {V : Type u}
    [Ring R] [AddCommGroup V] [Module R V] :
    MultivariableAlgebraicAndoQuestion R V ↔
      ∀ (d : ℕ) (T : Fin d → (V →ₗ[R] V)), (∀ i j, T i ∘ₗ T j = T j ∘ₗ T i) →
        ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module R W) (I : V →ₗ[R] W) (P : W →ₗ[R] V)
          (U : Fin d → (W →ₗ[R] W)),
          IsAlgebraicTupleDilation T I P U ∧
            ∀ l : List (Fin d), P ∘ₗ (l.map U).prod ∘ₗ I = (l.map T).prod :=
  Iff.rfl

/-- The multivariable bijective algebraic And\^o dilation question: every `d`-tuple of pairwise
commuting `R`-linear endomorphisms `T : Fin d → (V →ₗ[R] V)` admits a bijective algebraic tuple
dilation on an `R`-module `W : Type u` matching both ordered power products and all finite words. -/
def MultivariableBijectiveAndoQuestion (R : Type v) (V : Type u)
    [Ring R] [AddCommGroup V] [Module R V] : Prop :=
  ∀ (d : ℕ) (T : Fin d → (V →ₗ[R] V)), (∀ i j, T i ∘ₗ T j = T j ∘ₗ T i) →
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module R W) (I : V →ₗ[R] W) (P : W →ₗ[R] V)
      (U : Fin d → (W →ₗ[R] W)),
      IsAlgebraicBijectiveTupleDilation T I P U ∧
        ∀ l : List (Fin d), P ∘ₗ (l.map U).prod ∘ₗ I = (l.map T).prod

/-- Equational unfolding of `MultivariableBijectiveAndoQuestion`. -/
theorem multivariableBijectiveAndoQuestion_def (R : Type v) (V : Type u)
    [Ring R] [AddCommGroup V] [Module R V] :
    MultivariableBijectiveAndoQuestion R V =
      (∀ (d : ℕ) (T : Fin d → (V →ₗ[R] V)), (∀ i j, T i ∘ₗ T j = T j ∘ₗ T i) →
        ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module R W) (I : V →ₗ[R] W) (P : W →ₗ[R] V)
          (U : Fin d → (W →ₗ[R] W)),
          IsAlgebraicBijectiveTupleDilation T I P U ∧
            ∀ l : List (Fin d), P ∘ₗ (l.map U).prod ∘ₗ I = (l.map T).prod) :=
  rfl

/-- Unfolding equivalence for `MultivariableBijectiveAndoQuestion`. -/
@[simp, grind =]
theorem multivariableBijectiveAndoQuestion_iff {R : Type v} {V : Type u}
    [Ring R] [AddCommGroup V] [Module R V] :
    MultivariableBijectiveAndoQuestion R V ↔
      ∀ (d : ℕ) (T : Fin d → (V →ₗ[R] V)), (∀ i j, T i ∘ₗ T j = T j ∘ₗ T i) →
        ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module R W) (I : V →ₗ[R] W) (P : W →ₗ[R] V)
          (U : Fin d → (W →ₗ[R] W)),
          IsAlgebraicBijectiveTupleDilation T I P U ∧
            ∀ l : List (Fin d), P ∘ₗ (l.map U).prod ∘ₗ I = (l.map T).prod :=
  Iff.rfl

end QuestionStatements

section BilateralShiftConstruction

variable {R : Type v} {V : Type u} [Ring R] [AddCommGroup V] [Module R V]

/-- Bilateral coordinate shift `R`-linear automorphism along coordinate `i : Fin d` on
`⨁ _ : (Fin d → ℤ), V`, mapping `DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) α x` to
`DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) (α + Pi.single i 1) x`. -/
noncomputable def bilateralShift {d : ℕ} (i : Fin d) :
    (⨁ _ : (Fin d → ℤ), V) ≃ₗ[R] (⨁ _ : (Fin d → ℤ), V) :=
  LinearEquiv.ofLinearMap
    (DirectSum.toModule R (Fin d → ℤ) (⨁ _ : (Fin d → ℤ), V) fun α ↦
      DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) (α + Pi.single i 1))
    (DirectSum.toModule R (Fin d → ℤ) (⨁ _ : (Fin d → ℤ), V) fun α ↦
      DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) (α - Pi.single i 1))
    (DirectSum.linearMap_ext R fun α ↦ LinearMap.ext fun x ↦ by simp)
    (DirectSum.linearMap_ext R fun α ↦ LinearMap.ext fun x ↦ by simp)

/-- Action of `bilateralShift` on a direct-sum summand `DirectSum.lof`. -/
@[simp]
theorem bilateralShift_lof {d : ℕ} (i : Fin d) (α : Fin d → ℤ) (x : V) :
    bilateralShift (R := R) (V := V) i (DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) α x) =
      DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) (α + Pi.single i 1) x := by
  change (DirectSum.toModule R (Fin d → ℤ) (⨁ _ : (Fin d → ℤ), V) fun β ↦
      DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) (β + Pi.single i 1))
      (DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) α x) = _
  simp

/-- Action of `(bilateralShift i).symm` on a direct-sum summand `DirectSum.lof`. -/
@[simp]
theorem bilateralShift_symm_lof {d : ℕ} (i : Fin d) (α : Fin d → ℤ) (x : V) :
    (bilateralShift (R := R) (V := V) i).symm (DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) α x) =
      DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) (α - Pi.single i 1) x := by
  change (DirectSum.toModule R (Fin d → ℤ) (⨁ _ : (Fin d → ℤ), V) fun β ↦
      DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) (β - Pi.single i 1))
      (DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) α x) = _
  simp

/-- Bilateral coordinate shifts along distinct or equal coordinates pairwise commute. -/
theorem bilateralShift_comm {d : ℕ} (i j : Fin d) :
    (bilateralShift (R := R) (V := V) i).toLinearMap ∘ₗ
        (bilateralShift (R := R) (V := V) j).toLinearMap =
      (bilateralShift (R := R) (V := V) j).toLinearMap ∘ₗ
        (bilateralShift (R := R) (V := V) i).toLinearMap := by
  refine DirectSum.linearMap_ext R fun α ↦ LinearMap.ext fun x ↦ ?_
  change bilateralShift (R := R) (V := V) i
      (bilateralShift (R := R) (V := V) j (DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) α x)) =
    bilateralShift (R := R) (V := V) j
      (bilateralShift (R := R) (V := V) i (DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) α x))
  rw [bilateralShift_lof, bilateralShift_lof, bilateralShift_lof, bilateralShift_lof,
    add_right_comm]

/-- Iteration of `bilateralShift i` on `DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) α x`
shifts index `α` by `Pi.single i (n : ℤ)`. -/
theorem pow_bilateralShift_lof {d : ℕ} (i : Fin d) (n : ℕ) (α : Fin d → ℤ) (x : V) :
    ((bilateralShift (R := R) (V := V) i).toLinearMap ^ n)
        (DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) α x) =
      DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) (α + Pi.single i (n : ℤ)) x := by
  induction n generalizing α with
  | zero => simp [Module.End.one_eq_id]
  | succ n ih =>
    rw [Module.End.iterate_succ, LinearMap.comp_apply]
    change ((bilateralShift (R := R) (V := V) i).toLinearMap ^ n)
        (bilateralShift (R := R) (V := V) i (DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) α x)) = _
    rw [bilateralShift_lof, ih, add_assoc, ← Pi.single_add, add_comm (1 : ℤ), ← Nat.cast_succ]

private lemma compPowTuple_bilateralShift_map_lof {d m : ℕ} (g : Fin m → Fin d)
    (e : Fin m → ℕ) (α : Fin d → ℤ) (x : V) :
    compPowTuple (fun j ↦ (bilateralShift (R := R) (V := V) (g j)).toLinearMap) e
        (DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) α x) =
      DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V)
        (α + ∑ j : Fin m, Pi.single (g j) (e j : ℤ)) x := by
  induction m with
  | zero =>
    rw [compPowTuple_zero]
    simp
  | succ m ih =>
    rw [compPowTuple_succ, LinearMap.comp_apply, ih, pow_bilateralShift_lof, add_assoc]
    have hsum : (∑ j : Fin m, (Pi.single (g j.succ) (e j.succ : ℤ) : Fin d → ℤ)) +
        (Pi.single (g 0) (e 0 : ℤ) : Fin d → ℤ) =
          ∑ j : Fin (m + 1), (Pi.single (g j) (e j : ℤ) : Fin d → ℤ) := by
      rw [Fin.sum_univ_succ, add_comm]
    rw [hsum]

/-- Applying `compPowTuple` of the bilateral coordinate shifts to the origin summand
`DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) 0 x` places `x` at lattice point
`fun i ↦ (e i : ℤ)`. -/
theorem compPowTuple_bilateralShift_lof {d : ℕ} (e : Fin d → ℕ) (x : V) :
    compPowTuple (fun i ↦ (bilateralShift (R := R) (V := V) i).toLinearMap) e
        (DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) 0 x) =
      DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) (fun i ↦ (e i : ℤ)) x := by
  have hidx : (0 : Fin d → ℤ) + ∑ j : Fin d, Pi.single j (e j : ℤ) = fun i ↦ (e i : ℤ) := by
    ext i
    simp [Pi.single_apply]
  rw [compPowTuple_bilateralShift_map_lof, hidx]

/-- Non-negative history projection `(⨁ _ : (Fin d → ℤ), V) →ₗ[R] V`, sending
`DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) α x` to `compPowTuple T (fun i ↦ (α i).toNat) x`
when `∀ i, 0 ≤ α i`, and `0` otherwise. -/
noncomputable def tupleHistoryMap {d : ℕ} (T : Fin d → (V →ₗ[R] V)) :
    (⨁ _ : (Fin d → ℤ), V) →ₗ[R] V :=
  DirectSum.toModule R (Fin d → ℤ) V fun α ↦
    if ∀ i, 0 ≤ α i then compPowTuple T (fun i ↦ (α i).toNat) else 0

/-- Equational unfolding of `tupleHistoryMap`. -/
theorem tupleHistoryMap_def {d : ℕ} (T : Fin d → (V →ₗ[R] V)) :
    tupleHistoryMap T = DirectSum.toModule R (Fin d → ℤ) V fun α ↦
      if ∀ i, 0 ≤ α i then compPowTuple T (fun i ↦ (α i).toNat) else 0 :=
  rfl

/-- Evaluation of `tupleHistoryMap` on a direct-sum summand `DirectSum.lof`. -/
@[simp]
theorem tupleHistoryMap_lof {d : ℕ} (T : Fin d → (V →ₗ[R] V)) (α : Fin d → ℤ) (x : V) :
    tupleHistoryMap T (DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) α x) =
      if ∀ i, 0 ≤ α i then compPowTuple T (fun i ↦ (α i).toNat) x else 0 := by
  rw [tupleHistoryMap, DirectSum.toModule_lof]
  split_ifs <;> simp

/-- `tupleHistoryMap` acts as the identity on the origin summand `0`. -/
theorem tupleHistoryMap_lof_zero {d : ℕ} (T : Fin d → (V →ₗ[R] V)) (x : V) :
    tupleHistoryMap T (DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) 0 x) = x := by
  have h0 : (fun _ : Fin d ↦ (0 : ℕ)) = 0 := rfl
  rw [tupleHistoryMap_lof]
  simp [h0]

/-- `tupleHistoryMap` recovers `compPowTuple T e x` on non-negative integer lattice
points `fun i ↦ (e i : ℤ)`. -/
theorem tupleHistoryMap_lof_nat {d : ℕ} (T : Fin d → (V →ₗ[R] V)) (e : Fin d → ℕ) (x : V) :
    tupleHistoryMap T (DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) (fun i ↦ (e i : ℤ)) x) =
      compPowTuple T e x := by
  simp

/-- Explicit `R`-linear shear automorphism on `⨁ _ : (Fin d → ℤ), V` adding the history
projection `tupleHistoryMap T (lof α x)` into the `0`-coordinate for `α ≠ 0`. -/
noncomputable def tupleShearEquiv {d : ℕ} (T : Fin d → (V →ₗ[R] V)) :
    (⨁ _ : (Fin d → ℤ), V) ≃ₗ[R] (⨁ _ : (Fin d → ℤ), V) :=
  LinearEquiv.ofLinearMap
    (DirectSum.toModule R (Fin d → ℤ) (⨁ _ : (Fin d → ℤ), V) fun α ↦
      if α = 0 then DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) 0
      else DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) α +
        DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) 0 ∘ₗ
          tupleHistoryMap T ∘ₗ DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) α)
    (DirectSum.toModule R (Fin d → ℤ) (⨁ _ : (Fin d → ℤ), V) fun α ↦
      if α = 0 then DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) 0
      else DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) α -
        DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) 0 ∘ₗ
          tupleHistoryMap T ∘ₗ DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) α)
    (DirectSum.linearMap_ext R fun α ↦ LinearMap.ext fun x ↦ by
      by_cases hα : α = 0
      · subst hα
        simp
      · simp [hα])
    (DirectSum.linearMap_ext R fun α ↦ LinearMap.ext fun x ↦ by
      by_cases hα : α = 0
      · subst hα
        simp
      · simp [hα])

/-- Action of `tupleShearEquiv` on a direct-sum summand `DirectSum.lof`. -/
theorem tupleShearEquiv_lof {d : ℕ} (T : Fin d → (V →ₗ[R] V)) (α : Fin d → ℤ) (x : V) :
    tupleShearEquiv T (DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) α x) =
      if α = 0 then DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) 0 x
      else DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) α x +
        DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) 0
          (tupleHistoryMap T (DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) α x)) := by
  change (DirectSum.toModule R (Fin d → ℤ) (⨁ _ : (Fin d → ℤ), V) fun β ↦
      if β = 0 then DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) 0
      else DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) β +
        DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) 0 ∘ₗ
          tupleHistoryMap T ∘ₗ DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) β)
      (DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) α x) = _
  rw [DirectSum.toModule_lof]
  split_ifs <;> simp

/-- Action of `(tupleShearEquiv T).symm` on a direct-sum summand `DirectSum.lof`. -/
theorem tupleShearEquiv_symm_lof {d : ℕ} (T : Fin d → (V →ₗ[R] V)) (α : Fin d → ℤ) (x : V) :
    (tupleShearEquiv T).symm (DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) α x) =
      if α = 0 then DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) 0 x
      else DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) α x -
        DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) 0
          (tupleHistoryMap T (DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) α x)) := by
  change (DirectSum.toModule R (Fin d → ℤ) (⨁ _ : (Fin d → ℤ), V) fun β ↦
      if β = 0 then DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) 0
      else DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) β -
        DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) 0 ∘ₗ
          tupleHistoryMap T ∘ₗ DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) β)
      (DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) α x) = _
  rw [DirectSum.toModule_lof]
  split_ifs <;> simp

/-- `tupleShearEquiv` fixes the origin summand `DirectSum.lof ... 0 x`. -/
@[simp]
theorem tupleShearEquiv_lof_zero {d : ℕ} (T : Fin d → (V →ₗ[R] V)) (x : V) :
    tupleShearEquiv T (DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) 0 x) =
      DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) 0 x := by
  simp [tupleShearEquiv_lof]

/-- `(tupleShearEquiv T).symm` fixes the origin summand `DirectSum.lof ... 0 x`. -/
@[simp]
theorem tupleShearEquiv_symm_lof_zero {d : ℕ} (T : Fin d → (V →ₗ[R] V)) (x : V) :
    (tupleShearEquiv T).symm (DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) 0 x) =
      DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) 0 x := by
  simp [tupleShearEquiv_symm_lof]

/-- Composing the coordinate projection `DirectSum.component ... 0` with
`tupleShearEquiv T` recovers `tupleHistoryMap T`. -/
@[simp]
theorem component_zero_comp_tupleShearEquiv {d : ℕ} (T : Fin d → (V →ₗ[R] V)) :
    DirectSum.component R (Fin d → ℤ) (fun _ ↦ V) 0 ∘ₗ (tupleShearEquiv T).toLinearMap =
      tupleHistoryMap T := by
  refine DirectSum.linearMap_ext R fun α ↦ LinearMap.ext fun x ↦ ?_
  change DirectSum.component R (Fin d → ℤ) (fun _ ↦ V) 0
      (tupleShearEquiv T (DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) α x)) =
    tupleHistoryMap T (DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) α x)
  rw [tupleShearEquiv_lof]
  by_cases hα : α = 0
  · subst hα
    simp only [↓reduceIte, DirectSum.component.lof_self, tupleHistoryMap_lof_zero]
  · simp [hα, DirectSum.component.of]

/-- Bijective conjugate shift operator for coordinate `i : Fin d` on `⨁ _ : (Fin d → ℤ), V`,
defined by conjugating `bilateralShift i` with `tupleShearEquiv T`. -/
noncomputable def bijectiveTupleOp {d : ℕ} (T : Fin d → (V →ₗ[R] V)) (i : Fin d) :
    (⨁ _ : (Fin d → ℤ), V) →ₗ[R] (⨁ _ : (Fin d → ℤ), V) :=
  (tupleShearEquiv T).toLinearMap ∘ₗ (bilateralShift i).toLinearMap ∘ₗ
    (tupleShearEquiv T).symm.toLinearMap

/-- Equational unfolding of `bijectiveTupleOp`. -/
theorem bijectiveTupleOp_def {d : ℕ} (T : Fin d → (V →ₗ[R] V)) (i : Fin d) :
    bijectiveTupleOp T i = (tupleShearEquiv T).toLinearMap ∘ₗ (bilateralShift i).toLinearMap ∘ₗ
      (tupleShearEquiv T).symm.toLinearMap :=
  rfl

/-- Each operator `bijectiveTupleOp T i` is bijective. -/
theorem bijective_bijectiveTupleOp {d : ℕ} (T : Fin d → (V →ₗ[R] V)) (i : Fin d) :
    Function.Bijective (bijectiveTupleOp T i) :=
  (tupleShearEquiv T).bijective.comp
    ((bilateralShift (R := R) (V := V) i).bijective.comp (tupleShearEquiv T).symm.bijective)

/-- The operators `bijectiveTupleOp T i` pairwise commute. -/
theorem bijectiveTupleOp_comm {d : ℕ} (T : Fin d → (V →ₗ[R] V)) (i j : Fin d) :
    bijectiveTupleOp T i ∘ₗ bijectiveTupleOp T j =
      bijectiveTupleOp T j ∘ₗ bijectiveTupleOp T i := by
  simp only [bijectiveTupleOp]
  refine LinearMap.ext fun y ↦ ?_
  have h := DFunLike.congr_fun (bilateralShift_comm (R := R) (V := V) i j)
    ((tupleShearEquiv T).symm y)
  simpa [LinearMap.comp_apply] using congrArg (tupleShearEquiv T) h

/-- The bilateral-shift conjugation `bijectiveTupleOp T` forms a bijective algebraic
tuple dilation of `T : Fin d → (V →ₗ[R] V)` on `⨁ _ : (Fin d → ℤ), V` with respect to the
origin inclusion `DirectSum.lof ... 0` and projection `DirectSum.component ... 0`. -/
theorem isAlgebraicBijectiveTupleDilation_bijectiveTupleOp {d : ℕ}
    (T : Fin d → (V →ₗ[R] V)) :
    IsAlgebraicBijectiveTupleDilation T
      (DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) 0)
      (DirectSum.component R (Fin d → ℤ) (fun _ ↦ V) 0)
      (bijectiveTupleOp T) := by
  have hPI : DirectSum.component R (Fin d → ℤ) (fun _ ↦ V) 0 ∘ₗ
      DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) 0 = LinearMap.id := by
    ext x
    simp
  refine ⟨?_, hPI, bijective_bijectiveTupleOp T, bijectiveTupleOp_comm T, fun e ↦ ?_⟩
  · exact Function.LeftInverse.injective (g := DirectSum.component R (Fin d → ℤ) (fun _ ↦ V) 0)
      fun x ↦ by simp
  · ext x
    have hconj :
        compPowTuple (bijectiveTupleOp T) e =
          (tupleShearEquiv T).toLinearMap ∘ₗ
            compPowTuple (fun i ↦ (bilateralShift (R := R) (V := V) i).toLinearMap) e ∘ₗ
              (tupleShearEquiv T).symm.toLinearMap :=
      compPowTuple_conj (tupleShearEquiv T)
        (fun i ↦ (bilateralShift (R := R) (V := V) i).toLinearMap) e
    have hlhs :
        (DirectSum.component R (Fin d → ℤ) (fun _ ↦ V) 0 ∘ₗ
            compPowTuple (bijectiveTupleOp T) e ∘ₗ
            DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) 0) x =
          DirectSum.component R (Fin d → ℤ) (fun _ ↦ V) 0
            ((tupleShearEquiv T)
              (compPowTuple (fun i ↦ (bilateralShift (R := R) (V := V) i).toLinearMap) e
                ((tupleShearEquiv T).symm
                  (DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) 0 x)))) := by
      simp [hconj, LinearMap.comp_apply]
    rw [hlhs, tupleShearEquiv_symm_lof_zero, compPowTuple_bilateralShift_lof]
    have hcomp := DFunLike.congr_fun (component_zero_comp_tupleShearEquiv T)
      (DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) (fun i ↦ (e i : ℤ)) x)
    change DirectSum.component R (Fin d → ℤ) (fun _ ↦ V) 0
        ((tupleShearEquiv T)
          (DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) (fun i ↦ (e i : ℤ)) x)) =
      tupleHistoryMap T (DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) (fun i ↦ (e i : ℤ)) x) at hcomp
    rw [hcomp, tupleHistoryMap_lof_nat]

end BilateralShiftConstruction

section AffirmativeResolutions

variable {R : Type v} {V : Type u} [Ring R] [AddCommGroup V] [Module R V]

/-- **Affirmative constructive resolution of the multivariable bijective And\^o dilation
question** over an arbitrary ring `R` and module `V`. -/
theorem multivariable_bijective_ando_dilation :
    MultivariableBijectiveAndoQuestion R V := by
  intro d T hcomm
  have hU := isAlgebraicBijectiveTupleDilation_bijectiveTupleOp T
  exact ⟨⨁ _ : (Fin d → ℤ), V, inferInstance, inferInstance,
    DirectSum.lof R (Fin d → ℤ) (fun _ ↦ V) 0,
    DirectSum.component R (Fin d → ℤ) (fun _ ↦ V) 0,
    bijectiveTupleOp T, hU, hU.toIsAlgebraicTupleDilation.prod_list_eq hcomm⟩

/-- **Affirmative constructive resolution of the multivariable algebraic And\^o dilation
question** over an arbitrary ring `R` and module `V`. -/
theorem multivariable_algebraic_ando_dilation :
    MultivariableAlgebraicAndoQuestion R V := by
  intro d T hcomm
  obtain ⟨W, _, _, I, P, U, hU, hprod⟩ := multivariable_bijective_ando_dilation d T hcomm
  exact ⟨W, inferInstance, inferInstance, I, P, U, hU.toIsAlgebraicTupleDilation, hprod⟩

/-- **Affirmative constructive resolution of the Krishna--Johnson bijective algebraic And\^o
dilation question** over an arbitrary ring `R` and module `V`, obtained by specializing `d = 2` via
`isAlgebraicBijectiveTupleDilation_fin_two_iff`. -/
theorem krishnaJohnson_bijective_ando_dilation :
    KrishnaJohnsonBijectiveAndoQuestion R V := by
  intro T S hcomm
  let TS : Fin 2 → (V →ₗ[R] V) := ![T, S]
  have hTScomm : ∀ i j : Fin 2, TS i ∘ₗ TS j = TS j ∘ₗ TS i := by
    intro i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact hcomm
    | ⟨1, _⟩, ⟨0, _⟩ => exact hcomm.symm
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
  obtain ⟨W, _, _, I, P, U, hU, hprod⟩ := multivariable_bijective_ando_dilation 2 TS hTScomm
  have hfin2 : U = ![U 0, U 1] := by
    ext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  refine ⟨W, inferInstance, inferInstance, I, P, U 0, U 1, ?_, fun l ↦ ?_⟩
  · simpa [TS] using (isAlgebraicBijectiveTupleDilation_fin_two_iff TS I P U).mp hU
  · simpa [TS, ← hfin2] using hprod l

end AffirmativeResolutions

section Witness

/-- Upper-triangular `2 × 2` Toeplitz `ℚ`-linear endomorphism `v ↦ ![a * v 0 + b * v 1, a * v 1]`
on `Fin 2 → ℚ`. -/
def upperToeplitzFin2 (a b : ℚ) : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearMap.pi
    ![a • LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0 +
        b • LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1,
      a • LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1]

/-- Definitional unfolding of `upperToeplitzFin2`. -/
theorem upperToeplitzFin2_def (a b : ℚ) :
    upperToeplitzFin2 a b =
      LinearMap.pi
        ![a • LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0 +
            b • LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1,
          a • LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1] :=
  rfl

/-- Pointwise evaluation of `upperToeplitzFin2`. -/
@[simp]
theorem upperToeplitzFin2_apply (a b : ℚ) (v : Fin 2 → ℚ) :
    upperToeplitzFin2 a b v = ![a * v 0 + b * v 1, a * v 1] := by
  refine funext <| Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
    simp [upperToeplitzFin2, smul_eq_mul]

/-- Composition law for `upperToeplitzFin2` operators. -/
theorem upperToeplitzFin2_comp (a b c d : ℚ) :
    upperToeplitzFin2 a b ∘ₗ upperToeplitzFin2 c d =
      upperToeplitzFin2 (a * c) (a * d + b * c) := by
  refine LinearMap.ext fun v ↦ funext <| Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
    simp [LinearMap.comp_apply] <;> ring

private lemma upperToeplitzFin2_not_scalar (a b : ℚ) (hb : b ≠ 0) :
    ¬ ∃ c : ℚ, upperToeplitzFin2 a b = c • LinearMap.id := by
  rintro ⟨c, hc⟩
  have h0 : b = 0 := by
    have hv := congrArg (fun f : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) ↦ f ![0, 1] 0) hc
    simpa using hv
  exact hb h0

/-- Concrete `d = 3` non-vacuous witness on `Fin 2 → ℚ` for three pairwise commuting, pairwise
distinct, non-scalar upper-triangular Toeplitz operators (with the first operator non-injective),
dilated to three pairwise commuting bijective operators. -/
theorem multivariable_bijective_witness_fin2_rat :
    let T : Fin 3 → ((Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) :=
      ![upperToeplitzFin2 0 1, upperToeplitzFin2 2 1, upperToeplitzFin2 3 (-1)]
    (∀ i j : Fin 3, T i ∘ₗ T j = T j ∘ₗ T i) ∧
    (∀ i : Fin 3, ¬ ∃ c : ℚ, T i = c • LinearMap.id) ∧
    (∀ i j : Fin 3, i ≠ j → T i ≠ T j) ∧
    ¬ Function.Injective (T 0) ∧
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W) (I : (Fin 2 → ℚ) →ₗ[ℚ] W)
      (P : W →ₗ[ℚ] (Fin 2 → ℚ)) (U : Fin 3 → (W →ₗ[ℚ] W)),
      IsAlgebraicBijectiveTupleDilation T I P U ∧
        ∀ l : List (Fin 3), P ∘ₗ (l.map U).prod ∘ₗ I = (l.map T).prod := by
  intro T
  have hT : ∀ i : Fin 3, ∃ a b : ℚ, T i = upperToeplitzFin2 a b := by
    intro i
    fin_cases i
    · exact ⟨0, 1, rfl⟩
    · exact ⟨2, 1, rfl⟩
    · exact ⟨3, -1, rfl⟩
  have hcomm : ∀ i j : Fin 3, T i ∘ₗ T j = T j ∘ₗ T i := by
    intro i j
    obtain ⟨a, b, hi⟩ := hT i
    obtain ⟨c, d, hj⟩ := hT j
    rw [hi, hj, upperToeplitzFin2_comp, upperToeplitzFin2_comp]
    congr 1 <;> ring
  refine ⟨hcomm, ?_, ?_, ?_, multivariable_bijective_ando_dilation 3 T hcomm⟩
  · intro i
    fin_cases i
    · exact upperToeplitzFin2_not_scalar 0 1 one_ne_zero
    · exact upperToeplitzFin2_not_scalar 2 1 one_ne_zero
    · exact upperToeplitzFin2_not_scalar 3 (-1) (by norm_num)
  · intro i j hij heq
    have h0 := congrArg (fun f : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) ↦ f ![1, 0] 0) heq
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hij rfl
      | (change (upperToeplitzFin2 _ _) ![1, 0] 0 = (upperToeplitzFin2 _ _) ![1, 0] 0 at h0;
         simp at h0)
  · intro hinj
    have h01 : T 0 ![1, 0] = T 0 ![0, 0] := by
      change upperToeplitzFin2 0 1 ![1, 0] = upperToeplitzFin2 0 1 ![0, 0]
      simp
    have hne : (![1, 0] : Fin 2 → ℚ) ≠ ![0, 0] := by
      intro h
      have h0 := congrArg (fun v : Fin 2 → ℚ ↦ v 0) h
      simp at h0
    exact hne (hinj h01)

end Witness

end Papers.arxiv_2210_11310
