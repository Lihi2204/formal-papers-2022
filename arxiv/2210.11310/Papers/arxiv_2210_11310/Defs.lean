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

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Module.LinearMap.End

/-!
# Algebraic Dilation Predicates and Tuple Products (`arXiv:2210.11310`)

This module defines the core algebraic operator dilation predicates and multivariable power-product
API over general modules `[Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]`,
following K. Mahesh Krishna, *Algebraic And\^o Dilation*
(`ANDO.tex`).

## Main declarations

* **Single-operator algebraic dilations**:
  - `Papers.arxiv_2210_11310.IsAlgebraicDilation`,
    `Papers.arxiv_2210_11310.isAlgebraicDilation_def`,
    `Papers.arxiv_2210_11310.isAlgebraicDilation_iff`,
    `Papers.arxiv_2210_11310.IsAlgebraicDilation.injective_incl`,
    `Papers.arxiv_2210_11310.IsAlgebraicDilation.proj_comp_incl`,
    `Papers.arxiv_2210_11310.IsAlgebraicDilation.isIdempotentElem_comp`,
    `Papers.arxiv_2210_11310.IsAlgebraicDilation.surjective_proj`,
    `Papers.arxiv_2210_11310.IsAlgebraicDilation.injective_op`,
    `Papers.arxiv_2210_11310.IsAlgebraicDilation.dilation_eq`,
    `Papers.arxiv_2210_11310.IsAlgebraicDilation.dilation_apply`,
    `Papers.arxiv_2210_11310.IsAlgebraicDilation.congr`,
    `Papers.arxiv_2210_11310.isAlgebraicDilation_congr_iff`.
* **Two-operator algebraic And\^o dilations**:
  - `Papers.arxiv_2210_11310.IsAlgebraicAndoDilation`,
    `Papers.arxiv_2210_11310.isAlgebraicAndoDilation_def`,
    `Papers.arxiv_2210_11310.isAlgebraicAndoDilation_iff`,
    `Papers.arxiv_2210_11310.IsAlgebraicAndoDilation.injective_incl`,
    `Papers.arxiv_2210_11310.IsAlgebraicAndoDilation.proj_comp_incl`,
    `Papers.arxiv_2210_11310.IsAlgebraicAndoDilation.isIdempotentElem_comp`,
    `Papers.arxiv_2210_11310.IsAlgebraicAndoDilation.surjective_proj`,
    `Papers.arxiv_2210_11310.IsAlgebraicAndoDilation.injective_left`,
    `Papers.arxiv_2210_11310.IsAlgebraicAndoDilation.injective_right`,
    `Papers.arxiv_2210_11310.IsAlgebraicAndoDilation.commute`,
    `Papers.arxiv_2210_11310.IsAlgebraicAndoDilation.dilation_eq`,
    `Papers.arxiv_2210_11310.IsAlgebraicAndoDilation.dilation_apply`,
    `Papers.arxiv_2210_11310.IsAlgebraicAndoDilation.dilation_symm_eq`,
    `Papers.arxiv_2210_11310.IsAlgebraicAndoDilation.symm`,
    `Papers.arxiv_2210_11310.IsAlgebraicAndoDilation.toIsAlgebraicDilation_left`,
    `Papers.arxiv_2210_11310.IsAlgebraicAndoDilation.toIsAlgebraicDilation_right`,
    `Papers.arxiv_2210_11310.IsAlgebraicAndoDilation.congr`,
    `Papers.arxiv_2210_11310.isAlgebraicAndoDilation_congr_iff`.
* **Bijective algebraic And\^o dilations**:
  - `Papers.arxiv_2210_11310.IsAlgebraicBijectiveAndoDilation`,
    `Papers.arxiv_2210_11310.isAlgebraicBijectiveAndoDilation_def`,
    `Papers.arxiv_2210_11310.isAlgebraicBijectiveAndoDilation_iff`,
    `Papers.arxiv_2210_11310.IsAlgebraicBijectiveAndoDilation.toIsAlgebraicAndoDilation`,
    `Papers.arxiv_2210_11310.IsAlgebraicBijectiveAndoDilation.bijective_left`,
    `Papers.arxiv_2210_11310.IsAlgebraicBijectiveAndoDilation.bijective_right`,
    `Papers.arxiv_2210_11310.IsAlgebraicBijectiveAndoDilation.symm`,
    `Papers.arxiv_2210_11310.IsAlgebraicBijectiveAndoDilation.congr`.
* **Multivariable tuple products and dilations**:
  - `Papers.arxiv_2210_11310.compPowTuple`,
    `Papers.arxiv_2210_11310.compPowTuple_zero`,
    `Papers.arxiv_2210_11310.compPowTuple_succ`,
    `Papers.arxiv_2210_11310.compPowTuple_zero_exp`,
    `Papers.arxiv_2210_11310.compPowTuple_single`,
    `Papers.arxiv_2210_11310.compPowTuple_add`,
    `Papers.arxiv_2210_11310.compPowTuple_fin_two`,
    `Papers.arxiv_2210_11310.compPowTuple_count`,
    `Papers.arxiv_2210_11310.compPowTuple_conj`.
  - `Papers.arxiv_2210_11310.IsAlgebraicTupleDilation`,
    `Papers.arxiv_2210_11310.isAlgebraicTupleDilation_def`,
    `Papers.arxiv_2210_11310.isAlgebraicTupleDilation_iff`,
    `Papers.arxiv_2210_11310.isAlgebraicTupleDilation_fin_two_iff`,
    `Papers.arxiv_2210_11310.IsAlgebraicTupleDilation.toIsAlgebraicDilation`,
    `Papers.arxiv_2210_11310.IsAlgebraicTupleDilation.prod_list_eq`,
    `Papers.arxiv_2210_11310.IsAlgebraicTupleDilation.congr`.
  - `Papers.arxiv_2210_11310.IsAlgebraicBijectiveTupleDilation`,
    `Papers.arxiv_2210_11310.isAlgebraicBijectiveTupleDilation_def`,
    `Papers.arxiv_2210_11310.isAlgebraicBijectiveTupleDilation_iff`,
    `Papers.arxiv_2210_11310.IsAlgebraicBijectiveTupleDilation.toIsAlgebraicTupleDilation`,
    `Papers.arxiv_2210_11310.isAlgebraicBijectiveTupleDilation_fin_two_iff`,
    `Papers.arxiv_2210_11310.IsAlgebraicBijectiveTupleDilation.congr`.

## Source correspondence

* `ANDO.tex` (`arXiv:2210.11310`):
  - Section 1: motivation for algebraic and
    bijective commuting dilations (`IsAlgebraicAndoDilation`,
    `IsAlgebraicBijectiveAndoDilation`).
  - Section 2: single-variable and
    bivariate algebraic dilation equations (`IsAlgebraicDilation`, `IsAlgebraicAndoDilation`).
  - Section 2 (multivariable and bijective open questions): tuple dilation products and
    predicates (`compPowTuple`, `IsAlgebraicTupleDilation`,
    `IsAlgebraicBijectiveTupleDilation`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_11310

universe u v w w'

section Helpers

private lemma conj_pow_eq {R : Type v} {W : Type w} {W' : Type w'}
    [Ring R] [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W']
    (e : W ≃ₗ[R] W') (U : W →ₗ[R] W) (n : ℕ) :
    (e.toLinearMap ∘ₗ U ∘ₗ e.symm.toLinearMap) ^ n =
      e.toLinearMap ∘ₗ (U ^ n) ∘ₗ e.symm.toLinearMap := by
  induction n with
  | zero =>
    ext x
    change x = e (e.symm x)
    simp
  | succ n ih =>
    rw [Module.End.iterate_succ, ih]
    ext x
    simp [LinearMap.comp_apply, Module.End.iterate_succ]

end Helpers

section AlgebraicDilation

variable {R : Type v} {V : Type u} {W : Type w}
variable [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- An endomorphism `U : W →ₗ[R] W` together with an `R`-linear inclusion `I : V →ₗ[R] W` and
projection `P : W →ₗ[R] V` forms an *algebraic dilation* of `T : V →ₗ[R] V` if `I` is injective,
`P ∘ₗ I = LinearMap.id`, `U` is injective, and `P ∘ₗ (U ^ n) ∘ₗ I = T ^ n` for all `n : ℕ`. -/
def IsAlgebraicDilation (T : V →ₗ[R] V) (I : V →ₗ[R] W) (P : W →ₗ[R] V)
    (U : W →ₗ[R] W) : Prop :=
  Function.Injective I ∧ P ∘ₗ I = LinearMap.id ∧ Function.Injective U ∧
    ∀ n : ℕ, P ∘ₗ (U ^ n) ∘ₗ I = T ^ n

/-- Equational unfolding of `IsAlgebraicDilation`. -/
theorem isAlgebraicDilation_def (T : V →ₗ[R] V) (I : V →ₗ[R] W) (P : W →ₗ[R] V)
    (U : W →ₗ[R] W) :
    IsAlgebraicDilation T I P U =
      (Function.Injective I ∧ P ∘ₗ I = LinearMap.id ∧ Function.Injective U ∧
        ∀ n : ℕ, P ∘ₗ (U ^ n) ∘ₗ I = T ^ n) :=
  rfl

/-- Unfolding equivalence for `IsAlgebraicDilation`. -/
@[simp, grind =]
theorem isAlgebraicDilation_iff {T : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V}
    {U : W →ₗ[R] W} :
    IsAlgebraicDilation T I P U ↔
      Function.Injective I ∧ P ∘ₗ I = LinearMap.id ∧ Function.Injective U ∧
        ∀ n : ℕ, P ∘ₗ (U ^ n) ∘ₗ I = T ^ n :=
  Iff.rfl

namespace IsAlgebraicDilation

/-- Injectivity of the inclusion map `I` in an algebraic dilation. -/
theorem injective_incl {T : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V} {U : W →ₗ[R] W}
    (h : IsAlgebraicDilation T I P U) : Function.Injective I :=
  h.1

/-- Left-inverse identity `P ∘ₗ I = LinearMap.id` in an algebraic dilation. -/
theorem proj_comp_incl {T : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V} {U : W →ₗ[R] W}
    (h : IsAlgebraicDilation T I P U) : P ∘ₗ I = LinearMap.id :=
  h.2.1

/-- The induced endomorphism `I ∘ₗ P` on `W` is idempotent. -/
theorem isIdempotentElem_comp {T : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V} {U : W →ₗ[R] W}
    (h : IsAlgebraicDilation T I P U) : IsIdempotentElem (I ∘ₗ P) := by
  change (I ∘ₗ P) ∘ₗ (I ∘ₗ P) = I ∘ₗ P
  rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc P I P, h.proj_comp_incl, LinearMap.id_comp]

/-- Surjectivity of the projection map `P` in an algebraic dilation. -/
theorem surjective_proj {T : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V} {U : W →ₗ[R] W}
    (h : IsAlgebraicDilation T I P U) : Function.Surjective P :=
  LinearMap.surjective_of_comp_eq_id I P h.proj_comp_incl

/-- Injectivity of the dilated operator `U` in an algebraic dilation. -/
theorem injective_op {T : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V} {U : W →ₗ[R] W}
    (h : IsAlgebraicDilation T I P U) : Function.Injective U :=
  h.2.2.1

/-- The power dilation identity `P ∘ₗ (U ^ n) ∘ₗ I = T ^ n` for `n : ℕ`. -/
theorem dilation_eq {T : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V} {U : W →ₗ[R] W}
    (h : IsAlgebraicDilation T I P U) (n : ℕ) : P ∘ₗ (U ^ n) ∘ₗ I = T ^ n :=
  h.2.2.2 n

/-- Pointwise power dilation identity `P ((U ^ n) (I x)) = (T ^ n) x`. -/
theorem dilation_apply {T : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V} {U : W →ₗ[R] W}
    (h : IsAlgebraicDilation T I P U) (n : ℕ) (x : V) : P ((U ^ n) (I x)) = (T ^ n) x := by
  simpa [LinearMap.comp_apply] using DFunLike.congr_fun (h.dilation_eq n) x

/-- Transport an algebraic dilation along an `R`-linear equivalence `e : W ≃ₗ[R] W'`. -/
theorem congr {W' : Type w'} [AddCommGroup W'] [Module R W']
    {T : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V} {U : W →ₗ[R] W}
    (h : IsAlgebraicDilation T I P U) (e : W ≃ₗ[R] W') :
    IsAlgebraicDilation T (e.toLinearMap ∘ₗ I) (P ∘ₗ e.symm.toLinearMap)
      (e.toLinearMap ∘ₗ U ∘ₗ e.symm.toLinearMap) := by
  refine ⟨e.injective.comp h.injective_incl, ?_,
    e.injective.comp (h.injective_op.comp e.symm.injective), ?_⟩
  · ext x
    simpa [LinearMap.comp_apply] using DFunLike.congr_fun h.proj_comp_incl x
  · intro n
    rw [conj_pow_eq]
    ext x
    simpa [LinearMap.comp_apply] using h.dilation_apply n x

end IsAlgebraicDilation

/-- Invariance of `IsAlgebraicDilation` under conjugation by `e : W ≃ₗ[R] W'`. -/
theorem isAlgebraicDilation_congr_iff {W' : Type w'} [AddCommGroup W'] [Module R W']
    {T : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V} {U : W →ₗ[R] W} (e : W ≃ₗ[R] W') :
    IsAlgebraicDilation T (e.toLinearMap ∘ₗ I) (P ∘ₗ e.symm.toLinearMap)
      (e.toLinearMap ∘ₗ U ∘ₗ e.symm.toLinearMap) ↔ IsAlgebraicDilation T I P U := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.congr e⟩
  simpa [LinearMap.comp_assoc] using h.congr e.symm

/-- A commuting pair of endomorphisms `U, Vop : W →ₗ[R] W` together with an `R`-linear inclusion
`I : V →ₗ[R] W` and projection `P : W →ₗ[R] V` forms an *algebraic And\^o dilation* of
`(T, S)` if `I`, `U`, `Vop` are injective, `P ∘ₗ I = LinearMap.id`, `U ∘ₗ Vop = Vop ∘ₗ U`, and
`P ∘ₗ ((U ^ n) ∘ₗ (Vop ^ m)) ∘ₗ I = (T ^ n) ∘ₗ (S ^ m)` for all `n, m : ℕ`. -/
def IsAlgebraicAndoDilation (T S : V →ₗ[R] V) (I : V →ₗ[R] W) (P : W →ₗ[R] V)
    (U Vop : W →ₗ[R] W) : Prop :=
  Function.Injective I ∧ P ∘ₗ I = LinearMap.id ∧ Function.Injective U ∧
    Function.Injective Vop ∧ U ∘ₗ Vop = Vop ∘ₗ U ∧
    ∀ n m : ℕ, P ∘ₗ ((U ^ n) ∘ₗ (Vop ^ m)) ∘ₗ I = (T ^ n) ∘ₗ (S ^ m)

/-- Equational unfolding of `IsAlgebraicAndoDilation`. -/
theorem isAlgebraicAndoDilation_def (T S : V →ₗ[R] V) (I : V →ₗ[R] W) (P : W →ₗ[R] V)
    (U Vop : W →ₗ[R] W) :
    IsAlgebraicAndoDilation T S I P U Vop =
      (Function.Injective I ∧ P ∘ₗ I = LinearMap.id ∧ Function.Injective U ∧
        Function.Injective Vop ∧ U ∘ₗ Vop = Vop ∘ₗ U ∧
        ∀ n m : ℕ, P ∘ₗ ((U ^ n) ∘ₗ (Vop ^ m)) ∘ₗ I = (T ^ n) ∘ₗ (S ^ m)) :=
  rfl

/-- Unfolding equivalence for `IsAlgebraicAndoDilation`. -/
@[simp, grind =]
theorem isAlgebraicAndoDilation_iff {T S : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V}
    {U Vop : W →ₗ[R] W} :
    IsAlgebraicAndoDilation T S I P U Vop ↔
      Function.Injective I ∧ P ∘ₗ I = LinearMap.id ∧ Function.Injective U ∧
        Function.Injective Vop ∧ U ∘ₗ Vop = Vop ∘ₗ U ∧
        ∀ n m : ℕ, P ∘ₗ ((U ^ n) ∘ₗ (Vop ^ m)) ∘ₗ I = (T ^ n) ∘ₗ (S ^ m) :=
  Iff.rfl

namespace IsAlgebraicAndoDilation

/-- Injectivity of the inclusion map `I` in an algebraic And\^o dilation. -/
theorem injective_incl {T S : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V} {U Vop : W →ₗ[R] W}
    (h : IsAlgebraicAndoDilation T S I P U Vop) : Function.Injective I :=
  h.1

/-- Left-inverse identity `P ∘ₗ I = LinearMap.id` in an algebraic And\^o dilation. -/
theorem proj_comp_incl {T S : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V} {U Vop : W →ₗ[R] W}
    (h : IsAlgebraicAndoDilation T S I P U Vop) : P ∘ₗ I = LinearMap.id :=
  h.2.1

/-- The induced endomorphism `I ∘ₗ P` on `W` is idempotent. -/
theorem isIdempotentElem_comp {T S : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V}
    {U Vop : W →ₗ[R] W} (h : IsAlgebraicAndoDilation T S I P U Vop) :
    IsIdempotentElem (I ∘ₗ P) := by
  change (I ∘ₗ P) ∘ₗ (I ∘ₗ P) = I ∘ₗ P
  rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc P I P, h.proj_comp_incl, LinearMap.id_comp]

/-- Surjectivity of the projection map `P` in an algebraic And\^o dilation. -/
theorem surjective_proj {T S : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V} {U Vop : W →ₗ[R] W}
    (h : IsAlgebraicAndoDilation T S I P U Vop) : Function.Surjective P :=
  LinearMap.surjective_of_comp_eq_id I P h.proj_comp_incl

/-- Injectivity of the first dilated operator `U` in an algebraic And\^o dilation. -/
theorem injective_left {T S : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V} {U Vop : W →ₗ[R] W}
    (h : IsAlgebraicAndoDilation T S I P U Vop) : Function.Injective U :=
  h.2.2.1

/-- Injectivity of the second dilated operator `Vop` in an algebraic And\^o dilation. -/
theorem injective_right {T S : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V} {U Vop : W →ₗ[R] W}
    (h : IsAlgebraicAndoDilation T S I P U Vop) : Function.Injective Vop :=
  h.2.2.2.1

/-- Commutativity `U ∘ₗ Vop = Vop ∘ₗ U` of the dilated operators. -/
theorem commute {T S : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V} {U Vop : W →ₗ[R] W}
    (h : IsAlgebraicAndoDilation T S I P U Vop) : U ∘ₗ Vop = Vop ∘ₗ U :=
  h.2.2.2.2.1

/-- Bivariate power dilation identity
`P ∘ₗ ((U ^ n) ∘ₗ (Vop ^ m)) ∘ₗ I = (T ^ n) ∘ₗ (S ^ m)`. -/
theorem dilation_eq {T S : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V} {U Vop : W →ₗ[R] W}
    (h : IsAlgebraicAndoDilation T S I P U Vop) (n m : ℕ) :
    P ∘ₗ ((U ^ n) ∘ₗ (Vop ^ m)) ∘ₗ I = (T ^ n) ∘ₗ (S ^ m) :=
  h.2.2.2.2.2 n m

/-- Pointwise bivariate dilation identity
`P ((U ^ n) ((Vop ^ m) (I x))) = (T ^ n) ((S ^ m) x)`. -/
theorem dilation_apply {T S : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V} {U Vop : W →ₗ[R] W}
    (h : IsAlgebraicAndoDilation T S I P U Vop) (n m : ℕ) (x : V) :
    P ((U ^ n) ((Vop ^ m) (I x))) = (T ^ n) ((S ^ m) x) := by
  simpa [LinearMap.comp_apply] using DFunLike.congr_fun (h.dilation_eq n m) x

/-- Symmetry of `IsAlgebraicAndoDilation` when `T` and `S` commute (`T ∘ₗ S = S ∘ₗ T`),
swapping `(T, U)` with `(S, Vop)`. -/
theorem symm {T S : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V} {U Vop : W →ₗ[R] W}
    (h : IsAlgebraicAndoDilation T S I P U Vop) (hTS : T ∘ₗ S = S ∘ₗ T) :
    IsAlgebraicAndoDilation S T I P Vop U := by
  refine ⟨h.injective_incl, h.proj_comp_incl, h.injective_right, h.injective_left,
    h.commute.symm, fun n m ↦ ?_⟩
  have hUV : (Vop ^ n) ∘ₗ (U ^ m) = (U ^ m) ∘ₗ (Vop ^ n) := by
    change Vop ^ n * U ^ m = U ^ m * Vop ^ n
    exact (Commute.pow_pow h.commute m n).symm
  have hTS' : (T ^ m) ∘ₗ (S ^ n) = (S ^ n) ∘ₗ (T ^ m) := by
    change T ^ m * S ^ n = S ^ n * T ^ m
    exact Commute.pow_pow hTS m n
  rw [hUV, h.dilation_eq m n, hTS']

/-- Swapped bivariate power dilation identity
`P ∘ₗ ((Vop ^ m) ∘ₗ (U ^ n)) ∘ₗ I = (S ^ m) ∘ₗ (T ^ n)` when `T` and `S` commute. -/
theorem dilation_symm_eq {T S : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V}
    {U Vop : W →ₗ[R] W} (h : IsAlgebraicAndoDilation T S I P U Vop)
    (hTS : T ∘ₗ S = S ∘ₗ T) (m n : ℕ) :
    P ∘ₗ ((Vop ^ m) ∘ₗ (U ^ n)) ∘ₗ I = (S ^ m) ∘ₗ (T ^ n) :=
  (h.symm hTS).dilation_eq m n

/-- Restricting an algebraic And\^o dilation of `(T, S)` to the first operator `T` gives an
algebraic dilation of `T`. -/
theorem toIsAlgebraicDilation_left {T S : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V}
    {U Vop : W →ₗ[R] W} (h : IsAlgebraicAndoDilation T S I P U Vop) :
    IsAlgebraicDilation T I P U := by
  refine ⟨h.injective_incl, h.proj_comp_incl, h.injective_left, fun n ↦ ?_⟩
  simpa [pow_zero, Module.End.one_eq_id] using h.dilation_eq n 0

/-- Restricting an algebraic And\^o dilation of `(T, S)` to the second operator `S` gives an
algebraic dilation of `S`. -/
theorem toIsAlgebraicDilation_right {T S : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V}
    {U Vop : W →ₗ[R] W} (h : IsAlgebraicAndoDilation T S I P U Vop) :
    IsAlgebraicDilation S I P Vop := by
  refine ⟨h.injective_incl, h.proj_comp_incl, h.injective_right, fun m ↦ ?_⟩
  simpa [pow_zero, Module.End.one_eq_id] using h.dilation_eq 0 m

/-- Transport an algebraic And\^o dilation along an `R`-linear equivalence `e : W ≃ₗ[R] W'`. -/
theorem congr {W' : Type w'} [AddCommGroup W'] [Module R W']
    {T S : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V} {U Vop : W →ₗ[R] W}
    (h : IsAlgebraicAndoDilation T S I P U Vop) (e : W ≃ₗ[R] W') :
    IsAlgebraicAndoDilation T S (e.toLinearMap ∘ₗ I) (P ∘ₗ e.symm.toLinearMap)
      (e.toLinearMap ∘ₗ U ∘ₗ e.symm.toLinearMap)
      (e.toLinearMap ∘ₗ Vop ∘ₗ e.symm.toLinearMap) := by
  refine ⟨e.injective.comp h.injective_incl, ?_,
    e.injective.comp (h.injective_left.comp e.symm.injective),
    e.injective.comp (h.injective_right.comp e.symm.injective), ?_, fun n m ↦ ?_⟩
  · ext x
    simpa [LinearMap.comp_apply] using DFunLike.congr_fun h.proj_comp_incl x
  · ext x
    simpa [LinearMap.comp_apply] using
      DFunLike.congr_fun h.commute (e.symm x)
  · rw [conj_pow_eq, conj_pow_eq]
    ext x
    simpa [LinearMap.comp_apply] using h.dilation_apply n m x

end IsAlgebraicAndoDilation

/-- Invariance of `IsAlgebraicAndoDilation` under conjugation by `e : W ≃ₗ[R] W'`. -/
theorem isAlgebraicAndoDilation_congr_iff {W' : Type w'} [AddCommGroup W'] [Module R W']
    {T S : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V} {U Vop : W →ₗ[R] W} (e : W ≃ₗ[R] W') :
    IsAlgebraicAndoDilation T S (e.toLinearMap ∘ₗ I) (P ∘ₗ e.symm.toLinearMap)
      (e.toLinearMap ∘ₗ U ∘ₗ e.symm.toLinearMap)
      (e.toLinearMap ∘ₗ Vop ∘ₗ e.symm.toLinearMap) ↔
      IsAlgebraicAndoDilation T S I P U Vop := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.congr e⟩
  simpa [LinearMap.comp_assoc] using h.congr e.symm

/-- Strong (bijective) version of `IsAlgebraicAndoDilation` requiring `U` and `Vop` to be
bijective rather than merely injective. -/
def IsAlgebraicBijectiveAndoDilation (T S : V →ₗ[R] V) (I : V →ₗ[R] W) (P : W →ₗ[R] V)
    (U Vop : W →ₗ[R] W) : Prop :=
  Function.Injective I ∧ P ∘ₗ I = LinearMap.id ∧ Function.Bijective U ∧
    Function.Bijective Vop ∧ U ∘ₗ Vop = Vop ∘ₗ U ∧
    ∀ n m : ℕ, P ∘ₗ ((U ^ n) ∘ₗ (Vop ^ m)) ∘ₗ I = (T ^ n) ∘ₗ (S ^ m)

/-- Equational unfolding of `IsAlgebraicBijectiveAndoDilation`. -/
theorem isAlgebraicBijectiveAndoDilation_def (T S : V →ₗ[R] V) (I : V →ₗ[R] W) (P : W →ₗ[R] V)
    (U Vop : W →ₗ[R] W) :
    IsAlgebraicBijectiveAndoDilation T S I P U Vop =
      (Function.Injective I ∧ P ∘ₗ I = LinearMap.id ∧ Function.Bijective U ∧
        Function.Bijective Vop ∧ U ∘ₗ Vop = Vop ∘ₗ U ∧
        ∀ n m : ℕ, P ∘ₗ ((U ^ n) ∘ₗ (Vop ^ m)) ∘ₗ I = (T ^ n) ∘ₗ (S ^ m)) :=
  rfl

/-- Unfolding equivalence for `IsAlgebraicBijectiveAndoDilation`. -/
@[simp, grind =]
theorem isAlgebraicBijectiveAndoDilation_iff {T S : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V}
    {U Vop : W →ₗ[R] W} :
    IsAlgebraicBijectiveAndoDilation T S I P U Vop ↔
      Function.Injective I ∧ P ∘ₗ I = LinearMap.id ∧ Function.Bijective U ∧
        Function.Bijective Vop ∧ U ∘ₗ Vop = Vop ∘ₗ U ∧
        ∀ n m : ℕ, P ∘ₗ ((U ^ n) ∘ₗ (Vop ^ m)) ∘ₗ I = (T ^ n) ∘ₗ (S ^ m) :=
  Iff.rfl

namespace IsAlgebraicBijectiveAndoDilation

/-- Every bijective algebraic And\^o dilation is in particular an algebraic And\^o dilation. -/
theorem toIsAlgebraicAndoDilation {T S : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V}
    {U Vop : W →ₗ[R] W} (h : IsAlgebraicBijectiveAndoDilation T S I P U Vop) :
    IsAlgebraicAndoDilation T S I P U Vop :=
  ⟨h.1, h.2.1, h.2.2.1.injective, h.2.2.2.1.injective, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Bijectivity of the first dilated operator `U`. -/
theorem bijective_left {T S : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V} {U Vop : W →ₗ[R] W}
    (h : IsAlgebraicBijectiveAndoDilation T S I P U Vop) : Function.Bijective U :=
  h.2.2.1

/-- Bijectivity of the second dilated operator `Vop`. -/
theorem bijective_right {T S : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V} {U Vop : W →ₗ[R] W}
    (h : IsAlgebraicBijectiveAndoDilation T S I P U Vop) : Function.Bijective Vop :=
  h.2.2.2.1

/-- Symmetry of `IsAlgebraicBijectiveAndoDilation` when `T` and `S` commute
(`T ∘ₗ S = S ∘ₗ T`), swapping `(T, U)` with `(S, Vop)`. -/
theorem symm {T S : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V} {U Vop : W →ₗ[R] W}
    (h : IsAlgebraicBijectiveAndoDilation T S I P U Vop) (hTS : T ∘ₗ S = S ∘ₗ T) :
    IsAlgebraicBijectiveAndoDilation S T I P Vop U := by
  have hs := h.toIsAlgebraicAndoDilation.symm hTS
  exact ⟨hs.injective_incl, hs.proj_comp_incl, h.bijective_right, h.bijective_left,
    hs.commute, hs.dilation_eq⟩

/-- Transport a bijective algebraic And\^o dilation along `e : W ≃ₗ[R] W'`. -/
theorem congr {W' : Type w'} [AddCommGroup W'] [Module R W']
    {T S : V →ₗ[R] V} {I : V →ₗ[R] W} {P : W →ₗ[R] V} {U Vop : W →ₗ[R] W}
    (h : IsAlgebraicBijectiveAndoDilation T S I P U Vop) (e : W ≃ₗ[R] W') :
    IsAlgebraicBijectiveAndoDilation T S (e.toLinearMap ∘ₗ I) (P ∘ₗ e.symm.toLinearMap)
      (e.toLinearMap ∘ₗ U ∘ₗ e.symm.toLinearMap)
      (e.toLinearMap ∘ₗ Vop ∘ₗ e.symm.toLinearMap) := by
  have hc := h.toIsAlgebraicAndoDilation.congr e
  exact ⟨hc.injective_incl, hc.proj_comp_incl,
    e.bijective.comp (h.bijective_left.comp e.symm.bijective),
    e.bijective.comp (h.bijective_right.comp e.symm.bijective), hc.commute, hc.dilation_eq⟩

end IsAlgebraicBijectiveAndoDilation

end AlgebraicDilation

section CompPowTuple

variable {R : Type v} {V : Type u}
variable [Ring R] [AddCommGroup V] [Module R V]

/-- Ordered multivariable operator power product
`(T 0 ^ e 0) ∘ₗ (T 1 ^ e 1) ∘ₗ ... ∘ₗ (T (d - 1) ^ e (d - 1))` defined recursively on
`d : ℕ`. -/
def compPowTuple {d : ℕ} (T : Fin d → (V →ₗ[R] V)) (e : Fin d → ℕ) : V →ₗ[R] V :=
  match d, T, e with
  | 0, _, _ => LinearMap.id
  | _ + 1, T, e => (T 0 ^ e 0) ∘ₗ compPowTuple (fun i ↦ T i.succ) (fun i ↦ e i.succ)

/-- Base case `d = 0` of `compPowTuple`. -/
@[simp]
theorem compPowTuple_zero (T : Fin 0 → (V →ₗ[R] V)) (e : Fin 0 → ℕ) :
    compPowTuple T e = LinearMap.id :=
  rfl

/-- Inductive step of `compPowTuple` on `d + 1`. -/
theorem compPowTuple_succ {d : ℕ} (T : Fin (d + 1) → (V →ₗ[R] V)) (e : Fin (d + 1) → ℕ) :
    compPowTuple T e = (T 0 ^ e 0) ∘ₗ compPowTuple (fun i ↦ T i.succ) (fun i ↦ e i.succ) :=
  rfl

/-- Evaluating `compPowTuple` at the zero exponent tuple gives `LinearMap.id`. -/
@[simp]
theorem compPowTuple_zero_exp {d : ℕ} (T : Fin d → (V →ₗ[R] V)) :
    compPowTuple T 0 = LinearMap.id := by
  induction d with
  | zero => exact compPowTuple_zero T 0
  | succ d ih =>
    rw [compPowTuple_succ, Pi.zero_apply, pow_zero, Module.End.one_eq_id, LinearMap.id_comp]
    exact ih (fun i ↦ T i.succ)

/-- Evaluating `compPowTuple` at a single-coordinate exponent `Pi.single i n` yields
`T i ^ n`. -/
@[simp]
theorem compPowTuple_single {d : ℕ} (T : Fin d → (V →ₗ[R] V)) (i : Fin d) (n : ℕ) :
    compPowTuple T (Pi.single i n) = T i ^ n := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    rw [compPowTuple_succ]
    refine Fin.cases ?_ ?_ i
    · have hsucc :
          (fun k : Fin d ↦ (Pi.single (0 : Fin (d + 1)) n : Fin (d + 1) → ℕ) k.succ) = 0 := by
        ext k
        exact Pi.single_eq_of_ne (Fin.succ_ne_zero k) n
      rw [Pi.single_eq_same, hsucc, compPowTuple_zero_exp, LinearMap.comp_id]
    · intro j
      have hsucc :
          (fun k : Fin d ↦ (Pi.single j.succ n : Fin (d + 1) → ℕ) k.succ) = Pi.single j n := by
        ext k
        by_cases hk : k = j
        · subst hk; simp
        · simp [Pi.single_eq_of_ne, hk, Fin.succ_inj]
      have h0 : (Pi.single j.succ n : Fin (d + 1) → ℕ) 0 = 0 :=
        Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm n
      rw [h0, pow_zero, Module.End.one_eq_id, LinearMap.id_comp, hsucc,
        ih (fun k ↦ T k.succ) j]

private lemma commute_compPowTuple_of_forall {d : ℕ} {S : V →ₗ[R] V}
    {T : Fin d → (V →ₗ[R] V)} (h : ∀ i : Fin d, S ∘ₗ T i = T i ∘ₗ S) (e : Fin d → ℕ) :
    S ∘ₗ compPowTuple T e = compPowTuple T e ∘ₗ S := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [compPowTuple_succ, ← LinearMap.comp_assoc]
    have h0 : S ∘ₗ (T 0 ^ e 0) = (T 0 ^ e 0) ∘ₗ S := by
      change S * T 0 ^ e 0 = T 0 ^ e 0 * S
      exact Commute.pow_right (h 0) (e 0)
    rw [h0, LinearMap.comp_assoc, ih (fun i ↦ h i.succ) (fun i ↦ e i.succ),
      ← LinearMap.comp_assoc]

/-- Multiplicativity of `compPowTuple` with respect to addition of exponent tuples when
the operators `T i` pairwise commute. -/
theorem compPowTuple_add {d : ℕ} (T : Fin d → (V →ₗ[R] V))
    (hcomm : ∀ i j : Fin d, T i ∘ₗ T j = T j ∘ₗ T i) (e₁ e₂ : Fin d → ℕ) :
    compPowTuple T (e₁ + e₂) = compPowTuple T e₁ ∘ₗ compPowTuple T e₂ := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [compPowTuple_succ, compPowTuple_succ, compPowTuple_succ]
    have ih' := ih (fun i ↦ T i.succ) (fun i j ↦ hcomm i.succ j.succ)
      (fun i ↦ e₁ i.succ) (fun i ↦ e₂ i.succ)
    change (T 0 ^ (e₁ 0 + e₂ 0)) ∘ₗ
        compPowTuple (fun i ↦ T i.succ) ((fun i ↦ e₁ i.succ) + (fun i ↦ e₂ i.succ)) =
      ((T 0 ^ e₁ 0) ∘ₗ compPowTuple (fun i ↦ T i.succ) (fun i ↦ e₁ i.succ)) ∘ₗ
        ((T 0 ^ e₂ 0) ∘ₗ compPowTuple (fun i ↦ T i.succ) (fun i ↦ e₂ i.succ))
    rw [ih', pow_add, Module.End.mul_eq_comp, LinearMap.comp_assoc, LinearMap.comp_assoc]
    have hswap : (T 0 ^ e₂ 0) ∘ₗ compPowTuple (fun i ↦ T i.succ) (fun i ↦ e₁ i.succ) =
        compPowTuple (fun i ↦ T i.succ) (fun i ↦ e₁ i.succ) ∘ₗ (T 0 ^ e₂ 0) := by
      refine commute_compPowTuple_of_forall (fun i ↦ ?_) (fun i ↦ e₁ i.succ)
      change T 0 ^ e₂ 0 * T i.succ = T i.succ * T 0 ^ e₂ 0
      exact Commute.pow_left (hcomm 0 i.succ) (e₂ 0)
    congr 1
    rw [← LinearMap.comp_assoc, hswap, LinearMap.comp_assoc]

/-- Specialization of `compPowTuple` to `d = 2`. -/
theorem compPowTuple_fin_two (T : Fin 2 → (V →ₗ[R] V)) (e : Fin 2 → ℕ) :
    compPowTuple T e = (T 0 ^ e 0) ∘ₗ (T 1 ^ e 1) := by
  rw [compPowTuple_succ, compPowTuple_succ, compPowTuple_zero, LinearMap.comp_id]
  rfl

/-- For pairwise commuting operators `T : Fin d → (V →ₗ[R] V)` and any finite word
`l : List (Fin d)`, `compPowTuple T (fun i ↦ l.count i)` equals `(l.map T).prod`. -/
theorem compPowTuple_count {d : ℕ} (T : Fin d → (V →ₗ[R] V))
    (hcomm : ∀ i j : Fin d, T i ∘ₗ T j = T j ∘ₗ T i) (l : List (Fin d)) :
    compPowTuple T (fun i ↦ l.count i) = (l.map T).prod := by
  induction l with
  | nil =>
    have hcount : (fun i : Fin d ↦ ([] : List (Fin d)).count i) = 0 := by
      ext i
      simp
    rw [hcount, compPowTuple_zero_exp, List.map_nil, List.prod_nil, Module.End.one_eq_id]
  | cons a t ih =>
    have hcount : (fun i : Fin d ↦ (a :: t).count i) = Pi.single a 1 + fun i ↦ t.count i := by
      ext i
      by_cases hi : a = i
      · subst hi
        simp [List.count_cons_self, add_comm]
      · simp [List.count_cons_of_ne hi, Pi.single_eq_of_ne (Ne.symm hi)]
    rw [hcount, compPowTuple_add T hcomm, compPowTuple_single, pow_one, ih, List.map_cons,
      List.prod_cons, Module.End.mul_eq_comp]

end CompPowTuple

section CompPowTupleConj

variable {R : Type v} {W : Type w} {W' : Type w'}
variable [Ring R] [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W']

/-- Conjugation by an `R`-linear equivalence `eW : W ≃ₗ[R] W'` commutes with
`compPowTuple`. -/
theorem compPowTuple_conj {d : ℕ} (eW : W ≃ₗ[R] W') (U : Fin d → (W →ₗ[R] W))
    (e : Fin d → ℕ) :
    compPowTuple (fun i ↦ eW.toLinearMap ∘ₗ U i ∘ₗ eW.symm.toLinearMap) e =
      eW.toLinearMap ∘ₗ compPowTuple U e ∘ₗ eW.symm.toLinearMap := by
  induction d with
  | zero =>
    ext x
    change x = eW (eW.symm x)
    simp
  | succ d ih =>
    rw [compPowTuple_succ, compPowTuple_succ, conj_pow_eq]
    rw [ih (fun i ↦ U i.succ) (fun i ↦ e i.succ)]
    ext x
    simp [LinearMap.comp_apply]

end CompPowTupleConj

section TupleDilation

variable {R : Type v} {V : Type u} {W : Type w}
variable [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- A `d`-tuple of pairwise commuting injective endomorphisms `U : Fin d → (W →ₗ[R] W)` together
with an `R`-linear inclusion `I : V →ₗ[R] W` and projection `P : W →ₗ[R] V` forms an *algebraic
tuple dilation* of `T : Fin d → (V →ₗ[R] V)` if `I` is injective, `P ∘ₗ I = LinearMap.id`, and
`P ∘ₗ compPowTuple U e ∘ₗ I = compPowTuple T e` for every `e : Fin d → ℕ`. -/
def IsAlgebraicTupleDilation {d : ℕ} (T : Fin d → (V →ₗ[R] V)) (I : V →ₗ[R] W) (P : W →ₗ[R] V)
    (U : Fin d → (W →ₗ[R] W)) : Prop :=
  Function.Injective I ∧ P ∘ₗ I = LinearMap.id ∧ (∀ i : Fin d, Function.Injective (U i)) ∧
    (∀ i j : Fin d, U i ∘ₗ U j = U j ∘ₗ U i) ∧
    ∀ e : Fin d → ℕ, P ∘ₗ compPowTuple U e ∘ₗ I = compPowTuple T e

/-- Equational unfolding of `IsAlgebraicTupleDilation`. -/
theorem isAlgebraicTupleDilation_def {d : ℕ} (T : Fin d → (V →ₗ[R] V)) (I : V →ₗ[R] W)
    (P : W →ₗ[R] V) (U : Fin d → (W →ₗ[R] W)) :
    IsAlgebraicTupleDilation T I P U =
      (Function.Injective I ∧ P ∘ₗ I = LinearMap.id ∧ (∀ i : Fin d, Function.Injective (U i)) ∧
        (∀ i j : Fin d, U i ∘ₗ U j = U j ∘ₗ U i) ∧
        ∀ e : Fin d → ℕ, P ∘ₗ compPowTuple U e ∘ₗ I = compPowTuple T e) :=
  rfl

/-- Unfolding equivalence for `IsAlgebraicTupleDilation`. -/
@[simp, grind =]
theorem isAlgebraicTupleDilation_iff {d : ℕ} {T : Fin d → (V →ₗ[R] V)} {I : V →ₗ[R] W}
    {P : W →ₗ[R] V} {U : Fin d → (W →ₗ[R] W)} :
    IsAlgebraicTupleDilation T I P U ↔
      Function.Injective I ∧ P ∘ₗ I = LinearMap.id ∧ (∀ i : Fin d, Function.Injective (U i)) ∧
        (∀ i j : Fin d, U i ∘ₗ U j = U j ∘ₗ U i) ∧
        ∀ e : Fin d → ℕ, P ∘ₗ compPowTuple U e ∘ₗ I = compPowTuple T e :=
  Iff.rfl

namespace IsAlgebraicTupleDilation

/-- Injectivity of the inclusion map `I` in an algebraic tuple dilation. -/
theorem injective_incl {d : ℕ} {T : Fin d → (V →ₗ[R] V)} {I : V →ₗ[R] W} {P : W →ₗ[R] V}
    {U : Fin d → (W →ₗ[R] W)} (h : IsAlgebraicTupleDilation T I P U) : Function.Injective I :=
  h.1

/-- Left-inverse identity `P ∘ₗ I = LinearMap.id` in an algebraic tuple dilation. -/
theorem proj_comp_incl {d : ℕ} {T : Fin d → (V →ₗ[R] V)} {I : V →ₗ[R] W} {P : W →ₗ[R] V}
    {U : Fin d → (W →ₗ[R] W)} (h : IsAlgebraicTupleDilation T I P U) : P ∘ₗ I = LinearMap.id :=
  h.2.1

/-- The induced endomorphism `I ∘ₗ P` on `W` is idempotent. -/
theorem isIdempotentElem_comp {d : ℕ} {T : Fin d → (V →ₗ[R] V)} {I : V →ₗ[R] W} {P : W →ₗ[R] V}
    {U : Fin d → (W →ₗ[R] W)} (h : IsAlgebraicTupleDilation T I P U) :
    IsIdempotentElem (I ∘ₗ P) := by
  change (I ∘ₗ P) ∘ₗ (I ∘ₗ P) = I ∘ₗ P
  rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc P I P, h.proj_comp_incl, LinearMap.id_comp]

/-- Surjectivity of the projection map `P` in an algebraic tuple dilation. -/
theorem surjective_proj {d : ℕ} {T : Fin d → (V →ₗ[R] V)} {I : V →ₗ[R] W} {P : W →ₗ[R] V}
    {U : Fin d → (W →ₗ[R] W)} (h : IsAlgebraicTupleDilation T I P U) : Function.Surjective P :=
  LinearMap.surjective_of_comp_eq_id I P h.proj_comp_incl

/-- Injectivity of each dilated operator `U i`. -/
theorem injective_op {d : ℕ} {T : Fin d → (V →ₗ[R] V)} {I : V →ₗ[R] W} {P : W →ₗ[R] V}
    {U : Fin d → (W →ₗ[R] W)} (h : IsAlgebraicTupleDilation T I P U) (i : Fin d) :
    Function.Injective (U i) :=
  h.2.2.1 i

/-- Pairwise commutativity `U i ∘ₗ U j = U j ∘ₗ U i` of the dilated operators. -/
theorem commute {d : ℕ} {T : Fin d → (V →ₗ[R] V)} {I : V →ₗ[R] W} {P : W →ₗ[R] V}
    {U : Fin d → (W →ₗ[R] W)} (h : IsAlgebraicTupleDilation T I P U) (i j : Fin d) :
    U i ∘ₗ U j = U j ∘ₗ U i :=
  h.2.2.2.1 i j

/-- Multivariable dilation equation `P ∘ₗ compPowTuple U e ∘ₗ I = compPowTuple T e`. -/
theorem dilation_eq {d : ℕ} {T : Fin d → (V →ₗ[R] V)} {I : V →ₗ[R] W} {P : W →ₗ[R] V}
    {U : Fin d → (W →ₗ[R] W)} (h : IsAlgebraicTupleDilation T I P U) (e : Fin d → ℕ) :
    P ∘ₗ compPowTuple U e ∘ₗ I = compPowTuple T e :=
  h.2.2.2.2 e

/-- Pointwise multivariable dilation identity
`P (compPowTuple U e (I x)) = compPowTuple T e x`. -/
theorem dilation_apply {d : ℕ} {T : Fin d → (V →ₗ[R] V)} {I : V →ₗ[R] W} {P : W →ₗ[R] V}
    {U : Fin d → (W →ₗ[R] W)} (h : IsAlgebraicTupleDilation T I P U) (e : Fin d → ℕ) (x : V) :
    P (compPowTuple U e (I x)) = compPowTuple T e x := by
  simpa [LinearMap.comp_apply] using DFunLike.congr_fun (h.dilation_eq e) x

/-- Restricting an algebraic tuple dilation to coordinate `i : Fin d` yields an algebraic
dilation of `T i`. -/
theorem toIsAlgebraicDilation {d : ℕ} {T : Fin d → (V →ₗ[R] V)} {I : V →ₗ[R] W} {P : W →ₗ[R] V}
    {U : Fin d → (W →ₗ[R] W)} (h : IsAlgebraicTupleDilation T I P U) (i : Fin d) :
    IsAlgebraicDilation (T i) I P (U i) := by
  refine ⟨h.injective_incl, h.proj_comp_incl, h.injective_op i, fun n ↦ ?_⟩
  simpa [compPowTuple_single] using h.dilation_eq (Pi.single i n)

/-- Arbitrary-order word dilation identity `P ∘ₗ (l.map U).prod ∘ₗ I = (l.map T).prod`
for pairwise commuting operators `T : Fin d → (V →ₗ[R] V)`. -/
theorem prod_list_eq {d : ℕ} {T : Fin d → (V →ₗ[R] V)} {I : V →ₗ[R] W} {P : W →ₗ[R] V}
    {U : Fin d → (W →ₗ[R] W)} (h : IsAlgebraicTupleDilation T I P U)
    (hcomm : ∀ i j : Fin d, T i ∘ₗ T j = T j ∘ₗ T i) (l : List (Fin d)) :
    P ∘ₗ (l.map U).prod ∘ₗ I = (l.map T).prod := by
  rw [← compPowTuple_count U h.commute l, ← compPowTuple_count T hcomm l]
  exact h.dilation_eq (fun i ↦ l.count i)

/-- Transport an algebraic tuple dilation along an `R`-linear equivalence `eW : W ≃ₗ[R] W'`. -/
theorem congr {W' : Type w'} [AddCommGroup W'] [Module R W'] {d : ℕ}
    {T : Fin d → (V →ₗ[R] V)} {I : V →ₗ[R] W} {P : W →ₗ[R] V} {U : Fin d → (W →ₗ[R] W)}
    (h : IsAlgebraicTupleDilation T I P U) (eW : W ≃ₗ[R] W') :
    IsAlgebraicTupleDilation T (eW.toLinearMap ∘ₗ I) (P ∘ₗ eW.symm.toLinearMap)
      (fun i ↦ eW.toLinearMap ∘ₗ U i ∘ₗ eW.symm.toLinearMap) := by
  refine ⟨eW.injective.comp h.injective_incl, ?_,
    fun i ↦ eW.injective.comp ((h.injective_op i).comp eW.symm.injective),
    fun i j ↦ ?_, fun e ↦ ?_⟩
  · ext x
    simpa [LinearMap.comp_apply] using DFunLike.congr_fun h.proj_comp_incl x
  · ext x
    simpa [LinearMap.comp_apply] using DFunLike.congr_fun (h.commute i j) (eW.symm x)
  · rw [compPowTuple_conj]
    ext x
    simpa [LinearMap.comp_apply] using h.dilation_apply e x

end IsAlgebraicTupleDilation

/-- Strong (bijective) version of `IsAlgebraicTupleDilation` requiring each `U i` to be
bijective rather than merely injective. -/
def IsAlgebraicBijectiveTupleDilation {d : ℕ} (T : Fin d → (V →ₗ[R] V)) (I : V →ₗ[R] W)
    (P : W →ₗ[R] V) (U : Fin d → (W →ₗ[R] W)) : Prop :=
  Function.Injective I ∧ P ∘ₗ I = LinearMap.id ∧ (∀ i : Fin d, Function.Bijective (U i)) ∧
    (∀ i j : Fin d, U i ∘ₗ U j = U j ∘ₗ U i) ∧
    ∀ e : Fin d → ℕ, P ∘ₗ compPowTuple U e ∘ₗ I = compPowTuple T e

/-- Equational unfolding of `IsAlgebraicBijectiveTupleDilation`. -/
theorem isAlgebraicBijectiveTupleDilation_def {d : ℕ} (T : Fin d → (V →ₗ[R] V)) (I : V →ₗ[R] W)
    (P : W →ₗ[R] V) (U : Fin d → (W →ₗ[R] W)) :
    IsAlgebraicBijectiveTupleDilation T I P U =
      (Function.Injective I ∧ P ∘ₗ I = LinearMap.id ∧ (∀ i : Fin d, Function.Bijective (U i)) ∧
        (∀ i j : Fin d, U i ∘ₗ U j = U j ∘ₗ U i) ∧
        ∀ e : Fin d → ℕ, P ∘ₗ compPowTuple U e ∘ₗ I = compPowTuple T e) :=
  rfl

/-- Unfolding equivalence for `IsAlgebraicBijectiveTupleDilation`. -/
@[simp, grind =]
theorem isAlgebraicBijectiveTupleDilation_iff {d : ℕ} {T : Fin d → (V →ₗ[R] V)} {I : V →ₗ[R] W}
    {P : W →ₗ[R] V} {U : Fin d → (W →ₗ[R] W)} :
    IsAlgebraicBijectiveTupleDilation T I P U ↔
      Function.Injective I ∧ P ∘ₗ I = LinearMap.id ∧ (∀ i : Fin d, Function.Bijective (U i)) ∧
        (∀ i j : Fin d, U i ∘ₗ U j = U j ∘ₗ U i) ∧
        ∀ e : Fin d → ℕ, P ∘ₗ compPowTuple U e ∘ₗ I = compPowTuple T e :=
  Iff.rfl

namespace IsAlgebraicBijectiveTupleDilation

/-- Every bijective algebraic tuple dilation is an algebraic tuple dilation. -/
theorem toIsAlgebraicTupleDilation {d : ℕ} {T : Fin d → (V →ₗ[R] V)} {I : V →ₗ[R] W}
    {P : W →ₗ[R] V} {U : Fin d → (W →ₗ[R] W)} (h : IsAlgebraicBijectiveTupleDilation T I P U) :
    IsAlgebraicTupleDilation T I P U :=
  ⟨h.1, h.2.1, fun i ↦ (h.2.2.1 i).injective, h.2.2.2.1, h.2.2.2.2⟩

/-- Bijectivity of each dilated operator `U i`. -/
theorem bijective_op {d : ℕ} {T : Fin d → (V →ₗ[R] V)} {I : V →ₗ[R] W} {P : W →ₗ[R] V}
    {U : Fin d → (W →ₗ[R] W)} (h : IsAlgebraicBijectiveTupleDilation T I P U) (i : Fin d) :
    Function.Bijective (U i) :=
  h.2.2.1 i

/-- Transport a bijective algebraic tuple dilation along `eW : W ≃ₗ[R] W'`. -/
theorem congr {W' : Type w'} [AddCommGroup W'] [Module R W'] {d : ℕ}
    {T : Fin d → (V →ₗ[R] V)} {I : V →ₗ[R] W} {P : W →ₗ[R] V} {U : Fin d → (W →ₗ[R] W)}
    (h : IsAlgebraicBijectiveTupleDilation T I P U) (eW : W ≃ₗ[R] W') :
    IsAlgebraicBijectiveTupleDilation T (eW.toLinearMap ∘ₗ I) (P ∘ₗ eW.symm.toLinearMap)
      (fun i ↦ eW.toLinearMap ∘ₗ U i ∘ₗ eW.symm.toLinearMap) := by
  have hc := h.toIsAlgebraicTupleDilation.congr eW
  exact ⟨hc.injective_incl, hc.proj_comp_incl,
    fun i ↦ eW.bijective.comp ((h.bijective_op i).comp eW.symm.bijective),
    hc.commute, hc.dilation_eq⟩

end IsAlgebraicBijectiveTupleDilation

/-- For `d = 2`, `IsAlgebraicTupleDilation` is equivalent to
`IsAlgebraicAndoDilation (T 0) (T 1) I P (U 0) (U 1)`. -/
theorem isAlgebraicTupleDilation_fin_two_iff (T : Fin 2 → (V →ₗ[R] V)) (I : V →ₗ[R] W)
    (P : W →ₗ[R] V) (U : Fin 2 → (W →ₗ[R] W)) :
    IsAlgebraicTupleDilation T I P U ↔ IsAlgebraicAndoDilation (T 0) (T 1) I P (U 0) (U 1) := by
  constructor
  · intro h
    refine ⟨h.injective_incl, h.proj_comp_incl, h.injective_op 0, h.injective_op 1,
      h.commute 0 1, fun n m ↦ ?_⟩
    let e : Fin 2 → ℕ := fun i ↦ match i with | ⟨0, _⟩ => n | ⟨1, _⟩ => m
    simpa [compPowTuple_fin_two, e] using h.dilation_eq e
  · intro h
    refine ⟨h.injective_incl, h.proj_comp_incl, ?_, ?_, fun e ↦ ?_⟩
    · intro i
      match i with
      | ⟨0, _⟩ => exact h.injective_left
      | ⟨1, _⟩ => exact h.injective_right
    · intro i j
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => rfl
      | ⟨0, _⟩, ⟨1, _⟩ => exact h.commute
      | ⟨1, _⟩, ⟨0, _⟩ => exact h.commute.symm
      | ⟨1, _⟩, ⟨1, _⟩ => rfl
    · rw [compPowTuple_fin_two, compPowTuple_fin_two]
      exact h.dilation_eq (e 0) (e 1)

/-- For `d = 2`, `IsAlgebraicBijectiveTupleDilation` is equivalent to
`IsAlgebraicBijectiveAndoDilation (T 0) (T 1) I P (U 0) (U 1)`. -/
theorem isAlgebraicBijectiveTupleDilation_fin_two_iff (T : Fin 2 → (V →ₗ[R] V)) (I : V →ₗ[R] W)
    (P : W →ₗ[R] V) (U : Fin 2 → (W →ₗ[R] W)) :
    IsAlgebraicBijectiveTupleDilation T I P U ↔
      IsAlgebraicBijectiveAndoDilation (T 0) (T 1) I P (U 0) (U 1) := by
  constructor
  · intro h
    have ha := (isAlgebraicTupleDilation_fin_two_iff T I P U).mp h.toIsAlgebraicTupleDilation
    exact ⟨ha.injective_incl, ha.proj_comp_incl, h.bijective_op 0, h.bijective_op 1,
      ha.commute, ha.dilation_eq⟩
  · intro h
    have ha := (isAlgebraicTupleDilation_fin_two_iff T I P U).mpr h.toIsAlgebraicAndoDilation
    refine ⟨ha.injective_incl, ha.proj_comp_incl, ?_, ha.commute, ha.dilation_eq⟩
    intro i
    match i with
    | ⟨0, _⟩ => exact h.bijective_left
    | ⟨1, _⟩ => exact h.bijective_right

end TupleDilation

end Papers.arxiv_2210_11310
