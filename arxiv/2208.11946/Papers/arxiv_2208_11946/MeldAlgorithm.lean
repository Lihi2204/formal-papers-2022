module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Price, Kasper Peeters, Marija
   Zamaklar, "Hiding canonicalisation in tensor computer algebra", arXiv:2208.11946,
   https://arxiv.org/abs/2208.11946. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2208_11946.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The `meld` Simplification Algorithm, Linear Dependence, and Side Relations

This module formalizes the core simplification algorithm `meld` from Sections 2.5, 2.7.2, 2.7.3,
and 3.3 of Dominic Price, Kasper Peeters, and Marija Zamaklar, *"Hiding canonicalisation in tensor
computer algebra"* (`arXiv:2208.11946`):

* **Core correctness of `meld`** (Section 2.5): semantic equivalence modulo `ker P`
  (`meld_eval_proj`), linear independence of the projected basis terms (`meld_linearIndependent`),
  complete zero detection after pruning (`meldPruned_eq_nil_iff`), support preservation
  (`meld_terms_subset`), and the basis-size bound (`meld_length_le_finrank`).
* **Scaling and integer-arithmetic invariance** (Section 2.7.2, `main.tex:987-993`, `1014-1027`):
  nonzero global rescaling of `P` and denominator clearing of sums of projectors leave `meld`
  output completely unchanged (`meld_smul`, `meld_clearedProjectorSum`).
* **Row-truncated solve-and-verify linear dependence** (Section 2.7.3, Eqs. (26)–(27),
  `main.tex:1070-1092`): for an `n × k` matrix `C` with linearly independent columns, `k ≤ n`,
  there exists an invertible `k × k` row submatrix `Cᵣ`, and `C *ᵥ L = λ` has a (unique) solution
  if and only if `L' = Cᵣ⁻¹ *ᵥ (λ ∘ r)` satisfies `C *ᵥ L' = λ` (`mulVec_eq_iff_truncated_verify`).
* **Multi-term side-relation projection** (Section 3.3, `main.tex:1379-1413`): exact orthogonal
  projection for the commutator relation `X = Y + Z`, together with a compiling counterexample
  to the literal printed coefficients in `main.tex:1400-1408`.
* **Worked `meld` examples** (Sections 2.6.1–2.6.3): weighted Bianchi reduction and order
  dependence (`3/2` vs `3`).
-/

public section

namespace Papers.arxiv_2208_11946

open scoped BigOperators Matrix

section MeldCore

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Helper: folding one step of `meldStep` preserves the projected evaluation
`P (evalTerms seen)`. -/
theorem meldStep_eval_proj (P : V →ₗ[K] W) (seen : List (WeightedTerm K V))
    (w : WeightedTerm K V) :
    P (evalTerms (meldStep P seen w)) = P (evalTerms seen) + w.coeff • P w.term := by
  rcases meldStep_cases P seen w with ⟨L, hL, heq⟩ | ⟨_, heq⟩
  · rw [heq, evalTerms_ofFn, map_sum, evalTerms_eq_sum, map_sum]
    have hterm : ∀ i : Fin seen.length,
        P (((seen.get i).coeff + w.coeff * L i) • (seen.get i).term) =
          (seen.get i).coeff • P (seen.get i).term + w.coeff • (L i • P (seen.get i).term) := by
      intro i
      rw [map_smul, add_smul, mul_smul]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, hL, map_smul]
  · rw [heq, evalTerms_append, evalTerms_singleton, map_add, map_smul]

/-- Helper: folding one step of `meldStep` preserves linear independence of the projected `seen`
basis terms. -/
theorem meldStep_linearIndependent (P : V →ₗ[K] W) (seen : List (WeightedTerm K V))
    (w : WeightedTerm K V)
    (hli : LinearIndependent K fun i : Fin seen.length ↦ P (seen.get i).term) :
    LinearIndependent K fun i : Fin (meldStep P seen w).length ↦
      P ((meldStep P seen w).get i).term := by
  rcases meldStep_cases P seen w with ⟨L, _, heq⟩ | ⟨h, heq⟩
  · rw [heq]
    let e : Fin (List.ofFn fun i : Fin seen.length ↦
        WeightedTerm.mk ((seen.get i).coeff + w.coeff * L i)
          (seen.get i).term).length ≃ Fin seen.length := finCongr List.length_ofFn
    have hfun : (fun i ↦ P (((List.ofFn fun j : Fin seen.length ↦
        WeightedTerm.mk ((seen.get j).coeff + w.coeff * L j)
          (seen.get j).term).get i).term)) =
        (fun j : Fin seen.length ↦ P (seen.get j).term) ∘ e := by
      funext i
      simp only [List.get_eq_getElem, List.getElem_ofFn, Function.comp_apply, e, finCongr_apply]
      rfl
    rw [hfun]
    exact hli.comp e e.injective
  · rw [heq, Fintype.linearIndependent_iff]
    intro g hg
    have hlen : (seen ++ [w]).length = seen.length + 1 := by simp
    let e : Fin (seen.length + 1) ≃ Fin (seen ++ [w]).length := finCongr hlen.symm
    have hg' : ∑ j : Fin (seen.length + 1),
        g (e j) • P ((seen ++ [w]).get (e j)).term = 0 := by
      rw [Fintype.sum_equiv e (fun j ↦ g (e j) • P ((seen ++ [w]).get (e j)).term)
        (fun i ↦ g i • P ((seen ++ [w]).get i).term) (fun _ ↦ rfl)]
      exact hg
    rw [Fin.sum_univ_castSucc] at hg'
    have hlast_eq : (seen ++ [w]).get (e (Fin.last seen.length)) = w := by
      simp [e, List.get_eq_getElem]
    have hinit_eq : ∀ j : Fin seen.length,
        (seen ++ [w]).get (e j.castSucc) = seen.get j := by
      intro j
      simp [e, List.get_eq_getElem, List.getElem_append_left j.isLt]
    simp_rw [hlast_eq, hinit_eq] at hg'
    have hglast : g (e (Fin.last seen.length)) = 0 := by
      by_contra hne
      apply h
      refine ⟨fun j ↦ -(g (e (Fin.last seen.length)))⁻¹ * g (e j.castSucc), ?_⟩
      have hsol : g (e (Fin.last seen.length)) • P w.term =
          -(∑ j : Fin seen.length, g (e j.castSucc) • P (seen.get j).term) :=
        eq_neg_of_add_eq_zero_right hg'
      have hsol2 := congrArg ((g (e (Fin.last seen.length)))⁻¹ • ·) hsol
      simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_neg, Finset.smul_sum] at hsol2
      rw [hsol2, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only
      rw [neg_mul, neg_smul]
    have hinit_zero : ∀ j : Fin seen.length, g (e j.castSucc) = 0 := by
      rw [hglast, zero_smul, add_zero] at hg'
      exact Fintype.linearIndependent_iff.mp hli _ hg'
    intro i
    obtain ⟨j, rfl⟩ := e.surjective i
    refine Fin.lastCases ?_ ?_ j
    · exact hglast
    · exact hinit_zero

/-- Helper: every term appearing in `meldStep P seen w` comes either from `seen` or equals
`w.term`. -/
theorem meldStep_terms_subset (P : V →ₗ[K] W) (seen : List (WeightedTerm K V))
    (w : WeightedTerm K V) {u : WeightedTerm K V} (hu : u ∈ meldStep P seen w) :
    (∃ s ∈ seen, u.term = s.term) ∨ u.term = w.term := by
  rcases meldStep_cases P seen w with ⟨L, _, heq⟩ | ⟨_, heq⟩
  · rw [heq] at hu
    left
    rw [List.mem_ofFn] at hu
    obtain ⟨i, rfl⟩ := hu
    exact ⟨seen.get i, List.get_mem seen i, rfl⟩
  · rw [heq] at hu
    simp only [List.mem_append, List.mem_singleton] at hu
    rcases hu with hs | rfl
    · exact Or.inl ⟨u, hs, rfl⟩
    · exact Or.inr rfl

/-- Helper: `meldStep` increases the length of `seen` by at most `1`. -/
theorem meldStep_length_le (P : V →ₗ[K] W) (seen : List (WeightedTerm K V))
    (w : WeightedTerm K V) :
    (meldStep P seen w).length ≤ seen.length + 1 := by
  rcases meldStep_cases P seen w with ⟨_, _, heq⟩ | ⟨_, heq⟩
  · rw [heq]; simp
  · rw [heq]; simp

/-- **Soundness of `meld`** (Section 2.5 of `arXiv:2208.11946`): the output of `meld P unseen`
has the exact same canonical projection `P` as the original input expression `unseen`. -/
theorem meld_eval_proj (P : V →ₗ[K] W) (unseen : List (WeightedTerm K V)) :
    P (evalTerms (meld P unseen)) = P (evalTerms unseen) := by
  have hfold : ∀ (seen xs : List (WeightedTerm K V)),
      P (evalTerms (xs.foldl (meldStep P) seen)) =
        P (evalTerms seen) + P (evalTerms xs) := by
    intro seen xs
    induction xs generalizing seen with
    | nil => simp
    | cons w ws ih =>
      simp only [List.foldl_cons, evalTerms_cons, map_add, map_smul]
      rw [ih (meldStep P seen w), meldStep_eval_proj, add_assoc]
  simpa [meld_eq_foldl] using hfold [] unseen

/-- **Linear independence of `meld` output** (Section 2.5 and Section 2.7.3, `main.tex:528-529`,
`1071-1072`): the canonical projections of the terms retained by `meld P unseen` are linearly
independent over `K`, ensuring that no over-complete basis ever appears in the output. -/
theorem meld_linearIndependent (P : V →ₗ[K] W) (unseen : List (WeightedTerm K V)) :
    LinearIndependent K fun i : Fin (meld P unseen).length ↦
      P ((meld P unseen).get i).term := by
  rw [meld_eq_foldl]
  have hfold : ∀ (seen xs : List (WeightedTerm K V)),
      LinearIndependent K (fun i : Fin seen.length ↦ P (seen.get i).term) →
        LinearIndependent K (fun i : Fin (xs.foldl (meldStep P) seen).length ↦
          P ((xs.foldl (meldStep P) seen).get i).term) := by
    intro seen xs
    induction xs generalizing seen with
    | nil => exact id
    | cons w ws ih =>
      intro hli
      exact ih (meldStep P seen w) (meldStep_linearIndependent P seen w hli)
  refine hfold [] unseen ?_
  rw [Fintype.linearIndependent_iff]
  intro g _ i
  exact Fin.elim0 i

/-- **Hiding canonicalisation (support preservation)** (Section 2.5, `main.tex:152-154`, `615`):
every term appearing in `meld P unseen` is one of the original input terms from `unseen`; `meld`
never exposes expanded Young-projected basis terms to the user. -/
theorem meld_terms_subset (P : V →ₗ[K] W) (unseen : List (WeightedTerm K V))
    {u : WeightedTerm K V} (hu : u ∈ meld P unseen) :
    ∃ w ∈ unseen, u.term = w.term := by
  rw [meld_eq_foldl] at hu
  have hfold : ∀ (seen xs : List (WeightedTerm K V)) (u : WeightedTerm K V),
      u ∈ xs.foldl (meldStep P) seen →
        (∃ s ∈ seen, u.term = s.term) ∨ (∃ w ∈ xs, u.term = w.term) := by
    intro seen xs
    induction xs generalizing seen with
    | nil =>
      intro u hu
      exact Or.inl ⟨u, hu, rfl⟩
    | cons w ws ih =>
      intro u hu
      rcases ih (meldStep P seen w) u hu with ⟨s, hs, hus⟩ | ⟨x, hx, hux⟩
      · rcases meldStep_terms_subset P seen w hs with ⟨t, ht, hst⟩ | hsw
        · exact Or.inl ⟨t, ht, hus.trans hst⟩
        · exact Or.inr ⟨w, List.mem_cons_self, hus.trans hsw⟩
      · exact Or.inr ⟨x, List.mem_cons_of_mem w hx, hux⟩
  rcases hfold [] unseen u hu with ⟨s, hs, _⟩ | hw
  · cases hs
  · exact hw

/-- Filtering out zero-coefficient terms preserves `evalTerms`. -/
theorem evalTerms_filter_ne_zero [DecidableEq K] (l : List (WeightedTerm K V)) :
    evalTerms (l.filter fun w ↦ w.coeff ≠ 0) = evalTerms l := by
  induction l with
  | nil => simp
  | cons w ws ih =>
    by_cases h : w.coeff = 0
    · rw [List.filter_cons_of_neg (by simp [h]), evalTerms_cons, h, zero_smul, zero_add, ih]
    · rw [List.filter_cons_of_pos (by simp [h]), evalTerms_cons, evalTerms_cons, ih]

/-- **Soundness of `meldPruned`**: dropping zero-weight terms from `meld P unseen` preserves the
canonical projection `P`. -/
theorem meldPruned_eval_proj [DecidableEq K] (P : V →ₗ[K] W)
    (unseen : List (WeightedTerm K V)) :
    P (evalTerms (meldPruned P unseen)) = P (evalTerms unseen) := by
  rw [meldPruned_eq_filter, evalTerms_filter_ne_zero, meld_eval_proj]

/-- **Complete zero-equivalence detection** (Section 2.5 and Section 2.6 of `arXiv:2208.11946`):
`meldPruned P unseen` reduces to the empty sum `[]` if and only if the input expression lies in
`ker P`, i.e., `P (evalTerms unseen) = 0`. -/
theorem meldPruned_eq_nil_iff [DecidableEq K] (P : V →ₗ[K] W)
    (unseen : List (WeightedTerm K V)) :
    meldPruned P unseen = [] ↔ P (evalTerms unseen) = 0 := by
  constructor
  · intro hnil
    rw [← meldPruned_eval_proj P unseen, hnil, evalTerms_nil, map_zero]
  · intro hzero
    have hproj : P (evalTerms (meld P unseen)) = 0 := by
      rw [meld_eval_proj, hzero]
    rw [evalTerms_eq_sum, map_sum] at hproj
    simp_rw [map_smul] at hproj
    have hcoeff : ∀ i : Fin (meld P unseen).length, ((meld P unseen).get i).coeff = 0 :=
      Fintype.linearIndependent_iff.mp (meld_linearIndependent P unseen) _ hproj
    rw [meldPruned_eq_filter, List.filter_eq_nil_iff]
    intro w hw
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hw
    simpa [List.get_eq_getElem] using hcoeff i

/-- **Equivalence testing via `meld`**: two weighted expressions `xs` and `ys` have identical
canonical projections `P (evalTerms xs) = P (evalTerms ys)` if and only if `meldPruned` reduces
their formal difference to `[]`. -/
theorem meld_equiv_iff_meldPruned_sub_nil [DecidableEq K] (P : V →ₗ[K] W)
    (xs ys : List (WeightedTerm K V)) :
    P (evalTerms xs) = P (evalTerms ys) ↔
      meldPruned P (xs ++ ys.map fun w ↦ ⟨-w.coeff, w.term⟩) = [] := by
  have hneg : evalTerms (ys.map fun w ↦ WeightedTerm.mk (-w.coeff) w.term) = -evalTerms ys := by
    induction ys with
    | nil => simp
    | cons w ws ih =>
      simp only [List.map_cons, evalTerms_cons, ih, neg_smul, neg_add]
  rw [meldPruned_eq_nil_iff, evalTerms_append, hneg, map_add, map_neg, add_neg_eq_zero]

/-- `meld` never produces more terms than the input list. -/
theorem meld_length_le_length (P : V →ₗ[K] W) (unseen : List (WeightedTerm K V)) :
    (meld P unseen).length ≤ unseen.length := by
  rw [meld_eq_foldl]
  have hfold : ∀ (seen xs : List (WeightedTerm K V)),
      (xs.foldl (meldStep P) seen).length ≤ seen.length + xs.length := by
    intro seen xs
    induction xs generalizing seen with
    | nil => simp
    | cons w ws ih =>
      simp only [List.foldl_cons, List.length_cons]
      have h1 := ih (meldStep P seen w)
      have h2 := meldStep_length_le P seen w
      omega
  simpa using hfold [] unseen

/-- **Basis-size upper bound** (Section 2.7.3, `main.tex:1074-1079`): when the codomain `W` is
finite-dimensional, the number of terms retained by `meld P unseen` never exceeds
`Module.finrank K (LinearMap.range P)` (and hence never exceeds `Module.finrank K W`). -/
theorem meld_length_le_finrank [FiniteDimensional K W] (P : V →ₗ[K] W)
    (unseen : List (WeightedTerm K V)) :
    (meld P unseen).length ≤ Module.finrank K (LinearMap.range P) := by
  let f : Fin (meld P unseen).length → LinearMap.range P :=
    fun i ↦ ⟨P ((meld P unseen).get i).term, LinearMap.mem_range_self P _⟩
  have hli : LinearIndependent K f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ i : Fin (meld P unseen).length, g i • P ((meld P unseen).get i).term = 0 := by
      have hcoe := congrArg Subtype.val hg
      simpa [f] using hcoe
    exact Fintype.linearIndependent_iff.mp (meld_linearIndependent P unseen) g hg'
  simpa using hli.fintype_card_le_finrank

/-! ### Unnormalised Scaling & Integer-Arithmetic Invariance (Section 2.7.2) -/

/-- Multiplying the canonicalisation operator `P` by any nonzero scalar `c` leaves `meldStep`
identically unchanged on linearly independent `seen` states (Section 2.7.2, `main.tex:987-993`). -/
theorem meldStep_smul {c : K} (hc : c ≠ 0) (P : V →ₗ[K] W)
    (seen : List (WeightedTerm K V)) (w : WeightedTerm K V)
    (hli : LinearIndependent K fun i : Fin seen.length ↦ P (seen.get i).term) :
    meldStep (c • P) seen w = meldStep P seen w := by
  have hli' : LinearIndependent K fun i : Fin seen.length ↦ (c • P) (seen.get i).term := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : c • (∑ i : Fin seen.length, g i • P (seen.get i).term) = 0 := by
      rw [Finset.smul_sum]
      simpa only [LinearMap.smul_apply, smul_comm c] using hg
    exact Fintype.linearIndependent_iff.mp hli g ((smul_eq_zero.mp hg').resolve_left hc)
  rcases meldStep_cases P seen w with ⟨L, hL, heq⟩ | ⟨hno, heq⟩
  · have hL' : ∑ i : Fin seen.length, L i • (c • P) (seen.get i).term = (c • P) w.term := by
      have hcL := congrArg (c • ·) hL
      rw [Finset.smul_sum] at hcL
      simpa only [LinearMap.smul_apply, smul_comm c] using hcL
    rw [heq, meldStep_of_linearCombination (c • P) seen w hli' L hL']
  · have hno' : ¬ ∃ L : Fin seen.length → K,
        ∑ i : Fin seen.length, L i • (c • P) (seen.get i).term = (c • P) w.term := by
      rintro ⟨L, hL⟩
      apply hno
      refine ⟨L, ?_⟩
      have hL' : c • (∑ i : Fin seen.length, L i • P (seen.get i).term) = c • P w.term := by
        rw [Finset.smul_sum]
        simpa only [LinearMap.smul_apply, smul_comm c] using hL
      exact smul_right_injective W hc hL'
    rw [heq, meldStep_of_not_exists (c • P) seen w hno']

/-- **Unnormalised projection invariance** (Section 2.7.2, `main.tex:987-993`): running `meld`
with a globally rescaled operator `c • P` (`c ≠ 0`), such as omitting the hook-length
normalisation constant `1 / N`, produces the exact same output list as `meld P`. -/
theorem meld_smul {c : K} (hc : c ≠ 0) (P : V →ₗ[K] W)
    (unseen : List (WeightedTerm K V)) :
    meld (c • P) unseen = meld P unseen := by
  rw [meld_eq_foldl, meld_eq_foldl]
  have hfold : ∀ (seen xs : List (WeightedTerm K V)),
      LinearIndependent K (fun i : Fin seen.length ↦ P (seen.get i).term) →
        xs.foldl (meldStep (c • P)) seen = xs.foldl (meldStep P) seen := by
    intro seen xs
    induction xs generalizing seen with
    | nil => intro _; rfl
    | cons w ws ih =>
      intro hli
      simp only [List.foldl_cons, meldStep_smul hc P seen w hli]
      exact ih (meldStep P seen w) (meldStep_linearIndependent P seen w hli)
  refine hfold [] unseen ?_
  rw [Fintype.linearIndependent_iff]
  intro g _ i
  exact Fin.elim0 i

/-- **Denominator clearing for sums of normalised projectors** (Section 2.7.2, Eqs. (29)–(30),
`main.tex:1020-1025`): multiplying `∑ᵢ Nᵢ⁻¹ • Pᵢ` by `∏ᵢ Nᵢ` produces the integer-coefficient
combination `∑ᵢ (∏_{j ≠ i} Nⱼ) • Pᵢ`. -/
theorem clearedProjectorSum_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ι → K) (hN : ∀ i, N i ≠ 0) (P : ι → (V →ₗ[K] W)) :
    (∏ i : ι, N i) • (∑ i : ι, (N i)⁻¹ • P i) =
      ∑ i : ι, (∏ j ∈ Finset.univ.erase i, N j) • P i := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, ← Finset.mul_prod_erase Finset.univ N (Finset.mem_univ i),
    mul_comm (N i), mul_assoc, mul_inv_cancel₀ (hN i), mul_one]

/-- **Integer-arithmetic invariance for sums of projectors** (Section 2.7.2, `main.tex:1014-1027`):
clearing all hook-length denominators by `∏ᵢ Nᵢ` yields the exact same `meld` output as the
rationally normalised sum `∑ᵢ Nᵢ⁻¹ • Pᵢ`. -/
theorem meld_clearedProjectorSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ι → K) (hN : ∀ i, N i ≠ 0) (P : ι → (V →ₗ[K] W))
    (unseen : List (WeightedTerm K V)) :
    meld (∑ i : ι, (∏ j ∈ Finset.univ.erase i, N j) • P i) unseen =
      meld (∑ i : ι, (N i)⁻¹ • P i) unseen := by
  rw [← clearedProjectorSum_eq N hN P]
  exact meld_smul (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hN i) _ unseen

end MeldCore

/-! ### Row-Truncated Solve-and-Verify Linear Dependence (Section 2.7.3) -/

section TruncatedLinearDependence

variable {K : Type*} [Field K]

/-- **Existence of an invertible `k × k` row truncation** (Section 2.7.3, Eq. (27),
`main.tex:1070-1087`): if an `n × k` matrix `C` has linearly independent columns, then there exists
an injective row selection `r : Fin k ↪ Fin n` such that the truncated `k × k` submatrix
`C.submatrix r id` is invertible. -/
theorem exists_invertible_rowSubmatrix {n k : ℕ} (C : Matrix (Fin n) (Fin k) K)
    (hli : LinearIndependent K C.col) :
    ∃ r : Fin k ↪ Fin n, IsUnit (C.submatrix r id).det := by
  have hrow : LinearIndependent K Cᵀ.row := by
    simpa [Matrix.row_transpose] using hli
  obtain ⟨r, hdet⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hrow
  refine ⟨r, isUnit_iff_ne_zero.mpr ?_⟩
  have hsub : (Cᵀ.submatrix id r).det = (C.submatrix r id).det := by
    rw [← Matrix.det_transpose]
    rfl
  exact hsub ▸ hdet

/-- **Column-vs-row bound `k ≤ n`** (Section 2.7.3, `main.tex:1074-1079`): the number of linearly
independent columns `k` of an `n × k` projection matrix never exceeds the number of rows `n`. -/
theorem cols_le_rows_of_linearIndependent {n k : ℕ} (C : Matrix (Fin n) (Fin k) K)
    (hli : LinearIndependent K C.col) : k ≤ n := by
  obtain ⟨r, _⟩ := exists_invertible_rowSubmatrix C hli
  simpa using Fintype.card_le_of_injective r r.injective

/-- **Uniqueness of the truncated candidate solution** (Section 2.7.3, `main.tex:1084-1092`): if
`C *ᵥ L = lam` and `r : Fin k ↪ Fin n` selects an invertible `k × k` submatrix `Cᵣ`, then `L` is
uniquely determined as `L = Cᵣ⁻¹ *ᵥ (lam ∘ r)`. -/
theorem mulVec_eq_unique_truncated {n k : ℕ} (C : Matrix (Fin n) (Fin k) K)
    (r : Fin k ↪ Fin n) (hdet : IsUnit (C.submatrix r id).det)
    (L : Fin k → K) (lam : Fin n → K) (h : C *ᵥ L = lam) :
    L = (C.submatrix r id)⁻¹ *ᵥ (lam ∘ r) := by
  have hsub : C.submatrix r id *ᵥ L = lam ∘ r := by
    funext i
    have hi := congrFun h (r i)
    simpa [Matrix.mulVec, dotProduct, Matrix.submatrix] using hi
  rw [← hsub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- **Exactness of row-truncated solve-and-verify** (Section 2.7.3, Eqs. (26)–(27),
`main.tex:1084-1092`): given any invertible `k × k` row truncation `Cᵣ = C.submatrix r id` of the
`n × k` projection matrix `C`, the over-constrained system `C *ᵥ L = lam` has a solution if and
only if the candidate `L' = Cᵣ⁻¹ *ᵥ (lam ∘ r)` satisfies `C *ᵥ L' = lam`. -/
theorem mulVec_eq_iff_truncated_verify {n k : ℕ} (C : Matrix (Fin n) (Fin k) K)
    (r : Fin k ↪ Fin n) (hdet : IsUnit (C.submatrix r id).det) (lam : Fin n → K) :
    (∃ L : Fin k → K, C *ᵥ L = lam) ↔
      C *ᵥ ((C.submatrix r id)⁻¹ *ᵥ (lam ∘ r)) = lam := by
  constructor
  · rintro ⟨L, hL⟩
    rw [← mulVec_eq_unique_truncated C r hdet L lam hL]
    exact hL
  · intro h
    exact ⟨(C.submatrix r id)⁻¹ *ᵥ (lam ∘ r), h⟩

/-- Equivalence between matrix-vector form `C *ᵥ L = lam` (Eq. (27)) and linear combination of
columns `∑ j, L j • C.col j = lam` (Eq. (26)). -/
theorem mulVec_eq_iff_sum_col {n k : ℕ} (C : Matrix (Fin n) (Fin k) K)
    (L : Fin k → K) (lam : Fin n → K) :
    C *ᵥ L = lam ↔ ∑ j : Fin k, L j • C.col j = lam := by
  constructor <;> intro h <;> funext i
  · have hi := congrFun h i
    simpa [Matrix.mulVec, dotProduct, Matrix.col_apply, Finset.sum_apply, mul_comm] using hi
  · have hi := congrFun h i
    simpa [Matrix.mulVec, dotProduct, Matrix.col_apply, Finset.sum_apply, mul_comm] using hi

end TruncatedLinearDependence

/-! ### Multi-Term Side-Relation Projections (Section 3.3) -/

section SideRelations

/-- **General side-relation reduction** (Section 3.3, `main.tex:1379-1413`): when a linear
projection `P` has kernel equal to a side-relation subspace `S`, `meldPruned P` reduces an
expression to `[]` if and only if it belongs to `S`. -/
theorem meldPruned_eq_nil_iff_mem_sideRelation {K V W : Type*} [Field K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (P : V →ₗ[K] W) (S : Submodule K V) (hker : LinearMap.ker P = S)
    (unseen : List (WeightedTerm K V)) :
    meldPruned P unseen = [] ↔ evalTerms unseen ∈ S := by
  rw [meldPruned_eq_nil_iff, ← LinearMap.mem_ker, hker]

/-- The orthogonal projection `Q : ℚ³ →ₗ[ℚ] ℚ³` modulo the covariant-derivative commutator side
relation `X = Y + Z` (`X - Y - Z = 0`, Section 3.3, `main.tex:1391-1412`), mapping the three basis
terms to `(2X + Y + Z)/3`, `(X + 2Y - Z)/3`, and `(X - Y + 2Z)/3`. -/
def commutatorSideRelProj : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
  Matrix.toLin' (Matrix.of ![![(2 : ℚ) / 3, 1 / 3, 1 / 3],
                             ![1 / 3, 2 / 3, -(1 / 3)],
                             ![1 / 3, -(1 / 3), 2 / 3]])

/-- `commutatorSideRelProj` is idempotent (`Q ∘ Q = Q`). -/
theorem commutatorSideRelProj_idempotent :
    commutatorSideRelProj.comp commutatorSideRelProj = commutatorSideRelProj := by
  ext j i
  fin_cases j <;> fin_cases i <;>
    simp [commutatorSideRelProj, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;> norm_num

/-- The kernel of `commutatorSideRelProj` is precisely the 1-dimensional side-relation subspace
spanned by `X - Y - Z = ![1, -1, -1]`. -/
theorem mem_ker_commutatorSideRelProj_iff (v : Fin 3 → ℚ) :
    v ∈ LinearMap.ker commutatorSideRelProj ↔ ∃ c : ℚ, v = c • ![1, -1, -1] := by
  constructor
  · intro hv
    rw [LinearMap.mem_ker] at hv
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    have h2 := congrFun hv 2
    simp [commutatorSideRelProj, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] at h0 h1 h2
    refine ⟨v 0, ?_⟩
    funext i
    fin_cases i
    · simp
    · simp; linarith
    · simp; linarith
  · rintro ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    funext i
    fin_cases i <;>
      simp [commutatorSideRelProj, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] <;> ring

/-- Running `meld` with `commutatorSideRelProj` reduces any linear combination
`a X + b Y + c Z` to the two-term basis `(a + c) X + (b - c) Y` (Section 3.3,
`main.tex:1394-1396`). -/
theorem meld_commutatorSideRelProj (a b c : ℚ) :
    let e₀ : Fin 3 → ℚ := ![1, 0, 0]
    let e₁ : Fin 3 → ℚ := ![0, 1, 0]
    let e₂ : Fin 3 → ℚ := ![0, 0, 1]
    meld commutatorSideRelProj [⟨a, e₀⟩, ⟨b, e₁⟩, ⟨c, e₂⟩] = [⟨a + c, e₀⟩, ⟨b - c, e₁⟩] := by
  intro e₀ e₁ e₂
  have hQ0 : commutatorSideRelProj e₀ = ![2 / 3, 1 / 3, 1 / 3] := by
    funext i; fin_cases i <;>
      simp [commutatorSideRelProj, e₀, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
  have hQ1 : commutatorSideRelProj e₁ = ![1 / 3, 2 / 3, -(1 / 3)] := by
    funext i; fin_cases i <;>
      simp [commutatorSideRelProj, e₁, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
  have hQ2 : commutatorSideRelProj e₂ = ![1 / 3, -(1 / 3), 2 / 3] := by
    funext i; fin_cases i <;>
      simp [commutatorSideRelProj, e₂, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
  have hstep1 : meldStep commutatorSideRelProj [] ⟨a, e₀⟩ = [⟨a, e₀⟩] := by
    refine meldStep_of_not_exists _ _ _ ?_
    rintro ⟨L, hL⟩
    have h0 := congrFun hL 0
    simp [hQ0] at h0
    norm_num at h0
  have hstep2 : meldStep commutatorSideRelProj [⟨a, e₀⟩] ⟨b, e₁⟩ = [⟨a, e₀⟩, ⟨b, e₁⟩] := by
    refine meldStep_of_not_exists _ _ _ ?_
    rintro ⟨L, hL⟩
    have h0 := congrFun hL 0
    have h1 := congrFun hL 1
    simp [hQ0, hQ1] at h0 h1
    linarith
  have hli01 : LinearIndependent ℚ fun i : Fin [WeightedTerm.mk a e₀, ⟨b, e₁⟩].length ↦
      commutatorSideRelProj (([WeightedTerm.mk a e₀, ⟨b, e₁⟩]).get i).term := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp [Fin.sum_univ_two, hQ0, hQ1] at h0 h1
    intro i
    fin_cases i
    · change g 0 = 0; linarith
    · change g 1 = 0; linarith
  have hcomb : ∑ i : Fin [WeightedTerm.mk a e₀, ⟨b, e₁⟩].length,
      (![(1 : ℚ), -1] i) •
        commutatorSideRelProj (([WeightedTerm.mk a e₀, ⟨b, e₁⟩]).get i).term =
      commutatorSideRelProj e₂ := by
    funext i
    fin_cases i <;> simp [Fin.sum_univ_two, hQ0, hQ1, hQ2] <;> ring
  have hstep3 := meldStep_of_linearCombination commutatorSideRelProj [⟨a, e₀⟩, ⟨b, e₁⟩] ⟨c, e₂⟩
    hli01 ![1, -1] hcomb
  rw [meld_eq_foldl]
  simp only [List.foldl_cons, List.foldl_nil, hstep1, hstep2, hstep3]
  simp [List.ofFn_succ, sub_eq_add_neg]

/-- The literal linear map printed in `main.tex:1400-1408` of `arXiv:2208.11946`, sending
`e₀ ↦ (e₀ + e₁ + e₂)/2`, `e₁ ↦ (e₀ + e₁ - e₂)/2`, and `e₂ ↦ (-e₀ + e₁ + e₂)/2`. -/
def paperSideRelMap : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
  Matrix.toLin' (Matrix.of ![![(1 : ℚ) / 2, 1 / 2, -(1 / 2)],
                             ![1 / 2, 1 / 2, 1 / 2],
                             ![1 / 2, -(1 / 2), 1 / 2]])

/-- **Formalization note (`main.tex:1400-1408`)**: the literal map `paperSideRelMap` does not
annihilate the side relation `X - Y - Z = ![1, -1, -1]` (nor is it idempotent, since its third row
has flipped signs and its denominator is `2` rather than `3`; see `commutatorSideRelProj`). -/
theorem paperSideRelMap_not_annihilates_and_not_idempotent :
    paperSideRelMap ![1, -1, -1] ≠ 0 ∧
      paperSideRelMap (paperSideRelMap ![0, 0, 1]) ≠ paperSideRelMap ![0, 0, 1] := by
  constructor
  · intro h
    have h0 := congrFun h 0
    simp [paperSideRelMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] at h0
  · intro h
    have h0 := congrFun h 0
    simp [paperSideRelMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] at h0

end SideRelations

/-! ### Worked `meld` Examples from Sections 2.6.1–2.6.3 -/

section WorkedExamples

/-- **Weighted Bianchi reduction via `meld`** (Section 2.6.2, `main.tex:694-697`): given three terms
`t₁, t₂, t₃` whose projections satisfy the first Bianchi relation `P t₁ + P t₂ + P t₃ = 0` with
`P t₁, P t₂` linearly independent, `meld` reduces `a₁ t₁ + a₂ t₂ + a₃ t₃` to
`(a₁ - a₃) t₁ + (a₂ - a₃) t₂`. -/
theorem meld_weighted_bianchi {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (P : V →ₗ[K] W) (t₁ t₂ t₃ : V) (a₁ a₂ a₃ : K)
    (hli : LinearIndependent K ![P t₁, P t₂])
    (hbianchi : P t₁ + P t₂ + P t₃ = 0) :
    meld P [⟨a₁, t₁⟩, ⟨a₂, t₂⟩, ⟨a₃, t₃⟩] = [⟨a₁ - a₃, t₁⟩, ⟨a₂ - a₃, t₂⟩] := by
  have ht1 : P t₁ ≠ 0 := by
    have h0 := hli.ne_zero (0 : Fin 2)
    simpa using h0
  have hstep1 : meldStep P [] ⟨a₁, t₁⟩ = [⟨a₁, t₁⟩] := by
    refine meldStep_of_not_exists P [] ⟨a₁, t₁⟩ ?_
    rintro ⟨L, hL⟩
    exact ht1 (by simpa using hL.symm)
  have hstep2 : meldStep P [⟨a₁, t₁⟩] ⟨a₂, t₂⟩ = [⟨a₁, t₁⟩, ⟨a₂, t₂⟩] := by
    refine meldStep_of_not_exists P [⟨a₁, t₁⟩] ⟨a₂, t₂⟩ ?_
    rintro ⟨L, hL⟩
    have hL' : L 0 • P t₁ = P t₂ := by
      simpa [List.length_singleton] using hL
    have hsum : (L 0) • P t₁ + (-1 : K) • P t₂ = 0 := by
      rw [hL', neg_one_smul, add_neg_cancel]
    have hzero := Fintype.linearIndependent_iff.mp hli ![L 0, -1]
      (by simpa [Fin.sum_univ_two] using hsum) 1
    simp at hzero
  have hli12 : LinearIndependent K fun i : Fin [WeightedTerm.mk a₁ t₁, ⟨a₂, t₂⟩].length ↦
      P (([WeightedTerm.mk a₁ t₁, ⟨a₂, t₂⟩]).get i).term := by
    convert hli using 1
    funext i
    fin_cases i <;> rfl
  have hcomb : ∑ i : Fin [WeightedTerm.mk a₁ t₁, ⟨a₂, t₂⟩].length,
      (![(-1 : K), -1] i) • P (([WeightedTerm.mk a₁ t₁, ⟨a₂, t₂⟩]).get i).term = P t₃ := by
    change ∑ i : Fin 2, (![(-1 : K), -1] i) • P (([WeightedTerm.mk a₁ t₁, ⟨a₂, t₂⟩]).get i).term =
      P t₃
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_one_smul, List.get_eq_getElem,
      Fin.val_zero, Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ]
    exact eq_of_sub_eq_zero (by rw [← neg_zero, ← hbianchi]; abel)
  have hstep3 := meldStep_of_linearCombination P [⟨a₁, t₁⟩, ⟨a₂, t₂⟩] ⟨a₃, t₃⟩
    hli12 ![-1, -1] hcomb
  rw [meld_eq_foldl]
  simp only [List.foldl_cons, List.foldl_nil, hstep1, hstep2, hstep3]
  simp [List.ofFn_succ, sub_eq_add_neg]

/-- **Order dependence of `meld`** (Section 2.6.3, Eq. (19), `main.tex:738-743`): when
`P t₁ = 2 • P t₂` with `P t₂ ≠ 0` (as for `t₁ = R_{ijkl} R_{ijkl}` and `t₂ = R_{ijkl} R_{ikjl}`),
`meld` reduces `t₁ + t₂` to `(3/2) t₁` in forward order and to `3 t₂` in reverse order. -/
theorem meld_order_dependence {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W]
    (P : V →ₗ[ℚ] W) (t₁ t₂ : V) (ht2 : P t₂ ≠ 0) (hrel : P t₁ = (2 : ℚ) • P t₂) :
    meld P [⟨1, t₁⟩, ⟨1, t₂⟩] = [⟨3 / 2, t₁⟩] ∧
      meld P [⟨1, t₂⟩, ⟨1, t₁⟩] = [⟨3, t₂⟩] := by
  have ht1 : P t₁ ≠ 0 := by
    rw [hrel]
    exact smul_ne_zero (by norm_num) ht2
  constructor
  · have hstep1 : meldStep P [] ⟨1, t₁⟩ = [⟨1, t₁⟩] := by
      refine meldStep_of_not_exists P [] ⟨1, t₁⟩ ?_
      rintro ⟨L, hL⟩
      exact ht1 (by simpa using hL.symm)
    have hli1 : LinearIndependent ℚ fun i : Fin [WeightedTerm.mk (1 : ℚ) t₁].length ↦
        P (([WeightedTerm.mk (1 : ℚ) t₁]).get i).term := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      fin_cases i
      have hg' : g 0 • P t₁ = 0 := by simpa using hg
      exact (smul_eq_zero.mp hg').resolve_right ht1
    have hcomb : ∑ i : Fin [WeightedTerm.mk (1 : ℚ) t₁].length,
        (![(1 : ℚ) / 2] i) • P (([WeightedTerm.mk (1 : ℚ) t₁]).get i).term = P t₂ := by
      change ∑ i : Fin 1, (![(1 : ℚ) / 2] i) • P (([WeightedTerm.mk (1 : ℚ) t₁]).get i).term =
        P t₂
      rw [Fin.sum_univ_one]
      simp only [Matrix.cons_val_zero, List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
        hrel, smul_smul]
      norm_num
    have hstep2 := meldStep_of_linearCombination P [⟨1, t₁⟩] ⟨1, t₂⟩ hli1 ![1 / 2] hcomb
    rw [meld_eq_foldl]
    simp only [List.foldl_cons, List.foldl_nil, hstep1, hstep2]
    simp [List.ofFn_succ]
    norm_num
  · have hstep1 : meldStep P [] ⟨1, t₂⟩ = [⟨1, t₂⟩] := by
      refine meldStep_of_not_exists P [] ⟨1, t₂⟩ ?_
      rintro ⟨L, hL⟩
      exact ht2 (by simpa using hL.symm)
    have hli2 : LinearIndependent ℚ fun i : Fin [WeightedTerm.mk (1 : ℚ) t₂].length ↦
        P (([WeightedTerm.mk (1 : ℚ) t₂]).get i).term := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      fin_cases i
      have hg' : g 0 • P t₂ = 0 := by simpa using hg
      exact (smul_eq_zero.mp hg').resolve_right ht2
    have hcomb : ∑ i : Fin [WeightedTerm.mk (1 : ℚ) t₂].length,
        (![(2 : ℚ)] i) • P (([WeightedTerm.mk (1 : ℚ) t₂]).get i).term = P t₁ := by
      simp [hrel]
    have hstep2 := meldStep_of_linearCombination P [⟨1, t₂⟩] ⟨1, t₁⟩ hli2 ![2] hcomb
    rw [meld_eq_foldl]
    simp only [List.foldl_cons, List.foldl_nil, hstep1, hstep2]
    simp [List.ofFn_succ]
    norm_num

/-- **Mono-term antisymmetric `meld` example** (Section 2.6.1, `main.tex:620-625`): given two terms
`t₁, t₂` with equal nonzero projections `P t₁ = P t₂` (as for `A_{b a c}` and `A_{c b a}` of a
totally antisymmetric three-tensor), `meld` combines `t₁ + t₂` into `2 t₁` without rewriting `t₁`
into a lexicographically least canonical form. -/
theorem meld_equal_proj_pair {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (P : V →ₗ[K] W) (t₁ t₂ : V) (ht1 : P t₁ ≠ 0) (heq : P t₂ = P t₁) :
    meld P [⟨1, t₁⟩, ⟨1, t₂⟩] = [⟨2, t₁⟩] := by
  have hstep1 : meldStep P [] ⟨1, t₁⟩ = [⟨1, t₁⟩] := by
    refine meldStep_of_not_exists P [] ⟨1, t₁⟩ ?_
    rintro ⟨L, hL⟩
    exact ht1 (by simpa using hL.symm)
  have hli1 : LinearIndependent K fun i : Fin [WeightedTerm.mk (1 : K) t₁].length ↦
      P (([WeightedTerm.mk (1 : K) t₁]).get i).term := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    have hg' : g 0 • P t₁ = 0 := by simpa using hg
    exact (smul_eq_zero.mp hg').resolve_right ht1
  have hcomb : ∑ i : Fin [WeightedTerm.mk (1 : K) t₁].length,
      (![(1 : K)] i) • P (([WeightedTerm.mk (1 : K) t₁]).get i).term = P t₂ := by
    simp [heq]
  have hstep2 := meldStep_of_linearCombination P [⟨1, t₁⟩] ⟨1, t₂⟩ hli1 ![1] hcomb
  rw [meld_eq_foldl]
  simp only [List.foldl_cons, List.foldl_nil, hstep1, hstep2]
  simp [List.ofFn_succ, one_add_one_eq_two]

/-- Unconditional non-degenerate joint witness demonstrating `meld_weighted_bianchi` and
`meld_length_le_finrank` on a nontrivial 2-dimensional projection in `ℚ³`. -/
theorem meld_nonvacuity_witness :
    let e₀ : Fin 3 → ℚ := ![1, 0, 0]
    let e₁ : Fin 3 → ℚ := ![0, 1, 0]
    let e₂ : Fin 3 → ℚ := ![-1, -1, 0]
    LinearIndependent ℚ ![commutatorSideRelProj e₀, commutatorSideRelProj e₁] ∧
      commutatorSideRelProj e₀ + commutatorSideRelProj e₁ + commutatorSideRelProj e₂ = 0 ∧
      meld commutatorSideRelProj [⟨5, e₀⟩, ⟨3, e₁⟩, ⟨2, e₂⟩] = [⟨3, e₀⟩, ⟨1, e₁⟩] := by
  intro e₀ e₁ e₂
  have hQ0 : commutatorSideRelProj e₀ = ![2 / 3, 1 / 3, 1 / 3] := by
    funext i; fin_cases i <;>
      simp [commutatorSideRelProj, e₀, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
  have hQ1 : commutatorSideRelProj e₁ = ![1 / 3, 2 / 3, -(1 / 3)] := by
    funext i; fin_cases i <;>
      simp [commutatorSideRelProj, e₁, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
  have hli : LinearIndependent ℚ ![commutatorSideRelProj e₀, commutatorSideRelProj e₁] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp [Fin.sum_univ_two, hQ0, hQ1] at h0 h1
    intro i
    fin_cases i
    · change g 0 = 0; linarith
    · change g 1 = 0; linarith
  have hsum :
      commutatorSideRelProj e₀ + commutatorSideRelProj e₁ + commutatorSideRelProj e₂ = 0 := by
    have he : e₀ + e₁ + e₂ = 0 := by
      funext i; fin_cases i <;> simp [e₀, e₁, e₂]
    rw [← map_add, ← map_add, he, map_zero]
  refine ⟨hli, hsum, ?_⟩
  have hm := meld_weighted_bianchi commutatorSideRelProj e₀ e₁ e₂ 5 3 2 hli hsum
  simpa [show (5 : ℚ) - 2 = 3 by norm_num, show (3 : ℚ) - 2 = 1 by norm_num] using hm

end WorkedExamples

end Papers.arxiv_2208_11946
