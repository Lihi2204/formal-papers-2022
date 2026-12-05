module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svyatoslav Gryaznov, Pavel Pudlák, Navid
   Talebanfard, "Linear Branching Programs and Directional Affine Extractors",
   lipics-ccc-2022-4, DOI: https://doi.org/10.4230/LIPIcs.CCC.2022.4. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2022_4.Defs
public import Papers.lipics_ccc_2022_4.FullPrograms
public import PaperLib.Computability.ProofComplexity.LinearResolution

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases

/-!
# Equivalence of Regular `Res[⊕]` and Weakly Read-Once Linear BPs (Section 6, Theorem 20)

This module formalizes Theorem 20 of Gryaznov, Pudlák, and Talebanfard:

- `theorem_20_part1`: any `Res[⊕]` refutation `R` of a nonempty CNF `F` converts to a `LinearBP`
  solving the search problem for `F` of size at most `R.size`, which is weakly read-once whenever
  `R` is regular.
- `theorem_20_part2`: any weakly read-once `LinearBP` solving the search problem for `F` converts
  to a regular `Res[⊕]` refutation `R` of `F` of size at most `9 * n * P.size + 1`.
- `theorem_20_nonvacuity`: concrete non-vacuity witness instantiating both directions on an
  unsatisfiable `1`-variable CNF.
-/

public section

namespace Papers.lipics_ccc_2022_4

open PaperLib.ProofComplexity
open LinearBP
open scoped symmDiff

/-! ### Conversion and Linear Algebra Helpers -/

section Helpers

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private theorem zmodToBool_add (a b : ZMod 2) :
    zmodToBool (a + b) = xor (zmodToBool a) (zmodToBool b) := by
  revert a b; decide

private theorem boolToZMod_xor (a b : Bool) :
    boolToZMod (xor a b) = boolToZMod a + boolToZMod b := by
  cases a <;> cases b <;> decide

private theorem parityBool_insert {V : Type*} [DecidableEq V] (v : V) (S : Finset V)
    (hv : v ∉ S) (σ : V → Bool) :
    parityBool (insert v S) σ = xor (σ v) (parityBool S σ) := by
  have hsymm : insert v S = ({v} : Finset V) ∆ S := by
    ext x
    by_cases hxv : x = v <;> by_cases hxS : x ∈ S <;> simp_all [Finset.mem_symmDiff]
  rw [hsymm, parityBool_symmDiff, parityBool_singleton]

private theorem parityBool_eq_zmodToBool_finsetToForm {n : ℕ} (S : Finset (Fin n))
    (x : Fin n → ZMod 2) :
    parityBool S (fun i => zmodToBool (x i)) = zmodToBool (finsetToForm S x) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [parityBool_empty, finsetToForm_apply, Finset.sum_empty, zmodToBool_zero]
  | insert i S hi ih =>
    rw [parityBool_insert i S hi, finsetToForm_apply, Finset.sum_insert hi,
      ← finsetToForm_apply, zmodToBool_add, ih]

private theorem linearEq_eval_eq_true_iff {n : ℕ} (e : LinearEq (Fin n))
    (x : Fin n → ZMod 2) :
    e.eval (fun i => zmodToBool (x i)) = true ↔ finsetToForm e.vars x = boolToZMod e.rhs := by
  rw [LinearEq.eval_eq_true_iff, parityBool_eq_zmodToBool_finsetToForm]
  constructor
  · intro h
    rw [← boolToZMod_zmodToBool (finsetToForm e.vars x), h]
  · intro h
    rw [h, zmodToBool_boolToZMod]

private theorem linearEq_eval_eq_false_iff {n : ℕ} (e : LinearEq (Fin n))
    (x : Fin n → ZMod 2) :
    e.eval (fun i => zmodToBool (x i)) = false ↔ finsetToForm e.vars x ≠ boolToZMod e.rhs := by
  rw [← Bool.not_eq_true, linearEq_eval_eq_true_iff]

private theorem linearClause_eval_eq_false_iff {n : ℕ} (C : LinearClause (Fin n))
    (x : Fin n → ZMod 2) :
    LinearClause.eval C (fun i => zmodToBool (x i)) = false ↔
      ∀ e ∈ C, finsetToForm e.vars x ≠ boolToZMod e.rhs := by
  rw [← Bool.not_eq_true, LinearClause.eval_eq_true_iff]
  push Not
  refine ⟨fun h e he => (linearEq_eval_eq_false_iff e x).mp ?_, fun h e he => ?_⟩
  · exact Bool.eq_false_iff.mpr fun htr =>
      h e he ((LinearEq.eval_eq_true_iff e _).mp htr)
  · intro hp
    exact h e he ((linearEq_eval_eq_true_iff e x).mp
      ((LinearEq.eval_eq_true_iff e _).mpr hp))

private theorem finsetToForm_formToFinset {n : ℕ} (q : LinearForm n) :
    finsetToForm (formToFinset q) = q := by
  refine LinearMap.ext fun x => ?_
  have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [finsetToForm_apply]
  conv_rhs => rw [hx]
  rw [map_sum]
  have hterm : ∀ i : Fin n,
      q (x i • Pi.single i (1 : ZMod 2)) = if i ∈ formToFinset q then x i else 0 := by
    intro i
    rw [map_smul, smul_eq_mul]
    rcases zmod2_cases (q (Pi.single i 1)) with h0 | h1
    · have hnot : i ∉ formToFinset q := fun h => by
        obtain ⟨_, hq1⟩ := Finset.mem_filter.mp h
        rw [h0] at hq1
        exact absurd hq1 (by decide)
      simp [h0, hnot]
    · have hmem : i ∈ formToFinset q := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩
      simp [h1, hmem]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]

private theorem finsetToForm_singleton {n : ℕ} (i : Fin n) :
    finsetToForm ({i} : Finset (Fin n)) = LinearMap.proj i := by
  refine LinearMap.ext fun x => ?_
  rw [finsetToForm_apply, Finset.sum_singleton, LinearMap.proj_apply]

private theorem eval_eq_dual_apply {n : ℕ} (F : LinearForm n →ₗ[ZMod 2] ZMod 2)
    (q : LinearForm n) : q (fun i => F (LinearMap.proj i)) = F q := by
  have hq : q = ∑ i : Fin n, q (Pi.single i 1) • LinearMap.proj i := by
    refine LinearMap.ext fun x => ?_
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    simp [map_sum, map_smul, Finset.sum_apply, mul_comm]
  conv_rhs => rw [hq, map_sum]
  conv_lhs => rw [hq]
  simp [Finset.sum_apply]

private theorem exists_vec_vanish_and_eval_one {n : ℕ}
    (U : Submodule (ZMod 2) (LinearForm n)) (q : LinearForm n) (hq : q ∉ U) :
    ∃ y : Fin n → ZMod 2, (∀ u ∈ U, u y = 0) ∧ q y = 1 := by
  classical
  let S : Submodule (ZMod 2) (LinearForm n) := Submodule.span (ZMod 2) {q}
  have hS_cases : ∀ x ∈ S, x = 0 ∨ x = q := by
    intro x hx
    change x ∈ Submodule.span (ZMod 2) {q} at hx
    rw [Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    rcases zmod2_cases c with rfl | rfl
    · exact Or.inl (zero_smul _ _)
    · exact Or.inr (one_smul _ _)
  have hSU : S ⊓ U = ⊥ := by
    apply le_antisymm _ bot_le
    rintro x ⟨hxS, hxU⟩
    rcases hS_cases x hxS with rfl | rfl
    · simp
    · exact absurd hxU hq
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (S ⊔ U)
  have hcompl : IsCompl S (U ⊔ C) := by
    refine ⟨disjoint_iff.mpr (le_antisymm (fun x hx => ?_) bot_le),
      codisjoint_iff.mpr (by rw [← sup_assoc, hC.sup_eq_top])⟩
    obtain ⟨hxS, hxUC⟩ := Submodule.mem_inf.mp hx
    obtain ⟨u, hu, c, hc, rfl⟩ := Submodule.mem_sup.mp hxUC
    have hc0 : c = 0 := by
      have hcMem : c ∈ (S ⊔ U) ⊓ C := by
        refine ⟨?_, hc⟩
        simpa using Submodule.sub_mem _ (Submodule.mem_sup_left hxS) (Submodule.mem_sup_right hu)
      rwa [hC.inf_eq_bot] at hcMem
    subst hc0
    rw [add_zero] at hxS ⊢
    have huMem : u ∈ S ⊓ U := ⟨hxS, hu⟩
    rwa [hSU] at huMem
  have hq_ne : q ≠ 0 := fun h0 => hq (h0 ▸ U.zero_mem)
  have hqq : q + q = 0 := by
    ext z
    simp [zmod2_add_self]
  let fS : S →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => if x.1 = 0 then 0 else 1
      map_add' := fun x y => by
        rcases hS_cases x.1 x.2 with hx0 | hxq <;> rcases hS_cases y.1 y.2 with hy0 | hyq
        · simp [hx0, hy0]
        · simp [hx0, hyq, hq_ne]
        · simp [hxq, hy0, hq_ne]
        · have hxy : (x + y).1 = 0 := by
            change x.1 + y.1 = 0
            rw [hxq, hyq, hqq]
          simp only [hxy, hxq, hyq, ↓reduceIte, hq_ne]
          decide
      map_smul' := fun c x => by
        rcases zmod2_cases c with rfl | rfl
        · simp
        · simp }
  let F : LinearForm n →ₗ[ZMod 2] ZMod 2 := fS.comp (Submodule.projectionOnto S (U ⊔ C) hcompl)
  refine ⟨fun i => F (LinearMap.proj i), fun u hu => ?_, ?_⟩
  · rw [eval_eq_dual_apply]
    change fS (Submodule.projectionOnto S (U ⊔ C) hcompl u) = 0
    rw [Submodule.projectionOnto_apply_right hcompl ⟨u, Submodule.mem_sup_left hu⟩, map_zero]
  · rw [eval_eq_dual_apply]
    have hmem : q ∈ S := Submodule.subset_span rfl
    change fS (Submodule.projectionOnto S (U ⊔ C) hcompl q) = 1
    rw [Submodule.projectionOnto_apply_left hcompl ⟨q, hmem⟩]
    simp [fS, hq_ne]

end Helpers

/-! ### Theorem 20(1): Regular `Res[⊕]` Refutations to Weakly Read-Once Linear BPs -/

section Part1

private def skipWeak {n : ℕ} {F : CNFFormula n} (R : ResXorDAG n F) (v : Fin R.size) :
    Fin R.size :=
  match h : R.step v with
  | .weaken p =>
    have : R.rank p < R.rank v := (R.weaken_valid v p h).2
    skipWeak R p
  | .ax _ => v
  | .resolve _ _ _ => v
termination_by R.rank v

private theorem skipWeak_rank_le {n : ℕ} {F : CNFFormula n} (R : ResXorDAG n F)
    (v : Fin R.size) : R.rank (skipWeak R v) ≤ R.rank v := by
  have hrec : ∀ r (v : Fin R.size), R.rank v = r → R.rank (skipWeak R v) ≤ R.rank v := by
    intro r; induction r using Nat.strong_induction_on with | _ r ih =>
      intro v hr; subst hr; unfold skipWeak; split
      · rename_i p h; have hlt := (R.weaken_valid v p h).2
        exact (ih (R.rank p) hlt p rfl).trans hlt.le
      · exact le_rfl
      · exact le_rfl
  exact hrec (R.rank v) v rfl

private theorem skipWeak_derivedFrom {n : ℕ} {F : CNFFormula n} (R : ResXorDAG n F)
    (v : Fin R.size) : R.DerivedFrom v (skipWeak R v) := by
  have hrec : ∀ r (v : Fin R.size), R.rank v = r → R.DerivedFrom v (skipWeak R v) := by
    intro r; induction r using Nat.strong_induction_on with | _ r ih =>
      intro v hr; subst hr; unfold skipWeak; split
      · rename_i p h; have hlt := (R.weaken_valid v p h).2
        exact Relation.ReflTransGen.head (Or.inl h) (ih (R.rank p) hlt p rfl)
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.refl
  exact hrec (R.rank v) v rfl

private theorem skipWeak_semImplies {n : ℕ} {F : CNFFormula n} (R : ResXorDAG n F)
    (v : Fin R.size) : LinearClause.SemImplies (R.clause (skipWeak R v)) (R.clause v) := by
  have hrec : ∀ r (v : Fin R.size), R.rank v = r →
      LinearClause.SemImplies (R.clause (skipWeak R v)) (R.clause v) := by
    intro r; induction r using Nat.strong_induction_on with | _ r ih =>
      intro v hr; subst hr; unfold skipWeak; split
      · rename_i p h; have hlt := (R.weaken_valid v p h).2
        intro σ hσ; exact (R.weaken_valid v p h).1 σ (ih (R.rank p) hlt p rfl σ hσ)
      · exact fun _ hσ => hσ
      · exact fun _ hσ => hσ
  exact hrec (R.rank v) v rfl

private theorem skipWeak_not_weaken {n : ℕ} {F : CNFFormula n} (R : ResXorDAG n F)
    (v : Fin R.size) : ∀ p, R.step (skipWeak R v) ≠ .weaken p := by
  have hrec : ∀ r (v : Fin R.size), R.rank v = r → ∀ p, R.step (skipWeak R v) ≠ .weaken p := by
    intro r; induction r using Nat.strong_induction_on with | _ r ih =>
      intro v hr p; subst hr; unfold skipWeak; split
      · rename_i p' h; exact ih (R.rank p') (R.weaken_valid v p' h).2 p' rfl p
      · rename_i idx h; rw [h]; intro hc; cases hc
      · rename_i q p0 p1 h; rw [h]; intro hc; cases hc
  exact hrec (R.rank v) v rfl

private def resToBP {n : ℕ} {F : CNFFormula n} (hF : 0 < F.length) (R : ResXorDAG n F) :
    LinearBP n (Fin F.length) where
  size := R.size
  source := skipWeak R R.root
  step v :=
    match R.step v with
    | .ax idx => .sink idx
    | .resolve q p0 p1 => .query (finsetToForm q) (skipWeak R p1) (skipWeak R p0)
    | .weaken _ => .sink ⟨0, hF⟩
  rank := R.rank
  rank_lt_zero v q c0 c1 h := by
    cases hsv : R.step v with
    | ax idx => simp only [hsv] at h; cases h
    | weaken p => simp only [hsv] at h; cases h
    | resolve q' p0 p1 =>
      simp only [hsv] at h
      obtain ⟨_, rfl, _⟩ := BPStep.query.inj h
      exact (skipWeak_rank_le R p1).trans_lt (R.resolve_valid v q' p0 p1 hsv).2.2.2
  rank_lt_one v q c0 c1 h := by
    cases hsv : R.step v with
    | ax idx => simp only [hsv] at h; cases h
    | weaken p => simp only [hsv] at h; cases h
    | resolve q' p0 p1 =>
      simp only [hsv] at h
      obtain ⟨_, _, rfl⟩ := BPStep.query.inj h
      exact (skipWeak_rank_le R p0).trans_lt (R.resolve_valid v q' p0 p1 hsv).2.2.1

private theorem resToBP_step_query {n : ℕ} {F : CNFFormula n} (hF : 0 < F.length)
    (R : ResXorDAG n F) {v c0 c1 : Fin R.size} {q : LinearForm n}
    (hs : (resToBP hF R).step v = .query q c0 c1) :
    ∃ (qv : Finset (Fin n)) (p0 p1 : Fin R.size),
      R.step v = .resolve qv p0 p1 ∧ q = finsetToForm qv ∧
      c0 = skipWeak R p1 ∧ c1 = skipWeak R p0 := by
  dsimp only [resToBP] at hs
  cases hsv : R.step v with
  | ax idx => simp only [hsv] at hs; cases hs
  | weaken p => simp only [hsv] at hs; cases hs
  | resolve qv p0 p1 =>
    simp only [hsv] at hs
    obtain ⟨rfl, rfl, rfl⟩ := BPStep.query.inj hs
    exact ⟨qv, p0, p1, rfl, rfl, rfl, rfl⟩

private theorem resToBP_evalAt_falsifies {n : ℕ} {F : CNFFormula n} (hF : 0 < F.length)
    (R : ResXorDAG n F) (x : Fin n → ZMod 2) :
    ∀ r (v : Fin R.size), R.rank v = r →
      (∀ p, R.step v ≠ .weaken p) →
      LinearClause.eval (R.clause v) (fun i => zmodToBool (x i)) = false →
      evalCNFClause (F.get ((resToBP hF R).evalAt v x)) (fun i => zmodToBool (x i)) = false := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro v hr hnw hfalse
    subst hr
    cases hsv : R.step v with
    | weaken p => exact absurd hsv (hnw p)
    | ax idx =>
      have hst : (resToBP hF R).step v = .sink idx := by dsimp only [resToBP]; simp [hsv]
      rw [LinearBP.evalAt_sink _ hst, ← LinearClause.eval_ofCNFClause, ← R.ax_valid v idx hsv]
      exact hfalse
    | resolve q p0 p1 =>
      have hres := R.resolve_valid v q p0 p1 hsv
      have hst : (resToBP hF R).step v =
          .query (finsetToForm q) (skipWeak R p1) (skipWeak R p0) := by
        dsimp only [resToBP]; simp [hsv]
      have hskip : ∀ {p}, LinearClause.eval (R.clause p) (fun i => zmodToBool (x i)) = false →
          LinearClause.eval (R.clause (skipWeak R p)) (fun i => zmodToBool (x i)) = false := by
        intro p hp
        by_contra hnt
        have htr := skipWeak_semImplies R p _ (Bool.eq_true_of_not_eq_false hnt)
        rw [hp] at htr; cases htr
      by_cases hq : finsetToForm q x = 0
      · rw [LinearBP.evalAt_query_zero _ hst hq]
        have hp1_false : LinearClause.eval (R.clause p1) (fun i => zmodToBool (x i)) = false := by
          rw [linearClause_eval_eq_false_iff] at hfalse ⊢
          intro e he hsat
          rcases hres.2.1 e he with rfl | hev
          · rw [boolToZMod_true] at hsat
            exact absurd (hsat.symm.trans hq) (by decide)
          · exact hfalse e hev hsat
        exact ih _ ((skipWeak_rank_le R p1).trans_lt hres.2.2.2) (skipWeak R p1) rfl
          (skipWeak_not_weaken R p1) (hskip hp1_false)
      · rw [LinearBP.evalAt_query_one _ hst hq]
        have hp0_false : LinearClause.eval (R.clause p0) (fun i => zmodToBool (x i)) = false := by
          rw [linearClause_eval_eq_false_iff] at hfalse ⊢
          intro e he hsat
          rcases hres.1 e he with rfl | hev
          · rw [boolToZMod_false] at hsat; exact hq hsat
          · exact hfalse e hev hsat
        exact ih _ ((skipWeak_rank_le R p0).trans_lt hres.2.2.1) (skipWeak R p0) rfl
          (skipWeak_not_weaken R p0) (hskip hp0_false)

private theorem resToBP_path_derivedFrom {n : ℕ} {F : CNFFormula n} (hF : 0 < F.length)
    (R : ResXorDAG n F) {u v : Fin (resToBP hF R).size}
    (p : (resToBP hF R).PathFrom u v) : R.DerivedFrom u v := by
  induction p with
  | nil _ => exact Relation.ReflTransGen.refl
  | @step u' w' v' q c0 c1 b hs hw rest ih =>
    obtain ⟨qu, p0, p1, hsu, _, rfl, rfl⟩ := resToBP_step_query hF R hs
    have huw : R.DerivedFrom u' w' := by
      by_cases hb : b = 0
      · simp only [hb, ↓reduceIte] at hw; subst hw
        exact Relation.ReflTransGen.head (Or.inr ⟨qu, p0, p1, hsu, Or.inr rfl⟩)
          (skipWeak_derivedFrom R p1)
      · simp only [hb, ↓reduceIte] at hw; subst hw
        exact Relation.ReflTransGen.head (Or.inr ⟨qu, p0, p1, hsu, Or.inl rfl⟩)
          (skipWeak_derivedFrom R p0)
    exact Relation.ReflTransGen.trans huw ih

private theorem resToBP_path_queries {n : ℕ} {F : CNFFormula n} (hF : 0 < F.length)
    (R : ResXorDAG n F) {u v : Fin (resToBP hF R).size}
    (p : (resToBP hF R).PathFrom u v) {f : LinearForm n} (hf : f ∈ p.queries) :
    ∃ (w : Fin R.size) (q' : Finset (Fin n)) (u0 u1 : Fin R.size),
      R.step w = .resolve q' u0 u1 ∧ (R.DerivedFrom u0 v ∨ R.DerivedFrom u1 v) ∧
      f = finsetToForm q' := by
  induction p with
  | nil _ => rw [PathFrom.queries_nil] at hf; simp at hf
  | @step u' w' v' q c0 c1 b hs hw rest ih =>
    rw [PathFrom.queries_step, List.mem_cons] at hf
    rcases hf with rfl | hf_rest
    · obtain ⟨qu, p0, p1, hsu, rfl, rfl, rfl⟩ := resToBP_step_query hF R hs
      have hrest : R.DerivedFrom w' v' := resToBP_path_derivedFrom hF R rest
      refine ⟨u', qu, p0, p1, hsu, ?_, rfl⟩
      by_cases hb : b = 0
      · simp only [hb, ↓reduceIte] at hw
        subst hw
        exact Or.inr (Relation.ReflTransGen.trans (skipWeak_derivedFrom R p1) hrest)
      · simp only [hb, ↓reduceIte] at hw
        subst hw
        exact Or.inl (Relation.ReflTransGen.trans (skipWeak_derivedFrom R p0) hrest)
    · exact ih hf_rest

/-- **Theorem 20(1)**: every `Res[⊕]` refutation `R` of a nonempty CNF formula `F` yields a
`LinearBP` of size at most `R.size` solving the search problem for `F`, which is weakly read-once
whenever `R` is regular. -/
theorem theorem_20_part1 {n : ℕ} {F : CNFFormula n} (hF : 0 < F.length)
    (R : ResXorDAG n F) :
    ∃ P : LinearBP n (Fin F.length),
      SolvesSearchProblem F P ∧ P.size ≤ R.size ∧
      (R.IsRegular → P.IsWeaklyReadOnce) := by
  refine ⟨resToBP hF R, ?_, le_rfl, ?_⟩
  · intro x
    rw [LinearBP.eval_eq_evalAt]
    have hroot : LinearClause.eval (R.clause R.root) (fun i => zmodToBool (x i)) = false := by
      rw [R.root_empty, LinearClause.eval_nil]
    have hsw : LinearClause.eval (R.clause (skipWeak R R.root))
        (fun i => zmodToBool (x i)) = false := by
      by_contra hnt
      have htr : LinearClause.eval (R.clause (skipWeak R R.root))
          (fun i => zmodToBool (x i)) = true := Bool.eq_true_of_not_eq_false hnt
      have hv := skipWeak_semImplies R R.root _ htr
      rw [hroot] at hv
      cases hv
    exact resToBP_evalAt_falsifies hF R x _ (skipWeak R R.root) rfl
      (skipWeak_not_weaken R R.root) hsw
  · intro hreg v q c0 c1 hs hpre
    obtain ⟨qv, p0, p1, hsv, rfl, _, _⟩ := resToBP_step_query hF R hs
    have hsub : (resToBP hF R).Pre v ≤ Submodule.span (ZMod 2)
        { f : LinearForm n | ∃ (w : Fin R.size) (q' : Finset (Fin n)) (u0 u1 : Fin R.size),
          R.step w = .resolve q' u0 u1 ∧ (R.DerivedFrom u0 v ∨ R.DerivedFrom u1 v) ∧
          f = finsetToForm q' } := by
      dsimp only [Pre]
      rw [Submodule.span_le]
      rintro f ⟨p, hf⟩
      exact Submodule.subset_span (resToBP_path_queries hF R p hf)
    exact hreg v qv p0 p1 hsv (hsub hpre)

end Part1

/-! ### Theorem 20(2): Weakly Read-Once Linear BPs to Regular `Res[⊕]` Refutations -/

section Part2

private def pathStep0 {n : ℕ} {Out : Type} {P : LinearBP n Out} {u c0 c1 v : Fin P.size}
    {q : LinearForm n} (hs : P.step u = .query q c0 c1) (rest : P.PathFrom c0 v) :
    P.PathFrom u v := .step q c0 c1 0 hs rfl rest

private def pathStep1 {n : ℕ} {Out : Type} {P : LinearBP n Out} {u c0 c1 v : Fin P.size}
    {q : LinearForm n} (hs : P.step u = .query q c0 c1) (rest : P.PathFrom c1 v) :
    P.PathFrom u v :=
  .step q c0 c1 1 hs (ite_eq_right_iff.mpr fun h => absurd h (by decide)).symm rest

private theorem queries_pathStep0 {n : ℕ} {Out : Type} {P : LinearBP n Out}
    {u c0 c1 v : Fin P.size} {q : LinearForm n} (hs : P.step u = .query q c0 c1)
    (rest : P.PathFrom c0 v) : (pathStep0 hs rest).queries = q :: rest.queries := rfl

private theorem queries_pathStep1 {n : ℕ} {Out : Type} {P : LinearBP n Out}
    {u c0 c1 v : Fin P.size} {q : LinearForm n} (hs : P.step u = .query q c0 c1)
    (rest : P.PathFrom c1 v) : (pathStep1 hs rest).queries = q :: rest.queries := rfl

private theorem answers_pathStep0 {n : ℕ} {Out : Type} {P : LinearBP n Out}
    {u c0 c1 v : Fin P.size} {q : LinearForm n} (hs : P.step u = .query q c0 c1)
    (rest : P.PathFrom c0 v) : (pathStep0 hs rest).answers = (q, 0) :: rest.answers := rfl

private theorem answers_pathStep1 {n : ℕ} {Out : Type} {P : LinearBP n Out}
    {u c0 c1 v : Fin P.size} {q : LinearForm n} (hs : P.step u = .query q c0 c1)
    (rest : P.PathFrom c1 v) : (pathStep1 hs rest).answers = (q, 1) :: rest.answers := rfl

private theorem evalAt_eq_of_mem_affineSet {n : ℕ} {Out : Type} {P : LinearBP n Out}
    {u v : Fin P.size} (p : P.PathFrom u v) {x : Fin n → ZMod 2} (hx : x ∈ p.affineSet) :
    P.evalAt u x = P.evalAt v x := by
  induction p with
  | nil _ => rfl
  | step q c0 c1 b hs hw rest ih =>
    rw [PathFrom.mem_affineSet] at hx
    have hqx : q x = b := hx (q, b) (by rw [PathFrom.answers_step]; exact List.Mem.head _)
    have hrest : x ∈ rest.affineSet := (PathFrom.mem_affineSet rest x).mpr fun qa hqa =>
      hx qa (by rw [PathFrom.answers_step]; exact List.Mem.tail _ hqa)
    by_cases hb : b = 0
    · simp only [hb, ↓reduceIte] at hw; subst hw
      rw [LinearBP.evalAt_query_zero P hs (hb ▸ hqx), ih hrest]
    · simp only [hb, ↓reduceIte] at hw; subst hw
      rw [LinearBP.evalAt_query_one P hs (hqx.symm ▸ hb), ih hrest]

private theorem pathFrom_last_step {n : ℕ} {Out : Type} {P : LinearBP n Out}
    {u w : Fin P.size} (p : P.PathFrom u w) :
    (u = w ∧ p.answers = [] ∧ p.queries = []) ∨
    ∃ (m : Fin P.size) (q : LinearForm n) (c0 c1 : Fin P.size) (b : ZMod 2)
      (pm : P.PathFrom u m), pm.length < p.length ∧ P.step m = .query q c0 c1 ∧
      w = (if b = 0 then c0 else c1) ∧
      p.answers = pm.answers ++ [(q, b)] ∧ p.queries = pm.queries ++ [q] := by
  induction p with
  | nil _ => exact Or.inl ⟨rfl, rfl, rfl⟩
  | @step u' w' v' q' c0' c1' b' hs' hw' rest ih =>
    rcases ih with ⟨rfl, hans, hq⟩ | ⟨m, q, c0, c1, b, pm, hlen, hsm, hwm, hans, hq⟩
    · refine Or.inr ⟨u', q', c0', c1', b', .nil u', ?_, hs', hw', ?_, ?_⟩
      · rw [PathFrom.length_nil, PathFrom.length_step]; omega
      · rw [PathFrom.answers_step, PathFrom.answers_nil, hans]; rfl
      · rw [PathFrom.queries_step, PathFrom.queries_nil, hq]; rfl
    · refine Or.inr ⟨m, q, c0, c1, b, .step q' c0' c1' b' hs' hw' pm, ?_, hsm, hwm, ?_, ?_⟩
      · rw [PathFrom.length_step, PathFrom.length_step]; omega
      · rw [PathFrom.answers_step, PathFrom.answers_step, hans]; rfl
      · rw [PathFrom.queries_step, PathFrom.queries_step, hq]; rfl

private theorem affineSet_add_direction {n : ℕ} {Out : Type} {P : LinearBP n Out}
    {u v : Fin P.size} (p : P.PathFrom u v) {x y : Fin n → ZMod 2}
    (hx : x ∈ p.affineSet) (hy : ∀ q ∈ p.queries, q y = 0) : x + y ∈ p.affineSet := by
  induction p with
  | nil _ => rw [PathFrom.mem_affineSet, PathFrom.answers_nil]; simp
  | step q c0 c1 b hs hw rest ih =>
    rw [PathFrom.mem_affineSet, PathFrom.answers_step] at hx ⊢
    intro qa hqa
    rcases List.mem_cons.mp hqa with rfl | hqa'
    · have hqx := hx (q, b) (List.Mem.head _)
      have hqy := hy q (by rw [PathFrom.queries_step]; exact List.Mem.head _)
      simp [hqx, hqy]
    · have hrestx : x ∈ rest.affineSet := (PathFrom.mem_affineSet rest x).mpr fun qa' hqa'' =>
        hx qa' (List.Mem.tail _ hqa'')
      have hresty : ∀ q' ∈ rest.queries, q' y = 0 := fun q' hq' =>
        hy q' (by rw [PathFrom.queries_step]; exact List.Mem.tail _ hq')
      exact (PathFrom.mem_affineSet rest (x + y)).mp (ih hrestx hresty) qa hqa'

private theorem path_affineSet_nonempty {n : ℕ} {Out : Type} {P : LinearBP n Out}
    (hw : P.IsWeaklyReadOnce) {v : Fin P.size} (p : P.PathFrom P.source v) :
    ∃ x : Fin n → ZMod 2, x ∈ p.affineSet := by
  have hrec : ∀ k (v : Fin P.size) (p : P.PathFrom P.source v),
      p.length = k → ∃ x : Fin n → ZMod 2, x ∈ p.affineSet := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v p hk
      subst hk
      rcases pathFrom_last_step p with ⟨_, hans, _⟩ |
          ⟨m, q, c0, c1, b, pm, hlen, hsm, _, hans, _⟩
      · refine ⟨0, ?_⟩
        rw [PathFrom.mem_affineSet, hans]
        simp
      · obtain ⟨x, hx⟩ := ih pm.length hlen m pm rfl
        have hq_not : q ∉ P.Pre m := hw m q c0 c1 hsm
        obtain ⟨y, hy_pre, hyq⟩ := exists_vec_vanish_and_eval_one (P.Pre m) q hq_not
        have hy_pm : ∀ q' ∈ pm.queries, q' y = 0 := fun q' hq' =>
          hy_pre q' (Submodule.subset_span ⟨pm, hq'⟩)
        have hxy_pm : x + y ∈ pm.affineSet := affineSet_add_direction pm hx hy_pm
        have hpm_q : ∀ z ∈ pm.affineSet, q z = b → z ∈ p.affineSet := by
          intro z hz hqz
          rw [PathFrom.mem_affineSet, hans]
          intro qa hqa
          rcases List.mem_append.mp hqa with h1 | h2
          · exact (PathFrom.mem_affineSet pm z).mp hz qa h1
          · rw [List.mem_singleton] at h2
            rw [h2]
            exact hqz
        rcases zmod2_cases b with hb | hb <;> rcases zmod2_cases (q x) with hqx | hqx
        · exact ⟨x, hpm_q x hx (hqx.trans hb.symm)⟩
        · exact ⟨x + y, hpm_q (x + y) hxy_pm (by rw [map_add, hqx, hyq, hb]; decide)⟩
        · exact ⟨x + y, hpm_q (x + y) hxy_pm (by rw [map_add, hqx, hyq, hb, zero_add])⟩
        · exact ⟨x, hpm_q x hx (hqx.trans hb.symm)⟩
  exact hrec p.length v p rfl

private noncomputable def splitVec {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (v : Fin P.size) : Fin n → ZMod 2 := by
  classical
  exact match P.step v with
  | .sink _ => 0
  | .query q _ _ =>
    if hq : q ∉ P.Pre v then (exists_vec_vanish_and_eval_one (P.Pre v) q hq).choose
    else 0

private theorem splitVec_spec {n : ℕ} {Out : Type} (P : LinearBP n Out)
    (hw : P.IsWeaklyReadOnce) {v c0 c1 : Fin P.size} {q : LinearForm n}
    (hs : P.step v = .query q c0 c1) :
    (∀ u ∈ P.Pre v, u (splitVec P v) = 0) ∧ q (splitVec P v) = 1 := by
  classical
  have hq : q ∉ P.Pre v := hw v q c0 c1 hs
  have hsp : splitVec P v = (exists_vec_vanish_and_eval_one (P.Pre v) q hq).choose := by
    dsimp only [splitVec]
    rw [hs]
    simp [hq]
  rw [hsp]
  exact (exists_vec_vanish_and_eval_one (P.Pre v) q hq).choose_spec

private noncomputable def mapD0 {n : ℕ} (q : LinearForm n) (y : Fin n → ZMod 2)
    (C : LinearClause (Fin n)) : LinearClause (Fin n) :=
  C.map fun e =>
    ⟨formToFinset (finsetToForm e.vars - (finsetToForm e.vars y) • q), e.rhs⟩

private noncomputable def mapD1 {n : ℕ} (q : LinearForm n) (y : Fin n → ZMod 2)
    (C : LinearClause (Fin n)) : LinearClause (Fin n) :=
  C.map fun e =>
    ⟨formToFinset (finsetToForm e.vars - (finsetToForm e.vars y) • q),
      xor e.rhs (zmodToBool (finsetToForm e.vars y))⟩

private theorem semImplies_mapD0 {n : ℕ} (q : LinearForm n) (y : Fin n → ZMod 2)
    (C : LinearClause (Fin n)) :
    LinearClause.SemImplies C (⟨formToFinset q, true⟩ :: mapD0 q y C) := by
  intro σ hσ
  let x : Fin n → ZMod 2 := fun i => boolToZMod (σ i)
  have hσx : σ = fun i => zmodToBool (x i) := by
    ext i
    simp [x, zmodToBool_boolToZMod]
  rw [hσx] at hσ ⊢
  rw [LinearClause.eval_eq_true_iff] at hσ
  rcases hσ with ⟨e, heC, heSat⟩
  have heq := (linearEq_eval_eq_true_iff e x).mp
    ((LinearEq.eval_eq_true_iff e _).mpr heSat)
  rw [LinearClause.eval_cons, Bool.or_eq_true]
  rcases zmod2_cases (q x) with hqx | hqx
  · right
    rw [LinearClause.eval_eq_true_iff]
    refine ⟨⟨formToFinset (finsetToForm e.vars - (finsetToForm e.vars y) • q), e.rhs⟩,
      List.mem_map_of_mem heC, ?_⟩
    rw [← LinearEq.eval_eq_true_iff]
    exact (linearEq_eval_eq_true_iff _ x).mpr (by simp [finsetToForm_formToFinset, hqx, heq])
  · left
    exact (linearEq_eval_eq_true_iff _ x).mpr
      (by simp [finsetToForm_formToFinset, hqx, boolToZMod_true])

private theorem semImplies_mapD1 {n : ℕ} (q : LinearForm n) (y : Fin n → ZMod 2)
    (C : LinearClause (Fin n)) :
    LinearClause.SemImplies C (⟨formToFinset q, false⟩ :: mapD1 q y C) := by
  intro σ hσ
  let x : Fin n → ZMod 2 := fun i => boolToZMod (σ i)
  have hσx : σ = fun i => zmodToBool (x i) := by
    ext i
    simp [x, zmodToBool_boolToZMod]
  rw [hσx] at hσ ⊢
  rw [LinearClause.eval_eq_true_iff] at hσ
  rcases hσ with ⟨e, heC, heSat⟩
  have heq := (linearEq_eval_eq_true_iff e x).mp
    ((LinearEq.eval_eq_true_iff e _).mpr heSat)
  rw [LinearClause.eval_cons, Bool.or_eq_true]
  rcases zmod2_cases (q x) with hqx | hqx
  · left
    exact (linearEq_eval_eq_true_iff _ x).mpr
      (by simp [finsetToForm_formToFinset, hqx, boolToZMod_false])
  · right
    rw [LinearClause.eval_eq_true_iff]
    refine ⟨⟨formToFinset (finsetToForm e.vars - (finsetToForm e.vars y) • q),
      xor e.rhs (zmodToBool (finsetToForm e.vars y))⟩,
      List.mem_map_of_mem heC, ?_⟩
    rw [← LinearEq.eval_eq_true_iff]
    refine (linearEq_eval_eq_true_iff _ x).mpr ?_
    simp only [finsetToForm_formToFinset, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, hqx, mul_one, heq, boolToZMod_xor, boolToZMod_zmodToBool]
    have hsub : ∀ a b : ZMod 2, a - b = a + b := by decide
    exact hsub (boolToZMod e.rhs) (finsetToForm e.vars y)

private noncomputable def buildClause {n : ℕ} {F : CNFFormula n}
    (P : LinearBP n (Fin F.length)) (v : Fin P.size) : LinearClause (Fin n) :=
  match h : P.step v with
  | .sink idx => LinearClause.ofCNFClause (F.get idx)
  | .query q c0 c1 =>
    have : P.rank c0 < P.rank v := P.rank_lt_zero v q c0 c1 h
    have : P.rank c1 < P.rank v := P.rank_lt_one v q c0 c1 h
    mapD1 q (splitVec P v) (buildClause P c1) ++ mapD0 q (splitVec P v) (buildClause P c0)
termination_by P.rank v

private theorem buildClause_sink {n : ℕ} {F : CNFFormula n}
    (P : LinearBP n (Fin F.length)) {v : Fin P.size} {idx : Fin F.length}
    (hs : P.step v = .sink idx) :
    buildClause P v = LinearClause.ofCNFClause (F.get idx) := by
  rw [buildClause]
  split
  · rename_i idx' h'
    rw [hs] at h'
    cases BPStep.sink.inj h'
    rfl
  · rename_i q c0 c1 h'
    rw [hs] at h'
    cases h'

private theorem buildClause_query {n : ℕ} {F : CNFFormula n}
    (P : LinearBP n (Fin F.length)) {v c0 c1 : Fin P.size} {q : LinearForm n}
    (hs : P.step v = .query q c0 c1) :
    buildClause P v =
      mapD1 q (splitVec P v) (buildClause P c1) ++
      mapD0 q (splitVec P v) (buildClause P c0) := by
  conv_lhs => rw [buildClause]
  split
  · rename_i idx' h'
    rw [hs] at h'
    cases h'
  · rename_i q' c0' c1' h'
    rw [hs] at h'
    obtain ⟨rfl, rfl, rfl⟩ := BPStep.query.inj h'
    rfl

private theorem pre_eq_sup_span_child {n : ℕ} {Out : Type} {P : LinearBP n Out}
    (hfull : P.IsFull) {v c0 c1 : Fin P.size} {q : LinearForm n}
    (hv : P.IsReachable v) (hs : P.step v = .query q c0 c1) (b : ZMod 2) :
    P.Pre (if b = 0 then c0 else c1) = P.Pre v ⊔ Submodule.span (ZMod 2) {q} := by
  rcases hv with ⟨pv⟩
  let w := if b = 0 then c0 else c1
  let pw : P.PathFrom P.source w := pv.append (.step q c0 c1 b hs rfl (.nil w))
  have h1 : P.Pre w = pw.querySpace := (hfull w pw).symm
  have h2 : P.Pre v = pv.querySpace := (hfull v pv).symm
  rw [h1, h2]
  dsimp only [PathFrom.querySpace, pw]
  rw [PathFrom.queries_append, PathFrom.queries_step, PathFrom.queries_nil]
  have hset : { q' | q' ∈ pv.queries ++ [q] } = { q' | q' ∈ pv.queries } ∪ {q} := by
    ext q'
    simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_singleton, Set.mem_union,
      Set.mem_singleton_iff]
  rw [hset, Submodule.span_union]

private theorem sub_smul_mem_pre {n : ℕ} {U : Submodule (ZMod 2) (LinearForm n)}
    {q f : LinearForm n} {y : Fin n → ZMod 2}
    (hyU : ∀ u ∈ U, u y = 0) (hyq : q y = 1)
    (hf : f ∈ U ⊔ Submodule.span (ZMod 2) {q}) :
    f - (f y) • q ∈ U := by
  rcases Submodule.mem_sup.mp hf with ⟨u, hu, w, hw, rfl⟩
  rw [Submodule.mem_span_singleton] at hw
  rcases hw with ⟨c, rfl⟩
  have hval : (u + c • q) y = c := by
    simp [hyU u hu, hyq]
  rw [hval, add_sub_cancel_right]
  exact hu

private theorem buildClause_inv {n : ℕ} {F : CNFFormula n}
    (P : LinearBP n (Fin F.length)) (hfull : P.IsFull) (hw : P.IsWeaklyReadOnce)
    (hsol : SolvesSearchProblem F P) :
    ∀ r (v : Fin P.size), P.rank v = r → P.IsReachable v →
      (∀ p : P.PathFrom P.source v, ∀ x ∈ p.affineSet,
        LinearClause.eval (buildClause P v) (fun i => zmodToBool (x i)) = false) ∧
      (∀ e ∈ buildClause P v, finsetToForm e.vars ∈ P.Pre v) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro v hr hv
    subst hr
    cases hs : P.step v with
    | sink idx =>
      rw [buildClause_sink P hs]
      refine ⟨fun p x hx => ?_, fun e he => ?_⟩
      · rw [LinearClause.eval_ofCNFClause]
        have hev : P.eval x = idx := by
          rw [LinearBP.eval_eq_evalAt, evalAt_eq_of_mem_affineSet p hx,
            LinearBP.evalAt_sink P hs]
        have hsx := hsol x
        rwa [hev] at hsx
      · rcases List.mem_map.mp he with ⟨⟨i, b⟩, hib, rfl⟩
        rw [LinearEq.ofLiteral_vars, finsetToForm_singleton]
        by_contra hnot
        obtain ⟨y, hy_pre, hyi⟩ := exists_vec_vanish_and_eval_one (P.Pre v) (LinearMap.proj i) hnot
        rcases hv with ⟨pv⟩
        obtain ⟨x0, hx0⟩ := path_affineSet_nonempty hw pv
        have hy_pv : ∀ q' ∈ pv.queries, q' y = 0 := fun q' hq' =>
          hy_pre q' (Submodule.subset_span ⟨pv, hq'⟩)
        have hxy : x0 + y ∈ pv.affineSet := affineSet_add_direction pv hx0 hy_pv
        have hfl : ∀ z ∈ pv.affineSet, zmodToBool (z i) ≠ b := by
          intro z hz hEq
          have hev : P.eval z = idx := by
            rw [LinearBP.eval_eq_evalAt, evalAt_eq_of_mem_affineSet pv hz,
              LinearBP.evalAt_sink P hs]
          have hfz := hsol z; rw [hev] at hfz
          have htr := (evalCNFClause_eq_true_iff (F.get idx)
            (fun j => zmodToBool (z j))).mpr ⟨(i, b), hib, hEq⟩
          rw [hfz] at htr; cases htr
        have hfl0 := hfl x0 hx0
        have hfl1 := hfl (x0 + y) hxy
        have hyi' : y i = 1 := by simpa using hyi
        have hxi : (x0 + y) i = x0 i + 1 := by simp [hyi']
        rw [hxi] at hfl1
        rcases zmod2_cases (x0 i) with h0 | h1 <;> cases b
        · exact hfl0 (by rw [h0, zmodToBool_zero])
        · exact hfl1 (by rw [h0, zero_add, zmodToBool_one])
        · exact hfl1 (by rw [h1]; decide)
        · exact hfl0 (by rw [h1, zmodToBool_one])
    | query q c0 c1 =>
      rw [buildClause_query P hs]
      have hrc0 := P.rank_lt_zero v q c0 c1 hs
      have hrc1 := P.rank_lt_one v q c0 c1 hs
      rcases hv with ⟨pv0⟩
      have hc0 : P.IsReachable c0 := ⟨pv0.append (pathStep0 hs (.nil c0))⟩
      have hc1 : P.IsReachable c1 := ⟨pv0.append (pathStep1 hs (.nil c1))⟩
      obtain ⟨ih0_f, ih0_p⟩ := ih (P.rank c0) hrc0 c0 rfl hc0
      obtain ⟨ih1_f, ih1_p⟩ := ih (P.rank c1) hrc1 c1 rfl hc1
      obtain ⟨hy_pre, hyq⟩ := splitVec_spec P hw hs
      have hpre_c0 : P.Pre c0 = P.Pre v ⊔ Submodule.span (ZMod 2) {q} := by
        simpa using pre_eq_sup_span_child hfull ⟨pv0⟩ hs 0
      have hpre_c1 : P.Pre c1 = P.Pre v ⊔ Submodule.span (ZMod 2) {q} := by
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        simpa [h10] using pre_eq_sup_span_child hfull ⟨pv0⟩ hs 1
      refine ⟨fun p x hx => ?_, fun e he => ?_⟩
      · rw [LinearClause.eval_append, Bool.or_eq_false_iff]
        have hy_p : ∀ q' ∈ p.queries, q' (splitVec P v) = 0 := fun q' hq' =>
          hy_pre q' (Submodule.subset_span ⟨p, hq'⟩)
        have hxy : x + splitVec P v ∈ p.affineSet := affineSet_add_direction p hx hy_p
        have reach0 : ∀ z ∈ p.affineSet, q z = 0 →
            LinearClause.eval (buildClause P c0) (fun i => zmodToBool (z i)) = false := by
          intro z hz hqz
          let pz : P.PathFrom P.source c0 := p.append (pathStep0 hs (.nil c0))
          have hz' : z ∈ pz.affineSet := by
            rw [PathFrom.mem_affineSet]
            intro qa hqa
            dsimp only [pz] at hqa
            rw [PathFrom.answers_append, answers_pathStep0, PathFrom.answers_nil] at hqa
            rcases List.mem_append.mp hqa with h1 | h2
            · exact (PathFrom.mem_affineSet p z).mp hz qa h1
            · rw [List.mem_singleton] at h2; rw [h2]; exact hqz
          exact ih0_f pz z hz'
        have reach1 : ∀ z ∈ p.affineSet, q z = 1 →
            LinearClause.eval (buildClause P c1) (fun i => zmodToBool (z i)) = false := by
          intro z hz hqz
          let pz : P.PathFrom P.source c1 := p.append (pathStep1 hs (.nil c1))
          have hz' : z ∈ pz.affineSet := by
            rw [PathFrom.mem_affineSet]
            intro qa hqa
            dsimp only [pz] at hqa
            rw [PathFrom.answers_append, answers_pathStep1, PathFrom.answers_nil] at hqa
            rcases List.mem_append.mp hqa with h1 | h2
            · exact (PathFrom.mem_affineSet p z).mp hz qa h1
            · rw [List.mem_singleton] at h2; rw [h2]; exact hqz
          exact ih1_f pz z hz'
        have hD1_false : ∀ z, LinearClause.eval (buildClause P c1)
            (fun i => zmodToBool (z i)) = false → q z = 1 →
            (∀ e ∈ buildClause P c1,
              (finsetToForm e.vars - (finsetToForm e.vars (splitVec P v)) • q) x =
                (finsetToForm e.vars - (finsetToForm e.vars (splitVec P v)) • q) z) →
            LinearClause.eval (mapD1 q (splitVec P v) (buildClause P c1))
              (fun i => zmodToBool (x i)) = false := by
          intro z hz_false hqz heq_z
          rw [linearClause_eval_eq_false_iff] at hz_false ⊢
          intro e he_map hsat
          rcases List.mem_map.mp he_map with ⟨e0, he0, rfl⟩
          rw [finsetToForm_formToFinset, heq_z e0 he0] at hsat
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hqz, mul_one,
            boolToZMod_xor, boolToZMod_zmodToBool] at hsat
          have he0_sat : finsetToForm e0.vars z = boolToZMod e0.rhs := by
            have hadd := congrArg (· + finsetToForm e0.vars (splitVec P v)) hsat
            have hcancel : ∀ a b : ZMod 2, a - b + b = a := by decide
            have hcancel2 : ∀ a b : ZMod 2, a + b + b = a := by decide
            rw [hcancel, hcancel2] at hadd
            exact hadd
          exact hz_false e0 he0 he0_sat
        have hD0_false : ∀ z, LinearClause.eval (buildClause P c0)
            (fun i => zmodToBool (z i)) = false → q z = 0 →
            (∀ e ∈ buildClause P c0,
              (finsetToForm e.vars - (finsetToForm e.vars (splitVec P v)) • q) x =
                (finsetToForm e.vars - (finsetToForm e.vars (splitVec P v)) • q) z) →
            LinearClause.eval (mapD0 q (splitVec P v) (buildClause P c0))
              (fun i => zmodToBool (x i)) = false := by
          intro z hz_false hqz heq_z
          rw [linearClause_eval_eq_false_iff] at hz_false ⊢
          intro e he_map hsat
          rcases List.mem_map.mp he_map with ⟨e0, he0, rfl⟩
          rw [finsetToForm_formToFinset, heq_z e0 he0] at hsat
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hqz, mul_zero,
            sub_zero] at hsat
          exact hz_false e0 he0 hsat
        have heq_y1 : ∀ e ∈ buildClause P c1,
            (finsetToForm e.vars - (finsetToForm e.vars (splitVec P v)) • q) x =
              (finsetToForm e.vars - (finsetToForm e.vars (splitVec P v)) • q) (x +
                splitVec P v) := by
          intro e he0
          have hmem : finsetToForm e.vars - (finsetToForm e.vars (splitVec P v)) • q ∈ P.Pre v :=
            sub_smul_mem_pre hy_pre hyq (hpre_c1 ▸ ih1_p e he0)
          rw [map_add, hy_pre _ hmem, add_zero]
        have heq_y0 : ∀ e ∈ buildClause P c0,
            (finsetToForm e.vars - (finsetToForm e.vars (splitVec P v)) • q) x =
              (finsetToForm e.vars - (finsetToForm e.vars (splitVec P v)) • q) (x +
                splitVec P v) := by
          intro e he0
          have hmem : finsetToForm e.vars - (finsetToForm e.vars (splitVec P v)) • q ∈ P.Pre v :=
            sub_smul_mem_pre hy_pre hyq (hpre_c0 ▸ ih0_p e he0)
          rw [map_add, hy_pre _ hmem, add_zero]
        rcases zmod2_cases (q x) with hqx | hqx
        · have hqxy : q (x + splitVec P v) = 1 := by rw [map_add, hqx, hyq, zero_add]
          exact ⟨hD1_false (x + splitVec P v) (reach1 _ hxy hqxy) hqxy heq_y1,
            hD0_false x (reach0 x hx hqx) hqx (fun _ _ => rfl)⟩
        · have hqxy : q (x + splitVec P v) = 0 := by rw [map_add, hqx, hyq]; decide
          exact ⟨hD1_false x (reach1 x hx hqx) hqx (fun _ _ => rfl),
            hD0_false (x + splitVec P v) (reach0 _ hxy hqxy) hqxy heq_y0⟩
      · rcases List.mem_append.mp he with he1 | he0
        · rcases List.mem_map.mp he1 with ⟨e0, he0', rfl⟩
          rw [finsetToForm_formToFinset]
          exact sub_smul_mem_pre hy_pre hyq (hpre_c1 ▸ ih1_p e0 he0')
        · rcases List.mem_map.mp he0 with ⟨e0, he0', rfl⟩
          rw [finsetToForm_formToFinset]
          exact sub_smul_mem_pre hy_pre hyq (hpre_c0 ▸ ih0_p e0 he0')

private def baseIdx (sz : ℕ) (v : Fin sz) : Fin (3 * sz + 1) := ⟨3 * v.1, by omega⟩
private def weak0Idx (sz : ℕ) (v : Fin sz) : Fin (3 * sz + 1) := ⟨3 * v.1 + 1, by omega⟩
private def weak1Idx (sz : ℕ) (v : Fin sz) : Fin (3 * sz + 1) := ⟨3 * v.1 + 2, by omega⟩
private def rootIdx (sz : ℕ) : Fin (3 * sz + 1) := ⟨3 * sz, by omega⟩

private theorem idx_cases (sz : ℕ) (k : Fin (3 * sz + 1)) :
    k = rootIdx sz ∨ ∃ v : Fin sz, k = baseIdx sz v ∨ k = weak0Idx sz v ∨ k = weak1Idx sz v := by
  by_cases hk : k.1 = 3 * sz
  · exact Or.inl (Fin.ext hk)
  · have hlt : k.1 < 3 * sz := by have := k.2; omega
    refine Or.inr ⟨⟨k.1 / 3, by omega⟩, ?_⟩
    have hm : k.1 % 3 = 0 ∨ k.1 % 3 = 1 ∨ k.1 % 3 = 2 := by omega
    rcases hm with h0 | h1 | h2
    · exact Or.inl (Fin.ext (by simp [baseIdx]; omega))
    · exact Or.inr (Or.inl (Fin.ext (by simp [weak0Idx]; omega)))
    · exact Or.inr (Or.inr (Fin.ext (by simp [weak1Idx]; omega)))

private noncomputable def bpClause {n : ℕ} {F : CNFFormula n} (hF : 0 < F.length)
    (P : LinearBP n (Fin F.length)) (k : Fin (3 * P.size + 1)) : LinearClause (Fin n) := by
  classical
  exact if hk : k.1 = 3 * P.size then []
  else
    let v : Fin P.size := ⟨k.1 / 3, by have := k.2; omega⟩
    if ¬ P.IsReachable v then LinearClause.ofCNFClause (F.get ⟨0, hF⟩)
    else if k.1 % 3 = 0 then buildClause P v
    else if k.1 % 3 = 1 then
      match P.step v with
      | .sink _ => LinearClause.ofCNFClause (F.get ⟨0, hF⟩)
      | .query q c0 _ => ⟨formToFinset q, true⟩ :: mapD0 q (splitVec P v) (buildClause P c0)
    else
      match P.step v with
      | .sink _ => LinearClause.ofCNFClause (F.get ⟨0, hF⟩)
      | .query q _ c1 => ⟨formToFinset q, false⟩ :: mapD1 q (splitVec P v) (buildClause P c1)

private noncomputable def bpStep {n : ℕ} {F : CNFFormula n} (hF : 0 < F.length)
    (P : LinearBP n (Fin F.length)) (k : Fin (3 * P.size + 1)) :
    ResXorNodeStep n F (Fin (3 * P.size + 1)) := by
  classical
  exact if hk : k.1 = 3 * P.size then .weaken (baseIdx P.size P.source)
  else
    let v : Fin P.size := ⟨k.1 / 3, by have := k.2; omega⟩
    if ¬ P.IsReachable v then .ax ⟨0, hF⟩
    else if k.1 % 3 = 0 then
      match P.step v with
      | .sink idx => .ax idx
      | .query q _ _ => .resolve (formToFinset q) (weak1Idx P.size v) (weak0Idx P.size v)
    else if k.1 % 3 = 1 then
      match P.step v with
      | .sink _ => .ax ⟨0, hF⟩
      | .query _ c0 _ => .weaken (baseIdx P.size c0)
    else
      match P.step v with
      | .sink _ => .ax ⟨0, hF⟩
      | .query _ _ c1 => .weaken (baseIdx P.size c1)

private def bpRank {n : ℕ} {Out : Type} (P : LinearBP n Out) (k : Fin (3 * P.size + 1)) : ℕ :=
  if hk : k.1 = 3 * P.size then 3 * P.rank P.source + 3
  else
    let v : Fin P.size := ⟨k.1 / 3, by have := Nat.div_add_mod k.1 3; have := k.2; omega⟩
    if k.1 % 3 = 0 then 3 * P.rank v + 2 else 3 * P.rank v + 1

private theorem bpClause_root {n : ℕ} {F : CNFFormula n} (hF : 0 < F.length)
    (P : LinearBP n (Fin F.length)) : bpClause hF P (rootIdx P.size) = [] := by
  simp [bpClause, rootIdx]

private theorem bpStep_root {n : ℕ} {F : CNFFormula n} (hF : 0 < F.length)
    (P : LinearBP n (Fin F.length)) :
    bpStep hF P (rootIdx P.size) = .weaken (baseIdx P.size P.source) := by
  simp [bpStep, rootIdx]

private theorem bpRank_root {n : ℕ} {Out : Type} (P : LinearBP n Out) :
    bpRank P (rootIdx P.size) = 3 * P.rank P.source + 3 := by simp [bpRank, rootIdx]

private theorem bpRank_base {n : ℕ} {Out : Type} (P : LinearBP n Out) (v : Fin P.size) :
    bpRank P (baseIdx P.size v) = 3 * P.rank v + 2 := by
  have hk : (baseIdx P.size v).1 ≠ 3 * P.size := by dsimp only [baseIdx]; omega
  have hd : (baseIdx P.size v).1 / 3 = v.1 := by dsimp only [baseIdx]; omega
  have hm : (baseIdx P.size v).1 % 3 = 0 := by dsimp only [baseIdx]; omega
  simp [bpRank, hk, hm, hd, Fin.eta]

private theorem bpRank_weak0 {n : ℕ} {Out : Type} (P : LinearBP n Out) (v : Fin P.size) :
    bpRank P (weak0Idx P.size v) = 3 * P.rank v + 1 := by
  have hk : (weak0Idx P.size v).1 ≠ 3 * P.size := by dsimp only [weak0Idx]; omega
  have hd : (weak0Idx P.size v).1 / 3 = v.1 := by dsimp only [weak0Idx]; omega
  have hm : (weak0Idx P.size v).1 % 3 ≠ 0 := by dsimp only [weak0Idx]; omega
  simp [bpRank, hk, hm, hd, Fin.eta]

private theorem bpRank_weak1 {n : ℕ} {Out : Type} (P : LinearBP n Out) (v : Fin P.size) :
    bpRank P (weak1Idx P.size v) = 3 * P.rank v + 1 := by
  have hk : (weak1Idx P.size v).1 ≠ 3 * P.size := by dsimp only [weak1Idx]; omega
  have hd : (weak1Idx P.size v).1 / 3 = v.1 := by dsimp only [weak1Idx]; omega
  have hm : (weak1Idx P.size v).1 % 3 ≠ 0 := by dsimp only [weak1Idx]; omega
  simp [bpRank, hk, hm, hd, Fin.eta]

private theorem bpClause_base {n : ℕ} {F : CNFFormula n} (hF : 0 < F.length)
    (P : LinearBP n (Fin F.length)) {v : Fin P.size} (hv : P.IsReachable v) :
    bpClause hF P (baseIdx P.size v) = buildClause P v := by
  have hk : (baseIdx P.size v).1 ≠ 3 * P.size := by dsimp only [baseIdx]; omega
  have hd : (baseIdx P.size v).1 / 3 = v.1 := by dsimp only [baseIdx]; omega
  have hm : (baseIdx P.size v).1 % 3 = 0 := by dsimp only [baseIdx]; omega
  simp [bpClause, hk, hd, hm, hv]

private theorem bpStep_base {n : ℕ} {F : CNFFormula n} (hF : 0 < F.length)
    (P : LinearBP n (Fin F.length)) {v : Fin P.size} (hv : P.IsReachable v) :
    bpStep hF P (baseIdx P.size v) = match P.step v with
      | .sink idx => .ax idx
      | .query q _ _ => .resolve (formToFinset q) (weak1Idx P.size v) (weak0Idx P.size v) := by
  have hk : (baseIdx P.size v).1 ≠ 3 * P.size := by dsimp only [baseIdx]; omega
  have hd : (baseIdx P.size v).1 / 3 = v.1 := by dsimp only [baseIdx]; omega
  have hm : (baseIdx P.size v).1 % 3 = 0 := by dsimp only [baseIdx]; omega
  simp [bpStep, hk, hd, hm, hv]

private theorem bpClause_weak0 {n : ℕ} {F : CNFFormula n} (hF : 0 < F.length)
    (P : LinearBP n (Fin F.length)) {v : Fin P.size} (hv : P.IsReachable v) :
    bpClause hF P (weak0Idx P.size v) = match P.step v with
      | .sink _ => LinearClause.ofCNFClause (F.get ⟨0, hF⟩)
      | .query q c0 _ => ⟨formToFinset q, true⟩ :: mapD0 q (splitVec P v) (buildClause P c0) := by
  have hk : (weak0Idx P.size v).1 ≠ 3 * P.size := by dsimp only [weak0Idx]; omega
  have hd : (weak0Idx P.size v).1 / 3 = v.1 := by dsimp only [weak0Idx]; omega
  have hm1 : (weak0Idx P.size v).1 % 3 = 1 := by dsimp only [weak0Idx]; omega
  simp [bpClause, hk, hd, hm1, hv]

private theorem bpStep_weak0 {n : ℕ} {F : CNFFormula n} (hF : 0 < F.length)
    (P : LinearBP n (Fin F.length)) {v : Fin P.size} (hv : P.IsReachable v) :
    bpStep hF P (weak0Idx P.size v) = match P.step v with
      | .sink _ => .ax ⟨0, hF⟩ | .query _ c0 _ => .weaken (baseIdx P.size c0) := by
  have hk : (weak0Idx P.size v).1 ≠ 3 * P.size := by dsimp only [weak0Idx]; omega
  have hd : (weak0Idx P.size v).1 / 3 = v.1 := by dsimp only [weak0Idx]; omega
  have hm1 : (weak0Idx P.size v).1 % 3 = 1 := by dsimp only [weak0Idx]; omega
  simp [bpStep, hk, hd, hm1, hv]

private theorem bpClause_weak1 {n : ℕ} {F : CNFFormula n} (hF : 0 < F.length)
    (P : LinearBP n (Fin F.length)) {v : Fin P.size} (hv : P.IsReachable v) :
    bpClause hF P (weak1Idx P.size v) = match P.step v with
      | .sink _ => LinearClause.ofCNFClause (F.get ⟨0, hF⟩)
      | .query q _ c1 => ⟨formToFinset q, false⟩ :: mapD1 q (splitVec P v) (buildClause P c1) := by
  have hk : (weak1Idx P.size v).1 ≠ 3 * P.size := by dsimp only [weak1Idx]; omega
  have hd : (weak1Idx P.size v).1 / 3 = v.1 := by dsimp only [weak1Idx]; omega
  have hm0 : (weak1Idx P.size v).1 % 3 ≠ 0 := by dsimp only [weak1Idx]; omega
  have hm1 : (weak1Idx P.size v).1 % 3 ≠ 1 := by dsimp only [weak1Idx]; omega
  simp [bpClause, hk, hd, hm0, hm1, hv]

private theorem bpStep_weak1 {n : ℕ} {F : CNFFormula n} (hF : 0 < F.length)
    (P : LinearBP n (Fin F.length)) {v : Fin P.size} (hv : P.IsReachable v) :
    bpStep hF P (weak1Idx P.size v) = match P.step v with
      | .sink _ => .ax ⟨0, hF⟩ | .query _ _ c1 => .weaken (baseIdx P.size c1) := by
  have hk : (weak1Idx P.size v).1 ≠ 3 * P.size := by dsimp only [weak1Idx]; omega
  have hd : (weak1Idx P.size v).1 / 3 = v.1 := by dsimp only [weak1Idx]; omega
  have hm0 : (weak1Idx P.size v).1 % 3 ≠ 0 := by dsimp only [weak1Idx]; omega
  have hm1 : (weak1Idx P.size v).1 % 3 ≠ 1 := by dsimp only [weak1Idx]; omega
  simp [bpStep, hk, hd, hm0, hm1, hv]

private theorem bpUnreach_base {n : ℕ} {F : CNFFormula n} (hF : 0 < F.length)
    (P : LinearBP n (Fin F.length)) {v : Fin P.size} (hv : ¬ P.IsReachable v) :
    bpStep hF P (baseIdx P.size v) = .ax ⟨0, hF⟩ ∧
    bpClause hF P (baseIdx P.size v) = LinearClause.ofCNFClause (F.get ⟨0, hF⟩) :=
  ⟨by have hk : (baseIdx P.size v).1 ≠ 3 * P.size := by dsimp only [baseIdx]; omega
      have hd : (baseIdx P.size v).1 / 3 = v.1 := by dsimp only [baseIdx]; omega
      simp [bpStep, hk, hd, Fin.eta, hv],
   by have hk : (baseIdx P.size v).1 ≠ 3 * P.size := by dsimp only [baseIdx]; omega
      have hd : (baseIdx P.size v).1 / 3 = v.1 := by dsimp only [baseIdx]; omega
      simp [bpClause, hk, hd, Fin.eta, hv]⟩

private theorem bpUnreach_weak0 {n : ℕ} {F : CNFFormula n} (hF : 0 < F.length)
    (P : LinearBP n (Fin F.length)) {v : Fin P.size} (hv : ¬ P.IsReachable v) :
    bpStep hF P (weak0Idx P.size v) = .ax ⟨0, hF⟩ ∧
    bpClause hF P (weak0Idx P.size v) = LinearClause.ofCNFClause (F.get ⟨0, hF⟩) :=
  ⟨by have hk : (weak0Idx P.size v).1 ≠ 3 * P.size := by dsimp only [weak0Idx]; omega
      have hd : (weak0Idx P.size v).1 / 3 = v.1 := by dsimp only [weak0Idx]; omega
      simp [bpStep, hk, hd, Fin.eta, hv],
   by have hk : (weak0Idx P.size v).1 ≠ 3 * P.size := by dsimp only [weak0Idx]; omega
      have hd : (weak0Idx P.size v).1 / 3 = v.1 := by dsimp only [weak0Idx]; omega
      simp [bpClause, hk, hd, Fin.eta, hv]⟩

private theorem bpUnreach_weak1 {n : ℕ} {F : CNFFormula n} (hF : 0 < F.length)
    (P : LinearBP n (Fin F.length)) {v : Fin P.size} (hv : ¬ P.IsReachable v) :
    bpStep hF P (weak1Idx P.size v) = .ax ⟨0, hF⟩ ∧
    bpClause hF P (weak1Idx P.size v) = LinearClause.ofCNFClause (F.get ⟨0, hF⟩) :=
  ⟨by have hk : (weak1Idx P.size v).1 ≠ 3 * P.size := by dsimp only [weak1Idx]; omega
      have hd : (weak1Idx P.size v).1 / 3 = v.1 := by dsimp only [weak1Idx]; omega
      simp [bpStep, hk, hd, Fin.eta, hv],
   by have hk : (weak1Idx P.size v).1 ≠ 3 * P.size := by dsimp only [weak1Idx]; omega
      have hd : (weak1Idx P.size v).1 / 3 = v.1 := by dsimp only [weak1Idx]; omega
      simp [bpClause, hk, hd, Fin.eta, hv]⟩

private noncomputable def bpToResXor {n : ℕ} {F : CNFFormula n} (hF : 0 < F.length)
    (P : LinearBP n (Fin F.length)) (hfull : P.IsFull) (hw : P.IsWeaklyReadOnce)
    (hsol : SolvesSearchProblem F P) : ResXorDAG n F where
  size := 3 * P.size + 1
  root := rootIdx P.size
  clause := bpClause hF P
  step := bpStep hF P
  rank := bpRank P
  root_empty := bpClause_root hF P
  ax_valid k idx hst := by
    rcases idx_cases P.size k with rfl | ⟨v, rfl | rfl | rfl⟩
    · rw [bpStep_root] at hst; cases hst
    · by_cases hv : P.IsReachable v
      · rw [bpStep_base hF P hv] at hst; rw [bpClause_base hF P hv]
        cases hsv : P.step v with
        | sink j =>
          simp only [hsv] at hst; cases ResXorNodeStep.ax.inj hst; exact buildClause_sink P hsv
        | query q _ _ => simp [hsv] at hst
      · have hax := bpUnreach_base hF P hv
        rw [hax.1] at hst; cases ResXorNodeStep.ax.inj hst; exact hax.2
    · by_cases hv : P.IsReachable v
      · rw [bpStep_weak0 hF P hv] at hst; rw [bpClause_weak0 hF P hv]
        cases hsv : P.step v with
        | sink j => simp only [hsv] at hst ⊢; cases ResXorNodeStep.ax.inj hst; rfl
        | query _ _ _ => simp [hsv] at hst
      · have hax := bpUnreach_weak0 hF P hv
        rw [hax.1] at hst; cases ResXorNodeStep.ax.inj hst; exact hax.2
    · by_cases hv : P.IsReachable v
      · rw [bpStep_weak1 hF P hv] at hst; rw [bpClause_weak1 hF P hv]
        cases hsv : P.step v with
        | sink j => simp only [hsv] at hst ⊢; cases ResXorNodeStep.ax.inj hst; rfl
        | query _ _ _ => simp [hsv] at hst
      · have hax := bpUnreach_weak1 hF P hv
        rw [hax.1] at hst; cases ResXorNodeStep.ax.inj hst; exact hax.2
  weaken_valid k p hst := by
    rcases idx_cases P.size k with rfl | ⟨v, rfl | rfl | rfl⟩
    · rw [bpStep_root] at hst; cases ResXorNodeStep.weaken.inj hst
      have hsrc : P.IsReachable P.source := Reachable.refl P P.source
      refine ⟨fun σ hσ => ?_, ?_⟩
      · rw [bpClause_root]; rw [bpClause_base hF P hsrc] at hσ
        let x : Fin n → ZMod 2 := fun i => boolToZMod (σ i)
        have hσx : σ = fun i => zmodToBool (x i) := by ext i; simp [x, zmodToBool_boolToZMod]
        rw [hσx] at hσ
        have hinv := (buildClause_inv P hfull hw hsol (P.rank P.source) P.source rfl hsrc).1
          (.nil P.source) x (by rw [PathFrom.mem_affineSet, PathFrom.answers_nil]; simp)
        rw [hinv] at hσ; cases hσ
      · rw [bpRank_base, bpRank_root]; omega
    · by_cases hv : P.IsReachable v
      · rw [bpStep_base hF P hv] at hst; cases hsv : P.step v <;> simp [hsv] at hst
      · rw [(bpUnreach_base hF P hv).1] at hst; cases hst
    · by_cases hv : P.IsReachable v
      · rw [bpStep_weak0 hF P hv] at hst
        cases hsv : P.step v with
        | sink _ => simp [hsv] at hst
        | query q c0 c1 =>
          simp only [hsv] at hst; cases ResXorNodeStep.weaken.inj hst
          have hc0 : P.IsReachable c0 := by
            rcases hv with ⟨pv⟩; exact ⟨pv.append (pathStep0 hsv (.nil c0))⟩
          refine ⟨?_, ?_⟩
          · rw [bpClause_base hF P hc0, bpClause_weak0 hF P hv, hsv]
            exact semImplies_mapD0 q (splitVec P v) (buildClause P c0)
          · have hlt := P.rank_lt_zero v q c0 c1 hsv; rw [bpRank_base, bpRank_weak0]; omega
      · rw [(bpUnreach_weak0 hF P hv).1] at hst; cases hst
    · by_cases hv : P.IsReachable v
      · rw [bpStep_weak1 hF P hv] at hst
        cases hsv : P.step v with
        | sink _ => simp [hsv] at hst
        | query q c0 c1 =>
          simp only [hsv] at hst; cases ResXorNodeStep.weaken.inj hst
          have hc1 : P.IsReachable c1 := by
            rcases hv with ⟨pv⟩; exact ⟨pv.append (pathStep1 hsv (.nil c1))⟩
          refine ⟨?_, ?_⟩
          · rw [bpClause_base hF P hc1, bpClause_weak1 hF P hv, hsv]
            exact semImplies_mapD1 q (splitVec P v) (buildClause P c1)
          · have hlt := P.rank_lt_one v q c0 c1 hsv; rw [bpRank_base, bpRank_weak1]; omega
      · rw [(bpUnreach_weak1 hF P hv).1] at hst; cases hst
  resolve_valid k q p0 p1 hst := by
    rcases idx_cases P.size k with rfl | ⟨v, rfl | rfl | rfl⟩
    · rw [bpStep_root] at hst; cases hst
    · by_cases hv : P.IsReachable v
      · rw [bpStep_base hF P hv] at hst
        cases hsv : P.step v with
        | sink _ => simp [hsv] at hst
        | query qv c0 c1 =>
          simp only [hsv] at hst; obtain ⟨rfl, rfl, rfl⟩ := ResXorNodeStep.resolve.inj hst
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro e he
            rw [bpClause_weak1 hF P hv, hsv, List.mem_cons] at he
            rcases he with rfl | he1
            · exact Or.inl rfl
            · right; rw [bpClause_base hF P hv, buildClause_query P hsv]
              exact List.mem_append_left _ he1
          · intro e he
            rw [bpClause_weak0 hF P hv, hsv, List.mem_cons] at he
            rcases he with rfl | he0
            · exact Or.inl rfl
            · right; rw [bpClause_base hF P hv, buildClause_query P hsv]
              exact List.mem_append_right _ he0
          · rw [bpRank_weak1, bpRank_base]; omega
          · rw [bpRank_weak0, bpRank_base]; omega
      · rw [(bpUnreach_base hF P hv).1] at hst; cases hst
    · by_cases hv : P.IsReachable v
      · rw [bpStep_weak0 hF P hv] at hst; cases hsv : P.step v <;> simp [hsv] at hst
      · rw [(bpUnreach_weak0 hF P hv).1] at hst; cases hst
    · by_cases hv : P.IsReachable v
      · rw [bpStep_weak1 hF P hv] at hst; cases hsv : P.step v <;> simp [hsv] at hst
      · rw [(bpUnreach_weak1 hF P hv).1] at hst; cases hst

private theorem bpToResXor_step_resolve {n : ℕ} {F : CNFFormula n} (hF : 0 < F.length)
    (P : LinearBP n (Fin F.length)) (hfull : P.IsFull) (hw : P.IsWeaklyReadOnce)
    (hsol : SolvesSearchProblem F P)
    {w : Fin (bpToResXor hF P hfull hw hsol).size} {q : Finset (Fin n)}
    {u0 u1 : Fin (bpToResXor hF P hfull hw hsol).size}
    (hst : (bpToResXor hF P hfull hw hsol).step w = .resolve q u0 u1) :
    ∃ (vw : Fin P.size) (qv : LinearForm n) (c0 c1 : Fin P.size),
      P.IsReachable vw ∧ P.step vw = .query qv c0 c1 ∧
      w = baseIdx P.size vw ∧ q = formToFinset qv ∧
      u0 = weak1Idx P.size vw ∧ u1 = weak0Idx P.size vw := by
  change bpStep hF P w = .resolve q u0 u1 at hst
  rcases idx_cases P.size w with rfl | ⟨vw, rfl | rfl | rfl⟩
  · rw [bpStep_root] at hst; cases hst
  · by_cases hv : P.IsReachable vw
    · rw [bpStep_base hF P hv] at hst
      cases hsv : P.step vw with
      | sink _ => simp [hsv] at hst
      | query qv c0 c1 =>
        simp only [hsv] at hst; obtain ⟨rfl, rfl, rfl⟩ := ResXorNodeStep.resolve.inj hst
        exact ⟨vw, qv, c0, c1, hv, hsv, rfl, rfl, rfl, rfl⟩
    · rw [(bpUnreach_base hF P hv).1] at hst; cases hst
  · by_cases hv : P.IsReachable vw
    · rw [bpStep_weak0 hF P hv] at hst; cases hsv : P.step vw <;> simp [hsv] at hst
    · rw [(bpUnreach_weak0 hF P hv).1] at hst; cases hst
  · by_cases hv : P.IsReachable vw
    · rw [bpStep_weak1 hF P hv] at hst; cases hsv : P.step vw <;> simp [hsv] at hst
    · rw [(bpUnreach_weak1 hF P hv).1] at hst; cases hst

private theorem bpToResXor_derivedFrom_base {n : ℕ} {F : CNFFormula n} (hF : 0 < F.length)
    (P : LinearBP n (Fin F.length)) (hfull : P.IsFull) (hw : P.IsWeaklyReadOnce)
    (hsol : SolvesSearchProblem F P)
    {a b : Fin (bpToResXor hF P hfull hw hsol).size}
    (hder : (bpToResXor hF P hfull hw hsol).DerivedFrom a b) :
    ∀ vb : Fin P.size, b = baseIdx P.size vb →
      (∀ va : Fin P.size, a = baseIdx P.size va → P.Reachable va vb) ∧
      (∀ va : Fin P.size, a = weak0Idx P.size va →
        ∃ q c0 c1, P.IsReachable va ∧ P.step va = .query q c0 c1 ∧ P.Reachable c0 vb) ∧
      (∀ va : Fin P.size, a = weak1Idx P.size va →
        ∃ q c0 c1, P.IsReachable va ∧ P.step va = .query q c0 c1 ∧ P.Reachable c1 vb) := by
  induction hder using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro vb hb
    refine ⟨fun va ha => ?_, fun va ha => ?_, fun va ha => ?_⟩
    · have h1 := congrArg Fin.val (ha.symm.trans hb)
      dsimp only [baseIdx] at h1
      have hva : va = vb := Fin.ext (by omega)
      subst hva; exact Reachable.refl P va
    · exfalso; have h1 := congrArg Fin.val (ha.symm.trans hb)
      dsimp only [weak0Idx, baseIdx] at h1; omega
    · exfalso; have h1 := congrArg Fin.val (ha.symm.trans hb)
      dsimp only [weak1Idx, baseIdx] at h1; omega
  | @head x y hedge hrest ih =>
    intro vb hb
    obtain ⟨ihB, ihW0, ihW1⟩ := ih vb hb
    refine ⟨fun va hx => ?_, fun va hx => ?_, fun va hx => ?_⟩
    · subst hx
      rcases hedge with hwk | ⟨q, p0, p1, hrs, hp⟩
      · change bpStep hF P (baseIdx P.size va) = .weaken y at hwk
        by_cases hva : P.IsReachable va
        · rw [bpStep_base hF P hva] at hwk; cases hsv : P.step va <;> simp [hsv] at hwk
        · rw [(bpUnreach_base hF P hva).1] at hwk; cases hwk
      · obtain ⟨va', qv, c0, c1, _, hsv, hba, _, hp0, hp1⟩ :=
          bpToResXor_step_resolve hF P hfull hw hsol hrs
        have h1 := congrArg Fin.val hba
        dsimp only [baseIdx] at h1
        have hva_eq : va = va' := Fin.ext (by omega)
        subst hva_eq
        rcases hp with rfl | rfl
        · obtain ⟨_, _, _, _, hsv', hc1⟩ := ihW1 va hp0
          rw [hsv] at hsv'; obtain ⟨_, _, rfl⟩ := BPStep.query.inj hsv'
          exact Reachable.trans ⟨pathStep1 hsv (.nil c1)⟩ hc1
        · obtain ⟨_, _, _, _, hsv', hc0⟩ := ihW0 va hp1
          rw [hsv] at hsv'; obtain ⟨_, rfl, _⟩ := BPStep.query.inj hsv'
          exact Reachable.trans ⟨pathStep0 hsv (.nil c0)⟩ hc0
    · subst hx
      rcases hedge with hwk | ⟨q, p0, p1, hrs, _⟩
      · change bpStep hF P (weak0Idx P.size va) = .weaken y at hwk
        by_cases hva : P.IsReachable va
        · rw [bpStep_weak0 hF P hva] at hwk
          cases hsv : P.step va with
          | sink _ => simp [hsv] at hwk
          | query q c0 c1 =>
            simp only [hsv] at hwk; cases ResXorNodeStep.weaken.inj hwk
            exact ⟨q, c0, c1, hva, rfl, ihB c0 rfl⟩
        · rw [(bpUnreach_weak0 hF P hva).1] at hwk; cases hwk
      · obtain ⟨_, _, _, _, _, _, hbw, _, _⟩ := bpToResXor_step_resolve hF P hfull hw hsol hrs
        have h1 := congrArg Fin.val hbw
        dsimp only [weak0Idx, baseIdx] at h1; omega
    · subst hx
      rcases hedge with hwk | ⟨q, p0, p1, hrs, _⟩
      · change bpStep hF P (weak1Idx P.size va) = .weaken y at hwk
        by_cases hva : P.IsReachable va
        · rw [bpStep_weak1 hF P hva] at hwk
          cases hsv : P.step va with
          | sink _ => simp [hsv] at hwk
          | query q c0 c1 =>
            simp only [hsv] at hwk; cases ResXorNodeStep.weaken.inj hwk
            exact ⟨q, c0, c1, hva, rfl, ihB c1 rfl⟩
        · rw [(bpUnreach_weak1 hF P hva).1] at hwk; cases hwk
      · obtain ⟨_, _, _, _, _, _, hbw, _, _⟩ := bpToResXor_step_resolve hF P hfull hw hsol hrs
        have h1 := congrArg Fin.val hbw
        dsimp only [weak1Idx, baseIdx] at h1; omega

private theorem bpToResXor_isRegular {n : ℕ} {F : CNFFormula n} (hF : 0 < F.length)
    (P : LinearBP n (Fin F.length)) (hfull : P.IsFull) (hw : P.IsWeaklyReadOnce)
    (hsol : SolvesSearchProblem F P) :
    (bpToResXor hF P hfull hw hsol).IsRegular := by
  intro v q p0 p1 hst
  obtain ⟨vv, qv, c0, c1, _, hsv, rfl, rfl, _, _⟩ :=
    bpToResXor_step_resolve hF P hfull hw hsol hst
  rw [finsetToForm_formToFinset]
  have hsub : Submodule.span (ZMod 2)
      { f : LinearForm n | ∃ (w : Fin (bpToResXor hF P hfull hw hsol).size)
        (q' : Finset (Fin n)) (u0 u1 : Fin (bpToResXor hF P hfull hw hsol).size),
        (bpToResXor hF P hfull hw hsol).step w = .resolve q' u0 u1 ∧
        ((bpToResXor hF P hfull hw hsol).DerivedFrom u0 (baseIdx P.size vv) ∨
          (bpToResXor hF P hfull hw hsol).DerivedFrom u1 (baseIdx P.size vv)) ∧
        f = finsetToForm q' } ≤ P.Pre vv := by
    rw [Submodule.span_le]
    rintro f ⟨w, q', u0, u1, hwst, hder, rfl⟩
    obtain ⟨vw, qw, d0, d1, hvw_reach, hw_step, _, rfl, rfl, rfl⟩ :=
      bpToResXor_step_resolve hF P hfull hw hsol hwst
    rw [finsetToForm_formToFinset]
    rcases hvw_reach with ⟨pw⟩
    rcases hder with hd0 | hd1
    · obtain ⟨_, d0', d1', _, hw_step', hreach⟩ :=
        (bpToResXor_derivedFrom_base hF P hfull hw hsol hd0 vv rfl).2.2 vw rfl
      rw [hw_step] at hw_step'
      obtain ⟨rfl, rfl, rfl⟩ := BPStep.query.inj hw_step'
      rcases hreach with ⟨pd1⟩
      let pfull : P.PathFrom P.source vv := pw.append (pathStep1 hw_step pd1)
      refine Submodule.subset_span ⟨pfull, ?_⟩
      dsimp only [pfull]
      rw [PathFrom.queries_append, queries_pathStep1]
      exact List.mem_append_right _ (List.Mem.head _)
    · obtain ⟨_, d0', d1', _, hw_step', hreach⟩ :=
        (bpToResXor_derivedFrom_base hF P hfull hw hsol hd1 vv rfl).2.1 vw rfl
      rw [hw_step] at hw_step'
      obtain ⟨rfl, rfl, rfl⟩ := BPStep.query.inj hw_step'
      rcases hreach with ⟨pd0⟩
      let pfull : P.PathFrom P.source vv := pw.append (pathStep0 hw_step pd0)
      refine Submodule.subset_span ⟨pfull, ?_⟩
      dsimp only [pfull]
      rw [PathFrom.queries_append, queries_pathStep0]
      exact List.mem_append_right _ (List.Mem.head _)
  exact fun hmem => hw vv qv c0 c1 hsv (hsub hmem)

private theorem theorem_20_part2_zero {F : CNFFormula 0}
    (P : LinearBP 0 (Fin F.length)) (hw : P.IsWeaklyReadOnce) :
    ∃ R : ResXorDAG 0 F, R.IsRegular ∧ R.size ≤ 9 * 0 * P.size + 1 := by
  have hsink : ∃ idx : Fin F.length, P.step P.source = .sink idx := by
    cases hs : P.step P.source with
    | sink idx => exact ⟨idx, rfl⟩
    | query q c0 c1 =>
      exfalso
      have hq0 : q = 0 := by
        refine LinearMap.ext fun x => ?_
        have hx0 : x = 0 := Subsingleton.elim x 0
        rw [hx0, map_zero, LinearMap.zero_apply]
      exact hw P.source q c0 c1 hs (hq0 ▸ Submodule.zero_mem _)
  rcases hsink with ⟨idx, _⟩
  have hnil : F.get idx = [] := by
    cases hget : F.get idx with
    | nil => rfl
    | cons lit _ => exact Fin.elim0 lit.1
  let R : ResXorDAG 0 F :=
    { size := 1
      root := ⟨0, Nat.zero_lt_one⟩
      clause := fun _ => []
      step := fun _ => .ax idx
      rank := fun _ => 0
      root_empty := rfl
      ax_valid := fun _ idx' h => by
        cases ResXorNodeStep.ax.inj h
        rw [hnil, LinearClause.ofCNFClause_nil]
      weaken_valid := fun _ _ h => by cases h
      resolve_valid := fun _ _ _ _ h => by cases h }
  refine ⟨R, fun v q p0 p1 h => ?_, ?_⟩
  · dsimp only [R] at h; cases h
  · simp [R]

/-- **Theorem 20(2)**: every weakly read-once `LinearBP` solving the CNF search problem for `F`
yields a regular `Res[⊕]` refutation of `F` of size at most `9 * n * P.size + 1`. -/
theorem theorem_20_part2 {n : ℕ} {F : CNFFormula n}
    (P : LinearBP n (Fin F.length)) (hw : P.IsWeaklyReadOnce)
    (hsol : SolvesSearchProblem F P) :
    ∃ R : ResXorDAG n F, R.IsRegular ∧ R.size ≤ 9 * n * P.size + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact theorem_20_part2_zero P hw
  · obtain ⟨P', hev, hfull, hw', hsz, _⟩ := lemma_16_weaklyReadOnce_of_pos hn P hw
    have hsol' : SolvesSearchProblem F P' := fun x => by
      have hx := hsol x
      rwa [← hev x] at hx
    have hF : 0 < F.length := Fin.pos (P'.eval 0)
    let R := bpToResXor hF P' hfull hw' hsol'
    refine ⟨R, bpToResXor_isRegular hF P' hfull hw' hsol', ?_⟩
    calc R.size = 3 * P'.size + 1 := rfl
      _ ≤ 3 * (3 * n * P.size) + 1 := Nat.succ_le_succ (Nat.mul_le_mul_left 3 hsz)
      _ = 9 * n * P.size + 1 := by ring

end Part2

/-! ### Non-Vacuity Witness -/

section NonVacuity

private def witnessCNF : CNFFormula 1 := [[(0, true)], [(0, false)]]

private def witnessResXor : ResXorDAG 1 witnessCNF where
  size := 3
  root := ⟨2, by decide⟩
  clause := fun v => match v.1 with
    | 0 => [⟨{0}, true⟩]
    | 1 => [⟨{0}, false⟩]
    | _ => []
  step := fun v => match v.1 with
    | 0 => .ax ⟨0, by decide⟩
    | 1 => .ax ⟨1, by decide⟩
    | _ => .resolve {0} ⟨1, by decide⟩ ⟨0, by decide⟩
  rank := fun v => match v.1 with
    | 0 => 0
    | 1 => 0
    | _ => 1
  root_empty := rfl
  ax_valid := fun v idx h => by
    fin_cases v <;> first | (cases ResXorNodeStep.ax.inj h; rfl) | cases h
  weaken_valid := fun v _ h => by fin_cases v <;> cases h
  resolve_valid := fun v q p0 p1 h => by
    fin_cases v
    · cases h
    · cases h
    · obtain ⟨rfl, rfl, rfl⟩ := ResXorNodeStep.resolve.inj h
      refine ⟨fun e he => ?_, fun e he => ?_, by decide, by decide⟩
      · simp only [List.mem_singleton] at he; exact Or.inl he
      · simp only [List.mem_singleton] at he; exact Or.inl he

private theorem witnessResXor_isRegular : witnessResXor.IsRegular := by
  intro v q p0 p1 hst
  fin_cases v
  · cases hst
  · cases hst
  · obtain ⟨rfl, rfl, rfl⟩ := ResXorNodeStep.resolve.inj hst
    have hbot : Submodule.span (ZMod 2)
        { f : LinearForm 1 | ∃ (w : Fin witnessResXor.size) (q' : Finset (Fin 1))
          (u0 u1 : Fin witnessResXor.size), witnessResXor.step w = .resolve q' u0 u1 ∧
          (witnessResXor.DerivedFrom u0 ⟨2, by decide⟩ ∨
            witnessResXor.DerivedFrom u1 ⟨2, by decide⟩) ∧ f = finsetToForm q' } = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro f ⟨w, q', u0, u1, hw, hder, rfl⟩
      fin_cases w
      · cases hw
      · cases hw
      · obtain ⟨rfl, rfl, rfl⟩ := ResXorNodeStep.resolve.inj hw
        exfalso
        have hlt : ∀ a b : Fin witnessResXor.size,
            witnessResXor.DerivedFrom a b → witnessResXor.rank b ≤ witnessResXor.rank a := by
          intro a b hab
          induction hab using Relation.ReflTransGen.head_induction_on with
          | refl => exact le_rfl
          | head h _ ih =>
            rcases h with hwk | ⟨_, _, _, hrs, ha | ha⟩
            · exact ih.trans (witnessResXor.weaken_valid _ _ hwk).2.le
            · subst ha; exact ih.trans (witnessResXor.resolve_valid _ _ _ _ hrs).2.2.1.le
            · subst ha; exact ih.trans (witnessResXor.resolve_valid _ _ _ _ hrs).2.2.2.le
        rcases hder with h1 | h0
        · have := hlt ⟨1, by decide⟩ ⟨2, by decide⟩ h1; simp [witnessResXor] at this
        · have := hlt ⟨0, by decide⟩ ⟨2, by decide⟩ h0; simp [witnessResXor] at this
    rw [hbot, Submodule.mem_bot]
    intro h0
    have h1 := congrArg (fun f : LinearForm 1 => f (fun _ => 1)) h0
    simp [finsetToForm_apply] at h1

/-- **Non-vacuity witness for Theorem 20**: instantiates both `theorem_20_part1` and
`theorem_20_part2` on the unsatisfiable `1`-variable CNF `[(x₀ = true), (x₀ = false)]` and its
`3`-node regular `Res[⊕]` refutation. -/
theorem theorem_20_nonvacuity :
    ∃ (F : CNFFormula 1) (R₀ : ResXorDAG 1 F),
      F = [[(0, true)], [(0, false)]] ∧ R₀.IsRegular ∧ R₀.size = 3 ∧
      (∃ P : LinearBP 1 (Fin F.length),
        SolvesSearchProblem F P ∧ P.size ≤ R₀.size ∧ P.IsWeaklyReadOnce) ∧
      (∃ R : ResXorDAG 1 F, R.IsRegular ∧ R.size ≤ 28) := by
  obtain ⟨P, hsol, hsz, hreg⟩ := theorem_20_part1 (by decide : 0 < witnessCNF.length) witnessResXor
  have hw := hreg witnessResXor_isRegular
  obtain ⟨R, hRreg, hRsz⟩ := theorem_20_part2 P hw hsol
  refine ⟨witnessCNF, witnessResXor, rfl, witnessResXor_isRegular, rfl,
    ⟨P, hsol, hsz, hw⟩, ⟨R, hRreg, ?_⟩⟩
  have hP : P.size ≤ 3 := hsz
  omega

end NonVacuity

end lipics_ccc_2022_4

end Papers
