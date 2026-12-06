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

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.lipics_ccc_2022_4.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Path Algebra, Parity Decision Trees, and Affine Mixedness Lower Bounds

This module proves the foundational path-algebra, parity decision tree, and mixedness results of
Svyatoslav Gryaznov, Pavel Pudlák, and Navid Talebanfard, *Linear Branching Programs and
Directional Affine Extractors* (LIPIcs CCC 2022, Vol. 234, pp. 4:1--4:16,
DOI: `10.4230/LIPIcs.CCC.2022.4`):

- Path evaluation, linear independence of queries along weakly read-once paths, and existence of
  canonical and effective canonical representations (Section 2, Definition 3).
- Conversion of parity decision trees into strongly read-once linear branching programs of no
  larger size (Lemma 4).
- Shift characterization of `d`-mixedness (Lemma 9) and implications from directional affine
  dispersers and `d`-affine mixedness.
- Exponential lower bounds `2^(n - d) - 1` for strongly (and effectively strongly) read-once
  linear branching programs computing `d`-affine mixed functions (Theorem 11) and for standard
  read-once branching programs computing `d`-mixed functions (Theorem 8).
- Concrete non-vacuity witnesses on `𝔽₂²`.
-/

public section

namespace Papers.lipics_ccc_2022_4

/-! ### Private `ZMod 2` and Finite-Dimensional Linear Algebra Helpers -/

private theorem zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide
private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide
private theorem zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by revert a b; decide
private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private theorem zmod2_add_cancel_right (a b : ZMod 2) : a + b + b = a := by revert a b; decide

private theorem fin_zmod2_vsub_eq_add {n : ℕ} (x y : Fin n → ZMod 2) : x -ᵥ y = x + y := by
  ext i; change x i - y i = x i + y i; generalize x i = a; generalize y i = b; revert a b; decide

private theorem linearForm_eq_sum_proj {n : ℕ} (q : LinearForm n) :
    q = ∑ i : Fin n, q (Pi.single i 1) • LinearMap.proj i := by
  refine LinearMap.ext fun x => ?_
  have hx : x = ∑ i : Fin n, x i • (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  simp [map_sum, map_smul, Finset.sum_apply, mul_comm]

private theorem eval_eq_dual_apply {n : ℕ} (F : LinearForm n →ₗ[ZMod 2] ZMod 2)
    (q : LinearForm n) : q (fun i => F (LinearMap.proj i)) = F q := by
  conv_rhs => rw [linearForm_eq_sum_proj q]
  rw [map_sum]
  conv_lhs => rw [linearForm_eq_sum_proj q]
  simp [Finset.sum_apply]

private def linearFormEquiv (n : ℕ) : (Fin n → ZMod 2) ≃ₗ[ZMod 2] LinearForm n where
  toFun a := ∑ i : Fin n, a i • LinearMap.proj i
  invFun q i := q (Pi.single i 1)
  map_add' _ _ := LinearMap.ext fun _ => by simp [Finset.sum_apply, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := LinearMap.ext fun _ => by simp [Finset.sum_apply, Finset.mul_sum, mul_assoc]
  left_inv _ := by ext; simp [Finset.sum_apply, Pi.single_apply]
  right_inv q := (linearForm_eq_sum_proj q).symm

private theorem finrank_linearForm (n : ℕ) : Module.finrank (ZMod 2) (LinearForm n) = n := by
  rw [← (linearFormEquiv n).finrank_eq, Module.finrank_fin_fun]

private theorem finrank_map_subtype {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (U : Submodule (ZMod 2) V) (W : Submodule (ZMod 2) U) :
    Module.finrank (ZMod 2) (W.map U.subtype) = Module.finrank (ZMod 2) W :=
  (Submodule.equivMapOfInjective U.subtype Subtype.val_injective W).finrank_eq.symm

private theorem span_coord_nonzero {n : ℕ} {S : Set (LinearForm n)} {g : LinearForm n}
    (hg : g ∈ Submodule.span (ZMod 2) S) {i : Fin n} (hi : g (Pi.single i 1) ≠ 0) :
    ∃ q ∈ S, q (Pi.single i 1) ≠ 0 := by
  refine Submodule.span_induction (fun q hq h => ⟨q, hq, h⟩) (fun h => by simp at h)
    (fun x _ _ _ ihx ihy h =>
      if hx : x (Pi.single i 1) = 0 then ihy (by simpa [hx] using h) else ihx hx)
    (fun _ _ _ ih h => ih fun hx => h (by simp [hx])) hg hi

private theorem linearIndependent_cons {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (v : V) (l : List V) (hli : LinearIndependent (ZMod 2) l.get)
    (hv : v ∉ Submodule.span (ZMod 2) { x | x ∈ l }) :
    LinearIndependent (ZMod 2) (v :: l).get := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  let e : Fin (v :: l).length ≃ Fin (l.length + 1) := finCongr rfl
  have hsum : (∑ i : Fin (v :: l).length, g i • (v :: l).get i) =
      g (e.symm 0) • v + ∑ j : Fin l.length, g (e.symm j.succ) • l.get j := by
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ]; rfl
  rw [hsum] at hg
  have hhead : g (e.symm 0) = 0 := by
    rcases zmod2_eq_zero_or_one (g (e.symm 0)) with h0 | h1
    · exact h0
    · exfalso; rw [h1, one_smul] at hg; apply hv; rw [eq_neg_of_add_eq_zero_left hg]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (List.get_mem l j)))
  rw [hhead, zero_smul, zero_add] at hg
  have hrest := Fintype.linearIndependent_iff.mp hli (fun j => g (e.symm j.succ)) hg
  intro i; rw [← e.symm_apply_apply i]; generalize e i = k; exact Fin.cases hhead hrest k

private theorem exists_vec_of_linearIndependent_disjoint {n : ℕ}
    (qs : List (LinearForm n)) (hli : LinearIndependent (ZMod 2) qs.get)
    (ans : Fin qs.length → ZMod 2) (W : Submodule (ZMod 2) (LinearForm n))
    (hdisj : Submodule.span (ZMod 2) { q | q ∈ qs } ⊓ W = ⊥) :
    ∃ b : Fin n → ZMod 2,
      (∀ i : Fin qs.length, qs.get i b = ans i) ∧ ∀ q ∈ W, q b = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let U : Submodule (ZMod 2) (LinearForm n) := Submodule.span (ZMod 2) (Set.range qs.get)
  have hUW : U ⊓ W = ⊥ := by
    rwa [show U = Submodule.span (ZMod 2) { q | q ∈ qs } by
      dsimp only [U]; congr 1; ext q; simp [List.mem_iff_get]]
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (U ⊔ W)
  have hcompl : IsCompl U (W ⊔ C) := ⟨disjoint_iff.mpr (le_antisymm (fun x hx => by
    obtain ⟨hxU, hxWC⟩ := Submodule.mem_inf.mp hx
    obtain ⟨w, hw, c, hc, rfl⟩ := Submodule.mem_sup.mp hxWC
    have hc0 : c = 0 := by
      have : c ∈ (U ⊔ W) ⊓ C := ⟨by
        simpa using Submodule.sub_mem _ (Submodule.mem_sup_left hxU) (Submodule.mem_sup_right hw),
        hc⟩
      rwa [hC.inf_eq_bot] at this
    subst hc0; rw [add_zero] at hxU ⊢; have : w ∈ U ⊓ W := ⟨hxU, hw⟩; rwa [hUW] at this) bot_le),
    codisjoint_iff.mpr (by rw [← sup_assoc, hC.sup_eq_top])⟩
  let B := Module.Basis.span hli
  let fU : U →ₗ[ZMod 2] ZMod 2 := B.constr (ZMod 2) ans
  let F : LinearForm n →ₗ[ZMod 2] ZMod 2 := fU.comp (Submodule.projectionOnto U (W ⊔ C) hcompl)
  refine ⟨fun i => F (LinearMap.proj i), fun i => ?_, fun q hq => ?_⟩
  · rw [eval_eq_dual_apply]
    have hmem : qs.get i ∈ U := Submodule.subset_span ⟨i, rfl⟩
    change fU (Submodule.projectionOnto U (W ⊔ C) hcompl (qs.get i)) = ans i
    rw [Submodule.projectionOnto_apply_left hcompl ⟨qs.get i, hmem⟩]
    have hBi : B i = ⟨qs.get i, hmem⟩ := by ext; simp [B, Module.Basis.span_apply]
    rw [← hBi]; exact B.constr_basis (ZMod 2) ans i
  · rw [eval_eq_dual_apply]
    change fU (Submodule.projectionOnto U (W ⊔ C) hcompl q) = 0
    rw [Submodule.projectionOnto_apply_right hcompl ⟨q, Submodule.mem_sup_left hq⟩, map_zero]

private theorem exists_vec_vanish_and_eval_one {n : ℕ}
    (U : Submodule (ZMod 2) (LinearForm n)) (q : LinearForm n) (hq : q ∉ U) :
    ∃ v : Fin n → ZMod 2, (∀ u ∈ U, u v = 0) ∧ q v = 1 := by
  have hli : LinearIndependent (ZMod 2) ([q]).get := linearIndependent_cons q [] (by simp) fun h =>
    hq (by
      have hset : ({ x | x ∈ ([] : List (LinearForm n)) } : Set (LinearForm n)) = ∅ := by
        ext; simp
      rw [hset, Submodule.span_empty, Submodule.mem_bot] at h
      rw [h]
      exact U.zero_mem)
  have hdisj : Submodule.span (ZMod 2) { x | x ∈ ([q] : List (LinearForm n)) } ⊓ U = ⊥ :=
    le_antisymm (fun x hx => by
      obtain ⟨hxq, hxU⟩ := Submodule.mem_inf.mp hx
      have hset : { y | y ∈ ([q] : List (LinearForm n)) } = {q} := by ext y; simp
      rw [hset, Submodule.mem_span_singleton] at hxq; obtain ⟨c, rfl⟩ := hxq
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · simp
      · rw [one_smul] at hxU; exact absurd hxU hq) bot_le
  obtain ⟨v, hv1, hvU⟩ := exists_vec_of_linearIndependent_disjoint [q] hli (fun _ => 1) U hdisj
  exact ⟨v, hvU, hv1 ⟨0, by simp⟩⟩

/-! ### Section 1: Path Algebra, Rank Monotonicity, and Linear Independence -/

namespace LinearBP

variable {n : ℕ} {Out : Type}

/-- Every inner query node of `P` queries a non-zero linear form. -/
@[nolint defsWithUnderscore] def HasNonzeroQueries (P : LinearBP n Out) : Prop :=
  ∀ v q c0 c1, P.step v = .query q c0 c1 → q ≠ 0

theorem IsWeaklyReadOnce.hasNonzeroQueries {P : LinearBP n Out}
    (hw : P.IsWeaklyReadOnce) : P.HasNonzeroQueries := fun v _ c0 c1 hs hq =>
  hw v 0 c0 c1 (hq ▸ hs) (Submodule.zero_mem _)

@[simp] theorem PathFrom.queries_length {P : LinearBP n Out} {u v : Fin P.size}
    (p : P.PathFrom u v) : p.queries.length = p.length := by
  induction p <;> simp [*]

@[simp] theorem PathFrom.answers_length {P : LinearBP n Out} {u v : Fin P.size}
    (p : P.PathFrom u v) : p.answers.length = p.length := by
  induction p <;> simp [*]

@[simp] theorem PathFrom.answers_map_fst {P : LinearBP n Out} {u v : Fin P.size}
    (p : P.PathFrom u v) : p.answers.map Prod.fst = p.queries := by
  induction p <;> simp [*]

private theorem PathFrom.queries_getElem {P : LinearBP n Out} {u v : Fin P.size}
    (p : P.PathFrom u v) (i : ℕ) (hi : i < p.queries.length) :
    p.queries[i] = (p.answers[i]'(by rw [p.answers_length, ← p.queries_length]; exact hi)).1 := by
  have h := congrArg (fun l => l[i]?) p.answers_map_fst
  rw [List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (by rw [p.answers_length, ← p.queries_length]; exact hi)] at h
  exact Option.some.inj h.symm

/-- Following a path `p : u ⇝ v` on an input `x ∈ p.affineSet` preserves evaluation. -/
theorem PathFrom.evalAt_eq_of_mem_affineSet {P : LinearBP n Out} {u v : Fin P.size}
    (p : P.PathFrom u v) {x : Fin n → ZMod 2} (hx : x ∈ p.affineSet) :
    P.evalAt u x = P.evalAt v x := by
  induction p with
  | nil _ => rfl
  | step q c0 c1 b hs hw rest ih =>
    have hqx : q x = b := hx (q, b) (List.Mem.head _)
    have hrest : x ∈ rest.affineSet := fun qa hqa => hx qa (List.Mem.tail _ hqa)
    by_cases hb : b = 0 <;> (simp only [hb, ↓reduceIte] at hw; subst hw)
    · rw [P.evalAt_query_zero hs (hb ▸ hqx), ih hrest]
    · rw [P.evalAt_query_one hs (hqx.symm ▸ hb), ih hrest]

private theorem PathFrom.rank_le {P : LinearBP n Out} {u v : Fin P.size}
    (p : P.PathFrom u v) : P.rank v ≤ P.rank u := by
  induction p with
  | nil _ => exact le_rfl
  | @step u' _ _ q c0 c1 b hs hw _ ih =>
    have hlt : P.rank (if b = 0 then c0 else c1) < P.rank u' := by
      split_ifs
      · exact P.rank_lt_zero u' q c0 c1 hs
      · exact P.rank_lt_one u' q c0 c1 hs
    exact le_trans ih (le_of_lt (hw ▸ hlt))

private theorem PathFrom.rank_lt_of_pos {P : LinearBP n Out} {u v : Fin P.size}
    (p : P.PathFrom u v) (hp : 0 < p.length) : P.rank v < P.rank u := by
  cases p with
  | nil _ => simp at hp
  | step q c0 c1 b hs hw rest =>
    have hlt : P.rank (if b = 0 then c0 else c1) < P.rank u := by
      split_ifs
      · exact P.rank_lt_zero u q c0 c1 hs
      · exact P.rank_lt_one u q c0 c1 hs
    exact lt_of_le_of_lt rest.rank_le (hw ▸ hlt)

private theorem PathFrom.bits_eq_of_mem_inter {P : LinearBP n Out} {u v : Fin P.size}
    (p1 p2 : P.PathFrom u v) {x : Fin n → ZMod 2}
    (h1 : x ∈ p1.affineSet) (h2 : x ∈ p2.affineSet) :
    p1.answers.map Prod.snd = p2.answers.map Prod.snd := by
  induction p1 with
  | nil _ =>
    cases p2 with
    | nil _ => rfl
    | step q c0 c1 b hs hw rest =>
      exact absurd ((PathFrom.step q c0 c1 b hs hw rest).rank_lt_of_pos (by simp)) (lt_irrefl _)
  | step q1 c01 c11 b1 hs1 hw1 rest1 ih =>
    cases p2 with
    | nil _ =>
      exact absurd ((PathFrom.step q1 c01 c11 b1 hs1 hw1 rest1).rank_lt_of_pos
        (by simp)) (lt_irrefl _)
    | step q2 c02 c12 b2 hs2 hw2 rest2 =>
      rw [hs1] at hs2; obtain ⟨rfl, rfl, rfl⟩ := BPStep.query.inj hs2
      have hb : b1 = b2 :=
        (h1 (q1, b1) (List.Mem.head _)).symm.trans (h2 (q1, b2) (List.Mem.head _))
      subst hb
      have hw12 := hw1.trans hw2.symm
      subst hw12
      simp only [PathFrom.answers_step, List.map_cons,
        ih rest2 (fun qa h => h1 qa (List.Mem.tail _ h)) (fun qa h => h2 qa (List.Mem.tail _ h))]

/-- The query space of a path `p : source ⇝ v` is contained in `Pre(v)`. -/
theorem PathFrom.querySpace_le_pre {P : LinearBP n Out} {v : Fin P.size}
    (p : P.PathFrom P.source v) : p.querySpace ≤ P.Pre v :=
  Submodule.span_mono fun _ hq => ⟨p, hq⟩

/-- `Post(w) ≤ Post(v)` whenever `w` is reachable from `v`. -/
theorem post_mono_of_reachable {P : LinearBP n Out} {v w : Fin P.size}
    (hr : P.Reachable v w) : P.Post w ≤ P.Post v :=
  Submodule.span_mono fun _ ⟨u, c0, c1, hru, hs⟩ => ⟨u, c0, c1, hr.trans hru, hs⟩

/-- `PostEff(w) ≤ PostEff(v)` whenever `w` is reachable from `v`. -/
theorem postEff_mono_of_reachable {P : LinearBP n Out} {v w : Fin P.size}
    (hr : P.Reachable v w) : P.PostEff w ≤ P.PostEff v :=
  Submodule.span_mono fun _ ⟨u, c0, c1, hru, hs, hne⟩ => ⟨u, c0, c1, hr.trans hru, hs, hne⟩

/-- In a weakly read-once `LinearBP`, the queries along any path from `P.source` are linearly
independent over `𝔽₂`. -/
theorem IsWeaklyReadOnce.path_queries_linearIndependent {P : LinearBP n Out}
    (hw : P.IsWeaklyReadOnce) {v : Fin P.size} (p : P.PathFrom P.source v) :
    LinearIndependent (ZMod 2) p.queries.get := by
  have hrev : ∀ {u w : Fin P.size} (p2 : P.PathFrom u w) (p1 : P.PathFrom P.source u),
      LinearIndependent (ZMod 2) p1.queries.reverse.get →
      LinearIndependent (ZMod 2) (p1.append p2).queries.reverse.get := by
    intro u w p2; induction p2 with
    | nil _ =>
      intro p1 hli
      have hq : (p1.append (.nil _)).queries = p1.queries := by simp
      rwa [hq]
    | @step u' w' _ q c0 c1 b hs hw_eq rest ih =>
      intro p1 hli
      let pStep : P.PathFrom u' w' := .step q c0 c1 b hs hw_eq (.nil w')
      let p1' : P.PathFrom P.source w' := p1.append pStep
      have hq1' : p1'.queries.reverse = q :: p1.queries.reverse := by simp [p1', pStep]
      have hli' : LinearIndependent (ZMod 2) p1'.queries.reverse.get := by
        rw [hq1']
        exact linearIndependent_cons q p1.queries.reverse hli fun hm =>
          hw u' q c0 c1 hs
            (p1.querySpace_le_pre (by simpa [PathFrom.querySpace_eq_span] using hm))
      have hqeq : (p1.append (.step q c0 c1 b hs hw_eq rest)).queries = (p1'.append rest).queries :=
        by simp [p1', pStep, List.append_assoc]
      rw [hqeq]; exact ih p1' hli'
  have h0 : LinearIndependent (ZMod 2) p.queries.reverse.get := by
    change LinearIndependent (ZMod 2)
      ((LinearBP.PathFrom.nil P.source).append p).queries.reverse.get
    exact hrev p (.nil P.source) (by simp)
  let e : Fin p.queries.length ≃ Fin p.queries.reverse.length :=
    (Fin.revPerm).trans (finCongr (List.length_reverse.symm))
  have hcomp : p.queries.get = p.queries.reverse.get ∘ e := by
    ext i
    have hidx : p.queries.length - 1 - (e i).1 = i.1 := by
      simp only [e, Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply, Fin.val_cast,
        Fin.val_rev]
      have hi : i.1 < p.queries.length := i.2
      omega
    simp only [Function.comp_apply, List.get_eq_getElem, List.getElem_reverse, hidx]
  rw [hcomp]; exact h0.comp e e.injective

/-- In a weakly read-once `LinearBP`, `dim(p.querySpace) = p.length`. -/
theorem IsWeaklyReadOnce.path_finrank_querySpace {P : LinearBP n Out}
    (hw : P.IsWeaklyReadOnce) {v : Fin P.size} (p : P.PathFrom P.source v) :
    Module.finrank (ZMod 2) p.querySpace = p.length := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsp : p.querySpace = Submodule.span (ZMod 2) (Set.range p.queries.get) := by
    rw [PathFrom.querySpace_eq_span]; congr 1; ext q; simp [List.mem_iff_get]
  rw [hsp, finrank_span_eq_card (hw.path_queries_linearIndependent p), Fintype.card_fin,
    PathFrom.queries_length]

/-- In a weakly read-once `LinearBP`, every path from `P.source` has length at most `n`. -/
theorem IsWeaklyReadOnce.path_length_le {P : LinearBP n Out}
    (hw : P.IsWeaklyReadOnce) {v : Fin P.size} (p : P.PathFrom P.source v) : p.length ≤ n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  calc p.length = Module.finrank (ZMod 2) p.querySpace := (hw.path_finrank_querySpace p).symm
    _ ≤ Module.finrank (ZMod 2) (LinearForm n) := Submodule.finrank_le _
    _ = n := finrank_linearForm n

/-- In a weakly read-once `LinearBP`, `dim(V_p) = n - p.length`. -/
theorem IsWeaklyReadOnce.path_finrank_direction {P : LinearBP n Out}
    (hw : P.IsWeaklyReadOnce) {v : Fin P.size} (p : P.PathFrom P.source v) :
    Module.finrank (ZMod 2) p.direction = n - p.length := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let ev : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin p.queries.length → ZMod 2) :=
    { toFun := fun x i => p.queries.get i x
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  have hker : LinearMap.ker ev = p.direction := by
    ext x
    simp only [LinearMap.mem_ker, funext_iff, ev, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
      PathFrom.mem_direction]
    exact ⟨fun h q hq => by obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq; exact h i,
      fun h i => h _ (List.get_mem _ i)⟩
  have hrange : LinearMap.range ev = ⊤ := eq_top_iff.mpr fun ans _ => by
    obtain ⟨b, hb, _⟩ := exists_vec_of_linearIndependent_disjoint p.queries
      (hw.path_queries_linearIndependent p) ans ⊥ (by simp)
    exact ⟨b, funext hb⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker ev
  rw [hrange, hker, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun,
    PathFrom.queries_length] at hrk; omega

/-- Every strongly read-once `LinearBP` whose inner nodes query non-zero linear forms is weakly
read-once. -/
theorem IsStronglyReadOnce.isWeaklyReadOnce {P : LinearBP n Out}
    (hs : P.IsStronglyReadOnce) (h0 : P.HasNonzeroQueries) : P.IsWeaklyReadOnce :=
  fun v q c0 c1 hstep hpre => h0 v q c0 c1 hstep (by
    have : q ∈ P.Pre v ⊓ P.Post v :=
      ⟨hpre, Submodule.subset_span ⟨v, c0, c1, Reachable.refl P v, hstep⟩⟩
    rwa [hs v, Submodule.mem_bot] at this)

/-! ### Section 2: Canonical Representations and `evalAt_eq_of_effPost_vanish` -/

/-- Any `b ∈ p.affineSet` expresses `p.affineSet` as the affine translate `V_p + b`. -/
theorem PathFrom.affineSet_eq_direction_add {P : LinearBP n Out} {u v : Fin P.size}
    (p : P.PathFrom u v) {b : Fin n → ZMod 2} (hb : b ∈ p.affineSet) :
    p.affineSet = { x | ∃ z ∈ p.direction, x = z + b } := by
  ext x; simp only [Set.mem_ofPred_eq]; constructor
  · intro hx
    refine ⟨x + b, fun q hq => ?_, by ext i; exact (zmod2_add_cancel_right (x i) (b i)).symm⟩
    rw [← p.answers_map_fst, List.mem_map] at hq
    obtain ⟨⟨_, _⟩, hqa, rfl⟩ := hq; rw [map_add, hx _ hqa, hb _ hqa, zmod2_add_self]
  · rintro ⟨z, hz, rfl⟩ qa hqa
    have hq : qa.1 ∈ p.queries := by rw [← p.answers_map_fst, List.mem_map]; exact ⟨qa, hqa, rfl⟩
    rw [map_add, hz qa.1 hq, hb qa hqa, zero_add]

private theorem PathFrom.exists_mem_affineSet_vanish {P : LinearBP n Out}
    (hw : P.IsWeaklyReadOnce) {v : Fin P.size} (p : P.PathFrom P.source v)
    (W : Submodule (ZMod 2) (LinearForm n)) (hdisj : p.querySpace ⊓ W = ⊥) :
    ∃ b : Fin n → ZMod 2,
      (b ∈ p.affineSet ∧ ∀ q ∈ W, q b = 0) ∧
      p.affineSet = { x | ∃ z ∈ p.direction, x = z + b } := by
  let ans : Fin p.queries.length → ZMod 2 :=
    fun i => (p.answers[i.1]'(by rw [p.answers_length, ← p.queries_length]; exact i.2)).2
  obtain ⟨b, hb1, hbW⟩ := exists_vec_of_linearIndependent_disjoint p.queries
    (hw.path_queries_linearIndependent p) ans W hdisj
  have hb_aff : b ∈ p.affineSet := fun qa hqa => by
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hqa
    have hi : idx.1 < p.queries.length := by rw [p.queries_length, ← p.answers_length]; exact idx.2
    have h := hb1 ⟨idx.1, hi⟩; simp only [List.get_eq_getElem, ans] at h
    rw [p.queries_getElem idx.1 hi] at h; have hget : p.answers[idx.1]'idx.2 = qa := hidx
    simpa [hget] using h
  exact ⟨b, ⟨hb_aff, hbW⟩, p.affineSet_eq_direction_add hb_aff⟩

/-- **Definition 3 (Canonical representation)**: in a weakly and strongly read-once `LinearBP`,
every path `p : source ⇝ v` admits a canonical representation `b ∈ S_p` on which every
`q ∈ Post(v)` vanishes, with `S_p = V_p + b`. -/
theorem exists_canonicalRep {P : LinearBP n Out}
    (hs : P.IsStronglyReadOnce) (hw : P.IsWeaklyReadOnce)
    {v : Fin P.size} (p : P.PathFrom P.source v) :
    ∃ b : Fin n → ZMod 2, P.IsCanonicalRep v p b ∧
      p.affineSet = { x | ∃ z ∈ p.direction, x = z + b } :=
  p.exists_mem_affineSet_vanish hw (P.Post v)
    (le_antisymm ((inf_le_inf_right (P.Post v) p.querySpace_le_pre).trans (hs v).le) bot_le)

/-- **Effective canonical representation**: in a weakly read-once and effectively strongly
read-once `LinearBP`, every path `p : source ⇝ v` admits an effective canonical representation
`b ∈ S_p` on which every `q ∈ PostEff(v)` vanishes, with `S_p = V_p + b`. -/
theorem exists_effCanonicalRep {P : LinearBP n Out}
    (hw : P.IsWeaklyReadOnce) (hes : P.IsEffectivelyStronglyReadOnce)
    {v : Fin P.size} (p : P.PathFrom P.source v) :
    ∃ b : Fin n → ZMod 2, P.IsEffCanonicalRep v p b ∧
      p.affineSet = { x | ∃ z ∈ p.direction, x = z + b } :=
  p.exists_mem_affineSet_vanish hw (P.PostEff v)
    (le_antisymm ((inf_le_inf_right (P.PostEff v) p.querySpace_le_pre).trans (hes v).le) bot_le)

/-- If `a1` and `a2` agree on all queries in `PostEff(v)`, then `P.evalAt v (z + a1)` equals
`P.evalAt v (z + a2)` for every `z ∈ 𝔽₂ⁿ`. -/
theorem evalAt_eq_of_effPost_vanish {P : LinearBP n Out} {v : Fin P.size}
    {a1 a2 : Fin n → ZMod 2} (h : ∀ q ∈ P.PostEff v, q a1 = q a2) (z : Fin n → ZMod 2) :
    P.evalAt v (z + a1) = P.evalAt v (z + a2) := by
  induction hr : P.rank v using Nat.strong_induction_on generalizing v with
  | _ r ih =>
    match hs : P.step v with
    | .sink _ => rw [P.evalAt_sink hs, P.evalAt_sink hs]
    | .query q c0 c1 =>
      have hp0 : ∀ q' ∈ P.PostEff c0, q' a1 = q' a2 := fun q' hq' =>
        h q' (postEff_mono_of_reachable ⟨.step q c0 c1 0 hs (by simp) (.nil c0)⟩ hq')
      have hp1 : ∀ q' ∈ P.PostEff c1, q' a1 = q' a2 := fun q' hq' =>
        h q' (postEff_mono_of_reachable ⟨.step q c0 c1 1 hs (by simp) (.nil c1)⟩ hq')
      by_cases hcc : c0 = c1
      · subst hcc
        have hgo : ∀ w, P.evalAt v w = P.evalAt c0 w := fun w =>
          if hq : q w = 0 then P.evalAt_query_zero hs hq else P.evalAt_query_one hs hq
        rw [hgo, hgo]; exact ih _ (hr ▸ P.rank_lt_zero v q c0 c0 hs) hp0 rfl
      · have hqeq : q (z + a1) = q (z + a2) := by
          rw [map_add, map_add,
            h q (Submodule.subset_span ⟨v, c0, c1, Reachable.refl P v, hs, hcc⟩)]
        by_cases hq : q (z + a1) = 0
        · rw [P.evalAt_query_zero hs hq, P.evalAt_query_zero hs (hqeq ▸ hq)]
          exact ih _ (hr ▸ P.rank_lt_zero v q c0 c1 hs) hp0 rfl
        · rw [P.evalAt_query_one hs hq, P.evalAt_query_one hs (hqeq ▸ hq)]
          exact ih _ (hr ▸ P.rank_lt_one v q c0 c1 hs) hp1 rfl

/-! ### Section 3: Zero-Query Elimination & Standard Read-Once BPs -/

private def followZero [DecidableEq (LinearForm n)] (P : LinearBP n Out)
    (v : Fin P.size) : Fin P.size :=
  match h : P.step v with
  | .sink _ => v
  | .query q c0 _ =>
    if q = 0 then have : P.rank c0 < P.rank v := P.rank_lt_zero v q c0 _ h; P.followZero c0
    else v
termination_by P.rank v

private theorem followZero_sink [DecidableEq (LinearForm n)] (P : LinearBP n Out)
    {v : Fin P.size} {val : Out} (h : P.step v = .sink val) : P.followZero v = v := by
  rw [followZero]
  split
  · rfl
  · next q c0 c1 heq => rw [h] at heq; cases heq

private theorem followZero_query_zero [DecidableEq (LinearForm n)] (P : LinearBP n Out)
    {v c0 c1 : Fin P.size} (h : P.step v = .query 0 c0 c1) :
    P.followZero v = P.followZero c0 := by
  rw [followZero]; split
  · next h' => rw [h] at h'; cases h'
  · next h' => rw [h] at h'; obtain ⟨rfl, rfl, rfl⟩ := BPStep.query.inj h'; simp

private theorem followZero_query_ne [DecidableEq (LinearForm n)] (P : LinearBP n Out)
    {v c0 c1 : Fin P.size} {q : LinearForm n} (h : P.step v = .query q c0 c1) (hq : q ≠ 0) :
    P.followZero v = v := by
  rw [followZero]; split
  · rfl
  · next h' => rw [h] at h'; obtain ⟨rfl, rfl, rfl⟩ := BPStep.query.inj h'; simp [hq]

private theorem followZero_spec [DecidableEq (LinearForm n)] (P : LinearBP n Out)
    (v : Fin P.size) :
    P.rank (P.followZero v) ≤ P.rank v ∧
    (∀ q c0 c1, P.step (P.followZero v) = .query q c0 c1 → q ≠ 0) ∧
    (∀ x, P.evalAt (P.followZero v) x = P.evalAt v x) ∧
    (∃ p : P.PathFrom v (P.followZero v), ∀ q ∈ p.queries, q = 0) := by
  induction hr : P.rank v using Nat.strong_induction_on generalizing v with
  | _ r ih =>
    rw [← hr]
    match hs : P.step v with
    | .sink _ =>
      rw [P.followZero_sink hs]
      exact ⟨le_rfl, (fun _ _ _ h => by rw [hs] at h; cases h), fun _ => rfl,
        ⟨.nil v, by simp⟩⟩
    | .query q c0 c1 =>
      by_cases hq0 : q = 0
      · subst hq0; rw [P.followZero_query_zero hs]
        have hlt := P.rank_lt_zero v 0 c0 c1 hs
        obtain ⟨hrk, hne, hev, ⟨p, hp⟩⟩ := ih _ (hr ▸ hlt) c0 rfl
        exact ⟨le_trans hrk (le_of_lt hlt), hne,
          fun x => (hev x).trans (P.evalAt_query_zero hs rfl).symm,
          ⟨.step 0 c0 c1 0 hs (by simp) p, fun q' hq' => by
            simp only [PathFrom.queries_step, List.mem_cons] at hq'; exact hq'.elim id (hp q')⟩⟩
      · rw [P.followZero_query_ne hs hq0]
        exact ⟨le_rfl, (fun _ _ _ h => by
          rw [hs] at h; obtain ⟨rfl, _, _⟩ := BPStep.query.inj h; exact hq0),
          fun _ => rfl, ⟨.nil v, by simp⟩⟩

private theorem followZero_idempotent [DecidableEq (LinearForm n)] (P : LinearBP n Out)
    (v : Fin P.size) : P.followZero (P.followZero v) = P.followZero v := by
  match hs : P.step (P.followZero v) with
  | .sink _ => exact P.followZero_sink hs
  | .query q c0 c1 => exact P.followZero_query_ne hs ((P.followZero_spec v).2.1 q c0 c1 hs)

private def elimZeroQueries [DecidableEq (LinearForm n)] (P : LinearBP n Out) :
    LinearBP n Out where
  size := P.size
  source := P.followZero P.source
  step v := match P.step (P.followZero v) with
    | .sink val => .sink val
    | .query q c0 c1 => .query q (P.followZero c0) (P.followZero c1)
  rank := P.rank
  rank_lt_zero v _ _ _ h := by
    cases hs : P.step (P.followZero v) with
    | sink _ => rw [hs] at h; cases h
    | query q' a0 a1 =>
      rw [hs] at h; obtain ⟨_, rfl, _⟩ := BPStep.query.inj h
      exact lt_of_le_of_lt (P.followZero_spec a0).1
        (lt_of_lt_of_le (P.rank_lt_zero _ q' a0 a1 hs) (P.followZero_spec v).1)
  rank_lt_one v _ _ _ h := by
    cases hs : P.step (P.followZero v) with
    | sink _ => rw [hs] at h; cases h
    | query q' a0 a1 =>
      rw [hs] at h; obtain ⟨_, _, rfl⟩ := BPStep.query.inj h
      exact lt_of_le_of_lt (P.followZero_spec a1).1
        (lt_of_lt_of_le (P.rank_lt_one _ q' a0 a1 hs) (P.followZero_spec v).1)

private theorem elimZeroQueries_hasNonzeroQueries [DecidableEq (LinearForm n)]
    (P : LinearBP n Out) : P.elimZeroQueries.HasNonzeroQueries := fun v _ _ _ h => by
  dsimp only [elimZeroQueries] at h
  cases hs : P.step (P.followZero v) with
  | sink _ => rw [hs] at h; cases h
  | query q' a0 a1 =>
    rw [hs] at h; obtain ⟨rfl, _, _⟩ := BPStep.query.inj h
    exact (P.followZero_spec v).2.1 q' a0 a1 hs

private theorem elimZeroQueries_eval [DecidableEq (LinearForm n)] (P : LinearBP n Out)
    (x : Fin n → ZMod 2) : P.elimZeroQueries.eval x = P.eval x := by
  have hev : ∀ v : Fin P.size, P.elimZeroQueries.evalAt v x = P.evalAt (P.followZero v) x := by
    intro v; induction hr : P.rank v using Nat.strong_induction_on generalizing v with
    | _ r ih =>
      match hs : P.step (P.followZero v) with
      | .sink val =>
        have hs' : P.elimZeroQueries.step v = .sink val := by dsimp only [elimZeroQueries]; rw [hs]
        rw [P.elimZeroQueries.evalAt_sink hs', P.evalAt_sink hs]
      | .query q a0 a1 =>
        have hs' : P.elimZeroQueries.step v = .query q (P.followZero a0) (P.followZero a1) := by
          dsimp only [elimZeroQueries]; rw [hs]
        by_cases hq : q x = 0
        · rw [P.elimZeroQueries.evalAt_query_zero hs' hq, P.evalAt_query_zero hs hq,
            ih _ (hr ▸ P.elimZeroQueries.rank_lt_zero v q _ _ hs') _ rfl,
            P.followZero_idempotent, (P.followZero_spec a0).2.2.1]
        · rw [P.elimZeroQueries.evalAt_query_one hs' hq, P.evalAt_query_one hs hq,
            ih _ (hr ▸ P.elimZeroQueries.rank_lt_one v q _ _ hs') _ rfl,
            P.followZero_idempotent, (P.followZero_spec a1).2.2.1]
  rw [eval_eq_evalAt, eval_eq_evalAt]
  change P.elimZeroQueries.evalAt (P.followZero P.source) x = P.evalAt P.source x
  rw [hev, P.followZero_idempotent, (P.followZero_spec P.source).2.2.1]

private theorem elimZeroQueries_lift_path [DecidableEq (LinearForm n)] (P : LinearBP n Out)
    {u v : Fin P.elimZeroQueries.size} (p' : P.elimZeroQueries.PathFrom u v)
    (hu : P.followZero u = u) :
    P.followZero v = v ∧
      ∃ p : P.PathFrom (u : Fin P.size) (v : Fin P.size), ∀ q ∈ p'.queries, q ∈ p.queries := by
  induction p' with
  | nil u => exact ⟨hu, PathFrom.nil (P := P) u, by simp⟩
  | @step u' w' v' q c0 c1 b hs hw rest ih =>
    let u0 : Fin P.size := u'
    let w0 : Fin P.size := w'
    let v0 : Fin P.size := v'
    dsimp only [elimZeroQueries] at hs
    have hu' : P.followZero u0 = u0 := hu
    rw [hu'] at hs
    cases hstep : P.step u0 with
    | sink _ => rw [hstep] at hs; cases hs
    | query q' a0 a1 =>
      rw [hstep] at hs; obtain ⟨rfl, rfl, rfl⟩ := BPStep.query.inj hs
      have hw_fix : P.followZero w0 = w0 := by
        dsimp only [w0]; rw [hw]; by_cases hb : b = 0 <;> simp only [hb, ↓reduceIte] <;>
          exact P.followZero_idempotent _
      obtain ⟨hv_fix, restP, hrest⟩ := ih hw_fix
      let a : Fin P.size := if b = 0 then a0 else a1
      have ha_eq : P.followZero a = w0 := by
        dsimp only [w0]; rw [hw]; dsimp only [a]; by_cases hb : b = 0 <;> simp [hb]
      obtain ⟨pz, _⟩ := (P.followZero_spec a).2.2.2
      let p1 : P.PathFrom a w0 := ha_eq ▸ pz
      let p2 : P.PathFrom w0 v0 := restP
      let p_out : P.PathFrom u0 v0 := PathFrom.step q' a0 a1 b hstep rfl (p1.append p2)
      refine ⟨hv_fix, p_out, fun q0 hq0 => ?_⟩
      change q0 ∈ q' :: rest.queries at hq0
      change q0 ∈ q' :: (p1.append p2).queries
      rcases List.mem_cons.mp hq0 with rfl | hm
      · exact List.Mem.head _
      · exact List.Mem.tail _ (by
          change q0 ∈ (p1.append p2).queries
          rw [PathFrom.queries_append p1 p2, List.mem_append]; exact Or.inr (hrest q0 hm))

private theorem elimZeroQueries_isStronglyReadOnce [DecidableEq (LinearForm n)]
    {P : LinearBP n Out} (hs : P.IsStronglyReadOnce) : P.elimZeroQueries.IsStronglyReadOnce := by
  intro v; let v0 : Fin P.size := v
  by_cases hv : P.followZero v0 = v0
  · have hpre : P.elimZeroQueries.Pre v ≤ P.Pre v0 := Submodule.span_mono fun q ⟨p', hq⟩ => by
      obtain ⟨_, p1, hp1⟩ := elimZeroQueries_lift_path P p' (P.followZero_idempotent P.source)
      obtain ⟨p0, _⟩ := (P.followZero_spec P.source).2.2.2
      let hp1' : P.PathFrom (P.followZero P.source) v0 := p1
      refine ⟨p0.append hp1', ?_⟩
      rw [PathFrom.queries_append, List.mem_append]; exact Or.inr (hp1 q hq)
    have hpost : P.elimZeroQueries.Post v ≤ P.Post v0 :=
      Submodule.span_mono fun q ⟨w, _, _, ⟨p'⟩, hstep⟩ => by
        obtain ⟨hw_fix, p, _⟩ := elimZeroQueries_lift_path P p' hv
        dsimp only [elimZeroQueries] at hstep; rw [hw_fix] at hstep
        cases hsw : P.step w with
        | sink _ => rw [hsw] at hstep; cases hstep
        | query q' a0 a1 =>
          rw [hsw] at hstep; obtain ⟨rfl, _, _⟩ := BPStep.query.inj hstep
          exact ⟨w, a0, a1, ⟨p⟩, hsw⟩
    exact le_antisymm ((inf_le_inf hpre hpost).trans (hs v0).le) bot_le
  · have hpre : P.elimZeroQueries.Pre v = ⊥ := Submodule.span_eq_bot.mpr fun _ ⟨p', _⟩ =>
      absurd (elimZeroQueries_lift_path P p' (P.followZero_idempotent P.source)).1 hv
    rw [hpre, bot_inf_eq]

private theorem PathFrom.mem_queries_std {P : LinearBP n Out} (hstd : P.IsStandardCoord)
    {u v : Fin P.size} (p : P.PathFrom u v) {q : LinearForm n} (hq : q ∈ p.queries) :
    ∃ i : Fin n, q = LinearMap.proj i := by
  induction p with
  | nil _ => simp at hq
  | step q' c0 c1 _ hs _ _ ih =>
    simp only [PathFrom.queries_step, List.mem_cons] at hq
    exact hq.elim (fun h => h ▸ hstd _ q' c0 c1 hs) ih

/-- Every standard read-once branching program is strongly read-once. -/
theorem IsStandardReadOnceBP.isStronglyReadOnce {P : LinearBP n Out}
    (h : P.IsStandardReadOnceBP) : P.IsStronglyReadOnce := by
  intro v; apply le_antisymm _ bot_le; intro f hf
  obtain ⟨hf_pre, hf_post⟩ := Submodule.mem_inf.mp hf
  rw [Submodule.mem_bot, linearForm_eq_sum_proj f]
  apply Finset.sum_eq_zero; intro i _; by_contra hne
  have hi : f (Pi.single i 1) ≠ 0 := fun h0 => hne (by simp [h0])
  obtain ⟨q1, ⟨p1, hp1⟩, hq1⟩ := span_coord_nonzero hf_pre hi
  obtain ⟨j1, rfl⟩ := p1.mem_queries_std h.1 hp1
  have hj1 : j1 = i := by
    by_contra hne1; exact hq1 (Pi.single_eq_of_ne (M := fun _ : Fin n => ZMod 2) hne1 1)
  subst j1
  obtain ⟨q2, ⟨w, c0, c1, ⟨p2⟩, hsw⟩, hq2⟩ := span_coord_nonzero hf_post hi
  obtain ⟨j2, rfl⟩ := h.1 w q2 c0 c1 hsw
  have hj2 : j2 = i := by
    by_contra hne2; exact hq2 (Pi.single_eq_of_ne (M := fun _ : Fin n => ZMod 2) hne2 1)
  subst j2
  let pFull := p1.append (p2.append (.step (LinearMap.proj i) c0 c1 0 hsw (by simp) (.nil c0)))
  have hnodup := h.2 c0 pFull
  have hqfull : pFull.queries = p1.queries ++ (p2.queries ++ [LinearMap.proj i]) := by
    simp [pFull]
  rw [hqfull, List.nodup_append] at hnodup
  exact hnodup.2.2 _ hp1 _ (List.mem_append_right _ (List.Mem.head _)) rfl

theorem IsStandardReadOnceBP.isWeaklyReadOnce {P : LinearBP n Out}
    (h : P.IsStandardReadOnceBP) : P.IsWeaklyReadOnce :=
  h.isStronglyReadOnce.isWeaklyReadOnce fun v q c0 c1 hs hq0 => by
    obtain ⟨i, rfl⟩ := h.1 v q c0 c1 hs
    have h1 : (LinearMap.proj (R := ZMod 2) i) (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) = 1 :=
      by simp
    rw [hq0, LinearMap.zero_apply] at h1; exact zmod2_one_ne_zero h1.symm

end LinearBP

/-! ### Section 4: Mixedness, Lemma 9, and Implications -/

/-- **Lemma 9**: `f` is `d`-mixed if and only if for every partial assignment `σ` of domain size
at most `n - d` and every non-zero `c` with `supp(c) ⊆ dom(σ)`, some `x` consistent with `σ`
satisfies `f(x) ≠ f(x + c)`. -/
theorem isMixed_iff_shift {n : ℕ} (d : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) :
    IsMixed d f ↔
      ∀ (σ : PartialAssignment n), σ.dom.card ≤ n - d →
        ∀ (c : Fin n → ZMod 2), c ≠ 0 → vecSupp c ⊆ σ.dom →
          ∃ x, σ.Consistent x ∧ f x ≠ f (x + c) := by
  constructor
  · intro hM σ hcard c hc hsupp
    let τ : PartialAssignment n := fun i => (σ i).map (· + c i)
    have hdom : τ.dom = σ.dom := by ext i; simp [τ]
    have hne : σ ≠ τ := fun heq => hc (funext fun i => by
      by_contra hci
      have hci' : c i ≠ 0 := hci
      have hi : i ∈ σ.dom := hsupp (by simp [hci'])
      simp only [PartialAssignment.mem_dom, Option.isSome_iff_exists] at hi
      obtain ⟨a, ha⟩ := hi
      have h2 : a = a + c i := Option.some.inj (by rw [← ha, heq]; simp [τ, ha])
      exact hci' (by simpa [← add_assoc, zmod2_add_self] using (congrArg (a + ·) h2).symm))
    obtain ⟨z, hz⟩ : ∃ z, restrictBy f σ z ≠ restrictBy f τ z := by
      by_contra hall; push Not at hall; exact hM σ.dom hcard σ τ rfl hdom hne (funext hall)
    let x : Fin n → ZMod 2 := fun i => (σ i).getD (z i)
    have htau : (fun i => (τ i).getD (z i)) = x + c := by
      ext i; cases hsi : σ i with
      | none =>
        have hci : c i = 0 := by
          by_contra h0; have : i ∈ σ.dom := hsupp (by simp [h0])
          simp [hsi] at this
        simp [τ, x, hsi, hci]
      | some a => simp [τ, x, hsi]
    exact ⟨x, fun i b hb => by simp [x, hb], by simpa [restrictBy_apply, x, htau] using hz⟩
  · intro hS I hI σ τ hσ hτ hne
    let c : Fin n → ZMod 2 := fun i => (σ i).getD 0 + (τ i).getD 0
    have hdom_iff : ∀ i, (σ i).isSome ↔ (τ i).isSome := fun i => by
      have : i ∈ σ.dom ↔ i ∈ τ.dom := by rw [hσ, hτ]
      simpa using this
    have hsupp : vecSupp c ⊆ σ.dom := fun i hi => by
      simp only [mem_vecSupp] at hi
      by_contra hni
      have hs0 : σ i = none :=
        Option.not_isSome_iff_eq_none.mp (by simpa using hni)
      have ht0 : τ i = none := Option.not_isSome_iff_eq_none.mp
        (by rw [← hdom_iff i]; simpa using hni)
      exact hi (by simp [c, hs0, ht0])
    have hc : c ≠ 0 := fun hc0 => hne (funext fun i => by
      cases hsi : σ i with
      | none =>
        exact (Option.not_isSome_iff_eq_none.mp (by rw [← hdom_iff i, hsi]; simp)).symm
      | some a =>
        obtain ⟨b, hti⟩ := Option.isSome_iff_exists.mp ((hdom_iff i).mp (by simp [hsi]))
        rw [hti, (zmod2_add_eq_zero_iff a b).mp (by simpa [c, hsi, hti] using congrFun hc0 i)])
    obtain ⟨x, hxσ, hfx⟩ := hS σ (hσ ▸ hI) c hc hsupp
    intro heq
    have h1 : (fun i => (σ i).getD (x i)) = x := by
      ext i; cases hsi : σ i with | none => rfl | some a => simp [hxσ i a hsi]
    have h2 : (fun i => (τ i).getD (x i)) = x + c := by
      ext i; cases hsi : σ i with
      | none =>
        have ht0 : τ i = none :=
          Option.not_isSome_iff_eq_none.mp (by rw [← hdom_iff i, hsi]; simp)
        simp [c, hsi, ht0]
      | some a =>
        obtain ⟨b, hti⟩ := Option.isSome_iff_exists.mp ((hdom_iff i).mp (by simp [hsi]))
        simp [c, hsi, hti, hxσ i a hsi, ← add_assoc, zmod2_add_self]
    have hpt := congrFun heq x
    simp only [restrictBy_apply, h1, h2] at hpt; exact hfx hpt

/-- **Lemma 9** (numbered alias for `isMixed_iff_shift`). -/
theorem lemma_9 {n : ℕ} (d : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) :
    IsMixed d f ↔
      ∀ (σ : PartialAssignment n), σ.dom.card ≤ n - d →
        ∀ (c : Fin n → ZMod 2), c ≠ 0 → vecSupp c ⊆ σ.dom →
          ∃ x, σ.Consistent x ∧ f x ≠ f (x + c) :=
  isMixed_iff_shift d f

/-- Every `d`-affine mixed Boolean function is `d`-mixed. -/
theorem IsAffineMixed.isMixed {n d : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (h : IsAffineMixed d f) : IsMixed d f := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [isMixed_iff_shift]; intro σ hcard c hc hsupp
  let V : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    { carrier := { v | ∀ i ∈ σ.dom, v i = 0 }
      add_mem' := fun hx hy i hi => by simp [hx i hi, hy i hi]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun _ _ hx i hi => by simp [hx i hi] }
  let b : Fin n → ZMod 2 := fun i => (σ i).getD 0
  let S : AffineSubspace (ZMod 2) (Fin n → ZMod 2) := AffineSubspace.mk' b V
  have hdom_pos : 0 < σ.dom.card := by
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by by_contra hall; push Not at hall; exact hc (funext hall)
    exact Finset.card_pos.mpr ⟨i, hsupp (by simp [hi])⟩
  have hfinV : Module.finrank (ZMod 2) V = n - σ.dom.card := by
    let res : (Fin n → ZMod 2) →ₗ[ZMod 2] (σ.dom → ZMod 2) :=
      { toFun := fun x i => x i.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hker : LinearMap.ker res = V := by ext x; simp [LinearMap.mem_ker, funext_iff, res, V]
    have hrange : LinearMap.range res = ⊤ := eq_top_iff.mpr fun y _ =>
      ⟨fun i => if hi : i ∈ σ.dom then y ⟨i, hi⟩ else 0, by
        ext ⟨i, hi⟩; simp only [res, LinearMap.coe_mk, AddHom.coe_mk, hi, ↓reduceDIte]⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker res
    rw [hrange, hker, finrank_top, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe] at hrk; omega
  have hdim : d ≤ affineDim S := by
    rw [affineDim_eq_finrank, AffineSubspace.direction_mk', hfinV]; omega
  have hcV : c ∉ S.direction := by
    rw [AffineSubspace.direction_mk']; intro hc_in; apply hc; ext i; by_contra hci
    have hci' : c i ≠ 0 := hci; exact hci' (hc_in i (hsupp (by simp [hci'])))
  obtain ⟨x, hxS, hfx⟩ := h S ⟨b, AffineSubspace.self_mem_mk' b V⟩ hdim c hcV
  refine ⟨x, fun i a ha => ?_, hfx⟩
  have h0 : x i - b i = 0 := AffineSubspace.mem_mk'.mp hxS i (by simp [ha])
  rw [show b i = a by simp [b, ha]] at h0; exact sub_eq_zero.mp h0

/-- Every directional affine disperser for dimension `d` is `d`-affine mixed. -/
theorem IsDirectionalAffineDisperser.isAffineMixed {n d : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (h : IsDirectionalAffineDisperser d f) : IsAffineMixed d f := fun S hSne hdim c hc => by
  obtain ⟨x, hxS, y, hyS, hxy⟩ := h c (fun h0 => hc (h0 ▸ S.direction.zero_mem)) S hSne hdim
  by_cases hx : f x = f (x + c)
  · exact ⟨y, hyS, fun hy => hxy (by simp only [dirDeriv_apply, hx, hy, zmod2_add_self])⟩
  · exact ⟨x, hxS, hx⟩

/-! ### Section 6: Complete-Binary-Tree Lower Bound, Theorem 11, and Theorem 8 -/

private theorem exists_path_with_bits {n : ℕ} {Out : Type} {P : LinearBP n Out} {k : ℕ}
    (hnoSink : ∀ (v : Fin P.size) (p : P.PathFrom P.source v),
      p.length < k → ∀ val, P.step v ≠ .sink val)
    (l : List (ZMod 2)) (hl : l.length < k) :
    ∃ (v : Fin P.size) (p : P.PathFrom P.source v),
      p.length = l.length ∧ p.answers.map Prod.snd = l := by
  suffices ∀ (l : List (ZMod 2)) (u : Fin P.size) (p : P.PathFrom P.source u),
      p.length + l.length < k →
      ∃ (v : Fin P.size) (p' : P.PathFrom P.source v),
        p'.length = p.length + l.length ∧
        p'.answers.map Prod.snd = p.answers.map Prod.snd ++ l by
    simpa using this l P.source (.nil P.source) (by simpa using hl)
  intro l; induction l with
  | nil => intro u p _; exact ⟨u, p, by simp, by simp⟩
  | cons b bs ih =>
    intro u p hlen
    match hs : P.step u with
    | .sink val => exact absurd hs (hnoSink u p (by simp at hlen; omega) val)
    | .query q c0 c1 =>
      let w := if b = 0 then c0 else c1
      let p1 : P.PathFrom P.source w := p.append (.step q c0 c1 b hs rfl (.nil w))
      have hp1_len : p1.length = p.length + 1 := by
        rw [LinearBP.PathFrom.length_append, LinearBP.PathFrom.length_step,
          LinearBP.PathFrom.length_nil]
      have hp1_bits : p1.answers.map Prod.snd = p.answers.map Prod.snd ++ [b] := by
        rw [LinearBP.PathFrom.answers_append, LinearBP.PathFrom.answers_step,
          LinearBP.PathFrom.answers_nil]
        simp
      obtain ⟨v, p', hp'len, hp'bits⟩ := ih w p1 (by simp only [List.length_cons] at hlen; omega)
      refine ⟨v, p', by simp only [List.length_cons]; omega, ?_⟩
      rw [hp1_bits, List.append_assoc] at hp'bits; simpa using hp'bits

private theorem size_ge_of_complete_binary_tree {n : ℕ} {Out : Type} (P : LinearBP n Out) (k : ℕ)
    (hnoSink : ∀ (v : Fin P.size) (p : P.PathFrom P.source v),
      p.length < k → ∀ val, P.step v ≠ .sink val)
    (hnoCollide : ∀ (v : Fin P.size) (p1 p2 : P.PathFrom P.source v),
      p1.length < k → p2.length < k → p1.answers.map Prod.snd = p2.answers.map Prod.snd) :
    2 ^ k - 1 ≤ P.size := by
  let BitsLt := Σ j : Fin k, Fin j.1 → ZMod 2
  have hex : ∀ x : BitsLt, ∃ (v : Fin P.size) (p : P.PathFrom P.source v),
      p.length = x.1.1 ∧ p.answers.map Prod.snd = List.ofFn x.2 := fun ⟨j, f⟩ => by
    simpa using exists_path_with_bits hnoSink (List.ofFn f) (by simp [j.2])
  let Φ : BitsLt → Fin P.size := fun x => (hex x).choose
  have hΦ_inj : Function.Injective Φ := fun ⟨j1, f1⟩ ⟨j2, f2⟩ heq => by
    dsimp only [Φ] at heq
    obtain ⟨p1, hlen1, hbits1⟩ := (hex ⟨j1, f1⟩).choose_spec
    obtain ⟨p2, hlen2, hbits2⟩ := (hex ⟨j2, f2⟩).choose_spec
    have hbits : p1.answers.map Prod.snd = p2.answers.map Prod.snd := by
      generalize (hex ⟨j1, f1⟩).choose = v1 at p1 heq
      generalize (hex ⟨j2, f2⟩).choose = v2 at p2 heq
      subst heq; exact hnoCollide v1 p1 p2 (by omega) (by omega)
    rw [hbits1, hbits2] at hbits
    have hj : j1 = j2 := Fin.ext (by simpa using congrArg List.length hbits)
    subst hj; have hf : f1 = f2 := List.ofFn_injective hbits; subst hf; rfl
  have hsum : ∀ m : ℕ, (∑ j : Fin m, 2 ^ j.1) = 2 ^ m - 1 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih]
      have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide); omega
  have hcard_le : Fintype.card BitsLt ≤ P.size := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective Φ hΦ_inj
  have hcard_eq : Fintype.card BitsLt = 2 ^ k - 1 := by
    simp only [BitsLt, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact hsum k
  omega

private theorem IsAffineMixed.contradiction_of_shift_eq {n d : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsAffineMixed d f)
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (hdim : d ≤ Module.finrank (ZMod 2) V)
    (a1 a2 : Fin n → ZMod 2) (hnot : a1 + a2 ∉ V)
    (heq : ∀ z ∈ V, f (z + a1) = f (z + a2)) : False := by
  let S := AffineSubspace.mk' a1 V
  obtain ⟨x, hxS, hfx⟩ := hf S ⟨a1, AffineSubspace.self_mem_mk' a1 V⟩
    (by rw [affineDim_eq_finrank, AffineSubspace.direction_mk']; exact hdim) (a1 + a2)
    (by rw [AffineSubspace.direction_mk']; exact hnot)
  have hz : x + a1 ∈ V := fin_zmod2_vsub_eq_add x a1 ▸ AffineSubspace.mem_mk'.mp hxS
  have hx1 : x + a1 + a1 = x := by ext i; exact zmod2_add_cancel_right (x i) (a1 i)
  have hx2 : x + a1 + a2 = x + (a1 + a2) := by ext i; simp [add_assoc]
  exact hfx (calc f x = f (x + a1 + a1) := congrArg f hx1.symm
    _ = f (x + a1 + a2) := heq (x + a1) hz
    _ = f (x + (a1 + a2)) := congrArg f hx2)

private theorem IsAffineMixed.not_const_of_dim_ge_succ {n d : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsAffineMixed d f)
    {b : Fin n → ZMod 2} {V : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hdim : d + 1 ≤ Module.finrank (ZMod 2) V) :
    ∃ x ∈ V, ∃ y ∈ V, f (x + b) ≠ f (y + b) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨c, hcV, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show V ≠ ⊥ from fun hbot => by rw [hbot, finrank_bot] at hdim; omega)
  let spanC : Submodule (ZMod 2) V := Submodule.span (ZMod 2) {⟨c, hcV⟩}
  obtain ⟨Wsub, hWsub⟩ := Submodule.exists_isCompl spanC
  let V' : Submodule (ZMod 2) (Fin n → ZMod 2) := Wsub.map V.subtype
  have hV'_le : V' ≤ V := fun _ ⟨w, _, hw⟩ => hw ▸ w.2
  have hc_not_V' : c ∉ V' := fun ⟨w, hw, hw_eq⟩ => hc0 (by
    have hw0 : w = 0 := by
      have : w ∈ spanC ⊓ Wsub := ⟨Submodule.subset_span (Subtype.ext hw_eq), hw⟩
      rwa [hWsub.inf_eq_bot] at this
    rw [← hw_eq, hw0]; rfl)
  have hfin_V' : Module.finrank (ZMod 2) V' = Module.finrank (ZMod 2) V - 1 := by
    have h1 : Module.finrank (ZMod 2) V' = Module.finrank (ZMod 2) Wsub :=
      finrank_map_subtype V Wsub
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq spanC Wsub
    have h3 : Module.finrank (ZMod 2) spanC = 1 :=
      finrank_span_singleton fun h0 => hc0 (congrArg Subtype.val h0)
    rw [hWsub.sup_eq_top, hWsub.inf_eq_bot, finrank_top, finrank_bot, add_zero, h3] at h2; omega
  by_contra hconst; push Not at hconst
  have hb_eq : b + (b + c) = c := by
    ext i; rw [Pi.add_apply, Pi.add_apply, ← add_assoc, zmod2_add_self, zero_add]
  exact hf.contradiction_of_shift_eq V' (by omega) b (b + c) (hb_eq.symm ▸ hc_not_V') fun z hz => by
    have hzc : z + (b + c) = (z + c) + b := by ext i; dsimp only [Pi.add_apply]; ring
    rw [hzc]; exact hconst z (hV'_le hz) (z + c) (V.add_mem (hV'_le hz) hcV)

private theorem no_distinct_querySpace_collision {n d : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsAffineMixed d f)
    {P : BoolLinearBP n} (hw : P.IsWeaklyReadOnce) (hes : P.IsEffectivelyStronglyReadOnce)
    (hc : P.Computes f) {v : Fin P.size} (p1 : P.PathFrom P.source v)
    (hlen : p1.length < n - d) {ℓ : LinearForm n}
    (hℓ_pre : ℓ ∈ P.Pre v) (hℓ_not : ℓ ∉ p1.querySpace) : False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hli' := linearIndependent_cons ℓ p1.queries (hw.path_queries_linearIndependent p1) hℓ_not
  have hspan_le : Submodule.span (ZMod 2) { q | q ∈ ℓ :: p1.queries } ≤ P.Pre v :=
    Submodule.span_le.mpr fun _ hq => by
      simp only [Set.mem_ofPred_eq, List.mem_cons] at hq
      exact hq.elim (· ▸ hℓ_pre) fun hm => p1.querySpace_le_pre (Submodule.subset_span hm)
  have hdisj : Submodule.span (ZMod 2) { q | q ∈ ℓ :: p1.queries } ⊓ P.PostEff v = ⊥ :=
    le_antisymm ((inf_le_inf_right (P.PostEff v) hspan_le).trans (hes v).le) bot_le
  let makeAns (bit : ZMod 2) : Fin (ℓ :: p1.queries).length → ZMod 2 := fun i =>
    if h0 : i.1 = 0 then bit
    else (p1.answers[i.1 - 1]'(by
      have hi := i.2; simp [LinearBP.PathFrom.queries_length] at hi
      rw [LinearBP.PathFrom.answers_length]; omega)).2
  obtain ⟨a1, ha1_q, ha1_post⟩ :=
    exists_vec_of_linearIndependent_disjoint (ℓ :: p1.queries) hli' (makeAns 0) (P.PostEff v) hdisj
  obtain ⟨a2, ha2_q, ha2_post⟩ :=
    exists_vec_of_linearIndependent_disjoint (ℓ :: p1.queries) hli' (makeAns 1) (P.PostEff v) hdisj
  have ha_aff : ∀ (a : Fin n → ZMod 2) (bit : ZMod 2),
      (∀ i : Fin (ℓ :: p1.queries).length, (ℓ :: p1.queries).get i a = makeAns bit i) →
      a ∈ p1.affineSet := fun a bit hq qa hqa => by
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hqa
    have hidx_len : idx.1 < p1.queries.length := by
      rw [p1.queries_length, ← p1.answers_length]; exact idx.2
    have hidx_succ : idx.1 + 1 < (ℓ :: p1.queries).length := by
      rw [List.length_cons, p1.queries_length, ← p1.answers_length]
      exact Nat.add_lt_add_right idx.2 1
    have h := hq ⟨idx.1 + 1, hidx_succ⟩
    simp only [List.get_eq_getElem, List.getElem_cons_succ, makeAns, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel] at h
    rw [p1.queries_getElem idx.1 hidx_len] at h; have hget : p1.answers[idx.1]'idx.2 = qa := hidx
    simpa [hget] using h
  have ha1_aff := ha_aff a1 0 ha1_q; have ha2_aff := ha_aff a2 1 ha2_q
  have hℓa12 : ℓ (a1 + a2) = 1 := by
    have h1 : ℓ a1 = 0 := ha1_q ⟨0, by simp⟩; have h2 : ℓ a2 = 1 := ha2_q ⟨0, by simp⟩
    rw [map_add, h1, h2, zero_add]
  let V' : Submodule (ZMod 2) (Fin n → ZMod 2) := p1.direction ⊓ LinearMap.ker ℓ
  have ha12_dir : a1 + a2 ∈ p1.direction := fun q hq => by
    rw [← p1.answers_map_fst, List.mem_map] at hq
    obtain ⟨⟨_, _⟩, hqb, rfl⟩ := hq; rw [map_add, ha1_aff _ hqb, ha2_aff _ hqb, zmod2_add_self]
  have hfin_V' : Module.finrank (ZMod 2) V' = Module.finrank (ZMod 2) p1.direction - 1 := by
    let φ : p1.direction →ₗ[ZMod 2] ZMod 2 := ℓ.domRestrict p1.direction
    have hker : (LinearMap.ker φ).map p1.direction.subtype = V' := by
      ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, V',
        Submodule.mem_inf, φ, LinearMap.domRestrict_apply]
      exact ⟨fun ⟨⟨_, hy⟩, hy0, h⟩ => h ▸ ⟨hy, hy0⟩, fun ⟨h1, h2⟩ => ⟨⟨x, h1⟩, h2, rfl⟩⟩
    have hrange : LinearMap.range φ = ⊤ := eq_top_iff.mpr fun y _ => by
      rcases zmod2_eq_zero_or_one y with rfl | rfl
      · exact ⟨0, map_zero φ⟩
      · exact ⟨⟨a1 + a2, ha12_dir⟩, hℓa12⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self] at hrk
    have hmap : Module.finrank (ZMod 2) V' = Module.finrank (ZMod 2) (LinearMap.ker φ) := by
      rw [← hker]; exact finrank_map_subtype p1.direction (LinearMap.ker φ)
    omega
  exact hf.contradiction_of_shift_eq V'
    (by rw [hfin_V', hw.path_finrank_direction p1]; omega) a1 a2
    (fun hmem => zmod2_one_ne_zero (hℓa12 ▸ hmem.2)) fun z hz => by
      rw [← hc (z + a1), ← hc (z + a2), LinearBP.eval_eq_evalAt, LinearBP.eval_eq_evalAt,
        p1.evalAt_eq_of_mem_affineSet (p1.affineSet_eq_direction_add ha1_aff ▸ ⟨z, hz.1, rfl⟩),
        p1.evalAt_eq_of_mem_affineSet (p1.affineSet_eq_direction_add ha2_aff ▸ ⟨z, hz.1, rfl⟩)]
      exact P.evalAt_eq_of_effPost_vanish (fun q hq => by rw [ha1_post q hq, ha2_post q hq]) z

/-- **Theorem 11 (Effective version)**: any weakly read-once and effectively strongly read-once
linear branching program computing a `d`-affine mixed Boolean function has size at least
`2^(n - d) - 1`. -/
theorem effStronglyReadOnce_size_ge_of_isAffineMixed {n d : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsAffineMixed d f)
    (P : BoolLinearBP n) (hw : P.IsWeaklyReadOnce)
    (hes : P.IsEffectivelyStronglyReadOnce) (hc : P.Computes f) :
    2 ^ (n - d) - 1 ≤ P.size := by
  by_cases hnd : n ≤ d
  · simp [Nat.sub_eq_zero_of_le hnd]
  · push Not at hnd
    apply size_ge_of_complete_binary_tree P (n - d)
    · intro v p hlen val hsink
      obtain ⟨b, _, haff⟩ := P.exists_effCanonicalRep hw hes p
      obtain ⟨x, hx, y, hy, hne⟩ := hf.not_const_of_dim_ge_succ
        (by rw [hw.path_finrank_direction p]; omega)
      have hev : ∀ u ∈ p.direction, f (u + b) = val := fun u hu => by
        rw [← hc, LinearBP.eval_eq_evalAt, p.evalAt_eq_of_mem_affineSet (haff ▸ ⟨u, hu, rfl⟩),
          P.evalAt_sink hsink]
      exact hne ((hev x hx).trans (hev y hy).symm)
    · intro v p1 p2 hlen1 hlen2; by_contra hbits_ne
      by_cases hqs : p1.querySpace = p2.querySpace
      · obtain ⟨a, ⟨_, ha_post⟩, haff1⟩ := P.exists_effCanonicalRep hw hes p1
        obtain ⟨b, ⟨hb_aff, hb_post⟩, haff2⟩ := P.exists_effCanonicalRep hw hes p2
        have hdir_eq : p1.direction = p2.direction := by
          ext x
          have hmem : ∀ (p : P.PathFrom P.source v),
              x ∈ p.direction ↔ ∀ q ∈ p.querySpace, q x = 0 := fun p =>
            ⟨fun hx q hq => Submodule.span_induction (fun q' hq' => hx q' hq') (by simp)
              (fun _ _ _ _ ih1 ih2 => by simp [ih1, ih2]) (fun _ _ _ ih1 => by simp [ih1]) hq,
              fun h q hq => h q (Submodule.subset_span hq)⟩
          rw [hmem p1, hmem p2, hqs]
        have hab_not : a + b ∉ p1.direction := fun hmem => hbits_ne (p1.bits_eq_of_mem_inter p2
          (haff1 ▸ ⟨a + b, hmem, by
            ext i; rw [Pi.add_apply, Pi.add_apply, add_comm (a i) (b i), zmod2_add_cancel_right]⟩)
          hb_aff)
        exact hf.contradiction_of_shift_eq p1.direction
          (by rw [hw.path_finrank_direction p1]; omega) a b hab_not fun z hz => by
            rw [← hc (z + a), ← hc (z + b), LinearBP.eval_eq_evalAt, LinearBP.eval_eq_evalAt,
              p1.evalAt_eq_of_mem_affineSet (haff1 ▸ ⟨z, hz, rfl⟩),
              p2.evalAt_eq_of_mem_affineSet (haff2 ▸ ⟨z, hdir_eq ▸ hz, rfl⟩)]
            exact P.evalAt_eq_of_effPost_vanish (fun q hq => by rw [ha_post q hq, hb_post q hq]) z
      · have hnot_le : ¬ (p2.querySpace ≤ p1.querySpace) ∨ ¬ (p1.querySpace ≤ p2.querySpace) := by
          by_contra hboth; push Not at hboth; exact hqs (le_antisymm hboth.2 hboth.1)
        rcases hnot_le with h21 | h12
        · obtain ⟨ℓ, hℓ2, hℓ1⟩ := IsConcreteLE.not_le_iff_exists.mp h21
          exact no_distinct_querySpace_collision hf hw hes hc p1 hlen1
            (p2.querySpace_le_pre hℓ2) hℓ1
        · obtain ⟨ℓ, hℓ1, hℓ2⟩ := IsConcreteLE.not_le_iff_exists.mp h12
          exact no_distinct_querySpace_collision hf hw hes hc p2 hlen2
            (p1.querySpace_le_pre hℓ1) hℓ2

/-- **Theorem 11**: Any strongly read-once linear branching program computing a `d`-affine mixed
Boolean function has size at least `2^(n - d) - 1`. -/
theorem stronglyReadOnce_size_ge_of_isAffineMixed {n d : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsAffineMixed d f)
    (P : BoolLinearBP n) (hs : P.IsStronglyReadOnce) (hc : P.Computes f) :
    2 ^ (n - d) - 1 ≤ P.size := by
  classical
  have hs' := LinearBP.elimZeroQueries_isStronglyReadOnce hs
  exact effStronglyReadOnce_size_ge_of_isAffineMixed hf P.elimZeroQueries
    (hs'.isWeaklyReadOnce P.elimZeroQueries_hasNonzeroQueries)
    hs'.isEffectivelyStronglyReadOnce (fun x => (P.elimZeroQueries_eval x).trans (hc x))

/-- **Theorem 11** (numbered alias for `stronglyReadOnce_size_ge_of_isAffineMixed`). -/
theorem theorem_11 {n d : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsAffineMixed d f)
    (P : BoolLinearBP n) (hs : P.IsStronglyReadOnce) (hc : P.Computes f) :
    2 ^ (n - d) - 1 ≤ P.size :=
  stronglyReadOnce_size_ge_of_isAffineMixed hf P hs hc

private def pathToPartial {n : ℕ} {Out : Type} {P : LinearBP n Out}
    [DecidableEq (LinearForm n)] {u v : Fin P.size} :
    P.PathFrom u v → PartialAssignment n
  | .nil _ => fun _ => none
  | .step q _ _ b _ _ rest => fun i =>
    if q = LinearMap.proj i then some b else pathToPartial rest i

private theorem pathToPartial_spec {n : ℕ} {Out : Type} {P : LinearBP n Out}
    [DecidableEq (LinearForm n)] (hstd : P.IsStandardCoord) {u v : Fin P.size}
    (p : P.PathFrom u v) (hnodup : p.queries.Nodup) :
    (∀ i, i ∈ (pathToPartial p).dom ↔ LinearMap.proj i ∈ p.queries) ∧
    (pathToPartial p).dom.card = p.length ∧
    (∀ x, x ∈ p.affineSet ↔ (pathToPartial p).Consistent x) := by
  have hproj_inj : ∀ {i j : Fin n},
      (LinearMap.proj (R := ZMod 2) i : LinearForm n) = LinearMap.proj j → i = j := by
    intro i j hij; by_contra hne
    have h1 : (LinearMap.proj (R := ZMod 2) i) (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) = 1 :=
      by simp
    rw [hij] at h1
    have h0 : (LinearMap.proj (R := ZMod 2) j) (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) = 0 :=
      by simp [hne]
    rw [h0] at h1; exact zmod2_one_ne_zero h1.symm
  induction p with
  | nil _ =>
    exact ⟨fun _ => by simp [pathToPartial],
      by rw [show (pathToPartial (LinearBP.PathFrom.nil (P := P) _)).dom = ∅ from by
        ext i; simp [pathToPartial, PartialAssignment.mem_dom]]; simp,
      fun _ => by simp [pathToPartial, PartialAssignment.consistent_iff]⟩
  | step q c0 c1 b hs hw rest ih =>
    obtain ⟨j, rfl⟩ := hstd _ q c0 c1 hs
    obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp hnodup
    obtain ⟨hdom_r, hcard_r, hcons_r⟩ := ih hnd
    have hdom : (pathToPartial (LinearBP.PathFrom.step (LinearMap.proj j) c0 c1 b hs hw rest)).dom =
        insert j (pathToPartial rest).dom := by
      ext i
      rw [PartialAssignment.mem_dom, Finset.mem_insert]
      change (if (LinearMap.proj (R := ZMod 2) j : LinearForm n) = LinearMap.proj i
        then some b else pathToPartial rest i).isSome = true ↔
        i = j ∨ i ∈ (pathToPartial rest).dom
      rw [PartialAssignment.mem_dom]
      by_cases hji : (LinearMap.proj (R := ZMod 2) j : LinearForm n) = LinearMap.proj i
      · simp [hji, (hproj_inj hji).symm]
      · have hij : i ≠ j := fun h => hji (by rw [h])
        simp [hji, hij]
    have hj_not : j ∉ (pathToPartial rest).dom := fun h => hnot ((hdom_r j).mp h)
    refine ⟨fun i => ?_,
      by rw [hdom, Finset.card_insert_of_notMem hj_not, hcard_r, LinearBP.PathFrom.length_step],
      fun x => ⟨fun hx i a ha => ?_, fun hx qa hqa => ?_⟩⟩
    · rw [hdom, Finset.mem_insert, hdom_r, LinearBP.PathFrom.queries_step, List.mem_cons]
      exact ⟨fun h => h.elim (fun h => Or.inl (by rw [h])) Or.inr,
        fun h => h.elim (fun h => Or.inl (hproj_inj h)) Or.inr⟩
    · simp only [pathToPartial] at ha
      by_cases hji : (LinearMap.proj (R := ZMod 2) j : LinearForm n) = LinearMap.proj i
      · simp only [hji, ↓reduceIte, Option.some.injEq] at ha
        rw [← ha, ← hproj_inj hji]; exact hx (LinearMap.proj j, b) (List.Mem.head _)
      · simp only [hji, ↓reduceIte] at ha
        exact (hcons_r x).mp (fun qa hqa => hx qa (List.Mem.tail _ hqa)) i a ha
    · simp only [LinearBP.PathFrom.answers_step, List.mem_cons] at hqa
      rcases hqa with rfl | hmem
      · exact hx j b (by simp [pathToPartial])
      · exact (hcons_r x).mpr (fun i a ha => hx i a (by
          have hne : (LinearMap.proj (R := ZMod 2) j : LinearForm n) ≠ LinearMap.proj i :=
            fun h => hj_not (hproj_inj h ▸ by simp [ha])
          simp [pathToPartial, hne, ha])) qa hmem

private theorem exists_disagree_of_extend {n d : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsMixed d f) (σ : PartialAssignment n) (hcard : σ.dom.card < n - d)
    (i0 : Fin n) (hi0 : i0 ∉ σ.dom) :
    ∃ x0 x1 : Fin n → ZMod 2,
      σ.Consistent x0 ∧ σ.Consistent x1 ∧
      (∀ i, i ≠ i0 → i ∉ σ.dom → x0 i = x1 i) ∧ f x0 ≠ f x1 := by
  let τ0 : PartialAssignment n := fun i => if i = i0 then some 0 else σ i
  let τ1 : PartialAssignment n := fun i => if i = i0 then some 1 else σ i
  have hdom0 : τ0.dom = insert i0 σ.dom := by
    ext i; simp only [PartialAssignment.mem_dom, Finset.mem_insert, τ0]
    by_cases h : i = i0 <;> simp [h]
  have hdom1 : τ1.dom = insert i0 σ.dom := by
    ext i; simp only [PartialAssignment.mem_dom, Finset.mem_insert, τ1]
    by_cases h : i = i0 <;> simp [h]
  obtain ⟨z, hz⟩ : ∃ z, restrictBy f τ0 z ≠ restrictBy f τ1 z := by
    by_contra hall; push Not at hall
    exact hf (insert i0 σ.dom) (by rw [Finset.card_insert_of_notMem hi0]; omega) τ0 τ1 hdom0 hdom1
      (fun h => by have := congrFun h i0; simp [τ0, τ1] at this) (funext hall)
  refine ⟨fun i => (τ0 i).getD (z i), fun i => (τ1 i).getD (z i),
    fun i b hb => by
      simp [τ0, show i ≠ i0 from fun h => hi0 (h ▸ by simp [hb]), hb],
    fun i b hb => by
      simp [τ1, show i ≠ i0 from fun h => hi0 (h ▸ by simp [hb]), hb],
    fun i hnei hni => by
      have hnone : σ i = none :=
        Option.not_isSome_iff_eq_none.mp (by simpa using hni)
      simp [τ0, τ1, hnei, hnone], hz⟩

/-- **Theorem 8 (Folklore)**: Any standard read-once branching program computing a `d`-mixed
Boolean function has size at least `2^(n - d) - 1`. -/
theorem readOnceBP_size_ge_of_isMixed {n d : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsMixed d f)
    (P : BoolLinearBP n) (hro : P.IsStandardReadOnceBP) (hc : P.Computes f) :
    2 ^ (n - d) - 1 ≤ P.size := by
  classical
  by_cases hnd : n ≤ d
  · simp [Nat.sub_eq_zero_of_le hnd]
  · push Not at hnd
    have hsro : P.IsStronglyReadOnce := hro.isStronglyReadOnce
    have heval_pre : ∀ (v : Fin P.size) (x y : Fin n → ZMod 2),
        (∀ i : Fin n, LinearMap.proj i ∉ P.Pre v → x i = y i) →
        P.evalAt v x = P.evalAt v y := fun v x y hxy => by
      have hpost : ∀ q ∈ P.PostEff v, q x = q y := fun q hq => by
        have hq_post : q ∈ P.Post v := Submodule.span_mono
          (by rintro _ ⟨w, c0, c1, hr, hs, _⟩; exact ⟨w, c0, c1, hr, hs⟩) hq
        rw [← zmod2_add_eq_zero_iff, ← map_add, linearForm_eq_sum_proj q]
        simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
          smul_eq_mul, Pi.add_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hpre : LinearMap.proj i ∈ P.Pre v
        · have hqi0 : q (Pi.single i 1) = 0 := by
            by_contra hqi
            obtain ⟨q', ⟨w, c0, c1, hr, hsw⟩, hq'⟩ := span_coord_nonzero hq_post hqi
            obtain ⟨j, rfl⟩ := hro.1 w q' c0 c1 hsw
            have hji : j = i := by
              by_contra hne; exact hq' (Pi.single_eq_of_ne (M := fun _ : Fin n => ZMod 2) hne 1)
            subst j
            have h0 : (LinearMap.proj (R := ZMod 2) i : LinearForm n) = 0 := by
              have : LinearMap.proj i ∈ P.Pre v ⊓ P.Post v :=
                ⟨hpre, Submodule.subset_span ⟨w, c0, c1, hr, hsw⟩⟩
              rwa [hsro v] at this
            have h1 : (LinearMap.proj (R := ZMod 2) i)
                (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) = 1 := by simp
            rw [h0, LinearMap.zero_apply] at h1; exact zmod2_one_ne_zero h1.symm
          simp [hqi0]
        · rw [hxy i hpre, zmod2_add_self, mul_zero]
      simpa using P.evalAt_eq_of_effPost_vanish hpost 0
    apply size_ge_of_complete_binary_tree P (n - d)
    · intro v p hlen val hsink
      obtain ⟨_, hcard, hcons⟩ := pathToPartial_spec hro.1 p (hro.2 v p)
      obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, i0 ∉ (pathToPartial p).dom := by
        by_contra hall; push Not at hall
        have := Finset.eq_univ_iff_forall.mpr hall
        rw [this, Finset.card_univ, Fintype.card_fin] at hcard; omega
      obtain ⟨x0, x1, hc0, hc1, _, hne⟩ := exists_disagree_of_extend hf _ (by omega) i0 hi0
      have hev : ∀ x, (pathToPartial p).Consistent x → f x = val := fun x hx => by
        rw [← hc, LinearBP.eval_eq_evalAt, p.evalAt_eq_of_mem_affineSet ((hcons x).mpr hx),
          P.evalAt_sink hsink]
      exact hne ((hev x0 hc0).trans (hev x1 hc1).symm)
    · intro v p1 p2 hlen1 hlen2; by_contra hbits_ne
      obtain ⟨hdom1, hcard1, hcons1⟩ := pathToPartial_spec hro.1 p1 (hro.2 v p1)
      obtain ⟨hdom2, hcard2, hcons2⟩ := pathToPartial_spec hro.1 p2 (hro.2 v p2)
      set σ1 := pathToPartial p1; set σ2 := pathToPartial p2
      by_cases hdom : σ1.dom = σ2.dom
      · have hne : σ1 ≠ σ2 := fun heq => by
          let x : Fin n → ZMod 2 := fun i => (σ1 i).getD 0
          exact hbits_ne (p1.bits_eq_of_mem_inter p2
            ((hcons1 x).mpr fun _ _ hb => by simp [x, hb])
            ((hcons2 x).mpr fun _ _ hb => by simp [x, heq, hb]))
        obtain ⟨z, hz⟩ : ∃ z, restrictBy f σ1 z ≠ restrictBy f σ2 z := by
          by_contra hall; push Not at hall
          exact hf σ1.dom (by omega) σ1 σ2 rfl hdom.symm hne (funext hall)
        let x1 : Fin n → ZMod 2 := fun i => (σ1 i).getD (z i)
        let x2 : Fin n → ZMod 2 := fun i => (σ2 i).getD (z i)
        apply hz; rw [restrictBy_apply, restrictBy_apply]; change f x1 = f x2
        rw [← hc x1, ← hc x2, LinearBP.eval_eq_evalAt, LinearBP.eval_eq_evalAt,
          p1.evalAt_eq_of_mem_affineSet ((hcons1 x1).mpr fun _ _ hb => by simp [x1, hb]),
          p2.evalAt_eq_of_mem_affineSet ((hcons2 x2).mpr fun _ _ hb => by simp [x2, hb])]
        refine heval_pre v x1 x2 fun i hi => ?_
        have hni1 : i ∉ σ1.dom := fun h => hi (Submodule.subset_span ⟨p1, (hdom1 i).mp h⟩)
        have hn1 : σ1 i = none :=
          Option.not_isSome_iff_eq_none.mp (by simpa using hni1)
        have hn2 : σ2 i = none := Option.not_isSome_iff_eq_none.mp
          (by simpa using (hdom ▸ hni1 : i ∉ σ2.dom))
        simp [x1, x2, hn1, hn2]
      · have hstep : ∀ (pA : P.PathFrom P.source v), pA.length < n - d →
            ∀ i0, i0 ∉ (pathToPartial pA).dom → LinearMap.proj i0 ∈ P.Pre v → False :=
          fun pA hlenA i0 hi0 hi0_pre => by
            obtain ⟨hdomA, hcardA, hconsA⟩ := pathToPartial_spec hro.1 pA (hro.2 v pA)
            obtain ⟨x0, x1, hc0, hc1, hagr, hne⟩ :=
              exists_disagree_of_extend hf _ (by omega) i0 hi0
            apply hne
            rw [← hc x0, ← hc x1, LinearBP.eval_eq_evalAt, LinearBP.eval_eq_evalAt,
              pA.evalAt_eq_of_mem_affineSet ((hconsA x0).mpr hc0),
              pA.evalAt_eq_of_mem_affineSet ((hconsA x1).mpr hc1)]
            exact heval_pre v x0 x1 fun i hi =>
              hagr i (fun h => hi (h ▸ hi0_pre))
                (fun h => hi (Submodule.subset_span ⟨pA, (hdomA i).mp h⟩))
        have hnot_sub : ¬ (σ2.dom ⊆ σ1.dom) ∨ ¬ (σ1.dom ⊆ σ2.dom) := by
          by_contra hboth; push Not at hboth; exact hdom (Finset.Subset.antisymm hboth.2 hboth.1)
        rcases hnot_sub with h21 | h12
        · obtain ⟨i0, hi2, hi1⟩ := Finset.not_subset.mp h21
          exact hstep p1 hlen1 i0 hi1 (Submodule.subset_span ⟨p2, (hdom2 i0).mp hi2⟩)
        · obtain ⟨i0, hi1, hi2⟩ := Finset.not_subset.mp h12
          exact hstep p2 hlen2 i0 hi2 (Submodule.subset_span ⟨p1, (hdom1 i0).mp hi1⟩)

/-- **Theorem 8** (numbered alias for `readOnceBP_size_ge_of_isMixed`). -/
theorem theorem_8 {n d : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsMixed d f)
    (P : BoolLinearBP n) (hro : P.IsStandardReadOnceBP) (hc : P.Computes f) :
    2 ^ (n - d) - 1 ≤ P.size :=
  readOnceBP_size_ge_of_isMixed hf P hro hc

/-! ### Section 7: Non-Vacuity Witnesses -/

/-- Non-vacuity witness: `f(x₀, x₁) = x₀ · x₁` on `𝔽₂²` is `1`-affine mixed. -/
theorem isAffineMixed_and2 :
    IsAffineMixed 1 (fun x : Fin 2 → ZMod 2 => x 0 * x 1) := by
  intro S ⟨b, hb⟩ hdim c hc
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show S.direction ≠ ⊥ from fun h => by
      have : 1 ≤ Module.finrank (ZMod 2) S.direction := hdim; rw [h, finrank_bot] at this; omega)
  have hcheck : ∀ b0 b1 v0 v1 c0 c1 : ZMod 2,
      (v0 ≠ 0 ∨ v1 ≠ 0) → (c0 ≠ 0 ∨ c1 ≠ 0) → (v0 ≠ c0 ∨ v1 ≠ c1) →
      b0 * b1 ≠ (b0 + c0) * (b1 + c1) ∨
      (v0 + b0) * (v1 + b1) ≠ (v0 + b0 + c0) * (v1 + b1 + c1) := by decide
  have hne2 : ∀ {x y : Fin 2 → ZMod 2}, x ≠ y → x 0 ≠ y 0 ∨ x 1 ≠ y 1 := fun h => by
    by_contra h0; push Not at h0; exact h (by ext i; fin_cases i <;> [exact h0.1; exact h0.2])
  rcases hcheck (b 0) (b 1) (v 0) (v 1) (c 0) (c 1) (hne2 hv0)
      (hne2 fun h : c = 0 => hc (h ▸ S.direction.zero_mem))
      (hne2 fun h : v = c => hc (h ▸ hv)) with h1 | h2
  · exact ⟨b, hb, h1⟩
  · exact ⟨v + b, by simpa using AffineSubspace.vadd_mem_of_mem_direction hv hb, h2⟩

/-- Non-vacuity witness: `f(x₀, x₁) = x₀ · x₁` on `𝔽₂²` is `1`-mixed. -/
theorem isMixed_and2 : IsMixed 1 (fun x : Fin 2 → ZMod 2 => x 0 * x 1) :=
  isAffineMixed_and2.isMixed

/-- Non-vacuity witness: there exists a 4-node standard (hence strongly and weakly) read-once
linear branching program computing `x₀ · x₁` on `𝔽₂²`. -/
theorem exists_stronglyReadOnce_and2 :
    ∃ P : BoolLinearBP 2,
      P.IsStandardReadOnceBP ∧ P.IsStronglyReadOnce ∧ P.IsWeaklyReadOnce ∧
      P.Computes (fun x => x 0 * x 1) ∧ P.size = 4 := by
  let P : BoolLinearBP 2 :=
    { size := 4, source := 0
      step := fun v => match v.1 with
        | 0 => .query (LinearMap.proj 0) 2 1 | 1 => .query (LinearMap.proj 1) 2 3
        | 2 => .sink 0 | _ => .sink 1
      rank := fun v => match v.1 with | 0 => 2 | 1 => 1 | _ => 0
      rank_lt_zero := fun v _ _ _ h => by
        fin_cases v <;> first | (obtain ⟨_, rfl, _⟩ := BPStep.query.inj h; decide) | cases h
      rank_lt_one := fun v _ _ _ h => by
        fin_cases v <;> first | (obtain ⟨_, _, rfl⟩ := BPStep.query.inj h; decide) | cases h }
  have hstd : P.IsStandardCoord := fun v _ _ _ h => by
    fin_cases v
    · exact ⟨0, (BPStep.query.inj h).1.symm⟩
    · exact ⟨1, (BPStep.query.inj h).1.symm⟩
    · cases h
    · cases h
  have hne01 : (LinearMap.proj (R := ZMod 2) (0 : Fin 2) : LinearForm 2) ≠
      LinearMap.proj (1 : Fin 2) := fun h => by
    have := congrFun (congrArg DFunLike.coe h) (Pi.single 0 1); simp at this
  have hro_all : ∀ {u v : Fin P.size} (p : P.PathFrom u v),
      p.queries.Nodup ∧ (u ≠ 0 → LinearMap.proj 0 ∉ p.queries) := by
    intro u v p; induction p with
    | nil _ => simp
    | @step u' w' _ _ _ _ b hs hw rest ih =>
      fin_cases u'
      · simp only [P, BPStep.query.injEq] at hs; obtain ⟨rfl, rfl, rfl⟩ := hs
        exact ⟨List.nodup_cons.mpr ⟨ih.2 (by rw [hw]; split_ifs <;> decide), ih.1⟩, (absurd rfl ·)⟩
      · simp only [P, BPStep.query.injEq] at hs; obtain ⟨rfl, rfl, rfl⟩ := hs
        have hrem : rest.queries = [] := by
          cases rest with
          | nil _ => rfl
          | step _ _ _ _ hs2 _ _ =>
            have hw23 : w' = 2 ∨ w' = 3 := by rw [hw]; split_ifs <;> simp
            rcases hw23 with rfl | rfl <;> simp [P] at hs2
        exact ⟨by rw [LinearBP.PathFrom.queries_step, hrem]; simp,
          fun _ => by rw [LinearBP.PathFrom.queries_step, hrem]; simp [hne01]⟩
      · simp [P] at hs
      · simp [P] at hs
  have hbp : P.IsStandardReadOnceBP := ⟨hstd, fun _ p => (hro_all p).1⟩
  have hcomp : P.Computes (fun x => x 0 * x 1) := fun x => by
    rw [LinearBP.eval_eq_evalAt]; dsimp only
    have hs0 : P.step 0 = .query (LinearMap.proj 0) 2 1 := rfl
    have hs1 : P.step 1 = .query (LinearMap.proj 1) 2 3 := rfl
    rcases zmod2_eq_zero_or_one (x 0) with hx0 | hx0 <;>
      rcases zmod2_eq_zero_or_one (x 1) with hx1 | hx1
    · rw [P.evalAt_query_zero hs0 (by simpa using hx0), P.evalAt_sink rfl, hx0, zero_mul]
    · rw [P.evalAt_query_zero hs0 (by simpa using hx0), P.evalAt_sink rfl, hx0, zero_mul]
    · rw [P.evalAt_query_one hs0 (by simp [hx0]),
        P.evalAt_query_zero hs1 (by simpa using hx1), P.evalAt_sink rfl, hx1, mul_zero]
    · rw [P.evalAt_query_one hs0 (by simp [hx0]),
        P.evalAt_query_one hs1 (by simp [hx1]), P.evalAt_sink rfl, hx0, hx1, one_mul]
  exact ⟨P, hbp, hbp.isStronglyReadOnce, hbp.isWeaklyReadOnce, hcomp, rfl⟩

end Papers.lipics_ccc_2022_4
