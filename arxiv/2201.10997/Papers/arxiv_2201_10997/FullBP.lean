module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svyatoslav Gryaznov, Pavel Pudlák, Navid
   Talebanfard, "Linear Branching Programs and Directional Affine Extractors", arXiv:2201.10997v1,
   https://arxiv.org/abs/2201.10997, DOI: https://doi.org/10.4230/LIPIcs.CCC.2022.4. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.RingTheory.Finiteness.Defs
public import Papers.arxiv_2201_10997.LinearBP

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Full Linear Branching Programs and Antichains

This module formalizes full read-once linear branching programs, antichains, and the multipath
completion construction (Lemma 15, `mixedness.tex:485-497`) from Gryaznov, Pudlák, and
Talebanfard, "Linear Branching Programs and Directional Affine Extractors" (`arXiv:2201.10997v1`).

## Main declarations

- `LinearBP.IsFull`, `LinearBP.isFull_iff_forall_path_querySpace_eq`: fullness of a linear BP
  (every path reaching `v` has query space `P.pre v`, equivalently all paths to `v` share the
  same query space).
- `LinearBP.IsAntichain`: vertex antichains in a linear BP.
- `LinearBP.effectivePost`, `LinearBP.IsEffectivelyStronglyReadOnce`: the non-dummy post-query
  subspace (excluding ignored multipath queries whose `0`- and `1`-children coincide), together
  with canonical shift existence and invariance of `evalFrom`.
- `LinearBP.toFull`: simultaneous multipath completion converting any weakly read-once linear BP
  `P` of size `s` into an equivalent full weakly read-once linear BP of size at most
  `s + 2 * n * s` (hence `≤ 3 * n * s` for `n ≥ 1`) with every antichain of size at most `2 * s`,
  preserving `IsEffectivelyStronglyReadOnce` (and hence applicable to every strongly read-once BP).
-/

public section

namespace Papers.arxiv_2201_10997

namespace LinearBP

section FullAndAntichain

variable {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {α V : Type*}

/-- A linear branching program `P` is full if every path from `P.source` to any vertex `v` has
query space equal to `P.pre v`. -/
@[expose]
def IsFull (P : LinearBP E α V) : Prop :=
  ∀ (v : V) (p : P.Path P.source v), p.querySpace = P.pre v

/-- A subset `A` of vertices of `P` is an antichain if no vertex in `A` is a strict descendant
of another vertex in `A`. -/
@[expose]
def IsAntichain (P : LinearBP E α V) (A : Set V) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, ¬ Relation.TransGen (HasEdge P.label) u v

/-- Every reachability witness `Relation.ReflTransGen (HasEdge P.label) u v` is realized by an
explicit path in `P`. -/
theorem nonempty_path_of_reflTransGen {P : LinearBP E α V} {u v : V}
    (h : Relation.ReflTransGen (HasEdge P.label) u v) : Nonempty (P.Path u v) := by
  induction h with
  | refl => exact ⟨.nil u⟩
  | tail _ hedge ih =>
    rcases ih with ⟨p⟩
    rcases hedge with ⟨q, z, o, hl, rfl | rfl⟩
    · exact ⟨p.append (.cons hl 0 rfl (.nil _))⟩
    · exact ⟨p.append (.cons hl 1 (by simp) (.nil _))⟩

/-- Every vertex `v` in `P` admits at least one path from `P.source`. -/
theorem nonempty_path_from_source (P : LinearBP E α V) (v : V) : Nonempty (P.Path P.source v) :=
  nonempty_path_of_reflTransGen (P.reachable v)

/-- If `u` queries `q` and reaches `v` in at least one step, then there is a path from `u` to `v`
containing `q`. -/
theorem exists_path_mem_queries_of_transGen {P : LinearBP E α V} {u v z o : V}
    {q : Module.Dual (ZMod 2) E} (hl : P.label u = .query q z o)
    (h : Relation.TransGen (HasEdge P.label) u v) :
    ∃ p : P.Path u v, q ∈ p.queries := by
  rcases Relation.TransGen.head'_iff.mp h with ⟨w, hw, hrt⟩
  rcases hw with ⟨q', z', o', hl', hmem⟩
  injection hl.symm.trans hl' with hq hz ho
  subst hq; subst hz; subst ho
  obtain ⟨rest⟩ := nonempty_path_of_reflTransGen hrt
  rcases hmem with rfl | rfl
  · exact ⟨.cons hl 0 (by simp) rest, by simp⟩
  · exact ⟨.cons hl 1 (by simp) rest, by simp⟩

/-- Fullness is equivalent to requiring that any two paths from `P.source` to the same vertex `v`
have the same query space. -/
theorem isFull_iff_forall_path_querySpace_eq (P : LinearBP E α V) :
    P.IsFull ↔ ∀ (v : V) (p₁ p₂ : P.Path P.source v), p₁.querySpace = p₂.querySpace := by
  constructor
  · intro hfull v p₁ p₂
    rw [hfull v p₁, hfull v p₂]
  · intro hsame v p
    refine le_antisymm p.querySpace_le_pre ?_
    refine Submodule.span_le.mpr ?_
    rintro q ⟨u, z, o, hl, huv⟩
    obtain ⟨p₁⟩ := P.nonempty_path_from_source u
    obtain ⟨p₂, hq⟩ := exists_path_mem_queries_of_transGen hl huv
    have hmem : q ∈ (p₁.append p₂).querySpace := by
      rw [Path.querySpace_append]
      exact Submodule.mem_sup_right (Submodule.subset_span hq)
    rwa [hsame v (p₁.append p₂) p] at hmem

/-- In a full weakly read-once linear BP, every path from `P.source` to `v` has length equal to
`finrank (P.pre v)`. -/
theorem IsFull.path_length_eq_finrank_pre {P : LinearBP E α V}
    (hw : P.IsWeaklyReadOnce) (hfull : P.IsFull) {v : V} (p : P.Path P.source v) :
    p.length = Module.finrank (ZMod 2) (P.pre v) := by
  rw [← hfull v p, hw.finrank_querySpace p]

/-- In a full linear BP, traversing an outgoing edge from a query node `u` enlarges `P.pre` by
the query at `u`. -/
theorem IsFull.pre_child_eq {P : LinearBP E α V} (hfull : P.IsFull)
    {u v z o : V} {q : Module.Dual (ZMod 2) E} (hl : P.label u = .query q z o)
    (hv : v = z ∨ v = o) :
    P.pre v = P.pre u ⊔ Submodule.span (ZMod 2) {q} := by
  obtain ⟨p⟩ := P.nonempty_path_from_source u
  have hstep : ∃ p' : P.Path u v, p'.queries = [q] := by
    rcases hv with rfl | rfl
    · exact ⟨.cons hl 0 (by simp) (.nil v), by simp⟩
    · exact ⟨.cons hl 1 (by simp) (.nil v), by simp⟩
  rcases hstep with ⟨p', hp'⟩
  have h1 := hfull v (p.append p')
  rw [Path.querySpace_append, hfull u p, Path.querySpace_eq_span, hp'] at h1
  simpa only [List.mem_singleton, Set.ofPred_eq_eq_singleton] using h1.symm

/-- In a full weakly read-once linear BP, each directed edge increases
`finrank (P.pre _)` by exactly `1`. -/
theorem IsFull.finrank_pre_edge {P : LinearBP E α V}
    (hw : P.IsWeaklyReadOnce) (hfull : P.IsFull) {u v : V} (h : HasEdge P.label u v) :
    Module.finrank (ZMod 2) (P.pre v) = Module.finrank (ZMod 2) (P.pre u) + 1 := by
  rcases h with ⟨q, z, o, hl, hv⟩
  obtain ⟨p⟩ := P.nonempty_path_from_source u
  have hstep : ∃ p' : P.Path u v, p'.length = 1 := by
    rcases hv with rfl | rfl
    · exact ⟨.cons hl 0 (by simp) (.nil v), by simp⟩
    · exact ⟨.cons hl 1 (by simp) (.nil v), by simp⟩
  rcases hstep with ⟨p', hp'⟩
  have hlen1 := hfull.path_length_eq_finrank_pre hw p
  have hlen2 := hfull.path_length_eq_finrank_pre hw (p.append p')
  rw [Path.length_append, hp', hlen1] at hlen2
  exact hlen2.symm

/-- In a full weakly read-once linear BP, `finrank (P.pre _)` strictly increases along strict
descendants. -/
theorem IsFull.finrank_pre_lt_of_transGen {P : LinearBP E α V}
    (hw : P.IsWeaklyReadOnce) (hfull : P.IsFull) {u v : V}
    (h : Relation.TransGen (HasEdge P.label) u v) :
    Module.finrank (ZMod 2) (P.pre u) < Module.finrank (ZMod 2) (P.pre v) := by
  induction h with
  | single he =>
    have := hfull.finrank_pre_edge hw he
    omega
  | tail _ he ih =>
    have := hfull.finrank_pre_edge hw he
    omega

end FullAndAntichain

/-! ### Effective post-query space (ignoring dummy multipath nodes) -/

section EffectivePost

variable {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {α V : Type*}

/-- The span of all queries at non-dummy (`z ≠ o`) inner nodes reachable from `v`. Dummy multipath
nodes (`z = o`) ignore their query result and therefore do not affect evaluation from `v`. -/
@[expose]
def effectivePost (P : LinearBP E α V) (v : V) :
    Submodule (ZMod 2) (Module.Dual (ZMod 2) E) :=
  Submodule.span (ZMod 2)
    {q | ∃ u z o, P.label u = .query q z o ∧ z ≠ o ∧
      Relation.ReflTransGen (HasEdge P.label) v u}

/-- A linear branching program `P` is effectively strongly read-once if it is weakly read-once and
`P.pre v ⊓ P.effectivePost v = ⊥` at every vertex `v`. -/
@[expose]
def IsEffectivelyStronglyReadOnce (P : LinearBP E α V) : Prop :=
  P.IsWeaklyReadOnce ∧ ∀ v : V, P.pre v ⊓ P.effectivePost v = ⊥

/-- `effectivePost` is contained in `post`. -/
theorem effectivePost_le_post (P : LinearBP E α V) (v : V) :
    P.effectivePost v ≤ P.post v :=
  Submodule.span_mono fun _ ⟨u, z, o, hl, _, hvu⟩ ↦ ⟨u, z, o, hl, hvu⟩

/-- Every strongly read-once linear BP is effectively strongly read-once. -/
theorem IsStronglyReadOnce.isEffectivelyStronglyReadOnce {P : LinearBP E α V}
    (hP : P.IsStronglyReadOnce) : P.IsEffectivelyStronglyReadOnce :=
  ⟨hP.1, fun v ↦ eq_bot_iff.mpr ((inf_le_inf_left _ (P.effectivePost_le_post v)).trans
    (le_of_eq (hP.2 v)))⟩

/-- `effectivePost` is antitone along directed edges of `P`. -/
theorem effectivePost_anti {P : LinearBP E α V} {u v : V} (h : HasEdge P.label u v) :
    P.effectivePost v ≤ P.effectivePost u :=
  Submodule.span_mono fun _ ⟨w, z, o, hl, hne, hvw⟩ ↦ ⟨w, z, o, hl, hne, .head h hvw⟩

/-- If `b : E` vanishes on `P.effectivePost v`, then shifting an input by `b` leaves evaluation
starting from `v` unchanged. -/
theorem evalFrom_add_of_effectivePost_eq_zero [Finite V] {P : LinearBP E α V} {v : V} {b : E}
    (hb : ∀ q ∈ P.effectivePost v, q b = 0) (y : E) :
    P.evalFrom v (y + b) = P.evalFrom v y := by
  induction v using P.wf_revEdge.induction with
  | h u ih =>
    cases hl : P.label u with
    | sink a => rw [evalFrom_sink _ hl, evalFrom_sink _ hl]
    | query q z o =>
      rw [evalFrom_query _ hl, evalFrom_query _ hl]
      by_cases hzo : z = o
      · subst hzo
        simp only [ite_self]
        exact ih z ⟨q, z, z, hl, Or.inl rfl⟩ fun q' hq' ↦
          hb q' (effectivePost_anti ⟨q, z, z, hl, Or.inl rfl⟩ hq')
      · have hqmem : q ∈ P.effectivePost u :=
          Submodule.subset_span ⟨u, z, o, hl, hzo, .refl⟩
        have hqadd : q (y + b) = q y := by simp [hb q hqmem]
        rw [hqadd]
        split_ifs
        · exact ih z ⟨q, z, o, hl, Or.inl rfl⟩ fun q' hq' ↦
            hb q' (effectivePost_anti ⟨q, z, o, hl, Or.inl rfl⟩ hq')
        · exact ih o ⟨q, z, o, hl, Or.inr rfl⟩ fun q' hq' ↦
            hb q' (effectivePost_anti ⟨q, z, o, hl, Or.inr rfl⟩ hq')

private theorem follows_of_forall_getElem' {P : LinearBP E α V} {u v : V} (p : P.Path u v) {b : E}
    (h : ∀ i : Fin p.queries.length,
      p.queries[i] b = (p.queryAnswers[i.1]'(by simpa using i.isLt)).2) : p.Follows b := by
  intro qa hqa
  rw [List.mem_iff_getElem] at hqa
  rcases hqa with ⟨i, hi, rfl⟩
  have hi' : i < p.queries.length := by simpa using hi
  have hfst : p.queries[i]'hi' = p.queryAnswers[i].1 := by
    have h1 : (p.queryAnswers.map Prod.fst)[i]'(by simpa using hi) = p.queryAnswers[i].1 :=
      List.getElem_map Prod.fst
    rw [← h1]
    congr 1
    exact p.map_fst_queryAnswers.symm
  simpa [hfst] using h ⟨i, hi'⟩

/-- In an effectively strongly read-once linear BP on a finite `ZMod 2`-vector space `E`, every
path `p` ending at `v` admits a shift `b` following `p` and vanishing on `P.effectivePost v`. -/
theorem IsEffectivelyStronglyReadOnce.exists_effectiveCanonicalShift [Finite E]
    {P : LinearBP E α V} (hP : P.IsEffectivelyStronglyReadOnce) {u v : V} (p : P.Path u v) :
    ∃ b : E, p.Follows b ∧ ∀ q ∈ P.effectivePost v, q b = 0 := by
  have hli := hP.1.linearIndependent_queries p
  have hdisj : Disjoint p.querySpace (P.effectivePost v) :=
    disjoint_iff.mpr (le_antisymm ((inf_le_inf_right _ p.querySpace_le_pre).trans
      (le_of_eq (hP.2 v))) bot_le)
  let bs : Fin p.queries.length → ZMod 2 := fun i ↦
    (p.queryAnswers[i.1]'(by simpa using i.isLt)).2
  obtain ⟨b, hb_eq, hb_post⟩ := exists_eval_eq_of_disjoint hli hdisj (bs := bs)
  exact ⟨b, follows_of_forall_getElem' p hb_eq, hb_post⟩

end EffectivePost

/-! ### Linear algebra helper: complementary basis lists -/

section ComplBasis

theorem list_range_eq_mem' {β : Type*} (l : List β) :
    Set.range (fun i : Fin l.length ↦ l[i]) = {x | x ∈ l} := by
  ext x
  simp only [Set.mem_range, Set.mem_ofPred_eq, List.mem_iff_getElem]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨i, hi, hx⟩ ↦ ⟨⟨i, hi⟩, hx⟩⟩

/-- Given subspaces `U ≤ W` of a finite-dimensional `ZMod 2`-vector space `M`, there exists a
linearly independent list `l` of elements of `W` whose span complements `U` inside `W`. -/
theorem exists_compl_basis_list {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [Module.Finite (ZMod 2) M] {U W : Submodule (ZMod 2) M} (hUW : U ≤ W) :
    ∃ l : List M,
      (∀ q ∈ l, q ∈ W) ∧
      U ⊔ Submodule.span (ZMod 2) {q | q ∈ l} = W ∧
      Disjoint U (Submodule.span (ZMod 2) {q | q ∈ l}) ∧
      LinearIndependent (ZMod 2) (fun i : Fin l.length ↦ l[i]) ∧
      l.length + Module.finrank (ZMod 2) U = Module.finrank (ZMod 2) W := by
  classical
  let U' : Submodule (ZMod 2) W := U.comap W.subtype
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (K := ZMod 2) U'
  let C : Submodule (ZMod 2) M := C'.map W.subtype
  have hCW : C ≤ W := Submodule.map_subtype_le W C'
  have hsup : U ⊔ C = W := by
    refine le_antisymm (sup_le hUW hCW) fun x hx ↦ ?_
    have htop : (⟨x, hx⟩ : W) ∈ U' ⊔ C' := by rw [hC'.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp htop with ⟨u, hu, c, hc, huc⟩
    have hxeq : x = (u : M) + (c : M) := by simpa using congrArg Subtype.val huc.symm
    rw [hxeq]
    exact Submodule.add_mem_sup hu ⟨c, hc, rfl⟩
  have hdisj : Disjoint U C := by
    rw [Submodule.disjoint_def]
    rintro x hxU ⟨c, hcC', rfl⟩
    have hinf : c ∈ U' ⊓ C' := ⟨hxU, hcC'⟩
    rw [hC'.inf_eq_bot, Submodule.mem_bot] at hinf
    simpa using congrArg Subtype.val hinf
  let b := Module.finBasis (ZMod 2) C
  let l : List M := List.ofFn fun i : Fin (Module.finrank (ZMod 2) C) ↦ (b i : M)
  have hlen : l.length = Module.finrank (ZMod 2) C := List.length_ofFn
  have hmem_iff : ∀ x, x ∈ l ↔ ∃ i, (b i : M) = x := by
    intro x
    simp [l, List.mem_ofFn]
  have hspan : Submodule.span (ZMod 2) {q | q ∈ l} = C := by
    have hset : {q | q ∈ l} = Set.range (fun i ↦ (b i : M)) := by
      ext x; simp [hmem_iff]
    rw [hset]
    calc
      Submodule.span (ZMod 2) (Set.range (fun i ↦ (b i : M)))
          = Submodule.map C.subtype (Submodule.span (ZMod 2) (Set.range b)) := by
            rw [Submodule.map_span, ← Set.range_comp]; rfl
      _ = Submodule.map C.subtype ⊤ := by rw [b.span_eq]
      _ = C := Submodule.map_subtype_top C
  have hli_b : LinearIndependent (ZMod 2) (fun i ↦ (b i : M)) :=
    b.linearIndependent.map' C.subtype C.ker_subtype
  have hli : LinearIndependent (ZMod 2) (fun i : Fin l.length ↦ l[i]) := by
    let e : Fin l.length ≃ Fin (Module.finrank (ZMod 2) C) := Fin.castOrderIso hlen |>.toEquiv
    have heq : (fun i : Fin l.length ↦ l[i]) = (fun j ↦ (b j : M)) ∘ e := by
      funext i
      exact List.getElem_ofFn ..
    rw [heq]
    exact hli_b.comp e e.injective
  have hdim : l.length + Module.finrank (ZMod 2) U = Module.finrank (ZMod 2) W := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U C
    rw [hsup, hdisj.eq_bot, finrank_bot, add_zero] at hsum
    rw [hlen, add_comm]
    exact hsum.symm
  refine ⟨l, fun q hq ↦ hCW (hspan ▸ Submodule.subset_span hq), ?_, ?_, hli, hdim⟩
  · rwa [hspan]
  · rwa [hspan]

theorem not_mem_sup_prefix_of_disjoint {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {U : Submodule (ZMod 2) M} {l : List M}
    (hdisj : Disjoint U (Submodule.span (ZMod 2) {q | q ∈ l}))
    (hli : LinearIndependent (ZMod 2) (fun i : Fin l.length ↦ l[i]))
    (j : Fin l.length) :
    l[j] ∉ U ⊔ Submodule.span (ZMod 2) {q | ∃ i : Fin l.length, i.1 < j.1 ∧ l[i] = q} := by
  intro hmem
  rcases Submodule.mem_sup.mp hmem with ⟨u, hu, w, hw, heq⟩
  have hw_in : w ∈ Submodule.span (ZMod 2) {q | q ∈ l} :=
    Submodule.span_mono (s := {q | ∃ i : Fin l.length, i.1 < j.1 ∧ l[i] = q})
      (fun _ ⟨i, _, hi⟩ ↦ by subst hi; exact List.getElem_mem i.isLt) hw
  have hu_in : u ∈ Submodule.span (ZMod 2) {q | q ∈ l} := by
    have hsub : u = l[j] - w := eq_sub_of_add_eq heq
    rw [hsub]
    exact Submodule.sub_mem _ (Submodule.subset_span (List.getElem_mem j.isLt)) hw_in
  have hu0 : u = 0 := Submodule.disjoint_def.mp hdisj u hu hu_in
  rw [hu0, zero_add] at heq
  rw [heq] at hw
  have hsub_le : Submodule.span (ZMod 2) {q | ∃ i : Fin l.length, i.1 < j.1 ∧ l[i] = q} ≤
      Submodule.span (ZMod 2) ((fun i : Fin l.length ↦ l[i]) '' {i : Fin l.length | i ≠ j}) :=
    Submodule.span_mono fun _ ⟨i, hij, hi⟩ ↦ ⟨i, Fin.ne_of_lt hij, hi⟩
  exact hli.notMem_span_image (by simp : j ∉ {i : Fin l.length | i ≠ j}) (hsub_le hw)

end ComplBasis

/-! ### Section 5, Lemma 15 (`mixedness.tex:485-497`): Simultaneous multipath completion -/

section ToFull

variable {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Finite E] {α V : Type*}

private theorem rtg_trans_tg {β : Type*} {r : β → β → Prop} {a b c : β}
    (h₁ : Relation.ReflTransGen r a b) (h₂ : Relation.TransGen r b c) :
    Relation.TransGen r a c := by
  induction h₁ using Relation.ReflTransGen.head_induction_on with
  | refl => exact h₂
  | head hab _ ih => exact .head hab ih

/-- The `b`-child of a vertex `u` in `P` (or `u` itself if `u` is a sink). -/
def edgeChild (P : LinearBP E α V) (u : V) (b : ZMod 2) : V :=
  match P.label u with
  | .sink _ => u
  | .query _ z o => if b = 0 then z else o

omit [Finite E] in
private theorem hasEdge_edgeChild {P : LinearBP E α V} {u z o : V} {q : Module.Dual (ZMod 2) E}
    (hl : P.label u = .query q z o) (b : ZMod 2) :
    HasEdge P.label u (edgeChild P u b) := by
  refine ⟨q, z, o, hl, ?_⟩
  by_cases hb : b = 0 <;> simp [edgeChild, hl, hb]

/-- The list of complementary queries placed on the multipath replacing outgoing edge `(u, b)` in
`P.toFull hP`. -/
noncomputable def edgeComplList (P : LinearBP E α V) (_hP : P.IsWeaklyReadOnce)
    (u : V) (b : ZMod 2) : List (Module.Dual (ZMod 2) E) :=
  match hl : P.label u with
  | .sink _ => []
  | .query q z o =>
    let v := if b = 0 then z else o
    have : Finite (Module.Dual (ZMod 2) E) :=
      Finite.of_injective (DFunLike.coe : Module.Dual (ZMod 2) E → (E → ZMod 2))
        DFunLike.coe_injective
    have : Module.Finite (ZMod 2) (Module.Dual (ZMod 2) E) := Module.Finite.of_finite
    have hedge : HasEdge P.label u v :=
      ⟨q, z, o, hl, by by_cases hb : b = 0 <;> simp [v, hb]⟩
    have hle : P.pre u ⊔ Submodule.span (ZMod 2) {q} ≤ P.pre v :=
      sup_le (pre_mono hedge)
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_pre_of_edge hl hedge)))
    (exists_compl_basis_list hle).choose

private theorem edgeComplList_sink {P : LinearBP E α V} {hP : P.IsWeaklyReadOnce}
    {u : V} {a : α} (hl : P.label u = .sink a) (b : ZMod 2) :
    edgeComplList P hP u b = [] := by
  unfold edgeComplList
  split <;> rename_i h
  · rfl
  · rw [hl] at h; cases h

private theorem edgeComplList_sink_elim {P : LinearBP E α V} {hP : P.IsWeaklyReadOnce}
    {u : V} {a : α} (hl : P.label u = .sink a) (b : ZMod 2)
    (j : Fin (edgeComplList P hP u b).length) : False := by
  have hlen : (edgeComplList P hP u b).length = 0 := by rw [edgeComplList_sink hl b]; rfl
  have hlt := j.isLt
  omega

private theorem edgeComplList_spec {P : LinearBP E α V} (hP : P.IsWeaklyReadOnce)
    {u z o : V} {q : Module.Dual (ZMod 2) E} (hl : P.label u = .query q z o) (b : ZMod 2) :
    let l := edgeComplList P hP u b
    let v := edgeChild P u b
    (∀ r ∈ l, r ∈ P.pre v) ∧
    (P.pre u ⊔ Submodule.span (ZMod 2) {q}) ⊔ Submodule.span (ZMod 2) {r | r ∈ l} = P.pre v ∧
    Disjoint (P.pre u ⊔ Submodule.span (ZMod 2) {q}) (Submodule.span (ZMod 2) {r | r ∈ l}) ∧
    LinearIndependent (ZMod 2) (fun i : Fin l.length ↦ l[i]) ∧
    l.length + Module.finrank (ZMod 2) ↥(P.pre u ⊔ Submodule.span (ZMod 2) {q}) =
      Module.finrank (ZMod 2) (P.pre v) := by
  have h1 : ∀ (l : List (Module.Dual (ZMod 2) E)),
      edgeComplList P hP u b = l →
      (∀ r ∈ l, r ∈ P.pre (edgeChild P u b)) ∧
      (P.pre u ⊔ Submodule.span (ZMod 2) {q}) ⊔ Submodule.span (ZMod 2) {r | r ∈ l} =
        P.pre (edgeChild P u b) ∧
      Disjoint (P.pre u ⊔ Submodule.span (ZMod 2) {q}) (Submodule.span (ZMod 2) {r | r ∈ l}) ∧
      LinearIndependent (ZMod 2) (fun i : Fin l.length ↦ l[i]) ∧
      l.length + Module.finrank (ZMod 2) ↥(P.pre u ⊔ Submodule.span (ZMod 2) {q}) =
        Module.finrank (ZMod 2) (P.pre (edgeChild P u b)) := by
    intro l hl_eq
    unfold edgeComplList at hl_eq
    split at hl_eq <;> rename_i h
    · rw [hl] at h; cases h
    · rw [hl] at h; cases h
      subst hl_eq
      have hchild : (if b = 0 then z else o) = edgeChild P u b := by simp [edgeChild, hl]
      rw [← hchild]
      have hedge : HasEdge P.label u (if b = 0 then z else o) :=
        ⟨q, z, o, hl, by by_cases hb : b = 0 <;> simp [hb]⟩
      have hle : P.pre u ⊔ Submodule.span (ZMod 2) {q} ≤ P.pre (if b = 0 then z else o) :=
        sup_le (pre_mono hedge)
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_pre_of_edge hl hedge)))
      exact (exists_compl_basis_list hle).choose_spec
  exact h1 _ rfl

private theorem edgeComplList_length_le {P : LinearBP E α V} (hP : P.IsWeaklyReadOnce)
    (u : V) (b : ZMod 2) :
    (edgeComplList P hP u b).length ≤ Module.finrank (ZMod 2) E := by
  have : Module.Finite (ZMod 2) E := Module.Finite.of_finite
  cases hl : P.label u with
  | sink a => rw [edgeComplList_sink hl b]; exact Nat.zero_le _
  | query q z o =>
    have hspec := edgeComplList_spec hP hl b
    have hle : Module.finrank (ZMod 2) (P.pre (edgeChild P u b)) ≤
        Module.finrank (ZMod 2) (Module.Dual (ZMod 2) E) := Submodule.finrank_le _
    rw [Subspace.dual_finrank_eq] at hle
    omega

/-- Vertex type of the multipath-completed full linear BP `P.toFull hP`: original vertices plus
multipath nodes on each outgoing edge `(u, b)`. -/
abbrev FullVert (P : LinearBP E α V) (hP : P.IsWeaklyReadOnce) : Type _ :=
  V ⊕ (Σ (u : V) (b : ZMod 2), Fin (edgeComplList P hP u b).length)

private noncomputable def toFullLabel (P : LinearBP E α V) (hP : P.IsWeaklyReadOnce) :
    FullVert P hP → NodeKind E (FullVert P hP) α
  | .inl u =>
    match P.label u with
    | .sink a => .sink a
    | .query q z o =>
      let z' : FullVert P hP :=
        if h : 0 < (edgeComplList P hP u 0).length then .inr ⟨u, 0, ⟨0, h⟩⟩ else .inl z
      let o' : FullVert P hP :=
        if h : 0 < (edgeComplList P hP u 1).length then .inr ⟨u, 1, ⟨0, h⟩⟩ else .inl o
      .query q z' o'
  | .inr ⟨u, b, j⟩ =>
    let qs := edgeComplList P hP u b
    let nxt : FullVert P hP :=
      if h' : j.1 + 1 < qs.length then .inr ⟨u, b, ⟨j.1 + 1, h'⟩⟩
      else .inl (edgeChild P u b)
    .query qs[j] nxt nxt

private def FullLt (P : LinearBP E α V) (hP : P.IsWeaklyReadOnce) :
    FullVert P hP → FullVert P hP → Prop
  | .inl u, .inl v => Relation.TransGen (HasEdge P.label) u v
  | .inl u, .inr ⟨u', _, _⟩ => Relation.ReflTransGen (HasEdge P.label) u u'
  | .inr ⟨u, b, _⟩, .inl v => Relation.ReflTransGen (HasEdge P.label) (edgeChild P u b) v
  | .inr ⟨u, b, j⟩, .inr ⟨u', b', j'⟩ =>
    (u = u' ∧ b = b' ∧ j.1 < j'.1) ∨
      Relation.ReflTransGen (HasEdge P.label) (edgeChild P u b) u'

private theorem hasEdge_of_inr {P : LinearBP E α V} {hP : P.IsWeaklyReadOnce}
    (u : V) (b : ZMod 2) (j : Fin (edgeComplList P hP u b).length) :
    HasEdge P.label u (edgeChild P u b) := by
  cases hl : P.label u with
  | sink a => exact (edgeComplList_sink_elim hl b j).elim
  | query q z o => exact hasEdge_edgeChild hl b

private theorem fullLt_irrefl (P : LinearBP E α V) (hP : P.IsWeaklyReadOnce)
    (x : FullVert P hP) : ¬ FullLt P hP x x := by
  rcases x with u | ⟨u, b, j⟩
  · exact P.acyclic u
  · rintro (⟨_, _, hlt⟩ | hrt)
    · exact Nat.lt_irrefl _ hlt
    · exact P.acyclic u (.head' (hasEdge_of_inr u b j) hrt)

private theorem fullLt_trans (P : LinearBP E α V) (hP : P.IsWeaklyReadOnce)
    {x y z : FullVert P hP} (hxy : FullLt P hP x y) (hyz : FullLt P hP y z) :
    FullLt P hP x z := by
  rcases x with u | ⟨u, b, j⟩ <;> rcases y with v | ⟨v, c, k⟩ <;> rcases z with w | ⟨w, d, l⟩
  · exact hxy.trans hyz
  · exact hxy.to_reflTransGen.trans hyz
  · exact rtg_trans_tg hxy (.head' (hasEdge_of_inr v c k) hyz)
  · rcases hyz with ⟨rfl, rfl, _⟩ | hrt
    · exact hxy
    · exact hxy.trans (Relation.ReflTransGen.head (hasEdge_of_inr v c k) hrt)
  · exact Relation.ReflTransGen.trans hxy hyz.to_reflTransGen
  · exact Or.inr (hxy.trans hyz)
  · rcases hxy with ⟨rfl, rfl, _⟩ | hrt
    · exact hyz
    · exact hrt.trans (Relation.ReflTransGen.head (hasEdge_of_inr v c k) hyz)
  · rcases hxy with ⟨rfl, rfl, hlt₁⟩ | hrt₁
    · rcases hyz with ⟨rfl, rfl, hlt₂⟩ | hrt₂
      · exact Or.inl ⟨rfl, rfl, hlt₁.trans hlt₂⟩
      · exact Or.inr hrt₂
    · rcases hyz with ⟨rfl, rfl, _⟩ | hrt₂
      · exact Or.inr hrt₁
      · exact Or.inr (hrt₁.trans (Relation.ReflTransGen.head (hasEdge_of_inr v c k) hrt₂))

private theorem fullLt_of_hasEdge (P : LinearBP E α V) (hP : P.IsWeaklyReadOnce)
    {x y : FullVert P hP} (h : HasEdge (toFullLabel P hP) x y) : FullLt P hP x y := by
  rcases h with ⟨q, z', o', hl, hmem⟩
  rcases x with u | ⟨u, b, j⟩
  · simp only [toFullLabel] at hl
    cases hlu : P.label u with
    | sink a => simp [hlu] at hl
    | query q₀ z₀ o₀ =>
      simp only [hlu, NodeKind.query.injEq] at hl
      rcases hl with ⟨rfl, rfl, rfl⟩
      rcases hmem with rfl | rfl
      · split_ifs with h0
        · exact Relation.ReflTransGen.refl
        · exact Relation.TransGen.single ⟨q₀, z₀, o₀, hlu, Or.inl rfl⟩
      · split_ifs with h1
        · exact Relation.ReflTransGen.refl
        · exact Relation.TransGen.single ⟨q₀, z₀, o₀, hlu, Or.inr rfl⟩
  · simp only [toFullLabel, NodeKind.query.injEq] at hl
    rcases hl with ⟨rfl, rfl, rfl⟩
    have hy : y = if h' : j.1 + 1 < (edgeComplList P hP u b).length then
        .inr ⟨u, b, ⟨j.1 + 1, h'⟩⟩ else .inl (edgeChild P u b) := by
      rcases hmem with rfl | rfl <;> rfl
    rw [hy]
    split_ifs with h'
    · exact Or.inl ⟨rfl, rfl, Nat.lt_succ_self _⟩
    · exact Relation.ReflTransGen.refl

private theorem fullLt_of_transGen (P : LinearBP E α V) (hP : P.IsWeaklyReadOnce)
    {x y : FullVert P hP} (h : Relation.TransGen (HasEdge (toFullLabel P hP)) x y) :
    FullLt P hP x y := by
  induction h with
  | single he => exact fullLt_of_hasEdge P hP he
  | tail _ he ih => exact fullLt_trans P hP ih (fullLt_of_hasEdge P hP he)

private theorem toFull_reach_inr (P : LinearBP E α V) (hP : P.IsWeaklyReadOnce)
    (u : V) (b : ZMod 2) (j : Fin (edgeComplList P hP u b).length) :
    Relation.ReflTransGen (HasEdge (toFullLabel P hP)) (.inl u) (.inr ⟨u, b, j⟩) := by
  have hbase : ∀ (k : ℕ) (hk : k < (edgeComplList P hP u b).length),
      Relation.ReflTransGen (HasEdge (toFullLabel P hP)) (.inl u) (.inr ⟨u, b, ⟨k, hk⟩⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      cases hl : P.label u with
      | sink a => rw [edgeComplList_sink hl b] at hk; simp at hk
      | query q z o =>
        have hl' : toFullLabel P hP (.inl u) = .query q
            (if h : 0 < (edgeComplList P hP u 0).length then .inr ⟨u, 0, ⟨0, h⟩⟩ else .inl z)
            (if h : 0 < (edgeComplList P hP u 1).length then .inr ⟨u, 1, ⟨0, h⟩⟩ else .inl o) := by
          simp [toFullLabel, hl]
        have hstep : HasEdge (toFullLabel P hP) (.inl u) (.inr ⟨u, b, ⟨0, hk⟩⟩) := by
          refine ⟨q, _, _, hl', ?_⟩
          rcases (by fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl : b = 0 ∨
            b = 1) with rfl | rfl
          · left; simp [hk]
          · right; simp [hk]
        exact .single hstep
    | succ k ih =>
      intro hk
      have hk0 : k < (edgeComplList P hP u b).length := Nat.lt_of_succ_lt hk
      have hstep : HasEdge (toFullLabel P hP) (.inr ⟨u, b, ⟨k, hk0⟩⟩)
          (.inr ⟨u, b, ⟨k + 1, hk⟩⟩) := by
        refine ⟨(edgeComplList P hP u b)[k], _, _, rfl, Or.inl ?_⟩
        simp [hk]
      exact (ih hk0).tail hstep
  exact hbase j.1 j.2

private theorem toFull_reach_edge (P : LinearBP E α V) (hP : P.IsWeaklyReadOnce)
    {u v : V} (h : HasEdge P.label u v) :
    Relation.TransGen (HasEdge (toFullLabel P hP)) (.inl u) (.inl v) := by
  rcases h with ⟨q, z, o, hl, hmem⟩
  have hcase : ∀ (b : ZMod 2), v = (if b = 0 then z else o) →
      Relation.TransGen (HasEdge (toFullLabel P hP)) (.inl u) (.inl v) := by
    intro b hv
    have hchild : edgeChild P u b = v := by simp [edgeChild, hl, hv]
    by_cases hlen : 0 < (edgeComplList P hP u b).length
    · let lastIdx : Fin (edgeComplList P hP u b).length :=
        ⟨(edgeComplList P hP u b).length - 1, Nat.sub_lt hlen Nat.one_pos⟩
      have hto : Relation.ReflTransGen (HasEdge (toFullLabel P hP)) (.inl u)
          (.inr ⟨u, b, lastIdx⟩) :=
        toFull_reach_inr P hP u b lastIdx
      have hlast : HasEdge (toFullLabel P hP) (.inr ⟨u, b, lastIdx⟩) (.inl v) := by
        refine ⟨(edgeComplList P hP u b)[lastIdx], _, _, rfl, Or.inl ?_⟩
        have hnot : ¬ lastIdx.1 + 1 < (edgeComplList P hP u b).length := by
          dsimp [lastIdx]; omega
        simp [hnot, hchild]
      exact rtg_trans_tg hto (.single hlast)
    · have hl' : toFullLabel P hP (.inl u) = .query q
          (if h : 0 < (edgeComplList P hP u 0).length then .inr ⟨u, 0, ⟨0, h⟩⟩ else .inl z)
          (if h : 0 < (edgeComplList P hP u 1).length then .inr ⟨u, 1, ⟨0, h⟩⟩ else .inl o) := by
        simp [toFullLabel, hl]
      have hstep : HasEdge (toFullLabel P hP) (.inl u) (.inl v) := by
        refine ⟨q, _, _, hl', ?_⟩
        rcases (by fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl : b = 0 ∨
          b = 1) with rfl | rfl
        · left; simp [hlen, hv]
        · right; simp [hlen, hv]
      exact .single hstep
  rcases hmem with rfl | rfl
  · exact hcase 0 rfl
  · exact hcase 1 (by simp)

/-- The simultaneous multipath completion of a weakly read-once linear branching program `P`,
yielding an equivalent full weakly read-once linear branching program. -/
noncomputable def toFull (P : LinearBP E α V) (hP : P.IsWeaklyReadOnce) :
    LinearBP E α (FullVert P hP) where
  source := .inl P.source
  label := toFullLabel P hP
  acyclic x hx := fullLt_irrefl P hP x (fullLt_of_transGen P hP hx)
  reachable x := by
    have hinl : ∀ v : V,
        Relation.ReflTransGen (HasEdge (toFullLabel P hP)) (.inl P.source) (.inl v) := by
      intro v
      induction P.reachable v with
      | refl => exact .refl
      | tail _ he ih => exact ih.trans (toFull_reach_edge P hP he).to_reflTransGen
    rcases x with v | ⟨u, b, j⟩
    · exact hinl v
    · exact (hinl u).trans (toFull_reach_inr P hP u b j)

/-- Evaluating `P.toFull hP` from any multipath node on edge `(u, b)` equals evaluating from
`edgeChild P u b`. -/
private theorem toFull_evalFrom_inr [Finite V] (P : LinearBP E α V) (hP : P.IsWeaklyReadOnce)
    (u : V) (b : ZMod 2) (x : E) :
    ∀ (k : ℕ) (hk : k < (edgeComplList P hP u b).length),
      (P.toFull hP).evalFrom (.inr ⟨u, b, ⟨k, hk⟩⟩) x =
        (P.toFull hP).evalFrom (.inl (edgeChild P u b)) x := by
  intro k hk
  induction hd : (edgeComplList P hP u b).length - 1 - k generalizing k with
  | zero =>
    have hnot : ¬ k + 1 < (edgeComplList P hP u b).length := by omega
    have hl : (P.toFull hP).label (.inr ⟨u, b, ⟨k, hk⟩⟩) =
        .query (edgeComplList P hP u b)[k] (.inl (edgeChild P u b)) (.inl (edgeChild P u b)) := by
      simp [toFull, toFullLabel, hnot]
    rw [evalFrom_query _ hl]
    simp
  | succ d ih =>
    have hlt : k + 1 < (edgeComplList P hP u b).length := by omega
    have hl : (P.toFull hP).label (.inr ⟨u, b, ⟨k, hk⟩⟩) =
        .query (edgeComplList P hP u b)[k] (.inr ⟨u, b, ⟨k + 1, hlt⟩⟩)
          (.inr ⟨u, b, ⟨k + 1, hlt⟩⟩) := by
      simp [toFull, toFullLabel, hlt]
    rw [evalFrom_query _ hl]
    simp only [ite_self]
    exact ih (k + 1) hlt (by omega)

/-- `P.toFull hP` agrees with `P` at every original vertex. -/
theorem toFull_evalFrom_inl [Finite V] (P : LinearBP E α V) (hP : P.IsWeaklyReadOnce)
    (u : V) (x : E) :
    (P.toFull hP).evalFrom (.inl u) x = P.evalFrom u x := by
  induction u using P.wf_revEdge.induction with
  | h u ih =>
    cases hl : P.label u with
    | sink a =>
      have hl' : (P.toFull hP).label (.inl u) = .sink a := by simp [toFull, toFullLabel, hl]
      rw [evalFrom_sink _ hl', evalFrom_sink _ hl]
    | query q z o =>
      have hl' : (P.toFull hP).label (.inl u) = .query q
          (if h : 0 < (edgeComplList P hP u 0).length then .inr ⟨u, 0, ⟨0, h⟩⟩ else .inl z)
          (if h : 0 < (edgeComplList P hP u 1).length then .inr ⟨u, 1, ⟨0, h⟩⟩ else .inl o) := by
        simp [toFull, toFullLabel, hl]
      rw [evalFrom_query _ hl', evalFrom_query _ hl]
      split_ifs with hq h0 h1
      · rw [toFull_evalFrom_inr P hP u 0 x 0 h0]
        have hc : edgeChild P u 0 = z := by simp [edgeChild, hl]
        rw [hc]
        exact ih z ⟨q, z, o, hl, Or.inl rfl⟩
      · exact ih z ⟨q, z, o, hl, Or.inl rfl⟩
      · rw [toFull_evalFrom_inr P hP u 1 x 0 h1]
        have hc : edgeChild P u 1 = o := by simp [edgeChild, hl]
        rw [hc]
        exact ih o ⟨q, z, o, hl, Or.inr rfl⟩
      · exact ih o ⟨q, z, o, hl, Or.inr rfl⟩

/-- `P.toFull hP` computes the exact same function as `P`. -/
theorem toFull_eval [Finite V] (P : LinearBP E α V) (hP : P.IsWeaklyReadOnce) (x : E) :
    (P.toFull hP).eval x = P.eval x := by
  rw [eval_def, eval_def]
  exact toFull_evalFrom_inl P hP P.source x

/-- At every original vertex `Sum.inl v`, `(P.toFull hP).pre` equals `P.pre v`. -/
theorem toFull_pre_inl (P : LinearBP E α V) (hP : P.IsWeaklyReadOnce) (v : V) :
    (P.toFull hP).pre (.inl v) = P.pre v := by
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro r ⟨x, z', o', hlx, htr⟩
    have hlt := fullLt_of_transGen P hP htr
    rcases x with u | ⟨u, b, j⟩
    · simp only [toFull, toFullLabel] at hlx
      cases hlu : P.label u with
      | sink a => simp [hlu] at hlx
      | query q₀ z₀ o₀ =>
        simp only [hlu, NodeKind.query.injEq] at hlx
        rcases hlx with ⟨rfl, -, -⟩
        exact Submodule.subset_span ⟨u, z₀, o₀, hlu, hlt⟩
    · simp only [toFull, toFullLabel, NodeKind.query.injEq] at hlx
      rcases hlx with ⟨rfl, -, -⟩
      cases hlu : P.label u with
      | sink a => exact (edgeComplList_sink_elim hlu b j).elim
      | query q₀ z₀ o₀ =>
        have hr : (edgeComplList P hP u b)[j] ∈ P.pre (edgeChild P u b) :=
          (edgeComplList_spec hP hlu b).1 _ (List.getElem_mem j.isLt)
        exact pre_mono_reflTransGen hlt hr
  · refine Submodule.span_le.mpr ?_
    rintro q ⟨u, z, o, hlu, huv⟩
    have htr : Relation.TransGen (HasEdge (P.toFull hP).label) (.inl u) (.inl v) := by
      induction huv with
      | single he => exact toFull_reach_edge P hP he
      | tail _ he ih => exact ih.trans (toFull_reach_edge P hP he)
    have hl' : (P.toFull hP).label (.inl u) = .query q
        (if h : 0 < (edgeComplList P hP u 0).length then .inr ⟨u, 0, ⟨0, h⟩⟩ else .inl z)
        (if h : 0 < (edgeComplList P hP u 1).length then .inr ⟨u, 1, ⟨0, h⟩⟩ else .inl o) := by
      simp [toFull, toFullLabel, hlu]
    exact Submodule.subset_span ⟨.inl u, _, _, hl', htr⟩

/-- At every multipath vertex `Sum.inr ⟨u, b, j⟩`, `(P.toFull hP).pre` is contained in
`P.pre u ⊔ span {q_u} ⊔ span { qs[i] | i < j }`. -/
private theorem toFull_pre_inr_le (P : LinearBP E α V) (hP : P.IsWeaklyReadOnce)
    {u z o : V} {q : Module.Dual (ZMod 2) E} (hl : P.label u = .query q z o)
    (b : ZMod 2) (j : Fin (edgeComplList P hP u b).length) :
    (P.toFull hP).pre (.inr ⟨u, b, j⟩) ≤
      (P.pre u ⊔ Submodule.span (ZMod 2) {q}) ⊔
        Submodule.span (ZMod 2)
          {r | ∃ i : Fin (edgeComplList P hP u b).length, i.1 < j.1 ∧
            (edgeComplList P hP u b)[i] = r} := by
  refine Submodule.span_le.mpr ?_
  rintro r ⟨x, z', o', hlx, htr⟩
  have hlt := fullLt_of_transGen P hP htr
  rcases x with w | ⟨w, c, k⟩
  · simp only [toFull, toFullLabel] at hlx
    cases hlw : P.label w with
    | sink a => simp [hlw] at hlx
    | query q₀ z₀ o₀ =>
      simp only [hlw, NodeKind.query.injEq] at hlx
      rcases hlx with ⟨rfl, -, -⟩
      rcases Relation.ReflTransGen.cases_tail hlt with rfl | ⟨w', hrt, hedge⟩
      · rw [hl] at hlw; injection hlw with hq; subst hq
        exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span rfl))
      · have hwu : Relation.TransGen (HasEdge P.label) w u := rtg_trans_tg hrt (.single hedge)
        exact Submodule.mem_sup_left (Submodule.mem_sup_left
          (Submodule.subset_span ⟨w, z₀, o₀, hlw, hwu⟩))
  · simp only [toFull, toFullLabel, NodeKind.query.injEq] at hlx
    rcases hlx with ⟨rfl, -, -⟩
    rcases hlt with ⟨rfl, rfl, hkj⟩ | hrt
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨k, hkj, rfl⟩)
    · cases hlw : P.label w with
      | sink a => exact (edgeComplList_sink_elim hlw c k).elim
      | query q₀ z₀ o₀ =>
        have hr : (edgeComplList P hP w c)[k] ∈ P.pre (edgeChild P w c) :=
          (edgeComplList_spec hP hlw c).1 _ (List.getElem_mem k.isLt)
        exact Submodule.mem_sup_left (Submodule.mem_sup_left (pre_mono_reflTransGen hrt hr))

/-- `P.toFull hP` is weakly read-once. -/
theorem toFull_isWeaklyReadOnce (P : LinearBP E α V) (hP : P.IsWeaklyReadOnce) :
    (P.toFull hP).IsWeaklyReadOnce := by
  intro x r z' o' hlx
  rcases x with u | ⟨u, b, j⟩
  · simp only [toFull, toFullLabel] at hlx
    cases hlu : P.label u with
    | sink a => simp [hlu] at hlx
    | query q₀ z₀ o₀ =>
      simp only [hlu, NodeKind.query.injEq] at hlx
      rcases hlx with ⟨rfl, -, -⟩
      rw [toFull_pre_inl]
      exact hP u q₀ z₀ o₀ hlu
  · simp only [toFull, toFullLabel, NodeKind.query.injEq] at hlx
    rcases hlx with ⟨rfl, -, -⟩
    cases hlu : P.label u with
    | sink a => exact (edgeComplList_sink_elim hlu b j).elim
    | query q₀ z₀ o₀ =>
      have hspec := edgeComplList_spec hP hlu b
      intro hmem
      exact not_mem_sup_prefix_of_disjoint hspec.2.2.1 hspec.2.2.2.1 j
        (toFull_pre_inr_le P hP hlu b j hmem)

/-- `P.toFull hP` is full: every path from its source to any vertex `x` has query space equal to
`(P.toFull hP).pre x`. -/
theorem toFull_isFull (P : LinearBP E α V) (hP : P.IsWeaklyReadOnce) :
    (P.toFull hP).IsFull := by
  have hlast_edge : ∀ {a b : FullVert P hP} (qp : (P.toFull hP).Path a b), 0 < qp.length →
      ∃ (y : FullVert P hP) (p₁ : (P.toFull hP).Path a y) (r : Module.Dual (ZMod 2) E)
        (z' o' : FullVert P hP),
        (P.toFull hP).label y = .query r z' o' ∧ (b = z' ∨ b = o') ∧
        p₁.length + 1 = qp.length ∧
        qp.querySpace = p₁.querySpace ⊔ Submodule.span (ZMod 2) {r} := by
    intro a b qp
    induction qp with
    | nil _ => intro h; simp at h
    | @cons u' w' v' z₁ o₁ r₁ hl₁ b₁ hw₁ rest ihq =>
      intro _
      cases rest with
      | nil _ =>
        refine ⟨u', .nil u', r₁, z₁, o₁, hl₁, by split_ifs at hw₁ <;> simp [hw₁], by simp, ?_⟩
        rw [Path.querySpace_cons, Path.querySpace_nil, Path.querySpace_nil, sup_bot_eq, bot_sup_eq]
      | cons hl₂ b₂ hw₂ rest₂ =>
        obtain ⟨y, p₁, r, z', o', hly, hby, hplen, hqsp⟩ := ihq (by simp)
        refine ⟨y, .cons hl₁ b₁ hw₁ p₁, r, z', o', hly, hby,
          by simp [← hplen], ?_⟩
        rw [Path.querySpace_cons, hqsp, Path.querySpace_cons, sup_assoc]
  have hstrong : ∀ (n : ℕ) (x : FullVert P hP)
      (p : (P.toFull hP).Path (P.toFull hP).source x), p.length = n →
      (P.toFull hP).pre x ≤ p.querySpace := by
    intro n
    induction n with
    | zero =>
      intro x p h0
      cases p with
      | nil _ =>
        change (P.toFull hP).pre (.inl P.source) ≤ _
        rw [toFull_pre_inl]
        refine Submodule.span_le.mpr ?_
        rintro q ⟨u, z, o, _, hus⟩
        exact absurd (rtg_trans_tg (P.reachable u) hus) (P.acyclic _)
      | cons _ _ _ _ => simp at h0
    | succ m ihm =>
      intro x p hlen
      obtain ⟨y, p₁, r, z', o', hly, hxy, hp₁len, hqsp⟩ := hlast_edge p (by omega)
      have ih_y : (P.toFull hP).pre y ≤ p₁.querySpace := ihm y p₁ (by omega)
      rw [hqsp]
      rcases y with u | ⟨u, b, j⟩
      · simp only [toFull, toFullLabel] at hly
        cases hlu : P.label u with
        | sink a => simp [hlu] at hly
        | query q₀ z₀ o₀ =>
          simp only [hlu, NodeKind.query.injEq] at hly
          rcases hly with ⟨rfl, rfl, rfl⟩
          rw [toFull_pre_inl] at ih_y
          rcases hxy with rfl | rfl
          · by_cases h0 : 0 < (edgeComplList P hP u 0).length
            · rw [dite_eq_left h0]
              refine (toFull_pre_inr_le P hP hlu 0 ⟨0, h0⟩).trans ?_
              have hzero : Submodule.span (ZMod 2)
                  {s | ∃ i : Fin (edgeComplList P hP u 0).length, i.1 < 0 ∧
                    (edgeComplList P hP u 0)[i] = s} = ⊥ := by simp
              rw [hzero, sup_bot_eq]
              exact sup_le_sup_right ih_y _
            · rw [dite_eq_right h0]
              have hlen0 : edgeComplList P hP u 0 = [] :=
                List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos h0)
              have hspec := edgeComplList_spec hP hlu 0
              have hchild : edgeChild P u 0 = z₀ := by simp [edgeChild, hlu]
              rw [toFull_pre_inl, ← hchild, ← hspec.2.1, hlen0]
              simp only [List.not_mem_nil, Set.ofPred_false, Submodule.span_empty, sup_bot_eq]
              exact sup_le_sup_right ih_y _
          · by_cases h1 : 0 < (edgeComplList P hP u 1).length
            · rw [dite_eq_left h1]
              refine (toFull_pre_inr_le P hP hlu 1 ⟨0, h1⟩).trans ?_
              have hzero : Submodule.span (ZMod 2)
                  {s | ∃ i : Fin (edgeComplList P hP u 1).length, i.1 < 0 ∧
                    (edgeComplList P hP u 1)[i] = s} = ⊥ := by simp
              rw [hzero, sup_bot_eq]
              exact sup_le_sup_right ih_y _
            · rw [dite_eq_right h1]
              have hlen0 : edgeComplList P hP u 1 = [] :=
                List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos h1)
              have hspec := edgeComplList_spec hP hlu 1
              have hchild : edgeChild P u 1 = o₀ := by simp [edgeChild, hlu]
              rw [toFull_pre_inl, ← hchild, ← hspec.2.1, hlen0]
              simp only [List.not_mem_nil, Set.ofPred_false, Submodule.span_empty, sup_bot_eq]
              exact sup_le_sup_right ih_y _
      · simp only [toFull, toFullLabel, NodeKind.query.injEq] at hly
        rcases hly with ⟨rfl, rfl, rfl⟩
        cases hlu : P.label u with
        | sink a => exact (edgeComplList_sink_elim hlu b j).elim
        | query q₀ z₀ o₀ =>
          have hx_eq : x = if h' : j.1 + 1 < (edgeComplList P hP u b).length then
              .inr ⟨u, b, ⟨j.1 + 1, h'⟩⟩ else .inl (edgeChild P u b) := by
            rcases hxy with rfl | rfl <;> rfl
          rw [hx_eq]
          have hpre_base :
              P.pre u ⊔ Submodule.span (ZMod 2) {q₀} ≤ (P.toFull hP).pre (.inr ⟨u, b, j⟩) := by
            have hreach := toFull_reach_inr P hP u b j
            have htr : Relation.TransGen (HasEdge (P.toFull hP).label)
                (.inl u) (.inr ⟨u, b, j⟩) := by
              rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨w, hw, hrt⟩
              · cases heq
              · exact .head' hw hrt
            refine sup_le ?_ ?_
            · rw [← toFull_pre_inl P hP u]
              exact pre_mono_reflTransGen hreach
            · rw [Submodule.span_singleton_le_iff_mem]
              have hl' : (P.toFull hP).label (.inl u) = .query q₀
                  (if h : 0 < (edgeComplList P hP u 0).length then .inr ⟨u, 0, ⟨0, h⟩⟩ else .inl z₀)
                  (if h : 0 < (edgeComplList P hP u 1).length then .inr ⟨u, 1, ⟨0,
                    h⟩⟩ else .inl o₀) := by
                simp [toFull, toFullLabel, hlu]
              exact Submodule.subset_span ⟨.inl u, _, _, hl', htr⟩
          have hpre_prev : ∀ i : Fin (edgeComplList P hP u b).length, i.1 < j.1 →
              (edgeComplList P hP u b)[i] ∈ (P.toFull hP).pre (.inr ⟨u, b, j⟩) := by
            intro i hij
            have hstep : ∀ (a c : ℕ) (hc : c < (edgeComplList P hP u b).length) (hac : a < c),
                Relation.TransGen (HasEdge (P.toFull hP).label)
                  (.inr ⟨u, b, ⟨a, lt_trans hac hc⟩⟩) (.inr ⟨u, b, ⟨c, hc⟩⟩) := by
              intro a c hc hac
              induction hd : c - a - 1 generalizing a with
              | zero =>
                have hca : a + 1 = c := by omega
                have hlt : a + 1 < (edgeComplList P hP u b).length := hca ▸ hc
                have heq_fin : (⟨a + 1, hlt⟩ : Fin (edgeComplList P hP u b).length) = ⟨c, hc⟩ :=
                  Fin.ext hca
                refine .single ⟨(edgeComplList P hP u b)[a], _, _, rfl, Or.inl ?_⟩
                simp only [dite_eq_left hlt, heq_fin]
              | succ d ihd =>
                have hlt : a + 1 < (edgeComplList P hP u b).length := by omega
                have he : HasEdge (P.toFull hP).label (.inr ⟨u, b, ⟨a, lt_trans hac hc⟩⟩)
                    (.inr ⟨u, b, ⟨a + 1, hlt⟩⟩) :=
                  ⟨(edgeComplList P hP u b)[a], _, _, rfl, Or.inl (by simp only [dite_eq_left hlt])⟩
                exact .head he (ihd (a + 1) (by omega) (by omega))
            exact Submodule.subset_span ⟨.inr ⟨u, b, i⟩, _, _, rfl, hstep i.1 j.1 j.isLt hij⟩
          by_cases h' : j.1 + 1 < (edgeComplList P hP u b).length
          · rw [dite_eq_left h']
            refine (toFull_pre_inr_le P hP hlu b ⟨j.1 + 1, h'⟩).trans ?_
            refine sup_le (hpre_base.trans (ih_y.trans le_sup_left)) ?_
            refine Submodule.span_le.mpr ?_
            rintro s ⟨i, hij, rfl⟩
            dsimp only at hij
            by_cases hlt : i.1 < j.1
            · exact Submodule.mem_sup_left (ih_y (hpre_prev i hlt))
            · have heq : i = j := Fin.ext (by omega)
              subst heq
              exact Submodule.mem_sup_right (Submodule.subset_span rfl)
          · rw [dite_eq_right h']
            have hspec := edgeComplList_spec hP hlu b
            rw [toFull_pre_inl, ← hspec.2.1]
            refine sup_le (hpre_base.trans (ih_y.trans le_sup_left)) ?_
            refine Submodule.span_le.mpr ?_
            intro s hs
            change s ∈ edgeComplList P hP u b at hs
            rw [List.mem_iff_getElem] at hs
            rcases hs with ⟨i, hi, rfl⟩
            by_cases hlt : i < j.1
            · exact Submodule.mem_sup_left (ih_y (hpre_prev ⟨i, hi⟩ hlt))
            · have heq : i = j.1 := by omega
              subst heq
              exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  intro x p
  exact le_antisymm p.querySpace_le_pre (hstrong p.length x p rfl)

private theorem toFull_effectivePost_inl_le (P : LinearBP E α V) (hP : P.IsWeaklyReadOnce) (v : V) :
    (P.toFull hP).effectivePost (.inl v) ≤ P.post v := by
  refine Submodule.span_le.mpr ?_
  rintro r ⟨x, z', o', hlx, hne, hrt⟩
  rcases x with u | ⟨u, b, j⟩
  · simp only [toFull, toFullLabel] at hlx
    cases hlu : P.label u with
    | sink a => simp [hlu] at hlx
    | query q₀ z₀ o₀ =>
      simp only [hlu, NodeKind.query.injEq] at hlx
      rcases hlx with ⟨rfl, -, -⟩
      have hvu : Relation.ReflTransGen (HasEdge P.label) v u := by
        rcases Relation.ReflTransGen.cases_head hrt with heq | ⟨w, hw, hrt'⟩
        · cases heq; exact .refl
        · exact (fullLt_of_transGen P hP (.head' hw hrt')).to_reflTransGen
      exact Submodule.subset_span ⟨u, z₀, o₀, hlu, hvu⟩
  · simp only [toFull, toFullLabel, NodeKind.query.injEq] at hlx
    rcases hlx with ⟨-, rfl, rfl⟩
    exact absurd rfl hne

private theorem toFull_effectivePost_inr_le (P : LinearBP E α V) (hP : P.IsWeaklyReadOnce)
    (u : V) (b : ZMod 2) (j : Fin (edgeComplList P hP u b).length) :
    (P.toFull hP).effectivePost (.inr ⟨u, b, j⟩) ≤ P.post (edgeChild P u b) := by
  refine Submodule.span_le.mpr ?_
  rintro r ⟨x, z', o', hlx, hne, hrt⟩
  rcases x with w | ⟨w, c, k⟩
  · simp only [toFull, toFullLabel] at hlx
    cases hlw : P.label w with
    | sink a => simp [hlw] at hlx
    | query q₀ z₀ o₀ =>
      simp only [hlw, NodeKind.query.injEq] at hlx
      rcases hlx with ⟨rfl, -, -⟩
      have hcw : Relation.ReflTransGen (HasEdge P.label) (edgeChild P u b) w := by
        rcases Relation.ReflTransGen.cases_head hrt with heq | ⟨y, hy, hrt'⟩
        · cases heq
        · exact fullLt_of_transGen P hP (.head' hy hrt')
      exact Submodule.subset_span ⟨w, z₀, o₀, hlw, hcw⟩
  · simp only [toFull, toFullLabel, NodeKind.query.injEq] at hlx
    rcases hlx with ⟨-, rfl, rfl⟩
    exact absurd rfl hne

/-- If `P` is strongly read-once, then its multipath completion `P.toFull hP.isWeaklyReadOnce` is
effectively strongly read-once (every vertex's `pre` is disjoint from its `effectivePost`). -/
theorem toFull_isEffectivelyStronglyReadOnce {P : LinearBP E α V} (hP : P.IsStronglyReadOnce) :
    (P.toFull hP.isWeaklyReadOnce).IsEffectivelyStronglyReadOnce := by
  refine ⟨toFull_isWeaklyReadOnce P hP.isWeaklyReadOnce, fun x ↦ ?_⟩
  rcases x with v | ⟨u, b, j⟩
  · rw [toFull_pre_inl]
    exact eq_bot_iff.mpr ((inf_le_inf_left _ (toFull_effectivePost_inl_le P _ v)).trans
      (le_of_eq (hP.2 v)))
  · have hpre_le : (P.toFull hP.isWeaklyReadOnce).pre (.inr ⟨u, b, j⟩) ≤
        P.pre (edgeChild P u b) := by
      cases hlu : P.label u with
      | sink a => exact (edgeComplList_sink_elim hlu b j).elim
      | query q₀ z₀ o₀ =>
        have hspec := edgeComplList_spec hP.isWeaklyReadOnce hlu b
        refine (toFull_pre_inr_le P hP.isWeaklyReadOnce hlu b j).trans ?_
        rw [← hspec.2.1]
        refine sup_le_sup_left ?_ _
        refine Submodule.span_mono fun _ h ↦ ?_
        rcases h with ⟨i, _, hi⟩
        exact hi ▸ List.getElem_mem i.isLt
    exact eq_bot_iff.mpr ((inf_le_inf hpre_le (toFull_effectivePost_inr_le P _ u b j)).trans
      (le_of_eq (hP.2 (edgeChild P u b))))

/-- Size bound for `P.toFull hP`: at most `s + 2 * n * s` vertices. -/
theorem toFull_card_le [Fintype V] (P : LinearBP E α V) (hP : P.IsWeaklyReadOnce) :
    Fintype.card (FullVert P hP) ≤
      Fintype.card V + 2 * Module.finrank (ZMod 2) E * Fintype.card V := by
  classical
  have hcard : Fintype.card (FullVert P hP) =
      Fintype.card V + ∑ u : V, ∑ b : ZMod 2, (edgeComplList P hP u b).length := by
    simp [FullVert, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  rw [hcard]
  have hsum : ∑ u : V, ∑ b : ZMod 2, (edgeComplList P hP u b).length ≤
      2 * Module.finrank (ZMod 2) E * Fintype.card V := by
    calc
      ∑ u : V, ∑ b : ZMod 2, (edgeComplList P hP u b).length
          ≤ ∑ _u : V, ∑ _b : ZMod 2, Module.finrank (ZMod 2) E :=
            Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun b _ ↦ edgeComplList_length_le hP u b
      _ = Fintype.card V * (2 * Module.finrank (ZMod 2) E) := by simp [ZMod.card]
      _ = 2 * Module.finrank (ZMod 2) E * Fintype.card V := by ring
  omega

/-- Size bound `≤ 3 * n * s` from Lemma 15 (`mixedness.tex:485-497`) whenever `1 ≤ finrank E`. -/
theorem toFull_card_le_three_mul [Fintype V] (P : LinearBP E α V) (hP : P.IsWeaklyReadOnce)
    (hn : 1 ≤ Module.finrank (ZMod 2) E) :
    Fintype.card (FullVert P hP) ≤ 3 * Module.finrank (ZMod 2) E * Fintype.card V := by
  have h := toFull_card_le P hP
  have hle : Fintype.card V ≤ Module.finrank (ZMod 2) E * Fintype.card V :=
    Nat.le_mul_of_pos_left _ hn
  linarith

/-- Antichain size bound from Lemma 15 (`mixedness.tex:485-497`): every antichain in `P.toFull hP`
has size at most `2 * s`. -/
theorem toFull_antichain_card_le [Fintype V] (P : LinearBP E α V) (hP : P.IsWeaklyReadOnce)
    {A : Finset (FullVert P hP)} (hA : (P.toFull hP).IsAntichain (A : Set (FullVert P hP))) :
    A.card ≤ 2 * Fintype.card V := by
  classical
  let f : FullVert P hP → V × ZMod 2 := fun x ↦
    match x with
    | .inl u => (u, 0)
    | .inr ⟨u, b, _⟩ => (u, b)
  have hinj : Set.InjOn f (A : Set (FullVert P hP)) := by
    intro x hx y hy hxy
    rcases x with u | ⟨u, b, j⟩ <;> rcases y with v | ⟨v, c, k⟩
    · simp only [f, Prod.mk.injEq] at hxy; exact congrArg Sum.inl hxy.1
    · simp only [f, Prod.mk.injEq] at hxy
      rcases hxy with ⟨rfl, rfl⟩
      have hreach := toFull_reach_inr P hP u 0 k
      have htr : Relation.TransGen (HasEdge (P.toFull hP).label) (.inl u) (.inr ⟨u, 0, k⟩) := by
        rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨w, hw, hrt⟩
        · cases heq
        · exact .head' hw hrt
      exact absurd htr (hA _ hx _ hy)
    · simp only [f, Prod.mk.injEq] at hxy
      rcases hxy with ⟨rfl, rfl⟩
      have hreach := toFull_reach_inr P hP u 0 j
      have htr : Relation.TransGen (HasEdge (P.toFull hP).label) (.inl u) (.inr ⟨u, 0, j⟩) := by
        rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨w, hw, hrt⟩
        · cases heq
        · exact .head' hw hrt
      exact absurd htr (hA _ hy _ hx)
    · simp only [f, Prod.mk.injEq] at hxy
      rcases hxy with ⟨rfl, rfl⟩
      by_cases hjk : j = k
      · subst hjk; rfl
      · have hchain : ∀ (a c : Fin (edgeComplList P hP u b).length), a.1 < c.1 →
            Relation.TransGen (HasEdge (P.toFull hP).label) (.inr ⟨u, b, a⟩) (.inr ⟨u, b, c⟩) := by
          intro a c hac
          have hstep : ∀ (p q : ℕ) (hq : q < (edgeComplList P hP u b).length) (hpq : p < q),
              Relation.TransGen (HasEdge (P.toFull hP).label)
                (.inr ⟨u, b, ⟨p, lt_trans hpq hq⟩⟩) (.inr ⟨u, b, ⟨q, hq⟩⟩) := by
            intro p q hq hpq
            induction hd : q - p - 1 generalizing p with
            | zero =>
              have hpq1 : p + 1 = q := by omega
              have hlt : p + 1 < (edgeComplList P hP u b).length := hpq1 ▸ hq
              have heq_fin : (⟨p + 1, hlt⟩ : Fin (edgeComplList P hP u b).length) = ⟨q, hq⟩ :=
                Fin.ext hpq1
              refine .single ⟨(edgeComplList P hP u b)[p], _, _, rfl, Or.inl ?_⟩
              simp only [dite_eq_left hlt, heq_fin]
            | succ d ihd =>
              have hlt : p + 1 < (edgeComplList P hP u b).length := by omega
              have he : HasEdge (P.toFull hP).label (.inr ⟨u, b, ⟨p, lt_trans hpq hq⟩⟩)
                  (.inr ⟨u, b, ⟨p + 1, hlt⟩⟩) :=
                ⟨(edgeComplList P hP u b)[p], _, _, rfl, Or.inl (by simp only [dite_eq_left hlt])⟩
              exact .head he (ihd (p + 1) (by omega) (by omega))
          exact hstep a.1 c.1 c.isLt hac
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
        · exact absurd (hchain j k hlt) (hA _ hx _ hy)
        · exact absurd (hchain k j hgt) (hA _ hy _ hx)
  have hle : A.card ≤ Fintype.card (V × ZMod 2) := by
    have h1 := Finset.card_image_of_injOn hinj
    rw [← h1]
    exact Finset.card_le_univ _
  simpa [Fintype.card_prod, ZMod.card, mul_comm] using hle

end ToFull

end LinearBP

attribute [nolint defsWithUnderscore]
  LinearBP.IsFull LinearBP.IsAntichain LinearBP.effectivePost
  LinearBP.IsEffectivelyStronglyReadOnce LinearBP.edgeChild LinearBP.edgeComplList
  LinearBP.FullVert LinearBP.toFull

end Papers.arxiv_2201_10997
