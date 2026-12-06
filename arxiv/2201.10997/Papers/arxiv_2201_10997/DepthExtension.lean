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

public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.RingTheory.Finiteness.Defs
public import Papers.arxiv_2201_10997.FullBP

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Leaf Depth Extension for Full Linear Branching Programs

This module formalizes the uniform leaf-depth extension used in Section 5 (`mixedness.tex:505-507`)
of Gryaznov, Pudlák, and Talebanfard, "Linear Branching Programs and Directional Affine Extractors"
(`arXiv:2201.10997v1`) to obtain a uniform layer of vertices of query-space dimension `m` with size
bounded by `2 * s`.

## Main declarations

- `LinearBP.extendToDepth`: extends every shallow sink of a full linear BP by a dummy multipath so
  every sink has query-space dimension at least `m`, while preserving semantics, fullness, weak
  read-onceness, effective strong read-onceness, and the antichain upper bound `2 * s` on the
  depth-`m` layer (`extendToDepth_depthLayer_card_le`).
-/

public section

namespace Papers.arxiv_2201_10997

namespace LinearBP

/-! ### Extending shallow sinks to uniform depth `m` (Section 5) -/

section ExtendToDepth

variable {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Finite E] {α V : Type*}

private theorem finite_dual : Finite (Module.Dual (ZMod 2) E) :=
  Finite.of_injective (DFunLike.coe : Module.Dual (ZMod 2) E → (E → ZMod 2))
    DFunLike.coe_injective

private theorem rtg_trans_tg' {β : Type*} {r : β → β → Prop} {a b c : β}
    (h₁ : Relation.ReflTransGen r a b) (h₂ : Relation.TransGen r b c) :
    Relation.TransGen r a c := by
  induction h₁ using Relation.ReflTransGen.head_induction_on with
  | refl => exact h₂
  | head hab _ ih => exact .head hab ih

/-- Complementary query list of length `m - finrank (P.pre t)` attached to a shallow sink `t`. -/
noncomputable def leafExtList (P : LinearBP E α V) (m : ℕ) (t : V) :
    List (Module.Dual (ZMod 2) E) :=
  match P.label t with
  | .query _ _ _ => []
  | .sink _ =>
    have : Finite (Module.Dual (ZMod 2) E) := finite_dual
    have : Module.Finite (ZMod 2) (Module.Dual (ZMod 2) E) := Module.Finite.of_finite
    ((exists_compl_basis_list (le_top : P.pre t ≤ ⊤)).choose).take
      (m - Module.finrank (ZMod 2) (P.pre t))

private theorem leafExtList_query {P : LinearBP E α V} {m : ℕ} {t z o : V}
    {q : Module.Dual (ZMod 2) E} (hl : P.label t = .query q z o) :
    leafExtList P m t = [] := by
  simp [leafExtList, hl]

private theorem leafExtList_query_elim {P : LinearBP E α V} {m : ℕ} {t z o : V}
    {q : Module.Dual (ZMod 2) E} (hl : P.label t = .query q z o)
    (j : Fin (leafExtList P m t).length) : False := by
  have hlen : (leafExtList P m t).length = 0 := by rw [leafExtList_query hl]; rfl
  have hlt := j.isLt
  omega

private theorem leafExtList_spec {P : LinearBP E α V} {m : ℕ} (hm : m ≤ Module.finrank (ZMod 2) E)
    {t : V} {a : α} (hl : P.label t = .sink a) :
    let l := leafExtList P m t
    l.length = m - Module.finrank (ZMod 2) (P.pre t) ∧
    Disjoint (P.pre t) (Submodule.span (ZMod 2) {r | r ∈ l}) ∧
    LinearIndependent (ZMod 2) (fun i : Fin l.length ↦ l[i]) := by
  have : Module.Finite (ZMod 2) E := Module.Finite.of_finite
  have : Finite (Module.Dual (ZMod 2) E) := finite_dual
  have : Module.Finite (ZMod 2) (Module.Dual (ZMod 2) E) := Module.Finite.of_finite
  let fullL := (exists_compl_basis_list (le_top : P.pre t ≤ ⊤)).choose
  have hspec := (exists_compl_basis_list (le_top : P.pre t ≤ ⊤)).choose_spec
  have hfull_len : fullL.length + Module.finrank (ZMod 2) (P.pre t) =
      Module.finrank (ZMod 2) E := by
    have htop : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) =
        Module.finrank (ZMod 2) E := by
      rw [finrank_top, Subspace.dual_finrank_eq]
    exact hspec.2.2.2.2.trans htop
  have hl_eq : leafExtList P m t = fullL.take (m - Module.finrank (ZMod 2) (P.pre t)) := by
    simp [leafExtList, hl, fullL]
  have hlen : (leafExtList P m t).length = m - Module.finrank (ZMod 2) (P.pre t) := by
    rw [hl_eq, List.length_take]; omega
  refine ⟨hlen, ?_, ?_⟩
  · rw [hl_eq]
    refine Disjoint.mono_right ?_ hspec.2.2.1
    exact Submodule.span_mono fun r hr ↦ List.mem_of_mem_take hr
  · let emb : Fin (leafExtList P m t).length → Fin fullL.length := fun i ↦ ⟨i.1, by omega⟩
    have hemb : Function.Injective emb :=
      fun i j h ↦ Fin.ext (by simpa [emb] using congrArg Fin.val h)
    have hfun : (fun i : Fin (leafExtList P m t).length ↦ (leafExtList P m t)[i]) =
        (fun j : Fin fullL.length ↦ fullL[j]) ∘ emb := by
      funext i
      have hget : (leafExtList P m t)[i.1]'(i.isLt) =
          (fullL.take (m -
            Module.finrank (ZMod 2) (P.pre t)))[i.1]'(by rw [← hl_eq]; exact i.isLt) := by
        congr 1
      simpa [emb, List.getElem_take] using hget
    rw [hfun]
    exact hspec.2.2.2.1.comp emb hemb

/-- Vertex type for `P.extendToDepth m`: original vertices plus `m - finrank (P.pre t)` multipath
nodes attached to each shallow sink `t`. -/
abbrev ExtVert (P : LinearBP E α V) (m : ℕ) : Type _ :=
  V ⊕ (Σ t : V, Fin (leafExtList P m t).length)

private noncomputable def extLabel (P : LinearBP E α V) (m : ℕ) :
    ExtVert P m → NodeKind E (ExtVert P m) α
  | .inl u =>
    match P.label u with
    | .query q z o => .query q (.inl z) (.inl o)
    | .sink a =>
      if h : 0 < (leafExtList P m u).length then
        .query (leafExtList P m u)[0] (.inr ⟨u, ⟨0, h⟩⟩) (.inr ⟨u, ⟨0, h⟩⟩)
      else .sink a
  | .inr ⟨t, j⟩ =>
    match P.label t with
    | .query _ _ _ =>
      -- unreachable since leafExtList is empty on query nodes
      .query 0 (.inl t) (.inl t)
    | .sink a =>
      if h' : j.1 + 1 < (leafExtList P m t).length then
        .query (leafExtList P m t)[j.1 + 1] (.inr ⟨t, ⟨j.1 + 1, h'⟩⟩) (.inr ⟨t, ⟨j.1 + 1, h'⟩⟩)
      else .sink a

private def ExtLt (P : LinearBP E α V) (m : ℕ) : ExtVert P m → ExtVert P m → Prop
  | .inl u, .inl v => Relation.TransGen (HasEdge P.label) u v
  | .inl u, .inr ⟨t, _⟩ => Relation.ReflTransGen (HasEdge P.label) u t
  | .inr _, .inl _ => False
  | .inr ⟨t, j⟩, .inr ⟨t', j'⟩ => t = t' ∧ j.1 < j'.1

private theorem extLt_irrefl (P : LinearBP E α V) (m : ℕ) (x : ExtVert P m) : ¬ ExtLt P m x x := by
  rcases x with u | ⟨t, j⟩
  · exact P.acyclic u
  · rintro ⟨_, hlt⟩; exact Nat.lt_irrefl _ hlt

private theorem extLt_trans (P : LinearBP E α V) (m : ℕ) {x y z : ExtVert P m}
    (hxy : ExtLt P m x y) (hyz : ExtLt P m y z) : ExtLt P m x z := by
  rcases x with u | ⟨t, j⟩ <;> rcases y with v | ⟨t', j'⟩ <;> rcases z with w | ⟨t'', j''⟩
  · exact hxy.trans hyz
  · exact hxy.to_reflTransGen.trans hyz
  · exact hyz.elim
  · rcases hyz with ⟨rfl, _⟩; exact hxy
  · exact hxy.elim
  · exact hxy.elim
  · exact hyz.elim
  · rcases hxy with ⟨rfl, h1⟩; rcases hyz with ⟨rfl, h2⟩; exact ⟨rfl, h1.trans h2⟩

private theorem extLt_of_hasEdge (P : LinearBP E α V) (m : ℕ) {x y : ExtVert P m}
    (h : HasEdge (extLabel P m) x y) : ExtLt P m x y := by
  rcases h with ⟨q, z', o', hl, hmem⟩
  rcases x with u | ⟨t, j⟩
  · simp only [extLabel] at hl
    cases hlu : P.label u with
    | query q₀ z₀ o₀ =>
      simp only [hlu] at hl
      injection hl with hq hz ho; subst hq; subst hz; subst ho
      rcases hmem with rfl | rfl
      · exact Relation.TransGen.single ⟨q₀, z₀, o₀, hlu, Or.inl rfl⟩
      · exact Relation.TransGen.single ⟨q₀, z₀, o₀, hlu, Or.inr rfl⟩
    | sink a =>
      simp only [hlu] at hl
      split_ifs at hl with h0
      injection hl with _ hz ho; subst hz; subst ho
      rcases hmem with rfl | rfl <;> exact Relation.ReflTransGen.refl
  · simp only [extLabel] at hl
    cases hlt : P.label t with
    | query q₀ z₀ o₀ => exact (leafExtList_query_elim hlt j).elim
    | sink a =>
      simp only [hlt] at hl
      split_ifs at hl with h'
      injection hl with _ hz ho; subst hz; subst ho
      rcases hmem with rfl | rfl <;> exact ⟨rfl, Nat.lt_succ_self _⟩

private theorem extLt_of_transGen (P : LinearBP E α V) (m : ℕ) {x y : ExtVert P m}
    (h : Relation.TransGen (HasEdge (extLabel P m)) x y) : ExtLt P m x y := by
  induction h with
  | single he => exact extLt_of_hasEdge P m he
  | tail _ he ih => exact extLt_trans P m ih (extLt_of_hasEdge P m he)

private theorem ext_reach_inr (P : LinearBP E α V) (m : ℕ) (t : V)
    (j : Fin (leafExtList P m t).length) :
    Relation.ReflTransGen (HasEdge (extLabel P m)) (.inl t) (.inr ⟨t, j⟩) := by
  have hbase : ∀ (k : ℕ) (hk : k < (leafExtList P m t).length),
      Relation.ReflTransGen (HasEdge (extLabel P m)) (.inl t) (.inr ⟨t, ⟨k, hk⟩⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      cases hlt : P.label t with
      | query q z o => rw [leafExtList_query hlt] at hk; simp at hk
      | sink a =>
        have hl' : extLabel P m (.inl t) =
            .query (leafExtList P m t)[0] (.inr ⟨t, ⟨0, hk⟩⟩) (.inr ⟨t, ⟨0, hk⟩⟩) := by
          simp [extLabel, hlt, hk]
        exact .single ⟨(leafExtList P m t)[0], _, _, hl', Or.inl rfl⟩
    | succ k ih =>
      intro hk
      have hk0 : k < (leafExtList P m t).length := Nat.lt_of_succ_lt hk
      cases hlt : P.label t with
      | query q z o => rw [leafExtList_query hlt] at hk; simp at hk
      | sink a =>
        have hl' : extLabel P m (.inr ⟨t, ⟨k, hk0⟩⟩) =
            .query (leafExtList P m t)[k + 1] (.inr ⟨t, ⟨k + 1, hk⟩⟩) (.inr ⟨t, ⟨k + 1, hk⟩⟩) := by
          simp [extLabel, hlt, hk]
        have hstep : HasEdge (extLabel P m) (.inr ⟨t, ⟨k, hk0⟩⟩) (.inr ⟨t, ⟨k + 1, hk⟩⟩) :=
          ⟨(leafExtList P m t)[k + 1], _, _, hl', Or.inl rfl⟩
        exact (ih hk0).tail hstep
  exact hbase j.1 j.2

/-- Extending every shallow sink of `P` (with `finrank (P.pre t) < m`) by a dummy multipath so
that every sink reaches depth at least `m`. -/
noncomputable def extendToDepth (P : LinearBP E α V) (m : ℕ) :
    LinearBP E α (ExtVert P m) where
  source := .inl P.source
  label := extLabel P m
  acyclic x hx := extLt_irrefl P m x (extLt_of_transGen P m hx)
  reachable x := by
    have hinl : ∀ v : V,
        Relation.ReflTransGen (HasEdge (extLabel P m)) (.inl P.source) (.inl v) := by
      intro v
      induction P.reachable v with
      | refl => exact .refl
      | tail _ he ih =>
        rcases he with ⟨q, z, o, hl, hmem⟩
        refine ih.tail ⟨q, .inl z, .inl o, by simp [extLabel, hl], ?_⟩
        rcases hmem with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
    rcases x with v | ⟨t, j⟩
    · exact hinl v
    · exact (hinl t).trans (ext_reach_inr P m t j)

private theorem extendToDepth_evalFrom_inr [Finite V] (P : LinearBP E α V) (m : ℕ)
    {t : V} {a : α} (hlt : P.label t = .sink a) (x : E) :
    ∀ (k : ℕ) (hk : k < (leafExtList P m t).length),
      (P.extendToDepth m).evalFrom (.inr ⟨t, ⟨k, hk⟩⟩) x = a := by
  intro k hk
  induction hd : (leafExtList P m t).length - 1 - k generalizing k with
  | zero =>
    have hnot : ¬ k + 1 < (leafExtList P m t).length := by omega
    have hl : (P.extendToDepth m).label (.inr ⟨t, ⟨k, hk⟩⟩) = .sink a := by
      simp [extendToDepth, extLabel, hlt, hnot]
    rw [evalFrom_sink _ hl]
  | succ d ih =>
    have hlt' : k + 1 < (leafExtList P m t).length := by omega
    have hl : (P.extendToDepth m).label (.inr ⟨t, ⟨k, hk⟩⟩) =
        .query (leafExtList P m t)[k + 1] (.inr ⟨t, ⟨k + 1, hlt'⟩⟩) (.inr ⟨t, ⟨k + 1, hlt'⟩⟩) := by
      simp [extendToDepth, extLabel, hlt, hlt']
    rw [evalFrom_query _ hl]
    simp only [ite_self]
    exact ih (k + 1) hlt' (by omega)

/-- `P.extendToDepth m` computes the same function as `P`. -/
theorem extendToDepth_eval [Finite V] (P : LinearBP E α V) (m : ℕ) (x : E) :
    (P.extendToDepth m).eval x = P.eval x := by
  rw [eval_def, eval_def]
  suffices h : ∀ u : V, (P.extendToDepth m).evalFrom (.inl u) x = P.evalFrom u x from h P.source
  intro u
  induction u using P.wf_revEdge.induction with
  | h u ih =>
    cases hl : P.label u with
    | sink a =>
      by_cases hlen : 0 < (leafExtList P m u).length
      · have hl' : (P.extendToDepth m).label (.inl u) =
            .query (leafExtList P m u)[0] (.inr ⟨u, ⟨0, hlen⟩⟩) (.inr ⟨u, ⟨0, hlen⟩⟩) := by
          simp [extendToDepth, extLabel, hl, hlen]
        rw [evalFrom_query _ hl', evalFrom_sink _ hl]
        simp only [ite_self]
        exact extendToDepth_evalFrom_inr P m hl x 0 hlen
      · have hl' : (P.extendToDepth m).label (.inl u) = .sink a := by
          simp [extendToDepth, extLabel, hl, hlen]
        rw [evalFrom_sink _ hl', evalFrom_sink _ hl]
    | query q z o =>
      have hl' : (P.extendToDepth m).label (.inl u) = .query q (.inl z) (.inl o) := by
        simp [extendToDepth, extLabel, hl]
      rw [evalFrom_query _ hl', evalFrom_query _ hl]
      split_ifs
      · exact ih z ⟨q, z, o, hl, Or.inl rfl⟩
      · exact ih o ⟨q, z, o, hl, Or.inr rfl⟩

/-- At every original vertex `Sum.inl v`, `(P.extendToDepth m).pre (.inl v) = P.pre v`. -/
theorem extendToDepth_pre_inl (P : LinearBP E α V) (m : ℕ) (v : V) :
    (P.extendToDepth m).pre (.inl v) = P.pre v := by
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro r ⟨x, z', o', hlx, htr⟩
    have hlt := extLt_of_transGen P m htr
    rcases x with u | ⟨t, j⟩
    · simp only [extendToDepth, extLabel] at hlx
      cases hlu : P.label u with
      | query q₀ z₀ o₀ =>
        simp only [hlu] at hlx
        injection hlx with hr; subst hr
        exact Submodule.subset_span ⟨u, z₀, o₀, hlu, hlt⟩
      | sink a =>
        -- A sink u in P cannot have `TransGen (HasEdge P.label) u v`
        rcases Relation.TransGen.head'_iff.mp hlt with ⟨w, ⟨q, z, o, hlu', _⟩, _⟩
        rw [hlu] at hlu'; cases hlu'
    · exact hlt.elim
  · refine Submodule.span_le.mpr ?_
    rintro q ⟨u, z, o, hlu, huv⟩
    have htr : Relation.TransGen (HasEdge (P.extendToDepth m).label) (.inl u) (.inl v) := by
      induction huv with
      | single he =>
        rcases he with ⟨q', z', o', hl', hmem⟩
        refine .single ⟨q', .inl z', .inl o', by simp [extendToDepth, extLabel, hl'], ?_⟩
        rcases hmem with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      | tail _ he ih =>
        rcases he with ⟨q', z', o', hl', hmem⟩
        refine ih.tail ⟨q', .inl z', .inl o', by simp [extendToDepth, extLabel, hl'], ?_⟩
        rcases hmem with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
    exact Submodule.subset_span ⟨.inl u, .inl z, .inl o, by simp [extendToDepth, extLabel, hlu],
      htr⟩

/-- At every leaf-extension vertex `Sum.inr ⟨t, j⟩`, `(P.extendToDepth m).pre` equals `P.pre t`
joined with the first `j + 1` queries of `leafExtList P m t`. -/
theorem extendToDepth_pre_inr (P : LinearBP E α V) (m : ℕ) (t : V)
    (j : Fin (leafExtList P m t).length) :
    (P.extendToDepth m).pre (.inr ⟨t, j⟩) =
      P.pre t ⊔ Submodule.span (ZMod 2)
        {r | ∃ i : Fin (leafExtList P m t).length, i.1 ≤ j.1 ∧ (leafExtList P m t)[i] = r} := by
  cases hlt : P.label t with
  | query q z o => exact (leafExtList_query_elim hlt j).elim
  | sink a =>
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro r ⟨x, z', o', hlx, htr⟩
      have hxt := extLt_of_transGen P m htr
      rcases x with u | ⟨t', k⟩
      · simp only [extendToDepth, extLabel] at hlx
        cases hlu : P.label u with
        | query q₀ z₀ o₀ =>
          simp only [hlu] at hlx
          injection hlx with hr; subst hr
          rcases Relation.ReflTransGen.cases_tail hxt with rfl | ⟨w, hrt, he⟩
          · rw [hlt] at hlu; cases hlu
          · exact Submodule.mem_sup_left
              (Submodule.subset_span ⟨u, z₀, o₀, hlu, rtg_trans_tg' hrt (.single he)⟩)
        | sink a' =>
          simp only [hlu] at hlx
          split_ifs at hlx with h0
          injection hlx with hr; subst hr
          rcases Relation.ReflTransGen.cases_head hxt with rfl | ⟨w, ⟨_, _, _, hlu', _⟩, _⟩
          · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨0, h0⟩, Nat.zero_le _, rfl⟩)
          · rw [hlu] at hlu'; cases hlu'
      · rcases hxt with ⟨rfl, hkj⟩
        simp only [extendToDepth, extLabel, hlt] at hlx
        split_ifs at hlx with hk1
        injection hlx with hr; subst hr
        exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨k.1 + 1, hk1⟩, hkj, rfl⟩)
    · refine sup_le ?_ ?_
      · rw [← extendToDepth_pre_inl P m t]
        exact pre_mono_reflTransGen (ext_reach_inr P m t j)
      · refine Submodule.span_le.mpr ?_
        rintro r ⟨i, hij, rfl⟩
        have hstep : ∀ (a c : ℕ) (hc : c < (leafExtList P m t).length) (hac : a < c),
            Relation.TransGen (HasEdge (P.extendToDepth m).label)
              (.inr ⟨t, ⟨a, lt_trans hac hc⟩⟩) (.inr ⟨t, ⟨c, hc⟩⟩) := by
          intro a c hc hac
          induction hd : c - a - 1 generalizing a with
          | zero =>
            have hca : a + 1 = c := by omega
            have hlt' : a + 1 < (leafExtList P m t).length := hca ▸ hc
            have hfin : (⟨a + 1, hlt'⟩ : Fin (leafExtList P m t).length) = ⟨c, hc⟩ := Fin.ext hca
            have hl' : (P.extendToDepth m).label (.inr ⟨t, ⟨a, lt_trans hac hc⟩⟩) =
                .query (leafExtList P m t)[a + 1] (.inr ⟨t, ⟨a + 1, hlt'⟩⟩)
                  (.inr ⟨t, ⟨a + 1, hlt'⟩⟩) := by
              simp [extendToDepth, extLabel, hlt, hlt']
            exact .single ⟨(leafExtList P m t)[a + 1], _, _, hl', Or.inl (by rw [hfin])⟩
          | succ d ihd =>
            have hlt' : a + 1 < (leafExtList P m t).length := by omega
            have hl' : (P.extendToDepth m).label (.inr ⟨t, ⟨a, lt_trans hac hc⟩⟩) =
                .query (leafExtList P m t)[a + 1] (.inr ⟨t, ⟨a + 1, hlt'⟩⟩)
                  (.inr ⟨t, ⟨a + 1, hlt'⟩⟩) := by
              simp [extendToDepth, extLabel, hlt, hlt']
            have he : HasEdge (P.extendToDepth m).label (.inr ⟨t, ⟨a, lt_trans hac hc⟩⟩)
                (.inr ⟨t, ⟨a + 1, hlt'⟩⟩) :=
              ⟨(leafExtList P m t)[a + 1], _, _, hl', Or.inl rfl⟩
            exact .head he (ihd (a + 1) (by omega) (by omega))
        cases hi : i.1 with
        | zero =>
          have h0 : 0 < (leafExtList P m t).length := lt_of_le_of_lt (Nat.zero_le _) j.isLt
          have htr : Relation.TransGen (HasEdge (P.extendToDepth m).label)
              (.inl t) (.inr ⟨t, j⟩) := by
            rcases Relation.ReflTransGen.cases_head (ext_reach_inr P m t j) with heq | ⟨w, hw, hrt⟩
            · cases heq
            · exact .head' hw hrt
          have hget : (leafExtList P m t)[i] = (leafExtList P m t)[0] := by simp [hi]
          rw [hget]
          have hl' : (P.extendToDepth m).label (.inl t) =
              .query (leafExtList P m t)[0] (.inr ⟨t, ⟨0, h0⟩⟩) (.inr ⟨t, ⟨0, h0⟩⟩) := by
            simp [extendToDepth, extLabel, hlt, h0]
          exact Submodule.subset_span ⟨.inl t, _, _, hl', htr⟩
        | succ k =>
          have hklt : k < j.1 := by omega
          have hklen : k < (leafExtList P m t).length := lt_trans hklt j.isLt
          have hk1 : k + 1 < (leafExtList P m t).length := by omega
          have htr := hstep k j.1 j.isLt hklt
          have hget : (leafExtList P m t)[i] = (leafExtList P m t)[k + 1] := by simp [hi]
          rw [hget]
          have hl' : (P.extendToDepth m).label (.inr ⟨t, ⟨k, hklen⟩⟩) =
              .query (leafExtList P m t)[k + 1] (.inr ⟨t, ⟨k + 1, hk1⟩⟩)
                (.inr ⟨t, ⟨k + 1, hk1⟩⟩) := by
            simp [extendToDepth, extLabel, hlt, hk1]
          exact Submodule.subset_span ⟨.inr ⟨t, ⟨k, hklen⟩⟩, _, _, hl', htr⟩

/-- `P.extendToDepth m` is weakly read-once whenever `P` is weakly read-once and `m ≤ finrank E`. -/
theorem extendToDepth_isWeaklyReadOnce {P : LinearBP E α V} (hP : P.IsWeaklyReadOnce)
    {m : ℕ} (hm : m ≤ Module.finrank (ZMod 2) E) :
    (P.extendToDepth m).IsWeaklyReadOnce := by
  intro x r z' o' hlx
  rcases x with u | ⟨t, j⟩
  · rw [extendToDepth_pre_inl]
    simp only [extendToDepth, extLabel] at hlx
    cases hlu : P.label u with
    | query q₀ z₀ o₀ =>
      simp only [hlu] at hlx
      injection hlx with hr; subst hr
      exact hP u q₀ z₀ o₀ hlu
    | sink a =>
      simp only [hlu] at hlx
      split_ifs at hlx with h0
      injection hlx with hr; subst hr
      have hspec := leafExtList_spec hm hlu
      intro hmem
      have hmem_span : (leafExtList P m u)[0] ∈
          Submodule.span (ZMod 2) {s | s ∈ leafExtList P m u} :=
        Submodule.subset_span (List.getElem_mem h0)
      have hzero : (leafExtList P m u)[0] = 0 :=
        Submodule.disjoint_def.mp hspec.2.1 _ hmem hmem_span
      exact hspec.2.2.ne_zero ⟨0, h0⟩ hzero
  · simp only [extendToDepth, extLabel] at hlx
    cases hlt : P.label t with
    | query q₀ z₀ o₀ => exact (leafExtList_query_elim hlt j).elim
    | sink a =>
      simp only [hlt] at hlx
      split_ifs at hlx with hj1
      injection hlx with hr; subst hr
      rw [extendToDepth_pre_inr]
      have hspec := leafExtList_spec hm hlt
      have hset : {s | ∃ i : Fin (leafExtList P m t).length, i.1 ≤ j.1 ∧
          (leafExtList P m t)[i] = s} =
          {s | ∃ i : Fin (leafExtList P m t).length, i.1 < j.1 + 1 ∧
            (leafExtList P m t)[i] = s} := by
        ext s; simp only [Set.mem_ofPred, Nat.lt_succ_iff]
      rw [hset]
      exact not_mem_sup_prefix_of_disjoint hspec.2.1 hspec.2.2 ⟨j.1 + 1, hj1⟩

/-- `P.extendToDepth m` is full whenever `P` is full. -/
theorem extendToDepth_isFull {P : LinearBP E α V} (hfull : P.IsFull) (m : ℕ) :
    (P.extendToDepth m).IsFull := by
  have hlift : ∀ {u v : V} (p : (P.extendToDepth m).Path (.inl u) (.inl v)),
      ∃ p₀ : P.Path u v, p₀.queries = p.queries := by
    intro u v p
    -- No edge exits `.inr` back to `.inl`, so every vertex on `p` is `.inl _`
    have haux : ∀ {a b : ExtVert P m} (q : (P.extendToDepth m).Path a b),
        ∀ u₀ v₀, a = .inl u₀ → b = .inl v₀ → ∃ p₀ : P.Path u₀ v₀, p₀.queries = q.queries := by
      intro a b q
      induction q with
      | nil x =>
        intro u₀ v₀ ha hb; subst ha; injection hb with h; subst h; exact ⟨.nil u₀, by simp⟩
      | @cons a w b z' o' r hl bit hw rest ih =>
        intro u₀ v₀ ha hb; subst ha
        have hl' := hl
        simp only [extendToDepth, extLabel] at hl'
        cases hlu : P.label u₀ with
        | query q₀ z₀ o₀ =>
          simp only [hlu] at hl'
          injection hl' with hr hz ho; subst hr; subst hz; subst ho
          have hw' : w = .inl (if bit = 0 then z₀ else o₀) := by split_ifs at hw ⊢ <;> exact hw
          obtain ⟨p₀, hp₀⟩ := ih (if bit = 0 then z₀ else o₀) v₀ hw' hb
          exact ⟨.cons hlu bit rfl p₀, by simp [hp₀]⟩
        | sink a' =>
          simp only [hlu] at hl'
          split_ifs at hl' with h0
          injection hl' with _ hz ho; subst hz; subst ho
          have hw' : w = .inr ⟨u₀, ⟨0, h0⟩⟩ := by split_ifs at hw <;> exact hw
          subst hw'; subst hb
          have hrt := rest.toReflTransGen
          rcases Relation.ReflTransGen.cases_head hrt with heq | ⟨y, hy, hrt'⟩
          · cases heq
          · exact (extLt_of_transGen P m (.head' hy hrt')).elim
    exact haux p u v rfl rfl
  have hinl : ∀ (v : V) (p : (P.extendToDepth m).Path (P.extendToDepth m).source (.inl v)),
      p.querySpace = (P.extendToDepth m).pre (.inl v) := by
    intro v p
    obtain ⟨p₀, hp₀⟩ := hlift p
    rw [extendToDepth_pre_inl, ← hfull v p₀, Path.querySpace_eq_span, Path.querySpace_eq_span,
      hp₀]
    rfl
  -- Now prove for all vertices including `.inr ⟨t, j⟩`
  intro x p
  rcases x with v | ⟨t, j⟩
  · exact hinl v p
  · refine le_antisymm p.querySpace_le_pre ?_
    -- Split `p` at `.inl t`: since all edges into `.inr ⟨t, _⟩` come through `.inl t`,
    -- induct on the path to collect all queries on `t`'s multipath
    have hsplit : ∀ {a b : ExtVert P m} (q : (P.extendToDepth m).Path a b),
        ∀ u₀, a = .inl u₀ → b = .inr ⟨t, j⟩ →
        ∃ (p₀ : (P.extendToDepth m).Path (.inl u₀) (.inl t)),
          p₀.querySpace ≤ q.querySpace ∧
          ∀ i : Fin (leafExtList P m t).length, i.1 ≤ j.1 →
            (leafExtList P m t)[i] ∈ q.querySpace := by
      intro a b q
      induction q with
      | nil _ => intro _ ha hb; rw [ha] at hb; cases hb
      | @cons a w b z' o' r hl bit hw rest ih =>
        intro u₀ ha hb; subst ha; subst hb
        have hl' := hl
        simp only [extendToDepth, extLabel] at hl'
        cases hlu : P.label u₀ with
        | query q₀ z₀ o₀ =>
          simp only [hlu] at hl'
          injection hl' with hr hz ho; subst hr; subst hz; subst ho
          have hw' : w = .inl (if bit = 0 then z₀ else o₀) := by split_ifs at hw ⊢ <;> exact hw
          obtain ⟨p₀, hp₀le, hidx⟩ := ih (if bit = 0 then z₀ else o₀) hw' rfl
          subst hw'
          have hcons_le : rest.querySpace ≤ (Path.cons hl bit hw rest).querySpace := by
            rw [Path.querySpace_cons]; exact le_sup_right
          refine ⟨.cons hl bit hw p₀, ?_, fun i hi ↦ hcons_le (hidx i hi)⟩
          rw [Path.querySpace_cons, Path.querySpace_cons]
          exact sup_le_sup_left hp₀le _
        | sink a' =>
          simp only [hlu] at hl'
          split_ifs at hl' with h0
          injection hl' with hr hz ho; subst hr; subst hz; subst ho
          have hw' : w = .inr ⟨u₀, ⟨0, h0⟩⟩ := by split_ifs at hw <;> exact hw
          subst hw'
          have hu_eq : u₀ = t := by
            rcases Relation.ReflTransGen.cases_head rest.toReflTransGen with heq | ⟨y, hy, hrt⟩
            · cases heq; rfl
            · exact (extLt_of_transGen P m (.head' hy hrt)).1
          subst hu_eq
          refine ⟨.nil (Sum.inl u₀), by simp, ?_⟩
          -- Collect all indices `0 ≤ i ≤ j` along `rest` from `⟨0, h0⟩` to `j`
          have hchain : ∀ (k : Fin (leafExtList P m u₀).length)
              (rp : (P.extendToDepth m).Path (.inr ⟨u₀, k⟩) (.inr ⟨u₀, j⟩))
              (i : Fin (leafExtList P m u₀).length),
              k.1 < i.1 → i.1 ≤ j.1 → (leafExtList P m u₀)[i] ∈ rp.querySpace := by
            intro k rp
            generalize hx : (Sum.inr ⟨u₀, k⟩ : ExtVert P m) = start at rp
            generalize hy : (Sum.inr ⟨u₀, j⟩ : ExtVert P m) = fin at rp
            induction rp generalizing k with
            | nil _ =>
              intro i hki hij
              cases hx.trans hy.symm
              omega
            | @cons a₁ w₁ b₁ z₁ o₁ r₁ hl₁ bit₁ hw₁ rest₁ ih₁ =>
              intro i hki hij
              subst hx; subst hy
              have hl₁' := hl₁
              simp only [extendToDepth, extLabel, hlu] at hl₁'
              split_ifs at hl₁' with hk1
              injection hl₁' with hr₁ hz₁ ho₁; subst hr₁; subst hz₁; subst ho₁
              have hw₁' : w₁ = .inr ⟨u₀, ⟨k.1 + 1, hk1⟩⟩ := by split_ifs at hw₁ <;> exact hw₁
              by_cases hik : i.1 = k.1 + 1
              · have hget : (leafExtList P m u₀)[i] = (leafExtList P m u₀)[k.1 + 1] := by
                  simp [hik]
                rw [hget, Path.querySpace_cons]
                exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))
              · have hgt : k.1 + 1 < i.1 := by omega
                have hmem := ih₁ ⟨k.1 + 1, hk1⟩ hw₁'.symm rfl i hgt hij
                rw [Path.querySpace_cons]
                exact Submodule.mem_sup_right hmem
          intro i hij
          by_cases hi0 : i.1 = 0
          · have hget : (leafExtList P m u₀)[i] = (leafExtList P m u₀)[0] := by simp [hi0]
            rw [hget, Path.querySpace_cons]
            exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))
          · have hmem := hchain ⟨0, h0⟩ rest i (by dsimp; omega) hij
            rw [Path.querySpace_cons]
            exact Submodule.mem_sup_right hmem
    obtain ⟨p₀, hp₀le, hidx⟩ := hsplit p P.source rfl rfl
    rw [extendToDepth_pre_inr]
    refine sup_le ?_ (Submodule.span_le.mpr fun _ ⟨i, hij, hi⟩ ↦ hi ▸ hidx i hij)
    rw [← extendToDepth_pre_inl P m t, ← hinl t p₀]
    exact hp₀le

/-- `P.extendToDepth m` preserves `IsEffectivelyStronglyReadOnce`. -/
theorem extendToDepth_isEffectivelyStronglyReadOnce {P : LinearBP E α V}
    (hP : P.IsEffectivelyStronglyReadOnce) {m : ℕ} (hm : m ≤ Module.finrank (ZMod 2) E) :
    (P.extendToDepth m).IsEffectivelyStronglyReadOnce := by
  refine ⟨extendToDepth_isWeaklyReadOnce hP.1 hm, fun x ↦ ?_⟩
  rcases x with v | ⟨t, j⟩
  · rw [extendToDepth_pre_inl]
    have hpost : (P.extendToDepth m).effectivePost (.inl v) ≤ P.effectivePost v := by
      refine Submodule.span_le.mpr ?_
      rintro r ⟨y, z', o', hly, hne, hrt⟩
      rcases y with u | ⟨t', k⟩
      · simp only [extendToDepth, extLabel] at hly
        cases hlu : P.label u with
        | query q₀ z₀ o₀ =>
          simp only [hlu] at hly
          injection hly with hr hz ho; subst hr; subst hz; subst ho
          have hne₀ : z₀ ≠ o₀ := fun heq ↦ hne (congrArg Sum.inl heq)
          have hvu : Relation.ReflTransGen (HasEdge P.label) v u := by
            rcases Relation.ReflTransGen.cases_head hrt with heq | ⟨w, hw, hrt'⟩
            · cases heq; exact .refl
            · exact (extLt_of_transGen P m (.head' hw hrt')).to_reflTransGen
          exact Submodule.subset_span ⟨u, z₀, o₀, hlu, hne₀, hvu⟩
        | sink a =>
          simp only [hlu] at hly
          split_ifs at hly with h0
          injection hly with _ hz ho; subst hz; subst ho; exact (hne rfl).elim
      · simp only [extendToDepth, extLabel] at hly
        cases hlt' : P.label t' with
        | query q₀ z₀ o₀ => exact (leafExtList_query_elim hlt' k).elim
        | sink a =>
          simp only [hlt'] at hly
          split_ifs at hly with hk1
          injection hly with _ hz ho; subst hz; subst ho; exact (hne rfl).elim
    exact eq_bot_iff.mpr ((inf_le_inf_left _ hpost).trans (le_of_eq (hP.2 v)))
  · have hpost : (P.extendToDepth m).effectivePost (.inr ⟨t, j⟩) = ⊥ := by
      rw [eq_bot_iff]
      refine Submodule.span_le.mpr ?_
      rintro r ⟨y, z', o', hly, hne, hrt⟩
      rcases y with u | ⟨t', k⟩
      · rcases Relation.ReflTransGen.cases_head hrt with heq | ⟨w, hw, hrt'⟩
        · cases heq
        · exact (extLt_of_transGen P m (.head' hw hrt')).elim
      · simp only [extendToDepth, extLabel] at hly
        cases hlt' : P.label t' with
        | query q₀ z₀ o₀ => exact (leafExtList_query_elim hlt' k).elim
        | sink a =>
          simp only [hlt'] at hly
          split_ifs at hly with hk1
          injection hly with _ hz ho; subst hz; subst ho; exact (hne rfl).elim
    rw [hpost, inf_bot_eq]

/-- Every sink of `P.extendToDepth m` has `finrank (pre x) ≥ m`. -/
theorem extendToDepth_sink_finrank_ge {P : LinearBP E α V}
    {m : ℕ} (hm : m ≤ Module.finrank (ZMod 2) E)
    {x : ExtVert P m} {a : α} (hsink : (P.extendToDepth m).label x = .sink a) :
    m ≤ Module.finrank (ZMod 2) ((P.extendToDepth m).pre x) := by
  have : Module.Finite (ZMod 2) E := Module.Finite.of_finite
  have : Finite (Module.Dual (ZMod 2) E) := finite_dual
  have : Module.Finite (ZMod 2) (Module.Dual (ZMod 2) E) := Module.Finite.of_finite
  rcases x with u | ⟨t, j⟩
  · simp only [extendToDepth, extLabel] at hsink
    cases hlu : P.label u with
    | query _ _ _ => simp [hlu] at hsink
    | sink a' =>
      simp only [hlu] at hsink
      split_ifs at hsink with h0
      have hlen := (leafExtList_spec hm hlu).1
      rw [extendToDepth_pre_inl]
      omega
  · simp only [extendToDepth, extLabel] at hsink
    cases hlt : P.label t with
    | query _ _ _ => exact (leafExtList_query_elim hlt j).elim
    | sink a' =>
      simp only [hlt] at hsink
      split_ifs at hsink with hj1
      have hspec := leafExtList_spec hm hlt
      have hj_last : j.1 + 1 = (leafExtList P m t).length := by omega
      rw [extendToDepth_pre_inr]
      have hset : {r | ∃ i : Fin (leafExtList P m t).length, i.1 ≤ j.1 ∧
          (leafExtList P m t)[i] = r} = {r | r ∈ leafExtList P m t} := by
        ext r; simp only [Set.mem_ofPred, List.mem_iff_getElem]
        exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨i, hi, hr⟩ ↦ ⟨⟨i, hi⟩, by omega, hr⟩⟩
      rw [hset]
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq (P.pre t)
        (Submodule.span (ZMod 2) {r | r ∈ leafExtList P m t})
      rw [hspec.2.1.eq_bot, finrank_bot, add_zero] at hsum
      have hspan_dim : Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) {r | r ∈ leafExtList P m t}) =
          (leafExtList P m t).length := by
        rw [← list_range_eq_mem', finrank_span_eq_card hspec.2.2, Fintype.card_fin]
      rw [hsum, hspan_dim, hspec.1]
      omega

/-- In `P.extendToDepth m`, the layer of vertices at depth `m` injects into an antichain of `P`. -/
theorem extendToDepth_depthLayer_card_le [Fintype V] {P : LinearBP E α V}
    (hw : P.IsWeaklyReadOnce) (hfull : P.IsFull)
    {m : ℕ} (hm : m ≤ Module.finrank (ZMod 2) E)
    {K : ℕ} (hanti : ∀ A : Finset V, P.IsAntichain (A : Set V) → A.card ≤ K) :
    let layer := Finset.univ.filter (fun x : ExtVert P m ↦
      Module.finrank (ZMod 2) ((P.extendToDepth m).pre x) = m)
    layer.card ≤ K := by
  classical
  have : Module.Finite (ZMod 2) E := Module.Finite.of_finite
  have : Finite (Module.Dual (ZMod 2) E) := finite_dual
  have : Module.Finite (ZMod 2) (Module.Dual (ZMod 2) E) := Module.Finite.of_finite
  intro layer
  let proj : ExtVert P m → V := fun x ↦ match x with | .inl u => u | .inr ⟨t, _⟩ => t
  have hfin_inr : ∀ (t : V) (j : Fin (leafExtList P m t).length),
      Module.finrank (ZMod 2) ((P.extendToDepth m).pre (.inr ⟨t, j⟩)) =
        Module.finrank (ZMod 2) (P.pre t) + j.1 + 1 := by
    intro t j
    cases hlt : P.label t with
    | query _ _ _ => exact (leafExtList_query_elim hlt j).elim
    | sink a =>
      have hspec := leafExtList_spec hm hlt
      rw [extendToDepth_pre_inr]
      set W := Submodule.span (ZMod 2)
        {r | ∃ i : Fin (leafExtList P m t).length, i.1 ≤ j.1 ∧ (leafExtList P m t)[i] = r}
      have hdisj : Disjoint (P.pre t) W :=
        Disjoint.mono_right (Submodule.span_mono fun _ ⟨i, _,
          hi⟩ ↦ by subst hi; exact List.getElem_mem i.isLt)
          hspec.2.1
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq (P.pre t) W
      rw [hdisj.eq_bot, finrank_bot, add_zero] at hsum
      have hW_dim : Module.finrank (ZMod 2) W = j.1 + 1 := by
        let emb : Fin (j.1 + 1) → Fin (leafExtList P m t).length := fun i ↦ ⟨i.1, by omega⟩
        have hemb : Function.Injective emb :=
          fun i₁ i₂ h ↦ Fin.ext (by simpa [emb] using congrArg Fin.val h)
        have hli := hspec.2.2.comp emb hemb
        have hrange : Set.range ((fun i : Fin (leafExtList P m t).length ↦
            (leafExtList P m t)[i]) ∘ emb) =
            {r | ∃ i : Fin (leafExtList P m t).length, i.1 ≤ j.1 ∧ (leafExtList P m t)[i] = r} := by
          ext r; simp only [Set.mem_range, Function.comp_apply, Set.mem_ofPred, emb]
          refine ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i.1, by omega⟩, by dsimp; omega, hi⟩,
            fun ⟨i, hij, hi⟩ ↦ ⟨⟨i.1, by omega⟩, hi⟩⟩
        rw [show W = Submodule.span (ZMod 2) (Set.range ((fun i : Fin (leafExtList P m t).length ↦
            (leafExtList P m t)[i]) ∘ emb)) by rw [hrange], finrank_span_eq_card hli,
          Fintype.card_fin]
      rw [hsum, hW_dim]; omega
  have hinj : Set.InjOn proj (layer : Set (ExtVert P m)) := by
    intro x hx y hy hxy
    simp only [layer, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred] at hx hy
    rcases x with u | ⟨t, j⟩ <;> rcases y with v | ⟨t', k⟩
    · simp only [proj] at hxy; exact congrArg Sum.inl hxy
    · simp only [proj] at hxy; subst hxy
      rw [extendToDepth_pre_inl] at hx
      rw [hfin_inr] at hy
      omega
    · simp only [proj] at hxy; subst hxy
      rw [extendToDepth_pre_inl] at hy
      rw [hfin_inr] at hx
      omega
    · simp only [proj] at hxy; subst hxy
      rw [hfin_inr] at hx hy
      have hjk : j = k := Fin.ext (by omega)
      subst hjk; rfl
  have himg_anti : P.IsAntichain ((layer.image proj : Finset V) : Set V) := by
    intro u hu v hv huv
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu hv
    rcases hu with ⟨x, hx, rfl⟩; rcases hv with ⟨y, hy, rfl⟩
    simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have hlt := hfull.finrank_pre_lt_of_transGen hw huv
    have hproj_le : ∀ z ∈ layer, Module.finrank (ZMod 2) (P.pre (proj z)) ≤ m := by
      intro z hz
      simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rcases z with w | ⟨t, j⟩
      · rw [extendToDepth_pre_inl] at hz; simp [proj, hz]
      · rw [hfin_inr] at hz; simp only [proj]; omega
    rcases x with u₀ | ⟨t, j⟩
    · rw [extendToDepth_pre_inl] at hx
      have hvy := hproj_le y (by simp [layer, hy])
      simp only [proj] at hx hlt hvy
      omega
    · cases hlt_t : P.label t with
      | query _ _ _ => exact (leafExtList_query_elim hlt_t j).elim
      | sink a =>
        rcases Relation.TransGen.head'_iff.mp huv with ⟨w, ⟨q, z, o, hlt', _⟩, _⟩
        simp only [proj] at hlt'; rw [hlt_t] at hlt'; cases hlt'
  have hcard_eq := Finset.card_image_of_injOn hinj
  rw [← hcard_eq]
  exact hanti (layer.image proj) himg_anti

end ExtendToDepth

end LinearBP

attribute [nolint defsWithUnderscore]
  LinearBP.leafExtList LinearBP.ExtVert LinearBP.extendToDepth

end Papers.arxiv_2201_10997
