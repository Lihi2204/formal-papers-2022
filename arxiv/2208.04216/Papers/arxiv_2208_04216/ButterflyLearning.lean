module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramtin Afshar, Michael T. Goodrich, "Exact
   Learning of Multitrees and Almost-Trees Using Path Queries", arXiv:2208.04216,
   https://arxiv.org/abs/2208.04216. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2208_04216.ButterflyNetwork
public import Papers.arxiv_2208_04216.DirectedTrees
public import Papers.arxiv_2208_04216.Multitrees
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Learning of Butterfly Networks (`main.tex:607-659`)

This module formalizes Section 4.2 (the 10-step randomized butterfly-network learning algorithm
and Butterfly Learning Theorem, `main.tex:607-659`) of Afshar and Goodrich (`arXiv:2208.04216`).

## Main definitions

- `liftFreeMSubtype`, `reverseFreeM`: subset-lifting and oracle-reversing combinators on
  `Cslib.FreeM (PathQuery V) α`.
- `butterflySampleSize`, `ButterflyTape`, `butterflyTapePMF`: pre-sampled root/leaf subsets.
- `learnButterflyDet`, `learnButterflyAlg`: 10-step randomized butterfly learner
  (`main.tex:618-630`).

## Main results

- `thm_butterfly_learning`: **Butterfly Learning Theorem (`main.tex:632-659`)** — exact learning
  of any height-`h` butterfly network with probability at least `1 - 1 / |V|` using
  `O(2^(3h/2) h^2)` path queries.
-/

public section

namespace Papers.arxiv_2208_04216

open scoped ENNReal

section ButterflyLearning

/-- Lift a sequential path-query program on an induced subset `U : Finset V` to `V`. -/
def liftFreeMSubtype {V : Type} {U : Finset V} {α : Type} :
    Cslib.FreeM (PathQuery U) α → Cslib.FreeM (PathQuery V) α :=
  Cslib.FreeM.liftM fun
    | .ask u v => askPath u.1 v.1

theorem eval_liftFreeMSubtype {V : Type} {G : Digraph V} {U : Finset V}
    (hpf : IsPathFaithful G U) {α : Type} (p : Cslib.FreeM (PathQuery U) α) :
    Cslib.FreeM.eval (pathOracle G) (liftFreeMSubtype p) =
      Cslib.FreeM.eval (pathOracle (inducedDigraph G U)) p := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | ask u v =>
      change Cslib.FreeM.eval (pathOracle G)
        (askPath u.1 v.1 >>= fun b => liftFreeMSubtype (cont b)) = _
      rw [Cslib.FreeM.eval_bind, eval_askPath, (hpf u v).symm]
      exact ih (pathQuery (inducedDigraph G U) u v)

theorem countQueries_liftFreeMSubtype {V : Type} {G : Digraph V} {U : Finset V}
    (hpf : IsPathFaithful G U) {α : Type} (p : Cslib.FreeM (PathQuery U) α) :
    Cslib.FreeM.countQueries (pathOracle G) (liftFreeMSubtype p) =
      Cslib.FreeM.countQueries (pathOracle (inducedDigraph G U)) p := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | ask u v =>
      change Cslib.FreeM.countQueries (pathOracle G)
        (askPath u.1 v.1 >>= fun b => liftFreeMSubtype (cont b)) = _
      rw [Cslib.FreeM.countQueries_bind, countQueries_askPath, eval_askPath, (hpf u v).symm]
      rw [ih (pathQuery (inducedDigraph G U) u v)]
      rfl

/-- Reverse all path queries in a sequential `Cslib.FreeM` program. -/
def reverseFreeM {V : Type} {α : Type} :
    Cslib.FreeM (PathQuery V) α → Cslib.FreeM (PathQuery V) α :=
  Cslib.FreeM.liftM fun
    | .ask u v => askPath v u

theorem eval_reverseFreeM {V : Type} (G : Digraph V) {α : Type}
    (p : Cslib.FreeM (PathQuery V) α) :
    Cslib.FreeM.eval (pathOracle G) (reverseFreeM p) =
      Cslib.FreeM.eval (pathOracle (reverseDigraph G)) p := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | ask u v =>
      change Cslib.FreeM.eval (pathOracle G)
        (askPath v u >>= fun b => reverseFreeM (cont b)) = _
      rw [Cslib.FreeM.eval_bind, eval_askPath, ← pathQuery_reverse G u v]
      exact ih (pathQuery (reverseDigraph G) u v)

theorem countQueries_reverseFreeM {V : Type} (G : Digraph V) {α : Type}
    (p : Cslib.FreeM (PathQuery V) α) :
    Cslib.FreeM.countQueries (pathOracle G) (reverseFreeM p) =
      Cslib.FreeM.countQueries (pathOracle (reverseDigraph G)) p := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | ask u v =>
      change Cslib.FreeM.countQueries (pathOracle G)
        (askPath v u >>= fun b => reverseFreeM (cont b)) = _
      rw [Cslib.FreeM.countQueries_bind, countQueries_askPath, eval_askPath,
        ← pathQuery_reverse G u v]
      rw [ih (pathQuery (reverseDigraph G) u v)]
      rfl

/-- Query `path(u, w)` for all `w ∈ L` sequentially (`L.length` queries), returning descendants. -/
private def queryDescFreeM {V : Type} [DecidableEq V] (u : V) :
    List V → Cslib.FreeM (PathQuery V) (Finset V)
  | [] => pure ∅
  | w :: ws => do
      let b ← askPath u w
      let rest ← queryDescFreeM u ws
      pure (if b then insert w rest else rest)

private theorem eval_queryDescFreeM {V : Type} [DecidableEq V] (G : Digraph V) (u : V)
    (L : List V) :
    Cslib.FreeM.eval (pathOracle G) (queryDescFreeM u L) =
      L.toFinset.filter fun w => pathQuery G u w = true := by
  induction L with
  | nil => simp [queryDescFreeM]
  | cons w ws ih =>
    simp only [queryDescFreeM, Cslib.FreeM.eval_bind, eval_askPath, Cslib.FreeM.eval_pure, ih]
    ext x
    by_cases hb : pathQuery G u w = true
    · simp only [hb, ↓reduceIte, Finset.mem_insert, Finset.mem_filter, List.toFinset_cons]
      constructor
      · rintro (rfl | ⟨hx, hpx⟩)
        · exact ⟨Or.inl rfl, hb⟩
        · exact ⟨Or.inr hx, hpx⟩
      · rintro ⟨rfl | hx, hpx⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hpx⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter, List.toFinset_cons,
        Finset.mem_insert]
      constructor
      · rintro ⟨hx, hpx⟩; exact ⟨Or.inr hx, hpx⟩
      · rintro ⟨rfl | hx, hpx⟩
        · exact absurd hpx hb
        · exact ⟨hx, hpx⟩

private theorem countQueries_queryDescFreeM {V : Type} [DecidableEq V] (G : Digraph V) (u : V)
    (L : List V) :
    Cslib.FreeM.countQueries (pathOracle G) (queryDescFreeM u L) = L.length := by
  induction L with
  | nil => simp [queryDescFreeM]
  | cons w ws ih =>
    simp [queryDescFreeM, ih]; omega

/-- Collect edges of all forward trees rooted at `s ∈ ss` using `learnShortTreeFromRoot`. -/
private noncomputable def learnForwardTrees {V : Type} [Fintype V] [DecidableEq V] :
    List V → Cslib.FreeM (PathQuery V) (List (V × V))
  | [] => pure []
  | s :: ss =>
      (queryDescFreeM s (Finset.univ : Finset V).toList) >>= fun D =>
        (if hsD : s ∈ D then
          (liftFreeMSubtype (U := D) (learnShortTreeFromRoot ⟨s, hsD⟩)) >>= fun T =>
            pure (liftEdges D T)
        else pure []) >>= fun es =>
          (learnForwardTrees ss) >>= fun rest =>
            pure (es ++ rest)

/-- Collect edges of all inverse trees rooted at `t ∈ ts` using `reverseFreeM` +
`learnShortTreeFromRoot`. -/
private noncomputable def learnReverseTrees {V : Type} [Fintype V] [DecidableEq V] :
    List V → Cslib.FreeM (PathQuery V) (List (V × V))
  | [] => pure []
  | t :: ts =>
      (reverseFreeM (queryDescFreeM t (Finset.univ : Finset V).toList)) >>= fun A =>
        (if htA : t ∈ A then
          (reverseFreeM (liftFreeMSubtype (U := A) (learnShortTreeFromRoot ⟨t, htA⟩))) >>= fun T =>
            pure ((liftEdges A T).map Prod.swap)
        else pure []) >>= fun es =>
          (learnReverseTrees ts) >>= fun rest =>
            pure (es ++ rest)

/-- Sample size `m(h) = ⌈8 * 2^(h/2) * (h + 1)⌉₊` for the butterfly learning algorithm. -/
noncomputable def butterflySampleSize (h : ℕ) : ℕ :=
  ⌈8 * (2 : ℝ) ^ ((h : ℝ) / 2) * ((h : ℝ) + 1)⌉₊

/-- Pre-sampled random tape for the butterfly learning algorithm: independent `StepTape V m`
maps for sampling `S ⊆ R` and `T ⊆ L`. -/
abbrev ButterflyTape (V : Type) (m : ℕ) := StepTape V m × StepTape V m

/-- Product distribution on `ButterflyTape V m`. -/
noncomputable def butterflyTapePMF (V : Type) [Fintype V] (m : ℕ) :
    PMF (ButterflyTape V m) :=
  (stepTapePMF V m).bind fun S_all => (stepTapePMF V m).map fun T_all => (S_all, T_all)

/-- Sinks (vertices with no outgoing edge) of a digraph `H` on a finite subset `S ⊆ V`. -/
private noncomputable def finsetSinks {V : Type} [DecidableEq V] (S : Finset V) (H : Digraph S) :
    Finset V := by
  classical
  exact (S.attach.filter fun x => ∀ y : S, ¬H.Adj x y).image Subtype.val

private theorem mem_finsetSinks_iff {V : Type} [DecidableEq V] {S : Finset V} {H : Digraph S}
    {v : V} : v ∈ finsetSinks S H ↔ ∃ hv : v ∈ S, ∀ y : S, ¬H.Adj ⟨v, hv⟩ y := by
  classical
  simp only [finsetSinks, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨x, hx⟩, hsink, rfl⟩; exact ⟨hx, hsink⟩
  · rintro ⟨hv, hsink⟩; exact ⟨⟨v, hv⟩, hsink, rfl⟩

private noncomputable def pickNonempty {V : Type} {S : Finset V} (h : S.Nonempty) : V := h.choose

private theorem pickNonempty_mem {V : Type} {S : Finset V} (h : S.Nonempty) :
    pickNonempty h ∈ S := h.choose_spec

/-- Deterministic body of the 10-step butterfly learning algorithm (`main.tex:618-630`). -/
noncomputable def learnButterflyDet {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (m : ℕ)
    (ω : ButterflyTape V m) : Cslib.FreeM (PathQuery V) (Digraph V) :=
  findRootProg >>= fun r =>
    (queryDescFreeM r (Finset.univ : Finset V).toList) >>= fun D_r =>
      if hrD : r ∈ D_r then
        (liftFreeMSubtype (U := D_r) (learnShortTreeFromRoot ⟨r, hrD⟩)) >>= fun T_r =>
          let L : Finset V := finsetSinks D_r T_r
          if hLne : L.Nonempty then
            let l := pickNonempty hLne
            (reverseFreeM (queryDescFreeM l (Finset.univ : Finset V).toList)) >>= fun A_l =>
              if hlA : l ∈ A_l then
                (reverseFreeM (liftFreeMSubtype (U := A_l) (learnShortTreeFromRoot ⟨l, hlA⟩))) >>=
                  fun T_l =>
                    let R : Finset V := finsetSinks A_l T_l
                    if hRne : R.Nonempty then
                      let S_list := (List.finRange m).map (ω.1 ⟨R, hRne⟩)
                      let T_list := (List.finRange m).map (ω.2 ⟨L, hLne⟩)
                      (learnForwardTrees S_list) >>= fun eFwd =>
                        (learnReverseTrees T_list) >>= fun eRev =>
                          pure (edgeListDigraph (eFwd ++ eRev))
                    else pure ⊥
              else pure ⊥
          else pure ⊥
      else pure ⊥

/-- Randomized butterfly-network learning algorithm (`main.tex:618-630`). -/
noncomputable def learnButterflyAlg {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (h : ℕ) :
    PMF (Cslib.FreeM (PathQuery V) (Digraph V)) :=
  (butterflyTapePMF V (butterflySampleSize h)).map (learnButterflyDet (butterflySampleSize h))

/-- **Butterfly Learning Theorem (`main.tex:632-659`)**:
there exists an explicit universal constant `C > 0` such that for every `h : ℕ` and every finite
graph `G = (V, E)` isomorphic to the depth-`h` butterfly network `F^h`, `learnButterflyAlg h`
learns `G` exactly with probability at least `1 - 1 / |V|`, using deterministically at most
`C * 2^(3h/2) * (h + 1)^2` (`O(2^(3h/2) h^2)`) path queries on every tape in its support. -/
theorem thm_butterfly_learning :
    ∃ C : ℝ, 0 < C ∧
      ∀ (h : ℕ) {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {G : Digraph V},
        IsButterflyNetwork h G →
        (1 - 1 / (Fintype.card V : ℝ) ≤
          ((learnButterflyAlg (V := V) h).toOuterMeasure
            {prog | Cslib.FreeM.eval (pathOracle G) prog = G}).toReal) ∧
        (∀ prog ∈ (learnButterflyAlg (V := V) h).support,
          (Cslib.FreeM.countQueries (pathOracle G) prog : ℝ) ≤
            C * (2 : ℝ) ^ (3 * (h : ℝ) / 2) * ((h : ℝ) + 1) ^ 2) := by
  classical
  refine ⟨400, by norm_num, ?_⟩
  intro h V _ _ _ G ⟨e, he⟩
  set n := Fintype.card V
  set m := butterflySampleSize h
  have hn_eq : n = (h + 1) * 2 ^ h := by
    rw [show n = Fintype.card V from rfl, Fintype.card_congr e, card_butterflyVertex]
  -- Transfer reachability, multitree, degree, height, and root/leaf counts via `e`.
  have he_reach : ∀ u v : V,
      Relation.ReflTransGen G.Adj u v ↔
        Relation.ReflTransGen (butterflyDigraph h).Adj (e u) (e v) := by
    intro u v
    constructor
    · intro hr
      induction hr with
      | refl => exact .refl
      | tail _ hbc ih => exact ih.tail ((he _ _).mp hbc)
    · intro hr
      have haux : ∀ {a b : ButterflyVertex h},
          Relation.ReflTransGen (butterflyDigraph h).Adj a b →
          Relation.ReflTransGen G.Adj (e.symm a) (e.symm b) := by
        intro a b hab
        induction hab with
        | refl => exact .refl
        | tail _ hbc ih =>
          exact ih.tail ((he _ _).mpr (by simpa using hbc))
      simpa using haux hr
  have hDAG : IsDAG G := ⟨fun v hv => by
    have htr : ∀ {a b : V}, Relation.TransGen G.Adj a b →
        Relation.TransGen (butterflyDigraph h).Adj (e a) (e b) := by
      intro a b hab
      induction hab with
      | single h => exact .single ((he _ _).mp h)
      | tail _ hbc ih => exact ih.tail ((he _ _).mp hbc)
    exact (butterflyDigraph_isDAG h).irrefl (e v) (htr hv)⟩
  have hMT : IsMultitree G := by
    refine ⟨hDAG, fun u v p q hp hq => ?_⟩
    have hlift : ∀ {l : List V}, G.IsDipath u v l →
        (butterflyDigraph h).IsDipath (e u) (e v) (l.map e) := by
      intro l hl
      refine ⟨hl.1.map e.injective, ?_, ?_, ?_⟩
      · cases l with
        | nil => simp [Digraph.IsDipath] at hl
        | cons a as => simpa [Digraph.IsDipath] using congrArg (Option.map e) hl.2.1
      · rw [List.getLast?_map, hl.2.2.1]; rfl
      · have hch : ∀ {l' : List V}, l'.IsChain G.Adj →
            (l'.map e).IsChain (butterflyDigraph h).Adj := by
          intro l'
          induction l' with
          | nil => intro _; exact .nil
          | cons a as iha =>
            cases as with
            | nil => intro _; exact .singleton _
            | cons b bs =>
              intro hc
              rw [List.isChain_cons_cons] at hc
              exact List.isChain_cons_cons.mpr ⟨(he a b).mp hc.1, iha hc.2⟩
        exact hch hl.2.2.2
    exact List.map_injective_iff.mpr e.injective
      ((butterflyDigraph_isMultitree h).atMostOne_dipath (e u) (e v) _ _ (hlift hp) (hlift hq))
  have hdeg4 : MaxDegreeLe G 4 := by
    intro v
    have hin : inDegree G v = inDegree (butterflyDigraph h) (e v) := by
      rw [inDegree_eq_card_parents, inDegree_eq_card_parents]
      refine Finset.card_bij (fun u _ => e u)
        (fun u hu => mem_parents.mpr ((he u v).mp (mem_parents.mp hu)))
        (fun _ _ _ _ hEq => e.injective hEq)
        (fun w hw => ⟨e.symm w, mem_parents.mpr ((he _ _).mpr (by simpa using mem_parents.mp hw)),
          by simp⟩)
    have hout : outDegree G v = outDegree (butterflyDigraph h) (e v) := by
      rw [outDegree_eq_card_children, outDegree_eq_card_children]
      refine Finset.card_bij (fun u _ => e u)
        (fun u hu => mem_children.mpr ((he v u).mp (mem_children.mp hu)))
        (fun _ _ _ _ hEq => e.injective hEq)
        (fun w hw => ⟨e.symm w, mem_children.mpr ((he _ _).mpr (by simpa using mem_children.mp hw)),
          by simp⟩)
    rw [hin, hout]
    exact butterflyDigraph_maxDegreeLe_four h (e v)
  have hhG : HeightLe G h := by
    intro u v p hp
    have hch : ∀ {l' : List V}, l'.IsChain G.Adj → (l'.map e).IsChain (butterflyDigraph h).Adj := by
      intro l'
      induction l' with
      | nil => intro _; exact .nil
      | cons a as iha =>
        cases as with
        | nil => intro _; exact .singleton _
        | cons b bs =>
          intro hc
          rw [List.isChain_cons_cons] at hc
          exact List.isChain_cons_cons.mpr ⟨(he a b).mp hc.1, iha hc.2⟩
    have hp' : (butterflyDigraph h).IsDipath (e u) (e v) (p.map e) := by
      refine ⟨hp.1.map e.injective, ?_, ?_, hch hp.2.2.2⟩
      · cases p with
        | nil => simp [Digraph.IsDipath] at hp
        | cons a as => simpa [Digraph.IsDipath] using congrArg (Option.map e) hp.2.1
      · rw [List.getLast?_map, hp.2.2.1]; rfl
    simpa using butterflyDigraph_heightLe h (e u) (e v) (p.map e) hp'
  have hhRev : HeightLe (reverseDigraph G) h := fun u v p hp => by
    simpa using hhG v u p.reverse (isDipath_reverse.mp hp)
  have hroot_iff : ∀ v : V, IsRoot G v ↔ (e v).1.1 = 0 := by
    intro v
    rw [← butterflyDigraph_isRoot_iff (e v)]
    constructor
    · intro hv u huv
      exact hv (e.symm u) ((he _ _).mpr (by simpa using huv))
    · intro hv u huv
      exact hv (e u) ((he _ _).mp huv)
  have hleaf_iff : ∀ v : V, (∀ w : V, ¬G.Adj v w) ↔ (e v).1.1 = h := by
    intro v
    rw [← butterflyDigraph_isLeaf_iff (e v)]
    constructor
    · intro hv w hvw
      exact hv (e.symm w) ((he _ _).mpr (by simpa using hvw))
    · intro hv w hvw
      exact hv (e w) ((he _ _).mp hvw)
  -- Helper: size of `D(s)` for any root `s`, and `A(t)` for any leaf `t`
  have hdesc_root_le : ∀ s : V, (e s).1.1 = 0 → (descendants G s).card ≤ 2 * 2 ^ h := by
    intro s hs
    have hbij : (descendants G s).card = (descendants (butterflyDigraph h) (e s)).card := by
      refine Finset.card_bij (fun u _ => e u)
        (fun u hu => mem_descendants.mpr ((he_reach s u).mp (mem_descendants.mp hu)))
        (fun _ _ _ _ hEq => e.injective hEq)
        (fun w hw => ⟨e.symm w, mem_descendants.mpr
          ((he_reach s (e.symm w)).mpr (by simpa using mem_descendants.mp hw)), by simp⟩)
    rw [hbij]
    exact butterflyDigraph_card_descendants_root_le hs
  have hanc_leaf_le : ∀ t : V, (e t).1.1 = h → (ancestors G t).card ≤ 2 * 2 ^ h := by
    intro t ht
    have hbij : (ancestors G t).card = (ancestors (butterflyDigraph h) (e t)).card := by
      refine Finset.card_bij (fun u _ => e u)
        (fun u hu => mem_ancestors.mpr ((he_reach u t).mp (mem_ancestors.mp hu)))
        (fun _ _ _ _ hEq => e.injective hEq)
        (fun w hw => ⟨e.symm w, mem_ancestors.mpr
          ((he_reach (e.symm w) t).mpr (by simpa using mem_ancestors.mp hw)), by simp⟩)
    rw [hbij]
    exact butterflyDigraph_card_ancestors_leaf_le ht
  -- Deterministic characterization of Phases 1-5 (`r`, `L`, `l`, `R`)
  set r₀ := Cslib.FreeM.eval (pathOracle G) (findRootProg (V := V))
  have hr₀_root : IsRoot G r₀ := eval_findRootProg hDAG
  have hr₀_lev : (e r₀).1.1 = 0 := (hroot_iff r₀).mp hr₀_root
  set D_r := descendants G r₀
  have hr₀D : r₀ ∈ D_r := mem_descendants.mpr .refl
  have hDr_eval : Cslib.FreeM.eval (pathOracle G) (queryDescFreeM r₀ Finset.univ.toList) = D_r := by
    rw [eval_queryDescFreeM]; ext x; simp [D_r]
  have harb_Dr : IsArborescence (inducedDigraph G D_r) ⟨r₀, hr₀D⟩ :=
    hMT.induced_descendants_isArborescence r₀
  have hTr_spec := learnShortTreeFromRoot_spec harb_Dr (hdeg4.induced D_r)
    (fun x y p hp => by simpa using hhG x.1 y.1 (p.map Subtype.val) (isDipath_induced_map hp))
  set L₀ : Finset V := Finset.univ.filter fun v => (e v).1.1 = h
  have hL_eq : finsetSinks D_r (inducedDigraph G D_r) = L₀ := by
    ext v
    rw [mem_finsetSinks_iff]
    simp only [L₀, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hvD, hleaf⟩
      rw [← hleaf_iff v]
      intro w hvw
      have hwD : w ∈ D_r := mem_descendants.mpr ((mem_descendants.mp hvD).tail hvw)
      exact hleaf ⟨w, hwD⟩ hvw
    · intro hvh
      have hvD : v ∈ D_r := by
        rw [mem_descendants, he_reach, butterflyDigraph_reach_iff]
        exact ⟨by omega, fun i hi => by omega⟩
      exact ⟨hvD, fun y hvy => (hleaf_iff v).mpr hvh y.1 hvy⟩
  have hL₀_ne : L₀.Nonempty := ⟨e.symm (Fin.last h, fun _ => false),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  set l₀ := pickNonempty hL₀_ne
  have hl₀_lev : (e l₀).1.1 = h := (Finset.mem_filter.mp (pickNonempty_mem hL₀_ne)).2
  set A_l := ancestors G l₀
  have hl₀A : l₀ ∈ A_l := mem_ancestors.mpr .refl
  have hAl_eval : Cslib.FreeM.eval (pathOracle G)
      (reverseFreeM (queryDescFreeM l₀ Finset.univ.toList)) = A_l := by
    rw [eval_reverseFreeM, eval_queryDescFreeM]
    ext x
    simp [A_l, pathQuery_reverse]
  have harb_anc : ∀ x : V,
      IsArborescence (inducedDigraph (reverseDigraph G) (ancestors G x))
        ⟨x, mem_ancestors.mpr .refl⟩ := by
    intro x
    have hgen : ∀ (S : Finset V) (hx : x ∈ S), S = descendants (reverseDigraph G) x →
        IsArborescence (inducedDigraph (reverseDigraph G) S) ⟨x, hx⟩ := by
      rintro _ hx rfl
      exact hMT.reverse.induced_descendants_isArborescence x
    exact hgen (ancestors G x) (mem_ancestors.mpr .refl) (ancestors_eq_descendants_reverse G x)
  have harb_Al : IsArborescence (inducedDigraph (reverseDigraph G) A_l) ⟨l₀, hl₀A⟩ :=
    harb_anc l₀
  have hTl_spec := learnShortTreeFromRoot_spec harb_Al (hdeg4.reverse.induced A_l)
    (fun x y p hp => by simpa using hhRev x.1 y.1 (p.map Subtype.val) (isDipath_induced_map hp))
  set R₀ : Finset V := Finset.univ.filter fun v => (e v).1.1 = 0
  have hR_eq : finsetSinks A_l (inducedDigraph (reverseDigraph G) A_l) = R₀ := by
    ext v
    rw [mem_finsetSinks_iff]
    simp only [R₀, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hvA, hleaf⟩
      rw [← hroot_iff v]
      intro u huv
      have huA : u ∈ A_l := mem_ancestors.mpr (.head huv (mem_ancestors.mp hvA))
      exact hleaf ⟨u, huA⟩ huv
    · intro hv0
      have hvA : v ∈ A_l := by
        rw [mem_ancestors, he_reach, butterflyDigraph_reach_iff]
        exact ⟨by omega, fun i hi => by omega⟩
      exact ⟨hvA, fun y hvy => (hroot_iff v).mpr hv0 y.1 hvy⟩
  have hR₀_ne : R₀.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀_lev⟩⟩
  have hR₀_card : R₀.card = 2 ^ h := by
    have hEq : R₀ = rootSet G := by
      ext v; simp [R₀, mem_rootSet, hroot_iff]
    rw [hEq]
    have hbij : (rootSet G).card = (rootSet (butterflyDigraph h)).card := by
      refine Finset.card_bij (fun v _ => e v)
        (fun v hv => mem_rootSet.mpr ((butterflyDigraph_isRoot_iff _).mpr
          ((hroot_iff v).mp (mem_rootSet.mp hv))))
        (fun _ _ _ _ hEq => e.injective hEq)
        (fun w hw => ⟨e.symm w, mem_rootSet.mpr ((hroot_iff _).mpr
          (by simpa using (butterflyDigraph_isRoot_iff w).mp (mem_rootSet.mp hw))), by simp⟩)
    rw [hbij]
    exact butterflyDigraph_card_roots h
  have hL₀_card : L₀.card = 2 ^ h := by
    have hbij : L₀.card = (Finset.univ.filter fun v : ButterflyVertex h => v.1.1 = h).card := by
      refine Finset.card_bij (fun v _ => e v)
        (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
        (fun _ _ _ _ hEq => e.injective hEq)
        (fun w hw => ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa using (Finset.mem_filter.mp hw).2⟩, by simp⟩)
    rw [hbij]
    exact butterflyDigraph_card_leaves h
  -- Helpers evaluating `learnForwardTrees` and `learnReverseTrees` on lists of roots/leaves
  have hfwd_list : ∀ (ss : List V), (∀ s ∈ ss, s ∈ R₀) →
      (∀ edge ∈ Cslib.FreeM.eval (pathOracle G) (learnForwardTrees ss), G.Adj edge.1 edge.2) ∧
      (∀ s ∈ ss, ∀ u v : V, u ∈ descendants G s → G.Adj u v →
        (u, v) ∈ Cslib.FreeM.eval (pathOracle G) (learnForwardTrees ss)) ∧
      Cslib.FreeM.countQueries (pathOracle G) (learnForwardTrees ss) ≤
        ss.length * (n + 16 * 2 ^ h * h) := by
    intro ss
    induction ss with
    | nil => intro _; simp [learnForwardTrees]
    | cons s rest ih =>
      intro hs_all
      have hsR : s ∈ R₀ := hs_all s List.mem_cons_self
      have hs_lev : (e s).1.1 = 0 := (Finset.mem_filter.mp hsR).2
      have hDs_eval : Cslib.FreeM.eval (pathOracle G) (queryDescFreeM s Finset.univ.toList) =
          descendants G s := by
        rw [eval_queryDescFreeM]; ext x; simp
      have hsD : s ∈ descendants G s := mem_descendants.mpr .refl
      have harb_s := hMT.induced_descendants_isArborescence s
      have hspec_s := learnShortTreeFromRoot_spec harb_s (hdeg4.induced _)
        (fun x y p hp => by simpa using hhG x.1 y.1 (p.map Subtype.val) (isDipath_induced_map hp))
      obtain ⟨hsub_r, hcov_r, hq_r⟩ := ih fun x hx => hs_all x (List.mem_cons_of_mem s hx)
      have heval_eq : Cslib.FreeM.eval (pathOracle G) (learnForwardTrees (s :: rest)) =
          liftEdges (descendants G s) (inducedDigraph G (descendants G s)) ++
            Cslib.FreeM.eval (pathOracle G) (learnForwardTrees rest) := by
        rw [learnForwardTrees, Cslib.FreeM.eval_bind, hDs_eval]
        rw [Cslib.FreeM.eval_bind, dite_eq_left hsD, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure,
          Cslib.FreeM.eval_bind, eval_liftFreeMSubtype (isPathFaithful_descendants G s), hspec_s.1,
          Cslib.FreeM.eval_pure]
      refine ⟨?_, ?_, ?_⟩
      · intro edge hedge
        rw [heval_eq] at hedge
        rcases List.mem_append.mp hedge with h1 | h2
        · obtain ⟨_, _, hadj⟩ := (mem_liftEdges_iff _ _ edge.1 edge.2).mp h1
          exact hadj
        · exact hsub_r edge h2
      · intro s' hs' u v huD huv
        rw [heval_eq]
        rcases List.mem_cons.mp hs' with rfl | hs'_r
        · have hvD : v ∈ descendants G s' :=
            mem_descendants.mpr ((mem_descendants.mp huD).tail huv)
          exact List.mem_append_left _ ((mem_liftEdges_iff _ _ u v).mpr ⟨huD, hvD, huv⟩)
        · exact List.mem_append_right _ (hcov_r s' hs'_r u v huD huv)
      · rw [learnForwardTrees, Cslib.FreeM.countQueries_bind, countQueries_queryDescFreeM,
          Finset.length_toList, Finset.card_univ, hDs_eval]
        rw [Cslib.FreeM.countQueries_bind, dite_eq_left hsD, Cslib.FreeM.countQueries_bind,
          countQueries_liftFreeMSubtype (isPathFaithful_descendants G s),
          Cslib.FreeM.countQueries_pure, Nat.add_zero, Cslib.FreeM.countQueries_bind,
          Cslib.FreeM.countQueries_pure, Nat.add_zero, List.length_cons]
        have hqs : Cslib.FreeM.countQueries (pathOracle (inducedDigraph G (descendants G s)))
            (learnShortTreeFromRoot ⟨s, hsD⟩) ≤ 16 * 2 ^ h * h := by
          have h1 := hspec_s.2
          rw [Fintype.card_coe] at h1
          have hcard := hdesc_root_le s hs_lev
          calc _ ≤ 2 * 4 * (descendants G s).card * h := h1
            _ ≤ 2 * 4 * (2 * 2 ^ h) * h := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcard)
            _ = 16 * 2 ^ h * h := by ring
        have hmul : (rest.length + 1) * (n + 16 * 2 ^ h * h) =
            (n + 16 * 2 ^ h * h) + rest.length * (n + 16 * 2 ^ h * h) := by ring
        have hn_eq_card : Fintype.card V = n := rfl
        rw [hn_eq_card, hmul]
        omega
  have hrev_list : ∀ (ts : List V), (∀ t ∈ ts, t ∈ L₀) →
      (∀ edge ∈ Cslib.FreeM.eval (pathOracle G) (learnReverseTrees ts), G.Adj edge.1 edge.2) ∧
      (∀ t ∈ ts, ∀ u v : V, v ∈ ancestors G t → G.Adj u v →
        (u, v) ∈ Cslib.FreeM.eval (pathOracle G) (learnReverseTrees ts)) ∧
      Cslib.FreeM.countQueries (pathOracle G) (learnReverseTrees ts) ≤
        ts.length * (n + 16 * 2 ^ h * h) := by
    intro ts
    induction ts with
    | nil => intro _; simp [learnReverseTrees]
    | cons t rest ih =>
      intro ht_all
      have htL : t ∈ L₀ := ht_all t List.mem_cons_self
      have ht_lev : (e t).1.1 = h := (Finset.mem_filter.mp htL).2
      have hAt_eval : Cslib.FreeM.eval (pathOracle G)
          (reverseFreeM (queryDescFreeM t Finset.univ.toList)) = ancestors G t := by
        rw [eval_reverseFreeM, eval_queryDescFreeM]; ext x; simp [pathQuery_reverse]
      have htA : t ∈ ancestors G t := mem_ancestors.mpr .refl
      have harb_t : IsArborescence (inducedDigraph (reverseDigraph G) (ancestors G t)) ⟨t, htA⟩ :=
        harb_anc t
      have hspec_t := learnShortTreeFromRoot_spec harb_t (hdeg4.reverse.induced _)
        (fun x y p hp => by simpa using hhRev x.1 y.1 (p.map Subtype.val) (isDipath_induced_map hp))
      obtain ⟨hsub_r, hcov_r, hq_r⟩ := ih fun x hx => ht_all x (List.mem_cons_of_mem t hx)
      have heval_eq : Cslib.FreeM.eval (pathOracle G) (learnReverseTrees (t :: rest)) =
          (liftEdges (ancestors G t) (inducedDigraph (reverseDigraph G) (ancestors G t))).map
            Prod.swap ++
            Cslib.FreeM.eval (pathOracle G) (learnReverseTrees rest) := by
        rw [learnReverseTrees, Cslib.FreeM.eval_bind, hAt_eval]
        rw [Cslib.FreeM.eval_bind, dite_eq_left htA, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure,
          Cslib.FreeM.eval_bind, eval_reverseFreeM,
          eval_liftFreeMSubtype (isPathFaithful_ancestors_reverse G t), hspec_t.1,
          Cslib.FreeM.eval_pure]
      refine ⟨?_, ?_, ?_⟩
      · intro edge hedge
        rw [heval_eq] at hedge
        rcases List.mem_append.mp hedge with h1 | h2
        · obtain ⟨e', he', rfl⟩ := List.mem_map.mp h1
          obtain ⟨_, _, hadj⟩ := (mem_liftEdges_iff _ _ e'.1 e'.2).mp he'
          exact hadj
        · exact hsub_r edge h2
      · intro t' ht' u v hvA huv
        rw [heval_eq]
        rcases List.mem_cons.mp ht' with rfl | ht'_r
        · have huA : u ∈ ancestors G t' := mem_ancestors.mpr (.head huv (mem_ancestors.mp hvA))
          refine List.mem_append_left _ (List.mem_map.mpr ⟨(v, u), ?_, rfl⟩)
          exact (mem_liftEdges_iff _ _ v u).mpr ⟨hvA, huA, huv⟩
        · exact List.mem_append_right _ (hcov_r t' ht'_r u v hvA huv)
      · rw [learnReverseTrees, Cslib.FreeM.countQueries_bind, countQueries_reverseFreeM,
          countQueries_queryDescFreeM, Finset.length_toList, Finset.card_univ, hAt_eval]
        rw [Cslib.FreeM.countQueries_bind, dite_eq_left htA, Cslib.FreeM.countQueries_bind,
          countQueries_reverseFreeM,
          countQueries_liftFreeMSubtype (isPathFaithful_ancestors_reverse G t),
          Cslib.FreeM.countQueries_pure, Nat.add_zero, Cslib.FreeM.countQueries_bind,
          Cslib.FreeM.countQueries_pure, Nat.add_zero, List.length_cons]
        have hqt : Cslib.FreeM.countQueries
            (pathOracle (inducedDigraph (reverseDigraph G) (ancestors G t)))
            (learnShortTreeFromRoot ⟨t, htA⟩) ≤ 16 * 2 ^ h * h := by
          have h1 := hspec_t.2
          rw [Fintype.card_coe] at h1
          have hcard := hanc_leaf_le t ht_lev
          calc _ ≤ 2 * 4 * (ancestors G t).card * h := h1
            _ ≤ 2 * 4 * (2 * 2 ^ h) * h := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcard)
            _ = 16 * 2 ^ h * h := by ring
        have hmul : (rest.length + 1) * (n + 16 * 2 ^ h * h) =
            (n + 16 * 2 ^ h * h) + rest.length * (n + 16 * 2 ^ h * h) := by ring
        have hn_eq_card : Fintype.card V = n := rfl
        rw [hn_eq_card, hmul]
        omega
  -- Evaluate `learnButterflyDet` cleanly on any tape `ω`
  have hdet_eval : ∀ ω : ButterflyTape V m,
      Cslib.FreeM.eval (pathOracle G) (learnButterflyDet m ω) =
        edgeListDigraph
          (Cslib.FreeM.eval (pathOracle G)
              (learnForwardTrees ((List.finRange m).map (ω.1 ⟨R₀, hR₀_ne⟩))) ++
           Cslib.FreeM.eval (pathOracle G)
              (learnReverseTrees ((List.finRange m).map (ω.2 ⟨L₀, hL₀_ne⟩)))) := by
    intro ω
    rw [learnButterflyDet, Cslib.FreeM.eval_bind]
    change Cslib.FreeM.eval (pathOracle G)
      ((queryDescFreeM r₀ Finset.univ.toList) >>= fun D_r =>
        if hrD : r₀ ∈ D_r then _ else pure ⊥) = _
    rw [Cslib.FreeM.eval_bind, hDr_eval, dite_eq_left hr₀D, Cslib.FreeM.eval_bind,
      eval_liftFreeMSubtype (isPathFaithful_descendants G r₀), hTr_spec.1]
    dsimp only
    rw [hL_eq, dite_eq_left hL₀_ne, Cslib.FreeM.eval_bind, hAl_eval, dite_eq_left hl₀A,
      Cslib.FreeM.eval_bind, eval_reverseFreeM,
      eval_liftFreeMSubtype (isPathFaithful_ancestors_reverse G l₀), hTl_spec.1]
    rw [hR_eq, dite_eq_left hR₀_ne, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_bind,
      Cslib.FreeM.eval_pure]
  refine ⟨?_, ?_⟩
  · -- Failure probability bound `≤ 1 / n`
    let goodProg : Set (Cslib.FreeM (PathQuery V) (Digraph V)) :=
      {prog | Cslib.FreeM.eval (pathOracle G) prog = G}
    by_cases hh0 : h = 0
    · -- `h = 0`: `|V| = 1`, `G` has no edges, succeeds with probability `1`
      have hn1 : n = 1 := by rw [hn_eq, hh0]; simp
      have hsup_good : (butterflyTapePMF V m).support ⊆ (learnButterflyDet m) ⁻¹' goodProg := by
        intro ω hω
        rw [butterflyTapePMF, PMF.mem_support_bind_iff] at hω
        obtain ⟨S_all, hS, hT⟩ := hω
        rw [PMF.mem_support_map_iff] at hT
        obtain ⟨T_all, hT', rfl⟩ := hT
        have hS_mem : ∀ s ∈ (List.finRange m).map (S_all ⟨R₀, hR₀_ne⟩), s ∈ R₀ := by
          intro s hs
          obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
          exact (mem_support_stepTapePMF_iff S_all).mp hS ⟨R₀, hR₀_ne⟩ i
        have hT_mem : ∀ t ∈ (List.finRange m).map (T_all ⟨L₀, hL₀_ne⟩), t ∈ L₀ := by
          intro t ht
          obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht
          exact (mem_support_stepTapePMF_iff T_all).mp hT' ⟨L₀, hL₀_ne⟩ i
        simp only [Set.mem_preimage, goodProg, Set.mem_ofPred_eq, hdet_eval]
        ext u v
        have huv : u = v := Fintype.card_le_one_iff.mp (by omega) u v
        subst huv
        constructor
        · intro hadj
          rcases List.mem_append.mp hadj with h1 | h2
          · exact (hfwd_list _ hS_mem).1 (u, u) h1
          · exact (hrev_list _ hT_mem).1 (u, u) h2
        · intro hadj; exact absurd hadj (hDAG.not_adj_self u)
      have hcompl0 : (butterflyTapePMF V m).toOuterMeasure
          (((learnButterflyDet m) ⁻¹' goodProg)ᶜ) = 0 := by
        rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
        intro ω
        by_cases hm : ω ∈ (butterflyTapePMF V m).support
        · rw [Set.indicator_of_notMem (s := ((learnButterflyDet m) ⁻¹' goodProg)ᶜ)
            (fun hc => hc (hsup_good hm))]
        · have h0 : butterflyTapePMF V m ω = 0 := by simpa [PMF.mem_support_iff] using hm
          rw [Set.indicator_apply, h0]; split_ifs <;> rfl
      have hprob1 : ((learnButterflyAlg (V := V) h).toOuterMeasure goodProg).toReal = 1 := by
        rw [learnButterflyAlg, PMF.toOuterMeasure_map_apply]
        have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (butterflyTapePMF V m)
          ((learnButterflyDet m) ⁻¹' goodProg)
        rw [hcompl0, ENNReal.toReal_zero, add_zero] at hadd
        exact hadd
      rw [hprob1]
      have : (0 : ℝ) ≤ 1 / (Fintype.card V : ℝ) := by positivity
      linarith
    · -- `h ≥ 1`: union bound over all directed edges `e ∈ E(G)`!
      have hh1 : 1 ≤ h := by omega
      let edgeFinset : Finset (V × V) := Finset.univ.filter fun p => G.Adj p.1 p.2
      have hedge_card : edgeFinset.card ≤ 2 * h * 2 ^ h := by
        have hsub_deg : edgeFinset.card = ∑ u ∈ (Finset.univ : Finset V), outDegree G u := by
          have hbi : edgeFinset = Finset.univ.biUnion fun x : V =>
              (children G x).map ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩ := by
            ext ⟨u, v⟩
            simp only [edgeFinset, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_biUnion, Finset.mem_map, mem_children]
            constructor
            · intro h; exact ⟨u, v, h, rfl⟩
            · rintro ⟨a, b, hab, hEq⟩
              rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
              exact hab
          rw [hbi, Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.card_map]; rfl
          · intro u₁ _ u₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            rintro ⟨a, b⟩ h1 h2
            simp only [Finset.mem_map] at h1 h2
            obtain ⟨_, _, h1Eq⟩ := h1
            obtain ⟨_, _, h2Eq⟩ := h2
            exact hne ((Prod.mk.inj h1Eq).1.trans (Prod.mk.inj h2Eq).1.symm)
        rw [hsub_deg]
        -- Out-degree is `2` on non-leaves (`h * 2^h` vertices) and `0` on leaves!
        have hout_le : ∀ u : V, outDegree G u ≤ if (e u).1.1 < h then 2 else 0 := by
          intro u
          by_cases hlt : (e u).1.1 < h
          · rw [ite_eq_left hlt]
            have hbi : outDegree G u = outDegree (butterflyDigraph h) (e u) := by
              rw [outDegree_eq_card_children, outDegree_eq_card_children]
              refine Finset.card_bij (fun w _ => e w)
                (fun w hw => mem_children.mpr ((he u w).mp (mem_children.mp hw)))
                (fun _ _ _ _ hEq => e.injective hEq)
                (fun w hw => ⟨e.symm w, mem_children.mpr ((he _ _).mpr
                  (by simpa using mem_children.mp hw)), by simp⟩)
            rw [hbi]
            let f : children (butterflyDigraph h) (e u) → Bool := fun w => w.1.2 ⟨(e u).1.1, hlt⟩
            have hf : Function.Injective f := by
              rintro ⟨a, ha⟩ ⟨b, hb⟩ hEq
              obtain ⟨hla, hba⟩ := butterflyDigraph_adj_iff.mp (mem_children.mp ha)
              obtain ⟨hlb, hbb⟩ := butterflyDigraph_adj_iff.mp (mem_children.mp hb)
              refine Subtype.ext (Prod.ext (Fin.ext (by dsimp only at hla hlb ⊢; omega))
                (funext fun i => ?_))
              by_cases hi : i.1 = (e u).1.1
              · exact (show i = ⟨(e u).1.1, hlt⟩ from Fin.ext hi) ▸ hEq
              · exact (hba i hi).trans (hbb i hi).symm
            calc outDegree (butterflyDigraph h) (e u)
                = Fintype.card (children (butterflyDigraph h) (e u)) := (Fintype.card_coe _).symm
              _ ≤ Fintype.card Bool := Fintype.card_le_of_injective f hf
              _ = 2 := by simp
          · rw [ite_eq_right hlt]
            have h0 : children G u = ∅ := by
              ext w
              simp only [mem_children, Finset.notMem_empty, iff_false]
              exact (hleaf_iff u).mpr (by omega) w
            rw [outDegree_eq_card_children, h0, Finset.card_empty]
        calc ∑ u ∈ (Finset.univ : Finset V), outDegree G u
            ≤ ∑ u ∈ (Finset.univ : Finset V), if (e u).1.1 < h then 2 else 0 :=
              Finset.sum_le_sum fun u _ => hout_le u
          _ = 2 * (Finset.univ.filter fun u : V => (e u).1.1 < h).card := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
                mul_comm]
          _ = 2 * (h * 2 ^ h) := by
              congr 1
              have hcompl : (Finset.univ.filter fun u : V => (e u).1.1 < h) = Finset.univ \ L₀ := by
                ext u
                simp only [L₀, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
                omega
              rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                hL₀_card]
              have : Fintype.card V = (h + 1) * 2 ^ h := hn_eq
              rw [this, Nat.add_mul, one_mul, Nat.add_sub_cancel]
          _ = 2 * h * 2 ^ h := by ring
      -- For each edge `p = (u, v)`, define bad event `badE p`
      let badE : V × V → Set (ButterflyTape V m) := fun p =>
        if h / 2 ≤ (e p.1).1.1 then
          {ω | ∀ i : Fin m, ω.1 ⟨R₀, hR₀_ne⟩ i ∉ ancestors G p.1 ∩ R₀}
        else
          {ω | ∀ i : Fin m, ω.2 ⟨L₀, hL₀_ne⟩ i ∉ descendants G p.2 ∩ L₀}
      have hbad_sub : ((learnButterflyDet m) ⁻¹' goodProgᶜ) ∩ (butterflyTapePMF V m).support ⊆
          ⋃ p ∈ edgeFinset, badE p := by
        rintro ω ⟨hfail, hω⟩
        by_contra hnot
        simp only [Set.mem_iUnion, not_exists] at hnot
        rw [butterflyTapePMF, PMF.mem_support_bind_iff] at hω
        obtain ⟨S_all, hS, hT⟩ := hω
        rw [PMF.mem_support_map_iff] at hT
        obtain ⟨T_all, hT', hEqω⟩ := hT
        subst hEqω
        have hS_mem : ∀ s ∈ (List.finRange m).map (S_all ⟨R₀, hR₀_ne⟩), s ∈ R₀ := by
          intro s hs
          obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
          exact (mem_support_stepTapePMF_iff S_all).mp hS ⟨R₀, hR₀_ne⟩ i
        have hT_mem : ∀ t ∈ (List.finRange m).map (T_all ⟨L₀, hL₀_ne⟩), t ∈ L₀ := by
          intro t ht
          obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht
          exact (mem_support_stepTapePMF_iff T_all).mp hT' ⟨L₀, hL₀_ne⟩ i
        apply hfail
        simp only [goodProg, Set.mem_ofPred_eq, hdet_eval]
        ext u v
        constructor
        · intro hadj
          rcases List.mem_append.mp hadj with h1 | h2
          · exact (hfwd_list _ hS_mem).1 (u, v) h1
          · exact (hrev_list _ hT_mem).1 (u, v) h2
        · intro huv
          have hp_mem : (u, v) ∈ edgeFinset :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
          have hhit := hnot (u, v) hp_mem
          by_cases hhalf : h / 2 ≤ (e u).1.1
          · simp only [badE, hhalf, ↓reduceIte, Set.mem_ofPred_eq, not_forall, not_not] at hhit
            obtain ⟨i, hi⟩ := hhit
            have hs_in : S_all ⟨R₀, hR₀_ne⟩ i ∈ (List.finRange m).map (S_all ⟨R₀, hR₀_ne⟩) :=
              List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
            have huD : u ∈ descendants G (S_all ⟨R₀, hR₀_ne⟩ i) :=
              mem_descendants.mpr (mem_ancestors.mp (Finset.mem_inter.mp hi).1)
            exact List.mem_append_left _ ((hfwd_list _ hS_mem).2.1 _ hs_in u v huD huv)
          · simp only [badE, hhalf, ↓reduceIte, Set.mem_ofPred_eq, not_forall, not_not] at hhit
            obtain ⟨i, hi⟩ := hhit
            have ht_in : T_all ⟨L₀, hL₀_ne⟩ i ∈ (List.finRange m).map (T_all ⟨L₀, hL₀_ne⟩) :=
              List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
            have hvA : v ∈ ancestors G (T_all ⟨L₀, hL₀_ne⟩ i) :=
              mem_ancestors.mpr (mem_descendants.mp (Finset.mem_inter.mp hi).1)
            exact List.mem_append_right _ ((hrev_list _ hT_mem).2.1 _ ht_in u v hvA huv)
      -- Bound each `badE p` by `Real.exp (-4 * (h + 1))` via `sampleFinset_miss_le_exp`!
      have hbadE_le : ∀ p ∈ edgeFinset,
          ((butterflyTapePMF V m).toOuterMeasure (badE p)).toReal ≤
            Real.exp (-(4 * ((h : ℝ) + 1))) := by
        intro p hp
        have hadj : G.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
        have hlev_p := (butterflyDigraph_adj_iff.mp ((he p.1 p.2).mp hadj)).1
        have hm_ge : 8 * (2 : ℝ) ^ ((h : ℝ) / 2) * ((h : ℝ) + 1) ≤ (m : ℝ) := Nat.le_ceil _
        have hpow_half : ∀ k : ℕ, h / 2 ≤ k →
            (2 : ℝ) ^ ((h : ℝ) / 2) / 2 ≤ ((2 ^ k : ℕ) : ℝ) := by
          intro k hk
          have h2k : (2 : ℝ) ^ ((h : ℝ) / 2 - 1) ≤ (2 : ℝ) ^ (k : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hk2 : (h : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast (by omega : h ≤ 2 * k + 1)
            linarith
          have hdiv : (2 : ℝ) ^ ((h : ℝ) / 2) / 2 = (2 : ℝ) ^ ((h : ℝ) / 2 - 1) := by
            rw [Real.rpow_sub (by norm_num), Real.rpow_one]
          rw [hdiv, show ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ (k : ℝ) by rw [Real.rpow_natCast]; norm_cast]
          exact h2k
        have hrate_ge : ∀ k : ℕ, h / 2 ≤ k →
            4 * ((h : ℝ) + 1) ≤ (m : ℝ) * ((2 ^ k : ℕ) : ℝ) / ((2 ^ h : ℕ) : ℝ) := by
          intro k hk
          have h2h_pos : (0 : ℝ) < ((2 ^ h : ℕ) : ℝ) := by positivity
          rw [le_div_iff₀ h2h_pos]
          have hprod : (2 : ℝ) ^ ((h : ℝ) / 2) * (2 : ℝ) ^ ((h : ℝ) / 2) = ((2 ^ h : ℕ) : ℝ) := by
            rw [← Real.rpow_add (by norm_num), add_halves, Real.rpow_natCast]; norm_cast
          have h1 := mul_le_mul hm_ge (hpow_half k hk) (by positivity) (by positivity)
          have h2 : 8 * (2 : ℝ) ^ ((h : ℝ) / 2) * ((h : ℝ) + 1) *
              ((2 : ℝ) ^ ((h : ℝ) / 2) / 2) = 4 * ((h : ℝ) + 1) * ((2 ^ h : ℕ) : ℝ) := by
            rw [← hprod]; ring
          linarith
        by_cases hhalf : h / 2 ≤ (e p.1).1.1
        · have hcardA : (ancestors G p.1 ∩ R₀).card = 2 ^ (e p.1).1.1 := by
            have hbij : (ancestors G p.1 ∩ R₀).card =
                ((ancestors (butterflyDigraph h) (e p.1)).filter fun u => u.1.1 = 0).card := by
              refine Finset.card_bij (fun u _ => e u) (fun u hu => ?_)
                (fun _ _ _ _ hEq => e.injective hEq) (fun w hw => ?_)
              · rcases Finset.mem_inter.mp hu with ⟨huA, huR⟩
                exact Finset.mem_filter.mpr
                  ⟨mem_ancestors.mpr ((he_reach u p.1).mp (mem_ancestors.mp huA)),
                    (Finset.mem_filter.mp huR).2⟩
              · rcases Finset.mem_filter.mp hw with ⟨hwA, hw0⟩
                exact ⟨e.symm w, Finset.mem_inter.mpr
                  ⟨mem_ancestors.mpr ((he_reach _ _).mpr (by simpa using mem_ancestors.mp hwA)),
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hw0⟩⟩, by simp⟩
            rw [hbij]
            exact butterflyDigraph_card_ancestors_roots (e p.1)
          have hmarg : (butterflyTapePMF V m).map (fun ω => ω.1 ⟨R₀, hR₀_ne⟩) =
              sampleFinset R₀ hR₀_ne m := by
            rw [butterflyTapePMF, PMF.map_bind]
            have hconst : (fun S_all : StepTape V m =>
                ((stepTapePMF V m).map fun T_all => (S_all, T_all)).map
                  (fun ω => ω.1 ⟨R₀, hR₀_ne⟩)) =
                fun S_all => PMF.pure (S_all ⟨R₀, hR₀_ne⟩) := by
              funext S_all
              rw [PMF.map_comp]
              exact PMF.map_const _ _
            rw [hconst]
            exact stepTapePMF_map_eval V m ⟨R₀, hR₀_ne⟩
          have hmeas : ((butterflyTapePMF V m).toOuterMeasure (badE p)).toReal =
              ((sampleFinset R₀ hR₀_ne m).toOuterMeasure
                {f | ∀ i : Fin m, f i ∉ ancestors G p.1 ∩ R₀}).toReal := by
            rw [← hmarg, PMF.toOuterMeasure_map_apply]
            simp only [badE, hhalf, ↓reduceIte]; rfl
          rw [hmeas]
          have hmiss := sampleFinset_miss_le_exp hR₀_ne
            (Finset.inter_subset_right (s₁ := ancestors G p.1)) m
          rw [hcardA, hR₀_card] at hmiss
          exact hmiss.trans (Real.exp_le_exp.mpr (by linarith [hrate_ge (e p.1).1.1 hhalf]))
        · have hhalf2 : h / 2 ≤ h - (e p.2).1.1 := by omega
          have hcardD : (descendants G p.2 ∩ L₀).card = 2 ^ (h - (e p.2).1.1) := by
            have hbij : (descendants G p.2 ∩ L₀).card =
                ((descendants (butterflyDigraph h) (e p.2)).filter fun u => u.1.1 = h).card := by
              refine Finset.card_bij (fun u _ => e u) (fun u hu => ?_)
                (fun _ _ _ _ hEq => e.injective hEq) (fun w hw => ?_)
              · rcases Finset.mem_inter.mp hu with ⟨huD, huL⟩
                exact Finset.mem_filter.mpr
                  ⟨mem_descendants.mpr ((he_reach p.2 u).mp (mem_descendants.mp huD)),
                    (Finset.mem_filter.mp huL).2⟩
              · rcases Finset.mem_filter.mp hw with ⟨hwD, hwh⟩
                exact ⟨e.symm w, Finset.mem_inter.mpr
                  ⟨mem_descendants.mpr ((he_reach _ _).mpr (by simpa using mem_descendants.mp hwD)),
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hwh⟩⟩, by simp⟩
            rw [hbij]
            exact butterflyDigraph_card_descendants_leaves (e p.2)
          have hmarg : (butterflyTapePMF V m).map (fun ω => ω.2 ⟨L₀, hL₀_ne⟩) =
              sampleFinset L₀ hL₀_ne m := by
            rw [butterflyTapePMF, PMF.map_bind]
            have hconst : (fun S_all : StepTape V m =>
                ((stepTapePMF V m).map fun T_all => (S_all, T_all)).map
                  (fun ω => ω.2 ⟨L₀, hL₀_ne⟩)) =
                fun _ => sampleFinset L₀ hL₀_ne m := by
              funext S_all
              rw [PMF.map_comp]
              exact stepTapePMF_map_eval V m ⟨L₀, hL₀_ne⟩
            rw [hconst, PMF.bind_const]
          have hmeas : ((butterflyTapePMF V m).toOuterMeasure (badE p)).toReal =
              ((sampleFinset L₀ hL₀_ne m).toOuterMeasure
                {f | ∀ i : Fin m, f i ∉ descendants G p.2 ∩ L₀}).toReal := by
            rw [← hmarg, PMF.toOuterMeasure_map_apply]
            simp only [badE, hhalf, ↓reduceIte]; rfl
          rw [hmeas]
          have hmiss := sampleFinset_miss_le_exp hL₀_ne
            (Finset.inter_subset_right (s₁ := descendants G p.2)) m
          rw [hcardD, hL₀_card] at hmiss
          exact hmiss.trans (Real.exp_le_exp.mpr (by linarith [hrate_ge (h - (e p.2).1.1) hhalf2]))
      -- Combine via union bound and `2 * h * 2^h * exp(-4(h + 1)) ≤ 1 / ((h + 1) * 2^h)`
      have hcompl_le : ((learnButterflyAlg (V := V) h).toOuterMeasure goodProgᶜ).toReal ≤
          1 / (Fintype.card V : ℝ) := by
        rw [learnButterflyAlg, PMF.toOuterMeasure_map_apply]
        set μ := butterflyTapePMF V m
        have heq_supp : μ.toOuterMeasure (((learnButterflyDet m) ⁻¹' goodProgᶜ) ∩ μ.support) =
            μ.toOuterMeasure ((learnButterflyDet m) ⁻¹' goodProgᶜ) := by
          rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
          refine tsum_congr fun ω => ?_
          by_cases hm : ω ∈ μ.support
          · by_cases hb : ω ∈ (learnButterflyDet m) ⁻¹' goodProgᶜ
            · rw [Set.indicator_of_mem (s := ((learnButterflyDet m) ⁻¹' goodProgᶜ) ∩ μ.support)
                ⟨hb, hm⟩, Set.indicator_of_mem hb]
            · rw [Set.indicator_of_notMem (s := ((learnButterflyDet m) ⁻¹' goodProgᶜ) ∩ μ.support)
                (fun h => hb h.1), Set.indicator_of_notMem hb]
          · have h0 : μ ω = 0 := by simpa [PMF.mem_support_iff] using hm
            rw [Set.indicator_apply, Set.indicator_apply, h0]; split_ifs <;> rfl
        rw [← heq_supp]
        have h1 := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.measure_mono (μ := μ.toOuterMeasure) hbad_sub)
        have h2 := Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le μ edgeFinset badE
        have h3 : ∑ p ∈ edgeFinset, (μ.toOuterMeasure (badE p)).toReal ≤
            (edgeFinset.card : ℝ) * Real.exp (-(4 * ((h : ℝ) + 1))) := by
          calc ∑ p ∈ edgeFinset, (μ.toOuterMeasure (badE p)).toReal
              ≤ ∑ _p ∈ edgeFinset, Real.exp (-(4 * ((h : ℝ) + 1))) := Finset.sum_le_sum hbadE_le
            _ = (edgeFinset.card : ℝ) * Real.exp (-(4 * ((h : ℝ) + 1))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h2h_exp : ((2 ^ h : ℕ) : ℝ) ≤ Real.exp (h : ℝ) := by
          calc ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by norm_cast
            _ ≤ (Real.exp 1) ^ h := pow_le_pow_left₀ (by norm_num) h2e h
            _ = Real.exp ((h : ℝ) * 1) := (Real.exp_nat_mul 1 h).symm
            _ = Real.exp (h : ℝ) := by ring_nf
        have hh1_exp : (h : ℝ) + 1 ≤ Real.exp (h : ℝ) := by linarith [Real.add_one_le_exp (h : ℝ)]
        have hn_exp : (n : ℝ) ≤ Real.exp (2 * (h : ℝ)) := by
          rw [hn_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          calc ((h : ℝ) + 1) * ((2 ^ h : ℕ) : ℝ)
              ≤ Real.exp (h : ℝ) * Real.exp (h : ℝ) :=
                mul_le_mul hh1_exp h2h_exp (by positivity) (Real.exp_pos _).le
            _ = Real.exp (2 * (h : ℝ)) := by rw [← Real.exp_add]; ring_nf
        have h4 : (edgeFinset.card : ℝ) * Real.exp (-(4 * ((h : ℝ) + 1))) ≤
            1 / (n : ℝ) := by
          have hed_le : (edgeFinset.card : ℝ) ≤ 2 * (n : ℝ) := by
            have h1 : edgeFinset.card ≤ 2 * n := by
              rw [hn_eq]
              calc edgeFinset.card ≤ 2 * h * 2 ^ h := hedge_card
                _ = 2 * (h * 2 ^ h) := by ring
                _ ≤ 2 * ((h + 1) * 2 ^ h) :=
                    Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (by omega))
            exact_mod_cast h1
          have hprod_le : (edgeFinset.card : ℝ) * (n : ℝ) ≤ Real.exp (4 * ((h : ℝ) + 1)) := by
            calc (edgeFinset.card : ℝ) * (n : ℝ)
                ≤ (2 * (n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_right hed_le (by positivity)
              _ ≤ Real.exp 1 * (Real.exp (2 * (h : ℝ)) * Real.exp (2 * (h : ℝ))) := by
                  have hnn := mul_le_mul hn_exp hn_exp (by positivity) (Real.exp_pos _).le
                  have h2nn := mul_le_mul h2e hnn (by positivity) (Real.exp_pos _).le
                  linarith
              _ = Real.exp (4 * (h : ℝ) + 1) := by
                  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
              _ ≤ Real.exp (4 * ((h : ℝ) + 1)) := Real.exp_le_exp.mpr (by linarith)
          have hn_posR : (0 : ℝ) < (n : ℝ) := by rw [hn_eq]; positivity
          rw [le_div_iff₀ hn_posR]
          calc (edgeFinset.card : ℝ) * Real.exp (-(4 * ((h : ℝ) + 1))) * (n : ℝ)
              = ((edgeFinset.card : ℝ) * (n : ℝ)) * Real.exp (-(4 * ((h : ℝ) + 1))) := by ring
            _ ≤ Real.exp (4 * ((h : ℝ) + 1)) * Real.exp (-(4 * ((h : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_right hprod_le (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add]; simp
        exact h1.trans (h2.trans (h3.trans h4))
      have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
        (learnButterflyAlg (V := V) h) goodProg
      linarith
  · -- Deterministic query bound on every tape in support
    intro prog hprog
    rw [learnButterflyAlg, PMF.mem_support_map_iff] at hprog
    obtain ⟨ω, hω, rfl⟩ := hprog
    rw [butterflyTapePMF, PMF.mem_support_bind_iff] at hω
    obtain ⟨S_all, hS, hT⟩ := hω
    rw [PMF.mem_support_map_iff] at hT
    obtain ⟨T_all, hT', rfl⟩ := hT
    have hS_mem : ∀ s ∈ (List.finRange m).map (S_all ⟨R₀, hR₀_ne⟩), s ∈ R₀ := by
      intro s hs
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
      exact (mem_support_stepTapePMF_iff S_all).mp hS ⟨R₀, hR₀_ne⟩ i
    have hT_mem : ∀ t ∈ (List.finRange m).map (T_all ⟨L₀, hL₀_ne⟩), t ∈ L₀ := by
      intro t ht
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht
      exact (mem_support_stepTapePMF_iff T_all).mp hT' ⟨L₀, hL₀_ne⟩ i
    have hq_nat : Cslib.FreeM.countQueries (pathOracle G) (learnButterflyDet m (S_all, T_all)) ≤
        n + 2 * (n + 16 * 2 ^ h * h) + 2 * m * (n + 16 * 2 ^ h * h) := by
      rw [learnButterflyDet, Cslib.FreeM.countQueries_bind, countQueries_findRootProg]
      change (Fintype.card V - 1) + Cslib.FreeM.countQueries (pathOracle G)
        ((queryDescFreeM r₀ Finset.univ.toList) >>= fun D_r =>
          if hrD : r₀ ∈ D_r then _ else pure ⊥) ≤ _
      rw [Cslib.FreeM.countQueries_bind, countQueries_queryDescFreeM, Finset.length_toList,
        Finset.card_univ, hDr_eval, dite_eq_left hr₀D, Cslib.FreeM.countQueries_bind,
        countQueries_liftFreeMSubtype (isPathFaithful_descendants G r₀),
        eval_liftFreeMSubtype (isPathFaithful_descendants G r₀), hTr_spec.1]
      dsimp only
      rw [hL_eq, dite_eq_left hL₀_ne, Cslib.FreeM.countQueries_bind, countQueries_reverseFreeM,
        countQueries_queryDescFreeM, Finset.length_toList, Finset.card_univ, hAl_eval,
        dite_eq_left hl₀A, Cslib.FreeM.countQueries_bind, countQueries_reverseFreeM,
        countQueries_liftFreeMSubtype (isPathFaithful_ancestors_reverse G l₀), eval_reverseFreeM,
        eval_liftFreeMSubtype (isPathFaithful_ancestors_reverse G l₀), hTl_spec.1]
      rw [hR_eq, dite_eq_left hR₀_ne, Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_bind,
        Cslib.FreeM.countQueries_pure, Nat.add_zero]
      have hqTr : Cslib.FreeM.countQueries (pathOracle (inducedDigraph G D_r))
          (learnShortTreeFromRoot ⟨r₀, hr₀D⟩) ≤ 16 * 2 ^ h * h := by
        have h1 := hTr_spec.2
        rw [Fintype.card_coe] at h1
        calc _ ≤ 2 * 4 * D_r.card * h := h1
          _ ≤ 2 * 4 * (2 * 2 ^ h) * h :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hdesc_root_le r₀ hr₀_lev))
          _ = 16 * 2 ^ h * h := by ring
      have hqTl : Cslib.FreeM.countQueries (pathOracle (inducedDigraph (reverseDigraph G) A_l))
          (learnShortTreeFromRoot ⟨l₀, hl₀A⟩) ≤ 16 * 2 ^ h * h := by
        have h1 := hTl_spec.2
        rw [Fintype.card_coe] at h1
        calc _ ≤ 2 * 4 * A_l.card * h := h1
          _ ≤ 2 * 4 * (2 * 2 ^ h) * h :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hanc_leaf_le l₀ hl₀_lev))
          _ = 16 * 2 ^ h * h := by ring
      have hqTr' : Cslib.FreeM.countQueries (pathOracle (inducedDigraph G (descendants G r₀)))
          (learnShortTreeFromRoot
            ⟨Cslib.FreeM.eval (pathOracle G) findRootProg, hr₀D⟩) ≤ 16 * 2 ^ h * h := hqTr
      have hqTl' : Cslib.FreeM.countQueries
          (pathOracle (inducedDigraph (reverseDigraph G) (ancestors G l₀)))
          (learnShortTreeFromRoot ⟨pickNonempty hL₀_ne, hl₀A⟩) ≤ 16 * 2 ^ h * h := hqTl
      have hqf := (hfwd_list _ hS_mem).2.2
      have hqr := (hrev_list _ hT_mem).2.2
      simp only [List.length_map, List.length_finRange] at hqf hqr
      have hn_eq_card : Fintype.card V = n := rfl
      rw [hn_eq_card]
      have h2m : 2 * m * (n + 16 * 2 ^ h * h) =
          m * (n + 16 * 2 ^ h * h) + m * (n + 16 * 2 ^ h * h) := by ring
      rw [h2m]
      omega
    have hq_real : (Cslib.FreeM.countQueries (pathOracle G)
        (learnButterflyDet m (S_all, T_all)) : ℝ) ≤
        ((n + (2 + 2 * m) * (n + 16 * 2 ^ h * h) : ℕ) : ℝ) := by
      exact_mod_cast (hq_nat.trans (by ring_nf; exact le_refl _))
    refine hq_real.trans ?_
    have hm_lt : (m : ℝ) < 8 * (2 : ℝ) ^ ((h : ℝ) / 2) * ((h : ℝ) + 1) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2h_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((h : ℝ) / 2) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hm_le : (m : ℝ) ≤ 9 * (2 : ℝ) ^ ((h : ℝ) / 2) * ((h : ℝ) + 1) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ ((h : ℝ) / 2) * ((h : ℝ) + 1) := by nlinarith
      linarith
    have h2m_le : (2 : ℝ) + 2 * (m : ℝ) ≤ 20 * (2 : ℝ) ^ ((h : ℝ) / 2) * ((h : ℝ) + 1) := by
      have : (2 : ℝ) ≤ 2 * (2 : ℝ) ^ ((h : ℝ) / 2) * ((h : ℝ) + 1) := by nlinarith
      linarith
    have htree_le : (n : ℝ) + 16 * (2 : ℝ) ^ h * (h : ℝ) ≤
        17 * (2 : ℝ) ^ h * ((h : ℝ) + 1) := by
      rw [hn_eq]
      push_cast
      have h2h_nn : (0 : ℝ) ≤ (2 : ℝ) ^ h := by positivity
      nlinarith
    have hpow32 : (2 : ℝ) ^ ((h : ℝ) / 2) * (2 : ℝ) ^ h =
        (2 : ℝ) ^ (3 * (h : ℝ) / 2) := by
      rw [← Real.rpow_natCast (2 : ℝ) h, ← Real.rpow_add (by norm_num)]
      congr 1; ring
    push_cast
    have hn_le_big : (n : ℝ) ≤ (2 : ℝ) ^ (3 * (h : ℝ) / 2) * ((h : ℝ) + 1) ^ 2 := by
      rw [hn_eq]
      push_cast
      rw [← hpow32]
      have h1 : (h : ℝ) + 1 ≤ ((h : ℝ) + 1) ^ 2 := by nlinarith
      have h2 : (2 : ℝ) ^ h ≤ (2 : ℝ) ^ ((h : ℝ) / 2) * (2 : ℝ) ^ h :=
        le_mul_of_one_le_left (by positivity) h2h_ge1
      have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith
    have hprod_le := mul_le_mul h2m_le htree_le (by positivity) (by positivity)
    have hprod_eq : 20 * (2 : ℝ) ^ ((h : ℝ) / 2) * ((h : ℝ) + 1) *
        (17 * (2 : ℝ) ^ h * ((h : ℝ) + 1)) =
        340 * (2 : ℝ) ^ (3 * (h : ℝ) / 2) * ((h : ℝ) + 1) ^ 2 := by
      rw [← hpow32]; ring
    linarith


end ButterflyLearning

end Papers.arxiv_2208_04216
