module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Devulapalli, Eddie Schoute, Aniruddha
   Bapat, Andrew M. Childs, Alexey V. Gorshkov, "Quantum Routing with Teleportation",
   arXiv:2204.04185, https://arxiv.org/abs/2204.04185, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033313. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04185.BellGadgets

import Mathlib.Tactic.Ring

/-!
# Teleportation Routing Compilation and Model Hierarchy

Compiles multi-hop entanglement-swapping teleportation rounds (`TeleRound`) and arbitrary
teleportation routing protocols (`TeleProtocol`) into genuine Hilbert-space adaptive
`LOCCProtocol`s of identical depth, establishing the exact model hierarchy
`rt_LOCC(G, π) ≤ rt_tele(G, π) ≤ rt_swap(G, π)` (`main.tex` Section 2 & L347).

## Main results

* `Papers.arxiv_2204_04185.TeleRound.toLOCC`: exact-depth compilation of a `TeleRound G a`
  into an adaptive `LOCCProtocol G a r.depth` satisfying `ImplementsClean r.perm`.
* `Papers.arxiv_2204_04185.TeleProtocol.toLOCC`: exact-depth compilation of any
  `TeleProtocol G a` into an adaptive `LOCCProtocol G a P.depth`.
* `Papers.arxiv_2204_04185.loccRoutingTime_le_teleRoutingTime`,
  `worstLOCCRoutingTime_le_worstTeleRoutingTime`, `routing_time_hierarchy`: exact hierarchy
  `rt_LOCC ≤ rt_tele ≤ rt_swap`.
-/

public section

namespace Papers.arxiv_2204_04185

open SimpleGraph
open scoped Matrix

section TeleCompilation

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a : ℕ}

/-- A single edge-preparation spec for Bell-pair creation in a `TeleRound`: prepares a Bell pair on
ancilla slots `(slotOut.succ, slotIn.succ)` across an edge `(x, y)` of `G`. -/
private structure BellEdgeSpec (G : SimpleGraph V) (a : ℕ) where
  x : V
  y : V
  adj : G.Adj x y
  slotOut : Fin a
  slotIn : Fin a

private noncomputable def bellLayerSwapPerm (es : List (BellEdgeSpec G a)) :
    V → Equiv.Perm (Fin (a + 1)) := fun w ↦
  if h : ∃ e ∈ es, e.x = w then Equiv.swap 0 h.choose.slotOut.succ
  else if h' : ∃ e ∈ es, e.y = w then Equiv.swap 0 h'.choose.slotIn.succ
  else 1

omit [Fintype V] in
private theorem bellLayerSwapPerm_x {es : List (BellEdgeSpec G a)}
    (hnd : (es.flatMap fun e ↦ [e.x, e.y]).Nodup) {e : BellEdgeSpec G a} (he : e ∈ es) :
    bellLayerSwapPerm es e.x = Equiv.swap 0 e.slotOut.succ := by
  have hex : ∃ e' ∈ es, e'.x = e.x := ⟨e, he, rfl⟩
  simp only [bellLayerSwapPerm, hex, ↓reduceDIte]
  have huniq : hex.choose = e := by
    have hmem := hex.choose_spec.1
    have heq := hex.choose_spec.2
    have hgen : ∀ (l : List (BellEdgeSpec G a)), (l.flatMap fun f ↦ [f.x, f.y]).Nodup →
        ∀ f₁ ∈ l, ∀ f₂ ∈ l, f₁.x = f₂.x → f₁ = f₂ := by
      intro l
      induction l with
      | nil => intro _ _ h; cases h
      | cons hd tl ih =>
        intro hnd_c f₁ hf₁ f₂ hf₂ hfx
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
          List.mem_cons, not_or] at hnd_c
        rcases List.mem_cons.mp hf₁ with rfl | hf₁' <;>
          rcases List.mem_cons.mp hf₂ with rfl | hf₂'
        · rfl
        · exfalso; exact hnd_c.1.2 (List.mem_flatMap.mpr ⟨f₂, hf₂', by simp [hfx]⟩)
        · exfalso; exact hnd_c.1.2 (List.mem_flatMap.mpr ⟨f₁, hf₁', by simp [hfx]⟩)
        · exact ih hnd_c.2.2 f₁ hf₁' f₂ hf₂' hfx
    exact hgen es hnd hex.choose hmem e he heq
  rw [huniq]

omit [Fintype V] in
private theorem bellLayerSwapPerm_y {es : List (BellEdgeSpec G a)}
    (hnd : (es.flatMap fun e ↦ [e.x, e.y]).Nodup) {e : BellEdgeSpec G a} (he : e ∈ es) :
    bellLayerSwapPerm es e.y = Equiv.swap 0 e.slotIn.succ := by
  have hnotx : ¬∃ e' ∈ es, e'.x = e.y := by
    rintro ⟨e', he', heq⟩
    have hgen : ∀ (l : List (BellEdgeSpec G a)), (l.flatMap fun f ↦ [f.x, f.y]).Nodup →
        ∀ f₁ ∈ l, ∀ f₂ ∈ l, f₁.x ≠ f₂.y := by
      intro l
      induction l with
      | nil => intro _ _ h; cases h
      | cons hd tl ih =>
        intro hnd_c f₁ hf₁ f₂ hf₂ hfx
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
          List.mem_cons, not_or] at hnd_c
        rcases List.mem_cons.mp hf₁ with rfl | hf₁' <;>
          rcases List.mem_cons.mp hf₂ with rfl | hf₂'
        · exact hnd_c.1.1 hfx
        · exact hnd_c.1.2 (List.mem_flatMap.mpr ⟨f₂, hf₂', by simp [hfx]⟩)
        · exact hnd_c.2.1 (List.mem_flatMap.mpr ⟨f₁, hf₁', by simp [hfx]⟩)
        · exact ih hnd_c.2.2 f₁ hf₁' f₂ hf₂' hfx
    exact hgen es hnd e' he' e he heq
  have hey : ∃ e' ∈ es, e'.y = e.y := ⟨e, he, rfl⟩
  simp only [bellLayerSwapPerm, hnotx, ↓reduceDIte, hey]
  have huniq : hey.choose = e := by
    have hmem := hey.choose_spec.1
    have heq := hey.choose_spec.2
    have hgen : ∀ (l : List (BellEdgeSpec G a)), (l.flatMap fun f ↦ [f.x, f.y]).Nodup →
        ∀ f₁ ∈ l, ∀ f₂ ∈ l, f₁.y = f₂.y → f₁ = f₂ := by
      intro l
      induction l with
      | nil => intro _ _ h; cases h
      | cons hd tl ih =>
        intro hnd_c f₁ hf₁ f₂ hf₂ hfy
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
          List.mem_cons, not_or] at hnd_c
        rcases List.mem_cons.mp hf₁ with rfl | hf₁' <;>
          rcases List.mem_cons.mp hf₂ with rfl | hf₂'
        · rfl
        · exfalso; exact hnd_c.2.1 (List.mem_flatMap.mpr ⟨f₂, hf₂', by simp [hfy]⟩)
        · exfalso; exact hnd_c.2.1 (List.mem_flatMap.mpr ⟨f₁, hf₁', by simp [hfy]⟩)
        · exact ih hnd_c.2.2 f₁ hf₁' f₂ hf₂' hfy
    exact hgen es hnd hey.choose hmem e he heq
  rw [huniq]

omit [Fintype V] in
private theorem bellLayerSwapPerm_other {es : List (BellEdgeSpec G a)} {w : V}
    (hw : ∀ e ∈ es, e.x ≠ w ∧ e.y ≠ w) :
    bellLayerSwapPerm es w = 1 := by
  have hx : ¬∃ e ∈ es, e.x = w := fun ⟨e, he, h⟩ ↦ (hw e he).1 h
  have hy : ¬∃ e ∈ es, e.y = w := fun ⟨e, he, h⟩ ↦ (hw e he).2 h
  simp [bellLayerSwapPerm, hx, hy]

/-- Prepare a parallel disjoint layer of Bell pairs on ancilla slots in depth 1. -/
private noncomputable def bellLayerToLOCC (es : List (BellEdgeSpec G a))
    (hnd : (es.flatMap fun e ↦ [e.x, e.y]).Nodup) : LOCCProtocol G a 1 :=
  let loc := LocalLOCC.ofUnitary (fun v ↦ localPermUnitary (bellLayerSwapPerm es v))
  let gl : GateLayer G :=
    { gates := es.map fun e ↦ ⟨e.x, e.y, e.adj, bellCreateUnitary⟩
      nodup_endpoints := by simpa [List.flatMap_map] using hnd }
  .step loc (fun _ ↦ gl) (fun _ ↦ .base loc)

private theorem bellLayerToLOCC_apply (es : List (BellEdgeSpec G a))
    (hnd : (es.flatMap fun e ↦ [e.x, e.y]).Nodup)
    (pairs : List ((V × Fin (a + 1)) × (V × Fin (a + 1))))
    (hdisj : ∀ e ∈ es, ∀ p ∈ pairs,
      p.1 ≠ (e.x, e.slotOut.succ) ∧ p.2 ≠ (e.x, e.slotOut.succ) ∧
      p.1 ≠ (e.y, e.slotIn.succ) ∧ p.2 ≠ (e.y, e.slotIn.succ))
    (hanc : ∀ p ∈ pairs, p.1.2 ≠ 0 ∧ p.2.2 ≠ 0)
    {b : LOCCBranch G a} (hb : b ∈ (bellLayerToLOCC es hnd).branches) :
    b.op * bellConfigMatrix (fun v ↦ (v, 0)) pairs =
      bellConfigMatrix (fun v ↦ (v, 0))
        ((es.reverse.map fun e ↦ ((e.x, e.slotOut.succ), (e.y, e.slotIn.succ))) ++ pairs) := by
  rw [bellLayerToLOCC, LOCCProtocol.branches_step, List.mem_flatMap] at hb
  rcases hb with ⟨_, _, hb'⟩
  rw [List.mem_map] at hb'
  rcases hb' with ⟨b', hb', rfl⟩
  rw [LOCCProtocol.branches_base, List.mem_map] at hb'
  rcases hb' with ⟨_, _, rfl⟩
  let σ := bellLayerSwapPerm es
  let f := SwapLayer.localSitePerm σ
  have hinv : ∀ v, Function.Involutive (σ v) := by
    intro v k
    dsimp only [σ]
    by_cases hx : ∃ e ∈ es, e.x = v
    · rcases hx with ⟨e, he, rfl⟩
      rw [bellLayerSwapPerm_x hnd he]
      exact Equiv.swap_apply_self _ _ k
    · by_cases hy : ∃ e ∈ es, e.y = v
      · rcases hy with ⟨e, he, rfl⟩
        rw [bellLayerSwapPerm_y hnd he]
        exact Equiv.swap_apply_self _ _ k
      · rw [bellLayerSwapPerm_other
          (fun e he ↦ ⟨fun h ↦ hx ⟨e, he, h⟩, fun h ↦ hy ⟨e, he, h⟩⟩)]
        rfl
  have hf_inv : Function.Involutive f := fun ⟨v, k⟩ ↦ by
    simp [f, hinv v k]
  have hf_pair_fix : ∀ p ∈ pairs, f p.1 = p.1 ∧ f p.2 = p.2 := by
    intro p hp
    have hfix : ∀ s : V × Fin (a + 1), s.2 ≠ 0 →
        (∀ e ∈ es, s ≠ (e.x, e.slotOut.succ) ∧ s ≠ (e.y, e.slotIn.succ)) → f s = s := by
      intro ⟨w, k⟩ hk0 hne
      simp only [f, SwapLayer.localSitePerm_apply, σ]
      congr 1
      by_cases hx : ∃ e ∈ es, e.x = w
      · rcases hx with ⟨e, he, rfl⟩
        rw [bellLayerSwapPerm_x hnd he]
        exact Equiv.swap_apply_of_ne_of_ne hk0 fun hk ↦ (hne e he).1 (Prod.ext rfl hk)
      · by_cases hy : ∃ e ∈ es, e.y = w
        · rcases hy with ⟨e, he, rfl⟩
          rw [bellLayerSwapPerm_y hnd he]
          exact Equiv.swap_apply_of_ne_of_ne hk0 fun hk ↦ (hne e he).2 (Prod.ext rfl hk)
        · rw [bellLayerSwapPerm_other
            (fun e he ↦ ⟨fun h ↦ hx ⟨e, he, h⟩, fun h ↦ hy ⟨e, he, h⟩⟩)]
          rfl
    exact ⟨hfix p.1 (hanc p hp).1 fun e he ↦ ⟨(hdisj e he p hp).1, (hdisj e he p hp).2.2.1⟩,
      hfix p.2 (hanc p hp).2 fun e he ↦ ⟨(hdisj e he p hp).2.1, (hdisj e he p hp).2.2.2⟩⟩
  have hpairs_map : pairs.map (fun p ↦ (f p.1, f p.2)) = pairs := by
    refine (List.map_congr_left fun p hp ↦ ?_).trans (List.map_id pairs)
    exact Prod.ext (hf_pair_fix p hp).1 (hf_pair_fix p hp).2
  have hkraus : ∀ ω,
      (LocalLOCC.ofUnitary fun v ↦ localPermUnitary (bellLayerSwapPerm es v)).kraus ω =
        fun v ↦ (localPermUnitary (bellLayerSwapPerm es v) :
          Matrix (LocalBasis a) (LocalBasis a) ℂ) :=
    fun ω ↦ funext fun v ↦ LocalLOCC.ofUnitary_kraus _ ω v
  dsimp only
  rw [hkraus, hkraus]
  simp only [vertexTensorMatrix_localPerm, Matrix.mul_assoc]
  rw [localPerm_mul_bellConfigMatrix, hpairs_map]
  have hfold : ∀ (l : List (BellEdgeSpec G a))
      (accPairs : List ((V × Fin (a + 1)) × (V × Fin (a + 1)))),
      (∀ e ∈ l, e ∈ es) →
      (l.flatMap fun e ↦ [e.x, e.y]).Nodup →
      (∀ e ∈ l, ∀ p ∈ accPairs,
        p.1 ≠ (e.x, 0) ∧ p.2 ≠ (e.x, 0) ∧ p.1 ≠ (e.y, 0) ∧ p.2 ≠ (e.y, 0)) →
      (l.map fun e ↦ (⟨e.x, e.y, e.adj, bellCreateUnitary⟩ : EdgeGate G)).foldl
        (fun acc g ↦ g.toMatrix a * acc) (1 : Matrix (Reg V a) (Reg V a) ℂ) *
          bellConfigMatrix (fun v ↦ f (v, 0)) accPairs =
        bellConfigMatrix (fun v ↦ f (v, 0))
          ((l.reverse.map fun e ↦ ((e.x, 0), (e.y, 0))) ++ accPairs) := by
    intro l
    induction l with
    | nil => intro accPairs _ _ _; simp
    | cons e tl ih =>
      intro accPairs hsub hnd_l hacc_disj
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
        List.mem_cons, not_or] at hnd_l
      have he_es : e ∈ es := hsub e List.mem_cons_self
      have hfold_step : ∀ (gs : List (EdgeGate G)) (U : Matrix (Reg V a) (Reg V a) ℂ),
          gs.foldl (fun acc g ↦ g.toMatrix a * acc) U =
            gs.foldl (fun acc g ↦ g.toMatrix a * acc) 1 * U := by
        intro gs
        induction gs with
        | nil => intro U; simp
        | cons g rest ihg =>
          intro U
          simp only [List.foldl_cons, Matrix.mul_one]
          rw [ihg, ihg (g.toMatrix a), Matrix.mul_assoc]
      simp only [List.map_cons, List.foldl_cons, Matrix.mul_one]
      rw [hfold_step, Matrix.mul_assoc]
      have hfx : ∀ w, f (w, 0) ≠ (e.x, 0) := by
        intro w hw
        simp only [f, SwapLayer.localSitePerm_apply, Prod.mk.injEq] at hw
        rcases hw with ⟨rfl, h0⟩
        dsimp only [σ] at h0
        rw [bellLayerSwapPerm_x hnd he_es, Equiv.swap_apply_left] at h0
        exact Fin.succ_ne_zero e.slotOut h0
      have hfy : ∀ w, f (w, 0) ≠ (e.y, 0) := by
        intro w hw
        simp only [f, SwapLayer.localSitePerm_apply, Prod.mk.injEq] at hw
        rcases hw with ⟨rfl, h0⟩
        dsimp only [σ] at h0
        rw [bellLayerSwapPerm_y hnd he_es, Equiv.swap_apply_left] at h0
        exact Fin.succ_ne_zero e.slotIn h0
      rw [bellCreateGate_mul_bellConfigMatrix e.adj _ _ hfx hfy
        (fun p hp ↦ ⟨(hacc_disj e List.mem_cons_self p hp).1,
          (hacc_disj e List.mem_cons_self p hp).2.1⟩)
        (fun p hp ↦ ⟨(hacc_disj e List.mem_cons_self p hp).2.2.1,
          (hacc_disj e List.mem_cons_self p hp).2.2.2⟩)]
      rw [ih (((e.x, 0), (e.y, 0)) :: accPairs)
        (fun e' he' ↦ hsub e' (List.mem_cons_of_mem _ he')) hnd_l.2.2]
      · simp
      · intro e' he' p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · refine ⟨?_, ?_, ?_, ?_⟩
          · intro h
            have hx : e.x = e'.x := congrArg Prod.fst h
            exact hnd_l.1.2 (List.mem_flatMap.mpr ⟨e', he', by rw [hx]; exact List.mem_cons_self⟩)
          · intro h
            have hy : e.y = e'.x := congrArg Prod.fst h
            exact hnd_l.2.1 (List.mem_flatMap.mpr ⟨e', he', by rw [hy]; exact List.mem_cons_self⟩)
          · intro h
            have hx : e.x = e'.y := congrArg Prod.fst h
            exact hnd_l.1.2 (List.mem_flatMap.mpr
              ⟨e', he', by rw [hx]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩)
          · intro h
            have hy : e.y = e'.y := congrArg Prod.fst h
            exact hnd_l.2.1 (List.mem_flatMap.mpr
              ⟨e', he', by rw [hy]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩)
        · exact hacc_disj e' (List.mem_cons_of_mem _ he') p hp'
  rw [GateLayer.toMatrix_eq_foldl]
  dsimp only
  rw [hfold es pairs (fun _ h ↦ h) hnd (fun e _ p hp ↦
    ⟨fun h ↦ (hanc p hp).1 (congrArg Prod.snd h),
     fun h ↦ (hanc p hp).2 (congrArg Prod.snd h),
     fun h ↦ (hanc p hp).1 (congrArg Prod.snd h),
     fun h ↦ (hanc p hp).2 (congrArg Prod.snd h)⟩)]
  rw [localPerm_mul_bellConfigMatrix]
  have hloc_back : (fun v : V ↦ f (f (v, 0))) = fun v ↦ (v, 0) :=
    funext fun v ↦ hf_inv (v, 0)
  have hnew_map :
      ((es.reverse.map fun e ↦ ((e.x, (0 : Fin (a + 1))), (e.y, (0 : Fin (a + 1))))) ++ pairs).map
        (fun p ↦ (f p.1, f p.2)) =
      (es.reverse.map fun e ↦ ((e.x, e.slotOut.succ), (e.y, e.slotIn.succ))) ++ pairs := by
    rw [List.map_append, hpairs_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro e he
    have he_es : e ∈ es := List.mem_reverse.mp he
    simp only [Function.comp_def, f, σ, SwapLayer.localSitePerm_apply,
      bellLayerSwapPerm_x hnd he_es, bellLayerSwapPerm_y hnd he_es, Equiv.swap_apply_left]
  rw [hloc_back, hnew_map]

/-- Exact-depth compilation of any `TeleRound G a` into an adaptive `LOCCProtocol G a r.depth`
satisfying `ImplementsClean r.perm`. -/
noncomputable def TeleRound.toLOCC (r : TeleRound G a) :
    { P : LOCCProtocol G a r.depth // P.ImplementsClean r.perm } := by
  let allIdx : List (Σ u : V, Fin (r.path u).length) :=
    (Finset.univ : Finset V).toList.flatMap fun u ↦
      (List.finRange (r.path u).length).map fun i ↦ ⟨u, i⟩
  have hallIdx_mem : ∀ (u : V) (i : Fin (r.path u).length),
      (⟨u, i⟩ : Σ v, Fin (r.path v).length) ∈ allIdx := by
    intro u i
    exact List.mem_flatMap.mpr ⟨u, Finset.mem_toList.mpr (Finset.mem_univ u),
      List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩
  have hallIdx_nd : allIdx.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun u _ ↦ ?_, ?_⟩
    · exact (List.nodup_finRange _).map (fun _ _ h ↦ by cases h; rfl)
    · refine (Finset.nodup_toList _).imp_of_mem ?_
      intro u₁ _ u₂ _ hne p hp₁ hp₂
      rw [List.mem_map] at hp₁ hp₂
      rcases hp₁ with ⟨_, _, rfl⟩
      rcases hp₂ with ⟨_, _, h⟩
      exact hne (congrArg Sigma.fst h).symm
  let toSpec : (p : Σ u : V, Fin (r.path u).length) → BellEdgeSpec G a := fun ⟨u, i⟩ ↦
    ⟨(r.path u).getVert i.1, (r.path u).getVert (i.1 + 1),
      (r.path u).adj_getVert_succ i.isLt, r.slotOut u i, r.slotIn u i⟩
  let layerSpecs (t : Fin r.depth) : List (BellEdgeSpec G a) :=
    (allIdx.filter fun p ↦ r.layerOf p.1 p.2 = t).map toSpec
  have hlayer_nd : ∀ t : Fin r.depth, ((layerSpecs t).flatMap fun e ↦ [e.x, e.y]).Nodup := by
    intro t
    have hfilt_nd : (allIdx.filter fun p ↦ r.layerOf p.1 p.2 = t).Nodup := hallIdx_nd.filter _
    have hgen : ∀ (l : List (Σ u : V, Fin (r.path u).length)), l.Nodup →
        (∀ p ∈ l, r.layerOf p.1 p.2 = t) →
        ((l.map toSpec).flatMap fun e ↦ [e.x, e.y]).Nodup := by
      intro l
      induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons p tl ih =>
        intro hnd_c ht_c
        rw [List.nodup_cons] at hnd_c
        have hp_t : r.layerOf p.1 p.2 = t := ht_c p List.mem_cons_self
        have htl_t : ∀ q ∈ tl, r.layerOf q.1 q.2 = t :=
          fun q hq ↦ ht_c q (List.mem_cons_of_mem _ hq)
        simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append,
          List.nodup_cons, List.mem_cons, not_or]
        refine ⟨⟨((r.path p.1).adj_getVert_succ p.2.isLt).ne, ?_⟩, ?_, ih hnd_c.2 htl_t⟩
        · intro hm
          rw [List.mem_flatMap] at hm
          rcases hm with ⟨e, he, hmem⟩
          rw [List.mem_map] at he
          rcases he with ⟨q, hq, rfl⟩
          have hne : p.1 ≠ q.1 ∨ p.2.1 ≠ q.2.1 := by
            by_contra heq
            push Not at heq
            rcases p with ⟨u₁, i₁⟩; rcases q with ⟨u₂, i₂⟩
            dsimp only at heq
            rcases heq with ⟨rfl, hi⟩
            exact hnd_c.1 (by rwa [Fin.ext hi])
          have hd := r.disjoint_layer p.1 p.2 q.1 q.2 hne (hp_t.trans (htl_t q hq).symm)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h1 | h2
          · exact hd.1 h1
          · exact hd.2.1 h2
        · intro hm
          rw [List.mem_flatMap] at hm
          rcases hm with ⟨e, he, hmem⟩
          rw [List.mem_map] at he
          rcases he with ⟨q, hq, rfl⟩
          have hne : p.1 ≠ q.1 ∨ p.2.1 ≠ q.2.1 := by
            by_contra heq
            push Not at heq
            rcases p with ⟨u₁, i₁⟩; rcases q with ⟨u₂, i₂⟩
            dsimp only at heq
            rcases heq with ⟨rfl, hi⟩
            exact hnd_c.1 (by rwa [Fin.ext hi])
          have hd := r.disjoint_layer p.1 p.2 q.1 q.2 hne (hp_t.trans (htl_t q hq).symm)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h1 | h2
          · exact hd.2.2.1 h1
          · exact hd.2.2.2 h2
    exact hgen _ hfilt_nd (fun p hp ↦ by simpa using (List.mem_filter.mp hp).2)
  have hslot_disj : ∀ (p q : Σ u : V, Fin (r.path u).length), p ≠ q →
      let e₁ := toSpec p; let e₂ := toSpec q
      (e₁.x, e₁.slotOut.succ) ≠ (e₂.x, e₂.slotOut.succ) ∧
      (e₁.x, e₁.slotOut.succ) ≠ (e₂.y, e₂.slotIn.succ) ∧
      (e₁.y, e₁.slotIn.succ) ≠ (e₂.x, e₂.slotOut.succ) ∧
      (e₁.y, e₁.slotIn.succ) ≠ (e₂.y, e₂.slotIn.succ) := by
    intro ⟨u₁, i₁⟩ ⟨u₂, i₂⟩ hne
    have hneq : ¬(u₁ = u₂ ∧ i₁.1 = i₂.1) := by
      rintro ⟨rfl, hi⟩; exact hne (by rw [Fin.ext hi])
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      exact hneq (r.slotOut_inj u₁ i₁ u₂ i₂ (congrArg Prod.fst h)
        (Fin.succ_injective _ (congrArg Prod.snd h)))
    · intro h
      exact r.slotOut_ne_slotIn u₁ i₁ u₂ i₂ (congrArg Prod.fst h)
        (Fin.succ_injective _ (congrArg Prod.snd h))
    · intro h
      exact r.slotOut_ne_slotIn u₂ i₂ u₁ i₁ (congrArg Prod.fst h).symm
        (Fin.succ_injective _ (congrArg Prod.snd h).symm)
    · intro h
      exact hneq (r.slotIn_inj u₁ i₁ u₂ i₂ (congrArg Prod.fst h)
        (Fin.succ_injective _ (congrArg Prod.snd h)))
  have hself_disj : ∀ (p : Σ u : V, Fin (r.path u).length),
      ((toSpec p).x, (toSpec p).slotOut.succ) ≠ ((toSpec p).y, (toSpec p).slotIn.succ) := by
    intro ⟨u, i⟩ h
    exact ((r.path u).adj_getVert_succ i.isLt).ne (congrArg Prod.fst h)
  let toPair : (p : Σ u : V, Fin (r.path u).length) → (V × Fin (a + 1)) × (V × Fin (a + 1)) :=
    fun p ↦ (((toSpec p).x, (toSpec p).slotOut.succ), ((toSpec p).y, (toSpec p).slotIn.succ))
  let prepPrefix : ∀ (k : ℕ) (_ : k ≤ r.depth),
      Σ (P : LOCCProtocol G a k) (prepared : List (Σ u : V, Fin (r.path u).length)),
        PLift (prepared.Nodup ∧
          (∀ p, p ∈ prepared ↔ (r.layerOf p.1 p.2).1 < k) ∧
          ∀ b ∈ P.branches,
            b.op * LOCCProtocol.embedZero V a =
              bellConfigMatrix (fun v ↦ (v, 0)) (prepared.map toPair)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨.base (LocalLOCC.id V a), [], ⟨List.nodup_nil, ?_, ?_⟩⟩
      · intro p; simp
      · intro b hb
        rw [LOCCProtocol.branches_base, List.mem_map] at hb
        rcases hb with ⟨ω, _, rfl⟩
        have hkraus : (LocalLOCC.id V a).kraus ω = fun _ ↦ 1 :=
          funext fun v ↦ LocalLOCC.id_kraus ω v
        rw [hkraus, vertexTensorMatrix_one, Matrix.one_mul, List.map_nil,
          bellConfigMatrix_nil_zero]
    | succ k ih =>
      intro hk
      rcases ih (Nat.le_of_succ_le hk) with ⟨Pprev, prepared, ⟨hprep_nd, hprep_iff, hprev_eq⟩⟩
      let t : Fin r.depth := ⟨k, hk⟩
      let curIdx : List (Σ u : V, Fin (r.path u).length) :=
        allIdx.filter fun p ↦ r.layerOf p.1 p.2 = t
      have hcur_nd : curIdx.Nodup := hallIdx_nd.filter _
      have hcur_iff : ∀ p, p ∈ curIdx ↔ (r.layerOf p.1 p.2).1 = k := by
        intro p
        simp only [curIdx, List.mem_filter, hallIdx_mem p.1 p.2, true_and, decide_eq_true_eq,
          Fin.ext_iff, t]
      have hcur_disj_prep : ∀ p ∈ curIdx, p ∉ prepared := by
        intro p hp hmp
        have h1 := (hcur_iff p).mp hp
        have h2 := (hprep_iff p).mp hmp
        omega
      let Pstep := bellLayerToLOCC (layerSpecs t) (hlayer_nd t)
      refine ⟨Pprev.append Pstep, curIdx.reverse ++ prepared, ⟨?_, ?_, ?_⟩⟩
      · rw [List.nodup_append]
        refine ⟨List.nodup_reverse.mpr hcur_nd, hprep_nd, fun p hp q hq heq ↦ ?_⟩
        subst heq
        exact hcur_disj_prep p (List.mem_reverse.mp hp) hq
      · intro p
        simp only [List.mem_append, List.mem_reverse, hcur_iff, hprep_iff]
        omega
      · intro b hb
        obtain ⟨b₁, hb₁, b₂, hb₂, hop⟩ := LOCCProtocol.mem_branches_append Pprev Pstep hb
        rw [hop, Matrix.mul_assoc, hprev_eq b₁ hb₁]
        have hlayer_app := bellLayerToLOCC_apply (layerSpecs t) (hlayer_nd t)
          (prepared.map toPair)
          (by
            intro e he pair hpair
            rw [List.mem_map] at he hpair
            rcases he with ⟨p, hp, rfl⟩
            rcases hpair with ⟨q, hq, rfl⟩
            have hpq : p ≠ q := fun h ↦ hcur_disj_prep p hp (h ▸ hq)
            have hd := hslot_disj p q hpq
            exact ⟨hd.1.symm, hd.2.1.symm, hd.2.2.1.symm, hd.2.2.2.symm⟩)
          (by
            intro pair hpair
            rw [List.mem_map] at hpair
            rcases hpair with ⟨q, _, rfl⟩
            exact ⟨Fin.succ_ne_zero _, Fin.succ_ne_zero _⟩)
          hb₂
        rw [hlayer_app]
        congr 1
        simp only [layerSpecs, List.map_append, List.map_reverse, List.map_map]
        rfl
  rcases prepPrefix r.depth le_rfl with ⟨Pprep, allPrepared, ⟨hallPrep_nd, hallPrep_iff, hprep_eq⟩⟩
  have hallPrep_all : ∀ p, p ∈ allPrepared := fun p ↦ (hallPrep_iff p).mpr (r.layerOf p.1 p.2).isLt
  let targetSlot (u : V) : V × Fin (a + 1) :=
    if h : 0 < (r.path u).length then
      (r.perm u, (r.slotIn u ⟨(r.path u).length - 1, by omega⟩).succ)
    else (u, 0)
  have hvalid_of_subset :
      ∀ (done : Finset V) (rem : List (Σ u : V, Fin (r.path u).length)),
        rem.Nodup →
        (∀ u ∈ done, ∀ i, (⟨u, i⟩ : Σ v, Fin (r.path v).length) ∉ rem) →
        ValidBellConfig (fun u ↦ if u ∈ done then targetSlot u else (u, 0))
          (rem.map toPair) := by
    intro done rem hrem_nd hrem_done
    rw [validBellConfig_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro u₁ u₂ heq
      by_cases h1 : u₁ ∈ done <;> by_cases h2 : u₂ ∈ done
      · simp only [h1, h2, ↓reduceIte, targetSlot] at heq
        split_ifs at heq with hl1 hl2
        · exact r.perm.injective (congrArg Prod.fst heq)
        · exact (Fin.succ_ne_zero _ (congrArg Prod.snd heq)).elim
        · exact (Fin.succ_ne_zero _ (congrArg Prod.snd heq).symm).elim
        · exact congrArg Prod.fst heq
      · simp only [h1, h2, ↓reduceIte, targetSlot] at heq
        split_ifs at heq with hl1
        · exact (Fin.succ_ne_zero _ (congrArg Prod.snd heq)).elim
        · exact congrArg Prod.fst heq
      · simp only [h1, h2, ↓reduceIte, targetSlot] at heq
        split_ifs at heq with hl2
        · exact (Fin.succ_ne_zero _ (congrArg Prod.snd heq).symm).elim
        · exact congrArg Prod.fst heq
      · simp only [h1, h2, ↓reduceIte] at heq
        exact congrArg Prod.fst heq
    · have hgen : ∀ (l : List (Σ u : V, Fin (r.path u).length)), l.Nodup →
          ((l.map toPair).flatMap fun p ↦ [p.1, p.2]).Nodup := by
        intro l
        induction l with
        | nil => intro _; exact List.nodup_nil
        | cons p tl ih =>
          intro hnd_c
          rw [List.nodup_cons] at hnd_c
          simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append,
            List.nodup_cons, List.mem_cons, not_or]
          refine ⟨⟨hself_disj p, ?_⟩, ?_, ih hnd_c.2⟩
          · intro hm
            rw [List.mem_flatMap] at hm
            rcases hm with ⟨pair, hpair, hmem⟩
            rw [List.mem_map] at hpair
            rcases hpair with ⟨q, hq, rfl⟩
            have hpq : p ≠ q := fun h ↦ hnd_c.1 (h ▸ hq)
            have hd := hslot_disj p q hpq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h1 | h2
            · exact hd.1 h1
            · exact hd.2.1 h2
          · intro hm
            rw [List.mem_flatMap] at hm
            rcases hm with ⟨pair, hpair, hmem⟩
            rw [List.mem_map] at hpair
            rcases hpair with ⟨q, hq, rfl⟩
            have hpq : p ≠ q := fun h ↦ hnd_c.1 (h ▸ hq)
            have hd := hslot_disj p q hpq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h1 | h2
            · exact hd.2.2.1 h1
            · exact hd.2.2.2 h2
      exact hgen rem hrem_nd
    · intro v pair hpair
      rw [List.mem_map] at hpair
      rcases hpair with ⟨q, hq, rfl⟩
      by_cases hv : v ∈ done
      · simp only [hv, ↓reduceIte, targetSlot]
        split_ifs with hlv
        · have hvq :
              (⟨v, ⟨(r.path v).length - 1, by omega⟩⟩ : Σ u, Fin (r.path u).length) ≠ q :=
            fun h ↦ hrem_done v hv _ (h ▸ hq)
          have hd := hslot_disj ⟨v, ⟨(r.path v).length - 1, by omega⟩⟩ q hvq
          have hgv : (r.path v).getVert ((r.path v).length - 1 + 1) = r.perm v := by
            rw [Nat.sub_add_cancel hlv, Walk.getVert_length]
          dsimp only [toPair, toSpec] at hd ⊢
          rw [hgv] at hd
          exact ⟨hd.2.2.1, hd.2.2.2⟩
        · exact ⟨fun h ↦ Fin.succ_ne_zero _ (congrArg Prod.snd h).symm,
            fun h ↦ Fin.succ_ne_zero _ (congrArg Prod.snd h).symm⟩
      · simp only [hv, ↓reduceIte]
        exact ⟨fun h ↦ Fin.succ_ne_zero _ (congrArg Prod.snd h).symm,
          fun h ↦ Fin.succ_ne_zero _ (congrArg Prod.snd h).symm⟩
  have htelePath : ∀ (u : V) (done : Finset V) (hu : u ∉ done)
      (rem : List (Σ v : V, Fin (r.path v).length)),
      rem.Nodup →
      (∀ v ∈ done, ∀ i, (⟨v, i⟩ : Σ w, Fin (r.path w).length) ∉ rem) →
      (∀ i : Fin (r.path u).length, (⟨u, i⟩ : Σ w, Fin (r.path w).length) ∈ rem) →
      ∃ (L : LocalLOCC V a) (rem' : List (Σ v : V, Fin (r.path v).length)),
        rem'.Nodup ∧
        (∀ p, p ∈ rem' ↔ p ∈ rem ∧ p.1 ≠ u) ∧
        ∀ ω : Fin L.nOutcomes, ∃ c : ℂ,
          vertexTensorMatrix (L.kraus ω) *
            bellConfigMatrix (fun v ↦ if v ∈ done then targetSlot v else (v, 0))
              (rem.map toPair) =
          c • bellConfigMatrix (fun v ↦ if v ∈ insert u done then targetSlot v else (v, 0))
              (rem'.map toPair) := by
    intro u done hu rem hrem_nd hrem_done hrem_u
    let locAt (k : ℕ) : V → V × Fin (a + 1) :=
      if hk : k = 0 then (fun v ↦ if v ∈ done then targetSlot v else (v, 0))
      else if hlt : k ≤ (r.path u).length then
        Function.update (fun v ↦ if v ∈ done then targetSlot v else (v, 0)) u
          ((r.path u).getVert k, (r.slotIn u ⟨k - 1, by omega⟩).succ)
      else (fun v ↦ if v ∈ done then targetSlot v else (v, 0))
    have hstep_ind : ∀ (k : ℕ) (hk : k ≤ (r.path u).length),
        ∃ (L : LocalLOCC V a) (remk : List (Σ v : V, Fin (r.path v).length)),
          remk.Nodup ∧
          (∀ p, p ∈ remk ↔ p ∈ rem ∧ ¬(p.1 = u ∧ p.2.1 < k)) ∧
          ∀ ω : Fin L.nOutcomes, ∃ c : ℂ,
            vertexTensorMatrix (L.kraus ω) *
              bellConfigMatrix (fun v ↦ if v ∈ done then targetSlot v else (v, 0))
                (rem.map toPair) =
            c • bellConfigMatrix (locAt k) (remk.map toPair) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨LocalLOCC.id V a, rem, hrem_nd, fun p ↦ by simp, fun ω ↦ ⟨1, ?_⟩⟩
        have hkraus : (LocalLOCC.id V a).kraus ω = fun _ ↦ 1 :=
          funext fun v ↦ LocalLOCC.id_kraus ω v
        rw [hkraus, vertexTensorMatrix_one, Matrix.one_mul, one_smul]
        dsimp only [locAt]
        simp only [↓reduceDIte]
      | succ k ih =>
        intro hk
        obtain ⟨Lprev, remk, hremk_nd, hremk_iff, hprev_eq⟩ := ih (Nat.le_of_succ_le hk)
        let idx : Σ v : V, Fin (r.path v).length := ⟨u, ⟨k, hk⟩⟩
        have hidx_mem : idx ∈ remk := (hremk_iff idx).mpr ⟨hrem_u ⟨k, hk⟩, by simp [idx]⟩
        let rem' := remk.erase idx
        have hperm_remk : remk.Perm (idx :: rem') := List.perm_cons_erase hidx_mem
        have hrem'_nd : rem'.Nodup := hremk_nd.erase idx
        have hrem'_iff : ∀ p, p ∈ rem' ↔ p ∈ rem ∧ ¬(p.1 = u ∧ p.2.1 < k + 1) := by
          intro p
          rw [hremk_nd.mem_erase_iff, hremk_iff]
          constructor
          · rintro ⟨hne, hpr, hnlt⟩
            refine ⟨hpr, fun ⟨hpu, hlt⟩ ↦ ?_⟩
            by_cases hlt' : p.2.1 < k
            · exact hnlt ⟨hpu, hlt'⟩
            · apply hne
              rcases p with ⟨v, j⟩
              dsimp only at hpu hlt hlt'
              rcases hpu with rfl
              have hjk : j = ⟨k, hk⟩ := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hlt)
                (Nat.not_lt.mp hlt'))
              simp [idx, hjk]
          · rintro ⟨hpr, hnlt⟩
            refine ⟨?_, hpr, fun ⟨hpu, hlt⟩ ↦ hnlt ⟨hpu, by omega⟩⟩
            intro heq; subst heq; exact hnlt ⟨rfl, Nat.lt_succ_self k⟩
        let vx := (r.path u).getVert k
        let vy := (r.path u).getVert (k + 1)
        have hxy : vx ≠ vy := ((r.path u).adj_getVert_succ hk).ne
        let s₁ : Fin (a + 1) :=
          if hk0 : k = 0 then 0 else (r.slotIn u ⟨k - 1, by omega⟩).succ
        let s₂ : Fin (a + 1) := (r.slotOut u ⟨k, hk⟩).succ
        let tslot : Fin (a + 1) := (r.slotIn u ⟨k, hk⟩).succ
        have hs : s₁ ≠ s₂ := by
          by_cases hk0 : k = 0
          · simp [s₁, s₂, hk0, (Fin.succ_ne_zero _).symm]
          · simp only [s₁, s₂, hk0, ↓reduceDIte]
            intro h
            have heq := Fin.succ_injective _ h
            have hgv : (r.path u).getVert k = (r.path u).getVert (k - 1 + 1) := by
              rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
            exact r.slotOut_ne_slotIn u ⟨k, hk⟩ u ⟨k - 1, by omega⟩ hgv heq.symm
        have hloc_u : locAt k u = (vx, s₁) := by
          by_cases hk0 : k = 0
          · subst hk0; simp [locAt, hu, vx, s₁]
          · have hkle : k ≤ (r.path u).length := Nat.le_of_succ_le hk
            simp [locAt, hk0, hkle, vx, s₁]
        have hloc_next : Function.update (locAt k) u (vy, tslot) = locAt (k + 1) := by
          funext v
          by_cases hvu : v = u
          · rcases hvu with rfl
            simp [locAt, hk, vy, tslot]
          · by_cases hk0 : k = 0
            · subst hk0; simp [locAt, hk, hvu]
            · have hkle : k ≤ (r.path u).length := Nat.le_of_succ_le hk
              simp [locAt, hk0, hkle, hk, hvu]
        have hvalid_k : ValidBellConfig (locAt k) (toPair idx :: rem'.map toPair) := by
          have hbase := (validBellConfig_iff _ _).mp
            (hvalid_of_subset done remk hremk_nd (fun v hv i hm ↦
              hrem_done v hv i ((hremk_iff _).mp hm).1))
          have hremk_perm_map : (remk.map toPair).Perm (toPair idx :: rem'.map toPair) :=
            hperm_remk.map toPair
          rw [validBellConfig_iff]
          refine ⟨?_, ?_, ?_⟩
          · intro v₁ v₂ heq
            by_cases hk0 : k = 0
            · subst hk0; simpa [locAt] using hbase.1 heq
            · have hkle : k ≤ (r.path u).length := Nat.le_of_succ_le hk
              by_cases h1 : v₁ = u <;> by_cases h2 : v₂ = u
              · rw [h1, h2]
              · rcases h1 with rfl
                simp only [locAt, hk0, hkle, ↓reduceDIte, Function.update_self,
                  Function.update_of_ne h2] at heq
                by_cases hv₂ : v₂ ∈ done
                · simp only [hv₂, ↓reduceIte, targetSlot] at heq
                  split_ifs at heq with hl₂
                  · have hne_uv : v₁ ≠ v₂ := fun h ↦ hu (h ▸ hv₂)
                    have hgv1 : (r.path v₁).getVert (k - 1 + 1) = (r.path v₁).getVert k := by
                      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
                    have hgv2 : (r.path v₂).getVert ((r.path v₂).length - 1 + 1) = r.perm v₂ := by
                      rw [Nat.sub_add_cancel hl₂, Walk.getVert_length]
                    have hinj := r.slotIn_inj v₁ ⟨k - 1, by omega⟩ v₂
                      ⟨(r.path v₂).length - 1, by omega⟩
                      (hgv1.trans ((congrArg Prod.fst heq).trans hgv2.symm))
                      (Fin.succ_injective _ (congrArg Prod.snd heq))
                    exact (hne_uv hinj.1).elim
                  · exact (Fin.succ_ne_zero _ (congrArg Prod.snd heq)).elim
                · simp only [hv₂, ↓reduceIte] at heq
                  exact (Fin.succ_ne_zero _ (congrArg Prod.snd heq)).elim
              · rcases h2 with rfl
                simp only [locAt, hk0, hkle, ↓reduceDIte, Function.update_self,
                  Function.update_of_ne h1] at heq
                by_cases hv₁ : v₁ ∈ done
                · simp only [hv₁, ↓reduceIte, targetSlot] at heq
                  split_ifs at heq with hl₁
                  · have hgv1 : (r.path v₁).getVert ((r.path v₁).length - 1 + 1) = r.perm v₁ := by
                      rw [Nat.sub_add_cancel hl₁, Walk.getVert_length]
                    have hgv2 : (r.path v₂).getVert (k - 1 + 1) = (r.path v₂).getVert k := by
                      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
                    have hinj := r.slotIn_inj v₁ ⟨(r.path v₁).length - 1, by omega⟩ v₂
                      ⟨k - 1, by omega⟩
                      (hgv1.trans ((congrArg Prod.fst heq).trans hgv2.symm))
                      (Fin.succ_injective _ (congrArg Prod.snd heq))
                    exact (h1 hinj.1).elim
                  · exact (Fin.succ_ne_zero _ (congrArg Prod.snd heq).symm).elim
                · simp only [hv₁, ↓reduceIte] at heq
                  exact (Fin.succ_ne_zero _ (congrArg Prod.snd heq).symm).elim
              · simp only [locAt, hk0, hkle, ↓reduceDIte, Function.update_of_ne h1,
                  Function.update_of_ne h2] at heq
                exact hbase.1 heq
          · exact (hremk_perm_map.flatMap (fun _ _ ↦ List.Perm.refl _)).nodup_iff.mp hbase.2.1
          · intro v pair hpair
            have hpair_k : pair ∈ remk.map toPair := hremk_perm_map.mem_iff.mpr hpair
            by_cases hvu : v = u
            · rcases hvu with rfl
              rw [hloc_u]
              rw [List.mem_map] at hpair_k
              rcases hpair_k with ⟨q, hq, rfl⟩
              by_cases hk0 : k = 0
              · simp only [s₁, hk0, ↓reduceDIte]
                exact ⟨fun h ↦ Fin.succ_ne_zero _ (congrArg Prod.snd h).symm,
                  fun h ↦ Fin.succ_ne_zero _ (congrArg Prod.snd h).symm⟩
              · simp only [s₁, hk0, ↓reduceDIte]
                have hne_q : (⟨v, ⟨k - 1, by omega⟩⟩ : Σ w, Fin (r.path w).length) ≠ q := by
                  intro heq; subst heq
                  exact ((hremk_iff _).mp hq).2 ⟨rfl, by dsimp only; omega⟩
                have hd := hslot_disj ⟨v, ⟨k - 1, by omega⟩⟩ q hne_q
                have hgv : (r.path v).getVert (k - 1 + 1) = vx := by
                  simp [vx, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
                dsimp only [toPair, toSpec] at hd ⊢
                rw [hgv] at hd
                exact ⟨hd.2.2.1, hd.2.2.2⟩
            · have heq : locAt k v = if v ∈ done then targetSlot v else (v, 0) := by
                by_cases hk0 : k = 0
                · simp [locAt, hk0]
                · have hkle : k ≤ (r.path u).length := Nat.le_of_succ_le hk
                  simp [locAt, hk0, hkle, hvu]
              rw [heq]
              exact hbase.2.2 v pair hpair_k
        let Lhop := teleportHopLOCC hxy hs tslot
        refine ⟨Lprev.comp Lhop, rem', hrem'_nd, hrem'_iff, fun ω ↦ ?_⟩
        let p := finProdFinEquiv.symm ω
        obtain ⟨cprev, hcprev⟩ := hprev_eq p.1
        refine ⟨(1 / 2 : ℂ) * cprev, ?_⟩
        have hkraus : (Lprev.comp Lhop).kraus ω = fun v ↦ Lhop.kraus p.2 v * Lprev.kraus p.1 v :=
          funext fun v ↦ LocalLOCC.comp_kraus Lprev Lhop ω v
        rw [hkraus, ← vertexTensorMatrix_mul, Matrix.mul_assoc, hcprev, Matrix.mul_smul,
          bellConfigMatrix_perm _ (hperm_remk.map toPair)]
        have htp := teleportHop_mul_bellConfigMatrix hxy hs tslot u (locAt k) (rem'.map toPair)
          hloc_u hvalid_k p.2
        have hpair_idx : toPair idx = ((vx, s₂), (vy, tslot)) := rfl
        rw [List.map_cons, hpair_idx, htp, hloc_next, smul_smul, mul_comm]
    obtain ⟨L, rem', hrem'_nd, hrem'_iff, hLeq⟩ := hstep_ind (r.path u).length le_rfl
    have hloc_end : locAt (r.path u).length =
        fun v ↦ if v ∈ insert u done then targetSlot v else (v, 0) := by
      funext v
      by_cases hvu : v = u
      · rcases hvu with rfl
        by_cases hl : (r.path v).length = 0
        · simp [locAt, hl, hu, targetSlot]
        · have hlpos : 0 < (r.path v).length := Nat.pos_of_ne_zero hl
          have hgv : (r.path v).getVert (r.path v).length = r.perm v := Walk.getVert_length _
          simp [locAt, hl, hlpos, targetSlot, hgv]
      · by_cases hl : (r.path u).length = 0
        · simp [locAt, hl, hvu]
        · simp [locAt, hl, hvu]
    refine ⟨L, rem', hrem'_nd, fun p ↦ ?_, fun ω ↦ ?_⟩
    · rw [hrem'_iff p]
      constructor
      · rintro ⟨hpr, hnot⟩
        exact ⟨hpr, fun heq ↦ hnot ⟨heq, by subst heq; exact p.2.isLt⟩⟩
      · rintro ⟨hpr, hne⟩
        exact ⟨hpr, fun ⟨heq, _⟩ ↦ hne heq⟩
    · rcases hLeq ω with ⟨c, hc⟩
      exact ⟨c, by rwa [hloc_end] at hc⟩
  have hteleList : ∀ (us : List V), us.Nodup →
      ∃ (L : LocalLOCC V a) (rem : List (Σ v : V, Fin (r.path v).length)),
        rem.Nodup ∧
        (∀ p, p ∈ rem ↔ p.1 ∉ us) ∧
        ∀ ω : Fin L.nOutcomes, ∃ c : ℂ,
          vertexTensorMatrix (L.kraus ω) *
            bellConfigMatrix (fun v ↦ (v, 0)) (allPrepared.map toPair) =
          c • bellConfigMatrix (fun v ↦ if v ∈ us.toFinset then targetSlot v else (v, 0))
              (rem.map toPair) := by
    intro us
    induction us with
    | nil =>
      intro _
      refine ⟨LocalLOCC.id V a, allPrepared, hallPrep_nd, fun p ↦ by simp [hallPrep_all],
        fun ω ↦ ⟨1, ?_⟩⟩
      have hkraus : (LocalLOCC.id V a).kraus ω = fun _ ↦ 1 :=
        funext fun v ↦ LocalLOCC.id_kraus ω v
      rw [hkraus, vertexTensorMatrix_one, Matrix.one_mul, one_smul]
      simp
    | cons u tl ih =>
      intro hnd_c
      rw [List.nodup_cons] at hnd_c
      obtain ⟨Ltl, remtl, hremtl_nd, hremtl_iff, htl_eq⟩ := ih hnd_c.2
      have hu_not : u ∉ tl.toFinset := by simpa using hnd_c.1
      obtain ⟨Lu, rem', hrem'_nd, hrem'_iff, hu_eq⟩ := htelePath u tl.toFinset hu_not remtl
        hremtl_nd (fun v hv i hm ↦ (hremtl_iff _).mp hm (List.mem_toFinset.mp hv))
        (fun i ↦ (hremtl_iff _).mpr hnd_c.1)
      refine ⟨Ltl.comp Lu, rem', hrem'_nd, fun p ↦ ?_, fun ω ↦ ?_⟩
      · rw [hrem'_iff, hremtl_iff, List.mem_cons, not_or]; tauto
      · let p := finProdFinEquiv.symm ω
        obtain ⟨c₁, hc₁⟩ := htl_eq p.1
        obtain ⟨c₂, hc₂⟩ := hu_eq p.2
        refine ⟨c₂ * c₁, ?_⟩
        have hkraus : (Ltl.comp Lu).kraus ω = fun v ↦ Lu.kraus p.2 v * Ltl.kraus p.1 v :=
          funext fun v ↦ LocalLOCC.comp_kraus Ltl Lu ω v
        rw [hkraus, ← vertexTensorMatrix_mul, Matrix.mul_assoc, hc₁, Matrix.mul_smul, hc₂,
          smul_smul, mul_comm, List.toFinset_cons]
  have hteleAll := hteleList (Finset.univ : Finset V).toList (Finset.nodup_toList _)
  let Ltele : LocalLOCC V a := hteleAll.choose
  have hteleSpec := hteleAll.choose_spec
  let remFin := hteleSpec.choose
  have hremFin_iff : ∀ p, p ∈ remFin ↔ p.1 ∉ (Finset.univ : Finset V).toList :=
    hteleSpec.choose_spec.2.1
  have htele_eq := hteleSpec.choose_spec.2.2
  have hremFin_nil : remFin = [] := by
    cases h : remFin with
    | nil => rfl
    | cons p _ =>
      exfalso
      exact (hremFin_iff p).mp (by rw [h]; exact List.mem_cons_self)
        (Finset.mem_toList.mpr (Finset.mem_univ _))
  let finalSwap : V → Equiv.Perm (Fin (a + 1)) := fun w ↦
    let u := r.perm.symm w
    if h : 0 < (r.path u).length then
      Equiv.swap 0 (r.slotIn u ⟨(r.path u).length - 1, by omega⟩).succ
    else 1
  let Lfinal := LocalLOCC.ofUnitary (fun w ↦ localPermUnitary (finalSwap w))
  let Ptotal : LOCCProtocol G a r.depth :=
    (Pprep.append (.base (Ltele.comp Lfinal))).castDepth (Nat.add_zero _)
  refine ⟨Ptotal, ?_⟩
  rw [LOCCProtocol.implementsClean_iff]
  intro b hb
  have hb' : b ∈ (Pprep.append (.base (Ltele.comp Lfinal))).branches := by
    simpa [Ptotal, LOCCProtocol.branches_castDepth] using hb
  obtain ⟨b₁, hb₁, b₂, hb₂, hop⟩ := LOCCProtocol.mem_branches_append Pprep _ hb'
  rw [LOCCProtocol.branches_base, List.mem_map] at hb₂
  rcases hb₂ with ⟨ω, _, rfl⟩
  let p := finProdFinEquiv.symm ω
  obtain ⟨c, hc⟩ := htele_eq p.1
  refine ⟨c, fun y x ↦ ?_⟩
  rw [hop, Matrix.mul_assoc, hprep_eq b₁ hb₁]
  have hkraus : (Ltele.comp Lfinal).kraus ω = fun v ↦ Lfinal.kraus p.2 v * Ltele.kraus p.1 v :=
    funext fun v ↦ LocalLOCC.comp_kraus Ltele Lfinal ω v
  rw [hkraus, ← vertexTensorMatrix_mul, Matrix.mul_assoc, hc, Matrix.mul_smul]
  dsimp only [remFin] at hremFin_nil
  rw [hremFin_nil, List.map_nil]
  have hLfinal : Lfinal.kraus p.2 =
      fun w ↦ (localPermUnitary (finalSwap w) : Matrix (LocalBasis a) (LocalBasis a) ℂ) :=
    funext fun w ↦ LocalLOCC.ofUnitary_kraus _ p.2 w
  rw [hLfinal]
  simp only [vertexTensorMatrix_localPerm, localPerm_mul_bellConfigMatrix, List.map_nil,
    Matrix.smul_apply, smul_eq_mul]
  congr 1
  have hloc_final :
      (fun v : V ↦ SwapLayer.localSitePerm finalSwap
        (if v ∈ (Finset.univ : Finset V).toList.toFinset then targetSlot v else (v, 0))) =
      fun v ↦ (r.perm v, 0) := by
    funext v
    have hvmem : v ∈ (Finset.univ : Finset V).toList.toFinset := by simp
    have hfs : finalSwap (r.perm v) =
        if h : 0 < (r.path v).length then
          Equiv.swap 0 (r.slotIn v ⟨(r.path v).length - 1, by omega⟩).succ
        else 1 :=
      congrArg (fun u ↦ if h : 0 < (r.path u).length then
        Equiv.swap 0 (r.slotIn u ⟨(r.path u).length - 1, by omega⟩).succ else 1)
        (r.perm.symm_apply_apply v)
    simp only [hvmem, ↓reduceIte, targetSlot]
    by_cases hl : 0 < (r.path v).length
    · simp only [hl, ↓reduceDIte, SwapLayer.localSitePerm_apply, hfs, Equiv.swap_apply_right]
    · have h0 : (r.path v).length = 0 := Nat.eq_zero_of_not_pos hl
      have hfix : r.perm v = v := (Walk.eq_of_length_eq_zero h0).symm
      have hfs1 : finalSwap v = 1 := by
        rw [← hfix, hfs]
        simp only [hl, ↓reduceDIte]
      simp only [hl, ↓reduceDIte, SwapLayer.localSitePerm_apply, hfs1, Equiv.Perm.one_apply]
      exact Prod.ext hfix.symm rfl
  rw [hloc_final, bellConfigMatrix_apply, LOCCProtocol.permMatrix_apply]
  dsimp only
  simp only [List.length_nil, pow_zero]
  have hiff :
      ((∀ v : V, y (r.perm v) 0 = x v) ∧
        (∀ p ∈ ([] : List ((V × Fin (a + 1)) × (V × Fin (a + 1)))),
          y p.1.1 p.1.2 = y p.2.1 p.2.2) ∧
        ∀ s : V × Fin (a + 1), (∀ v : V, (r.perm v, 0) ≠ s) →
          (∀ p ∈ ([] : List ((V × Fin (a + 1)) × (V × Fin (a + 1)))), p.1 ≠ s ∧ p.2 ≠ s) →
          y s.1 s.2 = false) ↔
      ((∀ v : V, y (r.perm v) 0 = x v) ∧ ∀ v : V, ∀ k : Fin a, y v k.succ = false) := by
    constructor
    · rintro ⟨h1, _, h2⟩
      exact ⟨h1, fun v k ↦
        h2 (v, k.succ) (fun w hw ↦ Fin.succ_ne_zero k (congrArg Prod.snd hw).symm)
          (fun _ hp ↦ (List.not_mem_nil hp).elim)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun _ hp ↦ (List.not_mem_nil hp).elim, fun ⟨w, k⟩ hns _ ↦ ?_⟩
      cases k using Fin.cases with
      | zero => exact (hns (r.perm.symm w) (by simp)).elim
      | succ j => exact h2 w j
  split_ifs with hL hR1 hR2 hR2 hR1 hR2 hR2
  · exact (mul_one 1).symm
  · exact (hR2 (hiff.mp hL).2).elim
  · exact (hR1 (hiff.mp hL).1).elim
  · exact (hR1 (hiff.mp hL).1).elim
  · exact (hL (hiff.mpr ⟨hR1, hR2⟩)).elim
  · exact (mul_zero 1).symm
  · exact (zero_mul 1).symm
  · exact (zero_mul 0).symm

/-- Exact-depth compilation of any `TelePhase G a` into an `LOCCProtocol`. -/
noncomputable def TelePhase.toLOCC (ph : TelePhase G a) :
    { P : LOCCProtocol G a ph.depth // P.ImplementsClean ph.perm } :=
  match ph with
  | .swap π P hP => ⟨P.toLOCC, by rw [TelePhase.perm_swap]; exact P.implementsClean_toLOCC hP⟩
  | .tele r => ⟨r.toLOCC.1, by rw [TelePhase.perm_tele]; exact r.toLOCC.2⟩

/-- Exact-depth compilation of any `TeleProtocol G a` into an `LOCCProtocol G a P.depth`. -/
noncomputable def TeleProtocol.toLOCC :
    (P : TeleProtocol G a) → { Q : LOCCProtocol G a P.depth // Q.ImplementsClean P.perm }
  | [] => ⟨.base (LocalLOCC.id V a), by
      change (LOCCProtocol.base (LocalLOCC.id V a)).ImplementsClean (TeleProtocol.perm [])
      rw [LOCCProtocol.implementsClean_iff, TeleProtocol.perm_nil]
      intro b hb
      rw [LOCCProtocol.branches_base, List.mem_map] at hb
      rcases hb with ⟨_, _, rfl⟩
      refine ⟨1, fun y x ↦ ?_⟩
      dsimp only [LocalLOCC.id, LocalLOCC.ofUnitary]
      have h1 : (fun _ : V ↦ ((1 : Matrix.unitaryGroup (LocalBasis a) ℂ) :
          Matrix (LocalBasis a) (LocalBasis a) ℂ)) = fun _ ↦ 1 := rfl
      rw [h1, vertexTensorMatrix_one, Matrix.one_mul, one_mul,
        LOCCProtocol.embedZero_apply, LOCCProtocol.permMatrix_apply]
      simp only [Equiv.refl_apply]
      by_cases h1 : ∀ v : V, y v 0 = x v
      · by_cases h2 : ∀ v : V, ∀ k : Fin a, y v k.succ = false
        · simp [h1, h2]
        · simp [h1, h2]
      · simp [h1]⟩
  | ph :: rest =>
    let q₁ := ph.toLOCC
    let q₂ := TeleProtocol.toLOCC rest
    ⟨q₁.1.append q₂.1, by rw [TeleProtocol.perm_cons]; exact q₁.2.append q₂.2⟩

/-! ### Exact model hierarchy: `rt_LOCC ≤ rt_tele ≤ rt_swap` (`main.tex` L347) -/

/-- Every permutation on a finite connected graph is implementable by an adaptive LOCC protocol. -/
theorem LOCCProtocol.exists_implements (hconn : G.Connected) (a : ℕ) (π : Equiv.Perm V) :
    ∃ d : ℕ, ∃ P : LOCCProtocol G a d, P.Implements π := by
  obtain ⟨P, hP⟩ := SwapProtocol.exists_implements hconn a π
  exact ⟨P.depth, P.toLOCC, (P.implementsClean_toLOCC hP).toImplements⟩

theorem exists_loccProtocol_eq_loccRoutingTime (hconn : G.Connected) (a : ℕ) (π : Equiv.Perm V) :
    ∃ P : LOCCProtocol G a (loccRoutingTime G a π), P.Implements π := by
  have hne : {d : ℕ | ∃ P : LOCCProtocol G a d, P.Implements π}.Nonempty :=
    LOCCProtocol.exists_implements hconn a π
  rw [loccRoutingTime_eq_sInf]
  exact Nat.sInf_mem hne

/-- `rt_LOCC(G, π) ≤ rt_tele(G, π)` (`main.tex` L347). -/
theorem loccRoutingTime_le_teleRoutingTime (hconn : G.Connected) (a : ℕ) (π : Equiv.Perm V) :
    loccRoutingTime G a π ≤ teleRoutingTime G a π := by
  obtain ⟨P, hd, hP⟩ := exists_teleProtocol_eq_teleRoutingTime hconn a π
  rw [TeleProtocol.implements_iff] at hP
  rw [← hd]
  let Q := P.toLOCC
  rw [← hP]
  exact loccRoutingTime_le_of_implements Q.1 Q.2.toImplements

/-- `rt_LOCC(G) ≤ rt_tele(G)` (`main.tex` L347). -/
theorem worstLOCCRoutingTime_le_worstTeleRoutingTime (hconn : G.Connected) (a : ℕ) :
    worstLOCCRoutingTime G a ≤ worstTeleRoutingTime G a :=
  worstLOCCRoutingTime_le fun π ↦
    (loccRoutingTime_le_teleRoutingTime hconn a π).trans (teleRoutingTime_le_worst a π)

/-- Full hierarchy `rt_LOCC(G) ≤ rt_tele(G) ≤ rt_swap(G)` (`main.tex` L347). -/
theorem routing_time_hierarchy (hconn : G.Connected) (a : ℕ) :
    worstLOCCRoutingTime G a ≤ worstTeleRoutingTime G a ∧
      worstTeleRoutingTime G a ≤ worstSwapRoutingTime G a :=
  ⟨worstLOCCRoutingTime_le_worstTeleRoutingTime hconn a,
    worstTeleRoutingTime_le_worstSwapRoutingTime hconn a⟩

end TeleCompilation

end Papers.arxiv_2204_04185
