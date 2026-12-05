module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Chi, Long-Tu Yuan, "The Turán number
   for the edge blow-up of trees: The missing case", arXiv:2206.05162,
   https://arxiv.org/abs/2206.05162, DOI: https://doi.org/10.1016/j.disc.2023.113370. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05162.DecompProperties
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower Bound, Excess Function, and Progressive Induction for `arXiv:2206.05162`

This module formalizes the lower bound (`eq:ex lower bound`), decomposition-family chromatic and
size bounds, excess function $\phi(n)$, and progressive-induction framework of Section 3 of Cheng
Chi and Long-Tu Yuan's paper (`arXiv:2206.05162`), proved under standard Lean axioms:

1. **Decomposition bounds (`familyChromaticNumber_edgeBlowUp`,
   `mem_simonovitsDecompFamily_bound`)**: family chromatic number $p(\{T^{p+1}\}) = p + 1$,
   nonemptiness of bipartite members and $1 \le q$ for bipartite $T \ne \bot$, and the
   finite-embedding bound for members of $\mathcal{M}(\{L\})$.
2. **Lower bound (`eq:ex lower bound`)**: every graph in `IsInExtremalBlowUpFamily T p n` is
   `(T.edgeBlowUp (p + 1))`-free (`free_of_isInExtremalBlowUpFamily`), yielding
   `turanIndepEdgeCount n p q + familyExtremalNum (q - 1) (boundaryFamily T p) ≤`
   `extremalNumber n (T.edgeBlowUp (p + 1))`.
3. **Excess function and progressive induction**: `blowUpExcess T p n` ($\phi(n)$), nonnegativity,
   and `progressive_induction_eventually_zero`.
-/

public section

namespace Papers.arxiv_2206_05162

open SimpleGraph

/-! ### 1. Decomposition Bounds, `1 ≤ q`, and Lower Bound -/

/-- An `r`-colorable graph is `(r + 1)`-clique-free. -/
theorem colorable_cliqueFree_succ {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (h : G.Colorable r) : G.CliqueFree (r + 1) := by
  intro s hs
  obtain ⟨c⟩ := h
  have hinj : Set.InjOn c (s : Set V) := fun u hu v hv hc ↦ by
    by_contra huv
    exact c.valid (hs.isClique hu hv huv) hc
  have hle := Finset.card_le_card_of_injOn c (fun _ _ ↦ Finset.mem_univ _) hinj
  simp only [hs.card_eq, Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- Subgraph containment preserves bipartiteness. -/
theorem isBipartite_of_isContained {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (hsub : G ⊑ H) (hH : H.IsBipartite) : G.IsBipartite := by
  obtain ⟨f⟩ := hsub
  exact hH.of_hom f.toHom

/-- Every tree on a nontrivial vertex type has at least one edge. -/
theorem isTree_ne_bot {W : Type*} [Nontrivial W] {T : SimpleGraph W} (hT : T.IsTree) :
    T ≠ ⊥ := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne W
  obtain ⟨w⟩ := hT.connected u v
  cases w with
  | nil => exact absurd rfl huv
  | cons hadj _ =>
    intro hbot
    rw [hbot] at hadj
    exact hadj

/-- Every finite tree on a nontrivial vertex type has at least one edge
(`1 ≤ T.edgeSet.ncard`). -/
theorem one_le_ncard_edgeSet_of_isTree {W : Type*} [Finite W] [Nontrivial W]
    {T : SimpleGraph W} (hT : T.IsTree) : 1 ≤ T.edgeSet.ncard := by
  have hne : T ≠ ⊥ := isTree_ne_bot hT
  have hadj : ∃ u v : W, T.Adj u v := by
    by_contra! h
    exact hne (SimpleGraph.ext (funext fun u ↦ funext fun v ↦ propext (iff_of_false (h u v) id)))
  obtain ⟨u, v, huv⟩ := hadj
  have hnon : T.edgeSet.Nonempty := ⟨s(u, v), huv⟩
  have hne0 : T.edgeSet.ncard ≠ 0 := by
    intro h0
    rw [Set.ncard_eq_zero (Set.toFinite T.edgeSet)] at h0
    exact hnon.ne_empty h0
  omega

/-- For a nonempty-edge bipartite graph `T` and `3 ≤ p`, `familyChromaticNumber` of
`singletonFamily (T.edgeBlowUp (p + 1))` equals `((p + 1 : ℕ) : ℕ∞)`. -/
theorem familyChromaticNumber_edgeBlowUp {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsBipartite) (hT_ne : T ≠ ⊥) {p : ℕ} (hp : 3 ≤ p) :
    familyChromaticNumber (singletonFamily (T.edgeBlowUp (p + 1))) = ((p + 1 : ℕ) : ℕ∞) := by
  let _ : Fintype W := Fintype.ofFinite W
  let _ : Fintype T.edgeSet := Fintype.ofFinite T.edgeSet
  let _ : Finite (W ⊕ (T.edgeSet × Fin (p + 1 - 2))) := Finite.of_fintype _
  have hcol : T.Colorable (p + 1) := hT.mono (by omega)
  rw [familyChromaticNumber_singletonFamily]
  exact chromaticNumber_edgeBlowUp (by omega) hT_ne hcol

private theorem isDecompEmbeddable_self {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsBipartite) (hT_ne : T ≠ ⊥) {p : ℕ} (hp : 3 ≤ p) :
    IsDecompEmbeddable (singletonFamily (T.edgeBlowUp (p + 1))) T := by
  let _ : Fintype W := Fintype.ofFinite W
  let _ : Fintype T.edgeSet := Fintype.ofFinite T.edgeSet
  let _ : Finite (W ⊕ (T.edgeSet × Fin (p + 1 - 2))) := Finite.of_fintype _
  have hcol : T.Colorable (p - 1) := hT.mono (by omega)
  obtain ⟨N, hcont⟩ := edgeBlowUp_isContained_vertexSplit_join_turanGraph T hcol ∅
  have hiso1 : T.vertexSplit ∅ ≃g T ⊕g (⊥ : SimpleGraph (Fin 0)) :=
    T.vertexSplitEmptyIso.trans
      { toEquiv := (Equiv.sumEmpty W (Fin 0)).symm
        map_rel_iff' := by
          intro a b
          simp }
  have hcont2 : (T.vertexSplit ∅).join (turanGraph ((p - 1) * N) (p - 1)) ⊑
      (T ⊕g (⊥ : SimpleGraph (Fin 0))).join (turanGraph ((p - 1) * N) (p - 1)) :=
    IsContained.join hiso1.isContained IsContained.rfl
  have hchr :
      (familyChromaticNumber (singletonFamily (T.edgeBlowUp (p + 1)))).toNat - 2 = p - 1 := by
    rw [familyChromaticNumber_edgeBlowUp hT hT_ne hp, ENat.toNat_natCast]
    omega
  rw [isDecompEmbeddable_iff, hchr]
  refine ⟨(p - 1) * N, 0, finModelOfFinite (T.edgeBlowUp (p + 1)), ?_, ?_⟩
  · rw [mem_singletonFamily_iff]
    exact ⟨finModelIso _⟩
  · exact (finModelIso _).isContained.trans (hcont.trans hcont2)

/-- `treeBlowUpDecompFamily T p` contains at least one bipartite member. -/
theorem exists_mem_treeBlowUpDecompFamily_isBipartite {W : Type*} [Finite W]
    {T : SimpleGraph W} (hT : T.IsBipartite) (hT_ne : T ≠ ⊥) {p : ℕ} (hp : 3 ≤ p) :
    ∃ P ∈ treeBlowUpDecompFamily T p, P.2.IsBipartite := by
  obtain ⟨P, hP, hsub⟩ :=
    exists_mem_simonovitsDecompFamily_isContained (isDecompEmbeddable_self hT hT_ne hp)
  exact ⟨P, hP, isBipartite_of_isContained hsub hT⟩

/-- Every member of `treeBlowUpDecompFamily T p` has at least one edge. -/
theorem ne_bot_of_mem_treeBlowUpDecompFamily {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsBipartite) (hT_ne : T ≠ ⊥) {p : ℕ} (hp : 3 ≤ p)
    {P : Σ m : ℕ, SimpleGraph (Fin m)} (hP : P ∈ treeBlowUpDecompFamily T p) :
    P.2 ≠ ⊥ := by
  intro hbot
  have hdecomp := (mem_simonovitsDecompFamily_iff.mp hP).1
  obtain ⟨t, v, L, hL, hcont⟩ := isDecompEmbeddable_iff.mp hdecomp
  obtain ⟨eL⟩ := mem_singletonFamily_iff.mp hL
  have hchr :
      (familyChromaticNumber (singletonFamily (T.edgeBlowUp (p + 1)))).toNat = p + 1 := by
    rw [familyChromaticNumber_edgeBlowUp hT hT_ne hp, ENat.toNat_natCast]
  rw [hchr, show p + 1 - 2 = p - 1 by omega] at hcont
  have hcont' : T.edgeBlowUp (p + 1) ⊑
      ((⊥ : SimpleGraph (Fin P.1)) ⊕g (⊥ : SimpleGraph (Fin v))).join
        (turanGraph t (p - 1)) := by
    rw [hbot] at hcont
    exact eL.symm.isContained.trans hcont
  have hp0 : NeZero (p - 1) := ⟨by omega⟩
  let ct := Coloring.turanGraph t (p - 1)
  let col : (((⊥ : SimpleGraph (Fin P.1)) ⊕g (⊥ : SimpleGraph (Fin v))).join
      (turanGraph t (p - 1))).Coloring (Fin p) :=
    Coloring.mk
      (fun x ↦ match x with
        | .inl _ => ⟨p - 1, by omega⟩
        | .inr w => ⟨(ct w).1, by have := (ct w).2; omega⟩)
      (by
        intro x y hxy
        rcases x with u | w₁ <;> rcases y with u' | w₂
        · rw [join_adj_inl] at hxy
          cases u <;> cases u' <;> simp at hxy
        · simp only [ne_eq, Fin.ext_iff]
          have := (ct w₂).2
          omega
        · simp only [ne_eq, Fin.ext_iff]
          have := (ct w₁).2
          omega
        · rw [join_adj_inr] at hxy
          have hne : (ct w₁).1 ≠ (ct w₂).1 := fun h ↦ ct.valid hxy (Fin.ext h)
          simp only [ne_eq, Fin.ext_iff]
          exact hne)
  obtain ⟨f⟩ := hcont'
  have hcol_p : (T.edgeBlowUp (p + 1)).Colorable p := by
    simpa using col.colorable.of_hom f.toHom
  have hle : (T.edgeBlowUp (p + 1)).chromaticNumber ≤ p := hcol_p.chromaticNumber_le
  have heq : (T.edgeBlowUp (p + 1)).chromaticNumber = (p + 1 : ℕ∞) :=
    chromaticNumber_edgeBlowUp (by omega) hT_ne (hT.mono (by omega))
  rw [heq] at hle
  have hnat : p + 1 ≤ p := by exact_mod_cast hle
  omega

/-- For any bipartite graph `T ≠ ⊥` and `3 ≤ p`, `1 ≤ treeBlowUpParamQ T p`. -/
theorem one_le_treeBlowUpParamQ {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsBipartite) (hT_ne : T ≠ ⊥) {p : ℕ} (hp : 3 ≤ p) :
    1 ≤ treeBlowUpParamQ T p := by
  obtain ⟨P, hP, hP_bip, hP_q⟩ :=
    exists_mem_bipartite_indepCoveringNumber_eq
      (exists_mem_treeBlowUpDecompFamily_isBipartite hT hT_ne hp)
  have hne : P.2 ≠ ⊥ := ne_bot_of_mem_treeBlowUpDecompFamily hT hT_ne hp hP
  obtain ⟨U, hU, hU_card⟩ := exists_isIndepVertexCover_ncard_eq_indepCoveringNumber hP_bip
  by_contra! hzero
  have hq0 : treeBlowUpParamQ T p = 0 := by omega
  rw [← treeBlowUpParamQ_def, hq0] at hP_q
  rw [hP_q] at hU_card
  have hU_empty : U = ∅ := (Set.ncard_eq_zero (Set.toFinite U)).mp hU_card
  have hcov : P.2.IsVertexCover (∅ : Set (Fin P.1)) :=
    hU_empty ▸ (isIndepVertexCover_iff.mp hU).2
  apply hne
  ext x y
  simp only [bot_adj, iff_false]
  intro hadj
  rcases hcov hadj with hx | hx <;> exact hx

/-- Every member `P ∈ simonovitsDecompFamily (singletonFamily L)` has at most `Fintype.card W`
vertices, and `L` embeds into `(P.2 ⊕g I_{|W|}).join (turanGraph (r * |W|) r)`. -/
theorem mem_simonovitsDecompFamily_bound
    {W : Type*} [Fintype W] {L : SimpleGraph W}
    {r : ℕ} (hr : 1 ≤ r) (hmin : (familyChromaticNumber (singletonFamily L)).toNat = r + 2)
    {P : Σ m : ℕ, SimpleGraph (Fin m)}
    (hP : P ∈ simonovitsDecompFamily (singletonFamily L)) :
    P.1 ≤ Fintype.card W ∧
      L ⊑ (P.2 ⊕g (⊥ : SimpleGraph (Fin (Fintype.card W)))).join
        (turanGraph (r * Fintype.card W) r) := by
  classical
  have hmem := mem_simonovitsDecompFamily_iff.mp hP
  obtain ⟨t₀, v₀, L', hL', hcont⟩ := isDecompEmbeddable_iff.mp hmem.1
  obtain ⟨eL⟩ := mem_singletonFamily_iff.mp hL'
  rw [hmin, show r + 2 - 2 = r by omega] at hcont
  obtain ⟨φ⟩ := eL.symm.isContained.trans hcont
  let U_P : Set (Fin P.1) := {x : Fin P.1 | ∃ w : W, φ w = .inl (.inl x)}
  let U_V : Set (Fin v₀) := {y : Fin v₀ | ∃ w : W, φ w = .inl (.inr y)}
  let S_T : Set (Fin t₀) := {z : Fin t₀ | ∃ w : W, φ w = .inr z}
  have hU_P_le : Fintype.card U_P ≤ Fintype.card W := by
    refine Fintype.card_le_of_injective (fun x : U_P ↦ Classical.choose x.2) ?_
    intro x₁ x₂ h
    have h1 := Classical.choose_spec x₁.2
    have h2 := Classical.choose_spec x₂.2
    have h12 : φ (Classical.choose x₁.2) = φ (Classical.choose x₂.2) := congrArg φ h
    exact Subtype.ext (Sum.inl.inj (Sum.inl.inj (h1.symm.trans (h12.trans h2))))
  have hU_V_le : Fintype.card U_V ≤ Fintype.card W := by
    refine Fintype.card_le_of_injective (fun y : U_V ↦ Classical.choose y.2) ?_
    intro y₁ y₂ h
    have h1 := Classical.choose_spec y₁.2
    have h2 := Classical.choose_spec y₂.2
    have h12 : φ (Classical.choose y₁.2) = φ (Classical.choose y₂.2) := congrArg φ h
    exact Subtype.ext (Sum.inr.inj (Sum.inl.inj (h1.symm.trans (h12.trans h2))))
  have hS_T_le : Fintype.card S_T ≤ Fintype.card W := by
    refine Fintype.card_le_of_injective (fun z : S_T ↦ Classical.choose z.2) ?_
    intro z₁ z₂ h
    have h1 := Classical.choose_spec z₁.2
    have h2 := Classical.choose_spec z₂.2
    have h12 : φ (Classical.choose z₁.2) = φ (Classical.choose z₂.2) := congrArg φ h
    exact Subtype.ext (Sum.inr.inj (h1.symm.trans (h12.trans h2)))
  let e_V : U_V ↪ Fin (Fintype.card W) :=
    (Fintype.equivFin U_V).toEmbedding.trans (Fin.castLEEmb hU_V_le)
  have hr0 : NeZero r := ⟨by omega⟩
  let C_T : ((turanGraph t₀ r).induce S_T).Coloring (Fin r) :=
    (Coloring.turanGraph t₀ r).comap (Embedding.induce S_T).toHom
  have hC_T_card : ∀ c : Fin r, Fintype.card (C_T.colorClass c) ≤ Fintype.card W := by
    intro c
    exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hS_T_le
  have hg_T_eq : (turanGraph t₀ r).induce S_T ⊑ completeEquipartiteGraph r (Fintype.card W) :=
    isContained_completeEquipartiteGraph_of_colorable C_T (Fintype.card W) hC_T_card
  obtain ⟨g_T⟩ :=
    (isContained_congr_right completeEquipartiteGraph.turanGraph).mp hg_T_eq
  let f_map : W → (U_P ⊕ Fin (Fintype.card W)) ⊕ Fin (r * Fintype.card W) := fun w ↦
    match hφ : φ w with
    | .inl (.inl x) => .inl (.inl ⟨x, w, hφ⟩)
    | .inl (.inr y) => .inl (.inr (e_V ⟨y, w, hφ⟩))
    | .inr z => .inr (g_T ⟨z, w, hφ⟩)
  have hf_inj : Function.Injective f_map := by
    intro w₁ w₂ hw
    dsimp only [f_map] at hw
    split at hw <;> rename_i h1 <;> split at hw <;> rename_i h2
    · have hx : (⟨_, w₁, h1⟩ : U_P) = ⟨_, w₂, h2⟩ :=
        Subtype.ext (Subtype.mk.inj (Sum.inl.inj (Sum.inl.inj hw)))
      have hx' : _ = _ := Subtype.mk.inj hx
      exact φ.injective (h1.trans (by rw [hx']; exact h2.symm))
    · cases Sum.inl.inj hw
    · cases hw
    · cases Sum.inl.inj hw
    · have hy : (⟨_, w₁, h1⟩ : U_V) = ⟨_, w₂, h2⟩ :=
        e_V.injective (Sum.inr.inj (Sum.inl.inj hw))
      have hy' : _ = _ := Subtype.mk.inj hy
      exact φ.injective (h1.trans (by rw [hy']; exact h2.symm))
    · cases hw
    · cases hw
    · cases hw
    · have hz : (⟨_, w₁, h1⟩ : S_T) = ⟨_, w₂, h2⟩ := g_T.injective (Sum.inr.inj hw)
      have hz' : _ = _ := Subtype.mk.inj hz
      exact φ.injective (h1.trans (by rw [hz']; exact h2.symm))
  have hf_copy : Copy L
      (((P.2.induce U_P) ⊕g (⊥ : SimpleGraph (Fin (Fintype.card W)))).join
        (turanGraph (r * Fintype.card W) r)) :=
    { toHom :=
        { toFun := f_map
          map_rel' := by
            intro w₁ w₂ hadj
            have hadjφ : ((P.2 ⊕g (⊥ : SimpleGraph (Fin v₀))).join (turanGraph t₀ r)).Adj
                (φ w₁) (φ w₂) := φ.toHom.map_rel hadj
            dsimp only [f_map]
            split <;> rename_i h1 <;> split <;> rename_i h2
            · rw [h1, h2, join_adj_inl, sum_adj_inl] at hadjφ
              exact join_adj_inl.mpr (sum_adj_inl.mpr hadjφ)
            · rw [h1, h2, join_adj_inl] at hadjφ
              exact absurd hadjφ (by simp)
            · exact join_adj_inl_inr _ _
            · rw [h1, h2, join_adj_inl] at hadjφ
              exact absurd hadjφ (by simp)
            · rw [h1, h2, join_adj_inl] at hadjφ
              exact absurd hadjφ (by simp)
            · exact join_adj_inl_inr _ _
            · exact join_adj_inr_inl _ _
            · exact join_adj_inr_inl _ _
            · rw [h1, h2, join_adj_inr] at hadjφ
              exact join_adj_inr.mpr (g_T.toHom.map_rel hadjφ) }
      injective' := hf_inj }
  let M' := finModelOfFinite (P.2.induce U_P)
  let isoM' : M'.2 ≃g P.2.induce U_P := finModelIso _
  have hM'_emb : IsDecompEmbeddable (singletonFamily L) M'.2 := by
    have hsub2 : (familyChromaticNumber (singletonFamily L)).toNat - 2 = r := by
      rw [hmin]
      omega
    rw [isDecompEmbeddable_iff, hsub2]
    refine ⟨r * Fintype.card W, Fintype.card W, finModelOfFinite L, ?_, ?_⟩
    · rw [mem_singletonFamily_iff]; exact ⟨finModelIso _⟩
    · exact (finModelIso _).isContained.trans
        (hf_copy.isContained.trans
          (IsContained.join (IsContained.sum isoM'.symm.isContained IsContained.rfl)
            IsContained.rfl))
  have hM'_sub : M'.2 ⊑ P.2 := isoM'.isContained.trans ⟨Copy.induce P.2 U_P⟩
  obtain ⟨gP⟩ := hmem.2 M'.2 hM'_emb hM'_sub
  have hP_le : P.1 ≤ Fintype.card W := by
    have hcard := Fintype.card_le_of_injective gP gP.injective
    rw [Fintype.card_fin, Fintype.card_congr isoM'.toEquiv] at hcard
    exact hcard.trans hU_P_le
  have hL_emb : L ⊑ (P.2 ⊕g (⊥ : SimpleGraph (Fin (Fintype.card W)))).join
      (turanGraph (r * Fintype.card W) r) :=
    hf_copy.isContained.trans
      (IsContained.join (IsContained.sum ⟨Copy.induce P.2 U_P⟩ IsContained.rfl) IsContained.rfl)
  exact ⟨hP_le, hL_emb⟩

private theorem turanGraph_isContained_bot_join_turanGraph (m : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    turanGraph m p ⊑
      (⊥ : SimpleGraph (Fin m)).join (turanGraph ((p - 1) * m) (p - 1)) := by
  let f : Fin m → Fin m ⊕ Fin ((p - 1) * m) := fun x ↦
    if x.1 % p = 0 then .inl x
    else .inr ⟨(x.1 % p - 1) + (p - 1) * x.1, by
      have h1 : x.1 % p - 1 < p - 1 := by
        have := Nat.mod_lt x.1 (by omega : 0 < p)
        omega
      have h2 : x.1 + 1 ≤ m := x.2
      nlinarith⟩
  refine ⟨{
    toHom :=
      { toFun := f
        map_rel' := by
          intro x y hxy
          rw [turanGraph_adj] at hxy
          dsimp only [f]
          by_cases hx : x.1 % p = 0 <;> by_cases hy : y.1 % p = 0
          · exact False.elim (hxy (hx.trans hy.symm))
          · simp only [hx, hy, ↓reduceIte]
            exact join_adj_inl_inr _ _
          · simp only [hx, hy, ↓reduceIte]
            exact join_adj_inr_inl _ _
          · simp only [hx, hy, ↓reduceIte]
            rw [join_adj_inr, turanGraph_adj]
            have hxp : x.1 % p < p := Nat.mod_lt _ (by omega)
            have hyp : y.1 % p < p := Nat.mod_lt _ (by omega)
            have hxmod : ((x.1 % p - 1) + (p - 1) * x.1) % (p - 1) = x.1 % p - 1 := by
              rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            have hymod : ((y.1 % p - 1) + (p - 1) * y.1) % (p - 1) = y.1 % p - 1 := by
              rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            change ((x.1 % p - 1) + (p - 1) * x.1) % (p - 1) ≠
              ((y.1 % p - 1) + (p - 1) * y.1) % (p - 1)
            rw [hxmod, hymod]
            omega }
    injective' := by
      intro x y hxy
      change f x = f y at hxy
      dsimp only [f] at hxy
      by_cases hx : x.1 % p = 0 <;> by_cases hy : y.1 % p = 0 <;>
        simp only [hx, hy, ↓reduceIte] at hxy
      · exact Sum.inl.inj hxy
      · cases hxy
      · cases hxy
      · have hval := congrArg Fin.val (Sum.inr.inj hxy)
        have hxp : x.1 % p < p := Nat.mod_lt _ (by omega)
        have hyp : y.1 % p < p := Nat.mod_lt _ (by omega)
        have hxdiv : ((x.1 % p - 1) + (p - 1) * x.1) / (p - 1) = x.1 := by
          rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have hydiv : ((y.1 % p - 1) + (p - 1) * y.1) / (p - 1) = y.1 := by
          rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have heq := congrArg (· / (p - 1)) hval
        rw [hxdiv, hydiv] at heq
        exact Fin.ext heq }⟩

/-- Every graph in `IsInExtremalBlowUpFamily T p n` is `(T.edgeBlowUp (p + 1))`-free. -/
theorem free_of_isInExtremalBlowUpFamily {W : Type*} [Finite W]
    {T : SimpleGraph W} (hT : T.IsBipartite) (hT_ne : T ≠ ⊥) {p n : ℕ} (hp : 3 ≤ p)
    {V : Type*} {G : SimpleGraph V} (hG : IsInExtremalBlowUpFamily T p n G) :
    (T.edgeBlowUp (p + 1)).Free G := by
  let _ : Fintype W := Fintype.ofFinite W
  let _ : Fintype T.edgeSet := Fintype.ofFinite T.edgeSet
  let _ : Finite (W ⊕ (T.edgeSet × Fin (p + 1 - 2))) := Finite.of_fintype _
  obtain ⟨_, Q, hQ, ⟨eG⟩⟩ := isInExtremalBlowUpFamily_iff.mp hG
  have hQ_free : FamilyFree (boundaryFamily T p) Q := (isFamilyExtremal_iff.mp hQ).1
  intro ⟨hcopy⟩
  let q := treeBlowUpParamQ T p
  let m := n - (q - 1)
  have hcont : T.edgeBlowUp (p + 1) ⊑ Q.join (turanGraph m p) :=
    hcopy.isContained.trans eG.isContained
  have hturan := turanGraph_isContained_bot_join_turanGraph m (by omega : 2 ≤ p)
  have hjoin1 : Q.join (turanGraph m p) ⊑
      Q.join ((⊥ : SimpleGraph (Fin m)).join (turanGraph ((p - 1) * m) (p - 1))) :=
    IsContained.join IsContained.rfl hturan
  have hjoin2 :
      (Q.join (⊥ : SimpleGraph (Fin m))).join (turanGraph ((p - 1) * m) (p - 1)) ⊑
        ((Q.join (⊥ : SimpleGraph (Fin m))) ⊕g (⊥ : SimpleGraph (Fin 0))).join
          (turanGraph ((p - 1) * m) (p - 1)) := by
    have heq : (Q.join (⊥ : SimpleGraph (Fin m))) ≃g
        (Q.join (⊥ : SimpleGraph (Fin m))) ⊕g (⊥ : SimpleGraph (Fin 0)) :=
      { toEquiv := (Equiv.sumEmpty _ (Fin 0)).symm
        map_rel_iff' := by
          intro a b
          cases a <;> cases b <;> simp }
    exact IsContained.join heq.isContained IsContained.rfl
  have hsub2 :
      (familyChromaticNumber (singletonFamily (T.edgeBlowUp (p + 1)))).toNat - 2 = p - 1 := by
    rw [familyChromaticNumber_edgeBlowUp hT hT_ne hp, ENat.toNat_natCast]
    omega
  have hdecomp : IsDecompEmbeddable (singletonFamily (T.edgeBlowUp (p + 1)))
      (Q.join (⊥ : SimpleGraph (Fin m))) := by
    rw [isDecompEmbeddable_iff, hsub2]
    refine ⟨(p - 1) * m, 0, finModelOfFinite (T.edgeBlowUp (p + 1)), ?_, ?_⟩
    · rw [mem_singletonFamily_iff]; exact ⟨finModelIso _⟩
    · exact (finModelIso _).isContained.trans
        (hcont.trans (hjoin1.trans (Iso.joinAssoc.symm.isContained.trans hjoin2)))
  obtain ⟨P, hP, ⟨g⟩⟩ := exists_mem_simonovitsDecompFamily_isContained hdecomp
  let A : Set (Fin P.1) := {v : Fin P.1 | ∃ u : Fin (q - 1), g v = .inl u}
  have hA_cov : P.2.IsVertexCover A := by
    intro v₁ v₂ hadj
    have hadjg : (Q.join (⊥ : SimpleGraph (Fin m))).Adj (g v₁) (g v₂) := g.toHom.map_rel hadj
    by_contra! hnot
    rcases hnot with ⟨h1, h2⟩
    have hv1 : ∃ y₁ : Fin m, g v₁ = .inr y₁ := by
      cases hg1 : g v₁ with
      | inl u => exact False.elim (h1 ⟨u, hg1⟩)
      | inr y => exact ⟨y, rfl⟩
    have hv2 : ∃ y₂ : Fin m, g v₂ = .inr y₂ := by
      cases hg2 : g v₂ with
      | inl u => exact False.elim (h2 ⟨u, hg2⟩)
      | inr y => exact ⟨y, rfl⟩
    obtain ⟨y₁, hy₁⟩ := hv1
    obtain ⟨y₂, hy₂⟩ := hv2
    rw [hy₁, hy₂, join_adj_inr] at hadjg
    exact hadjg
  have hA_card : A.ncard ≤ q - 1 := by
    let _ : Fintype A := Fintype.ofFinite A
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    have hinj : Function.Injective (fun v : A ↦ Classical.choose v.2) := by
      intro v₁ v₂ hv
      have h1 := Classical.choose_spec v₁.2
      have h2 := Classical.choose_spec v₂.2
      have h12 : g v₁.1 = g v₂.1 := h1.trans ((congrArg Sum.inl hv).trans h2.symm)
      exact Subtype.ext (g.injective h12)
    simpa using Fintype.card_le_of_injective _ hinj
  have hvc_le : P.2.vertexCoverNumNat ≤ q - 1 :=
    (vertexCoverNumNat_le_of_isVertexCover hA_cov).trans hA_card
  have hex : ∃ P' ∈ treeBlowUpDecompFamily T p,
      P'.2.vertexCoverNumNat ≤ treeBlowUpParamQ T p - 1 := ⟨P, hP, hvc_le⟩
  let B := finModelOfFinite (P.2.induce A)
  have hB_mem : B ∈ boundaryFamily T p := by
    rw [boundaryFamily_of_exists hex]
    exact ⟨P, hP, A, hA_cov, hA_card, ⟨finModelIso _⟩⟩
  let fAQ : Copy (P.2.induce A) Q :=
    { toHom :=
        { toFun := fun v ↦ Classical.choose v.2
          map_rel' := by
            intro v₁ v₂ hadj
            have hadjg : (Q.join (⊥ : SimpleGraph (Fin m))).Adj (g v₁.1) (g v₂.1) :=
              g.toHom.map_rel hadj
            have h1 := Classical.choose_spec v₁.2
            have h2 := Classical.choose_spec v₂.2
            rw [h1, h2, join_adj_inl] at hadjg
            exact hadjg }
      injective' := by
        intro v₁ v₂ hv
        have h1 := Classical.choose_spec v₁.2
        have h2 := Classical.choose_spec v₂.2
        have h12 : g v₁.1 = g v₂.1 :=
          h1.trans ((congrArg (Sum.inl : Fin (q - 1) → _) hv).trans h2.symm)
        exact Subtype.ext (g.injective h12) }
  exact familyFree_iff.mp hQ_free B hB_mem
    ⟨fAQ.comp (finModelIso (P.2.induce A)).toCopy⟩

/-- **Lower bound (`eq:ex lower bound`)**: For any finite bipartite graph `T ≠ ⊥`, `3 ≤ p`, and
`treeBlowUpParamQ T p - 1 ≤ n`,
`turanIndepEdgeCount n p q + familyExtremalNum (q - 1) (boundaryFamily T p) ≤`
`extremalNumber n (T.edgeBlowUp (p + 1))`. -/
theorem turanIndepEdgeCount_add_extremalNumber_le_extremalNumber
    {W : Type*} [Finite W] {T : SimpleGraph W} (hT : T.IsBipartite) (hT_ne : T ≠ ⊥)
    {p n : ℕ} (hp : 3 ≤ p) (hn : treeBlowUpParamQ T p - 1 ≤ n) :
    turanIndepEdgeCount n p (treeBlowUpParamQ T p) +
        familyExtremalNum (treeBlowUpParamQ T p - 1) (boundaryFamily T p) ≤
      extremalNumber n (T.edgeBlowUp (p + 1)) := by
  have hq1 : 1 ≤ treeBlowUpParamQ T p := one_le_treeBlowUpParamQ hT hT_ne hp
  obtain ⟨H, hH⟩ := exists_isInExtremalBlowUpFamily T p n hq1 hn
  have hfree : (T.edgeBlowUp (p + 1)).Free H :=
    free_of_isInExtremalBlowUpFamily hT hT_ne hp hH
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  rw [← hH.card_edgeFinset]
  simpa using card_edgeFinset_le_extremalNumber hfree

/-! ### 2. Excess Function $\phi(n)$ and Progressive Induction -/

/-- The excess function
$\phi(n) = \mathrm{ex}(n, T^{p+1}) - h'(n, p, q) - \mathrm{ex}(q - 1, \mathcal{B})$
from Section 3 of `arXiv:2206.05162`. -/
noncomputable def blowUpExcess {W : Type*} (T : SimpleGraph W) (p n : ℕ) : ℤ :=
  (extremalNumber n (T.edgeBlowUp (p + 1)) : ℤ) -
    ((turanIndepEdgeCount n p (treeBlowUpParamQ T p) +
      familyExtremalNum (treeBlowUpParamQ T p - 1) (boundaryFamily T p)) : ℤ)

/-- Definitional unfolding of `blowUpExcess`. -/
theorem blowUpExcess_def {W : Type*} (T : SimpleGraph W) (p n : ℕ) :
    blowUpExcess T p n =
      (extremalNumber n (T.edgeBlowUp (p + 1)) : ℤ) -
        ((turanIndepEdgeCount n p (treeBlowUpParamQ T p) +
          familyExtremalNum (treeBlowUpParamQ T p - 1) (boundaryFamily T p)) : ℤ) := by
  rw [blowUpExcess]

/-- Nonnegativity of `blowUpExcess T p n` for `treeBlowUpParamQ T p - 1 ≤ n`. -/
theorem blowUpExcess_nonneg {W : Type*} [Finite W] {T : SimpleGraph W} (hT : T.IsBipartite)
    (hT_ne : T ≠ ⊥) {p n : ℕ} (hp : 3 ≤ p) (hn : treeBlowUpParamQ T p - 1 ≤ n) :
    0 ≤ blowUpExcess T p n := by
  rw [blowUpExcess_def, sub_nonneg]
  exact_mod_cast turanIndepEdgeCount_add_extremalNumber_le_extremalNumber hT hT_ne hp hn

/-- **Progressive induction reduction**: if `f : ℕ → ℤ` is nonnegative for `n ≥ n₀` and whenever
`n > n₀` and `f n > 0` there is a step `1 ≤ d ≤ B` with `f n < f (n - d)`, then `f n = 0` for
all sufficiently large `n`. -/
theorem progressive_induction_eventually_zero {f : ℕ → ℤ} {n₀ B : ℕ} (hB : 1 ≤ B)
    (hf_nonneg : ∀ n, n₀ ≤ n → 0 ≤ f n)
    (hstep : ∀ n, n₀ < n → 0 < f n → ∃ d, 1 ≤ d ∧ d ≤ B ∧ f n < f (n - d)) :
    ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → f n = 0 := by
  let S : Finset ℤ := (Finset.range (n₀ + 1)).image f
  have hS_ne : S.Nonempty := ⟨f n₀, Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega))⟩
  let K : ℤ := S.max' hS_ne
  have hK_nonneg : 0 ≤ K := by
    have hmem : f n₀ ∈ S := Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega))
    exact (hf_nonneg n₀ le_rfl).trans (Finset.le_max' S (f n₀) hmem)
  have hle_K : ∀ n, f n ≤ K := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n ≤ n₀
      · have hmem : f n ∈ S := Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega))
        exact Finset.le_max' S (f n) hmem
      · have hn_gt : n₀ < n := by omega
        by_cases hpos : 0 < f n
        · obtain ⟨d, hd1, _, hlt⟩ := hstep n hn_gt hpos
          have hlt_n : n - d < n := by omega
          exact hlt.le.trans (ih (n - d) hlt_n)
        · exact (le_of_not_gt hpos).trans hK_nonneg
  have hind : ∀ k n : ℕ, n₀ + k * B ≤ n → f n ≤ max 0 (K - (k : ℤ)) := by
    intro k
    induction k with
    | zero =>
      intro n _
      simpa using (hle_K n).trans (le_max_right 0 K)
    | succ k ih =>
      intro n hn
      by_cases hpos : 0 < f n
      · have hn_gt : n₀ < n := by
          have : 1 ≤ (k + 1) * B := Nat.mul_pos (Nat.succ_pos k) hB
          omega
        obtain ⟨d, _, hdB, hlt⟩ := hstep n hn_gt hpos
        have hsub : n₀ + k * B ≤ n - d := by
          have hmul : (k + 1) * B = k * B + B := Nat.succ_mul k B
          omega
        have hih := ih (n - d) hsub
        have hpos_K : 0 < K - (k : ℤ) := by
          by_contra! hnonpos
          have hmax0 : max 0 (K - (k : ℤ)) = 0 := max_eq_left hnonpos
          rw [hmax0] at hih
          linarith
        have hmax_eq : max 0 (K - (k : ℤ)) = K - (k : ℤ) := max_eq_right hpos_K.le
        rw [hmax_eq] at hih
        have hle_sub : f n ≤ K - ((k + 1 : ℕ) : ℤ) := by
          push_cast
          linarith
        exact hle_sub.trans (le_max_right 0 _)
      · exact (le_of_not_gt hpos).trans (le_max_left 0 _)
  refine ⟨n₀ + (K.toNat + 1) * B, fun n hn ↦ ?_⟩
  have hn₀ : n₀ ≤ n := le_trans (Nat.le_add_right _ _) hn
  have h1 := hf_nonneg n hn₀
  have h2 := hind (K.toNat + 1) n hn
  have hK_le : K ≤ (K.toNat + 1 : ℕ) := by
    have : K ≤ (K.toNat : ℤ) := Int.self_le_toNat K
    push_cast
    linarith
  have hmax0 : max 0 (K - ((K.toNat + 1 : ℕ) : ℤ)) = 0 := max_eq_left (sub_nonpos.mpr hK_le)
  rw [hmax0] at h2
  exact le_antisymm h2 h1

end Papers.arxiv_2206_05162
