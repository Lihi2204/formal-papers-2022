module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kozachinskiy, "Infinite
   Separation between General and Chromatic Memory", arXiv:2208.02691,
   https://arxiv.org/abs/2208.02691. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02691.Defs

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Range

/-!
# Arena Embeddings, Strategy Pullback, and Memory Monotonicity (`arXiv:2208.02691`)

Transport of arenas, paths, strategies, and memory structures along injective color maps and
vertex bijections. Establishes monotonicity of `genMem` and `chrMem` under restricting to a
subset of colors (`genMem_comap_le`, `chrMem_comap_le`) and universe-polymorphic transport of
memory bounds to arenas in arbitrary universes.

## Main definitions

- `Arena.map`, `Arena.mapEdge`, `Arena.mapEdgeEquiv`: mapping an arena along a color embedding
  and vertex equivalence.
- `Strategy.mapEquiv`, `Strategy.pullback`, `MemoryStructure.pullback`: transport of strategies
  and memory structures.

## Main results

- `genMem_comap_le`, `chrMem_comap_le`: restricting the color alphabet cannot increase `genMem`
  or `chrMem`.
- `exists_optimal_generalMemory_of_bound`, `exists_optimal_chromaticMemory_of_bound`:
  universe-polymorphic transport of `genMem`/`chrMem` bounds to arbitrary finite vertex types.
-/

public section

namespace Papers.arxiv_2208_02691

universe u v w

section Transport

variable {C : Type u} {C' : Type*} {V : Type v} {V' : Type*}

/-- Map an arena along a color map `f : C → C'` and a vertex equivalence `eV : V ≃ V'`. -/
def Arena.map (A : Arena C V) (f : C → C') (eV : V ≃ V') : Arena C' V' where
  finiteV := (Equiv.finite_iff eV).mp A.finiteV
  nonemptyV := eV.nonempty_congr.mp A.nonemptyV
  protagonist := eV.symm ⁻¹' A.protagonist
  edges := (fun e : ArenaEdge C V ↦ ArenaEdge.mk (eV e.source) (f e.color) (eV e.target)) ''
    A.edges
  finite_edges := A.finite_edges.image _
  total := by
    intro s'
    obtain ⟨c, t, hmem⟩ := A.total (eV.symm s')
    refine ⟨f c, eV t, ⟨ArenaEdge.mk (eV.symm s') c t, hmem, ?_⟩⟩
    simp only [Equiv.apply_symm_apply]

/-- Push an edge forward along `Arena.map`. -/
def Arena.mapEdge (A : Arena C V) (f : C → C') (eV : V ≃ V') (e : A.Edge) :
    (A.map f eV).Edge where
  source := eV e.source
  color := f e.color
  target := eV e.target
  mem := ⟨⟨e.source, e.color, e.target⟩, e.mem, rfl⟩

/-- Source of `Arena.mapEdge`. -/
@[simp]
theorem Arena.source_mapEdge (A : Arena C V) (f : C → C') (eV : V ≃ V') (e : A.Edge) :
    (A.mapEdge f eV e).source = eV e.source := by rfl

/-- Color of `Arena.mapEdge`. -/
@[simp]
theorem Arena.color_mapEdge (A : Arena C V) (f : C → C') (eV : V ≃ V') (e : A.Edge) :
    (A.mapEdge f eV e).color = f e.color := by rfl

/-- Target of `Arena.mapEdge`. -/
@[simp]
theorem Arena.target_mapEdge (A : Arena C V) (f : C → C') (eV : V ≃ V') (e : A.Edge) :
    (A.mapEdge f eV e).target = eV e.target := by rfl

/-- Protagonist vertex membership in `Arena.map`. -/
theorem Arena.mem_protagonist_map (A : Arena C V) (f : C → C') (eV : V ≃ V') (v' : V') :
    v' ∈ (A.map f eV).protagonist ↔ eV.symm v' ∈ A.protagonist := by rfl

/-- When `f : C → C'` is injective, `Arena.mapEdge` yields an equivalence on edge types. -/
noncomputable def Arena.mapEdgeEquiv (A : Arena C V) {f : C → C'} (hf : Function.Injective f)
    (eV : V ≃ V') : A.Edge ≃ (A.map f eV).Edge := by
  classical
  refine Equiv.ofBijective (A.mapEdge f eV) ⟨?_, ?_⟩
  · intro e₁ e₂ h
    have hs : e₁.source = e₂.source := eV.injective (congrArg Arena.Edge.source h)
    have hc : e₁.color = e₂.color := hf (congrArg Arena.Edge.color h)
    have ht : e₁.target = e₂.target := eV.injective (congrArg Arena.Edge.target h)
    exact Arena.Edge.ext hs hc ht
  · intro e'
    rcases e'.mem with ⟨⟨s, c, t⟩, hmem, heq⟩
    refine ⟨⟨s, c, t, hmem⟩, ?_⟩
    cases e'
    cases heq
    rfl

private theorem isValidEdgeList_map {A : Arena C V} (f : C → C') (eV : V ≃ V')
    {v : V} {es : List A.Edge} (hv : IsValidEdgeList v es) :
    IsValidEdgeList (A := A.map f eV) (eV v) (es.map (A.mapEdge f eV)) := by
  induction es generalizing v with
  | nil => exact isValidEdgeList_nil (eV v)
  | cons e es ih =>
    rw [isValidEdgeList_cons_iff] at hv
    rw [List.map_cons, isValidEdgeList_cons_iff]
    exact ⟨congrArg eV hv.1, ih hv.2⟩

private theorem listTarget_map {A : Arena C V} (f : C → C') (eV : V ≃ V')
    (v : V) (es : List A.Edge) :
    listTarget (A := A.map f eV) (eV v) (es.map (A.mapEdge f eV)) = eV (listTarget v es) := by
  induction es generalizing v with
  | nil => simp
  | cons e es ih =>
    rw [List.map_cons, listTarget_cons, listTarget_cons, Arena.target_mapEdge]
    exact ih e.target

/-- Map a finite path along `Arena.map`. -/
def FinPath.map {A : Arena C V} (f : C → C') (eV : V ≃ V') (p : FinPath A) :
    FinPath (A.map f eV) where
  start := eV p.start
  edges := p.edges.map (A.mapEdge f eV)
  valid := isValidEdgeList_map f eV p.valid

/-- Starting vertex of `FinPath.map`. -/
@[simp]
theorem FinPath.start_map {A : Arena C V} (f : C → C') (eV : V ≃ V') (p : FinPath A) :
    (p.map f eV).start = eV p.start := by rfl

/-- Edge list of `FinPath.map`. -/
@[simp]
theorem FinPath.edges_map {A : Arena C V} (f : C → C') (eV : V ≃ V') (p : FinPath A) :
    (p.map f eV).edges = p.edges.map (A.mapEdge f eV) := by rfl

/-- Target vertex of `FinPath.map`. -/
theorem FinPath.target_map {A : Arena C V} (f : C → C') (eV : V ≃ V') (p : FinPath A) :
    (p.map f eV).target = eV p.target := by
  rw [FinPath.target_eq, FinPath.target_eq, FinPath.start_map, FinPath.edges_map]
  exact listTarget_map f eV p.start p.edges

/-- Color list of `FinPath.map`. -/
theorem FinPath.colors_map {A : Arena C V} (f : C → C') (eV : V ≃ V') (p : FinPath A) :
    (p.map f eV).colors = p.colors.map f := by
  rw [FinPath.colors_eq, FinPath.colors_eq, FinPath.edges_map, List.map_map, List.map_map]
  rfl

/-- Mapping a zero-length path yields a zero-length path. -/
theorem FinPath.map_nil {A : Arena C V} (f : C → C') (eV : V ≃ V') (v : V) :
    (FinPath.nil (A := A) v).map f eV = FinPath.nil (eV v) :=
  FinPath.ext (by simp) (by simp)

/-- Mapping `snoc` commutes with `FinPath.map`. -/
theorem FinPath.map_snoc {A : Arena C V} (f : C → C') (eV : V ≃ V') (p : FinPath A)
    (e : A.Edge) (he : e.source = p.target) :
    (p.snoc e he).map f eV =
      (p.map f eV).snoc (A.mapEdge f eV e) (by rw [p.target_map f eV]; exact congrArg eV he) :=
  FinPath.ext (by simp) (by simp)

/-- Map an infinite path along `Arena.map`. -/
def InfPath.map {A : Arena C V} (f : C → C') (eV : V ≃ V') (P : InfPath A) :
    InfPath (A.map f eV) where
  edges := P.edges.map (A.mapEdge f eV)
  valid := fun i ↦ congrArg eV (P.valid i)

/-- Source vertex of `InfPath.map`. -/
@[simp]
theorem InfPath.source_map {A : Arena C V} (f : C → C') (eV : V ≃ V') (P : InfPath A) :
    (P.map f eV).source = eV P.source := by
  rw [InfPath.source_eq, InfPath.source_eq]
  rfl

/-- Color sequence of `InfPath.map`. -/
theorem InfPath.colors_map {A : Arena C V} (f : C → C') (eV : V ≃ V') (P : InfPath A) :
    (P.map f eV).colors = P.colors.map f := by
  rw [InfPath.colors_eq, InfPath.colors_eq]
  rfl

/-- Finite prefixes commute with `InfPath.map`. -/
theorem InfPath.take_map {A : Arena C V} (f : C → C') (eV : V ≃ V') (P : InfPath A) (n : ℕ) :
    (P.map f eV).take n = (P.take n).map f eV := by
  refine FinPath.ext (by simp) ?_
  rw [InfPath.edges_take, FinPath.edges_map, InfPath.edges_take, List.map_ofFn]
  rfl

private theorem exists_preimage_finPath {A : Arena C V} {f : C → C'} (hf : Function.Injective f)
    (eV : V ≃ V') (p' : FinPath (A.map f eV)) :
    ∃ p : FinPath A, p.map f eV = p' := by
  let eE := A.mapEdgeEquiv hf eV
  induction p' using FinPath.snoc_induction with
  | hnil v' =>
    refine ⟨FinPath.nil (eV.symm v'), ?_⟩
    rw [FinPath.map_nil, Equiv.apply_symm_apply]
  | hsnoc q' e' he' ih =>
    rcases ih with ⟨q, hq⟩
    let e := eE.symm e'
    have he_eq : A.mapEdge f eV e = e' := eE.apply_symm_apply e'
    have he_src : e.source = q.target := by
      apply eV.injective
      calc eV e.source = (A.mapEdge f eV e).source := rfl
        _ = e'.source := congrArg Arena.Edge.source he_eq
        _ = q'.target := he'
        _ = (q.map f eV).target := by rw [hq]
        _ = eV q.target := q.target_map f eV
    refine ⟨q.snoc e he_src, FinPath.ext ?_ ?_⟩
    · rw [FinPath.start_map, FinPath.start_snoc, ← FinPath.start_map f eV q, hq,
        FinPath.start_snoc]
    · rw [FinPath.edges_map, FinPath.edges_snoc, List.map_append, List.map_singleton,
        ← FinPath.edges_map f eV q, hq, he_eq, FinPath.edges_snoc]

/-- Transport a strategy forward along an injective color map and a vertex equivalence. -/
noncomputable def Strategy.mapEquiv {A : Arena C V} {f : C → C'} (hf : Function.Injective f)
    (eV : V ≃ V') (S : Strategy A) : Strategy (A.map f eV) where
  move p' hp' :=
    let p := (exists_preimage_finPath hf eV p').choose
    have hp : p.map f eV = p' := (exists_preimage_finPath hf eV p').choose_spec
    have hprot : p.target ∈ A.protagonist := by
      have ht : eV p.target = p'.target :=
        (p.target_map f eV).symm.trans (congrArg FinPath.target hp)
      have hm := (Arena.mem_protagonist_map A f eV p'.target).mp hp'
      rwa [← ht, Equiv.symm_apply_apply] at hm
    A.mapEdge f eV (S.move p hprot)
  source_move p' hp' := by
    let p := (exists_preimage_finPath hf eV p').choose
    have hp : p.map f eV = p' := (exists_preimage_finPath hf eV p').choose_spec
    have hprot : p.target ∈ A.protagonist := by
      have ht : eV p.target = p'.target :=
        (p.target_map f eV).symm.trans (congrArg FinPath.target hp)
      have hm := (Arena.mem_protagonist_map A f eV p'.target).mp hp'
      rwa [← ht, Equiv.symm_apply_apply] at hm
    change eV (S.move p hprot).source = p'.target
    rw [S.source_move p hprot]
    exact (p.target_map f eV).symm.trans (congrArg FinPath.target hp)

/-- Pull back a strategy along an injective color map `f : C → C'` and a vertex equivalence
`eV : V ≃ V'`. -/
noncomputable def Strategy.pullback {A : Arena C V} {f : C → C'} (hf : Function.Injective f)
    (eV : V ≃ V') (S' : Strategy (A.map f eV)) : Strategy A := by
  let eE := A.mapEdgeEquiv hf eV
  exact {
    move := fun p hp ↦
      have hp' : (p.map f eV).target ∈ (A.map f eV).protagonist := by
        rw [Arena.mem_protagonist_map, p.target_map f eV, Equiv.symm_apply_apply]
        exact hp
      eE.symm (S'.move (p.map f eV) hp')
    source_move := fun p hp ↦ by
      have hp' : (p.map f eV).target ∈ (A.map f eV).protagonist := by
        rw [Arena.mem_protagonist_map, p.target_map f eV, Equiv.symm_apply_apply]
        exact hp
      apply eV.injective
      calc eV (eE.symm (S'.move (p.map f eV) hp')).source
          = (A.mapEdge f eV (eE.symm (S'.move (p.map f eV) hp'))).source := rfl
        _ = (S'.move (p.map f eV) hp').source := congrArg Arena.Edge.source (eE.apply_symm_apply _)
        _ = (p.map f eV).target := S'.source_move _ _
        _ = eV p.target := p.target_map f eV
  }

/-- Pushing a play consistent with `S'.pullback` forward yields a play consistent with `S'`. -/
theorem Strategy.pullback_consistentInf {A : Arena C V} {f : C → C'}
    (hf : Function.Injective f) (eV : V ≃ V') (S' : Strategy (A.map f eV)) (P : InfPath A)
    (h : (S'.pullback hf eV).IsConsistentInf P) :
    S'.IsConsistentInf (P.map f eV) := by
  let eE := A.mapEdgeEquiv hf eV
  rw [Strategy.isConsistentInf_iff] at h ⊢
  intro i hp'
  have hp : (P.take i).target ∈ A.protagonist := by
    rw [InfPath.take_map, FinPath.target_map, Arena.mem_protagonist_map,
      Equiv.symm_apply_apply] at hp'
    exact hp'
  have hstep := h i hp
  have hp_map : ((P.take i).map f eV).target ∈ (A.map f eV).protagonist := by
    rw [Arena.mem_protagonist_map, FinPath.target_map, Equiv.symm_apply_apply]
    exact hp
  have happ : A.mapEdge f eV (P.edges i) = S'.move ((P.take i).map f eV) hp_map :=
    (congrArg (A.mapEdge f eV) hstep).trans
      (eE.apply_symm_apply (S'.move ((P.take i).map f eV) hp_map))
  have htake : (P.map f eV).take i = (P.take i).map f eV := P.take_map f eV i
  change A.mapEdge f eV (P.edges i) = S'.move ((P.map f eV).take i) hp'
  exact happ.trans (S'.move_congr htake.symm hp_map hp')

/-- `Strategy.mapEquiv` preserves winning strategies. -/
theorem Strategy.mapEquiv_winningFrom {A : Arena C V} {f : C → C'}
    (hf : Function.Injective f) (eV : V ≃ V') {S : Strategy A} {W : Cslib.ωLanguage C'}
    {u : V} (hwin : S.IsWinningFrom (comapCondition f W) u) :
    (S.mapEquiv hf eV).IsWinningFrom W (eV u) := by
  let eE := A.mapEdgeEquiv hf eV
  rw [Strategy.isWinningFrom_iff] at hwin ⊢
  intro P' hsrc' hcons'
  let P : InfPath A :=
    { edges := P'.edges.map eE.symm
      valid := fun i ↦ by
        apply eV.injective
        have h1 : (A.mapEdge f eV (eE.symm (P'.edges i))).target = (P'.edges i).target :=
          congrArg Arena.Edge.target (eE.apply_symm_apply _)
        have h2 : (A.mapEdge f eV (eE.symm (P'.edges (i + 1)))).source =
            (P'.edges (i + 1)).source :=
          congrArg Arena.Edge.source (eE.apply_symm_apply _)
        exact h1.trans ((P'.valid i).trans h2.symm) }
  have hPmap : P.map f eV = P' :=
    InfPath.ext (DFunLike.ext _ _ fun i ↦ eE.apply_symm_apply (P'.edges i))
  have hsrc : P.source = u := by
    apply eV.injective
    have := congrArg InfPath.source hPmap
    simpa using this.trans hsrc'
  have hcons : S.IsConsistentInf P := by
    rw [Strategy.isConsistentInf_iff] at hcons' ⊢
    intro i hp
    have hp' : (P'.take i).target ∈ (A.map f eV).protagonist := by
      rw [← hPmap, InfPath.take_map, FinPath.target_map, Arena.mem_protagonist_map,
        Equiv.symm_apply_apply]
      exact hp
    have hstep := hcons' i hp'
    simp only [mapEquiv] at hstep
    have hfin_inj : ∀ p₁ p₂ : FinPath A, p₁.map f eV = p₂.map f eV → p₁ = p₂ := by
      intro p₁ p₂ h
      refine FinPath.ext (eV.injective (congrArg FinPath.start h)) ?_
      have hm : p₁.edges.map (A.mapEdge f eV) = p₂.edges.map (A.mapEdge f eV) :=
        congrArg FinPath.edges h
      exact List.map_injective_iff.mpr eE.injective hm
    have htake : (P.take i).map f eV = P'.take i := by
      rw [← hPmap, InfPath.take_map]
    apply eE.injective
    have hlhs : eE (P.edges i) = P'.edges i := eE.apply_symm_apply (P'.edges i)
    rw [hlhs, hstep]
    have hch : (exists_preimage_finPath hf eV (P'.take i)).choose = P.take i :=
      hfin_inj _ _ ((exists_preimage_finPath hf eV (P'.take i)).choose_spec.trans htake.symm)
    exact congrArg (A.mapEdge f eV) (S.move_congr hch _ hp)
  have hmem : P.colors.map f ∈ W := (mem_comapCondition f W P.colors).mp (hwin P hsrc hcons)
  have hcol : P.colors.map f = P'.colors := by
    rw [← hPmap, InfPath.colors_map]
  exact hcol ▸ hmem

/-- Pulling back an optimal strategy yields an optimal strategy for `comapCondition f W`. -/
theorem Strategy.pullback_isOptimal {A : Arena C V} {f : C → C'}
    (hf : Function.Injective f) (eV : V ≃ V') {S' : Strategy (A.map f eV)}
    {W : Cslib.ωLanguage C'} (hopt : S'.IsOptimal W) :
    (S'.pullback hf eV).IsOptimal (comapCondition f W) := by
  rw [Strategy.isOptimal_iff] at hopt ⊢
  intro u ⟨S₁, hwin₁⟩
  rw [Strategy.isWinningFrom_iff]
  intro P hsrc hcons
  have hwin' : (S₁.mapEquiv hf eV).IsWinningFrom W (eV u) :=
    Strategy.mapEquiv_winningFrom hf eV hwin₁
  have hS'win := hopt (eV u) ⟨S₁.mapEquiv hf eV, hwin'⟩
  rw [Strategy.isWinningFrom_iff] at hS'win
  have hcons' := Strategy.pullback_consistentInf hf eV S' P hcons
  have hmem : (P.map f eV).colors ∈ W := hS'win (P.map f eV) (by simp [hsrc]) hcons'
  rw [mem_comapCondition]
  simpa [InfPath.colors_map] using hmem

/-- Pull back a memory structure along `Arena.map`. -/
def MemoryStructure.pullback {A : Arena C V} {f : C → C'} (eV : V ≃ V') {M : Type w}
    (𝓜' : MemoryStructure (A.map f eV) M) : MemoryStructure A M where
  tr := fun m e ↦ 𝓜'.tr m (A.mapEdge f eV e)
  start := 𝓜'.start
  finiteM := 𝓜'.finiteM

/-- `stateAfter` commutes with `MemoryStructure.pullback`. -/
theorem MemoryStructure.stateAfter_pullback {A : Arena C V} {f : C → C'} (eV : V ≃ V')
    {M : Type w} (𝓜' : MemoryStructure (A.map f eV) M) (p : FinPath A) :
    (𝓜'.pullback eV).stateAfter p = 𝓜'.stateAfter (p.map f eV) := by
  induction p using FinPath.snoc_induction with
  | hnil v =>
    rw [FinPath.map_nil, stateAfter_nil, stateAfter_nil]
    rfl
  | hsnoc p e he ih =>
    rw [FinPath.map_snoc, stateAfter_snoc, ih, stateAfter_snoc]
    rfl

/-- Pulling back a chromatic memory structure preserves chromaticity. -/
theorem MemoryStructure.isChromatic_pullback {A : Arena C V} {f : C → C'} (eV : V ≃ V')
    {M : Type w} {𝓜' : MemoryStructure (A.map f eV) M} (h : 𝓜'.IsChromatic) :
    (𝓜'.pullback eV).IsChromatic := by
  rw [MemoryStructure.isChromatic_iff] at h ⊢
  intro m e₁ e₂ hc
  exact h m (A.mapEdge f eV e₁) (A.mapEdge f eV e₂) (congrArg f hc)

/-- Pulling back an `𝓜'`-strategy yields a `(𝓜'.pullback eV)`-strategy. -/
theorem Strategy.pullback_isBuiltOn {A : Arena C V} {f : C → C'} (hf : Function.Injective f)
    (eV : V ≃ V') {M : Type w} {S' : Strategy (A.map f eV)}
    {𝓜' : MemoryStructure (A.map f eV) M} (h : S'.IsBuiltOn 𝓜') :
    (S'.pullback hf eV).IsBuiltOn (𝓜'.pullback eV) := by
  rw [Strategy.isBuiltOn_iff] at h ⊢
  intro p₁ p₂ h₁ h₂ ht hs
  rw [MemoryStructure.stateAfter_pullback, MemoryStructure.stateAfter_pullback] at hs
  have ht' : (p₁.map f eV).target = (p₂.map f eV).target := by
    rw [p₁.target_map f eV, p₂.target_map f eV, ht]
  have h1' : (p₁.map f eV).target ∈ (A.map f eV).protagonist := by
    rw [Arena.mem_protagonist_map, p₁.target_map f eV, Equiv.symm_apply_apply]
    exact h₁
  have h2' : (p₂.map f eV).target ∈ (A.map f eV).protagonist := by
    rw [Arena.mem_protagonist_map, p₂.target_map f eV, Equiv.symm_apply_apply]
    exact h₂
  have heq := h (p₁.map f eV) (p₂.map f eV) h1' h2' ht' hs
  simp only [pullback]
  exact congrArg (A.mapEdgeEquiv hf eV).symm heq

/-- General memory bounds are preserved under pullback along an injective color map. -/
theorem hasGeneralMemoryBound_comap {f : C → C'} (hf : Function.Injective f)
    {W : Cslib.ωLanguage C'} {k : ℕ} (h : HasGeneralMemoryBound W k) :
    HasGeneralMemoryBound (comapCondition f W) k := by
  rw [hasGeneralMemoryBound_iff] at h ⊢
  refine ⟨h.1, fun V A ↦ ?_⟩
  obtain ⟨S', hmem, hopt⟩ := h.2 V (A.map f (Equiv.refl V))
  rw [Strategy.hasGeneralMemory_iff] at hmem
  rcases hmem with ⟨M, hFin, 𝓜', hcard, hbuilt⟩
  refine ⟨S'.pullback hf (Equiv.refl V), ?_, Strategy.pullback_isOptimal hf _ hopt⟩
  rw [Strategy.hasGeneralMemory_iff]
  exact ⟨M, hFin, 𝓜'.pullback (Equiv.refl V), hcard, Strategy.pullback_isBuiltOn hf _ hbuilt⟩

/-- Chromatic memory bounds are preserved under pullback along an injective color map. -/
theorem hasChromaticMemoryBound_comap {f : C → C'} (hf : Function.Injective f)
    {W : Cslib.ωLanguage C'} {k : ℕ} (h : HasChromaticMemoryBound W k) :
    HasChromaticMemoryBound (comapCondition f W) k := by
  rw [hasChromaticMemoryBound_iff] at h ⊢
  refine ⟨h.1, fun V A ↦ ?_⟩
  obtain ⟨S', hmem, hopt⟩ := h.2 V (A.map f (Equiv.refl V))
  rw [Strategy.hasChromaticMemory_iff] at hmem
  rcases hmem with ⟨M, hFin, 𝓜', hcard, hchr, hbuilt⟩
  refine ⟨S'.pullback hf (Equiv.refl V), ?_, Strategy.pullback_isOptimal hf _ hopt⟩
  rw [Strategy.hasChromaticMemory_iff]
  exact ⟨M, hFin, 𝓜'.pullback (Equiv.refl V), hcard,
    MemoryStructure.isChromatic_pullback _ hchr, Strategy.pullback_isBuiltOn hf _ hbuilt⟩

/-- Restricting or embedding the color alphabet cannot increase `genMem`. -/
theorem genMem_comap_le {f : C → C'} (hf : Function.Injective f) (W : Cslib.ωLanguage C') :
    genMem (comapCondition f W) ≤ genMem W :=
  genMem_le_genMem_of_imp fun _ h ↦ hasGeneralMemoryBound_comap hf h

/-- Restricting or embedding the color alphabet cannot increase `chrMem`. -/
theorem chrMem_comap_le {f : C → C'} (hf : Function.Injective f) (W : Cslib.ωLanguage C') :
    chrMem (comapCondition f W) ≤ chrMem W :=
  chrMem_le_chrMem_of_imp fun _ h ↦ hasChromaticMemoryBound_comap hf h

/-- Universe-polymorphic transport: a general memory bound for `W` applies to every finite arena
over vertices in any universe `v`. -/
theorem exists_optimal_generalMemory_of_bound {W : Cslib.ωLanguage C} {k : ℕ}
    (h : HasGeneralMemoryBound W k) (A : Arena C V) :
    ∃ S : Strategy A, S.HasGeneralMemory k ∧ S.IsOptimal W := by
  rw [hasGeneralMemoryBound_iff] at h
  have _ : Finite V := A.finiteV
  obtain ⟨n, ⟨eV⟩⟩ := Finite.exists_equiv_fin V
  obtain ⟨S', hmem, hopt⟩ := h.2 (Fin n) (A.map id eV)
  rw [Strategy.hasGeneralMemory_iff] at hmem
  rcases hmem with ⟨M, hFin, 𝓜', hcard, hbuilt⟩
  have hW : comapCondition id W = W := by
    ext α
    exact mem_comapCondition id W α
  refine ⟨S'.pullback Function.injective_id eV, ?_, ?_⟩
  · rw [Strategy.hasGeneralMemory_iff]
    exact ⟨M, hFin, 𝓜'.pullback eV, hcard,
      Strategy.pullback_isBuiltOn Function.injective_id eV hbuilt⟩
  · rw [← hW]
    exact Strategy.pullback_isOptimal Function.injective_id eV hopt

/-- Universe-polymorphic transport: a chromatic memory bound for `W` applies to every finite arena
over vertices in any universe `v`. -/
theorem exists_optimal_chromaticMemory_of_bound {W : Cslib.ωLanguage C} {k : ℕ}
    (h : HasChromaticMemoryBound W k) (A : Arena C V) :
    ∃ S : Strategy A, S.HasChromaticMemory k ∧ S.IsOptimal W := by
  rw [hasChromaticMemoryBound_iff] at h
  have _ : Finite V := A.finiteV
  obtain ⟨n, ⟨eV⟩⟩ := Finite.exists_equiv_fin V
  obtain ⟨S', hmem, hopt⟩ := h.2 (Fin n) (A.map id eV)
  rw [Strategy.hasChromaticMemory_iff] at hmem
  rcases hmem with ⟨M, hFin, 𝓜', hcard, hchr, hbuilt⟩
  have hW : comapCondition id W = W := by
    ext α
    exact mem_comapCondition id W α
  refine ⟨S'.pullback Function.injective_id eV, ?_, ?_⟩
  · rw [Strategy.hasChromaticMemory_iff]
    exact ⟨M, hFin, 𝓜'.pullback eV, hcard, MemoryStructure.isChromatic_pullback eV hchr,
      Strategy.pullback_isBuiltOn Function.injective_id eV hbuilt⟩
  · rw [← hW]
    exact Strategy.pullback_isOptimal Function.injective_id eV hopt

end Transport

end Papers.arxiv_2208_02691
