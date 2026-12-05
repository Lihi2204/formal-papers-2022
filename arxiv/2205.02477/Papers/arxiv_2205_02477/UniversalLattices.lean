module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bing Yao, Mingjun Zhang, Sihua Yang,
   Guoxing Wang, "New Techniques Based On Odd-Edge Total Colorings In Topological Cryptosystem",
   arXiv:2205.02477, https://arxiv.org/abs/2205.02477. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02477.ComplexLattices

import Mathlib.Tactic.FinCases

/-!
# Linear & Non-Linear Graphic Lattices and Universal Trees (`Sections 5–6`)

Formalization of `CONSTRUCTION algorithm-I` (`Step-11`..`Step-13`), `Theorem 16` (`thm:666666`),
`CONSTRUCTION algorithm-II` (`Step-21`..`Step-23`), twin compound multiple-magic total colorings,
complement complex-graph duals (`Fact (13)`), and universal trees `H* = H ⊖ L_eaf` (`Section 6`)
of `arXiv:2205.02477`.

## Main declarations

* **Linear & non-linear graphic lattices (`Sec 5`)**: `CompoundBase`, `CompoundTreeBase`,
  `CompoundNonTreeBase`, `IsCompSeqGluedPrefix`, `props_of_isCompSeqGluedPrefix`,
  `isTree_of_isCompSeqGluedPrefix`, `exists_isCompSeqGluedPrefix`,
  `InLinearGraphicLatticeColoringFor`, `InLinearGraphicLatticeFor`, `InLinearGraphicLattice`,
  `InNonLinearGraphicLatticeColoringFor`, `InNonLinearGraphicLatticeFor`,
  `InNonLinearGraphicLattice`, `linear_graphic_lattice_exists`,
  `linearGraphicLattice_wMagic_closure`, `path4FelicitousCounter`, `path4FelicitousCounter_spec`,
  `not_shiftOneColoring_isCompoundMultipleMagic_path4`, `shiftOneColoring_isCompoundMultipleMagic`,
  `linearGraphicLattice_twin_exists`, `nonlinear_graphic_lattice_exists`, `complexDual`,
  `uniformComplementComplexMatching_complexDual`.
* **Universal trees (`Sec 6`)**: `universalLeafProfile`, `universalTree`, `isTree_universalTree`,
  `finSumOffset`, `attachPendantsEmbUniversal`, `universalTree_induced_coloring`,
  `GeneralUniformLeafComplement`, `GeneralLeafComplement`.
-/

@[expose] public section

namespace Papers.arxiv_2205_02477

open SimpleGraph

section LinearNonLinearAndUniversalTrees

universe u

/-- Mixed-kind base of `m` finite connected graphs (`CONSTRUCTION algorithm-I` and `II`). -/
structure CompoundBase (m : ℕ) where
  /-- Vertex types. -/
  V : Fin m → Type u
  /-- Finiteness of vertex types. -/
  finV : ∀ i, Finite (V i)
  /-- Underlying simple graphs. -/
  graph : ∀ i, SimpleGraph (V i)
  /-- Connectedness of every base graph. -/
  conn : ∀ i, (graph i).Connected
  /-- Bipartiteness of every base graph. -/
  bip : ∀ i, (graph i).IsBipartite
  /-- `WMagicKind` per base graph. -/
  kind : Fin m → WMagicKind
  /-- Magic constant per base graph. -/
  magicConst : Fin m → ℕ
  /-- Total coloring per base graph. -/
  coloring : ∀ i, TotalColoring (graph i)
  /-- Odd-edge $W$-magic specification per base graph. -/
  spec : ∀ i, IsOddEdgeWMagicTotalSpec (kind i) (graph i) (coloring i) (magicConst i)

/-- A tree-base (`CONSTRUCTION algorithm-I`): every base graph is a tree. -/
structure CompoundTreeBase (m : ℕ) extends CompoundBase.{u} m where
  /-- Every base graph is a tree. -/
  isTree : ∀ i, (graph i).IsTree

/-- A non-tree base (`CONSTRUCTION algorithm-II`): at least one base graph is not a tree. -/
structure CompoundNonTreeBase (m : ℕ) extends CompoundBase.{u} m where
  /-- Index of a non-tree base graph. -/
  nonTreeIdx : Fin m
  /-- The distinguished graph is not a tree. -/
  not_isTree : ¬ (graph nonTreeIdx).IsTree

private lemma totalColoring_pullback_refl {V : Type*} {G : SimpleGraph V} (F : TotalColoring G) :
    F.pullback SimpleGraph.Embedding.refl = F :=
  TotalColoring.ext rfl (EdgeLabeling.ext_get fun _ _ _ ↦ rfl)

private lemma totalColoring_pullback_comp {V₁ V₂ V₃ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃}
    (F : TotalColoring G₃) (φ : G₂ ↪g G₃) (ψ : G₁ ↪g G₂) :
    F.pullback (φ.comp ψ) = (F.pullback φ).pullback ψ :=
  TotalColoring.ext rfl (EdgeLabeling.ext_get fun _ _ _ ↦ rfl)

private lemma onePointUnionPairTotalColoring_pullback_inl {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {x₁ : V₁} {x₂ : V₂}
    (f₁ : TotalColoring G₁) (f₂ : TotalColoring G₂) (hbase : f₁.vertex x₁ = f₂.vertex x₂) :
    (onePointUnionPairTotalColoring f₁ f₂ hbase).pullback
        (gluingInlEmb (onePointUnionPairIso G₁ G₂ x₁ x₂)) = f₁ :=
  TotalColoring.ext (funext fun _ ↦ onePointUnionPairTotalColoring_vertex_inl f₁ f₂ hbase _)
    (EdgeLabeling.ext_get fun u v h ↦ onePointUnionPairTotalColoring_edgeVal_inl f₁ f₂ hbase u v h)

private lemma onePointUnionPairTotalColoring_pullback_inr {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {x₁ : V₁} {x₂ : V₂}
    (f₁ : TotalColoring G₁) (f₂ : TotalColoring G₂) (hbase : f₁.vertex x₁ = f₂.vertex x₂) :
    (onePointUnionPairTotalColoring f₁ f₂ hbase).pullback
        (gluingInrEmb (onePointUnionPairIso G₁ G₂ x₁ x₂)) = f₂ :=
  TotalColoring.ext (funext fun _ ↦ onePointUnionPairTotalColoring_vertex_inr f₁ f₂ hbase _)
    (EdgeLabeling.ext_get fun u v h ↦ onePointUnionPairTotalColoring_edgeVal_inr f₁ f₂ hbase u v h)

private lemma edgeVal_congr {V : Type*} {G : SimpleGraph V} (F : TotalColoring G)
    {u₁ v₁ u₂ v₂ : V} (hu : u₁ = u₂) (hv : v₁ = v₂)
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) :
    F.edgeVal u₁ v₁ h₁ = F.edgeVal u₂ v₂ h₂ := by
  subst hu; subst hv; rfl

private lemma isCompoundMultipleMagicColoring_congr_idx
    {V : Type*} {ι : Type*} {Vs₁ Vs₂ : ι → Type*}
    {Hs₁ : ∀ j, SimpleGraph (Vs₁ j)} {Hs₂ : ∀ j, SimpleGraph (Vs₂ j)}
    {twin : Bool} {G : SimpleGraph V}
    {emb₁ : ∀ j, Hs₁ j ↪g G} {emb₂ : ∀ j, Hs₂ j ↪g G} {F : TotalColoring G}
    (hiso : ∀ j, ∃ iso : Hs₂ j ≃g Hs₁ j, ∀ a, emb₁ j (iso a) = emb₂ j a)
    (h : IsCompoundMultipleMagicColoring twin G emb₁ F) :
    IsCompoundMultipleMagicColoring twin G emb₂ F := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, ?_⟩
  · intro u v huv
    obtain ⟨j, a, b, hab, rfl, rfl⟩ := h.2.2.2.1 u v huv
    obtain ⟨iso, hemb⟩ := hiso j
    exact ⟨j, iso.symm a, iso.symm b, iso.symm.map_adj_iff.mpr hab,
      by rw [← hemb, iso.apply_symm_apply], by rw [← hemb, iso.apply_symm_apply]⟩
  · intro j
    obtain ⟨kind, c, hw⟩ := h.2.2.2.2 j
    obtain ⟨iso, hemb⟩ := hiso j
    refine ⟨kind, c, fun a b hab ↦ ?_⟩
    have hw' := hw (iso a) (iso b) (iso.map_adj_iff.mpr hab)
    have hE := edgeVal_congr F (hemb a) (hemb b)
      ((emb₁ j).map_adj_iff.mpr (iso.map_adj_iff.mpr hab)) ((emb₂ j).map_adj_iff.mpr hab)
    rw [hE, hemb a, hemb b] at hw'
    exact hw'

/-- Non-circular inductive predicate characterizing sequential binary one-point gluing
(`Step-13` / `Step-23`) over components `(Vs j, Hs j, fs j)` (`j = 0, ..., k` with `k < A`),
where piece `s + 1` glues directly to a vertex inside the `s`-th embedded component `lastEmb`.
Every piece `j` embeds faithfully into the final glued graph (`embs j hj : Hs j ↪g G`). -/
inductive IsCompSeqGluedPrefix {A : ℕ}
    (Vs : Fin A → Type u) (Hs : ∀ j, SimpleGraph (Vs j))
    (fs : ∀ j, TotalColoring (Hs j)) :
    ∀ (k : ℕ) (hk : k < A) (V : Type u) (G : SimpleGraph V),
      TotalColoring G → (Hs ⟨k, hk⟩ ↪g G) →
      (∀ (j : Fin A), j.val ≤ k → (Hs j ↪g G)) → Prop
  | base (h0 : 0 < A) :
      IsCompSeqGluedPrefix Vs Hs fs 0 h0
        (Vs ⟨0, h0⟩) (Hs ⟨0, h0⟩) (fs ⟨0, h0⟩) SimpleGraph.Embedding.refl
        (fun j hj ↦
          let h : j = ⟨0, h0⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj)
          h.symm ▸ SimpleGraph.Embedding.refl)
  | step {k : ℕ} (hk : k < A) (hk1 : k + 1 < A)
      {V : Type u} {G : SimpleGraph V} {F : TotalColoring G}
      {lastEmb : Hs ⟨k, hk⟩ ↪g G}
      {embs : ∀ j : Fin A, j.val ≤ k → (Hs j ↪g G)}
      (prev : IsCompSeqGluedPrefix Vs Hs fs k hk V G F lastEmb embs)
      (x : Vs ⟨k, hk⟩) (y : Vs ⟨k + 1, hk1⟩)
      (hEq : F.vertex (lastEmb x) = (fs ⟨k + 1, hk1⟩).vertex y) :
      IsCompSeqGluedPrefix Vs Hs fs (k + 1) hk1
        (GluingVertex (onePointUnionPairIso G (Hs ⟨k + 1, hk1⟩) (lastEmb x) y))
        (onePointUnionPair G (Hs ⟨k + 1, hk1⟩) (lastEmb x) y)
        (onePointUnionPairTotalColoring F (fs ⟨k + 1, hk1⟩) hEq)
        (gluingInrEmb (onePointUnionPairIso G (Hs ⟨k + 1, hk1⟩) (lastEmb x) y))
        (fun r hr ↦
          if hlt : r.val ≤ k then
            (gluingInlEmb (onePointUnionPairIso G (Hs ⟨k + 1, hk1⟩) (lastEmb x) y)).comp
              (embs r hlt)
          else
            let hrj : r = ⟨k + 1, hk1⟩ := Fin.ext (show r.val = k + 1 by omega)
            hrj.symm ▸ gluingInrEmb (onePointUnionPairIso G (Hs ⟨k + 1, hk1⟩) (lastEmb x) y))

/-- Non-circular closure over `IsCompSeqGluedPrefix`: sequential `onePointUnionPair` gluing
preserves finiteness, connectedness, bipartiteness, piece-wise pullback compatibility
`F.pullback (embs j hj) = fs j`, and constituent-indexed `IsCompoundMultipleMagicColoring false`.
-/
theorem props_of_isCompSeqGluedPrefix {A : ℕ}
    {Vs : Fin A → Type u} {Hs : ∀ j, SimpleGraph (Vs j)} {fs : ∀ j, TotalColoring (Hs j)}
    {k : ℕ} {hk : k < A} {V : Type u} {G : SimpleGraph V} {F : TotalColoring G}
    {lastEmb : Hs ⟨k, hk⟩ ↪g G} {embs : ∀ j : Fin A, j.val ≤ k → (Hs j ↪g G)}
    (hSeq : IsCompSeqGluedPrefix Vs Hs fs k hk V G F lastEmb embs)
    (hfin : ∀ j, Finite (Vs j))
    (hConn : ∀ j, (Hs j).Connected)
    (hBip : ∀ j, (Hs j).IsBipartite)
    (hComp : ∀ j,
      IsCompoundMultipleMagicColoring false (Hs j) (fun _ : Unit ↦ SimpleGraph.Embedding.refl)
        (fs j)) :
    Finite V ∧ G.Connected ∧ G.IsBipartite ∧
      (∀ (j : Fin A) (hj : j.val ≤ k), F.pullback (embs j hj) = fs j) ∧
      IsCompoundMultipleMagicColoring false G
        (Vs := fun j : {j : Fin A // j.val ≤ k} ↦ Vs j.1)
        (Hs := fun j : {j : Fin A // j.val ≤ k} ↦ Hs j.1)
        (fun j ↦ embs j.1 j.2) F := by
  induction hSeq with
  | base h0 =>
    refine ⟨hfin ⟨0, h0⟩, hConn ⟨0, h0⟩, hBip ⟨0, h0⟩, ?_, ?_⟩
    · intro j hj
      have h0j : j = ⟨0, h0⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj)
      subst h0j
      exact totalColoring_pullback_refl (fs ⟨0, h0⟩)
    · let e : {j : Fin A // j.val ≤ 0} ≃ Unit :=
        { toFun := fun _ ↦ ()
          invFun := fun _ ↦ ⟨⟨0, h0⟩, Nat.zero_le _⟩
          left_inv := fun j ↦ Subtype.ext (Fin.ext (Nat.eq_zero_of_le_zero j.2)).symm
          right_inv := fun _ ↦ rfl }
      refine isCompoundMultipleMagicColoring_congr_idx ?_
        (IsCompoundMultipleMagicColoring.reindex e (hComp ⟨0, h0⟩))
      intro ⟨j, hj⟩
      have h0j : j = ⟨0, h0⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj)
      revert hj
      rw [h0j]
      intro hj
      exact ⟨SimpleGraph.Iso.refl, fun _ ↦ rfl⟩
  | @step k hk hk1 Vprev Gprev Fprev lastEmb embs _ x y hEq ih =>
    obtain ⟨hfinG, hcG, hbG, hPullG, hcompG⟩ := ih
    have _ : Finite Vprev := hfinG
    have _ : Finite (Vs ⟨k + 1, hk1⟩) := hfin ⟨k + 1, hk1⟩
    refine ⟨inferInstance,
      connected_onePointUnionPair hcG (hConn ⟨k + 1, hk1⟩),
      isBipartite_onePointUnionPair hbG (hBip ⟨k + 1, hk1⟩), ?_, ?_⟩
    · intro j hj
      by_cases hlt : j.val ≤ k
      · dsimp only
        simp only [hlt, ↓reduceDIte, totalColoring_pullback_comp,
          onePointUnionPairTotalColoring_pullback_inl]
        exact hPullG j hlt
      · have hrj : j = ⟨k + 1, hk1⟩ := Fin.ext (show j.val = k + 1 by omega)
        revert hj hlt
        rw [hrj]
        intro hj hlt
        dsimp only
        simp only [hlt, ↓reduceDIte]
        exact onePointUnionPairTotalColoring_pullback_inr Fprev (fs ⟨k + 1, hk1⟩) hEq
    · let e : {r : Fin A // r.val ≤ k + 1} ≃ {j : Fin A // j.val ≤ k} ⊕ Unit :=
        { toFun := fun r ↦ if hlt : r.1.val ≤ k then .inl ⟨r.1, hlt⟩ else .inr ()
          invFun := fun
            | .inl j => ⟨j.1, Nat.le_succ_of_le j.2⟩
            | .inr () => ⟨⟨k + 1, hk1⟩, le_rfl⟩
          left_inv := fun r ↦ by
            by_cases hlt : r.1.val ≤ k
            · simp [hlt]
            · simp only [hlt, ↓reduceDIte]
              exact Subtype.ext (Fin.ext (show k + 1 = r.1.val by have := r.2; omega))
          right_inv := fun
            | .inl j => by simp [j.2]
            | .inr () => by simp }
      have hPair :=
        isCompoundMultipleMagicColoring_onePointUnionPair hEq hcompG (hComp ⟨k + 1, hk1⟩)
      refine isCompoundMultipleMagicColoring_congr_idx ?_
        (IsCompoundMultipleMagicColoring.reindex e hPair)
      intro ⟨r, hr⟩
      by_cases hlt : r.val ≤ k
      · have he : e ⟨r, hr⟩ = .inl ⟨r, hlt⟩ := by simp [e, hlt]
        rw [he]
        refine ⟨SimpleGraph.Iso.refl, fun _ ↦ ?_⟩
        dsimp only
        simp only [hlt, ↓reduceDIte]
        rfl
      · have he : e ⟨r, hr⟩ = .inr () := by simp [e, hlt]
        rw [he]
        clear he
        have hrj : r = ⟨k + 1, hk1⟩ := Fin.ext (show r.val = k + 1 by omega)
        revert hr hlt
        rw [hrj]
        intro hr hlt
        refine ⟨SimpleGraph.Iso.refl, fun _ ↦ ?_⟩
        dsimp only
        simp only [hlt, ↓reduceDIte]
        rfl

/-- Sequential gluing of trees via `IsCompSeqGluedPrefix` preserves `G.IsTree`. -/
theorem isTree_of_isCompSeqGluedPrefix {A : ℕ}
    {Vs : Fin A → Type u} {Hs : ∀ j, SimpleGraph (Vs j)} {fs : ∀ j, TotalColoring (Hs j)}
    {k : ℕ} {hk : k < A} {V : Type u} {G : SimpleGraph V} {F : TotalColoring G}
    {lastEmb : Hs ⟨k, hk⟩ ↪g G} {embs : ∀ j : Fin A, j.val ≤ k → (Hs j ↪g G)}
    (hSeq : IsCompSeqGluedPrefix Vs Hs fs k hk V G F lastEmb embs)
    (hTree : ∀ j, (Hs j).IsTree) : G.IsTree := by
  induction hSeq with
  | base h0 => exact hTree ⟨0, h0⟩
  | @step k hk hk1 Vprev Gprev Fprev lastEmb embs _ x y hEq ih =>
    exact isTree_onePointUnionPair ih (hTree ⟨k + 1, hk1⟩)

/-- Sequential `IsCompSeqGluedPrefix` builder given consecutive vertex-color matches
`∀ s, hs : s + 1 < A → ∃ x y, (fs s).vertex x = (fs (s + 1)).vertex y`. -/
theorem exists_isCompSeqGluedPrefix {A : ℕ} (Vs : Fin A → Type u)
    (Hs : ∀ j, SimpleGraph (Vs j)) (fs : ∀ j, TotalColoring (Hs j))
    (hConsec : ∀ (s : ℕ) (hs : s + 1 < A),
      ∃ x : Vs ⟨s, Nat.lt_of_succ_lt hs⟩, ∃ y : Vs ⟨s + 1, hs⟩,
        (fs ⟨s, Nat.lt_of_succ_lt hs⟩).vertex x = (fs ⟨s + 1, hs⟩).vertex y) :
    ∀ (k : ℕ) (hk : k < A),
      ∃ (V : Type u) (G : SimpleGraph V) (F : TotalColoring G)
        (lastEmb : Hs ⟨k, hk⟩ ↪g G) (embs : ∀ j : Fin A, j.val ≤ k → (Hs j ↪g G)),
        IsCompSeqGluedPrefix Vs Hs fs k hk V G F lastEmb embs ∧
        ∀ v : Vs ⟨k, hk⟩, F.vertex (lastEmb v) = (fs ⟨k, hk⟩).vertex v := by
  intro k
  induction k with
  | zero =>
    intro h0
    refine ⟨Vs ⟨0, h0⟩, Hs ⟨0, h0⟩, fs ⟨0, h0⟩, SimpleGraph.Embedding.refl, _,
      IsCompSeqGluedPrefix.base h0, fun _ ↦ rfl⟩
  | succ k' ih =>
    intro hk1
    have hk : k' < A := Nat.lt_of_succ_lt hk1
    obtain ⟨Vprev, Gprev, Fprev, lastEmb, embs, hPrev, hlast⟩ := ih hk
    obtain ⟨x, y, hxy⟩ := hConsec k' hk1
    have hEq : Fprev.vertex (lastEmb x) = (fs ⟨k' + 1, hk1⟩).vertex y :=
      (hlast x).trans hxy
    refine ⟨GluingVertex (onePointUnionPairIso Gprev (Hs ⟨k' + 1, hk1⟩) (lastEmb x) y),
      onePointUnionPair Gprev (Hs ⟨k' + 1, hk1⟩) (lastEmb x) y,
      onePointUnionPairTotalColoring Fprev (fs ⟨k' + 1, hk1⟩) hEq,
      gluingInrEmb (onePointUnionPairIso Gprev (Hs ⟨k' + 1, hk1⟩) (lastEmb x) y), _,
      IsCompSeqGluedPrefix.step hk hk1 hPrev x y hEq, fun v ↦ ?_⟩
    change (onePointUnionPairTotalColoring Fprev (fs ⟨k' + 1, hk1⟩) hEq).vertex
      (gluingInr (onePointUnionPairIso Gprev (Hs ⟨k' + 1, hk1⟩) (lastEmb x) y) v) = _
    rw [onePointUnionPairTotalColoring_vertex_inr]

/-- Fixed-schedule coloring and constituent-embedding membership predicate in the linear-graphic
lattice `L_W(Z^0[⊙_v ⊖_e] T^c)` (`CONSTRUCTION algorithm-I`), directly coupling `(T, F, emb)` to
the sequentially glued model `(Gres, Fres, embs)` via a graph isomorphism `iso : T ≃g Gres`. -/
def InLinearGraphicLatticeColoringFor {m : ℕ} (B : CompoundTreeBase.{u} m)
    (A : ℕ) (hA : 1 ≤ A) (idx : Fin A → Fin m)
    (nLeaves : ∀ j : Fin A, B.V (idx j) → ℕ) {W : Type*} (T : SimpleGraph W)
    (F : TotalColoring T)
    (emb : ∀ j : Fin A, (B.graph (idx j)).attachPendants (nLeaves j) ↪g T) : Prop :=
  ∃ (fLeaf : ∀ j : Fin A, TotalColoring ((B.graph (idx j)).attachPendants (nLeaves j)))
    (cLeaf : Fin A → ℕ)
    (_ : ∀ j : Fin A, IsOddEdgeWMagicTotalSpec (B.kind (idx j)) _ (fLeaf j) (cLeaf j))
    (Vres : Type u) (Gres : SimpleGraph Vres) (Fres : TotalColoring Gres)
    (lastEmb : _ ↪g Gres)
    (embs : ∀ j : Fin A, j.val ≤ A - 1 →
      ((B.graph (idx j)).attachPendants (nLeaves j) ↪g Gres))
    (iso : T ≃g Gres),
    IsCompSeqGluedPrefix
      (fun j ↦ B.V (idx j) ⊕ Σ v : B.V (idx j), Fin (nLeaves j v))
      (fun j ↦ (B.graph (idx j)).attachPendants (nLeaves j))
      fLeaf (A - 1) (Nat.sub_lt hA Nat.one_pos) Vres Gres Fres lastEmb embs ∧
    F = Fres.pullback iso.toEmbedding ∧
    (∀ j : Fin A, emb j = iso.symm.toEmbedding.comp (embs j (Nat.le_pred_of_lt j.isLt))) ∧
    (∀ j : Fin A, F.pullback (emb j) = fLeaf j)

/-- Fixed-schedule membership predicate in the linear-graphic lattice `L_W(Z^0[⊙_v ⊖_e] T^c)`
(`CONSTRUCTION algorithm-I`) for explicit component count `A ≥ 1`, piece selection `idx`, and
leaf profile `nLeaves`. -/
def InLinearGraphicLatticeFor {m : ℕ} (B : CompoundTreeBase.{u} m)
    (A : ℕ) (hA : 1 ≤ A) (idx : Fin A → Fin m)
    (nLeaves : ∀ j : Fin A, B.V (idx j) → ℕ) {W : Type*} (T : SimpleGraph W) : Prop :=
  ∃ (F : TotalColoring T)
    (emb : ∀ j : Fin A, (B.graph (idx j)).attachPendants (nLeaves j) ↪g T),
    InLinearGraphicLatticeColoringFor B A hA idx nLeaves T F emb

lemma inLinearGraphicLatticeFor_of_coloringFor {m : ℕ} {B : CompoundTreeBase.{u} m}
    {A : ℕ} {hA : 1 ≤ A} {idx : Fin A → Fin m}
    {nLeaves : ∀ j : Fin A, B.V (idx j) → ℕ} {W : Type*} {T : SimpleGraph W}
    {F : TotalColoring T}
    {emb : ∀ j : Fin A, (B.graph (idx j)).attachPendants (nLeaves j) ↪g T}
    (h : InLinearGraphicLatticeColoringFor B A hA idx nLeaves T F emb) :
    InLinearGraphicLatticeFor B A hA idx nLeaves T :=
  ⟨F, emb, h⟩

/-- Membership in the linear-graphic lattice `L_W(Z^0[⊙_v ⊖_e] T^c)` (`CONSTRUCTION algorithm-I`,
`Eq. (eqa:w-magic-linear-graph-lattices)` `L2245–2260`): there exists a schedule
`(A, hA, idx, nLeaves)` such that `InLinearGraphicLatticeFor B A hA idx nLeaves T`. Note that
`IsCompoundMultipleMagicColoring` is NOT assumed on the glued result. -/
def InLinearGraphicLattice {m : ℕ} (B : CompoundTreeBase.{u} m) {W : Type*}
    (T : SimpleGraph W) : Prop :=
  ∃ (A : ℕ) (hA : 1 ≤ A) (idx : Fin A → Fin m) (nLeaves : ∀ j : Fin A, B.V (idx j) → ℕ),
    InLinearGraphicLatticeFor B A hA idx nLeaves T

lemma inLinearGraphicLattice_of_for {m : ℕ} {B : CompoundTreeBase.{u} m}
    {A : ℕ} {hA : 1 ≤ A} {idx : Fin A → Fin m}
    {nLeaves : ∀ j : Fin A, B.V (idx j) → ℕ} {W : Type*} {T : SimpleGraph W}
    (h : InLinearGraphicLatticeFor B A hA idx nLeaves T) : InLinearGraphicLattice B T :=
  ⟨A, hA, idx, nLeaves, h⟩

/-- Fixed-schedule coloring and constituent-embedding membership predicate in the non-linear
graphic lattice `L_W(Z^0[⊙_v ⊖_e] H^c)` (`CONSTRUCTION algorithm-II`), directly coupling
`(G, F, emb)` to `(Gres, Fres, embs)` via `iso : G ≃g Gres` while enforcing `B.nonTreeIdx` and
positive leaf counts. -/
def InNonLinearGraphicLatticeColoringFor {m : ℕ} (B : CompoundNonTreeBase.{u} m)
    (A : ℕ) (hA : 1 ≤ A) (idx : Fin A → Fin m)
    (nLeaves : ∀ j : Fin A, B.V (idx j) → ℕ) {W : Type*} (G : SimpleGraph W)
    (F : TotalColoring G)
    (emb : ∀ j : Fin A, (B.graph (idx j)).attachPendants (nLeaves j) ↪g G) : Prop :=
  (∃ j₀ : Fin A, idx j₀ = B.nonTreeIdx) ∧
  (∀ j : Fin A, ∃ v : B.V (idx j), 1 ≤ nLeaves j v) ∧
  ∃ (fLeaf : ∀ j : Fin A, TotalColoring ((B.graph (idx j)).attachPendants (nLeaves j)))
    (cLeaf : Fin A → ℕ)
    (_ : ∀ j : Fin A, IsOddEdgeWMagicTotalSpec (B.kind (idx j)) _ (fLeaf j) (cLeaf j))
    (Vres : Type u) (Gres : SimpleGraph Vres) (Fres : TotalColoring Gres)
    (lastEmb : _ ↪g Gres)
    (embs : ∀ j : Fin A, j.val ≤ A - 1 →
      ((B.graph (idx j)).attachPendants (nLeaves j) ↪g Gres))
    (iso : G ≃g Gres),
    IsCompSeqGluedPrefix
      (fun j ↦ B.V (idx j) ⊕ Σ v : B.V (idx j), Fin (nLeaves j v))
      (fun j ↦ (B.graph (idx j)).attachPendants (nLeaves j))
      fLeaf (A - 1) (Nat.sub_lt hA Nat.one_pos) Vres Gres Fres lastEmb embs ∧
    F = Fres.pullback iso.toEmbedding ∧
    (∀ j : Fin A, emb j = iso.symm.toEmbedding.comp (embs j (Nat.le_pred_of_lt j.isLt))) ∧
    (∀ j : Fin A, F.pullback (emb j) = fLeaf j)

/-- Fixed-schedule membership predicate in the non-linear graphic lattice
`L_W(Z^0[⊙_v ⊖_e] H^c)` (`CONSTRUCTION algorithm-II`) for explicit `A ≥ 1`, `idx` hitting
`B.nonTreeIdx`, and positive leaf profile `nLeaves`. -/
def InNonLinearGraphicLatticeFor {m : ℕ} (B : CompoundNonTreeBase.{u} m)
    (A : ℕ) (hA : 1 ≤ A) (idx : Fin A → Fin m)
    (nLeaves : ∀ j : Fin A, B.V (idx j) → ℕ) {W : Type*} (G : SimpleGraph W) : Prop :=
  ∃ (F : TotalColoring G)
    (emb : ∀ j : Fin A, (B.graph (idx j)).attachPendants (nLeaves j) ↪g G),
    InNonLinearGraphicLatticeColoringFor B A hA idx nLeaves G F emb

lemma inNonLinearGraphicLatticeFor_of_coloringFor {m : ℕ} {B : CompoundNonTreeBase.{u} m}
    {A : ℕ} {hA : 1 ≤ A} {idx : Fin A → Fin m}
    {nLeaves : ∀ j : Fin A, B.V (idx j) → ℕ} {W : Type*} {G : SimpleGraph W}
    {F : TotalColoring G}
    {emb : ∀ j : Fin A, (B.graph (idx j)).attachPendants (nLeaves j) ↪g G}
    (h : InNonLinearGraphicLatticeColoringFor B A hA idx nLeaves G F emb) :
    InNonLinearGraphicLatticeFor B A hA idx nLeaves G :=
  ⟨F, emb, h⟩

/-- Membership in the non-linear graphic lattice `L_W(Z^0[⊙_v ⊖_e] H^c)` (`CONSTRUCTION
algorithm-II`, `Eq. (eqa:w-magic-graphic-lattices)` `L2307–2320`): there exists a schedule
`(A, hA, idx, nLeaves)` such that `InNonLinearGraphicLatticeFor B A hA idx nLeaves G`. -/
def InNonLinearGraphicLattice {m : ℕ} (B : CompoundNonTreeBase.{u} m) {W : Type*}
    (G : SimpleGraph W) : Prop :=
  ∃ (A : ℕ) (hA : 1 ≤ A) (idx : Fin A → Fin m) (nLeaves : ∀ j : Fin A, B.V (idx j) → ℕ),
    InNonLinearGraphicLatticeFor B A hA idx nLeaves G

lemma inNonLinearGraphicLattice_of_for {m : ℕ} {B : CompoundNonTreeBase.{u} m}
    {A : ℕ} {hA : 1 ≤ A} {idx : Fin A → Fin m}
    {nLeaves : ∀ j : Fin A, B.V (idx j) → ℕ} {W : Type*} {G : SimpleGraph W}
    (h : InNonLinearGraphicLatticeFor B A hA idx nLeaves G) : InNonLinearGraphicLattice B G :=
  ⟨A, hA, idx, nLeaves, h⟩

/-- Sequential `CONSTRUCTION algorithm-I` (`Step-11`..`Step-13`, `L2243–2274`): given a tree base
`B`, multiplicity/order `A ≥ 1`, piece selection `idx`, and leaf counts `mLeaf` such that
consecutively chosen pieces share a vertex color (`(s, s + 1)`), sequential leaf addition
(`step_wMagic`) and consecutive one-point gluing construct a tree `T`, coloring `F`, and faithful
constituent embeddings `emb` realizing the exact schedule `(A, idx)` (`Fact (I-1)`). -/
theorem linear_graphic_lattice_exists {m : ℕ} (B : CompoundTreeBase.{u} m)
    (A : ℕ) (hA : 1 ≤ A) (idx : Fin A → Fin m) (mLeaf : Fin A → ℕ)
    (hConsec : ∀ (s : ℕ) (hs : s + 1 < A),
      ∃ x : B.V (idx ⟨s, Nat.lt_of_succ_lt hs⟩), ∃ y : B.V (idx ⟨s + 1, hs⟩),
        (B.coloring (idx ⟨s, Nat.lt_of_succ_lt hs⟩)).vertex x =
          (B.coloring (idx ⟨s + 1, hs⟩)).vertex y) :
    ∃ (W : Type u) (_ : Finite W) (T : SimpleGraph W) (F : TotalColoring T)
      (u₀ : ∀ j, B.V (idx j)) (dec : ∀ j, DecidableEq (B.V (idx j)))
      (emb : ∀ j : Fin A,
        (B.graph (idx j)).attachPendants
          (@singleVertexCount _ (dec j) (u₀ j) (mLeaf j)) ↪g T),
      InLinearGraphicLatticeColoringFor B A hA idx
        (fun j ↦ @singleVertexCount _ (dec j) (u₀ j) (mLeaf j)) T F emb ∧
      InLinearGraphicLatticeFor B A hA idx
        (fun j ↦ @singleVertexCount _ (dec j) (u₀ j) (mLeaf j)) T ∧
      InLinearGraphicLattice B T ∧ T.IsTree ∧ T.IsBipartite ∧
      IsCompoundMultipleMagicColoring false T emb F := by
  classical
  have hstep : ∀ j : Fin A,
      ∃ (u₀ : B.V (idx j)) (dec : DecidableEq (B.V (idx j)))
        (f₁ : TotalColoring ((B.graph (idx j)).attachPendants
          (@singleVertexCount _ dec u₀ (mLeaf j)))),
        IsOddEdgeWMagicTotalSpec (B.kind (idx j)) _ f₁
          (nextMagicConst (B.kind (idx j)) (B.magicConst (idx j)) (mLeaf j)) ∧
        (∀ v : B.V (idx j), f₁.vertex (Sum.inl v) = (B.coloring (idx j)).vertex v) := by
    intro j
    have _ : Finite (B.V (idx j)) := B.finV (idx j)
    let dec : DecidableEq (B.V (idx j)) := Classical.decEq _
    obtain ⟨u₀, f₁, hSpec₁, hOrig, -⟩ :=
      @step_wMagic _ _ dec (B.graph (idx j)) (B.conn (idx j))
        (B.kind (idx j)) (B.coloring (idx j)) (B.magicConst (idx j)) (B.spec (idx j))
        (mLeaf j) (Equiv.refl _)
    exact ⟨u₀, dec, f₁, hSpec₁, hOrig⟩
  choose u₀ dec fLeaf hSpecLeaf hOrig using hstep
  let nLeaves : ∀ j : Fin A, B.V (idx j) → ℕ :=
    fun j ↦ @singleVertexCount _ (dec j) (u₀ j) (mLeaf j)
  let cLeaf : Fin A → ℕ := fun j ↦
    nextMagicConst (B.kind (idx j)) (B.magicConst (idx j)) (mLeaf j)
  let Vj : Fin A → Type u :=
    fun j ↦ B.V (idx j) ⊕ Σ v : B.V (idx j), Fin (nLeaves j v)
  let Gj : ∀ j, SimpleGraph (Vj j) := fun j ↦ (B.graph (idx j)).attachPendants (nLeaves j)
  have hConsecLeaf : ∀ (s : ℕ) (hs : s + 1 < A),
      ∃ x : Vj ⟨s, Nat.lt_of_succ_lt hs⟩, ∃ y : Vj ⟨s + 1, hs⟩,
        (fLeaf ⟨s, Nat.lt_of_succ_lt hs⟩).vertex x = (fLeaf ⟨s + 1, hs⟩).vertex y := by
    intro s hs
    obtain ⟨x, y, hxy⟩ := hConsec s hs
    refine ⟨Sum.inl x, Sum.inl y, ?_⟩
    rw [hOrig ⟨s, Nat.lt_of_succ_lt hs⟩ x, hOrig ⟨s + 1, hs⟩ y, hxy]
  obtain ⟨W, T, F, lastEmb, embs, hSeq, -⟩ :=
    exists_isCompSeqGluedPrefix Vj Gj fLeaf hConsecLeaf (A - 1) (Nat.sub_lt hA Nat.one_pos)
  have hfinVj : ∀ j, Finite (Vj j) := fun j ↦ by
    have _ := B.finV (idx j)
    infer_instance
  have hConnVj : ∀ j, (Gj j).Connected := fun j ↦
    connected_attachPendants (B.conn (idx j)) (nLeaves j)
  have hBipVj : ∀ j, (Gj j).IsBipartite := fun j ↦
    isBipartite_attachPendants (B.bip (idx j)) (nLeaves j)
  have hCompVj : ∀ j,
      IsCompoundMultipleMagicColoring false (Gj j)
        (fun _ : Unit ↦ SimpleGraph.Embedding.refl) (fLeaf j) := fun j ↦ by
    have hq := one_le_ncard_edgeSet_of_isOddEdgeWMagicTotalSpec (hConnVj j) (hSpecLeaf j)
    exact (isUniformCompoundOddEdgeWMagic_of_isOddEdgeWMagicTotalSpec hq
      (hSpecLeaf j)).to_multipleMagic
  obtain ⟨hfinW, _, hBipW, hPullW, hCompSub⟩ :=
    props_of_isCompSeqGluedPrefix hSeq hfinVj hConnVj hBipVj hCompVj
  have hTreeW : T.IsTree := isTree_of_isCompSeqGluedPrefix hSeq fun j ↦
    isTree_attachPendants (B.isTree (idx j)) (nLeaves j)
  let emb : ∀ j : Fin A, Gj j ↪g T := fun j ↦ embs j (Nat.le_pred_of_lt j.isLt)
  let eIdx : Fin A ≃ {j : Fin A // j.val ≤ A - 1} :=
    { toFun := fun j ↦ ⟨j, Nat.le_pred_of_lt j.isLt⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hCompW : IsCompoundMultipleMagicColoring false T emb F :=
    IsCompoundMultipleMagicColoring.reindex eIdx hCompSub
  have hColFor : InLinearGraphicLatticeColoringFor B A hA idx nLeaves T F emb :=
    ⟨fLeaf, cLeaf, hSpecLeaf, W, T, F, lastEmb, embs, SimpleGraph.Iso.refl, hSeq,
      (totalColoring_pullback_refl F).symm, fun _ ↦ RelEmbedding.ext fun _ ↦ rfl,
      fun j ↦ hPullW j (Nat.le_pred_of_lt j.isLt)⟩
  have hFor : InLinearGraphicLatticeFor B A hA idx nLeaves T :=
    inLinearGraphicLatticeFor_of_coloringFor hColFor
  exact ⟨W, hfinW, T, F, u₀, dec, emb, hColFor, hFor, inLinearGraphicLattice_of_for hFor,
    hTreeW, hBipW, hCompW⟩

/-- `Theorem 16` (`thm:666666`, `L2231–2233`): every tree `T` belonging to a linear-graphic lattice
`InLinearGraphicLattice B T` is a finite tree with `1 ≤ q` edges and admits an odd-edge $W$-magic
total coloring for every `kind : WMagicKind`. -/
theorem linearGraphicLattice_wMagic_closure {m : ℕ} {B : CompoundTreeBase.{u} m}
    {W : Type*} [Finite W] {T : SimpleGraph W} (hMem : InLinearGraphicLattice B T)
    (kind : WMagicKind) :
    T.IsTree ∧ 1 ≤ T.edgeSet.ncard ∧
      ∃ (f : TotalColoring T) (c : ℕ), IsOddEdgeWMagicTotalColoring kind T f c := by
  rcases hMem with ⟨A, hA, idx, nLeaves, F, emb, fLeaf, cLeaf, hSpec, Vres, Gres, Fres,
    lastEmb, embs, e, hSeq, _, _, _⟩
  have hTreeRes : Gres.IsTree := isTree_of_isCompSeqGluedPrefix hSeq fun j ↦
    isTree_attachPendants (B.isTree (idx j)) (nLeaves j)
  have hfinVj : ∀ j, Finite (B.V (idx j) ⊕ Σ v : B.V (idx j), Fin (nLeaves j v)) := fun j ↦ by
    have _ := B.finV (idx j)
    infer_instance
  obtain ⟨hfinRes, _, _, _, hCompRes⟩ := props_of_isCompSeqGluedPrefix hSeq hfinVj
    (fun j ↦ connected_attachPendants (B.conn (idx j)) (nLeaves j))
    (fun j ↦ isBipartite_attachPendants (B.bip (idx j)) (nLeaves j))
    (fun j ↦ (isUniformCompoundOddEdgeWMagic_of_isOddEdgeWMagicTotalSpec
      (one_le_ncard_edgeSet_of_isOddEdgeWMagicTotalSpec
        (connected_attachPendants (B.conn (idx j)) (nLeaves j)) (hSpec j))
      (hSpec j)).to_multipleMagic)
  let _ : Finite Vres := hfinRes
  have hTreeT : T.IsTree := e.isTree_iff.mpr hTreeRes
  have hq : 1 ≤ T.edgeSet.ncard := by
    classical
    have h1 : Fintype W := Fintype.ofFinite W
    have h2 : Fintype Vres := Fintype.ofFinite Vres
    have hE1 : Fintype T.edgeSet := Fintype.ofFinite _
    have hE2 : Fintype Gres.edgeSet := Fintype.ofFinite _
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card,
      Fintype.card_congr e.mapEdgeSet, ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact hCompRes.1
  exact ⟨hTreeT, hq, tree_exists_oddEdgeWMagicTotalColoring hTreeT hq kind⟩

/-- Concrete counterexample on `pathGraph 4` (`q = 3`): vertex colors `![0, 1, 2, 5]` and edge
colors `0~1 ↦ 3`, `1~2 ↦ 1`, `2~3 ↦ 5` satisfy `IsOddEdgeWMagicTotalSpec .felicitousDifference`
with constant `2`, while mixing `e(0,1) > f(0) + f(1)` and `e(1,2) ≤ f(1) + f(2)`. -/
def path4FelicitousCounter : TotalColoring (pathGraph 4) :=
  TotalColoring.mk' ![0, 1, 2, 5]
    (fun u v _ ↦ if u.val + v.val = 1 then 3 else if u.val + v.val = 3 then 1 else 5)
    (fun u v _ ↦ by simp only [add_comm])

/-- Verification that `path4FelicitousCounter` satisfies
`IsOddEdgeWMagicTotalSpec .felicitousDifference (pathGraph 4) path4FelicitousCounter 2`. -/
theorem path4FelicitousCounter_spec :
    IsOddEdgeWMagicTotalSpec .felicitousDifference (pathGraph 4) path4FelicitousCounter 2 := by
  have hq : (pathGraph 4).edgeSet.ncard = 3 := by
    rw [edgeSet_ncard_eq_card_edgeFinset]
    simpa using (isTree_pathGraph.mpr (by decide : (4 : ℕ) ≠ 0)).card_edgeFinset
  refine ⟨fun v ↦ by rw [hq]; fin_cases v <;> decide, ?_, fun u v huv ↦ ?_⟩
  · rw [hq]
    ext n
    simp only [mem_oddInterval_iff]
    constructor
    · rintro ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.inductionOn with | _ u v =>
      have hadj : (pathGraph 4).Adj u v := he
      change path4FelicitousCounter.edgeVal u v hadj ∈ oddInterval 3
      rw [mem_oddInterval_iff]
      rw [pathGraph_adj] at hadj
      dsimp only [path4FelicitousCounter]
      simp only [TotalColoring.mk'_edgeVal]
      fin_cases u <;> fin_cases v <;> first | exact absurd hadj (by decide) | decide
    · rintro ⟨⟨k, rfl⟩, hlt⟩
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk with rfl | rfl | rfl
      · exact ⟨⟨s(1, 2), by simp [pathGraph_adj]⟩, by
          change path4FelicitousCounter.edgeVal 1 2 (by simp [pathGraph_adj]) = 1
          simp [path4FelicitousCounter]⟩
      · exact ⟨⟨s(0, 1), by simp [pathGraph_adj]⟩, by
          change path4FelicitousCounter.edgeVal 0 1 (by simp [pathGraph_adj]) = 3
          simp [path4FelicitousCounter]⟩
      · exact ⟨⟨s(2, 3), by simp [pathGraph_adj]⟩, by
          change path4FelicitousCounter.edgeVal 2 3 (by simp [pathGraph_adj]) = 5
          simp [path4FelicitousCounter]⟩
  · rw [pathGraph_adj] at huv
    rw [wMagicEq_felicitousDifference]
    dsimp only [path4FelicitousCounter]
    simp only [TotalColoring.mk'_vertex, TotalColoring.mk'_edgeVal]
    fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide

/-- Disproof of the unrestricted `+1` twin shift across all four `WMagicKind`s: after shifting
`path4FelicitousCounter` by `+1`, edges `0~1`, `1~2`, and `2~3` cannot satisfy `WMagicEq kind c`
uniformly for any `kind : WMagicKind` and `c : ℕ`. -/
theorem not_shiftOneColoring_isCompoundMultipleMagic_path4 :
    ¬ IsCompoundMultipleMagicColoring true (pathGraph 4)
        (fun _ : Fin 1 ↦ SimpleGraph.Embedding.refl)
        (shiftOneColoring (pathGraph 4) path4FelicitousCounter) := by
  intro h
  obtain ⟨kind, c, hw⟩ := h.2.2.2.2 0
  have h01 := hw 0 1 (by simp [pathGraph_adj])
  have h12 := hw 1 2 (by simp [pathGraph_adj])
  have h23 := hw 2 3 (by simp [pathGraph_adj])
  change WMagicEq kind c ((shiftOneColoring (pathGraph 4) path4FelicitousCounter).vertex 0)
    ((shiftOneColoring (pathGraph 4) path4FelicitousCounter).vertex 1)
    ((shiftOneColoring (pathGraph 4) path4FelicitousCounter).edgeVal 0 1
      (by simp [pathGraph_adj])) at h01
  change WMagicEq kind c ((shiftOneColoring (pathGraph 4) path4FelicitousCounter).vertex 1)
    ((shiftOneColoring (pathGraph 4) path4FelicitousCounter).vertex 2)
    ((shiftOneColoring (pathGraph 4) path4FelicitousCounter).edgeVal 1 2
      (by simp [pathGraph_adj])) at h12
  change WMagicEq kind c ((shiftOneColoring (pathGraph 4) path4FelicitousCounter).vertex 2)
    ((shiftOneColoring (pathGraph 4) path4FelicitousCounter).vertex 3)
    ((shiftOneColoring (pathGraph 4) path4FelicitousCounter).edgeVal 2 3
      (by simp [pathGraph_adj])) at h23
  simp only [shiftOneColoring_vertex, shiftOneColoring_edgeVal, path4FelicitousCounter,
    TotalColoring.mk'_vertex, TotalColoring.mk'_edgeVal] at h01 h12 h23
  cases kind with
  | edgeMagic =>
    rw [wMagicEq_edgeMagic] at h01 h12 h23
    simp at h01 h12 h23
    omega
  | edgeDifference =>
    rw [wMagicEq_edgeDifference] at h01 h12 h23
    simp at h01 h12 h23
    omega
  | felicitousDifference =>
    rw [wMagicEq_felicitousDifference] at h01 h12 h23
    simp at h01 h12 h23
    omega
  | gracefulDifference =>
    rw [wMagicEq_gracefulDifference] at h01 h12 h23
    simp at h01 h12 h23
    omega

/-- Repaired twin shift on any constituent-indexed compound multiple-magic total coloring (`(I-2)`
and `(II-2)`): assuming each `.felicitousDifference` constituent is sign-consistent across all its
edges (`e ≤ f(u) + f(v)` throughout or `f(u) + f(v) ≤ e` throughout), shifting all vertex colors
by `+1` produces a twin coloring in `[1, 2q]` preserving constituent-indexed
`IsCompoundMultipleMagicColoring true G emb`. -/
theorem shiftOneColoring_isCompoundMultipleMagic {V : Type*} {G : SimpleGraph V}
    {ι : Type*} {Vs : ι → Type*} {Hs : ∀ j, SimpleGraph (Vs j)}
    {emb : ∀ j, Hs j ↪g G} {F : TotalColoring G}
    (hComp : IsCompoundMultipleMagicColoring false G emb F)
    (hSign : ∀ j : ι, ∃ kind : WMagicKind, ∃ c : ℕ,
      (∀ a b (h : (Hs j).Adj a b),
        WMagicEq kind c (F.vertex (emb j a)) (F.vertex (emb j b))
          (F.edgeVal (emb j a) (emb j b) ((emb j).map_adj_iff.mpr h))) ∧
      (kind = .felicitousDifference →
        (∀ a b (h : (Hs j).Adj a b),
          F.edgeVal (emb j a) (emb j b) ((emb j).map_adj_iff.mpr h) ≤
            F.vertex (emb j a) + F.vertex (emb j b)) ∨
        (∀ a b (h : (Hs j).Adj a b),
          F.vertex (emb j a) + F.vertex (emb j b) ≤
            F.edgeVal (emb j a) (emb j b) ((emb j).map_adj_iff.mpr h)))) :
    IsCompoundMultipleMagicColoring true G emb (shiftOneColoring G F) := by
  refine ⟨hComp.1, fun v ↦ ⟨Nat.succ_pos _, Nat.succ_le_of_lt (hComp.2.1 v)⟩,
    hComp.2.2.1, hComp.2.2.2.1, fun j ↦ ?_⟩
  obtain ⟨kind, c, hw, hfel⟩ := hSign j
  cases kind with
  | edgeMagic =>
    refine ⟨.edgeMagic, c + 2, fun a b hab ↦ ?_⟩
    have hwa := hw a b hab
    rw [wMagicEq_edgeMagic] at hwa ⊢
    simp only [shiftOneColoring_vertex, shiftOneColoring_edgeVal]
    omega
  | edgeDifference =>
    refine ⟨.edgeDifference, c, fun a b hab ↦ ?_⟩
    have hwa := hw a b hab
    rw [wMagicEq_edgeDifference] at hwa ⊢
    simp only [shiftOneColoring_vertex, shiftOneColoring_edgeVal]
    have hsub : ((F.vertex (emb j a) + 1 : ℕ) : ℤ) - ((F.vertex (emb j b) + 1 : ℕ) : ℤ) =
        (F.vertex (emb j a) : ℤ) - (F.vertex (emb j b) : ℤ) := by omega
    rw [hsub]
    exact hwa
  | gracefulDifference =>
    refine ⟨.gracefulDifference, c, fun a b hab ↦ ?_⟩
    have hwa := hw a b hab
    rw [wMagicEq_gracefulDifference] at hwa ⊢
    simp only [shiftOneColoring_vertex, shiftOneColoring_edgeVal]
    have hsub : ((F.vertex (emb j a) + 1 : ℕ) : ℤ) - ((F.vertex (emb j b) + 1 : ℕ) : ℤ) =
        (F.vertex (emb j a) : ℤ) - (F.vertex (emb j b) : ℤ) := by omega
    rw [hsub]
    exact hwa
  | felicitousDifference =>
    rcases hfel rfl with hle | hge
    · refine ⟨.felicitousDifference, c + 2, fun a b hab ↦ ?_⟩
      have hwa := hw a b hab
      have hlea := hle a b hab
      rw [wMagicEq_felicitousDifference] at hwa ⊢
      simp only [shiftOneColoring_vertex, shiftOneColoring_edgeVal]
      have h0 : 0 ≤ (F.vertex (emb j a) + F.vertex (emb j b) : ℤ) -
          F.edgeVal (emb j a) (emb j b) ((emb j).map_adj_iff.mpr hab) := by omega
      have ha := Int.natAbs_of_nonneg h0
      have h2 : (F.vertex (emb j a) : ℤ) + 1 + ((F.vertex (emb j b) : ℤ) + 1) -
          F.edgeVal (emb j a) (emb j b) ((emb j).map_adj_iff.mpr hab) =
          ((c + 2 : ℕ) : ℤ) := by omega
      push_cast
      rw [h2, Int.natAbs_natCast]
    · refine ⟨.felicitousDifference, Int.natAbs (2 - (c : ℤ)), fun a b hab ↦ ?_⟩
      have hwa := hw a b hab
      have hgea := hge a b hab
      rw [wMagicEq_felicitousDifference] at hwa ⊢
      simp only [shiftOneColoring_vertex, shiftOneColoring_edgeVal]
      have h0 : 0 ≤ (F.edgeVal (emb j a) (emb j b) ((emb j).map_adj_iff.mpr hab) : ℤ) -
          (F.vertex (emb j a) + F.vertex (emb j b) : ℤ) := by omega
      have hneg : (F.vertex (emb j a) + F.vertex (emb j b) : ℤ) -
          F.edgeVal (emb j a) (emb j b) ((emb j).map_adj_iff.mpr hab) =
          -((F.edgeVal (emb j a) (emb j b) ((emb j).map_adj_iff.mpr hab) : ℤ) -
            (F.vertex (emb j a) + F.vertex (emb j b) : ℤ)) := by omega
      have ha : (F.edgeVal (emb j a) (emb j b) ((emb j).map_adj_iff.mpr hab) : ℤ) -
          (F.vertex (emb j a) + F.vertex (emb j b) : ℤ) = (c : ℤ) := by
        rw [hneg, Int.natAbs_neg] at hwa
        have := Int.natAbs_of_nonneg h0
        omega
      have h2 : ((F.vertex (emb j a) + 1 : ℕ) : ℤ) + ((F.vertex (emb j b) + 1 : ℕ) : ℤ) -
          (F.edgeVal (emb j a) (emb j b) ((emb j).map_adj_iff.mpr hab) : ℤ) =
          2 - (c : ℤ) := by
        push_cast; omega
      rw [h2]

/-- Unconditional twin compound multiple-magic total coloring (`Fact (I-2)`) for every finite tree
`T` in a linear-graphic lattice `InLinearGraphicLattice B T`, obtained by applying
`tree_exists_oddEdgeWMagicTotalColoring` with `.gracefulDifference` and shifting vertex colors by
`+1` via `shiftOneColoring_isCompoundMultipleMagic`. -/
theorem linearGraphicLattice_twin_exists {m : ℕ} {B : CompoundTreeBase.{u} m}
    {W : Type*} [Finite W] {T : SimpleGraph W} (hMem : InLinearGraphicLattice B T) :
    ∃ F' : TotalColoring T,
      IsCompoundMultipleMagicColoring true T (fun _ : Unit ↦ SimpleGraph.Embedding.refl) F' := by
  obtain ⟨_, hq, f, c, hf⟩ := linearGraphicLattice_wMagic_closure hMem .gracefulDifference
  have hMag := (isUniformCompoundOddEdgeWMagic_of_isOddEdgeWMagicTotalSpec hq hf.1).to_multipleMagic
  refine ⟨shiftOneColoring T f, shiftOneColoring_isCompoundMultipleMagic hMag ?_⟩
  intro _
  exact ⟨.gracefulDifference, c, fun a b hab ↦ hf.1.2.2 a b hab, fun hEq ↦ by cases hEq⟩

/-- Embedding any graph `H` with `¬ H.IsAcyclic` into `G` forces `¬ G.IsTree`. -/
private theorem not_isTree_of_emb_not_isAcyclic {V W : Type*} {H : SimpleGraph V}
    {G : SimpleGraph W} (emb : H ↪g G) (hNot : ¬ H.IsAcyclic) : ¬ G.IsTree := by
  intro hT
  exact hNot (hT.isAcyclic.comap emb.toHom emb.injective)

/-- Sequential `CONSTRUCTION algorithm-II` (`Step-21`..`Step-23`, `L2305–2337`): given a non-tree
base `B`, `A ≥ 1`, `idx` hitting `B.nonTreeIdx`, positive leaf counts `∀ j, 1 ≤ mLeaf j`
(`Step-22`), and consecutive vertex-color matches `(s, s + 1)` (`Step-23`), constructing
sequentially produces a connected, bipartite **non-tree** graph `G`, coloring `F`, and faithful
constituent embeddings `emb` realizing the exact schedule `(A, idx)` (`Fact (II-1)`). -/
theorem nonlinear_graphic_lattice_exists {m : ℕ} (B : CompoundNonTreeBase.{u} m)
    (A : ℕ) (hA : 1 ≤ A) (idx : Fin A → Fin m)
    (hHasNonTree : ∃ j₀ : Fin A, idx j₀ = B.nonTreeIdx)
    (mLeaf : Fin A → ℕ) (hmLeaf : ∀ j, 1 ≤ mLeaf j)
    (hConsec : ∀ (s : ℕ) (hs : s + 1 < A),
      ∃ x : B.V (idx ⟨s, Nat.lt_of_succ_lt hs⟩), ∃ y : B.V (idx ⟨s + 1, hs⟩),
        (B.coloring (idx ⟨s, Nat.lt_of_succ_lt hs⟩)).vertex x =
          (B.coloring (idx ⟨s + 1, hs⟩)).vertex y) :
    ∃ (W : Type u) (_ : Finite W) (G : SimpleGraph W) (F : TotalColoring G)
      (u₀ : ∀ j, B.V (idx j)) (dec : ∀ j, DecidableEq (B.V (idx j)))
      (emb : ∀ j : Fin A,
        (B.graph (idx j)).attachPendants
          (@singleVertexCount _ (dec j) (u₀ j) (mLeaf j)) ↪g G),
      InNonLinearGraphicLatticeColoringFor B A hA idx
        (fun j ↦ @singleVertexCount _ (dec j) (u₀ j) (mLeaf j)) G F emb ∧
      InNonLinearGraphicLatticeFor B A hA idx
        (fun j ↦ @singleVertexCount _ (dec j) (u₀ j) (mLeaf j)) G ∧
      InNonLinearGraphicLattice B G ∧ G.Connected ∧ G.IsBipartite ∧ ¬ G.IsTree ∧
      IsCompoundMultipleMagicColoring false G emb F := by
  classical
  have hNotAcyc : ¬ (B.graph B.nonTreeIdx).IsAcyclic := fun hAcyc ↦
    B.not_isTree ⟨B.conn B.nonTreeIdx, hAcyc⟩
  have hstep : ∀ j : Fin A,
      ∃ (u₀ : B.V (idx j)) (dec : DecidableEq (B.V (idx j)))
        (f₁ : TotalColoring ((B.graph (idx j)).attachPendants
          (@singleVertexCount _ dec u₀ (mLeaf j)))),
        IsOddEdgeWMagicTotalSpec (B.kind (idx j)) _ f₁
          (nextMagicConst (B.kind (idx j)) (B.magicConst (idx j)) (mLeaf j)) ∧
        (∀ v : B.V (idx j), f₁.vertex (Sum.inl v) = (B.coloring (idx j)).vertex v) := by
    intro j
    have _ : Finite (B.V (idx j)) := B.finV (idx j)
    let dec : DecidableEq (B.V (idx j)) := Classical.decEq _
    obtain ⟨u₀, f₁, hSpec₁, hOrig, -⟩ :=
      @step_wMagic _ _ dec (B.graph (idx j)) (B.conn (idx j))
        (B.kind (idx j)) (B.coloring (idx j)) (B.magicConst (idx j)) (B.spec (idx j))
        (mLeaf j) (Equiv.refl _)
    exact ⟨u₀, dec, f₁, hSpec₁, hOrig⟩
  choose u₀ dec fLeaf hSpecLeaf hOrig using hstep
  let nLeaves : ∀ j : Fin A, B.V (idx j) → ℕ :=
    fun j ↦ @singleVertexCount _ (dec j) (u₀ j) (mLeaf j)
  let cLeaf : Fin A → ℕ := fun j ↦
    nextMagicConst (B.kind (idx j)) (B.magicConst (idx j)) (mLeaf j)
  let Vj : Fin A → Type u :=
    fun j ↦ B.V (idx j) ⊕ Σ v : B.V (idx j), Fin (nLeaves j v)
  let Gj : ∀ j, SimpleGraph (Vj j) := fun j ↦ (B.graph (idx j)).attachPendants (nLeaves j)
  have hConsecLeaf : ∀ (s : ℕ) (hs : s + 1 < A),
      ∃ x : Vj ⟨s, Nat.lt_of_succ_lt hs⟩, ∃ y : Vj ⟨s + 1, hs⟩,
        (fLeaf ⟨s, Nat.lt_of_succ_lt hs⟩).vertex x = (fLeaf ⟨s + 1, hs⟩).vertex y := by
    intro s hs
    obtain ⟨x, y, hxy⟩ := hConsec s hs
    refine ⟨Sum.inl x, Sum.inl y, ?_⟩
    rw [hOrig ⟨s, Nat.lt_of_succ_lt hs⟩ x, hOrig ⟨s + 1, hs⟩ y, hxy]
  obtain ⟨W, G, F, lastEmb, embs, hSeq, -⟩ :=
    exists_isCompSeqGluedPrefix Vj Gj fLeaf hConsecLeaf (A - 1) (Nat.sub_lt hA Nat.one_pos)
  have hfinVj : ∀ j, Finite (Vj j) := fun j ↦ by
    have _ := B.finV (idx j)
    infer_instance
  have hConnVj : ∀ j, (Gj j).Connected := fun j ↦
    connected_attachPendants (B.conn (idx j)) (nLeaves j)
  have hBipVj : ∀ j, (Gj j).IsBipartite := fun j ↦
    isBipartite_attachPendants (B.bip (idx j)) (nLeaves j)
  have hCompVj : ∀ j,
      IsCompoundMultipleMagicColoring false (Gj j)
        (fun _ : Unit ↦ SimpleGraph.Embedding.refl) (fLeaf j) := fun j ↦ by
    have hq := one_le_ncard_edgeSet_of_isOddEdgeWMagicTotalSpec (hConnVj j) (hSpecLeaf j)
    exact (isUniformCompoundOddEdgeWMagic_of_isOddEdgeWMagicTotalSpec hq
      (hSpecLeaf j)).to_multipleMagic
  obtain ⟨hfinW, hConnW, hBipW, hPullW, hCompSub⟩ :=
    props_of_isCompSeqGluedPrefix hSeq hfinVj hConnVj hBipVj hCompVj
  let emb : ∀ j : Fin A, Gj j ↪g G := fun j ↦ embs j (Nat.le_pred_of_lt j.isLt)
  let eIdx : Fin A ≃ {j : Fin A // j.val ≤ A - 1} :=
    { toFun := fun j ↦ ⟨j, Nat.le_pred_of_lt j.isLt⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hCompW : IsCompoundMultipleMagicColoring false G emb F :=
    IsCompoundMultipleMagicColoring.reindex eIdx hCompSub
  obtain ⟨j₀, hj₀⟩ := hHasNonTree
  let embNonTree : B.graph (idx j₀) ↪g G := (emb j₀).comp (attachPendantsEmbedding _ _)
  have hNotAcycJ : ¬ (B.graph (idx j₀)).IsAcyclic := hj₀ ▸ hNotAcyc
  have hPosLeaf : ∀ j : Fin A, ∃ v : B.V (idx j), 1 ≤ nLeaves j v := fun j ↦
    ⟨u₀ j, by
      dsimp only [nLeaves]
      rw [singleVertexCount_self]
      exact hmLeaf j⟩
  have hColFor : InNonLinearGraphicLatticeColoringFor B A hA idx nLeaves G F emb :=
    ⟨⟨j₀, hj₀⟩, hPosLeaf, fLeaf, cLeaf, hSpecLeaf, W, G, F, lastEmb, embs,
      SimpleGraph.Iso.refl, hSeq, (totalColoring_pullback_refl F).symm,
      fun _ ↦ RelEmbedding.ext fun _ ↦ rfl, fun j ↦ hPullW j (Nat.le_pred_of_lt j.isLt)⟩
  have hFor : InNonLinearGraphicLatticeFor B A hA idx nLeaves G :=
    inNonLinearGraphicLatticeFor_of_coloringFor hColFor
  exact ⟨W, hfinW, G, F, u₀, dec, emb, hColFor, hFor, inNonLinearGraphicLattice_of_for hFor,
    hConnW, hBipW, not_isTree_of_emb_not_isAcyclic embNonTree hNotAcycJ, hCompW⟩

/-- Sign-flipping dual of a `ComplexGraph` swapping `realSet` and `imagSet`, giving a
`0`-uniform complement complex graphic matching (`Fact (13)` / `L2278–2281`). Requires every real
vertex of `G` to have positive degree so it becomes a valid imaginary vertex of `complexDual G`.
-/
def complexDual {V : Type*} (G : ComplexGraph V)
    (hRealPos : ∀ v ∈ G.realSet, (G.graph.neighborSet v).Nonempty) : ComplexGraph V where
  graph := G.graph
  realSet := G.imagSet
  imagSet := G.realSet
  disjoint := G.disjoint.symm
  union_univ := Set.union_comm G.realSet G.imagSet ▸ G.union_univ
  real_nonempty := G.imag_nonempty
  imag_nonempty := G.real_nonempty
  imag_degree_pos := hRealPos

/-- Every `ComplexGraph V` with positive degree on `realSet` pairs with `complexDual G` in a
`0`-uniform complement complex graphic matching `M_comp<G, G*>` (`Fact (13)`). -/
theorem uniformComplementComplexMatching_complexDual {V : Type*} [Fintype V]
    (G : ComplexGraph V) (hRealPos : ∀ v ∈ G.realSet, (G.graph.neighborSet v).Nonempty) :
    UniformComplementComplexMatching G (complexDual G hRealPos) 0 := by
  refine ⟨Equiv.refl V, fun v ↦ ?_⟩
  change G.signedDegree v + (complexDual G hRealPos).signedDegree v = 0
  rcases (G.union_univ ▸ Set.mem_univ v : v ∈ G.realSet ∪ G.imagSet) with hv | hv
  · rw [G.signedDegree_of_mem_real hv, (complexDual G hRealPos).signedDegree_of_mem_imag hv]
    change (((G.graph.neighborSet v).ncard : ℤ) + -((G.graph.neighborSet v).ncard : ℤ)) = 0
    ring
  · rw [G.signedDegree_of_mem_imag hv, (complexDual G hRealPos).signedDegree_of_mem_real hv]
    change (-((G.graph.neighborSet v).ncard : ℤ) + ((G.graph.neighborSet v).ncard : ℤ)) = 0
    ring

section UniversalTrees

variable {V : Type*}

/-- Universal leaf profile `M_x = ∑ k, m_{k, x}` (`L2359`). -/
def universalLeafProfile {A : ℕ} (m : Fin A → V → ℕ) (x : V) : ℕ :=
  ∑ k : Fin A, m k x

lemma universalLeafProfile_def {A : ℕ} (m : Fin A → V → ℕ) (x : V) :
    universalLeafProfile m x = ∑ k : Fin A, m k x := rfl

/-- Universal tree `H* = H ⊖ L_eaf` coinciding the leaf-core `H` across a family of pendant trees
`T_k = H.attachPendants (m k)` (`Section 6`, `L2345–2366`). -/
def universalTree (H : SimpleGraph V) {A : ℕ} (m : Fin A → V → ℕ) :
    SimpleGraph (V ⊕ Σ x : V, Fin (universalLeafProfile m x)) :=
  H.attachPendants (universalLeafProfile m)

lemma universalTree_def (H : SimpleGraph V) {A : ℕ} (m : Fin A → V → ℕ) :
    universalTree H m = H.attachPendants (universalLeafProfile m) := rfl

theorem ncard_edgeSet_universalTree [Fintype V] (H : SimpleGraph V) {A : ℕ} (m : Fin A → V → ℕ) :
    (universalTree H m).edgeSet.ncard = H.edgeSet.ncard + ∑ x : V, universalLeafProfile m x :=
  ncard_edgeSet_attachPendants H (universalLeafProfile m)

/-- The universal tree of a leaf-core tree `H` is a tree. -/
theorem isTree_universalTree {H : SimpleGraph V} (hH : H.IsTree) {A : ℕ} (m : Fin A → V → ℕ) :
    (universalTree H m).IsTree :=
  isTree_attachPendants hH (universalLeafProfile m)

/-- Partition-offset map `Fin (c k) → Fin (∑ l, c l)` into the `k`-th contiguous block. -/
def finSumOffset {A : ℕ} (c : Fin A → ℕ) (k : Fin A) (j : Fin (c k)) :
    Fin (∑ l : Fin A, c l) :=
  ⟨(Finset.univ.filter (· < k)).sum c + j.val, by
    have hdisj : Disjoint (Finset.univ.filter (· < k)) {k} :=
      Finset.disjoint_singleton_right.mpr (by simp)
    have hunion : Finset.univ.filter (· < k) ∪ {k} ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset (f := c) hunion
    rw [Finset.sum_union hdisj, Finset.sum_singleton] at hle
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) hle⟩

lemma finSumOffset_injective {A : ℕ} (c : Fin A → ℕ) (k : Fin A) :
    Function.Injective (finSumOffset c k) := fun a b hab ↦ by
  have hval : (finSumOffset c k a).val = (finSumOffset c k b).val := congrArg Fin.val hab
  exact Fin.ext (Nat.add_left_cancel hval)

/-- Canonical embedding `H.attachPendants (m k) ↪g universalTree H m` for each `k : Fin A`. -/
def attachPendantsEmbUniversal (H : SimpleGraph V) {A : ℕ} (m : Fin A → V → ℕ) (k : Fin A) :
    H.attachPendants (m k) ↪g universalTree H m where
  toFun
    | .inl x => .inl x
    | .inr ⟨x, j⟩ => .inr ⟨x, finSumOffset (fun l ↦ m l x) k j⟩
  inj' := by
    rintro (x₁ | ⟨x₁, j₁⟩) (x₂ | ⟨x₂, j₂⟩) h
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · simp at h
    · simp at h
    · obtain ⟨rfl, hj⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj h)
      exact congrArg (fun j : Fin (m k x₁) ↦ (Sum.inr ⟨x₁, j⟩ :
        V ⊕ Σ x : V, Fin (m k x))) (finSumOffset_injective _ k (eq_of_heq hj))
  map_rel_iff' := by
    rintro (x₁ | ⟨x₁, j₁⟩) (x₂ | ⟨x₂, j₂⟩)
    · simp [universalTree]
    · simp [universalTree]
    · simp [universalTree]
    · simp [universalTree]

/-- Induced total coloring of `T_k = H.attachPendants (m k)` from any odd-edge $W$-magic total
coloring of the universal tree `H*` (`L2364`): every vertex and edge color of `T_k` lies in the
color set of `H*`, and every edge of `T_k` satisfies `WMagicEq kind c`. -/
theorem universalTree_induced_coloring [Finite V] {H : SimpleGraph V} (hH : H.IsTree)
    {A : ℕ} (m : Fin A → V → ℕ) (hq : 1 ≤ (universalTree H m).edgeSet.ncard)
    (kind : WMagicKind) :
    ∃ (f : TotalColoring (universalTree H m)) (c : ℕ),
      IsOddEdgeWMagicTotalColoring kind (universalTree H m) f c ∧
      ∀ k : Fin A,
        let f_k := f.pullback (attachPendantsEmbUniversal H m k)
        Set.range f_k.vertex ⊆ Set.range f.vertex ∧
        Set.range f_k.edge ⊆ Set.range f.edge ∧
        ∀ u v (h : (H.attachPendants (m k)).Adj u v),
          WMagicEq kind c (f_k.vertex u) (f_k.vertex v) (f_k.edgeVal u v h) := by
  obtain ⟨f, c, hf⟩ := tree_exists_oddEdgeWMagicTotalColoring (isTree_universalTree hH m) hq kind
  refine ⟨f, c, hf, fun k ↦ ?_⟩
  let φ := attachPendantsEmbUniversal H m k
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩; exact ⟨φ v, rfl⟩
  · rintro _ ⟨e, rfl⟩; exact ⟨φ.mapEdgeSet e, rfl⟩
  · intro u v huv
    change WMagicEq kind c (f.vertex (φ u)) (f.vertex (φ v))
      (f.edgeVal (φ u) (φ v) (φ.map_adj_iff.mpr huv))
    exact hf.1.2.2 (φ u) (φ v) (φ.map_adj_iff.mpr huv)

/-- Uniform `B`-leaf complementarity for two trees `H.attachPendants m₁` and `H.attachPendants m₂`
sharing leaf-core `H` (`Section 6`, `L2355`). -/
def GeneralUniformLeafComplement (m₁ m₂ : V → ℕ) (B : ℕ) : Prop :=
  ∀ x : V, m₁ x + m₂ x = B

/-- `C`-leaf complementarity up to a permutation `σ : Equiv.Perm V` of the leaf-core vertices
(`Section 6`, `L2356`). -/
def GeneralLeafComplement (m₁ m₂ : V → ℕ) (C : ℕ) : Prop :=
  ∃ σ : Equiv.Perm V, ∀ x : V, m₁ x + m₂ (σ x) = C

lemma GeneralUniformLeafComplement.to_generalLeafComplement {m₁ m₂ : V → ℕ} {B : ℕ}
    (h : GeneralUniformLeafComplement m₁ m₂ B) : GeneralLeafComplement m₁ m₂ B :=
  ⟨Equiv.refl V, h⟩

end UniversalTrees

end LinearNonLinearAndUniversalTrees

end Papers.arxiv_2205_02477
