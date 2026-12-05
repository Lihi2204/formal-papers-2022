module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamal K. Dey, Michał Lipiński, Marian
   Mrozek, Ryan Slechta, "Tracking Dynamical Features via Continuation and Persistence",
   arXiv:2203.05727, https://arxiv.org/abs/2203.05727v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05727.ZigzagFiltration

/-!
# Zigzag Persistence Barcodes and Tracking Beyond Continuation

This module formalizes Sections 5.2–5.4 of Dey, Lipiński, Mrozek, and Slechta (`arXiv:2203.05727`):

- **Theorem 25**: for any zigzag filtration
  `F : ZigzagFiltration K N` on a finite simplicial complex in which every step induces an
  isomorphism in $k$-dimensional relative homology, any interval decomposition of the zigzag
  persistence module `F.persistenceModule K 𝔽 k` consists of
  $m = \dim_{\mathbb{F}} H_k(A_0, B_0; \mathbb{F})$ full-length bars $[0, N]$
  (`continuation_barcode_unique`, `continuationZigzagFiltration_barcode_unique`).
- **Tracking beyond continuation (Section 5.3, Equation `\ref{eqn:general-cont-filtration}`)**:
  adjacency of isolated invariant sets (`AreAdjacent`), the 4-step generalized continuation
  zigzag filtration across $B = \mathrm{cl}(S) \cup \mathrm{cl}(S')$
  (`generalContinuationZigzagFiltration`), and the fact that its middle pair is an index pair in
  $B$ under $\mathcal{V} \overline{\cap} \mathcal{V}'$
  (`generalContinuationZigzagFiltration_middle_isIndexPairIn`).
- **Proposition 26 (`5general.tex`, Section 5.3)**: inclusion-minimality of the isolated
  invariant set $S' = \mathrm{Inv}_{\mathcal{V}'}(\langle S \cup V \rangle_{\mathcal{V}'})$
  selected by Step 2(f) of the Tracking Protocol (`persistenceStep_minimal`).
- **Section 5.4**: the naive 2-step intersection zigzag filtration
  $(\mathrm{cl}(S), \mathrm{mo}(S)) \supseteq (\mathrm{cl}(S) \cap \mathrm{cl}(S'),
  \mathrm{mo}(S) \cap \mathrm{mo}(S')) \subseteq (\mathrm{cl}(S'), \mathrm{mo}(S'))$
  (`naiveIntersectionZigzagFiltration`).

## Source correspondence

- `5general.tex` (Sections 5.2–5.4): Theorem 25, Equation (`\ref{eqn:general-cont-filtration}`),
  Proposition 26, and Section 5.4.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Papers.arxiv_2203_05727

/-! ### 1. Krull–Schmidt barcode uniqueness for continuation (Theorem 25) -/

section BarcodeUnique

universe u v

variable {𝔽 : Type v} [Field 𝔽]

private abbrev constantZigzagRep {N : ℕ} (dir : Fin N → Bool)
    (X : ModuleCat.{max u v, v} 𝔽) :
    TauCeti.QuiverRep.{v, 0, 0, max u v} 𝔽 (TauCeti.OrientedPathQuiver N dir) :=
  Paths.lift
    { obj := fun _ ↦ X
      map := fun _ ↦ 𝟙 X }

private lemma constantZigzagRep_map {N : ℕ} (dir : Fin N → Bool)
    (X : ModuleCat.{max u v, v} 𝔽) {a b : TauCeti.OrientedPathQuiver N dir} (e : a ⟶ b) :
    (constantZigzagRep dir X).map ((Paths.of _).map e) = 𝟙 X :=
  Paths.lift_toPath _ e

private def natIsoOfOrientedPath {N : ℕ} {dir : Fin N → Bool}
    {F G : TauCeti.QuiverRep.{v, 0, 0, max u v} 𝔽 (TauCeti.OrientedPathQuiver N dir)}
    (compIso : ∀ v : TauCeti.OrientedPathQuiver N dir,
      F.obj ((Paths.of _).obj v) ≅ G.obj ((Paths.of _).obj v))
    (hedge : ∀ {u v : TauCeti.OrientedPathQuiver N dir} (e : u ⟶ v),
      F.map ((Paths.of _).map e) ≫ (compIso v).hom =
        (compIso u).hom ≫ G.map ((Paths.of _).map e)) :
    F ≅ G :=
  NatIso.ofComponents (fun X : Paths (TauCeti.OrientedPathQuiver N dir) ↦ compIso X)
    fun {X Y} p ↦ by
      refine Paths.induction
        (P := fun {a b} f ↦ F.map f ≫ (compIso b).hom = (compIso a).hom ≫ G.map f)
        (fun {v} ↦ by
          change F.map (𝟙 _) ≫ (compIso v).hom = (compIso v).hom ≫ G.map (𝟙 _)
          simp)
        (fun {u v w} q e ih ↦ ?_) p
      have ih' : F.map q ≫ (compIso v).hom = (compIso u).hom ≫ G.map q := ih
      change F.map (q ≫ (Paths.of _).map e) ≫ (compIso w).hom =
        (compIso u).hom ≫ G.map (q ≫ (Paths.of _).map e)
      rw [Functor.map_comp, Functor.map_comp, Category.assoc,
        hedge e, ← Category.assoc, ih', Category.assoc]

private def isoUp {N : ℕ} {dir : Fin N → Bool}
    (M : TauCeti.QuiverRep.{v, 0, 0, max u v} 𝔽 (TauCeti.OrientedPathQuiver N dir))
    (hiso : ∀ {u v : TauCeti.OrientedPathQuiver N dir} (e : u ⟶ v), IsIso (M.map e.toPath)) :
    ∀ (n : ℕ) (hn : n < N + 1),
      M.obj ((Paths.of _).obj ⟨⟨n, hn⟩⟩) ≅ M.obj ((Paths.of _).obj ⟨0⟩)
  | 0, _ => Iso.refl _
  | n + 1, hn =>
    let i : Fin N := ⟨n, by omega⟩
    let prev := isoUp M hiso n (by omega)
    if hdir : dir i = true then
      let arr := TauCeti.OrientedPathQuiver.forwardArrow i hdir
      (@asIso _ _ _ _ (M.map arr.toPath) (hiso arr)).symm ≪≫ prev
    else
      have hfalse : dir i = false := Bool.eq_false_iff.mpr hdir
      let arr := TauCeti.OrientedPathQuiver.backwardArrow i hfalse
      (@asIso _ _ _ _ (M.map arr.toPath) (hiso arr)) ≪≫ prev

private def isoConstantZigzagRepOfAllIsIso {N : ℕ} {dir : Fin N → Bool}
    (M : TauCeti.QuiverRep.{v, 0, 0, max u v} 𝔽 (TauCeti.OrientedPathQuiver N dir))
    (hiso : ∀ {u v : TauCeti.OrientedPathQuiver N dir} (e : u ⟶ v), IsIso (M.map e.toPath)) :
    M ≅ constantZigzagRep dir (M.obj ((Paths.of _).obj ⟨0⟩)) := by
  let V₀ := M.obj ((Paths.of _).obj ⟨0⟩)
  let isoAt (w : TauCeti.OrientedPathQuiver N dir) : M.obj ((Paths.of _).obj w) ≅ V₀ :=
    isoUp M hiso w.val.1 w.val.2
  refine natIsoOfOrientedPath isoAt fun {u v} e ↦ ?_
  change M.map ((Paths.of _).map e) ≫ (isoAt v).hom =
    (isoAt u).hom ≫ (constantZigzagRep dir V₀).map ((Paths.of _).map e)
  rw [constantZigzagRep_map]
  change M.map ((Paths.of _).map e) ≫ (isoAt v).hom = (isoAt u).hom
  cases e with
  | forward i hdir =>
    change M.map (TauCeti.OrientedPathQuiver.forwardArrow i hdir).toPath ≫
        (isoUp M hiso (i.val + 1) i.succ.2).hom = (isoUp M hiso i.val i.castSucc.2).hom
    dsimp only [isoUp]
    rw [dite_eq_left hdir]
    dsimp only [Iso.trans, Iso.symm, asIso]
    exact IsIso.hom_inv_id_assoc _ _
  | backward i hfalse =>
    have hnot : ¬ (dir i = true) := by simp [hfalse]
    change M.map (TauCeti.OrientedPathQuiver.backwardArrow i hfalse).toPath ≫
        (isoUp M hiso i.val i.castSucc.2).hom = (isoUp M hiso (i.val + 1) i.succ.2).hom
    dsimp only [isoUp]
    rw [dite_eq_right hnot]
    rfl

/-- **Theorem 25 (`\label{thm:continuation-barcode}`, persistence barcode of a continuation)**:
for any zigzag filtration `F : ZigzagFiltration K N` on a finite simplicial complex in which every
step induces an isomorphism in $k$-dimensional relative homology, the $k$-dimensional zigzag
persistence module is isomorphic to a direct sum of
$m = \dim_{\mathbb{F}} H_k(A_0, B_0; \mathbb{F})$ full-length interval representations $[0, N]$,
and by Krull–Schmidt any interval decomposition of `F.persistenceModule K 𝔽 k` consists of $m$ bars
each spanning the full interval $[0, N]$. -/
theorem continuation_barcode_unique {ι : Type v} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {N : ℕ} [Finite ι]
    {F : ZigzagFiltration K N} {k : ℕ}
    (hstep_iso : F.AllStepsIsIso 𝔽 k)
    {r : ℕ} {a b : Fin r → TauCeti.OrientedPathQuiver N F.dir}
    (hab : ∀ j : Fin r, a j ≤ b j)
    (hdecomp : Nonempty ((F.persistenceModule K 𝔽 k :
      TauCeti.QuiverRep.{v, 0, 0, v} 𝔽 (TauCeti.OrientedPathQuiver N F.dir)) ≅
      ⨁ fun j : Fin r ↦ TauCeti.OrientedPathQuiver.intervalRep 𝔽 F.dir (a j) (b j))) :
    r = Module.finrank 𝔽 (RelativeHomology K (F.A 0) (F.B 0) 𝔽
      (F.closed_A 0) (F.closed_B 0) k) ∧
      ∀ j : Fin r, a j = ⟨0⟩ ∧ b j = ⟨Fin.last N⟩ := by
  let M : TauCeti.QuiverRep.{v, 0, 0, v} 𝔽 (TauCeti.OrientedPathQuiver N F.dir) :=
    F.persistenceModule K 𝔽 k
  let V₀ := M.obj ((Paths.of _).obj ⟨0⟩)
  let m := Module.finrank 𝔽 V₀
  have : FiniteDimensional 𝔽 V₀ :=
    finiteDimensional_relativeHomology K 𝔽 (F.closed_A 0) (F.closed_B 0) k
  have hM_const : Nonempty (M ≅ constantZigzagRep F.dir V₀) :=
    ⟨isoConstantZigzagRepOfAllIsIso M hstep_iso⟩
  let fullBar : TauCeti.QuiverRep.{v, 0, 0, v} 𝔽 (TauCeti.OrientedPathQuiver N F.dir) :=
    TauCeti.OrientedPathQuiver.intervalRep 𝔽 F.dir ⟨0⟩ ⟨Fin.last N⟩
  have hfull_const : Nonempty (fullBar ≅ constantZigzagRep F.dir (ModuleCat.of 𝔽 𝔽)) := by
    let hv_iso : ∀ w : TauCeti.OrientedPathQuiver N F.dir,
        fullBar.obj ((Paths.of _).obj w) ≅ ModuleCat.of 𝔽 𝔽 := fun w ↦
      { hom := ModuleCat.ofHom
          (TauCeti.OrientedPathQuiver.intervalRepCoord 𝔽 F.dir ⟨0⟩ ⟨Fin.last N⟩ w)
        inv := ModuleCat.ofHom
          (LinearMap.toSpanSingleton 𝔽 _
            (TauCeti.OrientedPathQuiver.intervalRepGenerator 𝔽 F.dir ⟨0⟩ ⟨Fin.last N⟩ w))
        hom_inv_id := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
          exact TauCeti.OrientedPathQuiver.intervalRepCoord_smul_intervalRepGenerator
            𝔽 F.dir ⟨0⟩ ⟨Fin.last N⟩ w x
        inv_hom_id := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro c
          have hw_in : (⟨0⟩ : TauCeti.OrientedPathQuiver N F.dir) ≤ w ∧ w ≤ ⟨Fin.last N⟩ :=
            ⟨Nat.zero_le _, Fin.le_last _⟩
          apply smul_left_injective 𝔽
            (TauCeti.OrientedPathQuiver.intervalRepGenerator_ne_zero
              𝔽 F.dir ⟨0⟩ ⟨Fin.last N⟩ hw_in)
          exact TauCeti.OrientedPathQuiver.intervalRepCoord_smul_intervalRepGenerator
            𝔽 F.dir ⟨0⟩ ⟨Fin.last N⟩ w
            (c • TauCeti.OrientedPathQuiver.intervalRepGenerator 𝔽 F.dir ⟨0⟩ ⟨Fin.last N⟩ w) }
    refine ⟨natIsoOfOrientedPath hv_iso fun {b c} e ↦ ?_⟩
    change fullBar.map ((Paths.of _).map e) ≫ (hv_iso c).hom =
      (hv_iso b).hom ≫ (constantZigzagRep F.dir (ModuleCat.of 𝔽 𝔽)).map ((Paths.of _).map e)
    rw [constantZigzagRep_map]
    change fullBar.map ((Paths.of _).map e) ≫ (hv_iso c).hom = (hv_iso b).hom
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    have hc_in : (⟨0⟩ : TauCeti.OrientedPathQuiver N F.dir) ≤ c ∧ c ≤ ⟨Fin.last N⟩ :=
      ⟨Nat.zero_le _, Fin.le_last _⟩
    have hcoord :=
      TauCeti.OrientedPathQuiver.intervalRepCoord_map_toPath 𝔽 F.dir ⟨0⟩ ⟨Fin.last N⟩ e x
    dsimp only [hv_iso]
    exact hcoord.trans (ite_eq_left hc_in)
  have hV₀_iso : V₀ ≅ ⨁ fun _ : Fin m ↦ ModuleCat.of 𝔽 𝔽 := by
    have hfin : Module.finrank 𝔽 (Fin m → 𝔽) = m := Module.finrank_fin_fun 𝔽
    have heq1 : V₀ ≅ ModuleCat.of 𝔽 (Fin m → 𝔽) :=
      (LinearEquiv.ofFinrankEq V₀ (Fin m → 𝔽) hfin.symm).toModuleIso
    refine heq1 ≪≫ ?_
    refine
      { hom := biproduct.lift fun i ↦ ModuleCat.ofHom (LinearMap.proj i)
        inv := biproduct.desc fun i ↦ ModuleCat.ofHom (LinearMap.single 𝔽 (fun _ ↦ 𝔽) i)
        hom_inv_id := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; ext j
          simp [biproduct.lift_desc]
        inv_hom_id := by
          apply biproduct.hom_ext; intro j
          apply biproduct.hom_ext'; intro k
          rw [← Category.assoc, ← Category.assoc, biproduct.ι_desc, Category.assoc,
            biproduct.lift_π, Category.id_comp, biproduct.ι_π]
          split_ifs with hjk
          · subst hjk
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro c
            simp
          · apply ModuleCat.hom_ext; apply LinearMap.ext; intro c
            simp [Pi.single_eq_of_ne (Ne.symm hjk)] }
  let B₀ : ModuleCat.{v, v} 𝔽 := ⨁ fun _ : Fin m ↦ ModuleCat.of 𝔽 𝔽
  let G : Fin m → TauCeti.QuiverRep.{v, 0, 0, v} 𝔽 (TauCeti.OrientedPathQuiver N F.dir) :=
    fun _ ↦ constantZigzagRep F.dir (ModuleCat.of 𝔽 𝔽)
  have hconst_iso_B₀ : constantZigzagRep F.dir V₀ ≅ constantZigzagRep F.dir B₀ :=
    natIsoOfOrientedPath (fun _ ↦ hV₀_iso) fun {b c} e ↦ by
      change (constantZigzagRep F.dir V₀).map ((Paths.of _).map e) ≫ hV₀_iso.hom =
        hV₀_iso.hom ≫ (constantZigzagRep F.dir B₀).map ((Paths.of _).map e)
      rw [constantZigzagRep_map, constantZigzagRep_map]
      change 𝟙 V₀ ≫ hV₀_iso.hom = hV₀_iso.hom ≫ 𝟙 B₀
      rw [Category.id_comp, Category.comp_id]
  let πNat : ∀ i : Fin m, constantZigzagRep F.dir B₀ ⟶ G i := fun i ↦
    { app := fun _ ↦ biproduct.π (fun _ : Fin m ↦ ModuleCat.of 𝔽 𝔽) i
      naturality := fun {X Y} p ↦ by
        refine Paths.induction
          (P := fun {a b} f ↦
            (constantZigzagRep F.dir B₀).map f ≫
              biproduct.π (fun _ : Fin m ↦ ModuleCat.of 𝔽 𝔽) i =
            biproduct.π (fun _ : Fin m ↦ ModuleCat.of 𝔽 𝔽) i ≫ (G i).map f)
          (fun {v} ↦ by
            change 𝟙 _ ≫ biproduct.π (fun _ : Fin m ↦ ModuleCat.of 𝔽 𝔽) i =
              biproduct.π (fun _ : Fin m ↦ ModuleCat.of 𝔽 𝔽) i ≫ 𝟙 _
            simp)
          (fun {u v w} q e ih ↦ ?_) p
        change (constantZigzagRep F.dir B₀).map (q ≫ (Paths.of _).map e) ≫
            biproduct.π (fun _ : Fin m ↦ ModuleCat.of 𝔽 𝔽) i =
          biproduct.π (fun _ : Fin m ↦ ModuleCat.of 𝔽 𝔽) i ≫
            (G i).map (q ≫ (Paths.of _).map e)
        rw [Functor.map_comp, Functor.map_comp, constantZigzagRep_map, constantZigzagRep_map]
        exact ih }
  let ιNat : ∀ i : Fin m, G i ⟶ constantZigzagRep F.dir B₀ := fun i ↦
    { app := fun _ ↦ biproduct.ι (fun _ : Fin m ↦ ModuleCat.of 𝔽 𝔽) i
      naturality := fun {X Y} p ↦ by
        refine Paths.induction
          (P := fun {a b} f ↦
            (G i).map f ≫ biproduct.ι (fun _ : Fin m ↦ ModuleCat.of 𝔽 𝔽) i =
            biproduct.ι (fun _ : Fin m ↦ ModuleCat.of 𝔽 𝔽) i ≫
              (constantZigzagRep F.dir B₀).map f)
          (fun {v} ↦ by
            change 𝟙 _ ≫ biproduct.ι (fun _ : Fin m ↦ ModuleCat.of 𝔽 𝔽) i =
              biproduct.ι (fun _ : Fin m ↦ ModuleCat.of 𝔽 𝔽) i ≫ 𝟙 _
            simp)
          (fun {u v w} q e ih ↦ ?_) p
        change (G i).map (q ≫ (Paths.of _).map e) ≫
            biproduct.ι (fun _ : Fin m ↦ ModuleCat.of 𝔽 𝔽) i =
          biproduct.ι (fun _ : Fin m ↦ ModuleCat.of 𝔽 𝔽) i ≫
            (constantZigzagRep F.dir B₀).map (q ≫ (Paths.of _).map e)
        rw [Functor.map_comp, Functor.map_comp, constantZigzagRep_map, constantZigzagRep_map]
        exact ih }
  have h_ιπ : ∀ i j : Fin m,
      ιNat i ≫ πNat j = if h : i = j then eqToHom (by subst h; rfl) else 0 := by
    intro i j
    apply NatTrans.ext; funext X
    have hcomp : (ιNat i ≫ πNat j).app X =
        biproduct.ι (fun _ : Fin m ↦ ModuleCat.of 𝔽 𝔽) i ≫
          biproduct.π (fun _ : Fin m ↦ ModuleCat.of 𝔽 𝔽) j := rfl
    rw [hcomp, biproduct.ι_π]
    split_ifs with h
    · subst h; rfl
    · rfl
  have hB₀_biprod : constantZigzagRep F.dir B₀ ≅ ⨁ G :=
    { hom := biproduct.lift πNat
      inv := biproduct.desc ιNat
      hom_inv_id := by
        apply NatTrans.ext; funext X
        apply biproduct.hom_ext'; intro i
        have hi_lift : ιNat i ≫ biproduct.lift πNat = biproduct.ι G i := by
          apply biproduct.hom_ext; intro j
          rw [Category.assoc, biproduct.lift_π, h_ιπ, biproduct.ι_π]
        have hcomp : (ιNat i ≫ biproduct.lift πNat ≫ biproduct.desc ιNat).app X =
            (ιNat i).app X := by
          rw [← Category.assoc, hi_lift, biproduct.ι_desc]
        exact hcomp
      inv_hom_id := by
        apply biproduct.hom_ext; intro j
        apply biproduct.hom_ext'; intro i
        rw [← Category.assoc, ← Category.assoc, biproduct.ι_desc, Category.assoc,
          biproduct.lift_π, Category.id_comp, biproduct.ι_π, h_ιπ] }
  have hconst_biprod : constantZigzagRep F.dir V₀ ≅ ⨁ G := hconst_iso_B₀ ≪≫ hB₀_biprod
  obtain ⟨e_decomp⟩ := hdecomp
  obtain ⟨eM⟩ := hM_const
  obtain ⟨eF⟩ := hfull_const
  have e_canon : M ≅ ⨁ fun _ : Fin m ↦ fullBar :=
    eM ≪≫ hconst_biprod ≪≫ biproduct.mapIso fun _ ↦ eF.symm
  have hM_fin : TauCeti.IsFinDim 𝔽 (TauCeti.OrientedPathQuiver N F.dir) M := by
    rw [TauCeti.isFinDim_iff]
    intro v
    exact finiteDimensional_relativeHomology K 𝔽 (F.closed_A v.val) (F.closed_B v.val) k
  obtain ⟨σ, hσ⟩ := TauCeti.QuiverRep.exists_equiv_iso_of_iso_biproduct hM_fin e_decomp e_canon
    (fun j ↦ TauCeti.OrientedPathQuiver.indecomposable_intervalRep (hab j))
    (fun _ ↦ TauCeti.OrientedPathQuiver.indecomposable_intervalRep
      (show (⟨0⟩ : TauCeti.OrientedPathQuiver N F.dir) ≤ ⟨Fin.last N⟩ from Fin.zero_le _))
  refine ⟨?_, fun j ↦ ?_⟩
  · have hcard := Fintype.card_congr σ
    exact (Fintype.card_fin r).symm.trans (hcard.trans (Fintype.card_fin m))
  · exact (TauCeti.OrientedPathQuiver.nonempty_intervalRep_iso_iff (hab j)
      (show (⟨0⟩ : TauCeti.OrientedPathQuiver N F.dir) ≤ ⟨Fin.last N⟩ from Fin.zero_le _)).mp
      (hσ j)

/-- **Theorem 25 (`\label{thm:continuation-barcode}`, connecting index-pair sequence barcode)**:
for every $k \ge 0$, any interval decomposition of the $k$-dimensional zigzag persistence module
associated with a connecting sequence of index pairs $\{(P_i, E_i)\}_{i=0}^n$ on a finite
simplicial complex $K$ consists of $\dim_{\mathbb{F}} H_k(P_0, E_0; \mathbb{F})$ full-length
intervals $[0, 6n]$. -/
theorem continuationZigzagFiltration_barcode_unique {ι : Type v} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} [Finite ι]
    {n : ℕ} {𝒱 : Fin (n + 2) → MultivectorField K}
    {S : Fin (n + 2) → Set (Finset ι)} {P E : Fin (n + 1) → Set (Finset ι)}
    (hseq : IsConnectingIndexPairSeq K 𝔽 (n + 1) 𝒱 S P E) (k : ℕ)
    {r : ℕ} {a b : Fin r →
      TauCeti.OrientedPathQuiver (6 * n) (continuationZigzagFiltration K 𝔽 hseq).dir}
    (hab : ∀ j : Fin r, a j ≤ b j)
    (hdecomp : Nonempty (((continuationZigzagFiltration K 𝔽 hseq).persistenceModule K 𝔽 k :
      TauCeti.QuiverRep.{v, 0, 0, v} 𝔽
        (TauCeti.OrientedPathQuiver (6 * n) (continuationZigzagFiltration K 𝔽 hseq).dir)) ≅
      ⨁ fun j : Fin r ↦
        TauCeti.OrientedPathQuiver.intervalRep 𝔽
          (continuationZigzagFiltration K 𝔽 hseq).dir (a j) (b j))) :
    r = Module.finrank 𝔽 (RelativeHomology K (P 0) (E 0) 𝔽
      (hseq.2 0).1.closed_P (hseq.2 0).1.closed_E k) ∧
      ∀ j : Fin r, a j = ⟨0⟩ ∧ b j = ⟨Fin.last (6 * n)⟩ := by
  let F := continuationZigzagFiltration K 𝔽 hseq
  have hres := continuation_barcode_unique
    (continuationZigzagFiltration_allStepsIsIso hseq k) hab hdecomp
  refine ⟨?_, hres.2⟩
  have hA0 : F.A 0 = P 0 := (continuationZigzagFiltrationWithEndpoints K 𝔽 hseq).2.1
  have hB0 : F.B 0 = E 0 := (continuationZigzagFiltrationWithEndpoints K 𝔽 hseq).2.2.1
  have hrel_eq :
      ModuleCat.of 𝔽 (RelativeHomology K (F.A 0) (F.B 0) 𝔽 (F.closed_A 0) (F.closed_B 0) k) ≅
      ModuleCat.of 𝔽 (RelativeHomology K (P 0) (E 0) 𝔽
        (hseq.2 0).1.closed_P (hseq.2 0).1.closed_E k) :=
    eqToIso (by congr 7)
  exact hres.1.trans (LinearEquiv.finrank_eq hrel_eq.toLinearEquiv)

end BarcodeUnique

/-! ### 2. Tracking beyond continuation and Step 2(g) strategy (Sections 5.3–5.4) -/

section BeyondContinuation

universe u v

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι) (𝔽 : Type v) [Field 𝔽]

/-- Two isolated invariant sets $S$ under $\mathcal{V}$ and $S'$ under $\mathcal{V}'$ are
*adjacent* (Section 5.3) if $B := \mathrm{cl}(S) \cup \mathrm{cl}(S')$ is an isolating set for both
$S$ under $\mathcal{V}$ and $S'$ under $\mathcal{V}'$. -/
def AreAdjacent (𝒱 𝒱' : MultivectorField K) (S S' : Set (Finset ι)) : Prop :=
  IsIsolatingSet K 𝔽 𝒱 S (closure K S ∪ closure K S') ∧
    IsIsolatingSet K 𝔽 𝒱' S' (closure K S ∪ closure K S')

/-- **Equation (`\ref{eqn:general-cont-filtration}`)**: the 4-step zigzag filtration
$(\mathrm{cl}(S), \mathrm{mo}(S)) \subseteq (\mathrm{pf}_{\mathcal{V}}(\mathrm{cl}(S), B),
\mathrm{pf}_{\mathcal{V}}(\mathrm{mo}(S), B)) \supseteq (\mathrm{pf}_{\mathcal{V}}(\mathrm{cl}(S),
B) \cap \mathrm{pf}_{\mathcal{V}'}(\mathrm{cl}(S'), B), \mathrm{pf}_{\mathcal{V}}(\mathrm{mo}(S), B)
\cap \mathrm{pf}_{\mathcal{V}'}(\mathrm{mo}(S'), B)) \subseteq (\mathrm{pf}_{\mathcal{V}'}(
\mathrm{cl}(S'), B), \mathrm{pf}_{\mathcal{V}'}(\mathrm{mo}(S'), B)) \supseteq (\mathrm{cl}(S'),
\mathrm{mo}(S'))$ across $B = \mathrm{cl}(S) \cup \mathrm{cl}(S')$. -/
def generalContinuationZigzagFiltration
    {𝒱 𝒱' : MultivectorField K} {S S' : Set (Finset ι)}
    (hS : IsIsolatedInvariantSet K 𝔽 𝒱 S) (hS' : IsIsolatedInvariantSet K 𝔽 𝒱' S')
    (hadj : AreAdjacent K 𝔽 𝒱 𝒱' S S') :
    ZigzagFiltration K 4 :=
  let B := closure K S ∪ closure K S'
  { A := ![closure K S,
           pushForward K 𝒱 (closure K S) B,
           pushForward K 𝒱 (closure K S) B ∩ pushForward K 𝒱' (closure K S') B,
           pushForward K 𝒱' (closure K S') B,
           closure K S']
    B := ![mouth K S,
           pushForward K 𝒱 (mouth K S) B,
           pushForward K 𝒱 (mouth K S) B ∩ pushForward K 𝒱' (mouth K S') B,
           pushForward K 𝒱' (mouth K S') B,
           mouth K S']
    dir := ![true, false, true, false]
    closed_A := fun i ↦ by
      fin_cases i
      · exact isClosedSet_closure K S
      · exact isClosedSet_pushForward K 𝒱 (closure K S) hadj.1.2.1
      · exact (isClosedSet_pushForward K 𝒱 (closure K S) hadj.1.2.1).inter
          (isClosedSet_pushForward K 𝒱' (closure K S') hadj.2.2.1)
      · exact isClosedSet_pushForward K 𝒱' (closure K S') hadj.2.2.1
      · exact isClosedSet_closure K S'
    closed_B := fun i ↦ by
      fin_cases i
      · exact (isIndexPair_closure_mouth K 𝔽 hS).closed_E
      · exact isClosedSet_pushForward K 𝒱 (mouth K S) hadj.1.2.1
      · exact (isClosedSet_pushForward K 𝒱 (mouth K S) hadj.1.2.1).inter
          (isClosedSet_pushForward K 𝒱' (mouth K S') hadj.2.2.1)
      · exact isClosedSet_pushForward K 𝒱' (mouth K S') hadj.2.2.1
      · exact (isIndexPair_closure_mouth K 𝔽 hS').closed_E
    subset := fun i ↦ by
      fin_cases i
      · exact mouth_subset_closure K S
      · exact pushForward_mono K 𝒱 (mouth_subset_closure K S) B
      · exact Set.inter_subset_inter
          (pushForward_mono K 𝒱 (mouth_subset_closure K S) B)
          (pushForward_mono K 𝒱' (mouth_subset_closure K S') B)
      · exact pushForward_mono K 𝒱' (mouth_subset_closure K S') B
      · exact mouth_subset_closure K S'
    step_rel := fun i ↦ by
      fin_cases i
      · exact ⟨subset_pushForward K 𝒱 Set.subset_union_left,
               subset_pushForward K 𝒱 ((mouth_subset_closure K S).trans Set.subset_union_left)⟩
      · exact ⟨Set.inter_subset_left, Set.inter_subset_left⟩
      · exact ⟨Set.inter_subset_right, Set.inter_subset_right⟩
      · exact ⟨subset_pushForward K 𝒱' Set.subset_union_right,
               subset_pushForward K 𝒱' ((mouth_subset_closure K S').trans Set.subset_union_right)⟩ }

/-- The middle pair of `generalContinuationZigzagFiltration` is an index pair in
$B = \mathrm{cl}(S) \cup \mathrm{cl}(S')$ under $\mathcal{V} \overline{\cap} \mathcal{V}'$. -/
theorem generalContinuationZigzagFiltration_middle_isIndexPairIn
    {𝒱 𝒱' : MultivectorField K} {S S' : Set (Finset ι)}
    (hS : IsIsolatedInvariantSet K 𝔽 𝒱 S) (hS' : IsIsolatedInvariantSet K 𝔽 𝒱' S')
    (hadj : AreAdjacent K 𝔽 𝒱 𝒱' S S') :
    let F := generalContinuationZigzagFiltration K 𝔽 hS hS' hadj
    IsIndexPairIn K 𝔽 (interMultivectorField K 𝒱 𝒱')
      (invPart K 𝔽 (interMultivectorField K 𝒱 𝒱') (F.A 2 \ F.B 2))
      (closure K S ∪ closure K S') (F.A 2) (F.B 2) :=
  (isIndexPairIn_pushForward K 𝔽 hS hadj.1).inter K 𝔽
    (isIndexPairIn_pushForward K 𝔽 hS' hadj.2)

/-- **Proposition 26 (`\label{prop:persistence-minimality}`, Section 5.3)**: if $S'$ is obtained
from $S$ via Step 2(f) of the Tracking Protocol, then for every isolated invariant set $S''$
under $\mathcal{V}'$ containing $S$, we have $S' \subseteq S''$. -/
theorem persistenceStep_minimal
    {𝒱 𝒱' : MultivectorField K} {S S' S'' : Set (Finset ι)}
    (hstep : trackingProtocolStep K 𝔽 𝒱 𝒱' S = .persistence S')
    (hS'' : IsIsolatedInvariantSet K 𝔽 𝒱' S'') (hSS'' : S ⊆ S'') :
    S' ⊆ S'' := by
  let V := mergedMultivector K 𝒱 𝒱'
  rw [trackingProtocolStep_eq_persistence_iff] at hstep
  obtain ⟨_, _, hnot_disj, _, _, _, rfl⟩ := hstep
  obtain ⟨hconvS'', hcompS''⟩ :=
    (hS''.isInvariantSet.isIsolatedInvariantSet_iff_isConvex_and_isVCompatible K 𝔽).mp hS''
  have hSV_sub : S ∪ V ⊆ S'' := by
    refine Set.union_subset hSS'' ?_
    obtain ⟨τ, hτV, hτS⟩ := Set.not_disjoint_iff_nonempty_inter.mp hnot_disj
    by_cases hV_parts : V ∈ 𝒱'.parts
    · rw [← multivectorOf_eq_of_mem 𝒱' hV_parts hτV]
      exact hcompS''.2 (hSS'' hτS)
    · have hnot_ne : ¬ (𝒱'.parts \ 𝒱.parts).Nonempty :=
        fun hne ↦ hV_parts (mergedMultivector_mem_of_nonempty K hne).1
      have hV_emp : V = ∅ := mergedMultivector_of_not_nonempty K hnot_ne
      rw [hV_emp]
      exact Set.empty_subset _
  have hA_sub : convexVCompatibleHull K 𝒱' (S ∪ V) ⊆ S'' :=
    convexVCompatibleHull_minimal K hSV_sub hconvS'' hcompS''
  rw [← hS''.isInvariantSet.2]
  exact invPart_mono K 𝔽 𝒱' hA_sub

/-- **Section 5.4 (Naive intersection zigzag filtration for Step 2(g))**: the 2-step zigzag
filtration $(\mathrm{cl}(S), \mathrm{mo}(S)) \supseteq (\mathrm{cl}(S) \cap \mathrm{cl}(S'),
\mathrm{mo}(S) \cap \mathrm{mo}(S')) \subseteq (\mathrm{cl}(S'), \mathrm{mo}(S'))$. -/
def naiveIntersectionZigzagFiltration
    {𝒱 𝒱' : MultivectorField K} {S S' : Set (Finset ι)}
    (hS : IsIsolatedInvariantSet K 𝔽 𝒱 S) (hS' : IsIsolatedInvariantSet K 𝔽 𝒱' S') :
    ZigzagFiltration K 2 where
  A := ![closure K S, closure K S ∩ closure K S', closure K S']
  B := ![mouth K S, mouth K S ∩ mouth K S', mouth K S']
  dir := ![false, true]
  closed_A i := by
    fin_cases i
    · exact isClosedSet_closure K S
    · exact (isClosedSet_closure K S).inter (isClosedSet_closure K S')
    · exact isClosedSet_closure K S'
  closed_B i := by
    fin_cases i
    · exact (isIndexPair_closure_mouth K 𝔽 hS).closed_E
    · exact (isIndexPair_closure_mouth K 𝔽 hS).closed_E.inter
        (isIndexPair_closure_mouth K 𝔽 hS').closed_E
    · exact (isIndexPair_closure_mouth K 𝔽 hS').closed_E
  subset i := by
    fin_cases i
    · exact mouth_subset_closure K S
    · exact Set.inter_subset_inter (mouth_subset_closure K S) (mouth_subset_closure K S')
    · exact mouth_subset_closure K S'
  step_rel i := by
    fin_cases i
    · exact ⟨Set.inter_subset_left, Set.inter_subset_left⟩
    · exact ⟨Set.inter_subset_right, Set.inter_subset_right⟩

end BeyondContinuation

end Papers.arxiv_2203_05727
