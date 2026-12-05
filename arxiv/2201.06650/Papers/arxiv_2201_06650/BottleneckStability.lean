module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Burak Gulen, Alexander McCleary,
   "Galois Connections in Persistent Homology", arXiv:2201.06650,
   https://arxiv.org/abs/2201.06650. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_06650.InducedMorphisms
public import Papers.arxiv_2201_06650.Matchings

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort

/-!
# Bottleneck Stability Theorem (Theorem 7.1)

This module formalizes Section 7 (, `main.tex:1235–1315`) of
Gülen and McCleary, *Galois Connections in Persistent Homology* (`arXiv:2201.06650`), under
standard Lean axioms:

- **Segment matchings**: `segmentMatching` and `bottleneckDist_segment_le` constructing a
  nonnegative matching $[\partial m_{c_0}] \leftarrow [\partial m_t] \rightarrow [\partial m_{c_1}]$
  across any critical-free subinterval $[c_0, c_1] \subseteq [0, 1]$ with cost at most
  $\|\Gamma\| \cdot (c_1 - c_0)$, using Proposition 5.9 (`positivity_linearOrder`) on the
  finite linear order $S_t$ and Proposition 7.2 (`interpSliceToModuleMorphism`).
- **Critical-point partition**: `bottleneckDist_le_of_finite_interleaving` and
  `bottleneckDist_le_of_interleaving` chaining segment matchings across the sorted finite set
  of sharp critical points $0 = c_0 < c_1 < \dots < c_m = 1$ via the shared-poset triangle
  inequality (`bottleneckDist_range_chain_le`).
- **Theorem 7.1**: `bottleneck_stability`,
  `bottleneck_stability_freePresentation`, and `bottleneck_stability_classical`, together with
  the unconditional non-degenerate witness `bottleneck_stability_nonvacuity`.
-/

public section

namespace Papers.arxiv_2201_06650

open CategoryTheory CategoryTheory.Limits
open scoped ENNReal NNReal

universe u

/-! ### 1. Segment Matchings Across Critical-Free Intervals -/

section SegmentMatchings

private theorem exists_nonneg_rep_of_linearOrder {K : Type u} [Field K]
    {P : Type} [LinearOrder P] (M : P ⥤ FGModuleCat.{u} K) (hM : IsConstructibleFunctor M) :
    ∃ w : PersistenceDiagram P,
      Quotient.mk (diagEquivSetoid P) w =
        Quotient.mk (diagEquivSetoid P) (moebiusInv (kernelFun M)) ∧
      ∀ I : ProdInterval P, 0 ≤ w I := by
  let Mod : PersistenceModule.{u, 0} K :=
    { Poset := P, instPartialOrder := inferInstance, functor := M, constructible := hM }
  obtain ⟨φ⟩ := exists_freePresentation Mod
  refine ⟨moebiusInv (birthDeathFun φ), ?_,
    fun I ↦ positivity_linearOrder hM φ I⟩
  exact (diagramClass_mk_eq_iff _ _).mpr (diagEquiv_birthDeath_kernel Mod φ)

private theorem diagramClass_eq_of_natIso {K : Type u} [Field K]
    {F G : ℝ≥0∞ ⥤ FGModuleCat.{u} K} (e : F ≅ G) :
    (Quotient.mk (diagEquivSetoid ℝ≥0∞) (moebiusInv (kernelFun F)) : DiagramClass ℝ≥0∞) =
      Quotient.mk (diagEquivSetoid ℝ≥0∞) (moebiusInv (kernelFun G)) := by
  have heq : kernelFun F = kernelFun G := funext fun I ↦ kernelFun_eq_of_natIso e I
  rw [heq]

/-- Nonnegative matching between the $[0, \infty]$-indexed persistence diagrams at $c_0$ and
$c_1$ induced by the midpoint slice $K_t$ ($t = (c_0 + c_1)/2$) when $(c_0, c_1)$ contains no
collision-critical points (`main.tex:1286–1304`). -/
noncomputable def segmentMatching {K : Type u} [Field K]
    {F₀ F₁ : ℝ≥0∞ ⥤ FGModuleCat.{u} K}
    {hF₀ : IsConstructibleFunctor F₀} {hF₁ : IsConstructibleFunctor F₁}
    (Γ : Interleaving (⟨ℝ≥0∞, F₀, hF₀⟩ : PersistenceModule.{u, 0} K) ⟨ℝ≥0∞, F₁, hF₁⟩)
    [Finite Γ.apex.Poset]
    {c₀ c₁ : ℝ} (hc₀0 : 0 ≤ c₀) (hc₁1 : c₁ ≤ 1) (hc01 : c₀ < c₁)
    (hno : ∀ s : ℝ, c₀ < s → s < c₁ →
      ¬ IsCollisionCriticalPoint Γ.leftHom.leftAdj Γ.rightHom.leftAdj s) :
    Matching
      (diagramFunctor.obj
        (interpModule Γ Γ.leftHom.gc.monotone_l Γ.rightHom.gc.monotone_l c₀)).diagClass
      (diagramFunctor.obj
        (interpModule Γ Γ.leftHom.gc.monotone_l Γ.rightHom.gc.monotone_l c₁)).diagClass := by
  classical
  let t : ℝ := (c₀ + c₁) / 2
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : t ≤ 1 := by dsimp only [t]; linarith
  have hc₀1' : c₀ ≤ 1 := hc01.le.trans hc₁1
  have hc₁0' : 0 ≤ c₁ := hc₀0.trans hc01.le
  have hct0 : c₀ < t := by dsimp only [t]; linarith
  have htc1 : t < c₁ := by dsimp only [t]; linarith
  have hnt : ¬ IsCollisionCriticalPoint Γ.leftHom.leftAdj Γ.rightHom.leftAdj t :=
    hno t hct0 htc1
  have hbet0 : ∀ s : ℝ, min t c₀ < s → s < max t c₀ →
      ¬ IsCollisionCriticalPoint Γ.leftHom.leftAdj Γ.rightHom.leftAdj s := by
    intro s hs1 hs2
    rw [min_eq_right hct0.le] at hs1
    rw [max_eq_left hct0.le] at hs2
    exact hno s hs1 (hs2.trans htc1)
  have hbet1 : ∀ s : ℝ, min t c₁ < s → s < max t c₁ →
      ¬ IsCollisionCriticalPoint Γ.leftHom.leftAdj Γ.rightHom.leftAdj s := by
    intro s hs1 hs2
    rw [min_eq_left htc1.le] at hs1
    rw [max_eq_right htc1.le] at hs2
    exact hno s (hct0.trans hs1) hs2
  let Kt := interpSliceModule Γ Γ.leftHom.gc.monotone_l Γ.rightHom.gc.monotone_l t
  let φt : FreePresentation Kt.functor :=
    Classical.choice (exists_freePresentation Kt)
  let wt : PersistenceDiagram Kt.Poset := moebiusInv (birthDeathFun φt)
  have hwt_class : Quotient.mk (diagEquivSetoid Kt.Poset) wt =
      (diagramFunctor.obj Kt).diagClass :=
    (diagramFunctor_obj_diagClass_eq_of_freePresentation Kt φt).symm
  have hwt_nn : ∀ I : ProdInterval (InterpSlice Γ.apex.Poset Γ.leftHom.leftAdj
      Γ.rightHom.leftAdj t), 0 ≤ wt I :=
    fun I ↦ positivity_linearOrder Kt.constructible φt I
  let αL := interpSliceToModuleMorphism Γ ht0 ht1 hc₀0 hc₀1' hnt hbet0
  let αR := interpSliceToModuleMorphism Γ ht0 ht1 hc₁0' hc₁1 hnt hbet1
  exact Matching.ofDiagHomSpan (diagramFunctor.map αL) (diagramFunctor.map αR) hwt_class hwt_nn

/-- Segment bottleneck distance bound $d_B([\partial m_{c_0}], [\partial m_{c_1}]) \le
\|\Gamma\| \cdot (c_1 - c_0)$ across any critical-free subinterval $[c_0, c_1] \subseteq [0, 1]$
(`main.tex:1304–1310`). -/
theorem bottleneckDist_segment_le {K : Type u} [Field K]
    {F₀ F₁ : ℝ≥0∞ ⥤ FGModuleCat.{u} K}
    {hF₀ : IsConstructibleFunctor F₀} {hF₁ : IsConstructibleFunctor F₁}
    (Γ : Interleaving (⟨ℝ≥0∞, F₀, hF₀⟩ : PersistenceModule.{u, 0} K) ⟨ℝ≥0∞, F₁, hF₁⟩)
    [Finite Γ.apex.Poset]
    (htop : ∀ r : Γ.apex.Poset, Γ.leftHom.leftAdj r = ⊤ ↔ Γ.rightHom.leftAdj r = ⊤)
    {c₀ c₁ : ℝ} (hc₀0 : 0 ≤ c₀) (hc₁1 : c₁ ≤ 1) (hc01 : c₀ < c₁)
    (hno : ∀ s : ℝ, c₀ < s → s < c₁ →
      ¬ IsCollisionCriticalPoint Γ.leftHom.leftAdj Γ.rightHom.leftAdj s) :
    bottleneckDist
      (diagramFunctor.obj
        (interpModule Γ Γ.leftHom.gc.monotone_l Γ.rightHom.gc.monotone_l c₀)).diagClass
      (diagramFunctor.obj
        (interpModule Γ Γ.leftHom.gc.monotone_l Γ.rightHom.gc.monotone_l c₁)).diagClass
      (_root_.id : ℝ≥0∞ → ℝ≥0∞) _root_.id ≤
      interleavingCost (X := ℝ≥0∞) _root_.id _root_.id Γ * ENNReal.ofReal (c₁ - c₀) := by
  classical
  let t : ℝ := (c₀ + c₁) / 2
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : t ≤ 1 := by dsimp only [t]; linarith
  have hc₀1' : c₀ ≤ 1 := hc01.le.trans hc₁1
  have hc₁0' : 0 ≤ c₁ := hc₀0.trans hc01.le
  have hct0 : c₀ < t := by dsimp only [t]; linarith
  have htc1 : t < c₁ := by dsimp only [t]; linarith
  have hnt : ¬ IsCollisionCriticalPoint Γ.leftHom.leftAdj Γ.rightHom.leftAdj t :=
    hno t hct0 htc1
  have hbet0 : ∀ s : ℝ, min t c₀ < s → s < max t c₀ →
      ¬ IsCollisionCriticalPoint Γ.leftHom.leftAdj Γ.rightHom.leftAdj s := by
    intro s hs1 hs2
    rw [min_eq_right hct0.le] at hs1
    rw [max_eq_left hct0.le] at hs2
    exact hno s hs1 (hs2.trans htc1)
  have hbet1 : ∀ s : ℝ, min t c₁ < s → s < max t c₁ →
      ¬ IsCollisionCriticalPoint Γ.leftHom.leftAdj Γ.rightHom.leftAdj s := by
    intro s hs1 hs2
    rw [min_eq_left htc1.le] at hs1
    rw [max_eq_right htc1.le] at hs2
    exact hno s (hct0.trans hs1) hs2
  let Kt := interpSliceModule Γ Γ.leftHom.gc.monotone_l Γ.rightHom.gc.monotone_l t
  let φt : FreePresentation Kt.functor :=
    Classical.choice (exists_freePresentation Kt)
  let wt : PersistenceDiagram Kt.Poset := moebiusInv (birthDeathFun φt)
  have hwt_class : Quotient.mk (diagEquivSetoid Kt.Poset) wt =
      (diagramFunctor.obj Kt).diagClass :=
    (diagramFunctor_obj_diagClass_eq_of_freePresentation Kt φt).symm
  have hwt_nn : ∀ I : ProdInterval (InterpSlice Γ.apex.Poset Γ.leftHom.leftAdj
      Γ.rightHom.leftAdj t), 0 ≤ wt I :=
    fun I ↦ positivity_linearOrder Kt.constructible φt I
  let αL := interpSliceToModuleMorphism Γ ht0 ht1 hc₀0 hc₀1' hnt hbet0
  let αR := interpSliceToModuleMorphism Γ ht0 ht1 hc₁0' hc₁1 hnt hbet1
  let ν := Matching.ofDiagHomSpan (diagramFunctor.map αL) (diagramFunctor.map αR) hwt_class hwt_nn
  refine (bottleneckDist_le_of_matching ν).trans ?_
  refine matchingCost_le_sup_poset
    (P := (diagramFunctor.obj
      (interpModule Γ Γ.leftHom.gc.monotone_l Γ.rightHom.gc.monotone_l c₀)).Poset)
    (Q := (diagramFunctor.obj
      (interpModule Γ Γ.leftHom.gc.monotone_l Γ.rightHom.gc.monotone_l c₁)).Poset)
    (_root_.id : ℝ≥0∞ → ℝ≥0∞) (_root_.id : ℝ≥0∞ → ℝ≥0∞) ν _ fun x ↦ ?_
  have hL : (_root_.id (ν.leftMap x) : ℝ≥0∞) =
      (interpSliceMap Γ.leftHom.leftAdj Γ.rightHom.leftAdj t c₀ x).1 := by
    change (_root_.id ((diagramFunctor.map αL).toOrderHom x) : ℝ≥0∞) = _
    rw [diagramFunctor_map_toOrderHom]
    exact interpSliceToModuleMorphism_leftAdj Γ ht0 ht1 hc₀0 hc₀1' hnt hbet0 x
  have hR : (_root_.id (ν.rightMap x) : ℝ≥0∞) =
      (interpSliceMap Γ.leftHom.leftAdj Γ.rightHom.leftAdj t c₁ x).1 := by
    change (_root_.id ((diagramFunctor.map αR).toOrderHom x) : ℝ≥0∞) = _
    rw [diagramFunctor_map_toOrderHom]
    exact interpSliceToModuleMorphism_leftAdj Γ ht0 ht1 hc₁0' hc₁1 hnt hbet1 x
  rw [hL, hR]
  let A := Classical.choose x.2
  change edist (interpLeft Γ.leftHom.leftAdj Γ.rightHom.leftAdj c₀ A)
    (interpLeft Γ.leftHom.leftAdj Γ.rightHom.leftAdj c₁ A) ≤
    interleavingCost (X := ℝ≥0∞) _root_.id _root_.id Γ * ENNReal.ofReal (c₁ - c₀)
  have habs : |c₀ - c₁| = c₁ - c₀ := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hc01)]
  rw [← habs, interleavingCost_def]
  exact edist_interpLeft_le
    (fun r ↦ le_iSup (fun y ↦ edist (Γ.leftHom.leftAdj y) (Γ.rightHom.leftAdj y)) r)
    htop hc₀0 hc₀1' hc₁0' hc₁1 A

end SegmentMatchings

/-! ### 2. Critical-Point Partition and Theorem 7.1 (`thm:bottleneck stability`) -/

section BottleneckStabilityTheorem

/-- Bottleneck stability for any finite interleaving `Γ` (`main.tex:1286–1315`): partitioning
$[0, 1]$ by the finite set of sharp critical points $0 = c_0 < c_1 < \dots < c_m = 1$ and summing
segment bounds gives $d_B([\partial m_0], [\partial m_1]) \le \|\Gamma\|$. -/
theorem bottleneckDist_le_of_finite_interleaving {K : Type u} [Field K]
    {F₀ F₁ : ℝ≥0∞ ⥤ FGModuleCat.{u} K}
    {hF₀ : IsConstructibleFunctor F₀} {hF₁ : IsConstructibleFunctor F₁}
    (Γ : Interleaving (⟨ℝ≥0∞, F₀, hF₀⟩ : PersistenceModule.{u, 0} K) ⟨ℝ≥0∞, F₁, hF₁⟩)
    [Finite Γ.apex.Poset] :
    bottleneckDist
      (diagramFunctor.obj (⟨ℝ≥0∞, F₀, hF₀⟩ : PersistenceModule.{u, 0} K)).diagClass
      (diagramFunctor.obj (⟨ℝ≥0∞, F₁, hF₁⟩ : PersistenceModule.{u, 0} K)).diagClass
      (_root_.id : ℝ≥0∞ → ℝ≥0∞) _root_.id ≤
      interleavingCost (X := ℝ≥0∞) _root_.id _root_.id Γ := by
  classical
  by_cases htop_cost : interleavingCost (X := ℝ≥0∞) _root_.id _root_.id Γ = ⊤
  · rw [htop_cost]; exact le_top
  have hfin : interleavingCost (X := ℝ≥0∞) _root_.id _root_.id Γ < ⊤ :=
    lt_top_iff_ne_top.mpr htop_cost
  have htop := finite_interleaving_top_iff Γ hfin
  have hC_fin : ({t : ℝ | IsSharpCriticalPoint Γ.leftHom.leftAdj Γ.rightHom.leftAdj t}).Finite :=
    finite_sharpCriticalPoints htop
  let s : Finset ℝ := hC_fin.toFinset
  have h0_mem : (0 : ℝ) ∈ s := hC_fin.mem_toFinset.mpr (isSharpCriticalPoint_zero _ _)
  have h1_mem : (1 : ℝ) ∈ s := hC_fin.mem_toFinset.mpr (isSharpCriticalPoint_one _ _)
  have hs_Icc : ∀ x ∈ s, (0 : ℝ) ≤ x ∧ x ≤ 1 := fun x hx ↦ by
    have h := hC_fin.mem_toFinset.mp hx
    exact ⟨h.1, h.2.1⟩
  have hcard_gt : 1 < s.card := Finset.one_lt_card.mpr ⟨0, h0_mem, 1, h1_mem, zero_ne_one⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s.card ≠ 0)
  let c : Fin (m + 1) ↪o ℝ := s.orderEmbOfFin hm
  have hc_strict : StrictMono c := c.strictMono
  have hc_mem : ∀ i, c i ∈ s := fun i ↦ Finset.orderEmbOfFin_mem s hm i
  have hc_range : Set.range c = (s : Set ℝ) := Finset.range_orderEmbOfFin s hm
  have hc_zero : c 0 = 0 := by
    have hmem0 : (0 : ℝ) ∈ Set.range c := hc_range ▸ h0_mem
    obtain ⟨i₀, hi₀⟩ := hmem0
    have hle1 : c 0 ≤ c i₀ := hc_strict.monotone (Fin.zero_le i₀)
    have hle2 : (0 : ℝ) ≤ c 0 := (hs_Icc _ (hc_mem 0)).1
    linarith
  have hc_last : c ⟨m, Nat.lt_succ_self m⟩ = 1 := by
    have hmem1 : (1 : ℝ) ∈ Set.range c := hc_range ▸ h1_mem
    obtain ⟨i₁, hi₁⟩ := hmem1
    have hle1 : c i₁ ≤ c ⟨m, Nat.lt_succ_self m⟩ :=
      hc_strict.monotone (Fin.le_last i₁)
    have hle2 : c ⟨m, Nat.lt_succ_self m⟩ ≤ 1 := (hs_Icc _ (hc_mem _)).2
    linarith
  let cNat : ℕ → ℝ := fun k ↦ if hk : k ≤ m then c ⟨k, Nat.lt_succ_of_le hk⟩ else 1
  have hcNat_le : ∀ k (hk : k ≤ m), cNat k = c ⟨k, Nat.lt_succ_of_le hk⟩ := fun k hk ↦
    dite_eq_left_of_eq_true (eq_true hk)
  have hcNat_zero : cNat 0 = 0 := by rw [hcNat_le 0 (Nat.zero_le m)]; exact hc_zero
  have hcNat_m : cNat m = 1 := by rw [hcNat_le m le_rfl]; exact hc_last
  let D : ℕ → DiagramClass ℝ≥0∞ := fun k ↦
    (diagramFunctor.obj
      (interpModule Γ Γ.leftHom.gc.monotone_l Γ.rightHom.gc.monotone_l (cNat k))).diagClass
  have hD0_nonneg : ∃ w : PersistenceDiagram ℝ≥0∞,
      Quotient.mk (diagEquivSetoid ℝ≥0∞) w = D 0 ∧ ∀ I : ProdInterval ℝ≥0∞, 0 ≤ w I := by
    dsimp only [D]
    rw [diagramFunctor_obj_diagClass]
    exact exists_nonneg_rep_of_linearOrder
      (interpFunctor Γ Γ.leftHom.gc.monotone_l Γ.rightHom.gc.monotone_l (cNat 0))
      (interpFunctor_constructible Γ _ _ _)
  have hchain : bottleneckDist (D 0) (D m) (_root_.id : ℝ≥0∞ → ℝ≥0∞) _root_.id ≤
      ∑ i ∈ Finset.range m, bottleneckDist (D i) (D (i + 1)) (_root_.id : ℝ≥0∞ → ℝ≥0∞) _root_.id :=
    bottleneckDist_range_chain_le (_root_.id : ℝ≥0∞ → ℝ≥0∞) D m hD0_nonneg
  have hseg : ∀ i ∈ Finset.range m,
      bottleneckDist (D i) (D (i + 1)) (_root_.id : ℝ≥0∞ → ℝ≥0∞) _root_.id ≤
        interleavingCost (X := ℝ≥0∞) _root_.id _root_.id Γ *
          ENNReal.ofReal (cNat (i + 1) - cNat i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hi0 : i ≤ m := hi.le
    have hi1 : i + 1 ≤ m := hi
    dsimp only [D]
    rw [hcNat_le i hi0, hcNat_le (i + 1) hi1]
    have hlt_c : c ⟨i, Nat.lt_succ_of_le hi0⟩ < c ⟨i + 1, Nat.lt_succ_of_le hi1⟩ :=
      hc_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
    have hno : ∀ u : ℝ,
        c ⟨i, Nat.lt_succ_of_le hi0⟩ < u → u < c ⟨i + 1, Nat.lt_succ_of_le hi1⟩ →
        ¬ IsCollisionCriticalPoint Γ.leftHom.leftAdj Γ.rightHom.leftAdj u := by
      intro u hu1 hu2 hcol
      have hu_mem : u ∈ Set.range c := hc_range ▸
        (hC_fin.mem_toFinset.mpr (isCollisionCriticalPoint_imp_sharp hcol))
      obtain ⟨j, rfl⟩ := hu_mem
      have hj1 : i < j.1 := Fin.mk_lt_mk.mp (hc_strict.lt_iff_lt.mp hu1)
      have hj2 : j.1 < i + 1 := Fin.mk_lt_mk.mp (hc_strict.lt_iff_lt.mp hu2)
      omega
    exact bottleneckDist_segment_le Γ htop
      (hs_Icc _ (hc_mem ⟨i, Nat.lt_succ_of_le hi0⟩)).1
      (hs_Icc _ (hc_mem ⟨i + 1, Nat.lt_succ_of_le hi1⟩)).2 hlt_c hno
  have hsum_le :
      (∑ i ∈ Finset.range m,
        bottleneckDist (D i) (D (i + 1)) (_root_.id : ℝ≥0∞ → ℝ≥0∞) _root_.id) ≤
      interleavingCost (X := ℝ≥0∞) _root_.id _root_.id Γ := by
    have hofReal_sum :
        (∑ i ∈ Finset.range m, ENNReal.ofReal (cNat (i + 1) - cNat i)) =
          ENNReal.ofReal (∑ i ∈ Finset.range m, (cNat (i + 1) - cNat i)) := by
      have hgen : ∀ k ≤ m,
          (∑ i ∈ Finset.range k, ENNReal.ofReal (cNat (i + 1) - cNat i)) =
            ENNReal.ofReal (∑ i ∈ Finset.range k, (cNat (i + 1) - cNat i)) := fun k hk ↦ by
        induction k with
        | zero => simp
        | succ n ih =>
          have hn : n ≤ m := Nat.le_of_succ_le hk
          have hnonneg_sum : 0 ≤ ∑ i ∈ Finset.range n, (cNat (i + 1) - cNat i) := by
            rw [Finset.sum_range_sub cNat n, hcNat_zero, sub_zero, hcNat_le n hn]
            exact (hs_Icc _ (hc_mem _)).1
          have hnonneg_step : 0 ≤ cNat (n + 1) - cNat n := by
            rw [hcNat_le n hn, hcNat_le (n + 1) hk]
            exact sub_nonneg.mpr (hc_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))).le
          rw [Finset.sum_range_succ, Finset.sum_range_succ, ih hn,
            ENNReal.ofReal_add hnonneg_sum hnonneg_step]
      exact hgen m le_rfl
    calc (∑ i ∈ Finset.range m,
          bottleneckDist (D i) (D (i + 1)) (_root_.id : ℝ≥0∞ → ℝ≥0∞) _root_.id)
        ≤ ∑ i ∈ Finset.range m,
            interleavingCost (X := ℝ≥0∞) _root_.id _root_.id Γ *
              ENNReal.ofReal (cNat (i + 1) - cNat i) := Finset.sum_le_sum hseg
      _ = interleavingCost (X := ℝ≥0∞) _root_.id _root_.id Γ *
            ∑ i ∈ Finset.range m, ENNReal.ofReal (cNat (i + 1) - cNat i) := by
          rw [← Finset.mul_sum]
      _ = interleavingCost (X := ℝ≥0∞) _root_.id _root_.id Γ *
            ENNReal.ofReal (∑ i ∈ Finset.range m, (cNat (i + 1) - cNat i)) := by
          rw [hofReal_sum]
      _ = interleavingCost (X := ℝ≥0∞) _root_.id _root_.id Γ := by
          rw [Finset.sum_range_sub cNat m, hcNat_m, hcNat_zero, sub_zero,
            ENNReal.ofReal_one, mul_one]
  have hD0 : D 0 =
      (diagramFunctor.obj (⟨ℝ≥0∞, F₀, hF₀⟩ : PersistenceModule.{u, 0} K)).diagClass := by
    dsimp only [D]
    rw [hcNat_zero, diagramFunctor_obj_diagClass, diagramFunctor_obj_diagClass]
    exact diagramClass_eq_of_natIso (interpFunctor_zero_iso Γ)
  have hDm : D m =
      (diagramFunctor.obj (⟨ℝ≥0∞, F₁, hF₁⟩ : PersistenceModule.{u, 0} K)).diagClass := by
    dsimp only [D]
    rw [hcNat_m, diagramFunctor_obj_diagClass, diagramFunctor_obj_diagClass]
    exact diagramClass_eq_of_natIso (interpFunctor_one_iso Γ)
  rw [← hD0, ← hDm]
  exact hchain.trans hsum_le

/-- Bottleneck stability for any (possibly infinite-poset) interleaving `Γ` via reduction to
a finite-poset interleaving (`exists_finite_interleaving`). -/
theorem bottleneckDist_le_of_interleaving {K : Type u} [Field K]
    {F₀ F₁ : ℝ≥0∞ ⥤ FGModuleCat.{u} K}
    {hF₀ : IsConstructibleFunctor F₀} {hF₁ : IsConstructibleFunctor F₁}
    (Γ : Interleaving (⟨ℝ≥0∞, F₀, hF₀⟩ : PersistenceModule.{u, 0} K) ⟨ℝ≥0∞, F₁, hF₁⟩) :
    bottleneckDist
      (diagramFunctor.obj (⟨ℝ≥0∞, F₀, hF₀⟩ : PersistenceModule.{u, 0} K)).diagClass
      (diagramFunctor.obj (⟨ℝ≥0∞, F₁, hF₁⟩ : PersistenceModule.{u, 0} K)).diagClass
      (_root_.id : ℝ≥0∞ → ℝ≥0∞) _root_.id ≤
      interleavingCost (X := ℝ≥0∞) _root_.id _root_.id Γ := by
  obtain ⟨Γ', _, hcost⟩ := exists_finite_interleaving (X := ℝ≥0∞) _root_.id _root_.id Γ
  exact (bottleneckDist_le_of_finite_interleaving Γ').trans hcost

/-- **Theorem 7.1 (Bottleneck Stability, ,
`main.tex:1241–1243`)**: for any constructible persistence modules
$M_0, M_1 : [0, \infty] \to \mathsf{Vec}_K$, $$d_B([\partial m_0], [\partial m_1]) \le
d_I(M_0, M_1).$$ -/
theorem bottleneck_stability {K : Type u} [Field K]
    (F₀ F₁ : ℝ≥0∞ ⥤ FGModuleCat.{u} K)
    (hF₀ : IsConstructibleFunctor F₀) (hF₁ : IsConstructibleFunctor F₁) :
    bottleneckDist
      (diagramFunctor.obj (⟨ℝ≥0∞, F₀, hF₀⟩ : PersistenceModule.{u, 0} K)).diagClass
      (diagramFunctor.obj (⟨ℝ≥0∞, F₁, hF₁⟩ : PersistenceModule.{u, 0} K)).diagClass
      (_root_.id : ℝ≥0∞ → ℝ≥0∞) _root_.id ≤
      interleavingDist (X := ℝ≥0∞)
        (⟨ℝ≥0∞, F₀, hF₀⟩ : PersistenceModule.{u, 0} K)
        (⟨ℝ≥0∞, F₁, hF₁⟩ : PersistenceModule.{u, 0} K)
        _root_.id _root_.id := by
  rw [interleavingDist_def]
  exact le_iInf fun Γ ↦ bottleneckDist_le_of_interleaving Γ

/-- **Theorem 7.1 (, free-presentation form)**: for any
constructible persistence modules $M_0, M_1 : [0, \infty] \to \mathsf{Vec}_K$ with free
presentations $\varphi_0, \varphi_1$,
$d_B([\partial m_{\varphi_0}], [\partial m_{\varphi_1}]) \le d_I(M_0, M_1)$. -/
theorem bottleneck_stability_freePresentation {K : Type u} [Field K]
    {F₀ F₁ : ℝ≥0∞ ⥤ FGModuleCat.{u} K}
    (hF₀ : IsConstructibleFunctor F₀) (hF₁ : IsConstructibleFunctor F₁)
    (φ₀ : FreePresentation F₀) (φ₁ : FreePresentation F₁) :
    bottleneckDist
      (Quotient.mk (diagEquivSetoid ℝ≥0∞) (diagOfModule φ₀))
      (Quotient.mk (diagEquivSetoid ℝ≥0∞) (diagOfModule φ₁))
      (_root_.id : ℝ≥0∞ → ℝ≥0∞) _root_.id ≤
      interleavingDist (X := ℝ≥0∞)
        (⟨ℝ≥0∞, F₀, hF₀⟩ : PersistenceModule.{u, 0} K)
        (⟨ℝ≥0∞, F₁, hF₁⟩ : PersistenceModule.{u, 0} K)
        _root_.id _root_.id := by
  let M₀ : PersistenceModule.{u, 0} K := ⟨ℝ≥0∞, F₀, hF₀⟩
  let M₁ : PersistenceModule.{u, 0} K := ⟨ℝ≥0∞, F₁, hF₁⟩
  have h0 : Quotient.mk (diagEquivSetoid ℝ≥0∞) (diagOfModule φ₀) =
      (diagramFunctor.obj M₀).diagClass := by
    rw [diagOfModule_def]
    exact (diagramFunctor_obj_diagClass_eq_of_freePresentation M₀ φ₀).symm
  have h1 : Quotient.mk (diagEquivSetoid ℝ≥0∞) (diagOfModule φ₁) =
      (diagramFunctor.obj M₁).diagClass := by
    rw [diagOfModule_def]
    exact (diagramFunctor_obj_diagClass_eq_of_freePresentation M₁ φ₁).symm
  rw [h0, h1]
  exact bottleneck_stability F₀ F₁ hF₀ hF₁

/-- **Theorem 7.1 (, classical interleaving distance form)**:
$d_B([\partial m_{\varphi_0}], [\partial m_{\varphi_1}]) \le d_I^{\mathrm{cl}}(M_0, M_1)$. -/
theorem bottleneck_stability_classical {K : Type u} [Field K]
    {F₀ F₁ : ℝ≥0∞ ⥤ FGModuleCat.{u} K}
    (hF₀ : IsConstructibleFunctor F₀) (hF₁ : IsConstructibleFunctor F₁)
    (φ₀ : FreePresentation F₀) (φ₁ : FreePresentation F₁) :
    bottleneckDist
      (Quotient.mk (diagEquivSetoid ℝ≥0∞) (diagOfModule φ₀))
      (Quotient.mk (diagEquivSetoid ℝ≥0∞) (diagOfModule φ₁))
      (_root_.id : ℝ≥0∞ → ℝ≥0∞) _root_.id ≤
      classicalInterleavingDist F₀ F₁ := by
  rw [← classicalInterleavingDist_eq_interleavingDist_mk F₀ F₁ hF₀ hF₁]
  exact bottleneck_stability_freePresentation hF₀ hF₁ φ₀ φ₁

/-- Unconditional non-degenerate witness for Theorem 7.1 (`bottleneck_stability`) and
Proposition 7.2 (`interpSliceMorphism`): the distinct persistence modules `ex62Module0 K` and
`ex62Module1 K` satisfy $d_B([\partial m_0], [\partial m_1]) \le d_I(M_0, M_1) \le 1$ and admit
the non-trivial induced morphism `ex73InducedMorphism K`. -/
theorem bottleneck_stability_nonvacuity (K : Type u) [Field K] :
    ∃ (F₀ F₁ : ℝ≥0∞ ⥤ FGModuleCat.{u} K)
      (hF₀ : IsConstructibleFunctor F₀) (hF₁ : IsConstructibleFunctor F₁),
      Module.finrank K (F₀.obj 1) = 2 ∧
      Module.finrank K (F₁.obj 1) = 1 ∧
      bottleneckDist
        (diagramFunctor.obj (⟨ℝ≥0∞, F₀, hF₀⟩ : PersistenceModule.{u, 0} K)).diagClass
        (diagramFunctor.obj (⟨ℝ≥0∞, F₁, hF₁⟩ : PersistenceModule.{u, 0} K)).diagClass
        (_root_.id : ℝ≥0∞ → ℝ≥0∞) _root_.id ≤
        interleavingDist (X := ℝ≥0∞)
          (⟨ℝ≥0∞, F₀, hF₀⟩ : PersistenceModule.{u, 0} K)
          (⟨ℝ≥0∞, F₁, hF₁⟩ : PersistenceModule.{u, 0} K)
          _root_.id _root_.id ∧
      interleavingDist (X := ℝ≥0∞)
        (⟨ℝ≥0∞, F₀, hF₀⟩ : PersistenceModule.{u, 0} K)
        (⟨ℝ≥0∞, F₁, hF₁⟩ : PersistenceModule.{u, 0} K)
        _root_.id _root_.id ≤ 1 := by
  refine ⟨ex62Module0Functor K, ex62Module1Functor K,
    ex62Module0_constructible K, ex62Module1_constructible K,
    ex62Module0Functor_obj_one_finrank K, ex62Module1Functor_obj_one_finrank K,
    bottleneck_stability _ _ _ _, ?_⟩
  exact (interleavingDist_le_of_interleaving (ex62Interleaving K)).trans
    (ex62Interleaving_cost K).le

end BottleneckStabilityTheorem

end Papers.arxiv_2201_06650
