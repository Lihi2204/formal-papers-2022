module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Batal, Neslihan Gügümcü, "K-color
   region select game", arXiv:2205.03200 (v1), https://arxiv.org/abs/2205.03200. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.KnotTheory.PDCode.Alternating
public import PaperLib.KnotTheory.PDCode.Region.Basic
public import PaperLib.KnotTheory.RandomDiagram.AlexanderDeterminant
public import PaperLib.KnotTheory.RandomDiagram.DiagramGraph
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.KnotTheory.SmoothLink.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Combinatorics.PermutationTriple.EulerCharacteristic
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Section 1: Smooth Links, Planar Link Diagrams on $S^2$, and Dual Graphs

This module formalizes Section 1 of Ahmet Batal and Neslihan Gügümcü,
*K-color region select game* (`arXiv:2205.03200v1`), under standard Lean axioms.

## Main declarations

* `SmoothLinkPresentation`, `SmoothKnotPresentation`, `smoothKnotPresentationEquiv`:
  smooth embeddings of unions of circles in $\mathbb{R}^3$.
* `DiagramComponent`, `DiagramEdge`, `LocalFace`, `PlanarLinkDiagram`,
  `PlanarLinkDiagram.ofPlanarKnot`, `PlanarLinkDiagram.ofLoops`: planar link and knot diagrams
  on $S^2$, with tree-gluing incidence between components and ambient regions.
* `PlanarLinkDiagram.IsKnotDiagram`, `PlanarLinkDiagram.IsReducibleCrossing`,
  `PlanarLinkDiagram.IsIrreducibleCrossing`, `PlanarLinkDiagram.doubleRegion`,
  `PlanarLinkDiagram.dualGraph`, `PlanarLinkDiagram.dualGraph_connected`,
  `PlanarLinkDiagram.card_region_of_isKnotDiagram`.
* `PlanarLinkDiagram.not_regionAdj_singleSide_of_isReducibleCrossing`: single-side region
  separation across any reducible crossing.

## Source correspondence

* Section 1 (, lines 84–140):
  * Definition 1: `SmoothLinkPresentation`, `SmoothKnotPresentation`.
  * Definitions 2–4 & Euler region formula: `PlanarLinkDiagram`, `DiagramComponent`, `DiagramEdge`,
    `LocalFace`, `IsReducibleCrossing`, `IsIrreducibleCrossing`, `card_region_of_isKnotDiagram`.
  * Definitions 5–6: `VertexIncidentRegion`, `edgeRegions`, `EdgeIncidentRegion`, `RegionAdj`,
    `EdgeAdj`, `dualGraph`, `dualGraph_connected`.

## Formalization Notes

None for Section 1.
-/

@[expose] public section

namespace Papers.arxiv_2205_03200

open Equiv Equiv.Perm Finset TauCeti

/-! ### Section 1: Smooth links, knots, and planar link diagrams on $S^2$ -/

section SmoothLinks

/-- Ambient $\mathbb{R}^3$ equipped with its canonical manifold model. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A smooth link presentation with `c` components in $\mathbb{R}^3$. -/
abbrev SmoothLinkPresentation (c : ℕ) : Type :=
  TauCeti.SmoothLinkEmbedding (modelWithCornersSelf ℝ R3) R3 c

/-- A smooth knot presentation in $\mathbb{R}^3$ (a smooth embedding of $S^1$ into
$\mathbb{R}^3$). -/
abbrev SmoothKnotPresentation : Type :=
  TauCeti.SmoothCircleEmbedding (modelWithCornersSelf ℝ R3) R3

/-- Canonical identification between smooth knot presentations and $1$-component smooth link
presentations. -/
noncomputable def smoothKnotPresentationEquiv :
    SmoothKnotPresentation ≃ SmoothLinkPresentation 1 :=
  TauCeti.SmoothLinkEmbedding.singletonEquiv

@[simp]
theorem smoothKnotPresentationEquiv_apply (K : SmoothKnotPresentation) (i : Fin 1) :
    smoothKnotPresentationEquiv K i = K := by
  simp [smoothKnotPresentationEquiv]

@[simp]
theorem smoothKnotPresentationEquiv_symm_apply (L : SmoothLinkPresentation 1) :
    smoothKnotPresentationEquiv.symm L = L 0 := by
  simp [smoothKnotPresentationEquiv]

end SmoothLinks

/-! ### Planar PD-code edge-separation and single-side reducibility lemmas -/

section PlanarPDCodeHelpers

private theorem card_orbitRel_quotient_le_of_monodromy {n : ℕ} (D : PDCode n)
    (H' : Subgroup (Perm (Fin (4 * n))))
    (hrot : ∀ z : Fin (4 * n),
      (Quotient.mk (MulAction.orbitRel H' (Fin (4 * n))) (D.crossingRotation z)) =
        Quotient.mk _ z)
    (hep : ∀ z : Fin (4 * n),
      (Quotient.mk (MulAction.orbitRel H' (Fin (4 * n))) (D.edgePair.val z)) =
        Quotient.mk _ z) :
    Nat.card (MulAction.orbitRel.Quotient H' (Fin (4 * n))) ≤
      Nat.card D.toPermutationTriple.MonodromyOrbit := by
  have hmk_eq (g : Perm (Fin (4 * n))) (hg : g ∈ D.toPermutationTriple.monodromyGroup) :
      ∀ z : Fin (4 * n),
        (Quotient.mk (MulAction.orbitRel H' (Fin (4 * n))) (g z)) = Quotient.mk _ z := by
    rw [← PermutationTriple.closure_pair_eq_monodromyGroup, PDCode.toPermutationTriple_σ0,
      PDCode.toPermutationTriple_σ1] at hg
    induction hg using Subgroup.closure_induction with
    | mem u hu =>
      intro z
      rcases hu with rfl | rfl
      · exact hrot z
      · exact hep z
    | one => intro z; rfl
    | mul x y _ _ ihx ihy => intro z; rw [Perm.mul_apply]; exact (ihx (y z)).trans (ihy z)
    | inv x _ ihx => intro z; simpa using (ihx (x⁻¹ z)).symm
  let f : D.toPermutationTriple.MonodromyOrbit →
      MulAction.orbitRel.Quotient H' (Fin (4 * n)) :=
    Quotient.lift (fun x ↦ Quotient.mk _ x) fun x y hxy ↦ by
      obtain ⟨⟨g, hg⟩, rfl⟩ := hxy
      exact hmk_eq g hg y
  exact Nat.card_le_card_of_surjective f fun q ↦ by
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
    exact ⟨Quotient.mk _ x, rfl⟩

theorem face_ne_face_edgePair_of_isPlanar_general {n : ℕ} {D : PDCode n}
    (hplan : D.IsPlanar) (r : Fin (4 * n)) :
    D.face r ≠ D.face (D.edgePair.val r) := by
  classical
  intro heq
  have hsame : D.facePerm.SameCycle r (D.edgePair.val r) := D.face_eq_face_iff.mp heq
  let _ : Nonempty (Fin (4 * n)) := ⟨r⟩
  set s : Perm (Fin (4 * n)) := Equiv.swap r (D.edgePair.val r)
  set α' : Perm (Fin (4 * n)) := D.edgePair.val * s
  set H' := Subgroup.closure ({D.crossingRotation, α'} : Set (Perm (Fin (4 * n))))
  have hsα : s * D.edgePair.val = α' := by
    ext x
    by_cases hxr : x = r
    · subst hxr; simp [s, α', Perm.mul_apply]
    by_cases hxe : x = D.edgePair.val r
    · subst hxe; simp [s, α', Perm.mul_apply]
    have h1 : D.edgePair.val x ≠ r := fun h ↦ hxe (by rw [← h, D.edgePair.apply_apply])
    have h2 : D.edgePair.val x ≠ D.edgePair.val r := fun h ↦ hxr (D.edgePair.val.injective h)
    have hs1 : s (D.edgePair.val x) = D.edgePair.val x := Equiv.swap_apply_of_ne_of_ne h1 h2
    have hs2 : s x = x := Equiv.swap_apply_of_ne_of_ne hxr hxe
    simp [α', Perm.mul_apply, hs1, hs2]
  have hr_ne : r ≠ D.edgePair.val r := (D.edgePair.apply_ne r).symm
  have horb_α' : orbitCount α' = 2 * n + 1 := by
    rw [← hsα, orbitCount_swap_mul_of_sameCycle hr_ne ⟨1, rfl⟩, D.orbitCount_edgePair]
  have horb_f' : orbitCount (α' * D.crossingRotation) = D.faceCount + 1 := by
    have hmul : α' * D.crossingRotation = s * D.facePerm := by
      rw [← hsα, mul_assoc, ← PDCode.facePerm_def]
    rw [hmul, orbitCount_swap_mul_of_sameCycle hr_ne hsame, ← PDCode.faceCount_def]
  have hrot_mem : D.crossingRotation ∈ H' := Subgroup.subset_closure (by simp)
  have hα'_mem : α' ∈ H' := Subgroup.subset_closure (by simp)
  have hα_mem_orbit (x : Fin (4 * n)) : D.edgePair.val x ∈ MulAction.orbit H' x := by
    let O : Finset (Fin (4 * n)) := ({D.crossingRotation, α'} : Finset _).orbitFinset x
    have hO_mem (z : Fin (4 * n)) : z ∈ O ↔ z ∈ MulAction.orbit H' x := by
      rw [← Finset.mem_coe, Finset.coe_orbitFinset, Finset.coe_pair]
    let U : Finset (Fin n) := O.image D.crossingIndex
    have hO_iff (z : Fin (4 * n)) : z ∈ O ↔ D.crossingIndex z ∈ U := by
      refine ⟨fun hz ↦ Finset.mem_image_of_mem _ hz, ?_⟩
      simp only [U, Finset.mem_image]
      rintro ⟨w, hw, hwz⟩
      obtain ⟨k, hk⟩ := (D.crossingIndex_eq_iff_sameCycle_crossingRotation w z).mp hwz
      rw [hO_mem] at hw ⊢
      obtain ⟨g, rfl⟩ := hw
      exact ⟨⟨D.crossingRotation ^ k, zpow_mem hrot_mem k⟩ * g, hk⟩
    have hsub : D.cutBoundary U ⊆ {r, D.edgePair.val r} := by
      intro h hh
      rw [PDCode.mem_cutBoundary, ← hO_iff, ← hO_iff] at hh
      by_contra hnr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnr
      have hα'h : α' h = D.edgePair.val h := by
        rw [show α' = D.edgePair.val * s from rfl, Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne hnr.1 hnr.2]
      apply hh.2
      rw [← hα'h, hO_mem]
      obtain ⟨g, rfl⟩ := (hO_mem h).mp hh.1
      exact ⟨⟨α', hα'_mem⟩ * g, rfl⟩
    have hle_one : (D.cutBoundary U).card ≤ 1 := by
      by_cases hr : r ∈ D.cutBoundary U
      · have hnr' : D.edgePair.val r ∉ D.cutBoundary U := by
          rw [PDCode.mem_cutBoundary] at hr ⊢
          exact fun hcon ↦ hr.2 hcon.1
        have hsub' : D.cutBoundary U ⊆ {r} := fun z hz ↦ by
          rcases Finset.mem_insert.mp (hsub hz) with rfl | hzr
          · exact Finset.mem_singleton_self _
          · exact absurd (Finset.mem_singleton.mp hzr ▸ hz) hnr'
        exact (Finset.card_le_card hsub').trans (by simp)
      · have hsub' : D.cutBoundary U ⊆ {D.edgePair.val r} := fun z hz ↦ by
          rcases Finset.mem_insert.mp (hsub hz) with rfl | hzr
          · exact absurd hz hr
          · exact hzr
        exact (Finset.card_le_card hsub').trans (by simp)
    obtain ⟨k, hk⟩ := D.even_card_cutBoundary U
    have hcard0 : (D.cutBoundary U).card = 0 := by omega
    rw [Finset.card_eq_zero] at hcard0
    have hmemx : D.crossingIndex x ∈ U :=
      (hO_iff x).mp ((hO_mem x).mpr (MulAction.mem_orbit_self x))
    have hmem_ax : D.crossingIndex (D.edgePair.val x) ∈ U := by
      by_contra hnot
      exact Finset.notMem_empty x (hcard0 ▸ D.mem_cutBoundary.mpr ⟨hmemx, hnot⟩)
    exact (hO_mem _).mp ((hO_iff _).mpr hmem_ax)
  have h_le : Nat.card (MulAction.orbitRel.Quotient H' (Fin (4 * n))) ≤
      Nat.card D.toPermutationTriple.MonodromyOrbit :=
    card_orbitRel_quotient_le_of_monodromy D H'
      (fun z ↦ Quotient.sound ⟨⟨D.crossingRotation, hrot_mem⟩, rfl⟩)
      (fun z ↦ Quotient.sound (hα_mem_orbit z))
  have hbound := D.crossingRotation.orbitCount_add_orbitCount_add_orbitCount_mul_le α'
  have hfc := (D.isPlanar_iff_faceCount_eq).mp hplan
  rw [D.orbitCount_crossingRotation, horb_α', horb_f', Nat.card_eq_fintype_card,
    Fintype.card_fin] at hbound
  dsimp [H'] at h_le
  omega

theorem not_both_nugatory_of_isPlanar {n : ℕ} {D : PDCode n}
    (hplan : D.IsPlanar) (v : Fin n) :
    ¬ (D.face (D.crossing v 0) = D.face (D.crossing v 2) ∧
      D.face (D.crossing v 1) = D.face (D.crossing v 3)) := by
  classical
  rintro ⟨h02, h13⟩
  have h02' : D.facePerm.SameCycle (D.crossing v 0) (D.crossing v 2) := D.face_eq_face_iff.mp h02
  let a := D.crossing v 0
  let b := D.crossing v 2
  let c := D.crossing v 1
  let d := D.crossing v 3
  have hab : a ≠ b := fun h ↦ by
    have := (D.crossing_eq_crossing_iff.mp h).2; revert this; decide
  let ρ' : Perm (Fin (4 * n)) := D.crossingRotation * Equiv.swap a b
  let H' := Subgroup.closure ({ρ', D.edgePair.val} : Set (Perm (Fin (4 * n))))
  have hρ_same : D.crossingRotation.SameCycle a b :=
    ⟨2, by rw [zpow_ofNat, D.crossingRotation_sq]; exact D.crossingTurn_apply_crossing v 0⟩
  have horb_ρ' : orbitCount ρ' = n + 1 := by
    rw [orbitCount_mul_swap_of_sameCycle hab hρ_same, D.orbitCount_crossingRotation]
  have horb_f' : orbitCount (D.edgePair.val * ρ') = D.faceCount + 1 := by
    have hmul : D.edgePair.val * ρ' = D.facePerm * Equiv.swap a b := by
      rw [← mul_assoc, ← PDCode.facePerm_def]
    rw [hmul, orbitCount_mul_swap_of_sameCycle hab h02', ← PDCode.faceCount_def]
  have hbound := ρ'.orbitCount_add_orbitCount_add_orbitCount_mul_le D.edgePair.val
  have hfc := (D.isPlanar_iff_faceCount_eq).mp hplan
  rw [horb_ρ', D.orbitCount_edgePair, horb_f', Nat.card_eq_fintype_card, Fintype.card_fin] at hbound
  have hρ'_mem : ρ' ∈ H' := Subgroup.subset_closure (by simp)
  have hα_mem : D.edgePair.val ∈ H' := Subgroup.subset_closure (by simp)
  have hnot_orb : d ∉ MulAction.orbit H' c := by
    intro hcd
    have hcd_mk : (Quotient.mk (MulAction.orbitRel H' (Fin (4 * n))) d) = Quotient.mk _ c :=
      Quotient.sound hcd
    have ha_d : ρ' a = d := by
      rw [Perm.mul_apply, Equiv.swap_apply_left]
      exact D.crossingRotation_apply_crossing v 2
    have hb_c : ρ' b = c := by
      rw [Perm.mul_apply, Equiv.swap_apply_right]
      exact D.crossingRotation_apply_crossing v 0
    have hρ_mk (z : Fin (4 * n)) :
        (Quotient.mk (MulAction.orbitRel H' (Fin (4 * n))) (D.crossingRotation z)) =
          Quotient.mk _ z := by
      by_cases hza : z = a
      · subst hza
        rw [show D.crossingRotation a = c from D.crossingRotation_apply_crossing v 0]
        exact hcd_mk.symm.trans (Quotient.sound ⟨⟨ρ', hρ'_mem⟩, ha_d⟩)
      by_cases hzb : z = b
      · subst hzb
        rw [show D.crossingRotation b = d from D.crossingRotation_apply_crossing v 2]
        exact hcd_mk.trans (Quotient.sound ⟨⟨ρ', hρ'_mem⟩, hb_c⟩)
      have hρz : D.crossingRotation z = ρ' z := by
        simp [ρ', Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hza hzb]
      rw [hρz]
      exact Quotient.sound ⟨⟨ρ', hρ'_mem⟩, rfl⟩
    have hα_mk (z : Fin (4 * n)) :
        (Quotient.mk (MulAction.orbitRel H' (Fin (4 * n))) (D.edgePair.val z)) =
          Quotient.mk _ z :=
      Quotient.sound ⟨⟨D.edgePair.val, hα_mem⟩, rfl⟩
    have h_le : Nat.card (MulAction.orbitRel.Quotient H' (Fin (4 * n))) ≤
        Nat.card D.toPermutationTriple.MonodromyOrbit :=
      card_orbitRel_quotient_le_of_monodromy D H' hρ_mk hα_mk
    dsimp [H'] at h_le
    omega
  have hca : D.face c ≠ D.face a := by
    have hfa : D.face a = D.face (D.edgePair.val c) := by
      rw [← D.face_facePerm a, PDCode.facePerm_apply]
      congr 2
      exact D.crossingRotation_apply_crossing v 0
    rw [hfa]
    exact face_ne_face_edgePair_of_isPlanar_general hplan c
  have hcb : D.face c ≠ D.face b := by
    change D.face c ≠ D.face (D.crossing v 2)
    rw [← h02]
    exact hca
  have hpow_eq (k : ℕ) : ((D.facePerm * Equiv.swap a b) ^ k) c = (D.facePerm ^ k) c := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ih]
      have hfk : D.face ((D.facePerm ^ k) c) = D.face c :=
        D.face_eq_face_iff.mpr (SameCycle.symm ⟨k, by simp⟩)
      have hna : (D.facePerm ^ k) c ≠ a := fun h ↦ hca (hfk.symm.trans (congrArg D.face h))
      have hnb : (D.facePerm ^ k) c ≠ b := fun h ↦ hcb (hfk.symm.trans (congrArg D.face h))
      simp [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hna hnb]
  obtain ⟨k, hk⟩ := (D.face_eq_face_iff.mp h13).exists_nat_pow_eq
  have hfp_sw_mem : D.facePerm * Equiv.swap a b ∈ H' := by
    rw [show D.facePerm * Equiv.swap a b = D.edgePair.val * ρ' by
      rw [← mul_assoc, ← PDCode.facePerm_def]]
    exact mul_mem hα_mem hρ'_mem
  exact hnot_orb ⟨⟨(D.facePerm * Equiv.swap a b) ^ k, pow_mem hfp_sw_mem k⟩,
    (hpow_eq k).trans hk⟩

end PlanarPDCodeHelpers

/-! ### Planar link diagrams on $S^2$ (Section 1) -/

section PlanarLinkDiagrams

/-- Connected components of a PD-code `D`: crossing-bearing graph components together with
crossingless loop components. -/
abbrev DiagramComponent {n : ℕ} (D : PDCode n) : Type :=
  D.toPermutationTriple.MonodromyOrbit ⊕ Fin D.crossinglessComponentCount

/-- Edges of a link diagram `D`: the `2 * n` crossing-bearing arcs together with the
`D.crossinglessComponentCount` loop edges. -/
abbrev DiagramEdge {n : ℕ} (D : PDCode n) : Type :=
  D.Edge ⊕ Fin D.crossinglessComponentCount

/-- Local faces of the individual components of `D`: `D.Face` on crossing-bearing components, and
two sides `(l, false)` and `(l, true)` for each crossingless loop `l`. -/
abbrev LocalFace {n : ℕ} (D : PDCode n) : Type :=
  D.Face ⊕ (Fin D.crossinglessComponentCount × Bool)

/-- The diagram component to which a local face belongs. -/
noncomputable def localFaceComponent {n : ℕ} (D : PDCode n) : LocalFace D → DiagramComponent D
  | .inl f => .inl (PDCode.faceLift D (fun h ↦ Quotient.mk _ h)
      (fun _ _ hxy ↦ Quotient.sound
        (D.mem_orbit_of_face_eq_face ((D.face_eq_face_iff).mpr hxy.symm))) f)
  | .inr (l, _) => .inr l

theorem localFaceComponent_def {n : ℕ} (D : PDCode n) (lf : LocalFace D) :
    localFaceComponent D lf = match lf with
      | .inl f => .inl (PDCode.faceLift D (fun h ↦ Quotient.mk _ h)
          (fun _ _ hxy ↦ Quotient.sound
            (D.mem_orbit_of_face_eq_face ((D.face_eq_face_iff).mpr hxy.symm))) f)
      | .inr (l, _) => .inr l := by
  cases lf <;> rfl

@[simp]
theorem localFaceComponent_inl_face {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) :
    localFaceComponent D (.inl (D.face h)) = .inl (Quotient.mk _ h) := by
  simp only [localFaceComponent, PDCode.faceLift_face]

@[simp]
theorem localFaceComponent_inr {n : ℕ} (D : PDCode n)
    (l : Fin D.crossinglessComponentCount) (b : Bool) :
    localFaceComponent D (.inr (l, b)) = .inr l := rfl

/-- The bipartite incidence graph between components of `D` and regions `R` induced by
`regionOfLocal : LocalFace D → R`. -/
def regionComponentGraphAux {n : ℕ} (D : PDCode n) (R : Type)
    (regionOfLocal : LocalFace D → R) :
    SimpleGraph (DiagramComponent D ⊕ R) where
  Adj u v := match u, v with
    | .inl c, .inr r => ∃ lf : LocalFace D, localFaceComponent D lf = c ∧ regionOfLocal lf = r
    | .inr r, .inl c => ∃ lf : LocalFace D, localFaceComponent D lf = c ∧ regionOfLocal lf = r
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

/-- A planar link diagram with `n` crossings on $S^2$: a planar `PDCode n`, its finite set of
ambient regions `Region`, and the local-to-global region map `regionOfLocal` whose component-region
incidence graph is a tree (`IsTree`), encoding the Jordan curve decomposition of $S^2$ across
disconnected components and loops. -/
structure PlanarLinkDiagram (n : ℕ) where
  /-- Underlying planar PD-code with `n` crossings. -/
  code : PDCode n
  /-- Planarity of the underlying crossing-bearing graph. -/
  isPlanar : code.IsPlanar
  /-- Ambient regions (connected components of $S^2 \setminus D$). -/
  Region : Type
  [instFintypeRegion : Fintype Region]
  [instDecidableEqRegion : DecidableEq Region]
  /-- Map sending each local face of a component to the ambient $S^2$-region containing it. -/
  regionOfLocal : LocalFace code → Region
  /-- Local faces of the same diagram component embed injectively into `Region`. -/
  injective_on_component :
    ∀ x y : LocalFace code,
      localFaceComponent code x = localFaceComponent code y →
        regionOfLocal x = regionOfLocal y → x = y
  /-- Component-region incidence on $S^2$ forms a tree. -/
  isTree_regionComponentGraph :
    (regionComponentGraphAux code Region regionOfLocal).IsTree

attribute [instance] PlanarLinkDiagram.instFintypeRegion PlanarLinkDiagram.instDecidableEqRegion

namespace PlanarLinkDiagram

/-- The bipartite component-region incidence graph of a planar link diagram `L`. -/
def regionComponentGraph {n : ℕ} (L : PlanarLinkDiagram n) :
    SimpleGraph (DiagramComponent L.code ⊕ L.Region) :=
  regionComponentGraphAux L.code L.Region L.regionOfLocal

theorem regionComponentGraph_adj_inl_inr {n : ℕ} (L : PlanarLinkDiagram n)
    (c : DiagramComponent L.code) (r : L.Region) :
    L.regionComponentGraph.Adj (.inl c) (.inr r) ↔
      ∃ lf : LocalFace L.code, localFaceComponent L.code lf = c ∧ L.regionOfLocal lf = r := by
  rfl

theorem regionComponentGraph_adj_inr_inl {n : ℕ} (L : PlanarLinkDiagram n)
    (r : L.Region) (c : DiagramComponent L.code) :
    L.regionComponentGraph.Adj (.inr r) (.inl c) ↔
      ∃ lf : LocalFace L.code, localFaceComponent L.code lf = c ∧ L.regionOfLocal lf = r := by
  rfl

/-- Every planar link diagram has at least one region on $S^2$. -/
theorem nonempty_region {n : ℕ} (L : PlanarLinkDiagram n) : Nonempty L.Region := by
  classical
  have hne := L.isTree_regionComponentGraph.connected.nonempty
  obtain ⟨u⟩ := hne
  rcases u with c | r
  · obtain ⟨o⟩ | l := c
    · obtain ⟨h, rfl⟩ := Quotient.mk_surjective o
      exact ⟨L.regionOfLocal (.inl (L.code.face h))⟩
    · exact ⟨L.regionOfLocal (.inr (l, false))⟩
  · exact ⟨r⟩

/-- A planar link diagram is a **knot diagram** when it has `1` component. -/
def IsKnotDiagram {n : ℕ} (L : PlanarLinkDiagram n) : Prop :=
  L.code.componentCount = 1

theorem isKnotDiagram_def {n : ℕ} (L : PlanarLinkDiagram n) :
    L.IsKnotDiagram = (L.code.componentCount = 1) := rfl

@[grind =]
theorem isKnotDiagram_iff {n : ℕ} {L : PlanarLinkDiagram n} :
    L.IsKnotDiagram ↔ L.code.componentCount = 1 := Iff.rfl

private theorem ncard_edgeSet_regionComponentGraph {n : ℕ} (L : PlanarLinkDiagram n) :
    L.regionComponentGraph.edgeSet.ncard =
      L.code.faceCount + 2 * L.code.crossinglessComponentCount := by
  classical
  let toEdge (lf : LocalFace L.code) : Sym2 (DiagramComponent L.code ⊕ L.Region) :=
    s(Sum.inl (localFaceComponent L.code lf), Sum.inr (L.regionOfLocal lf))
  let f : LocalFace L.code → L.regionComponentGraph.edgeSet := fun lf ↦
    ⟨toEdge lf, by rw [SimpleGraph.mem_edgeSet]; exact ⟨lf, rfl, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have hsym : toEdge x = toEdge y := congrArg Subtype.val hxy
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨hc, hr⟩ | ⟨hc, _⟩
      · exact L.injective_on_component x y (Sum.inl.inj hc) (Sum.inr.inj hr)
      · exact absurd hc Sum.inl_ne_inr
    · rintro ⟨s, hs⟩
      induction s using Sym2.ind with | _ u v
      rw [SimpleGraph.mem_edgeSet] at hs
      rcases u with c₁ | r₁ <;> rcases v with c₂ | r₂
      · exact absurd hs (by simp [regionComponentGraph, regionComponentGraphAux])
      · rw [regionComponentGraph_adj_inl_inr] at hs
        obtain ⟨lf, rfl, rfl⟩ := hs
        exact ⟨lf, Subtype.ext rfl⟩
      · rw [regionComponentGraph_adj_inr_inl] at hs
        obtain ⟨lf, rfl, rfl⟩ := hs
        exact ⟨lf, Subtype.ext Sym2.eq_swap⟩
      · exact absurd hs (by simp [regionComponentGraph, regionComponentGraphAux])
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hbij),
    Nat.card_eq_fintype_card, Fintype.card_sum, PDCode.card_face_eq_faceCount, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool]
  omega

/-- General Euler region formula for any planar link diagram on $S^2$:
`|Region| = n + c_gr + c_0 + 1`. -/
theorem card_region {n : ℕ} (L : PlanarLinkDiagram n) :
    Fintype.card L.Region =
      n + Nat.card L.code.toPermutationTriple.MonodromyOrbit +
        L.code.crossinglessComponentCount + 1 := by
  classical
  have htree := L.isTree_regionComponentGraph.ncard_edgeSet_add_one
  change L.regionComponentGraph.edgeSet.ncard + 1 =
      Nat.card (DiagramComponent L.code ⊕ L.Region) at htree
  rw [L.ncard_edgeSet_regionComponentGraph, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_sum, Fintype.card_fin] at htree
  have hmono : Nat.card L.code.toPermutationTriple.MonodromyOrbit =
      Fintype.card L.code.toPermutationTriple.MonodromyOrbit := Nat.card_eq_fintype_card
  have hfc := (L.code.isPlanar_iff_faceCount_eq).mp L.isPlanar
  rw [Nat.card_eq_fintype_card] at hfc
  omega

/-- Every planar link diagram with `n` crossings has strictly more than `n` regions. -/
theorem crossings_lt_card_region {n : ℕ} (L : PlanarLinkDiagram n) :
    n < Fintype.card L.Region := by
  rw [L.card_region]; omega

/-- Every planar link diagram with `n` crossings has at least `n` regions. -/
theorem crossings_le_card_region {n : ℕ} (L : PlanarLinkDiagram n) :
    n ≤ Fintype.card L.Region :=
  L.crossings_lt_card_region.le

/-- Any planar knot diagram with `n` crossings divides $S^2$ into `n + 2` regions. -/
theorem card_region_of_isKnotDiagram {n : ℕ} {L : PlanarLinkDiagram n}
    (hKnot : L.IsKnotDiagram) :
    Fintype.card L.Region = n + 2 := by
  rw [L.card_region]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hEmpty : IsEmpty L.code.toPermutationTriple.MonodromyOrbit :=
      ⟨Quotient.ind fun x ↦ x.elim0⟩
    have hcard0 : Nat.card L.code.toPermutationTriple.MonodromyOrbit = 0 := Nat.card_of_isEmpty
    have hc0 : L.code.crossinglessComponentCount = 1 := by
      simpa [isKnotDiagram_iff, PDCode.componentCount_eq] using hKnot
    omega
  · have hcc := (L.code.componentCount_eq_one_iff_of_pos hn).mp hKnot
    have hconn := L.code.isConnected_toPermutationTriple_of_crossingComponentCount_eq_one hcc.1
    have := hconn.isPretransitive
    have : Nonempty (Fin (4 * n)) := ⟨⟨0, by omega⟩⟩
    have hmono : Nat.card L.code.toPermutationTriple.MonodromyOrbit = 1 :=
      TauCeti.MulAction.card_orbitRelQuotient_eq_one
    rw [hmono, hcc.2]

/-- On a planar knot diagram with `n ≠ 0` crossings, `regionOfLocal ∘ Sum.inl` gives a canonical
bijection `L.code.Face ≃ L.Region`. -/
noncomputable def faceEquivRegion_of_isKnotDiagram {n : ℕ} {L : PlanarLinkDiagram n}
    (hKnot : L.IsKnotDiagram) (hn : n ≠ 0) :
    L.code.Face ≃ L.Region := by
  have hcc := (L.code.componentCount_eq_one_iff_of_pos (Nat.pos_of_ne_zero hn)).mp hKnot
  have hconn := L.code.isConnected_toPermutationTriple_of_crossingComponentCount_eq_one hcc.1
  have := hconn.isPretransitive
  have : Nonempty (Fin (4 * n)) := ⟨⟨0, by omega⟩⟩
  have hsub : Subsingleton L.code.toPermutationTriple.MonodromyOrbit :=
    Finite.card_le_one_iff_subsingleton.mp (by rw [TauCeti.MulAction.card_orbitRelQuotient_eq_one])
  refine Equiv.ofBijective (fun f ↦ L.regionOfLocal (.inl f)) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun f₁ f₂ hf ↦ ?_, ?_⟩
  · have hcomp : localFaceComponent L.code (.inl f₁) = localFaceComponent L.code (.inl f₂) := by
      obtain ⟨h₁, rfl⟩ := L.code.face_surjective f₁
      obtain ⟨h₂, rfl⟩ := L.code.face_surjective f₂
      simp only [localFaceComponent_inl_face]
      exact congrArg Sum.inl (hsub.elim _ _)
    exact Sum.inl.inj (L.injective_on_component (.inl f₁) (.inl f₂) hcomp hf)
  · rw [PDCode.card_face_eq_faceCount, L.card_region_of_isKnotDiagram hKnot,
      (L.code.isPlanar_iff_faceCount_eq_of_isConnected hconn).mp L.isPlanar]

/-- Canonical planar link diagram consisting of `c` disjoint crossingless loops on $S^2$ (using
the nested bouquet tree where the outer region `(0 : Fin (c + 1))` meets every loop's `false`
side and region `(l.succ)` is the interior of loop `l`). -/
noncomputable def ofLoops (c : ℕ) : PlanarLinkDiagram 0 :=
  let D0 : PDCode 0 := {
    halfEdge := 1
    edgePair := PerfectMatching.mk 1 (fun x ↦ x.elim0) (fun x ↦ x.elim0)
    crossinglessComponentCount := c
    overPair := Fin.elim0
  }
  let reg : LocalFace D0 → Fin (c + 1)
    | .inl f => (Quotient.out f).elim0
    | .inr (l, false) => 0
    | .inr (l, true) => l.succ
  {
    code := D0
    isPlanar := PDCode.isPlanar_of_zero _
    Region := Fin (c + 1)
    regionOfLocal := reg
    injective_on_component := fun x y hcomp hreg ↦ by
      rcases x with f | ⟨l₁, b₁⟩
      · exact (Quotient.out f).elim0
      · rcases y with f | ⟨l₂, b₂⟩
        · exact (Quotient.out f).elim0
        · have hl : l₁ = l₂ := Sum.inr.inj hcomp
          subst hl
          cases b₁ <;> cases b₂
          · rfl
          · exact absurd hreg (Fin.succ_ne_zero _).symm
          · exact absurd hreg (Fin.succ_ne_zero _)
          · rfl
    isTree_regionComponentGraph := by
      classical
      let G := regionComponentGraphAux D0 (Fin (c + 1)) reg
      change G.IsTree
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨?_, ?_⟩
      · refine ⟨fun u v ↦ ?_⟩
        have hreach0 (w : DiagramComponent D0 ⊕ Fin (c + 1)) : G.Reachable w (.inr 0) := by
          rcases w with (o | l) | r
          · exact o.inductionOn fun x ↦ x.elim0
          · exact SimpleGraph.Adj.reachable ⟨.inr (l, false), rfl, rfl⟩
          · by_cases hr : r = 0
            · subst hr; exact .refl _
            · obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.mpr hr
              have h1 : G.Adj (.inr l.succ) (.inl (.inr l)) := ⟨.inr (l, true), rfl, rfl⟩
              have h2 : G.Adj (.inl (.inr l)) (.inr 0) := ⟨.inr (l, false), rfl, rfl⟩
              exact h1.reachable.trans h2.reachable
        exact (hreach0 u).trans (hreach0 v).symm
      · have hEmpty : IsEmpty D0.toPermutationTriple.MonodromyOrbit :=
          ⟨Quotient.ind fun x ↦ x.elim0⟩
        let toEdge (p : Fin c × Bool) : Sym2 (DiagramComponent D0 ⊕ Fin (c + 1)) :=
          s(.inl (.inr p.1), .inr (if p.2 then p.1.succ else 0))
        have htoEdge_mem (p : Fin c × Bool) : toEdge p ∈ G.edgeSet := by
          rcases p with ⟨l, b⟩
          cases b
          · exact ⟨.inr (l, false), rfl, rfl⟩
          · exact ⟨.inr (l, true), rfl, rfl⟩
        have htoEdge_inj : Function.Injective toEdge := by
          rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
          rw [Sym2.eq_iff] at h
          rcases h with ⟨hc, hr⟩ | ⟨hc, _⟩
          · obtain rfl : a₁ = a₂ := Sum.inr.inj (Sum.inl.inj hc)
            cases b₁ <;> cases b₂
            · rfl
            · exact absurd (Sum.inr.inj hr) (Fin.succ_ne_zero _).symm
            · exact absurd (Sum.inr.inj hr) (Fin.succ_ne_zero _)
            · rfl
          · exact absurd hc Sum.inl_ne_inr
        have hpre (u : Sym2 (DiagramComponent D0 ⊕ Fin (c + 1))) (hu : u ∈ G.edgeSet) :
            ∃ p : Fin c × Bool, toEdge p = u := by
          induction u using Sym2.ind with | _ a b
          rw [SimpleGraph.mem_edgeSet] at hu
          rcases a with c₁ | r₁ <;> rcases b with c₂ | r₂
          · exact absurd hu (by simp [G, regionComponentGraphAux])
          · obtain ⟨lf, rfl, rfl⟩ := hu
            rcases lf with f | ⟨l₀, b₀⟩
            · exact (Quotient.out f).elim0
            · refine ⟨(l₀, b₀), ?_⟩
              cases b₀ <;> rfl
          · obtain ⟨lf, rfl, rfl⟩ := hu
            rcases lf with f | ⟨l₀, b₀⟩
            · exact (Quotient.out f).elim0
            · refine ⟨(l₀, b₀), ?_⟩
              cases b₀ <;> exact Sym2.eq_swap
          · exact absurd hu (by simp [G, regionComponentGraphAux])
        let f : (Fin c × Bool) → G.edgeSet := fun p ↦ ⟨toEdge p, htoEdge_mem p⟩
        have hbij : Function.Bijective f :=
          ⟨fun _ _ h ↦ htoEdge_inj (congrArg Subtype.val h),
            fun ⟨u, hu⟩ ↦ let ⟨p, hp⟩ := hpre u hu; ⟨p, Subtype.ext hp⟩⟩
        have hcardE : Nat.card G.edgeSet = 2 * c := by
          rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card,
            Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
        have hcardV : Nat.card (DiagramComponent D0 ⊕ Fin (c + 1)) = 2 * c + 1 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum,
            ← Nat.card_eq_fintype_card, Nat.card_of_isEmpty, Fintype.card_fin, Fintype.card_fin,
            show D0.crossinglessComponentCount = c from rfl]
          omega
        rw [hcardE, hcardV]
  }

/-- Construct a `PlanarLinkDiagram n` canonically from any planar knot `PDCode n`. -/
noncomputable def ofPlanarKnot {n : ℕ} (D : PDCode n) (hPlanar : D.IsPlanar)
    (hKnot : D.componentCount = 1) : PlanarLinkDiagram n := by
  by_cases hn : n = 0
  · subst hn
    have hc0 : D.crossinglessComponentCount = 1 := by
      simpa [PDCode.componentCount_eq] using hKnot
    let reg : LocalFace D → Fin 2
      | .inl f => (Quotient.out f).elim0
      | .inr (_, false) => 0
      | .inr (_, true) => 1
    refine {
      code := D
      isPlanar := hPlanar
      Region := Fin 2
      regionOfLocal := reg
      injective_on_component := fun x y hcomp hreg ↦ by
        rcases x with f | ⟨l₁, b₁⟩
        · exact (Quotient.out f).elim0
        · rcases y with f | ⟨l₂, b₂⟩
          · exact (Quotient.out f).elim0
          · have hl : l₁ = l₂ := Sum.inr.inj hcomp
            subst hl
            cases b₁ <;> cases b₂ <;> simp_all [reg]
      isTree_regionComponentGraph := by
        classical
        let G := regionComponentGraphAux D (Fin 2) reg
        change G.IsTree
        rw [SimpleGraph.isTree_iff_connected_and_card]
        let l₀ : Fin D.crossinglessComponentCount := ⟨0, by omega⟩
        have hl_uniq (l : Fin D.crossinglessComponentCount) : l = l₀ := Fin.ext (by omega)
        refine ⟨?_, ?_⟩
        · refine ⟨fun u v ↦ ?_⟩
          have hreach0 (w : DiagramComponent D ⊕ Fin 2) : G.Reachable w (.inr 0) := by
            rcases w with (o | l) | r
            · exact o.inductionOn fun x ↦ x.elim0
            · have ha : G.Adj (.inl (.inr l)) (.inr 0) := ⟨.inr (l, false), rfl, rfl⟩
              exact ha.reachable
            · fin_cases r
              · exact .refl _
              · have h1 : G.Adj (.inr 1) (.inl (.inr l₀)) := ⟨.inr (l₀, true), rfl, rfl⟩
                have h2 : G.Adj (.inl (.inr l₀)) (.inr 0) := ⟨.inr (l₀, false), rfl, rfl⟩
                exact h1.reachable.trans h2.reachable
          exact (hreach0 u).trans (hreach0 v).symm
        · have hEmpty : IsEmpty D.toPermutationTriple.MonodromyOrbit :=
            ⟨Quotient.ind fun x ↦ x.elim0⟩
          let toEdge (b : Bool) : Sym2 (DiagramComponent D ⊕ Fin 2) :=
            s(.inl (.inr l₀), .inr (if b then 1 else 0))
          have htoEdge_mem (b : Bool) : toEdge b ∈ G.edgeSet := by
            cases b
            · exact ⟨.inr (l₀, false), rfl, rfl⟩
            · exact ⟨.inr (l₀, true), rfl, rfl⟩
          have htoEdge_inj : Function.Injective toEdge := by
            intro a b h
            rw [Sym2.eq_iff] at h
            rcases h with ⟨_, hr⟩ | ⟨hc, _⟩
            · cases a <;> cases b <;> simp_all
            · exact absurd hc Sum.inl_ne_inr
          have hpre (u : Sym2 (DiagramComponent D ⊕ Fin 2)) (hu : u ∈ G.edgeSet) :
              ∃ b : Bool, toEdge b = u := by
            induction u using Sym2.ind with | _ a b
            rw [SimpleGraph.mem_edgeSet] at hu
            rcases a with c₁ | r₁ <;> rcases b with c₂ | r₂
            · exact absurd hu (by simp [G, regionComponentGraphAux])
            · obtain ⟨lf, rfl, rfl⟩ := hu
              rcases lf with f | ⟨l₁, b₁⟩
              · exact (Quotient.out f).elim0
              · obtain rfl := hl_uniq l₁
                refine ⟨b₁, ?_⟩
                cases b₁ <;> rfl
            · obtain ⟨lf, rfl, rfl⟩ := hu
              rcases lf with f | ⟨l₁, b₁⟩
              · exact (Quotient.out f).elim0
              · obtain rfl := hl_uniq l₁
                refine ⟨b₁, ?_⟩
                cases b₁ <;> exact Sym2.eq_swap
            · exact absurd hu (by simp [G, regionComponentGraphAux])
          let f : Bool → G.edgeSet := fun b ↦ ⟨toEdge b, htoEdge_mem b⟩
          have hbij : Function.Bijective f :=
            ⟨fun _ _ h ↦ htoEdge_inj (congrArg Subtype.val h),
              fun ⟨u, hu⟩ ↦ let ⟨b, hb⟩ := hpre u hu; ⟨b, Subtype.ext hb⟩⟩
          have hcardE : Nat.card G.edgeSet = 2 := by
            rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card,
              Fintype.card_bool]
          have hcardV : Nat.card (DiagramComponent D ⊕ Fin 2) = 3 := by
            rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum,
              ← Nat.card_eq_fintype_card, Nat.card_of_isEmpty, Fintype.card_fin,
              Fintype.card_fin, hc0]
          rw [hcardE, hcardV]
    }
  · have hcc := (D.componentCount_eq_one_iff_of_pos (Nat.pos_of_ne_zero hn)).mp hKnot
    have hconn := D.isConnected_toPermutationTriple_of_crossingComponentCount_eq_one hcc.1
    have := hconn.isPretransitive
    have : Nonempty (Fin (4 * n)) := ⟨⟨0, by omega⟩⟩
    have hsub : Subsingleton D.toPermutationTriple.MonodromyOrbit :=
      Finite.card_le_one_iff_subsingleton.mp
        (by rw [TauCeti.MulAction.card_orbitRelQuotient_eq_one])
    let c₀ : D.toPermutationTriple.MonodromyOrbit := Quotient.mk _ ⟨0, by omega⟩
    have hc_uniq (c : D.toPermutationTriple.MonodromyOrbit) : c = c₀ := hsub.elim c c₀
    let reg : LocalFace D → D.Face
      | .inl f => f
      | .inr (l, _) => Fin.elim0 (hcc.2 ▸ l)
    refine {
      code := D
      isPlanar := hPlanar
      Region := D.Face
      regionOfLocal := reg
      injective_on_component := fun x y _ hreg ↦ by
        rcases x with f₁ | ⟨l₁, _⟩
        · rcases y with f₂ | ⟨l₂, _⟩
          · exact congrArg Sum.inl hreg
          · exact Fin.elim0 (hcc.2 ▸ l₂)
        · exact Fin.elim0 (hcc.2 ▸ l₁)
      isTree_regionComponentGraph := by
        classical
        let G := regionComponentGraphAux D D.Face reg
        change G.IsTree
        rw [SimpleGraph.isTree_iff_connected_and_card]
        refine ⟨?_, ?_⟩
        · have : Nonempty (DiagramComponent D ⊕ D.Face) := ⟨.inl (.inl c₀)⟩
          refine ⟨fun u v ↦ ?_⟩
          have hreach (w : DiagramComponent D ⊕ D.Face) : G.Reachable w (.inl (.inl c₀)) := by
            rcases w with (o | l) | f
            · rw [hc_uniq o]
            · exact Fin.elim0 (hcc.2 ▸ l)
            · exact SimpleGraph.Adj.reachable ⟨.inl f, congrArg Sum.inl (hc_uniq _), rfl⟩
          exact (hreach u).trans (hreach v).symm
        · let toEdge (f : D.Face) : Sym2 (DiagramComponent D ⊕ D.Face) :=
            s(.inl (.inl c₀), .inr f)
          have htoEdge_mem (f : D.Face) : toEdge f ∈ G.edgeSet :=
            ⟨.inl f, congrArg Sum.inl (hc_uniq _), rfl⟩
          have htoEdge_inj : Function.Injective toEdge := by
            intro f₁ f₂ h
            rw [Sym2.eq_iff] at h
            rcases h with ⟨_, hr⟩ | ⟨hc, _⟩
            · exact Sum.inr.inj hr
            · exact absurd hc Sum.inl_ne_inr
          have hpre (u : Sym2 (DiagramComponent D ⊕ D.Face)) (hu : u ∈ G.edgeSet) :
              ∃ f : D.Face, toEdge f = u := by
            induction u using Sym2.ind with | _ a b
            rw [SimpleGraph.mem_edgeSet] at hu
            rcases a with c₁ | r₁ <;> rcases b with c₂ | r₂
            · exact absurd hu (by simp [G, regionComponentGraphAux])
            · obtain ⟨lf, rfl, rfl⟩ := hu
              rcases lf with f | ⟨l, _⟩
              · refine ⟨f, ?_⟩
                dsimp only [toEdge, reg]
                rcases h : localFaceComponent D (.inl f) with o | l
                · rw [hc_uniq o]
                · exact Fin.elim0 (hcc.2 ▸ l)
              · exact Fin.elim0 (hcc.2 ▸ l)
            · obtain ⟨lf, rfl, rfl⟩ := hu
              rcases lf with f | ⟨l, _⟩
              · refine ⟨f, ?_⟩
                dsimp only [toEdge, reg]
                rw [Sym2.eq_swap]
                rcases h : localFaceComponent D (.inl f) with o | l
                · rw [hc_uniq o]
                · exact Fin.elim0 (hcc.2 ▸ l)
              · exact Fin.elim0 (hcc.2 ▸ l)
            · exact absurd hu (by simp [G, regionComponentGraphAux])
          let f : D.Face → G.edgeSet := fun d ↦ ⟨toEdge d, htoEdge_mem d⟩
          have hbij : Function.Bijective f :=
            ⟨fun _ _ h ↦ htoEdge_inj (congrArg Subtype.val h),
              fun ⟨u, hu⟩ ↦ let ⟨d, hd⟩ := hpre u hu; ⟨d, Subtype.ext hd⟩⟩
          have hcardE : Nat.card G.edgeSet = n + 2 := by
            rw [← Nat.card_congr (Equiv.ofBijective f hbij), D.card_face,
              (D.isPlanar_iff_faceCount_eq_of_isConnected hconn).mp hPlanar]
          have hcardV : Nat.card (DiagramComponent D ⊕ D.Face) = n + 3 := by
            rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum,
              ← Nat.card_eq_fintype_card, TauCeti.MulAction.card_orbitRelQuotient_eq_one,
              Fintype.card_fin, hcc.2, D.card_face_eq_faceCount,
              (D.isPlanar_iff_faceCount_eq_of_isConnected hconn).mp hPlanar]
            omega
          rw [hcardE, hcardV]
    }

theorem isKnotDiagram_ofPlanarKnot {n : ℕ} (D : PDCode n) (hPlanar : D.IsPlanar)
    (hKnot : D.componentCount = 1) :
    (ofPlanarKnot D hPlanar hKnot).IsKnotDiagram := by
  rw [isKnotDiagram_iff]
  by_cases hn : n = 0
  · subst hn; simp [ofPlanarKnot, hKnot]
  · simp [ofPlanarKnot, hn, hKnot]

/-! #### Crossings, corners, reducibility, incidence, adjacency, and dual graph -/

/-- The ambient $S^2$-region in corner `s` (counterclockwise from slot `s` to slot `s + 1`) at
crossing `v` of `L`. -/
def cornerRegion {n : ℕ} (L : PlanarLinkDiagram n) (v : Fin n) (s : Fin 4) : L.Region :=
  L.regionOfLocal (.inl (L.code.face (L.code.crossing v s)))

theorem cornerRegion_def {n : ℕ} (L : PlanarLinkDiagram n) (v : Fin n) (s : Fin 4) :
    L.cornerRegion v s = L.regionOfLocal (.inl (L.code.face (L.code.crossing v s))) := rfl

/-- Crossing `v` of `L` is **reducible** when opposite corners around `v` lie in the same region. -/
def IsReducibleCrossing {n : ℕ} (L : PlanarLinkDiagram n) (v : Fin n) : Prop :=
  L.code.IsNugatoryCrossing v

theorem isReducibleCrossing_def {n : ℕ} (L : PlanarLinkDiagram n) (v : Fin n) :
    L.IsReducibleCrossing v = L.code.IsNugatoryCrossing v := rfl

/-- Crossing `v` of `L` is **irreducible** when it is not reducible. -/
def IsIrreducibleCrossing {n : ℕ} (L : PlanarLinkDiagram n) (v : Fin n) : Prop :=
  ¬ L.IsReducibleCrossing v

theorem isIrreducibleCrossing_def {n : ℕ} (L : PlanarLinkDiagram n) (v : Fin n) :
    L.IsIrreducibleCrossing v = ¬ L.IsReducibleCrossing v := rfl

/-- A diagram is **reduced** when every crossing is irreducible. -/
def IsReduced {n : ℕ} (L : PlanarLinkDiagram n) : Prop :=
  L.code.IsReduced

theorem isReduced_def {n : ℕ} (L : PlanarLinkDiagram n) :
    L.IsReduced = L.code.IsReduced := rfl

theorem isReduced_iff {n : ℕ} {L : PlanarLinkDiagram n} :
    L.IsReduced ↔ ∀ v : Fin n, L.IsIrreducibleCrossing v := by
  rw [isReduced_def, PDCode.isReduced_iff]
  rfl

theorem cornerRegion_eq_iff_face_eq {n : ℕ} (L : PlanarLinkDiagram n)
    {v : Fin n} {s t : Fin 4} :
    L.cornerRegion v s = L.cornerRegion v t ↔
      L.code.face (L.code.crossing v s) = L.code.face (L.code.crossing v t) := by
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg (fun f ↦ L.regionOfLocal (.inl f)) h⟩
  have hcomp : localFaceComponent L.code (.inl (L.code.face (L.code.crossing v s))) =
      localFaceComponent L.code (.inl (L.code.face (L.code.crossing v t))) := by
    simp only [localFaceComponent_inl_face, Sum.inl.injEq, Quotient.eq]
    obtain ⟨k, hk⟩ := (L.code.crossingIndex_eq_iff_sameCycle_crossingRotation
      (L.code.crossing v s) (L.code.crossing v t)).mp (by simp)
    exact ⟨⟨L.code.crossingRotation ^ (-k),
      zpow_mem L.code.crossingRotation_mem_monodromyGroup (-k)⟩, by
      change (L.code.crossingRotation ^ (-k)) (L.code.crossing v t) = L.code.crossing v s
      rw [← hk, ← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]⟩
  exact Sum.inl.inj (L.injective_on_component _ _ hcomp h)

theorem isReducibleCrossing_iff_cornerRegion {n : ℕ} (L : PlanarLinkDiagram n) (v : Fin n) :
    L.IsReducibleCrossing v ↔
      L.cornerRegion v 0 = L.cornerRegion v 2 ∨ L.cornerRegion v 1 = L.cornerRegion v 3 := by
  rw [isReducibleCrossing_def, PDCode.isNugatoryCrossing_iff, L.cornerRegion_eq_iff_face_eq,
    L.cornerRegion_eq_iff_face_eq]

theorem cornerRegion_succ_ne {n : ℕ} (L : PlanarLinkDiagram n) (v : Fin n) (s : Fin 4) :
    L.cornerRegion v s ≠ L.cornerRegion v (s + 1) := by
  rw [ne_eq, L.cornerRegion_eq_iff_face_eq]
  have hfp : L.code.face (L.code.crossing v s) =
      L.code.face (L.code.edgePair.val (L.code.crossing v (s + 1))) := by
    rw [← L.code.face_facePerm (L.code.crossing v s), PDCode.facePerm_apply,
      L.code.crossingRotation_apply_crossing]
  rw [hfp]
  exact Ne.symm (face_ne_face_edgePair_of_isPlanar_general L.isPlanar _)

theorem not_both_opposite_cornerRegion_eq {n : ℕ} (L : PlanarLinkDiagram n) (v : Fin n) :
    ¬ (L.cornerRegion v 0 = L.cornerRegion v 2 ∧ L.cornerRegion v 1 = L.cornerRegion v 3) := by
  rw [L.cornerRegion_eq_iff_face_eq, L.cornerRegion_eq_iff_face_eq]
  exact not_both_nugatory_of_isPlanar L.isPlanar v

/-- At an irreducible crossing `v`, the four corner regions are pairwise distinct. -/
theorem injective_cornerRegion_of_isIrreducibleCrossing {n : ℕ} {L : PlanarLinkDiagram n}
    {v : Fin n} (hirr : L.IsIrreducibleCrossing v) :
    Function.Injective (L.cornerRegion v) := by
  have hirr' := mt (L.isReducibleCrossing_iff_cornerRegion v).mpr hirr
  rw [not_or] at hirr'
  have h01 : L.cornerRegion v 0 ≠ L.cornerRegion v 1 := L.cornerRegion_succ_ne v 0
  have h12 : L.cornerRegion v 1 ≠ L.cornerRegion v 2 := L.cornerRegion_succ_ne v 1
  have h23 : L.cornerRegion v 2 ≠ L.cornerRegion v 3 := L.cornerRegion_succ_ne v 2
  have h30 : L.cornerRegion v 3 ≠ L.cornerRegion v 0 := L.cornerRegion_succ_ne v 3
  intro s t hst
  fin_cases s <;> fin_cases t
  · rfl
  · exact absurd hst h01
  · exact absurd hst hirr'.1
  · exact absurd hst.symm h30
  · exact absurd hst.symm h01
  · rfl
  · exact absurd hst h12
  · exact absurd hst hirr'.2
  · exact absurd hst.symm hirr'.1
  · exact absurd hst.symm h12
  · rfl
  · exact absurd hst h23
  · exact absurd hst h30
  · exact absurd hst.symm hirr'.2
  · exact absurd hst.symm h23
  · rfl

/-- The unique region touching a reducible crossing `v` from two opposite corners (defined
canonically on all crossings, and characterized when `L.IsReducibleCrossing v`). -/
noncomputable def doubleRegion {n : ℕ} (L : PlanarLinkDiagram n) (v : Fin n) : L.Region :=
  if L.cornerRegion v 0 = L.cornerRegion v 2 then L.cornerRegion v 0 else L.cornerRegion v 1

theorem doubleRegion_def {n : ℕ} (L : PlanarLinkDiagram n) (v : Fin n) :
    L.doubleRegion v =
      if L.cornerRegion v 0 = L.cornerRegion v 2 then L.cornerRegion v 0
      else L.cornerRegion v 1 := rfl

/-- At a reducible crossing `v`, `doubleRegion L v` appears at two opposite corners `s` and
`s + 2`, while the other two corners `s + 1` and `s + 3` hold two distinct single-side regions
not equal to `doubleRegion L v`. -/
theorem exists_slot_doubleRegion {n : ℕ} {L : PlanarLinkDiagram n} {v : Fin n}
    (hred : L.IsReducibleCrossing v) :
    ∃ s : Fin 4,
      L.cornerRegion v s = L.doubleRegion v ∧
      L.cornerRegion v (s + 2) = L.doubleRegion v ∧
      L.cornerRegion v (s + 1) ≠ L.doubleRegion v ∧
      L.cornerRegion v (s + 3) ≠ L.doubleRegion v ∧
      L.cornerRegion v (s + 1) ≠ L.cornerRegion v (s + 3) := by
  classical
  have hnot := L.not_both_opposite_cornerRegion_eq v
  rcases (L.isReducibleCrossing_iff_cornerRegion v).mp hred with h02 | h13
  · have hdr : L.doubleRegion v = L.cornerRegion v 0 := by
      rw [doubleRegion_def]
      split_ifs
      rfl
    refine ⟨0, ?_, ?_, ?_, ?_, ?_⟩
    · exact hdr.symm
    · rw [hdr]; exact h02.symm
    · rw [hdr]; exact (L.cornerRegion_succ_ne v 0).symm
    · rw [hdr]; exact L.cornerRegion_succ_ne v 3
    · exact fun h ↦ hnot ⟨h02, h⟩
  · have hne02 : L.cornerRegion v 0 ≠ L.cornerRegion v 2 := fun h ↦ hnot ⟨h, h13⟩
    have hdr : L.doubleRegion v = L.cornerRegion v 1 := by
      rw [doubleRegion_def]
      split_ifs with h
      · exact absurd h hne02
      · rfl
    refine ⟨1, ?_, ?_, ?_, ?_, ?_⟩
    · exact hdr.symm
    · rw [hdr]; exact h13.symm
    · rw [hdr]; exact (L.cornerRegion_succ_ne v 1).symm
    · rw [hdr]; exact L.cornerRegion_succ_ne v 0
    · exact fun h ↦ hne02 h.symm

/-- Vertex `v` is incident to region `r` when `r` appears in at least one corner of `v`. -/
def VertexIncidentRegion {n : ℕ} (L : PlanarLinkDiagram n) (v : Fin n) (r : L.Region) : Prop :=
  ∃ s : Fin 4, L.cornerRegion v s = r

theorem vertexIncidentRegion_def {n : ℕ} (L : PlanarLinkDiagram n) (v : Fin n) (r : L.Region) :
    L.VertexIncidentRegion v r = ∃ s : Fin 4, L.cornerRegion v s = r := rfl

@[grind =]
theorem vertexIncidentRegion_iff {n : ℕ} {L : PlanarLinkDiagram n} {v : Fin n} {r : L.Region} :
    L.VertexIncidentRegion v r ↔ ∃ s : Fin 4, L.cornerRegion v s = r := Iff.rfl

/-- The unordered pair of regions bounding an edge `e : DiagramEdge L.code`. -/
def edgeRegions {n : ℕ} (L : PlanarLinkDiagram n) (e : DiagramEdge L.code) : Sym2 L.Region :=
  match e with
  | .inl e' => Quotient.lift
      (fun h ↦ s(L.regionOfLocal (.inl (L.code.face h)),
        L.regionOfLocal (.inl (L.code.face (L.code.edgePair.val h)))))
      (fun x y hxy ↦ by
        rcases (L.code.edge_eq_edge_iff x y).mp (Quotient.sound hxy) with rfl | rfl
        · rfl
        · rw [L.code.edgePair.apply_apply]; exact Sym2.eq_swap)
      e'
  | .inr l => s(L.regionOfLocal (.inr (l, false)), L.regionOfLocal (.inr (l, true)))

@[simp]
theorem edgeRegions_inl_edge {n : ℕ} (L : PlanarLinkDiagram n) (h : Fin (4 * n)) :
    L.edgeRegions (.inl (L.code.edge h)) =
      s(L.regionOfLocal (.inl (L.code.face h)),
        L.regionOfLocal (.inl (L.code.face (L.code.edgePair.val h)))) := rfl

@[simp]
theorem edgeRegions_inr {n : ℕ} (L : PlanarLinkDiagram n)
    (l : Fin L.code.crossinglessComponentCount) :
    L.edgeRegions (.inr l) =
      s(L.regionOfLocal (.inr (l, false)), L.regionOfLocal (.inr (l, true))) := rfl

/-- The two regions separated by any edge of a planar link diagram are distinct. -/
theorem edgeRegions_not_isDiag {n : ℕ} (L : PlanarLinkDiagram n) (e : DiagramEdge L.code) :
    ¬ (L.edgeRegions e).IsDiag := by
  rcases e with e' | l
  · obtain ⟨h, rfl⟩ := L.code.edge_surjective e'
    rw [edgeRegions_inl_edge, Sym2.mk_isDiag_iff]
    intro heq
    have hcomp : localFaceComponent L.code (.inl (L.code.face h)) =
        localFaceComponent L.code (.inl (L.code.face (L.code.edgePair.val h))) := by
      simp only [localFaceComponent_inl_face, Sum.inl.injEq, Quotient.eq]
      exact ⟨⟨L.code.edgePair.val, L.code.edgePair_mem_monodromyGroup⟩,
        L.code.edgePair.apply_apply h⟩
    have hface := Sum.inl.inj (L.injective_on_component _ _ hcomp heq)
    exact face_ne_face_edgePair_of_isPlanar_general L.isPlanar h hface
  · rw [edgeRegions_inr, Sym2.mk_isDiag_iff]
    intro heq
    have h := L.injective_on_component (.inr (l, false)) (.inr (l, true)) rfl heq
    cases h

/-- Edge `e` is incident to region `r` when `r` is one of the two regions bounding `e`. -/
def EdgeIncidentRegion {n : ℕ} (L : PlanarLinkDiagram n) (e : DiagramEdge L.code)
    (r : L.Region) : Prop :=
  r ∈ L.edgeRegions e

theorem edgeIncidentRegion_def {n : ℕ} (L : PlanarLinkDiagram n) (e : DiagramEdge L.code)
    (r : L.Region) :
    L.EdgeIncidentRegion e r = (r ∈ L.edgeRegions e) := rfl

/-- Two regions `r₁` and `r₂` are **adjacent** when there is an edge bounding both. -/
def RegionAdj {n : ℕ} (L : PlanarLinkDiagram n) (r₁ r₂ : L.Region) : Prop :=
  ∃ e : DiagramEdge L.code, L.edgeRegions e = s(r₁, r₂)

theorem regionAdj_def {n : ℕ} (L : PlanarLinkDiagram n) (r₁ r₂ : L.Region) :
    L.RegionAdj r₁ r₂ = ∃ e : DiagramEdge L.code, L.edgeRegions e = s(r₁, r₂) := rfl

theorem regionAdj_irrefl {n : ℕ} (L : PlanarLinkDiagram n) (r : L.Region) :
    ¬ L.RegionAdj r r := by
  rintro ⟨e, he⟩
  exact L.edgeRegions_not_isDiag e (he ▸ Sym2.mk_isDiag_iff.mpr rfl)

theorem regionAdj_symm {n : ℕ} (L : PlanarLinkDiagram n) {r₁ r₂ : L.Region}
    (h : L.RegionAdj r₁ r₂) : L.RegionAdj r₂ r₁ := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, he.trans Sym2.eq_swap⟩

/-- Consecutive corners `s` and `s + 1` at crossing `v` are separated by the arc at slot
`s + 1`, hence are adjacent regions. -/
theorem regionAdj_cornerRegion_succ {n : ℕ} (L : PlanarLinkDiagram n) (v : Fin n) (s : Fin 4) :
    L.RegionAdj (L.cornerRegion v s) (L.cornerRegion v (s + 1)) := by
  refine ⟨.inl (L.code.edge (L.code.crossing v (s + 1))), ?_⟩
  rw [edgeRegions_inl_edge, Sym2.eq_swap]
  have hfp : L.code.face (L.code.edgePair.val (L.code.crossing v (s + 1))) =
      L.code.face (L.code.crossing v s) := by
    rw [← L.code.face_facePerm (L.code.crossing v s), PDCode.facePerm_apply,
      L.code.crossingRotation_apply_crossing]
  rw [hfp, cornerRegion_def, cornerRegion_def]

/-- Edge `e` is incident to crossing `v` when at least one slot of `v` belongs to `e`. -/
def EdgeIncidentVertex {n : ℕ} (L : PlanarLinkDiagram n) (e : DiagramEdge L.code)
    (v : Fin n) : Prop :=
  ∃ s : Fin 4, e = .inl (L.code.edge (L.code.crossing v s))

/-- Two edges are **adjacent** when they are incident to a common crossing `v`. -/
def EdgeAdj {n : ℕ} (L : PlanarLinkDiagram n) (e₁ e₂ : DiagramEdge L.code) : Prop :=
  ∃ v : Fin n, L.EdgeIncidentVertex e₁ v ∧ L.EdgeIncidentVertex e₂ v

/-- The **dual graph** of `L` on its region set `L.Region`: regions are adjacent iff they share
a boundary edge. -/
def dualGraph {n : ℕ} (L : PlanarLinkDiagram n) : SimpleGraph L.Region where
  Adj := L.RegionAdj
  symm := ⟨fun _ _ ↦ L.regionAdj_symm⟩
  loopless := ⟨L.regionAdj_irrefl⟩

theorem dualGraph_adj {n : ℕ} (L : PlanarLinkDiagram n) {r₁ r₂ : L.Region} :
    L.dualGraph.Adj r₁ r₂ ↔ L.RegionAdj r₁ r₂ := Iff.rfl

/-- Every planar link diagram has a connected dual graph on $S^2$. -/
theorem dualGraph_connected {n : ℕ} (L : PlanarLinkDiagram n) :
    L.dualGraph.Connected := by
  have hcomp_reach : ∀ lf₁ lf₂ : LocalFace L.code,
      localFaceComponent L.code lf₁ = localFaceComponent L.code lf₂ →
        L.dualGraph.Reachable (L.regionOfLocal lf₁) (L.regionOfLocal lf₂) := by
    intro lf₁ lf₂ hcomp
    rcases lf₁ with f₁ | ⟨l₁, b₁⟩ <;> rcases lf₂ with f₂ | ⟨l₂, b₂⟩
    · obtain ⟨h₁, rfl⟩ := L.code.face_surjective f₁
      obtain ⟨h₂, rfl⟩ := L.code.face_surjective f₂
      simp only [localFaceComponent_inl_face, Sum.inl.injEq, Quotient.eq] at hcomp
      obtain ⟨⟨g, hg⟩, rfl⟩ := hcomp
      rw [← PermutationTriple.closure_pair_eq_monodromyGroup, PDCode.toPermutationTriple_σ0,
        PDCode.toPermutationTriple_σ1] at hg
      have hwalk (g : Perm (Fin (4 * n)))
          (hg : g ∈ Subgroup.closure {L.code.crossingRotation, L.code.edgePair.val}) :
          ∀ h : Fin (4 * n), L.dualGraph.Reachable
            (L.regionOfLocal (.inl (L.code.face h)))
            (L.regionOfLocal (.inl (L.code.face (g h)))) := by
        induction hg using Subgroup.closure_induction with
        | mem u hu =>
          intro h
          rcases hu with rfl | rfl
          · have hr : L.regionOfLocal (.inl (L.code.face (L.code.crossingRotation h))) =
                L.cornerRegion (L.code.crossingIndex h) (L.code.slotIndex h + 1) := by
              rw [cornerRegion_def, ← L.code.crossingRotation_apply_crossing,
                L.code.crossing_crossingIndex_slotIndex]
            have hl : L.regionOfLocal (.inl (L.code.face h)) =
                L.cornerRegion (L.code.crossingIndex h) (L.code.slotIndex h) := by
              rw [cornerRegion_def, L.code.crossing_crossingIndex_slotIndex]
            rw [hl, hr]
            exact SimpleGraph.Adj.reachable (L.dualGraph_adj.mpr (L.regionAdj_cornerRegion_succ
              (L.code.crossingIndex h) (L.code.slotIndex h)))
          · exact SimpleGraph.Adj.reachable (L.dualGraph_adj.mpr
              ⟨.inl (L.code.edge h), L.edgeRegions_inl_edge h⟩)
        | one => intro h; exact .refl _
        | mul a b _ _ iha ihb =>
          intro h; rw [Perm.mul_apply]; exact (ihb h).trans (iha (b h))
        | inv a _ iha =>
          intro h; simpa using (iha (a⁻¹ h)).symm
      exact (hwalk g hg h₂).symm
    · simp only [localFaceComponent_inr] at hcomp
      exact absurd hcomp Sum.inl_ne_inr
    · simp only [localFaceComponent_inr] at hcomp
      exact absurd hcomp Sum.inr_ne_inl
    · simp only [localFaceComponent_inr] at hcomp
      obtain rfl : l₁ = l₂ := Sum.inr.inj hcomp
      cases b₁ <;> cases b₂
      · exact .refl _
      · exact SimpleGraph.Adj.reachable (L.dualGraph_adj.mpr ⟨.inr l₁, L.edgeRegions_inr l₁⟩)
      · exact (SimpleGraph.Adj.reachable
          (L.dualGraph_adj.mpr ⟨.inr l₁, L.edgeRegions_inr l₁⟩)).symm
      · exact .refl _
  have hrc_reach : ∀ {u v : DiagramComponent L.code ⊕ L.Region},
      L.regionComponentGraph.Adj u v →
        ∀ r₁ r₂ : L.Region,
          (u = .inr r₁ ∨ ∃ lf, u = .inl (localFaceComponent L.code lf) ∧
            L.regionOfLocal lf = r₁) →
          (v = .inr r₂ ∨ ∃ lf, v = .inl (localFaceComponent L.code lf) ∧
            L.regionOfLocal lf = r₂) →
          L.dualGraph.Reachable r₁ r₂ := by
    intro u v hadj r₁ r₂ hu hv
    rcases u with c₁ | a₁ <;> rcases v with c₂ | a₂
    · exact absurd hadj (by simp [regionComponentGraph, regionComponentGraphAux])
    · rw [regionComponentGraph_adj_inl_inr] at hadj
      obtain ⟨lf, rfl, rfl⟩ := hadj
      rcases hu with h | ⟨lf₁, hc₁, rfl⟩
      · exact absurd h Sum.inl_ne_inr
      · rcases hv with h | ⟨_, h, _⟩
        · obtain rfl := Sum.inr.inj h
          exact hcomp_reach lf₁ lf (Sum.inl.inj hc₁).symm
        · exact absurd h Sum.inr_ne_inl
    · rw [regionComponentGraph_adj_inr_inl] at hadj
      obtain ⟨lf, rfl, rfl⟩ := hadj
      rcases hu with h | ⟨_, h, _⟩
      · obtain rfl := Sum.inr.inj h
        rcases hv with h' | ⟨lf₂, hc₂, rfl⟩
        · exact absurd h' Sum.inl_ne_inr
        · exact hcomp_reach lf lf₂ (Sum.inl.inj hc₂)
      · exact absurd h Sum.inr_ne_inl
    · exact absurd hadj (by simp [regionComponentGraph, regionComponentGraphAux])
  have : Nonempty L.Region := L.nonempty_region
  refine ⟨fun r₁ r₂ ↦ ?_⟩
  obtain ⟨w⟩ := L.isTree_regionComponentGraph.connected (.inr r₁) (.inr r₂)
  have haux : ∀ {u v : DiagramComponent L.code ⊕ L.Region}
      (p : L.regionComponentGraph.Walk u v) (x y : L.Region),
      (u = .inr x ∨ ∃ lf, u = .inl (localFaceComponent L.code lf) ∧
        L.regionOfLocal lf = x) →
      (v = .inr y ∨ ∃ lf, v = .inl (localFaceComponent L.code lf) ∧
        L.regionOfLocal lf = y) →
      L.dualGraph.Reachable x y := by
    intro u v p
    induction p with
    | nil =>
      intro x y hx hy
      rcases hx with rfl | ⟨lf₁, rfl, rfl⟩ <;> rcases hy with hy | ⟨lf₂, h2, rfl⟩
      · obtain rfl := Sum.inr.inj hy; exact .refl _
      · exact absurd h2 Sum.inr_ne_inl
      · exact absurd hy Sum.inl_ne_inr
      · exact hcomp_reach lf₁ lf₂ (Sum.inl.inj h2)
    | @cons a b c hadj p ih =>
      intro x y hx hy
      have hb : ∃ z : L.Region, b = .inr z ∨
          ∃ lf, b = .inl (localFaceComponent L.code lf) ∧ L.regionOfLocal lf = z := by
        rcases b with comp | r
        · obtain ⟨lf, hlf⟩ : ∃ lf, localFaceComponent L.code lf = comp := by
            rcases comp with o | l
            · obtain ⟨h, rfl⟩ := Quotient.mk_surjective o
              exact ⟨.inl (L.code.face h), localFaceComponent_inl_face L.code h⟩
            · exact ⟨.inr (l, false), rfl⟩
          exact ⟨L.regionOfLocal lf, .inr ⟨lf, congrArg Sum.inl hlf.symm, rfl⟩⟩
        · exact ⟨r, .inl rfl⟩
      obtain ⟨z, hz⟩ := hb
      exact (hrc_reach hadj x z hx hz).trans (ih z y hz hy)
  exact haux w r₁ r₂ (.inl rfl) (.inl rfl)

/-- At a reducible crossing `v`, the two single-side regions `cornerRegion v (s + 1)` and
`cornerRegion v (s + 3)` cannot be adjacent anywhere in `L` (their separating loop through `v`
disconnects $S^2$). -/
theorem not_regionAdj_singleSide_of_isReducibleCrossing {n : ℕ} {L : PlanarLinkDiagram n}
    {v : Fin n} {s : Fin 4}
    (hs0 : L.cornerRegion v s = L.cornerRegion v (s + 2))
    (hs1 : L.cornerRegion v (s + 1) ≠ L.cornerRegion v (s + 3)) :
    ¬ L.RegionAdj (L.cornerRegion v (s + 1)) (L.cornerRegion v (s + 3)) := by
  classical
  rintro ⟨e, he⟩
  have hface_eq : L.code.face (L.code.crossing v s) = L.code.face (L.code.crossing v (s + 2)) :=
    (L.cornerRegion_eq_iff_face_eq).mp hs0
  let a := L.code.crossing v s
  let b := L.code.crossing v (s + 2)
  let c := L.code.crossing v (s + 1)
  let d := L.code.crossing v (s + 3)
  have hab : a ≠ b := fun h ↦ by
    have := (L.code.crossing_eq_crossing_iff.mp h).2; revert this; fin_cases s <;> decide
  let ρ' : Perm (Fin (4 * n)) := L.code.crossingRotation * Equiv.swap a b
  let H' := Subgroup.closure ({ρ', L.code.edgePair.val} : Set (Perm (Fin (4 * n))))
  have hρ_same : L.code.crossingRotation.SameCycle a b :=
    ⟨2, by
      rw [zpow_ofNat, L.code.crossingRotation_sq]; exact L.code.crossingTurn_apply_crossing v s⟩
  have horb_ρ' : orbitCount ρ' = n + 1 := by
    rw [orbitCount_mul_swap_of_sameCycle hab hρ_same, L.code.orbitCount_crossingRotation]
  have horb_f' : orbitCount (L.code.edgePair.val * ρ') = L.code.faceCount + 1 := by
    have hmul : L.code.edgePair.val * ρ' = L.code.facePerm * Equiv.swap a b := by
      rw [← mul_assoc, ← PDCode.facePerm_def]
    rw [hmul, orbitCount_mul_swap_of_sameCycle hab (L.code.face_eq_face_iff.mp hface_eq),
      ← PDCode.faceCount_def]
  have hbound := ρ'.orbitCount_add_orbitCount_add_orbitCount_mul_le L.code.edgePair.val
  have hfc := (L.code.isPlanar_iff_faceCount_eq).mp L.isPlanar
  rw [horb_ρ', L.code.orbitCount_edgePair, horb_f', Nat.card_eq_fintype_card,
    Fintype.card_fin] at hbound
  have hρ'_mem : ρ' ∈ H' := Subgroup.subset_closure (by simp)
  have hα_mem : L.code.edgePair.val ∈ H' := Subgroup.subset_closure (by simp)
  have hs21 : s + 2 + 1 = s + 3 := by fin_cases s <;> decide
  have hnot_orb : d ∉ MulAction.orbit H' c := by
    intro hcd
    have hcd_mk : (Quotient.mk (MulAction.orbitRel H' (Fin (4 * n))) d) = Quotient.mk _ c :=
      Quotient.sound hcd
    have hbd : L.code.crossingRotation b = d := by
      change L.code.crossingRotation (L.code.crossing v (s + 2)) = L.code.crossing v (s + 3)
      rw [L.code.crossingRotation_apply_crossing, hs21]
    have ha_d : ρ' a = d := by
      rw [Perm.mul_apply, Equiv.swap_apply_left]; exact hbd
    have hb_c : ρ' b = c := by
      rw [Perm.mul_apply, Equiv.swap_apply_right]; exact L.code.crossingRotation_apply_crossing v s
    have hρ_mk (z : Fin (4 * n)) :
        (Quotient.mk (MulAction.orbitRel H' (Fin (4 * n))) (L.code.crossingRotation z)) =
          Quotient.mk _ z := by
      by_cases hza : z = a
      · subst hza
        rw [show L.code.crossingRotation a = c from L.code.crossingRotation_apply_crossing v s]
        exact hcd_mk.symm.trans (Quotient.sound ⟨⟨ρ', hρ'_mem⟩, ha_d⟩)
      by_cases hzb : z = b
      · subst hzb; rw [hbd]; exact hcd_mk.trans (Quotient.sound ⟨⟨ρ', hρ'_mem⟩, hb_c⟩)
      have hρz : L.code.crossingRotation z = ρ' z := by
        simp [ρ', Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hza hzb]
      rw [hρz]; exact Quotient.sound ⟨⟨ρ', hρ'_mem⟩, rfl⟩
    have hα_mk (z : Fin (4 * n)) :
        (Quotient.mk (MulAction.orbitRel H' (Fin (4 * n))) (L.code.edgePair.val z)) =
          Quotient.mk _ z :=
      Quotient.sound ⟨⟨L.code.edgePair.val, hα_mem⟩, rfl⟩
    have h_le : Nat.card (MulAction.orbitRel.Quotient H' (Fin (4 * n))) ≤
        Nat.card L.code.toPermutationTriple.MonodromyOrbit :=
      card_orbitRel_quotient_le_of_monodromy L.code H' hρ_mk hα_mk
    dsimp [H'] at h_le; omega
  have hfp_sw_mem : L.code.facePerm * Equiv.swap a b ∈ H' := by
    rw [show L.code.facePerm * Equiv.swap a b = L.code.edgePair.val * ρ' by
      rw [← mul_assoc, ← PDCode.facePerm_def]]
    exact mul_mem hα_mem hρ'_mem
  have hface_fp_sw {z w : Fin (4 * n)} (hzw : L.code.face z = L.code.face w)
      (hza : L.code.face z ≠ L.code.face a) : w ∈ MulAction.orbit H' z := by
    have hzb : L.code.face z ≠ L.code.face b := by
      change L.code.face z ≠ L.code.face (L.code.crossing v (s + 2)); rw [← hface_eq]; exact hza
    have hpow_eq (k : ℕ) : ((L.code.facePerm * Equiv.swap a b) ^ k) z =
        (L.code.facePerm ^ k) z := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ih]
        have hfk : L.code.face ((L.code.facePerm ^ k) z) = L.code.face z :=
          L.code.face_eq_face_iff.mpr (SameCycle.symm ⟨k, by simp⟩)
        have hna : (L.code.facePerm ^ k) z ≠ a := fun h ↦ hza (hfk.symm.trans (congrArg _ h))
        have hnb : (L.code.facePerm ^ k) z ≠ b := fun h ↦ hzb (hfk.symm.trans (congrArg _ h))
        simp [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hna hnb]
    obtain ⟨k, hk⟩ := (L.code.face_eq_face_iff.mp hzw).exists_nat_pow_eq
    exact ⟨⟨(L.code.facePerm * Equiv.swap a b) ^ k, pow_mem hfp_sw_mem k⟩, (hpow_eq k).trans hk⟩
  have hca : L.code.face c ≠ L.code.face a := by
    have hfa : L.code.face a = L.code.face (L.code.edgePair.val c) := by
      rw [← L.code.face_facePerm a, PDCode.facePerm_apply]
      congr 2; exact L.code.crossingRotation_apply_crossing v s
    rw [hfa]; exact face_ne_face_edgePair_of_isPlanar_general L.isPlanar c
  have hda : L.code.face d ≠ L.code.face a := by
    have hbd : L.code.crossingRotation b = d := by
      change L.code.crossingRotation (L.code.crossing v (s + 2)) = L.code.crossing v (s + 3)
      rw [L.code.crossingRotation_apply_crossing, hs21]
    have hfb : L.code.face b = L.code.face (L.code.edgePair.val d) := by
      rw [← L.code.face_facePerm b, PDCode.facePerm_apply, hbd]
    rw [show L.code.face a = L.code.face b from hface_eq, hfb]
    exact face_ne_face_edgePair_of_isPlanar_general L.isPlanar d
  have hedge_H' (x y : Fin (4 * n)) (hxy : L.regionOfLocal (.inl (L.code.face x)) =
      L.regionOfLocal (.inl (L.code.face y)))
      (hcomp : localFaceComponent L.code (.inl (L.code.face x)) =
        localFaceComponent L.code (.inl (L.code.face y))) :
      L.code.face x = L.code.face y :=
    Sum.inl.inj (L.injective_on_component _ _ hcomp hxy)
  have hcd_orb : Quotient.mk (MulAction.orbitRel L.code.toPermutationTriple.monodromyGroup _)
      d = Quotient.mk _ c := by
    obtain ⟨k, hk⟩ := (L.code.crossingIndex_eq_iff_sameCycle_crossingRotation c d).mp
      (by simp [c, d])
    exact Quotient.sound ⟨⟨L.code.crossingRotation ^ k,
      zpow_mem L.code.crossingRotation_mem_monodromyGroup k⟩, hk⟩
  let r₁ := L.cornerRegion v (s + 1)
  let r₃ := L.cornerRegion v (s + 3)
  let c_v : DiagramComponent L.code := .inl (Quotient.mk _ c)
  have hr_ne : r₁ ≠ r₃ := hs1
  have hadj_v1 : L.regionComponentGraph.Adj (.inl c_v) (.inr r₁) :=
    ⟨.inl (L.code.face c), localFaceComponent_inl_face L.code c, rfl⟩
  have hadj_v3 : L.regionComponentGraph.Adj (.inl c_v) (.inr r₃) :=
    ⟨.inl (L.code.face d), by simp [c_v, hcd_orb], rfl⟩
  have hacyc : L.regionComponentGraph.IsAcyclic := L.isTree_regionComponentGraph.isAcyclic
  have hcycle4 : ∀ (c' : DiagramComponent L.code) (hc' : c_v ≠ c')
      (h1 : L.regionComponentGraph.Adj (.inl c') (.inr r₁))
      (h3 : L.regionComponentGraph.Adj (.inl c') (.inr r₃)), False := by
    intro c' hc' h1 h3
    let cyc : L.regionComponentGraph.Walk (.inl c_v) (.inl c_v) :=
      .cons hadj_v1 (.cons h1.symm (.cons h3 (.cons hadj_v3.symm .nil)))
    refine hacyc cyc ?_
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨?_, by simp [cyc], by simp [cyc, hc'.symm, hr_ne]⟩
    simp [cyc, hc', hc'.symm, hr_ne]
  rcases e with e' | l
  · obtain ⟨h, rfl⟩ := L.code.edge_surjective e'
    rw [edgeRegions_inl_edge, Sym2.eq_iff] at he
    have hα_orb : Quotient.mk (MulAction.orbitRel L.code.toPermutationTriple.monodromyGroup _)
        (L.code.edgePair.val h) = Quotient.mk _ h :=
      Quotient.sound ⟨⟨L.code.edgePair.val, L.code.edgePair_mem_monodromyGroup⟩, rfl⟩
    have hc_orb : Quotient.mk (MulAction.orbitRel L.code.toPermutationTriple.monodromyGroup _) h =
        Quotient.mk _ c := by
      by_contra hne
      let c_h : DiagramComponent L.code := .inl (Quotient.mk _ h)
      refine hcycle4 c_h (fun hh ↦ hne (Sum.inl.inj hh).symm) ?_ ?_
      · rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ⟨.inl (L.code.face h), localFaceComponent_inl_face L.code h, h1⟩
        · exact ⟨.inl (L.code.face (L.code.edgePair.val h)), by simp [c_h, hα_orb], h2⟩
      · rcases he with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact ⟨.inl (L.code.face (L.code.edgePair.val h)), by simp [c_h, hα_orb], h2⟩
        · exact ⟨.inl (L.code.face h), localFaceComponent_inl_face L.code h, h1⟩
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hf1 := hedge_H' h c h1 (by simp [hc_orb])
      have hf2 := hedge_H' (L.code.edgePair.val h) d h2 (by simp [hα_orb, hc_orb, hcd_orb])
      have ho1 : h ∈ MulAction.orbit H' c := hface_fp_sw hf1.symm hca
      have ho2 : L.code.edgePair.val h ∈ MulAction.orbit H' h :=
        ⟨⟨L.code.edgePair.val, hα_mem⟩, rfl⟩
      have ho3 : d ∈ MulAction.orbit H' (L.code.edgePair.val h) := by
        refine hface_fp_sw hf2 ?_; rw [hf2]; exact hda
      exact hnot_orb (MulAction.mem_orbit_trans ho3 (MulAction.mem_orbit_trans ho2 ho1))
    · have hf1 := hedge_H' h d h1 (by simp [hc_orb, hcd_orb])
      have hf2 := hedge_H' (L.code.edgePair.val h) c h2 (by simp [hα_orb, hc_orb])
      have ho1 : h ∈ MulAction.orbit H' d := hface_fp_sw hf1.symm hda
      have ho2 : L.code.edgePair.val h ∈ MulAction.orbit H' h :=
        ⟨⟨L.code.edgePair.val, hα_mem⟩, rfl⟩
      have ho3 : c ∈ MulAction.orbit H' (L.code.edgePair.val h) := by
        refine hface_fp_sw hf2 ?_; rw [hf2]; exact hca
      exact hnot_orb (MulAction.mem_orbit_symm.mp
        (MulAction.mem_orbit_trans ho3 (MulAction.mem_orbit_trans ho2 ho1)))
  · rw [edgeRegions_inr, Sym2.eq_iff] at he
    refine hcycle4 (.inr l) Sum.inl_ne_inr ?_ ?_
    · rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact ⟨.inr (l, false), rfl, h1⟩
      · exact ⟨.inr (l, true), rfl, h2⟩
    · rcases he with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact ⟨.inr (l, true), rfl, h2⟩
      · exact ⟨.inr (l, false), rfl, h1⟩

end PlanarLinkDiagram

end PlanarLinkDiagrams

end Papers.arxiv_2205_03200
