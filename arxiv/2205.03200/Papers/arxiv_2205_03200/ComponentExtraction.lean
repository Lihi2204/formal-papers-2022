module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Batal, Neslihan Gügümcü, "K-color
   region select game", arXiv:2205.03200 (v1), https://arxiv.org/abs/2205.03200. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_03200.Game

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.ZMod.Basic
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Combinatorics.PermutationTriple.EulerCharacteristic
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Section 5 Component Extraction (`orbitSubPDCode` and `componentKnotDiagram`)

This module extracts the planar sub-diagram on each monodromy orbit of a planar link diagram `L`,
constructs its injective region embedding `componentRegionEmb` preserving corners, region adjacency,
and dual-graph distances, and restricts `GameVersion` and `IsNullPattern` to single components,
under standard Lean axioms.

## Main declarations

* `orbitCrossingCount`, `orbitCrossingEmb`, `orbitHalfEdgeEmb`, `orbitSubPDCode`,
  `PlanarLinkDiagram.ofConnectedPlanar`, `componentKnotDiagram`, `componentRegionEmb`,
  `componentRegionEmb_regionAdj_iff`, `componentRegionEmb_dualGraph_dist`,
  `GameVersion.componentRestrict`, `isNullPattern_componentRestrict`.

## Source correspondence

* `region_select2.tex`, Section 5:
  extraction of connected components on the same ambient dual-graph distances and restriction of
  null patterns.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_03200

open Equiv Equiv.Perm Finset TauCeti

/-! ### Component extraction (`orbitSubPDCode` and `componentKnotDiagram`) -/

section ComponentExtraction

/-- Crossings of `D : PDCode n` belonging to monodromy orbit `o`. -/
abbrev OrbitCrossings {n : ℕ} (D : PDCode n) (o : D.toPermutationTriple.MonodromyOrbit) : Type :=
  {v : Fin n // Quotient.mk _ (D.crossing v 0) = o}

/-- Half-edges of `D : PDCode n` belonging to monodromy orbit `o`. -/
abbrev OrbitHalfEdges {n : ℕ} (D : PDCode n) (o : D.toPermutationTriple.MonodromyOrbit) : Type :=
  {h : Fin (4 * n) // Quotient.mk _ h = o}

/-- Number of crossings in monodromy orbit `o` of `D`. -/
noncomputable def orbitCrossingCount {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) : ℕ :=
  Nat.card (OrbitCrossings D o)

/-- Equivalence numbering the crossings in monodromy orbit `o`. -/
noncomputable def orbitCrossingEquiv {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) :
    OrbitCrossings D o ≃ Fin (orbitCrossingCount D o) :=
  Finite.equivFin (OrbitCrossings D o)

/-- Canonical embedding of the crossings of orbit `o` into `Fin n`. -/
noncomputable def orbitCrossingEmb {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) : Fin (orbitCrossingCount D o) → Fin n :=
  fun i ↦ ((orbitCrossingEquiv D o).symm i).1

theorem orbitCrossingEmb_injective {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) :
    Function.Injective (orbitCrossingEmb D o) := by
  intro i j hij
  exact (orbitCrossingEquiv D o).symm.injective (Subtype.ext hij)

theorem mk_crossing_eq_of_mem_orbit {n : ℕ} (D : PDCode n)
    {v : Fin n} (s : Fin 4) :
    (Quotient.mk (MulAction.orbitRel D.toPermutationTriple.monodromyGroup (Fin (4 * n)))
      (D.crossing v s)) = Quotient.mk _ (D.crossing v 0) := by
  obtain ⟨k, hk⟩ := (D.crossingIndex_eq_iff_sameCycle_crossingRotation
    (D.crossing v s) (D.crossing v 0)).mp (by simp)
  exact Quotient.sound ⟨⟨D.crossingRotation ^ (-k),
    zpow_mem D.crossingRotation_mem_monodromyGroup (-k)⟩, by
    change (D.crossingRotation ^ (-k)) (D.crossing v 0) = D.crossing v s
    rw [← hk, ← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]⟩

theorem mk_crossing_orbitCrossingEmb {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) (i : Fin (orbitCrossingCount D o)) (s : Fin 4) :
    (Quotient.mk (MulAction.orbitRel D.toPermutationTriple.monodromyGroup (Fin (4 * n)))
      (D.crossing (orbitCrossingEmb D o i) s)) = o :=
  (mk_crossing_eq_of_mem_orbit D s).trans ((orbitCrossingEquiv D o).symm i).2

theorem orbitCrossingCount_pos {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) : 0 < orbitCrossingCount D o := by
  obtain ⟨h, rfl⟩ := Quotient.mk_surjective o
  have hv : Quotient.mk (MulAction.orbitRel D.toPermutationTriple.monodromyGroup (Fin (4 * n)))
      (D.crossing (D.crossingIndex h) 0) = Quotient.mk _ h := by
    rw [← mk_crossing_eq_of_mem_orbit D (D.slotIndex h), D.crossing_crossingIndex_slotIndex h]
  have _ : Nonempty (OrbitCrossings D (Quotient.mk _ h)) := ⟨⟨D.crossingIndex h, hv⟩⟩
  exact Nat.card_pos

/-- Canonical bijection between `Fin (4 * orbitCrossingCount D o)` and `OrbitHalfEdges D o`. -/
noncomputable def orbitHalfEdgeEquiv {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) :
    Fin (4 * orbitCrossingCount D o) ≃ OrbitHalfEdges D o where
  toFun x :=
    let p := (PDCode.crossingSlotEquiv (orbitCrossingCount D o)).symm x
    ⟨D.crossing (orbitCrossingEmb D o p.1) p.2, mk_crossing_orbitCrossingEmb D o p.1 p.2⟩
  invFun h :=
    PDCode.crossingSlotEquiv (orbitCrossingCount D o)
      (orbitCrossingEquiv D o ⟨D.crossingIndex h.1, by
        rw [← mk_crossing_eq_of_mem_orbit D (D.slotIndex h.1), D.crossing_crossingIndex_slotIndex]
        exact h.2⟩,
        D.slotIndex h.1)
  left_inv x := by
    obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv (orbitCrossingCount D o)).surjective x
    simp only [Equiv.symm_apply_apply, D.crossingIndex_crossing, D.slotIndex_crossing]
    have hsub : (⟨orbitCrossingEmb D o i, mk_crossing_orbitCrossingEmb D o i 0⟩ :
        OrbitCrossings D o) = (orbitCrossingEquiv D o).symm i := Subtype.ext rfl
    rw [hsub, Equiv.apply_symm_apply]
  right_inv h := by
    apply Subtype.ext
    simp only [Equiv.symm_apply_apply]
    rw [orbitCrossingEmb, Equiv.symm_apply_apply]
    exact D.crossing_crossingIndex_slotIndex h.1

/-- Canonical injective embedding of half-edges of orbit `o` into `Fin (4 * n)`. -/
noncomputable def orbitHalfEdgeEmb {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) :
    Fin (4 * orbitCrossingCount D o) → Fin (4 * n) :=
  fun x ↦ (orbitHalfEdgeEquiv D o x).1

theorem orbitHalfEdgeEmb_injective {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) :
    Function.Injective (orbitHalfEdgeEmb D o) := by
  intro x y hxy
  exact (orbitHalfEdgeEquiv D o).injective (Subtype.ext hxy)

@[simp]
theorem orbitHalfEdgeEmb_crossingSlotEquiv {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit)
    (i : Fin (orbitCrossingCount D o)) (s : Fin 4) :
    orbitHalfEdgeEmb D o (PDCode.crossingSlotEquiv (orbitCrossingCount D o) (i, s)) =
      D.crossing (orbitCrossingEmb D o i) s := by
  simp [orbitHalfEdgeEmb, orbitHalfEdgeEquiv]

theorem mk_orbitHalfEdgeEmb {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) (x : Fin (4 * orbitCrossingCount D o)) :
    (Quotient.mk (MulAction.orbitRel D.toPermutationTriple.monodromyGroup (Fin (4 * n)))
      (orbitHalfEdgeEmb D o x)) = o :=
  (orbitHalfEdgeEquiv D o x).2

theorem exists_orbitHalfEdgeEmb_eq_of_mk_eq {n : ℕ} (D : PDCode n)
    {o : D.toPermutationTriple.MonodromyOrbit} {h : Fin (4 * n)}
    (hh : Quotient.mk (MulAction.orbitRel D.toPermutationTriple.monodromyGroup (Fin (4 * n))) h =
      o) :
    ∃ x : Fin (4 * orbitCrossingCount D o), orbitHalfEdgeEmb D o x = h :=
  ⟨(orbitHalfEdgeEquiv D o).symm ⟨h, hh⟩,
    congrArg Subtype.val ((orbitHalfEdgeEquiv D o).apply_symm_apply ⟨h, hh⟩)⟩

theorem edgePair_mem_orbitHalfEdges {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) {h : Fin (4 * n)}
    (hh : Quotient.mk (MulAction.orbitRel D.toPermutationTriple.monodromyGroup (Fin (4 * n))) h =
      o) :
    Quotient.mk (MulAction.orbitRel D.toPermutationTriple.monodromyGroup (Fin (4 * n)))
      (D.edgePair.val h) = o := by
  have he : (Quotient.mk _ (D.edgePair.val h) : D.toPermutationTriple.MonodromyOrbit) =
      Quotient.mk _ h :=
    Quotient.sound ⟨⟨D.edgePair.val, D.edgePair_mem_monodromyGroup⟩, rfl⟩
  exact he.trans hh

/-- The `PDCode` restricted to a single monodromy orbit `o` of `D`. -/
noncomputable def orbitSubPDCode {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) : PDCode (orbitCrossingCount D o) where
  halfEdge := 1
  edgePair := PerfectMatching.congr (orbitHalfEdgeEquiv D o).symm
    (PerfectMatching.mk
      (D.edgePair.val.subtypePerm fun h ↦ by
        constructor
        · intro hh
          simpa using edgePair_mem_orbitHalfEdges D o hh
        · intro hh
          exact edgePair_mem_orbitHalfEdges D o hh)
      (fun h ↦ Subtype.ext (D.edgePair.apply_apply h.1))
      (fun h heq ↦ D.edgePair.apply_ne h.1 (congrArg Subtype.val heq)))
  crossinglessComponentCount := 0
  overPair i := D.overPair (orbitCrossingEmb D o i)

@[simp]
theorem orbitSubPDCode_halfEdge {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) : (orbitSubPDCode D o).halfEdge = 1 := rfl

@[simp]
theorem orbitSubPDCode_crossinglessComponentCount {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) :
    (orbitSubPDCode D o).crossinglessComponentCount = 0 := rfl

@[simp]
theorem orbitSubPDCode_overPair {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) (i : Fin (orbitCrossingCount D o)) :
    (orbitSubPDCode D o).overPair i = D.overPair (orbitCrossingEmb D o i) := rfl

theorem orbitSubPDCode_crossing {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) (i : Fin (orbitCrossingCount D o)) (s : Fin 4) :
    (orbitSubPDCode D o).crossing i s =
      PDCode.crossingSlotEquiv (orbitCrossingCount D o) (i, s) := by
  rw [PDCode.crossing_apply, orbitSubPDCode_halfEdge, Perm.one_apply]

theorem orbitHalfEdgeEmb_crossing {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) (i : Fin (orbitCrossingCount D o)) (s : Fin 4) :
    orbitHalfEdgeEmb D o ((orbitSubPDCode D o).crossing i s) =
      D.crossing (orbitCrossingEmb D o i) s := by
  rw [orbitSubPDCode_crossing, orbitHalfEdgeEmb_crossingSlotEquiv]

theorem orbitHalfEdgeEmb_crossingRotation {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) (x : Fin (4 * orbitCrossingCount D o)) :
    orbitHalfEdgeEmb D o ((orbitSubPDCode D o).crossingRotation x) =
      D.crossingRotation (orbitHalfEdgeEmb D o x) := by
  obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv (orbitCrossingCount D o)).surjective x
  rw [← orbitSubPDCode_crossing, PDCode.crossingRotation_apply_crossing,
    orbitHalfEdgeEmb_crossing, orbitHalfEdgeEmb_crossing, D.crossingRotation_apply_crossing]

theorem orbitHalfEdgeEmb_crossingTurn {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) (x : Fin (4 * orbitCrossingCount D o)) :
    orbitHalfEdgeEmb D o ((orbitSubPDCode D o).crossingTurn x) =
      D.crossingTurn (orbitHalfEdgeEmb D o x) := by
  obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv (orbitCrossingCount D o)).surjective x
  rw [← orbitSubPDCode_crossing, PDCode.crossingTurn_apply_crossing,
    orbitHalfEdgeEmb_crossing, orbitHalfEdgeEmb_crossing, D.crossingTurn_apply_crossing]

theorem orbitHalfEdgeEmb_edgePair {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) (x : Fin (4 * orbitCrossingCount D o)) :
    orbitHalfEdgeEmb D o ((orbitSubPDCode D o).edgePair.val x) =
      D.edgePair.val (orbitHalfEdgeEmb D o x) := by
  simp only [orbitSubPDCode, orbitHalfEdgeEmb, PerfectMatching.congr_val_apply,
    Equiv.symm_symm, Equiv.apply_symm_apply, PerfectMatching.val_mk, Perm.subtypePerm_apply]

theorem orbitHalfEdgeEmb_facePerm {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) (x : Fin (4 * orbitCrossingCount D o)) :
    orbitHalfEdgeEmb D o ((orbitSubPDCode D o).facePerm x) =
      D.facePerm (orbitHalfEdgeEmb D o x) := by
  rw [PDCode.facePerm_apply, PDCode.facePerm_apply, orbitHalfEdgeEmb_edgePair,
    orbitHalfEdgeEmb_crossingRotation]

theorem orbitHalfEdgeEmb_componentPerm {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) (x : Fin (4 * orbitCrossingCount D o)) :
    orbitHalfEdgeEmb D o ((orbitSubPDCode D o).componentPerm x) =
      D.componentPerm (orbitHalfEdgeEmb D o x) := by
  rw [PDCode.componentPerm_def, PDCode.componentPerm_def, Perm.mul_apply, Perm.mul_apply,
    orbitHalfEdgeEmb_crossingTurn, orbitHalfEdgeEmb_edgePair]

private theorem sameCycle_of_semiconj {α β : Type*} [Finite α] [Finite β]
    {f : Perm α} {g : Perm β} {ι : α → β}
    (hinj : Function.Injective ι) (hcomm : ∀ x, ι (f x) = g (ι x)) (x y : α) :
    f.SameCycle x y ↔ g.SameCycle (ι x) (ι y) := by
  have hpow (k : ℕ) (z : α) : ι ((f ^ k) z) = (g ^ k) (ι z) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, hcomm, ih]
  refine ⟨fun h ↦ let ⟨k, hk⟩ := h.exists_nat_pow_eq; ⟨k, by rw [zpow_natCast, ← hpow, hk]⟩,
    fun h ↦ let ⟨k, hk⟩ := h.exists_nat_pow_eq
    ⟨k, hinj (by rw [zpow_natCast, hpow, hk])⟩⟩

theorem isConnected_orbitSubPDCode {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) :
    (orbitSubPDCode D o).toPermutationTriple.IsConnected := by
  have hpos := orbitCrossingCount_pos D o
  rw [PermutationTriple.isConnected_iff]
  refine ⟨by omega, ⟨fun x y ↦ ?_⟩⟩
  obtain ⟨⟨g, hg⟩, hgx⟩ := Quotient.exact
    ((mk_orbitHalfEdgeEmb D o y).trans (mk_orbitHalfEdgeEmb D o x).symm)
  rw [← PermutationTriple.closure_pair_eq_monodromyGroup, PDCode.toPermutationTriple_σ0,
    PDCode.toPermutationTriple_σ1] at hg
  have hact (g : Perm (Fin (4 * n)))
      (hg : g ∈ Subgroup.closure {D.crossingRotation, D.edgePair.val}) :
      ∃ g₀ ∈ (orbitSubPDCode D o).toPermutationTriple.monodromyGroup,
        ∀ z, orbitHalfEdgeEmb D o (g₀ z) = g (orbitHalfEdgeEmb D o z) := by
    induction hg using Subgroup.closure_induction with
    | mem u hu =>
      rcases hu with rfl | rfl
      · exact ⟨_, (orbitSubPDCode D o).crossingRotation_mem_monodromyGroup,
          orbitHalfEdgeEmb_crossingRotation D o⟩
      · exact ⟨_, (orbitSubPDCode D o).edgePair_mem_monodromyGroup,
          orbitHalfEdgeEmb_edgePair D o⟩
    | one => exact ⟨1, one_mem _, fun _ ↦ rfl⟩
    | mul a b _ _ iha ihb =>
      obtain ⟨a₀, ha₀, ha⟩ := iha; obtain ⟨b₀, hb₀, hb⟩ := ihb
      exact ⟨a₀ * b₀, mul_mem ha₀ hb₀, fun z ↦ by rw [Perm.mul_apply, ha, hb, Perm.mul_apply]⟩
    | inv a _ iha =>
      obtain ⟨a₀, ha₀, ha⟩ := iha
      refine ⟨a₀⁻¹, inv_mem ha₀, fun z ↦ a.injective ?_⟩
      change a (orbitHalfEdgeEmb D o (a₀⁻¹ z)) = a (a⁻¹ (orbitHalfEdgeEmb D o z))
      rw [← ha (a₀⁻¹ z)]; simp
  obtain ⟨g₀, hg₀, hgz⟩ := hact g hg
  exact ⟨⟨g₀, hg₀⟩, orbitHalfEdgeEmb_injective D o
    (by rw [Subgroup.mk_smul, Perm.smul_def, hgz x]; exact hgx)⟩

theorem orbitHalfEdgeEmb_facePerm_sameCycle_iff {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) (x y : Fin (4 * orbitCrossingCount D o)) :
    (orbitSubPDCode D o).facePerm.SameCycle x y ↔
      D.facePerm.SameCycle (orbitHalfEdgeEmb D o x) (orbitHalfEdgeEmb D o y) :=
  sameCycle_of_semiconj (orbitHalfEdgeEmb_injective D o) (orbitHalfEdgeEmb_facePerm D o) x y

/-- Injective map from the faces of `orbitSubPDCode D o` into `D.Face`. -/
noncomputable def orbitFaceEmb {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) :
    (orbitSubPDCode D o).Face → D.Face :=
  PDCode.faceLift (orbitSubPDCode D o) (fun x ↦ D.face (orbitHalfEdgeEmb D o x)) fun _ _ hxy ↦
    D.face_eq_face_iff.mpr ((orbitHalfEdgeEmb_facePerm_sameCycle_iff D o _ _).mp hxy)

@[simp]
theorem orbitFaceEmb_face {n : ℕ} (D : PDCode n) (o : D.toPermutationTriple.MonodromyOrbit)
    (x : Fin (4 * orbitCrossingCount D o)) :
    orbitFaceEmb D o ((orbitSubPDCode D o).face x) = D.face (orbitHalfEdgeEmb D o x) :=
  PDCode.faceLift_face _ _ _ x

theorem orbitFaceEmb_injective {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) : Function.Injective (orbitFaceEmb D o) := by
  intro f₁ f₂ hf
  obtain ⟨x₁, rfl⟩ := (orbitSubPDCode D o).face_surjective f₁
  obtain ⟨x₂, rfl⟩ := (orbitSubPDCode D o).face_surjective f₂
  rw [orbitFaceEmb_face, orbitFaceEmb_face, D.face_eq_face_iff,
    ← orbitHalfEdgeEmb_facePerm_sameCycle_iff D o] at hf
  exact (orbitSubPDCode D o).face_eq_face_iff.mpr hf

theorem localFaceComponent_orbitFaceEmb {n : ℕ} (D : PDCode n)
    (o : D.toPermutationTriple.MonodromyOrbit) (f : (orbitSubPDCode D o).Face) :
    localFaceComponent D (.inl (orbitFaceEmb D o f)) = .inl o := by
  obtain ⟨x, rfl⟩ := (orbitSubPDCode D o).face_surjective f
  rw [orbitFaceEmb_face, localFaceComponent_inl_face, mk_orbitHalfEdgeEmb]

theorem exists_orbitFaceEmb_eq_of_localFaceComponent {n : ℕ} (D : PDCode n)
    {o : D.toPermutationTriple.MonodromyOrbit} {f : D.Face}
    (hf : localFaceComponent D (.inl f) = .inl o) :
    ∃ f₀ : (orbitSubPDCode D o).Face, orbitFaceEmb D o f₀ = f := by
  obtain ⟨h, rfl⟩ := D.face_surjective f
  rw [localFaceComponent_inl_face, Sum.inl.injEq] at hf
  obtain ⟨x, rfl⟩ := exists_orbitHalfEdgeEmb_eq_of_mk_eq D hf
  exact ⟨(orbitSubPDCode D o).face x, orbitFaceEmb_face D o x⟩

theorem faceCount_sum_orbitSubPDCode {n : ℕ} (D : PDCode n)
    [Fintype D.toPermutationTriple.MonodromyOrbit] :
    ∑ o : D.toPermutationTriple.MonodromyOrbit, (orbitSubPDCode D o).faceCount = D.faceCount := by
  classical
  let orbOfFace : D.Face → D.toPermutationTriple.MonodromyOrbit := fun f ↦
    match h : localFaceComponent D (.inl f) with
    | .inl o => o
    | .inr _ => False.elim (by
        obtain ⟨x, rfl⟩ := D.face_surjective f
        exact absurd (h.symm.trans (localFaceComponent_inl_face D x)) Sum.inr_ne_inl)
  have horb_eq (f : D.Face) : localFaceComponent D (.inl f) = .inl (orbOfFace f) := by
    dsimp only [orbOfFace]; split
    · assumption
    · exact False.elim (by
        rename_i l h; obtain ⟨x, rfl⟩ := D.face_surjective f
        exact absurd (h.symm.trans (localFaceComponent_inl_face D x)) Sum.inr_ne_inl)
  have hpart (o : D.toPermutationTriple.MonodromyOrbit) :
      (Finset.univ.filter fun f : D.Face ↦ orbOfFace f = o).card =
        (orbitSubPDCode D o).faceCount := by
    rw [← PDCode.card_face_eq_faceCount, ← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.ofBijective
      (fun f : (orbitSubPDCode D o).Face ↦
        (⟨orbitFaceEmb D o f, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Sum.inl.inj ((horb_eq _).symm.trans (localFaceComponent_orbitFaceEmb D o f))⟩⟩ :
          {f : D.Face // f ∈ Finset.univ.filter fun f : D.Face ↦ orbOfFace f = o}))
      ⟨fun _ _ h ↦ orbitFaceEmb_injective D o (congrArg Subtype.val h), fun ⟨f, hf⟩ ↦
        let ⟨f₀, hf₀⟩ := exists_orbitFaceEmb_eq_of_localFaceComponent D
          ((horb_eq f).trans (congrArg Sum.inl (Finset.mem_filter.mp hf).2))
        ⟨f₀, Subtype.ext hf₀⟩⟩).symm
  have hsum := Finset.card_eq_sum_card_fiberwise (f := orbOfFace) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  simp_rw [hpart, Finset.card_univ, PDCode.card_face_eq_faceCount] at hsum
  exact hsum.symm

theorem sum_orbitCrossingCount {n : ℕ} (D : PDCode n)
    [Fintype D.toPermutationTriple.MonodromyOrbit] :
    ∑ o : D.toPermutationTriple.MonodromyOrbit, orbitCrossingCount D o = n := by
  classical
  have hpart (o : D.toPermutationTriple.MonodromyOrbit) :
      (Finset.univ.filter fun v : Fin n ↦ Quotient.mk _ (D.crossing v 0) = o).card =
        orbitCrossingCount D o := by
    rw [orbitCrossingCount, Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun v ↦ ⟨v.1, (Finset.mem_filter.mp v.2).2⟩,
      fun v ↦ ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := fun v : Fin n ↦ (Quotient.mk _ (D.crossing v 0) : D.toPermutationTriple.MonodromyOrbit))
    (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  simp_rw [hpart, Finset.card_univ, Fintype.card_fin] at hsum
  exact hsum.symm

/-- Every monodromy-orbit sub-code of a planar PD-code is planar. -/
theorem isPlanar_orbitSubPDCode {n : ℕ} {D : PDCode n} (hplan : D.IsPlanar)
    (o : D.toPermutationTriple.MonodromyOrbit) : (orbitSubPDCode D o).IsPlanar := by
  classical
  let _ : Fintype D.toPermutationTriple.MonodromyOrbit :=
    Fintype.ofFinite D.toPermutationTriple.MonodromyOrbit
  have hle : ∀ o' ∈ (Finset.univ : Finset D.toPermutationTriple.MonodromyOrbit),
      (orbitSubPDCode D o').faceCount ≤ orbitCrossingCount D o' + 2 := fun o' _ ↦ by
    have := (isConnected_orbitSubPDCode D o').isPretransitive
    have hpos := orbitCrossingCount_pos D o'
    have : Nonempty (Fin (4 * orbitCrossingCount D o')) := ⟨⟨0, by omega⟩⟩
    have hfc := (orbitSubPDCode D o').faceCount_le
    rwa [TauCeti.MulAction.card_orbitRelQuotient_eq_one] at hfc
  have hsum_le :
      (∑ o' : D.toPermutationTriple.MonodromyOrbit, (orbitSubPDCode D o').faceCount) =
      ∑ o' : D.toPermutationTriple.MonodromyOrbit, (orbitCrossingCount D o' + 2) := by
    rw [faceCount_sum_orbitSubPDCode, Finset.sum_add_distrib, sum_orbitCrossingCount,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
      ← Nat.card_eq_fintype_card, (D.isPlanar_iff_faceCount_eq).mp hplan]
  exact ((orbitSubPDCode D o).isPlanar_iff_faceCount_eq_of_isConnected
    (isConnected_orbitSubPDCode D o)).mpr
    ((Finset.sum_eq_sum_iff_of_le hle).mp hsum_le o (Finset.mem_univ o))

/-- Reducedness descends to every monodromy-orbit sub-code. -/
theorem isReduced_orbitSubPDCode {n : ℕ} {D : PDCode n} (hred : D.IsReduced)
    (o : D.toPermutationTriple.MonodromyOrbit) : (orbitSubPDCode D o).IsReduced := by
  rw [PDCode.isReduced_iff] at hred ⊢
  intro i hc; apply hred (orbitCrossingEmb D o i); rw [PDCode.isNugatoryCrossing_iff] at hc ⊢
  rcases hc with h02 | h13
  · left; simpa only [orbitFaceEmb_face, orbitHalfEdgeEmb_crossing] using
      congrArg (orbitFaceEmb D o) h02
  · right; simpa only [orbitFaceEmb_face, orbitHalfEdgeEmb_crossing] using
      congrArg (orbitFaceEmb D o) h13

theorem crossingComponentCount_sum_orbitSubPDCode {n : ℕ} (D : PDCode n)
    [Fintype D.toPermutationTriple.MonodromyOrbit] :
    D.crossingComponentCount =
      ∑ o : D.toPermutationTriple.MonodromyOrbit, (orbitSubPDCode D o).crossingComponentCount := by
  classical
  have hsame (o : D.toPermutationTriple.MonodromyOrbit) :=
    sameCycle_of_semiconj (orbitHalfEdgeEmb_injective D o) (orbitHalfEdgeEmb_componentPerm D o)
  have horb_inv (o : D.toPermutationTriple.MonodromyOrbit) {x y : Fin (4 * n)}
      (hx : Quotient.mk (MulAction.orbitRel D.toPermutationTriple.monodromyGroup (Fin (4 * n)))
        x = o)
      (hxy : D.componentPerm.SameCycle x y) :
      Quotient.mk (MulAction.orbitRel D.toPermutationTriple.monodromyGroup (Fin (4 * n)))
        y = o := by
    obtain ⟨k, rfl⟩ := hxy.exists_nat_pow_eq
    have hmem : D.componentPerm ∈ D.toPermutationTriple.monodromyGroup := by
      rw [PDCode.componentPerm_def, ← D.crossingRotation_sq]
      exact mul_mem (pow_mem D.crossingRotation_mem_monodromyGroup 2) D.edgePair_mem_monodromyGroup
    have hq : Quotient.mk (MulAction.orbitRel D.toPermutationTriple.monodromyGroup (Fin (4 * n)))
        ((D.componentPerm ^ k) x) = Quotient.mk _ x :=
      Quotient.sound ⟨⟨D.componentPerm ^ k, pow_mem hmem k⟩, rfl⟩
    exact hq.trans hx
  let Q := Quotient (SameCycle.setoid D.componentPerm)
  let _ : Fintype Q := @Quotient.fintype _ _ (SameCycle.setoid D.componentPerm)
    (inferInstanceAs (DecidableRel D.componentPerm.SameCycle))
  let orbOfQ : Q → D.toPermutationTriple.MonodromyOrbit :=
    Quotient.lift (fun x ↦ Quotient.mk _ x) fun _ _ hxy ↦ (horb_inv _ rfl hxy).symm
  have hpart (o : D.toPermutationTriple.MonodromyOrbit) :
      (Finset.univ.filter fun q : Q ↦ orbOfQ q = o).card =
        orbitCount (orbitSubPDCode D o).componentPerm := by
    let Q₀ := Quotient (SameCycle.setoid (orbitSubPDCode D o).componentPerm)
    let _ : Fintype Q₀ := @Quotient.fintype _ _
      (SameCycle.setoid (orbitSubPDCode D o).componentPerm)
      (inferInstanceAs (DecidableRel (orbitSubPDCode D o).componentPerm.SameCycle))
    let f : Q₀ → {q : Q // q ∈ Finset.univ.filter fun q : Q ↦ orbOfQ q = o} :=
      Quotient.lift (fun x ↦ ⟨Quotient.mk _ (orbitHalfEdgeEmb D o x),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, mk_orbitHalfEdgeEmb D o x⟩⟩)
        fun x y hxy ↦ Subtype.ext (Quotient.sound ((hsame o x y).mp hxy))
    have hbij : Function.Bijective f := ⟨fun a b hab ↦ by
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective a; obtain ⟨y, rfl⟩ := Quotient.mk_surjective b
      exact Quotient.sound ((hsame o x y).mpr (Quotient.exact (congrArg Subtype.val hab))),
      fun ⟨q, hq⟩ ↦ by
        obtain ⟨h, rfl⟩ := Quotient.mk_surjective q
        obtain ⟨x, hx⟩ := exists_orbitHalfEdgeEmb_eq_of_mk_eq D (Finset.mem_filter.mp hq).2
        exact ⟨Quotient.mk _ x, Subtype.ext (Quotient.sound (by rw [hx]))⟩⟩
    rw [orbitCount_def, Nat.card_eq_fintype_card, Fintype.card_congr (Equiv.ofBijective f hbij),
      Fintype.card_coe]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := orbOfQ) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  simp_rw [hpart] at hsum
  have hsum' : 2 * D.crossingComponentCount =
      ∑ o : D.toPermutationTriple.MonodromyOrbit,
        2 * (orbitSubPDCode D o).crossingComponentCount := by
    rw [D.two_mul_crossingComponentCount, orbitCount_def, Nat.card_eq_fintype_card,
      ← Finset.card_univ, hsum]
    exact Finset.sum_congr rfl fun o _ ↦ (orbitSubPDCode D o).two_mul_crossingComponentCount.symm
  rw [← Finset.mul_sum] at hsum'
  omega

theorem crossingComponentCount_orbitSubPDCode_eq_one_of_eq {n : ℕ} {D : PDCode n}
    (heq : D.crossingComponentCount = Nat.card D.toPermutationTriple.MonodromyOrbit)
    (o : D.toPermutationTriple.MonodromyOrbit) :
    (orbitSubPDCode D o).componentCount = 1 := by
  classical
  let _ : Fintype D.toPermutationTriple.MonodromyOrbit :=
    Fintype.ofFinite D.toPermutationTriple.MonodromyOrbit
  have hpos : ∀ o' ∈ (Finset.univ : Finset D.toPermutationTriple.MonodromyOrbit),
      1 ≤ (orbitSubPDCode D o').crossingComponentCount := fun o' _ ↦
    PDCode.crossingComponentCount_pos _ (orbitCrossingCount_pos D o').ne'
  have hsum : ∑ o' : D.toPermutationTriple.MonodromyOrbit, 1 =
      ∑ o' : D.toPermutationTriple.MonodromyOrbit,
        (orbitSubPDCode D o').crossingComponentCount := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, ← Nat.card_eq_fintype_card,
      ← heq, crossingComponentCount_sum_orbitSubPDCode]
  have h1 := ((Finset.sum_eq_sum_iff_of_le hpos).mp hsum o (Finset.mem_univ o)).symm
  rw [PDCode.componentCount_eq, h1, orbitSubPDCode_crossinglessComponentCount, add_zero]

/-- Construct a `PlanarLinkDiagram` canonically from any connected planar `PDCode` with
no crossing-free circles and at least one crossing, taking `Region := D.Face`. -/
noncomputable def PlanarLinkDiagram.ofConnectedPlanar {m : ℕ} (D : PDCode m)
    (hm : m ≠ 0) (hPlanar : D.IsPlanar) (hConn : D.toPermutationTriple.IsConnected)
    (hc0 : D.crossinglessComponentCount = 0) : PlanarLinkDiagram m where
  code := D
  isPlanar := hPlanar
  Region := D.Face
  regionOfLocal
    | .inl f => f
    | .inr (l, _) => Fin.elim0 (hc0 ▸ l)
  injective_on_component := fun x y _ hreg ↦ by
    rcases x with f₁ | ⟨l₁, _⟩
    · rcases y with f₂ | ⟨l₂, _⟩
      · exact congrArg Sum.inl hreg
      · exact Fin.elim0 (hc0 ▸ l₂)
    · exact Fin.elim0 (hc0 ▸ l₁)
  isTree_regionComponentGraph := by
    classical
    have := hConn.isPretransitive
    have : Nonempty (Fin (4 * m)) := ⟨⟨0, by omega⟩⟩
    have hsub : Subsingleton D.toPermutationTriple.MonodromyOrbit :=
      Finite.card_le_one_iff_subsingleton.mp
        (by rw [TauCeti.MulAction.card_orbitRelQuotient_eq_one])
    let c₀ : D.toPermutationTriple.MonodromyOrbit := Quotient.mk _ ⟨0, by omega⟩
    have hc_uniq (c : D.toPermutationTriple.MonodromyOrbit) : c = c₀ := hsub.elim c c₀
    let reg : LocalFace D → D.Face
      | .inl f => f
      | .inr (l, _) => Fin.elim0 (hc0 ▸ l)
    let G := regionComponentGraphAux D D.Face reg
    change G.IsTree
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨?_, ?_⟩
    · have : Nonempty (DiagramComponent D ⊕ D.Face) := ⟨.inl (.inl c₀)⟩
      refine ⟨fun u v ↦ ?_⟩
      have hreach (w : DiagramComponent D ⊕ D.Face) : G.Reachable w (.inl (.inl c₀)) := by
        rcases w with (o | l) | f
        · rw [hc_uniq o]
        · exact Fin.elim0 (hc0 ▸ l)
        · exact SimpleGraph.Adj.reachable ⟨.inl f, congrArg Sum.inl (hc_uniq _), rfl⟩
      exact (hreach u).trans (hreach v).symm
    · let toEdge (f : D.Face) : Sym2 (DiagramComponent D ⊕ D.Face) := s(.inl (.inl c₀), .inr f)
      have htoEdge_inj : Function.Injective toEdge := fun f₁ f₂ h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, hr⟩ | ⟨hc, _⟩
        · exact Sum.inr.inj hr
        · exact absurd hc Sum.inl_ne_inr
      let f : D.Face → G.edgeSet := fun d ↦ ⟨toEdge d, ⟨.inl d, congrArg Sum.inl (hc_uniq _), rfl⟩⟩
      have hbij : Function.Bijective f := ⟨fun _ _ h ↦ htoEdge_inj (congrArg Subtype.val h),
        fun ⟨u, hu⟩ ↦ by
          induction u using Sym2.ind with | _ a b
          rw [SimpleGraph.mem_edgeSet] at hu
          rcases a with c₁ | r₁ <;> rcases b with c₂ | r₂
          · exact False.elim hu
          · obtain ⟨lf, rfl, rfl⟩ := hu
            rcases lf with fd | ⟨l, _⟩
            · refine ⟨fd, Subtype.ext ?_⟩
              dsimp only [f, toEdge, reg]
              cases h : localFaceComponent D (.inl fd) with
              | inl o => rw [hc_uniq o]
              | inr l => exact Fin.elim0 (hc0 ▸ l)
            · exact Fin.elim0 (hc0 ▸ l)
          · obtain ⟨lf, rfl, rfl⟩ := hu
            rcases lf with fd | ⟨l, _⟩
            · refine ⟨fd, Subtype.ext ?_⟩
              dsimp only [f, toEdge, reg]; rw [Sym2.eq_swap]
              cases h : localFaceComponent D (.inl fd) with
              | inl o => rw [hc_uniq o]
              | inr l => exact Fin.elim0 (hc0 ▸ l)
            · exact Fin.elim0 (hc0 ▸ l)
          · exact False.elim hu⟩
      have hcardE : Nat.card G.edgeSet = m + 2 := by
        rw [← Nat.card_congr (Equiv.ofBijective f hbij), D.card_face,
          (D.isPlanar_iff_faceCount_eq_of_isConnected hConn).mp hPlanar]
      have hcardV : Nat.card (DiagramComponent D ⊕ D.Face) = m + 3 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum,
          ← Nat.card_eq_fintype_card, TauCeti.MulAction.card_orbitRelQuotient_eq_one,
          Fintype.card_fin, hc0, D.card_face_eq_faceCount,
          (D.isPlanar_iff_faceCount_eq_of_isConnected hConn).mp hPlanar]
        omega
      rw [hcardE, hcardV]

/-- The planar component diagram associated to monodromy orbit `o` of `L : PlanarLinkDiagram n`. -/
noncomputable def componentKnotDiagram {n : ℕ} (L : PlanarLinkDiagram n)
    (o : L.code.toPermutationTriple.MonodromyOrbit) :
    PlanarLinkDiagram (orbitCrossingCount L.code o) :=
  PlanarLinkDiagram.ofConnectedPlanar (orbitSubPDCode L.code o)
    (orbitCrossingCount_pos L.code o).ne'
    (isPlanar_orbitSubPDCode L.isPlanar o)
    (isConnected_orbitSubPDCode L.code o)
    (orbitSubPDCode_crossinglessComponentCount L.code o)

@[simp]
theorem componentKnotDiagram_code {n : ℕ} (L : PlanarLinkDiagram n)
    (o : L.code.toPermutationTriple.MonodromyOrbit) :
    (componentKnotDiagram L o).code = orbitSubPDCode L.code o := rfl

theorem componentKnotDiagram_isReduced {n : ℕ} {L : PlanarLinkDiagram n} (hred : L.IsReduced)
    (o : L.code.toPermutationTriple.MonodromyOrbit) : (componentKnotDiagram L o).IsReduced :=
  isReduced_orbitSubPDCode hred o

theorem componentKnotDiagram_isKnotDiagram_of_eq {n : ℕ} {L : PlanarLinkDiagram n}
    (heq : L.code.crossingComponentCount = Nat.card L.code.toPermutationTriple.MonodromyOrbit)
    (o : L.code.toPermutationTriple.MonodromyOrbit) :
    (componentKnotDiagram L o).IsKnotDiagram :=
  crossingComponentCount_orbitSubPDCode_eq_one_of_eq heq o

/-- Canonical embedding of the regions of `componentKnotDiagram L o` into `L.Region`. -/
noncomputable def componentRegionEmb {n : ℕ} (L : PlanarLinkDiagram n)
    (o : L.code.toPermutationTriple.MonodromyOrbit) :
    (componentKnotDiagram L o).Region → L.Region :=
  fun f ↦ L.regionOfLocal (.inl (orbitFaceEmb L.code o f))

theorem componentRegionEmb_injective {n : ℕ} (L : PlanarLinkDiagram n)
    (o : L.code.toPermutationTriple.MonodromyOrbit) :
    Function.Injective (componentRegionEmb L o) := by
  intro f₁ f₂ hf
  have hcomp : localFaceComponent L.code (.inl (orbitFaceEmb L.code o f₁)) =
      localFaceComponent L.code (.inl (orbitFaceEmb L.code o f₂)) :=
    (localFaceComponent_orbitFaceEmb L.code o f₁).trans
      (localFaceComponent_orbitFaceEmb L.code o f₂).symm
  exact orbitFaceEmb_injective L.code o
    (Sum.inl.inj (L.injective_on_component _ _ hcomp hf))

theorem componentRegionEmb_cornerRegion {n : ℕ} (L : PlanarLinkDiagram n)
    (o : L.code.toPermutationTriple.MonodromyOrbit)
    (i : Fin (orbitCrossingCount L.code o)) (s : Fin 4) :
    componentRegionEmb L o ((componentKnotDiagram L o).cornerRegion i s) =
      L.cornerRegion (orbitCrossingEmb L.code o i) s := by
  change L.regionOfLocal (.inl (orbitFaceEmb L.code o
    ((orbitSubPDCode L.code o).face ((orbitSubPDCode L.code o).crossing i s)))) = _
  rw [orbitFaceEmb_face, orbitHalfEdgeEmb_crossing, PlanarLinkDiagram.cornerRegion_def]

private noncomputable def diagramEdgeComp {n : ℕ} (D : PDCode n) :
    DiagramEdge D → DiagramComponent D
  | .inl e' => .inl (Quotient.lift (fun h ↦ Quotient.mk _ h) (fun _ _ hxy ↦ by
      rcases (D.edge_eq_edge_iff _ _).mp (Quotient.sound hxy) with rfl | rfl
      · rfl
      · exact Quotient.sound ⟨⟨D.edgePair.val, D.edgePair_mem_monodromyGroup⟩, rfl⟩) e')
  | .inr l => .inr l

private theorem regionComponentGraph_adj_diagramEdgeComp {n : ℕ} (L : PlanarLinkDiagram n)
    {e : DiagramEdge L.code} {r₁ r₂ : L.Region} (he : L.edgeRegions e = s(r₁, r₂)) :
    L.regionComponentGraph.Adj (.inl (diagramEdgeComp L.code e)) (.inr r₁) ∧
    L.regionComponentGraph.Adj (.inl (diagramEdgeComp L.code e)) (.inr r₂) := by
  rcases e with e' | l
  · obtain ⟨h, rfl⟩ := L.code.edge_surjective e'
    rw [PlanarLinkDiagram.edgeRegions_inl_edge, Sym2.eq_iff] at he
    have h1' : L.regionComponentGraph.Adj (.inl (diagramEdgeComp L.code (.inl (L.code.edge h))))
        (.inr (L.regionOfLocal (.inl (L.code.face h)))) :=
      ⟨.inl (L.code.face h), by
        dsimp [diagramEdgeComp]; rw [localFaceComponent_inl_face]; rfl, rfl⟩
    have h2' : L.regionComponentGraph.Adj (.inl (diagramEdgeComp L.code (.inl (L.code.edge h))))
        (.inr (L.regionOfLocal (.inl (L.code.face (L.code.edgePair.val h))))) :=
      ⟨.inl (L.code.face (L.code.edgePair.val h)), by
        dsimp [diagramEdgeComp]; rw [localFaceComponent_inl_face]
        exact congrArg Sum.inl (Quotient.sound
          ⟨⟨L.code.edgePair.val, L.code.edgePair_mem_monodromyGroup⟩, rfl⟩), rfl⟩
    rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨ha ▸ h1', hb ▸ h2'⟩
    · exact ⟨hb ▸ h2', ha ▸ h1'⟩
  · rw [PlanarLinkDiagram.edgeRegions_inr, Sym2.eq_iff] at he
    have h1' : L.regionComponentGraph.Adj (.inl (.inr l))
        (.inr (L.regionOfLocal (.inr (l, false)))) := ⟨.inr (l, false), rfl, rfl⟩
    have h2' : L.regionComponentGraph.Adj (.inl (.inr l))
        (.inr (L.regionOfLocal (.inr (l, true)))) := ⟨.inr (l, true), rfl, rfl⟩
    rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨ha ▸ h1', hb ▸ h2'⟩
    · exact ⟨hb ▸ h2', ha ▸ h1'⟩

theorem componentRegionEmb_regionAdj_iff {n : ℕ} (L : PlanarLinkDiagram n)
    (o : L.code.toPermutationTriple.MonodromyOrbit)
    {r₁ r₂ : (componentKnotDiagram L o).Region} :
    (componentKnotDiagram L o).RegionAdj r₁ r₂ ↔
      L.RegionAdj (componentRegionEmb L o r₁) (componentRegionEmb L o r₂) := by
  constructor
  · rintro ⟨e, he⟩
    rcases e with e' | l
    · obtain ⟨x, rfl⟩ := (componentKnotDiagram L o).code.edge_surjective e'
      rw [PlanarLinkDiagram.edgeRegions_inl_edge] at he
      refine ⟨.inl (L.code.edge (orbitHalfEdgeEmb L.code o x)), ?_⟩
      rw [PlanarLinkDiagram.edgeRegions_inl_edge]
      change s(L.regionOfLocal (.inl (L.code.face (orbitHalfEdgeEmb L.code o x))),
          L.regionOfLocal (.inl (L.code.face
            (L.code.edgePair.val (orbitHalfEdgeEmb L.code o x))))) =
        s(L.regionOfLocal (.inl (orbitFaceEmb L.code o r₁)),
          L.regionOfLocal (.inl (orbitFaceEmb L.code o r₂)))
      rw [← orbitFaceEmb_face L.code o x, ← orbitHalfEdgeEmb_edgePair,
        ← orbitFaceEmb_face L.code o ((orbitSubPDCode L.code o).edgePair.val x)]
      rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1' : (orbitSubPDCode L.code o).face x = r₁ := h1
        have h2' : (orbitSubPDCode L.code o).face ((orbitSubPDCode L.code o).edgePair.val x) =
            r₂ := h2
        rw [h1', h2']
      · have h1' : (orbitSubPDCode L.code o).face x = r₂ := h1
        have h2' : (orbitSubPDCode L.code o).face ((orbitSubPDCode L.code o).edgePair.val x) =
            r₁ := h2
        rw [h1', h2', Sym2.eq_swap]
    · exact Fin.elim0 ((orbitSubPDCode_crossinglessComponentCount L.code o) ▸ l)
  · rintro ⟨e, he⟩
    let v₀ : DiagramComponent L.code ⊕ L.Region := .inl (.inl o)
    have hcomp_adj (r : (componentKnotDiagram L o).Region) :
        L.regionComponentGraph.Adj v₀ (.inr (componentRegionEmb L o r)) :=
      ⟨.inl (orbitFaceEmb L.code o r), localFaceComponent_orbitFaceEmb L.code o r, rfl⟩
    have hne : componentRegionEmb L o r₁ ≠ componentRegionEmb L o r₂ :=
      fun h ↦ L.regionAdj_irrefl _ (by rw [← h] at he; exact ⟨e, he⟩)
    have hc_eq : diagramEdgeComp L.code e = .inl o := by
      by_contra hne_c
      obtain ⟨ha1, ha2⟩ := regionComponentGraph_adj_diagramEdgeComp L he
      let cyc : L.regionComponentGraph.Walk v₀ v₀ :=
        .cons (hcomp_adj r₁) (.cons ha1.symm (.cons ha2 (.cons (hcomp_adj r₂).symm .nil)))
      have hacyc : L.regionComponentGraph.IsAcyclic := L.isTree_regionComponentGraph.isAcyclic
      refine hacyc cyc ?_
      rw [SimpleGraph.Walk.isCycle_def]
      have hne1 : Sum.inl (diagramEdgeComp L.code e) ≠ v₀ := fun h ↦ hne_c (Sum.inl.inj h)
      refine ⟨?_, by simp [cyc], by simp [cyc, hne1, hne]⟩
      simp [cyc, hne1, hne1.symm, hne]
    rcases e with e' | l
    · obtain ⟨h, rfl⟩ := L.code.edge_surjective e'
      have hh : (Quotient.mk _ h : L.code.toPermutationTriple.MonodromyOrbit) = o :=
        Sum.inl.inj hc_eq
      obtain ⟨x, rfl⟩ := exists_orbitHalfEdgeEmb_eq_of_mk_eq L.code hh
      refine ⟨.inl ((componentKnotDiagram L o).code.edge x), ?_⟩
      rw [PlanarLinkDiagram.edgeRegions_inl_edge]
      rw [PlanarLinkDiagram.edgeRegions_inl_edge, ← orbitFaceEmb_face L.code o x,
        ← orbitHalfEdgeEmb_edgePair,
        ← orbitFaceEmb_face L.code o ((orbitSubPDCode L.code o).edgePair.val x)] at he
      have h1 : componentRegionEmb L o ((componentKnotDiagram L o).regionOfLocal
          (.inl ((componentKnotDiagram L o).code.face x))) =
          L.regionOfLocal (.inl (orbitFaceEmb L.code o ((orbitSubPDCode L.code o).face x))) := rfl
      have h2 : componentRegionEmb L o ((componentKnotDiagram L o).regionOfLocal
          (.inl ((componentKnotDiagram L o).code.face
            ((componentKnotDiagram L o).code.edgePair.val x)))) =
          L.regionOfLocal (.inl (orbitFaceEmb L.code o
            ((orbitSubPDCode L.code o).face ((orbitSubPDCode L.code o).edgePair.val x)))) := rfl
      refine Sym2.eq_iff.mpr ?_
      rcases Sym2.eq_iff.mp he with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨componentRegionEmb_injective L o (h1.trans ha),
          componentRegionEmb_injective L o (h2.trans hb)⟩
      · exact Or.inr ⟨componentRegionEmb_injective L o (h1.trans ha),
          componentRegionEmb_injective L o (h2.trans hb)⟩
    · exact absurd hc_eq Sum.inr_ne_inl

/-- The region embedding `componentRegionEmb L o` preserves dual graph distances. -/
theorem componentRegionEmb_dualGraph_dist {n : ℕ} (L : PlanarLinkDiagram n)
    (o : L.code.toPermutationTriple.MonodromyOrbit)
    (r₁ r₂ : (componentKnotDiagram L o).Region) :
    L.dualGraph.dist (componentRegionEmb L o r₁) (componentRegionEmb L o r₂) =
      (componentKnotDiagram L o).dualGraph.dist r₁ r₂ := by
  classical
  let emb := componentRegionEmb L o
  let L₀ := componentKnotDiagram L o
  let T := L.regionComponentGraph
  let v₀ : DiagramComponent L.code ⊕ L.Region := .inl (.inl o)
  have hcomp_adj (r : L₀.Region) : T.Adj v₀ (.inr (emb r)) :=
    ⟨.inl (orbitFaceEmb L.code o r), localFaceComponent_orbitFaceEmb L.code o r, rfl⟩
  let InSameBranch (r : L₀.Region) (x : L.Region) : Prop :=
    ∃ p : T.Walk (.inr (emb r)) (.inr x), v₀ ∉ p.support
  have hsame_exists (x : L.Region) : ∃ r : L₀.Region, InSameBranch r x := by
    obtain ⟨w⟩ := L.isTree_regionComponentGraph.connected v₀ (.inr x)
    let q := w.toPath
    have haux : ∀ {a b : DiagramComponent L.code ⊕ L.Region} (p : T.Walk a b),
        p.IsPath → a = v₀ → b = .inr x → ∃ r : L₀.Region, InSameBranch r x := by
      intro a b p hp ha hb
      cases p with
      | nil => exact absurd (ha.symm.trans hb) Sum.inl_ne_inr
      | @cons _ u _ hadj p' =>
        subst ha hb
        have hv0 : v₀ ∉ p'.support := (List.nodup_cons.mp
          (by simpa [SimpleGraph.Walk.support_cons] using hp.support_nodup)).1
        rcases u with c | r_x
        · exact False.elim hadj
        · rw [PlanarLinkDiagram.regionComponentGraph_adj_inl_inr] at hadj
          obtain ⟨lf, hlf, rfl⟩ := hadj
          rcases lf with f | ⟨l, _⟩
          · obtain ⟨f₀, rfl⟩ := exists_orbitFaceEmb_eq_of_localFaceComponent L.code hlf
            exact ⟨f₀, p', hv0⟩
          · exact absurd hlf Sum.inr_ne_inl
    exact haux q.1 q.2 rfl rfl
  have hsame_uniq {r₁ r₂ : L₀.Region} {x : L.Region}
      (h₁ : InSameBranch r₁ x) (h₂ : InSameBranch r₂ x) : r₁ = r₂ := by
    obtain ⟨p₁, hp₁⟩ := h₁; obtain ⟨p₂, hp₂⟩ := h₂
    let p := p₁.append p₂.reverse
    have hp : v₀ ∉ p.support := by
      intro hmem
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hmem
      rcases hmem with h | h
      · exact hp₁ h
      · have hrev : v₀ ∈ p₂.reverse.support := List.mem_of_mem_tail h
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hrev
        exact hp₂ hrev
    let q := p.toPath
    let hpath1 : T.Path v₀ (.inr (emb r₁)) :=
      ⟨.cons (hcomp_adj r₁) .nil, by simp [SimpleGraph.Walk.isPath_def, v₀]⟩
    let hpath2 : T.Path v₀ (.inr (emb r₁)) :=
      ⟨.cons (hcomp_adj r₂) q.1.reverse, by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons]
        exact ⟨by simpa [SimpleGraph.Walk.support_reverse] using
          fun h ↦ hp (p.support_toPath_subset_support h), q.2.reverse.support_nodup⟩⟩
    have hlen := congrArg (fun p : T.Path v₀ (.inr (emb r₁)) ↦ p.1.length)
      ((L.isTree_regionComponentGraph.isAcyclic.subsingleton_path v₀ (.inr (emb r₁))).elim
        hpath1 hpath2)
    change (1 : ℕ) = q.1.reverse.length + 1 at hlen
    rw [SimpleGraph.Walk.length_reverse] at hlen
    exact componentRegionEmb_injective L o (Sum.inr.inj (SimpleGraph.Walk.eq_of_length_eq_zero
      (by omega : q.1.length = 0)))
  let π : L.Region → L₀.Region := fun x ↦ Classical.choose (hsame_exists x)
  have hπ_spec (x : L.Region) : InSameBranch (π x) x := Classical.choose_spec (hsame_exists x)
  have hπ_emb (r : L₀.Region) : π (emb r) = r :=
    hsame_uniq (hπ_spec (emb r)) ⟨.nil, by simp [v₀]⟩
  have hπ_adj {u v : L.Region} (hadj : L.dualGraph.Adj u v) :
      L₀.dualGraph.Adj (π u) (π v) ∨ π u = π v := by
    obtain ⟨e, he⟩ := hadj
    by_cases hc : diagramEdgeComp L.code e = .inl o
    · have hmem_emb (x : L.Region) (hx : x ∈ L.edgeRegions e) : ∃ r : L₀.Region, emb r = x := by
        rcases e with e' | l
        · obtain ⟨h, rfl⟩ := L.code.edge_surjective e'
          have hh : (Quotient.mk _ h : L.code.toPermutationTriple.MonodromyOrbit) = o :=
            Sum.inl.inj hc
          rw [PlanarLinkDiagram.edgeRegions_inl_edge, Sym2.mem_iff] at hx
          rcases hx with rfl | rfl
          · obtain ⟨x', hx'⟩ := exists_orbitHalfEdgeEmb_eq_of_mk_eq L.code hh
            exact ⟨(orbitSubPDCode L.code o).face x', by
              change L.regionOfLocal (.inl (orbitFaceEmb L.code o _)) = _
              rw [orbitFaceEmb_face, hx']⟩
          · obtain ⟨x', hx'⟩ := exists_orbitHalfEdgeEmb_eq_of_mk_eq L.code
              (edgePair_mem_orbitHalfEdges L.code o hh)
            exact ⟨(orbitSubPDCode L.code o).face x', by
              change L.regionOfLocal (.inl (orbitFaceEmb L.code o _)) = _
              rw [orbitFaceEmb_face, hx']⟩
        · exact absurd hc Sum.inr_ne_inl
      obtain ⟨ru, hru⟩ := hmem_emb u (he ▸ Sym2.mem_mk_left u v)
      obtain ⟨rv, hrv⟩ := hmem_emb v (he ▸ Sym2.mem_mk_right u v)
      rw [← hru, ← hrv, hπ_emb, hπ_emb]
      left
      rw [PlanarLinkDiagram.dualGraph_adj, componentRegionEmb_regionAdj_iff]
      change L.RegionAdj (emb ru) (emb rv)
      rw [hru, hrv]
      exact ⟨e, he⟩
    · right
      obtain ⟨hadj_u, hadj_v⟩ := regionComponentGraph_adj_diagramEdgeComp L he
      obtain ⟨p, hp⟩ := hπ_spec u
      have hne_v0 : v₀ ≠ .inl (diagramEdgeComp L.code e) := fun h ↦ hc (Sum.inl.inj h).symm
      refine hsame_uniq ⟨p.append (.cons hadj_u.symm (.cons hadj_v .nil)), fun hmem ↦ ?_⟩
        (hπ_spec v)
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hmem
      rcases hmem with h | h
      · exact hp h
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h
        · exact hne_v0 h
        · exact absurd h Sum.inl_ne_inr
  have hle₁ : L₀.dualGraph.dist r₁ r₂ ≤ L.dualGraph.dist (emb r₁) (emb r₂) := by
    obtain ⟨w, hw⟩ := (L.dualGraph_connected (emb r₁) (emb r₂)).exists_walk_length_eq_dist
    have hwalk : ∀ {u v : L.Region} (p : L.dualGraph.Walk u v),
        ∃ q : L₀.dualGraph.Walk (π u) (π v), q.length ≤ p.length := by
      intro u v p
      induction p with
      | nil => exact ⟨.nil, le_rfl⟩
      | @cons u x v hadj p ih =>
        obtain ⟨q, hq⟩ := ih
        rcases hπ_adj hadj with hadj' | heq'
        · exact ⟨.cons hadj' q, by simp; omega⟩
        · exact ⟨q.copy heq'.symm rfl, by simpa using Nat.le_succ_of_le hq⟩
    obtain ⟨q, hq⟩ := hwalk w
    exact (L₀.dualGraph.dist_le (q.copy (hπ_emb r₁) (hπ_emb r₂))).trans
      (by simpa using hq.trans hw.le)
  have hle₂ : L.dualGraph.dist (emb r₁) (emb r₂) ≤ L₀.dualGraph.dist r₁ r₂ := by
    let f : L₀.dualGraph →g L.dualGraph :=
      ⟨emb, fun h ↦ (componentRegionEmb_regionAdj_iff L o).mp h⟩
    have hed : L.dualGraph.edist (emb r₁) (emb r₂) ≤ L₀.dualGraph.edist r₁ r₂ := f.edist_le r₁ r₂
    rw [← (L₀.dualGraph_connected r₁ r₂).coe_dist_eq_edist,
      ← (L.dualGraph_connected (emb r₁) (emb r₂)).coe_dist_eq_edist] at hed
    exact Nat.cast_le.mp hed
  exact le_antisymm hle₂ hle₁

/-- Restrict a game version on `L` to the extracted component diagram `componentKnotDiagram L o`. -/
noncomputable def GameVersion.componentRestrict {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞}
    (G : GameVersion L k) (o : L.code.toPermutationTriple.MonodromyOrbit) :
    GameVersion (componentKnotDiagram L o) k where
  increment i r := G.increment (orbitCrossingEmb L.code o i) (componentRegionEmb L o r)
  zero_of_not_incident i r h := G.zero_of_not_incident _ _ fun ⟨s, hs⟩ ↦
    h ⟨s, componentRegionEmb_injective L o ((componentRegionEmb_cornerRegion L o i s).trans hs)⟩
  irreducible_spec i hirr := by
    have hirr' : L.IsIrreducibleCrossing (orbitCrossingEmb L.code o i) := fun hred ↦ hirr (by
      rw [PlanarLinkDiagram.isReducibleCrossing_iff_cornerRegion] at hred ⊢
      rcases hred with h02 | h13
      · left; rw [← componentRegionEmb_cornerRegion, ← componentRegionEmb_cornerRegion] at h02
        exact componentRegionEmb_injective L o h02
      · right; rw [← componentRegionEmb_cornerRegion, ← componentRegionEmb_cornerRegion] at h13
        exact componentRegionEmb_injective L o h13)
    obtain ⟨a, ha, ha_top, hinc⟩ := G.irreducible_spec (orbitCrossingEmb L.code o i) hirr'
    exact ⟨a, ha, ha_top, fun r ⟨s, hs⟩ ↦ hs ▸ by
      rw [componentRegionEmb_cornerRegion]; exact hinc _ ⟨s, rfl⟩⟩
  reducible_oneSide_spec i hred r hinc hne := by
    obtain ⟨s, rfl⟩ := hinc
    have hred' : L.IsReducibleCrossing (orbitCrossingEmb L.code o i) := by
      rw [PlanarLinkDiagram.isReducibleCrossing_iff_cornerRegion] at hred ⊢
      rcases hred with h02 | h13
      · left; rw [← componentRegionEmb_cornerRegion, ← componentRegionEmb_cornerRegion]
        exact congrArg _ h02
      · right; rw [← componentRegionEmb_cornerRegion, ← componentRegionEmb_cornerRegion]
        exact congrArg _ h13
    have hdr : componentRegionEmb L o ((componentKnotDiagram L o).doubleRegion i) =
        L.doubleRegion (orbitCrossingEmb L.code o i) := by
      rw [PlanarLinkDiagram.doubleRegion_def, PlanarLinkDiagram.doubleRegion_def]
      split_ifs with h1 h2 h2
      · exact componentRegionEmb_cornerRegion L o i 0
      · exact absurd (by
          rw [← componentRegionEmb_cornerRegion, ← componentRegionEmb_cornerRegion]
          exact congrArg _ h1) h2
      · exact absurd (componentRegionEmb_injective L o (by
          rw [componentRegionEmb_cornerRegion, componentRegionEmb_cornerRegion]
          exact h2)) h1
      · exact componentRegionEmb_cornerRegion L o i 1
    exact G.reducible_oneSide_spec (orbitCrossingEmb L.code o i) hred' _
      ⟨s, (componentRegionEmb_cornerRegion L o i s).symm⟩
      (hdr ▸ (componentRegionEmb_injective L o).ne hne)

theorem isNullPattern_componentRestrict {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞}
    (G : GameVersion L k) (o : L.code.toPermutationTriple.MonodromyOrbit)
    {p : PushPattern L k} (hp : IsNullPattern (gameMatrix G) p) :
    IsNullPattern (gameMatrix (G.componentRestrict o)) (p ∘ componentRegionEmb L o) := by
  classical
  rw [isNullPattern_iff] at hp ⊢
  ext i
  simp only [Matrix.mulVec, dotProduct, gameMatrix_apply, Pi.zero_apply, Function.comp_apply]
  have hrow : (∑ r' : L.Region, G.increment (orbitCrossingEmb L.code o i) r' * p r') = 0 := by
    simpa [Matrix.mulVec, dotProduct, gameMatrix_apply] using
      congrFun hp (orbitCrossingEmb L.code o i)
  dsimp only [GameVersion.componentRestrict]
  rw [← Finset.sum_image
    (f := fun r' ↦ G.increment (orbitCrossingEmb L.code o i) r' * p r')
    (g := componentRegionEmb L o) (fun _ _ _ _ h ↦ componentRegionEmb_injective L o h)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun r' _ hr' ↦ ?_).trans hrow
  have hnot : ¬ L.VertexIncidentRegion (orbitCrossingEmb L.code o i) r' := fun ⟨s, hs⟩ ↦
    hr' (Finset.mem_image.mpr ⟨(componentKnotDiagram L o).cornerRegion i s, Finset.mem_univ _,
      (componentRegionEmb_cornerRegion L o i s).trans hs⟩)
  rw [G.zero_of_not_incident _ _ hnot, zero_mul]

end ComponentExtraction

end Papers.arxiv_2205_03200
