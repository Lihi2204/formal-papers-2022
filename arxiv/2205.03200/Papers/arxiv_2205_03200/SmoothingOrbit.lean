module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Batal, Neslihan Gügümcü, "K-color
   region select game", arXiv:2205.03200 (v1), https://arxiv.org/abs/2205.03200. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_03200.ComponentExtraction
public import TauCeti.KnotTheory.PDCode.VertexResolution

import Mathlib.Tactic.FinCases
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Combinatorics.PermutationTriple.EulerCharacteristic
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Orbit & Permutation Helpers for Reducible Crossing Smoothing

This module establishes the permutation-triple orbit counting lemmas, double-corner smoothing
choice (`doubleCornerSlot`, `reducibleSmoothingChoice`, `smoothSlot`), and face-identification maps
(`smoothFaceMap`, `smooth_H'_facts`) required to smooth a reducible crossing on a planar link
diagram under standard Lean axioms.

## Main declarations

* `orbitCount_mul_eq_two_mul_card_quotient`, `card_orbitRel_quotient_collapse_le`,
  `card_regionComponentGraphAux_edgeSet`, `edgeRegionsAux`.
* `doubleCornerSlot`, `reducibleSmoothingChoice`, `smoothSlot`, `smoothPosEmb`,
  `smoothSubgroupQuotientEquiv`, `smoothFaceMap`, `smoothFaceMap_wd`, `smooth_H'_facts`.

## Source correspondence

* `region_select2.tex`, Section 3 (, lines
  356–366): local smoothing of a reducible crossing along its double-region corner pair.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_03200

open Equiv Equiv.Perm Finset TauCeti

/-! ### Smoothing a reducible crossing (`smoothReducibleCrossing`) -/

section ReducibleSmoothing

theorem orbitCount_mul_eq_two_mul_card_quotient {α : Type*} [Finite α]
    {τ₁ τ₂ : Perm α} (h1 : τ₁ * τ₁ = 1) (h2 : τ₂ * τ₂ = 1)
    (hf1 : ∀ x, τ₁ x ≠ x) (hf2 : ∀ x, τ₂ x ≠ x) :
    orbitCount (τ₁ * τ₂) =
      2 * Nat.card (MulAction.orbitRel.Quotient
        (Subgroup.closure ({τ₁, τ₂} : Set (Perm α))) α) := by
  classical
  let K := Subgroup.closure ({τ₁, τ₂} : Set (Perm α))
  let Q := Quotient (SameCycle.setoid (τ₁ * τ₂))
  let O := MulAction.orbitRel.Quotient K α
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype O := Fintype.ofFinite O
  have h1i : τ₁⁻¹ = τ₁ := (eq_inv_of_mul_eq_one_left h1).symm
  have h2i : τ₂⁻¹ = τ₂ := (eq_inv_of_mul_eq_one_left h2).symm
  have hτ1 : τ₁ ∈ K := Subgroup.subset_closure (by simp)
  have hτ2 : τ₂ ∈ K := Subgroup.subset_closure (by simp)
  have hmul : τ₁ * τ₂ ∈ K := mul_mem hτ1 hτ2
  have hconj (m : ℤ) (x : α) : τ₁ (((τ₁ * τ₂) ^ m) x) = ((τ₁ * τ₂) ^ (-m)) (τ₁ x) := by
    have hc : τ₁ * (τ₁ * τ₂) * τ₁⁻¹ = (τ₁ * τ₂)⁻¹ := by
      rw [h1i, mul_inv_rev, h1i, h2i, ← mul_assoc, h1, one_mul]
    have hpow : τ₁ * (τ₁ * τ₂) ^ m * τ₁ = (τ₁ * τ₂) ^ (-m) := by
      calc
        τ₁ * (τ₁ * τ₂) ^ m * τ₁ = τ₁ * (τ₁ * τ₂) ^ m * τ₁⁻¹ := by rw [h1i]
        _ = (τ₁ * (τ₁ * τ₂) * τ₁⁻¹) ^ m := by rw [conj_zpow]
        _ = ((τ₁ * τ₂)⁻¹) ^ m := by rw [hc]
        _ = (τ₁ * τ₂) ^ (-m) := by rw [inv_zpow, zpow_neg]
    calc
      τ₁ (((τ₁ * τ₂) ^ m) x) = (τ₁ * (τ₁ * τ₂) ^ m * τ₁) (τ₁ x) := by
        simp [Perm.mul_apply, (Perm.mul_apply τ₁ τ₁ x).symm, h1]
      _ = ((τ₁ * τ₂) ^ (-m)) (τ₁ x) := by rw [hpow]
  have hne_pair (x : α) : (Quotient.mk (SameCycle.setoid (τ₁ * τ₂)) x : Q) ≠
      Quotient.mk _ (τ₁ x) := by
    intro h
    obtain ⟨k, hk⟩ := (Quotient.exact h).exists_nat_pow_eq
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hk' : ((τ₁ * τ₂) ^ (2 * (m : ℤ))) x = τ₁ x := by
        rw [show (2 : ℤ) * (m : ℤ) = ((m + m : ℕ) : ℤ) by omega, zpow_natCast]; exact hk
      have h' := congrArg ((τ₁ * τ₂) ^ (-(m : ℤ))) hk'
      rw [← Perm.mul_apply, ← zpow_add, show -(m : ℤ) + 2 * m = m by omega,
        ← hconj (m : ℤ) x] at h'
      exact hf1 (((τ₁ * τ₂) ^ (m : ℤ)) x) h'.symm
    · have hk' : ((τ₁ * τ₂) ^ (2 * (m : ℤ) + 1)) x = τ₁ x := by
        rw [show (2 : ℤ) * (m : ℤ) + 1 = ((2 * m + 1 : ℕ) : ℤ) by omega, zpow_natCast]; exact hk
      have h' := congrArg ((τ₁ * τ₂) ^ (-(m : ℤ))) hk'
      rw [← Perm.mul_apply, ← zpow_add, show -(m : ℤ) + (2 * m + 1) = m + 1 by omega,
        ← hconj (m : ℤ) x] at h'
      have h2' := congrArg τ₁ h'
      rw [add_comm (m : ℤ) 1, zpow_one_add, Perm.mul_apply, ← Perm.mul_apply τ₁ (τ₁ * τ₂),
        ← mul_assoc, h1, one_mul, ← Perm.mul_apply τ₁ τ₁, h1, Perm.one_apply] at h2'
      exact hf2 (((τ₁ * τ₂) ^ (m : ℤ)) x) h2'
  let f : Q → O := Quotient.lift (fun x ↦ Quotient.mk _ x) fun x y hxy ↦ by
    obtain ⟨k, rfl⟩ := hxy.exists_nat_pow_eq
    symm; exact Quotient.sound ⟨⟨(τ₁ * τ₂) ^ k, pow_mem hmul k⟩, rfl⟩
  have hpart (o : O) : (Finset.univ.filter fun q : Q ↦ f q = o).card = 2 := by
    obtain ⟨x₀, rfl⟩ := Quotient.mk_surjective o
    have hset : Finset.univ.filter (fun q : Q ↦ f q = Quotient.mk _ x₀) =
        {Quotient.mk _ x₀, Quotient.mk _ (τ₁ x₀)} := by
      ext q
      obtain ⟨y, rfl⟩ := Quotient.mk_surjective q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, f, Quotient.lift_mk]
      have horb (a b : α) :
          (Quotient.mk (MulAction.orbitRel K α) a = Quotient.mk _ b) ↔ a ∈ MulAction.orbit K b :=
        Quotient.eq
      have hsame (a b : α) :
          (Quotient.mk (SameCycle.setoid (τ₁ * τ₂)) a = Quotient.mk _ b) ↔
            (τ₁ * τ₂).SameCycle a b :=
        Quotient.eq
      rw [horb, hsame, hsame]
      have hτ2_eq (w : α) : τ₂ w = τ₁ ((τ₁ * τ₂) w) := by
        rw [← Perm.mul_apply, ← mul_assoc, h1, one_mul]
      have h2conj (n : ℤ) (w : α) :
          τ₂ (((τ₁ * τ₂) ^ n) w) = ((τ₁ * τ₂) ^ (-(n + 1))) (τ₁ w) := by
        rw [hτ2_eq, ← Perm.mul_apply (τ₁ * τ₂), ← zpow_one_add, add_comm 1 n, hconj]
      have hstep1 : ∀ z, ((τ₁ * τ₂).SameCycle x₀ z ∨ (τ₁ * τ₂).SameCycle (τ₁ x₀) z) →
          ((τ₁ * τ₂).SameCycle x₀ (τ₁ z) ∨ (τ₁ * τ₂).SameCycle (τ₁ x₀) (τ₁ z)) := by
        intro z hz
        rcases hz with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · right; exact ⟨-m, (hconj m x₀).symm⟩
        · left; refine ⟨-m, ?_⟩
          rw [hconj m (τ₁ x₀), ← Perm.mul_apply τ₁ τ₁, h1, Perm.one_apply]
      have hstep2 : ∀ z, ((τ₁ * τ₂).SameCycle x₀ z ∨ (τ₁ * τ₂).SameCycle (τ₁ x₀) z) →
          ((τ₁ * τ₂).SameCycle x₀ (τ₂ z) ∨ (τ₁ * τ₂).SameCycle (τ₁ x₀) (τ₂ z)) := by
        intro z hz
        rcases hz with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · right; exact ⟨-(m + 1), (h2conj m x₀).symm⟩
        · left; refine ⟨-(m + 1), ?_⟩
          rw [h2conj m (τ₁ x₀), ← Perm.mul_apply τ₁ τ₁, h1, Perm.one_apply]
      have hinv : ∀ u ∈ K, (∀ z : α,
          ((τ₁ * τ₂).SameCycle x₀ z ∨ (τ₁ * τ₂).SameCycle (τ₁ x₀) z) →
          ((τ₁ * τ₂).SameCycle x₀ (u z) ∨ (τ₁ * τ₂).SameCycle (τ₁ x₀) (u z))) ∧
          (∀ z : α,
          ((τ₁ * τ₂).SameCycle x₀ z ∨ (τ₁ * τ₂).SameCycle (τ₁ x₀) z) →
          ((τ₁ * τ₂).SameCycle x₀ (u⁻¹ z) ∨ (τ₁ * τ₂).SameCycle (τ₁ x₀) (u⁻¹ z))) := by
        intro u hu
        induction hu using Subgroup.closure_induction with
        | mem v hv =>
          rcases hv with rfl | rfl
          · exact ⟨hstep1, fun z hz ↦ by rw [h1i]; exact hstep1 z hz⟩
          · exact ⟨hstep2, fun z hz ↦ by rw [h2i]; exact hstep2 z hz⟩
        | one => exact ⟨fun _ hz ↦ hz, fun z hz ↦ by simpa using hz⟩
        | mul a b _ _ iha ihb =>
          refine ⟨fun z hz ↦ iha.1 (b z) (ihb.1 z hz), fun z hz ↦ ?_⟩
          rw [mul_inv_rev]; exact ihb.2 (a⁻¹ z) (iha.2 z hz)
        | inv a _ iha => exact ⟨iha.2, fun z hz ↦ by simpa using iha.1 z hz⟩
      constructor
      · rintro ⟨⟨g, hg⟩, hgx⟩
        change g x₀ = y at hgx
        have hmem := (hinv g hg).1 x₀ (.inl (SameCycle.refl _ _))
        rw [hgx] at hmem
        exact hmem.imp SameCycle.symm SameCycle.symm
      · rintro (h | h)
        · obtain ⟨m, hm⟩ := h
          refine ⟨⟨(τ₁ * τ₂) ^ (-m), zpow_mem hmul (-m)⟩, ?_⟩
          change ((τ₁ * τ₂) ^ (-m)) x₀ = y
          rw [← hm, ← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]
        · obtain ⟨m, hm⟩ := h
          refine ⟨⟨(τ₁ * τ₂) ^ (-m) * τ₁, mul_mem (zpow_mem hmul (-m)) hτ1⟩, ?_⟩
          change ((τ₁ * τ₂) ^ (-m) * τ₁) x₀ = y
          rw [Perm.mul_apply, ← hm, ← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
            Perm.one_apply]
    rw [hset, Finset.card_pair (hne_pair x₀)]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  simp_rw [hpart, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card] at hsum
  rw [orbitCount_def, hsum, mul_comm]

theorem card_orbitRel_quotient_collapse_le {α : Type*} [Finite α]
    {g g' a_perm : Perm α} (c d : α)
    (hcd : (Quotient.mk (MulAction.orbitRel (Subgroup.closure ({g', a_perm} : Set (Perm α))) α) c) ≠
      Quotient.mk _ d)
    (hg : ∀ z,
      Quotient.mk (MulAction.orbitRel (Subgroup.closure ({g', a_perm} : Set (Perm α))) α) (g z) =
        Quotient.mk _ z ∨
      (Quotient.mk (MulAction.orbitRel (Subgroup.closure ({g', a_perm} : Set (Perm α))) α) (g z) =
        Quotient.mk _ c ∧
        Quotient.mk (MulAction.orbitRel (Subgroup.closure ({g', a_perm} : Set (Perm α))) α) z =
        Quotient.mk _ d) ∨
      (Quotient.mk (MulAction.orbitRel (Subgroup.closure ({g', a_perm} : Set (Perm α))) α) (g z) =
        Quotient.mk _ d ∧
        Quotient.mk (MulAction.orbitRel (Subgroup.closure ({g', a_perm} : Set (Perm α))) α) z =
        Quotient.mk _ c)) :
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure ({g', a_perm} : Set (Perm α))) α) ≤
      Nat.card (MulAction.orbitRel.Quotient
        (Subgroup.closure ({g, a_perm} : Set (Perm α))) α) + 1 := by
  classical
  let K := Subgroup.closure ({g', a_perm} : Set (Perm α))
  let H := Subgroup.closure ({g, a_perm} : Set (Perm α))
  let _ : Fintype (MulAction.orbitRel.Quotient K α) := Fintype.ofFinite _
  let _ : Fintype (MulAction.orbitRel.Quotient H α) := Fintype.ofFinite _
  let col : MulAction.orbitRel.Quotient K α → MulAction.orbitRel.Quotient K α :=
    fun q ↦ if q = Quotient.mk _ d then Quotient.mk _ c else q
  have hcol_g (z : α) : col (Quotient.mk _ (g z)) = col (Quotient.mk _ z) := by
    rcases hg z with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h]
    · dsimp only [col]; rw [h1, h2, ite_eq_right hcd, ite_eq_left rfl]
    · dsimp only [col]; rw [h1, h2, ite_eq_left rfl, ite_eq_right hcd]
  have hcol_a (z : α) : col (Quotient.mk _ (a_perm z)) = col (Quotient.mk _ z) := by
    have : Quotient.mk (MulAction.orbitRel K α) (a_perm z) = Quotient.mk _ z :=
      Quotient.sound ⟨⟨a_perm, Subgroup.subset_closure (by simp)⟩, rfl⟩
    rw [this]
  have hH_inv : ∀ u ∈ H, ∀ z : α, col (Quotient.mk _ (u z)) = col (Quotient.mk _ z) := by
    intro u hu
    induction hu using Subgroup.closure_induction with
    | mem v hv =>
      rcases hv with rfl | rfl
      · exact hcol_g
      · exact hcol_a
    | one => exact fun _ ↦ rfl
    | mul a b _ _ iha ihb => exact fun z ↦ (iha (b z)).trans (ihb z)
    | inv a _ iha => exact fun z ↦ (iha (a⁻¹ z)).symm.trans (by simp)
  let f : MulAction.orbitRel.Quotient H α → MulAction.orbitRel.Quotient K α :=
    Quotient.lift (fun z ↦ col (Quotient.mk _ z)) fun x y ⟨⟨u, hu⟩, hux⟩ ↦ by
      change u y = x at hux; rw [← hux]; exact hH_inv u hu y
  have hsub : Finset.univ.erase (Quotient.mk (MulAction.orbitRel K α) d) ⊆
      Finset.univ.image f := by
    intro q hq
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective q
    refine Finset.mem_image.mpr ⟨Quotient.mk _ z, Finset.mem_univ _, ?_⟩
    simp [f, col, (Finset.mem_erase.mp hq).1]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hcard
  have himg := hcard.trans Finset.card_image_le
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at himg
  change Nat.card (MulAction.orbitRel.Quotient
      (Subgroup.closure ({g', a_perm} : Set (Perm α))) α) - 1 ≤
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure ({g, a_perm} : Set (Perm α))) α) at himg
  omega

theorem card_regionComponentGraphAux_edgeSet {n : ℕ} (D : PDCode n) {R : Type}
    (reg : LocalFace D → R)
    (hinj : ∀ x y, localFaceComponent D x = localFaceComponent D y → reg x = reg y → x = y) :
    Nat.card (regionComponentGraphAux D R reg).edgeSet =
      D.faceCount + 2 * D.crossinglessComponentCount := by
  classical
  let G := regionComponentGraphAux D R reg
  let toEdge (lf : LocalFace D) : Sym2 (DiagramComponent D ⊕ R) :=
    s(.inl (localFaceComponent D lf), .inr (reg lf))
  have hmem (lf : LocalFace D) : toEdge lf ∈ G.edgeSet := ⟨lf, rfl, rfl⟩
  have hinjE : Function.Injective toEdge := fun x y h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨hc, hr⟩ | ⟨hc, _⟩
    · exact hinj x y (Sum.inl.inj hc) (Sum.inr.inj hr)
    · exact absurd hc Sum.inl_ne_inr
  let f : LocalFace D → G.edgeSet := fun lf ↦ ⟨toEdge lf, hmem lf⟩
  have hbij : Function.Bijective f := ⟨fun _ _ h ↦ hinjE (congrArg Subtype.val h),
    fun ⟨u, hu⟩ ↦ by
      induction u using Sym2.ind with | _ a b
      rw [SimpleGraph.mem_edgeSet] at hu
      rcases a with c₁ | r₁ <;> rcases b with c₂ | r₂
      · exact False.elim hu
      · obtain ⟨lf, rfl, rfl⟩ := hu; exact ⟨lf, rfl⟩
      · obtain ⟨lf, rfl, rfl⟩ := hu; exact ⟨lf, Subtype.ext Sym2.eq_swap⟩
      · exact False.elim hu⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_sum, Nat.card_eq_fintype_card,
    D.card_face_eq_faceCount, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card,
    Fintype.card_bool, mul_comm]

/-- Auxiliary boundary-region pair for an edge of `D` under a local-face map `reg`. -/
def edgeRegionsAux {n : ℕ} (D : PDCode n) {R : Type} (reg : LocalFace D → R) :
    DiagramEdge D → Sym2 R
  | .inl e' => Quotient.lift
      (fun h ↦ s(reg (.inl (D.face h)), reg (.inl (D.face (D.edgePair.val h)))))
      (fun x y hxy ↦ by
        rcases (D.edge_eq_edge_iff x y).mp (Quotient.sound hxy) with rfl | rfl
        · rfl
        · rw [D.edgePair.apply_apply]; exact Sym2.eq_swap)
      e'
  | .inr l => s(reg (.inr (l, false)), reg (.inr (l, true)))

@[simp]
theorem edgeRegionsAux_inl_edge {n : ℕ} (D : PDCode n) {R : Type} (reg : LocalFace D → R)
    (h : Fin (4 * n)) :
    edgeRegionsAux D reg (.inl (D.edge h)) =
      s(reg (.inl (D.face h)), reg (.inl (D.face (D.edgePair.val h)))) := rfl

@[simp]
theorem edgeRegionsAux_inr {n : ℕ} (D : PDCode n) {R : Type} (reg : LocalFace D → R)
    (l : Fin D.crossinglessComponentCount) :
    edgeRegionsAux D reg (.inr l) = s(reg (.inr (l, false)), reg (.inr (l, true))) := rfl

/-- Preferred double-region corner slot (`0` or `1`) at crossing `w`. -/
noncomputable def doubleCornerSlot {n : ℕ} (L : PlanarLinkDiagram n) (w : Fin n) : Fin 4 :=
  if L.cornerRegion w 0 = L.cornerRegion w 2 then 0 else 1

theorem doubleCornerSlot_eq_zero_or_one {n : ℕ} (L : PlanarLinkDiagram n) (w : Fin n) :
    doubleCornerSlot L w = 0 ∨ doubleCornerSlot L w = 1 := by
  dsimp only [doubleCornerSlot]; split_ifs <;> simp

theorem fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x <;> decide

/-- Boolean smoothing choice (`A` vs `B`) at reducible crossing `w` joining opposite double-region
corners along separate loops. -/
noncomputable def reducibleSmoothingChoice {n : ℕ} (L : PlanarLinkDiagram n) (w : Fin n) : Bool :=
  L.code.overPair w == decide (L.cornerRegion w 1 = L.cornerRegion w 3)

/-- Slot involution realized at crossing `w` by smoothing along `reducibleSmoothingChoice L w`. -/
noncomputable def smoothSlot {n : ℕ} (L : PlanarLinkDiagram n) (w : Fin n) : Perm (Fin 4) :=
  PDCode.slotSmoothing (bif reducibleSmoothingChoice L w then L.code.overPair w
    else !L.code.overPair w)

theorem smoothSlot_def {n : ℕ} (L : PlanarLinkDiagram n) (w : Fin n) :
    smoothSlot L w = PDCode.slotSmoothing
      (bif reducibleSmoothingChoice L w then L.code.overPair w else !L.code.overPair w) :=
  rfl

theorem smoothSlot_eq_decide {n : ℕ} (L : PlanarLinkDiagram n) (w : Fin n) :
    smoothSlot L w = PDCode.slotSmoothing (decide (L.cornerRegion w 1 = L.cornerRegion w 3)) := by
  dsimp only [smoothSlot, reducibleSmoothingChoice]
  cases L.code.overPair w <;> cases decide (L.cornerRegion w 1 = L.cornerRegion w 3) <;> rfl

theorem reducible_smoothing_facts {n : ℕ} {L : PlanarLinkDiagram n} {w : Fin n}
    (hw : L.IsReducibleCrossing w) :
    let s₀ := doubleCornerSlot L w
    let S := smoothSlot L w
    L.cornerRegion w s₀ = L.doubleRegion w ∧
    L.cornerRegion w (s₀ + 2) = L.doubleRegion w ∧
    L.cornerRegion w (s₀ + 1) ≠ L.doubleRegion w ∧
    L.cornerRegion w (s₀ + 3) ≠ L.doubleRegion w ∧
    L.cornerRegion w (s₀ + 1) ≠ L.cornerRegion w (s₀ + 3) ∧
    S s₀ = s₀ + 3 ∧ S (s₀ + 3) = s₀ ∧
    S (s₀ + 2) = s₀ + 1 ∧ S (s₀ + 1) = s₀ + 2 ∧
    (∀ m : Fin 4, (m = 0 ∨ m = S 0) ↔ (m = s₀ ∨ m = s₀ + 3)) ∧
    (∀ m : Fin 4, (m = 2 ∨ m = S 2) ↔ (m = s₀ + 1 ∨ m = s₀ + 2)) := by
  classical
  have hnot := L.not_both_opposite_cornerRegion_eq w
  rw [smoothSlot_eq_decide]
  rcases (L.isReducibleCrossing_iff_cornerRegion w).mp hw with h02 | h13
  · have hne13 : L.cornerRegion w 1 ≠ L.cornerRegion w 3 := fun h ↦ hnot ⟨h02, h⟩
    have hs0 : doubleCornerSlot L w = 0 := by simp [doubleCornerSlot, h02]
    have hdr : L.doubleRegion w = L.cornerRegion w 0 := by
      rw [PlanarLinkDiagram.doubleRegion_def, ite_eq_left h02]
    have hdec : decide (L.cornerRegion w 1 = L.cornerRegion w 3) = false := decide_eq_false hne13
    rw [hs0, hdr, hdec, PDCode.slotSmoothing_false]
    refine ⟨rfl, h02.symm, (L.cornerRegion_succ_ne w 0).symm, L.cornerRegion_succ_ne w 3, hne13,
      by decide, by decide, by decide, by decide, ?_, ?_⟩
    · intro m; fin_cases m <;> decide
    · intro m; fin_cases m <;> decide
  · have hne02 : L.cornerRegion w 0 ≠ L.cornerRegion w 2 := fun h ↦ hnot ⟨h, h13⟩
    have hs0 : doubleCornerSlot L w = 1 := by simp [doubleCornerSlot, hne02]
    have hdr : L.doubleRegion w = L.cornerRegion w 1 := by
      rw [PlanarLinkDiagram.doubleRegion_def, ite_eq_right hne02]
    have hdec : decide (L.cornerRegion w 1 = L.cornerRegion w 3) = true := decide_eq_true h13
    rw [hs0, hdr, hdec, PDCode.slotSmoothing_true]
    refine ⟨rfl, h13.symm, (L.cornerRegion_succ_ne w 1).symm, L.cornerRegion_succ_ne w 0,
      fun h ↦ hne02 h.symm, by decide, by decide, by decide, by decide, ?_, ?_⟩
    · intro m; fin_cases m <;> decide
    · intro m; fin_cases m <;> decide

theorem edgeRegions_crossing_of_pair {n : ℕ} {L : PlanarLinkDiagram n} {w : Fin n}
    (hw : L.IsReducibleCrossing w) {k : Fin 4} :
    ((k = doubleCornerSlot L w ∨ k = doubleCornerSlot L w + 3) →
      L.edgeRegions (.inl (L.code.edge (L.code.crossing w k))) =
        s(L.doubleRegion w, L.cornerRegion w (doubleCornerSlot L w + 3))) ∧
    ((k = doubleCornerSlot L w + 1 ∨ k = doubleCornerSlot L w + 2) →
      L.edgeRegions (.inl (L.code.edge (L.code.crossing w k))) =
        s(L.doubleRegion w, L.cornerRegion w (doubleCornerSlot L w + 1))) := by
  obtain ⟨h0, h2, _, _, _, _⟩ := reducible_smoothing_facts hw
  have hedge (m : Fin 4) : L.edgeRegions (.inl (L.code.edge (L.code.crossing w m))) =
      s(L.cornerRegion w m, L.cornerRegion w (m + 3)) := by
    rw [PlanarLinkDiagram.edgeRegions_inl_edge]
    have hfp : L.code.face (L.code.edgePair.val (L.code.crossing w m)) =
        L.code.face (L.code.crossing w (m + 3)) := by
      have hm : m + 3 + 1 = m := by fin_cases m <;> decide
      rw [← L.code.face_facePerm (L.code.crossing w (m + 3)), PDCode.facePerm_apply,
        L.code.crossingRotation_apply_crossing, hm]
    rw [PlanarLinkDiagram.cornerRegion_def, PlanarLinkDiagram.cornerRegion_def, hfp]
  have hp3 : doubleCornerSlot L w + 3 + 3 = doubleCornerSlot L w + 2 := by
    rcases doubleCornerSlot_eq_zero_or_one L w with h | h <;> rw [h] <;> decide
  have hp1 : doubleCornerSlot L w + 1 + 3 = doubleCornerSlot L w := by
    rcases doubleCornerSlot_eq_zero_or_one L w with h | h <;> rw [h] <;> decide
  have hp2 : doubleCornerSlot L w + 2 + 3 = doubleCornerSlot L w + 1 := by
    rcases doubleCornerSlot_eq_zero_or_one L w with h | h <;> rw [h] <;> decide
  constructor
  · rintro (rfl | rfl)
    · rw [hedge, h0]
    · rw [hedge, hp3, h2, Sym2.eq_swap]
  · rintro (rfl | rfl)
    · rw [hedge, hp1, h0, Sym2.eq_swap]
    · rw [hedge, hp2, h2]

private theorem smooth_edgePair_ne_diff_pair {n : ℕ} {L : PlanarLinkDiagram n} {w : Fin n}
    (hw : L.IsReducibleCrossing w) {k₁ k₂ : Fin 4}
    (hk₁ : k₁ = doubleCornerSlot L w ∨ k₁ = doubleCornerSlot L w + 3)
    (hk₂ : k₂ = doubleCornerSlot L w + 1 ∨ k₂ = doubleCornerSlot L w + 2) :
    L.code.edgePair.val (L.code.crossing w k₁) ≠ L.code.crossing w k₂ := by
  intro heq
  have hedge : L.edgeRegions (.inl (L.code.edge (L.code.crossing w k₁))) =
      L.edgeRegions (.inl (L.code.edge (L.code.crossing w k₂))) := by
    congr 2
    exact (L.code.edge_eq_edge_iff _ _).mpr (.inr (L.code.edgePair.apply_eq_of_apply_eq heq).symm)
  rw [(edgeRegions_crossing_of_pair hw).1 hk₁, (edgeRegions_crossing_of_pair hw).2 hk₂] at hedge
  obtain ⟨_, _, h1ne, _, h13, _⟩ := reducible_smoothing_facts hw
  rcases Sym2.eq_iff.mp hedge with ⟨_, h⟩ | ⟨h, _⟩
  · exact h13 h.symm
  · exact h1ne h.symm

/-- Canonical injection of surviving half-edges into the pre-smoothing half-edges. -/
noncomputable def smoothPosEmb {n : ℕ} (D : PDCode (n + 1)) (w : Fin (n + 1)) :
    Fin (4 * n) → Fin (4 * (n + 1)) :=
  fun y ↦ let p := (PDCode.crossingSlotEquiv n).symm y; D.crossing (w.succAbove p.1) p.2

theorem smoothPosEmb_crossingSlotEquiv {n : ℕ} (D : PDCode (n + 1)) (w : Fin (n + 1))
    (i : Fin n) (s : Fin 4) :
    smoothPosEmb D w (PDCode.crossingSlotEquiv n (i, s)) = D.crossing (w.succAbove i) s := by
  simp [smoothPosEmb]

theorem smoothPosEmb_injective {n : ℕ} (D : PDCode (n + 1)) (w : Fin (n + 1)) :
    Function.Injective (smoothPosEmb D w) := by
  intro y₁ y₂ h
  obtain ⟨⟨i₁, s₁⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective y₁
  obtain ⟨⟨i₂, s₂⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective y₂
  rw [smoothPosEmb_crossingSlotEquiv, smoothPosEmb_crossingSlotEquiv,
    D.crossing_eq_crossing_iff] at h
  rw [Fin.succAbove_right_inj.mp h.1, h.2]

theorem smoothPosEmb_ne_crossing {n : ℕ} (D : PDCode (n + 1)) (w : Fin (n + 1))
    (y : Fin (4 * n)) (m : Fin 4) : smoothPosEmb D w y ≠ D.crossing w m := by
  obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective y
  rw [smoothPosEmb_crossingSlotEquiv]
  intro h; exact w.succAbove_ne i (D.crossing_eq_crossing_iff.mp h).1

theorem exists_smoothPosEmb_or_crossing {n : ℕ} (D : PDCode (n + 1)) (w : Fin (n + 1))
    (z : Fin (4 * (n + 1))) :
    (∃ y, smoothPosEmb D w y = z) ∨ ∃ m, D.crossing w m = z := by
  by_cases hw : D.crossingIndex z = w
  · exact .inr ⟨D.slotIndex z, hw ▸ D.crossing_crossingIndex_slotIndex z⟩
  · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hw
    exact .inl ⟨PDCode.crossingSlotEquiv n (i, D.slotIndex z), by
      rw [smoothPosEmb_crossingSlotEquiv, hi, D.crossing_crossingIndex_slotIndex]⟩

theorem smooth_edgePair_partner_cases {n : ℕ} {L : PlanarLinkDiagram (n + 1)}
    {w : Fin (n + 1)} (hw : L.IsReducibleCrossing w) (m : Fin 4) :
    L.code.edgePair.val (L.code.crossing w m) = L.code.crossing w (smoothSlot L w m) ∨
      ∃ y, L.code.edgePair.val (L.code.crossing w m) = smoothPosEmb L.code w y := by
  obtain ⟨_, _, _, _, _, hS0, hS3, hS2, hS1, _⟩ := reducible_smoothing_facts hw
  rcases exists_smoothPosEmb_or_crossing L.code w
      (L.code.edgePair.val (L.code.crossing w m)) with ⟨y, hy⟩ | ⟨m', hm'⟩
  · exact .inr ⟨y, hy.symm⟩
  · left
    have hne : m' ≠ m := fun h ↦ L.code.edgePair.apply_ne _ (by rw [← hm', h])
    have hsplit : ∀ x : Fin 4, (x = doubleCornerSlot L w ∨ x = doubleCornerSlot L w + 3) ∨
        (x = doubleCornerSlot L w + 1 ∨ x = doubleCornerSlot L w + 2) := fun x ↦ by
      rcases doubleCornerSlot_eq_zero_or_one L w with hs | hs <;> rw [hs] <;>
        rcases fin4_cases x with rfl | rfl | rfl | rfl <;> decide
    rcases hsplit m with hm | hm <;> rcases hsplit m' with hm'0 | hm'2
    · rcases hm with rfl | rfl <;> rcases hm'0 with h | h <;>
        first | exact absurd h hne | rw [← hm', h, hS0] | rw [← hm', h, hS3]
    · exact absurd hm'.symm (smooth_edgePair_ne_diff_pair hw hm hm'2)
    · exact absurd (L.code.edgePair.apply_eq_of_apply_eq hm'.symm)
        (smooth_edgePair_ne_diff_pair hw hm'0 hm)
    · rcases hm with rfl | rfl <;> rcases hm'2 with h | h <;>
        first | exact absurd h hne | rw [← hm', h, hS1] | rw [← hm', h, hS2]

theorem detachedCircleCount_reducible_eq {n : ℕ} {L : PlanarLinkDiagram (n + 1)}
    {w : Fin (n + 1)} (hw : L.IsReducibleCrossing w) :
    L.code.detachedCircleCount w (reducibleSmoothingChoice L w) =
      (if L.code.edgePair.val (L.code.crossing w 0) =
          L.code.crossing w (smoothSlot L w 0) then 1 else 0) +
      (if L.code.edgePair.val (L.code.crossing w 2) =
          L.code.crossing w (smoothSlot L w 2) then 1 else 0) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hp0, hp2⟩ := reducible_smoothing_facts hw
  rw [PDCode.detachedCircleCount_eq]
  change (if L.code.edgePair.val (L.code.crossing w 0) = L.code.crossing w (smoothSlot L w 0)
      then 1 else 0) +
    (if L.code.edgePair.val (L.code.crossing w 2) = L.code.crossing w (smoothSlot L w 2) ∨
        L.code.edgePair.val (L.code.crossing w 2) = L.code.crossing w 0 ∧
          L.code.edgePair.val (L.code.crossing w (smoothSlot L w 0)) =
            L.code.crossing w (smoothSlot L w 2) ∨
        L.code.edgePair.val (L.code.crossing w 2) = L.code.crossing w (smoothSlot L w 0) ∧
          L.code.edgePair.val (L.code.crossing w 0) = L.code.crossing w (smoothSlot L w 2)
      then 1 else 0) = _
  congr 1
  have h20 : L.code.edgePair.val (L.code.crossing w 2) ≠ L.code.crossing w 0 :=
    fun h ↦ smooth_edgePair_ne_diff_pair hw ((hp0 0).mp (.inl rfl)) ((hp2 2).mp (.inl rfl))
      (L.code.edgePair.apply_eq_of_apply_eq h)
  have h2S0 : L.code.edgePair.val (L.code.crossing w 2) ≠ L.code.crossing w (smoothSlot L w 0) :=
    fun h ↦ smooth_edgePair_ne_diff_pair hw ((hp0 _).mp (.inr rfl)) ((hp2 2).mp (.inl rfl))
      (L.code.edgePair.apply_eq_of_apply_eq h)
  simp only [h20, h2S0, false_and, or_false]

theorem resolveCrossing_edgePair_cases {n : ℕ} {L : PlanarLinkDiagram (n + 1)}
    {w : Fin (n + 1)} (hw : L.IsReducibleCrossing w) (y : Fin (4 * n)) :
    (∃ y', L.code.edgePair.val (smoothPosEmb L.code w y) = smoothPosEmb L.code w y' ∧
      (L.code.resolveCrossing w (reducibleSmoothingChoice L w)).edgePair.val y = y') ∨
    ∃ m y', L.code.edgePair.val (smoothPosEmb L.code w y) = L.code.crossing w m ∧
      L.code.edgePair.val (L.code.crossing w (smoothSlot L w m)) = smoothPosEmb L.code w y' ∧
      (L.code.resolveCrossing w (reducibleSmoothingChoice L w)).edgePair.val y = y' := by
  obtain ⟨⟨i, k⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective y
  rcases exists_smoothPosEmb_or_crossing L.code w
      (L.code.edgePair.val (smoothPosEmb L.code w (PDCode.crossingSlotEquiv n (i, k)))) with
      ⟨y', hy'⟩ | ⟨m, hm⟩
  · left
    obtain ⟨⟨j, l⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective y'
    refine ⟨PDCode.crossingSlotEquiv n (j, l), hy'.symm, ?_⟩
    rw [smoothPosEmb_crossingSlotEquiv, smoothPosEmb_crossingSlotEquiv] at hy'
    exact L.code.resolveCrossing_edgePair_val_of_edgePair_val_eq w _ hy'.symm
  · right
    rcases smooth_edgePair_partner_cases hw (smoothSlot L w m) with hself | ⟨y', hy'⟩
    · have hS : ∀ x, smoothSlot L w (smoothSlot L w x) = x := fun x ↦
        PDCode.slotSmoothing_apply_apply _ x
      rw [hS] at hself
      have hself' := L.code.edgePair.apply_eq_of_apply_eq hself
      have hcontra := L.code.edgePair.apply_eq_of_apply_eq hm.symm
      rw [hself'] at hcontra
      exact absurd hcontra.symm (smoothPosEmb_ne_crossing L.code w _ _)
    · obtain ⟨⟨j, l⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective y'
      refine ⟨m, PDCode.crossingSlotEquiv n (j, l), hm.symm, hy', ?_⟩
      rw [smoothPosEmb_crossingSlotEquiv] at hm hy'
      exact L.code.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing w _ hm.symm hy'

/-- Quotient orbit bijection comparing pre- and post-smoothing subgroups generated by a crossing
permutation and `edgePair`, accounting for detached loops. -/
noncomputable def smoothSubgroupQuotientEquiv {n : ℕ} {L : PlanarLinkDiagram (n + 1)}
    {w : Fin (n + 1)} (hw : L.IsReducibleCrossing w)
    {g : Perm (Fin (4 * (n + 1)))} {g' : Perm (Fin (4 * n))}
    (hg_pos : ∀ y, g (smoothPosEmb L.code w y) = smoothPosEmb L.code w (g' y))
    (hg_w : ∀ m, g (L.code.crossing w m) = L.code.crossing w (smoothSlot L w m)) :
    (MulAction.orbitRel.Quotient
      (Subgroup.closure
        ({g', (L.code.resolveCrossing w (reducibleSmoothingChoice L w)).edgePair.val} :
        Set (Perm (Fin (4 * n))))) (Fin (4 * n)) ⊕
      Fin (L.code.detachedCircleCount w (reducibleSmoothingChoice L w))) ≃
    MulAction.orbitRel.Quotient
      (Subgroup.closure ({g, L.code.edgePair.val} : Set (Perm (Fin (4 * (n + 1))))))
      (Fin (4 * (n + 1))) := by
  classical
  let D := L.code
  let t := reducibleSmoothingChoice L w
  let D' := D.resolveCrossing w t
  let S := smoothSlot L w
  let G := Subgroup.closure ({g, D.edgePair.val} : Set (Perm (Fin (4 * (n + 1)))))
  let G' := Subgroup.closure ({g', D'.edgePair.val} : Set (Perm (Fin (4 * n))))
  have hS_inv : ∀ m, S (S m) = m := fun m ↦ PDCode.slotSmoothing_apply_apply _ m
  have hg'G' : g' ∈ G' := Subgroup.subset_closure (by simp)
  have hα'G' : D'.edgePair.val ∈ G' := Subgroup.subset_closure (by simp)
  have hgG : g ∈ G := Subgroup.subset_closure (by simp)
  have hαG : D.edgePair.val ∈ G := Subgroup.subset_closure (by simp)
  let det0 := D.edgePair.val (D.crossing w 0) = D.crossing w (S 0)
  let det2 := D.edgePair.val (D.crossing w 2) = D.crossing w (S 2)
  let detSlot (j : Fin (D.detachedCircleCount w t)) : Fin 4 :=
    if (j : ℕ) = 0 ∧ det0 then 0 else 2
  let toFunAux : MulAction.orbitRel.Quotient G' (Fin (4 * n)) ⊕
      Fin (D.detachedCircleCount w t) → MulAction.orbitRel.Quotient G (Fin (4 * (n + 1)))
    | .inl q => Quotient.lift (fun y ↦ Quotient.mk _ (smoothPosEmb D w y)) (fun x y hxy ↦ by
        obtain ⟨⟨u, hu⟩, hux⟩ := hxy
        have hinv : ∀ u ∈ G', ∀ z : Fin (4 * n),
            Quotient.mk (MulAction.orbitRel G (Fin (4 * (n + 1)))) (smoothPosEmb D w (u z)) =
              Quotient.mk _ (smoothPosEmb D w z) := by
          intro u hu
          induction hu using Subgroup.closure_induction with
          | mem v hv =>
            intro z
            rcases hv with hvg | hvα
            · subst hvg; rw [← hg_pos z]; exact Quotient.sound ⟨⟨g, hgG⟩, rfl⟩
            · subst hvα
              rcases resolveCrossing_edgePair_cases hw z with
                ⟨y', hy1, hy2⟩ | ⟨m, y', hm1, hm2, hy2⟩
              · have hhy2 : D'.edgePair.val z = y' := hy2
                rw [hhy2, ← hy1]; exact Quotient.sound ⟨⟨D.edgePair.val, hαG⟩, rfl⟩
              · have hhy2 : D'.edgePair.val z = y' := hy2
                have hhm1 : D.edgePair.val (smoothPosEmb D w z) = D.crossing w m := hm1
                have hhm2 : D.edgePair.val (D.crossing w (S m)) = smoothPosEmb D w y' := hm2
                rw [hhy2, ← hhm2, ← hg_w, ← hhm1]
                exact Quotient.sound ⟨⟨D.edgePair.val * g * D.edgePair.val,
                  mul_mem (mul_mem hαG hgG) hαG⟩, by simp [Perm.mul_apply]⟩
          | one => exact fun _ ↦ rfl
          | mul a b _ _ iha ihb => exact fun z ↦ (iha (b z)).trans (ihb z)
          | inv a _ iha => exact fun z ↦ (iha (a⁻¹ z)).symm.trans (by simp)
        change u y = x at hux; rw [← hux]; exact hinv u hu y) q
    | .inr j => Quotient.mk _ (D.crossing w (detSlot j))
  have hS_cases : S = PDCode.slotSmoothing false ∨ S = PDCode.slotSmoothing true := by
    cases h : decide (L.cornerRegion w 1 = L.cornerRegion w 3)
    · left; rw [show S = smoothSlot L w from rfl, smoothSlot_eq_decide, h]
    · right; rw [show S = smoothSlot L w from rfl, smoothSlot_eq_decide, h]
  have hslot02 : ∀ m : Fin 4, (m = 0 ∨ m = S 0) ∨ (m = 2 ∨ m = S 2) := fun m ↦ by
    rcases hS_cases with hS | hS <;>
      simp only [hS, PDCode.slotSmoothing_false, PDCode.slotSmoothing_true] <;>
      rcases fin4_cases m with rfl | rfl | rfl | rfl <;> decide
  have hS0_ne_2 : S 0 ≠ 2 ∧ S 2 ≠ 0 ∧ S 0 ≠ 0 ∧ S 2 ≠ 2 := by
    rcases hS_cases with hS | hS <;>
      simp only [hS, PDCode.slotSmoothing_false, PDCode.slotSmoothing_true] <;> decide
  let pairRep (m : Fin 4) : Fin 4 := if m = 0 ∨ m = S 0 then 0 else 2
  have hpairRep_spec (m : Fin 4) :
      (pairRep m = 0 ∧ (m = 0 ∨ m = S 0)) ∨ (pairRep m = 2 ∧ (m = 2 ∨ m = S 2)) := by
    dsimp only [pairRep]
    split_ifs with hm
    · exact .inl ⟨rfl, hm⟩
    · exact .inr ⟨rfl, (hslot02 m).resolve_left hm⟩
  have hpairRep_S (m : Fin 4) : pairRep (S m) = pairRep m := by
    dsimp only [pairRep]
    rcases hS_cases with hS | hS <;>
      simp only [hS, PDCode.slotSmoothing_false, PDCode.slotSmoothing_true] <;>
      rcases fin4_cases m with rfl | rfl | rfl | rfl <;> decide
  have hp_case (p : Fin 4) :
      D.edgePair.val (D.crossing w p) = D.crossing w (S p) ∨
        ∃ y, D.edgePair.val (D.crossing w p) = smoothPosEmb D w y :=
    smooth_edgePair_partner_cases hw p
  have hpS_of {k : Fin 4} {yk : Fin (4 * n)}
      (hk : D.edgePair.val (D.crossing w k) = smoothPosEmb D w yk) :
      ∃ yk', D.edgePair.val (D.crossing w (S k)) = smoothPosEmb D w yk' ∧
        D'.edgePair.val yk = yk' := by
    rcases smooth_edgePair_partner_cases hw (S k) with hself | ⟨yk', hyk'⟩
    · rw [hS_inv] at hself
      have := D.edgePair.apply_eq_of_apply_eq hself
      rw [hk] at this; exact absurd this (smoothPosEmb_ne_crossing D w _ _)
    · refine ⟨yk', hyk', ?_⟩
      obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective yk
      obtain ⟨⟨j, l⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective yk'
      rw [smoothPosEmb_crossingSlotEquiv] at hk hyk'
      exact D.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing w t
        (D.edgePair.apply_eq_of_apply_eq hk) hyk'
  have hdet_lt : ∀ {a : ℕ}, a < D.detachedCircleCount w t →
      a < (if det0 then 1 else 0) + (if det2 then 1 else 0) := fun h ↦ by
    rw [← detachedCircleCount_reducible_eq hw]; exact h
  let invOnSlot (p : Fin 4) :
      MulAction.orbitRel.Quotient G' (Fin (4 * n)) ⊕ Fin (D.detachedCircleCount w t) :=
    if p = 0 then
      if h0 : det0 then .inr ⟨0, by
        have : (if det0 then 1 else 0) = 1 := ite_eq_left h0
        rw [detachedCircleCount_reducible_eq hw]; change 0 < (if det0 then 1 else 0) + _
        rw [this]; omega⟩
      else .inl (Quotient.mk _ (Classical.choose ((hp_case 0).resolve_left h0)))
    else
      if h2 : det2 then
        .inr ⟨if det0 then 1 else 0, by
          have : (if det2 then 1 else 0) = 1 := ite_eq_left h2
          rw [detachedCircleCount_reducible_eq hw]
          change _ < (if det0 then 1 else 0) + (if det2 then 1 else 0)
          rw [this]; split_ifs <;> omega⟩
      else .inl (Quotient.mk _ (Classical.choose ((hp_case 2).resolve_left h2)))
  let invOnHalf (z : Fin (4 * (n + 1))) :
      MulAction.orbitRel.Quotient G' (Fin (4 * n)) ⊕ Fin (D.detachedCircleCount w t) :=
    if hz : ∃ y, smoothPosEmb D w y = z then .inl (Quotient.mk _ (Classical.choose hz))
    else invOnSlot (pairRep (D.slotIndex z))
  have hinv_pos (y : Fin (4 * n)) : invOnHalf (smoothPosEmb D w y) = .inl (Quotient.mk _ y) := by
    have hz : ∃ y', smoothPosEmb D w y' = smoothPosEmb D w y := ⟨y, rfl⟩
    simp only [invOnHalf, hz, ↓reduceDIte]
    congr 2; exact smoothPosEmb_injective D w (Classical.choose_spec hz)
  have hinv_w (m : Fin 4) : invOnHalf (D.crossing w m) = invOnSlot (pairRep m) := by
    have hno : ¬ ∃ y, smoothPosEmb D w y = D.crossing w m := fun ⟨y, hy⟩ ↦
      smoothPosEmb_ne_crossing D w y m hy
    simp only [invOnHalf, hno, ↓reduceDIte, D.slotIndex_crossing]
  have hinv_match (m : Fin 4) (y : Fin (4 * n))
      (hm : D.edgePair.val (smoothPosEmb D w y) = D.crossing w m) :
      invOnSlot (pairRep m) = .inl (Quotient.mk _ y) := by
    have hpair_step : ∀ (p : Fin 4) (hp : p = 0 ∨ p = 2) (hmp : m = p ∨ m = S p),
        invOnSlot p = .inl (Quotient.mk _ y) := by
      intro p hp hmp
      have hnp : D.edgePair.val (D.crossing w p) ≠ D.crossing w (S p) := by
        intro hc
        rcases hmp with rfl | rfl
        · exact smoothPosEmb_ne_crossing D w y _
            (D.edgePair.apply_eq_of_apply_eq hm |>.symm.trans hc)
        · exact smoothPosEmb_ne_crossing D w y _
            (D.edgePair.apply_eq_of_apply_eq hm |>.symm.trans (D.edgePair.apply_eq_of_apply_eq hc))
      have hcase := (hp_case p).resolve_left hnp
      let yp := Classical.choose hcase
      have hyp : D.edgePair.val (D.crossing w p) = smoothPosEmb D w yp :=
        Classical.choose_spec hcase
      have heq_slot : invOnSlot p = .inl (Quotient.mk _ yp) := by
        rcases hp with rfl | rfl
        · simp [invOnSlot, det0, hnp, yp]
        · simp [invOnSlot, det2, hnp, yp]
      rw [heq_slot]; congr 1
      rcases hmp with rfl | rfl
      · exact congrArg (Quotient.mk _)
          (smoothPosEmb_injective D w (hyp.symm.trans (D.edgePair.apply_eq_of_apply_eq hm)))
      · obtain ⟨yp', hyp', hdp⟩ := hpS_of hyp
        have hy_eq : y = yp' := smoothPosEmb_injective D w (by
          have := D.edgePair.apply_eq_of_apply_eq hm
          rw [← hyp', this])
        exact Quotient.sound ⟨⟨D'.edgePair.val, hα'G'⟩, show D'.edgePair.val y = yp from by
          rw [hy_eq, ← hdp, D'.edgePair.apply_apply]⟩
    rcases hpairRep_spec m with ⟨hp, hm'⟩ | ⟨hp, hm'⟩ <;> rw [hp]
    · exact hpair_step 0 (.inl rfl) hm'
    · exact hpair_step 2 (.inr rfl) hm'
  have hinv_g (z : Fin (4 * (n + 1))) : invOnHalf (g z) = invOnHalf z := by
    rcases exists_smoothPosEmb_or_crossing D w z with ⟨y, rfl⟩ | ⟨m, rfl⟩
    · rw [hg_pos, hinv_pos, hinv_pos]
      exact congrArg Sum.inl (Quotient.sound ⟨⟨g', hg'G'⟩, rfl⟩)
    · rw [hg_w, hinv_w, hinv_w, hpairRep_S]
  have hinv_α (z : Fin (4 * (n + 1))) : invOnHalf (D.edgePair.val z) = invOnHalf z := by
    rcases exists_smoothPosEmb_or_crossing D w z with ⟨y, rfl⟩ | ⟨m, rfl⟩
    · rw [hinv_pos]
      rcases resolveCrossing_edgePair_cases hw y with ⟨y', hy1, hy2⟩ | ⟨m, y', hm1, _, _⟩
      · rw [hy1, hinv_pos]
        exact congrArg Sum.inl (Quotient.sound ⟨⟨D'.edgePair.val, hα'G'⟩,
          show D'.edgePair.val y = y' from hy2⟩)
      · rw [hm1, hinv_w]; exact hinv_match m y hm1
    · rcases smooth_edgePair_partner_cases hw m with hself | ⟨y, hy⟩
      · rw [hself, hinv_w, hinv_w, hpairRep_S]
      · rw [hy, hinv_pos, hinv_w]
        exact (hinv_match m y (D.edgePair.apply_eq_of_apply_eq hy)).symm
  have hG_inv : ∀ u ∈ G, ∀ z, invOnHalf (u z) = invOnHalf z := by
    intro u hu
    induction hu using Subgroup.closure_induction with
    | mem v hv =>
      rcases hv with rfl | rfl
      · exact hinv_g
      · exact hinv_α
    | one => exact fun _ ↦ rfl
    | mul a b _ _ iha ihb => exact fun z ↦ (iha (b z)).trans (ihb z)
    | inv a _ iha => exact fun z ↦ (iha (a⁻¹ z)).symm.trans (by simp)
  let invFunAux : MulAction.orbitRel.Quotient G (Fin (4 * (n + 1))) →
      MulAction.orbitRel.Quotient G' (Fin (4 * n)) ⊕ Fin (D.detachedCircleCount w t) :=
    Quotient.lift invOnHalf fun x y ⟨⟨u, hu⟩, hux⟩ ↦ by
      change u y = x at hux; rw [← hux]; exact hG_inv u hu y
  refine ⟨toFunAux, invFunAux, ?_, ?_⟩
  · rintro (q | j)
    · obtain ⟨y, rfl⟩ := Quotient.mk_surjective q; exact hinv_pos y
    · change invOnHalf (D.crossing w (detSlot j)) = .inr j
      rw [hinv_w]; dsimp only [detSlot]
      split_ifs with h0
      · have hj0 : (j : ℕ) = 0 := h0.1
        have hp0 : pairRep 0 = 0 := by simp [pairRep]
        rw [hp0]; simp only [invOnSlot, ↓reduceIte, h0.2, ↓reduceDIte]
        exact congrArg Sum.inr (Fin.ext hj0.symm)
      · have hp2 : pairRep 2 = 2 := by simp [pairRep, hS0_ne_2.1.symm]
        rw [hp2]
        have hd2 : det2 := by
          have hj := hdet_lt j.isLt
          by_contra hno2; by_cases hc0 : det0
          · rw [ite_eq_left hc0, ite_eq_right hno2] at hj; omega
          · rw [ite_eq_right hc0, ite_eq_right hno2] at hj; omega
        simp only [invOnSlot, show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte, hd2, ↓reduceDIte]
        apply congrArg Sum.inr
        apply Fin.ext
        have hj := hdet_lt j.isLt
        change (if det0 then 1 else 0) = (j : ℕ)
        by_cases hc0 : det0
        · have hj0 : (j : ℕ) ≠ 0 := fun h ↦ h0 ⟨h, hc0⟩
          rw [ite_eq_left hc0, ite_eq_left hd2] at hj
          rw [ite_eq_left hc0]; omega
        · rw [ite_eq_right hc0, ite_eq_left hd2] at hj
          rw [ite_eq_right hc0]; omega
  · intro q
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective q
    rcases exists_smoothPosEmb_or_crossing D w z with ⟨y, rfl⟩ | ⟨m, rfl⟩
    · exact congrArg toFunAux (hinv_pos y)
    · change toFunAux (invOnHalf (D.crossing w m)) = Quotient.mk _ (D.crossing w m)
      rw [hinv_w]
      have hstep_r (p : Fin 4) (hp : p = 0 ∨ p = 2) (hmp : m = p ∨ m = S p) :
          toFunAux (invOnSlot p) = Quotient.mk _ (D.crossing w m) := by
        have hm_eq : Quotient.mk (MulAction.orbitRel G (Fin (4 * (n + 1)))) (D.crossing w p) =
            Quotient.mk _ (D.crossing w m) := by
          rcases hmp with rfl | rfl
          · rfl
          · symm
            exact Quotient.sound ⟨⟨g, hgG⟩,
              show g (D.crossing w p) = D.crossing w (S p) from hg_w p⟩
        rcases hp with rfl | rfl
        · by_cases hd0 : det0
          · simp only [invOnSlot, ↓reduceIte, hd0, ↓reduceDIte, toFunAux, detSlot, true_and]
            exact hm_eq
          · simp only [invOnSlot, ↓reduceIte, hd0, ↓reduceDIte, toFunAux]
            change Quotient.mk _ (smoothPosEmb D w
              (Classical.choose ((hp_case 0).resolve_left hd0))) = _
            rw [← Classical.choose_spec ((hp_case 0).resolve_left hd0)]
            have hq : Quotient.mk (MulAction.orbitRel G (Fin (4 * (n + 1))))
                (D.edgePair.val (D.crossing w 0)) = Quotient.mk _ (D.crossing w 0) :=
              Quotient.sound ⟨⟨D.edgePair.val, hαG⟩, rfl⟩
            exact hq.trans hm_eq
        · by_cases hd2 : det2
          · simp only [invOnSlot, show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte, hd2, ↓reduceDIte,
              toFunAux]
            have hdet : detSlot ⟨if det0 then 1 else 0, by
                have h1 : (if det2 then 1 else 0) = 1 := ite_eq_left hd2
                rw [detachedCircleCount_reducible_eq hw]
                change _ < (if det0 then 1 else 0) + (if det2 then 1 else 0)
                rw [h1]; split_ifs <;> omega⟩ = 2 := by
              dsimp only [detSlot]; split_ifs with ha hb <;> simp_all
            rw [hdet]; exact hm_eq
          · simp only [invOnSlot, show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte, hd2, ↓reduceDIte,
              toFunAux]
            change Quotient.mk _ (smoothPosEmb D w
              (Classical.choose ((hp_case 2).resolve_left hd2))) = _
            rw [← Classical.choose_spec ((hp_case 2).resolve_left hd2)]
            have hq : Quotient.mk (MulAction.orbitRel G (Fin (4 * (n + 1))))
                (D.edgePair.val (D.crossing w 2)) = Quotient.mk _ (D.crossing w 2) :=
              Quotient.sound ⟨⟨D.edgePair.val, hαG⟩, rfl⟩
            exact hq.trans hm_eq
      rcases hpairRep_spec m with ⟨hp, hm'⟩ | ⟨hp, hm'⟩ <;> rw [hp]
      · exact hstep_r 0 (.inl rfl) hm'
      · exact hstep_r 2 (.inr rfl) hm'

theorem smoothPosEmb_orbit_iff {n : ℕ} {L : PlanarLinkDiagram (n + 1)} {w : Fin (n + 1)}
    (hw : L.IsReducibleCrossing w) {g : Perm (Fin (4 * (n + 1)))} {g' : Perm (Fin (4 * n))}
    (hg_pos : ∀ y, g (smoothPosEmb L.code w y) = smoothPosEmb L.code w (g' y))
    (hg_w : ∀ m, g (L.code.crossing w m) = L.code.crossing w (smoothSlot L w m))
    (y₁ y₂ : Fin (4 * n)) :
    (Quotient.mk (MulAction.orbitRel (Subgroup.closure ({g',
        (L.code.resolveCrossing w (reducibleSmoothingChoice L w)).edgePair.val} :
        Set (Perm (Fin (4 * n))))) (Fin (4 * n))) y₁ = Quotient.mk _ y₂) ↔
      (Quotient.mk (MulAction.orbitRel (Subgroup.closure ({g, L.code.edgePair.val} :
        Set (Perm (Fin (4 * (n + 1)))))) (Fin (4 * (n + 1)))) (smoothPosEmb L.code w y₁) =
        Quotient.mk _ (smoothPosEmb L.code w y₂)) := by
  let e := smoothSubgroupQuotientEquiv hw hg_pos hg_w
  constructor
  · intro h; exact congrArg e (congrArg Sum.inl h)
  · intro h; exact Sum.inl.inj (e.injective h)

theorem ρ'_crossing_eq {n : ℕ} {L : PlanarLinkDiagram (n + 1)} {w : Fin (n + 1)}
    (hw : L.IsReducibleCrossing w) :
    let D := L.code
    let s₀ := doubleCornerSlot L w
    let ρ' := D.crossingRotation * Equiv.swap (D.crossing w s₀) (D.crossing w (s₀ + 2))
    (∀ m, ρ' (D.crossing w m) = D.crossing w (smoothSlot L w m)) ∧
    (∀ y, ρ' (smoothPosEmb D w y) = smoothPosEmb D w
      ((D.resolveCrossing w (reducibleSmoothingChoice L w)).crossingRotation y)) := by
  intro D s₀ ρ'
  obtain ⟨_, _, _, _, _, hS0, hS3, hS2, hS1, _⟩ := reducible_smoothing_facts hw
  refine ⟨fun m ↦ ?_, fun y ↦ ?_⟩
  · have hp31 : s₀ + 3 + 1 = s₀ := by
      rcases doubleCornerSlot_eq_zero_or_one L w with h | h <;> simp only [s₀, h] <;> decide
    have hp21 : s₀ + 2 + 1 = s₀ + 3 := by
      rcases doubleCornerSlot_eq_zero_or_one L w with h | h <;> simp only [s₀, h] <;> decide
    have hp11 : s₀ + 1 + 1 = s₀ + 2 := by
      rcases doubleCornerSlot_eq_zero_or_one L w with h | h <;> simp only [s₀, h] <;> decide
    have hma : D.crossing w m = D.crossing w s₀ ↔ m = s₀ := by
      rw [D.crossing_eq_crossing_iff]; simp
    have hmb : D.crossing w m = D.crossing w (s₀ + 2) ↔ m = s₀ + 2 := by
      rw [D.crossing_eq_crossing_iff]; simp
    have hm_cases : m = s₀ ∨ m = s₀ + 1 ∨ m = s₀ + 2 ∨ m = s₀ + 3 := by
      rcases doubleCornerSlot_eq_zero_or_one L w with h | h <;> simp only [s₀, h] <;>
        rcases fin4_cases m with rfl | rfl | rfl | rfl <;> decide
    have h10 : s₀ + 1 ≠ s₀ := by
      rcases doubleCornerSlot_eq_zero_or_one L w with h | h <;> simp only [s₀, h] <;> decide
    have h12 : s₀ + 1 ≠ s₀ + 2 := by
      rcases doubleCornerSlot_eq_zero_or_one L w with h | h <;> simp only [s₀, h] <;> decide
    have h30 : s₀ + 3 ≠ s₀ := by
      rcases doubleCornerSlot_eq_zero_or_one L w with h | h <;> simp only [s₀, h] <;> decide
    have h32 : s₀ + 3 ≠ s₀ + 2 := by
      rcases doubleCornerSlot_eq_zero_or_one L w with h | h <;> simp only [s₀, h] <;> decide
    rcases hm_cases with rfl | rfl | rfl | rfl
    · rw [Perm.mul_apply, Equiv.swap_apply_left, D.crossingRotation_apply_crossing, hp21, hS0]
    · rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (fun h ↦ h10 (hma.mp h))
        (fun h ↦ h12 (hmb.mp h)), D.crossingRotation_apply_crossing, hp11, hS1]
    · rw [Perm.mul_apply, Equiv.swap_apply_right, D.crossingRotation_apply_crossing, hS2]
    · rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (fun h ↦ h30 (hma.mp h))
        (fun h ↦ h32 (hmb.mp h)), D.crossingRotation_apply_crossing, hp31, hS3]
  · obtain ⟨⟨i, k⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective y
    have hna := smoothPosEmb_ne_crossing D w (PDCode.crossingSlotEquiv n (i, k)) s₀
    have hnb := smoothPosEmb_ne_crossing D w (PDCode.crossingSlotEquiv n (i, k)) (s₀ + 2)
    rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hna hnb, smoothPosEmb_crossingSlotEquiv,
      D.crossingRotation_apply_crossing, ← PDCode.crossing_resolveCrossing,
      PDCode.crossingRotation_apply_crossing, PDCode.crossing_resolveCrossing,
      smoothPosEmb_crossingSlotEquiv]

theorem smooth_τ_sameCycle_iff {n : ℕ} {L : PlanarLinkDiagram (n + 1)}
    {w : Fin (n + 1)} (hw : L.IsReducibleCrossing w) (y₁ y₂ : Fin (4 * n)) :
    let D := L.code
    let D' := D.resolveCrossing w (reducibleSmoothingChoice L w)
    let τ := D.facePerm * Equiv.swap (D.crossing w (doubleCornerSlot L w))
      (D.crossing w (doubleCornerSlot L w + 2))
    D'.facePerm.SameCycle y₁ y₂ ↔ τ.SameCycle (smoothPosEmb D w y₁) (smoothPosEmb D w y₂) := by
  intro D D' τ
  let s₀ := doubleCornerSlot L w
  have hρ := ρ'_crossing_eq hw
  have hτ_eq : τ = D.edgePair.val *
      (D.crossingRotation * Equiv.swap (D.crossing w s₀) (D.crossing w (s₀ + 2))) := by
    dsimp only [τ]; rw [← mul_assoc, ← PDCode.facePerm_def]
  have hstep (y : Fin (4 * n)) :
      τ (smoothPosEmb D w y) = smoothPosEmb D w (D'.facePerm y) ∨
        ∃ m : Fin 4, τ (smoothPosEmb D w y) = D.crossing w m ∧
          τ (τ (smoothPosEmb D w y)) = smoothPosEmb D w (D'.facePerm y) := by
    obtain ⟨⟨i, k⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective y
    let y₁' := PDCode.crossingSlotEquiv n (i, k + 1)
    have hna := smoothPosEmb_ne_crossing D w (PDCode.crossingSlotEquiv n (i, k)) s₀
    have hnb := smoothPosEmb_ne_crossing D w (PDCode.crossingSlotEquiv n (i, k)) (s₀ + 2)
    have hfp1 : τ (smoothPosEmb D w (PDCode.crossingSlotEquiv n (i, k))) =
        D.edgePair.val (smoothPosEmb D w y₁') := by
      dsimp only [τ]
      rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hna hnb, PDCode.facePerm_apply,
        smoothPosEmb_crossingSlotEquiv, D.crossingRotation_apply_crossing,
        ← smoothPosEmb_crossingSlotEquiv D w i (k + 1)]
    have hD'rot : D'.crossingRotation (PDCode.crossingSlotEquiv n (i, k)) = y₁' := by
      rw [← PDCode.crossing_resolveCrossing, PDCode.crossingRotation_apply_crossing,
        PDCode.crossing_resolveCrossing]
    have hD'fp : D'.facePerm (PDCode.crossingSlotEquiv n (i, k)) = D'.edgePair.val y₁' := by
      rw [PDCode.facePerm_apply, hD'rot]
    rcases resolveCrossing_edgePair_cases hw y₁' with ⟨y', hy1, hy2⟩ | ⟨m, y', hm1, hm2, hy2⟩
    · left; rw [hfp1, hy1, hD'fp, hy2]
    · right; refine ⟨m, hfp1.trans hm1, ?_⟩
      rw [hfp1, hm1, hD'fp, hy2, ← hm2, hτ_eq, Perm.mul_apply]
      exact congrArg D.edgePair.val (hρ.1 m)
  constructor
  · intro hxy
    obtain ⟨k, hk⟩ := hxy.exists_nat_pow_eq
    have hreach : ∀ k y, τ.SameCycle (smoothPosEmb D w y)
        (smoothPosEmb D w ((D'.facePerm ^ k) y)) := by
      intro k
      induction k with
      | zero => intro y; exact SameCycle.refl _ _
      | succ k ih =>
        intro y
        rw [pow_succ, Perm.mul_apply]
        have h1 : τ.SameCycle (smoothPosEmb D w y) (smoothPosEmb D w (D'.facePerm y)) := by
          rcases hstep y with h | ⟨m, _, h⟩
          · exact ⟨1, by simpa using h⟩
          · exact ⟨2, by simpa [sq] using h⟩
        exact h1.trans (ih (D'.facePerm y))
    rw [← hk]; exact hreach k y₁
  · intro hxy
    obtain ⟨k, hk⟩ := hxy.exists_nat_pow_eq
    have hback : ∀ k : ℕ, ∀ y₁ y₂ : Fin (4 * n),
        (τ ^ k) (smoothPosEmb D w y₁) = smoothPosEmb D w y₂ → D'.facePerm.SameCycle y₁ y₂ := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro u v huv
        cases k with
        | zero => exact (smoothPosEmb_injective D w huv) ▸ SameCycle.refl _ _
        | succ k' =>
          rcases hstep u with h1 | ⟨m, hm, h2⟩
          · rw [pow_succ, Perm.mul_apply, h1] at huv
            have hstep1 : D'.facePerm.SameCycle u (D'.facePerm u) := ⟨1, rfl⟩
            exact hstep1.trans (ih k' (Nat.lt_succ_self _) (D'.facePerm u) v huv)
          · cases k' with
            | zero =>
              rw [pow_one, hm] at huv
              exact absurd huv.symm (smoothPosEmb_ne_crossing D w v m)
            | succ k'' =>
              rw [pow_succ, Perm.mul_apply, pow_succ, Perm.mul_apply, h2] at huv
              have hstep1 : D'.facePerm.SameCycle u (D'.facePerm u) := ⟨1, rfl⟩
              exact hstep1.trans (ih k'' (by omega) (D'.facePerm u) v huv)
    exact hback k y₁ y₂ hk

theorem smoothFaceMap_wd {n : ℕ} (L : PlanarLinkDiagram (n + 1)) (w : Fin (n + 1))
    (hw : L.IsReducibleCrossing w) (y₁ y₂ : Fin (4 * n))
    (hxy : (L.code.resolveCrossing w (reducibleSmoothingChoice L w)).facePerm.SameCycle y₁ y₂) :
    L.regionOfLocal (.inl (L.code.face (smoothPosEmb L.code w y₁))) =
      L.regionOfLocal (.inl (L.code.face (smoothPosEmb L.code w y₂))) := by
  let D := L.code
  let s₀ := doubleCornerSlot L w
  let τ := D.facePerm * Equiv.swap (D.crossing w s₀) (D.crossing w (s₀ + 2))
  have hface_ab : D.face (D.crossing w s₀) = D.face (D.crossing w (s₀ + 2)) := by
    rw [← L.cornerRegion_eq_iff_face_eq]
    exact (reducible_smoothing_facts hw).1.trans (reducible_smoothing_facts hw).2.1.symm
  have hface_τ (z : Fin (4 * (n + 1))) : D.face (τ z) = D.face z := by
    by_cases hza : z = D.crossing w s₀
    · subst hza; simp only [τ, Perm.mul_apply, Equiv.swap_apply_left, D.face_facePerm, hface_ab]
    by_cases hzb : z = D.crossing w (s₀ + 2)
    · subst hzb; simp only [τ, Perm.mul_apply, Equiv.swap_apply_right, D.face_facePerm, hface_ab]
    · simp only [τ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hza hzb, D.face_facePerm]
  obtain ⟨k, hk⟩ := ((smooth_τ_sameCycle_iff hw y₁ y₂).mp hxy).exists_nat_pow_eq
  have hface_pow : ∀ k z, D.face ((τ ^ k) z) = D.face z := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro z; rw [pow_succ, Perm.mul_apply, ih (τ z), hface_τ]
  exact congrArg (fun f ↦ L.regionOfLocal (.inl f)) (by rw [← hk, hface_pow])

/-- Canonical region assignment on faces of the resolved PD-code obtained by lifting along
`smoothPosEmb`. -/
noncomputable def smoothFaceMap {n : ℕ} (L : PlanarLinkDiagram (n + 1)) (w : Fin (n + 1))
    (hw : L.IsReducibleCrossing w) :
    (L.code.resolveCrossing w (reducibleSmoothingChoice L w)).Face → L.Region :=
  (L.code.resolveCrossing w (reducibleSmoothingChoice L w)).faceLift
    (fun y ↦ L.regionOfLocal (.inl (L.code.face (smoothPosEmb L.code w y))))
    (smoothFaceMap_wd L w hw)

theorem smoothFaceMap_face {n : ℕ} (L : PlanarLinkDiagram (n + 1)) (w : Fin (n + 1))
    (hw : L.IsReducibleCrossing w) (y : Fin (4 * n)) :
    smoothFaceMap L w hw ((L.code.resolveCrossing w (reducibleSmoothingChoice L w)).face y) =
      L.regionOfLocal (.inl (L.code.face (smoothPosEmb L.code w y))) := by
  dsimp only [smoothFaceMap]
  exact PDCode.faceLift_face _ _ _ y

theorem smooth_H'_facts {n : ℕ} {L : PlanarLinkDiagram (n + 1)} {w : Fin (n + 1)}
    (hw : L.IsReducibleCrossing w) :
    let D := L.code
    let s₀ := doubleCornerSlot L w
    let a := D.crossing w s₀
    let b := D.crossing w (s₀ + 2)
    let c := D.crossing w (s₀ + 1)
    let d := D.crossing w (s₀ + 3)
    let ρ' := D.crossingRotation * Equiv.swap a b
    let H' := Subgroup.closure ({ρ', D.edgePair.val} : Set (Perm (Fin (4 * (n + 1)))))
    d ∉ MulAction.orbit H' c ∧
      Nat.card (MulAction.orbitRel.Quotient H' (Fin (4 * (n + 1)))) =
        Nat.card D.toPermutationTriple.MonodromyOrbit + 1 := by
  intro D s₀ a b c d ρ' H'
  have hρ := ρ'_crossing_eq hw
  have hface_ab : D.face a = D.face b :=
    (L.cornerRegion_eq_iff_face_eq).mp
      ((reducible_smoothing_facts hw).1.trans (reducible_smoothing_facts hw).2.1.symm)
  have hτ_mul : D.edgePair.val * ρ' = D.facePerm * Equiv.swap a b := by
    rw [← mul_assoc, ← PDCode.facePerm_def]
  have hab : a ≠ b := fun h ↦ by
    have h2 := (D.crossing_eq_crossing_iff.mp h).2
    rcases doubleCornerSlot_eq_zero_or_one L w with hs | hs <;> simp only [s₀, hs] at h2 <;>
      exact absurd h2 (by decide)
  have hρ_same : D.crossingRotation.SameCycle a b :=
    ⟨2, by rw [zpow_ofNat, D.crossingRotation_sq]; exact D.crossingTurn_apply_crossing w s₀⟩
  have horb_ρ' : orbitCount ρ' = (n + 1) + 1 := by
    rw [orbitCount_mul_swap_of_sameCycle hab hρ_same, D.orbitCount_crossingRotation]
  have horb_f' : orbitCount (D.edgePair.val * ρ') = D.faceCount + 1 := by
    rw [hτ_mul, orbitCount_mul_swap_of_sameCycle hab (D.face_eq_face_iff.mp hface_ab),
      ← PDCode.faceCount_def]
  have hbound := ρ'.orbitCount_add_orbitCount_add_orbitCount_mul_le D.edgePair.val
  have hfc := (D.isPlanar_iff_faceCount_eq).mp L.isPlanar
  rw [horb_ρ', D.orbitCount_edgePair, horb_f', Nat.card_eq_fintype_card,
    Fintype.card_fin] at hbound
  have hp21 : s₀ + 2 + 1 = s₀ + 3 := by
    rcases doubleCornerSlot_eq_zero_or_one L w with hs | hs <;> simp only [s₀, hs] <;> decide
  have hcd_not : d ∉ MulAction.orbit H' c := by
    intro hcd
    have hcd_mk : Quotient.mk (MulAction.orbitRel H' (Fin (4 * (n + 1)))) d = Quotient.mk _ c :=
      Quotient.sound hcd
    have hρ_mk (z : Fin (4 * (n + 1))) :
        Quotient.mk (MulAction.orbitRel H' (Fin (4 * (n + 1)))) (D.crossingRotation z) =
          Quotient.mk _ z := by
      have ha_d : ρ' a = d :=
        (hρ.1 s₀).trans (congrArg _ (reducible_smoothing_facts hw).2.2.2.2.2.1)
      have hb_c : ρ' b = c :=
        (hρ.1 (s₀ + 2)).trans (congrArg _ (reducible_smoothing_facts hw).2.2.2.2.2.2.2.1)
      have hρ'_mem : ρ' ∈ H' := Subgroup.subset_closure (by simp)
      by_cases hza : z = a
      · subst hza; rw [show D.crossingRotation a = c from D.crossingRotation_apply_crossing w s₀]
        exact hcd_mk.symm.trans (Quotient.sound ⟨⟨ρ', hρ'_mem⟩, ha_d⟩)
      by_cases hzb : z = b
      · subst hzb
        rw [show D.crossingRotation b = d from by
          change D.crossingRotation (D.crossing w (s₀ + 2)) = D.crossing w (s₀ + 3)
          rw [D.crossingRotation_apply_crossing, hp21]]
        exact hcd_mk.trans (Quotient.sound ⟨⟨ρ', hρ'_mem⟩, hb_c⟩)
      · rw [show D.crossingRotation z = ρ' z by
          simp [ρ', Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hza hzb]]
        exact Quotient.sound ⟨⟨ρ', hρ'_mem⟩, rfl⟩
    have hα_mk (z : Fin (4 * (n + 1))) :
        Quotient.mk (MulAction.orbitRel H' (Fin (4 * (n + 1)))) (D.edgePair.val z) =
          Quotient.mk _ z :=
      Quotient.sound ⟨⟨D.edgePair.val, Subgroup.subset_closure (by simp)⟩, rfl⟩
    have hle : Nat.card (MulAction.orbitRel.Quotient H' (Fin (4 * (n + 1)))) ≤
        Nat.card D.toPermutationTriple.MonodromyOrbit := by
      rw [PermutationTriple.MonodromyOrbit, ← PermutationTriple.closure_pair_eq_monodromyGroup,
        PDCode.toPermutationTriple_σ0, PDCode.toPermutationTriple_σ1]
      refine MulAction.card_le_card_orbitRelQuotient_closure_of_surjective
        (f := Quotient.mk (MulAction.orbitRel H' (Fin (4 * (n + 1))))) ?_ Quotient.mk_surjective
      rintro g (rfl | rfl) z
      · exact hρ_mk z
      · exact hα_mk z
    have hH'_bound : Nat.card (MulAction.orbitRel.Quotient
        (Subgroup.closure ({ρ', D.edgePair.val} : Set (Perm (Fin (4 * (n + 1))))))
        (Fin (4 * (n + 1)))) =
        Nat.card (MulAction.orbitRel.Quotient H' (Fin (4 * (n + 1)))) := rfl
    rw [hH'_bound] at hbound
    omega
  have hle_collapse : Nat.card (MulAction.orbitRel.Quotient H' (Fin (4 * (n + 1)))) ≤
      Nat.card D.toPermutationTriple.MonodromyOrbit + 1 := by
    rw [PermutationTriple.MonodromyOrbit, ← PermutationTriple.closure_pair_eq_monodromyGroup,
      PDCode.toPermutationTriple_σ0, PDCode.toPermutationTriple_σ1]
    refine card_orbitRel_quotient_collapse_le (g := D.crossingRotation) (g' := ρ')
      (a_perm := D.edgePair.val) c d (fun h ↦ hcd_not (Quotient.exact h.symm)) fun z ↦ ?_
    have ha_d : Quotient.mk (MulAction.orbitRel H' (Fin (4 * (n + 1)))) a = Quotient.mk _ d := by
      symm
      exact Quotient.sound ⟨⟨ρ', Subgroup.subset_closure (by simp)⟩,
        (hρ.1 s₀).trans (congrArg _ (reducible_smoothing_facts hw).2.2.2.2.2.1)⟩
    have hb_c : Quotient.mk (MulAction.orbitRel H' (Fin (4 * (n + 1)))) b = Quotient.mk _ c := by
      symm
      exact Quotient.sound ⟨⟨ρ', Subgroup.subset_closure (by simp)⟩,
        (hρ.1 (s₀ + 2)).trans (congrArg _ (reducible_smoothing_facts hw).2.2.2.2.2.2.2.1)⟩
    by_cases hza : z = a
    · subst hza
      rw [show D.crossingRotation a = c from D.crossingRotation_apply_crossing w s₀]
      exact .inr (.inl ⟨rfl, ha_d⟩)
    by_cases hzb : z = b
    · subst hzb
      rw [show D.crossingRotation b = d from by
        change D.crossingRotation (D.crossing w (s₀ + 2)) = D.crossing w (s₀ + 3)
        rw [D.crossingRotation_apply_crossing, hp21]]
      exact .inr (.inr ⟨rfl, hb_c⟩)
    · left
      rw [show D.crossingRotation z = ρ' z by
        simp [ρ', Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hza hzb]]
      exact Quotient.sound ⟨⟨ρ', Subgroup.subset_closure (by simp)⟩, rfl⟩
  refine ⟨hcd_not, le_antisymm hle_collapse ?_⟩
  have hH'_bound : Nat.card (MulAction.orbitRel.Quotient
      (Subgroup.closure ({ρ', D.edgePair.val} : Set (Perm (Fin (4 * (n + 1))))))
      (Fin (4 * (n + 1)))) =
      Nat.card (MulAction.orbitRel.Quotient H' (Fin (4 * (n + 1)))) := rfl
  rw [hH'_bound] at hbound
  omega

end ReducibleSmoothing

end Papers.arxiv_2205_03200
