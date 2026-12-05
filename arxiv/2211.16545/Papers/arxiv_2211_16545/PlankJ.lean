module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Dow, Klaas Pieter Hart, Jan van Mill,
   and Hans Vermeer, "Some realcompact spaces", arXiv:2211.16545,
   https://arxiv.org/abs/2211.16545. Original paper copyright (c) 2022-2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Compactness.Pseudocompact
public import PaperLib.Topology.ContinuousMap.CEmbedded
public import Papers.arxiv_2211_16545.Defs
public import Papers.arxiv_2211_16545.Helpers

/-!
# Classical Planks and the Plank $\mathbb{J}$ (`arXiv:2211.16545`)

This module formalizes Section 1 ("Preliminaries" and "Planks") and the first half of Section 3
("The plank $\mathbb{J}$ and a variation") of Dow--Hart--van Mill--Vermeer, *Some realcompact
spaces* (`arXiv:2211.16545`).

## Main declarations

- `homeomorphOnePointLindelofOmega1`, `t35Space_tychonoffPlank`, `tychonoffPlankTop`,
  `tychonoffPlankRight`, `not_separatedNhds_tychonoffPlankTop_tychonoffPlankRight`,
  `not_normalSpace_tychonoffPlank`, `tychonoffPlankHomeomorphOrdinalIicProd`,
  `instT35SpaceDieudonnePlank`, `dieudonnePlankTop`, `dieudonnePlankRight`,
  `not_separatedNhds_dieudonnePlankTop_dieudonnePlankRight`, `not_normalSpace_dieudonnePlank`:
  the classical Tychonoff plank $\mathbb{T}$ and Dieudonné plank $\mathbb{D}$.
- `PlankJ.cell`, `PlankJ.topPt`, `PlankJ.rightPt`, `plankJTop`, `plankJRight`, `plankJDiag`,
  `instT35SpacePlankJ`, `isClosed_plankJTop`, `isClosed_plankJRight`, `plankJTopHomeomorph`,
  `plankJRightHomeomorphNat`, `isClosedCopyOfNat_plankJRight`,
  `not_separatedNhds_plankJTop_plankJRight`, `not_normalSpace_plankJ`,
  `not_isCStarEmbedded_plankJTop_union_plankJRight`, `countable_ne_rightPt_plankJ`,
  `exists_tail_eq_of_continuous_plankJ`, `not_isCStarEmbedded_plankJTop`,
  `not_isCStarEmbedded_plankJRight`, `forall_infinite_subset_plankJRight_not_isCStarEmbedded`,
  `plankJTopTailZeroSets`, `not_isRealcompactSpace_plankJ`,
  `not_isRealcompactSpace_plankJ_of_right`, `isClopen_plankJDiag`,
  `isClosedCopyOfNat_plankJDiag`, `not_isPseudocompact_plankJ`: the plank $\mathbb{J}$.

## Source correspondence

- `main.tex` (Section 1, lines 139--163): `TychonoffPlank`,
  `not_normalSpace_tychonoffPlank`, `DieudonnePlank`, `not_normalSpace_dieudonnePlank`,
  `homeomorphOnePointLindelofOmega1`.
- `main.tex` (`\label{sec.J-variation}`, lines 325--373): `PlankJ`,
  `plankJTop`, `plankJRight`, `isClosedCopyOfNat_plankJRight`,
  `not_separatedNhds_plankJTop_plankJRight`, `not_isCStarEmbedded_plankJTop_union_plankJRight`,
  `exists_tail_eq_of_continuous_plankJ`, `not_isCStarEmbedded_plankJTop`,
  `not_isCStarEmbedded_plankJRight`, `not_isRealcompactSpace_plankJ`,
  `not_isRealcompactSpace_plankJ_of_right`, `isClopen_plankJDiag`, `not_isPseudocompact_plankJ`.

## Formalization notes

- In the Introduction (`main.tex`, line 112), an informal overview
  remarks of $\mathbb{J}$ that "The latter is pseudocompact", whereas Section 3
  (`\label{sec.J-variation}`, lines 371--372) states and proves: "The space $\mathbb{J}$ is not
  pseudocompact either: the diagonal $\{\langle n, n\rangle : n \in \omega_0\}$ is a clopen
  discrete subset" (`isClopen_plankJDiag`, `not_isPseudocompact_plankJ`).
-/

public section

namespace Papers.arxiv_2211_16545

open Cardinal Filter Function Set Topology TopologicalSpace
open scoped BoundedContinuousFunction OnePoint

/-! ### 1. Classical planks: Tychonoff plank $\mathbb{T}$ and Dieudonné plank $\mathbb{D}$ -/

section ClassicalPlanks

private lemma isOpen_preimage_of_generateFrom {W Y : Type*} [TopologicalSpace Y]
    (f : Y → W) {g : Set (Set W)} (hg : ∀ s ∈ g, IsOpen (f ⁻¹' s)) :
    ∀ s, GenerateOpen g s → IsOpen (f ⁻¹' s) := fun _ hs ↦ by
  induction hs with
  | basic _ hmem => exact hg _ hmem
  | univ => exact isOpen_univ
  | inter _ _ _ _ ih₁ ih₂ => exact ih₁.inter ih₂
  | sUnion _ _ ih => rw [preimage_sUnion]; exact isOpen_biUnion ih

/-- Enlarging the order topology of $\omega_1 + 1$ (`WithTop (ℵ₁ : Cardinal.{0}).ord.ToType`) by
making all points of $\omega_1$ isolated yields a space canonically homeomorphic to the one-point
Lindelöfication `OnePointLindelof DiscreteOmega1`, because subsets of $\omega_1$ bounded below
$\omega_1$ coincide with countable subsets of $\omega_1$. -/
noncomputable def homeomorphOnePointLindelofOmega1 :
    WithTopology (WithTop (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType)
      (Preorder.topology _ ⊓
        TopologicalSpace.generateFrom
          (Set.range fun a : (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType ↦ {(a : WithTop _)})) ≃ₜ
      OnePointLindelof DiscreteOmega1 := by
  let W := WithTop (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType
  let tOrd : TopologicalSpace W := Preorder.topology W
  let tIso : TopologicalSpace W :=
    TopologicalSpace.generateFrom (Set.range fun a : (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType ↦
      {(a : W)})
  let tD : TopologicalSpace W := tOrd ⊓ tIso
  let X := WithTopology W tD
  let toD : (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType → DiscreteOmega1 :=
    WithTopology.toTopology ⊥
  let e : X ≃ OnePointLindelof DiscreteOmega1 :=
    { toFun := fun x ↦ WithTop.recTopCoe OnePointLindelof.infty
        (fun a ↦ OnePointLindelof.some (toD a)) (WithTopology.ofTopology x)
      invFun := fun y ↦ WithTopology.toTopology tD <| match y with
        | none => ⊤
        | Option.some d =>
          ((WithTopology.ofTopology d : (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType) : W)
      left_inv := fun x ↦ by
        obtain ⟨w, rfl⟩ := WithTopology.toTopology_surjective tD x
        cases w using WithTop.recTopCoe <;> rfl
      right_inv := fun y ↦ by cases y <;> rfl }
  have he_top : e (WithTopology.toTopology tD ⊤) = OnePointLindelof.infty := rfl
  have he_coe : ∀ a : (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType,
      e (WithTopology.toTopology tD (a : W)) = OnePointLindelof.some (toD a) := fun _ ↦ rfl
  have hsingle : ∀ a : (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType,
      IsOpen ({WithTopology.toTopology tD (a : W)} : Set X) := fun a ↦ by
    rw [WithTopology.isOpen_iff]
    have hpre : WithTopology.toTopology tD ⁻¹' {WithTopology.toTopology tD (a : W)} = {(a : W)} :=
      Set.ext fun _ ↦ (WithTopology.toTopology_injective tD).eq_iff
    rw [hpre]; exact (inf_le_right : tD ≤ tIso) _ (GenerateOpen.basic _ ⟨a, rfl⟩)
  refine
    { toEquiv := e
      continuous_toFun := continuous_def.mpr fun U hUo ↦ by
        change IsOpen (e ⁻¹' U)
        let SU : Set X := ⋃ (a : (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType)
          (_ : OnePointLindelof.some (toD a) ∈ U), {WithTopology.toTopology tD (a : W)}
        have hSU_open : IsOpen SU := isOpen_iUnion fun a ↦ isOpen_iUnion fun _ ↦ hsingle a
        have hSU_coe : ∀ a : (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType,
            WithTopology.toTopology tD (a : W) ∈ SU ↔ OnePointLindelof.some (toD a) ∈ U := fun a ↦
          ⟨fun h ↦ by
            obtain ⟨b, hb, hba⟩ := mem_iUnion₂.mp h
            cases WithTop.coe_inj.mp (WithTopology.toTopology_injective tD hba); exact hb,
            fun ha ↦ mem_iUnion₂.mpr ⟨a, ha, rfl⟩⟩
        have hSU_top : WithTopology.toTopology tD ⊤ ∉ SU := fun h ↦ by
          obtain ⟨a, -, ha⟩ := mem_iUnion₂.mp h
          exact WithTop.top_ne_coe (WithTopology.toTopology_injective tD ha)
        by_cases hinf : OnePointLindelof.infty ∈ U
        · obtain ⟨α₀, hα₀⟩ := DiscreteOmega1.exists_forall_lt_of_countable
            (OnePointLindelof.isOpen_iff.mp hUo hinf)
          let a₀ : (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType := WithTopology.ofTopology α₀
          have hIoi : IsOpen (WithTopology.ofTopology ⁻¹' Set.Ioi (a₀ : W) : Set X) := by
            rw [WithTopology.isOpen_iff]
            exact (inf_le_left : tD ≤ tOrd) _ (GenerateOpen.basic _ ⟨(a₀ : W), Or.inl rfl⟩)
          have heq : e ⁻¹' U = (WithTopology.ofTopology ⁻¹' Set.Ioi (a₀ : W)) ∪ SU := by
            ext x; obtain ⟨w, rfl⟩ := WithTopology.toTopology_surjective tD x
            cases w using WithTop.recTopCoe with
            | top => exact ⟨fun _ ↦ Or.inl (WithTop.coe_lt_top a₀), fun _ ↦ hinf⟩
            | coe a =>
              refine ⟨fun ha ↦ Or.inr ((hSU_coe a).mpr ha), fun h ↦ h.elim (fun hlt ↦ ?_)
                (hSU_coe a).mp⟩
              by_contra hn
              exact lt_asymm (WithTop.coe_lt_coe.mp hlt)
                (Ordinal.ToType.mk.symm.lt_iff_lt.mp (hα₀ (toD a) hn))
          rw [heq]; exact hIoi.union hSU_open
        · have heq : e ⁻¹' U = SU := by
            ext x; obtain ⟨w, rfl⟩ := WithTopology.toTopology_surjective tD x
            cases w using WithTop.recTopCoe with
            | top => exact ⟨fun h ↦ False.elim (hinf h), fun h ↦ False.elim (hSU_top h)⟩
            | coe a => exact (hSU_coe a).symm
          rw [heq]; exact hSU_open
      continuous_invFun := by
        let h : W ≃ OnePointLindelof DiscreteOmega1 := (WithTopology.equiv W tD).symm.trans e
        have hpush_eq : ∀ s : Set W, h.symm ⁻¹' s = e '' (WithTopology.toTopology tD '' s) :=
          fun s ↦ Set.ext fun y ↦
            ⟨fun hy ↦ ⟨e.symm y, ⟨h.symm y, hy, rfl⟩, e.apply_symm_apply y⟩,
              by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; change h.symm (h w) ∈ s; simpa using hw⟩
        have hg_ord : ∀ s, IsOpen[tOrd] s → IsOpen (h.symm ⁻¹' s) :=
          isOpen_preimage_of_generateFrom h.symm <| by
            rintro _ ⟨x, rfl | rfl⟩
            · cases x using WithTop.recTopCoe with
              | top =>
                have heq : h.symm ⁻¹' Set.Ioi (⊤ : W) = ∅ := by simp [hpush_eq]
                exact heq ▸ isOpen_empty
              | coe a =>
                refine OnePointLindelof.isOpen_iff.mpr fun _ ↦
                  (DiscreteOmega1.countable_Iic (toD a)).mono fun d hd ↦ ?_
                rw [Set.mem_Iic, ← DiscreteOmega1.toOrd_le_toOrd]
                by_contra! hlt
                let d' : (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType := WithTopology.ofTopology d
                have hlt' : a < d' := Ordinal.ToType.mk.symm.lt_iff_lt.mpr hlt
                rw [hpush_eq] at hd
                exact hd ⟨WithTopology.toTopology tD (d' : W),
                  ⟨(d' : W), WithTop.coe_lt_coe.mpr hlt', rfl⟩, he_coe d'⟩
            · refine OnePointLindelof.isOpen_iff.mpr fun htop ↦ False.elim ?_
              rw [hpush_eq] at htop; obtain ⟨_, ⟨w, hw, rfl⟩, hew⟩ := htop
              have hw_top : w = ⊤ := WithTopology.toTopology_injective tD
                (e.injective (hew.trans he_top.symm))
              exact lt_irrefl ⊤ (lt_of_lt_of_le (hw_top ▸ hw : (⊤ : W) < x) le_top)
        have hg_iso : ∀ s, IsOpen[tIso] s → IsOpen (h.symm ⁻¹' s) :=
          isOpen_preimage_of_generateFrom h.symm <| by
            rintro _ ⟨a, rfl⟩
            have heq : h.symm ⁻¹' {(a : W)} = {OnePointLindelof.some (toD a)} := by
              simp only [hpush_eq, image_singleton, he_coe]
            exact heq ▸ (OnePointLindelof.isClopen_singleton_some (toD a)).isOpen
        refine continuous_def.mpr fun U hUo ↦ ?_
        rw [WithTopology.isOpen_iff] at hUo
        exact (le_inf hg_ord hg_iso : TopologicalSpace.coinduced h.symm inferInstance ≤ tD) _ hUo }

/-- The Tychonoff plank $\mathbb{T}$ (`Ordinal.DeletedPlank`) is a Tychonoff ($T_{3\frac{1}{2}}$)
space. -/
theorem t35Space_tychonoffPlank : T35Space TychonoffPlank := by
  have : NormalSpace (OnePoint (Set.Iio (Ordinal.omega.{0} 1)) × OnePoint ℕ) :=
    NormalSpace.of_compactSpace_r1Space
  exact Ordinal.DeletedPlank.isOpenEmbedding_val.isEmbedding.t35Space

/-- Top line $T = \omega_1 \times \{\omega_0\}$ of `TychonoffPlank`. -/
@[expose] def tychonoffPlankTop : Set TychonoffPlank :=
  {p | p.val.1 ≠ ∞ ∧ p.val.2 = ∞}

theorem tychonoffPlankTop_def :
    tychonoffPlankTop = {p : TychonoffPlank | p.val.1 ≠ ∞ ∧ p.val.2 = ∞} := rfl

@[simp, grind =] theorem mem_tychonoffPlankTop_iff {p : TychonoffPlank} :
    p ∈ tychonoffPlankTop ↔ p.val.1 ≠ ∞ ∧ p.val.2 = ∞ := Iff.rfl

/-- Right-hand side $R = \{\omega_1\} \times \omega_0$ of `TychonoffPlank`. -/
@[expose] def tychonoffPlankRight : Set TychonoffPlank :=
  {p | p.val.1 = ∞ ∧ p.val.2 ≠ ∞}

theorem tychonoffPlankRight_def :
    tychonoffPlankRight = {p : TychonoffPlank | p.val.1 = ∞ ∧ p.val.2 ≠ ∞} := rfl

@[simp, grind =] theorem mem_tychonoffPlankRight_iff {p : TychonoffPlank} :
    p ∈ tychonoffPlankRight ↔ p.val.1 = ∞ ∧ p.val.2 ≠ ∞ := Iff.rfl

private noncomputable def tychonoffPlankHomeomorphSubtype :
    TychonoffPlank ≃ₜ
      {p : OnePoint (Set.Iio (Ordinal.omega.{0} 1)) × OnePoint ℕ // p ≠ (∞, ∞)} where
  toFun z := ⟨z.val, z.val_ne_infty⟩
  invFun p := Ordinal.DeletedPlank.mk p.1 p.2
  left_inv _ := Ordinal.DeletedPlank.ext rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun :=
    Ordinal.DeletedPlank.isOpenEmbedding_val.continuous.subtype_mk _
  continuous_invFun :=
    Ordinal.DeletedPlank.isOpenEmbedding_val.isInducing.continuous_iff.mpr continuous_subtype_val

/-- The top line and right-hand side of `TychonoffPlank` cannot be separated by disjoint open
subsets. -/
theorem not_separatedNhds_tychonoffPlankTop_tychonoffPlankRight :
    ¬ SeparatedNhds tychonoffPlankTop tychonoffPlankRight := by
  let e := tychonoffPlankHomeomorphSubtype
  have hT_img : e '' tychonoffPlankTop = {p | p.1.1 ≠ ∞ ∧ p.1.2 = ∞} := by
    ext p; exact ⟨by rintro ⟨z, hz, rfl⟩; exact hz,
      fun hp ↦ ⟨e.symm p, hp, e.apply_symm_apply p⟩⟩
  have hR_img : e '' tychonoffPlankRight = {p | p.1.1 = ∞ ∧ p.1.2 ≠ ∞} := by
    ext p; exact ⟨by rintro ⟨z, hz, rfl⟩; exact hz,
      fun hp ↦ ⟨e.symm p, hp, e.apply_symm_apply p⟩⟩
  have hsep_img : ¬ SeparatedNhds (e '' tychonoffPlankTop) (e '' tychonoffPlankRight) := by
    rw [hT_img, hR_img]
    refine not_separatedNhds_of_plank ?_ OnePoint.coe_ne_infty tendsto_coe_onePoint_nat
      (fun _ hx ↦ ⟨hx, rfl⟩) (fun n ↦ ⟨rfl, OnePoint.coe_ne_infty n⟩)
    intro A hA
    have hbd : ∀ n : ℕ, ∃ b : Set.Iio (Ordinal.omega.{0} 1),
        ∀ x : Set.Iio (Ordinal.omega.{0} 1), b < x → (x : OnePoint _) ∈ A n := fun n ↦ by
      obtain ⟨U, hUA, hUo, hinfU⟩ := mem_nhds_iff.mp (hA n)
      obtain ⟨b, hb⟩ := Ordinal.exists_subset_Iic_of_isCompact_Iio (Ordinal.omega_pos 1)
        ((OnePoint.isOpen_iff_of_mem hinfU).mp hUo).2
      refine ⟨b, fun x hbx ↦ hUA ?_⟩
      by_contra hxU
      exact not_le_of_gt hbx (hb hxU)
    choose b hb using hbd
    let B : Ordinal.{0} := ⨆ n : ℕ, (b n).1
    have hB : B + 1 < Ordinal.omega.{0} 1 :=
      (Cardinal.isSuccLimit_omega 1).add_one_lt (Ordinal.iSup_lt_omega_one fun n ↦ (b n).2)
    let x₀ : Set.Iio (Ordinal.omega.{0} 1) := ⟨B + 1, hB⟩
    refine ⟨x₀, OnePoint.coe_ne_infty x₀, fun n ↦ hb n x₀ ?_⟩
    exact Subtype.coe_lt_coe.mp
      (lt_of_le_of_lt (le_ciSup Ordinal.bddAbove_of_small n) (Order.lt_succ B))
  intro ⟨U, V, hUo, hVo, hTU, hRV, hdisj⟩
  refine hsep_img ⟨e.symm ⁻¹' U, e.symm ⁻¹' V,
    hUo.preimage e.symm.continuous, hVo.preimage e.symm.continuous,
    by rintro _ ⟨z, hz, rfl⟩; simpa using hTU hz,
    by rintro _ ⟨z, hz, rfl⟩; simpa using hRV hz,
    Set.disjoint_left.mpr fun p hpU hpV ↦ Set.disjoint_left.mp hdisj hpU hpV⟩

/-- The Tychonoff plank $\mathbb{T}$ is not normal. -/
theorem not_normalSpace_tychonoffPlank : ¬ NormalSpace TychonoffPlank := by
  have hT_eq : tychonoffPlankTop =
      (fun p : TychonoffPlank ↦ p.val.2) ⁻¹' {(∞ : OnePoint ℕ)} := by
    ext p
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun h1 ↦ p.val_ne_infty (Prod.ext h1 h), h⟩⟩
  have hR_eq : tychonoffPlankRight =
      (fun p : TychonoffPlank ↦ p.val.1) ⁻¹' {(∞ : OnePoint _)} := by
    ext p
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun h2 ↦ p.val_ne_infty (Prod.ext h h2)⟩⟩
  have hc : Continuous (Ordinal.DeletedPlank.val : TychonoffPlank → _) :=
    Ordinal.DeletedPlank.isOpenEmbedding_val.continuous
  exact not_normalSpace_of_not_separatedNhds
    (hT_eq ▸ isClosed_singleton.preimage (continuous_snd.comp hc))
    (hR_eq ▸ isClosed_singleton.preimage (continuous_fst.comp hc))
    (Set.disjoint_left.mpr fun p (h₁ : p ∈ tychonoffPlankTop) (h₂ : p ∈ tychonoffPlankRight) ↦
      h₁.1 h₂.1)
    not_separatedNhds_tychonoffPlankTop_tychonoffPlankRight

/-- Canonical homeomorphism between `TychonoffPlank` and the punctured product of closed ordinal
intervals $([0, \omega_1] \times [0, \omega_0]) \setminus \{(\omega_1, \omega_0)\}$. -/
noncomputable def tychonoffPlankHomeomorphOrdinalIicProd :
    TychonoffPlank ≃ₜ
      {p : Set.Iic (Ordinal.omega.{0} 1) × Set.Iic Ordinal.omega0.{0} //
        p ≠ (⟨Ordinal.omega.{0} 1, self_mem_Iic⟩, ⟨Ordinal.omega0.{0}, self_mem_Iic⟩)} := by
  let eProd := Ordinal.onePointIioOmegaOneHomeomorphIicOmegaOne.prodCongr
    Ordinal.onePointNatHomeomorphIicOmega0
  have heProd_inf : eProd (∞, ∞) =
      (⟨Ordinal.omega.{0} 1, self_mem_Iic⟩, ⟨Ordinal.omega0.{0}, self_mem_Iic⟩) := rfl
  refine
    { toFun := fun z ↦ ⟨eProd z.val,
      fun h ↦ z.val_ne_infty (eProd.injective (h.trans heProd_inf.symm))⟩
      invFun := fun p ↦ Ordinal.DeletedPlank.mk (eProd.symm p.1)
        (fun h ↦ p.2 (eProd.symm.injective (h.trans (eProd.symm_apply_apply _).symm)))
      left_inv := fun z ↦ Ordinal.DeletedPlank.ext (eProd.symm_apply_apply z.val)
      right_inv := fun p ↦ Subtype.ext (eProd.apply_symm_apply p.1)
      continuous_toFun :=
        (eProd.continuous.comp Ordinal.DeletedPlank.isOpenEmbedding_val.continuous).subtype_mk _
      continuous_invFun :=
        Ordinal.DeletedPlank.isOpenEmbedding_val.isInducing.continuous_iff.mpr
          (eProd.symm.continuous.comp continuous_subtype_val) }

/-- The Dieudonné plank $\mathbb{D}$ is a Tychonoff ($T_{3\frac{1}{2}}$) space. -/
theorem instT35SpaceDieudonnePlank : T35Space DieudonnePlank :=
  inferInstance

/-- Top line $T = \omega_1 \times \{\omega_0\}$ of `DieudonnePlank`. -/
@[expose] def dieudonnePlankTop : Set DieudonnePlank :=
  {p | p.1.1 ≠ OnePointLindelof.infty ∧ p.1.2 = ∞}

theorem dieudonnePlankTop_def :
    dieudonnePlankTop = {p : DieudonnePlank | p.1.1 ≠ OnePointLindelof.infty ∧ p.1.2 = ∞} := rfl

@[simp, grind =] theorem mem_dieudonnePlankTop_iff {p : DieudonnePlank} :
    p ∈ dieudonnePlankTop ↔ p.1.1 ≠ OnePointLindelof.infty ∧ p.1.2 = ∞ := Iff.rfl

/-- Right-hand side $R = \{\omega_1\} \times \omega_0$ of `DieudonnePlank`. -/
@[expose] def dieudonnePlankRight : Set DieudonnePlank :=
  {p | p.1.1 = OnePointLindelof.infty ∧ p.1.2 ≠ ∞}

theorem dieudonnePlankRight_def :
    dieudonnePlankRight = {p : DieudonnePlank | p.1.1 = OnePointLindelof.infty ∧ p.1.2 ≠ ∞} := rfl

@[simp, grind =] theorem mem_dieudonnePlankRight_iff {p : DieudonnePlank} :
    p ∈ dieudonnePlankRight ↔ p.1.1 = OnePointLindelof.infty ∧ p.1.2 ≠ ∞ := Iff.rfl

/-- The top line and right-hand side of `DieudonnePlank` cannot be separated by disjoint open
subsets. -/
theorem not_separatedNhds_dieudonnePlankTop_dieudonnePlankRight :
    ¬ SeparatedNhds dieudonnePlankTop dieudonnePlankRight :=
  not_separatedNhds_of_plank exists_ne_mem_iInter_nhds_onePointLindelof_omega1
    OnePoint.coe_ne_infty tendsto_coe_onePoint_nat
    (fun _ hx ↦ ⟨hx, rfl⟩) (fun n ↦ ⟨rfl, OnePoint.coe_ne_infty n⟩)

/-- The Dieudonné plank $\mathbb{D}$ is not normal. -/
theorem not_normalSpace_dieudonnePlank : ¬ NormalSpace DieudonnePlank :=
  not_normalSpace_corner_plank (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
    not_separatedNhds_dieudonnePlankTop_dieudonnePlankRight

end ClassicalPlanks

/-! ### 2. The plank $\mathbb{J}$ (`PlankJ`) -/

/-- The plank $\mathbb{J}$ is a Tychonoff ($T_{3\frac{1}{2}}$) space. -/
theorem instT35SpacePlankJ : T35Space PlankJ :=
  inferInstance

namespace PlankJ

/-- Continuity of the ambient inclusion `PlankJ → OnePoint DiscreteOmega1 × OnePoint ℕ`. -/
theorem continuous_val :
    Continuous (Subtype.val : PlankJ → OnePoint DiscreteOmega1 × OnePoint ℕ) :=
  continuous_subtype_val

/-- Interior grid point $(\alpha, n) \in \omega_1 \times \omega_0 \subseteq \mathbb{J}$. -/
@[expose] def cell (α : DiscreteOmega1) (n : ℕ) : PlankJ :=
  ⟨((α : OnePoint DiscreteOmega1), (n : OnePoint ℕ)), by simp⟩

theorem cell_def (α : DiscreteOmega1) (n : ℕ) :
    cell α n = ⟨((α : OnePoint DiscreteOmega1), (n : OnePoint ℕ)), by simp⟩ := rfl

@[simp, grind =] theorem coe_cell (α : DiscreteOmega1) (n : ℕ) :
    (cell α n).1 = ((α : OnePoint DiscreteOmega1), (n : OnePoint ℕ)) := rfl

/-- Top-line point $(\alpha, \omega_0) \in \omega_1 \times \{\omega_0\} \subseteq \mathbb{J}$. -/
@[expose] def topPt (α : DiscreteOmega1) : PlankJ :=
  ⟨((α : OnePoint DiscreteOmega1), ∞), by simp⟩

theorem topPt_def (α : DiscreteOmega1) :
    topPt α = ⟨((α : OnePoint DiscreteOmega1), ∞), by simp⟩ := rfl

@[simp, grind =] theorem coe_topPt (α : DiscreteOmega1) :
    (topPt α).1 = ((α : OnePoint DiscreteOmega1), ∞) := rfl

theorem topPt_injective : Injective topPt := fun _ _ h ↦
  OnePoint.coe_injective (Prod.mk.inj (Subtype.ext_iff.mp h)).1

/-- Right-edge point $(\omega_1, n) \in \{\omega_1\} \times \omega_0 \subseteq \mathbb{J}$. -/
@[expose] def rightPt (n : ℕ) : PlankJ := ⟨(∞, (n : OnePoint ℕ)), by simp⟩

theorem rightPt_def (n : ℕ) : rightPt n = ⟨(∞, (n : OnePoint ℕ)), by simp⟩ := rfl

@[simp, grind =] theorem coe_rightPt (n : ℕ) : (rightPt n).1 = (∞, (n : OnePoint ℕ)) := rfl

theorem rightPt_injective : Injective rightPt := fun _ _ h ↦
  OnePoint.coe_injective (Prod.mk.inj (Subtype.ext_iff.mp h)).2

end PlankJ

/-- Top line $T = \omega_1 \times \{\omega_0\}$ of `PlankJ`. -/
@[expose] def plankJTop : Set PlankJ := {p | p.1.1 ≠ ∞ ∧ p.1.2 = ∞}

theorem plankJTop_def : plankJTop = {p : PlankJ | p.1.1 ≠ ∞ ∧ p.1.2 = ∞} := rfl

@[simp, grind =] theorem mem_plankJTop_iff {p : PlankJ} :
    p ∈ plankJTop ↔ p.1.1 ≠ ∞ ∧ p.1.2 = ∞ := Iff.rfl

theorem mem_plankJTop_iff_snd {p : PlankJ} : p ∈ plankJTop ↔ p.1.2 = ∞ :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨fun h1 ↦ p.2 (Prod.ext h1 h), h⟩⟩

/-- Right-hand side $R = \{\omega_1\} \times \omega_0$ of `PlankJ`. -/
@[expose] def plankJRight : Set PlankJ := {p | p.1.1 = ∞ ∧ p.1.2 ≠ ∞}

theorem plankJRight_def : plankJRight = {p : PlankJ | p.1.1 = ∞ ∧ p.1.2 ≠ ∞} := rfl

@[simp, grind =] theorem mem_plankJRight_iff {p : PlankJ} :
    p ∈ plankJRight ↔ p.1.1 = ∞ ∧ p.1.2 ≠ ∞ := Iff.rfl

theorem mem_plankJRight_iff_fst {p : PlankJ} : p ∈ plankJRight ↔ p.1.1 = ∞ :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun h2 ↦ p.2 (Prod.ext h h2)⟩⟩

/-- `plankJTop` is closed in `PlankJ`. -/
theorem isClosed_plankJTop : IsClosed plankJTop := by
  have heq : plankJTop = (fun p : PlankJ ↦ p.1.2) ⁻¹' {∞} := Set.ext fun _ ↦ mem_plankJTop_iff_snd
  exact heq ▸ isClosed_singleton.preimage (continuous_snd.comp PlankJ.continuous_val)

/-- `plankJRight` is closed in `PlankJ`. -/
theorem isClosed_plankJRight : IsClosed plankJRight := by
  have heq : plankJRight = (fun p : PlankJ ↦ p.1.1) ⁻¹' {∞} :=
    Set.ext fun _ ↦ mem_plankJRight_iff_fst
  exact heq ▸ isClosed_singleton.preimage (continuous_fst.comp PlankJ.continuous_val)

/-- `plankJTop` and `plankJRight` are disjoint. -/
theorem disjoint_plankJTop_plankJRight : Disjoint plankJTop plankJRight :=
  Set.disjoint_left.mpr fun (_ : PlankJ) h₁ h₂ ↦ h₁.1 h₂.1

/-- `plankJTop` is homeomorphic to the discrete space `DiscreteOmega1` of size $\aleph_1$. -/
noncomputable def plankJTopHomeomorph : plankJTop ≃ₜ DiscreteOmega1 :=
  have : DiscreteTopology plankJTop :=
    (discreteEdgeHomeomorph (S := plankJTop) (fun q : PlankJ ↦ q.1.1)
      (continuous_fst.comp PlankJ.continuous_val)
      (↑) OnePoint.coe_injective (fun α ↦ (isClopen_singleton_coe_onePoint α).isOpen)
      (fun α ↦ ⟨PlankJ.topPt α, OnePoint.coe_ne_infty α, rfl⟩) (fun _ ↦ rfl)
      fun ⟨_, hp₁, hp₂⟩ ↦ let ⟨α, hα⟩ := OnePoint.ne_infty_iff_exists.mp hp₁
        ⟨α, hα, Subtype.ext (Subtype.ext (Prod.ext hα hp₂.symm))⟩).isEmbedding.discreteTopology
  Equiv.toHomeomorphOfDiscrete
    { toFun := fun p ↦ (OnePoint.ne_infty_iff_exists.mp p.2.1).choose
      invFun := fun α ↦ ⟨PlankJ.topPt α, OnePoint.coe_ne_infty α, rfl⟩
      left_inv := fun ⟨_, hp₁, hp₂⟩ ↦ Subtype.ext (Subtype.ext
        (Prod.ext (OnePoint.ne_infty_iff_exists.mp hp₁).choose_spec hp₂.symm))
      right_inv := fun α ↦ OnePoint.coe_injective
        (OnePoint.ne_infty_iff_exists.mp (OnePoint.coe_ne_infty α)).choose_spec }

/-- `plankJRight` is homeomorphic to the discrete space $\mathbb{N}$. -/
noncomputable def plankJRightHomeomorphNat : plankJRight ≃ₜ ℕ :=
  have : DiscreteTopology plankJRight :=
    (discreteEdgeHomeomorph (S := plankJRight) (fun q : PlankJ ↦ q.1.2)
      (continuous_snd.comp PlankJ.continuous_val)
      (↑) OnePoint.coe_injective (fun n ↦ (isClopen_singleton_coe_onePoint n).isOpen)
      (fun n ↦ ⟨PlankJ.rightPt n, rfl, OnePoint.coe_ne_infty n⟩) (fun _ ↦ rfl)
      fun ⟨_, hp₁, hp₂⟩ ↦ let ⟨n, hn⟩ := OnePoint.ne_infty_iff_exists.mp hp₂
        ⟨n, hn, Subtype.ext (Subtype.ext (Prod.ext hp₁.symm hn))⟩).isEmbedding.discreteTopology
  Equiv.toHomeomorphOfDiscrete
    { toFun := fun p ↦ (OnePoint.ne_infty_iff_exists.mp p.2.2).choose
      invFun := fun n ↦ ⟨PlankJ.rightPt n, rfl, OnePoint.coe_ne_infty n⟩
      left_inv := fun ⟨_, hp₁, hp₂⟩ ↦ Subtype.ext (Subtype.ext
        (Prod.ext hp₁.symm (OnePoint.ne_infty_iff_exists.mp hp₂).choose_spec))
      right_inv := fun n ↦ OnePoint.coe_injective
        (OnePoint.ne_infty_iff_exists.mp (OnePoint.coe_ne_infty n)).choose_spec }

/-- The right-hand side `plankJRight` is a closed copy of $\mathbb{N}$ in `PlankJ`. -/
theorem isClosedCopyOfNat_plankJRight : IsClosedCopyOfNat plankJRight :=
  ⟨isClosed_plankJRight, ⟨plankJRightHomeomorphNat⟩⟩

/-- In `PlankJ`, the top line $T$ and right-hand side $R$ cannot be separated by disjoint open
subsets. -/
theorem not_separatedNhds_plankJTop_plankJRight : ¬ SeparatedNhds plankJTop plankJRight :=
  not_separatedNhds_of_plank exists_ne_mem_iInter_nhds_onePoint_omega1
    OnePoint.coe_ne_infty tendsto_coe_onePoint_nat
    (fun _ hx ↦ ⟨hx, rfl⟩) (fun n ↦ ⟨rfl, OnePoint.coe_ne_infty n⟩)

/-- The plank $\mathbb{J}$ is not normal. -/
theorem not_normalSpace_plankJ : ¬ NormalSpace PlankJ :=
  not_normalSpace_of_not_separatedNhds isClosed_plankJTop isClosed_plankJRight
    disjoint_plankJTop_plankJRight not_separatedNhds_plankJTop_plankJRight

/-- The union $T \cup R$ of the top line and right-hand side is not $C^*$-embedded in `PlankJ`. -/
theorem not_isCStarEmbedded_plankJTop_union_plankJRight :
    ¬ IsCStarEmbedded (plankJTop ∪ plankJRight) :=
  not_isCStarEmbedded_union_of_not_separatedNhds isClosed_plankJTop isClosed_plankJRight
    disjoint_plankJTop_plankJRight not_separatedNhds_plankJTop_plankJRight

/-- For every continuous function $f \in C(\mathbb{J}, \mathbb{R})$ and every $n \in \mathbb{N}$,
the set $\{\alpha \in \omega_1 \mid f(\alpha, n) \ne f(\omega_1, n)\}$ is countable. -/
theorem countable_ne_rightPt_plankJ (f : C(PlankJ, ℝ)) (n : ℕ) :
    {α : DiscreteOmega1 | f (PlankJ.cell α n) ≠ f (PlankJ.rightPt n)}.Countable :=
  countable_ne_infty_of_continuous_onePoint (fun x ↦ f ⟨(x, (n : OnePoint ℕ)), by simp⟩)
    (f.continuous.comp (Continuous.subtype_mk (continuous_id.prodMk continuous_const)
      fun _ ↦ by simp))

/-- **Tail constancy of continuous functions on $\mathbb{J}$**: for every continuous function
$f \in C(\mathbb{J}, \mathbb{R})$, there exists $\alpha \in \omega_1$ such that:
1. $f(\beta, n) = f(\omega_1, n)$ for all $n \in \mathbb{N}$ and all $\beta \ge \alpha$;
2. $f(\beta, \omega_0) = f(\alpha, \omega_0)$ for all $\beta \ge \alpha$; and
3. $\lim_{n \to \infty} f(\omega_1, n) = f(\alpha, \omega_0)$. -/
theorem exists_tail_eq_of_continuous_plankJ (f : C(PlankJ, ℝ)) :
    ∃ α : DiscreteOmega1,
      (∀ (n : ℕ) (β : DiscreteOmega1), α ≤ β → f (PlankJ.cell β n) = f (PlankJ.rightPt n)) ∧
      (∀ β : DiscreteOmega1, α ≤ β → f (PlankJ.topPt β) = f (PlankJ.topPt α)) ∧
      Tendsto (fun n : ℕ ↦ f (PlankJ.rightPt n)) atTop (𝓝 (f (PlankJ.topPt α))) := by
  obtain ⟨α, hα⟩ := DiscreteOmega1.exists_forall_lt_of_countable
    (Set.countable_iUnion (countable_ne_rightPt_plankJ f))
  have hcell : ∀ (n : ℕ) (β : DiscreteOmega1), α ≤ β →
      f (PlankJ.cell β n) = f (PlankJ.rightPt n) := fun n β hle ↦ by
    by_contra hne; exact not_lt_of_ge hle (hα β (Set.mem_iUnion.mpr ⟨n, hne⟩))
  have htend : ∀ β : DiscreteOmega1, α ≤ β →
      Tendsto (fun n : ℕ ↦ f (PlankJ.rightPt n)) atTop (𝓝 (f (PlankJ.topPt β))) := fun β hle ↦ by
    have hlim : Tendsto (fun n : ℕ ↦ PlankJ.cell β n) atTop (𝓝 (PlankJ.topPt β)) :=
      tendsto_subtype_rng.mpr (tendsto_const_nhds.prodMk_nhds tendsto_coe_onePoint_nat)
    exact ((f.continuous.tendsto (PlankJ.topPt β)).comp hlim).congr fun n ↦ hcell n β hle
  exact ⟨α, hcell, fun β hle ↦ tendsto_nhds_unique (htend β hle) (htend α le_rfl), htend α le_rfl⟩

/-- The top line $T = \omega_1 \times \{\omega_0\}$ is not $C^*$-embedded in `PlankJ`, witnessed by
the odd-ordinal parity function $\langle \alpha, \omega_0 \rangle \mapsto (\alpha \bmod 2)$. -/
theorem not_isCStarEmbedded_plankJTop : ¬ IsCStarEmbedded plankJTop := by
  intro hcs; have : DiscreteTopology plankJTop := plankJTopHomeomorph.isEmbedding.discreteTopology
  let f : plankJTop →ᵇ ℝ :=
    { toFun := fun p ↦ DiscreteOmega1.modTwo (plankJTopHomeomorph p)
      continuous_toFun := continuous_of_discreteTopology
      map_bounded' := ⟨1, fun _ _ ↦ Real.dist_le_of_mem_Icc_01
        (DiscreteOmega1.modTwo_mem_Icc _) (DiscreteOmega1.modTwo_mem_Icc _)⟩ }
  obtain ⟨g, hg⟩ := hcs f
  obtain ⟨α, -, htop, -⟩ := exists_tail_eq_of_continuous_plankJ g.toContinuousMap
  have hval : ∀ β : DiscreteOmega1, g (PlankJ.topPt β) = DiscreteOmega1.modTwo β := fun β ↦
    (DFunLike.congr_fun hg ⟨PlankJ.topPt β, OnePoint.coe_ne_infty β, rfl⟩).trans
      (congrArg DiscreteOmega1.modTwo (plankJTopHomeomorph.apply_symm_apply β))
  have heq : g (PlankJ.topPt α.succ) = g (PlankJ.topPt α) :=
    htop α.succ (DiscreteOmega1.le_succ α)
  rw [hval α.succ, hval α] at heq; exact DiscreteOmega1.modTwo_succ_ne α heq

/-- The right-hand side $R = \{\omega_1\} \times \omega_0$ is not $C^*$-embedded in `PlankJ`,
witnessed by $\langle \omega_1, n \rangle \mapsto (n \bmod 2)$. -/
theorem not_isCStarEmbedded_plankJRight : ¬ IsCStarEmbedded plankJRight := by
  intro hcs
  have : DiscreteTopology plankJRight := plankJRightHomeomorphNat.isEmbedding.discreteTopology
  let f : plankJRight →ᵇ ℝ :=
    { toFun := fun p ↦ ((plankJRightHomeomorphNat p % 2 : ℕ) : ℝ)
      continuous_toFun := continuous_of_discreteTopology
      map_bounded' := ⟨1, fun _ _ ↦ Real.dist_le_of_mem_Icc_01
        ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt _ two_pos)⟩
        ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt _ two_pos)⟩⟩ }
  obtain ⟨g, hg⟩ := hcs f
  obtain ⟨_, -, -, hlim⟩ := exists_tail_eq_of_continuous_plankJ g.toContinuousMap
  have hval : ∀ n : ℕ, g (PlankJ.rightPt n) = ((n % 2 : ℕ) : ℝ) := fun n ↦ by
    have h2 : plankJRightHomeomorphNat ⟨PlankJ.rightPt n, rfl, OnePoint.coe_ne_infty n⟩ = n :=
      plankJRightHomeomorphNat.apply_symm_apply n
    exact (DFunLike.congr_fun hg ⟨PlankJ.rightPt n, rfl, OnePoint.coe_ne_infty n⟩).trans
      (congrArg (fun k : ℕ ↦ ((k % 2 : ℕ) : ℝ)) h2)
  refine not_tendsto_of_alternating_subseq hlim (s₀ := fun k ↦ 2 * k) (s₁ := fun k ↦ 2 * k + 1)
    (fun _ _ h ↦ by dsimp at h; omega) (fun _ _ h ↦ by dsimp at h; omega)
    (fun k ↦ (hval (2 * k)).trans (by simp)) fun k ↦ (hval (2 * k + 1)).trans ?_
  have hm : (2 * k + 1) % 2 = 1 := by omega
  simp [hm]

/-- No infinite subset of `plankJRight` is $C^*$-embedded in `PlankJ`. -/
theorem forall_infinite_subset_plankJRight_not_isCStarEmbedded {A : Set PlankJ}
    (hAR : A ⊆ plankJRight) (hAinf : A.Infinite) : ¬ IsCStarEmbedded A := by
  intro hcs; let S : Set ℕ := PlankJ.rightPt ⁻¹' A
  have hS_img : PlankJ.rightPt '' S = A :=
    Subset.antisymm (image_preimage_subset _ _) fun p hpA ↦ by
      obtain ⟨hp₁, hp₂⟩ := hAR hpA; obtain ⟨n, hn⟩ := OnePoint.ne_infty_iff_exists.mp hp₂
      have hp_eq : PlankJ.rightPt n = p := Subtype.ext (Prod.ext hp₁.symm hn)
      exact ⟨n, show PlankJ.rightPt n ∈ A by rw [hp_eq]; exact hpA, hp_eq⟩
  have : Infinite S := (show S.Infinite from fun hfin ↦ hAinf (hS_img ▸ hfin.image _)).to_subtype
  let e : ℕ ↪ S := Infinite.natEmbedding S
  have : DiscreteTopology A :=
    have : DiscreteTopology plankJRight := plankJRightHomeomorphNat.isEmbedding.discreteTopology
    (IsEmbedding.inclusion hAR).discreteTopology
  let E : Set A := Set.range (fun k : ℕ ↦ ⟨PlankJ.rightPt (e (2 * k)).1, (e (2 * k)).2⟩)
  let f : A →ᵇ ℝ :=
    { toFun := E.indicator 1, continuous_toFun := continuous_of_discreteTopology
      map_bounded' := ⟨1, fun x y ↦ by
        by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;> simp [hx, hy]⟩ }
  obtain ⟨g, hg⟩ := hcs f
  obtain ⟨_, -, -, hlim⟩ := exists_tail_eq_of_continuous_plankJ g.toContinuousMap
  refine not_tendsto_of_alternating_subseq hlim
    (s₀ := fun k ↦ (e (2 * k + 1)).1) (s₁ := fun k ↦ (e (2 * k)).1)
    (fun _ _ h ↦ by have := e.injective (Subtype.ext h); omega)
    (fun _ _ h ↦ by have := e.injective (Subtype.ext h); omega) (fun k ↦ ?_) (fun k ↦ ?_)
  · have hnot : (⟨PlankJ.rightPt (e (2 * k + 1)).1, (e (2 * k + 1)).2⟩ : A) ∉ E := by
      rintro ⟨_, hm⟩
      have := e.injective (Subtype.ext (PlankJ.rightPt_injective (congrArg Subtype.val hm))); omega
    exact (DFunLike.congr_fun hg _).trans (Set.indicator_of_notMem hnot 1)
  · have hmem : (⟨PlankJ.rightPt (e (2 * k)).1, (e (2 * k)).2⟩ : A) ∈ E := ⟨k, rfl⟩
    exact (DFunLike.congr_fun hg _).trans (Set.indicator_of_mem hmem 1)

/-- The family of zero sets of `PlankJ` whose intersection with the top line $T$ is co-countable in
$T$. -/
@[expose] def plankJTopTailZeroSets : Set (Set PlankJ) :=
  {Z ∈ zeroSets PlankJ | (PlankJ.topPt ⁻¹' Z)ᶜ.Countable}

theorem plankJTopTailZeroSets_def :
    plankJTopTailZeroSets = {Z ∈ zeroSets PlankJ | (PlankJ.topPt ⁻¹' Z)ᶜ.Countable} := rfl

@[simp, grind =] theorem mem_plankJTopTailZeroSets_iff {Z : Set PlankJ} :
    Z ∈ plankJTopTailZeroSets ↔ Z ∈ zeroSets PlankJ ∧ (PlankJ.topPt ⁻¹' Z)ᶜ.Countable := Iff.rfl

/-- `plankJTopTailZeroSets` has the countable intersection property. -/
theorem nonempty_iInter_plankJTopTailZeroSets (S : ℕ → Set PlankJ)
    (hS : ∀ n, S n ∈ plankJTopTailZeroSets) : (⋂ n, S n).Nonempty := by
  obtain ⟨α, hα⟩ := DiscreteOmega1.exists_forall_lt_of_countable
    (Set.countable_iUnion fun n ↦ (hS n).2)
  refine ⟨PlankJ.topPt α, Set.mem_iInter.mpr fun n ↦ ?_⟩
  by_contra hnot; exact lt_irrefl α (hα α (Set.mem_iUnion.mpr ⟨n, hnot⟩))

/-- `plankJTopTailZeroSets` is a zero-set ultrafilter on `PlankJ`. -/
theorem isSetUltrafilter_plankJTopTailZeroSets :
    IsSetUltrafilter (zeroSets PlankJ) plankJTopTailZeroSets := by
  have hbase : IsSetFilterBase (zeroSets PlankJ) plankJTopTailZeroSets :=
    ⟨⟨Set.univ, univ_mem_zeroSets, by simp⟩, fun _ h ↦ h.1,
      fun Z₁ ⟨hZ₁, hc₁⟩ Z₂ ⟨hZ₂, hc₂⟩ ↦
        ⟨Z₁ ∩ Z₂, ⟨inter_mem_zeroSets hZ₁ hZ₂, by
          rw [preimage_inter, compl_inter]; exact hc₁.union hc₂⟩,
          let ⟨α, hα⟩ := DiscreteOmega1.exists_forall_lt_of_countable (hc₁.union hc₂)
          ⟨PlankJ.topPt α, ⟨by_contra fun h1 ↦ lt_irrefl α (hα α (Or.inl h1)),
            by_contra fun h2 ↦ lt_irrefl α (hα α (Or.inr h2))⟩⟩,
          Subset.rfl⟩⟩
  rw [isSetUltrafilter_iff_forall_inter_nonempty (fun _ h₁ _ h₂ ↦ inter_mem_zeroSets h₁ h₂) hbase]
  intro Z hZ hinter
  obtain ⟨f, rfl⟩ := mem_zeroSets_iff.mp hZ
  obtain ⟨α, -, htop, -⟩ := exists_tail_eq_of_continuous_plankJ f
  by_cases hf0 : f (PlankJ.topPt α) = 0
  · refine ⟨⟨f, rfl⟩, (DiscreteOmega1.countable_Iio α).mono fun β hβ ↦ ?_⟩
    by_contra hge; exact hβ ((htop β (not_lt.mp hge)).trans hf0)
  · let r := f (PlankJ.topPt α); let g : C(PlankJ, ℝ) := f - ContinuousMap.const _ r
    have hg_mem : g.zeroSet ∈ plankJTopTailZeroSets := by
      refine ⟨⟨g, rfl⟩, (DiscreteOmega1.countable_Iio α).mono fun β hβ ↦ ?_⟩
      by_contra hge; exact hβ (sub_eq_zero.mpr (htop β (not_lt.mp hge)))
    obtain ⟨p, hp0, hpr⟩ := hinter g.zeroSet hg_mem
    exact False.elim (hf0 ((sub_eq_zero.mp hpr : f p = r).symm.trans hp0))

/-- The zero-set ultrafilter `plankJTopTailZeroSets` has empty total intersection. -/
theorem sInter_plankJTopTailZeroSets_eq_empty : ⋂₀ plankJTopTailZeroSets = ∅ := by
  ext p; simp only [mem_sInter, mem_empty_iff_false, iff_false]; push Not
  by_cases hp1 : p.1.1 = ∞
  · obtain ⟨n₀, hn₀⟩ := OnePoint.ne_infty_iff_exists.mp (fun h2 ↦ p.2 (Prod.ext hp1 h2))
    let L : Set PlankJ := ((fun q : PlankJ ↦ q.1.2) ⁻¹' {(n₀ : OnePoint ℕ)})ᶜ
    refine ⟨L, ⟨mem_zeroSets_of_isClopen (((isClopen_singleton_coe_onePoint n₀).preimage
      (continuous_snd.comp PlankJ.continuous_val)).compl), ?_⟩, by simp [L, hn₀]⟩
    have hpre : PlankJ.topPt ⁻¹' L = Set.univ := by ext; simp [L]
    rw [hpre, compl_univ]; exact countable_empty
  · obtain ⟨β₀, hβ₀⟩ := OnePoint.ne_infty_iff_exists.mp hp1
    let K : Set PlankJ := ((fun q : PlankJ ↦ q.1.1) ⁻¹' {(β₀ : OnePoint DiscreteOmega1)})ᶜ
    exact ⟨K, ⟨mem_zeroSets_of_isClopen (((isClopen_singleton_coe_onePoint β₀).preimage
      (continuous_fst.comp PlankJ.continuous_val)).compl),
      (Set.countable_singleton β₀).mono fun β hβ ↦ by simpa [K] using hβ⟩, by simp [K, hβ₀]⟩

/-- The plank $\mathbb{J}$ is not realcompact, proved via the free top-line zero-set ultrafilter
`plankJTopTailZeroSets` with the countable intersection property. -/
theorem not_isRealcompactSpace_plankJ : ¬ IsRealcompactSpace PlankJ := by
  rw [MeasureTheory.isRealcompactSpace_iff_hasNoFreeCIPSetUltrafilter_zeroSets,
    hasNoFreeCIPSetUltrafilter_iff]
  push Not
  exact ⟨plankJTopTailZeroSets, isSetUltrafilter_plankJTopTailZeroSets,
    nonempty_iInter_plankJTopTailZeroSets, sInter_plankJTopTailZeroSets_eq_empty⟩

/-- Alternative proof that $\mathbb{J}$ is not realcompact, using the non-compact closed subspace
`plankJRight` and `forall_infinite_subset_plankJRight_not_isCStarEmbedded`. -/
theorem not_isRealcompactSpace_plankJ_of_right : ¬ IsRealcompactSpace PlankJ :=
  not_isRealcompactSpace_of_closedCopyOfNat isClosedCopyOfNat_plankJRight
    fun _ hNR hN hC ↦ forall_infinite_subset_plankJRight_not_isCStarEmbedded hNR
      (isClosedCopyOfNat_iff_isClosed_discrete_countable_infinite.mp hN).2.2.2 hC.isCStarEmbedded

/-- The diagonal $\{\langle n, n \rangle : n \in \omega_0\} \subseteq \mathbb{J}$. -/
@[expose] noncomputable def plankJDiag : Set PlankJ :=
  Set.range (fun n : ℕ ↦ PlankJ.cell (DiscreteOmega1.ofNat n) n)

theorem plankJDiag_def :
    plankJDiag = Set.range (fun n : ℕ ↦ PlankJ.cell (DiscreteOmega1.ofNat n) n) := rfl

@[simp, grind =] theorem mem_plankJDiag_iff {p : PlankJ} :
    p ∈ plankJDiag ↔ ∃ n : ℕ, PlankJ.cell (DiscreteOmega1.ofNat n) n = p := Iff.rfl

private lemma plankJDiag_props : IsClopen plankJDiag ∧ IsClosedCopyOfNat plankJDiag := by
  refine isClopen_and_copyOfNat_plankDiag
    (fun _ _ h ↦ DiscreteOmega1.ofNat_injective (OnePoint.coe_injective h)) OnePoint.coe_injective
    (fun n ↦ (isClopen_singleton_coe_onePoint (DiscreteOmega1.ofNat n)).isOpen)
    (fun n ↦ (isClopen_singleton_coe_onePoint n).isOpen) (fun _ ↦ by simp) fun p hp2 ↦ ?_
  have hp2_inf : p.1.2 = ∞ := by
    by_contra hne; obtain ⟨m, hm⟩ := OnePoint.ne_infty_iff_exists.mp hne; exact hp2 ⟨m, hm⟩
  obtain ⟨α, hα⟩ := OnePoint.ne_infty_iff_exists.mp (fun h1 ↦ p.2 (Prod.ext h1 hp2_inf))
  exact ⟨{(α : OnePoint DiscreteOmega1)}, (isClopen_singleton_coe_onePoint α).isOpen, hα.symm,
    fun _ hn ↦ hα.symm.trans hn.symm⟩

/-- The diagonal `plankJDiag` is clopen in `PlankJ`. -/
theorem isClopen_plankJDiag : IsClopen plankJDiag := plankJDiag_props.1

/-- The diagonal `plankJDiag` is a closed copy of $\mathbb{N}$ in `PlankJ`. -/
theorem isClosedCopyOfNat_plankJDiag : IsClosedCopyOfNat plankJDiag := plankJDiag_props.2

/-- The plank $\mathbb{J}$ is not pseudocompact, since `plankJDiag` is a clopen infinite discrete
subset. -/
theorem not_isPseudocompact_plankJ : ¬ IsPseudocompact PlankJ := fun hps ↦
  @not_isCEmbedded_of_isPseudocompact_of_isClosedCopyOfNat PlankJ _ hps plankJDiag
    isClosedCopyOfNat_plankJDiag (isCEmbedded_of_isClopen isClopen_plankJDiag)

end Papers.arxiv_2211_16545
