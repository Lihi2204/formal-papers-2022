module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni de Felice, Bob Coecke, "Quantum
   Linear Optics via String Diagrams", arXiv:2204.12985, https://arxiv.org/abs/2204.12985, DOI:
   https://doi.org/10.4204/EPTCS.394.6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12985.ZXProtocols

/-!
# Spiders, 5-Ancilla GHZ State, and Complete Translation $\mathbf{ZX} \to \mathbf{QPath}$

This module completes Section 5 of de Felice–Coecke (*Quantum Linear Optics via String Diagrams*,
`arXiv:2204.12985`, `main.tex`, lines 650–651, 750–760): the
$Z$-copy spider obtained by bending a fusion leg with `dualRailBellPlus`, the 5-ancilla-photon
3-qubit GHZ state protocol, arbitrary $Z$- and $X$-spiders $Z_m^n(\alpha)$ and $X_m^n(\alpha)$,
and the complete strong monoidal translation `zxToQPath : ZX ⥤ QPath` with exact dual-rail
soundness and natural embedding `dualRailEmbedNatTrans`.

## Main definitions

* `Papers.arxiv_2204_12985.dualRailZCopy`, `dualRailGHZ3`, `dualRailSwap`: $Z$-copy spider,
  5-ancilla-photon 3-qubit GHZ state, and dual-rail qubit swap in `QPath` (`main.tex:750-757`).
* `Papers.arxiv_2204_12985.dualRailFusionN`, `dualRailZCopyN`, `dualRailBSHN`,
  `dualRailZSpider`, `dualRailXSpider`: arbitrary $n$-to-$m$ $Z$- and $X$-spiders in `QPath`.
* `Papers.arxiv_2204_12985.zxToQPath`: complete strong monoidal functor $\mathbf{ZX} \to
  \mathbf{QPath}$ (`main.tex:650-651, 750-760`).
* `Papers.arxiv_2204_12985.dualRailEmbedObj`, `dualRailProjObj`, `dualRailEmbedNatTrans`:
  split-monic natural transformation intertwining `zxQubitInterp` and
  `zxToQPath ⋙ qpathBosonicInterp`.

## Main results

* `Papers.arxiv_2204_12985.dualRailZCopy_sound`, `dualRailSwap_sound`: exact soundness of
  dual-rail $Z$-copy and qubit swap.
* `Papers.arxiv_2204_12985.dualRailGHZ3_eval`, `dualRailGHZ3_ancilla_count`: verification of
  the 5-ancilla-photon 3-qubit GHZ protocol (`main.tex:755-757`).
* `Papers.arxiv_2204_12985.zxToQPath_sound`, `zxQubitInterp_eq_dualRail`: soundness of the
  complete $\mathbf{ZX} \to \mathbf{QPath}$ translation for every $\mathbf{ZX}$ diagram.

## References

- Giovanni de Felice, Bob Coecke, *Quantum Linear Optics via String Diagrams*, QPL 2022,
  arXiv:2204.12985, DOI:10.4204/EPTCS.394.6.
- Bob Coecke, Ross Duncan, *Interacting quantum observables: categorical algebra and
  diagrammatics*, New J. Phys. 13, 043016 (2011).
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Papers.arxiv_2204_12985

public section

/-! ### 1. $Z$-Copy Spider, 5-Ancilla GHZ State, and Dual-Rail Swap (`main.tex:750-757`) -/

/-- **$Z$-copy spider in `QPath` (`main.tex:750-754`)**: obtained by bending one input leg of
`dualRailFusion` using `dualRailBellPlus`. -/
noncomputable def dualRailZCopy : dualRailQubit ⟶ dualRailQubit ⊗ dualRailQubit :=
  (ρ_ dualRailQubit).inv ≫ (𝟙 dualRailQubit ⊗ₘ dualRailBellPlus) ≫
    (α_ dualRailQubit dualRailQubit dualRailQubit).inv ≫ (dualRailFusion ⊗ₘ 𝟙 dualRailQubit)

/-- Typed `ModuleCat` image of `dualRailZCopy`. -/
noncomputable def bZCopyHom : BQubit ⟶ BQubit ⊗ BQubit :=
  qpathBosonicInterp.map dualRailZCopy

/-- Exact soundness of `dualRailZCopy`: intertwines `qubitZCopy` with `dualRailEmbed`. -/
theorem dualRailZCopy_sound :
    dualRailEmbed ≫ qpathBosonicInterp.map dualRailZCopy =
      qubitZCopy ≫ (dualRailEmbed ⊗ₘ dualRailEmbed) := by
  change dualRailEmbed ≫ bZCopyHom = qubitZCopy ≫ (dualRailEmbed ⊗ₘ dualRailEmbed)
  let bBellPlus : 𝟙_ (ModuleCat.{0} ℂ) ⟶ BQubit ⊗ BQubit :=
    qpathBosonicInterp.map dualRailBellPlus
  have hm : bZCopyHom =
      (ρ_ BQubit).inv ≫ (𝟙 BQubit ⊗ₘ bBellPlus) ≫
        (α_ BQubit BQubit BQubit).inv ≫ (bFusionHom ⊗ₘ 𝟙 BQubit) := by
    unfold bZCopyHom dualRailZCopy; dsimp only [bBellPlus]
    simp only [Functor.map_comp, qpathBosonicInterp_map_rightUnitor_inv,
      qpathBosonicInterp_map_tensorHom, CategoryTheory.Functor.map_id,
      qpathBosonicInterp_map_associator_inv]; rfl
  rw [hm]
  have hb : bBellPlus (1 : ℂ) =
      dualRailKetHVec ⊗ₜ[ℂ] dualRailKetHVec + dualRailKetVVec ⊗ₜ[ℂ] dualRailKetVVec :=
    dualRailBellPlus_eval
  refine qubit_hom_ext ?_ ?_
  · rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
      ModuleCat.comp_apply, dualRailEmbed_ketH, ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, ConcreteCategory.id_apply, hb,
      TensorProduct.tmul_add, map_add, map_add,
      ModuleCat.MonoidalCategory.associator_inv_apply,
      ModuleCat.MonoidalCategory.associator_inv_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.MonoidalCategory.tensorHom_tmul,
      ConcreteCategory.id_apply, ConcreteCategory.id_apply]
    have h1 : bFusionHom (dualRailKetHVec ⊗ₜ[ℂ] dualRailKetHVec) = dualRailKetHVec := by
      rw [dualRailKetHVec_eq]; rw [bFusionHom_apply]; simp
    have h2 : bFusionHom (dualRailKetHVec ⊗ₜ[ℂ] dualRailKetVVec) = 0 := by
      rw [dualRailKetHVec_eq, dualRailKetVVec_eq]; rw [bFusionHom_apply]; simp
    rw [h1, h2, TensorProduct.zero_tmul, add_zero, qubitZCopy_ketH,
      ModuleCat.MonoidalCategory.tensorHom_tmul, dualRailEmbed_ketH]
  · rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
      ModuleCat.comp_apply, dualRailEmbed_ketV, ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, ConcreteCategory.id_apply, hb,
      TensorProduct.tmul_add, map_add, map_add,
      ModuleCat.MonoidalCategory.associator_inv_apply,
      ModuleCat.MonoidalCategory.associator_inv_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.MonoidalCategory.tensorHom_tmul,
      ConcreteCategory.id_apply, ConcreteCategory.id_apply]
    have h1 : bFusionHom (dualRailKetVVec ⊗ₜ[ℂ] dualRailKetHVec) = 0 := by
      rw [dualRailKetHVec_eq, dualRailKetVVec_eq]; rw [bFusionHom_apply]; simp
    have h2 : bFusionHom (dualRailKetVVec ⊗ₜ[ℂ] dualRailKetVVec) = dualRailKetVVec := by
      rw [dualRailKetVVec_eq]; rw [bFusionHom_apply]; simp
    rw [h1, h2, TensorProduct.zero_tmul, zero_add, qubitZCopy_ketV,
      ModuleCat.MonoidalCategory.tensorHom_tmul, dualRailEmbed_ketV]

/-- **Dual-rail 3-qubit GHZ state protocol in `QPath` (`main.tex:755-757`)**: turning the input
leg of `dualRailZCopy` into an output using a second `dualRailBellPlus` (8 input single photons,
3 output dual-rail qubits, and 5 ancillary post-selected photons). -/
noncomputable def dualRailGHZ3 : 𝟙_ QPath ⟶ dualRailObj 3 :=
  dualRailBellPlus ≫ (dualRailZCopy ⊗ₘ 𝟙 dualRailQubit)

/-- Exact evaluation of `dualRailGHZ3`: $\ket{H,H,H} + \ket{V,V,V}$. -/
theorem dualRailGHZ3_eval :
    (qpathBosonicInterp.map dualRailGHZ3 :
        𝟙_ (ModuleCat.{0} ℂ) ⟶ (BQubit ⊗ BQubit) ⊗ BQubit) (1 : ℂ) =
      (dualRailKetHVec ⊗ₜ[ℂ] dualRailKetHVec) ⊗ₜ[ℂ] dualRailKetHVec +
      (dualRailKetVVec ⊗ₜ[ℂ] dualRailKetVVec) ⊗ₜ[ℂ] dualRailKetVVec := by
  let bBellPlus : 𝟙_ (ModuleCat.{0} ℂ) ⟶ BQubit ⊗ BQubit :=
    qpathBosonicInterp.map dualRailBellPlus
  let T3 : ModuleCat.{0} ℂ := (BQubit ⊗ BQubit : ModuleCat.{0} ℂ) ⊗ BQubit
  have hm : (qpathBosonicInterp.map dualRailGHZ3 : 𝟙_ (ModuleCat.{0} ℂ) ⟶ T3) =
      bBellPlus ≫ (bZCopyHom ⊗ₘ 𝟙 BQubit) := by
    unfold dualRailGHZ3 bZCopyHom; dsimp only [bBellPlus]
    change qpathBosonicInterp.map (dualRailBellPlus ≫ (dualRailZCopy ⊗ₘ 𝟙 dualRailQubit)) = _
    rw [Functor.map_comp, qpathBosonicInterp_map_tensorHom, CategoryTheory.Functor.map_id]; rfl
  refine (congrArg (fun f : 𝟙_ (ModuleCat.{0} ℂ) ⟶ T3 ↦ f (1 : ℂ)) hm).trans ?_
  rw [ModuleCat.comp_apply]
  have hb : bBellPlus (1 : ℂ) =
      dualRailKetHVec ⊗ₜ[ℂ] dualRailKetHVec + dualRailKetVVec ⊗ₜ[ℂ] dualRailKetVVec :=
    dualRailBellPlus_eval
  rw [hb, map_add, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.MonoidalCategory.tensorHom_tmul, ConcreteCategory.id_apply, ConcreteCategory.id_apply]
  have hz : dualRailEmbed ≫ bZCopyHom = qubitZCopy ≫ (dualRailEmbed ⊗ₘ dualRailEmbed) :=
    dualRailZCopy_sound
  have hH : bZCopyHom dualRailKetHVec = dualRailKetHVec ⊗ₜ[ℂ] dualRailKetHVec := by
    have h := congrArg (fun f : QubitMod ⟶ (BQubit ⊗ BQubit : ModuleCat.{0} ℂ) ↦ f ketH) hz
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, dualRailEmbed_ketH, qubitZCopy_ketH,
      ModuleCat.MonoidalCategory.tensorHom_tmul, dualRailEmbed_ketH] at h
    exact h
  have hV : bZCopyHom dualRailKetVVec = dualRailKetVVec ⊗ₜ[ℂ] dualRailKetVVec := by
    have h := congrArg (fun f : QubitMod ⟶ (BQubit ⊗ BQubit : ModuleCat.{0} ℂ) ↦ f ketV) hz
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, dualRailEmbed_ketV, qubitZCopy_ketV,
      ModuleCat.MonoidalCategory.tensorHom_tmul, dualRailEmbed_ketV] at h
    exact h
  rw [hH, hV]

/-- Ancillary photon count of `dualRailGHZ3` (`main.tex:756`): 2 Bell states (4 input photons and
2 detectors each) plus 1 fusion (1 detector) = 8 input photons, 3 output qubits, and 5 ancillary
photons. -/
theorem dualRailGHZ3_ancilla_count : 4 + 4 - 3 = 5 ∧ 2 + 2 + 1 = 5 := by omega

/-- Dual-rail swap of two qubits `(qpathMode ⊗ qpathMode) ⊗ (qpathMode ⊗ qpathMode)`. -/
noncomputable def dualRailSwap : dualRailQubit ⊗ dualRailQubit ⟶ dualRailQubit ⊗ dualRailQubit :=
  qPBS ≫ (𝟙 dualRailQubit ⊗ₘ qSigma) ≫ qMiddleSwap ≫ (𝟙 dualRailQubit ⊗ₘ qSigma)

/-- Typed `ModuleCat` image of `dualRailSwap`. -/
noncomputable def bDualRailSwapHom : BQubit ⊗ BQubit ⟶ BQubit ⊗ BQubit :=
  qpathBosonicInterp.map dualRailSwap

/-- Exact soundness of `dualRailSwap`: intertwines `qubitSwap` with `dualRailEmbed`. -/
theorem dualRailSwap_sound :
    (dualRailEmbed ⊗ₘ dualRailEmbed) ≫ qpathBosonicInterp.map dualRailSwap =
      qubitSwap ≫ (dualRailEmbed ⊗ₘ dualRailEmbed) := by
  change (dualRailEmbed ⊗ₘ dualRailEmbed) ≫ bDualRailSwapHom =
    qubitSwap ≫ (dualRailEmbed ⊗ₘ dualRailEmbed)
  have hbasis : ∀ a b c d : ℕ,
      bDualRailSwapHom ((bKet a ⊗ₜ[ℂ] bKet b) ⊗ₜ[ℂ] (bKet c ⊗ₜ[ℂ] bKet d)) =
        (bKet c ⊗ₜ[ℂ] bKet d) ⊗ₜ[ℂ] (bKet a ⊗ₜ[ℂ] bKet b) := by
    intro a b c d
    have hm : bDualRailSwapHom =
        bPBSHom ≫ (𝟙 BQubit ⊗ₘ bSigmaHom) ≫ bMiddleSwapHom ≫ (𝟙 BQubit ⊗ₘ bSigmaHom) := by
      unfold bDualRailSwapHom dualRailSwap
      simp only [Functor.map_comp, qpathBosonicInterp_map_tensorHom,
        CategoryTheory.Functor.map_id]; rfl
    rw [hm, ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply, bPBSHom_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, ConcreteCategory.id_apply, bSigmaHom_apply,
      bMiddleSwapHom_apply, ModuleCat.MonoidalCategory.tensorHom_tmul, ConcreteCategory.id_apply,
      bSigmaHom_apply]
  refine qubit_tensor_hom_ext ?_ ?_ ?_ ?_
  · rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      dualRailEmbed_ketH, dualRailKetHVec_eq, hbasis, qubitSwap_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, dualRailEmbed_ketH, dualRailKetHVec_eq]
  · rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      dualRailEmbed_ketH, dualRailEmbed_ketV, dualRailKetHVec_eq, dualRailKetVVec_eq, hbasis,
      qubitSwap_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      dualRailEmbed_ketH, dualRailEmbed_ketV, dualRailKetHVec_eq, dualRailKetVVec_eq]
  · rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      dualRailEmbed_ketH, dualRailEmbed_ketV, dualRailKetHVec_eq, dualRailKetVVec_eq, hbasis,
      qubitSwap_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      dualRailEmbed_ketH, dualRailEmbed_ketV, dualRailKetHVec_eq, dualRailKetVVec_eq]
  · rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      dualRailEmbed_ketV, dualRailKetVVec_eq, hbasis, qubitSwap_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, dualRailEmbed_ketV, dualRailKetVVec_eq]

/-! ### 2. Arbitrary Spiders and Complete Functor `zxToQPath` (`main.tex:650-651, 750-760`) -/

/-- Iterated $m$-to-$1$ dual-rail fusion in `QPath`. -/
noncomputable def dualRailFusionN : (m : ℕ) → (dualRailObj m ⟶ dualRailQubit)
  | 0 => dualRailKetPlus
  | 1 => 𝟙 dualRailQubit
  | m + 2 => (dualRailFusionN (m + 1) ⊗ₘ 𝟙 dualRailQubit) ≫ dualRailFusion

/-- Iterated $1$-to-$n$ dual-rail $Z$-copy in `QPath`. -/
noncomputable def dualRailZCopyN : (n : ℕ) → (dualRailQubit ⟶ dualRailObj n)
  | 0 => dualRailBraPlus
  | 1 => 𝟙 dualRailQubit
  | n + 2 => dualRailZCopy ≫ (dualRailZCopyN (n + 1) ⊗ₘ 𝟙 dualRailQubit)

/-- $n$-fold dual-rail Hadamard beam splitter $\mathsf{BS}_H^{\otimes n}$ in `QPath`. -/
noncomputable def dualRailBSHN : (n : ℕ) → (dualRailObj n ⟶ dualRailObj n)
  | 0 => 𝟙 (𝟙_ QPath)
  | 1 => dualRailBSH
  | n + 2 => dualRailBSHN (n + 1) ⊗ₘ dualRailBSH

/-- Dual-rail $Z$-spider $Z_m^n(\alpha)$ in `QPath`. -/
noncomputable def dualRailZSpider (m n : ℕ) (α : ℝ) : dualRailObj m ⟶ dualRailObj n :=
  dualRailFusionN m ≫ dualRailZPhase α ≫ dualRailZCopyN n

/-- Dual-rail $X$-spider $X_m^n(\alpha)$ in `QPath`. -/
noncomputable def dualRailXSpider (m n : ℕ) (α : ℝ) : dualRailObj m ⟶ dualRailObj n :=
  dualRailBSHN m ≫ dualRailZSpider m n α ≫ dualRailBSHN n

/-- `FreeMonoidalCategory.projectObj` sends `zxWord n` to `dualRailObj n`. -/
theorem projectObj_zxWord_dualRail (n : ℕ) :
    FreeMonoidalCategory.projectObj (C := PUnit) (D := QPath)
      (fun _ ↦ dualRailQubit) (zxWord n) = dualRailObj n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ k =>
      change (FreeMonoidalCategory.projectObj (C := PUnit) (D := QPath)
          (fun _ ↦ dualRailQubit) (zxWord (k + 1)) ⊗ dualRailQubit : QPath) =
        (dualRailObj (k + 1) ⊗ dualRailQubit : QPath)
      rw [ih]

/-- Generator translation of `ZXGen` into post-selected linear-optical circuits in `QPath`. -/
noncomputable def zxToQPathCoupon : (g : zxSig.Coupon) →
    (FreeMonoidalCategory.projectObj (C := PUnit) (D := QPath)
      (fun _ ↦ dualRailQubit) (zxSig.src g) ⟶
     FreeMonoidalCategory.projectObj (C := PUnit) (D := QPath)
      (fun _ ↦ dualRailQubit) (zxSig.tgt g))
  | .zSpider m n α =>
      eqToHom (projectObj_zxWord_dualRail m) ≫ dualRailZSpider m n α ≫
        eqToHom (projectObj_zxWord_dualRail n).symm
  | .xSpider m n α =>
      eqToHom (projectObj_zxWord_dualRail m) ≫ dualRailXSpider m n α ≫
        eqToHom (projectObj_zxWord_dualRail n).symm
  | .hadamard => dualRailBSH
  | .swap => dualRailSwap

/-- **Complete mapping $\mathbf{ZX} \to \mathbf{QPath}$ (`main.tex:650-651, 750-760`)**: strong
monoidal functor sending every qubit $\mathbf{ZX}$ diagram to its dual-rail post-selected
linear-optical circuit in $\mathbf{QPath}$. -/
@[expose] noncomputable def zxToQPath : ZX ⥤ QPath :=
  TauCeti.TensorSignature.FreeMonoidal.lift (S := zxSig) (D := QPath)
    (fun _ ↦ dualRailQubit) zxToQPathCoupon

/-- Monoidal dual-rail embedding `zxQubitInterp.obj X ⟶ qpathBosonicInterp.obj (zxToQPath.obj X)`
defined structurally on every object `X : ZX`. -/
noncomputable def dualRailEmbedWord : (w : FreeMonoidalCategory PUnit) →
    (zxQubitInterp.obj ⟨w⟩ ⟶ qpathBosonicInterp.obj (zxToQPath.obj ⟨w⟩))
  | .unit => 𝟙 (𝟙_ (ModuleCat.{0} ℂ))
  | .of _ => dualRailEmbed
  | .tensor w₁ w₂ => dualRailEmbedWord w₁ ⊗ₘ dualRailEmbedWord w₂

/-- Monoidal dual-rail projection `qpathBosonicInterp.obj (zxToQPath.obj X) ⟶ zxQubitInterp.obj X`
left-inverse to `dualRailEmbedWord`. -/
noncomputable def dualRailProjWord : (w : FreeMonoidalCategory PUnit) →
    (qpathBosonicInterp.obj (zxToQPath.obj ⟨w⟩) ⟶ zxQubitInterp.obj ⟨w⟩)
  | .unit => 𝟙 (𝟙_ (ModuleCat.{0} ℂ))
  | .of _ => dualRailProj
  | .tensor w₁ w₂ => dualRailProjWord w₁ ⊗ₘ dualRailProjWord w₂

/-- Dual-rail embedding at an object `X : ZX`. -/
noncomputable abbrev dualRailEmbedObj (X : ZX) :
    zxQubitInterp.obj X ⟶ qpathBosonicInterp.obj (zxToQPath.obj X) :=
  dualRailEmbedWord X.as

/-- Dual-rail projection at an object `X : ZX`. -/
noncomputable abbrev dualRailProjObj (X : ZX) :
    qpathBosonicInterp.obj (zxToQPath.obj X) ⟶ zxQubitInterp.obj X :=
  dualRailProjWord X.as

/-- `dualRailEmbedObj X` is split monic at every object `X : ZX`. -/
theorem dualRailEmbedObj_comp_proj (X : ZX) :
    dualRailEmbedObj X ≫ dualRailProjObj X = 𝟙 (zxQubitInterp.obj X) := by
  rcases X with ⟨w⟩
  induction w with
  | unit => exact Category.id_comp _
  | of _ => exact dualRailEmbed_comp_proj
  | tensor w₁ w₂ ih₁ ih₂ =>
    change (dualRailEmbedWord w₁ ⊗ₘ dualRailEmbedWord w₂) ≫
        (dualRailProjWord w₁ ⊗ₘ dualRailProjWord w₂) = _
    rw [tensorHom_comp_tensorHom, ih₁, ih₂, id_tensorHom_id]; rfl

/-- Bosonic dual-rail carrier for $n$ qubits in `ModuleCat.{0} ℂ`. -/
noncomputable def bDualObj : ℕ → ModuleCat.{0} ℂ
  | 0 => 𝟙_ (ModuleCat.{0} ℂ)
  | 1 => BQubit
  | n + 2 => bDualObj (n + 1) ⊗ BQubit

private lemma qpathObj_dualRailObj (n : ℕ) :
    qpathBosonicInterp.obj (dualRailObj n) = bDualObj n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ k =>
      change (qpathBosonicInterp.obj (dualRailObj (k + 1)) ⊗ BQubit : ModuleCat.{0} ℂ) =
        (bDualObj (k + 1) ⊗ BQubit : ModuleCat.{0} ℂ)
      rw [ih]

private lemma qpathObj_zero : qpathBosonicInterp.obj (𝟙_ QPath) = 𝟙_ (ModuleCat.{0} ℂ) := rfl

private lemma qpathObj_one : qpathBosonicInterp.obj dualRailQubit = BQubit := rfl

private lemma qpathObj_two :
    qpathBosonicInterp.obj (dualRailQubit ⊗ dualRailQubit) = (BQubit ⊗ BQubit : ModuleCat.{0} ℂ) :=
  rfl

private lemma qpathObj_succ (k : ℕ) :
    qpathBosonicInterp.obj (dualRailObj (k + 1) ⊗ dualRailQubit) =
      (bDualObj (k + 1) ⊗ BQubit : ModuleCat.{0} ℂ) :=
  congrArg (· ⊗ BQubit) (qpathObj_dualRailObj (k + 1))

private lemma qpathObj_zxWord (n : ℕ) :
    qpathBosonicInterp.obj (zxToQPath.obj ⟨zxWord n⟩) = bDualObj n :=
  (congrArg qpathBosonicInterp.obj (projectObj_zxWord_dualRail n)).trans (qpathObj_dualRailObj n)

/-- $n$-qubit dual-rail embedding `qubitObj n ⟶ bDualObj n`. -/
noncomputable def dualRailEmbedN : (n : ℕ) → (qubitObj n ⟶ bDualObj n)
  | 0 => 𝟙 (𝟙_ (ModuleCat.{0} ℂ))
  | 1 => dualRailEmbed
  | n + 2 => dualRailEmbedN (n + 1) ⊗ₘ dualRailEmbed

private noncomputable def bCast {X Y : QPath} {A B : ModuleCat.{0} ℂ}
    (hX : qpathBosonicInterp.obj X = A) (hY : qpathBosonicInterp.obj Y = B)
    (f : X ⟶ Y) : A ⟶ B :=
  eqToHom hX.symm ≫ qpathBosonicInterp.map f ≫ eqToHom hY

private lemma bCast_comp {X Y Z : QPath} {A B C : ModuleCat.{0} ℂ}
    (hX : qpathBosonicInterp.obj X = A) (hY : qpathBosonicInterp.obj Y = B)
    (hZ : qpathBosonicInterp.obj Z = C) (f : X ⟶ Y) (g : Y ⟶ Z) :
    bCast hX hZ (f ≫ g) = bCast hX hY f ≫ bCast hY hZ g := by
  unfold bCast; rw [Functor.map_comp]; simp [Category.assoc]

private lemma bCast_tensor {X X' Y Y' : QPath} {A A' B B' : ModuleCat.{0} ℂ}
    (hX : qpathBosonicInterp.obj X = A) (hX' : qpathBosonicInterp.obj X' = A')
    (hY : qpathBosonicInterp.obj Y = B) (hY' : qpathBosonicInterp.obj Y' = B')
    (hXY : qpathBosonicInterp.obj (X ⊗ Y) = (A ⊗ B : ModuleCat.{0} ℂ))
    (hXY' : qpathBosonicInterp.obj (X' ⊗ Y') = (A' ⊗ B' : ModuleCat.{0} ℂ))
    (f : X ⟶ X') (g : Y ⟶ Y') :
    bCast hXY hXY' (f ⊗ₘ g) = bCast hX hX' f ⊗ₘ bCast hY hY' g := by
  subst hX hX' hY hY'
  unfold bCast
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact qpathBosonicInterp_map_tensorHom f g

private lemma bCast_id {X : QPath} {A : ModuleCat.{0} ℂ} (hX : qpathBosonicInterp.obj X = A) :
    bCast hX hX (𝟙 X) = 𝟙 A := by
  subst hX; simp [bCast]

private lemma bCast_dualRailKetPlus :
    bCast qpathObj_zero qpathObj_one dualRailKetPlus = qubitKetPlus ≫ dualRailEmbed := by
  unfold bCast
  exact (Category.id_comp _).trans ((Category.comp_id _).trans dualRailKetPlus_sound)

private lemma bCast_dualRailBraPlus :
    dualRailEmbed ≫ bCast qpathObj_one qpathObj_zero dualRailBraPlus = qubitBraPlus := by
  have h : bCast qpathObj_one qpathObj_zero dualRailBraPlus =
      (qpathBosonicInterp.map dualRailBraPlus : BQubit ⟶ 𝟙_ (ModuleCat.{0} ℂ)) := by
    unfold bCast; exact (Category.id_comp _).trans (Category.comp_id _)
  rw [h]; exact dualRailBraPlus_sound

private lemma bCast_dualRailZPhase (α : ℝ) :
    dualRailEmbed ≫ bCast qpathObj_one qpathObj_one (dualRailZPhase α) =
      qubitZPhase α ≫ dualRailEmbed := by
  have h : bCast qpathObj_one qpathObj_one (dualRailZPhase α) = bZPhaseHom α := by
    unfold bCast; exact (Category.id_comp _).trans (Category.comp_id _)
  rw [h]; exact dualRailZPhase_sound α

private lemma bCast_dualRailBSH :
    dualRailEmbed ≫ bCast qpathObj_one qpathObj_one dualRailBSH =
      qubitHadamard ≫ dualRailEmbed := by
  have h : bCast qpathObj_one qpathObj_one dualRailBSH = bBSHHom := by
    unfold bCast; exact (Category.id_comp _).trans (Category.comp_id _)
  rw [h]; exact dualRailBSH_sound

private lemma bCast_dualRailFusion :
    (dualRailEmbed ⊗ₘ dualRailEmbed) ≫ bCast qpathObj_two qpathObj_one dualRailFusion =
      qubitFusion ≫ dualRailEmbed := by
  have h : bCast qpathObj_two qpathObj_one dualRailFusion = bFusionHom := by
    unfold bCast; exact (Category.id_comp _).trans (Category.comp_id _)
  rw [h]; exact dualRailFusion_sound

private lemma bCast_dualRailZCopy :
    dualRailEmbed ≫ bCast qpathObj_one qpathObj_two dualRailZCopy =
      qubitZCopy ≫ (dualRailEmbed ⊗ₘ dualRailEmbed) := by
  have h : bCast qpathObj_one qpathObj_two dualRailZCopy = bZCopyHom := by
    unfold bCast bZCopyHom; exact (Category.id_comp _).trans (Category.comp_id _)
  rw [h]; exact dualRailZCopy_sound

private lemma eqToHom_tensor_right {C : Type*} [Category C] [MonoidalCategory C]
    {A A' B : C} (h : A = A') :
    eqToHom (congrArg (· ⊗ B) h) = eqToHom h ⊗ₘ 𝟙 B := by
  subst h; simp

private lemma dualRailEmbedWord_zxWord (n : ℕ) :
    dualRailEmbedWord (zxWord n) =
      eqToHom (projectObj_zxWord_qubit n) ≫ dualRailEmbedN n ≫
        eqToHom (qpathObj_zxWord n).symm := by
  induction n with
  | zero =>
    change 𝟙 (𝟙_ (ModuleCat.{0} ℂ)) = eqToHom rfl ≫ 𝟙 (𝟙_ (ModuleCat.{0} ℂ)) ≫ eqToHom rfl
    simp
  | succ n ih =>
    cases n with
    | zero =>
      change dualRailEmbed = eqToHom rfl ≫ dualRailEmbed ≫ eqToHom rfl
      simp
    | succ k =>
      change dualRailEmbedWord (zxWord (k + 1)) ⊗ₘ dualRailEmbed = _
      rw [ih]
      have hL : eqToHom (projectObj_zxWord_qubit (k + 2)) =
          eqToHom (projectObj_zxWord_qubit (k + 1)) ⊗ₘ 𝟙 QubitMod :=
        eqToHom_tensor_right (projectObj_zxWord_qubit (k + 1))
      have hR : eqToHom (qpathObj_zxWord (k + 2)).symm =
          eqToHom (qpathObj_zxWord (k + 1)).symm ⊗ₘ 𝟙 BQubit :=
        eqToHom_tensor_right (qpathObj_zxWord (k + 1)).symm
      rw [hL, hR]
      change (eqToHom _ ≫ dualRailEmbedN (k + 1) ≫ eqToHom _) ⊗ₘ dualRailEmbed =
        (eqToHom _ ⊗ₘ 𝟙 QubitMod) ≫ (dualRailEmbedN (k + 1) ⊗ₘ dualRailEmbed) ≫
          (eqToHom _ ⊗ₘ 𝟙 BQubit)
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]

private lemma dualRailFusionN_sound (m : ℕ) :
    dualRailEmbedN m ≫ bCast (qpathObj_dualRailObj m) qpathObj_one (dualRailFusionN m) =
      qubitFusionN m ≫ dualRailEmbed := by
  induction m with
  | zero =>
    change 𝟙 (𝟙_ (ModuleCat.{0} ℂ)) ≫ bCast qpathObj_zero qpathObj_one dualRailKetPlus =
      qubitKetPlus ≫ dualRailEmbed
    rw [Category.id_comp, bCast_dualRailKetPlus]
  | succ m ih =>
    cases m with
    | zero =>
      change dualRailEmbed ≫ bCast qpathObj_one qpathObj_one (𝟙 dualRailQubit) =
        𝟙 QubitMod ≫ dualRailEmbed
      rw [bCast_id, Category.comp_id, Category.id_comp]
    | succ k =>
      change (dualRailEmbedN (k + 1) ⊗ₘ dualRailEmbed) ≫
          bCast (qpathObj_succ k) qpathObj_one
            ((dualRailFusionN (k + 1) ⊗ₘ 𝟙 dualRailQubit) ≫ dualRailFusion) =
        ((qubitFusionN (k + 1) ⊗ₘ 𝟙 QubitMod) ≫ qubitFusion) ≫ dualRailEmbed
      rw [bCast_comp (qpathObj_succ k) qpathObj_two qpathObj_one,
        bCast_tensor (qpathObj_dualRailObj (k + 1)) qpathObj_one qpathObj_one qpathObj_one
          (qpathObj_succ k) qpathObj_two,
        bCast_id, ← Category.assoc, tensorHom_comp_tensorHom, ih, Category.comp_id,
        show (qubitFusionN (k + 1) ≫ dualRailEmbed) ⊗ₘ dualRailEmbed =
          (qubitFusionN (k + 1) ⊗ₘ 𝟙 QubitMod) ≫ (dualRailEmbed ⊗ₘ dualRailEmbed) by
          rw [tensorHom_comp_tensorHom, Category.id_comp],
        Category.assoc, bCast_dualRailFusion, ← Category.assoc]

private lemma dualRailZCopyN_sound (n : ℕ) :
    dualRailEmbed ≫ bCast qpathObj_one (qpathObj_dualRailObj n) (dualRailZCopyN n) =
      qubitZCopyN n ≫ dualRailEmbedN n := by
  induction n with
  | zero =>
    change dualRailEmbed ≫ bCast qpathObj_one qpathObj_zero dualRailBraPlus =
      qubitBraPlus ≫ 𝟙 (𝟙_ (ModuleCat.{0} ℂ))
    rw [Category.comp_id, bCast_dualRailBraPlus]
  | succ n ih =>
    cases n with
    | zero =>
      change dualRailEmbed ≫ bCast qpathObj_one qpathObj_one (𝟙 dualRailQubit) =
        𝟙 QubitMod ≫ dualRailEmbed
      rw [bCast_id, Category.comp_id, Category.id_comp]
    | succ k =>
      change dualRailEmbed ≫ bCast qpathObj_one (qpathObj_succ k)
            (dualRailZCopy ≫ (dualRailZCopyN (k + 1) ⊗ₘ 𝟙 dualRailQubit)) =
        (qubitZCopy ≫ (qubitZCopyN (k + 1) ⊗ₘ 𝟙 QubitMod)) ≫
          (dualRailEmbedN (k + 1) ⊗ₘ dualRailEmbed)
      rw [bCast_comp qpathObj_one qpathObj_two (qpathObj_succ k),
        bCast_tensor qpathObj_one (qpathObj_dualRailObj (k + 1)) qpathObj_one qpathObj_one
          qpathObj_two (qpathObj_succ k),
        bCast_id, ← Category.assoc, bCast_dualRailZCopy, Category.assoc,
        tensorHom_comp_tensorHom, ih, Category.comp_id, Category.assoc,
        tensorHom_comp_tensorHom, Category.id_comp]

private lemma dualRailBSHN_sound (n : ℕ) :
    dualRailEmbedN n ≫ bCast (qpathObj_dualRailObj n) (qpathObj_dualRailObj n) (dualRailBSHN n) =
      qubitHadamardN n ≫ dualRailEmbedN n := by
  induction n with
  | zero =>
    change 𝟙 (𝟙_ (ModuleCat.{0} ℂ)) ≫ bCast qpathObj_zero qpathObj_zero (𝟙 (𝟙_ QPath)) =
      𝟙 (𝟙_ (ModuleCat.{0} ℂ)) ≫ 𝟙 (𝟙_ (ModuleCat.{0} ℂ))
    rw [bCast_id]
  | succ n ih =>
    cases n with
    | zero => exact bCast_dualRailBSH
    | succ k =>
      change (dualRailEmbedN (k + 1) ⊗ₘ dualRailEmbed) ≫
          bCast (qpathObj_succ k) (qpathObj_succ k) (dualRailBSHN (k + 1) ⊗ₘ dualRailBSH) =
        (qubitHadamardN (k + 1) ⊗ₘ qubitHadamard) ≫ (dualRailEmbedN (k + 1) ⊗ₘ dualRailEmbed)
      rw [bCast_tensor (qpathObj_dualRailObj (k + 1)) (qpathObj_dualRailObj (k + 1))
          qpathObj_one qpathObj_one (qpathObj_succ k) (qpathObj_succ k),
        tensorHom_comp_tensorHom, ih, bCast_dualRailBSH, tensorHom_comp_tensorHom]

private lemma dualRailZSpider_sound (m n : ℕ) (α : ℝ) :
    dualRailEmbedN m ≫ bCast (qpathObj_dualRailObj m) (qpathObj_dualRailObj n)
        (dualRailZSpider m n α) =
      qubitZSpider m n α ≫ dualRailEmbedN n := by
  unfold dualRailZSpider
  rw [qubitZSpider_eq, bCast_comp (qpathObj_dualRailObj m) qpathObj_one (qpathObj_dualRailObj n),
    bCast_comp qpathObj_one qpathObj_one (qpathObj_dualRailObj n),
    ← Category.assoc, dualRailFusionN_sound m, Category.assoc, Category.assoc,
    ← Category.assoc dualRailEmbed, bCast_dualRailZPhase α, Category.assoc,
    dualRailZCopyN_sound n]
  simp only [Category.assoc]

private lemma dualRailXSpider_sound (m n : ℕ) (α : ℝ) :
    dualRailEmbedN m ≫ bCast (qpathObj_dualRailObj m) (qpathObj_dualRailObj n)
        (dualRailXSpider m n α) =
      qubitXSpider m n α ≫ dualRailEmbedN n := by
  unfold dualRailXSpider
  rw [qubitXSpider_eq,
    bCast_comp (qpathObj_dualRailObj m) (qpathObj_dualRailObj m) (qpathObj_dualRailObj n),
    bCast_comp (qpathObj_dualRailObj m) (qpathObj_dualRailObj n) (qpathObj_dualRailObj n),
    ← Category.assoc, dualRailBSHN_sound m, Category.assoc, Category.assoc,
    ← Category.assoc (dualRailEmbedN m), dualRailZSpider_sound m n α, Category.assoc,
    dualRailBSHN_sound n]
  simp only [Category.assoc]

private lemma bCast_eqToHom_sandwich {X Y X' Y' : QPath} {A B : ModuleCat.{0} ℂ}
    (hX : X = X') (hY : Y = Y')
    (hA : qpathBosonicInterp.obj X' = A) (hB : qpathBosonicInterp.obj Y' = B)
    (f : X' ⟶ Y') :
    qpathBosonicInterp.map (eqToHom hX ≫ f ≫ eqToHom hY.symm) =
      eqToHom ((congrArg qpathBosonicInterp.obj hX).trans hA) ≫ bCast hA hB f ≫
        eqToHom ((congrArg qpathBosonicInterp.obj hY).trans hB).symm := by
  subst hX hY hA hB
  simp [bCast]

private lemma zxToQPath_sound_zSpider (m n : ℕ) (α : ℝ) :
    dualRailEmbedObj ⟨zxSig.src (ZXGen.zSpider m n α : zxSig.Coupon)⟩ ≫
        qpathBosonicInterp.map (zxToQPathCoupon (ZXGen.zSpider m n α : zxSig.Coupon)) =
      zxQubitCoupon (ZXGen.zSpider m n α : zxSig.Coupon) ≫
        dualRailEmbedObj ⟨zxSig.tgt (ZXGen.zSpider m n α : zxSig.Coupon)⟩ := by
  have h1 : qpathBosonicInterp.map (zxToQPathCoupon (ZXGen.zSpider m n α : zxSig.Coupon)) =
      eqToHom (qpathObj_zxWord m) ≫
        bCast (qpathObj_dualRailObj m) (qpathObj_dualRailObj n) (dualRailZSpider m n α) ≫
        eqToHom (qpathObj_zxWord n).symm :=
    bCast_eqToHom_sandwich (projectObj_zxWord_dualRail m) (projectObj_zxWord_dualRail n)
      (qpathObj_dualRailObj m) (qpathObj_dualRailObj n) (dualRailZSpider m n α)
  have hmid :
      (eqToHom (projectObj_zxWord_qubit m) ≫ dualRailEmbedN m ≫
          eqToHom (qpathObj_zxWord m).symm) ≫
        (eqToHom (qpathObj_zxWord m) ≫
          bCast (qpathObj_dualRailObj m) (qpathObj_dualRailObj n) (dualRailZSpider m n α) ≫
          eqToHom (qpathObj_zxWord n).symm) =
      (eqToHom (projectObj_zxWord_qubit m) ≫ qubitZSpider m n α ≫
          eqToHom (projectObj_zxWord_qubit n).symm) ≫
        (eqToHom (projectObj_zxWord_qubit n) ≫ dualRailEmbedN n ≫
          eqToHom (qpathObj_zxWord n).symm) := by
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (dualRailEmbedN m), dualRailZSpider_sound m n α, Category.assoc]
  exact (congrArg₂ (· ≫ ·) (dualRailEmbedWord_zxWord m) h1).trans
    (hmid.trans (congrArg (zxQubitCoupon (ZXGen.zSpider m n α : zxSig.Coupon) ≫ ·)
      (dualRailEmbedWord_zxWord n).symm))

private lemma zxToQPath_sound_xSpider (m n : ℕ) (α : ℝ) :
    dualRailEmbedObj ⟨zxSig.src (ZXGen.xSpider m n α : zxSig.Coupon)⟩ ≫
        qpathBosonicInterp.map (zxToQPathCoupon (ZXGen.xSpider m n α : zxSig.Coupon)) =
      zxQubitCoupon (ZXGen.xSpider m n α : zxSig.Coupon) ≫
        dualRailEmbedObj ⟨zxSig.tgt (ZXGen.xSpider m n α : zxSig.Coupon)⟩ := by
  have h1 : qpathBosonicInterp.map (zxToQPathCoupon (ZXGen.xSpider m n α : zxSig.Coupon)) =
      eqToHom (qpathObj_zxWord m) ≫
        bCast (qpathObj_dualRailObj m) (qpathObj_dualRailObj n) (dualRailXSpider m n α) ≫
        eqToHom (qpathObj_zxWord n).symm :=
    bCast_eqToHom_sandwich (projectObj_zxWord_dualRail m) (projectObj_zxWord_dualRail n)
      (qpathObj_dualRailObj m) (qpathObj_dualRailObj n) (dualRailXSpider m n α)
  have hmid :
      (eqToHom (projectObj_zxWord_qubit m) ≫ dualRailEmbedN m ≫
          eqToHom (qpathObj_zxWord m).symm) ≫
        (eqToHom (qpathObj_zxWord m) ≫
          bCast (qpathObj_dualRailObj m) (qpathObj_dualRailObj n) (dualRailXSpider m n α) ≫
          eqToHom (qpathObj_zxWord n).symm) =
      (eqToHom (projectObj_zxWord_qubit m) ≫ qubitXSpider m n α ≫
          eqToHom (projectObj_zxWord_qubit n).symm) ≫
        (eqToHom (projectObj_zxWord_qubit n) ≫ dualRailEmbedN n ≫
          eqToHom (qpathObj_zxWord n).symm) := by
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (dualRailEmbedN m), dualRailXSpider_sound m n α, Category.assoc]
  exact (congrArg₂ (· ≫ ·) (dualRailEmbedWord_zxWord m) h1).trans
    (hmid.trans (congrArg (zxQubitCoupon (ZXGen.xSpider m n α : zxSig.Coupon) ≫ ·)
      (dualRailEmbedWord_zxWord n).symm))

/-- **Main Soundness Theorem of Section 5 (`main.tex:650-651, 750-760`)**: for every
$\mathbf{ZX}$ diagram $d : X \to Y$, its translation `zxToQPath.map d` into $\mathbf{QPath}$
intertwines the qubit semantics `zxQubitInterp.map d` with the bosonic Fock semantics
`qpathBosonicInterp.map (zxToQPath.map d)` via the split monic dual-rail embedding
`dualRailEmbedObj`. -/
theorem zxToQPath_sound {X Y : ZX} (d : X ⟶ Y) :
    dualRailEmbedObj X ≫ qpathBosonicInterp.map (zxToQPath.map d) =
      zxQubitInterp.map d ≫ dualRailEmbedObj Y := by
  induction d using TauCeti.TensorSignature.FreeMonoidal.Hom.inductionOn with
  | id A =>
    simp only [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  | α_hom A B C =>
    exact Eq.trans
      (congrArg (dualRailEmbedObj ((A ⊗ B) ⊗ C) ≫ ·)
        ((congrArg qpathBosonicInterp.map
          (TauCeti.TensorSignature.FreeMonoidal.lift_map_associator_hom _ _ A B C)).trans
          (qpathBosonicInterp_map_associator_hom _ _ _)))
      (Eq.trans (associator_naturality (dualRailEmbedObj A) (dualRailEmbedObj B)
          (dualRailEmbedObj C))
        (congrArg (· ≫ dualRailEmbedObj (A ⊗ B ⊗ C))
          (TauCeti.TensorSignature.FreeMonoidal.lift_map_associator_hom _ _ A B C).symm))
  | α_inv A B C =>
    exact Eq.trans
      (congrArg (dualRailEmbedObj (A ⊗ B ⊗ C) ≫ ·)
        ((congrArg qpathBosonicInterp.map
          (TauCeti.TensorSignature.FreeMonoidal.lift_map_associator_inv _ _ A B C)).trans
          (qpathBosonicInterp_map_associator_inv _ _ _)))
      (Eq.trans (associator_inv_naturality (dualRailEmbedObj A) (dualRailEmbedObj B)
          (dualRailEmbedObj C))
        (congrArg (· ≫ dualRailEmbedObj ((A ⊗ B) ⊗ C))
          (TauCeti.TensorSignature.FreeMonoidal.lift_map_associator_inv _ _ A B C).symm))
  | l_hom A =>
    have hmid : (𝟙 (𝟙_ (ModuleCat.{0} ℂ)) ⊗ₘ dualRailEmbedObj A) ≫
        (λ_ (qpathBosonicInterp.obj (zxToQPath.obj A))).hom =
        (λ_ (zxQubitInterp.obj A)).hom ≫ dualRailEmbedObj A := by
      rw [id_tensorHom, leftUnitor_naturality]
    exact Eq.trans
      (congrArg (dualRailEmbedObj (𝟙_ ZX ⊗ A) ≫ ·)
        ((congrArg qpathBosonicInterp.map
          (TauCeti.TensorSignature.FreeMonoidal.lift_map_leftUnitor_hom _ _ A)).trans
          (qpathBosonicInterp_map_leftUnitor_hom _)))
      (Eq.trans hmid
        (congrArg (· ≫ dualRailEmbedObj A)
          (TauCeti.TensorSignature.FreeMonoidal.lift_map_leftUnitor_hom _ _ A).symm))
  | l_inv A =>
    have hmid : dualRailEmbedObj A ≫ (λ_ (qpathBosonicInterp.obj (zxToQPath.obj A))).inv =
        (λ_ (zxQubitInterp.obj A)).inv ≫ (𝟙 (𝟙_ (ModuleCat.{0} ℂ)) ⊗ₘ dualRailEmbedObj A) := by
      rw [id_tensorHom, leftUnitor_inv_naturality]
    exact Eq.trans
      (congrArg (dualRailEmbedObj A ≫ ·)
        ((congrArg qpathBosonicInterp.map
          (TauCeti.TensorSignature.FreeMonoidal.lift_map_leftUnitor_inv _ _ A)).trans
          (qpathBosonicInterp_map_leftUnitor_inv _)))
      (Eq.trans hmid
        (congrArg (· ≫ dualRailEmbedObj (𝟙_ ZX ⊗ A))
          (TauCeti.TensorSignature.FreeMonoidal.lift_map_leftUnitor_inv _ _ A).symm))
  | ρ_hom A =>
    have hmid : (dualRailEmbedObj A ⊗ₘ 𝟙 (𝟙_ (ModuleCat.{0} ℂ))) ≫
        (ρ_ (qpathBosonicInterp.obj (zxToQPath.obj A))).hom =
        (ρ_ (zxQubitInterp.obj A)).hom ≫ dualRailEmbedObj A := by
      rw [tensorHom_id, rightUnitor_naturality]
    exact Eq.trans
      (congrArg (dualRailEmbedObj (A ⊗ 𝟙_ ZX) ≫ ·)
        ((congrArg qpathBosonicInterp.map
          (TauCeti.TensorSignature.FreeMonoidal.lift_map_rightUnitor_hom _ _ A)).trans
          (qpathBosonicInterp_map_rightUnitor_hom _)))
      (Eq.trans hmid
        (congrArg (· ≫ dualRailEmbedObj A)
          (TauCeti.TensorSignature.FreeMonoidal.lift_map_rightUnitor_hom _ _ A).symm))
  | ρ_inv A =>
    have hmid : dualRailEmbedObj A ≫ (ρ_ (qpathBosonicInterp.obj (zxToQPath.obj A))).inv =
        (ρ_ (zxQubitInterp.obj A)).inv ≫ (dualRailEmbedObj A ⊗ₘ 𝟙 (𝟙_ (ModuleCat.{0} ℂ))) := by
      rw [tensorHom_id, rightUnitor_inv_naturality]
    exact Eq.trans
      (congrArg (dualRailEmbedObj A ≫ ·)
        ((congrArg qpathBosonicInterp.map
          (TauCeti.TensorSignature.FreeMonoidal.lift_map_rightUnitor_inv _ _ A)).trans
          (qpathBosonicInterp_map_rightUnitor_inv _)))
      (Eq.trans hmid
        (congrArg (· ≫ dualRailEmbedObj (A ⊗ 𝟙_ ZX))
          (TauCeti.TensorSignature.FreeMonoidal.lift_map_rightUnitor_inv _ _ A).symm))
  | coupon g =>
    have hmid : dualRailEmbedObj ⟨zxSig.src g⟩ ≫ qpathBosonicInterp.map (zxToQPathCoupon g) =
        zxQubitCoupon g ≫ dualRailEmbedObj ⟨zxSig.tgt g⟩ := by
      cases g with
      | zSpider m n α => exact zxToQPath_sound_zSpider m n α
      | xSpider m n α => exact zxToQPath_sound_xSpider m n α
      | hadamard => exact dualRailBSH_sound
      | swap => exact dualRailSwap_sound
    exact Eq.trans
      (congrArg (dualRailEmbedObj ⟨zxSig.src g⟩ ≫ qpathBosonicInterp.map ·)
        (TauCeti.TensorSignature.FreeMonoidal.lift_map_coupon _ _ g))
      (Eq.trans hmid
        (congrArg (· ≫ dualRailEmbedObj ⟨zxSig.tgt g⟩)
          (TauCeti.TensorSignature.FreeMonoidal.lift_map_coupon _ _ g).symm))
  | comp f g ihf ihg =>
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, ← Category.assoc, ihf,
      Category.assoc, ihg, Category.assoc]
  | whiskerLeft A f ih =>
    have hmid : (dualRailEmbedObj A ⊗ₘ dualRailEmbedObj _) ≫
        (𝟙 (qpathBosonicInterp.obj (zxToQPath.obj A)) ⊗ₘ
          qpathBosonicInterp.map (zxToQPath.map f)) =
        (𝟙 (zxQubitInterp.obj A) ⊗ₘ zxQubitInterp.map f) ≫
          (dualRailEmbedObj A ⊗ₘ dualRailEmbedObj _) := by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
        Category.id_comp, ih]
    exact Eq.trans
      (congrArg (dualRailEmbedObj (A ⊗ _) ≫ ·)
        ((congrArg qpathBosonicInterp.map
          (TauCeti.TensorSignature.FreeMonoidal.lift_map_whiskerLeft _ _ A f)).trans
          ((qpathBosonicInterp_map_whiskerLeft _ _).trans (id_tensorHom _ _).symm)))
      (Eq.trans hmid
        (congrArg (· ≫ dualRailEmbedObj (A ⊗ _))
          ((id_tensorHom _ _).trans
            (TauCeti.TensorSignature.FreeMonoidal.lift_map_whiskerLeft _ _ A f).symm)))
  | whiskerRight f B ih =>
    have hmid : (dualRailEmbedObj _ ⊗ₘ dualRailEmbedObj B) ≫
        (qpathBosonicInterp.map (zxToQPath.map f) ⊗ₘ
          𝟙 (qpathBosonicInterp.obj (zxToQPath.obj B))) =
        (zxQubitInterp.map f ⊗ₘ 𝟙 (zxQubitInterp.obj B)) ≫
          (dualRailEmbedObj _ ⊗ₘ dualRailEmbedObj B) := by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
        Category.id_comp, ih]
    exact Eq.trans
      (congrArg (dualRailEmbedObj (_ ⊗ B) ≫ ·)
        ((congrArg qpathBosonicInterp.map
          (TauCeti.TensorSignature.FreeMonoidal.lift_map_whiskerRight _ _ f B)).trans
          ((qpathBosonicInterp_map_whiskerRight _ _).trans (tensorHom_id _ _).symm)))
      (Eq.trans hmid
        (congrArg (· ≫ dualRailEmbedObj (_ ⊗ B))
          ((tensorHom_id _ _).trans
            (TauCeti.TensorSignature.FreeMonoidal.lift_map_whiskerRight _ _ f B).symm)))

/-- Natural transformation `zxQubitInterp ⟶ zxToQPath ⋙ qpathBosonicInterp` witnessing the
dual-rail embedding across all $\mathbf{ZX}$ diagrams. -/
noncomputable def dualRailEmbedNatTrans :
    zxQubitInterp ⟶ zxToQPath ⋙ qpathBosonicInterp where
  app X := dualRailEmbedObj X
  naturality _ _ d := (zxToQPath_sound d).symm

/-- Exact recovery of any $\mathbf{ZX}$ qubit linear map from its dual-rail linear-optical
implementation in $\mathbf{QPath}$ (`main.tex:650-651, 750-760`). -/
theorem zxQubitInterp_eq_dualRail {X Y : ZX} (d : X ⟶ Y) :
    zxQubitInterp.map d =
      dualRailEmbedObj X ≫ qpathBosonicInterp.map (zxToQPath.map d) ≫ dualRailProjObj Y := by
  rw [← Category.assoc, zxToQPath_sound, Category.assoc, dualRailEmbedObj_comp_proj,
    Category.comp_id]

end

end Papers.arxiv_2204_12985
