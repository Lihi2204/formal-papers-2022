module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningning Wang, Guodong Li, Sihuang Hu, Min
   Ye, "Constructing MSR codes with subpacketization $2^{n/3}$ for $k+1$ helper nodes",
   arXiv:2208.04159 (v1), https://arxiv.org/abs/2208.04159, DOI:
   https://doi.org/10.1109/TIT.2023.3238759. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2208_04159.MDS
public import Papers.arxiv_2208_04159.RepairReduction

/-!
# Optimal Single-Node Repair and MSR Theorems (`arXiv:2208.04159v1`)

This module completes the formalization of Wang–Li–Hu–Ye (`arXiv:2208.04159v1`), proving:

* MDS property for the unified hybrid parity-check codes arising in single-node repair of group-`0`
  nodes and in the concrete `(9, 5)` example
  (`Papers.arxiv_2208_04159.isMDSArrayCode_hybridCode_repairZero`,
  `Papers.arxiv_2208_04159.isMDSArrayCode_hybridCode_repairOne`,
  `Papers.arxiv_2208_04159.isMDSArrayCode_hybridCode_repairTwo`,
  `Papers.arxiv_2208_04159.isMDSArrayCode_hybridCode_repairZero_example`,
  `Papers.arxiv_2208_04159.isMDSArrayCode_hybridCode_repairEight_example`).
* Linear exact repair for nodes `0, 1, 2` and, via group-exchange permutation equivalence, for
  every node `p` of `Papers.arxiv_2208_04159.msrCode (w + 1) r lam` downloading `2 ^ w` symbols
  per helper (`Papers.arxiv_2208_04159.hasLinearRepair_msrCode_zero`,
  `Papers.arxiv_2208_04159.hasLinearRepair_msrCode_one`,
  `Papers.arxiv_2208_04159.hasLinearRepair_msrCode_two`,
  `Papers.arxiv_2208_04159.hasLinearRepair_msrCode`).
* Main MSR code theorems for `Papers.arxiv_2208_04159.msrCode`,
  `Papers.arxiv_2208_04159.msrCodeN` (`3 ∣ n`), and
  `Papers.arxiv_2208_04159.msrShortenedCode` (arbitrary `n`), together with explicit existence
  over finite fields of size `≥ 2 * n + 1` (for `3 ∣ n`) or `≥ 6 * ((n + 2) / 3) + 1` (general
  `n`) and over arbitrary infinite fields.
* Concrete `(9, 5)` example repair theorems and joint intended-domain witnesses over `ZMod 19`
  (including cut-set optimality against arbitrary exact-repair schemes).

## Main declarations

* **Hybrid MDS theorems**:
  `Papers.arxiv_2208_04159.isMDSArrayCode_hybridCode_repairZero`,
  `Papers.arxiv_2208_04159.isMDSArrayCode_hybridCode_repairOne`,
  `Papers.arxiv_2208_04159.isMDSArrayCode_hybridCode_repairTwo`,
  `Papers.arxiv_2208_04159.isMDSArrayCode_hybridCode_repairZero_example`,
  `Papers.arxiv_2208_04159.isMDSArrayCode_hybridCode_repairEight_example`.
* **Single-node linear exact repair**:
  `Papers.arxiv_2208_04159.hasLinearRepair_msrCode_zero`,
  `Papers.arxiv_2208_04159.hasLinearRepair_msrCode_one`,
  `Papers.arxiv_2208_04159.hasLinearRepair_msrCode_two`,
  `Papers.arxiv_2208_04159.hasLinearRepair_msrCode`.
* **Main MSR theorems**:
  `Papers.arxiv_2208_04159.isMSRCode_msrCode`,
  `Papers.arxiv_2208_04159.isMSRCode_msrCodeN`,
  `Papers.arxiv_2208_04159.exists_isMSRCode_of_three_dvd`,
  `Papers.arxiv_2208_04159.exists_isMSRCode_of_three_dvd_infinite`,
  `Papers.arxiv_2208_04159.isMSRCode_msrShortenedCode`,
  `Papers.arxiv_2208_04159.exists_isMSRCode`,
  `Papers.arxiv_2208_04159.exists_isMSRCode_of_infinite`.
* **Concrete `(9, 5)` example and `ZMod 19` witnesses**:
  `Papers.arxiv_2208_04159.hasLinearRepair_msrCode_example_zero`,
  `Papers.arxiv_2208_04159.hasLinearRepair_msrCode_example_eight`,
  `Papers.arxiv_2208_04159.isMSRCode_msrCode_example`,
  `Papers.arxiv_2208_04159.exists_concrete_msrCode_nine_five_zmod_nineteen`,
  `Papers.arxiv_2208_04159.exists_concrete_msrCode_shortened_seven_four_zmod_nineteen`.

## Source correspondence

* `main.tex`:
  - `Section \ref{sect:intro}` (lines 35–55):
    `Papers.arxiv_2208_04159.exists_isMSRCode_of_three_dvd`,
    `Papers.arxiv_2208_04159.isMSRCode_msrShortenedCode`,
    `Papers.arxiv_2208_04159.exists_isMSRCode`.
  - `Section \ref{example}` (lines 496–733, `\eqref{eq:pceq0}`, `\eqref{eq:pceq8}`):
    `Papers.arxiv_2208_04159.isMDSArrayCode_hybridCode_repairZero_example`,
    `Papers.arxiv_2208_04159.isMDSArrayCode_hybridCode_repairEight_example`,
    `Papers.arxiv_2208_04159.hasLinearRepair_msrCode_example_zero`,
    `Papers.arxiv_2208_04159.hasLinearRepair_msrCode_example_eight`,
    `Papers.arxiv_2208_04159.isMSRCode_msrCode_example`.
  - `Section \ref{repair}` (lines 1768–1995, `\eqref{eq:repair0}`, `\eqref{eq:repair1}`,
    `\eqref{eq:repair2}`):
    `Papers.arxiv_2208_04159.isMDSArrayCode_hybridCode_repairZero`,
    `Papers.arxiv_2208_04159.isMDSArrayCode_hybridCode_repairOne`,
    `Papers.arxiv_2208_04159.isMDSArrayCode_hybridCode_repairTwo`,
    `Papers.arxiv_2208_04159.hasLinearRepair_msrCode_zero`,
    `Papers.arxiv_2208_04159.hasLinearRepair_msrCode_one`,
    `Papers.arxiv_2208_04159.hasLinearRepair_msrCode_two`,
    `Papers.arxiv_2208_04159.hasLinearRepair_msrCode`,
    `Papers.arxiv_2208_04159.isMSRCode_msrCode`,
    `Papers.arxiv_2208_04159.isMSRCode_msrCodeN`.
  - `Appendix \ref{permutation}` (lines 2105–2331):
    `Papers.arxiv_2208_04159.hasLinearRepair_msrCode`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_04159

open TauCeti

/-! ### Hybrid MDS theorems for single-node repair -/

section HybridMDS

private lemma msrGamma_tailLam_ne {F : Type*} [Field F] {w : ℕ} {lam : Fin (6 * (w + 1)) → F}
    (hγ : ∀ i : Fin (w + 1), msrGamma lam i false ≠ msrGamma lam i true) (i : Fin w) :
    msrGamma (tailLam lam) i false ≠ msrGamma (tailLam lam) i true := by
  rw [msrGamma_tailLam, msrGamma_tailLam]
  exact hγ i.succ

/-- The unified hybrid parity-check code arising in the repair of node `0` is a
`(3 * w + 4, 3 * w + 4 - r)` MDS array code whenever `r ≤ 3 * w + 4`, `lam` is injective, and
`γ_{6i+1} ≠ γ_{6i+2}` for every group `i`. -/
theorem isMDSArrayCode_hybridCode_repairZero {F : Type*} [Field F] {w r : ℕ}
    (hr : r ≤ 3 * w + 4) {lam : Fin (6 * (w + 1)) → F} (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin (w + 1), msrGamma lam i false ≠ msrGamma lam i true) :
    IsMDSArrayCode (hybridCode w r 4 (tailLam lam) (repairZeroMu lam) repairZeroCoeff)
      (3 * w + 4 - r) :=
  isMDSArrayCode_hybridCode hr (tailLam_injective hlam) (msrGamma_tailLam_ne hγ)
    (repairZeroMu_injective hlam) repairZeroCoeff_ne_zero
    (disjoint_range_repairZeroMu_tailLam hlam)

/-- The unified hybrid parity-check code arising in the repair of node `1` is a
`(3 * w + 4, 3 * w + 4 - r)` MDS array code whenever `r ≤ 3 * w + 4`, `lam` is injective, and
`γ_{6i+1} ≠ γ_{6i+2}` for every group `i`. -/
theorem isMDSArrayCode_hybridCode_repairOne {F : Type*} [Field F] {w r : ℕ}
    (hr : r ≤ 3 * w + 4) {lam : Fin (6 * (w + 1)) → F} (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin (w + 1), msrGamma lam i false ≠ msrGamma lam i true) :
    IsMDSArrayCode (hybridCode w r 4 (tailLam lam) (repairOneMu lam) repairOneCoeff)
      (3 * w + 4 - r) :=
  isMDSArrayCode_hybridCode hr (tailLam_injective hlam) (msrGamma_tailLam_ne hγ)
    (repairOneMu_injective hlam) repairOneCoeff_ne_zero
    (disjoint_range_repairOneMu_tailLam hlam)

/-- The unified hybrid parity-check code arising in the repair of node `2` is a
`(3 * w + 4, 3 * w + 4 - r)` MDS array code whenever `r ≤ 3 * w + 4`, `lam` is injective, and
`γ_{6i+1} ≠ γ_{6i+2}` for every group `i`. -/
theorem isMDSArrayCode_hybridCode_repairTwo {F : Type*} [Field F] {w r : ℕ}
    (hr : r ≤ 3 * w + 4) {lam : Fin (6 * (w + 1)) → F} (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin (w + 1), msrGamma lam i false ≠ msrGamma lam i true) :
    IsMDSArrayCode (hybridCode w r 4 (tailLam lam) (repairTwoMu lam) repairTwoCoeff)
      (3 * w + 4 - r) :=
  isMDSArrayCode_hybridCode hr (tailLam_injective hlam) (msrGamma_tailLam_ne hγ)
    (repairTwoMu_injective hlam) repairTwoCoeff_ne_zero
    (disjoint_range_repairTwoMu_tailLam hlam)

/-- In the concrete `(9, 5)` example (`w = 2, r = 4`), the reduced hybrid system for repairing
node `0` is a `(10, 6)` MDS array code. -/
theorem isMDSArrayCode_hybridCode_repairZero_example {F : Type*} [Field F] {lam : Fin 18 → F}
    (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin 3, msrGamma lam i false ≠ msrGamma lam i true) :
    IsMDSArrayCode
      (hybridCode 2 4 4 (tailLam lam) (repairZeroMu (w := 2) lam) repairZeroCoeff) 6 :=
  isMDSArrayCode_hybridCode_repairZero (by decide) hlam hγ

/-- In the concrete `(9, 5)` example (`w = 2, r = 4`), the reduced hybrid system for repairing
node `8` is a `(10, 6)` MDS array code. -/
theorem isMDSArrayCode_hybridCode_repairEight_example {F : Type*} [Field F] {lam : Fin 18 → F}
    (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin 3, msrGamma lam i false ≠ msrGamma lam i true) :
    IsMDSArrayCode (hybridCode 2 4 4 (headLam lam) (repairEightMu lam) repairEightCoeff) 6 := by
  refine isMDSArrayCode_hybridCode (by decide) (headLam_injective hlam) ?_
    (repairEightMu_injective hlam) repairEightCoeff_ne_zero
    (disjoint_range_repairEightMu_headLam hlam)
  intro i
  have hcast : ∀ b : Bool, msrGamma (headLam lam) i b = msrGamma lam i.castSucc b := fun b ↦ by
    rw [msrGamma_def, msrGamma_def]
    simp only [headLam_apply, Fin.val_castSucc]
  rw [hcast false, hcast true]
  exact hγ i.castSucc

end HybridMDS

/-! ### Group-0 and general single-node linear exact repair -/

section SingleNodeRepair

private lemma hasLinearRepair_of_hybrid_mds
    {F ν α η : Type*} [Field F] [Fintype η]
    {C : LinearArrayCode F ν α} {b : ℕ} {H : LinearArrayCode F η (Fin b)}
    {j : ν} {D : Set ν} {d : ℕ}
    (helperNode : ν → η) (injOn : Set.InjOn helperNode {q | q ≠ j})
    (helperProj : (α → F) →ₗ[F] (Fin b → F))
    (repairMap : (ν → (α → F)) →ₗ[F] (η → (Fin b → F)))
    (recoverMap : (η → (Fin b → F)) →ₗ[F] (α → F))
    (agree : ∀ c q, q ≠ j → repairMap c (helperNode q) = helperProj (c q))
    (mem_hybrid : ∀ c ∈ C, repairMap c ∈ H)
    (recover_left : ∀ c ∈ C, recoverMap (repairMap c) = c j)
    (hMDS : IsMDSArrayCode H d) (hjD : j ∉ D) (hD : D.ncard = d) :
    HasLinearRepair C j D (fun _ ↦ b) := by
  let S : Set η := helperNode '' D
  let eD : D ≃ S := Equiv.ofBijective
    (fun i ↦ ⟨helperNode i.1, Set.mem_image_of_mem helperNode i.2⟩)
    ⟨fun i₁ i₂ h ↦ Subtype.ext (injOn (fun heq ↦ hjD (heq ▸ i₁.2))
      (fun heq ↦ hjD (heq ▸ i₂.2)) (congrArg Subtype.val h)),
     fun s ↦ by rcases s.2 with ⟨x, hx, hxs⟩; exact ⟨⟨x, hx⟩, Subtype.ext hxs⟩⟩
  have hS : S.ncard = d := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr eD.symm, Nat.card_coe_set_eq, hD]
  let pull : (∀ _ : D, Fin b → F) →ₗ[F] (S → (Fin b → F)) :=
    { toFun := fun m s ↦ m (eD.symm s)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let recover : (∀ _ : D, Fin b → F) →ₗ[F] (α → F) :=
    recoverMap.comp ((Submodule.subtype H).comp ((hMDS.equiv hS).symm.toLinearMap.comp pull))
  refine ⟨hjD, fun _ ↦ helperProj, recover, fun c hc ↦ ?_⟩
  let y : H := ⟨repairMap c, mem_hybrid c hc⟩
  have hmatch : pull (fun i : D ↦ helperProj (c i.1)) = hMDS.equiv hS y := by
    ext s k
    have hs_eq : helperNode (eD.symm s).1 = s.1 := congrArg Subtype.val (eD.apply_symm_apply s)
    have hne : (eD.symm s).1 ≠ j := fun heq ↦ hjD (heq ▸ (eD.symm s).2)
    have hagr := congrFun (agree c (eD.symm s).1 hne) k
    rw [hs_eq] at hagr
    exact hagr.symm
  change recoverMap (((hMDS.equiv hS).symm (pull fun i ↦ helperProj (c i.1))).1) = c j
  rw [hmatch, (hMDS.equiv hS).symm_apply_apply y]
  exact recover_left c hc

/-- Linear exact repair of node `0` in `msrCode (w + 1) r lam` from any `3 * (w + 1) - r + 1`
surviving helper nodes, downloading `2 ^ w` symbols per helper. -/
theorem hasLinearRepair_msrCode_zero {F : Type*} [Field F] {w r : ℕ}
    (hr : r ≤ 3 * (w + 1)) {lam : Fin (6 * (w + 1)) → F} (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin (w + 1), msrGamma lam i false ≠ msrGamma lam i true)
    {D : Set (Fin (3 * (w + 1)))} (h0D : (0 : Fin (3 * (w + 1))) ∉ D)
    (hD : D.ncard = 3 * (w + 1) - r + 1) :
    HasLinearRepair (msrCode (w + 1) r lam) 0 D (fun _ ↦ 2 ^ w) :=
  hasLinearRepair_of_hybrid_mds
    (repairZeroHelperNode w) (repairZeroHelperNode_injOn w) (helperEvenProj w)
    repairZeroMap recoverZeroFromHybrid
    (fun c _ hq ↦ repairZeroMap_repairZeroHelperNode c hq)
    (fun _ hc ↦ mem_hybridCode_repairZeroMap hc)
    (fun c _ ↦ recoverZeroFromHybrid_repairZeroMap c)
    (isMDSArrayCode_hybridCode_repairZero (r := r) (by omega) hlam hγ)
    h0D (hD.trans (by omega))

/-- Linear exact repair of node `1` in `msrCode (w + 1) r lam` from any `3 * (w + 1) - r + 1`
surviving helper nodes, downloading `2 ^ w` symbols per helper. -/
theorem hasLinearRepair_msrCode_one {F : Type*} [Field F] {w r : ℕ}
    (hr : r ≤ 3 * (w + 1)) {lam : Fin (6 * (w + 1)) → F} (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin (w + 1), msrGamma lam i false ≠ msrGamma lam i true)
    {D : Set (Fin (3 * (w + 1)))} (h1D : (1 : Fin (3 * (w + 1))) ∉ D)
    (hD : D.ncard = 3 * (w + 1) - r + 1) :
    HasLinearRepair (msrCode (w + 1) r lam) 1 D (fun _ ↦ 2 ^ w) :=
  hasLinearRepair_of_hybrid_mds
    (repairOneHelperNode w) (repairOneHelperNode_injOn w) (helperOddProj w)
    repairOneMap recoverOneFromHybrid
    (fun c _ hq ↦ repairOneMap_repairOneHelperNode c hq)
    (fun _ hc ↦ mem_hybridCode_repairOneMap hc)
    (fun c _ ↦ recoverOneFromHybrid_repairOneMap c)
    (isMDSArrayCode_hybridCode_repairOne (r := r) (by omega) hlam hγ)
    h1D (hD.trans (by omega))

/-- Linear exact repair of node `2` in `msrCode (w + 1) r lam` from any `3 * (w + 1) - r + 1`
surviving helper nodes, downloading `2 ^ w` symbols per helper. -/
theorem hasLinearRepair_msrCode_two {F : Type*} [Field F] {w r : ℕ}
    (hr : r ≤ 3 * (w + 1)) {lam : Fin (6 * (w + 1)) → F} (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin (w + 1), msrGamma lam i false ≠ msrGamma lam i true)
    {D : Set (Fin (3 * (w + 1)))} (h2D : (2 : Fin (3 * (w + 1))) ∉ D)
    (hD : D.ncard = 3 * (w + 1) - r + 1) :
    HasLinearRepair (msrCode (w + 1) r lam) 2 D (fun _ ↦ 2 ^ w) :=
  hasLinearRepair_of_hybrid_mds
    (repairTwoHelperNode w) (repairTwoHelperNode_injOn w) (helperSumProj w)
    repairTwoMap recoverTwoFromHybrid
    (fun c _ hq ↦ repairTwoMap_repairTwoHelperNode c hq)
    (fun _ hc ↦ mem_hybridCode_repairTwoMap hc)
    (fun c _ ↦ recoverTwoFromHybrid_repairTwoMap c)
    (isMDSArrayCode_hybridCode_repairTwo (r := r) (by omega) hlam hγ)
    h2D (hD.trans (by omega))

private lemma hasLinearRepair_congr_const {F ν α : Type*} [Semiring F]
    {C : LinearArrayCode F ν α} {j₁ j₂ : ν} {D₁ D₂ : Set ν} {b : ℕ}
    (hj : j₁ = j₂) (hD : D₁ = D₂) (h : HasLinearRepair C j₁ D₁ (fun _ ↦ b)) :
    HasLinearRepair C j₂ D₂ (fun _ ↦ b) := by
  subst hj; subst hD; exact h

/-- Linear exact repair for any single failed node `p : Fin (3 * (w + 1))` of
`msrCode (w + 1) r lam` from any `3 * (w + 1) - r + 1` surviving helpers, downloading `2 ^ w`
symbols per helper. -/
theorem hasLinearRepair_msrCode {F : Type*} [Field F] {w r : ℕ}
    (hr : r ≤ 3 * (w + 1)) {lam : Fin (6 * (w + 1)) → F} (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin (w + 1), msrGamma lam i false ≠ msrGamma lam i true)
    {p : Fin (3 * (w + 1))} {D : Set (Fin (3 * (w + 1)))} (hpD : p ∉ D)
    (hD : D.ncard = 3 * (w + 1) - r + 1) :
    HasLinearRepair (msrCode (w + 1) r lam) p D (fun _ ↦ 2 ^ w) := by
  obtain ⟨σ, hσ⟩ := exists_groupPerm_swap_first p
  let eν : Fin (3 * (w + 1)) ≃ Fin (3 * (w + 1)) := msrNodePerm σ
  let j₀ : Fin (3 * (w + 1)) := ⟨p.1 % 3, by have := p.2; omega⟩
  let D₀ : Set (Fin (3 * (w + 1))) := eν ⁻¹' D
  have hj₀_eq : eν j₀ = p := by
    have h := congrArg eν hσ
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  have hD₀_img : eν '' D₀ = D := eν.image_preimage D
  have hj₀D₀ : j₀ ∉ D₀ := fun h ↦ hpD (hj₀_eq ▸ h)
  have hD₀_card : D₀.ncard = 3 * (w + 1) - r + 1 := by
    rw [← hD, ← hD₀_img, Set.ncard_image_of_injective _ eν.injective]
  have hlam' : Function.Injective (msrPermuteLam σ lam) := msrPermuteLam_injective σ hlam
  have hγ' : ∀ i : Fin (w + 1),
      msrGamma (msrPermuteLam σ lam) i false ≠ msrGamma (msrPermuteLam σ lam) i true := by
    intro i
    rw [msrGamma_msrPermuteLam, msrGamma_msrPermuteLam]
    exact hγ (σ i)
  have hrep₀ : HasLinearRepair (msrCode (w + 1) r (msrPermuteLam σ lam)) j₀ D₀ (fun _ ↦ 2 ^ w) := by
    rcases (by omega : p.1 % 3 = 0 ∨ p.1 % 3 = 1 ∨ p.1 % 3 = 2) with h0 | h1 | h2
    · have hj : j₀ = 0 := Fin.ext h0
      exact hasLinearRepair_congr_const hj.symm rfl
        (hasLinearRepair_msrCode_zero hr hlam' hγ' (hj ▸ hj₀D₀) hD₀_card)
    · have hj : j₀ = 1 := Fin.ext (by simp [j₀, h1, Nat.mod_eq_of_lt (by omega : 1 < 3 * (w + 1))])
      exact hasLinearRepair_congr_const hj.symm rfl
        (hasLinearRepair_msrCode_one hr hlam' hγ' (hj ▸ hj₀D₀) hD₀_card)
    · have hj : j₀ = 2 := Fin.ext (by simp [j₀, h2, Nat.mod_eq_of_lt (by omega : 2 < 3 * (w + 1))])
      exact hasLinearRepair_congr_const hj.symm rfl
        (hasLinearRepair_msrCode_two hr hlam' hγ' (hj ▸ hj₀D₀) hD₀_card)
  rw [msrCode_permute, hasLinearRepair_map_arrayEquiv] at hrep₀
  exact hasLinearRepair_congr_const hj₀_eq hD₀_img hrep₀

end SingleNodeRepair

/-! ### Main MSR code theorems -/

section MainMSRTheorems

/-- The explicit `(3 * (w + 1), k)` array code `msrCode (w + 1) (3 * (w + 1) - k) lam` is an
MSR code for `d = k + 1` helper nodes whenever `1 ≤ k`, `k + 2 ≤ 3 * (w + 1)`, `lam` is injective,
and `γ_{6i+1} ≠ γ_{6i+2}` for all `i`. -/
theorem isMSRCode_msrCode {F : Type*} [Field F] {w k : ℕ}
    (hk : 1 ≤ k) (hkn : k + 2 ≤ 3 * (w + 1)) {lam : Fin (6 * (w + 1)) → F}
    (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin (w + 1), msrGamma lam i false ≠ msrGamma lam i true) :
    IsMSRCode (msrCode (w + 1) (3 * (w + 1) - k) lam) k (k + 1) := by
  classical
  have hmds : IsMDSArrayCode (msrCode (w + 1) (3 * (w + 1) - k) lam) k := by
    have h := isMDSArrayCode_msrCode (w := w + 1) (r := 3 * (w + 1) - k) (by omega) hlam hγ
    rwa [show 3 * (w + 1) - (3 * (w + 1) - k) = k by omega] at h
  have hdiv : (k + 1) - k + 1 ∣ (k + 1) * Fintype.card (Fin (2 ^ (w + 1))) := by
    rw [Fintype.card_fin, pow_succ', Nat.add_sub_self_left]
    exact ⟨(k + 1) * 2 ^ w, by ring⟩
  refine ⟨hmds, hk, Nat.le_succ k, by rw [Fintype.card_fin]; exact hkn, hdiv, fun j D hjD hD ↦ ?_⟩
  refine ⟨fun _ ↦ 2 ^ w, hasLinearRepair_msrCode (by omega) hlam hγ hjD (by omega), ?_⟩
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Set.fintypeCard_eq_ncard, hD, Fintype.card_fin, pow_succ', Nat.add_sub_self_left]
  ring

private lemma isMSRCode_msrCode_of_pos {F : Type*} [Field F] {w k : ℕ} (hw : 0 < w)
    (hk : 1 ≤ k) (hkn : k + 2 ≤ 3 * w) {lam : Fin (6 * w) → F}
    (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin w, msrGamma lam i false ≠ msrGamma lam i true) :
    IsMSRCode (msrCode w (3 * w - k) lam) k (k + 1) := by
  obtain ⟨w', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  exact isMSRCode_msrCode hk hkn hlam hγ

private lemma hasLinearRepair_msrCode_of_pos {F : Type*} [Field F] {w r : ℕ} (hw : 0 < w)
    (hr : r ≤ 3 * w) {lam : Fin (6 * w) → F} (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin w, msrGamma lam i false ≠ msrGamma lam i true)
    {p : Fin (3 * w)} {D : Set (Fin (3 * w))} (hpD : p ∉ D)
    (hD : D.ncard = 3 * w - r + 1) :
    HasLinearRepair (msrCode w r lam) p D (fun _ ↦ 2 ^ (w - 1)) := by
  obtain ⟨w', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  exact hasLinearRepair_msrCode hr hlam hγ hpD hD

/-- When `3 ∣ n`, `1 ≤ k`, and `k + 2 ≤ n`, the reindexed `(n, k)` code `msrCodeN hn (n - k) lam`
is an MSR code for `d = k + 1` helper nodes whenever `lam` is injective and `γ_{6i+1} ≠ γ_{6i+2}`
for all groups `i : Fin (n / 3)`. -/
theorem isMSRCode_msrCodeN {F : Type*} [Field F] {n k : ℕ} (hn : 3 ∣ n)
    (hk : 1 ≤ k) (hkn : k + 2 ≤ n) {lam : Fin (2 * n) → F} (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin (n / 3),
      msrGamma (lam ∘ finCongr (by have := Nat.mul_div_cancel' hn; omega)) i false ≠
        msrGamma (lam ∘ finCongr (by have := Nat.mul_div_cancel' hn; omega)) i true) :
    IsMSRCode (msrCodeN hn (n - k) lam) k (k + 1) := by
  have hdiv : 3 * (n / 3) = n := Nat.mul_div_cancel' hn
  have hmsr := isMSRCode_msrCode_of_pos (by omega) hk (by omega)
    (hlam.comp (finCongr _).injective) hγ
  rw [show 3 * (n / 3) - k = n - k by omega] at hmsr
  rwa [msrCodeN_def, arrayReindex_def, isMSRCode_map_arrayEquiv]

/-- Over any finite field `F` with `2 * n + 1 ≤ Fintype.card F` where `3 ∣ n`, `1 ≤ k`, and
`k + 2 ≤ n`, there exists an `(n, k)` MSR array code of subpacketization `2 ^ (n / 3)` for
`d = k + 1` helper nodes. -/
theorem exists_isMSRCode_of_three_dvd {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (hn : 3 ∣ n) (hk : 1 ≤ k) (hkn : k + 2 ≤ n) (hF : 2 * n + 1 ≤ Fintype.card F) :
    ∃ C : LinearArrayCode F (Fin n) (Fin (2 ^ (n / 3))), IsMSRCode C k (k + 1) := by
  have hdiv : 3 * (n / 3) = n := Nat.mul_div_cancel' hn
  obtain ⟨lam₀, hlam₀, hγ₀⟩ := exists_injective_msrGamma_ne (F := F) (m := n / 3) (by omega)
  let e : Fin (6 * (n / 3)) ≃ Fin (2 * n) := finCongr (by omega)
  let lam : Fin (2 * n) → F := lam₀ ∘ e.symm
  have hcomp : lam ∘ finCongr (by have := Nat.mul_div_cancel' hn; omega) = lam₀ := by
    ext j
    simp [lam, e]
  refine ⟨msrCodeN hn (n - k) lam, isMSRCode_msrCodeN hn hk hkn (hlam₀.comp e.symm.injective) ?_⟩
  rw [hcomp]
  exact hγ₀

/-- Over any infinite field `F` where `3 ∣ n`, `1 ≤ k`, and `k + 2 ≤ n`, there exists an `(n, k)`
MSR array code of subpacketization `2 ^ (n / 3)` for `d = k + 1` helper nodes. -/
theorem exists_isMSRCode_of_three_dvd_infinite {F : Type*} [Field F] [Infinite F] {n k : ℕ}
    (hn : 3 ∣ n) (hk : 1 ≤ k) (hkn : k + 2 ≤ n) :
    ∃ C : LinearArrayCode F (Fin n) (Fin (2 ^ (n / 3))), IsMSRCode C k (k + 1) := by
  have hdiv : 3 * (n / 3) = n := Nat.mul_div_cancel' hn
  obtain ⟨lam₀, hlam₀, hγ₀⟩ := exists_injective_msrGamma_ne_of_infinite (F := F) (n / 3)
  let e : Fin (6 * (n / 3)) ≃ Fin (2 * n) := finCongr (by omega)
  let lam : Fin (2 * n) → F := lam₀ ∘ e.symm
  have hcomp : lam ∘ finCongr (by have := Nat.mul_div_cancel' hn; omega) = lam₀ := by
    ext j
    simp [lam, e]
  refine ⟨msrCodeN hn (n - k) lam, isMSRCode_msrCodeN hn hk hkn (hlam₀.comp e.symm.injective) ?_⟩
  rw [hcomp]
  exact hγ₀

/-- For arbitrary `n` and `k` satisfying `1 ≤ k` and `k + 2 ≤ n`, shortening `msrCode ((n + 2) / 3)`
produces an `(n, k)` MSR code `msrShortenedCode n (n - k) lam` of subpacketization
`2 ^ ((n + 2) / 3)` for `d = k + 1` helper nodes. -/
theorem isMSRCode_msrShortenedCode {F : Type*} [Field F] {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k + 2 ≤ n) {lam : Fin (6 * ((n + 2) / 3)) → F}
    (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin ((n + 2) / 3), msrGamma lam i false ≠ msrGamma lam i true) :
    IsMSRCode (msrShortenedCode n (n - k) lam) k (k + 1) := by
  classical
  let w : ℕ := (n + 2) / 3
  let S : Set (Fin (3 * w)) := {j | j.1 < n}
  have hw_pos : 0 < w := by dsimp [w]; omega
  have hSc : Sᶜ.ncard = 3 * w - n := ncard_compl_lt_ceil_three n
  have hS_card : Fintype.card S = n := by
    have hsum := Set.ncard_add_ncard_compl S
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, hSc] at hsum
    rw [Set.fintypeCard_eq_ncard]
    omega
  have hmds : IsMDSArrayCode (msrCode w (n - k) lam) (k + (3 * w - n)) := by
    have h := isMDSArrayCode_msrCode (w := w) (r := n - k) (by omega) hlam hγ
    rwa [show 3 * w - (n - k) = k + (3 * w - n) by omega] at h
  have hb : (k + 1 + (3 * w - n) - (k + (3 * w - n)) + 1) * 2 ^ (w - 1) =
      Fintype.card (Fin (2 ^ w)) := by
    rw [Fintype.card_fin, show k + 1 + (3 * w - n) - (k + (3 * w - n)) + 1 = 2 by omega,
      ← pow_succ', Nat.sub_add_cancel hw_pos]
  have hrep : ∀ (j : Fin (3 * w)) (D : Set (Fin (3 * w))),
      j ∉ D → D.ncard = k + 1 + (3 * w - n) →
        HasLinearRepair (msrCode w (n - k) lam) j D (fun _ ↦ 2 ^ (w - 1)) :=
    fun j D hjD hD ↦
      hasLinearRepair_msrCode_of_pos hw_pos (by omega) hlam hγ hjD (by omega)
  have hshort := hmds.arrayShorten_isMSRCode_of_uniform hb hrep (S := S) hk (Nat.le_succ k)
    (by rw [hS_card]; exact hkn) (by rw [hSc]) (by rw [hSc])
  rwa [msrShortenedCode_def, arrayReindex_def, isMSRCode_map_arrayEquiv]

/-- Over any finite field `F` with `6 * ((n + 2) / 3) + 1 ≤ Fintype.card F` where `1 ≤ k` and
`k + 2 ≤ n`, there exists an `(n, k)` MSR array code of subpacketization `2 ^ ((n + 2) / 3)` for
`d = k + 1` helper nodes. -/
theorem exists_isMSRCode {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k + 2 ≤ n) (hF : 6 * ((n + 2) / 3) + 1 ≤ Fintype.card F) :
    ∃ C : LinearArrayCode F (Fin n) (Fin (2 ^ ((n + 2) / 3))), IsMSRCode C k (k + 1) := by
  obtain ⟨lam, hlam, hγ⟩ := exists_injective_msrGamma_ne (F := F) (m := (n + 2) / 3) hF
  exact ⟨msrShortenedCode n (n - k) lam, isMSRCode_msrShortenedCode hk hkn hlam hγ⟩

/-- Over any infinite field `F` where `1 ≤ k` and `k + 2 ≤ n`, there exists an `(n, k)` MSR array
code of subpacketization `2 ^ ((n + 2) / 3)` for `d = k + 1` helper nodes. -/
theorem exists_isMSRCode_of_infinite {F : Type*} [Field F] [Infinite F] {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k + 2 ≤ n) :
    ∃ C : LinearArrayCode F (Fin n) (Fin (2 ^ ((n + 2) / 3))), IsMSRCode C k (k + 1) := by
  obtain ⟨lam, hlam, hγ⟩ := exists_injective_msrGamma_ne_of_infinite (F := F) ((n + 2) / 3)
  exact ⟨msrShortenedCode n (n - k) lam, isMSRCode_msrShortenedCode hk hkn hlam hγ⟩

end MainMSRTheorems

/-! ### Concrete `(9, 5)` example repair and `ZMod 19` witnesses -/

section ConcreteRepairAndWitnesses

/-- Linear exact repair of node `0` in the concrete `(9, 5)` MSR code `msrCode 3 4 lam` from any
`6` surviving helper nodes, downloading `4` field symbols per helper. -/
theorem hasLinearRepair_msrCode_example_zero {F : Type*} [Field F] {lam : Fin 18 → F}
    (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin 3, msrGamma lam i false ≠ msrGamma lam i true)
    {D : Set (Fin 9)} (h0D : (0 : Fin 9) ∉ D) (hD : D.ncard = 6) :
    HasLinearRepair (msrCode 3 4 lam) 0 D (fun _ ↦ 4) :=
  hasLinearRepair_msrCode_zero (w := 2) (r := 4) (by decide) hlam hγ h0D hD

/-- Linear exact repair of node `8` in the concrete `(9, 5)` MSR code `msrCode 3 4 lam` from any
`6` surviving helper nodes, downloading `4` field symbols per helper via MSB pair sums. -/
theorem hasLinearRepair_msrCode_example_eight {F : Type*} [Field F] {lam : Fin 18 → F}
    (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin 3, msrGamma lam i false ≠ msrGamma lam i true)
    {D : Set (Fin 9)} (h8D : (8 : Fin 9) ∉ D) (hD : D.ncard = 6) :
    HasLinearRepair (msrCode 3 4 lam) 8 D (fun _ ↦ 4) := by
  let helperProj : (Fin 8 → F) →ₗ[F] (Fin 4 → F) :=
    { toFun := fun v a ↦
        v ((msrMsbSplitEquiv 2).symm (a, false)) + v ((msrMsbSplitEquiv 2).symm (a, true))
      map_add' := fun _ _ ↦ by ext a; simp [add_add_add_comm]
      map_smul' := fun _ _ ↦ by ext a; simp [mul_add] }
  exact hasLinearRepair_of_hybrid_mds
    repairEightHelperNode repairEightHelperNode_injOn helperProj
    repairEightMap recoverEightFromHybrid
    (fun c q hq ↦ funext fun a ↦ repairEightMap_repairEightHelperNode c hq a)
    (fun _ hc ↦ mem_hybridCode_repairEightMap hc)
    (fun c _ ↦ recoverEightFromHybrid_repairEightMap c)
    (isMDSArrayCode_hybridCode_repairEight_example hlam hγ)
    h8D hD

/-- The concrete `(9, 5)` array code `msrCode 3 4 lam` is an MSR code for `d = 6` helper nodes. -/
theorem isMSRCode_msrCode_example {F : Type*} [Field F] {lam : Fin 18 → F}
    (hlam : Function.Injective lam)
    (hγ : ∀ i : Fin 3, msrGamma lam i false ≠ msrGamma lam i true) :
    IsMSRCode (msrCode 3 4 lam) 5 6 :=
  isMSRCode_msrCode (w := 2) (k := 5) (by decide) (by decide) hlam hγ

private lemma ne_bot_and_ne_top_of_finrank_eq {F : Type*} [Field F] {n ℓ k : ℕ}
    {C : LinearArrayCode F (Fin n) (Fin ℓ)} (hdim : Module.finrank F C = k * ℓ)
    (hk : 0 < k * ℓ) (hkn : k * ℓ < n * ℓ) : C ≠ ⊥ ∧ C ≠ ⊤ := by
  refine ⟨fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega, fun htop ↦ ?_⟩
  rw [htop, finrank_top, Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, smul_eq_mul] at hdim
  omega

/-- Primality witness for `19` used in the concrete `ZMod 19` MSR code instances. -/
local instance instFactPrimeNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩

/-- Joint intended-domain non-vacuity and cut-set optimality witness over `ZMod 19`: there exists a
strictly proper `(9, 5)` MSR code `C` of dimension `40` and subpacketization `8` over `ZMod 19`
achieving the cut-set lower bound `24` against all (possibly nonlinear) exact-repair schemes. -/
theorem exists_concrete_msrCode_nine_five_zmod_nineteen :
    ∃ C : LinearArrayCode (ZMod 19) (Fin 9) (Fin 8),
      C ≠ ⊥ ∧ C ≠ ⊤ ∧ Module.finrank (ZMod 19) C = 40 ∧ IsMSRCode C 5 6 ∧
        ∀ (j : Fin 9) (D : Set (Fin 9)) [Fintype D], j ∉ D → D.ncard = 6 →
          ∀ β' : D → ℕ, HasExactRepair (C : Set (Fin 9 → Fin 8 → ZMod 19)) j D β' →
            24 ≤ ∑ i : D, β' i := by
  have hF : 2 * 9 + 1 ≤ Fintype.card (ZMod 19) := by rw [ZMod.card]
  obtain ⟨C, hMSR⟩ := exists_isMSRCode_of_three_dvd (F := ZMod 19) (n := 9) (k := 5)
    (by decide) (by decide) (by decide) hF
  have hdim : Module.finrank (ZMod 19) C = 40 := by
    rw [hMSR.isMDSArrayCode.finrank_eq, Fintype.card_fin]
    decide
  obtain ⟨hne_bot, hne_top⟩ := ne_bot_and_ne_top_of_finrank_eq (n := 9) (ℓ := 8) (k := 5)
    hdim (by decide) (by decide)
  refine ⟨C, hne_bot, hne_top, hdim, hMSR, fun j D _ hjD hD β' hrep' ↦ ?_⟩
  obtain ⟨β, -, hbw, hopt⟩ := hMSR.optimal_of_hasExactRepair hjD hD hrep'
  rw [Fintype.card_fin] at hbw
  omega

/-- Concrete shortened non-divisible MSR code witness over `ZMod 19`: there exists a strictly
proper `(7, 4)` MSR code `C` of dimension `32` and subpacketization `8` over `ZMod 19`. -/
theorem exists_concrete_msrCode_shortened_seven_four_zmod_nineteen :
    ∃ C : LinearArrayCode (ZMod 19) (Fin 7) (Fin 8),
      C ≠ ⊥ ∧ C ≠ ⊤ ∧ Module.finrank (ZMod 19) C = 32 ∧ IsMSRCode C 4 5 := by
  have hF : 6 * ((7 + 2) / 3) + 1 ≤ Fintype.card (ZMod 19) := by rw [ZMod.card]
  obtain ⟨C, hMSR⟩ := exists_isMSRCode (F := ZMod 19) (n := 7) (k := 4) (by decide) (by decide) hF
  have hdim : Module.finrank (ZMod 19) C = 32 := by
    rw [hMSR.isMDSArrayCode.finrank_eq, Fintype.card_fin]
    decide
  obtain ⟨hne_bot, hne_top⟩ := ne_bot_and_ne_top_of_finrank_eq (n := 7) (ℓ := 8) (k := 4)
    hdim (by decide) (by decide)
  exact ⟨C, hne_bot, hne_top, hdim, hMSR⟩

end ConcreteRepairAndWitnesses

end Papers.arxiv_2208_04159
