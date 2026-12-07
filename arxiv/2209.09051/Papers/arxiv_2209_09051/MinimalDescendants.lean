module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Zhang, Qin Huang, "Derivative
   Descendants and Ascendants of Binary Cyclic Codes, and Derivative Decoding", arXiv:2209.09051
   (v1), https://arxiv.org/abs/2209.09051. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09051.Defs
public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import PaperLib.InformationTheory.Coding.BCHBound
import TauCeti.InformationTheory.Coding.Binary.ParityExtension
import TauCeti.InformationTheory.Hamming

/-!
# Minimal Derivative Descendants and Half-Space Projection

Formalization of Section 5.1, Remark 4, and the half-space projection property in Section 5.3 of
`arXiv:2209.09051v2` (*"Derivative Descendants of Cyclic Codes and Derivative Decoding"*,
Bin Zhang and Qin Huang), strictly inside `namespace Papers.«arxiv-2209.09051»`.

## Main results

1. **Shift equivariance**: `exists_pow_eq_of_ne_zero`, Eq. (8), and Corollary 1.
2. **Theorem 2 (`thm:equivalent`)**: permutation equivalence, dimension invariance, and
   minimum Hamming distance invariance across nonzero directions.
3. **Proposition 7 (`prop:summation of mDD is cDD`) & BCH bounds**:
   `cyclicDerivativeDescendant_eq_iSup_minimalDerivativeDescendant`, parity-extension and
   extended-code BCH distance lower bounds.
4. **Remark 4 & half-space projection**: `directionalDeriv_add_self`, `halfSpaceRestrict`,
   injectivity / dimension preservation, and weight/distance halving.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2209_09051

/-! ### 1. Primitive root surjectivity and shift equivariance -/

section ShiftEquivariance

/-- Over a finite field `K` of cardinality `n + 1`, every nonzero element `β : K` is a power
`α ^ b` of a primitive `n`-th root of unity `α` with `b < n`. -/
theorem exists_pow_eq_of_ne_zero {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n) {β : K} (hβ : β ≠ 0) :
    ∃ b : ℕ, b < n ∧ α ^ b = β := by
  classical
  let S : Finset K := (Finset.univ : Finset (Fin n)).image fun i : Fin n ↦ α ^ (i : ℕ)
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ fun i j hij ↦ Fin.ext (hα.pow_inj i.2 j.2 hij),
      Finset.card_univ, Fintype.card_fin]
  have h0_notMem : (0 : K) ∉ S := by
    rw [Finset.mem_image]
    rintro ⟨i, _, hi⟩
    exact pow_ne_zero (i : ℕ) (hα.ne_zero (NeZero.ne n)) hi
  have h_univ : insert (0 : K) S = Finset.univ := Finset.eq_of_subset_of_card_le
    (Finset.subset_univ _) (by rw [Finset.card_insert_of_notMem h0_notMem, hS_card,
      Finset.card_univ, hcard])
  rcases Finset.mem_insert.mp (h_univ ▸ Finset.mem_univ β) with rfl | hβ_S
  · exact absurd rfl hβ
  · rcases Finset.mem_image.mp hβ_S with ⟨i, _, rfl⟩
    exact ⟨i.1, i.2, rfl⟩

private lemma coordEquiv_symm_pow_mul {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n) (b : ℕ) (y : K) :
    (coordEquiv hcard hα).symm (α ^ b * y) =
      (extCyclicShiftPerm n ^ b) ((coordEquiv hcard hα).symm y) :=
  (coordEquiv hcard hα).injective (by
    rw [Equiv.apply_symm_apply, coordEquiv_extCyclicShiftPerm_pow hcard hα,
      Equiv.apply_symm_apply])

private lemma coordEquiv_symm_inv_mul {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n) (y : K) :
    (coordEquiv hcard hα).symm (α⁻¹ * y) =
      (extCyclicShiftPerm n).symm ((coordEquiv hcard hα).symm y) :=
  (coordEquiv hcard hα).injective (by
    rw [Equiv.apply_symm_apply, coordEquiv_extCyclicShiftPerm_symm hcard hα,
      Equiv.apply_symm_apply])

/-- Shift equivariance for directional derivatives (Eq. (8)): left-shifting by `b` converts
`Δ_{α^b β} v` into `Δ_β` of the `b`-shifted word. -/
theorem extCyclicShift_symm_pow_directionalDeriv {K : Type*} [Field K] [Fintype K] {n : ℕ}
    [NeZero n] (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n) (b : ℕ)
    (β : K) (v : Option (Fin n) → ZMod 2) :
    ((extCyclicShift (ZMod 2) n).symm ^ b) (directionalDeriv hcard hα (α ^ b * β) v) =
      directionalDeriv hcard hα β (((extCyclicShift (ZMod 2) n).symm ^ b) v) := by
  ext x
  rw [extCyclicShift_symm_pow_apply, directionalDeriv_apply, directionalDeriv_apply,
    extCyclicShift_symm_pow_apply, extCyclicShift_symm_pow_apply,
    coordEquiv_extCyclicShiftPerm_pow hcard hα, ← mul_add, coordEquiv_symm_pow_mul hcard hα]

/-- Corollary 1 (`coro:coro_1`): the `b`-fold left cyclic shift of `Δ_{α^b} v` equals `Δ_1` of
the `b`-fold left cyclic shift of `v`. -/
theorem extCyclicShift_symm_pow_directionalDeriv_one {K : Type*} [Field K] [Fintype K] {n : ℕ}
    [NeZero n] (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n) (b : ℕ)
    (v : Option (Fin n) → ZMod 2) :
    ((extCyclicShift (ZMod 2) n).symm ^ b) (directionalDeriv hcard hα (α ^ b) v) =
      directionalDeriv hcard hα 1 (((extCyclicShift (ZMod 2) n).symm ^ b) v) := by
  simpa using extCyclicShift_symm_pow_directionalDeriv hcard hα b 1 v

/-- Single right-shift equivariance: `extCyclicShift` maps `Δ_β v` to
`Δ_{α β} (extCyclicShift v)`. -/
theorem extCyclicShift_directionalDeriv {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n) (β : K)
    (v : Option (Fin n) → ZMod 2) :
    extCyclicShift (ZMod 2) n (directionalDeriv hcard hα β v) =
      directionalDeriv hcard hα (α * β) (extCyclicShift (ZMod 2) n v) := by
  have hα0 : α ≠ 0 := hα.ne_zero (NeZero.ne n)
  ext x
  rw [extCyclicShift_apply, directionalDeriv_apply, directionalDeriv_apply, extCyclicShift_apply,
    extCyclicShift_apply, coordEquiv_extCyclicShiftPerm_symm hcard hα]
  have hfac : α⁻¹ * coordEquiv hcard hα x + β = α⁻¹ * (coordEquiv hcard hα x + α * β) := by
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hα0, one_mul]
  rw [hfac, coordEquiv_symm_inv_mul hcard hα]

/-- Single left-shift equivariance (Proposition 7): `(extCyclicShift).symm` maps `Δ_β v` to
`Δ_{α⁻¹ β} ((extCyclicShift).symm v)`. -/
theorem extCyclicShift_symm_directionalDeriv {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n) (β : K)
    (v : Option (Fin n) → ZMod 2) :
    (extCyclicShift (ZMod 2) n).symm (directionalDeriv hcard hα β v) =
      directionalDeriv hcard hα (α⁻¹ * β) ((extCyclicShift (ZMod 2) n).symm v) := by
  have hα0 : α ≠ 0 := hα.ne_zero (NeZero.ne n)
  have h := extCyclicShift_symm_pow_directionalDeriv hcard hα 1 (α⁻¹ * β) v
  simpa [pow_one, ← mul_assoc, mul_inv_cancel₀ hα0] using h

end ShiftEquivariance

/-! ### 2. Equivalence of minimal derivative descendants (Theorem 2) -/

section MinimalDescendantEquiv

private lemma extCyclicShift_symm_pow_comp_pow {F : Type*} [Semiring F] (n b : ℕ)
    (v : Option (Fin n) → F) :
    ((extCyclicShift F n).symm ^ b) (((extCyclicShift F n) ^ b) v) = v := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      LinearEquiv.symm_apply_apply, ih]

/-- For an extended cyclic code `C`, the `b`-fold left cyclic shift maps `D_{α^b β}(C)` onto
`D_β(C)`. -/
theorem map_extCyclicShift_symm_pow_minimalDerivativeDescendant {K : Type*} [Field K] [Fintype K]
    {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    {C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))} (hC : IsExtendedCyclicCode C) (b : ℕ)
    (β : K) :
    (minimalDerivativeDescendant hcard hα C (α ^ b * β)).map
        (((extCyclicShift (ZMod 2) n).symm ^ b).toLinearMap) =
      minimalDerivativeDescendant hcard hα C β := by
  ext w
  rw [Submodule.mem_map, mem_minimalDerivativeDescendant_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rcases (mem_minimalDerivativeDescendant_iff hcard hα).mp hu with ⟨v, hv, rfl⟩
    exact ⟨((extCyclicShift (ZMod 2) n).symm ^ b) v, hC.extCyclicShift_symm_pow_mem b hv,
      (extCyclicShift_symm_pow_directionalDeriv hcard hα b β v).symm⟩
  · rintro ⟨v, hv, rfl⟩
    let u := ((extCyclicShift (ZMod 2) n) ^ b) v
    refine ⟨directionalDeriv hcard hα (α ^ b * β) u,
      (mem_minimalDerivativeDescendant_iff hcard hα).mpr ⟨u, hC.extCyclicShift_pow_mem b hv, rfl⟩,
      ?_⟩
    change ((extCyclicShift (ZMod 2) n).symm ^ b) (directionalDeriv hcard hα (α ^ b * β) u) =
      directionalDeriv hcard hα β v
    rw [extCyclicShift_symm_pow_directionalDeriv hcard hα b β u,
      extCyclicShift_symm_pow_comp_pow n b v]

/-- Theorem 2 (`thm:equivalent`): all minimal derivative descendants of an extended cyclic code
`C` in nonzero directions `β₁, β₂ : K` are permutation equivalent. -/
theorem isPermutationEquivalent_minimalDerivativeDescendant {K : Type*} [Field K] [Fintype K]
    {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    {C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))} (hC : IsExtendedCyclicCode C)
    {β₁ β₂ : K} (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) :
    TauCeti.IsPermutationEquivalent (minimalDerivativeDescendant hcard hα C β₁)
      (minimalDerivativeDescendant hcard hα C β₂) := by
  obtain ⟨b, _, hb⟩ := exists_pow_eq_of_ne_zero hcard hα (mul_ne_zero hβ₁ (inv_ne_zero hβ₂))
  have hβ_eq : α ^ b * β₂ = β₁ := by rw [hb, mul_assoc, inv_mul_cancel₀ hβ₂, mul_one]
  refine TauCeti.isPermutationEquivalent_iff.mpr ⟨(extCyclicShiftPerm n ^ b).symm, ?_⟩
  have hlin : (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
        ((extCyclicShiftPerm n ^ b).symm).symm :
        (Option (Fin n) → ZMod 2) →ₗ[ZMod 2] (Option (Fin n) → ZMod 2)) =
      (((extCyclicShift (ZMod 2) n).symm ^ b).toLinearMap) := by
    ext v x; simp [LinearEquiv.funCongrLeft_apply]
  rw [hlin, ← hβ_eq]
  exact map_extCyclicShift_symm_pow_minimalDerivativeDescendant hcard hα hC b β₂

/-- Dimension invariance of minimal derivative descendants over nonzero directions (Theorem 2). -/
theorem finrank_minimalDerivativeDescendant_eq {K : Type*} [Field K] [Fintype K] {n : ℕ}
    [NeZero n] (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    {C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))} (hC : IsExtendedCyclicCode C)
    {β₁ β₂ : K} (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) :
    Module.finrank (ZMod 2) (minimalDerivativeDescendant hcard hα C β₁) =
      Module.finrank (ZMod 2) (minimalDerivativeDescendant hcard hα C β₂) :=
  (isPermutationEquivalent_minimalDerivativeDescendant hcard hα hC hβ₁ hβ₂).finrank_eq

/-- Minimum Hamming distance invariance of minimal derivative descendants over nonzero directions
(Theorem 2). -/
theorem hammingMinDist_minimalDerivativeDescendant_eq {K : Type*} [Field K] [Fintype K] {n : ℕ}
    [NeZero n] (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    {C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))} (hC : IsExtendedCyclicCode C)
    {β₁ β₂ : K} (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) :
    Set.hammingMinDist
        (minimalDerivativeDescendant hcard hα C β₁ : Set (Option (Fin n) → ZMod 2)) =
      Set.hammingMinDist
        (minimalDerivativeDescendant hcard hα C β₂ : Set (Option (Fin n) → ZMod 2)) :=
  (isPermutationEquivalent_minimalDerivativeDescendant hcard hα hC hβ₁ hβ₂).hammingMinDist_eq

end MinimalDescendantEquiv

/-! ### 3. Summation formula (Proposition 7) and BCH distance bounds -/

section CyclicDescendantSumAndBCH

/-- Proposition 7 (`prop:summation of mDD is cDD`): for an extended cyclic code `C` and any
nonzero direction `β₀`, the cyclic derivative descendant `D(C, β₀)` is the submodule sum
`⨆ β ≠ 0, D_β(C)` of all nonzero-direction minimal derivative descendants. -/
theorem cyclicDerivativeDescendant_eq_iSup_minimalDerivativeDescendant {K : Type*} [Field K]
    [Fintype K] {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1) {α : K}
    (hα : IsPrimitiveRoot α n) {C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))}
    (hC : IsExtendedCyclicCode C) {β₀ : K} (hβ₀ : β₀ ≠ 0) :
    cyclicDerivativeDescendant hcard hα C β₀ =
      ⨆ β : { β : K // β ≠ 0 }, minimalDerivativeDescendant hcard hα C β.1 := by
  let S : TauCeti.LinearCode (ZMod 2) (Option (Fin n)) :=
    ⨆ β : { β : K // β ≠ 0 }, minimalDerivativeDescendant hcard hα C β.1
  have hα0 : α ≠ 0 := hα.ne_zero (NeZero.ne n)
  have hS_ext : IsExtendedCyclicCode S := by
    refine (isExtendedCyclicCode_iff S).mpr ⟨iSup_le fun β ↦
      minimalDerivativeDescendant_le_singleParityCheckCode hcard hα C β.1, fun w hw ↦ ?_⟩
    have hmem_comap : S ≤ S.comap (extCyclicShift (ZMod 2) n).toLinearMap := by
      refine iSup_le fun β x hx ↦ ?_
      change extCyclicShift (ZMod 2) n x ∈ S
      rcases (mem_minimalDerivativeDescendant_iff hcard hα).mp hx with ⟨v, hv, rfl⟩
      rw [extCyclicShift_directionalDeriv hcard hα β.1 v]
      exact le_iSup (fun γ : { γ : K // γ ≠ 0 } ↦ minimalDerivativeDescendant hcard hα C γ.1)
        ⟨α * β.1, mul_ne_zero hα0 β.2⟩ ((mem_minimalDerivativeDescendant_iff hcard hα).mpr
          ⟨extCyclicShift (ZMod 2) n v, hC.extCyclicShift_mem hv, rfl⟩)
    exact hmem_comap hw
  refine le_antisymm ?_ (iSup_le fun β ↦ ?_)
  · exact cyclicDerivativeDescendant_le_of_isExtendedCyclicCode hcard hα hS_ext
      (le_iSup (fun γ : { γ : K // γ ≠ 0 } ↦ minimalDerivativeDescendant hcard hα C γ.1)
        ⟨β₀, hβ₀⟩)
  · obtain ⟨b, _, hb⟩ := exists_pow_eq_of_ne_zero hcard hα (mul_ne_zero hβ₀ (inv_ne_zero β.2))
    have hEq : α ^ b * β.1 = β₀ := by rw [hb, mul_assoc, inv_mul_cancel₀ β.2, mul_one]
    have hmap : (minimalDerivativeDescendant hcard hα C β₀).map
          (((extCyclicShift (ZMod 2) n).symm ^ b).toLinearMap) =
        minimalDerivativeDescendant hcard hα C β.1 := by
      rw [← hEq]
      exact map_extCyclicShift_symm_pow_minimalDerivativeDescendant hcard hα hC b β.1
    have hE_ext := isExtendedCyclicCode_cyclicDerivativeDescendant hcard hα C β₀
    have hle := minimalDerivativeDescendant_le_cyclicDerivativeDescendant hcard hα C β₀
    rw [← hmap]
    refine le_trans (Submodule.map_mono hle) ?_
    rintro w hw
    rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
    exact hE_ext.extCyclicShift_symm_pow_mem b hu

/-- Indexed supremum form of Proposition 7 (`prop:summation of mDD is cDD`). -/
theorem cyclicDerivativeDescendant_eq_iSup_ne_zero {K : Type*} [Field K] [Fintype K] {n : ℕ}
    [NeZero n] (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    {C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))} (hC : IsExtendedCyclicCode C) {β₀ : K}
    (hβ₀ : β₀ ≠ 0) :
    cyclicDerivativeDescendant hcard hα C β₀ =
      ⨆ (β : K) (_ : β ≠ 0), minimalDerivativeDescendant hcard hα C β := by
  rw [cyclicDerivativeDescendant_eq_iSup_minimalDerivativeDescendant hcard hα hC hβ₀,
    iSup_subtype']

/-- Finite-filter supremum form of Proposition 7 (`prop:summation of mDD is cDD`). -/
theorem cyclicDerivativeDescendant_eq_iSup_filter_ne_zero {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1) {α : K}
    (hα : IsPrimitiveRoot α n) {C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))}
    (hC : IsExtendedCyclicCode C) {β₀ : K} (hβ₀ : β₀ ≠ 0) :
    cyclicDerivativeDescendant hcard hα C β₀ =
      ⨆ β ∈ Finset.univ.filter (· ≠ (0 : K)), minimalDerivativeDescendant hcard hα C β := by
  rw [cyclicDerivativeDescendant_eq_iSup_ne_zero hcard hα hC hβ₀]
  exact le_antisymm
    (iSup₂_le fun β hβ ↦ le_iSup₂ (f := fun γ _ ↦ minimalDerivativeDescendant hcard hα C γ) β
      (Finset.mem_filter.mpr ⟨Finset.mem_univ β, hβ⟩))
    (iSup₂_le fun β hβ ↦ le_iSup₂ (f := fun γ _ ↦ minimalDerivativeDescendant hcard hα C γ) β
      (Finset.mem_filter.mp hβ).2)

/-- The cyclic derivative descendant `D(C, β)` of an extended cyclic code `C` is independent of
the nonzero direction `β` (via Proposition 7). -/
theorem cyclicDerivativeDescendant_direction_invariant {K : Type*} [Field K] [Fintype K] {n : ℕ}
    [NeZero n] (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    {C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))} (hC : IsExtendedCyclicCode C)
    {β₁ β₂ : K} (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) :
    cyclicDerivativeDescendant hcard hα C β₁ = cyclicDerivativeDescendant hcard hα C β₂ := by
  rw [cyclicDerivativeDescendant_eq_iSup_minimalDerivativeDescendant hcard hα hC hβ₁,
    cyclicDerivativeDescendant_eq_iSup_minimalDerivativeDescendant hcard hα hC hβ₂]

private lemma toAddSubgroup_ne_bot {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {E : Submodule R M} (hE : E ≠ ⊥) : E.toAddSubgroup ≠ ⊥ := fun h ↦
  hE (Submodule.ext fun v ↦ by simpa [Submodule.mem_toAddSubgroup] using SetLike.ext_iff.mp h v)

private lemma hammingMinDist_eq_zero_of_eq_bot {R ι : Type*} [Semiring R] [DecidableEq R]
    [Fintype ι] (C : Submodule R (ι → R)) (hC : C = ⊥) :
    Set.hammingMinDist (C : Set (ι → R)) = 0 :=
  Set.hammingMinDist_eq_zero_of_subsingleton fun x hx y hy ↦ by
    rw [SetLike.mem_coe, hC, Submodule.mem_bot] at hx hy; exact hx.trans hy.symm

private lemma parityExtension_eq_bot_iff {F ι : Type*} [Field F] [Fintype ι]
    (C₀ : TauCeti.LinearCode F ι) : TauCeti.parityExtension C₀ = ⊥ ↔ C₀ = ⊥ := by
  rw [← Submodule.finrank_eq_zero, TauCeti.finrank_parityExtension, Submodule.finrank_eq_zero]

private lemma ne_zero_of_minimalDerivativeDescendant_ne_bot {K : Type*} [Field K] [Fintype K]
    {n : ℕ} [NeZero n] {hcard : Fintype.card K = n + 1} {α : K} {hα : IsPrimitiveRoot α n}
    {C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))} {β : K}
    (hne : minimalDerivativeDescendant hcard hα C β ≠ ⊥) : β ≠ 0 := by
  rintro rfl
  apply hne
  ext w
  rw [mem_minimalDerivativeDescendant_iff, Submodule.mem_bot]
  exact ⟨fun ⟨_, _, hw⟩ ↦ by simpa using hw.symm, fun hw ↦ ⟨0, C.zero_mem, by simp [hw]⟩⟩

/-- Any nontrivial minimal derivative descendant has minimum Hamming distance at least that of
the cyclic derivative descendant (Section 5.1). -/
theorem hammingMinDist_cyclicDerivativeDescendant_le_minimalDerivativeDescendant {K : Type*}
    [Field K] [Fintype K] {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1) {α : K}
    (hα : IsPrimitiveRoot α n) {C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))}
    (hC : IsExtendedCyclicCode C) {β₀ β : K} (hβ₀ : β₀ ≠ 0)
    (hne : minimalDerivativeDescendant hcard hα C β ≠ ⊥) :
    Set.hammingMinDist
        (cyclicDerivativeDescendant hcard hα C β₀ : Set (Option (Fin n) → ZMod 2)) ≤
      Set.hammingMinDist
        (minimalDerivativeDescendant hcard hα C β : Set (Option (Fin n) → ZMod 2)) := by
  have hβ : β ≠ 0 := ne_zero_of_minimalDerivativeDescendant_ne_bot hne
  have hle : minimalDerivativeDescendant hcard hα C β ≤
      cyclicDerivativeDescendant hcard hα C β₀ := by
    rw [cyclicDerivativeDescendant_eq_iSup_minimalDerivativeDescendant hcard hα hC hβ₀]
    exact le_iSup (fun γ : { γ : K // γ ≠ 0 } ↦ minimalDerivativeDescendant hcard hα C γ.1)
      ⟨β, hβ⟩
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ minimalDerivativeDescendant hcard hα C β, w ≠ 0 := by
    by_contra h; push Not at h; exact hne ((Submodule.eq_bot_iff _).mpr h)
  exact Set.hammingMinDist_le_of_subset ⟨w, hw, 0, Submodule.zero_mem _, hw0⟩ hle

private lemma hammingNorm_comp_some_le {F ι : Type*} [Zero F] [DecidableEq F] [Fintype ι]
    (v : Option ι → F) : hammingNorm (v ∘ some) ≤ hammingNorm v := by
  classical
  have hsub : some '' Function.support (v ∘ some) ⊆ Function.support v := by
    rintro _ ⟨i, hi, rfl⟩; exact hi
  calc
    hammingNorm (v ∘ some) = (Function.support (v ∘ some)).ncard :=
      TauCeti.hammingNorm_eq_ncard_support _
    _ = (some '' Function.support (v ∘ some)).ncard :=
      (Set.ncard_image_of_injective _ (Option.some_injective ι)).symm
    _ ≤ (Function.support v).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = hammingNorm v := (TauCeti.hammingNorm_eq_ncard_support v).symm

/-- Parity extension does not decrease minimum Hamming distance. -/
theorem le_hammingMinDist_parityExtension {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    (C₀ : TauCeti.LinearCode F ι) :
    Set.hammingMinDist (C₀ : Set (ι → F)) ≤
      Set.hammingMinDist (TauCeti.parityExtension C₀ : Set (Option ι → F)) := by
  by_cases hbot : TauCeti.parityExtension C₀ = ⊥
  · rw [hammingMinDist_eq_zero_of_eq_bot C₀ ((parityExtension_eq_bot_iff C₀).mp hbot),
      hammingMinDist_eq_zero_of_eq_bot _ hbot]
  · refine (Set.le_hammingMinDist_iff_hammingNorm (toAddSubgroup_ne_bot hbot)).mpr
        fun v hv hv0 ↦ ?_
    obtain ⟨hv_comp, hv_sum⟩ := (TauCeti.mem_parityExtension).mp hv
    have hcomp_ne : v ∘ some ≠ 0 := fun h0 ↦
      hv0 (by rw [← TauCeti.parityExtend_comp_some hv_sum, h0, map_zero])
    exact le_trans (Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hv_comp hcomp_ne)
      (hammingNorm_comp_some_le v)

/-- Over `ZMod 2`, if a code `C₀` has minimum distance at least an odd natural number `d`, then
its parity extension has minimum distance at least `d + 1` because every codeword of
`parityExtension C₀` has even Hamming weight. -/
theorem odd_hammingMinDist_parityExtension {ι : Type*} [Fintype ι]
    {C₀ : TauCeti.LinearCode (ZMod 2) ι} {d : ℕ} (hd_odd : Odd d)
    (hd : d ≤ Set.hammingMinDist (C₀ : Set (ι → ZMod 2))) :
    d + 1 ≤ Set.hammingMinDist (TauCeti.parityExtension C₀ : Set (Option ι → ZMod 2)) := by
  have hpos_d : 0 < d := by rcases hd_odd with ⟨k, rfl⟩; omega
  have hnt_C₀ := Set.hammingMinDist_pos_iff.mp (lt_of_lt_of_le hpos_d hd)
  have hC₀_ne : C₀ ≠ ⊥ := fun h0 ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := hnt_C₀
    rw [SetLike.mem_coe, h0, Submodule.mem_bot] at ha hb
    exact hab (ha.trans hb.symm)
  have hbot : TauCeti.parityExtension C₀ ≠ ⊥ := mt (parityExtension_eq_bot_iff C₀).mp hC₀_ne
  refine (Set.le_hammingMinDist_iff_hammingNorm (toAddSubgroup_ne_bot hbot)).mpr
      fun v hv hv0 ↦ ?_
  have hv_mem : v ∈ TauCeti.parityExtension C₀ := hv
  obtain ⟨hv_comp, hv_sum⟩ := (TauCeti.mem_parityExtension).mp hv_mem
  have hcomp_ne : v ∘ some ≠ 0 := fun h0 ↦
    hv0 (by rw [← TauCeti.parityExtend_comp_some hv_sum, h0, map_zero])
  have hge_d : d ≤ hammingNorm v :=
    le_trans hd (le_trans (Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hv_comp
      hcomp_ne) (hammingNorm_comp_some_le v))
  have heven : Even (hammingNorm v) :=
    (TauCeti.BinaryCode.isEven_iff.mp (TauCeti.BinaryCode.isEven_parityExtension C₀)) v hv_mem
  have hne_d : hammingNorm v ≠ d := fun heq ↦ (Nat.not_odd_iff_even.mpr (heq ▸ heven)) hd_odd
  omega

private lemma le_hammingMinDist_base_of_bch {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    [NeZero n] {α : K} (hα : IsPrimitiveRoot α n) {S : Finset (ZMod n)}
    (hS : ∀ s ∈ S, (2 : ZMod n) * s ∈ S) (hSne : S.Nonempty) {b δ : ℕ} (hδ : 2 ≤ δ)
    (havoid : ∀ j ∈ Finset.range (δ - 1), -((b + j : ℕ) : ZMod n) ∉ S) :
    δ ≤ Set.hammingMinDist
      (InformationTheory.Coding.cyclicCodeOfExponentSet (ZMod 2) α S : Set (Fin n → ZMod 2)) := by
  have hS2 : ∀ s ∈ S, (Fintype.card (ZMod 2) : ZMod n) * s ∈ S := by simpa [ZMod.card] using hS
  obtain ⟨g, _, _, hg_exp, hg_code⟩ :=
    InformationTheory.Coding.exists_genPoly_of_cyclotomicCoset_closed (F := ZMod 2) hα hS2
  have hne : TauCeti.cyclicCodeOfGenPoly (R := ZMod 2) n g ≠ ⊥ := by
    intro hbot
    have hfr := InformationTheory.Coding.finrank_cyclicCodeOfExponentSet (F := ZMod 2) hα hS2
    rw [hg_code, hbot, finrank_bot] at hfr
    have hpos : 0 < #S := Finset.card_pos.mpr hSne
    omega
  have hroots : ∀ j ∈ Finset.range (δ - 1), Polynomial.aeval (α ^ (b + j)) g = 0 := by
    intro j hj
    let k : ZMod n := -((b + j : ℕ) : ZMod n)
    have hk_not : k ∉ InformationTheory.Coding.exponentSet n α g := hg_exp ▸ havoid j hj
    have hpow_inv : (α ^ k.val)⁻¹ = α ^ (b + j) := by
      have hdvd : n ∣ k.val + (b + j) := by
        rw [← ZMod.natCast_eq_zero_iff]; push_cast; simp [k]
      rcases hdvd with ⟨q, hq⟩
      exact inv_eq_of_mul_eq_one_right (by rw [← pow_add, hq, pow_mul, hα.pow_eq_one, one_pow])
    have h0 := (InformationTheory.Coding.mem_exponentSet_iff (n := n) (α := α) (g := g)
      (j := k)).not.mp hk_not
    push Not at h0
    rwa [hpow_inv] at h0
  rw [hg_code]
  exact TauCeti.le_hammingMinDist_cyclicCodeOfGenPoly_of_aeval_pow_eq_zero hα hδ hne hroots

/-- BCH lower bound for an extended binary cyclic code `extendedCode α S` whose exponent set `S`
avoids `δ - 1` consecutive negated exponents `-b, ..., -(b + δ - 2)`. -/
theorem le_hammingMinDist_extendedCode_of_bch {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    [NeZero n] {α : K} (hα : IsPrimitiveRoot α n) {S : Finset (ZMod n)}
    (hS : ∀ s ∈ S, (2 : ZMod n) * s ∈ S) (hSne : S.Nonempty) {b δ : ℕ} (hδ : 2 ≤ δ)
    (havoid : ∀ j ∈ Finset.range (δ - 1), -((b + j : ℕ) : ZMod n) ∉ S) :
    δ ≤ Set.hammingMinDist (extendedCode α S : Set (Option (Fin n) → ZMod 2)) := by
  rw [extendedCode_def]
  exact le_trans (le_hammingMinDist_base_of_bch hα hS hSne hδ havoid)
    (le_hammingMinDist_parityExtension _)

/-- Extended-code BCH `+ 1` bound for odd `δ`: when `δ` is odd, the even-weight parity bit raises
the BCH bound on `extendedCode α S` to `δ + 1`. -/
theorem add_one_le_hammingMinDist_extendedCode_of_bch_of_odd {K : Type*} [Field K]
    [Algebra (ZMod 2) K] {n : ℕ} [NeZero n] {α : K} (hα : IsPrimitiveRoot α n)
    {S : Finset (ZMod n)} (hS : ∀ s ∈ S, (2 : ZMod n) * s ∈ S) (hSne : S.Nonempty) {b δ : ℕ}
    (hδ : 2 ≤ δ) (hd_odd : Odd δ)
    (havoid : ∀ j ∈ Finset.range (δ - 1), -((b + j : ℕ) : ZMod n) ∉ S) :
    δ + 1 ≤ Set.hammingMinDist (extendedCode α S : Set (Option (Fin n) → ZMod 2)) := by
  rw [extendedCode_def]
  exact odd_hammingMinDist_parityExtension hd_odd
    (le_hammingMinDist_base_of_bch hα hS hSne hδ havoid)

private lemma nonempty_of_cyclicDerivativeDescendant_eq_extendedCode {K : Type*} [Field K]
    [Fintype K] [Algebra (ZMod 2) K] {n : ℕ} [NeZero n] {hcard : Fintype.card K = n + 1}
    {α : K} {hα : IsPrimitiveRoot α n} {C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))}
    (hC : IsExtendedCyclicCode C) {β₀ β : K} (hβ₀ : β₀ ≠ 0)
    (hne : minimalDerivativeDescendant hcard hα C β ≠ ⊥) {S : Finset (ZMod n)}
    (hS : ∀ s ∈ S, (2 : ZMod n) * s ∈ S)
    (hEq : cyclicDerivativeDescendant hcard hα C β₀ = extendedCode α S) : S.Nonempty := by
  have hβ : β ≠ 0 := ne_zero_of_minimalDerivativeDescendant_ne_bot hne
  by_contra h_empty
  rw [Finset.not_nonempty_iff_eq_empty] at h_empty
  have hext_bot : extendedCode α S = ⊥ := Submodule.finrank_eq_zero.mp (by
    rw [finrank_extendedCode hα hS, h_empty, Finset.card_empty])
  apply hne
  rw [eq_bot_iff, ← hext_bot, ← hEq,
    cyclicDerivativeDescendant_eq_iSup_minimalDerivativeDescendant hcard hα hC hβ₀]
  exact le_iSup (fun γ : { γ : K // γ ≠ 0 } ↦ minimalDerivativeDescendant hcard hα C γ.1) ⟨β, hβ⟩

/-- BCH lower bound on the minimum Hamming distance of any nontrivial minimal derivative
descendant via Proposition 7 (Section 5.1). -/
theorem le_hammingMinDist_minimalDerivativeDescendant_of_bch {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod 2) K] {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1) {α : K}
    (hα : IsPrimitiveRoot α n) {C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))}
    (hC : IsExtendedCyclicCode C) {β₀ β : K} (hβ₀ : β₀ ≠ 0)
    (hne : minimalDerivativeDescendant hcard hα C β ≠ ⊥) {S : Finset (ZMod n)}
    (hS : ∀ s ∈ S, (2 : ZMod n) * s ∈ S)
    (hEq : cyclicDerivativeDescendant hcard hα C β₀ = extendedCode α S)
    {b δ : ℕ} (hδ : 2 ≤ δ)
    (havoid : ∀ j ∈ Finset.range (δ - 1), -((b + j : ℕ) : ZMod n) ∉ S) :
    δ ≤ Set.hammingMinDist
      (minimalDerivativeDescendant hcard hα C β : Set (Option (Fin n) → ZMod 2)) := by
  have hSne := nonempty_of_cyclicDerivativeDescendant_eq_extendedCode hC hβ₀ hne hS hEq
  have h1 := le_hammingMinDist_extendedCode_of_bch hα hS hSne hδ havoid
  rw [← hEq] at h1
  exact le_trans h1
    (hammingMinDist_cyclicDerivativeDescendant_le_minimalDerivativeDescendant hcard hα hC hβ₀ hne)

/-- Odd-`δ` BCH `+ 1` lower bound on the minimum Hamming distance of any nontrivial minimal
derivative descendant via Proposition 7. -/
theorem add_one_le_hammingMinDist_minimalDerivativeDescendant_of_bch_of_odd {K : Type*} [Field K]
    [Fintype K] [Algebra (ZMod 2) K] {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1) {α : K}
    (hα : IsPrimitiveRoot α n) {C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))}
    (hC : IsExtendedCyclicCode C) {β₀ β : K} (hβ₀ : β₀ ≠ 0)
    (hne : minimalDerivativeDescendant hcard hα C β ≠ ⊥) {S : Finset (ZMod n)}
    (hS : ∀ s ∈ S, (2 : ZMod n) * s ∈ S)
    (hEq : cyclicDerivativeDescendant hcard hα C β₀ = extendedCode α S)
    {b δ : ℕ} (hδ : 2 ≤ δ) (hd_odd : Odd δ)
    (havoid : ∀ j ∈ Finset.range (δ - 1), -((b + j : ℕ) : ZMod n) ∉ S) :
    δ + 1 ≤ Set.hammingMinDist
      (minimalDerivativeDescendant hcard hα C β : Set (Option (Fin n) → ZMod 2)) := by
  have hSne := nonempty_of_cyclicDerivativeDescendant_eq_extendedCode hC hβ₀ hne hS hEq
  have h1 := add_one_le_hammingMinDist_extendedCode_of_bch_of_odd hα hS hSne hδ hd_odd havoid
  rw [← hEq] at h1
  exact le_trans h1
    (hammingMinDist_cyclicDerivativeDescendant_le_minimalDerivativeDescendant hcard hα hC hβ₀ hne)

end CyclicDescendantSumAndBCH

/-! ### 4. Remark 4 and half-space projection -/

section HalfSpaceProjection

private lemma add_add_self_eq_self {K : Type*} [Field K] [Algebra (ZMod 2) K] (z β : K) :
    z + β + β = z := by
  have h2 : (2 : K) = 0 := by
    rw [← Nat.cast_two, ← map_natCast (algebraMap (ZMod 2) K) 2]
    have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [h2z, map_zero]
  calc
    z + β + β = z + (2 : K) * β := by ring
    _ = z := by rw [h2, zero_mul, add_zero]

/-- Remark 4 (`remark4`): translating by `β` leaves every directional derivative `Δ_β v`
invariant over `GF(2^m)`. -/
theorem directionalDeriv_add_self {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K] {n : ℕ}
    [NeZero n] (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n) (β : K)
    (v : Option (Fin n) → ZMod 2) (x : Option (Fin n)) :
    directionalDeriv hcard hα β v ((coordEquiv hcard hα).symm (coordEquiv hcard hα x + β)) =
      directionalDeriv hcard hα β v x := by
  rw [directionalDeriv_apply, directionalDeriv_apply, Equiv.apply_symm_apply,
    add_add_self_eq_self, Equiv.symm_apply_apply]
  exact (by decide : ∀ a b : ZMod 2, a - b = b - a) _ _

/-- Every codeword `w ∈ D_β(C)` is invariant under translation by `β` on coordinates indexed by
`coordEquiv`. -/
theorem apply_add_self_of_mem_minimalDerivativeDescendant {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod 2) K] {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1) {α : K}
    (hα : IsPrimitiveRoot α n) {C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))} {β : K}
    {w : Option (Fin n) → ZMod 2} (hw : w ∈ minimalDerivativeDescendant hcard hα C β)
    (x : Option (Fin n)) :
    w ((coordEquiv hcard hα).symm (coordEquiv hcard hα x + β)) = w x := by
  rcases (mem_minimalDerivativeDescendant_iff hcard hα).mp hw with ⟨v, _, rfl⟩
  exact directionalDeriv_add_self hcard hα β v x

/-- Field-indexed form of Remark 4: for any `w ∈ D_β(C)` and `z : K`,
`w (coordEquiv⁻¹ (z + β)) = w (coordEquiv⁻¹ z)`. -/
theorem coordEquiv_add_self_of_mem_minimalDerivativeDescendant {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod 2) K] {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1) {α : K}
    (hα : IsPrimitiveRoot α n) {C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))} {β : K}
    {w : Option (Fin n) → ZMod 2} (hw : w ∈ minimalDerivativeDescendant hcard hα C β) (z : K) :
    w ((coordEquiv hcard hα).symm (z + β)) = w ((coordEquiv hcard hα).symm z) := by
  simpa using apply_add_self_of_mem_minimalDerivativeDescendant hcard hα hw
    ((coordEquiv hcard hα).symm z)

/-- Half-space restriction map projecting an extended codeword onto coordinates in `T ⊆ K`. -/
noncomputable def halfSpaceRestrict {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n) (T : Set K) :
    (Option (Fin n) → ZMod 2) →ₗ[ZMod 2] (T → ZMod 2) where
  toFun w t := w ((coordEquiv hcard hα).symm t.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem halfSpaceRestrict_def {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n) (T : Set K)
    (w : Option (Fin n) → ZMod 2) :
    halfSpaceRestrict hcard hα T w = fun t ↦ w ((coordEquiv hcard hα).symm t.1) := (rfl)

@[simp]
theorem halfSpaceRestrict_apply {K : Type*} [Field K] [Fintype K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n) (T : Set K)
    (w : Option (Fin n) → ZMod 2) (t : T) :
    halfSpaceRestrict hcard hα T w t = w ((coordEquiv hcard hα).symm t.1) := (rfl)

/-- When `T ∪ (β + T) = K`, the kernel of `halfSpaceRestrict hcard hα T` is disjoint from
`D_β(C)`. -/
theorem disjoint_ker_halfSpaceRestrict_minimalDerivativeDescendant {K : Type*} [Field K]
    [Fintype K] [Algebra (ZMod 2) K] {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1)
    {α : K} (hα : IsPrimitiveRoot α n) (C : TauCeti.LinearCode (ZMod 2) (Option (Fin n)))
    {β : K} {T : Set K} (hcov : ∀ z : K, z ∈ T ∨ z + β ∈ T) :
    Disjoint (minimalDerivativeDescendant hcard hα C β)
      (LinearMap.ker (halfSpaceRestrict hcard hα T)) := by
  rw [Submodule.disjoint_def]
  intro w hw hker
  rw [LinearMap.mem_ker] at hker
  ext x
  rcases hcov (coordEquiv hcard hα x) with hz | hzβ
  · simpa [halfSpaceRestrict_apply] using congrFun hker ⟨coordEquiv hcard hα x, hz⟩
  · have hval := congrFun hker ⟨coordEquiv hcard hα x + β, hzβ⟩
    rwa [halfSpaceRestrict_apply,
      apply_add_self_of_mem_minimalDerivativeDescendant hcard hα hw x] at hval

/-- Half-space projection `halfSpaceRestrict hcard hα T` is injective on `D_β(C)` whenever
`T ∪ (β + T) = K` (Remark 4). -/
theorem halfSpaceRestrict_injOn_minimalDerivativeDescendant {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod 2) K] {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1) {α : K}
    (hα : IsPrimitiveRoot α n) (C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))) {β : K}
    {T : Set K} (hcov : ∀ z : K, z ∈ T ∨ z + β ∈ T) :
    Set.InjOn (halfSpaceRestrict hcard hα T)
      (minimalDerivativeDescendant hcard hα C β : Set (Option (Fin n) → ZMod 2)) := by
  have hdisj := disjoint_ker_halfSpaceRestrict_minimalDerivativeDescendant hcard hα C hcov
  intro w₁ hw₁ w₂ hw₂ hEq
  have hker : w₁ - w₂ ∈ LinearMap.ker (halfSpaceRestrict hcard hα T) := by
    rw [LinearMap.mem_ker, map_sub, hEq, sub_self]
  exact sub_eq_zero.mp ((Submodule.disjoint_def.mp hdisj) (w₁ - w₂)
    (Submodule.sub_mem _ hw₁ hw₂) hker)

/-- The projected minimal derivative descendant has the exact same `ZMod 2`-dimension `k_{D_1}` as
`D_β(C)` (Remark 4 and Section 5.3). -/
theorem finrank_map_halfSpaceRestrict_minimalDerivativeDescendant {K : Type*} [Field K]
    [Fintype K] [Algebra (ZMod 2) K] {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1)
    {α : K} (hα : IsPrimitiveRoot α n) (C : TauCeti.LinearCode (ZMod 2) (Option (Fin n)))
    {β : K} {T : Set K} (hcov : ∀ z : K, z ∈ T ∨ z + β ∈ T) :
    Module.finrank (ZMod 2)
        ((minimalDerivativeDescendant hcard hα C β).map (halfSpaceRestrict hcard hα T)) =
      Module.finrank (ZMod 2) (minimalDerivativeDescendant hcard hα C β) := by
  let D := minimalDerivativeDescendant hcard hα C β
  let f := halfSpaceRestrict hcard hα T
  have hinj := halfSpaceRestrict_injOn_minimalDerivativeDescendant hcard hα C hcov
  let e : D ≃ₗ[ZMod 2] D.map f :=
    LinearEquiv.ofBijective ((f.domRestrict D).codRestrict (D.map f)
      fun x ↦ Submodule.mem_map_of_mem x.2)
      ⟨fun x y hxy ↦ Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val hxy)),
        fun y ↦ by
          rcases Submodule.mem_map.mp y.2 with ⟨x, hx, hfx⟩
          exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩⟩
  exact e.finrank_eq.symm

/-- A disjoint cover `T ⊔ (β + T) = K` forces `β ≠ 0`. -/
theorem ne_zero_of_halfSpaceCover {K : Type*} [Field K] {β : K} {T : Set K}
    (hcov : ∀ z : K, z ∈ T ∨ z + β ∈ T) (hdisj : ∀ z ∈ T, z + β ∉ T) : β ≠ 0 := by
  rintro rfl
  rcases hcov 0 with h0 | h0
  · exact hdisj 0 h0 (by simpa using h0)
  · rw [add_zero] at h0; exact hdisj 0 h0 (by simpa using h0)

private noncomputable def equivSumHalfSpace {K : Type*} [Field K] [Algebra (ZMod 2) K] {β : K}
    {T : Set K} (hcov : ∀ z : K, z ∈ T ∨ z + β ∈ T) (hdisj : ∀ z ∈ T, z + β ∉ T) :
    T ⊕ T ≃ K :=
  Equiv.ofBijective (Sum.elim (fun t : T ↦ t.1) (fun t : T ↦ t.1 + β))
    ⟨by
      rintro (t₁ | t₁) (t₂ | t₂) hEq
      · exact congrArg Sum.inl (Subtype.ext hEq)
      · dsimp at hEq; exact absurd (hEq ▸ t₁.2) (hdisj t₂.1 t₂.2)
      · dsimp at hEq; exact absurd (hEq.symm ▸ t₂.2) (hdisj t₁.1 t₁.2)
      · exact congrArg Sum.inr (Subtype.ext (add_right_cancel hEq)),
    fun z ↦ (hcov z).elim (fun hz ↦ ⟨Sum.inl ⟨z, hz⟩, rfl⟩)
      (fun hzβ ↦ ⟨Sum.inr ⟨z + β, hzβ⟩, add_add_self_eq_self z β⟩)⟩

private lemma equivSumHalfSpace_inl {K : Type*} [Field K] [Algebra (ZMod 2) K] {β : K} {T : Set K}
    (hcov : ∀ z : K, z ∈ T ∨ z + β ∈ T) (hdisj : ∀ z ∈ T, z + β ∉ T) (t : T) :
    equivSumHalfSpace hcov hdisj (Sum.inl t) = t.1 := (rfl)

private lemma equivSumHalfSpace_inr {K : Type*} [Field K] [Algebra (ZMod 2) K] {β : K} {T : Set K}
    (hcov : ∀ z : K, z ∈ T ∨ z + β ∈ T) (hdisj : ∀ z ∈ T, z + β ∉ T) (t : T) :
    equivSumHalfSpace hcov hdisj (Sum.inr t) = t.1 + β := (rfl)

/-- Any disjoint half-space cover `T ⊔ (β + T) = K` partitions `K` into two halves of size
`(n + 1) / 2`. -/
theorem two_mul_card_eq_of_halfSpaceCover {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    {n : ℕ} (hcard : Fintype.card K = n + 1) {β : K} {T : Set K} [Fintype T]
    (hcov : ∀ z : K, z ∈ T ∨ z + β ∈ T) (hdisj : ∀ z ∈ T, z + β ∉ T) :
    2 * Fintype.card T = n + 1 := by
  have hc := Fintype.card_congr (equivSumHalfSpace hcov hdisj)
  rwa [Fintype.card_sum, ← two_mul, hcard] at hc

/-- Existence of a disjoint half-space cover `T ⊔ (β + T) = K` for every nonzero `β : K`. -/
theorem exists_halfSpaceCover {K : Type*} [Field K] [Algebra (ZMod 2) K] {β : K} (hβ : β ≠ 0) :
    ∃ T : Set K, (∀ z : K, z ∈ T ∨ z + β ∈ T) ∧ (∀ z ∈ T, z + β ∉ T) := by
  obtain ⟨φ, hφ, _⟩ := Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule (ZMod 2) K))
    (by simpa using hβ)
  have hφ1 : φ β = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) (φ β) hφ
  refine ⟨{ z : K | φ z = 0 }, fun z ↦ ?_, fun z hz hmem ↦ ?_⟩
  · rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, map_add, hφ1]
    exact (by decide : ∀ x : ZMod 2, x = 0 ∨ x + 1 = 0) (φ z)
  · rw [Set.mem_ofPred_eq] at hz hmem
    rw [map_add, hz, hφ1, zero_add] at hmem
    exact one_ne_zero hmem

/-- Every codeword `w ∈ D_β(C)` has Hamming weight equal to twice the Hamming weight of its
half-space projection `halfSpaceRestrict hcard hα T w`. -/
theorem hammingNorm_eq_two_mul_halfSpaceRestrict {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod 2) K] {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1) {α : K}
    (hα : IsPrimitiveRoot α n) {C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))} {β : K}
    {T : Set K} [Fintype T] (hcov : ∀ z : K, z ∈ T ∨ z + β ∈ T)
    (hdisj : ∀ z ∈ T, z + β ∉ T) {w : Option (Fin n) → ZMod 2}
    (hw : w ∈ minimalDerivativeDescendant hcard hα C β) :
    hammingNorm w = 2 * hammingNorm (halfSpaceRestrict hcard hα T w) := by
  let e : T ⊕ T ≃ Option (Fin n) :=
    (equivSumHalfSpace hcov hdisj).trans (coordEquiv hcard hα).symm
  have hw_comp : w ∘ e =
      Sum.elim (halfSpaceRestrict hcard hα T w) (halfSpaceRestrict hcard hα T w) := by
    ext (t | t)
    · dsimp [e]; rw [equivSumHalfSpace_inl, halfSpaceRestrict_apply]
    · dsimp [e]; rw [equivSumHalfSpace_inr,
        coordEquiv_add_self_of_mem_minimalDerivativeDescendant hcard hα hw,
        halfSpaceRestrict_apply]
  rw [← Equiv.hammingNorm_comp e w, hw_comp, TauCeti.hammingNorm_sumElim, ← two_mul]

/-- Half-space projection halves the minimum Hamming distance of `D_β(C)` (Remark 4 and
Section 5.3). -/
theorem hammingMinDist_minimalDerivativeDescendant_eq_two_mul_halfSpaceRestrict {K : Type*}
    [Field K] [Fintype K] [Algebra (ZMod 2) K] {n : ℕ} [NeZero n]
    (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (C : TauCeti.LinearCode (ZMod 2) (Option (Fin n))) {β : K} {T : Set K} [Fintype T]
    (hcov : ∀ z : K, z ∈ T ∨ z + β ∈ T) (hdisj : ∀ z ∈ T, z + β ∉ T) :
    Set.hammingMinDist
        (minimalDerivativeDescendant hcard hα C β : Set (Option (Fin n) → ZMod 2)) =
      2 * Set.hammingMinDist
        ((minimalDerivativeDescendant hcard hα C β).map (halfSpaceRestrict hcard hα T) :
          Set (T → ZMod 2)) := by
  let D := minimalDerivativeDescendant hcard hα C β
  let D_T := D.map (halfSpaceRestrict hcard hα T)
  by_cases hbot : D = ⊥
  · rw [hammingMinDist_eq_zero_of_eq_bot D hbot,
      hammingMinDist_eq_zero_of_eq_bot D_T (by simp [D_T, hbot])]
  · have hinj := halfSpaceRestrict_injOn_minimalDerivativeDescendant hcard hα C hcov
    have hbot_T : D_T ≠ ⊥ := fun h0 ↦ hbot ((Submodule.eq_bot_iff D).mpr fun w hw ↦
      hinj hw (Submodule.zero_mem D) (by
        have hw_T : halfSpaceRestrict hcard hα T w ∈ D_T := Submodule.mem_map_of_mem hw
        rw [h0, Submodule.mem_bot] at hw_T; simpa using hw_T))
    refine le_antisymm ?_ ?_
    · obtain ⟨y, hy, hy0, hy_dist⟩ :=
        Set.exists_hammingNorm_eq_hammingMinDist (toAddSubgroup_ne_bot hbot_T)
      have hy_mem : y ∈ D_T := by simpa using hy
      rcases Submodule.mem_map.mp hy_mem with ⟨w, hw, rfl⟩
      have hmin := Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem D) hw
        fun h0 ↦ hy0 (by rw [h0, map_zero])
      rw [hammingNorm_eq_two_mul_halfSpaceRestrict hcard hα hcov hdisj hw, hy_dist] at hmin
      simpa only [Submodule.coe_toAddSubgroup] using hmin
    · obtain ⟨w, hw, hw0, hw_dist⟩ :=
        Set.exists_hammingNorm_eq_hammingMinDist (toAddSubgroup_ne_bot hbot)
      have hw_mem : w ∈ D := by simpa using hw
      have hmin := Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem D_T)
        (Submodule.mem_map_of_mem hw_mem)
        fun h0 ↦ hw0 (hinj hw_mem (Submodule.zero_mem D) (by simpa using h0))
      have h2 := Nat.mul_le_mul_left 2 hmin
      rw [← hammingNorm_eq_two_mul_halfSpaceRestrict hcard hα hcov hdisj hw_mem, hw_dist] at h2
      simpa only [Submodule.coe_toAddSubgroup] using h2

end HalfSpaceProjection

end Papers.arxiv_2209_09051
