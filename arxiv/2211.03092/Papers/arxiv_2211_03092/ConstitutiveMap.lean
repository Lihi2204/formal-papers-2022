module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakov Itin, "Hilbert's energy-momentum
   tensor extended", arXiv:2211.03092 (v1), https://arxiv.org/abs/2211.03092. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03092.CoframeBasis

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Prescribed-Volume Expansions, Constitutive Maps, and Hodge-Type Operators

This module formalizes Eq. (15) (`main.tex` lines 168–171) and Section 2.2
("Constitutive map", `main.tex` lines 197–243) of Yakov Itin, *Hilbert's energy-momentum tensor
extended* (`arXiv:2211.03092v1`):

1. **Prescribed-volume contraction expansion**: for any nowhere-vanishing
   twisted top-form `vol` and `k + m = n`, every twisted `k`-form `η` expands in iterated frame
   contractions `e_{idx 0} ⌋ ⋯ ⌋ e_{idx (m - 1)} ⌋ vol` with untwisted smooth tensor components
   `SmoothCoframe.volumeDualComponent`.
2. **Constitutive maps (Definition 1)**: `C^∞(M, ℝ)`-linear
   operators between differential-form modules of fixed degrees (`ConstitutiveMap`,
   `UntwistedConstitutiveMap`, `TwistedConstitutiveMap`).
3. **Hodge-type maps (Definition 2)**: dual-degree (`p + q = n`) untwisted-to-
   twisted constitutive maps satisfying integral self-adjointness `∫_M F ∧ ⋄E = ∫_M E ∧ ⋄F`,
   together with the fundamental-lemma bridge theorem `HodgeTypeMap.wedge_selfAdjoint` proving
   equivalence with pointwise symmetry `F ∧ ⋄E = E ∧ ⋄F` on Hausdorff manifolds.
4. **Coframe Hodge dual (`coframeHodgeDual`, `main.tex` lines 215–229)**: explicit construction of
   `* : Ω^p(M) → Ω^q_tw(M)` from a coframe, symmetric inverse fiber metric `η^{αβ}`, and volume
   element `vol`, satisfying `*1 = vol`, `*ϑ^α = ∑_μ η^{αμ} (e_μ ⌋ vol)`,
   `*(ϑ^α ∧ ϑ^β) = ∑_{μ,ν} η^{αμ} η^{βν} (e_ν ⌋ e_μ ⌋ vol)`, `ϑ^α ∧ *ϑ^β = η^{αβ} vol`,
   `vol = (1 / n) ∑_{α,β} η_{αβ} ϑ^α ∧ *ϑ^β`, and forming a `HodgeTypeMap`.

## Main declarations

- `Papers.arxiv_2211_03092.SmoothCoframe.iteratedInterior`,
  `Papers.arxiv_2211_03092.SmoothCoframe.volumeDualComponent`,
  `Papers.arxiv_2211_03092.SmoothCoframe.volumeContractionExpansion`
- `Papers.arxiv_2211_03092.ConstitutiveMap`,
  `Papers.arxiv_2211_03092.UntwistedConstitutiveMap`,
  `Papers.arxiv_2211_03092.TwistedConstitutiveMap`
- `Papers.arxiv_2211_03092.HodgeTypeMap`,
  `Papers.arxiv_2211_03092.HodgeTypeMap.wedge_selfAdjoint`,
  `Papers.arxiv_2211_03092.HodgeTypeMap.ofWedgeSelfAdjoint`
- `Papers.arxiv_2211_03092.SmoothCoframe.coframeHodgeDual`,
  `Papers.arxiv_2211_03092.SmoothCoframe.coframeHodgeTypeMap`,
  `Papers.arxiv_2211_03092.SmoothCoframe.coframe_wedge_coframeHodgeDual`,
  `Papers.arxiv_2211_03092.SmoothCoframe.vol_eq_sum_coframe_wedge_coframeHodgeDual`

## Source correspondence

- `main.tex` (`arXiv:2211.03092v1`):
  - Eq. (15) (lines 168–171): `SmoothCoframe.volumeContractionExpansion`.
  - Definition 1, Eq. (21) (lines 203–213): `ConstitutiveMap`,
    `constitutiveMap_add`, `constitutiveMap_smul_fun`.
  - Coframe Hodge dual identities (lines 215–229): `SmoothCoframe.coframeHodgeDual`,
    `SmoothCoframe.coframeHodgeDual_one`, `SmoothCoframe.coframeHodgeDual_coframe`,
    `SmoothCoframe.coframeHodgeDual_wedge_coframe`,
    `SmoothCoframe.coframe_wedge_coframeHodgeDual`,
    `SmoothCoframe.vol_eq_sum_coframe_wedge_coframeHodgeDual`.
  - Definition 2, Eq. (27) (lines 232–242): `HodgeTypeMap`,
    `HodgeTypeMap.wedge_selfAdjoint`, `SmoothCoframe.coframeHodgeTypeMap`.

## Formalization Notes

In Eq. (15) (`main.tex` line 169), a twisted `k`-form is printed with `k` rather
than `m = n - k` interior contractions of `vol` (matching `k = m` for `2`-forms in `4` dimensions,
while Sections 2.2 and 3.2 use `m = n - k` contractions).
-/

public section

noncomputable section

open Bundle Function Manifold Set TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2211_03092

namespace SmoothCoframe

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- Reversed basis `m`-form `ϑ^{μ (m - 1)} ∧ ⋯ ∧ ϑ^{μ 0}` defined via right-wedging. -/
def revBasisForm (C : SmoothCoframe I M n) : ∀ {m : ℕ}, (Fin m → Fin n) → SmoothForm I M ℝ m
  | 0, _ => SmoothForm.ofFunction 1
  | _ + 1, μ => SmoothForm.wedge (C.revBasisForm (μ ∘ Fin.succ)) (C.coframe (μ 0))

@[simp]
theorem revBasisForm_zero (C : SmoothCoframe I M n) (μ : Fin 0 → Fin n) :
    C.revBasisForm μ = SmoothForm.ofFunction 1 := by rfl

@[simp]
theorem revBasisForm_succ (C : SmoothCoframe I M n) {m : ℕ} (μ : Fin (m + 1) → Fin n) :
    C.revBasisForm μ = SmoothForm.wedge (C.revBasisForm (μ ∘ Fin.succ)) (C.coframe (μ 0)) := by rfl

/-- Right-wedging `C.basisForm γ` with `C.coframe a` appends `a` via `Fin.snoc`. -/
theorem basisForm_snoc (C : SmoothCoframe I M n) :
    ∀ {k : ℕ} (γ : Fin k → Fin n) (a : Fin n),
      SmoothForm.wedge (C.basisForm γ) (C.coframe a) = C.basisForm (Fin.snoc γ a)
  | 0, γ, a => by
    rw [basisForm_zero, basisForm_succ, basisForm_zero, wedge_ofFunction_right, one_smul]
    have h1 : SmoothForm.wedge (SmoothForm.ofFunction 1) (C.coframe a) = C.coframe a := by
      have hw := wedge_ofFunction_left (I := I) (M := M) (1 : C^∞⟮I, M; ℝ⟯) (C.coframe a)
      rw [one_smul, castUntwisted_rfl] at hw
      exact hw
    rw [h1, castUntwisted_rfl]
    congr 1
  | m + 1, γ, a => by
    have hsnoc0 : Fin.snoc (α := fun _ ↦ Fin n) γ a 0 = γ 0 := by simp [Fin.snoc]
    have hsnocs : Fin.snoc (α := fun _ ↦ Fin n) γ a ∘ Fin.succ = Fin.snoc (γ ∘ Fin.succ) a := by
      funext j
      rcases j with ⟨j, hj⟩
      simp only [Function.comp_apply, Fin.succ_mk, Fin.snoc, cast_eq]
      split_ifs with h1 h2
      · rfl
      · omega
      · omega
      · rfl
    rw [basisForm_succ, basisForm_succ (C := C) (Fin.snoc γ a), hsnoc0, hsnocs,
      ← C.basisForm_snoc (γ ∘ Fin.succ) a]
    rw [wedge_castUntwisted_left, wedge_assoc_castUntwisted, castUntwisted_castUntwisted]

/-- `C.revBasisForm μ` agrees with `C.basisForm (μ ∘ Fin.rev)`. -/
theorem revBasisForm_eq_basisForm_rev (C : SmoothCoframe I M n) :
    ∀ {m : ℕ} (μ : Fin m → Fin n), C.revBasisForm μ = C.basisForm (μ ∘ Fin.rev) := by
  intro m
  induction m with
  | zero =>
    intro μ
    rw [revBasisForm_zero, basisForm_zero]
  | succ m ih =>
    intro μ
    rw [revBasisForm_succ, ih (μ ∘ Fin.succ), C.basisForm_snoc]
    congr 1; funext j
    rcases j with ⟨j, hj⟩
    by_cases hjm : j < m
    · simp only [Fin.snoc, hjm, ↓reduceDIte, Function.comp_apply, Fin.rev, cast_eq]
      apply congrArg μ
      ext; simp; omega
    · have hjeq : j = m := by omega
      subst hjeq
      simp [Fin.snoc, Fin.rev]

private def finRevPerm (k : ℕ) : Equiv.Perm (Fin k) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

/-- Permuting the indices of `C.revBasisForm` multiplies by `Equiv.Perm.sign σ`. -/
theorem revBasisForm_perm (C : SmoothCoframe I M n) {m : ℕ} (μ : Fin m → Fin n)
    (σ : Equiv.Perm (Fin m)) :
    C.revBasisForm (μ ∘ σ) = (Equiv.Perm.sign σ : ℤ) • C.revBasisForm μ := by
  refine C.ext_untwisted_of_frame fun x ν ↦ ?_
  rw [C.revBasisForm_eq_basisForm_rev, C.revBasisForm_eq_basisForm_rev, C.basisForm_apply_frame]
  have hsmul :
      ((Equiv.Perm.sign σ : ℤ) • C.basisForm (μ ∘ Fin.rev)).1 x (fun j ↦ C.frame (ν j) x) =
        (Equiv.Perm.sign σ : ℤ) *
          (C.basisForm (μ ∘ Fin.rev)).1 x (fun j ↦ C.frame (ν j) x) := by
    rw [← Int.cast_smul_eq_zsmul ℝ, SmoothForm.smul_toRoughForm, Pi.smul_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [hsmul, C.basisForm_apply_frame]
  let τ : Equiv.Perm (Fin m) := ((finRevPerm m).trans σ).trans (finRevPerm m)
  have hsign : Equiv.Perm.sign τ = Equiv.Perm.sign σ := by
    have hτ : τ = finRevPerm m * σ * finRevPerm m := rfl
    rw [hτ, map_mul, map_mul, mul_comm _ (Equiv.Perm.sign (finRevPerm m)), ← mul_assoc,
      ← map_mul]
    have hrev2 : finRevPerm m * finRevPerm m = 1 := Equiv.ext fun i ↦ Fin.rev_rev i
    rw [hrev2, map_one, one_mul]
  have hsub :
      (Matrix.of fun r s : Fin m ↦ if ((μ ∘ σ) ∘ Fin.rev) r = ν s then (1 : ℝ) else 0) =
        (Matrix.of fun r s : Fin m ↦ if (μ ∘ Fin.rev) r = ν s then (1 : ℝ) else 0).submatrix
          τ id := by
    ext r s
    simp [τ, finRevPerm]
  rw [hsub, Matrix.det_permute, hsign]

/-- Iterated outer contraction `e_{idx 0} ⌋ (e_{idx 1} ⌋ ⋯ (e_{idx (m - 1)} ⌋ η))` decreasing
degree from `k + m` to `k`. -/
def iteratedInterior (C : SmoothCoframe I M n) :
    ∀ {k m : ℕ}, TwistedForm I M ℝ (k + m) → (Fin m → Fin n) → TwistedForm I M ℝ k
  | _, 0, η, _ => η
  | k, m + 1, η, idx =>
    (C.iteratedInterior (k := k + 1) (m := m)
      (TwistedForm.cast (by omega) η) (idx ∘ Fin.succ)).interior (C.frame (idx 0))

@[simp]
theorem iteratedInterior_zero (C : SmoothCoframe I M n) {k : ℕ}
    (η : TwistedForm I M ℝ k) (idx : Fin 0 → Fin n) :
    C.iteratedInterior (m := 0) η idx = η := by
  exact Eq.refl (C.iteratedInterior (m := 0) η idx)

@[simp]
theorem iteratedInterior_succ (C : SmoothCoframe I M n) {k m : ℕ}
    (η : TwistedForm I M ℝ (k + (m + 1))) (idx : Fin (m + 1) → Fin n) :
    C.iteratedInterior (m := m + 1) η idx =
      (C.iteratedInterior (k := k + 1) (m := m)
        (TwistedForm.cast (by omega) η) (idx ∘ Fin.succ)).interior (C.frame (idx 0)) := by
  rfl

private theorem wedge_coframe_iteratedInterior_top (C : SmoothCoframe I M n) :
    ∀ {k m : ℕ} (hkm : k + (m + 1) = n) (vol : TwistedForm I M ℝ n)
      (β : Fin n) (idx : Fin (m + 1) → Fin n),
      wedgeInteriorTwisted (C.coframe β) (C.frame (idx 0))
          (C.iteratedInterior (k := k + 1) (m := m) (TwistedForm.cast (by omega) vol)
            (idx ∘ Fin.succ)) =
        ∑ j : Fin (m + 1),
          (-1 : ℝ) ^ (j : ℕ) •
            ((kroneckerFun (I := I) (M := M) (idx j) β) •
              C.iteratedInterior (k := k + 1) (m := m) (TwistedForm.cast (by omega) vol)
                (idx ∘ j.succAbove))
  | k, 0, hkm, vol, β, idx => by
    rw [Fin.sum_univ_one]
    simp only [iteratedInterior_zero, Fin.val_zero, pow_zero, one_smul]
    have hk : n = k + 1 := hkm.symm
    subst hk
    rw [TwistedForm.cast_rfl, C.coframe_wedge_interior_top_twisted (idx 0) β vol]
  | k, r + 1, hkm, vol, β, idx => by
    set subVol := C.iteratedInterior (k := k + 2) (m := r)
      (TwistedForm.cast (by omega) vol) ((idx ∘ Fin.succ) ∘ Fin.succ)
    have hprev := C.wedge_coframe_iteratedInterior_top (k := k + 1) (m := r) (by omega) vol β
      (idx ∘ Fin.succ)
    have hsub_eq :
        C.iteratedInterior (k := k + 1) (m := r + 1) (TwistedForm.cast (by omega) vol)
            (idx ∘ Fin.succ) =
          subVol.interior (C.frame ((idx ∘ Fin.succ) 0)) := by
      rw [iteratedInterior_succ, TwistedForm.cast_cast]
    have hid := C.interior_wedge_coframe_twisted (idx 0) β
      (subVol.interior (C.frame ((idx ∘ Fin.succ) 0)))
    have hrearr :
        wedgeInteriorTwisted (C.coframe β) (C.frame (idx 0))
            (subVol.interior (C.frame ((idx ∘ Fin.succ) 0))) =
          (kroneckerFun (I := I) (M := M) (idx 0) β) •
              subVol.interior (C.frame ((idx ∘ Fin.succ) 0)) -
            (TwistedForm.cast (Nat.add_comm 1 (k + 1))
              (TwistedForm.wedgeLeft (C.coframe β)
                (subVol.interior (C.frame ((idx ∘ Fin.succ) 0))))).interior (C.frame (idx 0)) := by
      rw [hid]; abel
    have hw_eq :
        (TwistedForm.cast (Nat.add_comm 1 (k + 1))
            (TwistedForm.wedgeLeft (C.coframe β)
              (subVol.interior (C.frame ((idx ∘ Fin.succ) 0))))).interior (C.frame (idx 0)) =
          (wedgeInteriorTwisted (C.coframe β) (C.frame ((idx ∘ Fin.succ) 0)) subVol).interior
            (C.frame (idx 0)) := by
      rw [wedgeInteriorTwisted_succ]
    rw [hsub_eq, hrearr, hw_eq, hprev]
    have hint_sum :
        (∑ j : Fin (r + 1),
            (-1 : ℝ) ^ (j : ℕ) •
              ((kroneckerFun (I := I) (M := M) ((idx ∘ Fin.succ) j) β) •
                C.iteratedInterior (k := k + 2) (m := r) (TwistedForm.cast (by omega) vol)
                  ((idx ∘ Fin.succ) ∘ j.succAbove))).interior (C.frame (idx 0)) =
          ∑ j : Fin (r + 1),
            (-1 : ℝ) ^ (j : ℕ) •
              ((kroneckerFun (I := I) (M := M) (idx j.succ) β) •
                (C.iteratedInterior (k := k + 2) (m := r) (TwistedForm.cast (by omega) vol)
                  ((idx ∘ Fin.succ) ∘ j.succAbove)).interior (C.frame (idx 0))) := by
      let intLin : TwistedForm I M ℝ (k + 2) →ₗ[ℝ] TwistedForm I M ℝ (k + 1) :=
        { toFun := fun ξ ↦ ξ.interior (C.frame (idx 0))
          map_add' := fun a b ↦ TwistedForm.interior_add a b _
          map_smul' := fun c a ↦ TwistedForm.interior_smul c a _ }
      change intLin _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [intLin, TwistedForm.interior_smul_contMDiffMap]
    rw [hint_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero, ← hsub_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hiter_j :
        (C.iteratedInterior (k := k + 2) (m := r) (TwistedForm.cast (by omega) vol)
            ((idx ∘ Fin.succ) ∘ j.succAbove)).interior (C.frame (idx 0)) =
          C.iteratedInterior (k := k + 1) (m := r + 1) (TwistedForm.cast (by omega) vol)
            (idx ∘ j.succ.succAbove) := by
      rw [iteratedInterior_succ, TwistedForm.cast_cast]
      have hidx0 : (idx ∘ j.succ.succAbove) 0 = idx 0 := by simp [Fin.succAbove]
      have hidxs : (idx ∘ j.succ.succAbove) ∘ Fin.succ = (idx ∘ Fin.succ) ∘ j.succAbove :=
        funext fun t ↦ congrArg idx (Fin.succ_succAbove_succ j t)
      rw [hidx0, hidxs]
    rw [hiter_j, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul]

/-- Determinant pairing `(ϑ^{μ (m - 1)} ∧ ⋯ ∧ ϑ^{μ 0}) ∧ (e_{idx 0} ⌋ ⋯ ⌋ e_{idx (m - 1)} ⌋ vol)
= det_{r, s}(δ^{μ r}_{idx s}) • vol`. -/
theorem wedge_revBasisForm_iteratedInterior (C : SmoothCoframe I M n) :
    ∀ {k m : ℕ} (hkm : k + m = n) (vol : TwistedForm I M ℝ n) (μ idx : Fin m → Fin n),
      TwistedForm.cast (show m + k = n by omega)
          (TwistedForm.wedgeLeft (C.revBasisForm μ)
            (C.iteratedInterior (TwistedForm.cast hkm.symm vol) idx)) =
        Matrix.det (Matrix.of fun r s : Fin m ↦ if μ r = idx s then (1 : ℝ) else 0) • vol
  | k, 0, hkm, vol, μ, idx => by
    subst hkm
    rw [revBasisForm_zero, iteratedInterior_zero, TwistedForm.cast_rfl, Matrix.det_fin_zero,
      one_smul]
    have hw := wedgeLeft_ofFunction (I := I) (M := M) (1 : C^∞⟮I, M; ℝ⟯) vol
    rwa [one_smul] at hw
  | k, m + 1, hkm, vol, μ, idx => by
    rw [revBasisForm_succ, TwistedForm.wedgeLeft_wedge, TwistedForm.cast_cast,
      iteratedInterior_succ, TwistedForm.cast_cast]
    have hw :
        TwistedForm.wedgeLeft (C.coframe (μ 0))
            ((C.iteratedInterior (k := k + 1) (m := m) (TwistedForm.cast (by omega) vol)
              (idx ∘ Fin.succ)).interior (C.frame (idx 0))) =
          TwistedForm.cast (Nat.add_comm k 1)
            (wedgeInteriorTwisted (C.coframe (μ 0)) (C.frame (idx 0))
              (C.iteratedInterior (k := k + 1) (m := m) (TwistedForm.cast (by omega) vol)
                (idx ∘ Fin.succ))) := by
      rw [wedgeInteriorTwisted_succ, TwistedForm.cast_cast, TwistedForm.cast_rfl]
    rw [hw, C.wedge_coframe_iteratedInterior_top hkm vol (μ 0) idx]
    simp only [map_sum]
    rw [Matrix.det_succ_row_zero, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [LinearMap.map_smul, LinearEquiv.map_smul,
      TwistedForm.wedgeLeft_smul_contMDiffMap_right, TwistedForm.cast_smul_contMDiffMap]
    have hcast_in :
        TwistedForm.cast (show m + (1 + k) = n by omega)
            (TwistedForm.wedgeLeft (C.revBasisForm (μ ∘ Fin.succ))
              (TwistedForm.cast (Nat.add_comm k 1)
                (C.iteratedInterior (k := k + 1) (m := m) (TwistedForm.cast (by omega) vol)
                  (idx ∘ j.succAbove)))) =
          TwistedForm.cast (show m + (k + 1) = n by omega)
            (TwistedForm.wedgeLeft (C.revBasisForm (μ ∘ Fin.succ))
              (C.iteratedInterior (k := k + 1) (m := m) (TwistedForm.cast (by omega) vol)
                (idx ∘ j.succAbove))) := by
      rw [wedgeLeft_cast_right, TwistedForm.cast_cast]
    rw [hcast_in, C.wedge_revBasisForm_iteratedInterior (by omega) vol (μ ∘ Fin.succ)
      (idx ∘ j.succAbove)]
    ext1; apply Subtype.ext; funext p; ext v
    simp only [TwistedForm.toCoverForm_smul_real, TwistedForm.toCoverForm_smul_contMDiffMap,
      SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      SmoothForm.smul_contMDiffMap_apply, TwistedForm.liftSmoothFun_apply, kroneckerFun_apply,
      Matrix.of_apply, smul_eq_mul]
    have hkc : (if idx j = μ 0 then (1 : ℝ) else 0) = if μ 0 = idx j then 1 else 0 := by
      by_cases h : idx j = μ 0
      · simp [h]
      · have h' : μ 0 ≠ idx j := Ne.symm h
        simp [h, h']
    rw [hkc]
    change (-1 : ℝ) ^ (j : ℕ) *
        ((if μ 0 = idx j then 1 else 0) *
          (Matrix.det (Matrix.submatrix (Matrix.of fun r s : Fin (m + 1) ↦
            if μ r = idx s then (1 : ℝ) else 0) Fin.succ j.succAbove) *
            vol.toCoverForm.1 p v)) = _
    ring

/-- Non-degeneracy of pairing a twisted `k`-form `η` (`k + m = n`) against all reversed basis
`m`-forms `C.revBasisForm μ`. -/
theorem eq_zero_of_forall_wedgeLeft_revBasisForm (C : SmoothCoframe I M n) :
    ∀ {k m : ℕ} (_ : k + m = n) (η : TwistedForm I M ℝ k),
      (∀ μ : Fin m → Fin n, TwistedForm.wedgeLeft (C.revBasisForm μ) η = 0) → η = 0
  | k, 0, _, η, h => by
    have h0 := congrArg (TwistedForm.cast (Nat.zero_add k)) (h Fin.elim0)
    rw [revBasisForm_zero, wedgeLeft_ofFunction, one_smul, map_zero] at h0
    exact h0
  | k, r + 1, hkm, η, h => by
    have hall (α : Fin n) :
        TwistedForm.cast (Nat.add_comm 1 k) (TwistedForm.wedgeLeft (C.coframe α) η) = 0 := by
      refine C.eq_zero_of_forall_wedgeLeft_revBasisForm (k := k + 1) (m := r) (by omega) _
        fun μ' ↦ ?_
      have hμ := h (Matrix.vecCons α μ')
      have hcons0 : Matrix.vecCons α μ' 0 = α := rfl
      have hconss : Matrix.vecCons α μ' ∘ Fin.succ = μ' := funext fun _ ↦ rfl
      rw [revBasisForm_succ, hcons0, hconss, TwistedForm.wedgeLeft_wedge] at hμ
      have hμ' := congrArg (TwistedForm.cast (Nat.add_assoc r 1 k)) hμ
      rw [TwistedForm.cast_cast, TwistedForm.cast_rfl, map_zero] at hμ'
      rw [wedgeLeft_cast_right, hμ', map_zero]
    have hsum := C.sum_interior_coframe_wedge_twisted η
    simp_rw [hall, TwistedForm.interior_zero, Finset.sum_const_zero] at hsum
    have hne : (n : ℝ) - (k : ℝ) ≠ 0 := by
      have hgt : k < n := by omega
      have hlt : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hgt
      linarith
    exact (smul_eq_zero.mp hsum.symm).resolve_left hne

/-- Untwisted tensor component `A^{idx} : C^∞⟮I, M; ℝ⟯` of a twisted `k`-form `η` (`k + m = n`)
with respect to a volume element `vol`, extracted via `(ϑ^{idx (m - 1)} ∧ ⋯ ∧ ϑ^{idx 0}) ∧ η =
A^{idx} • vol` (`main.tex` Eq. (15)). -/
def volumeDualComponent (C : SmoothCoframe I M n) {k m : ℕ} (hkm : k + m = n)
    (vol : TwistedForm I M ℝ n) (hvol : IsVolumeElement vol) (η : TwistedForm I M ℝ k)
    (idx : Fin m → Fin n) : C^∞⟮I, M; ℝ⟯ :=
  C.topFormRatio vol hvol
    (TwistedForm.cast (by omega) (TwistedForm.wedgeLeft (C.revBasisForm idx) η))

@[simp]
theorem volumeDualComponent_smul_vol (C : SmoothCoframe I M n) {k m : ℕ} (hkm : k + m = n)
    (vol : TwistedForm I M ℝ n) (hvol : IsVolumeElement vol) (η : TwistedForm I M ℝ k)
    (idx : Fin m → Fin n) :
    C.volumeDualComponent hkm vol hvol η idx • vol =
      TwistedForm.cast (by omega) (TwistedForm.wedgeLeft (C.revBasisForm idx) η) :=
  C.topFormRatio_smul_vol vol hvol _

private theorem volumeDualComponent_perm (C : SmoothCoframe I M n) {k m : ℕ}
    (hkm : k + m = n) (vol : TwistedForm I M ℝ n) (hvol : IsVolumeElement vol)
    (η : TwistedForm I M ℝ k) (μ : Fin m → Fin n) (σ : Equiv.Perm (Fin m)) :
    C.volumeDualComponent hkm vol hvol η (μ ∘ σ) =
      (Equiv.Perm.sign σ : ℤ) • C.volumeDualComponent hkm vol hvol η μ := by
  symm
  unfold volumeDualComponent
  rw [← C.eq_topFormRatio_iff vol hvol]
  rw [← Int.cast_smul_eq_zsmul ℝ, smul_assoc, C.topFormRatio_smul_vol,
    C.revBasisForm_perm μ σ, ← Int.cast_smul_eq_zsmul ℝ, LinearMap.map_smul,
    LinearMap.smul_apply, LinearEquiv.map_smul]

/-- **Prescribed-volume contraction expansion (`main.tex` Eq. (15)).**
For any nowhere-vanishing twisted volume element `vol` and `k + m = n`, every twisted `k`-form `η`
expands with ordinary smooth tensor components `A^{idx} = C.volumeDualComponent hkm vol hvol η idx`
as `η = (1 / m!) ∑_{idx : Fin m → Fin n} A^{idx} • (e_{idx 0} ⌋ ⋯ ⌋ e_{idx (m - 1)} ⌋ vol)`. -/
theorem volumeContractionExpansion (C : SmoothCoframe I M n) {k m : ℕ} (hkm : k + m = n)
    (vol : TwistedForm I M ℝ n) (hvol : IsVolumeElement vol) (η : TwistedForm I M ℝ k) :
    η = (m.factorial : ℝ)⁻¹ •
      ∑ idx : Fin m → Fin n,
        C.volumeDualComponent hkm vol hvol η idx •
          C.iteratedInterior (TwistedForm.cast hkm.symm vol) idx := by
  set rhs := (m.factorial : ℝ)⁻¹ •
    ∑ idx : Fin m → Fin n,
      C.volumeDualComponent hkm vol hvol η idx •
        C.iteratedInterior (TwistedForm.cast hkm.symm vol) idx
  suffices h0 : η - rhs = 0 from sub_eq_zero.mp h0
  refine C.eq_zero_of_forall_wedgeLeft_revBasisForm hkm (η - rhs) fun μ ↦ ?_
  rw [map_sub, sub_eq_zero]
  apply (TwistedForm.cast (I := I) (M := M) (F := ℝ) (show m + k = n by omega)).injective
  rw [← C.volumeDualComponent_smul_vol hkm vol hvol η μ]
  simp only [rhs, map_smul, map_sum, TwistedForm.wedgeLeft_smul_contMDiffMap_right,
    TwistedForm.cast_smul_contMDiffMap, C.wedge_revBasisForm_iteratedInterior hkm vol μ]
  ext1; apply Subtype.ext; funext p; ext v
  simp only [TwistedForm.toCoverForm_smul_contMDiffMap, TwistedForm.toCoverForm_smul_real,
    TwistedForm.toCoverForm_sum, SmoothForm.smul_toRoughForm, Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply, smoothForm_sum_apply, SmoothForm.smul_contMDiffMap_apply,
    TwistedForm.liftSmoothFun_apply, smul_eq_mul]
  have hscalar :
      (m.factorial : ℝ)⁻¹ *
          (∑ idx : Fin m → Fin n,
            C.volumeDualComponent hkm vol hvol η idx p.proj *
              (Matrix.det (Matrix.of fun r s : Fin m ↦ if μ r = idx s then (1 : ℝ) else 0) *
                vol.toCoverForm.1 p v)) =
        C.volumeDualComponent hkm vol hvol η μ p.proj * vol.toCoverForm.1 p v := by
    have hpull :
        (∑ idx : Fin m → Fin n,
            C.volumeDualComponent hkm vol hvol η idx p.proj *
              (Matrix.det (Matrix.of fun r s : Fin m ↦ if μ r = idx s then (1 : ℝ) else 0) *
                vol.toCoverForm.1 p v)) =
          (∑ idx : Fin m → Fin n,
            C.volumeDualComponent hkm vol hvol η idx p.proj *
              Matrix.det (Matrix.of fun r s : Fin m ↦ if μ r = idx s then (1 : ℝ) else 0)) *
            vol.toCoverForm.1 p v := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull, ← mul_assoc]
    congr 1
    have hsum :
        (∑ idx : Fin m → Fin n,
            C.volumeDualComponent hkm vol hvol η idx p.proj *
              Matrix.det (Matrix.of fun r s : Fin m ↦ if μ r = idx s then (1 : ℝ) else 0)) =
          (m.factorial : ℝ) * C.volumeDualComponent hkm vol hvol η μ p.proj := by
      simp only [Matrix.det_apply', Matrix.of_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner (σ : Equiv.Perm (Fin m)) :
          (∑ idx : Fin m → Fin n,
            C.volumeDualComponent hkm vol hvol η idx p.proj *
              ((Equiv.Perm.sign σ : ℤ) * ∏ r : Fin m, if μ (σ r) = idx r then (1 : ℝ) else 0)) =
            C.volumeDualComponent hkm vol hvol η μ p.proj := by
        rw [Finset.sum_eq_single (μ ∘ σ)]
        · have hprod : (∏ r : Fin m, if μ (σ r) = (μ ∘ σ) r then (1 : ℝ) else 0) = 1 := by simp
          rw [hprod, mul_one]
          have hperm := congrArg (fun f : C^∞⟮I, M; ℝ⟯ ↦ f p.proj)
            (C.volumeDualComponent_perm hkm vol hvol η μ σ)
          rw [← Int.cast_smul_eq_zsmul ℝ, ContMDiffMap.coe_smul, Pi.smul_apply,
            smul_eq_mul] at hperm
          rw [hperm]
          have hsq : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
            exact_mod_cast Int.isUnit_mul_self (Equiv.Perm.sign σ).isUnit
          calc (((Equiv.Perm.sign σ : ℤ) : ℝ) * C.volumeDualComponent hkm vol hvol η μ p.proj) *
                  ((Equiv.Perm.sign σ : ℤ) : ℝ)
              = (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ)) *
                  C.volumeDualComponent hkm vol hvol η μ p.proj := by ring
            _ = C.volumeDualComponent hkm vol hvol η μ p.proj := by rw [hsq, one_mul]
        · intro idx _ hne
          have hex : ∃ r : Fin m, μ (σ r) ≠ idx r := by
            by_contra hall
            push Not at hall
            exact hne (funext fun r ↦ (hall r).symm)
          obtain ⟨r, hr⟩ := hex
          have hp0 : (∏ s : Fin m, if μ (σ s) = idx s then (1 : ℝ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
          rw [hp0, mul_zero, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
  exact hscalar.symm

end SmoothCoframe

/-! ### Section 2.2: Constitutive Maps and Hodge-Type Operators -/

section ConstitutiveMap

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Definition 1 (`main.tex` Eq. (20)).** A *constitutive map* `⋄`
between smooth differential-form modules `Ω₁` and `Ω₂` over `C^∞(M, ℝ)` is a `C^∞(M, ℝ)`-linear
map `Ω₁ →ₗ[C^∞⟮I, M; ℝ⟯] Ω₂`. -/
abbrev ConstitutiveMap (Ω₁ Ω₂ : Type*) [AddCommGroup Ω₁] [Module C^∞⟮I, M; ℝ⟯ Ω₁]
    [AddCommGroup Ω₂] [Module C^∞⟮I, M; ℝ⟯ Ω₂] :=
  Ω₁ →ₗ[C^∞⟮I, M; ℝ⟯] Ω₂

/-- Untwisted constitutive map `⋄ : Ω^p(M) →ₗ[C^∞(M, ℝ)] Ω^q(M)`. -/
abbrev UntwistedConstitutiveMap (p q : ℕ) :=
  SmoothForm I M ℝ p →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ q

/-- Untwisted-to-twisted constitutive map `⋄ : Ω^p(M) →ₗ[C^∞(M, ℝ)] Ω^q_tw(M)`. -/
abbrev TwistedConstitutiveMap [FiniteDimensional ℝ E] (p q : ℕ) :=
  SmoothForm I M ℝ p →ₗ[C^∞⟮I, M; ℝ⟯] TwistedForm I M ℝ q

omit [IsManifold I ∞ M] in
/-- Additivity `⋄(A + B) = ⋄A + ⋄B` of a constitutive map (`main.tex` Eq. (21)). -/
theorem constitutiveMap_add {Ω₁ Ω₂ : Type*} [AddCommGroup Ω₁] [Module C^∞⟮I, M; ℝ⟯ Ω₁]
    [AddCommGroup Ω₂] [Module C^∞⟮I, M; ℝ⟯ Ω₂] (D : ConstitutiveMap I M Ω₁ Ω₂) (A B : Ω₁) :
    D (A + B) = D A + D B :=
  D.map_add A B

omit [IsManifold I ∞ M] in
/-- `C^∞(M, ℝ)`-homogeneity `⋄(f • A) = f • ⋄A` of a constitutive map
(`main.tex` Eq. (21)). -/
theorem constitutiveMap_smul_fun {Ω₁ Ω₂ : Type*} [AddCommGroup Ω₁] [Module C^∞⟮I, M; ℝ⟯ Ω₁]
    [AddCommGroup Ω₂] [Module C^∞⟮I, M; ℝ⟯ Ω₂] (D : ConstitutiveMap I M Ω₁ Ω₂)
    (f : C^∞⟮I, M; ℝ⟯) (A : Ω₁) :
    D (f • A) = f • D A :=
  D.map_smul f A

end ConstitutiveMap

section HodgeTypeMap

/-- **Definition 2 (`main.tex` lines 232–242).** A *Hodge-type map* on an
`n`-dimensional smooth manifold `M` is a `C^∞(M, ℝ)`-linear constitutive map
`⋄ : Ω^p(M) →ₗ[C^∞(M, ℝ)] Ω^q_tw(M)` of dual degree `p + q = n` (`q = n - p`) that is
self-adjoint under orientation-free manifold integration:
`∫_M F ∧ ⋄E = ∫_M E ∧ ⋄F` whenever both integrands have compact support. -/
structure HodgeTypeMap {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (n p q : ℕ) where
  /-- Manifold dimension `dim_ℝ E = n`. -/
  dim_eq : Module.finrank ℝ E = n
  /-- Dual-degree relation `p + q = n` (`q = n - p`, condition (i)). -/
  deg_sum : p + q = n
  /-- Underlying `C^∞(M, ℝ)`-linear untwisted-to-twisted map (condition (ii)). -/
  toLinearMap : SmoothForm I M ℝ p →ₗ[C^∞⟮I, M; ℝ⟯] TwistedForm I M ℝ q
  /-- Integral self-adjointness `∫_M F ∧ ⋄E = ∫_M E ∧ ⋄F` (condition (iii)). -/
  integral_selfAdjoint :
    ∀ F F' : SmoothForm I M ℝ p,
      (TwistedForm.wedgeLeft F (toLinearMap F')).HasCompactSupport →
      (TwistedForm.wedgeLeft F' (toLinearMap F)).HasCompactSupport →
      TwistedForm.integral dim_eq
        (TwistedForm.cast deg_sum (TwistedForm.wedgeLeft F (toLinearMap F'))) =
      TwistedForm.integral dim_eq
        (TwistedForm.cast deg_sum (TwistedForm.wedgeLeft F' (toLinearMap F)))

namespace HodgeTypeMap

section Basic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n p q : ℕ}

/-- Application of a `HodgeTypeMap` to an untwisted `p`-form. -/
instance instCoeFun : CoeFun (HodgeTypeMap I M n p q)
    (fun _ ↦ SmoothForm I M ℝ p → TwistedForm I M ℝ q) :=
  ⟨fun D ↦ D.toLinearMap⟩

@[simp]
theorem coe_toLinearMap (D : HodgeTypeMap I M n p q) (F : SmoothForm I M ℝ p) :
    D.toLinearMap F = D F := by rfl

@[simp]
theorem map_add (D : HodgeTypeMap I M n p q) (F₁ F₂ : SmoothForm I M ℝ p) :
    D (F₁ + F₂) = D F₁ + D F₂ :=
  D.toLinearMap.map_add F₁ F₂

@[simp]
theorem map_sub (D : HodgeTypeMap I M n p q) (F₁ F₂ : SmoothForm I M ℝ p) :
    D (F₁ - F₂) = D F₁ - D F₂ :=
  D.toLinearMap.map_sub F₁ F₂

@[simp]
theorem map_neg (D : HodgeTypeMap I M n p q) (F : SmoothForm I M ℝ p) :
    D (-F) = -D F :=
  D.toLinearMap.map_neg F

@[simp]
theorem map_zero (D : HodgeTypeMap I M n p q) :
    D 0 = 0 :=
  D.toLinearMap.map_zero

theorem map_smul_real (D : HodgeTypeMap I M n p q) (c : ℝ) (F : SmoothForm I M ℝ p) :
    D (c • F) = c • D F :=
  (D.toLinearMap.restrictScalars ℝ).map_smul c F

theorem map_smul_fun (D : HodgeTypeMap I M n p q) (f : C^∞⟮I, M; ℝ⟯)
    (F : SmoothForm I M ℝ p) :
    D (f • F) = f • D F :=
  D.toLinearMap.map_smul f F

/-- Construct a `HodgeTypeMap` from any `C^∞(M, ℝ)`-linear map satisfying pointwise symmetry
`F ∧ ⋄E = E ∧ ⋄F`. -/
def ofWedgeSelfAdjoint (hn : Module.finrank ℝ E = n) (hpq : p + q = n)
    (L : SmoothForm I M ℝ p →ₗ[C^∞⟮I, M; ℝ⟯] TwistedForm I M ℝ q)
    (hsym : ∀ F F' : SmoothForm I M ℝ p,
      TwistedForm.wedgeLeft F (L F') = TwistedForm.wedgeLeft F' (L F)) :
    HodgeTypeMap I M n p q where
  dim_eq := hn
  deg_sum := hpq
  toLinearMap := L
  integral_selfAdjoint F F' _ _ := by rw [hsym F F']

end Basic

section PointwiseBridge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {n p q : ℕ}

/-- **Pointwise self-adjointness of Hodge-type maps (`main.tex` line 401).**
On any Hausdorff smooth manifold `M`, integral self-adjointness and
`C^∞(M, ℝ)`-linearity imply exact pointwise exterior symmetry `F ∧ ⋄F' = F' ∧ ⋄F` for all smooth
`p`-forms `F, F'` (including non-compactly supported forms). -/
theorem wedge_selfAdjoint (D : HodgeTypeMap I M n p q) (F F' : SmoothForm I M ℝ p) :
    TwistedForm.wedgeLeft F (D F') = TwistedForm.wedgeLeft F' (D F) := by
  cases n with
  | zero =>
    have hp : p = 0 := by have := D.deg_sum; omega
    have hq : q = 0 := by have := D.deg_sum; omega
    subst hp; subst hq
    have hF : F = zeroFormEquiv F • SmoothForm.ofFunction 1 := by
      have hw := (wedge_ofFunction_right F 1).symm
      rw [one_smul] at hw
      rw [← ofFunction_zeroFormEquiv F]
      apply Subtype.ext; funext x; ext v
      have hv : v = 0 := Subsingleton.elim _ _
      subst hv
      simp [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
    have hF' : F' = zeroFormEquiv F' • SmoothForm.ofFunction 1 := by
      rw [← ofFunction_zeroFormEquiv F']
      apply Subtype.ext; funext x; ext v
      have hv : v = 0 := Subsingleton.elim _ _
      subst hv
      simp [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
    rw [hF, hF', D.map_smul_fun, D.map_smul_fun, TwistedForm.wedgeLeft_smul_contMDiffMap_left,
      TwistedForm.wedgeLeft_smul_contMDiffMap_right, TwistedForm.wedgeLeft_smul_contMDiffMap_left,
      TwistedForm.wedgeLeft_smul_contMDiffMap_right, smul_smul, smul_smul, mul_comm]
  | succ m =>
    have : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
    apply (TwistedForm.cast (I := I) (M := M) (F := ℝ) D.deg_sum).injective
    rw [← sub_eq_zero, ← _root_.map_sub (TwistedForm.cast D.deg_sum)]
    refine TwistedForm.eq_zero_of_forall_integral_smul_eq_zero D.dim_eq _ fun f hf ↦ ?_
    rw [_root_.map_sub (TwistedForm.cast D.deg_sum), smul_sub]
    have hc1 : (TwistedForm.wedgeLeft (f • F) (D F')).HasCompactSupport := by
      rw [TwistedForm.wedgeLeft_smul_contMDiffMap_left]
      exact TwistedForm.hasCompactSupport_smul_of_hasCompactSupport hf _
    have hc2 : (TwistedForm.wedgeLeft F' (D (f • F))).HasCompactSupport := by
      rw [D.map_smul_fun, TwistedForm.wedgeLeft_smul_contMDiffMap_right]
      exact TwistedForm.hasCompactSupport_smul_of_hasCompactSupport hf _
    have hc1' :
        (f • TwistedForm.cast D.deg_sum (TwistedForm.wedgeLeft F (D F'))).HasCompactSupport :=
      TwistedForm.hasCompactSupport_smul_of_hasCompactSupport hf _
    have hc2' :
        (f • TwistedForm.cast D.deg_sum (TwistedForm.wedgeLeft F' (D F))).HasCompactSupport :=
      TwistedForm.hasCompactSupport_smul_of_hasCompactSupport hf _
    rw [TwistedForm.integral_sub D.dim_eq hc1' hc2']
    have heq1 :
        f • TwistedForm.cast D.deg_sum (TwistedForm.wedgeLeft F (D F')) =
          TwistedForm.cast D.deg_sum (TwistedForm.wedgeLeft (f • F) (D F')) := by
      rw [TwistedForm.wedgeLeft_smul_contMDiffMap_left, TwistedForm.cast_smul_contMDiffMap]
    have heq2 :
        f • TwistedForm.cast D.deg_sum (TwistedForm.wedgeLeft F' (D F)) =
          TwistedForm.cast D.deg_sum (TwistedForm.wedgeLeft F' (D (f • F))) := by
      rw [D.map_smul_fun, TwistedForm.wedgeLeft_smul_contMDiffMap_right,
        TwistedForm.cast_smul_contMDiffMap]
    rw [heq1, heq2, D.integral_selfAdjoint (f • F) F' hc1 hc2, sub_self]

end PointwiseBridge

end HodgeTypeMap

end HodgeTypeMap

section CoframeHodgeDual

namespace SmoothCoframe

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- Image of a basis `p`-form `ϑ^{α 0} ∧ ⋯ ∧ ϑ^{α (p - 1)}` under the coframe Hodge dual `*`
(`main.tex` lines 217–220):
`*(ϑ^{α 0} ∧ ⋯ ∧ ϑ^{α (p - 1)}) = ∑_{μ} (∏ r, η^{α r, μ r}) e_{μ (p - 1)} ⌋ ⋯ ⌋ e_{μ 0} ⌋ vol`. -/
def coframeHodgeBasis (C : SmoothCoframe I M n) (ηInv : Matrix (Fin n) (Fin n) ℝ)
    (vol : TwistedForm I M ℝ n) {p q : ℕ} (hpq : p + q = n) (α : Fin p → Fin n) :
    TwistedForm I M ℝ q :=
  ∑ μ : Fin p → Fin n,
    (∏ r : Fin p, ηInv (α r) (μ r)) •
      C.iteratedInterior (TwistedForm.cast (show n = q + p by omega) vol) (μ ∘ Fin.rev)

/-- `C^∞(M, ℝ)`-linear coframe Hodge dual `* : Ω^p(M) →ₗ[C^∞(M, ℝ)] Ω^q_tw(M)` (`p + q = n`,
`main.tex` line 223). -/
def coframeHodgeDual (C : SmoothCoframe I M n) (ηInv : Matrix (Fin n) (Fin n) ℝ)
    (vol : TwistedForm I M ℝ n) {p q : ℕ} (hpq : p + q = n) :
    SmoothForm I M ℝ p →ₗ[C^∞⟮I, M; ℝ⟯] TwistedForm I M ℝ q where
  toFun A :=
    (p.factorial : ℝ)⁻¹ •
      ∑ α : Fin p → Fin n,
        C.untwistedComponent A α • C.coframeHodgeBasis ηInv vol hpq α
  map_add' A B := by
    have hcomp (α : Fin p → Fin n) :
        C.untwistedComponent (A + B) α = C.untwistedComponent A α + C.untwistedComponent B α := by
      ext x; simp
    simp_rw [hcomp, add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' f A := by
    have hcomp (α : Fin p → Fin n) :
        C.untwistedComponent (f • A) α = f * C.untwistedComponent A α := by
      ext x; simp
    simp_rw [RingHom.id_apply, hcomp, mul_smul, ← Finset.smul_sum, smul_comm _ f]

theorem coframeHodgeBasis_def (C : SmoothCoframe I M n) (ηInv : Matrix (Fin n) (Fin n) ℝ)
    (vol : TwistedForm I M ℝ n) {p q : ℕ} (hpq : p + q = n) (α : Fin p → Fin n) :
    C.coframeHodgeBasis ηInv vol hpq α =
      ∑ μ : Fin p → Fin n,
        (∏ r : Fin p, ηInv (α r) (μ r)) •
          C.iteratedInterior (TwistedForm.cast (show n = q + p by omega) vol) (μ ∘ Fin.rev) := by
  exact Eq.refl (C.coframeHodgeBasis ηInv vol hpq α)

theorem coframeHodgeDual_apply (C : SmoothCoframe I M n) (ηInv : Matrix (Fin n) (Fin n) ℝ)
    (vol : TwistedForm I M ℝ n) {p q : ℕ} (hpq : p + q = n) (A : SmoothForm I M ℝ p) :
    C.coframeHodgeDual ηInv vol hpq A =
      (p.factorial : ℝ)⁻¹ •
        ∑ α : Fin p → Fin n,
          C.untwistedComponent A α • C.coframeHodgeBasis ηInv vol hpq α := by
  exact Eq.refl (C.coframeHodgeDual ηInv vol hpq A)

/-- `*1 = vol` (`main.tex` line 217). -/
theorem coframeHodgeDual_one (C : SmoothCoframe I M n) (ηInv : Matrix (Fin n) (Fin n) ℝ)
    (vol : TwistedForm I M ℝ n) :
    C.coframeHodgeDual ηInv vol (Nat.zero_add n) (SmoothForm.ofFunction 1) = vol := by
  change ((0 : ℕ).factorial : ℝ)⁻¹ •
    ∑ α : Fin 0 → Fin n,
      C.untwistedComponent (SmoothForm.ofFunction 1) α •
        C.coframeHodgeBasis ηInv vol (Nat.zero_add n) α = vol
  have h1 : C.untwistedComponent (SmoothForm.ofFunction 1) Fin.elim0 = 1 := by
    ext x
    simp [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
  have hb : C.coframeHodgeBasis ηInv vol (Nat.zero_add n) Fin.elim0 = vol := by
    unfold coframeHodgeBasis
    rw [Finset.univ_unique, Finset.sum_singleton]
    simp [TwistedForm.cast_rfl]
  rw [Finset.univ_unique, Finset.sum_singleton]
  have heq : (default : Fin 0 → Fin n) = Fin.elim0 := Subsingleton.elim _ _
  rw [heq, h1, hb, one_smul, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]

/-- `*ϑ^α = ∑_μ η^{αμ} (e_μ ⌋ vol)` (`main.tex` line 218). -/
theorem coframeHodgeDual_coframe (C : SmoothCoframe I M n) (ηInv : Matrix (Fin n) (Fin n) ℝ)
    (vol : TwistedForm I M ℝ n) {q : ℕ} (hq : 1 + q = n) (α : Fin n) :
    C.coframeHodgeDual ηInv vol hq (C.coframe α) =
      ∑ μ : Fin n,
        ηInv α μ • (TwistedForm.cast (show n = q + 1 by omega) vol).interior (C.frame μ) := by
  change ((1 : ℕ).factorial : ℝ)⁻¹ •
    ∑ idx : Fin 1 → Fin n,
      C.untwistedComponent (C.coframe α) idx •
        C.coframeHodgeBasis ηInv vol hq idx = _
  rw [Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
  have heq_idx :
      (∑ idx : Fin 1 → Fin n,
          C.untwistedComponent (C.coframe α) idx • C.coframeHodgeBasis ηInv vol hq idx) =
        ∑ β : Fin n,
          C.untwistedComponent (C.coframe α) (fun _ ↦ β) •
            C.coframeHodgeBasis ηInv vol hq (fun _ ↦ β) := by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun idx ↦ ?_
    have hidx : idx = fun _ ↦ Equiv.funUnique (Fin 1) (Fin n) idx := by
      ext i; fin_cases i; rfl
    rw [← hidx]
  rw [heq_idx, Finset.sum_eq_single α]
  · have hc_self : C.untwistedComponent (C.coframe α) (fun _ ↦ α) = 1 := by
      ext x
      rw [C.untwistedComponent_apply]
      have hv : (fun j : Fin 1 ↦ C.frame α x) = ![C.frame α x] := by ext i; fin_cases i; rfl
      rw [hv, C.coframe_apply_frame]
      simp
    rw [hc_self, one_smul]
    unfold coframeHodgeBasis
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun ν ↦ ?_
    rw [Fin.prod_univ_one]
    simp only [Equiv.funUnique_apply, iteratedInterior_succ, iteratedInterior_zero,
      TwistedForm.cast_cast]
    have hrev0 : (ν ∘ Fin.rev) 0 = ν 0 := by rfl
    rw [hrev0]
    rfl
  · intro β _ hne
    have hc_ne : C.untwistedComponent (C.coframe α) (fun _ ↦ β) = 0 := by
      ext x
      rw [C.untwistedComponent_apply]
      have hv : (fun j : Fin 1 ↦ C.frame β x) = ![C.frame β x] := by ext i; fin_cases i; rfl
      rw [hv, C.coframe_apply_frame]
      simp [hne]
    rw [hc_ne, zero_smul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- `*(ϑ^α ∧ ϑ^β) = ∑_μ ∑_ν (η^{αμ} * η^{βν}) • (e_ν ⌋ (e_μ ⌋ vol))` (`main.tex` line 219). -/
theorem coframeHodgeDual_wedge_coframe (C : SmoothCoframe I M n)
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (vol : TwistedForm I M ℝ n) {q : ℕ} (hq : 2 + q = n)
    (α β : Fin n) :
    C.coframeHodgeDual ηInv vol hq (SmoothForm.wedge (C.coframe α) (C.coframe β)) =
      ∑ μ : Fin n, ∑ ν : Fin n,
        (ηInv α μ * ηInv β ν) •
          (((TwistedForm.cast (show n = q + 2 by omega) vol).interior
            (C.frame μ)).interior (C.frame ν)) := by
  change ((2 : ℕ).factorial : ℝ)⁻¹ •
    ∑ idx : Fin 2 → Fin n,
      C.untwistedComponent (SmoothForm.wedge (C.coframe α) (C.coframe β)) idx •
        C.coframeHodgeBasis ηInv vol hq idx = _
  have hcomp_val (idx : Fin 2 → Fin n) :
      C.untwistedComponent (SmoothForm.wedge (C.coframe α) (C.coframe β)) idx =
        kroneckerFun (idx 0) α * kroneckerFun (idx 1) β -
          kroneckerFun (idx 1) α * kroneckerFun (idx 0) β := by
    ext x
    rw [C.untwistedComponent_apply]
    have hv : (fun j : Fin 2 ↦ C.frame (idx j) x) = ![C.frame (idx 0) x, C.frame (idx 1) x] := by
      ext i; fin_cases i <;> rfl
    rw [hv, SmoothForm.wedge_apply_one_one, C.coframe_apply_frame, C.coframe_apply_frame,
      C.coframe_apply_frame, C.coframe_apply_frame]
    simp [kroneckerFun_apply]
  have hbasis2 (idx : Fin 2 → Fin n) :
      C.coframeHodgeBasis ηInv vol hq idx =
        ∑ μ : Fin n, ∑ ν : Fin n,
          (ηInv (idx 0) μ * ηInv (idx 1) ν) •
            (((TwistedForm.cast (show n = q + 2 by omega) vol).interior
              (C.frame μ)).interior (C.frame ν)) := by
    unfold coframeHodgeBasis
    rw [← Finset.sum_product']
    refine Fintype.sum_equiv (finTwoArrowEquiv (Fin n)) _ _ fun f ↦ ?_
    rw [Fin.prod_univ_two]
    simp only [finTwoArrowEquiv_apply, iteratedInterior_succ, iteratedInterior_zero,
      TwistedForm.cast_cast]
    have hr0 : (f ∘ Fin.rev) 0 = f 1 := rfl
    have hr1 : ((f ∘ Fin.rev) ∘ Fin.succ) 0 = f 0 := rfl
    rw [hr0, hr1]
    rfl
  have hskew (γ δ : Fin n) :
      C.coframeHodgeBasis ηInv vol hq ![δ, γ] = -C.coframeHodgeBasis ηInv vol hq ![γ, δ] := by
    rw [hbasis2, hbasis2, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [TwistedForm.interior_swap _ (C.frame μ) (C.frame ν), smul_neg, mul_comm (ηInv δ ν)]
  simp_rw [hcomp_val, sub_smul]
  rw [Finset.sum_sub_distrib]
  have hpair_sum (a b : Fin n) :
      (∑ idx : Fin 2 → Fin n,
          (kroneckerFun (I := I) (M := M) (idx 0) a * kroneckerFun (idx 1) b) •
            C.coframeHodgeBasis ηInv vol hq idx) =
        C.coframeHodgeBasis ηInv vol hq ![a, b] := by
    rw [Finset.sum_eq_single ![a, b]]
    · simp
    · intro idx _ hne
      have h0 : (kroneckerFun (I := I) (M := M) (idx 0) a * kroneckerFun (idx 1) b) = 0 := by
        by_cases h1 : idx 0 = a
        · have h2 : idx 1 ≠ b := by
            intro h2
            apply hne
            ext i; fin_cases i <;> simp [h1, h2]
          rw [kroneckerFun_of_ne h2, mul_zero]
        · rw [kroneckerFun_of_ne h1, zero_mul]
      rw [h0, zero_smul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hswap_sum :
      (∑ idx : Fin 2 → Fin n,
          (kroneckerFun (I := I) (M := M) (idx 1) α * kroneckerFun (idx 0) β) •
            C.coframeHodgeBasis ηInv vol hq idx) =
        C.coframeHodgeBasis ηInv vol hq ![β, α] := by
    simp_rw [mul_comm (kroneckerFun (I := I) (M := M) _ α)]
    exact hpair_sum β α
  rw [hpair_sum α β, hswap_sum, hskew α β, sub_neg_eq_add]
  have htwo : ((2 : ℕ).factorial : ℝ)⁻¹ •
      (C.coframeHodgeBasis ηInv vol hq ![α, β] + C.coframeHodgeBasis ηInv vol hq ![α, β]) =
      C.coframeHodgeBasis ηInv vol hq ![α, β] := by
    rw [← two_smul ℝ, smul_smul]
    norm_num [Nat.factorial]
  rw [htwo, hbasis2]
  rfl

/-- `ϑ^α ∧ *ϑ^β = η^{βα} • vol` (and `= η^{αβ} • vol` when `η^{αβ}` is symmetric;
`main.tex` line 227). -/
theorem coframe_wedge_coframeHodgeDual (C : SmoothCoframe I M n)
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (hη : ηInv.IsSymm) (vol : TwistedForm I M ℝ n)
    {q : ℕ} (hq : 1 + q = n) (α β : Fin n) :
    TwistedForm.cast hq
        (TwistedForm.wedgeLeft (C.coframe α) (C.coframeHodgeDual ηInv vol hq (C.coframe β))) =
      ηInv α β • vol := by
  rw [C.coframeHodgeDual_coframe ηInv vol hq β, map_sum, map_sum]
  rw [Finset.sum_eq_single α]
  · simp only [LinearMap.map_smul, LinearEquiv.map_smul]
    have hw :
        TwistedForm.cast hq
            (TwistedForm.wedgeLeft (C.coframe α)
              ((TwistedForm.cast (show n = q + 1 by omega) vol).interior (C.frame α))) =
          vol := by
      have htop := C.coframe_wedge_interior_top_twisted α α vol
      rw [kroneckerFun_self, one_smul] at htop
      have hn : n = q + 1 := by omega
      subst hn
      simpa [wedgeInteriorTwisted_succ, TwistedForm.cast_rfl, TwistedForm.cast_cast] using htop
    rw [hw, hη.apply β α]
  · intro μ _ hne
    simp only [LinearMap.map_smul, LinearEquiv.map_smul]
    have hw :
        TwistedForm.cast hq
            (TwistedForm.wedgeLeft (C.coframe α)
              ((TwistedForm.cast (show n = q + 1 by omega) vol).interior (C.frame μ))) =
          0 := by
      have htop := C.coframe_wedge_interior_top_twisted μ α vol
      rw [kroneckerFun_of_ne hne, zero_smul] at htop
      have hn : n = q + 1 := by omega
      subst hn
      simpa [wedgeInteriorTwisted_succ, TwistedForm.cast_rfl, TwistedForm.cast_cast] using htop
    rw [hw, smul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- `vol = (1 / n) ∑_{α, β} η_{αβ} • (ϑ^α ∧ *ϑ^β)` for any metric matrix `η` inverse to symmetric
`ηInv` when `n ≠ 0` (`main.tex` line 227). -/
theorem vol_eq_sum_coframe_wedge_coframeHodgeDual (C : SmoothCoframe I M n) (hn0 : n ≠ 0)
    (η ηInv : Matrix (Fin n) (Fin n) ℝ) (hη : ηInv.IsSymm) (hinv : η * ηInv = 1)
    (vol : TwistedForm I M ℝ n) {q : ℕ} (hq : 1 + q = n) :
    vol = (n : ℝ)⁻¹ •
      ∑ α : Fin n, ∑ β : Fin n,
        η α β •
          TwistedForm.cast hq
            (TwistedForm.wedgeLeft (C.coframe α)
              (C.coframeHodgeDual ηInv vol hq (C.coframe β))) := by
  simp_rw [C.coframe_wedge_coframeHodgeDual ηInv hη vol hq, smul_smul, ← Finset.sum_smul]
  have htr : (∑ α : Fin n, ∑ β : Fin n, η α β * ηInv α β) = (n : ℝ) := by
    have hrow (α : Fin n) : (∑ β : Fin n, η α β * ηInv α β) = 1 := by
      have hm := congrArg (fun P : Matrix (Fin n) (Fin n) ℝ ↦ P α α) hinv
      simp only [Matrix.mul_apply, Matrix.one_apply_eq] at hm
      refine (Finset.sum_congr rfl fun β _ ↦ ?_).trans hm
      rw [hη.apply α β]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [htr, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn0), one_smul]

private theorem basisForm_wedge_coframeHodgeBasis (C : SmoothCoframe I M n)
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (vol : TwistedForm I M ℝ n) {p q : ℕ} (hpq : p + q = n)
    (γ α : Fin p → Fin n) :
    TwistedForm.cast hpq
        (TwistedForm.wedgeLeft (C.basisForm γ) (C.coframeHodgeBasis ηInv vol hpq α)) =
      Matrix.det (Matrix.of fun r s : Fin p ↦ ηInv (α s) (γ r)) • vol := by
  unfold coframeHodgeBasis
  rw [map_sum, map_sum]
  have hrev_γ : C.basisForm γ = C.revBasisForm (γ ∘ Fin.rev) := by
    rw [C.revBasisForm_eq_basisForm_rev]
    congr 1; ext j; simp
  have hterm (μ : Fin p → Fin n) :
      TwistedForm.cast hpq
          (TwistedForm.wedgeLeft (C.basisForm γ)
            ((∏ r : Fin p, ηInv (α r) (μ r)) •
              C.iteratedInterior (TwistedForm.cast (show n = q + p by omega) vol)
                (μ ∘ Fin.rev))) =
        ((∏ r : Fin p, ηInv (α r) (μ r)) *
          Matrix.det (Matrix.of fun r s : Fin p ↦ if γ r = μ s then (1 : ℝ) else 0)) • vol := by
    rw [hrev_γ, LinearMap.map_smul, LinearEquiv.map_smul,
      C.wedge_revBasisForm_iteratedInterior (Nat.add_comm p q ▸ hpq) vol (γ ∘ Fin.rev)
        (μ ∘ Fin.rev), smul_smul]
    congr 2
    have hreidx :
        (Matrix.of fun r s : Fin p ↦ if (γ ∘ Fin.rev) r = (μ ∘ Fin.rev) s then (1 : ℝ) else 0) =
          Matrix.reindex (finRevPerm p) (finRevPerm p)
            (Matrix.of fun r s : Fin p ↦ if γ r = μ s then (1 : ℝ) else 0) := by
      ext r s; simp [finRevPerm]
    rw [hreidx, Matrix.det_reindex_self]
  simp_rw [hterm, ← Finset.sum_smul]
  congr 1
  simp only [Matrix.det_apply', Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.sum_eq_single (γ ∘ σ)]
  · have hp1 : (∏ r : Fin p, if γ (σ r) = (γ ∘ σ) r then (1 : ℝ) else 0) = 1 := by simp
    rw [hp1, mul_one]
    simp only [Function.comp_apply]
    ring
  · intro μ _ hne
    have hex : ∃ r : Fin p, γ (σ r) ≠ μ r := by
      by_contra hall
      push Not at hall
      exact hne (funext fun r ↦ (hall r).symm)
    obtain ⟨r, hr⟩ := hex
    have hp0 : (∏ s : Fin p, if γ (σ s) = μ s then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
    rw [hp0, mul_zero, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **The coframe Hodge dual `*` of a symmetric metric `η^{αβ}` is a `HodgeTypeMap`
(Definition 2).** -/
def coframeHodgeTypeMap (C : SmoothCoframe I M n) (ηInv : Matrix (Fin n) (Fin n) ℝ)
    (hη : ηInv.IsSymm) (vol : TwistedForm I M ℝ n) {p q : ℕ} (hpq : p + q = n) :
    HodgeTypeMap I M n p q :=
  HodgeTypeMap.ofWedgeSelfAdjoint C.dim_eq hpq (C.coframeHodgeDual ηInv vol hpq) fun F F' ↦ by
    apply (TwistedForm.cast (I := I) (M := M) (F := ℝ) hpq).injective
    have hexp (A B : SmoothForm I M ℝ p) :
        TwistedForm.cast hpq (TwistedForm.wedgeLeft A (C.coframeHodgeDual ηInv vol hpq B)) =
          ((p.factorial : ℝ)⁻¹ * (p.factorial : ℝ)⁻¹) •
            ∑ γ : Fin p → Fin n, ∑ α : Fin p → Fin n,
              (C.untwistedComponent A γ * C.untwistedComponent B α) •
                (Matrix.det (Matrix.of fun r s : Fin p ↦ ηInv (α s) (γ r)) • vol) := by
      conv_lhs => rw [C.untwistedExpansion A]
      change TwistedForm.cast hpq
          (TwistedForm.wedgeLeft
            ((p.factorial : ℝ)⁻¹ • ∑ γ : Fin p → Fin n,
              C.untwistedComponent A γ • C.basisForm γ)
            ((p.factorial : ℝ)⁻¹ • ∑ α : Fin p → Fin n,
              C.untwistedComponent B α • C.coframeHodgeBasis ηInv vol hpq α)) = _
      simp only [map_smul, LinearMap.smul_apply, smul_smul]
      congr 1
      simp only [map_sum, LinearMap.sum_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [TwistedForm.wedgeLeft_smul_contMDiffMap_left,
        TwistedForm.wedgeLeft_smul_contMDiffMap_right, TwistedForm.cast_smul_contMDiffMap,
        TwistedForm.cast_smul_contMDiffMap, C.basisForm_wedge_coframeHodgeBasis, smul_smul]
    rw [hexp F F', hexp F' F]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hdet :
        Matrix.det (Matrix.of fun r s : Fin p ↦ ηInv (α s) (γ r)) =
          Matrix.det (Matrix.of fun r s : Fin p ↦ ηInv (γ s) (α r)) := by
      rw [← Matrix.det_transpose]
      congr 1; ext r s
      simp [hη.apply]
    rw [mul_comm (C.untwistedComponent F γ), hdet]

end SmoothCoframe

end CoframeHodgeDual

end Papers.arxiv_2211_03092
