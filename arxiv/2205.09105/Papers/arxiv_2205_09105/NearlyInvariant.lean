module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria T. Nowak, Paweł Sobolewski, and
   Andrzej Sołtysiak, "Schmidt subspaces of Hankel operators", arXiv:2205.09105v2,
   https://arxiv.org/abs/2205.09105v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09105.SchmidtToeplitz

import PaperLib.Analysis.DeBrangesRovnyak.Basic

/-!
# Theorems 4 and 5: Near $S^*$-Invariance of Schmidt Subspaces

Formalizes the second half of Section 3 of Nowak, Sobolewski, and Sołtysiak, *Schmidt subspaces of
Hankel operators* (`arXiv:2205.09105`, lines 463–582): the shift commutator identities,
**Theorem 4** (`isNearlyBackwardShiftInvariant_schmidtPlus`), the shift-power factorization remark
(`exists_shift_pow_factorization_schmidtPlus`), **Theorem 5**
(`isNearlyBackwardShiftInvariant_of_schmidtPlus_eq_shift_pow_map`), and intended-domain non-vacuity
witnesses (`witness_singularValue_norm_eq`, `witness_schmidtPlus_shift_factor`).

## Source correspondence

- `main.tex` (`arXiv:2205.09105`), Section 3:
  - Lines 472–507, eqs. (\ref{i})–(\ref{ii}): `backwardShift_adjoint_hankel_hankel_shift`,
    `commutator_backwardShift_adjoint_hankel_hankel`.
  - Lines 468–530 (**Theorem 4** & eq. (\ref{zero})): `inner_one_mul_eq_zero_of_mem_schmidtPlus`,
    `isNearlyBackwardShiftInvariant_schmidtPlus`.
  - Lines 532–582 (Remark & **Theorem 5**): `exists_shift_pow_factorization_schmidtPlus`,
    `isNearlyBackwardShiftInvariant_of_schmidtPlus_eq_shift_pow_map`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap MeasureTheory Submodule TauCeti
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace

namespace Papers.arxiv_2205_09105

/-! ### Private Inner-Product, Shift, and Projection Helpers -/

private abbrev L2T := Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))
private abbrev LInfT := Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))

private lemma hardy_inner_smul_right (x y : HardySpace) (c : ℂ) : ⟪x, c • y⟫_ℂ = c * ⟪x, y⟫_ℂ :=
  inner_smul_right (x : L2T) (y : L2T) c
private lemma hardy_inner_smul_left (x y : HardySpace) (c : ℂ) :
    ⟪c • x, y⟫_ℂ = starRingEnd ℂ c * ⟪x, y⟫_ℂ := inner_smul_left (x : L2T) (y : L2T) c
private lemma hardy_inner_sub_right (x y z : HardySpace) : ⟪x, y - z⟫_ℂ = ⟪x, y⟫_ℂ - ⟪x, z⟫_ℂ :=
  inner_sub_right (x : L2T) (y : L2T) (z : L2T)
private lemma hardy_inner_neg_right (x y : HardySpace) : ⟪x, -y⟫_ℂ = -⟪x, y⟫_ℂ :=
  inner_neg_right (x : L2T) (y : L2T)

private lemma smul_smul_lp (a b : LInfT) (f : L2T) : a • (b • f) = (a * b) • f := by
  rw [← Lp.multiplicationOperator_apply, ← Lp.multiplicationOperator_apply, ← comp_apply,
    Lp.multiplicationOperator_comp_multiplicationOperator, Lp.multiplicationOperator_apply]
private lemma smul_comm_lp (a b : LInfT) (f : L2T) : a • (b • f) = b • (a • f) := by
  rw [smul_smul_lp, smul_smul_lp, mul_comm]
private lemma inner_fourierLp_smul_left (n : ℤ) (f g : L2T) :
    ⟪fourierLp (T := 1) ∞ n • f, g⟫_ℂ = ⟪f, fourierLp (T := 1) ∞ (-n) • g⟫_ℂ := by
  rw [← Lp.multiplicationOperator_apply, ← ContinuousLinearMap.adjoint_inner_right,
    Lp.adjoint_multiplicationOperator, TauCeti.star_fourierLp, Lp.multiplicationOperator_apply]
private lemma inner_smul_lp_left (ψ : LInfT) (f g : L2T) : ⟪ψ • f, g⟫_ℂ = ⟪f, star ψ • g⟫_ℂ := by
  rw [← Lp.multiplicationOperator_apply, ← ContinuousLinearMap.adjoint_inner_right,
    Lp.adjoint_multiplicationOperator, Lp.multiplicationOperator_apply]
private lemma inner_starProjection_hardy_right_eq_zero {u : L2T} (hu : u ∈ hardySubmoduleᗮ)
    (v : L2T) : ⟪u, hardySubmodule.starProjection v⟫_ℂ = 0 :=
  inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hu _
    (Submodule.starProjection_apply_mem _ _))
private lemma fourierLp_neg_one_smul_mem_hardySubmodule_orthogonal {u : L2T}
    (hu : u ∈ hardySubmoduleᗮ) : fourierLp (T := 1) ∞ (-1) • u ∈ hardySubmoduleᗮ := by
  rw [TauCeti.mem_hardySubmodule_orthogonal_iff] at hu ⊢; intro n
  rw [TauCeti.fourierCoeff_fourierLp_smul, show (n : ℤ) - (-1) = ((n + 1 : ℕ) : ℤ) by omega]
  exact hu (n + 1)
private lemma inner_hardyBasis_zero_eq_diskFunction_zero (f : HardySpace) :
    ⟪hardyBasis 0, f⟫_ℂ = f.diskFunction 0 := by
  rw [TauCeti.HardySpace.diskFunction_apply_zero, ← Nat.cast_zero (R := ℤ),
    ← TauCeti.hardyBasis_repr f 0, HilbertBasis.repr_apply_apply]
private lemma fourierCoeff_starProjection_hardyOrth_of_neg (u : L2T) {k : ℤ} (hk : k < 0) :
    fourierCoeff (hardySubmoduleᗮ.starProjection u : UnitAddCircle → ℂ) k =
      fourierCoeff (u : UnitAddCircle → ℂ) k := by
  rw [Submodule.starProjection_orthogonal_val, ← fourierBasis_repr, map_sub]
  change fourierBasis.repr u k - fourierBasis.repr (hardySubmodule.starProjection u) k = _
  rw [fourierBasis_repr, fourierBasis_repr, TauCeti.fourierCoeff_hardySubmodule_starProjection]
  simp only [show ¬(0 ≤ k) by omega, ↓reduceIte, sub_zero]

private lemma starProjection_hardyOrth_fourierLp_one_smul_starProjection_hardyOrth (u : L2T) :
    hardySubmoduleᗮ.starProjection
        (fourierLp (T := 1) ∞ 1 • hardySubmoduleᗮ.starProjection u) =
      fourierLp (T := 1) ∞ 1 • hardySubmoduleᗮ.starProjection u -
        ⟪(hardyBasis 0 : L2T), fourierLp (T := 1) ∞ 1 • u⟫_ℂ • (hardyBasis 0 : L2T) := by
  set c : ℂ := ⟪(hardyBasis 0 : L2T), fourierLp (T := 1) ∞ 1 • u⟫_ℂ
  set w : L2T := fourierLp (T := 1) ∞ 1 • hardySubmoduleᗮ.starProjection u
  have hmem_orth : w - c • (hardyBasis 0 : L2T) ∈ hardySubmoduleᗮ := by
    rw [TauCeti.mem_hardySubmodule_orthogonal_iff]; intro n
    rw [← fourierBasis_repr, map_sub, map_smul]
    change fourierBasis.repr w (n : ℤ) - c * fourierBasis.repr (hardyBasis 0 : L2T) (n : ℤ) = 0
    rw [fourierBasis_repr, TauCeti.fourierCoeff_fourierLp_smul, TauCeti.coe_hardyBasis,
      Nat.cast_zero, HilbertBasis.repr_apply_apply, orthonormal_iff_ite.mp fourierBasis.orthonormal]
    cases n with
    | zero =>
      have hc : c = fourierCoeff (u : UnitAddCircle → ℂ) (-1) := by
        have h0 : c = fourierCoeff ((fourierLp (T := 1) ∞ 1 • u : L2T) : UnitAddCircle → ℂ) 0 := by
          dsimp only [c]; rw [TauCeti.coe_hardyBasis, Nat.cast_zero,
            ← HilbertBasis.repr_apply_apply, fourierBasis_repr]
        rw [h0, TauCeti.fourierCoeff_fourierLp_smul]; norm_num
      simp only [Nat.cast_zero, zero_sub, ↓reduceIte, mul_one,
        fourierCoeff_starProjection_hardyOrth_of_neg u (by omega : (-1 : ℤ) < 0), hc, sub_self]
    | succ m =>
      have h1 : fourierCoeff (hardySubmoduleᗮ.starProjection u : UnitAddCircle → ℂ)
          (((m + 1 : ℕ) : ℤ) - 1) = 0 := by
        rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega]
        exact (TauCeti.mem_hardySubmodule_orthogonal_iff _).mp
          (Submodule.starProjection_apply_mem _ _) m
      simp only [h1, show ((m + 1 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte, mul_zero, sub_zero]
  have hproj_zero : hardySubmoduleᗮ.starProjection (c • (hardyBasis 0 : L2T)) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
    exact Submodule.smul_mem _ c (hardyBasis 0).2
  conv_lhs => rw [← sub_add_cancel w (c • (hardyBasis 0 : L2T))]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr hmem_orth, hproj_zero, add_zero]

private lemma starProjection_hardy_fourierLp_one_smul_starProjection_hardyOrth (u : L2T) :
    hardySubmodule.starProjection (fourierLp (T := 1) ∞ 1 • hardySubmoduleᗮ.starProjection u) =
      ⟪(hardyBasis 0 : L2T), fourierLp (T := 1) ∞ 1 • u⟫_ℂ • (hardyBasis 0 : L2T) := by
  have h := starProjection_hardyOrth_fourierLp_one_smul_starProjection_hardyOrth u
  rw [Submodule.starProjection_orthogonal_val] at h; exact sub_right_inj.mp h
private lemma hardyShift_hardyBackwardShift_add (f : HardySpace) :
    hardyShift (hardyBackwardShift f) + ⟪hardyBasis 0, f⟫_ℂ • hardyBasis 0 = f := by
  have h := congrArg (fun T : HardySpace →L[ℂ] HardySpace ↦ T f)
    DeBrangesRovnyak.hardyShift_comp_hardyBackwardShift_add_rankOne
  simpa only [add_apply, comp_apply, one_apply_eq_self, InnerProductSpace.rankOne_apply] using h
private lemma hardyShift_hardyBackwardShift_eq_self {f : HardySpace}
    (hf0 : f.diskFunction 0 = 0) : hardyShift (hardyBackwardShift f) = f := by
  have h := hardyShift_hardyBackwardShift_add f
  rwa [inner_hardyBasis_zero_eq_diskFunction_zero, hf0, zero_smul, add_zero] at h
private lemma hardyBasis_repr_hardyShift_pow (n : ℕ) (g : HardySpace) (k : ℕ) :
    hardyBasis.repr ((hardyShift ^ n) g) k = if k < n then 0 else hardyBasis.repr g (k - n) := by
  rw [TauCeti.hardyBasis_repr, TauCeti.hardyShift_pow,
    TauCeti.coe_toeplitz_fourierLp_natCast_apply, TauCeti.fourierCoeff_fourierLp_smul]
  split_ifs with hkn
  · exact TauCeti.HardySpace.fourierCoeff_eq_zero g (by omega)
  · rw [show (k : ℤ) - (n : ℤ) = ((k - n : ℕ) : ℤ) by omega, TauCeti.hardyBasis_repr]
private lemma hardyBasis_repr_hardyBackwardShift_pow (n : ℕ) (f : HardySpace) (k : ℕ) :
    hardyBasis.repr ((hardyBackwardShift ^ n) f) k = hardyBasis.repr f (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, TauCeti.hardyBasis_repr_hardyBackwardShift, ih,
      show k + 1 + m = k + (m + 1) by omega]
private lemma hardyBackwardShift_pow_hardyShift_pow (n : ℕ) (g : HardySpace) :
    (hardyBackwardShift ^ n) ((hardyShift ^ n) g) = g := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      DeBrangesRovnyak.hardyBackwardShift_hardyShift, ih]
private lemma hardyShift_pow_hardyBackwardShift_pow_eq_self (n : ℕ) {f : HardySpace}
    (hf : ∀ k < n, hardyBasis.repr f k = 0) : (hardyShift ^ n) ((hardyBackwardShift ^ n) f) = f :=
  by
    apply hardyBasis.repr.injective; ext k; rw [hardyBasis_repr_hardyShift_pow]
    split_ifs with hkn
    · exact (hf k hkn).symm
    · rw [hardyBasis_repr_hardyBackwardShift_pow, Nat.sub_add_cancel (Nat.le_of_not_lt hkn)]
private lemma inner_hardyShift_pow_left (n : ℕ) (g f : HardySpace) :
    ⟪(hardyShift ^ n) g, f⟫_ℂ = ⟪g, (hardyBackwardShift ^ n) f⟫_ℂ := by
  induction n generalizing g f with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih,
      TauCeti.hardyBackwardShift_def, ContinuousLinearMap.adjoint_inner_right]
private lemma hankel_hardyShift_pow_eq_hankel_mul (ψ : LInfT) (n : ℕ) (g : HardySpace) :
    hankel (fourierLp (T := 1) ∞ (n : ℤ) * ψ) g = hankel ψ ((hardyShift ^ n) g) := by
  apply Subtype.ext
  rw [TauCeti.coe_hankel_apply, TauCeti.coe_hankel_apply, TauCeti.hardyShift_pow,
    TauCeti.coe_toeplitz_fourierLp_natCast_apply, smul_smul_lp, mul_comm]

/-! ### Shift Commutator Identity and Orthogonality (Lines 472–528) -/

/-- The conjugation $C$ maps $H_\psi 1 = P_-(\psi)$ to $P_+(\bar{\psi} \bar{z})$. -/
theorem hankelConjToHardy_hankel_hardyBasis_zero
    (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    hankelConjToHardy (hankel ψ (hardyBasis 0)) =
      hardySubmodule.orthogonalProjectionOnto (star ψ • fourierBasis (T := 1) (-1)) := by
  apply Subtype.ext
  rw [coe_hankelConjToHardy, TauCeti.hankel_apply]
  simp only [comp_apply, Submodule.subtypeL_apply, Submodule.coe_orthogonalProjectionOnto_apply,
    Lp.multiplicationOperator_apply]
  rw [hankelConjugation_starProjection_hardyOrth, hankelConjugation_smul, TauCeti.coe_hardyBasis,
    Nat.cast_zero, hankelConjugation_fourierBasis]
  norm_num

private lemma inner_hankel_shift_eq_proj_shift (ψ : LInfT) (f g : HardySpace) :
    ⟪(hankel ψ (hardyShift g) : L2T), fourierLp (T := 1) ∞ 1 • (ψ • (f : L2T))⟫_ℂ =
      ⟪ψ • (hardyShift g : L2T), hardySubmoduleᗮ.starProjection
        (fourierLp (T := 1) ∞ 1 • hardySubmoduleᗮ.starProjection (ψ • (f : L2T)))⟫_ℂ := by
  have hmem : fourierLp (T := 1) ∞ (-1) • (hankel ψ (hardyShift g) : L2T) ∈ hardySubmoduleᗮ :=
    fourierLp_neg_one_smul_mem_hardySubmodule_orthogonal (hankel ψ (hardyShift g)).2
  have hswap : ⟪(hankel ψ (hardyShift g) : L2T), fourierLp (T := 1) ∞ 1 • (ψ • (f : L2T))⟫_ℂ =
      ⟪fourierLp (T := 1) ∞ (-1) • (hankel ψ (hardyShift g) : L2T),
        hardySubmoduleᗮ.starProjection (ψ • (f : L2T))⟫_ℂ := by
    calc ⟪(hankel ψ (hardyShift g) : L2T), fourierLp (T := 1) ∞ 1 • (ψ • (f : L2T))⟫_ℂ
        = ⟪fourierLp (T := 1) ∞ (-1) • (hankel ψ (hardyShift g) : L2T), ψ • (f : L2T)⟫_ℂ := by
            rw [inner_fourierLp_smul_left, neg_neg]
      _ = ⟪fourierLp (T := 1) ∞ (-1) • (hankel ψ (hardyShift g) : L2T),
            hardySubmoduleᗮ.starProjection (ψ • (f : L2T))⟫_ℂ := by
            rw [Submodule.starProjection_orthogonal_val, inner_sub_right,
              inner_starProjection_hardy_right_eq_zero hmem, sub_zero]
  have hHg : (hankel ψ (hardyShift g) : L2T) =
      hardySubmoduleᗮ.starProjection (ψ • (hardyShift g : L2T)) := by
    rw [TauCeti.coe_hankel_apply, Submodule.starProjection_orthogonal_val]
  rw [hswap, inner_fourierLp_smul_left, neg_neg, hHg, Submodule.inner_starProjection_left_eq_right]

private lemma inner_mul_shift_starProjection_hardyOrth (ψ : LInfT) (f g : HardySpace) :
    ⟪ψ • (hardyShift g : L2T),
        fourierLp (T := 1) ∞ 1 • hardySubmoduleᗮ.starProjection (ψ • (f : L2T))⟫_ℂ =
      ⟪g, ((hankel ψ)†) (hankel ψ f)⟫_ℂ := by
  calc ⟪ψ • (hardyShift g : L2T),
          fourierLp (T := 1) ∞ 1 • hardySubmoduleᗮ.starProjection (ψ • (f : L2T))⟫_ℂ
      = ⟪ψ • (g : L2T), hardySubmoduleᗮ.starProjection (ψ • (f : L2T))⟫_ℂ := by
          rw [TauCeti.coe_hardyShift_apply, smul_comm_lp, inner_fourierLp_smul_left,
            TauCeti.fourierLp_smul_fourierLp_smul, neg_add_cancel, TauCeti.fourierLp_zero_smul]
    _ = ⟪hardySubmoduleᗮ.starProjection (ψ • (g : L2T)),
          hardySubmoduleᗮ.starProjection (ψ • (f : L2T))⟫_ℂ := by
          rw [Submodule.inner_starProjection_left_eq_right,
            Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)]
    _ = ⟪(hankel ψ g : L2T), (hankel ψ f : L2T)⟫_ℂ := by
          rw [TauCeti.coe_hankel_apply ψ g, TauCeti.coe_hankel_apply ψ f,
            ← Submodule.starProjection_orthogonal_val, ← Submodule.starProjection_orthogonal_val]
    _ = ⟪g, ((hankel ψ)†) (hankel ψ f)⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right (hankel ψ) g (hankel ψ f)).symm

private lemma inner_mul_shift_hardyBasis_zero (ψ : LInfT) (g : HardySpace) :
    ⟪ψ • (hardyShift g : L2T), (hardyBasis 0 : L2T)⟫_ℂ =
      ⟪g, hardySubmodule.orthogonalProjectionOnto (star ψ • fourierBasis (T := 1) (-1))⟫_ℂ := by
  change ⟪ψ • (hardyShift g : L2T), (hardyBasis 0 : L2T)⟫_ℂ =
    ⟪(g : L2T), (hardySubmodule.orthogonalProjectionOnto (star ψ • fourierBasis (T := 1) (-1)) :
      L2T)⟫_ℂ
  rw [TauCeti.coe_hardyShift_apply, inner_smul_lp_left, inner_fourierLp_smul_left,
    smul_comm_lp, TauCeti.coe_hardyBasis, Nat.cast_zero, TauCeti.fourierLp_smul_fourierBasis,
    add_zero, Submodule.coe_orthogonalProjectionOnto_apply,
    ← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr g.2]

private lemma inner_backwardShift_adjoint_hankel_hankel_shift (ψ : LInfT) (f g : HardySpace) :
    ⟪g, hardyBackwardShift (((hankel ψ)†) (hankel ψ (hardyShift f)))⟫_ℂ =
      ⟪(hankel ψ (hardyShift g) : L2T), fourierLp (T := 1) ∞ 1 • (ψ • (f : L2T))⟫_ℂ := by
  have h1 : ψ • (hardyShift f : L2T) = fourierLp (T := 1) ∞ 1 • (ψ • (f : L2T)) := by
    rw [TauCeti.coe_hardyShift_apply, smul_comm_lp ψ]
  calc ⟪g, hardyBackwardShift (((hankel ψ)†) (hankel ψ (hardyShift f)))⟫_ℂ
      = ⟪hardyShift g, ((hankel ψ)†) (hankel ψ (hardyShift f))⟫_ℂ := by
          rw [TauCeti.hardyBackwardShift_def]
          exact ContinuousLinearMap.adjoint_inner_right hardyShift g _
    _ = ⟪hankel ψ (hardyShift g), hankel ψ (hardyShift f)⟫_ℂ :=
          ContinuousLinearMap.adjoint_inner_right (hankel ψ) (hardyShift g) _
    _ = ⟪(hankel ψ (hardyShift g) : L2T),
          ψ • (hardyShift f : L2T) - hardySubmodule.starProjection (ψ • (hardyShift f : L2T))⟫_ℂ :=
          congrArg (⟪(hankel ψ (hardyShift g) : L2T), ·⟫_ℂ)
            (TauCeti.coe_hankel_apply ψ (hardyShift f))
    _ = ⟪(hankel ψ (hardyShift g) : L2T), ψ • (hardyShift f : L2T)⟫_ℂ := by
          rw [inner_sub_right,
            inner_starProjection_hardy_right_eq_zero (hankel ψ (hardyShift g)).2, sub_zero]
    _ = ⟪(hankel ψ (hardyShift g) : L2T), fourierLp (T := 1) ∞ 1 • (ψ • (f : L2T))⟫_ℂ :=
          congrArg (⟪(hankel ψ (hardyShift g) : L2T), ·⟫_ℂ) h1

/-- Shift commutator identity ($\ast$) (`arXiv:2205.09105`, Section 3, eq. (\ref{i})):
$S^* H_\psi^* H_\psi S f = H_\psi^* H_\psi f - \langle z \psi f, 1 \rangle P_+(\bar{\psi}
\bar{z})$. -/
theorem backwardShift_adjoint_hankel_hankel_shift
    (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (f : HardySpace) :
    hardyBackwardShift (((hankel ψ)†) (hankel ψ (hardyShift f))) =
      ((hankel ψ)†) (hankel ψ f) -
        ⟪(hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
          fourierLp (T := 1) ∞ 1 •
            (ψ • (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))))⟫_ℂ •
          hardySubmodule.orthogonalProjectionOnto (star ψ • fourierBasis (T := 1) (-1)) := by
  apply ext_inner_left ℂ; intro g
  calc ⟪g, hardyBackwardShift (((hankel ψ)†) (hankel ψ (hardyShift f)))⟫_ℂ
      = ⟪ψ • (hardyShift g : L2T), hardySubmoduleᗮ.starProjection
          (fourierLp (T := 1) ∞ 1 • hardySubmoduleᗮ.starProjection (ψ • (f : L2T)))⟫_ℂ :=
          (inner_backwardShift_adjoint_hankel_hankel_shift ψ f g).trans
            (inner_hankel_shift_eq_proj_shift ψ f g)
    _ = ⟪ψ • (hardyShift g : L2T),
          fourierLp (T := 1) ∞ 1 • hardySubmoduleᗮ.starProjection (ψ • (f : L2T))⟫_ℂ -
        ⟪(hardyBasis 0 : L2T), fourierLp (T := 1) ∞ 1 • (ψ • (f : L2T))⟫_ℂ *
          ⟪ψ • (hardyShift g : L2T), (hardyBasis 0 : L2T)⟫_ℂ :=
          (congrArg (⟪ψ • (hardyShift g : L2T), ·⟫_ℂ)
            (starProjection_hardyOrth_fourierLp_one_smul_starProjection_hardyOrth
              (ψ • (f : L2T)))).trans
            ((inner_sub_right (ψ • (hardyShift g : L2T)) _ _).trans
              (congrArg (_ - ·) (inner_smul_right (ψ • (hardyShift g : L2T)) _ _)))
    _ = ⟪g, ((hankel ψ)†) (hankel ψ f) -
          ⟪(hardyBasis 0 : L2T), fourierLp (T := 1) ∞ 1 • (ψ • (f : L2T))⟫_ℂ •
            hardySubmodule.orthogonalProjectionOnto (star ψ • fourierBasis (T := 1) (-1))⟫_ℂ := by
          rw [hardy_inner_sub_right, hardy_inner_smul_right]
          exact congrArg₂ (· - _ * ·) (inner_mul_shift_starProjection_hardyOrth ψ f g)
            (inner_mul_shift_hardyBasis_zero ψ g)

/-- Backward-shift commutator identity (`arXiv:2205.09105`, Section 3, eq. (\ref{ii})):
$S^* H_\psi^* H_\psi f - H_\psi^* H_\psi S^* f =
-\langle z \psi S^* f, 1 \rangle P_+(\bar{\psi} \bar{z}) +
\langle f, 1 \rangle S^* H_\psi^* H_\psi 1$. -/
theorem commutator_backwardShift_adjoint_hankel_hankel
    (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (f : HardySpace) :
    hardyBackwardShift (((hankel ψ)†) (hankel ψ f)) -
        ((hankel ψ)†) (hankel ψ (hardyBackwardShift f)) =
      -(⟪(hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
          fourierLp (T := 1) ∞ 1 •
            (ψ • (hardyBackwardShift f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))))⟫_ℂ •
          hardySubmodule.orthogonalProjectionOnto (star ψ • fourierBasis (T := 1) (-1))) +
        ⟪hardyBasis 0, f⟫_ℂ •
          hardyBackwardShift (((hankel ψ)†) (hankel ψ (hardyBasis 0))) := by
  let A : HardySpace →L[ℂ] HardySpace := hardyBackwardShift ∘L (hankel ψ)† ∘L hankel ψ
  have hstar : A (hardyShift (hardyBackwardShift f)) = _ :=
    backwardShift_adjoint_hankel_hankel_shift ψ (hardyBackwardShift f)
  have hsplit : A (hardyShift (hardyBackwardShift f)) =
      A f - ⟪hardyBasis 0, f⟫_ℂ • A (hardyBasis 0) := by
    rw [eq_sub_of_add_eq (hardyShift_hardyBackwardShift_add f),
      ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul]
  change A f - ((hankel ψ)†) (hankel ψ (hardyBackwardShift f)) =
    _ + ⟪hardyBasis 0, f⟫_ℂ • A (hardyBasis 0)
  rw [hsplit] at hstar
  have hrearr : A f - ((hankel ψ)†) (hankel ψ (hardyBackwardShift f)) =
      (A f - ⟪hardyBasis 0, f⟫_ℂ • A (hardyBasis 0) -
        ((hankel ψ)†) (hankel ψ (hardyBackwardShift f))) +
      ⟪hardyBasis 0, f⟫_ℂ • A (hardyBasis 0) := by abel
  rw [hrearr, hstar]; abel

/-- Equivalence between $M \not\perp 1$ and the existence of a function in $M$ not vanishing at
$0$. -/
theorem exists_diskFunction_zero_ne_zero_iff_not_le_orthogonal_one
    (M : Submodule ℂ HardySpace) :
    (∃ h ∈ M, h.diskFunction 0 ≠ 0) ↔ ¬ (M ≤ (ℂ ∙ hardyBasis 0)ᗮ) := by
  constructor
  · rintro ⟨h, hh_mem, hh0⟩ hle
    exact hh0 (inner_hardyBasis_zero_eq_diskFunction_zero h ▸
      (Submodule.mem_orthogonal _ _).mp (hle hh_mem) (hardyBasis 0)
        (Submodule.mem_span_singleton_self _))
  · intro hnot; by_contra hall; push Not at hall; apply hnot
    intro h hh_mem; rw [Submodule.mem_orthogonal]; intro u hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    rw [hardy_inner_smul_left, inner_hardyBasis_zero_eq_diskFunction_zero, hall h hh_mem, mul_zero]

private lemma fourierLp_one_smul_mul_backwardShift (ψ : LInfT) {f : HardySpace}
    (hf0 : f.diskFunction 0 = 0) :
    fourierLp (T := 1) ∞ 1 • (ψ • (hardyBackwardShift f : L2T)) = ψ • (f : L2T) := by
  rw [smul_comm_lp, ← TauCeti.coe_hardyShift_apply, hardyShift_hardyBackwardShift_eq_self hf0]

/-- Orthogonality relation (`arXiv:2205.09105`, Section 3, lines 516–527): if $s > 0$ is a
singular value of $H_\psi$ with $E_s^+(H_\psi) \not\perp 1$, then every $f \in E_s^+(H_\psi)$
vanishing at $0$ satisfies $\langle \psi f, 1 \rangle = 0$. -/
theorem inner_one_mul_eq_zero_of_mem_schmidtPlus
    {ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {s : ℝ} (hs : IsSingularValue ψ s)
    (hnot : ∃ h ∈ schmidtPlus ψ s, h.diskFunction 0 ≠ 0)
    {f : HardySpace} (hf : f ∈ schmidtPlus ψ s) (hf0 : f.diskFunction 0 = 0) :
    ⟪(hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
      ψ • (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))⟫_ℂ = 0 := by
  let H := hankel ψ; let Hs := H†
  have hcomm : hardyBackwardShift (Hs (H f)) - Hs (H (hardyBackwardShift f)) =
      -(⟪(hardyBasis 0 : L2T), ψ • (f : L2T)⟫_ℂ •
        hardySubmodule.orthogonalProjectionOnto (star ψ • fourierBasis (T := 1) (-1))) := by
    have hc := commutator_backwardShift_adjoint_hankel_hankel ψ f
    change hardyBackwardShift (Hs (H f)) - Hs (H (hardyBackwardShift f)) =
      -(⟪(hardyBasis 0 : L2T), fourierLp (T := 1) ∞ 1 • (ψ • (hardyBackwardShift f : L2T))⟫_ℂ •
        hardySubmodule.orthogonalProjectionOnto (star ψ • fourierBasis (T := 1) (-1))) +
      ⟪hardyBasis 0, f⟫_ℂ • hardyBackwardShift (Hs (H (hardyBasis 0))) at hc
    rwa [fourierLp_one_smul_mul_backwardShift ψ hf0,
      inner_hardyBasis_zero_eq_diskFunction_zero, hf0, zero_smul, add_zero] at hc
  have hprod_zero : ∀ h ∈ schmidtPlus ψ s, ⟪(hardyBasis 0 : L2T), ψ • (f : L2T)⟫_ℂ *
      ⟪h, hardySubmodule.orthogonalProjectionOnto (star ψ • fourierBasis (T := 1) (-1))⟫_ℂ = 0 := by
    intro h hh
    have hsub : ⟪h, Hs (H (hardyBackwardShift f))⟫_ℂ =
        ((s ^ 2 : ℝ) : ℂ) * ⟪h, hardyBackwardShift f⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_left,
        mem_schmidtPlus_iff.mp hh, hardy_inner_smul_left, Complex.conj_ofReal]
    have hzero : ⟪h, hardyBackwardShift (Hs (H f)) - Hs (H (hardyBackwardShift f))⟫_ℂ = 0 := by
      rw [hardy_inner_sub_right, mem_schmidtPlus_iff.mp hf, ContinuousLinearMap.map_smul,
        hardy_inner_smul_right, hsub, sub_self]
    rwa [hcomm, hardy_inner_neg_right, hardy_inner_smul_right, neg_eq_zero] at hzero
  obtain ⟨h, hh_mem, hh0⟩ := hnot
  have hg_mem : H h ∈ schmidtMinus ψ s := by
    rw [mem_schmidtMinus_iff]; change H (Hs (H h)) = ((s ^ 2 : ℝ) : ℂ) • H h
    rw [mem_schmidtPlus_iff.mp hh_mem, ContinuousLinearMap.map_smul]
  have hh₁_mem : hankelConjToHardy (H h) ∈ schmidtPlus ψ s :=
    (mem_schmidtMinus_iff_hankelConjToHardy_mem_schmidtPlus ψ s (H h)).mp hg_mem
  have hinner_ne : ⟪hankelConjToHardy (H h),
      hardySubmodule.orthogonalProjectionOnto (star ψ • fourierBasis (T := 1) (-1))⟫_ℂ ≠ 0 := by
    rw [← hankelConjToHardy_hankel_hardyBasis_zero, inner_hankelConjToHardy,
      ← ContinuousLinearMap.adjoint_inner_right, mem_schmidtPlus_iff.mp hh_mem,
      hardy_inner_smul_right, inner_hardyBasis_zero_eq_diskFunction_zero]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (isSingularValue_iff.mp hs).1).ne')
      hh0
  exact (mul_eq_zero.mp (hprod_zero _ hh₁_mem)).resolve_right hinner_ne

/-! ### Theorem 4 (Lines 468–530) -/

/-- **Theorem 4** (`arXiv:2205.09105`, Section 3): If $s > 0$ is a singular value of $H_\psi$ and
$E_s^+(H_\psi) \not\perp 1$, then $E_s^+(H_\psi)$ is a nearly $S^*$-invariant subspace of $H^2$. -/
theorem isNearlyBackwardShiftInvariant_schmidtPlus
    {ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {s : ℝ} (hs : IsSingularValue ψ s)
    (hnot : ∃ h ∈ schmidtPlus ψ s, h.diskFunction 0 ≠ 0) :
    IsNearlyBackwardShiftInvariant (schmidtPlus ψ s) := by
  rw [isNearlyBackwardShiftInvariant_iff]; refine ⟨isClosed_schmidtPlus ψ s, fun f hf hf0 ↦ ?_⟩
  rw [mem_schmidtPlus_iff]; let H := hankel ψ; let Hs := H†
  have hstar := backwardShift_adjoint_hankel_hankel_shift ψ (hardyBackwardShift f)
  change hardyBackwardShift (Hs (H (hardyShift (hardyBackwardShift f)))) =
    Hs (H (hardyBackwardShift f)) - ⟪(hardyBasis 0 : L2T),
      fourierLp (T := 1) ∞ 1 • (ψ • (hardyBackwardShift f : L2T))⟫_ℂ •
      hardySubmodule.orthogonalProjectionOnto (star ψ • fourierBasis (T := 1) (-1)) at hstar
  have hf' : Hs (H f) = ((s ^ 2 : ℝ) : ℂ) • f := mem_schmidtPlus_iff.mp hf
  rw [hardyShift_hardyBackwardShift_eq_self hf0, fourierLp_one_smul_mul_backwardShift ψ hf0,
    inner_one_mul_eq_zero_of_mem_schmidtPlus hs hnot hf hf0, zero_smul, sub_zero, hf',
    ContinuousLinearMap.map_smul] at hstar
  exact hstar.symm

/-! ### Shift-Power Factorization Remark and Theorem 5 (Lines 532–582) -/

/-- Remark (`arXiv:2205.09105`, Section 3, line 532): For any singular value $s > 0$ of $H_\psi$,
there exist $n \in \mathbb{N}$ and a subspace $N \subseteq H^2$ with $N \not\perp 1$ such that
$E_s^+(H_\psi) = S^n N$. -/
theorem exists_shift_pow_factorization_schmidtPlus
    {ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {s : ℝ} (hs : IsSingularValue ψ s) :
    ∃ (n : ℕ) (N : Submodule ℂ HardySpace), (∃ h ∈ N, h.diskFunction 0 ≠ 0) ∧
      schmidtPlus ψ s =
        N.map ((hardyShift ^ n : HardySpace →L[ℂ] HardySpace) : HardySpace →ₗ[ℂ] HardySpace) := by
  classical
  obtain ⟨f₀, hf₀_mem, hf₀_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (isSingularValue_iff.mp hs).2
  have hex : ∃ k : ℕ, ∃ f ∈ schmidtPlus ψ s, hardyBasis.repr f k ≠ 0 := by
    by_contra hall; push Not at hall; apply hf₀_ne; apply hardyBasis.repr.injective; ext k
    simpa only [map_zero, lp.coeFn_zero, Pi.zero_apply] using hall k f₀ hf₀_mem
  let n : ℕ := Nat.find hex
  have hn_min : ∀ k < n, ∀ f ∈ schmidtPlus ψ s, hardyBasis.repr f k = 0 := fun k hkn f hf ↦ by
    by_contra hne; exact Nat.find_min hex hkn ⟨f, hf, hne⟩
  let N : Submodule ℂ HardySpace := (schmidtPlus ψ s).comap
    ((hardyShift ^ n : HardySpace →L[ℂ] HardySpace) : HardySpace →ₗ[ℂ] HardySpace)
  refine ⟨n, N, ?_, le_antisymm ?_ fun _ ⟨g, hg, h⟩ ↦ h ▸ hg⟩
  · obtain ⟨f, hf_mem, hf_n⟩ := Nat.find_spec hex
    refine ⟨(hardyBackwardShift ^ n) f, ?_, ?_⟩
    · change (hardyShift ^ n) ((hardyBackwardShift ^ n) f) ∈ schmidtPlus ψ s
      rwa [hardyShift_pow_hardyBackwardShift_pow_eq_self n (fun k hk ↦ hn_min k hk f hf_mem)]
    · rw [← inner_hardyBasis_zero_eq_diskFunction_zero, ← HilbertBasis.repr_apply_apply,
        hardyBasis_repr_hardyBackwardShift_pow, zero_add]; exact hf_n
  · intro f hf
    have hrec := hardyShift_pow_hardyBackwardShift_pow_eq_self n (fun k hk ↦ hn_min k hk f hf)
    exact ⟨(hardyBackwardShift ^ n) f,
      by change (hardyShift ^ n) _ ∈ schmidtPlus ψ s; rwa [hrec], hrec⟩

private lemma inner_mul_hardyBasis_hankel_backwardShift_eq_zero
    {ψ : LInfT} {f : HardySpace} (hf0 : f.diskFunction 0 = 0)
    (hzero : ⟪(hardyBasis 0 : L2T), ψ • (f : L2T)⟫_ℂ = 0)
    (j : ℕ) (hcalc0 : ⟪(hankel ψ (hardyBasis (j + 1)) : L2T), ψ • (f : L2T)⟫_ℂ = 0) :
    ⟪ψ • (hardyBasis j : L2T), (hankel ψ (hardyBackwardShift f) : L2T)⟫_ℂ = 0 := by
  have hzSf := fourierLp_one_smul_mul_backwardShift ψ hf0
  have hzm1_f : fourierLp (T := 1) ∞ (-1) • (ψ • (f : L2T)) = ψ • (hardyBackwardShift f : L2T) := by
    rw [← hzSf, TauCeti.fourierLp_smul_fourierLp_smul, neg_add_cancel, TauCeti.fourierLp_zero_smul]
  have horth_ek : fourierLp (T := 1) ∞ (-1) • (hankel ψ (hardyBasis (j + 1)) : L2T) ∈
      hardySubmoduleᗮ :=
    fourierLp_neg_one_smul_mem_hardySubmodule_orthogonal (hankel ψ (hardyBasis (j + 1))).2
  have hcalc1 : ⟪fourierLp (T := 1) ∞ (-1) • (hankel ψ (hardyBasis (j + 1)) : L2T),
      (hankel ψ (hardyBackwardShift f) : L2T)⟫_ℂ = 0 := by
    have hunit : ⟪fourierLp (T := 1) ∞ (-1) • (hankel ψ (hardyBasis (j + 1)) : L2T),
        fourierLp (T := 1) ∞ (-1) • (ψ • (f : L2T))⟫_ℂ = 0 := by
      rw [inner_fourierLp_smul_left, neg_neg, TauCeti.fourierLp_smul_fourierLp_smul,
        add_neg_cancel, TauCeti.fourierLp_zero_smul, hcalc0]
    rw [hzm1_f] at hunit
    rwa [TauCeti.coe_hankel_apply ψ (hardyBackwardShift f), inner_sub_right,
      inner_starProjection_hardy_right_eq_zero horth_ek, sub_zero]
  have hsplit_ek : fourierLp (T := 1) ∞ (-1) • (hankel ψ (hardyBasis (j + 1)) : L2T) =
      ψ • (hardyBasis j : L2T) - fourierLp (T := 1) ∞ (-1) •
        hardySubmodule.starProjection (ψ • (hardyBasis (j + 1) : L2T)) := by
    rw [TauCeti.coe_hankel_apply, ← Lp.multiplicationOperator_apply, map_sub,
      Lp.multiplicationOperator_apply, Lp.multiplicationOperator_apply]; congr 1
    rw [smul_comm_lp, TauCeti.coe_hardyBasis, TauCeti.coe_hardyBasis,
      TauCeti.fourierLp_smul_fourierBasis, show (-1 : ℤ) + ((j + 1 : ℕ) : ℤ) = (j : ℤ) by omega]
  have hterm2 : ⟪fourierLp (T := 1) ∞ (-1) •
        hardySubmodule.starProjection (ψ • (hardyBasis (j + 1) : L2T)),
      (hankel ψ (hardyBackwardShift f) : L2T)⟫_ℂ = 0 := by
    have hcoe : (hankel ψ (hardyBackwardShift f) : L2T) =
        hardySubmoduleᗮ.starProjection (ψ • (hardyBackwardShift f : L2T)) := by
      rw [TauCeti.coe_hankel_apply, Submodule.starProjection_orthogonal_val]
    rw [inner_fourierLp_smul_left, neg_neg, hcoe, Submodule.inner_starProjection_left_eq_right,
      starProjection_hardy_fourierLp_one_smul_starProjection_hardyOrth, hzSf, hzero, zero_smul,
      inner_zero_right]
  rwa [hsplit_ek, inner_sub_left, hterm2, sub_zero] at hcalc1

/-- **Theorem 5** (`arXiv:2205.09105`, Section 3): If $s > 0$ is a singular value of $H_\psi$ and
$E_s^+(H_\psi) = S^n N$ where $N \not\perp 1$, then $N$ is a nearly $S^*$-invariant subspace of
$H^2$. -/
theorem isNearlyBackwardShiftInvariant_of_schmidtPlus_eq_shift_pow_map
    {ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {s : ℝ}
    (hs : IsSingularValue ψ s) (n : ℕ) (N : Submodule ℂ HardySpace)
    (hEq : schmidtPlus ψ s =
      N.map ((hardyShift ^ n : HardySpace →L[ℂ] HardySpace) : HardySpace →ₗ[ℂ] HardySpace))
    (hnot : ∃ h ∈ N, h.diskFunction 0 ≠ 0) :
    IsNearlyBackwardShiftInvariant N := by
  have hmem_N_iff : ∀ g : HardySpace, g ∈ N ↔ (hardyShift ^ n) g ∈ schmidtPlus ψ s := fun g ↦ by
    rw [hEq, Submodule.mem_map]
    exact ⟨fun hg ↦ ⟨g, hg, rfl⟩, fun ⟨y, hy, heq⟩ ↦
      (Function.LeftInverse.injective (hardyBackwardShift_pow_hardyShift_pow n) heq) ▸ hy⟩
  have hN_closed : IsClosed (N : Set HardySpace) := by
    have hset : (N : Set HardySpace) =
        (hardyShift ^ n : HardySpace →L[ℂ] HardySpace) ⁻¹' (schmidtPlus ψ s : Set HardySpace) :=
      Set.ext hmem_N_iff
    exact hset ▸ (isClosed_schmidtPlus ψ s).preimage (hardyShift ^ n).continuous
  cases n with
  | zero =>
    have hNEq : schmidtPlus ψ s = N := by
      ext g; simpa only [pow_zero, one_apply_eq_self] using (hmem_N_iff g).symm
    rw [← hNEq] at hnot ⊢; exact isNearlyBackwardShiftInvariant_schmidtPlus hs hnot
  | succ m =>
    rw [isNearlyBackwardShiftInvariant_iff]; refine ⟨hN_closed, fun f₁ hf₁ hf₁0 ↦ ?_⟩
    let f : HardySpace := (hardyShift ^ (m + 1)) f₁
    have hf_mem : f ∈ schmidtPlus ψ s := (hmem_N_iff f₁).mp hf₁
    have hshift_back : (hardyShift ^ (m + 1)) (hardyBackwardShift f₁) = hardyBackwardShift f := by
      rw [pow_succ, mul_apply_eq_comp, hardyShift_hardyBackwardShift_eq_self hf₁0,
        ← DeBrangesRovnyak.hardyBackwardShift_hardyShift ((hardyShift ^ m) f₁)]
      dsimp only [f]; rw [pow_succ', mul_apply_eq_comp]
    have hf_vanish : ∀ k ≤ m + 1, hardyBasis.repr f k = 0 := fun k hk ↦ by
      dsimp only [f]; rw [hardyBasis_repr_hardyShift_pow]
      split_ifs with hlt
      · rfl
      · rw [show k = m + 1 by omega, Nat.sub_self, HilbertBasis.repr_apply_apply,
          inner_hardyBasis_zero_eq_diskFunction_zero, hf₁0]
    have hf0 : f.diskFunction 0 = 0 := by
      rw [← inner_hardyBasis_zero_eq_diskFunction_zero, ← HilbertBasis.repr_apply_apply]
      exact hf_vanish 0 (Nat.zero_le _)
    let ψ' : LInfT := fourierLp (T := 1) ∞ ((m + 1 : ℕ) : ℤ) * ψ
    have hN_le : N ≤ schmidtPlus ψ' s := fun g hg ↦
      mem_schmidtPlus_mul_of_isInnerMultiplier
        (TauCeti.isInnerMultiplier_fourierLp_natCast (m + 1))
        (by rw [← TauCeti.hardyShift_pow]; exact (hmem_N_iff g).mp hg)
    have hnot' : ∃ h ∈ schmidtPlus ψ' s, h.diskFunction 0 ≠ 0 :=
      let ⟨h₀, hh₀_mem, hh₀_ne⟩ := hnot; ⟨h₀, hN_le hh₀_mem, hh₀_ne⟩
    have hs' : IsSingularValue ψ' s := by
      rw [isSingularValue_iff]; refine ⟨(isSingularValue_iff.mp hs).1, fun hbot ↦ ?_⟩
      obtain ⟨h₀, hh₀_mem, hh₀_ne⟩ := hnot'; rw [hbot, Submodule.mem_bot] at hh₀_mem
      exact hh₀_ne (by rw [hh₀_mem, ← inner_hardyBasis_zero_eq_diskFunction_zero, inner_zero_right])
    have hf₁_back : hardyBackwardShift f₁ ∈ schmidtPlus ψ' s :=
      (isNearlyBackwardShiftInvariant_iff.mp
        (isNearlyBackwardShiftInvariant_schmidtPlus hs' hnot')).2 f₁ (hN_le hf₁) hf₁0
    have hzero : ⟪(hardyBasis 0 : L2T), ψ • (f : L2T)⟫_ℂ = 0 := by
      have hz := inner_one_mul_eq_zero_of_mem_schmidtPlus hs' hnot' (hN_le hf₁) hf₁0
      have hmul : ψ' • (f₁ : L2T) = ψ • (f : L2T) := by
        dsimp only [ψ', f]; rw [mul_comm, ← smul_smul_lp,
          ← TauCeti.coe_toeplitz_fourierLp_natCast_apply, ← TauCeti.hardyShift_pow]
      rwa [hmul] at hz
    let h : HardySpace := ((hankel ψ)†) (hankel ψ (hardyBackwardShift f))
    have hh_vanish : ∀ j < m + 1, hardyBasis.repr h j = 0 := fun j hj ↦ by
      have hcalc0 : ⟪(hankel ψ (hardyBasis (j + 1)) : L2T), ψ • (f : L2T)⟫_ℂ = 0 := by
        have h1 : ⟪hardyBasis (j + 1), ((hankel ψ)†) (hankel ψ f)⟫_ℂ = 0 := by
          rw [mem_schmidtPlus_iff.mp hf_mem, hardy_inner_smul_right,
            ← HilbertBasis.repr_apply_apply, hf_vanish (j + 1) (by omega), mul_zero]
        rw [ContinuousLinearMap.adjoint_inner_right] at h1
        change ⟪(hankel ψ (hardyBasis (j + 1)) : L2T), (hankel ψ f : L2T)⟫_ℂ = 0 at h1
        rwa [TauCeti.coe_hankel_apply ψ f, inner_sub_right,
          inner_starProjection_hardy_right_eq_zero (hankel ψ (hardyBasis (j + 1))).2,
          sub_zero] at h1
      have hl2 := inner_mul_hardyBasis_hankel_backwardShift_eq_zero hf0 hzero j hcalc0
      rw [HilbertBasis.repr_apply_apply]; dsimp only [h]
      rw [ContinuousLinearMap.adjoint_inner_right]
      change ⟪(hankel ψ (hardyBasis j) : L2T), (hankel ψ (hardyBackwardShift f) : L2T)⟫_ℂ = 0
      rw [TauCeti.coe_hankel_apply ψ (hardyBasis j), inner_sub_left, hl2, zero_sub, neg_eq_zero]
      exact (Submodule.mem_orthogonal _ _).mp (hankel ψ (hardyBackwardShift f)).2 _
        (Submodule.starProjection_apply_mem _ _)
    have hback_h : ((hankel ψ')†) (hankel ψ' (hardyBackwardShift f₁)) =
        (hardyBackwardShift ^ (m + 1)) h := by
      apply ext_inner_left ℂ; intro g
      calc ⟪g, ((hankel ψ')†) (hankel ψ' (hardyBackwardShift f₁))⟫_ℂ
          = ⟪hankel ψ' g, hankel ψ' (hardyBackwardShift f₁)⟫_ℂ :=
              ContinuousLinearMap.adjoint_inner_right (hankel ψ') g _
        _ = ⟪hankel ψ ((hardyShift ^ (m + 1)) g), hankel ψ (hardyBackwardShift f)⟫_ℂ := by
              rw [hankel_hardyShift_pow_eq_hankel_mul, hankel_hardyShift_pow_eq_hankel_mul,
                hshift_back]
        _ = ⟪(hardyShift ^ (m + 1)) g, h⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_right (hankel ψ) _ _).symm
        _ = ⟪g, (hardyBackwardShift ^ (m + 1)) h⟫_ℂ := inner_hardyShift_pow_left (m + 1) g h
    have happly := congrArg (hardyShift ^ (m + 1))
      ((mem_schmidtPlus_iff.mp hf₁_back).symm.trans hback_h)
    rw [ContinuousLinearMap.map_smul, hshift_back,
      hardyShift_pow_hardyBackwardShift_pow_eq_self (m + 1) hh_vanish] at happly
    exact (hmem_N_iff (hardyBackwardShift f₁)).mpr
      (hshift_back ▸ mem_schmidtPlus_iff.mpr happly.symm)

/-! ### Intended-Domain Non-Vacuity Witnesses -/

private lemma orth_inner_add_left (x y z : ↥hardySubmoduleᗮ) :
    ⟪x + y, z⟫_ℂ = ⟪x, z⟫_ℂ + ⟪y, z⟫_ℂ := inner_add_left (x : L2T) (y : L2T) (z : L2T)
private lemma orth_inner_smul_left (x y : ↥hardySubmoduleᗮ) (c : ℂ) :
    ⟪c • x, y⟫_ℂ = starRingEnd ℂ c * ⟪x, y⟫_ℂ := inner_smul_left (x : L2T) (y : L2T) c

private lemma hardyBasis_repr_hardyBasis (j k : ℕ) :
    hardyBasis.repr (hardyBasis j) k = if k = j then 1 else 0 := by
  rw [HilbertBasis.repr_apply_apply, orthonormal_iff_ite.mp hardyBasis.orthonormal]
private lemma negativeHardyBasis_repr_negativeHardyBasis (j r : ℕ) :
    negativeHardyBasis.repr (negativeHardyBasis j) r = if r = j then 1 else 0 := by
  rw [HilbertBasis.repr_apply_apply, orthonormal_iff_ite.mp negativeHardyBasis.orthonormal]

private lemma negativeHardyBasis_repr_hankel_fourierLp_neg (m : ℕ) (f : HardySpace) (r : ℕ) :
    negativeHardyBasis.repr (hankel (fourierLp (T := 1) ∞ (-(m : ℤ))) f) r =
      if r < m then hardyBasis.repr f (m - 1 - r) else 0 := by
  rw [TauCeti.negativeHardyBasis_repr, TauCeti.coe_hankel_apply,
    ← Submodule.starProjection_orthogonal_val,
    fourierCoeff_starProjection_hardyOrth_of_neg _ (by omega : -(r : ℤ) - 1 < 0),
    TauCeti.fourierCoeff_fourierLp_smul]
  split_ifs with hrm
  · rw [show -(r : ℤ) - 1 - -(m : ℤ) = ((m - 1 - r : ℕ) : ℤ) by omega, TauCeti.hardyBasis_repr]
  · exact TauCeti.HardySpace.fourierCoeff_eq_zero f (by omega)

private lemma hankel_fourierLp_neg_hardyBasis (m j : ℕ) :
    hankel (fourierLp (T := 1) ∞ (-(m : ℤ))) (hardyBasis j) =
      if j < m then negativeHardyBasis (m - 1 - j) else 0 := by
  apply negativeHardyBasis.repr.injective; ext r
  rw [negativeHardyBasis_repr_hankel_fourierLp_neg, hardyBasis_repr_hardyBasis]
  by_cases hjm : j < m
  · simp only [hjm, ↓reduceIte, negativeHardyBasis_repr_negativeHardyBasis]
    split_ifs <;> first | rfl | omega
  · simp only [hjm, ↓reduceIte, map_zero, lp.coeFn_zero, Pi.zero_apply]
    split_ifs <;> first | rfl | omega

/-- Intended-domain witness for Theorems 2 and 4: for $\psi(z) = z^{-2}$, $s = 1 = \|H_\psi\|$ is
a singular value with two-dimensional Schmidt space containing both $e_0$ and $e_1$. -/
theorem witness_singularValue_norm_eq :
    let ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := fourierLp (T := 1) ∞ (-2)
    IsSingularValue ψ 1 ∧ ‖hankel ψ‖ = 1 ∧
      hardyBasis 0 ∈ schmidtPlus ψ 1 ∧ hardyBasis 1 ∈ schmidtPlus ψ 1 := by
  dsimp only; set ψ : LInfT := fourierLp (T := 1) ∞ (-2)
  have hh : ∀ j, hankel ψ (hardyBasis j) = if j < 2 then negativeHardyBasis (1 - j) else 0 :=
    hankel_fourierLp_neg_hardyBasis 2
  have hmem : ∀ j < 2, hardyBasis j ∈ schmidtPlus ψ 1 := fun j hj ↦ by
    rw [mem_schmidtPlus_iff]; apply hardyBasis.repr.injective; ext k
    rw [HilbertBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right, map_smul,
      one_pow, Complex.ofReal_one]
    change ⟪hankel ψ (hardyBasis k), hankel ψ (hardyBasis j)⟫_ℂ =
      1 * hardyBasis.repr (hardyBasis j) k
    rw [one_mul, hardyBasis_repr_hardyBasis, hh k, hh j]
    simp only [hj, ↓reduceIte]
    by_cases hk : k < 2
    · simp only [hk, ↓reduceIte, orthonormal_iff_ite.mp negativeHardyBasis.orthonormal]
      split_ifs <;> first | rfl | omega
    · simp only [hk, ↓reduceIte, inner_zero_left, show k ≠ j by omega]
  have h0_mem : hardyBasis 0 ∈ schmidtPlus ψ 1 := hmem 0 (by omega)
  have hnorm_le : ‖hankel ψ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul]
    calc ‖hankel ψ f‖ = ‖hardySubmoduleᗮ.orthogonalProjectionOnto (ψ • (f : L2T))‖ := by
            rw [TauCeti.hankel_apply]
            simp only [comp_apply, Submodule.subtypeL_apply, Lp.multiplicationOperator_apply]
      _ ≤ ‖ψ • (f : L2T)‖ := hardySubmoduleᗮ.norm_orthogonalProjectionOnto_apply_le _
      _ = ‖f‖ := by
            rw [← Lp.multiplicationOperator_apply,
              Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
                (TauCeti.ae_norm_fourierLp_eq_one ∞ (-2))]; rfl
  have hnorm_ge : 1 ≤ ‖hankel ψ‖ := by
    have hle := (hankel ψ).le_opNorm (hardyBasis 0)
    have hh0 : hankel ψ (hardyBasis 0) = negativeHardyBasis 1 := by simp [hh 0]
    rw [hh0, negativeHardyBasis.orthonormal.1 1, hardyBasis.orthonormal.1 0, mul_one] at hle
    exact hle
  rw [isSingularValue_iff]
  refine ⟨⟨zero_lt_one, fun hbot ↦ ?_⟩, le_antisymm hnorm_le hnorm_ge, h0_mem, hmem 1 (by omega)⟩
  rw [hbot, Submodule.mem_bot] at h0_mem
  have h1 := congrArg norm h0_mem
  rw [hardyBasis.orthonormal.1 0, norm_zero] at h1; norm_num at h1

private lemma negativeHardyBasis_repr_hankel_witness (g : HardySpace) (r : ℕ) :
    negativeHardyBasis.repr
        (hankel ((2 : ℂ) • fourierLp (T := 1) ∞ (-3) + fourierLp (T := 1) ∞ (-1)) g) r =
      match r with
      | 0 => 2 * hardyBasis.repr g 2 + hardyBasis.repr g 0
      | 1 => 2 * hardyBasis.repr g 1
      | 2 => 2 * hardyBasis.repr g 0
      | _ + 3 => 0 := by
  rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, add_apply, smul_apply,
    map_add, map_smul]
  change (2 : ℂ) * negativeHardyBasis.repr (hankel (fourierLp (T := 1) ∞ (-(3 : ℕ))) g) r +
    negativeHardyBasis.repr (hankel (fourierLp (T := 1) ∞ (-(1 : ℕ))) g) r = _
  rw [negativeHardyBasis_repr_hankel_fourierLp_neg 3 g r,
    negativeHardyBasis_repr_hankel_fourierLp_neg 1 g r]
  match r with | 0 | 1 | 2 | _ + 3 => simp

private lemma repr_adjoint_hankel_witness_symbol (f : HardySpace) (k : ℕ) :
    let ψ : LInfT := (2 : ℂ) • fourierLp (T := 1) ∞ (-3) + fourierLp (T := 1) ∞ (-1)
    hardyBasis.repr (((hankel ψ)†) (hankel ψ f)) k =
      match k with
      | 0 => 5 * hardyBasis.repr f 0 + 2 * hardyBasis.repr f 2
      | 1 => 4 * hardyBasis.repr f 1
      | 2 => 2 * hardyBasis.repr f 0 + 4 * hardyBasis.repr f 2
      | _ + 3 => 0 := by
  dsimp only; set ψ : LInfT := (2 : ℂ) • fourierLp (T := 1) ∞ (-3) + fourierLp (T := 1) ∞ (-1)
  have hval : hankel ψ (hardyBasis k) =
      (2 : ℂ) • (if k < 3 then negativeHardyBasis (2 - k) else 0) +
        (if k < 1 then negativeHardyBasis (0 - k) else 0) := by
    change hankel ((2 : ℂ) • fourierLp (T := 1) ∞ (-3) + fourierLp (T := 1) ∞ (-1)) _ = _
    rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, add_apply, smul_apply]
    exact congrArg₂ (fun a b ↦ (2 : ℂ) • a + b)
      (hankel_fourierLp_neg_hardyBasis 3 k) (hankel_fourierLp_neg_hardyBasis 1 k)
  have hb : ∀ r, ⟪negativeHardyBasis r, hankel ψ f⟫_ℂ = negativeHardyBasis.repr (hankel ψ f) r :=
    fun r ↦ (HilbertBasis.repr_apply_apply negativeHardyBasis (hankel ψ f) r).symm
  have h2c : starRingEnd ℂ (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  rw [HilbertBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right, hval]
  match k with
  | 0 =>
    simp only [Nat.reduceLT, ↓reduceIte, Nat.sub_zero]
    rw [orth_inner_add_left, orth_inner_smul_left, hb 2, hb 0,
      negativeHardyBasis_repr_hankel_witness f 2, negativeHardyBasis_repr_hankel_witness f 0, h2c]
    ring
  | 1 =>
    simp only [Nat.reduceLT, ↓reduceIte, lt_self_iff_false, add_zero]
    rw [orth_inner_smul_left, hb 1, negativeHardyBasis_repr_hankel_witness f 1, h2c]; ring
  | 2 =>
    simp only [Nat.reduceLT, ↓reduceIte, show ¬(2 < 1) by omega, add_zero, Nat.sub_self]
    rw [orth_inner_smul_left, hb 0, negativeHardyBasis_repr_hankel_witness f 0, h2c]; ring
  | m + 3 =>
    simp only [show ¬(m + 3 < 3) by omega, show ¬(m + 3 < 1) by omega, ↓reduceIte,
      smul_zero, add_zero, inner_zero_left]

/-- Intended-domain witness for Theorems 3 and 5: for $\psi(z) = 2 z^{-3} + z^{-1}$, $s = 2$ is a
strictly sub-maximal singular value ($2 < \|H_\psi\|$) whose Schmidt space factors as
$E_2^+(H_\psi) = S (\mathbb{C} \cdot 1)$ with $\mathbb{C} \cdot 1 \not\perp 1$. -/
theorem witness_schmidtPlus_shift_factor :
    let ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
      (2 : ℂ) • fourierLp (T := 1) ∞ (-3) + fourierLp (T := 1) ∞ (-1)
    IsSingularValue ψ 2 ∧ 2 < ‖hankel ψ‖ ∧
      (∃ h ∈ (ℂ ∙ hardyBasis 0), h.diskFunction 0 ≠ 0) ∧
      schmidtPlus ψ 2 = (ℂ ∙ hardyBasis 0).map
        ((hardyShift ^ 1 : HardySpace →L[ℂ] HardySpace) : HardySpace →ₗ[ℂ] HardySpace) := by
  dsimp only; set ψ : LInfT := (2 : ℂ) • fourierLp (T := 1) ∞ (-3) + fourierLp (T := 1) ∞ (-1)
  have h1_mem : hardyBasis 1 ∈ schmidtPlus ψ 2 := by
    rw [mem_schmidtPlus_iff]; apply hardyBasis.repr.injective; ext k
    rw [repr_adjoint_hankel_witness_symbol, map_smul]
    change _ = ((2 ^ 2 : ℝ) : ℂ) * hardyBasis.repr (hardyBasis 1) k
    rw [hardyBasis_repr_hardyBasis]
    match k with | 0 | 2 | _ + 3 => simp [hardyBasis_repr_hardyBasis] | 1 => norm_num
  have hEq : schmidtPlus ψ 2 = (ℂ ∙ hardyBasis 0).map
      ((hardyShift ^ 1 : HardySpace →L[ℂ] HardySpace) : HardySpace →ₗ[ℂ] HardySpace) := by
    ext f; rw [Submodule.mem_map]; constructor
    · intro hf
      have hcoord : ∀ k, hardyBasis.repr (((hankel ψ)†) (hankel ψ f)) k =
          4 * hardyBasis.repr f k := fun k ↦ by
        rw [mem_schmidtPlus_iff.mp hf, map_smul]
        change ((2 ^ 2 : ℝ) : ℂ) * hardyBasis.repr f k = _; norm_num
      have hc0 : hardyBasis.repr f 0 = 0 := by
        have h2 := hcoord 2; rw [repr_adjoint_hankel_witness_symbol f 2] at h2
        linear_combination (1 / 2 : ℂ) * h2
      have hc2 : hardyBasis.repr f 2 = 0 := by
        have h0 := hcoord 0; rw [repr_adjoint_hankel_witness_symbol f 0, hc0] at h0
        linear_combination (1 / 2 : ℂ) * h0
      refine ⟨hardyBasis.repr f 1 • hardyBasis 0,
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
      change (hardyShift ^ 1) (hardyBasis.repr f 1 • hardyBasis 0) = f
      rw [ContinuousLinearMap.map_smul, pow_one, TauCeti.hardyShift_hardyBasis]
      apply hardyBasis.repr.injective; ext k; rw [map_smul]
      change hardyBasis.repr f 1 * hardyBasis.repr (hardyBasis 1) k = hardyBasis.repr f k
      rw [hardyBasis_repr_hardyBasis]
      match k with
      | 0 => simp [hc0]
      | 1 => simp
      | 2 => simp [hc2]
      | m + 3 =>
        have hm := hcoord (m + 3); rw [repr_adjoint_hankel_witness_symbol f (m + 3)] at hm
        have hzm : hardyBasis.repr f (m + 3) = 0 := by linear_combination -(1 / 4 : ℂ) * hm
        simp [hzm]
    · rintro ⟨g, hg, rfl⟩; rcases Submodule.mem_span_singleton.mp hg with ⟨c, rfl⟩
      change (hardyShift ^ 1) (c • hardyBasis 0) ∈ schmidtPlus ψ 2
      rw [ContinuousLinearMap.map_smul, pow_one, TauCeti.hardyShift_hardyBasis]
      exact Submodule.smul_mem _ c h1_mem
  have hnorm_gt : 2 < ‖hankel ψ‖ := by
    have hsq : ‖hankel ψ (hardyBasis 0)‖ ^ 2 = 5 := by
      have hinner : ⟪hankel ψ (hardyBasis 0), hankel ψ (hardyBasis 0)⟫_ℂ = 5 := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← HilbertBasis.repr_apply_apply,
          repr_adjoint_hankel_witness_symbol (hardyBasis 0) 0,
          hardyBasis_repr_hardyBasis, hardyBasis_repr_hardyBasis]; norm_num
      exact_mod_cast (show ((‖hankel ψ (hardyBasis 0)‖ ^ 2 : ℝ) : ℂ) = 5 by
        simpa [Complex.ofReal_pow] using hinner)
    have hle := (hankel ψ).le_opNorm (hardyBasis 0)
    rw [hardyBasis.orthonormal.1 0, mul_one] at hle
    nlinarith [norm_nonneg (hankel ψ), norm_nonneg (hankel ψ (hardyBasis 0))]
  rw [isSingularValue_iff]
  refine ⟨⟨by norm_num, fun hbot ↦ ?_⟩, hnorm_gt,
    ⟨hardyBasis 0, Submodule.mem_span_singleton_self _, ?_⟩, hEq⟩
  · rw [hbot, Submodule.mem_bot] at h1_mem
    have h1 := congrArg norm h1_mem
    rw [hardyBasis.orthonormal.1 1, norm_zero] at h1; norm_num at h1
  · rw [← inner_hardyBasis_zero_eq_diskFunction_zero,
      orthonormal_iff_ite.mp hardyBasis.orthonormal 0 0]; simp

end Papers.arxiv_2205_09105
