module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolin Ren, Yang Zheng, Maryam Fazel, Na
   Li, "On Controller Reduction in Linear Quadratic Gaussian Control with Performance Bounds",
   arXiv:2211.16291 (v1), https://arxiv.org/abs/2211.16291. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16291.SISOModalPoles

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Minimal SISO Jordan-Block Poles and Closed-RHP Truncation Obstruction (`Erratum 2d`)

This module establishes the minimal-realization pole characterization for SISO Jordan blocks and
the `Erratum 2d` obstruction for `arxiv.tex` Section 5.2 (Theorem 3):

1. **`complexTransferMatrix_upperJordanBlock_num_eval`**: exact numerator representation
   `(C * (s I - J_r(μ))⁻¹ * B) default default = N(s) / (s - μ)^r` with nonvanishing numerator at
   `μ` for minimal blocks.
2. **`minimal_siso_jordan_block_has_pole`**: every Jordan-block eigenvalue `μ i₀` of a minimal SISO
   controller `(A_K, B_K, C_K)` is a genuine pole of `K`.
3. **`not_memRHInf_inv_one_add_of_truncated_nonneg_pole`** (`Erratum 2d`): truncating any
   closed-RHP Jordan mode `0 ≤ (μ i₀).re` from a minimal SISO stabilizing controller forces
   `(1 + X Δ)⁻¹` to have a pole at `μ i₀`, so `(1 + X Δ)⁻¹ ∉ RH_∞`.
-/

@[expose] public section

noncomputable section

open Complex Matrix Polynomial
open scoped Matrix

namespace Papers.arxiv_2211_16291

/-! ### Minimal SISO Jordan Poles and `Erratum 2d` -/

section JordanBlockPolesAndErratum2d

private noncomputable def upperJordanInvPoly (r : ℕ) (μ : ℂ) : Matrix (Fin r) (Fin r) ℂ[X] :=
  Matrix.of fun a b ↦
    if (a : ℕ) ≤ (b : ℕ) then (Polynomial.X - Polynomial.C μ) ^ (r - 1 - ((b : ℕ) - (a : ℕ)))
    else 0

private lemma smul_one_sub_upperJordan_mul_invPoly (r : ℕ) (μ : ℂ) :
    ((Polynomial.X : ℂ[X]) • (1 : Matrix (Fin r) (Fin r) ℂ[X]) -
        (Matrix.upperJordanBlock r μ).map Polynomial.C) *
      upperJordanInvPoly r μ =
      ((Polynomial.X - Polynomial.C μ) ^ r) • (1 : Matrix (Fin r) (Fin r) ℂ[X]) := by
  classical
  refine Matrix.ext fun a b ↦ ?_
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  set M_poly : Matrix (Fin r) (Fin r) ℂ[X] :=
    (Polynomial.X : ℂ[X]) • (1 : Matrix (Fin r) (Fin r) ℂ[X]) -
      (Matrix.upperJordanBlock r μ).map Polynomial.C
  have hM_diag : M_poly a a = Polynomial.X - Polynomial.C μ := by simp [M_poly]
  have hM_sup : ∀ {k : Fin r}, (k : ℕ) = (a : ℕ) + 1 → M_poly a k = -1 := fun {k} hk ↦ by
    have hne : a ≠ k := fun h ↦ by subst h; omega
    simp only [M_poly, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero,
      Matrix.map_apply, Matrix.upperJordanBlock_apply_superdiag r μ hk, Polynomial.C_1, zero_sub]
  have hM_else : ∀ k : Fin r, k ≠ a → (k : ℕ) ≠ (a : ℕ) + 1 → M_poly a k = 0 :=
    fun k hne hns ↦ by
      simp only [M_poly, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne.symm,
        smul_zero, Matrix.map_apply, Matrix.upperJordanBlock_apply_of_ne r μ hne.symm hns,
        Polynomial.C_0, sub_zero]
  by_cases hlast : (a : ℕ) + 1 = r
  · rw [Finset.sum_eq_single a]
    · rw [hM_diag]
      by_cases hab : a = b
      · subst hab
        simp only [upperJordanInvPoly, Matrix.of_apply, le_refl, ↓reduceIte, tsub_self,
          tsub_zero, mul_one]
        conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      · have hlt : (b : ℕ) < (a : ℕ) := by have ha := a.isLt; have hb := b.isLt; omega
        have hna : ¬ (a : ℕ) ≤ (b : ℕ) := not_le.mpr hlt
        simp only [upperJordanInvPoly, Matrix.of_apply, hna, ↓reduceIte, hab, mul_zero]
    · intro k _ hka
      have hns : (k : ℕ) ≠ (a : ℕ) + 1 := by have hk := k.isLt; omega
      rw [hM_else k hka hns, zero_mul]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · have hsucc : (a : ℕ) + 1 < r := by have ha := a.isLt; omega
    let k₁ : Fin r := ⟨(a : ℕ) + 1, hsucc⟩
    have hak₁ : k₁ ≠ a := fun h ↦ by simp [k₁, Fin.ext_iff] at h
    have hrest : ∑ k ∈ (Finset.univ.erase a).erase k₁,
        M_poly a k * upperJordanInvPoly r μ k b = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      have hk1 : (k : ℕ) ≠ (a : ℕ) + 1 := fun h ↦ hk.1 (Fin.ext h)
      rw [hM_else k hk.2.1 hk1, zero_mul]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase (Finset.univ.erase a) _
        (Finset.mem_erase.mpr ⟨hak₁, Finset.mem_univ k₁⟩),
      hrest, add_zero, hM_diag, hM_sup (rfl : (k₁ : ℕ) = (a : ℕ) + 1)]
    by_cases hab : a = b
    · subst hab
      have hnk : ¬ (k₁ : ℕ) ≤ (a : ℕ) := by simp [k₁]
      simp only [upperJordanInvPoly, Matrix.of_apply, le_refl, ↓reduceIte, tsub_self,
        tsub_zero, hnk, mul_zero, add_zero, mul_one]
      have ha_pos : 0 < r := by have := a.isLt; omega
      conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    · simp only [hab, ↓reduceIte, mul_zero]
      by_cases hlt : (b : ℕ) < (a : ℕ)
      · have hna : ¬ (a : ℕ) ≤ (b : ℕ) := not_le.mpr hlt
        have hnk : ¬ (k₁ : ℕ) ≤ (b : ℕ) := by simp [k₁]; omega
        simp only [upperJordanInvPoly, Matrix.of_apply, hna, ↓reduceIte, hnk, mul_zero, add_zero]
      · have hagt : (a : ℕ) < (b : ℕ) := lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hab)
        have hle_a : (a : ℕ) ≤ (b : ℕ) := hagt.le
        have hle_k : (k₁ : ℕ) ≤ (b : ℕ) := by simp [k₁]; omega
        simp only [upperJordanInvPoly, Matrix.of_apply, hle_a, ↓reduceIte, hle_k]
        have hpow_eq : r - 1 - ((b : ℕ) - (k₁ : ℕ)) = (r - 1 - ((b : ℕ) - (a : ℕ))) + 1 := by
          have hb := b.isLt
          simp only [k₁]; omega
        rw [hpow_eq, pow_succ', neg_one_mul, add_neg_cancel]

private lemma map_mul_hom_u {α β γ : Type*} [Fintype β] {R S : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] (f : R →+* S)
    (U : Matrix α β R) (V : Matrix β γ R) :
    (U * V).map f = U.map f * V.map f :=
  Matrix.ext fun a b ↦ by simp [Matrix.mul_apply, map_sum, map_mul]

/-- Exact numerator representation and value at `μ` for a single Jordan block's complex transfer
function `(C * (s I - J_r(μ))⁻¹ * B) default default = N(s) / (s - μ)^r` where
`N(μ) = C default 0 * B ⟨r - 1, _⟩ default`. -/
theorem complexTransferMatrix_upperJordanBlock_num_eval {m p : Type*} [Unique m] [Unique p]
    {r : ℕ} (hr : 0 < r) (μ : ℂ) (B : Matrix (Fin r) p ℂ) (C : Matrix m (Fin r) ℂ) :
    ∃ N : ℂ[X],
      complexTransferMatrix (Matrix.upperJordanBlock r μ) B C default default =
        algebraMap ℂ[X] (RatFunc ℂ) N /
          algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C μ) ^ r) ∧
      N.eval μ = C default ⟨0, hr⟩ * B ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ default := by
  classical
  set φ : ℂ[X] →+* RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ)
  set A := Matrix.upperJordanBlock r μ
  set M_poly : Matrix (Fin r) (Fin r) ℂ[X] :=
    (Polynomial.X : ℂ[X]) • (1 : Matrix (Fin r) (Fin r) ℂ[X]) - A.map Polynomial.C
  set M : Matrix (Fin r) (Fin r) (RatFunc ℂ) :=
    (RatFunc.X : RatFunc ℂ) • (1 : Matrix (Fin r) (Fin r) (RatFunc ℂ)) -
      A.map (algebraMap ℂ (RatFunc ℂ))
  have hM_eq : M = M_poly.map φ := Matrix.ext fun a b ↦ by
    by_cases hab : a = b <;> simp [M, M_poly, φ, hab, RatFunc.algebraMap_eq_C]
  have hpow0 : φ ((Polynomial.X - Polynomial.C μ) ^ r) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
  have hprod_rat : M * ((φ ((Polynomial.X - Polynomial.C μ) ^ r))⁻¹ •
      (upperJordanInvPoly r μ).map φ) = 1 := by
    rw [Matrix.mul_smul, hM_eq, ← map_mul_hom_u φ M_poly (upperJordanInvPoly r μ),
      smul_one_sub_upperJordan_mul_invPoly]
    refine Matrix.ext fun a b ↦ ?_
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        inv_mul_cancel₀ hpow0]
    · simp [hab]
  have hMinv : M⁻¹ = (φ ((Polynomial.X - Polynomial.C μ) ^ r))⁻¹ •
      (upperJordanInvPoly r μ).map φ :=
    Matrix.inv_eq_right_inv hprod_rat
  have hB : B.map (algebraMap ℂ (RatFunc ℂ)) = (B.map Polynomial.C).map φ :=
    Matrix.ext fun a b ↦ by simp [φ, RatFunc.algebraMap_eq_C]
  have hC : C.map (algebraMap ℂ (RatFunc ℂ)) = (C.map Polynomial.C).map φ :=
    Matrix.ext fun a b ↦ by simp [φ, RatFunc.algebraMap_eq_C]
  let N_mat : Matrix m p ℂ[X] := C.map Polynomial.C * upperJordanInvPoly r μ * B.map Polynomial.C
  refine ⟨N_mat default default, ?_, ?_⟩
  · rw [complexTransferMatrix_def]
    change (C.map (algebraMap ℂ (RatFunc ℂ)) * M⁻¹ *
      B.map (algebraMap ℂ (RatFunc ℂ))) default default = _
    rw [hMinv, Matrix.mul_smul, Matrix.smul_mul, hB, hC,
      ← map_mul_hom_u φ (C.map Polynomial.C) (upperJordanInvPoly r μ),
      ← map_mul_hom_u φ (C.map Polynomial.C * upperJordanInvPoly r μ) (B.map Polynomial.C)]
    simp only [N_mat, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  · set ev : ℂ[X] →+* ℂ := Polynomial.evalRingHom μ
    have hEv_apply (q : ℂ[X]) : ev q = q.eval μ := rfl
    have hC_ev : (C.map Polynomial.C).map ev = C := Matrix.ext fun a b ↦ by simp [ev]
    have hB_ev : (B.map Polynomial.C).map ev = B := Matrix.ext fun a b ↦ by simp [ev]
    have hJ_ev (a b : Fin r) : ((upperJordanInvPoly r μ).map ev) a b =
        if a = ⟨0, hr⟩ ∧ b = ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ then (1 : ℂ) else 0 := by
      rw [Matrix.map_apply, hEv_apply]
      dsimp only [upperJordanInvPoly, Matrix.of_apply]
      by_cases hab : (a : ℕ) ≤ (b : ℕ)
      · simp only [hab, ↓reduceIte, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, sub_self]
        by_cases hexp : r - 1 - ((b : ℕ) - (a : ℕ)) = 0
        · have hb := b.isLt
          have ha0 : a = ⟨0, hr⟩ := Fin.ext (by dsimp; omega)
          have hb_last : b = ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ := Fin.ext (by dsimp; omega)
          rw [hexp, pow_zero, ha0, hb_last]
          simp only [and_self, ↓reduceIte]
        · have hnot : ¬ (a = ⟨0, hr⟩ ∧ b = ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩) := by
            rintro ⟨rfl, rfl⟩; dsimp at hexp; omega
          simp only [zero_pow hexp, hnot, ↓reduceIte]
      · have hnot : ¬ (a = ⟨0, hr⟩ ∧ b = ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩) := by
          rintro ⟨rfl, rfl⟩; dsimp at hab; omega
        simp only [hab, ↓reduceIte, Polynomial.eval_zero, hnot]
    change (N_mat.map ev) default default = _
    dsimp only [N_mat]
    rw [map_mul_hom_u ev (C.map Polynomial.C * upperJordanInvPoly r μ) (B.map Polynomial.C),
      map_mul_hom_u ev (C.map Polynomial.C) (upperJordanInvPoly r μ), hC_ev, hB_ev,
      Matrix.mul_apply]
    simp only [Matrix.mul_apply, hJ_ev, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩]
    · simp only [and_true, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · intro b _ hb; simp [hb]
    · intro hb; exact absurd (Finset.mem_univ _) hb

/-- In a minimal SISO controller realization `(A_K, B_K, C_K)`, every Jordan block eigenvalue
`μ i₀` is a genuine pole of `K` (`(denomPolyℂ (K default default)).eval (μ i₀) = 0`). -/
theorem minimal_siso_jordan_block_has_pole {q m p : Type*}
    [Fintype q] [DecidableEq q] [Unique m] [Fintype p] [Unique p]
    {A_K : Matrix q q ℝ} {C_K : Matrix m q ℝ} (hK_obs : A_K.IsObservable C_K)
    {k : ℕ} {r : Fin k → ℕ} {μ : Fin k → ℂ} {hsum : ∑ i, r i = Fintype.card q}
    {B_blk : ∀ i, Matrix (Fin (r i)) p ℂ} {C_blk : ∀ i, Matrix m (Fin (r i)) ℂ}
    {P : (Matrix (Fin (Fintype.card q)) (Fin (Fintype.card q)) ℂ)ˣ}
    (hr_pos : ∀ i, 0 < r i)
    (hJ : P.val * (A_K.reindex (Fintype.equivFin q) (Fintype.equivFin q)).map Complex.ofRealHom *
        P.inv = Matrix.jordanNormalMatrix r μ hsum)
    (hmin : ∀ i, (Matrix.upperJordanBlock (r i) (μ i)).IsControllable (B_blk i) ∧
      (Matrix.upperJordanBlock (r i) (μ i)).IsObservable (C_blk i))
    {K : Matrix m p (RatFunc ℝ)}
    (hK_sum : ratFuncRealToComplexMat K =
      ∑ i : Fin k, complexTransferMatrix (Matrix.upperJordanBlock (r i) (μ i))
        (B_blk i) (C_blk i))
    (i₀ : Fin k) :
    (denomPolyℂ (K default default)).eval (μ i₀) = 0 := by
  classical
  have hμ_inj : Function.Injective μ :=
    jordan_eigenvalues_injective_of_isObservable hK_obs hr_pos hJ
  have hnum_ex : ∀ i : Fin k, ∃ N : ℂ[X],
      complexTransferMatrix (Matrix.upperJordanBlock (r i) (μ i)) (B_blk i) (C_blk i)
          default default =
        algebraMap ℂ[X] (RatFunc ℂ) N /
          algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C (μ i)) ^ (r i)) ∧
      N.eval (μ i) = C_blk i default ⟨0, hr_pos i⟩ *
        B_blk i ⟨r i - 1, Nat.sub_lt (hr_pos i) zero_lt_one⟩ default := fun i ↦
    complexTransferMatrix_upperJordanBlock_num_eval (hr_pos i) (μ i) (B_blk i) (C_blk i)
  choose N_blk hN_eq hN_eval using hnum_ex
  have hC0 : C_blk i₀ default ⟨0, hr_pos i₀⟩ ≠ 0 := by
    have ho := (Matrix.isObservable_iff_pbh.mp (hmin i₀).2) (μ i₀) (Pi.single ⟨0, hr_pos i₀⟩ 1)
      (fun h0 ↦ by have := congrFun h0 ⟨0, hr_pos i₀⟩; simp at this) ?_
    · intro h0
      apply ho
      ext a
      rw [Unique.eq_default a, Matrix.mulVec, dotProduct,
        Finset.sum_eq_single ⟨0, hr_pos i₀⟩]
      · simp [h0]
      · intro b _ hb; simp [hb]
      · intro hb; exact absurd (Finset.mem_univ _) hb
    · ext a
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
      by_cases ha : a = ⟨0, hr_pos i₀⟩
      · subst ha; simp
      · simp [ha]
  have hB0 : B_blk i₀ ⟨r i₀ - 1, Nat.sub_lt (hr_pos i₀) zero_lt_one⟩ default ≠ 0 := by
    let last : Fin (r i₀) := ⟨r i₀ - 1, Nat.sub_lt (hr_pos i₀) zero_lt_one⟩
    have hc := (Matrix.isControllable_iff_pbh.mp (hmin i₀).1) (μ i₀) (Pi.single last 1)
      (fun h0 ↦ by have := congrFun h0 last; simp at this) ?_
    · intro h0
      apply hc
      ext a
      rw [Unique.eq_default a, Matrix.mulVec, dotProduct, Finset.sum_eq_single last]
      · simp [last, h0]
      · intro b _ hb; simp [hb]
      · intro hb; exact absurd (Finset.mem_univ _) hb
    · ext a
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply,
        smul_eq_mul]
      by_cases ha : a = last
      · subst ha; simp
      · have hns : (a : ℕ) ≠ (last : ℕ) + 1 := by
          have := a.isLt; simp only [last]; omega
        simp [Ne.symm ha, ha, hns]
  have hNi₀ : (N_blk i₀).eval (μ i₀) ≠ 0 := by
    rw [hN_eval i₀]
    exact mul_ne_zero hC0 hB0
  set φ : ℂ[X] →+* RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ)
  set D_blk : Fin k → ℂ[X] := fun i ↦ (Polynomial.X - Polynomial.C (μ i)) ^ (r i)
  set D_tot : ℂ[X] := ∏ i : Fin k, D_blk i
  set Q_tot : ℂ[X] := ∑ i : Fin k, N_blk i * ∏ j ∈ Finset.univ.erase i, D_blk j
  have hD_ne : ∀ i : Fin k, φ (D_blk i) ≠ 0 := fun i ↦
    RatFunc.algebraMap_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
  have hDtot0 : D_tot ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hK_c : ratFuncRealToComplex (K default default) = φ Q_tot / φ D_tot := by
    have hKc_sum :
        ratFuncRealToComplex (K default default) = ∑ i : Fin k, φ (N_blk i) / φ (D_blk i) := by
      have h0 := congrFun (congrFun hK_sum default) default
      simp only [ratFuncRealToComplexMat_apply, Matrix.sum_apply] at h0
      rw [h0]
      exact Finset.sum_congr rfl fun i _ ↦ hN_eq i
    rw [eq_div_iff (RatFunc.algebraMap_ne_zero hDtot0), hKc_sum, Finset.sum_mul]
    simp only [Q_tot, map_sum, map_mul, map_prod]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul_erase : D_tot = D_blk i * ∏ j ∈ Finset.univ.erase i, D_blk j :=
      (Finset.mul_prod_erase Finset.univ D_blk (Finset.mem_univ i)).symm
    have hφ_tot : φ D_tot = φ (D_blk i) * ∏ j ∈ Finset.univ.erase i, φ (D_blk j) := by
      rw [hmul_erase, map_mul, map_prod]
    rw [hφ_tot, div_mul_eq_mul_div, mul_comm (φ (D_blk i)), ← mul_assoc,
      mul_div_cancel_right₀ _ (hD_ne i)]
  set u : ℂ[X] := (K default default).num.map Complex.ofRealHom
  set v : ℂ[X] := denomPolyℂ (K default default)
  have hv0 : v ≠ 0 := Polynomial.map_ne_zero (K default default).denom_ne_zero
  have hf_eq : ratFuncRealToComplex (K default default) = φ u / φ v := by
    conv_lhs => rw [← RatFunc.num_div_denom (K default default), map_div₀,
      ratFuncRealToComplex_algebraMap, ratFuncRealToComplex_algebraMap]
    rfl
  rw [hf_eq, div_eq_div_iff (RatFunc.algebraMap_ne_zero hv0) (RatFunc.algebraMap_ne_zero hDtot0),
    ← map_mul, ← map_mul] at hK_c
  have hpoly : u * D_tot = Q_tot * v := IsFractionRing.injective ℂ[X] (RatFunc ℂ) hK_c
  have hDtot_ev : D_tot.eval (μ i₀) = 0 := by
    dsimp only [D_tot]
    rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i₀)]
    simp [D_blk, zero_pow (hr_pos i₀).ne']
  have hQtot_ev : Q_tot.eval (μ i₀) ≠ 0 := by
    dsimp only [Q_tot]
    rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom,
      Finset.sum_eq_single i₀]
    · rw [Polynomial.eval_mul, Polynomial.eval_prod]
      refine mul_ne_zero hNi₀ (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
      have hji : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      simp only [D_blk, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      exact pow_ne_zero _ (sub_ne_zero.mpr fun heq ↦ hji (hμ_inj heq).symm)
    · intro i _ hi
      rw [Polynomial.eval_mul, Polynomial.eval_prod,
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ i₀⟩), mul_zero]
      simp [D_blk, zero_pow (hr_pos i₀).ne']
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  have hev := congrArg (Polynomial.eval (μ i₀)) hpoly
  rw [Polynomial.eval_mul, Polynomial.eval_mul, hDtot_ev, mul_zero] at hev
  exact (mul_eq_zero.mp hev.symm).resolve_left hQtot_ev

private lemma denomPolyℂ_eval_add_ne {f g : RatFunc ℝ} {s₀ : ℂ}
    (hf : (denomPolyℂ f).eval s₀ ≠ 0) (hg : (denomPolyℂ g).eval s₀ ≠ 0) :
    (denomPolyℂ (f + g)).eval s₀ ≠ 0 :=
  evalEntry_denom_dvd (RatFunc.denom_add_dvd f g) fun h0 ↦ by
    rw [Polynomial.map_mul, Polynomial.eval_mul] at h0
    exact mul_ne_zero hf hg h0

private lemma denomPolyℂ_eval_sub_ne {f g : RatFunc ℝ} {s₀ : ℂ}
    (hf : (denomPolyℂ f).eval s₀ ≠ 0) (hg : (denomPolyℂ g).eval s₀ ≠ 0) :
    (denomPolyℂ (f - g)).eval s₀ ≠ 0 := by
  rw [sub_eq_add_neg]
  refine denomPolyℂ_eval_add_ne hf ?_
  rw [denomPolyℂ_neg]
  exact hg

private lemma denomPolyℂ_eval_mul_ne {f g : RatFunc ℝ} {s₀ : ℂ}
    (hf : (denomPolyℂ f).eval s₀ ≠ 0) (hg : (denomPolyℂ g).eval s₀ ≠ 0) :
    (denomPolyℂ (f * g)).eval s₀ ≠ 0 :=
  evalEntry_denom_dvd (RatFunc.denom_mul_dvd f g) fun h0 ↦ by
    rw [Polynomial.map_mul, Polynomial.eval_mul] at h0
    exact mul_ne_zero hf hg h0

private lemma not_memRHInf_inv_one_add_of_pole_aux {p m : Type*}
    [Fintype p] [DecidableEq p] [Unique p] [Fintype m] [Unique m]
    (G : Matrix p m (RatFunc ℝ)) (K K_r : Matrix m p (RatFunc ℝ))
    (hG_sp : IsStrictlyProper G) (hK_sp : IsStrictlyProper K) (hKr_sp : IsStrictlyProper K_r)
    (hT_rhinf : MemRHInf (closedLoopTransfer G K))
    {s₀ : ℂ} (hs₀_re : 0 ≤ s₀.re)
    (hK_pole : (denomPolyℂ (K default default)).eval s₀ = 0)
    (hKr_no_pole : (denomPolyℂ (K_r default default)).eval s₀ ≠ 0) :
    ¬ MemRHInf (1 + ((1 - G * K)⁻¹ * G) * (K - K_r))⁻¹ := by
  classical
  intro hrh
  set Y : Matrix p p (RatFunc ℝ) := (1 - G * K)⁻¹
  set X : Matrix p m (RatFunc ℝ) := Y * G
  obtain ⟨_, _, _, hKX_rh2, hKY_rh2⟩ :=
    closedLoop_blocks_memRH_of_memRHInf hG_sp hK_sp hT_rhinf
  have hKX_rh2' : MemRH2 (K * X) := by
    have heq : K * X = K * (1 - G * K)⁻¹ * G := (Matrix.mul_assoc K Y G).symm
    rwa [heq]
  have h1GK := isUnit_one_sub_feedback hG_sp hK_sp.isProper
  have hY_eq : Y = X * K + 1 := (closedLoop_transfer_identities h1GK.1).1
  have hΔ_sp : IsStrictlyProper (X * (K - K_r)) :=
    isStrictlyProper_mul_isProper (isProper_mul_isStrictlyProper h1GK.2.1 hG_sp)
      (isStrictlyProper_sub hK_sp hKr_sp).isProper
  have h1XΔ_u : IsUnit (1 + X * (K - K_r)) := by
    have heq : (1 + X * (K - K_r) : Matrix p p (RatFunc ℝ)) = 1 - -(X * (K - K_r)) := by abel
    rw [heq]
    exact (isUnit_one_sub_and_isProper_inv_of_isStrictlyProper (isStrictlyProper_neg hΔ_sp)).1
  have h1XΔ_inv : (1 + X * (K - K_r)) * (1 + X * (K - K_r))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h1XΔ_u)
  have hK_eq : K = (K * Y - (K * X) * K_r) * (1 + X * (K - K_r))⁻¹ := by
    have hmul : K * (1 + X * (K - K_r)) = K * Y - (K * X) * K_r := by
      have h1 : (1 : Matrix p p (RatFunc ℝ)) + X * (K - K_r) = Y - X * K_r := by
        rw [hY_eq, Matrix.mul_sub]; abel
      rw [h1, Matrix.mul_sub]
      simp only [X, Matrix.mul_assoc]
    calc K = K * ((1 + X * (K - K_r)) * (1 + X * (K - K_r))⁻¹) := by
          rw [h1XΔ_inv, Matrix.mul_one]
      _ = (K * (1 + X * (K - K_r))) * (1 + X * (K - K_r))⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = (K * Y - (K * X) * K_r) * (1 + X * (K - K_r))⁻¹ := by rw [hmul]
  have hKY_ne : (denomPolyℂ ((K * Y) default default)).eval s₀ ≠ 0 :=
    hKY_rh2.2 default default s₀ hs₀_re
  have hKX_ne : (denomPolyℂ ((K * X) default default)).eval s₀ ≠ 0 :=
    hKX_rh2'.2 default default s₀ hs₀_re
  have hInv_ne :
      (denomPolyℂ (((1 + X * (K - K_r))⁻¹ : Matrix p p (RatFunc ℝ)) default default)).eval s₀ ≠
        0 :=
    hrh.2 default default s₀ hs₀_re
  have hnum_ne : (denomPolyℂ ((K * Y - (K * X) * K_r) default default)).eval s₀ ≠ 0 := by
    rw [Matrix.sub_apply, siso_mul_default (K * X) K_r]
    exact denomPolyℂ_eval_sub_ne hKY_ne (denomPolyℂ_eval_mul_ne hKX_ne hKr_no_pole)
  have hK_ne : (denomPolyℂ (K default default)).eval s₀ ≠ 0 := by
    rw [hK_eq, siso_mul_default (K * Y - (K * X) * K_r) (1 + X * (K - K_r))⁻¹]
    exact denomPolyℂ_eval_mul_ne hnum_ne hInv_ne
  exact hK_ne hK_pole

/-- **Erratum 2d (`arxiv.tex` Section 5.2, Theorem 3)**:
whenever a minimal SISO stabilizing controller `(A_K, B_K, C_K)` is truncated on a subset `S_drop`
containing at least one closed-RHP Jordan mode (`0 ≤ (μ i₀).re`), `(1 + X * Δ)⁻¹` (where
`Δ = K - K_r`, so `1 + X * Δ = 1 - X * (K_r - K)`) necessarily has a pole at `μ i₀` and
therefore **cannot** belong to `RH_∞`. -/
theorem not_memRHInf_inv_one_add_of_truncated_nonneg_pole {n q q_r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    [Fintype q_r] [DecidableEq q_r]
    [Fintype m] [Unique m] [Fintype p] [DecidableEq p] [Unique p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    {A_Kr : Matrix q_r q_r ℝ} {B_Kr : Matrix q_r p ℝ} {C_Kr : Matrix m q_r ℝ}
    (hstab : IsInternallyStabilizing A B C A_K B_K C_K)
    (hK_obs : A_K.IsObservable C_K)
    {k : ℕ} {r : Fin k → ℕ} {μ : Fin k → ℂ} {hsum : ∑ i, r i = Fintype.card q}
    {B_blk : ∀ i, Matrix (Fin (r i)) p ℂ} {C_blk : ∀ i, Matrix m (Fin (r i)) ℂ}
    {P : (Matrix (Fin (Fintype.card q)) (Fin (Fintype.card q)) ℂ)ˣ}
    (hr_pos : ∀ i, 0 < r i)
    (hJ : P.val * (A_K.reindex (Fintype.equivFin q) (Fintype.equivFin q)).map Complex.ofRealHom *
        P.inv = Matrix.jordanNormalMatrix r μ hsum)
    (hmin : ∀ i, (Matrix.upperJordanBlock (r i) (μ i)).IsControllable (B_blk i) ∧
      (Matrix.upperJordanBlock (r i) (μ i)).IsObservable (C_blk i))
    (hK_sum : ratFuncRealToComplexMat (transferMatrix A_K B_K C_K) =
      ∑ i : Fin k, complexTransferMatrix (Matrix.upperJordanBlock (r i) (μ i))
        (B_blk i) (C_blk i))
    (S_drop : Finset (Fin k))
    (hKr_sum : ratFuncRealToComplexMat (transferMatrix A_Kr B_Kr C_Kr) =
      ∑ i ∈ S_dropᶜ, complexTransferMatrix (Matrix.upperJordanBlock (r i) (μ i))
        (B_blk i) (C_blk i))
    {i₀ : Fin k} (hi₀ : i₀ ∈ S_drop) (hre : 0 ≤ (μ i₀).re) :
    ¬ MemRHInf (1 + ((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
      transferMatrix A B C) * (transferMatrix A_K B_K C_K - transferMatrix A_Kr B_Kr C_Kr))⁻¹ := by
  classical
  have hK_pole : (denomPolyℂ ((transferMatrix A_K B_K C_K) default default)).eval (μ i₀) = 0 :=
    minimal_siso_jordan_block_has_pole hK_obs hr_pos hJ hmin hK_sum i₀
  have hμ_inj : Function.Injective μ :=
    jordan_eigenvalues_injective_of_isObservable hK_obs hr_pos hJ
  have hKr_no_pole :
      (denomPolyℂ ((transferMatrix A_Kr B_Kr C_Kr) default default)).eval (μ i₀) ≠ 0 := by
    obtain ⟨N_r, hN_r⟩ := exists_complexTransferMatrix_sum_eq_div r μ B_blk C_blk S_dropᶜ
      default default
    set D_r : ℂ[X] := ∏ j ∈ S_dropᶜ, (Polynomial.X - Polynomial.C (μ j)) ^ (r j)
    have hDr0 : D_r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
    have hKr_c₀ : ratFuncRealToComplex ((transferMatrix A_Kr B_Kr C_Kr) default default) =
        (∑ i ∈ S_dropᶜ, complexTransferMatrix (Matrix.upperJordanBlock (r i) (μ i))
          (B_blk i) (C_blk i)) default default := by
      have h0 := congrFun (congrFun hKr_sum default) default
      simpa [ratFuncRealToComplexMat_apply] using h0
    have hdvd_r : denomPolyℂ ((transferMatrix A_Kr B_Kr C_Kr) default default) ∣ D_r :=
      denomPolyℂ_dvd_of_ratFuncRealToComplex_div hDr0 (hKr_c₀.trans hN_r)
    have hDr_ne : D_r.eval (μ i₀) ≠ 0 := by
      dsimp only [D_r]
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        ne_eq, pow_eq_zero_iff', sub_eq_zero, not_and]
      intro heq _
      have hji : j = i₀ := hμ_inj heq.symm
      subst hji
      exact (Finset.mem_compl.mp hj) hi₀
    intro h0
    apply hDr_ne
    obtain ⟨c, hc⟩ := hdvd_r
    rw [hc, Polynomial.eval_mul, h0, zero_mul]
  exact not_memRHInf_inv_one_add_of_pole_aux (transferMatrix A B C)
    (transferMatrix A_K B_K C_K) (transferMatrix A_Kr B_Kr C_Kr)
    (isStrictlyProper_transferMatrix A B C) (isStrictlyProper_transferMatrix A_K B_K C_K)
    (isStrictlyProper_transferMatrix A_Kr B_Kr C_Kr) (lemma_stability_frequency_forward hstab).2
    hre hK_pole hKr_no_pole

end JordanBlockPolesAndErratum2d

end Papers.arxiv_2211_16291
