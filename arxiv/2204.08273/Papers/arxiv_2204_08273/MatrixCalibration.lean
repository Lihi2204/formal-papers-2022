module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Jian, Zhang Bangzhong, Li Jinlin,
   "Iterative Complexity and Its Applications of Linearized Generalized Alternating Direction
   Method of Multipliers with Multi-block Case", arXiv:2204.08273 (v1),
   https://arxiv.org/abs/2204.08273v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08273.ErgodicRate
public import Papers.arxiv_2204_08273.NonergodicRate
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef

/-!
# Linearized Generalized ADMM (Multi-Block): Section 5 Matrix Calibration Model

Formalizes the correlation matrix calibration model (eqs. (60)–(61)) in Section 5 of
He–Zhang–Li (`arXiv:2204.08273v1`), including the symmetric PSD cone and symmetric box
constraints, the 3-block reformulation and equivalence with Problem (1), and the exact
positive-definiteness criterion for `matG₁` (including a counterexample to Section 5's
numerical choice `P₁ = P₂ = (1 / 2) I`, `ρ = 1`). Closed-form subproblem updates (63)–(65) and
a concrete 3-block instantiation live in `MatrixCalibrationUpdates.lean`.

## Main declarations

* `matToVec`, `frobNormSq`, `frobNormSq_eq_frobenius_norm_sq`: Frobenius matrix–vector
  identification.
* `psdConeMat`, `psdConeVec`, `boxMatSet`, `boxMatVec`: symmetric PSD cone `S_+^n` and symmetric
  entrywise box `S_B`.
* `calibA`, `calibObj`, `calibX`, `calibP`, `calib_equiv_problem`: 3-block matrix calibration
  reformulation (60)–(61) and equivalence.
* `calib_matG₁_posDef`, `calib_matG₁_posDef_iff`, `calib_paper_params_not_posSemidef`: exact
  `G₁ ≻ 0` criterion `ρ² < p₀ p₁` and counterexample for `P₁ = P₂ = (1 / 2) I`, `ρ = 1`.

## Source correspondence

`LGADMM-template.tex`:
- Section 5, eqs. (60)–(61): `psdConeVec`, `boxMatVec`, `calibA`, `calib_equiv_problem`.
- Section 5, p. 11 parameter choice: `calib_matG₁_posDef_iff`, `calib_paper_params_not_posSemidef`.

## Formalization Notes

In `LGADMM-template.tex` (Section 5, p. 11), the numerical choice `P₁ = P₂ = (1 / 2) I` and
`β = ρ = 1` violates the convergence condition `matG₁ ≻ 0` because `𝒜₁ᵀ 𝒜₂ = -I` yields
eigenvalue `-1 / 2` (`calib_paper_params_not_posSemidef`). For scalar proximal weights
`Pᵢ = pᵢ I`, `calib_matG₁_posDef_iff` shows `matG₁ ≻ 0` holds iff `0 < p₀`, `0 < p₁`, and
`ρ² < p₀ p₁`. See `MatrixCalibrationUpdates.lean` and `Errata.lean` for Section 5 eqs. (62)–(65).
-/

noncomputable section

open Matrix Set Topology

namespace Papers.arxiv_2204_08273

public section

/-! ### Matrix–Vector Identification and Frobenius Norm -/

section MatrixVec

variable {ι : Type*}

/-- Linear equivalence flattening an `ι × ι` real matrix to `(ι × ι) → ℝ`. -/
def matToVec : Matrix ι ι ℝ ≃ₗ[ℝ] ((ι × ι) → ℝ) where
  toFun M p := M p.1 p.2
  invFun v := Matrix.of fun i j ↦ v (i, j)
  left_inv M := by ext i j; rfl
  right_inv v := by ext ⟨i, j⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem matToVec_apply (M : Matrix ι ι ℝ) (i j : ι) :
    matToVec M (i, j) = M i j := by
  rw [matToVec]; rfl

@[simp]
theorem matToVec_symm_apply (v : (ι × ι) → ℝ) (i j : ι) :
    matToVec.symm v i j = v (i, j) := by
  rw [matToVec]; rfl

/-- Squared Frobenius norm `∑ i j, (M i j)^2` on `Matrix ι ι ℝ`. -/
def frobNormSq [Fintype ι] (M : Matrix ι ι ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, (M i j) ^ 2

theorem frobNormSq_def [Fintype ι] (M : Matrix ι ι ℝ) :
    frobNormSq M = ∑ i : ι, ∑ j : ι, (M i j) ^ 2 := by
  rw [frobNormSq]

/-- Nonnegativity of `frobNormSq M`. -/
theorem frobNormSq_nonneg [Fintype ι] (M : Matrix ι ι ℝ) : 0 ≤ frobNormSq M := by
  rw [frobNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Zero-characterization `frobNormSq M = 0 ↔ M = 0`. -/
theorem frobNormSq_eq_zero_iff [Fintype ι] (M : Matrix ι ι ℝ) :
    frobNormSq M = 0 ↔ M = 0 := by
  rw [frobNormSq_def]
  constructor
  · intro h
    have hrow : ∀ i ∈ (Finset.univ : Finset ι), ∑ j : ι, (M i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ sq_nonneg (M i j)).mp h
    ext i j
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      sq_nonneg (M i j)).mp (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  · intro h
    simp [h]

/-- Identification of `frobNormSq M` with the flattened Euclidean dot product. -/
theorem frobNormSq_eq_dotProduct [Fintype ι] (M : Matrix ι ι ℝ) :
    frobNormSq M = matToVec M ⬝ᵥ matToVec M := by
  rw [frobNormSq_def, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [sq]

/-- Trace characterization `frobNormSq M = (Mᵀ * M).trace`. -/
theorem frobNormSq_eq_trace [Fintype ι] (M : Matrix ι ι ℝ) :
    frobNormSq M = (Mᵀ * M).trace := by
  rw [frobNormSq_def, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [sq]

open scoped Matrix.Norms.Frobenius in
/-- Identification of `frobNormSq M` with the squared Mathlib Frobenius norm `‖M‖ ^ 2`. -/
theorem frobNormSq_eq_frobenius_norm_sq [Fintype ι] (M : Matrix ι ι ℝ) :
    frobNormSq M = ‖M‖ ^ 2 := by
  rw [frobNormSq_def, Matrix.frobenius_norm_def]
  simp only [Real.norm_eq_abs, sq_abs, Real.rpow_two]
  have hnn : 0 ≤ ∑ i : ι, ∑ j : ι, (M i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]

/-- Identification of the flattened matrix inner product with the trace inner product
`(Aᵀ * B).trace`. -/
theorem matToVec_dotProduct_eq_trace [Fintype ι] (A B : Matrix ι ι ℝ) :
    matToVec A ⬝ᵥ matToVec B = (Aᵀ * B).trace := by
  rw [dotProduct, Fintype.sum_prod_type, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp

end MatrixVec

/-! ### Constraint Sets `S_+^n` and `S_B`, and Block Reformulation (60)–(61) -/

section CalibrationModel

variable {ι : Type*}

/-- Symmetric positive semidefinite matrix cone `S_+^n = {H ∈ ℝ^{n×n} | Hᵀ = H, H ⪰ 0}`. -/
def psdConeMat (ι : Type*) : Set (Matrix ι ι ℝ) :=
  {H | H.PosSemidef}

/-- Vector-space view of `psdConeMat ι` on `(ι × ι) → ℝ`. -/
def psdConeVec (ι : Type*) : Set ((ι × ι) → ℝ) :=
  {v | (matToVec.symm v).PosSemidef}

@[simp]
theorem mem_psdConeMat_iff {H : Matrix ι ι ℝ} :
    H ∈ psdConeMat ι ↔ H.IsSymm ∧ H.PosSemidef := by
  rw [psdConeMat]
  exact ⟨fun h ↦ ⟨h.isHermitian.isSymm, h⟩, fun h ↦ h.2⟩

@[simp]
theorem mem_psdConeVec_iff {v : (ι × ι) → ℝ} :
    v ∈ psdConeVec ι ↔ (matToVec.symm v).PosSemidef := by
  rw [psdConeVec]; rfl

/-- Nonemptiness of the flattened positive semidefinite cone `psdConeVec ι`. -/
theorem psdConeVec_nonempty : (psdConeVec ι).Nonempty :=
  ⟨0, by simp [psdConeVec, Matrix.PosSemidef.zero]⟩

/-- Convexity of the flattened positive semidefinite cone `psdConeVec ι`. -/
theorem psdConeVec_convex : Convex ℝ (psdConeVec ι) := by
  intro u hu v hv a b ha hb _
  rw [mem_psdConeVec_iff, map_add, map_smul, map_smul]
  exact (mem_psdConeVec_iff.mp hu |>.smul ha).add (mem_psdConeVec_iff.mp hv |>.smul hb)

/-- Topological closedness of `psdConeVec ι` for finite index types `ι`. -/
theorem psdConeVec_isClosed [Finite ι] : IsClosed (psdConeVec ι) := by
  let _ := Fintype.ofFinite ι
  have heq : psdConeVec ι =
      (⋂ (i : ι) (j : ι), {v | matToVec.symm v i j = matToVec.symm v j i}) ∩
        (⋂ x : ι → ℝ, {v | 0 ≤ x ⬝ᵥ (matToVec.symm v *ᵥ x)}) := by
    ext v
    rw [mem_psdConeVec_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Matrix.IsHermitian,
      Matrix.conjTranspose_eq_transpose_of_trivial, star_trivial]
    constructor
    · rintro ⟨hH, hpos⟩
      exact ⟨fun i j ↦ (congr_fun (congr_fun hH i) j).symm, hpos⟩
    · rintro ⟨hS, hpos⟩
      exact ⟨Matrix.ext fun i j ↦ hS j i, hpos⟩
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
    exact isClosed_eq (continuous_apply (i, j)) (continuous_apply (j, i))
  · refine isClosed_iInter fun x ↦ ?_
    have hc : Continuous (fun v : (ι × ι) → ℝ ↦ x ⬝ᵥ (matToVec.symm v *ᵥ x)) := by
      have hfn : (fun v : (ι × ι) → ℝ ↦ x ⬝ᵥ (matToVec.symm v *ᵥ x)) =
          fun v ↦ ∑ i : ι, x i * ∑ j : ι, v (i, j) * x j := by
        ext v; simp [dotProduct, mulVec]
      rw [hfn]
      exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul
        (continuous_finsetSum _ fun j _ ↦ (continuous_apply (i, j)).mul continuous_const)
    exact isClosed_Ici.preimage hc

/-- Symmetric entrywise box `S_B = {H ∈ ℝ^{n×n} | Hᵀ = H, H_L ≤ H ≤ H_U}`. -/
def boxMatSet (HL HU : Matrix ι ι ℝ) : Set (Matrix ι ι ℝ) :=
  {H | H.IsSymm ∧ ∀ i j, HL i j ≤ H i j ∧ H i j ≤ HU i j}

/-- Vector-space view of `boxMatSet HL HU` on `(ι × ι) → ℝ`. -/
def boxMatVec (HL HU : Matrix ι ι ℝ) : Set ((ι × ι) → ℝ) :=
  {v | matToVec.symm v ∈ boxMatSet HL HU}

@[simp]
theorem mem_boxMatSet_iff {HL HU H : Matrix ι ι ℝ} :
    H ∈ boxMatSet HL HU ↔ H.IsSymm ∧ ∀ i j, HL i j ≤ H i j ∧ H i j ≤ HU i j := by
  rw [boxMatSet]; rfl

@[simp]
theorem mem_boxMatVec_iff {HL HU : Matrix ι ι ℝ} {v : (ι × ι) → ℝ} :
    v ∈ boxMatVec HL HU ↔ (matToVec.symm v).IsSymm ∧
      ∀ i j, HL i j ≤ v (i, j) ∧ v (i, j) ≤ HU i j := by
  rw [boxMatVec, Set.mem_ofPred_eq, mem_boxMatSet_iff]; rfl

/-- Nonemptiness of the flattened symmetric box `boxMatVec HL HU` when `HL` is symmetric and
`HL ≤ HU` entrywise. -/
theorem boxMatVec_nonempty {HL HU : Matrix ι ι ℝ}
    (hHL : HL.IsSymm) (hLU : ∀ i j, HL i j ≤ HU i j) :
    (boxMatVec HL HU).Nonempty := by
  refine ⟨matToVec HL, mem_boxMatVec_iff.mpr ?_⟩
  rw [LinearEquiv.symm_apply_apply]
  exact ⟨hHL, fun i j ↦ ⟨le_rfl, hLU i j⟩⟩

/-- Convexity of the flattened symmetric box `boxMatVec HL HU`. -/
theorem boxMatVec_convex (HL HU : Matrix ι ι ℝ) : Convex ℝ (boxMatVec HL HU) := by
  intro u hu v hv a b ha hb hab
  rw [mem_boxMatVec_iff] at hu hv ⊢
  refine ⟨?_, fun i j ↦ ?_⟩
  · rw [map_add, map_smul, map_smul, Matrix.IsSymm, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_smul, hu.1.eq, hv.1.eq]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hu.2 i j
    have h2 := hv.2 i j
    have hHL : a * HL i j + b * HL i j = HL i j := by
      calc a * HL i j + b * HL i j = (a + b) * HL i j := by ring
        _ = HL i j := by rw [hab, one_mul]
    have hHU : a * HU i j + b * HU i j = HU i j := by
      calc a * HU i j + b * HU i j = (a + b) * HU i j := by ring
        _ = HU i j := by rw [hab, one_mul]
    refine ⟨?_, ?_⟩ <;> nlinarith

/-- Topological closedness of the flattened symmetric box `boxMatVec HL HU`. -/
theorem boxMatVec_isClosed (HL HU : Matrix ι ι ℝ) : IsClosed (boxMatVec HL HU) := by
  have heq : boxMatVec HL HU =
      (⋂ (i : ι) (j : ι), {v | v (i, j) = v (j, i)}) ∩
        (⋂ (i : ι) (j : ι), {v | HL i j ≤ v (i, j) ∧ v (i, j) ≤ HU i j}) := by
    ext v
    rw [mem_boxMatVec_iff]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hS, hB⟩
      exact ⟨fun i j ↦ by simpa using (congr_fun (congr_fun hS.eq i) j).symm, hB⟩
    · rintro ⟨hS, hB⟩
      exact ⟨Matrix.ext fun i j ↦ hS j i, hB⟩
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
    exact isClosed_eq (continuous_apply (i, j)) (continuous_apply (j, i))
  · refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
    exact isClosed_Icc.preimage (continuous_apply (i, j))

/-- Block constraint matrices `𝒜₁, 𝒜₂, 𝒜₃` for the 3-block consensus reformulation of
nearest correlation matrix calibration. -/
def calibA (ι : Type*) [DecidableEq ι] :
    (i : Fin 3) → Matrix (Fin 3 × (ι × ι)) (ι × ι) ℝ
  | ⟨0, _⟩ => Matrix.of fun (k, p) q ↦ if (k = 0 ∨ k = 1) ∧ p = q then 1 else 0
  | ⟨1, _⟩ => Matrix.of fun (k, p) q ↦
      if k = 0 ∧ p = q then -1 else if k = 2 ∧ p = q then 1 else 0
  | ⟨2, _⟩ => Matrix.of fun (k, p) q ↦ if (k = 1 ∨ k = 2) ∧ p = q then -1 else 0

/-- Componentwise evaluation of `calibA ι i *ᵥ u` across the three consensus blocks. -/
theorem calibA_mulVec_apply [Fintype ι] [DecidableEq ι] (u : (ι × ι) → ℝ)
    (k : Fin 3) (p : ι × ι) :
    ((calibA ι 0 *ᵥ u) (k, p) = if k = 0 ∨ k = 1 then u p else 0) ∧
    ((calibA ι 1 *ᵥ u) (k, p) = if k = 0 then -u p else if k = 2 then u p else 0) ∧
    ((calibA ι 2 *ᵥ u) (k, p) = if k = 1 ∨ k = 2 then -u p else 0) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [mulVec, dotProduct, calibA, Matrix.of_apply]
    fin_cases k <;> simp

/-- Componentwise evaluation of `(calibA ι i)ᵀ *ᵥ y` across the three consensus blocks. -/
theorem calibA_transpose_mulVec_apply [Fintype ι] [DecidableEq ι]
    (y : (Fin 3 × (ι × ι)) → ℝ) (p : ι × ι) :
    (((calibA ι 0)ᵀ *ᵥ y) p = y (0, p) + y (1, p)) ∧
    (((calibA ι 1)ᵀ *ᵥ y) p = -y (0, p) + y (2, p)) ∧
    (((calibA ι 2)ᵀ *ᵥ y) p = -y (1, p) - y (2, p)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
    simp [Matrix.transpose_apply, calibA, eq_comm, sub_eq_add_neg]

/-- Full column rank (injectivity of multiplication) for every block matrix `calibA ι i`. -/
theorem calibA_mulVec_injective [Fintype ι] [DecidableEq ι] (i : Fin 3) :
    Function.Injective (calibA ι i).mulVec := by
  intro u v huv
  ext p
  fin_cases i
  · have h0 := congr_fun huv (0, p)
    change (calibA ι 0 *ᵥ u) (0, p) = (calibA ι 0 *ᵥ v) (0, p) at h0
    rw [(calibA_mulVec_apply u 0 p).1, (calibA_mulVec_apply v 0 p).1] at h0
    simpa using h0
  · have h0 := congr_fun huv (0, p)
    change (calibA ι 1 *ᵥ u) (0, p) = (calibA ι 1 *ᵥ v) (0, p) at h0
    rw [(calibA_mulVec_apply u 0 p).2.1, (calibA_mulVec_apply v 0 p).2.1] at h0
    simpa using h0
  · have h1 := congr_fun huv (1, p)
    change (calibA ι 2 *ᵥ u) (1, p) = (calibA ι 2 *ᵥ v) (1, p) at h1
    rw [(calibA_mulVec_apply u 1 p).2.2, (calibA_mulVec_apply v 1 p).2.2] at h1
    simpa using h1

/-- Characterization of `∑ i, calibA ι i *ᵥ u i = 0` as consensus `u 0 = u 1 ∧ u 1 = u 2`. -/
theorem calibA_sum_eq_zero_iff [Fintype ι] [DecidableEq ι]
    (u : UVar 2 (fun _ : Fin 3 ↦ ι × ι)) :
    (∑ i : Fin 3, calibA ι i *ᵥ u i = 0) ↔ u 0 = u 1 ∧ u 1 = u 2 := by
  rw [Fin.sum_univ_three]
  constructor
  · intro h
    have h01 : u 0 = u 1 := funext fun p ↦ by
      have hp := congr_fun h (0, p)
      have hm0 := (calibA_mulVec_apply (u 0) 0 p).1
      have hm1 := (calibA_mulVec_apply (u 1) 0 p).2.1
      have hm2 := (calibA_mulVec_apply (u 2) 0 p).2.2
      simp only [Fin.isValue, true_or, ↓reduceIte, Fin.reduceEq, or_self] at hm0 hm1 hm2
      simp only [Pi.add_apply, Pi.zero_apply, hm0, hm1, hm2, add_zero] at hp
      linarith
    have h02 : u 0 = u 2 := funext fun p ↦ by
      have hp := congr_fun h (1, p)
      have hm0 := (calibA_mulVec_apply (u 0) 1 p).1
      have hm1 := (calibA_mulVec_apply (u 1) 1 p).2.1
      have hm2 := (calibA_mulVec_apply (u 2) 1 p).2.2
      simp only [Fin.isValue, or_true, ↓reduceIte, Fin.reduceEq, true_or] at hm0 hm1 hm2
      simp only [Pi.add_apply, Pi.zero_apply, hm0, hm1, hm2, add_zero] at hp
      linarith
    exact ⟨h01, h01.symm.trans h02⟩
  · rintro ⟨h01, h12⟩
    ext ⟨k, p⟩
    have h0 := (calibA_mulVec_apply (u 0) k p).1
    have h1 := (calibA_mulVec_apply (u 1) k p).2.1
    have h2 := (calibA_mulVec_apply (u 2) k p).2.2
    simp only [Pi.add_apply, Pi.zero_apply, h0, h1, h2]
    fin_cases k <;> simp [h01, h12]

/-- Gram matrix identities for `calibA`: `(calibA i)ᵀ * calibA i = 2 • 1` and
`(calibA i)ᵀ * calibA j = -1` for `i ≠ j`. -/
theorem calibA_transpose_mul_calibA [Fintype ι] [DecidableEq ι] (i j : Fin 3) :
    (calibA ι i)ᵀ * calibA ι j =
      if i = j then (2 : ℝ) • (1 : Matrix (ι × ι) (ι × ι) ℝ)
      else -(1 : Matrix (ι × ι) (ι × ι) ℝ) := by
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;>
  · simp only [Fin.sum_univ_three, calibA, Matrix.of_apply]
    by_cases hpq : p = q
    · subst hpq; simp [one_add_one_eq_two]
    · simp [Ne.symm hpq, Matrix.one_apply_ne hpq]

/-- Separable calibration block objective `ϑᵢ(X) = (1 / 2) ‖X - C‖_F^2`. -/
def calibObj [Fintype ι] (C : Matrix ι ι ℝ) (_ : Fin 3) (v : (ι × ι) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((matToVec C - v) ⬝ᵥ (matToVec C - v))

theorem calibObj_apply [Fintype ι] (C : Matrix ι ι ℝ) (i : Fin 3) (v : (ι × ι) → ℝ) :
    calibObj C i v = (1 / 2 : ℝ) * ((matToVec C - v) ⬝ᵥ (matToVec C - v)) := by
  rw [calibObj]

theorem calibObj_def [Fintype ι] (C : Matrix ι ι ℝ) (i : Fin 3) (v : (ι × ι) → ℝ) :
    calibObj C i v = (1 / 2 : ℝ) * frobNormSq (matToVec.symm v - C) := by
  rw [calibObj, frobNormSq_eq_dotProduct, map_sub, LinearEquiv.apply_symm_apply,
    ← neg_sub (matToVec C) v, neg_dotProduct, dotProduct_neg, neg_neg]

/-- Convexity of each block objective `calibObj C i` on `Set.univ`. -/
theorem calibObj_convexOn [Fintype ι] (C : Matrix ι ι ℝ) (i : Fin 3) :
    ConvexOn ℝ Set.univ (calibObj C i) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [calibObj, smul_eq_mul]
  have hid : matToVec C - (a • u + b • v) =
      a • (matToVec C - u) + b • (matToVec C - v) := by
    ext p; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc matToVec C p - (a * u p + b * v p)
      _ = (a + b) * matToVec C p - (a * u p + b * v p) := by rw [hab, one_mul]
      _ = a * (matToVec C p - u p) + b * (matToVec C p - v p) := by ring
  rw [hid]
  have hpt : ∀ p : ι × ι,
      (a * (matToVec C p - u p) + b * (matToVec C p - v p)) ^ 2 ≤
        a * (matToVec C p - u p) ^ 2 + b * (matToVec C p - v p) ^ 2 := fun p ↦ by
    have hdiff : a * (matToVec C p - u p) ^ 2 + b * (matToVec C p - v p) ^ 2 -
        (a * (matToVec C p - u p) + b * (matToVec C p - v p)) ^ 2 =
        a * b * ((matToVec C p - u p) - (matToVec C p - v p)) ^ 2 := by
      calc a * (matToVec C p - u p) ^ 2 + b * (matToVec C p - v p) ^ 2 -
            (a * (matToVec C p - u p) + b * (matToVec C p - v p)) ^ 2
        _ = (a + b) * (a * (matToVec C p - u p) ^ 2 + b * (matToVec C p - v p) ^ 2) -
              (a * (matToVec C p - u p) + b * (matToVec C p - v p)) ^ 2 := by rw [hab, one_mul]
        _ = a * b * ((matToVec C p - u p) - (matToVec C p - v p)) ^ 2 := by ring
    nlinarith [mul_nonneg ha hb, sq_nonneg ((matToVec C p - u p) - (matToVec C p - v p))]
  simp only [dotProduct, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hsum : (∑ p : ι × ι,
      (a * (matToVec C p - u p) + b * (matToVec C p - v p)) *
        (a * (matToVec C p - u p) + b * (matToVec C p - v p))) ≤
      a * (∑ p : ι × ι, (matToVec C p - u p) * (matToVec C p - u p)) +
        b * (∑ p : ι × ι, (matToVec C p - v p) * (matToVec C p - v p)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    simpa only [sq] using hpt p
  linarith

/-- Constraint sets `X₀ = X₁ = psdConeVec ι` and `X₂ = boxMatVec HL HU` for the 3-block
matrix calibration model. -/
def calibX (ι : Type*) (HL HU : Matrix ι ι ℝ) :
    Fin 3 → Set ((ι × ι) → ℝ)
  | ⟨0, _⟩ => psdConeVec ι
  | ⟨1, _⟩ => psdConeVec ι
  | ⟨2, _⟩ => boxMatVec HL HU

@[simp]
theorem calibX_zero (HL HU : Matrix ι ι ℝ) :
    calibX ι HL HU 0 = psdConeVec ι := by rw [calibX.eq_def]

@[simp]
theorem calibX_one (HL HU : Matrix ι ι ℝ) :
    calibX ι HL HU 1 = psdConeVec ι := by rw [calibX.eq_def]

@[simp]
theorem calibX_two (HL HU : Matrix ι ι ℝ) :
    calibX ι HL HU 2 = boxMatVec HL HU := by rw [calibX.eq_def]

/-- Scalar proximal matrices `Pᵢ = pᵢ I` for the 3-block matrix calibration problem. -/
def calibP (ι : Type*) [DecidableEq ι] (p : Fin 3 → ℝ) :
    (i : Fin 3) → Matrix (ι × ι) (ι × ι) ℝ :=
  fun i ↦ p i • (1 : Matrix (ι × ι) (ι × ι) ℝ)

@[simp]
theorem calibP_apply [DecidableEq ι] (p : Fin 3 → ℝ) (i : Fin 3) :
    calibP ι p i = p i • (1 : Matrix (ι × ι) (ι × ι) ℝ) := by rw [calibP]

section
open scoped Matrix.Norms.Frobenius

/-- Equivalence between the 3-block consensus minimization `IsProblemMin` and single-variable
nearest-matrix calibration `(1 / 2) ‖X - C‖_F^2` over `S_+^n ∩ S_B`: `u` solves the 3-block
problem iff `u 0 = u 1 = u 2` and `X := matToVec.symm (u 0)` minimizes `(1 / 2) ‖X - C‖_F^2` on
`psdConeMat ι ∩ boxMatSet HL HU`. -/
theorem calib_equiv_problem [Fintype ι] [DecidableEq ι]
    (C HL HU : Matrix ι ι ℝ) (u : UVar 2 (fun _ : Fin 3 ↦ ι × ι)) :
    IsProblemMin (calibObj C) (calibX ι HL HU) (calibA ι) 0 u ↔
      (u 0 = u 1 ∧ u 1 = u 2) ∧
        let X := matToVec.symm (u 0)
        X ∈ psdConeMat ι ∩ boxMatSet HL HU ∧
          ∀ X' ∈ psdConeMat ι ∩ boxMatSet HL HU,
            (1 / 2 : ℝ) * ‖X - C‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖X' - C‖ ^ 2 := by
  rw [isProblemMin_iff, calibA_sum_eq_zero_iff]
  have hobj_eq : ∀ v : (ι × ι) → ℝ,
      calibObj C 0 v = (1 / 2 : ℝ) * ‖matToVec.symm v - C‖ ^ 2 := fun v ↦ by
    rw [calibObj_def, frobNormSq_eq_frobenius_norm_sq]
  have htot : ∀ u' : UVar 2 (fun _ : Fin 3 ↦ ι × ι),
      u' 0 = u' 1 → u' 1 = u' 2 →
      totalObj (calibObj C) u' =
        (3 : ℝ) * ((1 / 2 : ℝ) * ‖matToVec.symm (u' 0) - C‖ ^ 2) := fun u' h01 h12 ↦ by
    rw [totalObj_def, Fin.sum_univ_three]
    have h1 : calibObj C 1 (u' 1) = calibObj C 0 (u' 0) := by
      simp only [calibObj, h01]
    have h2 : calibObj C 2 (u' 2) = calibObj C 0 (u' 0) := by
      simp only [calibObj, h01, h12]
    rw [h1, h2, hobj_eq]
    ring
  constructor
  · rintro ⟨huX, ⟨h01, h12⟩, hmin⟩
    have hXpsd : matToVec.symm (u 0) ∈ psdConeMat ι := by
      simpa [calibX, psdConeMat, psdConeVec] using huX 0
    have hXbox : matToVec.symm (u 0) ∈ boxMatSet HL HU := by
      have hu2 := huX 2
      simpa [calibX, boxMatVec, h01, h12] using hu2
    refine ⟨⟨h01, h12⟩, ⟨hXpsd, hXbox⟩, fun X' ⟨hX'psd, hX'box⟩ ↦ ?_⟩
    let u' : UVar 2 (fun _ : Fin 3 ↦ ι × ι) := fun _ ↦ matToVec X'
    have hu'X : ∀ i : Fin 3, u' i ∈ calibX ι HL HU i := fun i ↦ by
      fin_cases i
      · simpa [u', calibX, psdConeVec, psdConeMat] using hX'psd
      · simpa [u', calibX, psdConeVec, psdConeMat] using hX'psd
      · simpa [u', calibX, boxMatVec] using hX'box
    have hu'eq := hmin u' hu'X ((calibA_sum_eq_zero_iff u').mpr ⟨rfl, rfl⟩)
    rw [htot u h01 h12, htot u' rfl rfl] at hu'eq
    simp only [u', LinearEquiv.symm_apply_apply] at hu'eq
    linarith
  · rintro ⟨⟨h01, h12⟩, ⟨hXpsd, hXbox⟩, hmin⟩
    refine ⟨fun i ↦ ?_, ⟨h01, h12⟩, fun u' hu' hfeas' ↦ ?_⟩
    · fin_cases i
      · simpa [calibX, psdConeVec, psdConeMat] using hXpsd
      · simpa [calibX, psdConeVec, psdConeMat, h01] using hXpsd
      · simpa [calibX, boxMatVec, h01, h12] using hXbox
    · obtain ⟨h01', h12'⟩ := (calibA_sum_eq_zero_iff u').mp hfeas'
      have hX'psd : matToVec.symm (u' 0) ∈ psdConeMat ι := by
        simpa [calibX, psdConeVec, psdConeMat] using hu' 0
      have hX'box : matToVec.symm (u' 0) ∈ boxMatSet HL HU := by
        have hu2' := hu' 2
        simpa [calibX, boxMatVec, h01', h12'] using hu2'
      rw [htot u h01 h12, htot u' h01' h12']
      linarith [hmin (matToVec.symm (u' 0)) ⟨hX'psd, hX'box⟩]

end

/-! ### Exact `G₁ ≻ 0` Condition and Counterexample to Section 5 Parameters -/

private lemma quadForm_calib_matG₁ [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) (p : Fin 3 → ℝ) (v : RIdx 2 (fun _ : Fin 3 ↦ ι × ι) → ℝ) :
    quadForm (matG₁ (calibA ι) ρ (calibP ι p)) v =
      ∑ q : ι × ι,
        (p 0 * (v ⟨0, q⟩) ^ 2 + 2 * ρ * v ⟨0, q⟩ * v ⟨1, q⟩ + p 1 * (v ⟨1, q⟩) ^ 2) := by
  let v0 : (ι × ι) → ℝ := fun q ↦ v ⟨0, q⟩
  let v1 : (ι × ι) → ℝ := fun q ↦ v ⟨1, q⟩
  have hmul0 : ∀ q : ι × ι,
      (matG₁ (calibA ι) ρ (calibP ι p) *ᵥ v) ⟨0, q⟩ = p 0 * v0 q + ρ * v1 q := fun q ↦ by
    have hm := matG₁_mulVec (calibA ι) ρ (calibP ι p) v 0 q
    have her : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by
      ext i; fin_cases i <;> simp
    rw [her, Finset.sum_singleton] at hm
    have hA : (calibA ι 0)ᵀ *ᵥ (calibA ι 1 *ᵥ v1) = -v1 := by
      rw [Matrix.mulVec_mulVec, calibA_transpose_mul_calibA]
      simp [Matrix.neg_mulVec, Matrix.one_mulVec]
    simpa [calibP, Matrix.smul_mulVec, Matrix.one_mulVec, v0, v1, hA, sub_neg_eq_add] using hm
  have hmul1 : ∀ q : ι × ι,
      (matG₁ (calibA ι) ρ (calibP ι p) *ᵥ v) ⟨1, q⟩ = ρ * v0 q + p 1 * v1 q := fun q ↦ by
    have hm := matG₁_mulVec (calibA ι) ρ (calibP ι p) v 1 q
    have her : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by
      ext i; fin_cases i <;> simp
    rw [her, Finset.sum_singleton] at hm
    have hA : (calibA ι 1)ᵀ *ᵥ (calibA ι 0 *ᵥ v0) = -v0 := by
      rw [Matrix.mulVec_mulVec, calibA_transpose_mul_calibA]
      simp [Matrix.neg_mulVec, Matrix.one_mulVec]
    rw [hm]
    simp only [Fin.castSucc_one, calibP, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      smul_eq_mul, Fin.castSucc_zero]
    change p 1 * v1 q - ρ * (((calibA ι 1)ᵀ *ᵥ (calibA ι 0 *ᵥ v0)) q) = ρ * v0 q + p 1 * v1 q
    rw [hA, Pi.neg_apply]
    ring
  rw [quadForm_def, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hmul0 q, hmul1 q]
  dsimp only [v0, v1]
  ring

/-- Sufficient condition for `(matG₁ (calibA ι) ρ (calibP ι p)).PosDef`. -/
theorem calib_matG₁_posDef [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} {p : Fin 3 → ℝ} (hp0 : 0 < p 0) (hdet : ρ ^ 2 < p 0 * p 1) :
    (matG₁ (calibA ι) ρ (calibP ι p)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (matG₁_isSymm (calibA ι) ρ fun _ ↦ by simp [calibP, Matrix.IsSymm]).eq
  · have hq := quadForm_calib_matG₁ (ι := ι) ρ p v
    have hquad_pos : ∀ (a b : ℝ), (a ≠ 0 ∨ b ≠ 0) →
        0 < p 0 * a ^ 2 + 2 * ρ * a * b + p 1 * b ^ 2 := fun a b hab ↦ by
      have hid : p 0 * a ^ 2 + 2 * ρ * a * b + p 1 * b ^ 2 =
          p 0 * (a + (ρ / p 0) * b) ^ 2 + (p 1 - ρ ^ 2 / p 0) * b ^ 2 := by
        field_simp [hp0.ne']; ring
      have hschur : 0 < p 1 - ρ ^ 2 / p 0 := by
        rw [sub_pos, div_lt_iff₀ hp0]; linarith
      rw [hid]
      rcases eq_or_ne b 0 with rfl | hb
      · have ha : a ≠ 0 := hab.elim id fun h ↦ absurd rfl h
        simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow]
        exact mul_pos hp0 (sq_pos_iff.mpr ha)
      · have h1 : 0 ≤ p 0 * (a + (ρ / p 0) * b) ^ 2 := mul_nonneg hp0.le (sq_nonneg _)
        have h2 : 0 < (p 1 - ρ ^ 2 / p 0) * b ^ 2 := mul_pos hschur (sq_pos_iff.mpr hb)
        linarith
    have hnn : ∀ q : ι × ι,
        0 ≤ p 0 * (v ⟨0, q⟩) ^ 2 + 2 * ρ * v ⟨0, q⟩ * v ⟨1, q⟩ + p 1 * (v ⟨1, q⟩) ^ 2 :=
      fun q ↦ by
        by_cases h0 : v ⟨0, q⟩ = 0 ∧ v ⟨1, q⟩ = 0
        · simp [h0.1, h0.2]
        · exact (hquad_pos _ _ (not_and_or.mp h0)).le
    have hne : ∃ q : ι × ι, v ⟨0, q⟩ ≠ 0 ∨ v ⟨1, q⟩ ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext fun ⟨i, q⟩ ↦ by fin_cases i <;> [exact (h q).1; exact (h q).2])
    obtain ⟨q₀, hq₀⟩ := hne
    have hlt := Finset.single_le_sum (fun q _ ↦ hnn q) (Finset.mem_univ q₀)
    have hpos := hquad_pos _ _ hq₀
    simp only [star_trivial]
    rw [← quadForm_def] at *
    linarith

/-- **Exact `G₁ ≻ 0` characterization** for the 3-block matrix calibration model with scalar
proximal matrices `Pᵢ = pᵢ I` (for any nonempty matrix dimension `ι`). -/
theorem calib_matG₁_posDef_iff [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : ℝ) (p : Fin 3 → ℝ) :
    (matG₁ (calibA ι) ρ (calibP ι p)).PosDef ↔ 0 < p 0 ∧ 0 < p 1 ∧ ρ ^ 2 < p 0 * p 1 := by
  refine ⟨fun hG₁ ↦ ?_, fun ⟨h0, _, hdet⟩ ↦ calib_matG₁_posDef h0 hdet⟩
  have hp0 : 0 < p 0 := by
    have hP0 := (posDef_diag_of_matG₁_posDef hG₁ 0).diag_pos (i := (Classical.arbitrary ι,
      Classical.arbitrary ι))
    simpa [calibP] using hP0
  have hp1 : 0 < p 1 := by
    have hP1 := (posDef_diag_of_matG₁_posDef hG₁ 1).diag_pos (i := (Classical.arbitrary ι,
      Classical.arbitrary ι))
    simpa [calibP] using hP1
  let q₀ : ι × ι := (Classical.arbitrary ι, Classical.arbitrary ι)
  let v : RIdx 2 (fun _ : Fin 3 ↦ ι × ι) → ℝ := fun ⟨i, q⟩ ↦
    if q = q₀ then (if i = 0 then -ρ else p 0) else 0
  have hv : v ≠ 0 := fun h0 ↦ by
    have h1 := congr_fun h0 ⟨1, q₀⟩
    simp only [v, ↓reduceIte, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, Pi.zero_apply] at h1
    exact hp0.ne' h1
  have hpos := hG₁.dotProduct_mulVec_pos hv
  simp only [star_trivial] at hpos
  rw [← quadForm_def, quadForm_calib_matG₁] at hpos
  have hsingle : (∑ q : ι × ι,
      (p 0 * (v ⟨0, q⟩) ^ 2 + 2 * ρ * v ⟨0, q⟩ * v ⟨1, q⟩ + p 1 * (v ⟨1, q⟩) ^ 2)) =
      p 0 * (p 0 * p 1 - ρ ^ 2) := by
    rw [Finset.sum_eq_single q₀ (fun q _ hq ↦ by simp [v, hq])
      (fun h ↦ absurd (Finset.mem_univ q₀) h)]
    simp only [v, ↓reduceIte, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide]
    ring
  rw [hsingle] at hpos
  exact ⟨hp0, hp1, sub_pos.mp (pos_of_mul_pos_right hpos hp0.le)⟩

/-- For any nonempty finite index type `ι`, setting `ρ = 1` and `Pᵢ = (1 / 2) I` yields an
indefinite block matrix `matG₁` (violating `PosSemidef` and `PosDef`). -/
theorem calib_paper_params_not_posSemidef [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ¬ (matG₁ (calibA ι) 1 (calibP ι (fun _ ↦ (1 / 2 : ℝ)))).PosSemidef ∧
    ¬ (matG₁ (calibA ι) 1 (calibP ι (fun _ ↦ (1 / 2 : ℝ)))).PosDef := by
  let q₀ : ι × ι := (Classical.arbitrary ι, Classical.arbitrary ι)
  let v : RIdx 2 (fun _ : Fin 3 ↦ ι × ι) → ℝ := fun ⟨i, q⟩ ↦
    if q = q₀ then (if i = 0 then 1 else -1) else 0
  have hnot : ¬ (matG₁ (calibA ι) 1 (calibP ι (fun _ ↦ (1 / 2 : ℝ)))).PosSemidef := fun hG ↦ by
    have hnn := hG.dotProduct_mulVec_nonneg v
    simp only [star_trivial] at hnn
    rw [← quadForm_def, quadForm_calib_matG₁] at hnn
    have hsingle : (∑ q : ι × ι,
        ((1 / 2 : ℝ) * (v ⟨0, q⟩) ^ 2 + 2 * 1 * v ⟨0, q⟩ * v ⟨1, q⟩ +
          (1 / 2 : ℝ) * (v ⟨1, q⟩) ^ 2)) = -1 := by
      rw [Finset.sum_eq_single q₀ (fun q _ hq ↦ by simp [v, hq])
        (fun h ↦ absurd (Finset.mem_univ q₀) h)]
      simp only [v, ↓reduceIte, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide]
      norm_num
    rw [hsingle] at hnn
    norm_num at hnn
  exact ⟨hnot, fun h ↦ hnot h.posSemidef⟩

end CalibrationModel

end

end Papers.arxiv_2204_08273
