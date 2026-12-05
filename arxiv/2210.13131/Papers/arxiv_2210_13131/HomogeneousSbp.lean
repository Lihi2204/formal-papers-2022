module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustav Eriksson, Jonatan Werpers, David
   Niemelä, Niklas Wik, Valter Zethrin, Ken Mattsson, "Boundary and interface methods for energy
   stable finite difference discretizations of the dynamic beam equation", arXiv:2210.13131,
   https://arxiv.org/abs/2210.13131, DOI: https://doi.org/10.1016/j.jcp.2023.111907. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13131.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Energy-Stable SBP Discretizations of the Homogeneous Dynamic Beam Equation

Semi-discrete energy stability and weighted self-adjointness / negative semidefiniteness for the
homogeneous Euler--Bernoulli dynamic beam equation $b v_{tt} = -a D_4 v + \mathrm{SAT}$ or
$b v_{tt} = -a P D_4 P v$ under clamped and free boundary conditions, together with the half-$N$
splitting criterion for SBP-SAT parameter selection.

## Main declarations

- **Clamped SBP-SAT**:
  `clampedSatBlockMat`, `posSemidef_clampedSatBlockMat_iff`, `posSemidef_clampedSatBlockMat_of_eq`,
  `clampedSatLeftMat`, `clampedSatRightMat`, `clampedSatMat`, `clampedSatSystemMat`,
  `clampedSatBoundaryVecL`, `clampedSatBoundaryVecR`, `clampedSatEnergy`,
  `clampedSatEnergy_nonneg`, `clampedSat_energy_hasDerivAt_zero`,
  `clampedSat_left_energy_hasDerivAt`, `clampedSatSystemMat_isSelfAdjoint_negSemidef`.
- **Clamped SBP-P**:
  `clampedLeftConstraintMat`, `clampedConstraintMat`, `clampedLeftProj`, `clampedProj`,
  `clampedProjSystemMat`, `clampedProjEnergy`, `clampedProjEnergy_nonneg`,
  `clampedProj_left_energy_hasDerivAt`, `clampedProj_energy_hasDerivAt_zero`,
  `mul_clampedProjSystemMat`, `clampedProjSystemMat_isSelfAdjoint_negSemidef`.
- **Free SBP-SAT**:
  `freeSatLeftMat`, `freeSatRightMat`, `freeSatMat`, `freeSatSystemMat`, `freeSatEnergy`,
  `freeSatEnergy_nonneg`, `freeSat_left_energy_hasDerivAt`, `freeSat_energy_hasDerivAt_zero`,
  `mul_freeSatSystemMat`, `freeSatSystemMat_isSelfAdjoint_negSemidef`.
- **Free SBP-P**:
  `freeLeftConstraintMat`, `freeConstraintMat`, `freeLeftProj`, `freeProj`, `freeProjSystemMat`,
  `freeProjEnergy`, `freeProjEnergy_nonneg`, `freeProj_left_energy_hasDerivAt`,
  `freeProj_energy_hasDerivAt_zero`, `mul_freeProjSystemMat`,
  `freeProjSystemMat_isSelfAdjoint_negSemidef`.
- **Half-$N$ splitting criterion**:
  `hasSbpSplit_of_half_posSemidef`.

## Source correspondence

- `report.tex` (`arXiv:2210.13131v1`):
  - Section `\label{sec: sat_single_clamped}` (`\label{eq: disc_SAT_clamped}`,
    `\label{eq: disc_clamp_en_est}`): `clampedSatBlockMat`, `posSemidef_clampedSatBlockMat_iff`,
    `clampedSatLeftMat`, `clampedSatEnergy`, `clampedSat_left_energy_hasDerivAt`,
    `clampedSat_energy_hasDerivAt_zero`, `clampedSatSystemMat_isSelfAdjoint_negSemidef`.
  - Section `\label{sec: proj_single_clamp}` (`\label{eq: P_clamp}`,
    `\label{eq: proj_clamped_en_est}`): `clampedLeftConstraintMat`, `clampedConstraintMat`,
    `clampedLeftProj`, `clampedProj`, `clampedProjSystemMat`, `clampedProjEnergy`,
    `clampedProj_left_energy_hasDerivAt`, `clampedProj_energy_hasDerivAt_zero`,
    `clampedProjSystemMat_isSelfAdjoint_negSemidef`.
  - Section `\label{sec: sat_single_free}` (`\label{eq: disc_SAT_free}`):
    `freeSatLeftMat`, `freeSatMat`, `freeSatSystemMat`, `freeSatEnergy`,
    `freeSat_left_energy_hasDerivAt`, `freeSat_energy_hasDerivAt_zero`,
    `freeSatSystemMat_isSelfAdjoint_negSemidef`.
  - Section `\label{sec: proj_single_free}` (`\label{eq: P_free}`,
    `\label{eq: proj_free_en_est}`): `freeLeftConstraintMat`, `freeConstraintMat`,
    `freeLeftProj`, `freeProj`, `freeProjSystemMat`, `freeProjEnergy`,
    `freeProj_left_energy_hasDerivAt`, `freeProj_energy_hasDerivAt_zero`,
    `freeProjSystemMat_isSelfAdjoint_negSemidef`.
  - Section `\label{sec: num_exp}` (lines 719--724): `hasSbpSplit_of_half_posSemidef`.
-/

@[expose] public section

namespace Papers.arxiv_2210_13131

open scoped Matrix

/-! ### Private Helpers -/

private theorem hasDerivAt_mulVec_apply {κ ι : Type*} [Fintype ι] (Q : Matrix κ ι ℝ)
    {v : ℝ → ι → ℝ} {v' : ι → ℝ} {t : ℝ} (hv : ∀ j, HasDerivAt (fun s ↦ v s j) (v' j) t)
    (i : κ) : HasDerivAt (fun s ↦ (Q *ᵥ v s) i) ((Q *ᵥ v') i) t := by
  have hterm : ∀ j ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun s ↦ Q i j * v s j) (Q i j * v' j) t :=
    fun j _ ↦ (hv j).const_mul (Q i j)
  simpa [Matrix.mulVec, dotProduct] using HasDerivAt.fun_sum hterm

private theorem hasDerivAt_dotProduct_const {m : ℕ} {v : ℝ → Fin m → ℝ} {v' : Fin m → ℝ}
    {t : ℝ} (hv : ∀ i, HasDerivAt (fun s ↦ v s i) (v' i) t) (w : Fin m → ℝ) :
    HasDerivAt (fun s ↦ dotProduct w (v s)) (dotProduct w v') t := by
  simpa [dotProduct] using HasDerivAt.fun_sum fun i _ ↦ (hv i).const_mul (w i)

private theorem dotProduct_vecMulVec_mulVec {m : ℕ} (u₁ u₂ x y : Fin m → ℝ) :
    dotProduct x (Matrix.vecMulVec u₁ u₂ *ᵥ y) = dotProduct u₁ x * dotProduct u₂ y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private theorem transpose_mul_vecMulVec_eq_zero {κ : Type*} {m : ℕ}
    {L : Matrix κ (Fin m) ℝ} {P : Matrix (Fin m) (Fin m) ℝ} (hLP : L * P = 0)
    (i : κ) (w : Fin m → ℝ) : Pᵀ * Matrix.vecMulVec (L i) w = 0 := by
  ext j k
  have hrow : ∑ l : Fin m, L i l * P l j = 0 := by
    simpa [Matrix.mul_apply] using congr_fun (congr_fun hLP i) j
  calc
    (Pᵀ * Matrix.vecMulVec (L i) w) j k
      = ∑ l : Fin m, P l j * (L i l * w k) := by
          simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply]
    _ = (∑ l : Fin m, L i l * P l j) * w k := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ = 0 := by rw [hrow, zero_mul]

private theorem vecMulVec_mul_eq_zero {κ : Type*} {m : ℕ}
    {L : Matrix κ (Fin m) ℝ} {P : Matrix (Fin m) (Fin m) ℝ} (hLP : L * P = 0)
    (w : Fin m → ℝ) (i : κ) : Matrix.vecMulVec w (L i) * P = 0 := by
  ext j k
  have hrow : ∑ l : Fin m, L i l * P l k = 0 := by
    simpa [Matrix.mul_apply] using congr_fun (congr_fun hLP i) k
  calc
    (Matrix.vecMulVec w (L i) * P) j k
      = ∑ l : Fin m, (w j * L i l) * P l k := by simp [Matrix.mul_apply, Matrix.vecMulVec_apply]
    _ = w j * (∑ l : Fin m, L i l * P l k) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ = 0 := by rw [hrow, mul_zero]

private theorem vecMulVec_mulVec_eq_zero {m : ℕ} {u w v : Fin m → ℝ}
    (hwv : dotProduct w v = 0) : Matrix.vecMulVec u w *ᵥ v = 0 := by
  ext i
  have h : ∑ j : Fin m, u i * w j * v j = u i * ∑ j : Fin m, w j * v j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.zero_apply] at hwv ⊢
  rw [h, hwv, mul_zero]

private theorem isSymm_of_neg_posSemidef {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hneg : (-M).PosSemidef) : M.IsSymm := by
  rw [Matrix.IsSymm, ← neg_inj, ← Matrix.transpose_neg]
  exact Matrix.isHermitian_iff_isSymm.mp hneg.isHermitian

private theorem posSemidef_smul_real {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : (c • M).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    exact (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).smul c
  · rw [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hc (by simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg x)

private theorem projEnergy_nonneg_aux {m : ℕ} (S : FourthDerivSbpOp m) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (P : Matrix (Fin m) (Fin m) ℝ) (v vt : Fin m → ℝ) :
    0 ≤ b * hNormSq S.H vt + a * dotProduct (P *ᵥ v) (S.N *ᵥ (P *ᵥ v)) :=
  add_nonneg (mul_nonneg hb.le (hNormSq_nonneg S.H_posDef.posSemidef vt))
    (mul_nonneg ha.le
      (by simpa only [star_trivial] using S.N_posSemidef.dotProduct_mulVec_nonneg (P *ᵥ v)))

private theorem proj_energy_hasDerivAt {m : ℕ} (S : FourthDerivSbpOp m)
    (a b : ℝ) {P : Matrix (Fin m) (Fin m) ℝ}
    (hHP : S.H * P = Pᵀ * S.H) {v vt : ℝ → Fin m → ℝ} {t : ℝ}
    (hv : ∀ i, HasDerivAt (fun s ↦ v s i) (vt t i) t)
    (hvt : ∀ i, HasDerivAt (fun s ↦ vt s i) (((-(a / b) • (P * S.D4 * P)) *ᵥ v t) i) t)
    (hb : b ≠ 0) :
    HasDerivAt (fun s ↦ b * hNormSq S.H (vt s) + a * dotProduct (P *ᵥ v s) (S.N *ᵥ (P *ᵥ v s)))
      (-2 * a * (dotProduct (boundaryLeftVec m) (P *ᵥ vt t) * dotProduct S.d3L (P *ᵥ v t) +
        dotProduct S.d1L (P *ᵥ vt t) * dotProduct S.d2L (P *ᵥ v t) +
        dotProduct (boundaryRightVec m) (P *ᵥ vt t) * dotProduct S.d3R (P *ᵥ v t) -
        dotProduct S.d1R (P *ᵥ vt t) * dotProduct S.d2R (P *ᵥ v t))) t := by
  have h1 := (hasDerivAt_hNormSq S.H_isSymm hvt).const_mul b
  have h2 := (hasDerivAt_quadForm S.N_isSymm (hasDerivAt_mulVec_apply P hv)).const_mul a
  have hcomb := h1.fun_add h2
  have hP_symm : hInner S.H (P *ᵥ (S.D4 *ᵥ (P *ᵥ v t))) (vt t) =
      hInner S.H (P *ᵥ vt t) (S.D4 *ᵥ (P *ᵥ v t)) := by
    rw [hInner_symm S.H_isSymm, hInner_def, hInner_def,
      ← Matrix.vecMul_transpose P (vt t), ← Matrix.dotProduct_mulVec (vt t) Pᵀ,
      Matrix.mulVec_mulVec, hHP, ← Matrix.mulVec_mulVec]
  have hinner :
      b * (2 * hInner S.H ((-(a / b) • (P * S.D4 * P)) *ᵥ v t) (vt t)) +
        a * (2 * dotProduct (P *ᵥ vt t) (S.N *ᵥ (P *ᵥ v t))) =
      -2 * a * (dotProduct (boundaryLeftVec m) (P *ᵥ vt t) * dotProduct S.d3L (P *ᵥ v t) +
        dotProduct S.d1L (P *ᵥ vt t) * dotProduct S.d2L (P *ᵥ v t) +
        dotProduct (boundaryRightVec m) (P *ᵥ vt t) * dotProduct S.d3R (P *ᵥ v t) -
        dotProduct S.d1R (P *ᵥ vt t) * dotProduct S.d2R (P *ᵥ v t)) := by
    rw [Matrix.smul_mulVec, hInner_smul_left, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hP_symm, S.hInner_H_D4]
    field_simp [hb]
    ring
  simpa only [hinner] using hcomb

private theorem proj_left_energy_hasDerivAt_aux {m : ℕ} (S : FourthDerivSbpOp m)
    (a b : ℝ) {P : Matrix (Fin m) (Fin m) ℝ}
    (hb : 0 < b) (hHP : S.H * P = Pᵀ * S.H) {v vt : ℝ → Fin m → ℝ} {t : ℝ}
    (hv : ∀ i, HasDerivAt (fun s ↦ v s i) (vt t i) t)
    (hvt : ∀ i, HasDerivAt (fun s ↦ vt s i) (((-(a / b) • (P * S.D4 * P)) *ᵥ v t) i) t)
    (hR : dotProduct (boundaryRightVec m) (P *ᵥ vt t) * dotProduct S.d3R (P *ᵥ v t) -
      dotProduct S.d1R (P *ᵥ vt t) * dotProduct S.d2R (P *ᵥ v t) = 0) :
    HasDerivAt (fun s ↦ b * hNormSq S.H (vt s) + a * dotProduct (P *ᵥ v s) (S.N *ᵥ (P *ᵥ v s)))
      (-2 * a * (dotProduct (boundaryLeftVec m) (P *ᵥ vt t) * dotProduct S.d3L (P *ᵥ v t) +
        dotProduct S.d1L (P *ᵥ vt t) * dotProduct S.d2L (P *ᵥ v t))) t := by
  have hderiv := proj_energy_hasDerivAt S a b hHP hv hvt hb.ne'
  have hval :
      -2 * a * (dotProduct (boundaryLeftVec m) (P *ᵥ vt t) * dotProduct S.d3L (P *ᵥ v t) +
        dotProduct S.d1L (P *ᵥ vt t) * dotProduct S.d2L (P *ᵥ v t) +
        dotProduct (boundaryRightVec m) (P *ᵥ vt t) * dotProduct S.d3R (P *ᵥ v t) -
        dotProduct S.d1R (P *ᵥ vt t) * dotProduct S.d2R (P *ᵥ v t)) =
      -2 * a * (dotProduct (boundaryLeftVec m) (P *ᵥ vt t) * dotProduct S.d3L (P *ᵥ v t) +
        dotProduct S.d1L (P *ᵥ vt t) * dotProduct S.d2L (P *ᵥ v t)) := by
    linear_combination -2 * a * hR
  simpa only [hval] using hderiv

private theorem mul_projSystemMat_of_eq {m : ℕ} (S : FourthDerivSbpOp m) (a b : ℝ)
    {P : Matrix (Fin m) (Fin m) ℝ} (hb : b ≠ 0) (hHP : S.H * P = Pᵀ * S.H)
    (hPT : Pᵀ * (S.H * S.D4) * P = Pᵀ * S.N * P) :
    (b • S.H) * (-(a / b) • (P * S.D4 * P)) = -(a • Pᵀ * S.N * P) := by
  have hba : b * -(a / b) = -a := by field_simp [hb]
  calc
    (b • S.H) * (-(a / b) • (P * S.D4 * P))
      = (b * -(a / b)) • (S.H * (P * S.D4 * P)) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = -a • ((S.H * P) * S.D4 * P) := by rw [hba]; simp only [Matrix.mul_assoc]
    _ = -a • (Pᵀ * (S.H * S.D4) * P) := by rw [hHP]; simp only [Matrix.mul_assoc]
    _ = -(a • Pᵀ * S.N * P) := by rw [hPT, neg_smul, smul_mul_assoc, smul_mul_assoc]

private theorem isSelfAdjoint_negSemidef_of_mul_proj {m : ℕ} (S : FourthDerivSbpOp m) {a b : ℝ}
    (ha : 0 < a) {P D : Matrix (Fin m) (Fin m) ℝ}
    (hmul : (b • S.H) * D = -(a • Pᵀ * S.N * P)) :
    ((b • S.H) * D).IsSymm ∧ (-((b • S.H) * D)).PosSemidef := by
  have hpos : (-((b • S.H) * D)).PosSemidef := by
    rw [hmul, neg_neg, smul_mul_assoc, smul_mul_assoc]
    have hconj : (Pᵀ * S.N * P).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        S.N_posSemidef.conjTranspose_mul_mul_same P
    exact posSemidef_smul_real hconj ha.le
  exact ⟨isSymm_of_neg_posSemidef hpos, hpos⟩

/-! ### Clamped SBP-SAT -/

section ClampedSat

/-- Boundary $4 \times 4$ block matrix $A$ in the clamped SBP-SAT energy estimate:
$\mathrm{diag}\!\left(\begin{bmatrix} h^{-3}\tau & 1 \\ 1 & h^3 \alpha_{III} \end{bmatrix},
\begin{bmatrix} h^{-1}\sigma & 1 \\ 1 & h \alpha_{II} \end{bmatrix}\right)$. -/
noncomputable def clampedSatBlockMat (h αII αIII σ τ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => h ^ (-3 : ℤ) * τ
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => h ^ 3 * αIII
    | 2, 2 => h⁻¹ * σ
    | 2, 3 => 1
    | 3, 2 => 1
    | 3, 3 => h * αII
    | _, _ => 0

theorem clampedSatBlockMat_def (h αII αIII σ τ : ℝ) :
    clampedSatBlockMat h αII αIII σ τ =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => h ^ (-3 : ℤ) * τ
        | 0, 1 => 1
        | 1, 0 => 1
        | 1, 1 => h ^ 3 * αIII
        | 2, 2 => h⁻¹ * σ
        | 2, 3 => 1
        | 3, 2 => 1
        | 3, 3 => h * αII
        | _, _ => 0 := rfl

@[simp, grind =]
theorem clampedSatBlockMat_apply (h αII αIII σ τ : ℝ) (i j : Fin 4) :
    clampedSatBlockMat h αII αIII σ τ i j =
      match i, j with
        | 0, 0 => h ^ (-3 : ℤ) * τ
        | 0, 1 => 1
        | 1, 0 => 1
        | 1, 1 => h ^ 3 * αIII
        | 2, 2 => h⁻¹ * σ
        | 2, 3 => 1
        | 3, 2 => 1
        | 3, 3 => h * αII
        | _, _ => 0 := rfl

private theorem clampedSatBlockMat_dotProduct_mulVec (h αII αIII σ τ : ℝ) (u v : Fin 4 → ℝ) :
    dotProduct u (clampedSatBlockMat h αII αIII σ τ *ᵥ v) =
      (h ^ (-3 : ℤ) * τ) * (u 0 * v 0) + u 0 * v 1 + u 1 * v 0 + (h ^ 3 * αIII) * (u 1 * v 1) +
        (h⁻¹ * σ) * (u 2 * v 2) + u 2 * v 3 + u 3 * v 2 + (h * αII) * (u 3 * v 3) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, clampedSatBlockMat_apply]
  ring

/-- Symmetry of `clampedSatBlockMat`. -/
theorem clampedSatBlockMat_isSymm (h αII αIII σ τ : ℝ) :
    (clampedSatBlockMat h αII αIII σ τ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [clampedSatBlockMat_apply]

/-- Necessary and sufficient condition for positive semidefiniteness of `clampedSatBlockMat`
when $h, \alpha_{II}, \alpha_{III} > 0$: $\tau \ge 1 / \alpha_{III}$ and
$\sigma \ge 1 / \alpha_{II}$. -/
theorem posSemidef_clampedSatBlockMat_iff {h αII αIII σ τ : ℝ}
    (hh : 0 < h) (hαII : 0 < αII) (hαIII : 0 < αIII) :
    (clampedSatBlockMat h αII αIII σ τ).PosSemidef ↔ 1 / αIII ≤ τ ∧ 1 / αII ≤ σ := by
  have hh3pos : 0 < h ^ 3 * αIII := mul_pos (pow_pos hh 3) hαIII
  have hh1pos : 0 < h * αII := mul_pos hh hαII
  have hh3 : h ^ (-3 : ℤ) * h ^ 3 = 1 := by
    rw [show (-3 : ℤ) = -(3 : ℕ) from rfl, zpow_neg, zpow_natCast,
      inv_mul_cancel₀ (pow_ne_zero 3 hh.ne')]
  have hh1 : h⁻¹ * h = 1 := inv_mul_cancel₀ hh.ne'
  constructor
  · intro hA
    let x₁ : Fin 4 → ℝ := fun i ↦ if i = 0 then h ^ 3 * αIII else if i = 1 then -1 else 0
    let x₂ : Fin 4 → ℝ := fun i ↦ if i = 2 then h * αII else if i = 3 then -1 else 0
    have hq1 := hA.dotProduct_mulVec_nonneg x₁
    have hq2 := hA.dotProduct_mulVec_nonneg x₂
    rw [star_trivial, clampedSatBlockMat_dotProduct_mulVec] at hq1 hq2
    simp only [x₁, x₂, Fin.reduceEq, ↓reduceIte] at hq1 hq2
    have hq1' : 0 ≤ (h ^ 3 * αIII) * (τ * αIII - 1) := by
      calc
        0 ≤ (h ^ (-3 : ℤ) * τ) * ((h ^ 3 * αIII) * (h ^ 3 * αIII)) +
            (h ^ 3 * αIII) * -1 + -1 * (h ^ 3 * αIII) + (h ^ 3 * αIII) * (-1 * -1) +
            (h⁻¹ * σ) * (0 * 0) + 0 * 0 + 0 * 0 + (h * αII) * (0 * 0) := hq1
        _ = (h ^ (-3 : ℤ) * h ^ 3) * (τ * αIII) * (h ^ 3 * αIII) - (h ^ 3 * αIII) := by ring
        _ = (h ^ 3 * αIII) * (τ * αIII - 1) := by rw [hh3]; ring
    have hq2' : 0 ≤ (h * αII) * (σ * αII - 1) := by
      calc
        0 ≤ (h ^ (-3 : ℤ) * τ) * (0 * 0) + 0 * 0 + 0 * 0 + (h ^ 3 * αIII) * (0 * 0) +
            (h⁻¹ * σ) * ((h * αII) * (h * αII)) + (h * αII) * -1 + -1 * (h * αII) +
            (h * αII) * (-1 * -1) := hq2
        _ = (h⁻¹ * h) * (σ * αII) * (h * αII) - (h * αII) := by ring
        _ = (h * αII) * (σ * αII - 1) := by rw [hh1]; ring
    exact ⟨(div_le_iff₀ hαIII).mpr (sub_nonneg.mp (nonneg_of_mul_nonneg_right hq1' hh3pos)),
      (div_le_iff₀ hαII).mpr (sub_nonneg.mp (nonneg_of_mul_nonneg_right hq2' hh1pos))⟩
  · rintro ⟨hτ, hσ⟩
    have hcoef1 : 0 ≤ h ^ (-3 : ℤ) * τ - (h ^ 3 * αIII)⁻¹ := by
      have hid : h ^ (-3 : ℤ) * τ - (h ^ 3 * αIII)⁻¹ = (h ^ 3 * αIII)⁻¹ * (τ * αIII - 1) := by
        rw [show (-3 : ℤ) = -(3 : ℕ) from rfl, zpow_neg, zpow_natCast]
        field_simp [hh.ne', hαIII.ne']
      rw [hid]
      exact mul_nonneg (inv_nonneg.mpr hh3pos.le) (sub_nonneg.mpr ((div_le_iff₀ hαIII).mp hτ))
    have hcoef2 : 0 ≤ h⁻¹ * σ - (h * αII)⁻¹ := by
      have hid : h⁻¹ * σ - (h * αII)⁻¹ = (h * αII)⁻¹ * (σ * αII - 1) := by
        field_simp [hh.ne', hαII.ne']
      rw [hid]
      exact mul_nonneg (inv_nonneg.mpr hh1pos.le) (sub_nonneg.mpr ((div_le_iff₀ hαII).mp hσ))
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (clampedSatBlockMat_isSymm h αII αIII σ τ)) fun x ↦ ?_
    rw [star_trivial, clampedSatBlockMat_dotProduct_mulVec]
    have hsq :
        (h ^ (-3 : ℤ) * τ) * (x 0 * x 0) + x 0 * x 1 + x 1 * x 0 + (h ^ 3 * αIII) * (x 1 * x 1) +
            (h⁻¹ * σ) * (x 2 * x 2) + x 2 * x 3 + x 3 * x 2 + (h * αII) * (x 3 * x 3) =
          (h ^ (-3 : ℤ) * τ - (h ^ 3 * αIII)⁻¹) * (x 0) ^ 2 +
            (h ^ 3 * αIII)⁻¹ * (x 0 + (h ^ 3 * αIII) * x 1) ^ 2 +
            ((h⁻¹ * σ - (h * αII)⁻¹) * (x 2) ^ 2 +
            (h * αII)⁻¹ * (x 2 + (h * αII) * x 3) ^ 2) := by
      field_simp [hh3pos.ne', hh1pos.ne']; ring
    rw [hsq]
    exact add_nonneg
      (add_nonneg (mul_nonneg hcoef1 (sq_nonneg _))
        (mul_nonneg (inv_nonneg.mpr hh3pos.le) (sq_nonneg _)))
      (add_nonneg (mul_nonneg hcoef2 (sq_nonneg _))
        (mul_nonneg (inv_nonneg.mpr hh1pos.le) (sq_nonneg _)))

/-- Positive semidefiniteness of `clampedSatBlockMat` at the equality choice
$\sigma = 1/\alpha_{II}, \tau = 1/\alpha_{III}$. -/
theorem posSemidef_clampedSatBlockMat_of_eq {h αII αIII : ℝ}
    (hh : 0 < h) (hαII : 0 < αII) (hαIII : 0 < αIII) :
    (clampedSatBlockMat h αII αIII (1 / αII) (1 / αIII)).PosSemidef :=
  (posSemidef_clampedSatBlockMat_iff hh hαII hαIII).mpr ⟨le_rfl, le_rfl⟩

/-- Left boundary penalty matrix $B_{c;l}$ for clamped SBP-SAT so that
$\mathrm{SAT}_{c;l} = a H^{-1} B_{c;l} v$. -/
noncomputable def clampedSatLeftMat {m : ℕ} (S : FourthDerivSbpOp m) (τL σL : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  -Matrix.vecMulVec (S.d3L + (S.h ^ (-3 : ℤ) * τL) • boundaryLeftVec m) (boundaryLeftVec m) -
    Matrix.vecMulVec (S.d2L + (S.h⁻¹ * σL) • S.d1L) S.d1L

theorem clampedSatLeftMat_def {m : ℕ} (S : FourthDerivSbpOp m) (τL σL : ℝ) :
    clampedSatLeftMat S τL σL =
      -Matrix.vecMulVec (S.d3L + (S.h ^ (-3 : ℤ) * τL) • boundaryLeftVec m) (boundaryLeftVec m) -
        Matrix.vecMulVec (S.d2L + (S.h⁻¹ * σL) • S.d1L) S.d1L := rfl

/-- Right boundary penalty matrix $B_{c;r}$ for clamped SBP-SAT. -/
noncomputable def clampedSatRightMat {m : ℕ} (S : FourthDerivSbpOp m) (τR σR : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  -Matrix.vecMulVec (S.d3R + (S.h ^ (-3 : ℤ) * τR) • boundaryRightVec m) (boundaryRightVec m) -
    Matrix.vecMulVec (-S.d2R + (S.h⁻¹ * σR) • S.d1R) S.d1R

theorem clampedSatRightMat_def {m : ℕ} (S : FourthDerivSbpOp m) (τR σR : ℝ) :
    clampedSatRightMat S τR σR =
      -Matrix.vecMulVec (S.d3R + (S.h ^ (-3 : ℤ) * τR) • boundaryRightVec m)
          (boundaryRightVec m) -
        Matrix.vecMulVec (-S.d2R + (S.h⁻¹ * σR) • S.d1R) S.d1R := rfl

/-- Full two-sided boundary penalty matrix $B_c = B_{c;l} + B_{c;r}$ for clamped SBP-SAT. -/
noncomputable def clampedSatMat {m : ℕ} (S : FourthDerivSbpOp m) (τL σL τR σR : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  clampedSatLeftMat S τL σL + clampedSatRightMat S τR σR

theorem clampedSatMat_def {m : ℕ} (S : FourthDerivSbpOp m) (τL σL τR σR : ℝ) :
    clampedSatMat S τL σL τR σR = clampedSatLeftMat S τL σL + clampedSatRightMat S τR σR := rfl

/-- Semi-discrete ODE system matrix $b^{-1}(-a D_4 + a H^{-1} B_c)$ for clamped SBP-SAT. -/
noncomputable def clampedSatSystemMat {m : ℕ} (S : FourthDerivSbpOp m) (a b τL σL τR σR : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  b⁻¹ • (-a • S.D4 + a • (S.H⁻¹ * clampedSatMat S τL σL τR σR))

theorem clampedSatSystemMat_def {m : ℕ} (S : FourthDerivSbpOp m) (a b τL σL τR σR : ℝ) :
    clampedSatSystemMat S a b τL σL τR σR =
      b⁻¹ • (-a • S.D4 + a • (S.H⁻¹ * clampedSatMat S τL σL τR σR)) := rfl

/-- Left boundary evaluation vector $w_l(v) = [e_l^\top v, d_{3;l}^\top v, d_{1;l}^\top v,
d_{2;l}^\top v]^\top$. -/
def clampedSatBoundaryVecL {m : ℕ} (S : FourthDerivSbpOp m) (v : Fin m → ℝ) : Fin 4 → ℝ :=
  ![dotProduct (boundaryLeftVec m) v, dotProduct S.d3L v, dotProduct S.d1L v, dotProduct S.d2L v]

theorem clampedSatBoundaryVecL_def {m : ℕ} (S : FourthDerivSbpOp m) (v : Fin m → ℝ) :
    clampedSatBoundaryVecL S v =
      ![dotProduct (boundaryLeftVec m) v, dotProduct S.d3L v,
        dotProduct S.d1L v, dotProduct S.d2L v] := rfl

@[simp, grind =]
theorem clampedSatBoundaryVecL_apply {m : ℕ} (S : FourthDerivSbpOp m) (v : Fin m → ℝ)
    (i : Fin 4) :
    clampedSatBoundaryVecL S v i =
      ![dotProduct (boundaryLeftVec m) v, dotProduct S.d3L v,
        dotProduct S.d1L v, dotProduct S.d2L v] i := rfl

/-- Right boundary evaluation vector $w_r(v) = [e_r^\top v, d_{3;r}^\top v, d_{1;r}^\top v,
-d_{2;r}^\top v]^\top$, signed so `clampedSatBlockMat` applies symmetrically. -/
def clampedSatBoundaryVecR {m : ℕ} (S : FourthDerivSbpOp m) (v : Fin m → ℝ) : Fin 4 → ℝ :=
  ![dotProduct (boundaryRightVec m) v, dotProduct S.d3R v, dotProduct S.d1R v, -dotProduct S.d2R v]

theorem clampedSatBoundaryVecR_def {m : ℕ} (S : FourthDerivSbpOp m) (v : Fin m → ℝ) :
    clampedSatBoundaryVecR S v =
      ![dotProduct (boundaryRightVec m) v, dotProduct S.d3R v,
        dotProduct S.d1R v, -dotProduct S.d2R v] := rfl

@[simp, grind =]
theorem clampedSatBoundaryVecR_apply {m : ℕ} (S : FourthDerivSbpOp m) (v : Fin m → ℝ)
    (i : Fin 4) :
    clampedSatBoundaryVecR S v i =
      ![dotProduct (boundaryRightVec m) v, dotProduct S.d3R v,
        dotProduct S.d1R v, -dotProduct S.d2R v] i := rfl

/-- Semi-discrete clamped SBP-SAT energy
$E = b \|v_t\|_H^2 + a (v^\top \tilde N v + w_l^\top A_l w_l + w_r^\top A_r w_r)$. -/
noncomputable def clampedSatEnergy {m : ℕ} (S : FourthDerivSbpOp m)
    (Ntilde : Matrix (Fin m) (Fin m) ℝ) (a b αII αIII τL σL τR σR : ℝ)
    (v vt : Fin m → ℝ) : ℝ :=
  b * hNormSq S.H vt +
    a * (dotProduct v (Ntilde *ᵥ v) +
      dotProduct (clampedSatBoundaryVecL S v)
        (clampedSatBlockMat S.h αII αIII σL τL *ᵥ clampedSatBoundaryVecL S v) +
      dotProduct (clampedSatBoundaryVecR S v)
        (clampedSatBlockMat S.h αII αIII σR τR *ᵥ clampedSatBoundaryVecR S v))

theorem clampedSatEnergy_def {m : ℕ} (S : FourthDerivSbpOp m)
    (Ntilde : Matrix (Fin m) (Fin m) ℝ) (a b αII αIII τL σL τR σR : ℝ)
    (v vt : Fin m → ℝ) :
    clampedSatEnergy S Ntilde a b αII αIII τL σL τR σR v vt =
      b * hNormSq S.H vt +
        a * (dotProduct v (Ntilde *ᵥ v) +
          dotProduct (clampedSatBoundaryVecL S v)
            (clampedSatBlockMat S.h αII αIII σL τL *ᵥ clampedSatBoundaryVecL S v) +
          dotProduct (clampedSatBoundaryVecR S v)
            (clampedSatBlockMat S.h αII αIII σR τR *ᵥ clampedSatBoundaryVecR S v)) := rfl

private theorem clampedSat_potential_nonneg {m : ℕ} {S : FourthDerivSbpOp m}
    {Ntilde : Matrix (Fin m) (Fin m) ℝ} {αII αIII : ℝ}
    (hsplit : HasSbpSplit S Ntilde αII αIII) {τL σL τR σR : ℝ}
    (hτL : 1 / αIII ≤ τL) (hτR : 1 / αIII ≤ τR) (hσL : 1 / αII ≤ σL) (hσR : 1 / αII ≤ σR)
    (v : Fin m → ℝ) :
    0 ≤ dotProduct v (Ntilde *ᵥ v) +
      dotProduct (clampedSatBoundaryVecL S v)
        (clampedSatBlockMat S.h αII αIII σL τL *ᵥ clampedSatBoundaryVecL S v) +
      dotProduct (clampedSatBoundaryVecR S v)
        (clampedSatBlockMat S.h αII αIII σR τR *ᵥ clampedSatBoundaryVecR S v) := by
  have hAL := (posSemidef_clampedSatBlockMat_iff S.h_pos hsplit.alphaII_pos
    hsplit.alphaIII_pos).mpr ⟨hτL, hσL⟩
  have hAR := (posSemidef_clampedSatBlockMat_iff S.h_pos hsplit.alphaII_pos
    hsplit.alphaIII_pos).mpr ⟨hτR, hσR⟩
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · simpa only [star_trivial] using hsplit.Ntilde_posSemidef.dotProduct_mulVec_nonneg v
  · simpa only [star_trivial] using hAL.dotProduct_mulVec_nonneg (clampedSatBoundaryVecL S v)
  · simpa only [star_trivial] using hAR.dotProduct_mulVec_nonneg (clampedSatBoundaryVecR S v)

/-- Nonnegativity of `clampedSatEnergy` when $a, b > 0$, `HasSbpSplit S Ntilde αII αIII`, and
$\tau_l, \tau_r \ge 1/\alpha_{III}$, $\sigma_l, \sigma_r \ge 1/\alpha_{II}$. -/
theorem clampedSatEnergy_nonneg {m : ℕ} {S : FourthDerivSbpOp m}
    {Ntilde : Matrix (Fin m) (Fin m) ℝ} {a b αII αIII τL σL τR σR : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hsplit : HasSbpSplit S Ntilde αII αIII)
    (hτL : 1 / αIII ≤ τL) (hτR : 1 / αIII ≤ τR)
    (hσL : 1 / αII ≤ σL) (hσR : 1 / αII ≤ σR) (v vt : Fin m → ℝ) :
    0 ≤ clampedSatEnergy S Ntilde a b αII αIII τL σL τR σR v vt := by
  rw [clampedSatEnergy_def]
  exact add_nonneg (mul_nonneg hb.le (hNormSq_nonneg S.H_posDef.posSemidef vt))
    (mul_nonneg ha.le (clampedSat_potential_nonneg hsplit hτL hτR hσL hσR v))

private theorem clampedSat_bilinear_split {m : ℕ} {S : FourthDerivSbpOp m}
    {Ntilde : Matrix (Fin m) (Fin m) ℝ} {αII αIII : ℝ}
    (hsplit : HasSbpSplit S Ntilde αII αIII) (τL σL τR σR : ℝ) (u v : Fin m → ℝ) :
    hInner S.H u (S.D4 *ᵥ v) - dotProduct u (clampedSatMat S τL σL τR σR *ᵥ v) =
      dotProduct u (Ntilde *ᵥ v) +
        dotProduct (clampedSatBoundaryVecL S u)
          (clampedSatBlockMat S.h αII αIII σL τL *ᵥ clampedSatBoundaryVecL S v) +
        dotProduct (clampedSatBoundaryVecR S u)
          (clampedSatBlockMat S.h αII αIII σR τR *ᵥ clampedSatBoundaryVecR S v) := by
  rw [S.hInner_H_D4, hsplit.N_eq]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dotProduct_vecMulVec_mulVec, clampedSatMat_def, clampedSatLeftMat_def, clampedSatRightMat_def,
    Matrix.sub_mulVec, Matrix.neg_mulVec, dotProduct_sub, dotProduct_neg, add_dotProduct,
    smul_dotProduct, neg_dotProduct]
  have hBL : dotProduct (clampedSatBoundaryVecL S u)
      (clampedSatBlockMat S.h αII αIII σL τL *ᵥ clampedSatBoundaryVecL S v) =
      (S.h ^ (-3 : ℤ) * τL) *
          (dotProduct (boundaryLeftVec m) u * dotProduct (boundaryLeftVec m) v) +
        dotProduct (boundaryLeftVec m) u * dotProduct S.d3L v +
        dotProduct S.d3L u * dotProduct (boundaryLeftVec m) v +
        (S.h ^ 3 * αIII) * (dotProduct S.d3L u * dotProduct S.d3L v) +
        (S.h⁻¹ * σL) * (dotProduct S.d1L u * dotProduct S.d1L v) +
        dotProduct S.d1L u * dotProduct S.d2L v + dotProduct S.d2L u * dotProduct S.d1L v +
        (S.h * αII) * (dotProduct S.d2L u * dotProduct S.d2L v) := by
    rw [clampedSatBlockMat_dotProduct_mulVec]; rfl
  have hBR : dotProduct (clampedSatBoundaryVecR S u)
      (clampedSatBlockMat S.h αII αIII σR τR *ᵥ clampedSatBoundaryVecR S v) =
      (S.h ^ (-3 : ℤ) * τR) *
          (dotProduct (boundaryRightVec m) u * dotProduct (boundaryRightVec m) v) +
        dotProduct (boundaryRightVec m) u * dotProduct S.d3R v +
        dotProduct S.d3R u * dotProduct (boundaryRightVec m) v +
        (S.h ^ 3 * αIII) * (dotProduct S.d3R u * dotProduct S.d3R v) +
        (S.h⁻¹ * σR) * (dotProduct S.d1R u * dotProduct S.d1R v) -
        dotProduct S.d1R u * dotProduct S.d2R v - dotProduct S.d2R u * dotProduct S.d1R v +
        (S.h * αII) * (dotProduct S.d2R u * dotProduct S.d2R v) := by
    rw [clampedSatBlockMat_dotProduct_mulVec]
    change (S.h ^ (-3 : ℤ) * τR) *
        (dotProduct (boundaryRightVec m) u * dotProduct (boundaryRightVec m) v) +
        dotProduct (boundaryRightVec m) u * dotProduct S.d3R v +
        dotProduct S.d3R u * dotProduct (boundaryRightVec m) v +
        (S.h ^ 3 * αIII) * (dotProduct S.d3R u * dotProduct S.d3R v) +
        (S.h⁻¹ * σR) * (dotProduct S.d1R u * dotProduct S.d1R v) +
        dotProduct S.d1R u * -dotProduct S.d2R v + -dotProduct S.d2R u * dotProduct S.d1R v +
        (S.h * αII) * (-dotProduct S.d2R u * -dotProduct S.d2R v) = _
    ring
  rw [hBL, hBR]
  ring

private theorem hasDerivAt_clampedSatBoundaryVecL {m : ℕ} (S : FourthDerivSbpOp m)
    {v : ℝ → Fin m → ℝ} {v' : Fin m → ℝ} {t : ℝ}
    (hv : ∀ i, HasDerivAt (fun s ↦ v s i) (v' i) t) (j : Fin 4) :
    HasDerivAt (fun s ↦ clampedSatBoundaryVecL S (v s) j)
      (clampedSatBoundaryVecL S v' j) t := by
  fin_cases j
  · exact hasDerivAt_dotProduct_const hv (boundaryLeftVec m)
  · exact hasDerivAt_dotProduct_const hv S.d3L
  · exact hasDerivAt_dotProduct_const hv S.d1L
  · exact hasDerivAt_dotProduct_const hv S.d2L

private theorem hasDerivAt_clampedSatBoundaryVecR {m : ℕ} (S : FourthDerivSbpOp m)
    {v : ℝ → Fin m → ℝ} {v' : Fin m → ℝ} {t : ℝ}
    (hv : ∀ i, HasDerivAt (fun s ↦ v s i) (v' i) t) (j : Fin 4) :
    HasDerivAt (fun s ↦ clampedSatBoundaryVecR S (v s) j)
      (clampedSatBoundaryVecR S v' j) t := by
  fin_cases j
  · exact hasDerivAt_dotProduct_const hv (boundaryRightVec m)
  · exact hasDerivAt_dotProduct_const hv S.d3R
  · exact hasDerivAt_dotProduct_const hv S.d1R
  · exact (hasDerivAt_dotProduct_const hv S.d2R).neg

/-- Exact energy conservation $\frac{d}{dt} E = 0$ at $t$ for any $C^1$ trajectory solving
the full two-sided clamped SBP-SAT semi-discrete system. -/
theorem clampedSat_energy_hasDerivAt_zero {m : ℕ} {S : FourthDerivSbpOp m}
    {Ntilde : Matrix (Fin m) (Fin m) ℝ} {a b αII αIII τL σL τR σR : ℝ}
    (hb : 0 < b) (hsplit : HasSbpSplit S Ntilde αII αIII)
    {v vt : ℝ → Fin m → ℝ} {t : ℝ}
    (hv : ∀ i, HasDerivAt (fun s ↦ v s i) (vt t i) t)
    (hvt : ∀ i, HasDerivAt (fun s ↦ vt s i)
      ((clampedSatSystemMat S a b τL σL τR σR *ᵥ v t) i) t) :
    HasDerivAt (fun s ↦ clampedSatEnergy S Ntilde a b αII αIII τL σL τR σR (v s) (vt s)) 0 t := by
  have hNtilde_symm : Ntilde.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hsplit.Ntilde_posSemidef.isHermitian
  have hkin := (hasDerivAt_hNormSq S.H_isSymm hvt).const_mul b
  have hNt := hasDerivAt_quadForm hNtilde_symm hv
  have hwL := hasDerivAt_quadForm (clampedSatBlockMat_isSymm S.h αII αIII σL τL)
    (hasDerivAt_clampedSatBoundaryVecL S hv)
  have hwR := hasDerivAt_quadForm (clampedSatBlockMat_isSymm S.h αII αIII σR τR)
    (hasDerivAt_clampedSatBoundaryVecR S hv)
  have hcomb := hkin.fun_add (((hNt.fun_add hwL).fun_add hwR).const_mul a)
  have hHinv : S.H *ᵥ ((S.H⁻¹ * clampedSatMat S τL σL τR σR) *ᵥ v t) =
      clampedSatMat S τL σL τR σR *ᵥ v t := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, S.H_mul_H_inv, Matrix.one_mul]
  have hkin_val :
      b * (2 * hInner S.H (clampedSatSystemMat S a b τL σL τR σR *ᵥ v t) (vt t)) =
        -2 * a * (hInner S.H (vt t) (S.D4 *ᵥ v t) -
          dotProduct (vt t) (clampedSatMat S τL σL τR σR *ᵥ v t)) := by
    rw [clampedSatSystemMat_def, Matrix.smul_mulVec, hInner_smul_left, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, hInner_add_left, hInner_smul_left, hInner_smul_left,
      hInner_symm S.H_isSymm (S.D4 *ᵥ v t) (vt t),
      hInner_symm S.H_isSymm ((S.H⁻¹ * clampedSatMat S τL σL τR σR) *ᵥ v t) (vt t)]
    nth_rw 2 [hInner_def]
    rw [hHinv]
    field_simp [hb.ne']
    ring
  rw [hkin_val, clampedSat_bilinear_split hsplit τL σL τR σR (vt t) (v t)] at hcomb
  simp only [clampedSatEnergy_def]
  convert hcomb using 1
  ring

/-- Left-only clamped SBP-SAT energy conservation $\frac{d}{dt} E = 0$ at $t$ when using
the left-boundary SAT penalty `clampedSatLeftMat` and the right-boundary clamped evaluation terms
$e_r^\top v(t), d_{1;r}^\top v(t)$ vanish. -/
theorem clampedSat_left_energy_hasDerivAt {m : ℕ} {S : FourthDerivSbpOp m}
    {Ntilde : Matrix (Fin m) (Fin m) ℝ} {a b αII αIII τL σL τR σR : ℝ}
    (hb : 0 < b) (hsplit : HasSbpSplit S Ntilde αII αIII)
    {v vt : ℝ → Fin m → ℝ} {t : ℝ}
    (hv : ∀ i, HasDerivAt (fun s ↦ v s i) (vt t i) t)
    (hvt : ∀ i, HasDerivAt (fun s ↦ vt s i)
      (((b⁻¹ • (-a • S.D4 + a • (S.H⁻¹ * clampedSatLeftMat S τL σL))) *ᵥ v t) i) t)
    (heR : dotProduct (boundaryRightVec m) (v t) = 0)
    (hd1R : dotProduct S.d1R (v t) = 0) :
    HasDerivAt (fun s ↦ clampedSatEnergy S Ntilde a b αII αIII τL σL τR σR (v s) (vt s)) 0 t := by
  have hR : clampedSatRightMat S τR σR *ᵥ v t = 0 := by
    rw [clampedSatRightMat_def, Matrix.sub_mulVec, Matrix.neg_mulVec,
      vecMulVec_mulVec_eq_zero heR, vecMulVec_mulVec_eq_zero hd1R, neg_zero, sub_zero]
  have hmat : (S.H⁻¹ * clampedSatLeftMat S τL σL) *ᵥ v t =
      (S.H⁻¹ * clampedSatMat S τL σL τR σR) *ᵥ v t := by
    rw [clampedSatMat_def, Matrix.mul_add, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hR, Matrix.mulVec_zero, add_zero]
  have hode :
      (b⁻¹ • (-a • S.D4 + a • (S.H⁻¹ * clampedSatLeftMat S τL σL))) *ᵥ v t =
        clampedSatSystemMat S a b τL σL τR σR *ᵥ v t := by
    rw [clampedSatSystemMat_def]
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec, hmat]
  exact clampedSat_energy_hasDerivAt_zero hb hsplit hv (fun i ↦ by simpa only [hode] using hvt i)

/-- Weighted self-adjointness and negative semidefiniteness of the clamped SBP-SAT system matrix:
$(b H D).{\mathrm{IsSymm}}$ and $(-(b H D)).{\mathrm{PosSemidef}}$ for
$D = \mathrm{clampedSatSystemMat}\;S\;a\;b\;\tau_l\;\sigma_l\;\tau_r\;\sigma_r$. -/
theorem clampedSatSystemMat_isSelfAdjoint_negSemidef {m : ℕ} {S : FourthDerivSbpOp m}
    {Ntilde : Matrix (Fin m) (Fin m) ℝ} {a b αII αIII τL σL τR σR : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hsplit : HasSbpSplit S Ntilde αII αIII)
    (hτL : 1 / αIII ≤ τL) (hτR : 1 / αIII ≤ τR)
    (hσL : 1 / αII ≤ σL) (hσR : 1 / αII ≤ σR) :
    ((b • S.H) * clampedSatSystemMat S a b τL σL τR σR).IsSymm ∧
      (-((b • S.H) * clampedSatSystemMat S a b τL σL τR σR)).PosSemidef := by
  let D := clampedSatSystemMat S a b τL σL τR σR
  have hmul : -((b • S.H) * D) = a • (S.H * S.D4 - clampedSatMat S τL σL τR σR) := by
    rw [show D = clampedSatSystemMat S a b τL σL τR σR from rfl, clampedSatSystemMat_def,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hb.ne', one_smul,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc,
      S.H_mul_H_inv, Matrix.one_mul]
    simp only [neg_add, neg_smul, neg_neg, smul_sub]
    abel
  have hsymm_diff : (S.H * S.D4 - clampedSatMat S τL σL τR σR).IsSymm := by
    ext i j
    rw [Matrix.transpose_apply, S.H_mul_D4, clampedSatMat_def, clampedSatLeftMat_def,
      clampedSatRightMat_def]
    have hN : S.N j i = S.N i j := by
      simpa only [Matrix.transpose_apply] using congr_fun (congr_fun S.N_isSymm.eq i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Pi.add_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
    rw [hN]
    ring
  have hpos : (-((b • S.H) * D)).PosSemidef := by
    rw [hmul]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (hsymm_diff.smul a)) fun u ↦ ?_
    simp only [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hsub : dotProduct u ((S.H * S.D4 - clampedSatMat S τL σL τR σR) *ᵥ u) =
        hInner S.H u (S.D4 *ᵥ u) - dotProduct u (clampedSatMat S τL σL τR σR *ᵥ u) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, hInner_def, Matrix.mulVec_mulVec]
    rw [hsub, clampedSat_bilinear_split hsplit τL σL τR σR u u]
    exact mul_nonneg ha.le (clampedSat_potential_nonneg hsplit hτL hτR hσL hσR u)
  exact ⟨isSymm_of_neg_posSemidef hpos, hpos⟩

end ClampedSat

/-! ### Clamped SBP-P -/

section ClampedProj

/-- Left clamped boundary constraint matrix $L_c = [e_l^\top; d_{1;l}^\top]$. -/
def clampedLeftConstraintMat {m : ℕ} (S : FourthDerivSbpOp m) : Matrix (Fin 2) (Fin m) ℝ :=
  Matrix.of ![boundaryLeftVec m, S.d1L]

theorem clampedLeftConstraintMat_def {m : ℕ} (S : FourthDerivSbpOp m) :
    clampedLeftConstraintMat S = Matrix.of ![boundaryLeftVec m, S.d1L] := rfl

@[simp, grind =]
theorem clampedLeftConstraintMat_apply {m : ℕ} (S : FourthDerivSbpOp m) (i : Fin 2) (j : Fin m) :
    clampedLeftConstraintMat S i j = ![boundaryLeftVec m, S.d1L] i j := rfl

/-- Full two-sided clamped boundary constraint matrix $L = [e_l^\top; d_{1;l}^\top;
e_r^\top; d_{1;r}^\top]$. -/
def clampedConstraintMat {m : ℕ} (S : FourthDerivSbpOp m) : Matrix (Fin 4) (Fin m) ℝ :=
  Matrix.of ![boundaryLeftVec m, S.d1L, boundaryRightVec m, S.d1R]

theorem clampedConstraintMat_def {m : ℕ} (S : FourthDerivSbpOp m) :
    clampedConstraintMat S = Matrix.of ![boundaryLeftVec m, S.d1L, boundaryRightVec m, S.d1R] :=
  rfl

@[simp, grind =]
theorem clampedConstraintMat_apply {m : ℕ} (S : FourthDerivSbpOp m) (i : Fin 4) (j : Fin m) :
    clampedConstraintMat S i j = ![boundaryLeftVec m, S.d1L, boundaryRightVec m, S.d1R] i j :=
  rfl

private theorem clampedConstraintMat_row_zero {m : ℕ} (S : FourthDerivSbpOp m) :
    clampedConstraintMat S 0 = boundaryLeftVec m := rfl

private theorem clampedConstraintMat_row_one {m : ℕ} (S : FourthDerivSbpOp m) :
    clampedConstraintMat S 1 = S.d1L := rfl

private theorem clampedConstraintMat_row_two {m : ℕ} (S : FourthDerivSbpOp m) :
    clampedConstraintMat S 2 = boundaryRightVec m := rfl

private theorem clampedConstraintMat_row_three {m : ℕ} (S : FourthDerivSbpOp m) :
    clampedConstraintMat S 3 = S.d1R := rfl

/-- Left clamped $H$-orthogonal projection operator $P$. -/
noncomputable def clampedLeftProj {m : ℕ} (S : FourthDerivSbpOp m) : Matrix (Fin m) (Fin m) ℝ :=
  sbpProj S.H (clampedLeftConstraintMat S)

theorem clampedLeftProj_def {m : ℕ} (S : FourthDerivSbpOp m) :
    clampedLeftProj S = sbpProj S.H (clampedLeftConstraintMat S) := rfl

/-- Full two-sided clamped $H$-orthogonal projection operator $P$. -/
noncomputable def clampedProj {m : ℕ} (S : FourthDerivSbpOp m) : Matrix (Fin m) (Fin m) ℝ :=
  sbpProj S.H (clampedConstraintMat S)

theorem clampedProj_def {m : ℕ} (S : FourthDerivSbpOp m) :
    clampedProj S = sbpProj S.H (clampedConstraintMat S) := rfl

/-- Semi-discrete ODE system matrix $-(a/b) P D_4 P$ for clamped SBP-P. -/
noncomputable def clampedProjSystemMat {m : ℕ} (S : FourthDerivSbpOp m) (a b : ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  -(a / b) • (P * S.D4 * P)

theorem clampedProjSystemMat_def {m : ℕ} (S : FourthDerivSbpOp m) (a b : ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) :
    clampedProjSystemMat S a b P = -(a / b) • (P * S.D4 * P) := rfl

/-- Semi-discrete clamped SBP-P energy $E = b \|v_t\|_H^2 + a (P v)^\top N (P v)$. -/
noncomputable def clampedProjEnergy {m : ℕ} (S : FourthDerivSbpOp m) (a b : ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (v vt : Fin m → ℝ) : ℝ :=
  b * hNormSq S.H vt + a * dotProduct (P *ᵥ v) (S.N *ᵥ (P *ᵥ v))

theorem clampedProjEnergy_def {m : ℕ} (S : FourthDerivSbpOp m) (a b : ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (v vt : Fin m → ℝ) :
    clampedProjEnergy S a b P v vt =
      b * hNormSq S.H vt + a * dotProduct (P *ᵥ v) (S.N *ᵥ (P *ᵥ v)) := rfl

/-- Nonnegativity of `clampedProjEnergy` when $a, b > 0$. -/
theorem clampedProjEnergy_nonneg {m : ℕ} (S : FourthDerivSbpOp m) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (P : Matrix (Fin m) (Fin m) ℝ) (v vt : Fin m → ℝ) :
    0 ≤ clampedProjEnergy S a b P v vt :=
  projEnergy_nonneg_aux S ha hb P v vt

/-- Left-only clamped SBP-P energy derivative identity:
$\frac{d}{dt} E = -2 a (e_l^\top \tilde v_t d_{3;l}^\top \tilde v +
d_{1;l}^\top \tilde v_t d_{2;l}^\top \tilde v)$ when right-boundary terms vanish. -/
theorem clampedProj_left_energy_hasDerivAt {m : ℕ} {S : FourthDerivSbpOp m} {a b : ℝ}
    (hb : 0 < b) (hL : Function.Injective (fun y : Fin 2 → ℝ ↦ (clampedLeftConstraintMat S)ᵀ *ᵥ y))
    {v vt : ℝ → Fin m → ℝ} {t : ℝ}
    (hv : ∀ i, HasDerivAt (fun s ↦ v s i) (vt t i) t)
    (hvt : ∀ i, HasDerivAt (fun s ↦ vt s i)
      ((clampedProjSystemMat S a b (clampedLeftProj S) *ᵥ v t) i) t)
    (hR : dotProduct (boundaryRightVec m) (clampedLeftProj S *ᵥ vt t) *
        dotProduct S.d3R (clampedLeftProj S *ᵥ v t) -
      dotProduct S.d1R (clampedLeftProj S *ᵥ vt t) *
        dotProduct S.d2R (clampedLeftProj S *ᵥ v t) = 0) :
    HasDerivAt (fun s ↦ clampedProjEnergy S a b (clampedLeftProj S) (v s) (vt s))
      (-2 * a * (dotProduct (boundaryLeftVec m) (clampedLeftProj S *ᵥ vt t) *
          dotProduct S.d3L (clampedLeftProj S *ᵥ v t) +
        dotProduct S.d1L (clampedLeftProj S *ᵥ vt t) *
          dotProduct S.d2L (clampedLeftProj S *ᵥ v t))) t := by
  simpa only [clampedProjEnergy_def, clampedLeftProj_def] using
    proj_left_energy_hasDerivAt_aux S a b hb (mul_sbpProj_symm S.H_posDef hL) hv
      (fun i ↦ by simpa only [clampedProjSystemMat_def, clampedLeftProj_def] using hvt i)
      (by simpa only [clampedLeftProj_def] using hR)

/-- Exact energy conservation $\frac{d}{dt} E = 0$ at $t$ for the full two-sided clamped SBP-P
system when $y \mapsto L_c^\top y$ is injective. -/
theorem clampedProj_energy_hasDerivAt_zero {m : ℕ} {S : FourthDerivSbpOp m} {a b : ℝ}
    (hb : 0 < b) (hL : Function.Injective (fun y : Fin 4 → ℝ ↦ (clampedConstraintMat S)ᵀ *ᵥ y))
    {v vt : ℝ → Fin m → ℝ} {t : ℝ}
    (hv : ∀ i, HasDerivAt (fun s ↦ v s i) (vt t i) t)
    (hvt : ∀ i, HasDerivAt (fun s ↦ vt s i)
      ((clampedProjSystemMat S a b (clampedProj S) *ᵥ v t) i) t) :
    HasDerivAt (fun s ↦ clampedProjEnergy S a b (clampedProj S) (v s) (vt s)) 0 t := by
  have hderiv := proj_energy_hasDerivAt S a b (mul_sbpProj_symm S.H_posDef hL) hv
    (fun i ↦ by simpa only [clampedProjSystemMat_def, clampedProj_def] using hvt i) hb.ne'
  have h0 : dotProduct (boundaryLeftVec m) (clampedProj S *ᵥ vt t) = 0 := by
    rw [← clampedConstraintMat_row_zero S]
    exact row_dotProduct_sbpProj_eq_zero S.H_posDef hL (vt t) 0
  have h1 : dotProduct S.d1L (clampedProj S *ᵥ vt t) = 0 := by
    rw [← clampedConstraintMat_row_one S]
    exact row_dotProduct_sbpProj_eq_zero S.H_posDef hL (vt t) 1
  have h2 : dotProduct (boundaryRightVec m) (clampedProj S *ᵥ vt t) = 0 := by
    rw [← clampedConstraintMat_row_two S]
    exact row_dotProduct_sbpProj_eq_zero S.H_posDef hL (vt t) 2
  have h3 : dotProduct S.d1R (clampedProj S *ᵥ vt t) = 0 := by
    rw [← clampedConstraintMat_row_three S]
    exact row_dotProduct_sbpProj_eq_zero S.H_posDef hL (vt t) 3
  have hzero :
      -2 * a * (dotProduct (boundaryLeftVec m) (clampedProj S *ᵥ vt t) *
          dotProduct S.d3L (clampedProj S *ᵥ v t) +
        dotProduct S.d1L (clampedProj S *ᵥ vt t) *
          dotProduct S.d2L (clampedProj S *ᵥ v t) +
        dotProduct (boundaryRightVec m) (clampedProj S *ᵥ vt t) *
          dotProduct S.d3R (clampedProj S *ᵥ v t) -
        dotProduct S.d1R (clampedProj S *ᵥ vt t) *
          dotProduct S.d2R (clampedProj S *ᵥ v t)) = 0 := by
    rw [h0, h1, h2, h3]; ring
  simp only [clampedProj_def] at hzero
  simpa only [clampedProjEnergy_def, clampedProj_def, hzero] using hderiv

/-- Matrix identity $(b H) (-\frac{a}{b} P D_4 P) = -(a P^\top N P)$ for clamped SBP-P. -/
theorem mul_clampedProjSystemMat {m : ℕ} {S : FourthDerivSbpOp m} {a b : ℝ}
    (hb : 0 < b) (hL : Function.Injective (fun y : Fin 4 → ℝ ↦ (clampedConstraintMat S)ᵀ *ᵥ y)) :
    (b • S.H) * clampedProjSystemMat S a b (clampedProj S) =
      -(a • (clampedProj S)ᵀ * S.N * clampedProj S) := by
  have hLP : clampedConstraintMat S * clampedProj S = 0 := mul_sbpProj_eq_zero S.H_posDef hL
  have h0 : (clampedProj S)ᵀ * Matrix.vecMulVec (boundaryLeftVec m) S.d3L = 0 := by
    rw [← clampedConstraintMat_row_zero S]; exact transpose_mul_vecMulVec_eq_zero hLP 0 S.d3L
  have h1 : (clampedProj S)ᵀ * Matrix.vecMulVec S.d1L S.d2L = 0 := by
    rw [← clampedConstraintMat_row_one S]; exact transpose_mul_vecMulVec_eq_zero hLP 1 S.d2L
  have h2 : (clampedProj S)ᵀ * Matrix.vecMulVec (boundaryRightVec m) S.d3R = 0 := by
    rw [← clampedConstraintMat_row_two S]; exact transpose_mul_vecMulVec_eq_zero hLP 2 S.d3R
  have h3 : (clampedProj S)ᵀ * Matrix.vecMulVec S.d1R S.d2R = 0 := by
    rw [← clampedConstraintMat_row_three S]; exact transpose_mul_vecMulVec_eq_zero hLP 3 S.d2R
  have hPT : (clampedProj S)ᵀ * (S.H * S.D4) * clampedProj S =
      (clampedProj S)ᵀ * S.N * clampedProj S := by
    rw [S.H_mul_D4, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
      h0, h1, h2, h3, add_zero, add_zero, add_zero, sub_zero]
  exact mul_projSystemMat_of_eq S a b hb.ne' (mul_sbpProj_symm S.H_posDef hL) hPT

/-- Weighted self-adjointness and negative semidefiniteness of the clamped SBP-P system matrix. -/
theorem clampedProjSystemMat_isSelfAdjoint_negSemidef {m : ℕ} {S : FourthDerivSbpOp m}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hL : Function.Injective (fun y : Fin 4 → ℝ ↦ (clampedConstraintMat S)ᵀ *ᵥ y)) :
    ((b • S.H) * clampedProjSystemMat S a b (clampedProj S)).IsSymm ∧
      (-((b • S.H) * clampedProjSystemMat S a b (clampedProj S))).PosSemidef :=
  isSelfAdjoint_negSemidef_of_mul_proj S ha (mul_clampedProjSystemMat hb hL)

end ClampedProj

/-! ### Free SBP-SAT -/

section FreeSat

/-- Left boundary penalty matrix $B_{f;l} = \tau_l d_{1;l} d_{2;l}^\top +
\sigma_l e_l d_{3;l}^\top$ for free SBP-SAT so $\mathrm{SAT}_{f;l} = a H^{-1} B_{f;l} v$. -/
def freeSatLeftMat {m : ℕ} (S : FourthDerivSbpOp m) (τL σL : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  τL • Matrix.vecMulVec S.d1L S.d2L + σL • Matrix.vecMulVec (boundaryLeftVec m) S.d3L

theorem freeSatLeftMat_def {m : ℕ} (S : FourthDerivSbpOp m) (τL σL : ℝ) :
    freeSatLeftMat S τL σL =
      τL • Matrix.vecMulVec S.d1L S.d2L + σL • Matrix.vecMulVec (boundaryLeftVec m) S.d3L := rfl

/-- Right boundary penalty matrix $B_{f;r} = \sigma_r e_r d_{3;r}^\top -
\tau_r d_{1;r} d_{2;r}^\top$ for free SBP-SAT. -/
def freeSatRightMat {m : ℕ} (S : FourthDerivSbpOp m) (τR σR : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  σR • Matrix.vecMulVec (boundaryRightVec m) S.d3R - τR • Matrix.vecMulVec S.d1R S.d2R

theorem freeSatRightMat_def {m : ℕ} (S : FourthDerivSbpOp m) (τR σR : ℝ) :
    freeSatRightMat S τR σR =
      σR • Matrix.vecMulVec (boundaryRightVec m) S.d3R - τR • Matrix.vecMulVec S.d1R S.d2R := rfl

/-- Full two-sided boundary penalty matrix $B_f = B_{f;l} + B_{f;r}$ for free SBP-SAT. -/
def freeSatMat {m : ℕ} (S : FourthDerivSbpOp m) (τL σL τR σR : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  freeSatLeftMat S τL σL + freeSatRightMat S τR σR

theorem freeSatMat_def {m : ℕ} (S : FourthDerivSbpOp m) (τL σL τR σR : ℝ) :
    freeSatMat S τL σL τR σR = freeSatLeftMat S τL σL + freeSatRightMat S τR σR := rfl

/-- Semi-discrete ODE system matrix $b^{-1}(-a D_4 + a H^{-1} B_f)$ for free SBP-SAT. -/
noncomputable def freeSatSystemMat {m : ℕ} (S : FourthDerivSbpOp m) (a b τL σL τR σR : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  b⁻¹ • (-a • S.D4 + a • (S.H⁻¹ * freeSatMat S τL σL τR σR))

theorem freeSatSystemMat_def {m : ℕ} (S : FourthDerivSbpOp m) (a b τL σL τR σR : ℝ) :
    freeSatSystemMat S a b τL σL τR σR =
      b⁻¹ • (-a • S.D4 + a • (S.H⁻¹ * freeSatMat S τL σL τR σR)) := rfl

/-- Semi-discrete free SBP-SAT energy $E = b \|v_t\|_H^2 + a v^\top N v$. -/
noncomputable def freeSatEnergy {m : ℕ} (S : FourthDerivSbpOp m) (a b : ℝ)
    (v vt : Fin m → ℝ) : ℝ :=
  b * hNormSq S.H vt + a * dotProduct v (S.N *ᵥ v)

theorem freeSatEnergy_def {m : ℕ} (S : FourthDerivSbpOp m) (a b : ℝ) (v vt : Fin m → ℝ) :
    freeSatEnergy S a b v vt = b * hNormSq S.H vt + a * dotProduct v (S.N *ᵥ v) := rfl

/-- Nonnegativity of `freeSatEnergy` when $a, b > 0$. -/
theorem freeSatEnergy_nonneg {m : ℕ} (S : FourthDerivSbpOp m) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (v vt : Fin m → ℝ) :
    0 ≤ freeSatEnergy S a b v vt := by
  rw [freeSatEnergy_def]
  simpa only [Matrix.one_mulVec] using projEnergy_nonneg_aux S ha hb 1 v vt

/-- Left-only free SBP-SAT energy derivative formula:
$\frac{d}{dt} E = 2 a (\tau_l - 1) d_{1;l}^\top v_t d_{2;l}^\top v +
2 a (\sigma_l - 1) e_l^\top v_t d_{3;l}^\top v$ when right-boundary terms vanish. -/
theorem freeSat_left_energy_hasDerivAt {m : ℕ} {S : FourthDerivSbpOp m} {a b τL σL : ℝ}
    (hb : 0 < b) {v vt : ℝ → Fin m → ℝ} {t : ℝ}
    (hv : ∀ i, HasDerivAt (fun s ↦ v s i) (vt t i) t)
    (hvt : ∀ i, HasDerivAt (fun s ↦ vt s i)
      (((b⁻¹ • (-a • S.D4 + a • (S.H⁻¹ * freeSatLeftMat S τL σL))) *ᵥ v t) i) t)
    (hR : dotProduct (boundaryRightVec m) (vt t) * dotProduct S.d3R (v t) -
      dotProduct S.d1R (vt t) * dotProduct S.d2R (v t) = 0) :
    HasDerivAt (fun s ↦ freeSatEnergy S a b (v s) (vt s))
      (2 * a * (τL - 1) * dotProduct S.d1L (vt t) * dotProduct S.d2L (v t) +
        2 * a * (σL - 1) * dotProduct (boundaryLeftVec m) (vt t) * dotProduct S.d3L (v t)) t := by
  have hcomb := ((hasDerivAt_hNormSq S.H_isSymm hvt).const_mul b).fun_add
    ((hasDerivAt_quadForm S.N_isSymm hv).const_mul a)
  have hHinv : S.H *ᵥ ((S.H⁻¹ * freeSatLeftMat S τL σL) *ᵥ v t) =
      freeSatLeftMat S τL σL *ᵥ v t := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, S.H_mul_H_inv, Matrix.one_mul]
  have hkin :
      b * (2 * hInner S.H ((b⁻¹ • (-a • S.D4 + a • (S.H⁻¹ * freeSatLeftMat S τL σL))) *ᵥ v t)
          (vt t)) +
        a * (2 * dotProduct (vt t) (S.N *ᵥ v t)) =
      2 * a * (τL - 1) * dotProduct S.d1L (vt t) * dotProduct S.d2L (v t) +
        2 * a * (σL - 1) * dotProduct (boundaryLeftVec m) (vt t) * dotProduct S.d3L (v t) := by
    rw [Matrix.smul_mulVec, hInner_smul_left, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, hInner_add_left,
      hInner_smul_left, hInner_smul_left, hInner_symm S.H_isSymm (S.D4 *ᵥ v t) (vt t),
      hInner_symm S.H_isSymm ((S.H⁻¹ * freeSatLeftMat S τL σL) *ᵥ v t) (vt t)]
    nth_rw 2 [hInner_def]
    rw [hHinv, S.hInner_H_D4, freeSatLeftMat_def]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dotProduct_vecMulVec_mulVec]
    have hbb : b * b⁻¹ = 1 := mul_inv_cancel₀ hb.ne'
    have hleft :
        b * (2 * (b⁻¹ * (-a * (dotProduct (vt t) (S.N *ᵥ v t) +
            dotProduct (boundaryLeftVec m) (vt t) * dotProduct S.d3L (v t) +
            dotProduct S.d1L (vt t) * dotProduct S.d2L (v t) +
            dotProduct (boundaryRightVec m) (vt t) * dotProduct S.d3R (v t) -
            dotProduct S.d1R (vt t) * dotProduct S.d2R (v t)) +
            a * (τL * (dotProduct S.d1L (vt t) * dotProduct S.d2L (v t)) +
              σL * (dotProduct (boundaryLeftVec m) (vt t) * dotProduct S.d3L (v t)))))) +
          a * (2 * dotProduct (vt t) (S.N *ᵥ v t)) =
        2 * a * (τL - 1) * dotProduct S.d1L (vt t) * dotProduct S.d2L (v t) +
          2 * a * (σL - 1) * dotProduct (boundaryLeftVec m) (vt t) * dotProduct S.d3L (v t) -
          2 * a * (dotProduct (boundaryRightVec m) (vt t) * dotProduct S.d3R (v t) -
            dotProduct S.d1R (vt t) * dotProduct S.d2R (v t)) := by
      field_simp [hb.ne']; ring
    rw [hleft, hR, mul_zero, sub_zero]
  simpa only [freeSatEnergy_def, hkin] using hcomb

/-- Matrix identity $(b H) D = -(a N)$ for the free SBP-SAT system matrix at
$\tau_l = \sigma_l = \tau_r = \sigma_r = 1$. -/
theorem mul_freeSatSystemMat {m : ℕ} {S : FourthDerivSbpOp m} {a b : ℝ} (hb : 0 < b) :
    (b • S.H) * freeSatSystemMat S a b 1 1 1 1 = -(a • S.N) := by
  rw [freeSatSystemMat_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ hb.ne', one_smul, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_smul, ← Matrix.mul_assoc, S.H_mul_H_inv, Matrix.one_mul, S.H_mul_D4,
    freeSatMat_def, freeSatLeftMat_def, freeSatRightMat_def, one_smul, one_smul, one_smul,
    one_smul]
  simp only [smul_add, smul_sub, neg_smul]
  abel

/-- Exact energy conservation $\frac{d}{dt} E = 0$ at $t$ for the full two-sided free SBP-SAT
system at the penalty parameter choice $\tau_l = \sigma_l = \tau_r = \sigma_r = 1$. -/
theorem freeSat_energy_hasDerivAt_zero {m : ℕ} {S : FourthDerivSbpOp m} {a b : ℝ}
    (hb : 0 < b) {v vt : ℝ → Fin m → ℝ} {t : ℝ}
    (hv : ∀ i, HasDerivAt (fun s ↦ v s i) (vt t i) t)
    (hvt : ∀ i, HasDerivAt (fun s ↦ vt s i)
      ((freeSatSystemMat S a b 1 1 1 1 *ᵥ v t) i) t) :
    HasDerivAt (fun s ↦ freeSatEnergy S a b (v s) (vt s)) 0 t := by
  have hcomb := ((hasDerivAt_hNormSq S.H_isSymm hvt).const_mul b).fun_add
    ((hasDerivAt_quadForm S.N_isSymm hv).const_mul a)
  have hkin :
      b * (2 * hInner S.H (freeSatSystemMat S a b 1 1 1 1 *ᵥ v t) (vt t)) +
        a * (2 * dotProduct (vt t) (S.N *ᵥ v t)) = 0 := by
    rw [hInner_symm S.H_isSymm (freeSatSystemMat S a b 1 1 1 1 *ᵥ v t) (vt t),
      hInner_def, Matrix.mulVec_mulVec]
    have hmul : b * dotProduct (vt t) ((S.H * freeSatSystemMat S a b 1 1 1 1) *ᵥ v t) =
        -a * dotProduct (vt t) (S.N *ᵥ v t) := by
      rw [← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec, ← Matrix.smul_mul,
        mul_freeSatSystemMat hb, Matrix.neg_mulVec, Matrix.smul_mulVec, dotProduct_neg,
        dotProduct_smul, smul_eq_mul, neg_mul]
    linear_combination 2 * hmul
  simpa only [freeSatEnergy_def, hkin] using hcomb

/-- Weighted self-adjointness and negative semidefiniteness of the free SBP-SAT system matrix at
$\tau_l = \sigma_l = \tau_r = \sigma_r = 1$. -/
theorem freeSatSystemMat_isSelfAdjoint_negSemidef {m : ℕ} {S : FourthDerivSbpOp m}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((b • S.H) * freeSatSystemMat S a b 1 1 1 1).IsSymm ∧
      (-((b • S.H) * freeSatSystemMat S a b 1 1 1 1)).PosSemidef := by
  have hpos : (-((b • S.H) * freeSatSystemMat S a b 1 1 1 1)).PosSemidef := by
    rw [mul_freeSatSystemMat hb, neg_neg]
    exact posSemidef_smul_real S.N_posSemidef ha.le
  exact ⟨isSymm_of_neg_posSemidef hpos, hpos⟩

end FreeSat

/-! ### Free SBP-P -/

section FreeProj

/-- Left free boundary constraint matrix $L_f = [d_{2;l}^\top; d_{3;l}^\top]$. -/
def freeLeftConstraintMat {m : ℕ} (S : FourthDerivSbpOp m) : Matrix (Fin 2) (Fin m) ℝ :=
  Matrix.of ![S.d2L, S.d3L]

theorem freeLeftConstraintMat_def {m : ℕ} (S : FourthDerivSbpOp m) :
    freeLeftConstraintMat S = Matrix.of ![S.d2L, S.d3L] := rfl

@[simp, grind =]
theorem freeLeftConstraintMat_apply {m : ℕ} (S : FourthDerivSbpOp m) (i : Fin 2) (j : Fin m) :
    freeLeftConstraintMat S i j = ![S.d2L, S.d3L] i j := rfl

/-- Full two-sided free boundary constraint matrix $L = [d_{2;l}^\top; d_{3;l}^\top;
d_{2;r}^\top; d_{3;r}^\top]$. -/
def freeConstraintMat {m : ℕ} (S : FourthDerivSbpOp m) : Matrix (Fin 4) (Fin m) ℝ :=
  Matrix.of ![S.d2L, S.d3L, S.d2R, S.d3R]

theorem freeConstraintMat_def {m : ℕ} (S : FourthDerivSbpOp m) :
    freeConstraintMat S = Matrix.of ![S.d2L, S.d3L, S.d2R, S.d3R] := rfl

@[simp, grind =]
theorem freeConstraintMat_apply {m : ℕ} (S : FourthDerivSbpOp m) (i : Fin 4) (j : Fin m) :
    freeConstraintMat S i j = ![S.d2L, S.d3L, S.d2R, S.d3R] i j := rfl

private theorem freeConstraintMat_row_zero {m : ℕ} (S : FourthDerivSbpOp m) :
    freeConstraintMat S 0 = S.d2L := rfl

private theorem freeConstraintMat_row_one {m : ℕ} (S : FourthDerivSbpOp m) :
    freeConstraintMat S 1 = S.d3L := rfl

private theorem freeConstraintMat_row_two {m : ℕ} (S : FourthDerivSbpOp m) :
    freeConstraintMat S 2 = S.d2R := rfl

private theorem freeConstraintMat_row_three {m : ℕ} (S : FourthDerivSbpOp m) :
    freeConstraintMat S 3 = S.d3R := rfl

/-- Left free $H$-orthogonal projection operator $P$. -/
noncomputable def freeLeftProj {m : ℕ} (S : FourthDerivSbpOp m) : Matrix (Fin m) (Fin m) ℝ :=
  sbpProj S.H (freeLeftConstraintMat S)

theorem freeLeftProj_def {m : ℕ} (S : FourthDerivSbpOp m) :
    freeLeftProj S = sbpProj S.H (freeLeftConstraintMat S) := rfl

/-- Full two-sided free $H$-orthogonal projection operator $P$. -/
noncomputable def freeProj {m : ℕ} (S : FourthDerivSbpOp m) : Matrix (Fin m) (Fin m) ℝ :=
  sbpProj S.H (freeConstraintMat S)

theorem freeProj_def {m : ℕ} (S : FourthDerivSbpOp m) :
    freeProj S = sbpProj S.H (freeConstraintMat S) := rfl

/-- Semi-discrete ODE system matrix $-(a/b) P D_4 P$ for free SBP-P. -/
noncomputable def freeProjSystemMat {m : ℕ} (S : FourthDerivSbpOp m) (a b : ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  -(a / b) • (P * S.D4 * P)

theorem freeProjSystemMat_def {m : ℕ} (S : FourthDerivSbpOp m) (a b : ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) :
    freeProjSystemMat S a b P = -(a / b) • (P * S.D4 * P) := rfl

/-- Semi-discrete free SBP-P energy $E = b \|v_t\|_H^2 + a (P v)^\top N (P v)$. -/
noncomputable def freeProjEnergy {m : ℕ} (S : FourthDerivSbpOp m) (a b : ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (v vt : Fin m → ℝ) : ℝ :=
  b * hNormSq S.H vt + a * dotProduct (P *ᵥ v) (S.N *ᵥ (P *ᵥ v))

theorem freeProjEnergy_def {m : ℕ} (S : FourthDerivSbpOp m) (a b : ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (v vt : Fin m → ℝ) :
    freeProjEnergy S a b P v vt =
      b * hNormSq S.H vt + a * dotProduct (P *ᵥ v) (S.N *ᵥ (P *ᵥ v)) := rfl

/-- Nonnegativity of `freeProjEnergy` when $a, b > 0$. -/
theorem freeProjEnergy_nonneg {m : ℕ} (S : FourthDerivSbpOp m) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (P : Matrix (Fin m) (Fin m) ℝ) (v vt : Fin m → ℝ) :
    0 ≤ freeProjEnergy S a b P v vt :=
  projEnergy_nonneg_aux S ha hb P v vt

/-- Left-only free SBP-P energy derivative identity:
$\frac{d}{dt} E = -2 a (e_l^\top \tilde v_t d_{3;l}^\top \tilde v +
d_{1;l}^\top \tilde v_t d_{2;l}^\top \tilde v)$ when right-boundary terms vanish. -/
theorem freeProj_left_energy_hasDerivAt {m : ℕ} {S : FourthDerivSbpOp m} {a b : ℝ}
    (hb : 0 < b) (hL : Function.Injective (fun y : Fin 2 → ℝ ↦ (freeLeftConstraintMat S)ᵀ *ᵥ y))
    {v vt : ℝ → Fin m → ℝ} {t : ℝ}
    (hv : ∀ i, HasDerivAt (fun s ↦ v s i) (vt t i) t)
    (hvt : ∀ i, HasDerivAt (fun s ↦ vt s i)
      ((freeProjSystemMat S a b (freeLeftProj S) *ᵥ v t) i) t)
    (hR : dotProduct (boundaryRightVec m) (freeLeftProj S *ᵥ vt t) *
        dotProduct S.d3R (freeLeftProj S *ᵥ v t) -
      dotProduct S.d1R (freeLeftProj S *ᵥ vt t) *
        dotProduct S.d2R (freeLeftProj S *ᵥ v t) = 0) :
    HasDerivAt (fun s ↦ freeProjEnergy S a b (freeLeftProj S) (v s) (vt s))
      (-2 * a * (dotProduct (boundaryLeftVec m) (freeLeftProj S *ᵥ vt t) *
          dotProduct S.d3L (freeLeftProj S *ᵥ v t) +
        dotProduct S.d1L (freeLeftProj S *ᵥ vt t) *
          dotProduct S.d2L (freeLeftProj S *ᵥ v t))) t := by
  simpa only [freeProjEnergy_def, freeLeftProj_def] using
    proj_left_energy_hasDerivAt_aux S a b hb (mul_sbpProj_symm S.H_posDef hL) hv
      (fun i ↦ by simpa only [freeProjSystemMat_def, freeLeftProj_def] using hvt i)
      (by simpa only [freeLeftProj_def] using hR)

/-- Exact energy conservation $\frac{d}{dt} E = 0$ at $t$ for the full two-sided free SBP-P
system when $y \mapsto L_f^\top y$ is injective. -/
theorem freeProj_energy_hasDerivAt_zero {m : ℕ} {S : FourthDerivSbpOp m} {a b : ℝ}
    (hb : 0 < b) (hL : Function.Injective (fun y : Fin 4 → ℝ ↦ (freeConstraintMat S)ᵀ *ᵥ y))
    {v vt : ℝ → Fin m → ℝ} {t : ℝ}
    (hv : ∀ i, HasDerivAt (fun s ↦ v s i) (vt t i) t)
    (hvt : ∀ i, HasDerivAt (fun s ↦ vt s i)
      ((freeProjSystemMat S a b (freeProj S) *ᵥ v t) i) t) :
    HasDerivAt (fun s ↦ freeProjEnergy S a b (freeProj S) (v s) (vt s)) 0 t := by
  have hderiv := proj_energy_hasDerivAt S a b (mul_sbpProj_symm S.H_posDef hL) hv
    (fun i ↦ by simpa only [freeProjSystemMat_def, freeProj_def] using hvt i) hb.ne'
  have h0 : dotProduct S.d2L (freeProj S *ᵥ v t) = 0 := by
    rw [← freeConstraintMat_row_zero S]
    exact row_dotProduct_sbpProj_eq_zero S.H_posDef hL (v t) 0
  have h1 : dotProduct S.d3L (freeProj S *ᵥ v t) = 0 := by
    rw [← freeConstraintMat_row_one S]
    exact row_dotProduct_sbpProj_eq_zero S.H_posDef hL (v t) 1
  have h2 : dotProduct S.d2R (freeProj S *ᵥ v t) = 0 := by
    rw [← freeConstraintMat_row_two S]
    exact row_dotProduct_sbpProj_eq_zero S.H_posDef hL (v t) 2
  have h3 : dotProduct S.d3R (freeProj S *ᵥ v t) = 0 := by
    rw [← freeConstraintMat_row_three S]
    exact row_dotProduct_sbpProj_eq_zero S.H_posDef hL (v t) 3
  have hzero :
      -2 * a * (dotProduct (boundaryLeftVec m) (freeProj S *ᵥ vt t) *
          dotProduct S.d3L (freeProj S *ᵥ v t) +
        dotProduct S.d1L (freeProj S *ᵥ vt t) *
          dotProduct S.d2L (freeProj S *ᵥ v t) +
        dotProduct (boundaryRightVec m) (freeProj S *ᵥ vt t) *
          dotProduct S.d3R (freeProj S *ᵥ v t) -
        dotProduct S.d1R (freeProj S *ᵥ vt t) *
          dotProduct S.d2R (freeProj S *ᵥ v t)) = 0 := by
    rw [h0, h1, h2, h3]; ring
  simp only [freeProj_def] at hzero
  simpa only [freeProjEnergy_def, freeProj_def, hzero] using hderiv

/-- Matrix identity $(b H) (-\frac{a}{b} P D_4 P) = -(a P^\top N P)$ for free SBP-P. -/
theorem mul_freeProjSystemMat {m : ℕ} {S : FourthDerivSbpOp m} {a b : ℝ}
    (hb : 0 < b) (hL : Function.Injective (fun y : Fin 4 → ℝ ↦ (freeConstraintMat S)ᵀ *ᵥ y)) :
    (b • S.H) * freeProjSystemMat S a b (freeProj S) =
      -(a • (freeProj S)ᵀ * S.N * freeProj S) := by
  have hLP : freeConstraintMat S * freeProj S = 0 := mul_sbpProj_eq_zero S.H_posDef hL
  have h0 : Matrix.vecMulVec S.d1L S.d2L * freeProj S = 0 := by
    rw [← freeConstraintMat_row_zero S]; exact vecMulVec_mul_eq_zero hLP S.d1L 0
  have h1 : Matrix.vecMulVec (boundaryLeftVec m) S.d3L * freeProj S = 0 := by
    rw [← freeConstraintMat_row_one S]; exact vecMulVec_mul_eq_zero hLP (boundaryLeftVec m) 1
  have h2 : Matrix.vecMulVec S.d1R S.d2R * freeProj S = 0 := by
    rw [← freeConstraintMat_row_two S]; exact vecMulVec_mul_eq_zero hLP S.d1R 2
  have h3 : Matrix.vecMulVec (boundaryRightVec m) S.d3R * freeProj S = 0 := by
    rw [← freeConstraintMat_row_three S]; exact vecMulVec_mul_eq_zero hLP (boundaryRightVec m) 3
  have hPT : (freeProj S)ᵀ * (S.H * S.D4) * freeProj S =
      (freeProj S)ᵀ * S.N * freeProj S := by
    rw [S.H_mul_D4, Matrix.mul_assoc ((freeProj S)ᵀ), Matrix.sub_mul, Matrix.add_mul,
      Matrix.add_mul, Matrix.add_mul, h0, h1, h2, h3, add_zero, add_zero, add_zero, sub_zero,
      ← Matrix.mul_assoc]
  exact mul_projSystemMat_of_eq S a b hb.ne' (mul_sbpProj_symm S.H_posDef hL) hPT

/-- Weighted self-adjointness and negative semidefiniteness of the free SBP-P system matrix. -/
theorem freeProjSystemMat_isSelfAdjoint_negSemidef {m : ℕ} {S : FourthDerivSbpOp m}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hL : Function.Injective (fun y : Fin 4 → ℝ ↦ (freeConstraintMat S)ᵀ *ᵥ y)) :
    ((b • S.H) * freeProjSystemMat S a b (freeProj S)).IsSymm ∧
      (-((b • S.H) * freeProjSystemMat S a b (freeProj S))).PosSemidef :=
  isSelfAdjoint_negSemidef_of_mul_proj S ha (mul_freeProjSystemMat hb hL)

end FreeProj

/-! ### Half-$N$ Splitting Criterion -/

section HalfNSplit

/-- Half-$N$ splitting criterion: if $\frac{1}{2} N - h \alpha_{II} (d_{2;l} d_{2;l}^\top +
d_{2;r} d_{2;r}^\top) \ge 0$ and $\frac{1}{2} N - h^3 \alpha_{III} (d_{3;l} d_{3;l}^\top +
d_{3;r} d_{3;r}^\top) \ge 0$ with $\alpha_{II}, \alpha_{III} > 0$, then `HasSbpSplit` holds for
their sum. -/
theorem hasSbpSplit_of_half_posSemidef {m : ℕ} (S : FourthDerivSbpOp m) {αII αIII : ℝ}
    (hαII : 0 < αII) (hαIII : 0 < αIII)
    (hNII : ((1 / 2 : ℝ) • S.N -
      (S.h * αII) • (Matrix.vecMulVec S.d2L S.d2L + Matrix.vecMulVec S.d2R S.d2R)).PosSemidef)
    (hNIII : ((1 / 2 : ℝ) • S.N -
      (S.h ^ 3 * αIII) • (Matrix.vecMulVec S.d3L S.d3L +
        Matrix.vecMulVec S.d3R S.d3R)).PosSemidef) :
    HasSbpSplit S
      (((1 / 2 : ℝ) • S.N -
        (S.h * αII) • (Matrix.vecMulVec S.d2L S.d2L + Matrix.vecMulVec S.d2R S.d2R)) +
        ((1 / 2 : ℝ) • S.N -
        (S.h ^ 3 * αIII) • (Matrix.vecMulVec S.d3L S.d3L + Matrix.vecMulVec S.d3R S.d3R)))
      αII αIII := by
  rw [hasSbpSplit_iff]
  refine ⟨hαII, hαIII, hNII.add hNIII, ?_⟩
  calc
    S.N = (1 : ℝ) • S.N := (one_smul ℝ S.N).symm
    _ = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • S.N := by norm_num
    _ = (1 / 2 : ℝ) • S.N + (1 / 2 : ℝ) • S.N := add_smul _ _ _
    _ = ((1 / 2 : ℝ) • S.N -
          (S.h * αII) • (Matrix.vecMulVec S.d2L S.d2L + Matrix.vecMulVec S.d2R S.d2R)) +
          ((1 / 2 : ℝ) • S.N -
          (S.h ^ 3 * αIII) • (Matrix.vecMulVec S.d3L S.d3L + Matrix.vecMulVec S.d3R S.d3R)) +
          (S.h * αII) • (Matrix.vecMulVec S.d2L S.d2L + Matrix.vecMulVec S.d2R S.d2R) +
          (S.h ^ 3 * αIII) • (Matrix.vecMulVec S.d3L S.d3L + Matrix.vecMulVec S.d3R S.d3R) := by
        abel

end HalfNSplit

end Papers.arxiv_2210_13131
