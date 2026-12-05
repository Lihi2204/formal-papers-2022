module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changrim Ahn, André LeClair, "On the
   classification of UV completions of integrable $T \bar{T}$ deformations of CFT",
   arXiv:2205.10905 (v1), https://arxiv.org/abs/2205.10905, DOI:
   https://doi.org/10.1007/JHEP08(2022)179. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10905.Plateaux
public import Papers.arxiv_2205_10905.CDD
public import Papers.arxiv_2205_10905.Cosets

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# UV Completions of the Ising Model: Free Majorana Fermion

Formalization of Section 5.1 (Energy operator spectrum: free Majorana fermion, eqs. (1108)–(1191))
from Ahn and LeClair, *On the classification of UV completions of integrable $T \bar{T}$
deformations of CFT*, arXiv:2205.10905 (v1).

## Main declarations

* `majoranaK`, `majoranaXIR`, `isPlateauxIR_majorana`, `cIR_majorana`, `cIR_majorana_eq_gko`:
  1-particle massless Majorana IR data ($K = 0$, $\hat{x}^{\mathrm{IR}} = 1$,
  $c_{\mathrm{IR}} = 1/2 = c([\mathrm{su}(2)]_1)$).
* `isPlateauxUV_majorana_iff`, `not_isPlateauxUV_majorana_of_one_le`,
  `majorana_cdd_count_le_two_iff`, `majorana_cdd_pairs_iff`: UV plateaux bound
  $\hat{k} < 1$ for positive solutions and CDD factor counting $J_T + 2 J_F \le 2$ yielding the
  four pairs $(0, 0)$, $(1, 0)$, $(2, 0)$, and $(0, 1)$.
* `isPlateauxUV_majorana_diagonal_iff`, `cUV_majorana_diagonal`: trivial diagonal case
  $(0, 0)$ with $\hat{K} = -K = 0$, $\hat{x} = 1$, and $c_{\mathrm{UV}} = 1/2 = c_{\mathrm{IR}}$.
* `majoranaXMin`, `isPlateauxUV_majorana_minimal`, `eq_majoranaXMin_of_isPlateauxUV`,
  `cUV_majorana_minimal`, `majorana_minimal_coset_data`: minimal case $(1, 0)$ with CDD factor
  $T_0(\theta)$, unique positive solution $\hat{x} = \varphi^{-1} = (\sqrt{5} - 1) / 2$, and
  tricritical Ising UV central charge $c_{\mathrm{UV}} = 7/10 = c([\mathrm{su}(2)]_2)$.
* `cddT_zero_sq_eq_cddF_half`, `integral_kernelT_zero_and_kernelF_half`,
  `not_isPlateauxUV_majorana_saturated`, `cUV_majorana_saturated`: saturated case $(2, 0)$ with
  $T_0(\theta)^2 = F_{1/2}(\theta)$, $\hat{k} = 1$, and boundary central charge
  $c_{\mathrm{UV}} = 3/2 = c(\mathrm{su}(2)_2)$.
* `superShgAlpha`, `superShgAlpha_add_half`, `integral_kernelF_superShg`,
  `cddT_conj_pair_superShg`, `majorana_superShg_boundary_summary`: marginally deformed saturated
  case $(0, 1)$ corresponding to the massless $\mathcal{N}=1$ super sinh-Gordon model with
  $\alpha = (1 - b^2)/(2(1 + b^2))$, $S^{RL}(\theta) = F_{\alpha + 1/2}(\theta)$, and constant
  boundary $c_{\mathrm{UV}} = 3/2$ for all $b > 0$.

## Source correspondence

* Section 5.1, eqs. (1111)–(1126) of `AhnAndreFINAL2.tex`: IR Majorana setup, $\hat{k}$ bound,
  and CDD factor counting.
* Section 5.1, line 1190 of `AhnAndreFINAL2.tex`: diagonal case $(0, 0)$.
* Section 5.1, eqs. (1134)–(1146) of `AhnAndreFINAL2.tex`: minimal case $(1, 0)$ and
  identification with $[\mathrm{su}(2)]_2$.
* Section 5.1, eqs. (1155)–(1160) of `AhnAndreFINAL2.tex`: saturated case $(2, 0)$ and
  identification with $\mathrm{su}(2)_2$.
* Section 5.1, eqs. (1172)–(1178) of `AhnAndreFINAL2.tex`: marginally deformed saturated case
  $(0, 1)$ and the $\mathcal{N} = 1$ super sinh-Gordon coupling $\alpha(b)$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_10905

/-! ### 1-Particle Majorana Setup, $\hat{k}$ Bound, and CDD Factor Counting -/

/-- The `1 × 1` IR TBA kernel matrix `K = 0` for a single massless Majorana fermion
(`S^{LL} = S^{RR} = -1`). -/
def majoranaK : Matrix (Fin 1) (Fin 1) ℝ := 0

theorem majoranaK_def :
    majoranaK = (0 : Matrix (Fin 1) (Fin 1) ℝ) := (rfl)

@[simp]
theorem majoranaK_apply (a b : Fin 1) : majoranaK a b = 0 := (rfl)

/-- The IR TBA plateau value `x_0 = 1` for a single massless Majorana fermion. -/
def majoranaXIR : Fin 1 → ℝ := fun _ ↦ 1

theorem majoranaXIR_def :
    majoranaXIR = fun (_ : Fin 1) ↦ (1 : ℝ) := (rfl)

@[simp]
theorem majoranaXIR_apply (a : Fin 1) : majoranaXIR a = 1 := (rfl)

/-- `majoranaXIR` satisfies the 1-particle IR TBA plateaux equation with `majoranaK = 0`. -/
theorem isPlateauxIR_majorana : IsPlateauxIR majoranaK majoranaXIR := by
  rw [isPlateauxIR_iff]
  refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
  · rw [majoranaXIR_apply]
    exact zero_lt_one
  · rw [majoranaXIR_apply, inv_one]
    simp

/-- `majoranaXIR` is the unique positive solution of the 1-particle IR plateaux equation. -/
theorem isPlateauxIR_majorana_iff (x : Fin 1 → ℝ) :
    IsPlateauxIR majoranaK x ↔ x = majoranaXIR := by
  rw [isPlateauxIR_iff]
  constructor
  · rintro ⟨_, heq⟩
    have h0 := heq 0
    simp only [Fin.prod_univ_one, majoranaK_apply, Real.rpow_zero] at h0
    ext i
    fin_cases i
    rw [majoranaXIR_apply]
    exact inv_eq_one.mp h0
  · rintro rfl
    exact (isPlateauxIR_iff majoranaK majoranaXIR).mp isPlateauxIR_majorana

/-- The IR central charge of a single massless Majorana fermion is `1 / 2`. -/
theorem cIR_majorana : cIR majoranaXIR = 1 / 2 := by
  rw [cIR_apply, cIRFromY_apply, Fin.sum_univ_one, majoranaXIR_apply]
  have hhalf : (1 + (1 : ℝ))⁻¹ = 1 / 2 := by norm_num
  rw [hhalf, Real.rogersDilogarithm_one_half]
  field_simp [Real.pi_ne_zero]
  norm_num

/-- The Majorana IR central charge matches the `su(2)` level-1 GKO coset `c([su(2)]_1)`. -/
theorem cIR_majorana_eq_gko : cIR majoranaXIR = gkoCosetCentralCharge (.A 1) 1 := by
  rw [cIR_majorana, gko_su2_one]

/-- Scalar characterization of `IsPlateauxUV` for a `1 × 1` Majorana kernel and vector `x`. -/
theorem isPlateauxUV_majorana_iff_vec (khat : ℝ) (x : Fin 1 → ℝ) :
    IsPlateauxUV majoranaK (fun _ _ ↦ khat) x ↔
      0 < x 0 ∧ (x 0)⁻¹ = (1 + (x 0)⁻¹) ^ khat := by
  rw [isPlateauxUV_iff (Khat := (fun _ _ ↦ khat : Matrix (Fin 1) (Fin 1) ℝ)),
    Fin.forall_fin_one, Fin.forall_fin_one, Fin.prod_univ_one, majoranaK_apply, zero_add]

/-- Scalar characterization of the 1-particle Majorana UV plateaux equation. -/
theorem isPlateauxUV_majorana_iff (khat x : ℝ) :
    IsPlateauxUV majoranaK (fun _ _ ↦ khat) (fun _ ↦ x) ↔
      0 < x ∧ x⁻¹ = (1 + x⁻¹) ^ khat :=
  isPlateauxUV_majorana_iff_vec khat (fun _ ↦ x)

/-- Whenever `1 ≤ khat`, the 1-particle Majorana UV plateaux equation admits no positive
solution. -/
theorem not_isPlateauxUV_majorana_of_one_le {khat : ℝ} (hk : 1 ≤ khat) (x : Fin 1 → ℝ) :
    ¬ IsPlateauxUV majoranaK (fun _ _ ↦ khat) x := by
  rw [isPlateauxUV_majorana_iff_vec]
  rintro ⟨hx0, heq⟩
  have hinv_pos : 0 < (x 0)⁻¹ := inv_pos.mpr hx0
  have hbase : 1 ≤ 1 + (x 0)⁻¹ := by linarith
  have hrpow : 1 + (x 0)⁻¹ ≤ (1 + (x 0)⁻¹) ^ khat := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hbase hk
  linarith

/-- Any positive solution of the 1-particle Majorana UV plateaux equation requires `khat < 1`. -/
theorem lt_one_of_isPlateauxUV_majorana {khat : ℝ} {x : Fin 1 → ℝ}
    (hx : IsPlateauxUV majoranaK (fun _ _ ↦ khat) x) : khat < 1 :=
  lt_of_not_ge fun hk ↦ not_isPlateauxUV_majorana_of_one_le hk x hx

/-- Equivalence between `J_T * (1 / 2) + J_F * 1 ≤ 1` in `ℝ` and `J_T + 2 * J_F ≤ 2` in `ℕ`. -/
theorem majorana_cdd_count_le_two_iff (J_T J_F : ℕ) :
    (J_T : ℝ) * (1 / 2) + (J_F : ℝ) * 1 ≤ 1 ↔ J_T + 2 * J_F ≤ 2 := by
  have hreal : (J_T : ℝ) * (1 / 2) + (J_F : ℝ) * 1 ≤ 1 ↔ ((J_T + 2 * J_F : ℕ) : ℝ) ≤ (2 : ℕ) := by
    push_cast
    constructor <;> intro h <;> linarith
  exact hreal.trans Nat.cast_le

/-- Complete enumeration of nonnegative integer pairs `(J_T, J_F)` satisfying
`J_T + 2 * J_F ≤ 2`. -/
theorem majorana_cdd_pairs_iff (J_T J_F : ℕ) :
    J_T + 2 * J_F ≤ 2 ↔
      (J_T, J_F) = (0, 0) ∨ (J_T, J_F) = (1, 0) ∨
        (J_T, J_F) = (2, 0) ∨ (J_T, J_F) = (0, 1) := by
  simp only [Prod.mk.injEq]
  omega

/-- Classification of CDD factor counts `(sT.card, sF.card)` satisfying `khatFromCDD ≤ 1`
when `0 < sin(π * γ k)` on `sF`. -/
theorem khatFromCDD_le_one_iff (sT : Finset ℕ) (β : ℕ → ℝ) (sF : Finset ℕ) (γ : ℕ → ℝ)
    (hsin : ∀ k ∈ sF, 0 < Real.sin (Real.pi * γ k)) :
    khatFromCDD sT β sF γ ≤ 1 ↔
      (sT.card, sF.card) = (0, 0) ∨ (sT.card, sF.card) = (1, 0) ∨
        (sT.card, sF.card) = (2, 0) ∨ (sT.card, sF.card) = (0, 1) := by
  rw [khatFromCDD_eq_add sT β sF γ hsin,
    show (sT.card : ℝ) / 2 + (sF.card : ℝ) = (sT.card : ℝ) * (1 / 2) + (sF.card : ℝ) * 1 by ring,
    majorana_cdd_count_le_two_iff, majorana_cdd_pairs_iff]

/-- Strictly sub-saturated CDD factor counts (`khatFromCDD < 1`) allow only `(0, 0)` and
`(1, 0)`. -/
theorem khatFromCDD_lt_one_iff (sT : Finset ℕ) (β : ℕ → ℝ) (sF : Finset ℕ) (γ : ℕ → ℝ)
    (hsin : ∀ k ∈ sF, 0 < Real.sin (Real.pi * γ k)) :
    khatFromCDD sT β sF γ < 1 ↔
      (sT.card, sF.card) = (0, 0) ∨ (sT.card, sF.card) = (1, 0) := by
  rw [khatFromCDD_eq_add sT β sF γ hsin]
  have hreal : (sT.card : ℝ) / 2 + (sF.card : ℝ) < 1 ↔
      ((sT.card + 2 * sF.card : ℕ) : ℝ) < (2 : ℕ) := by
    push_cast
    constructor <;> intro h <;> linarith
  rw [hreal, Nat.cast_lt]
  simp only [Prod.mk.injEq]
  omega

/-! ### Diagonal / Trivial Case `(0, 0)` -/

/-- For the 1-particle Majorana kernel `majoranaK = 0`, the diagonal matrix `-majoranaK` is `0`.
-/
theorem majoranaKhat_zero_eq_neg : (0 : Matrix (Fin 1) (Fin 1) ℝ) = -majoranaK := by
  rw [majoranaK_def, neg_zero]

/-- In the `(0, 0)` case with no CDD factors, the integrated right-left kernel vanishes. -/
theorem khatFromCDD_majorana_diagonal (β γ : ℕ → ℝ) :
    khatFromCDD ∅ β ∅ γ = 0 := by
  simp [khatFromCDD_apply]

/-- In the diagonal case `Khat = 0 = -majoranaK`, `majoranaXIR` is the unique positive solution
of the UV plateaux equation. -/
theorem isPlateauxUV_majorana_diagonal_iff (x : Fin 1 → ℝ) :
    IsPlateauxUV majoranaK 0 x ↔ x = majoranaXIR := by
  rw [majoranaKhat_zero_eq_neg, isPlateauxUV_diagonal_iff]
  constructor
  · intro hx
    ext i
    rw [majoranaXIR_apply]
    exact hx i
  · intro hx i
    rw [hx, majoranaXIR_apply]

/-- The diagonal `(0, 0)` UV central charge equals `1 / 2`, so there is no RG flow. -/
theorem cUV_majorana_diagonal :
    cUV (fun _ ↦ (1 : ℝ)) majoranaXIR = 1 / 2 := by
  rw [cUV_diagonal, cIR_majorana]
  norm_num

/-- The diagonal `(0, 0)` UV central charge coincides with `cIR majoranaXIR`. -/
theorem cUV_majorana_diagonal_eq_cIR :
    cUV (fun _ ↦ (1 : ℝ)) majoranaXIR = cIR majoranaXIR := by
  rw [cUV_majorana_diagonal, cIR_majorana]

/-! ### Minimal Case `(1, 0)` -/

/-- Rapidities of a single real `T_β` factor can be shifted to `β = 0`. -/
theorem cddT_eq_cddT_zero_shift (β θ : ℂ) : cddT β θ = cddT 0 (θ - β) := by
  simp only [cddT_apply, sub_zero]

/-- Shifting the rapidity translates `kernelT β` to `kernelT 0`. -/
theorem kernelT_eq_kernelT_zero_shift (β θ : ℝ) : kernelT β θ = kernelT 0 (θ - β) := by
  simp only [kernelT_apply, sub_zero]

/-- The integrated right-left kernel of `T_0` equals `1 / 2`. -/
theorem integral_kernelT_zero : ∫ θ : ℝ, kernelT 0 θ / (2 * Real.pi) = 1 / 2 :=
  integral_kernelT 0

/-- For one `T` factor and no `F` factors, `khatFromCDD` evaluates to `1 / 2`. -/
theorem khatFromCDD_majorana_minimal (β γ : ℕ → ℝ) :
    khatFromCDD {0} β ∅ γ = 1 / 2 := by
  rw [khatFromCDD_eq_add _ _ _ _ (fun _ h ↦ False.elim (Finset.notMem_empty _ h))]
  simp

/-- The minimal-case UV plateau value `xhat = φ⁻¹ = (√5 - 1) / 2`. -/
def majoranaXMin : Fin 1 → ℝ := fun _ ↦ Real.goldenRatio⁻¹

theorem majoranaXMin_def :
    majoranaXMin = fun (_ : Fin 1) ↦ Real.goldenRatio⁻¹ := (rfl)

@[simp]
theorem majoranaXMin_apply (a : Fin 1) : majoranaXMin a = Real.goldenRatio⁻¹ := (rfl)

/-- Algebraic expression `φ⁻¹ = (√5 - 1) / 2`. -/
theorem inv_goldenRatio_eq_sqrt_five_sub_one_div_two :
    Real.goldenRatio⁻¹ = (Real.sqrt 5 - 1) / 2 := by
  have h1 := Real.goldenRatio_add_goldenConj
  have h2 := Real.goldenRatio_sub_goldenConj
  have h3 := Real.inv_goldenRatio
  linarith

/-- Golden-ratio fixed-point identity `(1 + φ⁻¹)⁻¹ = φ⁻¹`. -/
theorem inv_one_add_inv_goldenRatio :
    (1 + Real.goldenRatio⁻¹)⁻¹ = Real.goldenRatio⁻¹ := by
  have h1 : 1 + Real.goldenRatio⁻¹ = Real.goldenRatio := by
    rw [Real.inv_goldenRatio, ← sub_eq_add_neg, Real.one_sub_goldenRatio]
  rw [h1]

/-- `majoranaXMin` solves the minimal-case 1-particle UV plateaux equation with `khat = 1 / 2`. -/
theorem isPlateauxUV_majorana_minimal :
    IsPlateauxUV majoranaK (fun _ _ ↦ 1 / 2) majoranaXMin := by
  rw [isPlateauxUV_majorana_iff_vec, majoranaXMin_apply]
  have hphi : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hinv_pos : 0 < Real.goldenRatio⁻¹ := inv_pos.mpr hphi
  refine ⟨hinv_pos, ?_⟩
  rw [inv_inv, add_comm 1 Real.goldenRatio, ← Real.goldenRatio_sq]
  have hsq : (Real.goldenRatio ^ 2) ^ (1 / 2 : ℝ) = Real.goldenRatio := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hphi.le]
    norm_num
  exact hsq.symm

/-- `majoranaXMin` is the unique positive solution to the minimal-case UV plateaux equation. -/
theorem eq_majoranaXMin_of_isPlateauxUV {x : Fin 1 → ℝ}
    (hx : IsPlateauxUV majoranaK (fun _ _ ↦ 1 / 2) x) :
    x = majoranaXMin := by
  rw [isPlateauxUV_majorana_iff_vec] at hx
  obtain ⟨hx0, heq⟩ := hx
  have hnonneg : 0 ≤ 1 + (x 0)⁻¹ := by positivity
  have hsq := congrArg (· ^ (2 : ℕ)) heq
  have hrpow : ((1 + (x 0)⁻¹) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = 1 + (x 0)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
    norm_num
  rw [hrpow] at hsq
  have hxne : x 0 ≠ 0 := hx0.ne'
  have hpoly : (x 0) ^ 2 + x 0 - 1 = 0 := by
    have hmul := congrArg (· * (x 0) ^ 2) hsq
    field_simp [hxne] at hmul
    linarith
  have hphi_poly : (Real.goldenRatio⁻¹) ^ 2 + Real.goldenRatio⁻¹ - 1 = 0 := by
    rw [Real.inv_goldenRatio, neg_sq, Real.goldenConj_sq]
    ring
  have hfact : (x 0 - Real.goldenRatio⁻¹) * (x 0 + Real.goldenRatio⁻¹ + 1) = 0 := by
    linarith [show (x 0 - Real.goldenRatio⁻¹) * (x 0 + Real.goldenRatio⁻¹ + 1) =
      ((x 0) ^ 2 + x 0 - 1) - ((Real.goldenRatio⁻¹) ^ 2 + Real.goldenRatio⁻¹ - 1) by ring]
  have hpos_sum : 0 < x 0 + Real.goldenRatio⁻¹ + 1 := by
    have hphi : 0 < Real.goldenRatio⁻¹ := inv_pos.mpr Real.goldenRatio_pos
    linarith
  have hx_eq : x 0 = Real.goldenRatio⁻¹ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_right hpos_sum.ne')
  ext i
  fin_cases i
  rw [majoranaXMin_apply]
  exact hx_eq

/-- Characterization of the minimal-case UV plateaux solutions. -/
theorem isPlateauxUV_majorana_minimal_iff (x : Fin 1 → ℝ) :
    IsPlateauxUV majoranaK (fun _ _ ↦ 1 / 2) x ↔ x = majoranaXMin :=
  ⟨eq_majoranaXMin_of_isPlateauxUV, fun hx ↦ hx ▸ isPlateauxUV_majorana_minimal⟩

/-- The minimal-case UV central charge is `7 / 10` (the tricritical Ising model). -/
theorem cUV_majorana_minimal : cUV majoranaXMin majoranaXIR = 7 / 10 := by
  rw [cUV_apply, cUVFromY_apply, Fin.sum_univ_one, majoranaXMin_apply,
    inv_one_add_inv_goldenRatio, Real.rogersDilogarithm_inv_goldenRatio, cIR_majorana]
  field_simp [Real.pi_ne_zero]
  norm_num

/-- The minimal-case UV central charge matches `c([su(2)]_2)`. -/
theorem cUV_majorana_minimal_eq_gko :
    cUV majoranaXMin majoranaXIR = gkoCosetCentralCharge (.A 1) 2 := by
  rw [cUV_majorana_minimal, gko_su2_two]

/-- The minimal-case UV central charge equals the `p = 2` unitary minimal model central charge.
-/
theorem cUV_majorana_minimal_eq_unitaryMinimal :
    cUV majoranaXMin majoranaXIR = unitaryMinimalCentralCharge 2 := by
  rw [cUV_majorana_minimal_eq_gko, unitaryMinimalCentralCharge_eq_gko_su2]

/-- Strict $c$-theorem check for the minimal Majorana flow: `c_IR < c_UV`. -/
theorem cIR_lt_cUV_majorana_minimal : cIR majoranaXIR < cUV majoranaXMin majoranaXIR := by
  rw [cIR_majorana, cUV_majorana_minimal]
  norm_num

/-- Complete coset-flow data for the minimal Majorana completion: `c_IR = 1 / 2`,
`c_UV = 7 / 10 = c([su(2)]_2)`, relevant perturbation dimension `6 / 5`, and `N = 1`
supercurrent spin `3 / 2`. -/
theorem majorana_minimal_coset_data :
    cIR majoranaXIR = 1 / 2 ∧
      cIR majoranaXIR = gkoCosetCentralCharge (.A 1) 1 ∧
      cUV majoranaXMin majoranaXIR = 7 / 10 ∧
      cUV majoranaXMin majoranaXIR = gkoCosetCentralCharge (.A 1) 2 ∧
      gkoRelDim (.A 1) 2 = 6 / 5 ∧
      gkoFsusySpin (.A 1) = 3 / 2 :=
  ⟨cIR_majorana, cIR_majorana_eq_gko, cUV_majorana_minimal, cUV_majorana_minimal_eq_gko,
    gkoRelDim_su2_two, gkoFsusySpin_su2⟩

/-! ### Saturated Case `(2, 0)` -/

/-- Conjugate-pair identity at `α = 0`: `T_0(θ)^2 = F_{1/2}(θ)` away from poles. -/
theorem cddT_zero_sq_eq_cddF_half (θ : ℂ) (hden : Complex.sinh θ + Complex.I ≠ 0) :
    cddT 0 θ ^ 2 = cddF (1 / 2) θ := by
  have hden' : Complex.sinh θ + Complex.I * Complex.sin (Real.pi * ((0 : ℂ) + 1 / 2)) ≠ 0 := by
    have hsin : Complex.sin (Real.pi * ((0 : ℂ) + 1 / 2)) = 1 := by
      rw [zero_add, mul_one_div, Complex.sin_pi_div_two]
    simpa only [hsin, mul_one] using hden
  have h := cddT_conj_pair_eq_cddF 0 θ hden'
  simpa only [mul_zero, neg_zero, zero_add, sq] using h

/-- For every real rapidity `θ`, `T_0(θ)^2 = F_{1/2}(θ)` holds unconditionally. -/
theorem cddT_zero_sq_eq_cddF_half_real (θ : ℝ) :
    cddT 0 (θ : ℂ) ^ 2 = cddF (1 / 2) (θ : ℂ) := by
  refine cddT_zero_sq_eq_cddF_half (θ : ℂ) fun h0 ↦ ?_
  have him := congrArg Complex.im h0
  rw [Complex.add_im, ← Complex.ofReal_sinh, Complex.ofReal_im, Complex.I_im, zero_add,
    Complex.zero_im] at him
  exact one_ne_zero him

/-- Pointwise kernel identity `2 * kernelT 0 θ = kernelF (1 / 2) θ` for real `θ`. -/
theorem two_mul_kernelT_zero_eq_kernelF_half (θ : ℝ) :
    2 * kernelT 0 θ = kernelF (1 / 2) θ := by
  rw [kernelT_apply, kernelF_apply, sub_zero, cosh_two_mul_sub_cos_two_mul]
  have hpi : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
  rw [hpi, Real.sin_pi_div_two, one_pow]
  have hch_sq : Real.sinh θ ^ 2 + 1 = Real.cosh θ ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq θ]
  rw [hch_sq]
  have hch_pos : 0 < Real.cosh θ := Real.cosh_pos θ
  field_simp [hch_pos.ne']
  ring

/-- The integrated `F_{1/2}` kernel equals `1`. -/
theorem integral_kernelF_half :
    ∫ θ : ℝ, kernelF (1 / 2) θ / (2 * Real.pi) = 1 :=
  integral_kernelF_pos_Ioo (by norm_num) (by norm_num)

/-- Comparison of integrated kernels in the saturated `(2, 0)` case:
`2 * ∫ (kernelT 0 / 2π) = ∫ (kernelF (1/2) / 2π) = 1`. -/
theorem integral_kernelT_zero_and_kernelF_half :
    2 * (∫ θ : ℝ, kernelT 0 θ / (2 * Real.pi)) =
        ∫ θ : ℝ, kernelF (1 / 2) θ / (2 * Real.pi) ∧
      ∫ θ : ℝ, kernelF (1 / 2) θ / (2 * Real.pi) = 1 := by
  rw [integral_kernelT_zero, integral_kernelF_half]
  norm_num

/-- Two `T` factors give `khatFromCDD = 1`. -/
theorem khatFromCDD_majorana_saturated_T (β γ : ℕ → ℝ) :
    khatFromCDD {0, 1} β ∅ γ = 1 := by
  rw [khatFromCDD_eq_add _ _ _ _ (fun _ h ↦ False.elim (Finset.notMem_empty _ h))]
  norm_num

/-- A single `F_{1/2}` factor gives `khatFromCDD = 1`. -/
theorem khatFromCDD_majorana_saturated_F (β : ℕ → ℝ) :
    khatFromCDD ∅ β {0} (fun _ ↦ 1 / 2) = 1 := by
  rw [khatFromCDD_eq_of_Ioo _ _ _ _ fun _ _ ↦ ⟨by norm_num, by norm_num⟩]
  norm_num

/-- At the saturation coupling `Khat = 1`, there is no strictly positive plateaux solution. -/
theorem not_isPlateauxUV_majorana_saturated (x : Fin 1 → ℝ) :
    ¬ IsPlateauxUV majoranaK (fun _ _ ↦ 1) x :=
  not_isPlateauxUV_majorana_of_one_le le_rfl x

/-- At the saturated boundary `y = 1`, the Majorana UV central charge is `3 / 2`. -/
theorem cUV_majorana_saturated :
    cUVFromY (fun _ ↦ 1) majoranaXIR = 3 / 2 := by
  rw [cUVFromY_saturated, cIR_majorana]
  norm_num

/-- The saturated Majorana UV central charge `3 / 2` equals the level-2 `su(2)` WZW central
charge `c(su(2)_2)`. -/
theorem cUV_majorana_saturated_eq_wzw :
    cUVFromY (fun _ ↦ 1) majoranaXIR = wzwCentralCharge (.A 1) 2 := by
  rw [cUV_majorana_saturated, wzw_su2_two]

/-! ### Marginally Deformed Saturated Case `(0, 1)` -/

/-- Super sinh-Gordon deformation parameter `α(b) = (1 - b^2) / (2 * (1 + b^2))`. -/
def superShgAlpha (b : ℝ) : ℝ :=
  (1 - b ^ 2) / (2 * (1 + b ^ 2))

theorem superShgAlpha_def :
    superShgAlpha = fun b : ℝ ↦ (1 - b ^ 2) / (2 * (1 + b ^ 2)) := (rfl)

@[simp]
theorem superShgAlpha_apply (b : ℝ) :
    superShgAlpha b = (1 - b ^ 2) / (2 * (1 + b ^ 2)) := (rfl)

/-- The shifted CDD index `α(b) + 1 / 2` simplifies to `1 / (1 + b^2)`. -/
theorem superShgAlpha_add_half (b : ℝ) :
    superShgAlpha b + 1 / 2 = 1 / (1 + b ^ 2) := by
  rw [superShgAlpha_apply]
  have hden : 1 + b ^ 2 ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- For every positive coupling `b > 0`, `α(b) + 1 / 2` lies strictly in `(0, 1)`. -/
theorem superShgAlpha_add_half_mem_Ioo {b : ℝ} (hb : 0 < b) :
    0 < superShgAlpha b + 1 / 2 ∧ superShgAlpha b + 1 / 2 < 1 := by
  rw [superShgAlpha_add_half]
  have hsq : 0 < b ^ 2 := sq_pos_of_pos hb
  have hden : 0 < 1 + b ^ 2 := by linarith
  exact ⟨one_div_pos.mpr hden, (div_lt_one hden).mpr (by linarith)⟩

/-- When `0 < b < 1`, the marginal parameter `α(b)` is strictly positive. -/
theorem superShgAlpha_pos {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    0 < superShgAlpha b := by
  rw [superShgAlpha_apply]
  have hsq : b ^ 2 < 1 := by nlinarith
  exact div_pos (by linarith) (by positivity)

/-- At the self-dual coupling `b = 1`, `α(1) = 0`. -/
theorem superShgAlpha_one : superShgAlpha 1 = 0 := by
  rw [superShgAlpha_apply]
  norm_num

/-- For every `b > 0`, the integrated kernel of `F_{α(b) + 1/2}` equals `1`. -/
theorem integral_kernelF_superShg {b : ℝ} (hb : 0 < b) :
    ∫ θ : ℝ, kernelF (superShgAlpha b + 1 / 2) θ / (2 * Real.pi) = 1 := by
  obtain ⟨h0, h1⟩ := superShgAlpha_add_half_mem_Ioo hb
  exact integral_kernelF_pos_Ioo h0 h1

/-- For every `b > 0`, `khatFromCDD` for the single factor `F_{α(b) + 1/2}` equals `1`. -/
theorem khatFromCDD_majorana_superShg {b : ℝ} (hb : 0 < b) (β : ℕ → ℝ) :
    khatFromCDD ∅ β {0} (fun _ ↦ superShgAlpha b + 1 / 2) = 1 := by
  rw [khatFromCDD_eq_of_Ioo _ _ _ _ fun _ _ ↦ superShgAlpha_add_half_mem_Ioo hb]
  norm_num

/-- Real-rapidity conjugate-pair factorization `T_{iπα}(θ) T_{-iπα}(θ) = F_{α + 1/2}(θ)`
whenever `sin(π(α + 1/2)) ≠ 0`. -/
theorem cddT_conj_pair_eq_cddF_real (α θ : ℝ)
    (hsin : Real.sin (Real.pi * (α + 1 / 2)) ≠ 0) :
    cddT (Complex.I * Real.pi * α) (θ : ℂ) * cddT (-Complex.I * Real.pi * α) (θ : ℂ) =
      cddF ((α : ℂ) + 1 / 2) (θ : ℂ) := by
  refine cddT_conj_pair_eq_cddF (α : ℂ) (θ : ℂ) fun h0 ↦ ?_
  have him := congrArg Complex.im h0
  have hcast : Complex.sin ((Real.pi : ℂ) * ((α : ℂ) + 1 / 2)) =
      (Real.sin (Real.pi * (α + 1 / 2)) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.add_im, ← Complex.ofReal_sinh, Complex.ofReal_im, zero_add,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, one_mul, zero_add, Complex.zero_im] at him
  exact hsin him

/-- Conjugate-pair CDD factorization `T_{iπα(b)}(θ) T_{-iπα(b)}(θ) = F_{α(b) + 1/2}(θ)`
across the entire marginal line `b > 0`. -/
theorem cddT_conj_pair_superShg {b : ℝ} (hb : 0 < b) (θ : ℝ) :
    cddT (Complex.I * Real.pi * superShgAlpha b) (θ : ℂ) *
        cddT (-Complex.I * Real.pi * superShgAlpha b) (θ : ℂ) =
      cddF ((superShgAlpha b + 1 / 2 : ℝ) : ℂ) (θ : ℂ) := by
  obtain ⟨h0, h1⟩ := superShgAlpha_add_half_mem_Ioo hb
  have hsin : 0 < Real.sin (Real.pi * (superShgAlpha b + 1 / 2)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0)
      (mul_lt_of_lt_one_right Real.pi_pos h1)
  simpa only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] using cddT_conj_pair_eq_cddF_real (superShgAlpha b) θ hsin.ne'

/-- Marginal invariance of the saturated Majorana UV completion: for every coupling `b > 0`,
`α(b) + 1 / 2 = 1 / (1 + b^2) ∈ (0, 1)`, the integrated kernel remains `1`, and the boundary
central charge stays `3 / 2 = c(su(2)_2)`. -/
theorem majorana_superShg_boundary_summary {b : ℝ} (hb : 0 < b) :
    superShgAlpha b + 1 / 2 = 1 / (1 + b ^ 2) ∧
      (0 < superShgAlpha b + 1 / 2 ∧ superShgAlpha b + 1 / 2 < 1) ∧
      khatFromCDD ∅ (fun _ ↦ 0) {0} (fun _ ↦ superShgAlpha b + 1 / 2) = 1 ∧
      (∫ θ : ℝ, kernelF (superShgAlpha b + 1 / 2) θ / (2 * Real.pi)) = 1 ∧
      cUVFromY (fun _ ↦ 1) majoranaXIR = 3 / 2 ∧
      cUVFromY (fun _ ↦ 1) majoranaXIR = wzwCentralCharge (.A 1) 2 :=
  ⟨superShgAlpha_add_half b, superShgAlpha_add_half_mem_Ioo hb,
    khatFromCDD_majorana_superShg hb _, integral_kernelF_superShg hb,
    cUV_majorana_saturated, cUV_majorana_saturated_eq_wzw⟩

end Papers.arxiv_2205_10905

end

end
