module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsuo Kuniba, Grégoire Misguich, Vincent
   Pasquier, "Current correlations, Drude weights and large deviations in a box-ball system",
   arXiv:2201.13126, https://arxiv.org/abs/2201.13126, DOI:
   https://doi.org/10.1088/1751-8121/ac6d8c. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2201_13126.NormalModes

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Family of Flux Jacobians

Formalizes Section 2.6.2 of Kuniba--Misguich--Pasquier
(`arXiv:2201.13126`): the equation-of-state family of flux Jacobians $A^{(l)}$ and their spectral
diagonalization, commutativity, and block-triangular structure. Normal modes and the equation of
state are in `Papers.arxiv_2201_13126.NormalModes`; covariance and Drude matrices (Section
2.6.3) are in `Papers.arxiv_2201_13126.CovarianceMatrices`.

## Main declarations

- `BoxBallSystem.velMat1T`, `BoxBallSystem.velDiag1T`, `BoxBallSystem.sigmaDiag1T`,
  `BoxBallSystem.dressingGM1T`: 1T infinite matrices (`VVS`, `gmm`).
- `BoxBallSystem.fluxJacobianEOS`, `BoxBallSystem.fluxJacobian1T`,
  `BoxBallSystem.fluxJacobianMat1T`: equation-of-state flux Jacobian $A^{(l)}$ (`Ass`, `fjac`) and
  chain-rule identity `fluxJacobian1T_chain_rule_y`.
- `BoxBallSystem.fluxJacobian1T_mul_vel1T`, `BoxBallSystem.fluxJacobianMat1T_similarity_velMat`,
  `BoxBallSystem.fluxJacobianMat1T_similarity_gm`, `BoxBallSystem.fluxJacobianMat1T_one`,
  `BoxBallSystem.fluxJacobianMat1T_comm`: eigenvector diagonalization (`avvv`, `vsig`),
  $A^{(1)} = I$, and commutativity $[A^{(l)}, A^{(l')}] = 0$.
- `BoxBallSystem.fluxJacobianTopLeft`, `BoxBallSystem.fluxJacobianVecU`,
  `BoxBallSystem.fluxJacobianEOS_topRight_zero`, `BoxBallSystem.fluxJacobianEOS_bottomRight`,
  `BoxBallSystem.fluxJacobianEOS_bottomLeft`, `BoxBallSystem.fluxJacobianTopLeft_three`:
  block-triangular decomposition and explicit $3 \times 3$ block $\mathscr{A}^{(3)}$.

## Source correspondence

From `bbs_current_fluctuations.tex` (`arXiv:2201.13126`):
- Sec. 2.6.2 (--, lines 938--1033): equation-of-state flux
  Jacobians, eigenvector diagonalization, commutativity, block structure, and $\mathscr{A}^{(3)}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_13126

namespace BoxBallSystem

open Filter Finset
open scoped Topology

private lemma sum_range_succ_shift (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, f (k + 1) = ∑ i ∈ Finset.Ico 1 (m + 1), f i := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm 1 k]

/-! ### 3. 1T Infinite Matrices, Flux Jacobians, Spectral Diagonalization, and Block Structure -/

/-- Infinite velocity matrix $V = (v^{(i+1)}_{j+1}(z))_{i,j \ge 0}$ (`VVS`, line 941). -/
noncomputable def velMat1T (z : ℝ) (i j : ℕ) : ℝ := vel1T (i + 1) z (j + 1)

/-- Definitional equality for `BoxBallSystem.velMat1T`. -/
lemma velMat1T_def (z : ℝ) (i j : ℕ) : velMat1T z i j = vel1T (i + 1) z (j + 1) := by rfl

/-- Diagonal velocity matrix $V^{(l)}_d = \mathrm{diag}(v^{(l)}_1, v^{(l)}_2, \ldots)$ (`VVS`). -/
noncomputable def velDiag1T (l : ℕ) (z : ℝ) (i j : ℕ) : ℝ :=
  infDiag (fun k ↦ vel1T l z (k + 1)) i j

/-- Definitional equality for `BoxBallSystem.velDiag1T`. -/
lemma velDiag1T_def (l : ℕ) (z : ℝ) (i j : ℕ) :
    velDiag1T l z i j = infDiag (fun k ↦ vel1T l z (k + 1)) i j := by rfl

/-- Diagonal hole-density matrix $\hat{\sigma} = \mathrm{diag}(\sigma_1, \sigma_2, \ldots)$. -/
noncomputable def sigmaDiag1T (z : ℝ) (i j : ℕ) : ℝ := infDiag (fun k ↦ sigma1T z (k + 1)) i j

/-- Definitional equality for `BoxBallSystem.sigmaDiag1T`. -/
lemma sigmaDiag1T_def (z : ℝ) (i j : ℕ) :
    sigmaDiag1T z i j = infDiag (fun k ↦ sigma1T z (k + 1)) i j := by rfl

/-- 1T dressed kernel matrix $(GM)_{i,j}$ at $y_{1T}(z)$ for $0 \le z < 1$. -/
noncomputable def dressingGM1T {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i j : ℕ) : ℝ :=
  dressingGM (fun k ↦ y1T z (k + 1)) (fun k ↦ y1T_nonneg hz0 hz1 (k + 1))
    (summable_sq_mul_y1T hz0 hz1) i j

/-- Definitional equality for `BoxBallSystem.dressingGM1T`. -/
lemma dressingGM1T_def {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i j : ℕ) :
    dressingGM1T hz0 hz1 i j =
      dressingGM (fun k ↦ y1T z (k + 1)) (fun k ↦ y1T_nonneg hz0 hz1 (k + 1))
        (summable_sq_mul_y1T hz0 hz1) i j := by rfl

/-- Explicit 1T matrix element $(GM)_{i,j} = 2\sigma_{i+1}(z) v^{(j+1)}_{i+1}(z)$. -/
theorem dressingGM1T_eq {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i j : ℕ) :
    dressingGM1T hz0 hz1 i j = 2 * sigma1T z (i + 1) * vel1T (j + 1) z (i + 1) :=
  dressingGM_y1T hz0 hz1 _ _ i j

/-- Matrix identity $GM = M G^t$ (`vsig`, line 977). -/
theorem dressingGM_eq_kernelM_mul_transpose (y : ℕ → ℝ) (hy0 : ∀ k, 0 ≤ y k)
    (hy_sum : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2) * y k) (i j : ℕ) :
    dressingGM y hy0 hy_sum i j =
      infMatMul (fun a b ↦ kernelM (a + 1) (b + 1))
        (infMatTranspose (dressingMatrixEntry y hy0 hy_sum)) i j := by
  rw [dressingGM_comm, dressingGM_def, infMatMul_def]
  exact tsum_congr fun k ↦ by rw [infMatTranspose_def, kernelM_comm, mul_comm]

/-- Matrix factorization $GM = 2\hat{\sigma} V^t$ (`line 978`). -/
theorem dressingGM1T_eq_two_sigmaDiag_mul_velMat_transpose {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (i j : ℕ) :
    dressingGM1T hz0 hz1 i j =
      2 * infMatMul (sigmaDiag1T z) (infMatTranspose (velMat1T z)) i j := by
  rw [dressingGM1T_eq hz0 hz1 i j, infMatMul_def,
    tsum_eq_single i fun k hki ↦ by simp [sigmaDiag1T_def, infDiag_def, Ne.symm hki]]
  simp only [sigmaDiag1T_def, infDiag_def, ↓reduceIte, infMatTranspose_def, velMat1T_def]; ring

/-- Matrix factorization $GM = 2 V \hat{\sigma}$ (`line 978`). -/
theorem dressingGM1T_eq_two_velMat_mul_sigmaDiag {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i j : ℕ) :
    dressingGM1T hz0 hz1 i j = 2 * infMatMul (velMat1T z) (sigmaDiag1T z) i j := by
  rw [dressingGM1T_def, dressingGM_comm, ← dressingGM1T_def hz0 hz1, dressingGM1T_eq hz0 hz1 j i,
    infMatMul_def, tsum_eq_single j fun k hkj ↦ by simp [sigmaDiag1T_def, infDiag_def, hkj]]
  simp only [sigmaDiag1T_def, infDiag_def, ↓reduceIte, velMat1T_def]; ring

/-- Matrix normal-mode derivative $\frac{\partial \sigma}{\partial y} = -GM\hat{\sigma}$ (`gmm`). -/
theorem deriv_sigmaDressed_y1T_eq_neg_gm_sigmaDiag {z : ℝ} (hz : z ∈ Set.Ioo 0 1) (i j : ℕ) :
    deriv (fun t ↦ dressingOpUpdate (fun k ↦ y1T z (k + 1))
      (fun k ↦ y1T_nonneg hz.1.le hz.2 (k + 1)) (summable_sq_mul_y1T hz.1.le hz.2)
      j t (fun _ ↦ 1) linearly_bounded_one i) (y1T z (j + 1)) =
      -infMatMul (dressingGM1T hz.1.le hz.2) (sigmaDiag1T z) i j := by
  rw [(hasDerivAt_sigmaDressed_y1T_update_gm hz _ _ linearly_bounded_one i j).deriv,
    infMatMul_def, tsum_eq_single j fun k hkj ↦ by simp [sigmaDiag1T_def, infDiag_def, hkj]]
  simp [dressingGM1T_def, sigmaDiag1T_def, infDiag_def]

/-- Matrix normal-mode derivative
$\frac{\partial (\sigma v^{(l)})}{\partial y} = -GM V^{(l)}_d \hat{\sigma}$ (`gmm`). -/
theorem deriv_holeCurrentDressed_y1T_eq_neg_gm_velDiag_sigmaDiag (l : ℕ) {z : ℝ}
    (hz : z ∈ Set.Ioo 0 1) (i j : ℕ) :
    deriv (fun t ↦ dressingOpUpdate (fun k ↦ y1T z (k + 1))
      (fun k ↦ y1T_nonneg hz.1.le hz.2 (k + 1)) (summable_sq_mul_y1T hz.1.le hz.2)
      j t (fun k ↦ kappaBare l (k + 1)) (linearly_bounded_kappaBare l) i) (y1T z (j + 1)) =
      -infMatMul (dressingGM1T hz.1.le hz.2)
        (infMatMul (velDiag1T l z) (sigmaDiag1T z)) i j := by
  rw [(hasDerivAt_holeCurrentDressed_y1T_update_gm l hz _ _ (linearly_bounded_kappaBare l) i
    j).deriv]
  have hdiag : ∀ k, infMatMul (velDiag1T l z) (sigmaDiag1T z) k j =
      if k = j then vel1T l z (j + 1) * sigma1T z (j + 1) else 0 := fun k ↦ by
    rw [infMatMul_def, tsum_eq_single j fun m hmj ↦ by simp [sigmaDiag1T_def, infDiag_def, hmj]]
    by_cases hkj : k = j <;> simp [velDiag1T_def, sigmaDiag1T_def, infDiag_def, hkj]
  rw [infMatMul_def, tsum_eq_single j fun k hkj ↦ by rw [hdiag k]; simp [hkj], hdiag j]
  simp only [↓reduceIte, dressingGM1T_def]; ring

/-- Equation-of-state flux Jacobian $A^{(l) j}_i(\sigma) =
\partial j^{(l)\mathrm{hole}}_i(\sigma) / \partial \sigma_j$ (`Ass`, line 968). -/
noncomputable def fluxJacobianEOS (l : ℕ) (σ : ℕ → ℝ) (i j : ℕ) : ℝ :=
  deriv (fun s ↦ holeCurrentEOS l (Function.update σ j s) i) (σ j)
/-- Definitional equality for `BoxBallSystem.fluxJacobianEOS`. -/
lemma fluxJacobianEOS_def (l : ℕ) (σ : ℕ → ℝ) (i j : ℕ) :
    fluxJacobianEOS l σ i j =
      deriv (fun s ↦ holeCurrentEOS l (Function.update σ j s) i) (σ j) := by rfl

@[simp, grind =] lemma fluxJacobianEOS_zero_left (σ : ℕ → ℝ) (i j : ℕ) :
    fluxJacobianEOS 0 σ i j = 0 := by simp [fluxJacobianEOS_def]

@[simp, grind =] lemma fluxJacobianEOS_zero_row (l : ℕ) (σ : ℕ → ℝ) (j : ℕ) :
    fluxJacobianEOS l σ 0 j = 0 := by simp [fluxJacobianEOS_def]

private lemma sigmaExt_update_of_ne_zero {σ : ℕ → ℝ} {j : ℕ} (hj : 1 ≤ j) (s : ℝ) (m : ℕ) :
    sigmaExt (Function.update σ j s) m = Function.update (sigmaExt σ) j s m := by
  cases m with
  | zero => simp [Function.update_of_ne (by omega : 0 ≠ j)]
  | succ m =>
    rw [sigmaExt_succ]
    by_cases hmj : m + 1 = j
    · subst hmj; simp
    · simp [Function.update_of_ne hmj]

/-- Row finite-support property: $A^{(l) j}_i(\sigma) = 0$ whenever $j > \max(i, l)$. -/
theorem fluxJacobianEOS_eq_zero_of_gt_max (l : ℕ) (σ : ℕ → ℝ) {i j : ℕ} (hj : max i l < j) :
    fluxJacobianEOS l σ i j = 0 := by
  rw [fluxJacobianEOS_def]
  have hconst : (fun s ↦ holeCurrentEOS l (Function.update σ j s) i) =
      fun _ ↦ holeCurrentEOS l σ i := funext fun s ↦ by
    rw [holeCurrentEOS_def, holeCurrentEOS_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ max i l :=
      (Finset.mem_Icc.1 hk).2.trans ((min_le_left l i).trans (le_max_right i l))
    have hij : i ≠ j := by omega
    have hlj : l ≠ j := by omega
    have hkm1 : k - 1 ≠ j := by omega
    have hkj : k ≠ j := by omega
    simp only [sigmaExt_update_of_ne_zero (by omega : 1 ≤ j), Function.update_of_ne hij,
      Function.update_of_ne hlj, Function.update_of_ne hkm1, Function.update_of_ne hkj]
  rw [hconst, deriv_const]

private noncomputable def eosTermDeriv (l : ℕ) (σ dσ : ℕ → ℝ) (i k : ℕ) : ℝ :=
  let dExt : ℕ → ℝ := fun m ↦ if m = 0 then 0 else dσ m
  ((dσ i * sigmaExt σ l + σ i * dExt l) * (sigmaExt σ (k - 1) * sigmaExt σ k) -
    (σ i * sigmaExt σ l) * (dExt (k - 1) * sigmaExt σ k + sigmaExt σ (k - 1) * dExt k)) /
    (sigmaExt σ (k - 1) * sigmaExt σ k) ^ 2

private lemma hasDerivAt_holeCurrentEOS_aux (l : ℕ) (τ : ℝ → ℕ → ℝ) (dσ : ℕ → ℝ) (t₀ : ℝ)
    (i : ℕ) (hσ : ∀ m, 1 ≤ m → m ≤ min l i → τ t₀ m ≠ 0)
    (hd : ∀ m, 1 ≤ m → m ≤ max i l → HasDerivAt (fun t ↦ τ t m) (dσ m) t₀) :
    HasDerivAt (fun t ↦ holeCurrentEOS l (τ t) i)
      (∑ k ∈ Finset.Icc 1 (min l i), eosTermDeriv l (τ t₀) dσ i k) t₀ := by
  have hd_ext : ∀ m, m ≤ max i l →
      HasDerivAt (fun t ↦ sigmaExt (τ t) m) (if m = 0 then 0 else dσ m) t₀ := fun m hm ↦ by
    cases m with
    | zero => simpa only [sigmaExt_zero, ↓reduceIte] using hasDerivAt_const t₀ (1 : ℝ)
    | succ m =>
      simpa only [sigmaExt_succ, Nat.succ_ne_zero, ↓reduceIte] using
        hd (m + 1) (Nat.succ_pos m) hm
  have hne_ext : ∀ m, m ≤ min l i → sigmaExt (τ t₀) m ≠ 0 := fun m hm ↦ by
    cases m with
    | zero => rw [sigmaExt_zero]; exact one_ne_zero
    | succ m => rw [sigmaExt_succ]; exact hσ (m + 1) (Nat.succ_pos m) hm
  have hd_term : ∀ k ∈ Finset.Icc 1 (min l i),
      HasDerivAt
        (fun t ↦ τ t i * sigmaExt (τ t) l / (sigmaExt (τ t) (k - 1) * sigmaExt (τ t) k))
        (eosTermDeriv l (τ t₀) dσ i k) t₀ := fun k hk ↦ by
    have hk1 := (Finset.mem_Icc.1 hk).1
    have hkm := (Finset.mem_Icc.1 hk).2
    have hi1 : 1 ≤ i := hk1.trans (hkm.trans (min_le_right l i))
    have hdi : HasDerivAt (fun t ↦ τ t i) (dσ i) t₀ := hd i hi1 (le_max_left i l)
    have hdl := hd_ext l (le_max_right i l)
    have hdkm1 := hd_ext (k - 1) ((Nat.sub_le k 1).trans
      (hkm.trans ((min_le_left l i).trans (le_max_right i l))))
    have hdk := hd_ext k (hkm.trans ((min_le_left l i).trans (le_max_right i l)))
    have hden_ne : sigmaExt (τ t₀) (k - 1) * sigmaExt (τ t₀) k ≠ 0 :=
      mul_ne_zero (hne_ext (k - 1) ((Nat.sub_le k 1).trans hkm)) (hne_ext k hkm)
    exact ((hdi.mul hdl).div (hdkm1.mul hdk) hden_ne).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  exact (HasDerivAt.sum hd_term).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by rw [Finset.sum_apply]; exact holeCurrentEOS_def l (τ t) i)

/-- Explicit finite-sum derivative formula for the flux Jacobian (`fjac`, line 998). -/
theorem fluxJacobianEOS_eq_sum (l : ℕ) (σ : ℕ → ℝ) (i : ℕ) {j : ℕ} (hj : 1 ≤ j)
    (hσ : ∀ m, 1 ≤ m → m ≤ min l i → σ m ≠ 0) :
    fluxJacobianEOS l σ i j = ∑ k ∈ Finset.Icc 1 (min l i),
      deriv (fun s ↦ Function.update σ j s i * sigmaExt (Function.update σ j s) l /
        (sigmaExt (Function.update σ j s) (k - 1) * sigmaExt (Function.update σ j s) k))
        (σ j) := by
  rw [fluxJacobianEOS_def]
  have hd_term : ∀ k ∈ Finset.Icc 1 (min l i),
      HasDerivAt (fun s ↦ Function.update σ j s i * sigmaExt (Function.update σ j s) l /
        (sigmaExt (Function.update σ j s) (k - 1) * sigmaExt (Function.update σ j s) k))
        (eosTermDeriv l σ (fun m ↦ if m = j then 1 else 0) i k) (σ j) := fun k hk ↦ by
    have hkm := (Finset.mem_Icc.1 hk).2
    have hupd : ∀ m, HasDerivAt (fun s ↦ Function.update σ j s m)
        (if m = j then 1 else 0) (σ j) := fun m ↦ by
      by_cases hmj : m = j
      · subst hmj
        simp only [↓reduceIte]
        exact (hasDerivAt_id' (σ m)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ Function.update_self m s σ)
      · simpa [Function.update_of_ne hmj, hmj] using hasDerivAt_const (σ j) (σ m)
    have hupd_ext : ∀ m, HasDerivAt (fun s ↦ sigmaExt (Function.update σ j s) m)
        (if m = 0 then 0 else if m = j then 1 else 0) (σ j) := fun m ↦ by
      cases m with
      | zero => simpa only [sigmaExt_zero, ↓reduceIte] using hasDerivAt_const (σ j) (1 : ℝ)
      | succ m => simpa only [sigmaExt_succ, Nat.succ_ne_zero, ↓reduceIte] using hupd (m + 1)
    have hself : Function.update σ j (σ j) = σ := Function.update_eq_self j σ
    have hne : ∀ m ≤ min l i, sigmaExt (Function.update σ j (σ j)) m ≠ 0 := fun m hm ↦ by
      rw [hself]
      cases m with
      | zero => rw [sigmaExt_zero]; exact one_ne_zero
      | succ m => rw [sigmaExt_succ]; exact hσ (m + 1) (Nat.succ_pos m) hm
    have hres : HasDerivAt
        (fun s ↦ Function.update σ j s i * sigmaExt (Function.update σ j s) l /
          (sigmaExt (Function.update σ j s) (k - 1) * sigmaExt (Function.update σ j s) k))
        (eosTermDeriv l (Function.update σ j (σ j)) (fun m ↦ if m = j then 1 else 0) i k)
        (σ j) :=
      (((hupd i).mul (hupd_ext l)).div
        ((hupd_ext (k - 1)).mul (hupd_ext k))
        (mul_ne_zero (hne (k - 1) ((Nat.sub_le k 1).trans hkm)) (hne k hkm))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    rwa [hself] at hres
  have hsum : HasDerivAt (fun s ↦ holeCurrentEOS l (Function.update σ j s) i)
      (∑ k ∈ Finset.Icc 1 (min l i), eosTermDeriv l σ (fun m ↦ if m = j then 1 else 0) i k)
      (σ j) :=
    (HasDerivAt.sum hd_term).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by
        rw [Finset.sum_apply]; exact holeCurrentEOS_def l (Function.update σ j s) i)
  rw [hsum.deriv]
  exact Finset.sum_congr rfl fun k hk ↦ (hd_term k hk).deriv.symm

private lemma fluxJacobianEOS_eq_sum_eosTermDeriv (l : ℕ) (σ : ℕ → ℝ) (i : ℕ) {j : ℕ} (hj : 1 ≤ j)
    (hσ : ∀ m, 1 ≤ m → m ≤ min l i → σ m ≠ 0) :
    fluxJacobianEOS l σ i j = ∑ k ∈ Finset.Icc 1 (min l i),
      eosTermDeriv l σ (fun m ↦ if m = j then 1 else 0) i k := by
  have hd := hasDerivAt_holeCurrentEOS_aux l (fun s ↦ Function.update σ j s)
    (fun m ↦ if m = j then 1 else 0) (σ j) i
    (fun m hm1 hm2 ↦ by rw [Function.update_eq_self]; exact hσ m hm1 hm2)
    (fun m _ _ ↦ by
      by_cases hmj : m = j
      · subst hmj
        simp only [↓reduceIte]
        exact (hasDerivAt_id' (σ m)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ Function.update_self m s σ)
      · simpa [Function.update_of_ne hmj, hmj] using hasDerivAt_const (σ j) (σ m))
  rw [Function.update_eq_self] at hd
  exact hd.deriv

/-- Multivariable chain rule for the hole current in $\sigma$-coordinates (`Ass`, `conserv2`). -/
theorem hasDerivAt_holeCurrentEOS_comp (l : ℕ) (τ : ℝ → ℕ → ℝ) (dσ : ℕ → ℝ) (t₀ : ℝ) (i : ℕ)
    (hσ : ∀ m, 1 ≤ m → m ≤ min l i → τ t₀ m ≠ 0)
    (hd : ∀ m, 1 ≤ m → m ≤ max i l → HasDerivAt (fun t ↦ τ t m) (dσ m) t₀) :
    HasDerivAt (fun t ↦ holeCurrentEOS l (τ t) i)
      (∑ j ∈ Finset.Icc 1 (max i l), fluxJacobianEOS l (τ t₀) i j * dσ j) t₀ := by
  refine (hasDerivAt_holeCurrentEOS_aux l τ dσ t₀ i hσ hd).congr_deriv ?_
  have hexpand : ∑ j ∈ Finset.Icc 1 (max i l), fluxJacobianEOS l (τ t₀) i j * dσ j =
      ∑ k ∈ Finset.Icc 1 (min l i), ∑ j ∈ Finset.Icc 1 (max i l),
        eosTermDeriv l (τ t₀) (fun m ↦ if m = j then 1 else 0) i k * dσ j := by
    rw [← Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [fluxJacobianEOS_eq_sum_eosTermDeriv l (τ t₀) i (Finset.mem_Icc.1 hj).1 hσ, Finset.sum_mul]
  rw [hexpand]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 := (Finset.mem_Icc.1 hk).1
  have hkm := (Finset.mem_Icc.1 hk).2
  have hi1 : 1 ≤ i := hk1.trans (hkm.trans (min_le_right l i))
  have hl1 : 1 ≤ l := hk1.trans (hkm.trans (min_le_left l i))
  have hsel : ∀ m ≤ max i l,
      (∑ j ∈ Finset.Icc 1 (max i l), (if m = 0 then 0 else if m = j then (1 : ℝ) else 0) * dσ j) =
        if m = 0 then 0 else dσ m := fun m hm ↦ by
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hmem : m + 1 ∈ Finset.Icc 1 (max i l) := Finset.mem_Icc.2 ⟨Nat.succ_pos m, hm⟩
      rw [Finset.sum_eq_single (m + 1) (fun j _ hjm ↦ by simp [Ne.symm hjm])
        (fun hnm ↦ (hnm hmem).elim)]
      simp
  have hi0 : i ≠ 0 := by omega
  have hsel_i : (∑ j ∈ Finset.Icc 1 (max i l), (if i = j then (1 : ℝ) else 0) * dσ j) = dσ i := by
    have h := hsel i (le_max_left i l)
    simpa only [hi0, ↓reduceIte] using h
  have hlin : (∑ j ∈ Finset.Icc 1 (max i l),
      eosTermDeriv l (τ t₀) (fun m ↦ if m = j then 1 else 0) i k * dσ j) =
      (((∑ j ∈ Finset.Icc 1 (max i l), (if i = j then 1 else 0) * dσ j) * sigmaExt (τ t₀) l +
        τ t₀ i * ∑ j ∈ Finset.Icc 1 (max i l),
          (if l = 0 then 0 else if l = j then 1 else 0) * dσ j) *
          (sigmaExt (τ t₀) (k - 1) * sigmaExt (τ t₀) k) -
        (τ t₀ i * sigmaExt (τ t₀) l) *
          ((∑ j ∈ Finset.Icc 1 (max i l),
              (if k - 1 = 0 then 0 else if k - 1 = j then 1 else 0) * dσ j) * sigmaExt (τ t₀) k +
            sigmaExt (τ t₀) (k - 1) * ∑ j ∈ Finset.Icc 1 (max i l),
              (if k = 0 then 0 else if k = j then 1 else 0) * dσ j)) /
        (sigmaExt (τ t₀) (k - 1) * sigmaExt (τ t₀) k) ^ 2 := by
    symm
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [eosTermDeriv]; ring
  rw [hlin, hsel_i, hsel l (le_max_right i l),
    hsel (k - 1) ((Nat.sub_le k 1).trans (hkm.trans ((min_le_left l i).trans (le_max_right i l)))),
    hsel k (hkm.trans ((min_le_left l i).trans (le_max_right i l))), eosTermDeriv]

/-- Equivalence of the $\sigma$-coordinate conservation law
$\partial_{t_l}\sigma_i + \sum_{j=1}^\infty A^{(l) j}_i \partial_x\sigma_j = 0$ (`conserv2`,
line 963) with $\partial_{t_l}\sigma_i + \partial_x j^{(l)\mathrm{hole}}_i(\sigma) = 0$. -/
theorem sigma_conservation_pde_iff (l i : ℕ) (σ : ℝ → ℝ → ℕ → ℝ) (x₀ t₀ : ℝ)
    (hσ_ne : ∀ m, 1 ≤ m → m ≤ min l i → σ x₀ t₀ m ≠ 0)
    (hdiff_x : ∀ m, 1 ≤ m → m ≤ max i l → DifferentiableAt ℝ (fun x ↦ σ x t₀ m) x₀) :
    deriv (fun t ↦ σ x₀ t i) t₀ + deriv (fun x ↦ holeCurrentEOS l (σ x t₀) i) x₀ = 0 ↔
      deriv (fun t ↦ σ x₀ t i) t₀ +
        ∑' j : ℕ, fluxJacobianEOS l (σ x₀ t₀) i (j + 1) *
          deriv (fun x ↦ σ x t₀ (j + 1)) x₀ = 0 := by
  have hd := hasDerivAt_holeCurrentEOS_comp l (fun x ↦ σ x t₀)
    (fun m ↦ deriv (fun x ↦ σ x t₀ m) x₀) x₀ i hσ_ne
    (fun m hm1 hm2 ↦ (hdiff_x m hm1 hm2).hasDerivAt)
  have hts : (∑' j : ℕ, fluxJacobianEOS l (σ x₀ t₀) i (j + 1) *
      deriv (fun x ↦ σ x t₀ (j + 1)) x₀) =
      ∑ j ∈ Finset.Icc 1 (max i l),
        fluxJacobianEOS l (σ x₀ t₀) i j * deriv (fun x ↦ σ x t₀ j) x₀ := by
    rw [tsum_eq_sum (s := Finset.range (max i l)) fun j hj ↦ by
      have hgt : max i l < j + 1 := by simpa [Finset.mem_range] using hj
      rw [fluxJacobianEOS_eq_zero_of_gt_max l _ hgt, zero_mul]]
    rw [sum_range_succ_shift
        (fun m ↦ fluxJacobianEOS l (σ x₀ t₀) i m * deriv (fun x ↦ σ x t₀ m) x₀) (max i l),
      Finset.Ico_add_one_right_eq_Icc]
  rw [hd.deriv, hts]

/-- 1T flux Jacobian $A^{(l) j}_i(z) = A^{(l) j}_i(\sigma_{1T}(z))$ (1-based species $i, j$). -/
noncomputable def fluxJacobian1T (l : ℕ) (z : ℝ) (i j : ℕ) : ℝ :=
  fluxJacobianEOS l (sigma1T z) i j
/-- Definitional equality for `BoxBallSystem.fluxJacobian1T`. -/
lemma fluxJacobian1T_def (l : ℕ) (z : ℝ) (i j : ℕ) :
    fluxJacobian1T l z i j = fluxJacobianEOS l (sigma1T z) i j := by rfl

/-- 0-based infinite-matrix carrier $A^{(l)}_{i,j}(z) = A^{(l) j+1}_{i+1}(z)$ aligned with
`infMatMul`, `velMat1T`, and `dressingGM1T`. -/
noncomputable def fluxJacobianMat1T (l : ℕ) (z : ℝ) (i j : ℕ) : ℝ :=
  fluxJacobian1T l z (i + 1) (j + 1)
/-- Definitional equality for `BoxBallSystem.fluxJacobianMat1T`. -/
lemma fluxJacobianMat1T_def (l : ℕ) (z : ℝ) (i j : ℕ) :
    fluxJacobianMat1T l z i j = fluxJacobian1T l z (i + 1) (j + 1) := by rfl

/-- Chain-rule relation $\sum_k A^{(l) k}_i \frac{\partial \sigma_k}{\partial y_j} =
\frac{\partial (\sigma_i v^{(l)}_i)}{\partial y_j}$ (`Ass`, line 969) for $z \in (0, 1)$. -/
theorem fluxJacobian1T_chain_rule_y (l : ℕ) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) (i j : ℕ) :
    (∑' k : ℕ, fluxJacobian1T l z (i + 1) (k + 1) *
      deriv (fun t ↦ dressingOpUpdate (fun r ↦ y1T z (r + 1))
        (fun r ↦ y1T_nonneg hz.1.le hz.2 (r + 1)) (summable_sq_mul_y1T hz.1.le hz.2)
        j t (fun _ ↦ 1) linearly_bounded_one k) (y1T z (j + 1))) =
      deriv (fun t ↦ dressingOpUpdate (fun r ↦ y1T z (r + 1))
        (fun r ↦ y1T_nonneg hz.1.le hz.2 (r + 1)) (summable_sq_mul_y1T hz.1.le hz.2)
        j t (fun r ↦ kappaBare l (r + 1)) (linearly_bounded_kappaBare l) i) (y1T z (j + 1)) := by
  let y0 := fun r ↦ y1T z (r + 1)
  let hy0 : ∀ r, 0 ≤ y0 r := fun r ↦ y1T_nonneg hz.1.le hz.2 (r + 1)
  let hy_sum := summable_sq_mul_y1T hz.1.le hz.2
  let τ : ℝ → ℕ → ℝ := fun t m ↦ match m with
    | 0 => 1
    | k + 1 => dressingOpUpdate y0 hy0 hy_sum j t (fun _ ↦ 1) linearly_bounded_one k
  have hτ_t0 : ∀ m, τ (y1T z (j + 1)) m = sigma1T z m := fun m ↦ by
    cases m with
    | zero => exact (sigma1T_zero hz.2.ne (by linarith [hz.1])).symm
    | succ k =>
      dsimp only [τ]; rw [dressingOpUpdate_self, dressingOp_y1T_one hz.1.le hz.2 hy0 hy_sum _ k]
  let dσ : ℕ → ℝ := fun m ↦ deriv (fun t ↦ τ t m) (y1T z (j + 1))
  have hd_τ : ∀ m, 1 ≤ m → m ≤ max (i + 1) l →
      HasDerivAt (fun t ↦ τ t m) (dσ m) (y1T z (j + 1)) := fun m hm1 _ ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact (hasDerivAt_sigmaDressed_y1T_update hz hy0 hy_sum linearly_bounded_one k
      j).differentiableAt.hasDerivAt
  have hcomp := hasDerivAt_holeCurrentEOS_comp l τ dσ (y1T z (j + 1)) (i + 1)
    (fun m _ _ ↦ by rw [hτ_t0 m]; exact (sigma1T_pos hz.1.le hz.2 m).ne') hd_τ
  have hev : (fun t ↦ holeCurrentEOS l (τ t) (i + 1)) =ᶠ[𝓝 (y1T z (j + 1))]
      fun t ↦ dressingOpUpdate y0 hy0 hy_sum j t (fun r ↦ kappaBare l (r + 1))
        (linearly_bounded_kappaBare l) i := by
    refine (lt_mem_nhds (y1T_pos hz (Nat.succ_pos j))).mono fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ht.le
    have hτ_eq : τ t = sigmaDressed (Function.update y0 j t) (yUpdate_nonneg hy0 j ht0)
        (yUpdate_summable hy_sum j t) := funext fun m ↦ by
      cases m with
      | zero => exact (sigmaDressed_zero _ _ _).symm
      | succ k =>
        dsimp only [τ]
        rw [dressingOpUpdate_of_nonneg y0 hy0 hy_sum j ht0, sigmaDressed_succ]
    dsimp only
    rw [hτ_eq, ← holeCurrentDressedGen_eq_holeCurrentEOS, holeCurrentDressedGen_succ,
      dressingOpUpdate_of_nonneg y0 hy0 hy_sum j ht0]
  have hrhs : deriv (fun t ↦ dressingOpUpdate y0 hy0 hy_sum j t (fun r ↦ kappaBare l (r + 1))
        (linearly_bounded_kappaBare l) i) (y1T z (j + 1)) =
      ∑ j_1 ∈ Finset.Icc 1 (max (i + 1) l),
        fluxJacobianEOS l (τ (y1T z (j + 1))) (i + 1) j_1 * dσ j_1 :=
    (hcomp.congr_of_eventuallyEq hev.symm).deriv
  change _ = deriv (fun t ↦ dressingOpUpdate y0 hy0 hy_sum j t (fun r ↦ kappaBare l (r + 1))
    (linearly_bounded_kappaBare l) i) (y1T z (j + 1))
  rw [hrhs, show τ (y1T z (j + 1)) = sigma1T z from funext hτ_t0]
  rw [tsum_eq_sum (s := Finset.range (max (i + 1) l)) fun k hk ↦ by
    have hgt : max (i + 1) l < k + 1 := by simpa [Finset.mem_range] using hk
    rw [fluxJacobian1T_def, fluxJacobianEOS_eq_zero_of_gt_max l _ hgt, zero_mul]]
  rw [← Finset.Ico_add_one_right_eq_Icc, ← sum_range_succ_shift
    (fun m ↦ fluxJacobianEOS l (sigma1T z) (i + 1) m * dσ m) (max (i + 1) l)]
  rfl

private lemma sum_Icc_min_pair_zero (j m : ℕ) :
    ∑ r ∈ Finset.Icc 1 m, (((min j (r - 1) : ℕ) : ℝ) + ((min j r : ℕ) : ℝ)) =
      if j ≤ m then (j : ℝ) ^ 2 + 2 * (j : ℝ) * ((m - j : ℕ) : ℝ) else (m : ℝ) ^ 2 := by
  induction m with
  | zero => by_cases hj : j = 0 <;> simp [hj]
  | succ m ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) from by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), Nat.add_sub_cancel, ih]
    by_cases hjm : j ≤ m
    · simp only [hjm, show j ≤ m + 1 by omega, ↓reduceIte, min_eq_left hjm,
        min_eq_left (by omega : j ≤ m + 1)]
      rw [show m + 1 - j = (m - j) + 1 by omega]; push_cast; ring
    · by_cases heq : j = m + 1
      · subst heq
        simp only [hjm, le_refl, ↓reduceIte, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero,
          min_eq_right (by omega : m ≤ m + 1), min_self]; push_cast; ring
      · simp only [hjm, show ¬ j ≤ m + 1 by omega, ↓reduceIte,
          min_eq_right (by omega : m ≤ j), min_eq_right (by omega : m + 1 ≤ j)]; push_cast; ring

/-- Eigenvector / spectral diagonalization identity (`avvv`, lines 982--983):
$\sum_{k=1}^\infty A^{(l) k}_i(z) v^{(k)}_j(z) = v^{(l)}_j(z) v^{(i)}_j(z)$ for all
$l, i, j \in \mathbb{N}$ and $0 \le z < 1$. -/
theorem fluxJacobian1T_mul_vel1T (l i j : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (∑' k : ℕ, fluxJacobian1T l z i (k + 1) * vel1T (k + 1) z j) =
      vel1T l z j * vel1T i z j := by
  cases i with
  | zero => simp [fluxJacobian1T_def]
  | succ i =>
    cases j with
    | zero => simp
    | succ j =>
      rcases hz0.eq_or_lt with rfl | hz_pos
      · cases l with
        | zero => simp [fluxJacobian1T_def]
        | succ l =>
          have hs1 : sigma1T 0 = fun _ ↦ 1 := funext sigma1T_zero_fugacity
          rw [tsum_eq_sum (s := Finset.range (max (i + 1) (l + 1))) fun k hk ↦ by
            have hgt : max (i + 1) (l + 1) < k + 1 := by simpa [Finset.mem_range] using hk
            rw [fluxJacobian1T_def, fluxJacobianEOS_eq_zero_of_gt_max _ _ hgt, zero_mul]]
          have hshift := sum_range_succ_shift
            (fun m ↦ fluxJacobian1T (l + 1) 0 (i + 1) m * vel1T m 0 (j + 1))
            (max (i + 1) (l + 1))
          rw [Finset.Ico_add_one_right_eq_Icc] at hshift
          rw [hshift]
          have hfv : ∀ m ∈ Finset.Icc 1 (max (i + 1) (l + 1)),
              fluxJacobian1T (l + 1) 0 (i + 1) m * vel1T m 0 (j + 1) =
                ∑ r ∈ Finset.Icc 1 (min (l + 1) (i + 1)),
                  eosTermDeriv (l + 1) (fun _ ↦ 1) (fun n ↦ if n = m then 1 else 0) (i + 1) r *
                    ((min (j + 1) m : ℕ) : ℝ) := fun m hm ↦ by
            rw [fluxJacobian1T_def, hs1,
              fluxJacobianEOS_eq_sum_eosTermDeriv (l + 1) (fun _ ↦ 1) (i + 1)
                (Finset.mem_Icc.1 hm).1 (fun _ _ _ ↦ one_ne_zero),
              vel1T_zero_fugacity, Finset.sum_mul]
          rw [Finset.sum_congr rfl hfv, Finset.sum_comm]
          have hr_eval : ∀ r ∈ Finset.Icc 1 (min (l + 1) (i + 1)),
              (∑ m ∈ Finset.Icc 1 (max (i + 1) (l + 1)),
                eosTermDeriv (l + 1) (fun _ ↦ 1) (fun n ↦ if n = m then 1 else 0) (i + 1) r *
                  ((min (j + 1) m : ℕ) : ℝ)) =
                (((min (j + 1) (i + 1) : ℕ) : ℝ) + ((min (j + 1) (l + 1) : ℕ) : ℝ)) -
                  (((min (j + 1) (r - 1) : ℕ) : ℝ) + ((min (j + 1) r : ℕ) : ℝ)) := fun r hr ↦ by
            have hrm := (Finset.mem_Icc.1 hr).2
            have hext1 : ∀ n, sigmaExt (fun _ ↦ (1 : ℝ)) n = 1 := fun n ↦ by
              cases n with | zero => exact sigmaExt_zero _ | succ _ => exact sigmaExt_succ _ _
            have hterm : ∀ m,
                eosTermDeriv (l + 1) (fun _ ↦ 1) (fun n ↦ if n = m then 1 else 0) (i + 1) r *
                  ((min (j + 1) m : ℕ) : ℝ) =
                  (if i + 1 = m then ((min (j + 1) m : ℕ) : ℝ) else 0) +
                    (if l + 1 = m then ((min (j + 1) m : ℕ) : ℝ) else 0) -
                    (if r - 1 = 0 then 0 else if r - 1 = m then ((min (j + 1) m : ℕ) : ℝ) else 0) -
                    (if r = m then ((min (j + 1) m : ℕ) : ℝ) else 0) := fun m ↦ by
              simp only [eosTermDeriv, hext1, Nat.succ_ne_zero, ↓reduceIte,
                show ¬ (r = 0) by have := (Finset.mem_Icc.1 hr).1; omega]
              split_ifs <;> ring
            simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
            have hpick : ∀ q, 1 ≤ q → q ≤ max (i + 1) (l + 1) →
                (∑ m ∈ Finset.Icc 1 (max (i + 1) (l + 1)),
                  if q = m then ((min (j + 1) m : ℕ) : ℝ) else 0) = ((min (j + 1) q : ℕ) : ℝ) :=
              fun q hq1 hq2 ↦ by
                rw [Finset.sum_eq_single q (fun m _ hmq ↦ by simp [Ne.symm hmq])
                  (fun hnq ↦ (hnq (Finset.mem_Icc.2 ⟨hq1, hq2⟩)).elim)]
                simp
            have hpick_rm1 : (∑ m ∈ Finset.Icc 1 (max (i + 1) (l + 1)),
                if r - 1 = 0 then 0 else if r - 1 = m then ((min (j + 1) m : ℕ) : ℝ) else 0) =
                ((min (j + 1) (r - 1) : ℕ) : ℝ) := by
              by_cases hr0 : r - 1 = 0
              · simp [hr0]
              · simp only [hr0, ↓reduceIte]
                exact hpick (r - 1) (by omega) ((Nat.sub_le r 1).trans
                  (hrm.trans ((min_le_left _ _).trans (le_max_right _ _))))
            rw [hpick (i + 1) (Nat.succ_pos i) (le_max_left _ _),
              hpick (l + 1) (Nat.succ_pos l) (le_max_right _ _), hpick_rm1,
              hpick r (Finset.mem_Icc.1 hr).1
                (hrm.trans ((min_le_left _ _).trans (le_max_right _ _)))]
            ring
          rw [Finset.sum_congr rfl hr_eval, Finset.sum_sub_distrib, Finset.sum_const,
            Nat.card_Icc, show min (l + 1) (i + 1) + 1 - 1 = min (l + 1) (i + 1) by omega,
            nsmul_eq_mul, sum_Icc_min_pair_zero (j + 1) (min (l + 1) (i + 1)),
            vel1T_zero_fugacity, vel1T_zero_fugacity]
          by_cases hjm : j + 1 ≤ min (l + 1) (i + 1)
          · have hjl : j + 1 ≤ l + 1 := hjm.trans (min_le_left _ _)
            have hji : j + 1 ≤ i + 1 := hjm.trans (min_le_right _ _)
            simp only [hjm, ↓reduceIte, min_eq_left hjl, min_eq_left hji]
            rw [Nat.cast_sub hjm]; ring
          · simp only [hjm, ↓reduceIte]
            rcases le_total (l + 1) (i + 1) with hli | hil
            · rw [min_eq_left hli, min_eq_right (by rw [min_eq_left hli] at hjm; omega :
                l + 1 ≤ j + 1)]; ring
            · rw [min_eq_right hil, min_eq_right (by rw [min_eq_right hil] at hjm; omega :
                i + 1 ≤ j + 1)]; ring
      · have hz : z ∈ Set.Ioo 0 1 := ⟨hz_pos, hz1⟩
        have hcr := fluxJacobian1T_chain_rule_y l hz i j
        have hd_s : ∀ k, deriv (fun t ↦ dressingOpUpdate (fun r ↦ y1T z (r + 1))
            (fun r ↦ y1T_nonneg hz.1.le hz.2 (r + 1)) (summable_sq_mul_y1T hz.1.le hz.2)
            j t (fun _ ↦ 1) linearly_bounded_one k) (y1T z (j + 1)) =
            (-2 * sigma1T z (j + 1) ^ 2) * vel1T (k + 1) z (j + 1) := fun k ↦ by
          rw [(hasDerivAt_sigmaDressed_y1T_update hz _ _ linearly_bounded_one k j).deriv]
        have hd_j : deriv (fun t ↦ dressingOpUpdate (fun r ↦ y1T z (r + 1))
            (fun r ↦ y1T_nonneg hz.1.le hz.2 (r + 1)) (summable_sq_mul_y1T hz.1.le hz.2)
            j t (fun r ↦ kappaBare l (r + 1)) (linearly_bounded_kappaBare l) i) (y1T z (j + 1)) =
            (-2 * sigma1T z (j + 1) ^ 2) * (vel1T l z (j + 1) * vel1T (i + 1) z (j + 1)) := by
          rw [(hasDerivAt_holeCurrentDressed_y1T_update l hz _ _ (linearly_bounded_kappaBare l) i
            j).deriv]; ring
        simp_rw [hd_s, hd_j] at hcr
        have hts : (∑' k : ℕ, fluxJacobian1T l z (i + 1) (k + 1) *
            ((-2 * sigma1T z (j + 1) ^ 2) * vel1T (k + 1) z (j + 1))) =
            (-2 * sigma1T z (j + 1) ^ 2) *
              ∑' k : ℕ, fluxJacobian1T l z (i + 1) (k + 1) * vel1T (k + 1) z (j + 1) :=
          (tsum_congr fun k ↦ by ring).trans tsum_mul_left
        rw [hts] at hcr
        have hne : -2 * sigma1T z (j + 1) ^ 2 ≠ 0 :=
          mul_ne_zero (by norm_num) (pow_ne_zero 2 (sigma1T_pos hz.1.le hz.2 (j + 1)).ne')
        exact mul_left_cancel₀ hne hcr

/-- Matrix diagonalization identity $A^{(l)} V = V V^{(l)}_d$ (`avvv`, line 981) for
$0 \le z < 1$. -/
theorem fluxJacobianMat1T_similarity_velMat (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (i j : ℕ) :
    infMatMul (fluxJacobianMat1T l z) (velMat1T z) i j =
      infMatMul (velMat1T z) (velDiag1T l z) i j := by
  rw [infMatMul_def]
  simp_rw [fluxJacobianMat1T_def, velMat1T_def]
  rw [fluxJacobian1T_mul_vel1T l (i + 1) (j + 1) hz0 hz1, infMatMul_def,
    tsum_eq_single j fun k hkj ↦ by simp [velDiag1T_def, infDiag_def, hkj]]
  simp [velDiag1T_def, infDiag_def, velMat1T_def, mul_comm]

/-- Matrix similarity identity $A^{(l)} (GM) = (GM) V^{(l)}_d$ (`vsig`, `AMM`, lines 973, 1067)
for $0 \le z < 1$. -/
theorem fluxJacobianMat1T_similarity_gm (l : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i j : ℕ) :
    infMatMul (fluxJacobianMat1T l z) (dressingGM1T hz0 hz1) i j =
      infMatMul (dressingGM1T hz0 hz1) (velDiag1T l z) i j := by
  have hlhs : (∑' k : ℕ, fluxJacobianMat1T l z i k * dressingGM1T hz0 hz1 k j) =
      (2 * sigma1T z (j + 1)) * ∑' k : ℕ, fluxJacobian1T l z (i + 1) (k + 1) *
        vel1T (k + 1) z (j + 1) := by
    rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
    rw [fluxJacobianMat1T_def, dressingGM1T_def, dressingGM_comm, ← dressingGM1T_def hz0 hz1,
      dressingGM1T_eq hz0 hz1 j k]; ring
  rw [infMatMul_def, hlhs, fluxJacobian1T_mul_vel1T l (i + 1) (j + 1) hz0 hz1, infMatMul_def,
    tsum_eq_single j fun k hkj ↦ by simp [velDiag1T_def, infDiag_def, hkj]]
  simp only [velDiag1T_def, infDiag_def, ↓reduceIte]
  rw [dressingGM1T_def, dressingGM_comm, ← dressingGM1T_def hz0 hz1, dressingGM1T_eq hz0 hz1 j i]
  ring

/-- Capacity-$1$ flux Jacobian is the identity: $A^{(1) j}_i(\sigma) = \delta_{i,j}$ (`line 990`)
for $i, j \ge 1$ whenever $\sigma_1 \ne 0$. -/
theorem fluxJacobianEOS_one (σ : ℕ → ℝ) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hσ1 : σ 1 ≠ 0) :
    fluxJacobianEOS 1 σ i j = if i = j then 1 else 0 := by
  have heq : ∀ᶠ s in 𝓝 (σ j),
      holeCurrentEOS 1 (Function.update σ j s) i = Function.update σ j s i := by
    by_cases hj1 : j = 1
    · subst hj1
      refine (eventually_ne_nhds hσ1).mono fun s hs ↦ ?_
      rw [holeCurrentEOS_def, min_eq_left hi, Finset.Icc_self, Finset.sum_singleton]
      simp [hs]
    · refine Eventually.of_forall fun s ↦ ?_
      rw [holeCurrentEOS_def, min_eq_left hi, Finset.Icc_self, Finset.sum_singleton]
      simp [Function.update_of_ne (Ne.symm hj1), hσ1]
  rw [fluxJacobianEOS_def]
  by_cases hij : i = j
  · subst hij
    simpa using ((hasDerivAt_id (σ i)).congr_of_eventuallyEq
      (heq.mono fun s hs ↦ by simp [hs])).deriv
  · simpa [hij] using ((hasDerivAt_const (σ j) (σ i)).congr_of_eventuallyEq
      (heq.mono fun s hs ↦ by simp [hs, Function.update_of_ne hij])).deriv

/-- 1T specialization $A^{(1)}_{i,j}(z) = \delta_{i,j}$ (`line 990`) for $0 \le z < 1$. -/
theorem fluxJacobianMat1T_one {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i j : ℕ) :
    fluxJacobianMat1T 1 z i j = infDiag (fun _ ↦ 1) i j := by
  rw [fluxJacobianMat1T_def, fluxJacobian1T_def,
    fluxJacobianEOS_one (sigma1T z) (Nat.succ_pos i) (Nat.succ_pos j)
      (sigma1T_pos hz0 hz1 1).ne', infDiag_def]
  simp

/-- Commutativity $[A^{(l)}, A^{(l')}] = 0$ of the flux Jacobian family (`line 990`) for all
$l, l' \in \mathbb{N}$ and $0 \le z < 1$. -/
theorem fluxJacobianMat1T_comm (l l' : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i j : ℕ) :
    infMatMul (fluxJacobianMat1T l z) (fluxJacobianMat1T l' z) i j =
      infMatMul (fluxJacobianMat1T l' z) (fluxJacobianMat1T l z) i j := by
  let N := max (max (i + 1) l) l'
  have hrow_zero : ∀ (m a b : ℕ), max (a + 1) m ≤ b → fluxJacobianMat1T m z a b = 0 :=
    fun m a b hab ↦ fluxJacobianEOS_eq_zero_of_gt_max m (sigma1T z) (by omega)
  have hprod_zero : ∀ (m₁ m₂ b : ℕ), m₁ ≤ N → m₂ ≤ N → i + 1 ≤ N → N ≤ b →
      infMatMul (fluxJacobianMat1T m₁ z) (fluxJacobianMat1T m₂ z) i b = 0 :=
    fun m₁ m₂ b hm1 hm2 hiN hbN ↦ by
      rw [infMatMul_def]; refine (tsum_congr fun k ↦ ?_).trans tsum_zero
      by_cases hkN : k < N
      · rw [hrow_zero m₂ k b (by omega), mul_zero]
      · rw [hrow_zero m₁ i k (by omega), zero_mul]
  have hprod_vel : ∀ (m₁ m₂ p : ℕ), m₁ ≤ N → m₂ ≤ N → i + 1 ≤ N →
      (∑ b ∈ Finset.range N,
        infMatMul (fluxJacobianMat1T m₁ z) (fluxJacobianMat1T m₂ z) i b *
          vel1T (b + 1) z (p + 1)) =
        vel1T m₂ z (p + 1) * (vel1T m₁ z (p + 1) * vel1T (i + 1) z (p + 1)) :=
    fun m₁ m₂ p hm1 hm2 hiN ↦ by
      have hexp : ∀ b ∈ Finset.range N,
          infMatMul (fluxJacobianMat1T m₁ z) (fluxJacobianMat1T m₂ z) i b *
            vel1T (b + 1) z (p + 1) =
            ∑ k ∈ Finset.range N, fluxJacobianMat1T m₁ z i k *
              (fluxJacobianMat1T m₂ z k b * vel1T (b + 1) z (p + 1)) := fun b _ ↦ by
        rw [infMatMul_def, tsum_eq_sum (s := Finset.range N) fun k hk ↦ by
          rw [hrow_zero m₁ i k (by
            have : N ≤ k := by simpa [Finset.mem_range] using hk
            omega), zero_mul]]
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      have hinner : ∀ k ∈ Finset.range N,
          fluxJacobianMat1T m₁ z i k * (∑ b ∈ Finset.range N,
            fluxJacobianMat1T m₂ z k b * vel1T (b + 1) z (p + 1)) =
            vel1T m₂ z (p + 1) * (fluxJacobianMat1T m₁ z i k * vel1T (k + 1) z (p + 1)) :=
        fun k hk ↦ by
          have hkN : k < N := Finset.mem_range.1 hk
          have hts : (∑ b ∈ Finset.range N,
              fluxJacobianMat1T m₂ z k b * vel1T (b + 1) z (p + 1)) =
              ∑' b : ℕ, fluxJacobian1T m₂ z (k + 1) (b + 1) * vel1T (b + 1) z (p + 1) := by
            symm; exact tsum_eq_sum (s := Finset.range N) fun b hb ↦ by
              have hbN : N ≤ b := by simpa [Finset.mem_range] using hb
              rw [← fluxJacobianMat1T_def, hrow_zero m₂ k b (by omega), zero_mul]
          rw [hts, fluxJacobian1T_mul_vel1T m₂ (k + 1) (p + 1) hz0 hz1]; ring
      rw [Finset.sum_congr rfl (fun k hk ↦ by rw [← Finset.mul_sum, hinner k hk]),
        ← Finset.mul_sum]
      have hts2 : (∑ k ∈ Finset.range N, fluxJacobianMat1T m₁ z i k * vel1T (k + 1) z (p + 1)) =
          ∑' k : ℕ, fluxJacobian1T m₁ z (i + 1) (k + 1) * vel1T (k + 1) z (p + 1) := by
        symm; exact tsum_eq_sum (s := Finset.range N) fun k hk ↦ by
          have hkN : N ≤ k := by simpa [Finset.mem_range] using hk
          rw [← fluxJacobianMat1T_def, hrow_zero m₁ i k (by omega), zero_mul]
      rw [hts2, fluxJacobian1T_mul_vel1T m₁ (i + 1) (p + 1) hz0 hz1]
  let d : ℕ → ℝ := fun b ↦
    infMatMul (fluxJacobianMat1T l z) (fluxJacobianMat1T l' z) i b -
      infMatMul (fluxJacobianMat1T l' z) (fluxJacobianMat1T l z) i b
  have hlN : l ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have hl'N : l' ≤ N := le_max_right _ _
  have hiN : i + 1 ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hd_zero : ∀ b, b ∉ Finset.range N → d b = 0 := fun b hb ↦ by
    have hbN : N ≤ b := by simpa [Finset.mem_range] using hb
    simp only [d, hprod_zero l l' b hlN hl'N hiN hbN, hprod_zero l' l b hl'N hlN hiN hbN, sub_self]
  have hd_eq0 := dressingGM_tsum_injective (fun k ↦ y1T z (k + 1))
    (fun k ↦ y1T_nonneg hz0 hz1 (k + 1)) (summable_sq_mul_y1T hz0 hz1)
    (summable_of_ne_finset_zero hd_zero) (fun p ↦ by
      rw [tsum_eq_sum (s := Finset.range N) fun b hb ↦ by rw [hd_zero b hb, mul_zero]]
      have hgm : ∀ b ∈ Finset.range N,
          dressingGM (fun k ↦ y1T z (k + 1)) (fun k ↦ y1T_nonneg hz0 hz1 (k + 1))
            (summable_sq_mul_y1T hz0 hz1) p b * d b =
            2 * sigma1T z (p + 1) * (d b * vel1T (b + 1) z (p + 1)) := fun b _ ↦ by
        rw [dressingGM_y1T hz0 hz1 _ _ p b]; ring
      rw [Finset.sum_congr rfl hgm, ← Finset.mul_sum]
      have hsub : (∑ b ∈ Finset.range N, d b * vel1T (b + 1) z (p + 1)) =
          (∑ b ∈ Finset.range N, infMatMul (fluxJacobianMat1T l z) (fluxJacobianMat1T l' z) i b *
            vel1T (b + 1) z (p + 1)) -
          (∑ b ∈ Finset.range N, infMatMul (fluxJacobianMat1T l' z) (fluxJacobianMat1T l z) i b *
            vel1T (b + 1) z (p + 1)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ ↦ by dsimp only [d]; ring
      rw [hsub, hprod_vel l l' p hlN hl'N hiN, hprod_vel l' l p hl'N hlN hiN]; ring) j
  dsimp only [d] at hd_eq0; linarith

/-- Top-left $l \times l$ block $\mathscr{A}^{(l)} = (A^{(l) j}_i(\sigma))_{1 \le i,j \le l}$
(`line 1010`). -/
noncomputable def fluxJacobianTopLeft (l : ℕ) (σ : ℕ → ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.of fun i j ↦ fluxJacobianEOS l σ (i.val + 1) (j.val + 1)
/-- Definitional equality for `BoxBallSystem.fluxJacobianTopLeft`. -/
lemma fluxJacobianTopLeft_def (l : ℕ) (σ : ℕ → ℝ) (i j : Fin l) :
    fluxJacobianTopLeft l σ i j = fluxJacobianEOS l σ (i.val + 1) (j.val + 1) := by rfl

/-- Row vector $u_j(\sigma) = \partial v^{(l)\mathrm{eos}}_l(\sigma) / \partial \sigma_j$
parameterizing the bottom-left block $\mathscr{U}$ (`line 1020`). -/
noncomputable def fluxJacobianVecU (l : ℕ) (σ : ℕ → ℝ) (j : ℕ) : ℝ :=
  deriv (fun s ↦ velEOS l (Function.update σ j s) l) (σ j)
/-- Definitional equality for `BoxBallSystem.fluxJacobianVecU`. -/
lemma fluxJacobianVecU_def (l : ℕ) (σ : ℕ → ℝ) (j : ℕ) :
    fluxJacobianVecU l σ j = deriv (fun s ↦ velEOS l (Function.update σ j s) l) (σ j) := by rfl

/-- Top-right zero block of $A^{(l)}$ (`line 1008`): $A^{(l) j}_i(\sigma) = 0$ for
$i \le l < j$. -/
theorem fluxJacobianEOS_topRight_zero (l : ℕ) (σ : ℕ → ℝ) {i j : ℕ} (hi : i ≤ l) (hj : l < j) :
    fluxJacobianEOS l σ i j = 0 :=
  fluxJacobianEOS_eq_zero_of_gt_max l σ (by omega)

/-- Bottom-right scalar-identity block of $A^{(l)}$ (`line 1008`): for $i > l$ and $j > l$,
$A^{(l) j}_i(\sigma) = \delta_{i,j} v^{(l)\mathrm{eos}}_l(\sigma)$. -/
theorem fluxJacobianEOS_bottomRight (l : ℕ) (σ : ℕ → ℝ) {i j : ℕ} (hi : l < i) (hj : l < j) :
    fluxJacobianEOS l σ i j = if i = j then velEOS l σ l else 0 := by
  have hv_const : ∀ s, velEOS l (Function.update σ j s) i = velEOS l σ l := fun s ↦ by
    rw [velEOS_def, velEOS_def, min_eq_left hi.le, min_self]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkl : k ≤ l := (Finset.mem_Icc.1 hk).2
    simp only [sigmaExt_update_of_ne_zero (by omega : 1 ≤ j),
      Function.update_of_ne (by omega : l ≠ j), Function.update_of_ne (by omega : k - 1 ≠ j),
      Function.update_of_ne (by omega : k ≠ j)]
  have hfn : (fun s ↦ holeCurrentEOS l (Function.update σ j s) i) =
      fun s ↦ Function.update σ j s i * velEOS l σ l :=
    funext fun s ↦ by rw [holeCurrentEOS_eq_mul_velEOS, hv_const s]
  rw [fluxJacobianEOS_def, hfn]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hd : HasDerivAt (fun s ↦ Function.update σ i s i * velEOS l σ l)
        (1 * velEOS l σ l) (σ i) :=
      ((hasDerivAt_id' (σ i)).mul_const (velEOS l σ l)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by simp)
    rw [hd.deriv, one_mul]
  · simp only [hij, ↓reduceIte]
    have hconst : (fun s ↦ Function.update σ j s i * velEOS l σ l) =
        fun _ ↦ σ i * velEOS l σ l :=
      funext fun s ↦ by rw [Function.update_of_ne hij]
    rw [hconst, deriv_const]

/-- Bottom-left rank-one block $\mathscr{U}$ of $A^{(l)}$ (`lines 1012--1020`): for $i > l$ and
$j \le l$, $A^{(l) j}_i(\sigma) = \sigma_i u_j(\sigma)$. -/
theorem fluxJacobianEOS_bottomLeft (l : ℕ) (σ : ℕ → ℝ) {i j : ℕ} (hi : l < i) (hj : j ≤ l) :
    fluxJacobianEOS l σ i j = σ i * fluxJacobianVecU l σ j := by
  have hij : i ≠ j := by omega
  have hfn : (fun s ↦ holeCurrentEOS l (Function.update σ j s) i) =
      fun s ↦ σ i * velEOS l (Function.update σ j s) l := funext fun s ↦ by
    rw [holeCurrentEOS_eq_mul_velEOS, Function.update_of_ne hij, velEOS_def, velEOS_def,
      min_eq_left hi.le, min_self]
  rw [fluxJacobianEOS_def, hfn, deriv_const_mul_field, fluxJacobianVecU_def]

/-- Explicit $3 \times 3$ top-left block $\mathscr{A}^{(3)}(\sigma)$ (`lines 1024--1031`) for
$\sigma_1 \ne 0$ and $\sigma_2 \ne 0$. -/
theorem fluxJacobianTopLeft_three (σ : ℕ → ℝ) (h1 : σ 1 ≠ 0) (h2 : σ 2 ≠ 0) :
    fluxJacobianTopLeft 3 σ = Matrix.of fun r c : Fin 3 ↦
      match r, c with
      | ⟨0, _⟩, ⟨0, _⟩ => 0
      | ⟨0, _⟩, ⟨1, _⟩ => 0
      | ⟨0, _⟩, ⟨2, _⟩ => 1
      | ⟨1, _⟩, ⟨0, _⟩ => -((σ 2 + 1) * σ 3) / σ 1 ^ 2
      | ⟨1, _⟩, ⟨1, _⟩ => σ 3 / σ 1
      | ⟨1, _⟩, ⟨2, _⟩ => (σ 2 + 1) / σ 1
      | ⟨2, _⟩, ⟨0, _⟩ => -((σ 2 + 1) * σ 3 ^ 2) / (σ 1 ^ 2 * σ 2)
      | ⟨2, _⟩, ⟨1, _⟩ => -(σ 3 * (σ 1 + σ 3)) / (σ 1 * σ 2 ^ 2)
      | ⟨2, _⟩, ⟨2, _⟩ => (σ 1 + 2 * σ 2 * σ 3 + 2 * σ 3) / (σ 1 * σ 2) := by
  have hne : ∀ m, 1 ≤ m → m ≤ 2 → σ m ≠ 0 := fun m hm1 hm2 ↦ by
    interval_cases m <;> assumption
  ext r c
  rw [fluxJacobianTopLeft_def, Matrix.of_apply]
  fin_cases r <;> fin_cases c <;> dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  -- (0, 0): i = 1, j = 1
  · rw [fluxJacobianEOS_eq_sum_eosTermDeriv 3 σ 1 (by decide)
        (fun m hm1 hm2 ↦ hne m hm1 (by omega)),
      show Finset.Icc 1 (min 3 1) = {1} by decide, Finset.sum_singleton]
    dsimp only [eosTermDeriv]; simp only [Nat.sub_self, sigmaExt_zero, sigmaExt_succ]
    norm_num; left; ring
  -- (0, 1): i = 1, j = 2
  · rw [fluxJacobianEOS_eq_sum_eosTermDeriv 3 σ 1 (by decide)
        (fun m hm1 hm2 ↦ hne m hm1 (by omega)),
      show Finset.Icc 1 (min 3 1) = {1} by decide, Finset.sum_singleton]
    dsimp only [eosTermDeriv]; simp only [Nat.sub_self, sigmaExt_zero, sigmaExt_succ]
    norm_num
  -- (0, 2): i = 1, j = 3
  · rw [fluxJacobianEOS_eq_sum_eosTermDeriv 3 σ 1 (by decide)
        (fun m hm1 hm2 ↦ hne m hm1 (by omega)),
      show Finset.Icc 1 (min 3 1) = {1} by decide, Finset.sum_singleton]
    dsimp only [eosTermDeriv]; simp only [Nat.sub_self, sigmaExt_zero, sigmaExt_succ]
    norm_num; field_simp
  -- (1, 0): i = 2, j = 1
  · rw [fluxJacobianEOS_eq_sum_eosTermDeriv 3 σ 2 (by decide)
        (fun m hm1 hm2 ↦ hne m hm1 (by omega)),
      show Finset.Icc 1 (min 3 2) = {1, 2} by decide, Finset.sum_insert (by decide),
      Finset.sum_singleton]
    dsimp only [eosTermDeriv]
    simp only [Nat.sub_self, show 2 - 1 = 1 by rfl, sigmaExt_zero, sigmaExt_succ]
    norm_num; field_simp; ring
  -- (1, 1): i = 2, j = 2
  · rw [fluxJacobianEOS_eq_sum_eosTermDeriv 3 σ 2 (by decide)
        (fun m hm1 hm2 ↦ hne m hm1 (by omega)),
      show Finset.Icc 1 (min 3 2) = {1, 2} by decide, Finset.sum_insert (by decide),
      Finset.sum_singleton]
    dsimp only [eosTermDeriv]
    simp only [Nat.sub_self, show 2 - 1 = 1 by rfl, sigmaExt_zero, sigmaExt_succ]
    norm_num; field_simp; ring
  -- (1, 2): i = 2, j = 3
  · rw [fluxJacobianEOS_eq_sum_eosTermDeriv 3 σ 2 (by decide)
        (fun m hm1 hm2 ↦ hne m hm1 (by omega)),
      show Finset.Icc 1 (min 3 2) = {1, 2} by decide, Finset.sum_insert (by decide),
      Finset.sum_singleton]
    dsimp only [eosTermDeriv]
    simp only [Nat.sub_self, show 2 - 1 = 1 by rfl, sigmaExt_zero, sigmaExt_succ]
    norm_num; field_simp
  -- (2, 0): i = 3, j = 1
  · by_cases h3 : σ 3 = 0
    · have hev : (fun s ↦ holeCurrentEOS 3 (Function.update σ 1 s) 3) = fun _ ↦ 0 :=
        funext fun s ↦ by
          rw [holeCurrentEOS_def]; refine Finset.sum_eq_zero fun k _ ↦ ?_
          simp [h3]
      rw [fluxJacobianEOS_def, hev, deriv_const, h3]; norm_num
    · rw [fluxJacobianEOS_eq_sum_eosTermDeriv 3 σ 3 (by decide)
          (fun m hm1 hm2 ↦ by
            have : m ≤ 3 := by omega
            interval_cases m
            · exact h1
            · exact h2
            · exact h3),
        show Finset.Icc 1 (min 3 3) = {1, 2, 3} by decide, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      dsimp only [eosTermDeriv]
      simp only [Nat.sub_self, show 2 - 1 = 1 by rfl, show 3 - 1 = 2 by rfl,
        sigmaExt_zero, sigmaExt_succ]
      norm_num; field_simp; ring
  -- (2, 1): i = 3, j = 2
  · by_cases h3 : σ 3 = 0
    · have hev : (fun s ↦ holeCurrentEOS 3 (Function.update σ 2 s) 3) = fun _ ↦ 0 :=
        funext fun s ↦ by
          rw [holeCurrentEOS_def]; refine Finset.sum_eq_zero fun k _ ↦ ?_
          simp [h3]
      rw [fluxJacobianEOS_def, hev, deriv_const, h3]; norm_num
    · rw [fluxJacobianEOS_eq_sum_eosTermDeriv 3 σ 3 (by decide)
          (fun m hm1 hm2 ↦ by
            have : m ≤ 3 := by omega
            interval_cases m
            · exact h1
            · exact h2
            · exact h3),
        show Finset.Icc 1 (min 3 3) = {1, 2, 3} by decide, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      dsimp only [eosTermDeriv]
      simp only [Nat.sub_self, show 2 - 1 = 1 by rfl, show 3 - 1 = 2 by rfl,
        sigmaExt_zero, sigmaExt_succ]
      norm_num; field_simp; ring
  -- (2, 2): i = 3, j = 3
  · have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * σ 3) (σ 3) := by
      simpa using hasDerivAt_pow 2 (σ 3)
    have hd : HasDerivAt (fun s ↦ ((σ 2 + 1) * s ^ 2 + σ 1 * s) / (σ 1 * σ 2))
        (((σ 2 + 1) * (2 * σ 3) + σ 1 * 1) / (σ 1 * σ 2)) (σ 3) :=
      (((hsq.const_mul (σ 2 + 1)).add ((hasDerivAt_id' (σ 3)).const_mul (σ 1))).div_const
        (σ 1 * σ 2)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have heq : (fun s ↦ holeCurrentEOS 3 (Function.update σ 3 s) 3) =
        fun s ↦ ((σ 2 + 1) * s ^ 2 + σ 1 * s) / (σ 1 * σ 2) := funext fun s ↦ by
      rw [holeCurrentEOS_def, show Finset.Icc 1 (min 3 3) = {1, 2, 3} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.sub_self, show 2 - 1 = 1 by rfl, show 3 - 1 = 2 by rfl,
        sigmaExt_zero, sigmaExt_succ, one_mul, Function.update_self,
        Function.update_of_ne (by decide : 1 ≠ 3), Function.update_of_ne (by decide : 2 ≠ 3)]
      by_cases hs : s = 0
      · simp [hs]
      · field_simp; ring
    rw [fluxJacobianEOS_def, heq, hd.deriv]; ring

end BoxBallSystem

end Papers.arxiv_2201_13126
