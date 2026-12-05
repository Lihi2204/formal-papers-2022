module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Dun, Mirian Hipolito, Chris Jermaine,
   Dimitrios Dimitriadis, Anastasios Kyrillidis, "Efficient and Light-Weight Federated Learning
   via Asynchronous Distributed Dropout", arXiv:2210.16105 (v1),
   https://arxiv.org/abs/2210.16105. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16105.NTK
public import Papers.arxiv_2210_16105.SurrogateGradient

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# One-Step Prediction Decomposition and Perturbation Estimates (`AsyncDrop`)

This module formalizes in Lean with standard Lean axioms the measurability and integrability of
the `AsyncDrop` surrogate gradient, the Frobenius/prediction perturbation bound, deterministic
one-step $R/2 \to R$ radius invariance, the step-wise prediction decomposition
$\mathbf{u}_t - \mathbf{u}_{t+1} = \mathbf{I}_{1,t} + \mathbf{I}_{2,t}$ from Appendix D.5 of
arXiv:2210.16105 (v1), and the corrected expectation bound on $\|\mathbf{I}_{2,t}\|_2$.

## Main declarations

* `Papers.arxiv_2210_16105.norm_predVec_sub_le`: prediction Lipschitz bound
  $\|\mathbf{u}(\mathbf{W}_1) - \mathbf{u}(\mathbf{W}_2)\|_2 \le
  \sqrt{n}\,|\xi|\,\|\mathbf{W}_1 - \mathbf{W}_2\|_F$.
* `Papers.arxiv_2210_16105.norm_asyncDropStep_sub_le`: deterministic 1-step $R/2 \to R$ radius
  invariance across all binary masks $\mathbf{M}$.
* `Papers.arxiv_2210_16105.stepI1`, `Papers.arxiv_2210_16105.stepI2`, and
  `Papers.arxiv_2210_16105.predVec_sub_eq_stepI1_add_stepI2`: split of
  $\mathbf{u}_t - \mathbf{u}_{t+1}$ over stable filters $P_{ij}$ and flip filters $P_{ij}^\perp$.
* `Papers.arxiv_2210_16105.integral_norm_stepI2_le_of_var`: expectation bound on
  $\|\mathbf{I}_{2,t}\|_2$ via coordinate $\ell_1$ bounding without unproved monotonicity
  assumptions or expectation/maximum swaps.

## Source correspondence

* Appendix D.5 (`AsyncDrop.tex`, lines 1332–1361): $\mathbf{I}_{1,t}, \mathbf{I}_{2,t}$
  decomposition and flip-set residual estimate $\mathbb{E}_{\mathbf{M}_t}[\|\mathbf{I}_{2,t}\|_2]$.

## Formalization Notes

* Appendix D.5 (`AsyncDrop.tex`, lines 1340–1341): `AsyncDrop.tex` omits the scaling factor $\xi$
  in the display formulas for $I_{1,t}^{(i)}$ and $I_{2,t}^{(i)}$.
* Appendix D.5 (`AsyncDrop.tex`, lines 1354–1361): replaces $\mathbb{E}[\max_i |\cdot|] \le
  \max_i \mathbb{E}[\cdot]$ and unproved $\|\mathbf{u}_{t-\delta_t} - \mathbf{y}\|_2 \ge
  \|\mathbf{u}_t - \mathbf{y}\|_2$ with coordinate $\ell_1$ bounding $\sum_i |\cdot|$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set WithLp Finset
open scoped ENNReal NNReal RealInnerProductSpace BigOperators unitInterval

namespace Papers.arxiv_2210_16105

noncomputable section

/-! ### Part 1: Measurability, Frobenius/Prediction Perturbation, and Deterministic Stability -/

lemma measurable_aggSurrogateGrad {n S m p d : ℕ} (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) :
    Measurable (fun M : Fin S → Fin m → ℝ ↦ aggSurrogateGrad M a X y W r) := by
  simp only [aggSurrogateGrad_def, subnetGrad_def, subnetOutput_def]
  refine ((measurable_filterActiveInd r).div (measurable_filterNormalizer r)).smul
    (Finset.measurable_sum Finset.univ fun s _ ↦ ?_)
  refine (measurable_maskEntry s r).smul (Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
  have hm_sub : Measurable (fun M : Fin S → Fin m → ℝ ↦
      (∑ r' : Fin m, ∑ j' : Fin p, M s r' * a r' j' * relu ⟪X i j', W r'⟫ - y i) *
        a r j * actInd (X i j) (W r)) :=
    (((Finset.measurable_sum Finset.univ fun r' _ ↦ Finset.measurable_sum Finset.univ fun j' _ ↦
      ((measurable_maskEntry s r').mul_const _).mul_const _).sub_const _).mul_const _).mul_const _
  exact hm_sub.smul_const (X i j)

lemma norm_aggSurrogateGrad_le_univ_of_isBinaryMask {n S m p d : ℕ}
    {M : Fin S → Fin m → ℝ} (hM : IsBinaryMask M) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) :
    ‖aggSurrogateGrad M a X y W r‖ ≤
      ∑ i : Fin n, ∑ j : Fin p, |a r j| *
        ((∑ r' : Fin m, ∑ j' : Fin p, |a r' j'| * |relu ⟪X i j', W r'⟫|) + |y i|) *
        ‖X i j‖ := by
  rw [aggSurrogateGrad_eq_sum_tildePred hM a X y W r]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul]
  have hact : |actInd (X i j) (W r)| ≤ 1 := abs_actInd_le_one _ _
  have htp : |tildePred M a X W r i| ≤
      ∑ r' : Fin m, ∑ j' : Fin p, |a r' j'| * |relu ⟪X i j', W r'⟫| := by
    rw [tildePred_eq_sum_mixingCoeff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r' _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j' _ ↦ ?_))
    rw [abs_mul, abs_mul]
    calc
      |mixingCoeff M r r'| * |a r' j'| * |relu ⟪X i j', W r'⟫|
        ≤ 1 * |a r' j'| * |relu ⟪X i j', W r'⟫| := by
            gcongr; exact abs_mixingCoeff_le_one_of_isBinaryMask hM r r'
      _ = |a r' j'| * |relu ⟪X i j', W r'⟫| := by rw [one_mul]
  have hfi : |filterActiveInd M r| ≤ 1 := by
    rw [abs_of_nonneg (filterActiveInd_nonneg_of_isBinaryMask hM r)]
    exact filterActiveInd_le_one M r
  have hsub : |tildePred M a X W r i - filterActiveInd M r * y i| ≤
      (∑ r' : Fin m, ∑ j' : Fin p, |a r' j'| * |relu ⟪X i j', W r'⟫|) + |y i| := by
    have h1 := abs_sub (tildePred M a X W r i) (filterActiveInd M r * y i)
    have h2 : |filterActiveInd M r * y i| ≤ |y i| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hfi
    linarith
  calc
    |a r j| * |tildePred M a X W r i - filterActiveInd M r * y i| *
        |actInd (X i j) (W r)| * ‖X i j‖
      ≤ |a r j| * ((∑ r' : Fin m, ∑ j' : Fin p, |a r' j'| * |relu ⟪X i j', W r'⟫|) + |y i|) *
          1 * ‖X i j‖ := by gcongr
    _ = |a r j| * ((∑ r' : Fin m, ∑ j' : Fin p, |a r' j'| * |relu ⟪X i j', W r'⟫|) + |y i|) *
          ‖X i j‖ := by ring

lemma integrable_aggSurrogateGrad {n S m p d : ℕ} (ξ : I) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) :
    Integrable (fun M : Fin S → Fin m → ℝ ↦ aggSurrogateGrad M a X y W r)
      (stepMaskMeasure S m ξ) := by
  let B : ℝ := ∑ i : Fin n, ∑ j : Fin p, |a r j| *
    ((∑ r' : Fin m, ∑ j' : Fin p, |a r' j'| * |relu ⟪X i j', W r'⟫|) + |y i|) * ‖X i j‖
  refine Integrable.of_bound (measurable_aggSurrogateGrad a X y W r).aestronglyMeasurable B ?_
  filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
  exact norm_aggSurrogateGrad_le_univ_of_isBinaryMask hM a X y W r

lemma measurable_asyncDropStep {n S m p d : ℕ} (η : ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (W_curr W_del : Fin m → EuclideanSpace ℝ (Fin d)) :
    Measurable (fun M : Fin S → Fin m → ℝ ↦ asyncDropStep η M a X y W_curr W_del) := by
  refine measurable_pi_iff.mpr fun r ↦ ?_
  exact measurable_const.sub ((measurable_aggSurrogateGrad a X y W_del r).const_smul η)

/-- Triangle-inequality bound $\sqrt{\sum_r \|\mathbf{w}_r\|_2^2} \le \kappa\sqrt{2 m d}$ inside
the $R$-ball around an initialization satisfying Lemma D.2. -/
theorem weightsFrobNorm_le_of_ball {m d : ℕ} {W₀ W : Fin m → EuclideanSpace ℝ (Fin d)}
    {κ R : ℝ} (hR : 0 ≤ R) (hW : ∀ r : Fin m, ‖W r - W₀ r‖ ≤ R)
    (hfrob : weightsFrobNorm W₀ ≤ κ * Real.sqrt (2 * m * d) - Real.sqrt m * R) :
    weightsFrobNorm W ≤ κ * Real.sqrt (2 * m * d) := by
  have hsum : weightsFrobNorm (fun r ↦ W r - W₀ r) ≤ Real.sqrt m * R := by
    rw [weightsFrobNorm_def]
    calc
      Real.sqrt (∑ r : Fin m, ‖W r - W₀ r‖ ^ 2)
        ≤ Real.sqrt (∑ _r : Fin m, R ^ 2) :=
            Real.sqrt_le_sqrt (Finset.sum_le_sum fun r _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (hW r) 2)
      _ = Real.sqrt ((m : ℝ) * R ^ 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = Real.sqrt m * R := by
            rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hR]
  have htri : weightsFrobNorm W ≤ weightsFrobNorm W₀ + weightsFrobNorm (fun r ↦ W r - W₀ r) := by
    simpa [Pi.add_def] using weightsFrobNorm_add_le W₀ (fun r ↦ W r - W₀ r)
  linarith

/-- One-step Frobenius prediction perturbation bound:
$\|\mathbf{u}(\mathbf{W}_1) - \mathbf{u}(\mathbf{W}_2)\|_2 \le
\sqrt{n} |\xi| \|\mathbf{W}_1 - \mathbf{W}_2\|_F$. -/
theorem norm_predVec_sub_le {n m p d : ℕ} (ξ : ℝ) {a : Fin m → Fin p → ℝ}
    (ha : IsSecondLayerWeight a) {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1)
    (W₁ W₂ : Fin m → EuclideanSpace ℝ (Fin d)) :
    ‖predVec ξ a X W₁ - predVec ξ a X W₂‖ ≤
      Real.sqrt n * |ξ| * weightsFrobNorm (fun r ↦ W₁ r - W₂ r) := by
  have hwf0 : 0 ≤ weightsFrobNorm (fun r ↦ W₁ r - W₂ r) := weightsFrobNorm_nonneg _
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have hz : predVec ξ a X W₁ - predVec ξ a X W₂ = 0 := by
      ext i; simp [predVec_apply, scaledCnnOutput_def, cnnOutput_def]
    rw [hz, norm_zero]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hwf0
  rcases Nat.eq_zero_or_pos p with rfl | hppos
  · have hz : predVec ξ a X W₁ - predVec ξ a X W₂ = 0 := by
      ext i; simp [predVec_apply, scaledCnnOutput_def, cnnOutput_def]
    rw [hz, norm_zero]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hwf0
  have hcoord : ∀ i : Fin n,
      |predVec ξ a X W₁ i - predVec ξ a X W₂ i| ≤
        |ξ| * weightsFrobNorm (fun r ↦ W₁ r - W₂ r) := by
    intro i
    have heq : predVec ξ a X W₁ i - predVec ξ a X W₂ i =
        ξ * ∑ r : Fin m, ∑ j : Fin p, a r j * (relu ⟪X i j, W₁ r⟫ - relu ⟪X i j, W₂ r⟫) := by
      simp only [predVec_apply, scaledCnnOutput_def, cnnOutput_def, ← mul_sub,
        ← Finset.sum_sub_distrib]
    rw [heq, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ξ)
    have hsum_r : |∑ r : Fin m, ∑ j : Fin p, a r j * (relu ⟪X i j, W₁ r⟫ - relu ⟪X i j, W₂ r⟫)| ≤
        (Real.sqrt m)⁻¹ * ∑ r : Fin m, ‖W₁ r - W₂ r‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ j : Fin p, |a r j * (relu ⟪X i j, W₁ r⟫ - relu ⟪X i j, W₂ r⟫)|
          ≤ ∑ _j : Fin p, ((p : ℝ) * Real.sqrt m)⁻¹ * ‖W₁ r - W₂ r‖ := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul, ha.abs_eq r j, one_div]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact (abs_relu_inner_sub_le (X i j) (W₁ r) (W₂ r)).trans
                (mul_le_of_le_one_left (norm_nonneg _) (hX i j))
        _ = (Real.sqrt m)⁻¹ * ‖W₁ r - W₂ r‖ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hppos.ne'
              field_simp [hp_ne]
    have hcs_r : ∑ r : Fin m, ‖W₁ r - W₂ r‖ ≤
        Real.sqrt m * weightsFrobNorm (fun r ↦ W₁ r - W₂ r) := by
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun r : Fin m ↦ ‖W₁ r - W₂ r‖)
      have hsq : (∑ r : Fin m, ‖W₁ r - W₂ r‖) ^ 2 ≤
          (Real.sqrt m * weightsFrobNorm (fun r ↦ W₁ r - W₂ r)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), weightsFrobNorm_sq]
        simpa using hcs
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) hwf0) hsq
    have hsm_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hmpos)).ne'
    calc
      |∑ r : Fin m, ∑ j : Fin p, a r j * (relu ⟪X i j, W₁ r⟫ - relu ⟪X i j, W₂ r⟫)|
        ≤ (Real.sqrt m)⁻¹ * ∑ r : Fin m, ‖W₁ r - W₂ r‖ := hsum_r
      _ ≤ (Real.sqrt m)⁻¹ * (Real.sqrt m * weightsFrobNorm (fun r ↦ W₁ r - W₂ r)) :=
            mul_le_mul_of_nonneg_left hcs_r (by positivity)
      _ = weightsFrobNorm (fun r ↦ W₁ r - W₂ r) := by field_simp [hsm_ne]
  have hsq : ‖predVec ξ a X W₁ - predVec ξ a X W₂‖ ^ 2 ≤
      (Real.sqrt n * |ξ| * weightsFrobNorm (fun r ↦ W₁ r - W₂ r)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : Fin n, ‖(predVec ξ a X W₁ - predVec ξ a X W₂) i‖ ^ 2
        ≤ ∑ _i : Fin n, (|ξ| * weightsFrobNorm (fun r ↦ W₁ r - W₂ r)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [PiLp.sub_apply, Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = (Real.sqrt n * |ξ| * weightsFrobNorm (fun r ↦ W₁ r - W₂ r)) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hwf0) hsq

/-- Deterministic 1-step $R/2 \to R$ radius invariance: if $\mathbf{W}_{\mathrm{curr}}$ lies in
the $R/2$-ball around $\mathbf{W}_0$, $\mathbf{W}_{\mathrm{del}}$ lies in the $R$-ball, and the
step size satisfies $|\eta|(2n\kappa + \frac{n}{\sqrt{m}} C) \le R/2$, then
`asyncDropStep` remains in the $R$-ball for every binary mask $\mathbf{M}$. -/
theorem norm_asyncDropStep_sub_le {n S m p d : ℕ} {η : ℝ}
    {M : Fin S → Fin m → ℝ} (hM : IsBinaryMask M) {a : Fin m → Fin p → ℝ}
    (ha : IsSecondLayerWeight a) {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1) {y : EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (hC : 0 ≤ C) (hy : ∀ i : Fin n, |y i| ≤ C)
    {W₀ W_curr W_del : Fin m → EuclideanSpace ℝ (Fin d)} {κ R : ℝ} (hκ : 0 ≤ κ)
    (hW_curr : ∀ r : Fin m, ‖W_curr r - W₀ r‖ ≤ R / 2)
    (hW_del : ∀ r : Fin m, ‖W_del r - W₀ r‖ ≤ R)
    (hinner : ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin p, ⟪X i j, W₀ r⟫ ^ 2 ≤
      2 * m * n * p * κ ^ 2 - m * n * p * R ^ 2)
    (hstep : |η| * (2 * (n : ℝ) * κ + (n : ℝ) / Real.sqrt m * C) ≤ R / 2) (r : Fin m) :
    ‖asyncDropStep η M a X y W_curr W_del r - W₀ r‖ ≤ R := by
  have hdet := norm_aggSurrogateGrad_det_le_of_isBinaryMask hM ha hX hC hy hκ hW_del hinner r
  calc
    ‖asyncDropStep η M a X y W_curr W_del r - W₀ r‖
      = ‖(W_curr r - W₀ r) - η • aggSurrogateGrad M a X y W_del r‖ := by
          rw [asyncDropStep_def]; congr 1; abel
    _ ≤ ‖W_curr r - W₀ r‖ + ‖η • aggSurrogateGrad M a X y W_del r‖ := norm_sub_le _ _
    _ = ‖W_curr r - W₀ r‖ + |η| * ‖aggSurrogateGrad M a X y W_del r‖ := by
          rw [norm_smul, Real.norm_eq_abs]
    _ ≤ R / 2 + |η| * (2 * (n : ℝ) * κ + (n : ℝ) / Real.sqrt m * C) := by
          gcongr; exact hW_curr r
    _ ≤ R / 2 + R / 2 := add_le_add le_rfl hstep
    _ = R := by ring

/-! ### Part 2: Step Decomposition $\mathbf{I}_{1,t}, \mathbf{I}_{2,t}$ and Residual Bound -/

/-- Stable-filter prediction difference vector $\mathbf{I}_{1,t} \in \mathbb{R}^n$
(preserving the dropout factor $\xi$ omitted in `AsyncDrop.tex` lines 1340–1341). -/
def stepI1 {n m p d : ℕ} (ξ : ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (W₀ W_curr W_next : Fin m → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin n) :=
  toLp 2 fun i : Fin n ↦ ξ * ∑ j : Fin p, ∑ r ∈ actStableSet (X i j) R W₀,
    a r j * (relu ⟪X i j, W_curr r⟫ - relu ⟪X i j, W_next r⟫)

@[simp] theorem stepI1_apply {n m p d : ℕ} (ξ : ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (W₀ W_curr W_next : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    stepI1 ξ a X R W₀ W_curr W_next i =
      ξ * ∑ j : Fin p, ∑ r ∈ actStableSet (X i j) R W₀,
        a r j * (relu ⟪X i j, W_curr r⟫ - relu ⟪X i j, W_next r⟫) := rfl

/-- Flip-filter prediction difference vector $\mathbf{I}_{2,t} \in \mathbb{R}^n$
(preserving the dropout factor $\xi$ omitted in `AsyncDrop.tex` lines 1340–1341). -/
def stepI2 {n m p d : ℕ} (ξ : ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (W₀ W_curr W_next : Fin m → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin n) :=
  toLp 2 fun i : Fin n ↦ ξ * ∑ j : Fin p, ∑ r ∈ actFlipSet (X i j) R W₀,
    a r j * (relu ⟪X i j, W_curr r⟫ - relu ⟪X i j, W_next r⟫)

@[simp] theorem stepI2_apply {n m p d : ℕ} (ξ : ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (W₀ W_curr W_next : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    stepI2 ξ a X R W₀ W_curr W_next i =
      ξ * ∑ j : Fin p, ∑ r ∈ actFlipSet (X i j) R W₀,
        a r j * (relu ⟪X i j, W_curr r⟫ - relu ⟪X i j, W_next r⟫) := rfl

theorem predVec_sub_eq_stepI1_add_stepI2 {n m p d : ℕ} (ξ : ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (W₀ W_curr W_next : Fin m → EuclideanSpace ℝ (Fin d)) :
    predVec ξ a X W_curr - predVec ξ a X W_next =
      stepI1 ξ a X R W₀ W_curr W_next + stepI2 ξ a X R W₀ W_curr W_next := by
  ext i
  simp only [PiLp.sub_apply, PiLp.add_apply, predVec_apply, stepI1_apply, stepI2_apply,
    scaledCnnOutput_def, cnnOutput_def, ← mul_sub, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  have h1 : (∑ r : Fin m, ∑ j : Fin p, a r j * relu ⟪X i j, W_curr r⟫) =
      ∑ j : Fin p, ∑ r : Fin m, a r j * relu ⟪X i j, W_curr r⟫ := Finset.sum_comm
  have h2 : (∑ r : Fin m, ∑ j : Fin p, a r j * relu ⟪X i j, W_next r⟫) =
      ∑ j : Fin p, ∑ r : Fin m, a r j * relu ⟪X i j, W_next r⟫ := Finset.sum_comm
  have hinner : ∀ j : Fin p,
      ((∑ r : Fin m, a r j * relu ⟪X i j, W_curr r⟫) -
        ∑ r : Fin m, a r j * relu ⟪X i j, W_next r⟫) =
      (∑ r ∈ actStableSet (X i j) R W₀,
          a r j * (relu ⟪X i j, W_curr r⟫ - relu ⟪X i j, W_next r⟫)) +
        ∑ r ∈ actFlipSet (X i j) R W₀,
          a r j * (relu ⟪X i j, W_curr r⟫ - relu ⟪X i j, W_next r⟫) := by
    intro j
    rw [← Finset.sum_union (actStableSet_disjoint_actFlipSet (X i j) R W₀),
      actStableSet_union_actFlipSet, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  calc
    (∑ r : Fin m, ∑ j : Fin p, a r j * relu ⟪X i j, W_curr r⟫) -
        ∑ r : Fin m, ∑ j : Fin p, a r j * relu ⟪X i j, W_next r⟫
      = (∑ j : Fin p, ∑ r : Fin m, a r j * relu ⟪X i j, W_curr r⟫) -
          ∑ j : Fin p, ∑ r : Fin m, a r j * relu ⟪X i j, W_next r⟫ := by rw [h1, h2]
    _ = ∑ j : Fin p, ((∑ r : Fin m, a r j * relu ⟪X i j, W_curr r⟫) -
          ∑ r : Fin m, a r j * relu ⟪X i j, W_next r⟫) := by rw [← Finset.sum_sub_distrib]
    _ = ∑ j : Fin p, ((∑ r ∈ actStableSet (X i j) R W₀,
            a r j * (relu ⟪X i j, W_curr r⟫ - relu ⟪X i j, W_next r⟫)) +
          ∑ r ∈ actFlipSet (X i j) R W₀,
            a r j * (relu ⟪X i j, W_curr r⟫ - relu ⟪X i j, W_next r⟫)) :=
          Finset.sum_congr rfl fun j _ ↦ hinner j

lemma measurable_stepI2 {n S m p d : ℕ} (ξ η : ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (W₀ W_curr W_del : Fin m → EuclideanSpace ℝ (Fin d)) :
    Measurable (fun M : Fin S → Fin m → ℝ ↦
      stepI2 ξ a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del)) := by
  have hcont : Continuous (fun W : Fin m → EuclideanSpace ℝ (Fin d) ↦
      stepI2 ξ a X R W₀ W_curr W) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦
      continuous_finsetSum _ fun r _ ↦ continuous_const.mul (continuous_const.sub ?_))
    exact ((continuous_const.inner (continuous_apply r)).max continuous_const)
  exact hcont.measurable.comp (measurable_asyncDropStep η a X y W_curr W_del)

lemma measurable_stepI1 {n S m p d : ℕ} (ξ η : ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (W₀ W_curr W_del : Fin m → EuclideanSpace ℝ (Fin d)) :
    Measurable (fun M : Fin S → Fin m → ℝ ↦
      stepI1 ξ a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del)) := by
  have hcont : Continuous (fun W : Fin m → EuclideanSpace ℝ (Fin d) ↦
      stepI1 ξ a X R W₀ W_curr W) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦
      continuous_finsetSum _ fun r _ ↦ continuous_const.mul (continuous_const.sub ?_))
    exact ((continuous_const.inner (continuous_apply r)).max continuous_const)
  exact hcont.measurable.comp (measurable_asyncDropStep η a X y W_curr W_del)

lemma integrable_stepI1 {n S m p d : ℕ} (ξ : I) (η : ℝ) (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (W₀ W_curr W_del : Fin m → EuclideanSpace ℝ (Fin d)) :
    Integrable (fun M : Fin S → Fin m → ℝ ↦
      stepI1 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del))
      (stepMaskMeasure S m ξ) := by
  let U : Fin m → ℝ := fun r ↦ ∑ i' : Fin n, ∑ j' : Fin p, |a r j'| *
    ((∑ r' : Fin m, ∑ j'' : Fin p, |a r' j''| * |relu ⟪X i' j'', W_del r'⟫|) + |y i'|) * ‖X i' j'‖
  have hU : ∀ r : Fin m, 0 ≤ U r := fun r ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ by positivity
  let B : ℝ := Real.sqrt n * (|(ξ : ℝ)| * |η| *
    ∑ i' : Fin n, ∑ j : Fin p, ∑ r : Fin m, |a r j| * ‖X i' j‖ * U r)
  refine Integrable.of_bound
    (measurable_stepI1 (ξ : ℝ) η a X y R W₀ W_curr W_del).aestronglyMeasurable B ?_
  filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
  have hcoord : ∀ i : Fin n,
      |stepI1 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del) i| ≤
        |(ξ : ℝ)| * |η| * ∑ i' : Fin n, ∑ j : Fin p, ∑ r : Fin m, |a r j| * ‖X i' j‖ * U r := by
    intro i
    have hsum_le : |∑ j : Fin p, ∑ r ∈ actStableSet (X i j) R W₀,
          a r j * (relu ⟪X i j, W_curr r⟫ -
            relu ⟪X i j, asyncDropStep η M a X y W_curr W_del r⟫)| ≤
        |η| * ∑ j : Fin p, ∑ r : Fin m, |a r j| * ‖X i j‖ * U r := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      calc
        ∑ r ∈ actStableSet (X i j) R W₀,
            |a r j * (relu ⟪X i j, W_curr r⟫ -
              relu ⟪X i j, asyncDropStep η M a X y W_curr W_del r⟫)|
          ≤ ∑ r ∈ actStableSet (X i j) R W₀, |η| * (|a r j| * ‖X i j‖ * U r) := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              have hrel : |relu ⟪X i j, W_curr r⟫ -
                    relu ⟪X i j, asyncDropStep η M a X y W_curr W_del r⟫| ≤
                  ‖X i j‖ * (|η| * ‖aggSurrogateGrad M a X y W_del r‖) := by
                have h1 := abs_relu_inner_sub_le (X i j) (W_curr r)
                  (asyncDropStep η M a X y W_curr W_del r)
                have hdiff : W_curr r - asyncDropStep η M a X y W_curr W_del r =
                    η • aggSurrogateGrad M a X y W_del r := by rw [asyncDropStep_def]; abel
                rwa [hdiff, norm_smul, Real.norm_eq_abs] at h1
              rw [abs_mul]
              calc
                |a r j| * |relu ⟪X i j, W_curr r⟫ -
                    relu ⟪X i j, asyncDropStep η M a X y W_curr W_del r⟫|
                  ≤ |a r j| * (‖X i j‖ * (|η| * ‖aggSurrogateGrad M a X y W_del r‖)) := by gcongr
                _ = |η| * (|a r j| * ‖X i j‖ * ‖aggSurrogateGrad M a X y W_del r‖) := by ring
                _ ≤ |η| * (|a r j| * ‖X i j‖ * U r) := by
                    gcongr; exact norm_aggSurrogateGrad_le_univ_of_isBinaryMask hM a X y W_del r
        _ ≤ ∑ r : Fin m, |η| * (|a r j| * ‖X i j‖ * U r) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ ↦
                mul_nonneg (abs_nonneg _)
                  (mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (hU r))
    have hsingle : (∑ j : Fin p, ∑ r : Fin m, |a r j| * ‖X i j‖ * U r) ≤
        ∑ i' : Fin n, ∑ j : Fin p, ∑ r : Fin m, |a r j| * ‖X i' j‖ * U r :=
      Finset.single_le_sum (f := fun i' : Fin n ↦
        ∑ j : Fin p, ∑ r : Fin m, |a r j| * ‖X i' j‖ * U r)
        (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun r _ ↦
          mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (hU r)) (Finset.mem_univ i)
    rw [stepI1_apply, abs_mul]
    calc
      |(ξ : ℝ)| * |∑ j : Fin p, ∑ r ∈ actStableSet (X i j) R W₀,
          a r j * (relu ⟪X i j, W_curr r⟫ -
            relu ⟪X i j, asyncDropStep η M a X y W_curr W_del r⟫)|
        ≤ |(ξ : ℝ)| * (|η| * ∑ j : Fin p, ∑ r : Fin m, |a r j| * ‖X i j‖ * U r) :=
          mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
      _ ≤ |(ξ : ℝ)| * |η| * ∑ i' : Fin n, ∑ j : Fin p, ∑ r : Fin m, |a r j| * ‖X i' j‖ * U r := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsingle (abs_nonneg _)) (abs_nonneg _)
  have hsq :
      ‖stepI1 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del)‖ ^ 2 ≤ B ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : Fin n, ‖stepI1 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del) i‖ ^ 2
        ≤ ∑ _i : Fin n, (|(ξ : ℝ)| * |η| *
            ∑ i' : Fin n, ∑ j : Fin p, ∑ r : Fin m, |a r j| * ‖X i' j‖ * U r) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = B ^ 2 := by
            simp only [B, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hB0 : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (abs_nonneg _)
    (abs_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun r _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (hU r)))
  exact le_of_pow_le_pow_left₀ two_ne_zero hB0 hsq

/-- Expected $\ell_2$-norm bound on $\mathbf{I}_{2,t}$ via coordinate $\ell_1$ bounding
$\|\mathbf{I}_{2,t}\|_2 \le \sum_i |I_{2,t}^{(i)}|$, avoiding the invalid
$\mathbb{E}[\max_i \cdot]$ swap and unproved $\|\mathbf{u}_{t-\delta_t} - \mathbf{y}\|_2 \ge
\|\mathbf{u}_t - \mathbf{y}\|_2$ assumption of `AsyncDrop.tex` lines 1354–1361. -/
theorem integral_norm_stepI2_le_of_var {n S m p d : ℕ} (ξ : I) (η : ℝ)
    {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)} (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1)
    (y : EuclideanSpace ℝ (Fin n)) (W₀ W_curr W_del : Fin m → EuclideanSpace ℝ (Fin d))
    {R B V : ℝ} (hB : 0 ≤ B)
    (hflip : ∀ (i : Fin n) (j : Fin p), ((actFlipSet (X i j) R W₀).card : ℝ) ≤ B)
    (hV : ∀ r : Fin m, ∫ M, filterActiveInd M r *
      ‖tildePredVec M a X W_del r - predVec (ξ : ℝ) a X W_del‖ ^ 2
        ∂(stepMaskMeasure S m ξ) ≤ V) :
    ∫ M, ‖stepI2 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del)‖
        ∂(stepMaskMeasure S m ξ) ≤
      (ξ : ℝ) * |η| * (n : ℝ) * Real.sqrt n * (B / m) *
        (Real.sqrt (activeProb (ξ : ℝ) S * V) +
          activeProb (ξ : ℝ) S * ‖predVec (ξ : ℝ) a X W_del - y‖) := by
  set μ := stepMaskMeasure S m ξ
  have hξ0 : 0 ≤ (ξ : ℝ) := ξ.2.1
  have hθ0 : 0 ≤ activeProb (ξ : ℝ) S := activeProb_nonneg ξ.2.1 ξ.2.2 S
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have hz : ∀ M : Fin S → Fin 0 → ℝ,
        stepI2 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del) = 0 :=
      fun M ↦ by ext i; simp [Finset.eq_empty_of_isEmpty]
    simp_rw [hz, norm_zero, integral_zero]
    positivity
  rcases Nat.eq_zero_or_pos p with rfl | hppos
  · have hz : ∀ M : Fin S → Fin m → ℝ,
        stepI2 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del) = 0 :=
      fun M ↦ by ext i; simp
    simp_rw [hz, norm_zero, integral_zero]
    positivity
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hppos.ne'
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
  have hpt : ∀ M : Fin S → Fin m → ℝ,
      ‖stepI2 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del)‖ ≤
        (ξ : ℝ) * |η| * ((p : ℝ) * Real.sqrt m)⁻¹ * ∑ i : Fin n, ∑ j : Fin p,
          ∑ r ∈ actFlipSet (X i j) R W₀, ‖aggSurrogateGrad M a X y W_del r‖ := by
    intro M
    have hl1 : ‖stepI2 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del)‖ ≤
        ∑ i : Fin n, |stepI2 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del) i| := by
      have hsq : ‖stepI2 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del)‖ ^ 2 ≤
          (∑ i : Fin n, |stepI2 (ξ : ℝ) a X R W₀ W_curr
            (asyncDropStep η M a X y W_curr W_del) i|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc
          ∑ i : Fin n, ‖stepI2 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del) i‖ ^ 2
            = ∑ i : Fin n, |stepI2 (ξ : ℝ) a X R W₀ W_curr
                (asyncDropStep η M a X y W_curr W_del) i| ^ 2 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Real.norm_eq_abs]
          _ ≤ (∑ i : Fin n, |stepI2 (ξ : ℝ) a X R W₀ W_curr
                (asyncDropStep η M a X y W_curr W_del) i|) ^ 2 :=
                Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
      exact le_of_pow_le_pow_left₀ two_ne_zero (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsq
    refine hl1.trans ?_
    calc
      ∑ i : Fin n, |stepI2 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del) i|
        ≤ ∑ i : Fin n, ((ξ : ℝ) * (|η| * ((p : ℝ) * Real.sqrt m)⁻¹ *
            ∑ j : Fin p, ∑ r ∈ actFlipSet (X i j) R W₀, ‖aggSurrogateGrad M a X y W_del r‖)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [stepI2_apply, abs_mul, abs_of_nonneg hξ0]
            refine mul_le_mul_of_nonneg_left ?_ hξ0
            calc
              |∑ j : Fin p, ∑ r ∈ actFlipSet (X i j) R W₀,
                  a r j * (relu ⟪X i j, W_curr r⟫ -
                    relu ⟪X i j, asyncDropStep η M a X y W_curr W_del r⟫)|
                ≤ ∑ j : Fin p, ∑ r ∈ actFlipSet (X i j) R W₀,
                    |a r j| * |relu ⟪X i j, W_curr r⟫ -
                      relu ⟪X i j, asyncDropStep η M a X y W_curr W_del r⟫| := by
                    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
                    exact (Finset.abs_sum_le_sum_abs _ _).trans
                      (Finset.sum_le_sum fun r _ ↦ by rw [abs_mul])
              _ ≤ ∑ j : Fin p, ∑ r ∈ actFlipSet (X i j) R W₀,
                    ((p : ℝ) * Real.sqrt m)⁻¹ * (|η| * ‖aggSurrogateGrad M a X y W_del r‖) := by
                    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun r _ ↦ ?_
                    rw [ha.abs_eq r j, one_div]
                    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                    have hrel := (abs_relu_inner_sub_le (X i j) (W_curr r)
                      (asyncDropStep η M a X y W_curr W_del r)).trans
                      (mul_le_of_le_one_left (norm_nonneg _) (hX i j))
                    have hdiff : W_curr r - asyncDropStep η M a X y W_curr W_del r =
                        η • aggSurrogateGrad M a X y W_del r := by
                      rw [asyncDropStep_def]; abel
                    rwa [hdiff, norm_smul, Real.norm_eq_abs] at hrel
              _ = |η| * ((p : ℝ) * Real.sqrt m)⁻¹ *
                    ∑ j : Fin p, ∑ r ∈ actFlipSet (X i j) R W₀,
                      ‖aggSurrogateGrad M a X y W_del r‖ := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = (ξ : ℝ) * |η| * ((p : ℝ) * Real.sqrt m)⁻¹ *
            ∑ i : Fin n, ∑ j : Fin p, ∑ r ∈ actFlipSet (X i j) R W₀,
              ‖aggSurrogateGrad M a X y W_del r‖ := by
            simp_rw [← mul_assoc, ← Finset.mul_sum]
  have hint_g : ∀ r : Fin m, Integrable (fun M : Fin S → Fin m → ℝ ↦
      ‖aggSurrogateGrad M a X y W_del r‖) μ :=
    fun r ↦ (integrable_aggSurrogateGrad ξ a X y W_del r).norm
  have hint_rhs : Integrable (fun M : Fin S → Fin m → ℝ ↦
      (ξ : ℝ) * |η| * ((p : ℝ) * Real.sqrt m)⁻¹ * ∑ i : Fin n, ∑ j : Fin p,
        ∑ r ∈ actFlipSet (X i j) R W₀, ‖aggSurrogateGrad M a X y W_del r‖) μ :=
    ((integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum _ fun r _ ↦ hint_g r)).const_mul _
  have hint_lhs : Integrable (fun M : Fin S → Fin m → ℝ ↦
      ‖stepI2 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del)‖) μ := by
    refine Integrable.mono hint_rhs
      (measurable_stepI2 (ξ : ℝ) η a X y R W₀ W_curr W_del).norm.aestronglyMeasurable ?_
    exact ae_of_all _ fun M ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          norm_nonneg _))]
      exact hpt M
  calc
    ∫ M, ‖stepI2 (ξ : ℝ) a X R W₀ W_curr (asyncDropStep η M a X y W_curr W_del)‖ ∂μ
      ≤ ∫ M, (ξ : ℝ) * |η| * ((p : ℝ) * Real.sqrt m)⁻¹ * ∑ i : Fin n, ∑ j : Fin p,
          ∑ r ∈ actFlipSet (X i j) R W₀, ‖aggSurrogateGrad M a X y W_del r‖ ∂μ :=
          integral_mono hint_lhs hint_rhs hpt
    _ = (ξ : ℝ) * |η| * ((p : ℝ) * Real.sqrt m)⁻¹ * ∑ i : Fin n, ∑ j : Fin p,
          ∑ r ∈ actFlipSet (X i j) R W₀, ∫ M, ‖aggSurrogateGrad M a X y W_del r‖ ∂μ := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum _ fun r _ ↦ hint_g r]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum _ fun r _ ↦ hint_g r]
          exact Finset.sum_congr rfl fun j _ ↦ integral_finsetSum _ fun r _ ↦ hint_g r
    _ ≤ (ξ : ℝ) * |η| * ((p : ℝ) * Real.sqrt m)⁻¹ * ∑ i : Fin n, ∑ j : Fin p,
          ∑ _r ∈ actFlipSet (X i j) R W₀, Real.sqrt ((n : ℝ) / m) *
            (Real.sqrt (activeProb (ξ : ℝ) S * V) +
              activeProb (ξ : ℝ) S * ‖predVec (ξ : ℝ) a X W_del - y‖) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun r _ ↦
              integral_norm_aggSurrogateGrad_le_of_var ξ ha hX y W_del r (hV r)) (by positivity)
    _ ≤ (ξ : ℝ) * |η| * ((p : ℝ) * Real.sqrt m)⁻¹ * ∑ _i : Fin n, ∑ _j : Fin p,
          B * (Real.sqrt ((n : ℝ) / m) * (Real.sqrt (activeProb (ξ : ℝ) S * V) +
            activeProb (ξ : ℝ) S * ‖predVec (ξ : ℝ) a X W_del - y‖)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hflip i j) (by positivity)
    _ = (ξ : ℝ) * |η| * (n : ℝ) * Real.sqrt n * (B / m) *
          (Real.sqrt (activeProb (ξ : ℝ) S * V) +
            activeProb (ξ : ℝ) S * ‖predVec (ξ : ℝ) a X W_del - y‖) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hsm_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hmpos)).ne'
          rw [Real.sqrt_div (Nat.cast_nonneg n)]
          field_simp [hp_ne, hsm_ne, hm_ne]
          rw [Real.sq_sqrt (Nat.cast_nonneg m)]
          ring

end

end Papers.arxiv_2210_16105
