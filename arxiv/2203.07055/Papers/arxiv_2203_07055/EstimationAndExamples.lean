module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Klöppelt, Julian Berberich, Frank
   Allgöwer, Matthias A. Müller, "A novel constraint tightening approach for robust data-driven
   predictive control", arXiv:2203.07055 (v1), https://arxiv.org/abs/2203.07055. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07055.Defs
public import PaperLib.Optimization.Conic.YakubovichSLemma
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Tactic.NormNum

/-!
# Data-Driven System Constant Estimation and Two-Mass-Spring Example

Formalizes Subsection 3.3, Subsection 4.2, and Section 5 of Klöppelt,
Berberich, Allgöwer, and Müller (`arXiv:2203.07055v1`):

1. **Data-driven estimation of `Γ` and `c_{pe}`**: optimization problem for estimating the
controllability constant `Γ` and
   data Hankel matrix `H_{ux}` for approximating `c_{pe}`, together with exact recovery in the
   undisturbed limit `w_max = 0`.
2. **S-lemma LMI soundness for `η_A, η_B, η_C, η_D`**: Euclidean-to-`ℓ∞` disturbance energy
bound `‖w‖₂ ≤ √n ‖w‖_∞`,
   LMI quadratic-form soundness `P₁(σ̄²) - τ P₂ ⪰ 0`, and the induced operator-norm bridge
   `‖M‖_∞ ≤ √c ‖M‖₂`.
3. **Two-mass-spring benchmark system**: explicit `4`-state, `1`-input
   discretized matrices `(A, B)` and pre-stabilizing feedback `K` from Wie et al. (1992), with
   verified `ℓ∞`-induced operator norm reductions.

## Main declarations

- `IsFeasibleGammaEst`, `gammaEstInnerObj`, `noisyCpeApprox`, `hankelInputDistState`,
  `hankelInputDistState_eq_undist_of_zero_noise`, `gammaEst_feasible_steers_to_zero_of_zero_noise`.
- `euclidNormSq_le_card_mul_linftySq`, `sLemma_lmi_quad_bound`,
  `maxRowL1Norm_le_sqrt_card_mul_opNorm`.
- `twoMassSpringA`, `twoMassSpringB`, `twoMassSpringK`, `twoMassSpringAK`,
  `maxRowL1Norm_twoMassSpringA`, `maxRowL1Norm_twoMassSpringAK_lt`.

## Source correspondence

Corresponds to `paper_ck.tex` (`arXiv:2203.07055v1`):
- Subsection 3.3: `IsFeasibleGammaEst`,
  `gammaEstInnerObj`, `hankelInputDistState`, `noisyCpeApprox`,
  `hankelInputDistState_eq_undist_of_zero_noise`, `gammaEst_feasible_steers_to_zero_of_zero_noise`.
- Subsection 4.2:
  `euclidNormSq_le_card_mul_linftySq`, `sLemma_lmi_quad_bound`,
  `maxRowL1Norm_le_sqrt_card_mul_opNorm`.
- Section 5: `twoMassSpringA`, `twoMassSpringB`, `twoMassSpringK`,
  `twoMassSpringAK`, `maxRowL1Norm_twoMassSpringA`, `maxRowL1Norm_twoMassSpringAK_lt`.
-/

@[expose] public section

namespace Papers.arxiv_2203_07055

open Matrix
open scoped Matrix.Norms.L2Operator

/-! ### 1. Data-driven estimation of `Γ` and `c_{pe}` -/

section EstimationSF

/-- Inner objective of the data-driven `Γ`-estimation problem:
`‖ν̄_{[0,n-1]}‖₁ + λ'_α w_max ‖α‖₂² + (λ'_σ / w_max) ‖σ‖₂²`. -/
noncomputable def gammaEstInnerObj {n m : Type*} [Fintype n] [Fintype m] {dim M : ℕ}
    (lamAlpha' lamSigma' wMax : ℝ)
    (alpha : Fin M → ℝ) (sigma : Fin (dim + 1) → n → ℝ) (nuBar : Fin dim → m → ℝ) : ℝ :=
  (∑ k : Fin dim, ∑ r : m, |nuBar k r|) +
    lamAlpha' * wMax * (∑ j : Fin M, (alpha j) ^ 2) +
    (lamSigma' / wMax) * (∑ k : Fin (dim + 1), ∑ i : n, (sigma k i) ^ 2)

/-- Feasibility constraints of the inner minimization in  for initial state
`x₀` (`‖x₀‖_∞ ≤ x_max`). -/
def IsFeasibleGammaEst {n m : Type*} [Fintype n]
    (nu_d : ℕ → m → ℝ) (x_d : ℕ → n → ℝ) (N : ℕ) (xMax : ℝ)
    (x₀ : n → ℝ) (alpha : Fin (N + 1 - Fintype.card n) → ℝ)
    (sigma : Fin (Fintype.card n + 1) → n → ℝ)
    (nuBar : Fin (Fintype.card n) → m → ℝ)
    (xBar : Fin (Fintype.card n + 1) → n → ℝ) : Prop :=
  inStateBox xMax x₀ ∧
  xBar ⟨0, Nat.succ_pos _⟩ = x₀ ∧
  xBar ⟨Fintype.card n, Nat.lt_succ_self _⟩ = 0 ∧
  (∀ (k : Fin (Fintype.card n)) (r : m),
    (Matrix.colBlockHankel nu_d (Fintype.card n) (N + 1 - Fintype.card n) *ᵥ alpha) (k, r) =
      nuBar k r) ∧
  (∀ (k : Fin (Fintype.card n + 1)) (i : n),
    (Matrix.colBlockHankel x_d (Fintype.card n + 1) (N + 1 - Fintype.card n) *ᵥ alpha) (k, i) =
      xBar k i + sigma k i)

/-- Noisy data Hankel matrix `H_{ux}` used to approximate `c_{pe}`. -/
def hankelInputDistState {n m : Type*} (nu_d : ℕ → m → ℝ) (x_d : ℕ → n → ℝ) (L N : ℕ) :
    Matrix (Fin L × m ⊕ n) (Fin (N + 1 - L)) ℝ :=
  Matrix.fromRows (Matrix.colBlockHankel nu_d L (N + 1 - L))
    ((Matrix.colBlockHankel x_d 1 (N + 1 - L)).submatrix (Prod.mk 0) id)

/-- Data-driven approximation `‖H_{ux}†‖₁` of `c_{pe}`. -/
noncomputable def noisyCpeApprox {n m : Type*} [Fintype n] [Fintype m]
    (nu_d : ℕ → m → ℝ) (x_d : ℕ → n → ℝ) (L N : ℕ) : ℝ :=
  Matrix.maxColL1Norm (hankelInputDistState nu_d x_d L N).pinv

/-- Exactness of `H_{ux}` in the undisturbed limit (`w^d = 0`): `H_{ux} = H_{u x̂}` and
`‖H_{ux}†‖₁ = c_{pe}`. -/
theorem hankelInputDistState_eq_undist_of_zero_noise {n m : Type*} [Fintype n] [DecidableEq n]
    (A_K : Matrix n n ℝ) (nu_d : ℕ → m → ℝ) (x_d : ℕ → n → ℝ) (L N : ℕ) :
    hankelInputDistState nu_d x_d L N =
      hankelInputUndistState nu_d (undisturbedState A_K x_d 0) L N := by
  have hx : undisturbedState A_K x_d 0 = x_d := by
    ext k i
    simp [undisturbedState_def, cumulatedDisturbance_def]
  rw [hx]
  rfl

/-- Exact deadbeat steering in the undisturbed limit (`w^d = 0`, `σ = 0`): every feasible
slack-free tuple `(α, 0, ν̄, x̄)` of  steers `x₀` to `0` in `n` steps under
`x_{k+1} = A_K x_k + B ν_k`. -/
theorem gammaEst_feasible_steers_to_zero_of_zero_noise {n m : Type*} [Fintype n] [Fintype m]
    {A_K : Matrix n n ℝ} {B : Matrix n m ℝ} {x_d : ℕ → n → ℝ} {nu_d : ℕ → m → ℝ}
    {N : ℕ} (hLN : Fintype.card n + 1 ≤ N + 1)
    (htraj_d : IsDisturbedStateTrajectory A_K B x_d nu_d 0 N)
    {xMax : ℝ} {x₀ : n → ℝ}
    {alpha : Fin (N + 1 - Fintype.card n) → ℝ}
    {nuBar : Fin (Fintype.card n) → m → ℝ}
    {xBar : Fin (Fintype.card n + 1) → n → ℝ}
    (hfeas : IsFeasibleGammaEst nu_d x_d N xMax x₀ alpha 0 nuBar xBar) :
    Matrix.controlTrajectory A_K B x₀
      (fun k ↦ if h : k < Fintype.card n then nuBar ⟨k, h⟩ else 0) (Fintype.card n) = 0 := by
  let dim := Fintype.card n
  have hxBar_eq : ∀ k : Fin (dim + 1),
      xBar k = Matrix.controlTrajectory A_K B x₀
        (fun r ↦ if h : r < dim then nuBar ⟨r, h⟩ else 0) k.1 := by
    intro k
    induction hk : k.1 generalizing k with
    | zero =>
      have hk0 : k = ⟨0, Nat.succ_pos dim⟩ := Fin.ext hk
      rw [hk0, Matrix.controlTrajectory_zero]
      exact hfeas.2.1
    | succ r ih =>
      have hr : r < dim := by omega
      have hkr : k = ⟨r + 1, Nat.succ_lt_succ hr⟩ := Fin.ext hk
      rw [hkr, Matrix.controlTrajectory_succ]
      simp only [hr, ↓reduceDIte]
      have ih' := ih ⟨r, Nat.lt_succ_of_lt hr⟩ rfl
      rw [← ih']
      ext i
      have h1 := hfeas.2.2.2.2 ⟨r + 1, Nat.succ_lt_succ hr⟩ i
      have h0 := hfeas.2.2.2.2 ⟨r, Nat.lt_succ_of_lt hr⟩ i
      have hnu := hfeas.2.2.2.1 ⟨r, hr⟩
      simp only [Pi.zero_apply, add_zero, Matrix.colBlockHankel_mulVec_apply,
        Nat.add_comm] at h1 h0 hnu
      have hstep : ∑ j : Fin (N + 1 - dim), x_d (j.1 + (r + 1)) i * alpha j =
          ∑ j : Fin (N + 1 - dim),
            (A_K *ᵥ x_d (j.1 + r) + B *ᵥ nu_d (j.1 + r)) i * alpha j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hjr : j.1 + r < N := by omega
        have htr := htraj_d (j.1 + r) hjr
        have hidx : j.1 + (r + 1) = j.1 + r + 1 := by omega
        rw [hidx, htr]
        simp
      rw [← h1, hstep]
      have hsum_split :
          ∑ j : Fin (N + 1 - dim), (A_K *ᵥ x_d (j.1 + r) + B *ᵥ nu_d (j.1 + r)) i * alpha j =
          (A_K *ᵥ (fun s ↦ ∑ j : Fin (N + 1 - dim), x_d (j.1 + r) s * alpha j)) i +
          (B *ᵥ (fun q ↦ ∑ j : Fin (N + 1 - dim), nu_d (j.1 + r) q * alpha j)) i := by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mulVec, dotProduct,
          Finset.sum_mul]
        congr 1 <;>
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum_split]
      have hx_eq : (fun s ↦ ∑ j : Fin (N + 1 - dim), x_d (j.1 + r) s * alpha j) =
          xBar ⟨r, Nat.lt_succ_of_lt hr⟩ := by
        ext s
        simpa [Matrix.colBlockHankel_mulVec_apply, Nat.add_comm] using
          hfeas.2.2.2.2 ⟨r, Nat.lt_succ_of_lt hr⟩ s
      have hu_eq : (fun q ↦ ∑ j : Fin (N + 1 - dim), nu_d (j.1 + r) q * alpha j) =
          nuBar ⟨r, hr⟩ := by
        ext q
        simpa [Matrix.colBlockHankel_mulVec_apply, Nat.add_comm] using hnu q
      rw [hx_eq, hu_eq]
      rfl
  have hterm := hxBar_eq ⟨dim, Nat.lt_succ_self dim⟩
  rw [hfeas.2.2.1] at hterm
  exact hterm.symm

end EstimationSF

/-! ### 2. S-lemma LMI soundness for output-feedback -/

section SlemmaConstants

/-- Euclidean-to-`ℓ∞` squared norm bound `∑ i, (w i)² ≤ |n| ‖w‖_∞²` used in Subsections 3.3 and
4.2 to convert hypercube disturbance bounds into energy bounds. -/
theorem euclidNormSq_le_card_mul_linftySq {n : Type*} [Fintype n] (w : n → ℝ) :
    ∑ i : n, (w i) ^ 2 ≤ (Fintype.card n : ℝ) * ‖w‖ ^ 2 := by
  have h1 : ∑ i : n, (w i) ^ 2 ≤ ∑ _i : n, ‖w‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : |w i| ≤ ‖w‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm w i
    exact sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg w)] using hi)
  simpa [Finset.sum_const, nsmul_eq_mul] using h1

/-- Quadratic LMI soundness implication: if `P₁ - τ P₂ ⪰ 0` with
`τ ≥ 0`, then for every vector `z` satisfying `zᵀ P₂ z ≥ 0`, we have `zᵀ P₁ z ≥ 0`. -/
theorem sLemma_lmi_quad_bound {d : Type*} [Fintype d]
    {P₁ P₂ : Matrix d d ℝ} {tau : ℝ} (htau : 0 ≤ tau)
    (hlmi : (P₁ - tau • P₂).PosSemidef) {z : d → ℝ} (hz : 0 ≤ z ⬝ᵥ (P₂ *ᵥ z)) :
    0 ≤ z ⬝ᵥ (P₁ *ᵥ z) := by
  classical
  have hquad := hlmi.2 (Finsupp.equivFunOnFinite.symm z)
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hquad
  have hquad' : ∑ i : d, ∑ j : d, z i * (P₁ i j - tau * P₂ i j) * z j =
      z ⬝ᵥ (P₁ *ᵥ z) - tau * (z ⬝ᵥ (P₂ *ᵥ z)) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hquad'' : 0 ≤ ∑ i : d, ∑ j : d, z i * (P₁ i j - tau * P₂ i j) * z j := by
    refine le_trans hquad (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Finsupp.equivFunOnFinite_symm_apply_apply]
  rw [hquad'] at hquad''
  nlinarith

/-- Induced `ℓ∞` operator norm bound from Euclidean operator norm: `‖M‖_∞ ≤ √|c| ‖M‖₂` for any
matrix `M : Matrix r c ℝ`. -/
theorem maxRowL1Norm_le_sqrt_card_mul_opNorm {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) :
    Matrix.maxRowL1Norm M ≤ Real.sqrt (Fintype.card c) * ‖M‖ := by
  rw [Matrix.maxRowL1Norm_le_iff]
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _), fun i ↦ ?_⟩
  by_cases hc : IsEmpty c
  · simp [Matrix.rowL1Norm_def]
  · rw [not_isEmpty_iff] at hc
    let v : c → ℝ := fun j ↦ if 0 ≤ M i j then 1 else -1
    have hv_norm : ‖v‖ = 1 := by
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro j
        simp only [v]
        split_ifs <;> simp
      · obtain ⟨j₀⟩ := hc
        have h0 : ‖v j₀‖ ≤ ‖v‖ := norm_le_pi_norm v j₀
        have hv0 : ‖v j₀‖ = 1 := by
          simp only [v]
          split_ifs <;> simp
        linarith
    have hrow_eq : Matrix.rowL1Norm M i = (M *ᵥ v) i := by
      simp only [Matrix.rowL1Norm_def, mulVec, dotProduct, v, Real.norm_eq_abs]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · rw [abs_of_nonneg hj, mul_one]
      · rw [abs_of_neg (lt_of_not_ge hj), mul_neg_one]
    have hMv_le : |(M *ᵥ v) i| ≤ ‖M *ᵥ v‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (M *ᵥ v) i
    have hop : ‖M *ᵥ v‖ ≤ (Real.sqrt (Fintype.card c) * ‖M‖) * ‖v‖ := by
      have h1 := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 v)
      have hpi_le_l2 : ‖M *ᵥ v‖ ≤ ‖WithLp.toLp 2 (M *ᵥ v)‖ := by
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro a
        exact PiLp.norm_apply_le (WithLp.toLp 2 (M *ᵥ v)) a
      have hl2_le_sqrt : ‖WithLp.toLp 2 v‖ ≤ Real.sqrt (Fintype.card c) * ‖v‖ := by
        rw [PiLp.norm_eq_of_L2]
        have hsq : ∑ j : c, ‖v j‖ ^ 2 ≤ (Fintype.card c : ℝ) * ‖v‖ ^ 2 := by
          simpa [Real.norm_eq_abs, sq_abs] using euclidNormSq_le_card_mul_linftySq v
        calc
          Real.sqrt (∑ j : c, ‖v j‖ ^ 2) ≤ Real.sqrt ((Fintype.card c : ℝ) * ‖v‖ ^ 2) :=
            Real.sqrt_le_sqrt hsq
          _ = Real.sqrt (Fintype.card c) * ‖v‖ := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      calc
        ‖M *ᵥ v‖ ≤ ‖WithLp.toLp 2 (M *ᵥ v)‖ := hpi_le_l2
        _ ≤ ‖M‖ * ‖WithLp.toLp 2 v‖ := h1
        _ ≤ ‖M‖ * (Real.sqrt (Fintype.card c) * ‖v‖) :=
          mul_le_mul_of_nonneg_left hl2_le_sqrt (norm_nonneg _)
        _ = (Real.sqrt (Fintype.card c) * ‖M‖) * ‖v‖ := by ring
    have hrow_nn : 0 ≤ Matrix.rowL1Norm M i := Matrix.rowL1Norm_nonneg M i
    calc
      Matrix.rowL1Norm M i = |(M *ᵥ v) i| := by rw [hrow_eq, abs_of_nonneg (hrow_eq ▸ hrow_nn)]
      _ ≤ ‖M *ᵥ v‖ := hMv_le
      _ ≤ (Real.sqrt (Fintype.card c) * ‖M‖) * ‖v‖ := hop
      _ = Real.sqrt (Fintype.card c) * ‖M‖ := by rw [hv_norm, mul_one]

end SlemmaConstants

/-! ### 3. Two-mass-spring numerical example -/

section TwoMassSpringExample

/-- Discretized state matrix `A ∈ ℝ^{4×4}` of the two-mass-spring system (,
Wie et al. 1992, `m₁ = 0.5`, `m₂ = 1`, `k = 2`, `T_s = 1 s`). -/
def twoMassSpringA : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => -0.1799
    | 0, 1 => 1.1799
    | 0, 2 => 0.507
    | 0, 3 => 0.493
    | 1, 0 => 0.59
    | 1, 1 => 0.41
    | 1, 2 => 0.2465
    | 1, 3 => 0.7535
    | 2, 0 => -1.0421
    | 2, 1 => 1.0421
    | 2, 2 => -0.1799
    | 2, 3 => 1.1799
    | 3, 0 => 0.5211
    | 3, 1 => -0.5211
    | 3, 2 => 0.59
    | 3, 3 => 0.41
    | _, _ => 0

/-- Discretized input matrix `B ∈ ℝ^{4×1}` of the two-mass-spring system. -/
def twoMassSpringB : Matrix (Fin 4) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦
    match i.1 with
    | 0 => 0.7266
    | 1 => 0.1367
    | 2 => 1.014
    | 3 => 0.493
    | _ => 0

/-- Data-driven pre-stabilizing state-feedback gain `K ∈ ℝ^{1×4}`. -/
def twoMassSpringK : Matrix (Fin 1) (Fin 4) ℝ :=
  Matrix.of fun _ j ↦
    match j.1 with
    | 0 => 0.4345
    | 1 => -0.8439
    | 2 => -0.3665
    | 3 => -0.6986
    | _ => 0

/-- Pre-stabilized closed-loop state matrix `A_K = A + B K`. -/
def twoMassSpringAK : Matrix (Fin 4) (Fin 4) ℝ :=
  preStabMatrix twoMassSpringA twoMassSpringB twoMassSpringK

/-- Exact `ℓ∞`-induced norm `‖A‖_∞ = 3.444` of the open-loop two-mass-spring matrix
(`row 2` sum `|-1.0421| + |1.0421| + |-0.1799| + |1.1799| = 3.444`). -/
theorem maxRowL1Norm_twoMassSpringA : Matrix.maxRowL1Norm twoMassSpringA = 3.444 := by
  apply le_antisymm
  · rw [Matrix.maxRowL1Norm_le_iff]
    refine ⟨by norm_num, fun i ↦ ?_⟩
    fin_cases i <;>
    · simp [Matrix.rowL1Norm_def, Fin.sum_univ_four, twoMassSpringA]
      norm_num
  · refine le_trans ?_ (Matrix.rowL1Norm_le_maxRowL1Norm twoMassSpringA 2)
    simp [Matrix.rowL1Norm_def, Fin.sum_univ_four, twoMassSpringA]
    norm_num

/-- Pre-stabilization with `K` strictly reduces the `ℓ∞`-induced matrix norm from `3.444` to
below `2.2`. -/
theorem maxRowL1Norm_twoMassSpringAK_lt : Matrix.maxRowL1Norm twoMassSpringAK < 2.2 := by
  rw [Matrix.maxRowL1Norm_lt_iff]
  refine ⟨by norm_num, fun i ↦ ?_⟩
  fin_cases i <;>
  · simp [Matrix.rowL1Norm_def, Fin.sum_univ_four, twoMassSpringAK, preStabMatrix_def,
      twoMassSpringA, twoMassSpringB, twoMassSpringK, Matrix.mul_apply]
    norm_num

end TwoMassSpringExample

end Papers.arxiv_2203_07055
