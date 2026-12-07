module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Hua Guo, "Computing the extremal
   nonnegative solutions of the M-tensor equation with a nonnegative right side vector",
   arXiv:2210.15171, https://arxiv.org/abs/2210.15171. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SmallGain
public import PaperLib.LinearAlgebra.NonnegativeTensor.SemiSymmetric
public import Papers.arxiv_2210_15171.Reduction

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# R-Linear Convergence, Ostrowski Derivative Bound, and Splitting Spectral Criteria

R-linear convergence infrastructure for `arXiv:2210.15171v1` Section 3 (`rateMin`, `rateMaxP`,
`rateMax`):

1. **R-linear convergence (`ConvergesRLinearly`)**: shift invariance, subtensor reduction
   equivalence under zero complement, and componentwise comparison domination.
2. **Ostrowski fixed-point convergence**: if `φ(x⋆) = x⋆`, `φ` is Fréchet differentiable at `x⋆`
   with entrywise nonnegative Jacobian `L` satisfying `perronRoot L < 1`, and `x_{k+1} = φ(x_k)`
   converges to `x⋆`, then `x_k` converges R-linearly to `x⋆`.
3. **Splitting Jacobian `splitDerivMatrix`**: exact Fréchet derivative of `splitStep`, identity
   `φ'(x̄) x̄ = x̄ - diag(x̄^{[-(m-2)]}) P⁻¹ b`, and all four spectral-radius `< 1` criteria
   (a)–(d) of `main.tex` lines 538–569.
-/

public section

open Filter Hypermatrix
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2210_15171

/-! ### Section 1: R-linear convergence and comparison helpers -/

section RLinear

/-- A sequence `x : ℕ → E` converges R-linearly (at least linearly) to `xStar` if there exist
`C ≥ 0` and `r ∈ [0, 1)` such that `‖x k - xStar‖ ≤ C * r ^ k` for all `k`. -/
def ConvergesRLinearly {E : Type*} [NormedAddCommGroup E] (x : ℕ → E) (xStar : E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ r ∈ Set.Ico (0 : ℝ) 1, ∀ k : ℕ, ‖x k - xStar‖ ≤ C * r ^ k

theorem convergesRLinearly_def {E : Type*} [NormedAddCommGroup E] (x : ℕ → E) (xStar : E) :
    ConvergesRLinearly x xStar ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∃ r ∈ Set.Ico (0 : ℝ) 1, ∀ k : ℕ, ‖x k - xStar‖ ≤ C * r ^ k := by
  rfl

@[simp, grind =]
theorem convergesRLinearly_iff {E : Type*} [NormedAddCommGroup E] (x : ℕ → E) (xStar : E) :
    ConvergesRLinearly x xStar ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∃ r ∈ Set.Ico (0 : ℝ) 1, ∀ k : ℕ, ‖x k - xStar‖ ≤ C * r ^ k := by
  rfl

theorem ConvergesRLinearly.tendsto {E : Type*} [NormedAddCommGroup E] {x : ℕ → E} {xStar : E}
    (h : ConvergesRLinearly x xStar) : Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨C, _, r, ⟨hr0, hr1⟩, hbound⟩ := h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun k : ℕ ↦ C * r ^ k) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim

theorem convergesRLinearly_const {E : Type*} [NormedAddCommGroup E] (xStar : E) :
    ConvergesRLinearly (fun _ ↦ xStar) xStar :=
  ⟨0, le_rfl, 0, ⟨le_rfl, zero_lt_one⟩, fun _ ↦ by simp⟩

theorem convergesRLinearly_iff_shift {E : Type*} [NormedAddCommGroup E] (x : ℕ → E) (xStar : E)
    (k₀ : ℕ) :
    ConvergesRLinearly x xStar ↔ ConvergesRLinearly (fun n ↦ x (k₀ + n)) xStar := by
  constructor
  · rintro ⟨C, hC, r, ⟨hr0, hr1⟩, hbound⟩
    refine ⟨C * r ^ k₀, mul_nonneg hC (pow_nonneg hr0 _), r, ⟨hr0, hr1⟩, fun n ↦ ?_⟩
    calc ‖x (k₀ + n) - xStar‖ ≤ C * r ^ (k₀ + n) := hbound (k₀ + n)
      _ = (C * r ^ k₀) * r ^ n := by rw [pow_add]; ring
  · rintro ⟨C, hC, r, ⟨hr0, hr1⟩, hbound⟩
    let r' : ℝ := max r (1 / 2)
    have hr'_pos : 0 < r' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hr'_lt : r' < 1 := max_lt hr1 (by norm_num)
    have hr_le : r ≤ r' := le_max_left _ _
    let f : ℕ → ℝ := fun k ↦ ‖x k - xStar‖ / r' ^ k
    let M : ℝ := (Finset.range (k₀ + 1)).sup' (by simp) f
    let C' : ℝ := max (C / r' ^ k₀) M
    have hM_nn : 0 ≤ M := by
      have h0 := Finset.le_sup' f (Finset.mem_range.mpr (Nat.succ_pos k₀))
      exact le_trans (div_nonneg (norm_nonneg _) (pow_nonneg hr'_pos.le _)) h0
    have hC'_nn : 0 ≤ C' := le_trans hM_nn (le_max_right _ _)
    refine ⟨C', hC'_nn, r', ⟨hr'_pos.le, hr'_lt⟩, fun k ↦ ?_⟩
    by_cases hk : k₀ ≤ k
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
      have h1 : ‖x (k₀ + n) - xStar‖ ≤ C * r' ^ n :=
        (hbound n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr_le n) hC)
      have h2 : C * r' ^ n = (C / r' ^ k₀) * r' ^ (k₀ + n) := by
        rw [pow_add]
        field_simp [(pow_pos hr'_pos k₀).ne']
      calc ‖x (k₀ + n) - xStar‖ ≤ (C / r' ^ k₀) * r' ^ (k₀ + n) := h2 ▸ h1
        _ ≤ C' * r' ^ (k₀ + n) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr'_pos.le _)
    · have hlt : k < k₀ + 1 := by omega
      have hle_M : f k ≤ M := Finset.le_sup' f (Finset.mem_range.mpr hlt)
      have hle_C' : ‖x k - xStar‖ / r' ^ k ≤ C' := hle_M.trans (le_max_right _ _)
      exact (div_le_iff₀ (pow_pos hr'_pos k)).mp hle_C'

private lemma norm_eq_norm_comp_val_of_zero_compl {V : Type*} [Fintype V] (S : Set V)
    [Fintype S] {u : V → ℝ} (hu : ∀ i ∉ S, u i = 0) :
    ‖u‖ = ‖u ∘ (Subtype.val : S → V)‖ := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (u ∘ (Subtype.val : S → V)))]
    intro i
    by_cases hi : i ∈ S
    · exact norm_le_pi_norm (u ∘ (Subtype.val : S → V)) ⟨i, hi⟩
    · rw [hu i hi, norm_zero]
      exact norm_nonneg _
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg u)]
    intro j
    exact norm_le_pi_norm u j.1

/-- Equivalence of R-linear convergence with the reduced sequence on `S` when `x k` (`k ≥ k₀`)
and `xStar` vanish outside `S`. -/
theorem convergesRLinearly_subtensor_iff {V : Type*} [Fintype V] (S : Set V) [Fintype S]
    {x : ℕ → V → ℝ} {xStar : V → ℝ} {k₀ : ℕ}
    (hx_zero : ∀ k, k₀ ≤ k → ∀ i ∉ S, x k i = 0) (hxStar_zero : ∀ i ∉ S, xStar i = 0) :
    ConvergesRLinearly x xStar ↔
      ConvergesRLinearly (fun n ↦ (x (k₀ + n)) ∘ (Subtype.val : S → V))
        (xStar ∘ (Subtype.val : S → V)) := by
  rw [convergesRLinearly_iff_shift x xStar k₀]
  have hnorm : ∀ n : ℕ, ‖x (k₀ + n) - xStar‖ =
      ‖(x (k₀ + n)) ∘ (Subtype.val : S → V) - xStar ∘ (Subtype.val : S → V)‖ := fun n ↦ by
    refine norm_eq_norm_comp_val_of_zero_compl S fun i hi ↦ ?_
    rw [Pi.sub_apply, hx_zero (k₀ + n) (Nat.le_add_right k₀ n) i hi, hxStar_zero i hi, sub_zero]
  simp only [ConvergesRLinearly, hnorm]

/-- If `|x k i - xStar i| ≤ |y k i - xStar i|` coordinatewise and `y` converges R-linearly to
`xStar`, then `x` also converges R-linearly to `xStar`. -/
theorem convergesRLinearly_of_abs_le {V : Type*} [Fintype V] {x y : ℕ → V → ℝ}
    {xStar : V → ℝ} (hle : ∀ k i, |x k i - xStar i| ≤ |y k i - xStar i|)
    (hy : ConvergesRLinearly y xStar) : ConvergesRLinearly x xStar := by
  obtain ⟨C, hC, r, hr, hbound⟩ := hy
  refine ⟨C, hC, r, hr, fun k ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC (pow_nonneg hr.1 k))]
  intro i
  calc ‖(x k - xStar) i‖ = |x k i - xStar i| := Real.norm_eq_abs _
    _ ≤ |y k i - xStar i| := hle k i
    _ = ‖(y k - xStar) i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖y k - xStar‖ := norm_le_pi_norm (y k - xStar) i
    _ ≤ C * r ^ k := hbound k

end RLinear

/-! ### Section 2: Continuous linear maps for matrices and Ostrowski's theorem -/

section Ostrowski

variable {V : Type*} [Fintype V]

/-- Bundled continuous linear map `(V → ℝ) →L[ℝ] (V → ℝ)` corresponding to `M *ᵥ ·`. -/
noncomputable def matrixMulVecCLM (M : Matrix V V ℝ) : (V → ℝ) →L[ℝ] (V → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    ∑ j : V, (M i j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j

theorem matrixMulVecCLM_def (M : Matrix V V ℝ) :
    matrixMulVecCLM M =
      ContinuousLinearMap.pi fun i ↦
        ∑ j : V, (M i j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j := by
  rfl

@[simp, grind =]
theorem matrixMulVecCLM_apply (M : Matrix V V ℝ) (v : V → ℝ) :
    matrixMulVecCLM M v = M *ᵥ v := by
  ext i
  rw [matrixMulVecCLM_def]
  simp only [ContinuousLinearMap.pi_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct]

/-- **Ostrowski local R-linear convergence theorem**: if `φ(xStar) = xStar`, `φ` has Fréchet
derivative `M *ᵥ ·` at `xStar` with `M ≥ 0` and `Matrix.perronRoot M < 1`, and `x_{k+1} = φ(x_k)`
converges to `xStar`, then `x_k` converges R-linearly to `xStar`. -/
theorem convergesRLinearly_of_hasFDerivAt_perronRoot_lt_one
    {φ : (V → ℝ) → (V → ℝ)} {xStar : V → ℝ} {M : Matrix V V ℝ}
    (hM : M.IsEntrywiseNonneg) (hρ : Matrix.perronRoot M < 1) (hfix : φ xStar = xStar)
    (hf : HasFDerivAt φ (matrixMulVecCLM M) xStar) {x : ℕ → V → ℝ}
    (hstep : ∀ k, x (k + 1) = φ (x k)) (hlim : Tendsto x atTop (𝓝 xStar)) :
    ConvergesRLinearly x xStar := by
  classical
  rcases isEmpty_or_nonempty V with h_empty | _
  · have hx_eq : x = fun _ ↦ xStar := funext fun k ↦ Subsingleton.elim _ _
    rw [hx_eq]
    exact convergesRLinearly_const xStar
  · let γ : ℝ := (Matrix.perronRoot M + 1) / 2
    have hγ_gt : Matrix.perronRoot M < γ := by
      dsimp only [γ]; linarith
    have hγ_lt : γ < 1 := by
      dsimp only [γ]; linarith
    let w : V → ℝ := Matrix.perronWeight M γ
    have hw : ∀ i, 0 < w i := Matrix.perronWeight_pos hM hγ_gt
    let wMax : ℝ := Finset.univ.sup' Finset.univ_nonempty w
    let wMin : ℝ := Finset.univ.inf' Finset.univ_nonempty w
    have hwMax_pos : 0 < wMax := by
      obtain ⟨i₀⟩ := ‹Nonempty V›
      exact lt_of_lt_of_le (hw i₀) (Finset.le_sup' (f := w) (Finset.mem_univ i₀))
    have hwMin_pos : 0 < wMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hw i
    let γ' : ℝ := (γ + 1) / 2
    have hγ'_nonneg : 0 ≤ γ' := by
      have hM_nn : 0 ≤ Matrix.perronRoot M := Matrix.perronRoot_nonneg M
      dsimp only [γ', γ]; linarith
    have hγ'_lt : γ' < 1 := by dsimp only [γ']; linarith
    let ε : ℝ := ((1 - γ) / 2) * wMin / wMax
    have hε_pos : 0 < ε := by
      have h1 : 0 < (1 - γ) / 2 := by linarith
      exact div_pos (mul_pos h1 hwMin_pos) hwMax_pos
    have hlittle := Asymptotics.isLittleO_iff.mp hf.isLittleO hε_pos
    rw [Metric.eventually_nhds_iff] at hlittle
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := hlittle
    have hstep_contr : ∀ y : V → ℝ, ‖y - xStar‖ < δ →
        Matrix.weightedBlockMaxNorm w (φ y - xStar) ≤
          γ' * Matrix.weightedBlockMaxNorm w (y - xStar) := by
      intro y hy_dist
      have hrem := hδ_ball (by simpa [dist_eq_norm] using hy_dist)
      rw [hfix, matrixMulVecCLM_apply] at hrem
      let θ : ℝ := Matrix.weightedBlockMaxNorm w (y - xStar)
      have hθ_nn : 0 ≤ θ := Matrix.weightedBlockMaxNorm_nonneg hw (y - xStar)
      have hy_norm_le : ‖y - xStar‖ ≤ wMax * θ := by
        have h := Matrix.mul_norm_le_weightedBlockMaxNorm hw (y - xStar)
        exact (inv_mul_le_iff₀ hwMax_pos).mp h
      rw [Matrix.weightedBlockMaxNorm_le_iff hw]
      intro i
      have hcoord_err : ‖(φ y - xStar - M *ᵥ (y - xStar)) i‖ ≤ ε * ‖y - xStar‖ :=
        (norm_le_pi_norm _ i).trans hrem
      have hcoord_lin : ‖(M *ᵥ (y - xStar)) i‖ ≤ γ * θ * w i := by
        calc ‖(M *ᵥ (y - xStar)) i‖ = |∑ j, M i j * (y - xStar) j| := Real.norm_eq_abs _
          _ ≤ ∑ j, |M i j * (y - xStar) j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j, M i j * ‖(y - xStar) j‖ := Finset.sum_congr rfl fun j _ ↦ by
              rw [abs_mul, abs_of_nonneg (hM i j), Real.norm_eq_abs]
          _ ≤ ∑ j, M i j * (θ * w j) := Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (Matrix.norm_apply_le_weightedBlockMaxNorm_mul hw _ j)
                (hM i j)
          _ = θ * (M *ᵥ w) i := by
              simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ ≤ θ * (γ * w i) :=
              mul_le_mul_of_nonneg_left (Matrix.mulVec_perronWeight_lt hγ_gt i).le hθ_nn
          _ = γ * θ * w i := by ring
      have hwi_ge : wMin ≤ w i := Finset.inf'_le (f := w) (Finset.mem_univ i)
      have hε_bound : ε * wMax ≤ ((1 - γ) / 2) * w i := by
        have hε_eq : ε * wMax = ((1 - γ) / 2) * wMin := by
          dsimp only [ε]
          exact div_mul_cancel₀ _ hwMax_pos.ne'
        rw [hε_eq]
        exact mul_le_mul_of_nonneg_left hwi_ge (by linarith)
      calc ‖(φ y - xStar) i‖
          = ‖(φ y - xStar - M *ᵥ (y - xStar)) i + (M *ᵥ (y - xStar)) i‖ := by
            congr 1; simp [Pi.sub_apply]
        _ ≤ ‖(φ y - xStar - M *ᵥ (y - xStar)) i‖ + ‖(M *ᵥ (y - xStar)) i‖ := norm_add_le _ _
        _ ≤ ε * ‖y - xStar‖ + γ * θ * w i := add_le_add hcoord_err hcoord_lin
        _ ≤ ε * (wMax * θ) + γ * θ * w i :=
            add_le_add (mul_le_mul_of_nonneg_left hy_norm_le hε_pos.le) le_rfl
        _ = (ε * wMax + γ * w i) * θ := by ring
        _ ≤ (((1 - γ) / 2) * w i + γ * w i) * θ :=
            mul_le_mul_of_nonneg_right (add_le_add hε_bound le_rfl) hθ_nn
        _ = γ' * θ * w i := by dsimp only [γ']; ring
    rw [tendsto_iff_norm_sub_tendsto_zero] at hlim
    obtain ⟨K, hK⟩ := (hlim.eventually (gt_mem_nhds hδ_pos)).exists_forall_of_atTop
    have hshift : ConvergesRLinearly (fun n ↦ x (K + n)) xStar := by
      let C₀ : ℝ := wMax * Matrix.weightedBlockMaxNorm w (x K - xStar)
      have hC₀_nn : 0 ≤ C₀ :=
        mul_nonneg hwMax_pos.le (Matrix.weightedBlockMaxNorm_nonneg hw (x K - xStar))
      refine ⟨C₀, hC₀_nn, γ', ⟨hγ'_nonneg, hγ'_lt⟩, fun n ↦ ?_⟩
      have hdecay : Matrix.weightedBlockMaxNorm w (x (K + n) - xStar) ≤
          γ' ^ n * Matrix.weightedBlockMaxNorm w (x K - xStar) := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [← Nat.add_assoc, hstep (K + n), pow_succ']
          calc Matrix.weightedBlockMaxNorm w (φ (x (K + n)) - xStar)
              ≤ γ' * Matrix.weightedBlockMaxNorm w (x (K + n) - xStar) :=
                hstep_contr (x (K + n)) (hK (K + n) (Nat.le_add_right K n))
            _ ≤ γ' * (γ' ^ n * Matrix.weightedBlockMaxNorm w (x K - xStar)) :=
                mul_le_mul_of_nonneg_left ih hγ'_nonneg
            _ = γ' * γ' ^ n * Matrix.weightedBlockMaxNorm w (x K - xStar) := by ring
      have hnorm_le : ‖x (K + n) - xStar‖ ≤
          wMax * Matrix.weightedBlockMaxNorm w (x (K + n) - xStar) := by
        have h := Matrix.mul_norm_le_weightedBlockMaxNorm hw (x (K + n) - xStar)
        exact (inv_mul_le_iff₀ hwMax_pos).mp h
      calc ‖x (K + n) - xStar‖
          ≤ wMax * Matrix.weightedBlockMaxNorm w (x (K + n) - xStar) := hnorm_le
        _ ≤ wMax * (γ' ^ n * Matrix.weightedBlockMaxNorm w (x K - xStar)) :=
            mul_le_mul_of_nonneg_left hdecay hwMax_pos.le
        _ = C₀ * γ' ^ n := by dsimp only [C₀]; ring
    exact (convergesRLinearly_iff_shift x xStar K).mpr hshift

end Ostrowski

/-! ### Section 3: Exact derivative matrix of `splitStep` and spectral criteria (a)–(d) -/

section SplittingJacobian

variable {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Jacobian matrix `φ'(x) = diag(x^{[-(m-2)]}) P⁻¹ (semiSymmetrize ℒ) x^{m-2}` of `splitStep`
(`main.tex` equation (9), line 526). -/
noncomputable def splitDerivMatrix (m : ℕ) (A : Hypermatrix m V ℝ) (P Q : Matrix V V ℝ)
    (x : V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun i ↦ (x i ^ (m - 2))⁻¹) *
    (P⁻¹ * contractMatrix (semiSymmetrize (splitTensor m A Q)) x)

theorem splitDerivMatrix_def (m : ℕ) (A : Hypermatrix m V ℝ) (P Q : Matrix V V ℝ)
    (x : V → ℝ) :
    splitDerivMatrix m A P Q x =
      Matrix.diagonal (fun i ↦ (x i ^ (m - 2))⁻¹) *
        (P⁻¹ * contractMatrix (semiSymmetrize (splitTensor m A Q)) x) := by
  rfl

@[simp, grind =]
theorem splitDerivMatrix_apply (m : ℕ) (A : Hypermatrix m V ℝ) (P Q : Matrix V V ℝ)
    (x : V → ℝ) (i j : V) :
    splitDerivMatrix m A P Q x i j =
      (x i ^ (m - 2))⁻¹ * (P⁻¹ * contractMatrix (semiSymmetrize (splitTensor m A Q)) x) i j := by
  rw [splitDerivMatrix_def, Matrix.diagonal_mul]

theorem splitDerivMatrix_nonneg (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsZTensor)
    {P Q : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q) {x : V → ℝ}
    (hx : x ∈ nonnegOrthant V) : (splitDerivMatrix m A P Q x).IsEntrywiseNonneg := by
  obtain ⟨_, hP, hQ⟩ := (isLevelTwoSplitting_iff A P Q).mp hPQ
  have hL : (splitTensor m A Q).IsNonneg := splitTensor_nonneg hm hA hQ
  have hS : (semiSymmetrize (splitTensor m A Q)).IsNonneg := semiSymmetrize_nonneg hL
  have hCM : (contractMatrix (semiSymmetrize (splitTensor m A Q)) x).IsEntrywiseNonneg :=
    contractMatrix_nonneg hS hx
  have hPM : (P⁻¹ * contractMatrix (semiSymmetrize (splitTensor m A Q)) x).IsEntrywiseNonneg :=
    fun i j ↦ Finset.sum_nonneg fun r _ ↦ mul_nonneg (hP.inv_apply_nonneg i r) (hCM r j)
  intro i j
  rw [splitDerivMatrix_apply]
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (hx i) _)) (hPM i j)

/-- Exact Fréchet differentiability of `splitStep m A P Q b` at any positive solution
`xStar ∈ posOrthant V` of `contract A xStar = b` (`main.tex` equation (9), line 526). -/
theorem hasFDerivAt_splitStep (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} {P Q : Matrix V V ℝ}
    (hP : P.IsNonsingularMMatrix) (hPQ : A.majorizationMatrix = P - Q) {b xStar : V → ℝ}
    (hxStar : xStar ∈ posOrthant V) (hsol : contract A xStar = b) :
    HasFDerivAt (splitStep m A P Q b)
      (matrixMulVecCLM (splitDerivMatrix m A P Q xStar)) xStar := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  let L : Hypermatrix (k + 2) V ℝ := splitTensor (k + 2) A Q
  let g : (V → ℝ) → (V → ℝ) := fun x ↦ P⁻¹ *ᵥ (contract L x + b)
  let dg : (V → ℝ) →L[ℝ] (V → ℝ) := (matrixMulVecCLM P⁻¹).comp (contractFDeriv L xStar)
  have hg : HasFDerivAt g dg xStar := by
    dsimp only [dg]
    convert (matrixMulVecCLM P⁻¹).hasFDerivAt.comp xStar
      ((hasFDerivAt_contract hm L xStar).add_const b) using 1
    ext x i
    simp [g]
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hg_val : ∀ i, g xStar i = xStar i ^ (k + 1) := fun i ↦ by
    have hsum : contract L xStar + b = P *ᵥ powVec (k + 1) xStar := by
      have hadd := contract_add_splitTensor hm hPQ xStar
      rw [hsol, add_comm] at hadd
      exact hadd
    have hg_vec : g xStar = powVec (k + 1) xStar := by
      dsimp only [g]
      rw [hsum, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hdet, Matrix.one_mulVec]
    simpa [powVec_apply] using congrFun hg_vec i
  have hgi_pos : ∀ i, 0 < g xStar i := fun i ↦ by
    rw [hg_val i]
    exact pow_pos (hxStar i) _
  let p : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
  have hp_mul : p * ((k + 1 : ℕ) : ℝ) = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
  have hpow_simp : ∀ i, (g xStar i) ^ (p - 1) = (xStar i ^ k)⁻¹ := fun i ↦ by
    rw [hg_val i, ← Real.rpow_natCast (xStar i) (k + 1), ← Real.rpow_mul (hxStar i).le]
    have hexp : ((k + 1 : ℕ) : ℝ) * (p - 1) = -((k : ℕ) : ℝ) := by
      dsimp only [p]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      push_cast
      field_simp [hk1]
      ring
    rw [hexp, Real.rpow_neg (hxStar i).le, Real.rpow_natCast]
  refine hasFDerivAt_pi'.mpr fun i ↦ ?_
  have hproj : HasFDerivAt (fun x : V → ℝ ↦ g x i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).comp dg) xStar :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).hasFDerivAt.comp xStar hg
  have hpow1d : HasDerivAt (fun y : ℝ ↦ y ^ p) (p * (g xStar i) ^ (p - 1)) (g xStar i) :=
    Real.hasDerivAt_rpow_const (Or.inl (hgi_pos i).ne')
  have hrpow := HasDerivAt.comp_hasFDerivAt xStar hpow1d hproj
  have heq_fun : (fun x : V → ℝ ↦ splitStep (k + 2) A P Q b x i) =
      ((fun y : ℝ ↦ y ^ p) ∘ fun x : V → ℝ ↦ g x i) := by
    funext x
    simp only [Function.comp_apply, splitStep_apply, g, L, p, show k + 2 - 1 = k + 1 from rfl]
  rw [heq_fun]
  refine hrpow.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, matrixMulVecCLM_apply]
  have hdg : dg v i =
      ((k + 1 : ℕ) : ℝ) * ((P⁻¹ * contractMatrix (semiSymmetrize L) xStar) *ᵥ v) i := by
    simp only [dg, ContinuousLinearMap.comp_apply, matrixMulVecCLM_apply, contractFDeriv_apply,
      show k + 2 - 1 = k + 1 from rfl, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_mulVec]
  rw [hdg, hpow_simp i]
  calc p * (xStar i ^ k)⁻¹ * (((k + 1 : ℕ) : ℝ) *
        ((P⁻¹ * contractMatrix (semiSymmetrize L) xStar) *ᵥ v) i)
      = (p * ((k + 1 : ℕ) : ℝ)) * ((xStar i ^ k)⁻¹ *
          ((P⁻¹ * contractMatrix (semiSymmetrize L) xStar) *ᵥ v) i) := by ring
    _ = (xStar i ^ k)⁻¹ * ((P⁻¹ * contractMatrix (semiSymmetrize L) xStar) *ᵥ v) i := by
        rw [hp_mul, one_mul]
    _ = (Matrix.diagonal (fun j ↦ (xStar j ^ k)⁻¹) *ᵥ
          ((P⁻¹ * contractMatrix (semiSymmetrize L) xStar) *ᵥ v)) i := by
        rw [Matrix.mulVec_diagonal]
    _ = (splitDerivMatrix (k + 2) A P Q xStar *ᵥ v) i := by
        rw [Matrix.mulVec_mulVec, splitDerivMatrix_def, show k + 2 - 2 = k from rfl]

/-- Exact action `φ'(xStar) xStar = xStar - diag(xStar^{[-(m-2)]}) P⁻¹ b` at any positive
solution `xStar ∈ posOrthant V` of `contract A xStar = b` (`main.tex` lines 530–536). -/
theorem splitDerivMatrix_mulVec_self (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} {P Q : Matrix V V ℝ}
    (hP : P.IsNonsingularMMatrix) (hPQ : A.majorizationMatrix = P - Q) {b xStar : V → ℝ}
    (hxStar : xStar ∈ posOrthant V) (hsol : contract A xStar = b) :
    splitDerivMatrix m A P Q xStar *ᵥ xStar =
      xStar - Matrix.diagonal (fun i ↦ (xStar i ^ (m - 2))⁻¹) *ᵥ (P⁻¹ *ᵥ b) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  let L : Hypermatrix (k + 2) V ℝ := splitTensor (k + 2) A Q
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hLcon : contract L xStar = P *ᵥ powVec (k + 1) xStar - b := by
    have hadd := contract_add_splitTensor hm hPQ xStar
    rw [hsol, show k + 2 - 1 = k + 1 from rfl] at hadd
    exact eq_sub_of_add_eq' hadd
  have hPM : (P⁻¹ * contractMatrix (semiSymmetrize L) xStar) *ᵥ xStar =
      powVec (k + 1) xStar - P⁻¹ *ᵥ b := by
    rw [← Matrix.mulVec_mulVec, contractMatrix_mulVec hm, contract_semiSymmetrize, hLcon,
      Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hdet, Matrix.one_mulVec]
  rw [splitDerivMatrix_def, show k + 2 - 2 = k from rfl, ← Matrix.mulVec_mulVec,
    hPM, Matrix.mulVec_sub]
  congr 1
  ext i
  rw [Matrix.mulVec_diagonal, powVec_apply, pow_succ, ← mul_assoc,
    inv_mul_cancel₀ (pow_pos (hxStar i) k).ne', one_mul]

/-- Spectral criterion (a) (`main.tex` line 538): if `P⁻¹ *ᵥ b > 0`, then
`perronRoot (splitDerivMatrix m A P Q xStar) < 1`. -/
theorem perronRoot_splitDerivMatrix_lt_one_of_pos_inv_mulVec (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsZTensor) {P Q : Matrix V V ℝ}
    (hPQ : IsLevelTwoSplitting A P Q) {b xStar : V → ℝ} (hxStar : xStar ∈ posOrthant V)
    (hsol : contract A xStar = b) (hPb : ∀ i, 0 < (P⁻¹ *ᵥ b) i) :
    Matrix.perronRoot (splitDerivMatrix m A P Q xStar) < 1 := by
  obtain ⟨hPQ_eq, hP, _⟩ := (isLevelTwoSplitting_iff A P Q).mp hPQ
  have hM_nn := splitDerivMatrix_nonneg hm hA hPQ (posOrthant_subset_nonnegOrthant V hxStar)
  have hmul := splitDerivMatrix_mulVec_self hm hP hPQ_eq hxStar hsol
  refine Matrix.perronRoot_lt_one_of_exists_pos_mulVec_lt hM_nn hxStar fun i ↦ ?_
  rw [congrFun hmul i, Pi.sub_apply, Matrix.mulVec_diagonal]
  have hsub_pos : 0 < (xStar i ^ (m - 2))⁻¹ * (P⁻¹ *ᵥ b) i :=
    mul_pos (inv_pos.mpr (pow_pos (hxStar i) _)) (hPb i)
  linarith

omit [Fintype V] [DecidableEq V] in
private lemma isIrreducible_of_pos_iff [Finite V] {M₁ M₂ : Matrix V V ℝ}
    (hM₁ : M₁.IsEntrywiseNonneg) (hM₂ : M₂.IsEntrywiseNonneg)
    (hpos : ∀ i j, 0 < M₁ i j ↔ 0 < M₂ i j) :
    M₁.IsIrreducible ↔ M₂.IsIrreducible := by
  classical
  have := Fintype.ofFinite V
  have hpow : ∀ (k : ℕ) (i j : V), 0 < (M₁ ^ k) i j ↔ 0 < (M₂ ^ k) i j := fun k ↦ by
    induction k with
    | zero =>
      intro i j
      by_cases hij : i = j <;> simp [hij]
    | succ k ih =>
      intro i j
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      have h1 : ∀ r ∈ (Finset.univ : Finset V), 0 ≤ (M₁ ^ k) i r * M₁ r j := fun r _ ↦
        mul_nonneg (Matrix.pow_apply_nonneg hM₁ k i r) (hM₁ r j)
      have h2 : ∀ r ∈ (Finset.univ : Finset V), 0 ≤ (M₂ ^ k) i r * M₂ r j := fun r _ ↦
        mul_nonneg (Matrix.pow_apply_nonneg hM₂ k i r) (hM₂ r j)
      rw [Finset.sum_pos_iff_of_nonneg h1, Finset.sum_pos_iff_of_nonneg h2]
      simp only [Finset.mem_univ, true_and]
      refine exists_congr fun r ↦ ?_
      have ha₁ := Matrix.pow_apply_nonneg hM₁ k i r
      have ha₂ := Matrix.pow_apply_nonneg hM₂ k i r
      constructor
      · intro h
        exact mul_pos ((ih i r).mp (pos_of_mul_pos_left h (hM₁ r j)))
          ((hpos r j).mp (pos_of_mul_pos_right h ha₁))
      · intro h
        exact mul_pos ((ih i r).mpr (pos_of_mul_pos_left h (hM₂ r j)))
          ((hpos r j).mpr (pos_of_mul_pos_right h ha₂))
  rw [Matrix.isIrreducible_iff_exists_pow_pos hM₁, Matrix.isIrreducible_iff_exists_pow_pos hM₂]
  simp only [hpow]

/-- Irreducibility equivalence (`main.tex` line 544): `splitDerivMatrix m A P Q xStar` is
irreducible iff `P⁻¹ * contractMatrix (semiSymmetrize (splitTensor m A Q)) 1` is irreducible. -/
theorem isIrreducible_splitDerivMatrix_iff (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsZTensor) {P Q : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q)
    {xStar : V → ℝ} (hxStar : xStar ∈ posOrthant V) :
    (splitDerivMatrix m A P Q xStar).IsIrreducible ↔
      (P⁻¹ * contractMatrix (semiSymmetrize (splitTensor m A Q)) 1).IsIrreducible := by
  obtain ⟨_, hP, hQ⟩ := (isLevelTwoSplitting_iff A P Q).mp hPQ
  let S := semiSymmetrize (splitTensor m A Q)
  have hS : S.IsNonneg := semiSymmetrize_nonneg (splitTensor_nonneg hm hA hQ)
  have hM₁ : (splitDerivMatrix m A P Q xStar).IsEntrywiseNonneg :=
    splitDerivMatrix_nonneg hm hA hPQ (posOrthant_subset_nonnegOrthant V hxStar)
  have hM₂ : (P⁻¹ * contractMatrix S 1).IsEntrywiseNonneg := fun i j ↦
    Finset.sum_nonneg fun r _ ↦
      mul_nonneg (hP.isEntrywiseNonneg_inv i r) (contractMatrix_nonneg hS (fun _ ↦ zero_le_one) r j)
  refine isIrreducible_of_pos_iff hM₁ hM₂ fun i j ↦ ?_
  rw [splitDerivMatrix_apply, mul_pos_iff_of_pos_left (inv_pos.mpr (pow_pos (hxStar i) _))]
  simp only [Matrix.mul_apply]
  have ht₁ : ∀ r ∈ (Finset.univ : Finset V),
      0 ≤ P⁻¹ i r * contractMatrix S xStar r j := fun r _ ↦
    mul_nonneg (hP.isEntrywiseNonneg_inv i r)
      (contractMatrix_nonneg hS (posOrthant_subset_nonnegOrthant V hxStar) r j)
  have ht₂ : ∀ r ∈ (Finset.univ : Finset V),
      0 ≤ P⁻¹ i r * contractMatrix S 1 r j := fun r _ ↦
    mul_nonneg (hP.isEntrywiseNonneg_inv i r) (contractMatrix_nonneg hS (fun _ ↦ zero_le_one) r j)
  rw [Finset.sum_pos_iff_of_nonneg ht₁, Finset.sum_pos_iff_of_nonneg ht₂]
  simp only [Finset.mem_univ, true_and]
  refine exists_congr fun r ↦ ?_
  have hpos_iff : 0 < contractMatrix S xStar r j ↔ 0 < contractMatrix S 1 r j :=
    (contractMatrix_pos_iff_bensonMatrix_pos hm hS hxStar r j).trans
      (contractMatrix_pos_iff_bensonMatrix_pos hm hS (fun _ ↦ zero_lt_one) r j).symm
  have hP_nn := hP.isEntrywiseNonneg_inv i r
  have hC1_nn := contractMatrix_nonneg hS (posOrthant_subset_nonnegOrthant V hxStar) r j
  have hC2_nn := contractMatrix_nonneg hS (fun _ ↦ zero_le_one) r j
  constructor
  · intro h
    exact mul_pos (pos_of_mul_pos_left h hC1_nn) (hpos_iff.mp (pos_of_mul_pos_right h hP_nn))
  · intro h
    exact mul_pos (pos_of_mul_pos_left h hC2_nn) (hpos_iff.mpr (pos_of_mul_pos_right h hP_nn))

/-- Spectral criterion (b) (`main.tex` lines 542–545): if `b ∈ nonnegOrthant V`, `b ≠ 0`, and
`P⁻¹ * contractMatrix (semiSymmetrize (splitTensor m A Q)) 1` is irreducible, then
`perronRoot (splitDerivMatrix m A P Q xStar) < 1`. -/
theorem perronRoot_splitDerivMatrix_lt_one_of_isIrreducible (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsZTensor) {P Q : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q)
    {b xStar : V → ℝ} (hb : b ∈ nonnegOrthant V) (hb0 : b ≠ 0) (hxStar : xStar ∈ posOrthant V)
    (hsol : contract A xStar = b)
    (hirr : (P⁻¹ * contractMatrix (semiSymmetrize (splitTensor m A Q)) 1).IsIrreducible) :
    Matrix.perronRoot (splitDerivMatrix m A P Q xStar) < 1 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hb0
  have _ : Nonempty V := ⟨i₀⟩
  obtain ⟨hPQ_eq, hP, _⟩ := (isLevelTwoSplitting_iff A P Q).mp hPQ
  let M := splitDerivMatrix m A P Q xStar
  have hM_irr : M.IsIrreducible := (isIrreducible_splitDerivMatrix_iff hm hA hPQ hxStar).mpr hirr
  obtain ⟨r, hr_pos, u, hu_pos, hu_eig⟩ := hM_irr.transpose.exists_mulVec_eq_smul
  have hρ_eq : Matrix.perronRoot M = r := by
    rw [← Matrix.perronRoot_transpose]
    exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hM_irr.transpose hr_pos.le hu_pos hu_eig
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hPb_nn : ∀ i, 0 ≤ (P⁻¹ *ᵥ b) i := fun i ↦ hP.isEntrywiseNonneg_inv.mulVec_nonneg hb i
  have hPb_ne0 : P⁻¹ *ᵥ b ≠ 0 := by
    intro h0
    apply hb0
    calc b = (1 : Matrix V V ℝ) *ᵥ b := (Matrix.one_mulVec b).symm
      _ = (P * P⁻¹) *ᵥ b := by rw [Matrix.mul_nonsing_inv P hdet]
      _ = P *ᵥ (P⁻¹ *ᵥ b) := (Matrix.mulVec_mulVec b P P⁻¹).symm
      _ = P *ᵥ 0 := by rw [h0]
      _ = 0 := Matrix.mulVec_zero P
  obtain ⟨i₁, hi₁_ne⟩ := Function.ne_iff.mp hPb_ne0
  have hi₁_pos : 0 < (P⁻¹ *ᵥ b) i₁ := lt_of_le_of_ne (hPb_nn i₁) (Ne.symm hi₁_ne)
  have hmul := splitDerivMatrix_mulVec_self hm hP hPQ_eq hxStar hsol
  have hle_x : ∀ i, (M *ᵥ xStar) i ≤ xStar i := fun i ↦ by
    rw [congrFun hmul i, Pi.sub_apply, Matrix.mulVec_diagonal]
    have hnn : 0 ≤ (xStar i ^ (m - 2))⁻¹ * (P⁻¹ *ᵥ b) i :=
      mul_nonneg (inv_nonneg.mpr (pow_nonneg (hxStar i).le (m - 2))) (hPb_nn i)
    linarith
  have hlt_x : (M *ᵥ xStar) i₁ < xStar i₁ := by
    rw [congrFun hmul i₁, Pi.sub_apply, Matrix.mulVec_diagonal]
    have hpos : 0 < (xStar i₁ ^ (m - 2))⁻¹ * (P⁻¹ *ᵥ b) i₁ :=
      mul_pos (inv_pos.mpr (pow_pos (hxStar i₁) (m - 2))) hi₁_pos
    linarith
  have hdot_lt : u ⬝ᵥ (M *ᵥ xStar) < u ⬝ᵥ xStar :=
    Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hle_x i) (hu_pos i).le)
      ⟨i₁, Finset.mem_univ i₁, mul_lt_mul_of_pos_left hlt_x (hu_pos i₁)⟩
  have hdot_eq : u ⬝ᵥ (M *ᵥ xStar) = r * (u ⬝ᵥ xStar) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hu_eig, smul_dotProduct,
      smul_eq_mul]
  have hux_pos : 0 < u ⬝ᵥ xStar :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hu_pos i) (hxStar i)) Finset.univ_nonempty
  have hr_lt : r < 1 := by
    nlinarith
  rwa [hρ_eq]

/-- Spectral criterion (c) (`main.tex` lines 547–551): for the Jacobi splitting
`P = diagMatrix A`, `Q = diagMatrix A - A.majorizationMatrix`, if
`B = diagonalTensor m (diag A) - A` has `contractMatrix (semiSymmetrize B) 1` strictly lower
or upper triangular, then `perronRoot (splitDerivMatrix m A P Q xStar) = 0`. -/
theorem perronRoot_splitDerivMatrix_eq_zero_of_isStrictlyTriangular [LinearOrder V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsZTensor) (hdiag : ∀ i, 0 < A fun _ ↦ i)
    {xStar : V → ℝ} (hxStar : xStar ∈ posOrthant V)
    (htri :
      let B := diagonalTensor m (fun i ↦ A fun _ ↦ i) - A
      let L := contractMatrix (semiSymmetrize B) 1
      (L.IsLowerTriangular ∧ ∀ i, L i i = 0) ∨ (L.IsUpperTriangular ∧ ∀ i, L i i = 0)) :
    Matrix.perronRoot
      (splitDerivMatrix m A (diagMatrix A) (diagMatrix A - A.majorizationMatrix) xStar) = 0 := by
  rcases isEmpty_or_nonempty V with h_empty | h_ne
  · exact Matrix.perronRoot_eq_zero_of_isEmpty _
  · let D := diagMatrix A
    let Q := D - A.majorizationMatrix
    have hPQ : IsLevelTwoSplitting A D Q := by
      dsimp only [D, Q]
      rw [diagMatrix_def]
      exact isLevelTwoSplitting_diagonal hm hA hdiag (fun _ ↦ le_rfl)
    obtain ⟨_, _, hQ_nn⟩ := (isLevelTwoSplitting_iff A D Q).mp hPQ
    let M := splitDerivMatrix m A D Q xStar
    have hM_nn := splitDerivMatrix_nonneg hm hA hPQ (posOrthant_subset_nonnegOrthant V hxStar)
    let B := diagonalTensor m (fun i ↦ A fun _ ↦ i) - A
    have hB_eq : splitTensor m A Q = B := by
      dsimp only [D, Q, B]
      exact splitTensor_diag_eq_sub hm A
    have hB_nn : B.IsNonneg := by
      rw [← hB_eq]
      exact splitTensor_nonneg hm hA hQ_nn
    have hS_nn : (semiSymmetrize B).IsNonneg := semiSymmetrize_nonneg hB_nn
    have hM_zero_iff : ∀ i j, M i j = 0 ↔ contractMatrix (semiSymmetrize B) 1 i j = 0 := by
      intro i j
      have hc1 : 0 ≤ contractMatrix (semiSymmetrize B) xStar i j :=
        contractMatrix_nonneg hS_nn (posOrthant_subset_nonnegOrthant V hxStar) i j
      have hc2 : 0 ≤ contractMatrix (semiSymmetrize B) 1 i j :=
        contractMatrix_nonneg hS_nn (fun _ ↦ zero_le_one) i j
      have hpos_iff : 0 < contractMatrix (semiSymmetrize B) xStar i j ↔
          0 < contractMatrix (semiSymmetrize B) 1 i j :=
        (contractMatrix_pos_iff_bensonMatrix_pos hm hS_nn hxStar i j).trans
          (contractMatrix_pos_iff_bensonMatrix_pos hm hS_nn (fun _ ↦ zero_lt_one) i j).symm
      have hM_entry : M i j = (xStar i ^ (m - 2))⁻¹ *
          ((A fun _ ↦ i)⁻¹ * contractMatrix (semiSymmetrize B) xStar i j) := by
        dsimp only [M]
        rw [splitDerivMatrix_apply, hB_eq]
        have hcol : (D⁻¹ * contractMatrix (semiSymmetrize B) xStar) i j =
            (A fun _ ↦ i)⁻¹ * contractMatrix (semiSymmetrize B) xStar i j := by
          have hmv := diagonal_inv_mulVec (fun s ↦ (hdiag s).ne')
            (fun r ↦ contractMatrix (semiSymmetrize B) xStar r j) i
          rw [← diagMatrix_def] at hmv
          change (D⁻¹ *ᵥ fun r ↦ contractMatrix (semiSymmetrize B) xStar r j) i = _ at hmv
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, div_eq_inv_mul, mul_comm] using hmv
        rw [hcol]
      rw [hM_entry, mul_eq_zero, mul_eq_zero]
      have hx_ne : (xStar i ^ (m - 2))⁻¹ ≠ 0 := (inv_pos.mpr (pow_pos (hxStar i) _)).ne'
      have hd_ne : (A fun _ ↦ i)⁻¹ ≠ 0 := (inv_pos.mpr (hdiag i)).ne'
      simp only [hx_ne, false_or, hd_ne]
      constructor
      · intro h0
        by_contra hne
        exact (hpos_iff.mpr (lt_of_le_of_ne hc2 (Ne.symm hne))).ne' h0
      · intro h0
        by_contra hne
        exact (hpos_iff.mp (lt_of_le_of_ne hc1 (Ne.symm hne))).ne' h0
    rcases htri with ⟨hLT, hdiag0⟩ | ⟨hUT, hdiag0⟩
    · have hM_LT : M.IsLowerTriangular := fun i j hij ↦ (hM_zero_iff i j).mpr (hLT hij)
      rw [Matrix.perronRoot_of_isLowerTriangular hM_nn hM_LT]
      refine le_antisymm (Finset.sup'_le _ _ fun r _ ↦ ((hM_zero_iff r r).mpr (hdiag0 r)).le) ?_
      have h0 : M (Classical.arbitrary V) (Classical.arbitrary V) = 0 :=
        (hM_zero_iff _ _).mpr (hdiag0 _)
      calc (0 : ℝ) = M (Classical.arbitrary V) (Classical.arbitrary V) := h0.symm
        _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ M i i) :=
            Finset.le_sup' (fun i ↦ M i i) (Finset.mem_univ (Classical.arbitrary V))
    · have hM_UT : M.IsUpperTriangular := fun i j hij ↦ (hM_zero_iff i j).mpr (hUT hij)
      rw [Matrix.perronRoot_of_isUpperTriangular hM_nn hM_UT]
      refine le_antisymm (Finset.sup'_le _ _ fun r _ ↦ ((hM_zero_iff r r).mpr (hdiag0 r)).le) ?_
      have h0 : M (Classical.arbitrary V) (Classical.arbitrary V) = 0 :=
        (hM_zero_iff _ _).mpr (hdiag0 _)
      calc (0 : ℝ) = M (Classical.arbitrary V) (Classical.arbitrary V) := h0.symm
        _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ M i i) :=
            Finset.le_sup' (fun i ↦ M i i) (Finset.mem_univ (Classical.arbitrary V))

/-- Spectral criterion (d) (`main.tex` lines 553–569): assuming `P` is diagonal, `b ≥ 0`, `b ≠ 0`,
and for every `i` with `b i = 0` there is a nonzero entry `A idx ≠ 0` with `idx 0 = i` and some
tail coordinate `idx l` satisfying `b (idx l) ≠ 0`, we have
`perronRoot (splitDerivMatrix m A P Q xStar) < 1`. -/
theorem perronRoot_splitDerivMatrix_lt_one_of_nonzero_off_I0 (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsZTensor) {P Q : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q)
    (hP_diag : ∀ i j, i ≠ j → P i j = 0) {b xStar : V → ℝ} (hb : b ∈ nonnegOrthant V)
    (hb0 : b ≠ 0) (hxStar : xStar ∈ posOrthant V) (hsol : contract A xStar = b)
    (hd : ∀ i : V, b i = 0 → ∃ idx : Fin m → V, idx ⟨0, by omega⟩ = i ∧
      (∃ l : Fin m, l ≠ ⟨0, by omega⟩ ∧ b (idx l) ≠ 0) ∧ A idx ≠ 0) :
    Matrix.perronRoot (splitDerivMatrix m A P Q xStar) < 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨hPQ_eq, hP, hQ⟩ := (isLevelTwoSplitting_iff A P Q).mp hPQ
  let M := splitDerivMatrix (k + 2) A P Q xStar
  have hM_nn := splitDerivMatrix_nonneg hm hA hPQ (posOrthant_subset_nonnegOrthant V hxStar)
  have hmul := splitDerivMatrix_mulVec_self hm hP hPQ_eq hxStar hsol
  have hPdiag_pos : ∀ i, 0 < P i i := hP.isPMatrix.diag_pos
  have hP_eq_diag : P = Matrix.diagonal fun i ↦ P i i := Matrix.ext fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, hP_diag i j hij]
  have hPinv_mul : ∀ v i, (P⁻¹ *ᵥ v) i = v i / P i i := fun v i ↦ by
    have h := diagonal_inv_mulVec (fun j ↦ (hPdiag_pos j).ne') v i
    simpa [← hP_eq_diag] using h
  have hPinv_mat : ∀ (N : Matrix V V ℝ) i j, (P⁻¹ * N) i j = (P i i)⁻¹ * N i j := fun N i j ↦ by
    have h := hPinv_mul (fun r ↦ N r j) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, div_eq_inv_mul] using h
  let supp : Finset V := Finset.univ.filter fun i : V ↦ b i ≠ 0
  have hsupp_ne : supp.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hb0
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  let g : V → ℝ := fun i ↦ (xStar i ^ k)⁻¹ * (P⁻¹ *ᵥ b) i
  have hg_pos : ∀ i ∈ supp, 0 < g i := fun i hi ↦ by
    have hbi_pos : 0 < b i := lt_of_le_of_ne (hb i) (Ne.symm (Finset.mem_filter.mp hi).2)
    have hPbi_pos : 0 < (P⁻¹ *ᵥ b) i := by
      rw [hPinv_mul]
      exact div_pos hbi_pos (hPdiag_pos i)
    exact mul_pos (inv_pos.mpr (pow_pos (hxStar i) k)) hPbi_pos
  have hg_le_x : ∀ i, g i ≤ xStar i := fun i ↦ by
    have hnn : 0 ≤ (M *ᵥ xStar) i :=
      hM_nn.mulVec_nonneg (posOrthant_subset_nonnegOrthant V hxStar) i
    have hrow := congrFun hmul i
    rw [Pi.sub_apply, Matrix.mulVec_diagonal, show k + 2 - 2 = k from rfl] at hrow
    change (M *ᵥ xStar) i = xStar i - g i at hrow
    linarith
  let δ : ℝ := supp.inf' hsupp_ne g
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hsupp_ne).mpr hg_pos
  let eps : ℝ := δ / 2
  have heps_pos : 0 < eps := half_pos hδ_pos
  have heps_lt_g : ∀ i, b i ≠ 0 → eps < g i := fun i hi ↦ by
    have hle : δ ≤ g i := Finset.inf'_le g (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    dsimp only [eps]
    linarith
  let xHat : V → ℝ := fun i ↦ if b i = 0 then xStar i else xStar i - eps
  have hxHat_pos : ∀ i, 0 < xHat i := fun i ↦ by
    dsimp only [xHat]
    split_ifs with hbi
    · exact hxStar i
    · have := (heps_lt_g i hbi).trans_le (hg_le_x i)
      linarith
  have hxHat_le : ∀ i, xHat i ≤ xStar i := fun i ↦ by
    dsimp only [xHat]
    split_ifs <;> linarith
  refine Matrix.perronRoot_lt_one_of_exists_pos_mulVec_lt hM_nn hxHat_pos fun i ↦ ?_
  by_cases hbi : b i = 0
  · obtain ⟨idx, h0, ⟨l, hl0, hbl⟩, hAidx⟩ := hd i hbi
    have hxj : (idx l) ≠ i := fun heq ↦ hbl (heq ▸ hbi)
    have hidx_off : idx ⟨0, by omega⟩ ≠ idx l := by rw [h0]; exact hxj.symm
    have hA_neg : A idx < 0 := lt_of_le_of_ne (hA.offDiag_nonpos hidx_off) hAidx
    let L := splitTensor (k + 2) A Q
    have hL_nn : L.IsNonneg := splitTensor_nonneg hm hA hQ
    have hL_pos : 0 < L idx := by
      have hm0 : 0 < k + 2 := by omega
      have hm1 : 1 < k + 2 := by omega
      rw [show L idx = ofMajorizationMatrix (k + 2) Q idx +
          (levelOneDiag (k + 2) A idx - A idx) from by
            simp only [L, splitTensor_apply, levelOneOff_apply],
        levelOneDiag_apply, ofMajorizationMatrix_apply, ofMajorizationMatrix_apply]
      simp only [hm0, ↓reduceDIte, hm1]
      split_ifs with htail
      · have h01 : idx ⟨0, hm0⟩ ≠ idx ⟨1, hm1⟩ := by
          have h1 : idx ⟨1, hm1⟩ = idx l := by
            by_cases hl1 : (l : ℕ) = 1
            · exact congrArg idx (Fin.ext hl1.symm)
            · have hl0' : (l : ℕ) ≠ 0 := fun h ↦ hl0 (Fin.ext h)
              exact htail ⟨1, hm1⟩ l Nat.one_ne_zero hl0'
          rw [h1]
          exact hidx_off
        have hQ_eq : Q (idx ⟨0, hm0⟩) (idx ⟨1, hm1⟩) = -A.majorizationMatrix (idx ⟨0, hm0⟩)
            (idx ⟨1, hm1⟩) := by
          have hsub := congr_fun₂ hPQ_eq (idx ⟨0, hm0⟩) (idx ⟨1, hm1⟩)
          rw [Matrix.sub_apply, hP_diag _ _ h01, zero_sub] at hsub
          linarith
        have hidx_eq : idx = majorizationIdx (k + 2) (idx ⟨0, hm0⟩) (idx ⟨1, hm1⟩) := by
          ext s
          rw [majorizationIdx_apply]
          split_ifs with hs0
          · exact congrArg idx (Fin.ext hs0)
          · exact htail s ⟨1, hm1⟩ hs0 Nat.one_ne_zero
        have hmaj : A.majorizationMatrix (idx ⟨0, hm0⟩) (idx ⟨1, hm1⟩) = A idx := by
          rw [majorizationMatrix_apply, ← hidx_eq]
        linarith
      · linarith
    let j : V := idx l
    let lp : Fin (k + 1) := l.pred (fun h ↦ hl0 h)
    have hlp_succ : lp.succ = l := Fin.succ_pred l _
    let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 lp
    let u : Fin (k + 1) → V := Fin.tail idx ∘ σ
    let t : Fin k → V := Fin.tail u
    have hu0 : u 0 = j := by
      simp [u, σ, j, ← hlp_succ, Fin.tail]
    have hcons_u : Fin.cons j t = u := by
      rw [← hu0]
      exact Fin.cons_self_tail u
    have hcons_eq : Fin.cons (consTwoIdx i j t 0) (Fin.tail (consTwoIdx i j t) ∘ σ) = idx := by
      rw [consTwoIdx_def, Fin.cons_zero, Fin.tail_cons, hcons_u]
      have h0' : idx 0 = i := h0
      have hcomp : u ∘ σ = Fin.tail idx := by
        ext r
        simp [u, σ]
      rw [hcomp, ← h0', Fin.cons_self_tail]
    have hS_pos : 0 < semiSymmetrize L (consTwoIdx i j t) := by
      rw [semiSymmetrize_apply_succ, Algebra.smul_def]
      refine mul_pos (by positivity) ?_
      refine Finset.sum_pos' (fun τ _ ↦ hL_nn _) ⟨σ, Finset.mem_univ σ, ?_⟩
      change 0 < L (Fin.cons (consTwoIdx i j t 0) (Fin.tail (consTwoIdx i j t) ∘ σ))
      rwa [hcons_eq]
    have hCM_pos : 0 < contractMatrix (semiSymmetrize L) xStar i j := by
      rw [contractMatrix_apply_add_two]
      refine Finset.sum_pos' (fun u' _ ↦ mul_nonneg (semiSymmetrize_nonneg hL_nn _)
        (Finset.prod_nonneg fun s _ ↦ (hxStar (u' s)).le)) ⟨t, Finset.mem_univ t, ?_⟩
      exact mul_pos hS_pos (Finset.prod_pos fun s _ ↦ hxStar (t s))
    have hMij_pos : 0 < M i j := by
      dsimp only [M]
      rw [splitDerivMatrix_apply, show k + 2 - 2 = k from rfl, hPinv_mat]
      exact mul_pos (inv_pos.mpr (pow_pos (hxStar i) k))
        (mul_pos (inv_pos.mpr (hPdiag_pos i)) hCM_pos)
    have hxHat_lt : xHat j < xStar j := by
      dsimp only [xHat]
      split_ifs with h0'
      · exact absurd h0' hbl
      · linarith
    have hdot_lt : (M *ᵥ xHat) i < (M *ᵥ xStar) i :=
      Finset.sum_lt_sum (fun r _ ↦ mul_le_mul_of_nonneg_left (hxHat_le r) (hM_nn i r))
        ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left hxHat_lt hMij_pos⟩
    have hrow := congrFun hmul i
    rw [Pi.sub_apply, Matrix.mulVec_diagonal, hPinv_mul, hbi, zero_div, mul_zero, sub_zero]
      at hrow
    have hxHat_eq : xHat i = xStar i := by simp [xHat, hbi]
    linarith
  · have hle_star : (M *ᵥ xHat) i ≤ (M *ᵥ xStar) i :=
      Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hxHat_le r) (hM_nn i r)
    have hrow := congrFun hmul i
    rw [Pi.sub_apply, Matrix.mulVec_diagonal, show k + 2 - 2 = k from rfl] at hrow
    have hxHat_eq : xHat i = xStar i - eps := by simp [xHat, hbi]
    have hlt := heps_lt_g i hbi
    dsimp only [g] at hlt
    linarith

end SplittingJacobian

end Papers.arxiv_2210_15171
