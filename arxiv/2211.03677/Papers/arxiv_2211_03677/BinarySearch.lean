module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaohan Wu, "Impedance Variation Detection
   at MISO Receivers", arXiv:2211.03677 (v1), https://arxiv.org/abs/2211.03677v1, DOI:
   https://doi.org/10.1109/LCOMM.2022.3208875. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03677.MLEstimator
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Topology.Order.IntermediateValue

/-!
# MISO Impedance Variation Detection: Multiple-Root Errata and Algorithm 1 Binary Search

This module formalizes Section III-A.2 and Algorithm 1 of Shaohan Wu,
*"Impedance Variation Detection at MISO Receivers"* (`arXiv:2211.03677v1`), including the
unit-diagonal DFT correlation counterexample showing three distinct positive roots of
$\nabla \mathcal{L}(\theta) = 0$, full step-bounded loop semantics for Algorithm 1, geometric
width halving and root-enclosure/termination guarantees under opposite endpoint signs, and
counterexamples to default $\alpha = 10$ bracketing and global optimality.

## Main declarations

- `Papers.arxiv_2211_03677.llfGrad_multiple_positive_roots_counterexample`: unit-diagonal
  $3 \times 3$ DFT correlation counterexample producing three positive roots of
  $\nabla \mathcal{L}(\theta) = 0$.
- `Papers.arxiv_2211_03677.BinarySearchBracket`, `binarySearchInit`, `binarySearchStep`,
  `binarySearchIter`, `algo1Bounded`: full loop semantics of Algorithm 1 (including the `while`
  guard $\nabla\mathcal{L}(\theta_l)\nabla\mathcal{L}(\theta_u) < 0$ and early exit
  $|\nabla\mathcal{L}(\theta_m)| < \epsilon$).
- `Papers.arxiv_2211_03677.exists_root_in_binarySearchIter`,
  `Papers.arxiv_2211_03677.exists_algo1_terminates`: bracket convergence, IVT root enclosure,
  and finite-step termination under opposite endpoint gradient signs.
- `Papers.arxiv_2211_03677.algo1_default_alpha_unbracketed_counterexample`,
  `Papers.arxiv_2211_03677.algo1_suboptimal_local_max_counterexample`: counterexamples showing
  default $\alpha = 10$ can fail initial bracketing or terminate at a suboptimal local stationary
  point.

## Source correspondence

- Section III-A.2 (`MISOdet_v10_11_7_2022.tex:407-410`):
  `llfGrad_multiple_positive_roots_counterexample`.
- Algorithm 1 (`\label{algo_line_srch}`, `MISOdet_v10_11_7_2022.tex:411-428`):
  `BinarySearchBracket`, `binarySearchInit`, `binarySearchStep`, `binarySearchIter`,
  `algo1Bounded`, `binarySearchStep_width`, `binarySearchIter_width`,
  `exists_root_in_binarySearchIter`, `exists_algo1_terminates`,
  `algo1_default_alpha_unbracketed_counterexample`,
  `algo1_suboptimal_local_max_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for Section III-A.2 and Algorithm 1 counterexamples.
-/

public section

namespace Papers.arxiv_2211_03677

open Matrix Complex
open scoped Matrix ComplexConjugate ComplexOrder

/-! ### Unit-Diagonal 3x3 DFT Witness and Multiple Positive Roots Counterexample -/

section DftThreeCounterexamples

private lemma dftMatrix_finThree_diag_entry_eq {lam : Fin 3 → ℝ}
    (htr : ∑ k : Fin 3, lam k = 3) (i : Fin 3) :
    ((Matrix.dftMatrix 3) * diagonal (fun k ↦ (lam k : ℂ)) * (Matrix.dftMatrix 3)ᴴ) i i = 1 := by
  have hunit_entry : ∀ k : Fin 3,
      Matrix.dftMatrix 3 i k * (Matrix.dftMatrix 3)ᴴ k i = ((1 / 3 : ℝ) : ℂ) := by
    intro k
    simp only [conjTranspose_apply, Matrix.dftMatrix_apply, Nat.cast_ofNat]
    have hexp :
        Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (k : ℂ) / 3) *
          star (Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (k : ℂ) / 3)) = 1 := by
      have harg : -2 * Real.pi * Complex.I * (i : ℂ) * (k : ℂ) / 3 =
          ((-2 * Real.pi * (i : ℝ) * (k : ℝ) / 3 : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.norm_exp_ofReal_mul_I]
      norm_num
    rw [star_mul', mul_mul_mul_comm]
    have hcoeff : ((Real.sqrt 3 : ℂ)⁻¹) * star ((Real.sqrt 3 : ℂ)⁻¹) = ((1 / 3 : ℝ) : ℂ) := by
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      push_cast
      norm_num
    rw [hcoeff, hexp, mul_one]
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hsum :
      (∑ k : Fin 3, Matrix.dftMatrix 3 i k *
          ((diagonal (fun k ↦ (lam k : ℂ)) * (Matrix.dftMatrix 3)ᴴ) k i)) =
        ∑ k : Fin 3, (lam k : ℂ) * ((1 / 3 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [diagonal_mul, ← mul_assoc, mul_comm (Matrix.dftMatrix 3 i k) (lam k : ℂ), mul_assoc,
      hunit_entry k]
  rw [hsum, ← Finset.sum_mul, ← Complex.ofReal_sum, htr]
  push_cast
  norm_num

private lemma posDef_dftMatrix_conj {L : ℕ} [NeZero L] {lam : Fin L → ℝ}
    (hlam : ∀ k : Fin L, 0 < lam k) :
    ((Matrix.dftMatrix L) * diagonal (fun k ↦ (lam k : ℂ)) * (Matrix.dftMatrix L)ᴴ).PosDef := by
  let Q := Matrix.dftMatrix L
  let D : Matrix (Fin L) (Fin L) ℂ := diagonal (fun k ↦ (lam k : ℂ))
  have hherm : (Q * D * Qᴴ).IsHermitian := by
    rw [Matrix.IsHermitian]
    have hD : Dᴴ = D := by
      ext i j
      by_cases hij : i = j <;> simp [D, hij, eq_comm]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, conjTranspose_conjTranspose,
      hD, Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
  have hy_ne : Qᴴ *ᵥ x ≠ 0 := by
    intro hy0
    have hx0 : x = 0 := by
      calc
        x = (1 : Matrix (Fin L) (Fin L) ℂ) *ᵥ x := (Matrix.one_mulVec x).symm
        _ = (Q * Qᴴ) *ᵥ x := by
          dsimp only [Q]
          rw [← Matrix.star_eq_conjTranspose,
            (Matrix.mem_unitaryGroup_iff).mp (Matrix.dftMatrix_mem_unitaryGroup L)]
        _ = Q *ᵥ (Qᴴ *ᵥ x) := (Matrix.mulVec_mulVec x Q Qᴴ).symm
        _ = 0 := by rw [hy0, Matrix.mulVec_zero]
    exact hx hx0
  have hquad :
      (star x ⬝ᵥ (Q * D * Qᴴ) *ᵥ x) =
        ((∑ k : Fin L, lam k * ‖(Qᴴ *ᵥ x) k‖ ^ 2 : ℝ) : ℂ) := by
    have hstar : star x ᵥ* Q = star (Qᴴ *ᵥ x) := by
      ext k
      simp [vecMul, mulVec, dotProduct, star_sum, star_mul', conjTranspose_apply, mul_comm]
    have h1 :
        star x ⬝ᵥ (Q * D * Qᴴ) *ᵥ x =
          ∑ k : Fin L, ((lam k : ℝ) : ℂ) * (star (Qᴴ *ᵥ x) k * (Qᴴ *ᵥ x) k) := by
      calc
        star x ⬝ᵥ (Q * D * Qᴴ) *ᵥ x
            = star x ⬝ᵥ (Q *ᵥ (D *ᵥ (Qᴴ *ᵥ x))) := by
              simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (star x ᵥ* Q) ⬝ᵥ (D *ᵥ (Qᴴ *ᵥ x)) :=
            Matrix.dotProduct_mulVec (star x) Q (D *ᵥ (Qᴴ *ᵥ x))
        _ = star (Qᴴ *ᵥ x) ⬝ᵥ (D *ᵥ (Qᴴ *ᵥ x)) := by rw [hstar]
        _ = ∑ k : Fin L, ((lam k : ℝ) : ℂ) * (star (Qᴴ *ᵥ x) k * (Qᴴ *ᵥ x) k) := by
            simp only [dotProduct, D, Matrix.mulVec_diagonal]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
    rw [h1, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Pi.star_apply, Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  rw [hquad]
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hy_ne
  have hsum_pos : 0 < ∑ k : Fin L, lam k * ‖(Qᴴ *ᵥ x) k‖ ^ 2 :=
    Finset.sum_pos' (fun k _ ↦ mul_nonneg (le_of_lt (hlam k)) (sq_nonneg _))
      ⟨k₀, Finset.mem_univ k₀, mul_pos (hlam k₀) (sq_pos_of_pos (norm_pos_iff.mpr hk₀))⟩
  exact (Complex.lt_def).mpr
    ⟨by rw [Complex.zero_re, Complex.ofReal_re]; exact hsum_pos,
     by rw [Complex.zero_im, Complex.ofReal_im]⟩

private lemma decorrelatedSampleCov_dft_conj {N L : ℕ} [NeZero L] (hN : N ≠ 0)
    (s : Fin L → ℝ) (hs : ∀ k : Fin L, 0 ≤ s k) :
    let Q := Matrix.dftMatrix L
    let Y₀ : Matrix (Fin N) (Fin L) ℂ :=
      Matrix.of fun (_ : Fin N) (k : Fin L) ↦ ((Real.sqrt (s k) : ℝ) : ℂ)
    let Y : Matrix (Fin N) (Fin L) ℂ := (Y₀ * Qᴴ).map star
    decorrelatedSampleCov Q Y = s := by
  intro Q Y₀ Y
  have hunit : Qᴴ * Q = 1 := Matrix.dftMatrix_conjTranspose_mul_self L
  have hYstar : Y.map star * Q = Y₀ := by
    have h1 : Y.map star = Y₀ * Qᴴ := by
      ext m t
      dsimp only [Y]
      rw [Matrix.map_apply, Matrix.map_apply, star_star]
    rw [h1, Matrix.mul_assoc, hunit, Matrix.mul_one]
  ext k
  have hreal : decorrelatedSampleCovComplex Q Y k =
      (((1 / (N : ℝ)) * ∑ m : Fin N, ‖Y₀ m k‖ ^ 2 : ℝ) : ℂ) := by
    rw [decorrelatedSampleCovComplex_def]
    simp only [Matrix.diag_apply, Matrix.smul_apply, smul_eq_mul]
    rw [quadForm_diag_eq_sum_normSq, hYstar]
    push_cast
    rfl
  rw [decorrelatedSampleCov_apply, hreal, Complex.ofReal_re]
  have hsum : (∑ m : Fin N, ‖Y₀ m k‖ ^ 2) = (N : ℝ) * s k := by
    have hterm : ∀ m : Fin N, ‖Y₀ m k‖ ^ 2 = s k := by
      intro m
      dsimp only [Y₀, Matrix.of_apply]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hs k)]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  field_simp [hN']

private lemma dftThree_counterexample_witness (lam s : Fin 3 → ℝ)
    (htr : ∑ k : Fin 3, lam k = 3) (hlam : ∀ k : Fin 3, 0 < lam k)
    (hs : ∀ k : Fin 3, 0 < s k) :
    let Q : Matrix (Fin 3) (Fin 3) ℂ := Matrix.dftMatrix 3
    let C : Matrix (Fin 3) (Fin 3) ℂ := Q * diagonal (fun k ↦ (lam k : ℂ)) * Qᴴ
    let Y₀ : Matrix (Fin 2) (Fin 3) ℂ :=
      Matrix.of fun (_ : Fin 2) (k : Fin 3) ↦ ((Real.sqrt (s k) : ℝ) : ℂ)
    let Y : Matrix (Fin 2) (Fin 3) ℂ := (Y₀ * Qᴴ).map star
    C.PosDef ∧ (∀ i : Fin 3, C i i = 1) ∧ IsUnitaryEigenDecomp C Q lam ∧
      decorrelatedSampleCov Q Y = s :=
  ⟨posDef_dftMatrix_conj hlam, dftMatrix_finThree_diag_entry_eq htr,
    ⟨rfl, Matrix.dftMatrix_conjTranspose_mul_self 3,
      (Matrix.mem_unitaryGroup_iff).mp (Matrix.dftMatrix_mem_unitaryGroup 3)⟩,
    decorrelatedSampleCov_dft_conj (by decide : 2 ≠ 0) s (fun k ↦ le_of_lt (hs k))⟩

private lemma dftThree_default_s_pos :
    ∀ k : Fin 3, (0 : ℝ) < (![3 / 2, 1 / 100, 10] : Fin 3 → ℝ) k :=
  fun k ↦ by fin_cases k <;> norm_num

private lemma dftThree_default_s_witness (lam : Fin 3 → ℝ)
    (htr0 : lam 0 + lam 1 + lam 2 = 3) (h0 : 0 < lam 0) (h1 : 0 < lam 1) (h2 : 0 < lam 2) :
    let s : Fin 3 → ℝ := ![3 / 2, 1 / 100, 10]
    let Q : Matrix (Fin 3) (Fin 3) ℂ := Matrix.dftMatrix 3
    let C : Matrix (Fin 3) (Fin 3) ℂ := Q * diagonal (fun k ↦ (lam k : ℂ)) * Qᴴ
    let Y : Matrix (Fin 2) (Fin 3) ℂ :=
      ((Matrix.of fun (_ : Fin 2) (k : Fin 3) ↦ ((Real.sqrt (s k) : ℝ) : ℂ)) * Qᴴ).map star
    (∑ k : Fin 3, lam k = 3) ∧
      (∀ k : Fin 3, 0 < lam k) ∧
      C.PosDef ∧
      (∀ i : Fin 3, C i i = 1) ∧
      IsUnitaryEigenDecomp C Q lam ∧
      decorrelatedSampleCov Q Y = s := by
  have htr : ∑ k : Fin 3, lam k = 3 := by rw [Fin.sum_univ_three]; exact htr0
  have hlam : ∀ k : Fin 3, 0 < lam k := fun k ↦ by fin_cases k <;> assumption
  obtain ⟨hpd, hdiag, hdecomp, hs_eq⟩ :=
    dftThree_counterexample_witness lam _ htr hlam dftThree_default_s_pos
  exact ⟨htr, hlam, hpd, hdiag, hdecomp, hs_eq⟩

/-- Counterexample showing multiple positive roots of $\nabla \mathcal{L}(\theta) = 0$ on genuine
carriers with a non-diagonal **unit-diagonal** positive-definite correlation matrix
$\mathbf{C} = \mathbf{Q}\mathbf{\Lambda}\mathbf{Q}^H$ ($\mathbf{Q} = \mathrm{DFT}_3$,
$C_{i,i} = 1$, $\mathrm{Tr}(\mathbf{C}) = 3$, $N = 2 > 1$, $L = 3$, $\sigma_n^2 = 1$). -/
theorem llfGrad_multiple_positive_roots_counterexample :
    let lam : Fin 3 → ℝ := ![29 / 10, 9 / 100, 1 / 100]
    let s : Fin 3 → ℝ := ![3 / 2, 1 / 100, 10]
    let Q : Matrix (Fin 3) (Fin 3) ℂ := Matrix.dftMatrix 3
    let C : Matrix (Fin 3) (Fin 3) ℂ := Q * diagonal (fun k ↦ (lam k : ℂ)) * Qᴴ
    let Y : Matrix (Fin 2) (Fin 3) ℂ :=
      ((Matrix.of fun (_ : Fin 2) (k : Fin 3) ↦ ((Real.sqrt (s k) : ℝ) : ℂ)) * Qᴴ).map star
    C.PosDef ∧
      (∀ i : Fin 3, C i i = 1) ∧
      IsUnitaryEigenDecomp C Q lam ∧
      (∑ k : Fin 3, lam k = 3) ∧
      (∀ k : Fin 3, 0 < lam k) ∧
      decorrelatedSampleCov Q Y = s ∧
      (∀ k : Fin 3, 0 < s k) ∧
      0 < llfGrad lam s 1 0 ∧
      llfGrad lam s 1 1 < 0 ∧
      0 < llfGrad lam s 1 50 ∧
      llfGrad lam s 1 1000 < 0 ∧
      ∃ r₁ r₂ r₃ : ℝ,
        0 < r₁ ∧ r₁ < 1 ∧ 1 < r₂ ∧ r₂ < 50 ∧ 50 < r₃ ∧ r₃ < 1000 ∧
        llfGrad lam s 1 r₁ = 0 ∧ llfGrad lam s 1 r₂ = 0 ∧ llfGrad lam s 1 r₃ = 0 := by
  intro lam s Q C Y
  obtain ⟨htr, hlam_pos, hpd, hdiag, hdecomp, hs_eq⟩ := dftThree_default_s_witness lam
    (by simp [lam]; norm_num) (by simp [lam]) (by simp [lam]) (by simp [lam])
  have hg0 : 0 < llfGrad lam s 1 0 := by simp [llfGrad_def, Fin.sum_univ_three, lam, s]; norm_num
  have hg1 : llfGrad lam s 1 1 < 0 := by simp [llfGrad_def, Fin.sum_univ_three, lam, s]; norm_num
  have hg50 : 0 < llfGrad lam s 1 50 := by simp [llfGrad_def, Fin.sum_univ_three, lam, s]; norm_num
  have hg1000 : llfGrad lam s 1 1000 < 0 := by
    simp [llfGrad_def, Fin.sum_univ_three, lam, s]; norm_num
  have hcont : ContinuousOn (llfGrad lam s 1) (Set.Ici 0) :=
    llfGrad_continuousOn lam s (fun k ↦ le_of_lt (hlam_pos k)) zero_lt_one
  rcases intermediate_value_Icc' (by norm_num) (hcont.mono fun x hx ↦ hx.1)
      ⟨le_of_lt hg1, le_of_lt hg0⟩ with ⟨r₁, ⟨hr₁_lo, hr₁_hi⟩, hr₁_zero⟩
  have hr₁_gt : 0 < r₁ := lt_of_le_of_ne hr₁_lo (fun h ↦ by subst h; linarith)
  have hr₁_lt : r₁ < 1 := lt_of_le_of_ne hr₁_hi (fun h ↦ by subst h; linarith)
  rcases intermediate_value_Icc (by norm_num)
      (hcont.mono fun x hx ↦ le_trans (by norm_num) hx.1)
      ⟨le_of_lt hg1, le_of_lt hg50⟩ with ⟨r₂, ⟨hr₂_lo, hr₂_hi⟩, hr₂_zero⟩
  have hr₂_gt : 1 < r₂ := lt_of_le_of_ne hr₂_lo (fun h ↦ by subst h; linarith)
  have hr₂_lt : r₂ < 50 := lt_of_le_of_ne hr₂_hi (fun h ↦ by subst h; linarith)
  rcases intermediate_value_Icc' (by norm_num)
      (hcont.mono fun x hx ↦ le_trans (by norm_num) hx.1)
      ⟨le_of_lt hg1000, le_of_lt hg50⟩ with ⟨r₃, ⟨hr₃_lo, hr₃_hi⟩, hr₃_zero⟩
  have hr₃_gt : 50 < r₃ := lt_of_le_of_ne hr₃_lo (fun h ↦ by subst h; linarith)
  have hr₃_lt : r₃ < 1000 := lt_of_le_of_ne hr₃_hi (fun h ↦ by subst h; linarith)
  exact ⟨hpd, hdiag, hdecomp, htr, hlam_pos, hs_eq, dftThree_default_s_pos, hg0, hg1, hg50, hg1000,
    r₁, r₂, r₃, hr₁_gt, hr₁_lt, hr₂_gt, hr₂_lt, hr₃_gt, hr₃_lt, hr₁_zero, hr₂_zero, hr₃_zero⟩

end DftThreeCounterexamples

/-! ### Algorithm 1: Full Binary-Search Loop Semantics, Termination, and Counterexamples -/

section BinarySearchAlgorithm

variable {L : ℕ}

/-- Search interval $[\theta_l, \theta_u]$ maintained by Algorithm 1. -/
@[ext]
structure BinarySearchBracket where
  /-- Lower bound $\theta_l$. -/
  θ_l : ℝ
  /-- Upper bound $\theta_u$. -/
  θ_u : ℝ

/-- Midpoint $\theta_m = (\theta_l + \theta_u)/2$. -/
noncomputable def BinarySearchBracket.mid (b : BinarySearchBracket) : ℝ :=
  (b.θ_l + b.θ_u) / 2

theorem BinarySearchBracket.mid_def (b : BinarySearchBracket) :
    b.mid = (b.θ_l + b.θ_u) / 2 := by rfl

/-- Width $\theta_u - \theta_l$. -/
def BinarySearchBracket.width (b : BinarySearchBracket) : ℝ :=
  b.θ_u - b.θ_l

theorem BinarySearchBracket.width_def (b : BinarySearchBracket) :
    b.width = b.θ_u - b.θ_l := by rfl

/-- Initial bracket $[0, \alpha \sum_{k=1}^L s_k]$ of Algorithm 1. -/
def binarySearchInit (α : ℝ) (s : Fin L → ℝ) : BinarySearchBracket :=
  { θ_l := 0
    θ_u := α * ∑ k : Fin L, s k }

@[simp]
theorem binarySearchInit_θ_l (α : ℝ) (s : Fin L → ℝ) :
    (binarySearchInit α s).θ_l = 0 := by rfl

@[simp]
theorem binarySearchInit_θ_u (α : ℝ) (s : Fin L → ℝ) :
    (binarySearchInit α s).θ_u = α * ∑ k : Fin L, s k := by rfl

/-- Single bisection update step (Lines 5–6 of Algorithm 1). -/
noncomputable def binarySearchStep (lam s : Fin L → ℝ) (σ_n_sq : ℝ)
    (b : BinarySearchBracket) : BinarySearchBracket :=
  let θ_m := b.mid
  if 0 < llfGrad lam s σ_n_sq b.θ_l * llfGrad lam s σ_n_sq θ_m then
    { θ_l := θ_m, θ_u := b.θ_u }
  else
    { θ_l := b.θ_l, θ_u := θ_m }

/-- The $n$-th pure bisection iterate starting from initial bracket `b₀`. -/
noncomputable def binarySearchIter (lam s : Fin L → ℝ) (σ_n_sq : ℝ)
    (b₀ : BinarySearchBracket) : ℕ → BinarySearchBracket
  | 0 => b₀
  | n + 1 => binarySearchStep lam s σ_n_sq (binarySearchIter lam s σ_n_sq b₀ n)

/-- Full step-bounded execution of Algorithm 1, encoding the `while`
loop condition $\nabla\mathcal{L}(\theta_l)\cdot\nabla\mathcal{L}(\theta_u) < 0$, midpoint
computation $\theta_m = (\theta_l + \theta_u)/2$, early exit $|\nabla\mathcal{L}(\theta_m)| <
\epsilon$, and bracket update. -/
noncomputable def algo1Bounded (lam s : Fin L → ℝ) (σ_n_sq ε : ℝ)
    (b : BinarySearchBracket) (prev : Option ℝ) : ℕ → Option ℝ
  | 0 => prev
  | fuel + 1 =>
      if llfGrad lam s σ_n_sq b.θ_l * llfGrad lam s σ_n_sq b.θ_u < 0 then
        let θ_m := b.mid
        if |llfGrad lam s σ_n_sq θ_m| < ε then some θ_m
        else algo1Bounded lam s σ_n_sq ε (binarySearchStep lam s σ_n_sq b) (some θ_m) fuel
      else prev

theorem binarySearchStep_width (lam s : Fin L → ℝ) (σ_n_sq : ℝ) (b : BinarySearchBracket) :
    (binarySearchStep lam s σ_n_sq b).width = b.width / 2 := by
  rw [binarySearchStep]
  rw [BinarySearchBracket.width_def, BinarySearchBracket.width_def, BinarySearchBracket.mid_def]
  split_ifs <;> ring

theorem binarySearchStep_bounds (lam s : Fin L → ℝ) (σ_n_sq : ℝ)
    (b : BinarySearchBracket) (hb : b.θ_l ≤ b.θ_u) :
    b.θ_l ≤ (binarySearchStep lam s σ_n_sq b).θ_l ∧
      (binarySearchStep lam s σ_n_sq b).θ_l ≤ (binarySearchStep lam s σ_n_sq b).θ_u ∧
      (binarySearchStep lam s σ_n_sq b).θ_u ≤ b.θ_u := by
  rw [binarySearchStep]
  rw [BinarySearchBracket.mid_def]
  split_ifs
  · refine ⟨by linarith, by linarith, by linarith⟩
  · refine ⟨by linarith, by linarith, by linarith⟩

/-- After $n$ bisection iterations, the bracket width is $(\theta_{u,0} - \theta_{l,0}) / 2^n$. -/
theorem binarySearchIter_width (lam s : Fin L → ℝ) (σ_n_sq : ℝ)
    (b₀ : BinarySearchBracket) (n : ℕ) :
    (binarySearchIter lam s σ_n_sq b₀ n).width = b₀.width / (2 : ℝ) ^ n := by
  induction n with
  | zero => simp [binarySearchIter]
  | succ n ih =>
    rw [binarySearchIter, binarySearchStep_width, ih, pow_succ, div_div]

theorem binarySearchIter_nonneg_and_le (lam s : Fin L → ℝ) (σ_n_sq : ℝ)
    (b₀ : BinarySearchBracket) (h0 : 0 ≤ b₀.θ_l) (hle : b₀.θ_l ≤ b₀.θ_u) (n : ℕ) :
    0 ≤ (binarySearchIter lam s σ_n_sq b₀ n).θ_l ∧
      (binarySearchIter lam s σ_n_sq b₀ n).θ_l ≤ (binarySearchIter lam s σ_n_sq b₀ n).θ_u := by
  induction n with
  | zero => exact ⟨h0, hle⟩
  | succ n ih =>
    have hb := binarySearchStep_bounds lam s σ_n_sq (binarySearchIter lam s σ_n_sq b₀ n) ih.2
    exact ⟨le_trans ih.1 hb.1, hb.2.1⟩

private lemma binarySearchIter_sub_init (lam s : Fin L → ℝ) (σ_n_sq : ℝ)
    (b₀ : BinarySearchBracket) (h0 : 0 ≤ b₀.θ_l) (hle : b₀.θ_l ≤ b₀.θ_u) (n : ℕ) :
    b₀.θ_l ≤ (binarySearchIter lam s σ_n_sq b₀ n).θ_l ∧
      (binarySearchIter lam s σ_n_sq b₀ n).θ_u ≤ b₀.θ_u := by
  induction n with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    have hord := binarySearchIter_nonneg_and_le lam s σ_n_sq b₀ h0 hle n
    have hb := binarySearchStep_bounds lam s σ_n_sq (binarySearchIter lam s σ_n_sq b₀ n) hord.2
    exact ⟨le_trans ih.1 hb.1, le_trans hb.2.2 ih.2⟩

theorem binarySearchStep_strict_sign_invariant (lam s : Fin L → ℝ) (σ_n_sq : ℝ)
    (b : BinarySearchBracket)
    (hl : 0 < llfGrad lam s σ_n_sq b.θ_l) (hu : llfGrad lam s σ_n_sq b.θ_u ≤ 0) :
    0 < llfGrad lam s σ_n_sq (binarySearchStep lam s σ_n_sq b).θ_l ∧
      llfGrad lam s σ_n_sq (binarySearchStep lam s σ_n_sq b).θ_u ≤ 0 := by
  rw [binarySearchStep]
  split_ifs with h
  · refine ⟨?_, hu⟩
    by_contra hnonpos
    push Not at hnonpos
    have hprod : llfGrad lam s σ_n_sq b.θ_l * llfGrad lam s σ_n_sq b.mid ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hl) hnonpos
    linarith
  · push Not at h
    refine ⟨hl, ?_⟩
    by_contra hpos
    push Not at hpos
    have hprod : 0 < llfGrad lam s σ_n_sq b.θ_l * llfGrad lam s σ_n_sq b.mid :=
      mul_pos hl hpos
    linarith

theorem binarySearchIter_strict_sign_invariant (lam s : Fin L → ℝ) (σ_n_sq : ℝ)
    (b₀ : BinarySearchBracket)
    (hl : 0 < llfGrad lam s σ_n_sq b₀.θ_l) (hu : llfGrad lam s σ_n_sq b₀.θ_u ≤ 0) (n : ℕ) :
    0 < llfGrad lam s σ_n_sq (binarySearchIter lam s σ_n_sq b₀ n).θ_l ∧
      llfGrad lam s σ_n_sq (binarySearchIter lam s σ_n_sq b₀ n).θ_u ≤ 0 := by
  induction n with
  | zero => exact ⟨hl, hu⟩
  | succ n ih =>
    exact binarySearchStep_strict_sign_invariant lam s σ_n_sq
      (binarySearchIter lam s σ_n_sq b₀ n) ih.1 ih.2

/-- Root-enclosure and midpoint-accuracy theorem for Algorithm 1. -/
theorem exists_root_in_binarySearchIter {lam s : Fin L → ℝ} {σ_n_sq : ℝ}
    (b₀ : BinarySearchBracket) (h0 : 0 ≤ b₀.θ_l) (hle : b₀.θ_l ≤ b₀.θ_u)
    (hlam : ∀ k : Fin L, 0 ≤ lam k) (hσ : 0 < σ_n_sq)
    (hl : 0 < llfGrad lam s σ_n_sq b₀.θ_l) (hu : llfGrad lam s σ_n_sq b₀.θ_u ≤ 0) (n : ℕ) :
    let b_n := binarySearchIter lam s σ_n_sq b₀ n
    ∃ θ_star ∈ Set.Icc b_n.θ_l b_n.θ_u,
      llfGrad lam s σ_n_sq θ_star = 0 ∧
        |b_n.mid - θ_star| ≤ b₀.width / (2 : ℝ) ^ (n + 1) := by
  intro b_n
  have hb_ord := binarySearchIter_nonneg_and_le lam s σ_n_sq b₀ h0 hle n
  have hb_sign := binarySearchIter_strict_sign_invariant lam s σ_n_sq b₀ hl hu n
  have hcont : ContinuousOn (llfGrad lam s σ_n_sq) (Set.Icc b_n.θ_l b_n.θ_u) :=
    (llfGrad_continuousOn lam s hlam hσ).mono fun _ hθ ↦ le_trans hb_ord.1 hθ.1
  have hivt : (0 : ℝ) ∈ llfGrad lam s σ_n_sq '' Set.Icc b_n.θ_l b_n.θ_u :=
    intermediate_value_Icc' hb_ord.2 hcont ⟨hb_sign.2, le_of_lt hb_sign.1⟩
  rcases hivt with ⟨θ_star, hmem, hzero⟩
  refine ⟨θ_star, hmem, hzero, ?_⟩
  have hwidth := binarySearchIter_width lam s σ_n_sq b₀ n
  change b_n.width = b₀.width / (2 : ℝ) ^ n at hwidth
  rw [abs_le]
  have h1 : -(b_n.width / 2) ≤ b_n.mid - θ_star := by
    rw [BinarySearchBracket.mid_def, BinarySearchBracket.width_def]
    linarith [hmem.1, hmem.2]
  have h2 : b_n.mid - θ_star ≤ b_n.width / 2 := by
    rw [BinarySearchBracket.mid_def, BinarySearchBracket.width_def]
    linarith [hmem.1, hmem.2]
  have hw2 : b_n.width / 2 = b₀.width / (2 : ℝ) ^ (n + 1) := by
    rw [hwidth, pow_succ, div_div]
  rw [← hw2]
  exact ⟨h1, h2⟩

private lemma algo1Bounded_breaks_of_small {lam s : Fin L → ℝ} {σ_n_sq ε : ℝ}
    (b₀ : BinarySearchBracket) (h0 : 0 ≤ b₀.θ_l) (hle : b₀.θ_l ≤ b₀.θ_u)
    (n : ℕ)
    (hstop : |llfGrad lam s σ_n_sq (binarySearchIter lam s σ_n_sq b₀ n).mid| < ε)
    (d k : ℕ) (hd : n - k = d)
    (hhl : 0 < llfGrad lam s σ_n_sq (binarySearchIter lam s σ_n_sq b₀ k).θ_l)
    (hhu : llfGrad lam s σ_n_sq (binarySearchIter lam s σ_n_sq b₀ k).θ_u < 0)
    (hkn : k ≤ n) :
    ∃ θ_hat ∈ Set.Icc (binarySearchIter lam s σ_n_sq b₀ k).θ_l
        (binarySearchIter lam s σ_n_sq b₀ k).θ_u,
      |llfGrad lam s σ_n_sq θ_hat| < ε ∧
        ∀ (prev : Option ℝ) (fuel : ℕ), n - k < fuel →
          algo1Bounded lam s σ_n_sq ε
            (binarySearchIter lam s σ_n_sq b₀ k) prev fuel = some θ_hat := by
  induction d generalizing k with
  | zero =>
    have hkn_eq : k = n := by omega
    subst hkn_eq
    let bk := binarySearchIter lam s σ_n_sq b₀ k
    have hord_k := binarySearchIter_nonneg_and_le lam s σ_n_sq b₀ h0 hle k
    have hguard : llfGrad lam s σ_n_sq bk.θ_l * llfGrad lam s σ_n_sq bk.θ_u < 0 :=
      mul_neg_of_pos_of_neg hhl hhu
    refine ⟨bk.mid, ?_, hstop, fun prev fuel hfuel ↦ ?_⟩
    · rw [BinarySearchBracket.mid_def]
      exact ⟨by linarith [hord_k.2], by linarith [hord_k.2]⟩
    · obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hfuel)
      rw [algo1Bounded, ite_eq_left_of_eq_true _ _ (eq_true hguard)]
      dsimp only
      rw [ite_eq_left_of_eq_true _ _ (eq_true hstop)]
  | succ d ih =>
    let bk := binarySearchIter lam s σ_n_sq b₀ k
    have hord_k := binarySearchIter_nonneg_and_le lam s σ_n_sq b₀ h0 hle k
    have hguard : llfGrad lam s σ_n_sq bk.θ_l * llfGrad lam s σ_n_sq bk.θ_u < 0 :=
      mul_neg_of_pos_of_neg hhl hhu
    by_cases hbreak : |llfGrad lam s σ_n_sq bk.mid| < ε
    · refine ⟨bk.mid, ?_, hbreak, fun prev fuel hfuel ↦ ?_⟩
      · rw [BinarySearchBracket.mid_def]
        exact ⟨by linarith [hord_k.2], by linarith [hord_k.2]⟩
      · obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hfuel)
        rw [algo1Bounded, ite_eq_left_of_eq_true _ _ (eq_true hguard)]
        dsimp only
        rw [ite_eq_left_of_eq_true _ _ (eq_true hbreak)]
    · have hk_lt : k < n := by omega
      have hsign_k1 : 0 < llfGrad lam s σ_n_sq
            (binarySearchIter lam s σ_n_sq b₀ (k + 1)).θ_l ∧
          llfGrad lam s σ_n_sq (binarySearchIter lam s σ_n_sq b₀ (k + 1)).θ_u < 0 := by
        rw [binarySearchIter, binarySearchStep]
        split_ifs with hs
        · refine ⟨?_, hhu⟩
          by_contra hnp
          push Not at hnp
          exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hhl) hnp) hs
        · push Not at hs
          have hmid_ne : llfGrad lam s σ_n_sq bk.mid ≠ 0 := fun hz ↦ by
            have hzabs : |llfGrad lam s σ_n_sq bk.mid| = 0 := by rw [hz, abs_zero]
            have hε : 0 < ε := lt_of_le_of_lt (abs_nonneg _) hstop
            exact hbreak (hzabs ▸ hε)
          have hmid_neg : llfGrad lam s σ_n_sq bk.mid < 0 := by
            by_contra hnn
            push Not at hnn
            have hpos := lt_of_le_of_ne hnn hmid_ne.symm
            exact not_lt_of_ge hs (mul_pos hhl hpos)
          exact ⟨hhl, hmid_neg⟩
      obtain ⟨θ_hat, hmem, heps, hres⟩ :=
        ih (k + 1) (by omega) hsign_k1.1 hsign_k1.2 hk_lt
      have hb := binarySearchStep_bounds lam s σ_n_sq bk hord_k.2
      refine ⟨θ_hat, ⟨le_trans hb.1 hmem.1, le_trans hmem.2 hb.2.2⟩, heps,
        fun prev fuel hfuel ↦ ?_⟩
      obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hfuel)
      rw [algo1Bounded, ite_eq_left_of_eq_true _ _ (eq_true hguard)]
      dsimp only
      rw [ite_eq_right_of_eq_false _ _ (eq_false hbreak)]
      exact hres (some bk.mid) f (by omega)

/-- Finite-step termination of Algorithm 1: whenever $\lambda_k \ge 0$, $\sigma_n^2 > 0$,
$\epsilon > 0$, and the initial bracket satisfies $0 \le \theta_{l,0} \le \theta_{u,0}$ with
opposite endpoint gradient signs $\nabla\mathcal{L}(\theta_{l,0}) > 0 >
\nabla\mathcal{L}(\theta_{u,0})$, Algorithm 1 breaks at a stationary approximation
$\hat{\theta} \in [\theta_{l,0}, \theta_{u,0}]$ satisfying $|\nabla\mathcal{L}(\hat{\theta})|
< \epsilon$. -/
theorem exists_algo1_terminates {lam s : Fin L → ℝ} {σ_n_sq ε : ℝ}
    (b₀ : BinarySearchBracket) (h0 : 0 ≤ b₀.θ_l) (hle : b₀.θ_l ≤ b₀.θ_u)
    (hlam : ∀ k : Fin L, 0 ≤ lam k) (hσ : 0 < σ_n_sq) (hε : 0 < ε)
    (hl : 0 < llfGrad lam s σ_n_sq b₀.θ_l) (hu : llfGrad lam s σ_n_sq b₀.θ_u < 0) :
    ∃ N_itr : ℕ, ∃ θ_hat ∈ Set.Icc b₀.θ_l b₀.θ_u,
      |llfGrad lam s σ_n_sq θ_hat| < ε ∧
        ∀ fuel ≥ N_itr + 1, algo1Bounded lam s σ_n_sq ε b₀ none fuel = some θ_hat := by
  have hcont : ContinuousOn (llfGrad lam s σ_n_sq) (Set.Icc b₀.θ_l b₀.θ_u) :=
    (llfGrad_continuousOn lam s hlam hσ).mono fun _ hθ ↦ le_trans h0 hθ.1
  have huc : UniformContinuousOn (llfGrad lam s σ_n_sq) (Set.Icc b₀.θ_l b₀.θ_u) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  have hw_nonneg : 0 ≤ b₀.width := by
    rw [BinarySearchBracket.width_def]
    exact sub_nonneg.mpr hle
  have hw_pos : 0 < b₀.width + 1 := by linarith
  obtain ⟨N_itr, hpow⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos hw_pos)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hstop : |llfGrad lam s σ_n_sq (binarySearchIter lam s σ_n_sq b₀ N_itr).mid| < ε := by
    obtain ⟨θ_star, hmem_n, hzero, hdist⟩ := exists_root_in_binarySearchIter b₀ h0 hle hlam hσ
      hl (le_of_lt hu) N_itr
    have hsub := binarySearchIter_sub_init lam s σ_n_sq b₀ h0 hle N_itr
    have hord := binarySearchIter_nonneg_and_le lam s σ_n_sq b₀ h0 hle N_itr
    have hθ_star_mem : θ_star ∈ Set.Icc b₀.θ_l b₀.θ_u :=
      ⟨le_trans hsub.1 hmem_n.1, le_trans hmem_n.2 hsub.2⟩
    have hmid_mem : (binarySearchIter lam s σ_n_sq b₀ N_itr).mid ∈ Set.Icc b₀.θ_l b₀.θ_u := by
      rw [BinarySearchBracket.mid_def]
      exact ⟨le_trans hsub.1 (by linarith [hord.2]), le_trans (by linarith [hord.2]) hsub.2⟩
    have hw : b₀.width / (2 : ℝ) ^ (N_itr + 1) < δ := by
      calc
        b₀.width / (2 : ℝ) ^ (N_itr + 1) ≤ b₀.width / (2 : ℝ) ^ N_itr :=
          div_le_div_of_nonneg_left hw_nonneg (by positivity)
            (pow_le_pow_right₀ (by norm_num) (Nat.le_succ N_itr))
        _ = (1 / 2 : ℝ) ^ N_itr * b₀.width := by
          rw [div_eq_mul_inv, one_div, inv_pow, mul_comm]
        _ ≤ (1 / 2 : ℝ) ^ N_itr * (b₀.width + 1) := by
          gcongr
          linarith
        _ < (δ / (b₀.width + 1)) * (b₀.width + 1) :=
          mul_lt_mul_of_pos_right hpow hw_pos
        _ = δ := div_mul_cancel₀ _ (ne_of_gt hw_pos)
    have hdist' : dist (binarySearchIter lam s σ_n_sq b₀ N_itr).mid θ_star < δ := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt hdist hw
    simpa [Real.dist_eq, hzero] using hδ _ hmid_mem θ_star hθ_star_mem hdist'
  obtain ⟨θ_hat, hmem, heps, hrun⟩ := algo1Bounded_breaks_of_small b₀ h0 hle
    N_itr hstop N_itr 0 (by omega) hl hu (Nat.zero_le _)
  refine ⟨N_itr, θ_hat, hmem, heps, fun fuel hfuel ↦ ?_⟩
  exact hrun none fuel (by omega)

/-- Counterexample showing that Algorithm 1 with default upper-bound multiplier $\alpha = 10$ can
fail the `while` bracketing condition at initialization, returning `none` (0 iterations) on a
genuine unit-diagonal $3 \times 3$ DFT-rotated correlation matrix and concrete $2 \times 3$
observation matrix $\mathbf{Y}$. -/
theorem algo1_default_alpha_unbracketed_counterexample :
    let lam : Fin 3 → ℝ := ![29 / 10, 9 / 100, 1 / 100]
    let s : Fin 3 → ℝ := ![3 / 2, 1 / 100, 10]
    let b₀ := binarySearchInit 10 s
    let Q : Matrix (Fin 3) (Fin 3) ℂ := Matrix.dftMatrix 3
    let C : Matrix (Fin 3) (Fin 3) ℂ := Q * diagonal (fun k ↦ (lam k : ℂ)) * Qᴴ
    let Y : Matrix (Fin 2) (Fin 3) ℂ :=
      ((Matrix.of fun (_ : Fin 2) (k : Fin 3) ↦ ((Real.sqrt (s k) : ℝ) : ℂ)) * Qᴴ).map star
    C.PosDef ∧
      (∀ i : Fin 3, C i i = 1) ∧
      IsUnitaryEigenDecomp C Q lam ∧
      (∀ k : Fin 3, 0 < lam k) ∧
      decorrelatedSampleCov Q Y = s ∧
      (∀ k : Fin 3, 0 < s k) ∧
      0 < llfGrad lam s 1 b₀.θ_l ∧
      0 < llfGrad lam s 1 b₀.θ_u ∧
      ∀ fuel : ℕ, algo1Bounded lam s 1 (1 / 1000) b₀ none fuel = none := by
  intro lam s b₀ Q C Y
  obtain ⟨_, hlam_pos, hpd, hdiag, hdecomp, hs_eq⟩ := dftThree_default_s_witness lam
    (by simp [lam]; norm_num) (by simp [lam]) (by simp [lam]) (by simp [lam])
  have hbu : b₀.θ_u = 1151 / 10 := by
    simp [b₀, binarySearchInit_θ_u, Fin.sum_univ_three, s]
    norm_num
  have hg0 : 0 < llfGrad lam s 1 b₀.θ_l := by
    simp [b₀, llfGrad_def, Fin.sum_univ_three, lam, s]; norm_num
  have hgu : 0 < llfGrad lam s 1 b₀.θ_u := by
    rw [hbu]
    simp [llfGrad_def, Fin.sum_univ_three, lam, s]
    norm_num
  refine ⟨hpd, hdiag, hdecomp, hlam_pos, hs_eq, dftThree_default_s_pos, hg0, hgu, fun fuel ↦ ?_⟩
  cases fuel with
  | zero => rfl
  | succ f =>
    rw [algo1Bounded]
    have hnot : ¬ (llfGrad lam s 1 b₀.θ_l * llfGrad lam s 1 b₀.θ_u < 0) :=
      not_lt_of_ge (le_of_lt (mul_pos hg0 hgu))
    simp [hnot]

/-- Counterexample showing that even when Algorithm 1 enters the `while` loop and terminates
cleanly at the break condition $|\nabla \mathcal{L}(\theta_m)| < 10^{-3}$ (with default
$\alpha = 10$), it can converge to a strictly suboptimal stationary point worse than $\theta = 0$
and $\theta = 1/5$. -/
theorem algo1_suboptimal_local_max_counterexample :
    let lam : Fin 3 → ℝ := ![29 / 10, 8 / 100, 2 / 100]
    let s : Fin 3 → ℝ := ![3 / 2, 1 / 100, 10]
    let Q : Matrix (Fin 3) (Fin 3) ℂ := Matrix.dftMatrix 3
    let C : Matrix (Fin 3) (Fin 3) ℂ := Q * diagonal (fun k ↦ (lam k : ℂ)) * Qᴴ
    let Y : Matrix (Fin 2) (Fin 3) ℂ :=
      ((Matrix.of fun (_ : Fin 2) (k : Fin 3) ↦ ((Real.sqrt (s k) : ℝ) : ℂ)) * Qᴴ).map star
    let b₀ := binarySearchInit 10 s
    let θ_alg : ℝ := 1151 / 16
    C.PosDef ∧
      (∀ i : Fin 3, C i i = 1) ∧
      IsUnitaryEigenDecomp C Q lam ∧
      (∀ k : Fin 3, 0 < lam k) ∧
      decorrelatedSampleCov Q Y = s ∧
      (∀ k : Fin 3, 0 < s k) ∧
      (∀ fuel ≥ 3, algo1Bounded lam s 1 (1 / 1000) b₀ none fuel = some θ_alg) ∧
      |llfGrad lam s 1 θ_alg| < 1 / 1000 ∧
      singleGroupLLF 0 2 lam s 1 θ_alg < singleGroupLLF 0 2 lam s 1 0 ∧
      singleGroupLLF 0 2 lam s 1 0 < singleGroupLLF 0 2 lam s 1 (1 / 5) := by
  intro lam s Q C Y b₀ θ_alg
  obtain ⟨_, hlam_pos, hpd, hdiag, hdecomp, hs_eq⟩ := dftThree_default_s_witness lam
    (by simp [lam]; norm_num) (by simp [lam]) (by simp [lam]) (by simp [lam])
  have hbu : b₀.θ_u = 1151 / 10 := by
    simp [b₀, binarySearchInit_θ_u, Fin.sum_univ_three, s]; norm_num
  have hg0 : 0 < llfGrad lam s 1 0 := by
    simp [llfGrad_def, Fin.sum_univ_three, lam, s]; norm_num
  have hgu : llfGrad lam s 1 (1151 / 10) < 0 := by
    simp [llfGrad_def, Fin.sum_univ_three, lam, s]; norm_num
  have hgm0 : 0 < llfGrad lam s 1 (1151 / 20) := by
    simp [llfGrad_def, Fin.sum_univ_three, lam, s]; norm_num
  have hgm1 : llfGrad lam s 1 (3453 / 40) < 0 := by
    simp [llfGrad_def, Fin.sum_univ_three, lam, s]; norm_num
  have hgm2_abs : |llfGrad lam s 1 θ_alg| < 1 / 1000 := by
    dsimp [θ_alg]
    simp [llfGrad_def, Fin.sum_univ_three, lam, s]
    norm_num
  have halgo : ∀ fuel ≥ 3, algo1Bounded lam s 1 (1 / 1000) b₀ none fuel = some θ_alg := by
    intro fuel hfuel
    obtain ⟨f₀, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
    have h0_guard : llfGrad lam s 1 b₀.θ_l * llfGrad lam s 1 b₀.θ_u < 0 := by
      rw [binarySearchInit_θ_l, hbu]
      exact mul_neg_of_pos_of_neg hg0 hgu
    have h0_not_break : ¬ |llfGrad lam s 1 b₀.mid| < 1 / 1000 := by
      have hm : b₀.mid = 1151 / 20 := by
        rw [BinarySearchBracket.mid_def, binarySearchInit_θ_l, hbu]; norm_num
      rw [hm]
      have : |llfGrad lam s 1 (1151 / 20)| = llfGrad lam s 1 (1151 / 20) := abs_of_pos hgm0
      simp only [llfGrad_def, Fin.sum_univ_three, lam, s] at this ⊢
      norm_num
    have hb1 : binarySearchStep lam s 1 b₀ = ⟨1151 / 20, 1151 / 10⟩ := by
      have hm : b₀.mid = 1151 / 20 := by
        rw [BinarySearchBracket.mid_def, binarySearchInit_θ_l, hbu]; norm_num
      have hpos : 0 < llfGrad lam s 1 b₀.θ_l * llfGrad lam s 1 b₀.mid := by
        rw [binarySearchInit_θ_l, hm]
        exact mul_pos hg0 hgm0
      rw [binarySearchStep, ite_eq_left_of_eq_true _ _ (eq_true hpos), hm, hbu]
    let b₁ : BinarySearchBracket := ⟨1151 / 20, 1151 / 10⟩
    have h1_guard : llfGrad lam s 1 b₁.θ_l * llfGrad lam s 1 b₁.θ_u < 0 :=
      mul_neg_of_pos_of_neg hgm0 hgu
    have h1_not_break : ¬ |llfGrad lam s 1 b₁.mid| < 1 / 1000 := by
      have hm : b₁.mid = 3453 / 40 := by
        rw [BinarySearchBracket.mid_def]; norm_num [b₁]
      rw [hm]
      simp [llfGrad_def, Fin.sum_univ_three, lam, s]
      norm_num
    have hb2 : binarySearchStep lam s 1 b₁ = ⟨1151 / 20, 3453 / 40⟩ := by
      have hm : b₁.mid = 3453 / 40 := by
        rw [BinarySearchBracket.mid_def]; norm_num [b₁]
      have hnotpos : ¬ (0 < llfGrad lam s 1 b₁.θ_l * llfGrad lam s 1 b₁.mid) := by
        rw [hm]
        exact not_lt_of_ge (le_of_lt (mul_neg_of_pos_of_neg hgm0 hgm1))
      rw [binarySearchStep, ite_eq_right_of_eq_false _ _ (eq_false hnotpos), hm]
    let b₂ : BinarySearchBracket := ⟨1151 / 20, 3453 / 40⟩
    have h2_guard : llfGrad lam s 1 b₂.θ_l * llfGrad lam s 1 b₂.θ_u < 0 :=
      mul_neg_of_pos_of_neg hgm0 hgm1
    have h2_mid : b₂.mid = θ_alg := by
      rw [BinarySearchBracket.mid_def]; norm_num [b₂, θ_alg]
    have h2_break : |llfGrad lam s 1 b₂.mid| < 1 / 1000 := by
      rw [h2_mid]
      exact hgm2_abs
    rw [show f₀ + 3 = (f₀ + 2) + 1 by omega, algo1Bounded,
      ite_eq_left_of_eq_true _ _ (eq_true h0_guard)]
    dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false h0_not_break), hb1,
      show f₀ + 2 = (f₀ + 1) + 1 by omega, algo1Bounded,
      ite_eq_left_of_eq_true _ _ (eq_true h1_guard)]
    dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1_not_break), hb2, algo1Bounded,
      ite_eq_left_of_eq_true _ _ (eq_true h2_guard)]
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true h2_break), h2_mid]
  have hlam0 : lam 0 = 29 / 10 := rfl
  have hlam1 : lam 1 = 8 / 100 := rfl
  have hlam2 : lam 2 = 2 / 100 := rfl
  have hs0 : s 0 = 3 / 2 := rfl
  have hs1 : s 1 = 1 / 100 := rfl
  have hs2 : s 2 = 10 := rfl
  have hllf_alg_lt_zero : singleGroupLLF 0 2 lam s 1 θ_alg < singleGroupLLF 0 2 lam s 1 0 := by
    have he := Real.exp_one_lt_d9
    have h1 : 16 / 3 < Real.log (29 / 10 * θ_alg + 1) := by
      have hpow16 : Real.exp (16 : ℝ) < (29 / 10 * θ_alg + 1) ^ 3 := by
        have hexp16 : Real.exp 16 = (Real.exp 1) ^ 16 := by
          rw [← Real.exp_nat_mul]; norm_num
        have hcmp : (Real.exp 1) ^ 16 < (2.7182818286 : ℝ) ^ 16 :=
          pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by norm_num)
        rw [hexp16]
        dsimp [θ_alg]
        linarith [show (2.7182818286 : ℝ) ^ 16 < (29 / 10 * (1151 / 16) + 1) ^ 3 by norm_num]
      have hlog := Real.log_lt_log (Real.exp_pos 16) hpow16
      rw [Real.log_exp, Real.log_pow] at hlog
      linarith
    have h2 : 9 / 5 < Real.log (8 / 100 * θ_alg + 1) := by
      have hpow9 : Real.exp (9 : ℝ) < (8 / 100 * θ_alg + 1) ^ 5 := by
        have hexp9 : Real.exp 9 = (Real.exp 1) ^ 9 := by
          rw [← Real.exp_nat_mul]; norm_num
        have hcmp : (Real.exp 1) ^ 9 < (2.7182818286 : ℝ) ^ 9 :=
          pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by norm_num)
        rw [hexp9]
        dsimp [θ_alg]
        linarith [show (2.7182818286 : ℝ) ^ 9 < (8 / 100 * (1151 / 16) + 1) ^ 5 by norm_num]
      have hlog := Real.log_lt_log (Real.exp_pos 9) hpow9
      rw [Real.log_exp, Real.log_pow] at hlog
      linarith
    have h3 : 3 / 4 < Real.log (2 / 100 * θ_alg + 1) := by
      have hpow3 : Real.exp (3 : ℝ) < (2 / 100 * θ_alg + 1) ^ 4 := by
        have hexp3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
          rw [← Real.exp_nat_mul]; norm_num
        have hcmp : (Real.exp 1) ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
          pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by norm_num)
        rw [hexp3]
        dsimp [θ_alg]
        linarith [show (2.7182818286 : ℝ) ^ 3 < (2 / 100 * (1151 / 16) + 1) ^ 4 by norm_num]
      have hlog := Real.log_lt_log (Real.exp_pos 3) hpow3
      rw [Real.log_exp, Real.log_pow] at hlog
      linarith
    rw [singleGroupLLF_def, singleGroupLLF_def, Fin.sum_univ_three, Fin.sum_univ_three]
    rw [hlam0, hlam1, hlam2, hs0, hs1, hs2]
    dsimp only [θ_alg] at h1 h2 h3 ⊢
    simp only [mul_zero, zero_add, Real.log_one, div_one, Nat.cast_ofNat]
    linarith
  have hllf_zero_lt_pt2 :
      singleGroupLLF 0 2 lam s 1 0 < singleGroupLLF 0 2 lam s 1 (1 / 5) := by
    have hgt := Real.exp_one_gt_d9
    have hlog0 : Real.log (29 / 10 * (1 / 5) + 1) < 1 / 2 := by
      have hpow1 : (29 / 10 * (1 / 5 : ℝ) + 1) ^ 2 < Real.exp 1 := by
        linarith [show ((29 / 10 * (1 / 5 : ℝ) + 1) ^ 2 : ℝ) < 2.7182818283 by norm_num]
      have hlog := Real.log_lt_log (by positivity) hpow1
      rw [Real.log_exp, Real.log_pow] at hlog
      linarith
    have hlog1 : Real.log (8 / 100 * (1 / 5) + 1) ≤ 8 / 100 * (1 / 5) := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 100 * (1 / 5) + 1)]
    have hlog2 : Real.log (2 / 100 * (1 / 5) + 1) ≤ 2 / 100 * (1 / 5) := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 100 * (1 / 5) + 1)]
    rw [singleGroupLLF_def, singleGroupLLF_def, Fin.sum_univ_three, Fin.sum_univ_three]
    rw [hlam0, hlam1, hlam2, hs0, hs1, hs2]
    simp only [mul_zero, zero_add, Real.log_one, div_one, Nat.cast_ofNat]
    linarith
  exact ⟨hpd, hdiag, hdecomp, hlam_pos, hs_eq, dftThree_default_s_pos, halgo, hgm2_abs,
    hllf_alg_lt_zero, hllf_zero_lt_pt2⟩

end BinarySearchAlgorithm

end Papers.arxiv_2211_03677
