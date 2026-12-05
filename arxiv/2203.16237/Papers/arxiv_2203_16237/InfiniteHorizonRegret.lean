module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aren Karapetyan, Andrea Iannelli, John
   Lygeros, "On the Regret of $\mathcal{H}_{\infty}$ Control", arXiv:2203.16237,
   https://arxiv.org/abs/2203.16237. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16237.InfiniteHorizonRegretCost

import Mathlib.Algebra.Order.Star.Real

/-!
# Infinite-Horizon Dynamic Regret Bound for $\mathcal{H}_{\infty}$ Control (Theorem 1)

Formalizes the disturbance-reality gap $\Delta w = w - w^\star$, the exact seven-term series
decomposition of infinite-horizon dynamic regret $\mathcal{R}(\mathcal{H}_\infty, w)$, and
Theorem 1 (, `main.tex:336-416`) of Aren Karapetyan, Andrea Iannelli, and
John Lygeros, *On the Regret of $\mathcal{H}_{\infty}$ Control* (`arXiv:2203.16237`).

## Source correspondence

- `main.tex:336-340`: disturbance-reality gap
  $\Delta w := w - w^\star$.
- `main.tex:361-369`: seven-term series expansion of $\mathcal{R}(\mathcal{H}_\infty, w)$ around
  the saddle-point worst-case disturbance $w^\star$.
- `main.tex:342-416`: Theorem 1 quadratic regret bound
  $\mathcal{R}(\mathcal{H}_\infty, w) \le k_1 \|\Delta w\| + k_2 \|\Delta w\|^2$ with explicit
  constants $k_1, k_2 \ge 0$.
-/

public section

namespace Papers.arxiv_2203_16237

open Filter Matrix
open scoped Topology InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### Disturbance-reality gap $\Delta w = w - w^\star$ and regret constants -/

section DisturbanceGap

variable {n : Type*}

/-- The infinite-horizon disturbance-reality gap $\Delta w_t = w_t - w^\star_t$
(`main.tex:338`). -/
def disturbanceGapInf (w wStar : ℕ → n → ℝ) (t : ℕ) : n → ℝ :=
  w t - wStar t

/-- Definitional formula for `disturbanceGapInf`. -/
theorem disturbanceGapInf_def (w wStar : ℕ → n → ℝ) :
    disturbanceGapInf w wStar = fun t ↦ w t - wStar t := by
  unfold disturbanceGapInf
  rfl

/-- Pointwise evaluation of `disturbanceGapInf`. -/
@[simp]
lemma disturbanceGapInf_apply (w wStar : ℕ → n → ℝ) (t : ℕ) :
    disturbanceGapInf w wStar t = w t - wStar t := by
  unfold disturbanceGapInf
  rfl

/-- If both $w$ and $w^\star$ belong to $\mathcal{L}_2$, then $\Delta w \in \mathcal{L}_2$. -/
theorem isL2Signal_disturbanceGapInf [Fintype n] {w wStar : ℕ → n → ℝ}
    (hw : IsL2Signal w) (hwStar : IsL2Signal wStar) :
    IsL2Signal (disturbanceGapInf w wStar) :=
  hw.sub hwStar

/-- Nonnegativity of `hinfRegretK1` under standard parameter conditions. -/
theorem hinfRegretK1_nonneg [Fintype n] [DecidableEq n] (PInf P H : Matrix n n ℝ)
    {c lamBar lam X : ℝ} (hc : 0 ≤ c) (hlamBar0 : 0 ≤ lamBar) (hlamBar1 : lamBar < 1)
    (hX : 0 ≤ X) :
    0 ≤ hinfRegretK1 PInf P H c lamBar lam X := by
  have h1 : 0 < 1 - lamBar := sub_pos.mpr hlamBar1
  rw [hinfRegretK1_def]
  positivity

/-- Nonnegativity of `hinfRegretK2`. -/
theorem hinfRegretK2_nonneg [Fintype n] [DecidableEq n] (PInf P H : Matrix n n ℝ)
    {c lam : ℝ} :
    0 ≤ hinfRegretK2 PInf P H c lam := by
  rw [hinfRegretK2_def]
  positivity

end DisturbanceGap

/-! ### Private algebraic, spectral, and $\ell_2$ tail helpers -/

section PrivateHelpers

private lemma dotProduct_self_nonneg' {n : Type*} [Fintype n] (x : n → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simpa only [dotProduct] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

private lemma isSymm_lqrQuadCoupling {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef) : (lqrQuadCoupling B R P).IsSymm := by
  have hSinv : (Matrix.lqrControlHessian B R P)⁻¹.IsSymm :=
    (Matrix.posDef_inv_lqrControlHessian B hR hP).isHermitian.isSymm
  rw [lqrQuadCoupling_def, IsSymm, transpose_mul, transpose_mul, transpose_transpose,
    hSinv.eq, Matrix.mul_assoc]

private lemma l2_opNorm_transpose {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    ‖Mᵀ‖ = ‖M‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

private lemma tendsto_finset_sum_atTop {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) (f : ι → ℕ → α) (g : ι → α)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isSymm_add_dotProduct_mulVec_add {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) (x y : n → ℝ) :
    (x + y) ⬝ᵥ (M *ᵥ (x + y)) =
      x ⬝ᵥ (M *ᵥ x) + 2 * (x ⬝ᵥ (M *ᵥ y)) + y ⬝ᵥ (M *ᵥ y) := by
  have hsymm : y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
    rw [dotProduct_mulVec]; conv_lhs => rw [← hM.eq]; rw [vecMul_transpose, dotProduct_comm]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsymm]; ring

private lemma div_one_sub_le_div_one_sub {x y : ℝ} (hxy : x ≤ y) (hy1 : y < 1) :
    x / (1 - x) ≤ y / (1 - y) := by
  have h1x : 0 < 1 - x := by linarith
  have h1y : 0 < 1 - y := by linarith
  rw [div_le_div_iff₀ h1x h1y]; nlinarith

private lemma tsum_geom_succ {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (∑' j : ℕ, r ^ (j + 1)) = r / (1 - r) := by
  have hpow : (fun j : ℕ ↦ r ^ (j + 1)) = fun j : ℕ ↦ r * r ^ j := funext fun j ↦ pow_succ' _ _
  rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one hr.1.le hr.2, div_eq_mul_inv]

private lemma sum_range_add_eq_sum_Ico {α : Type*} [AddCommMonoid α] (f : ℕ → α) {i N : ℕ}
    (hiN : i ≤ N) : ∑ k ∈ Finset.range (N - i), f (i + k) = ∑ j ∈ Finset.Ico i N, f j :=
  Finset.sum_bij (fun k _ ↦ i + k)
    (fun k hk ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_right i k, by
      have := Finset.mem_range.mp hk; omega⟩)
    (fun _ _ _ _ h ↦ Nat.add_left_cancel h)
    (fun j hj ↦ ⟨j - i, Finset.mem_range.mpr (by rcases Finset.mem_Ico.mp hj with ⟨_, _⟩; omega),
      Nat.add_sub_of_le (Finset.mem_Ico.mp hj).1⟩)
    (fun _ _ ↦ rfl)

private lemma costToGoLinearInf_add {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (P : Matrix n n ℝ) {K : Matrix m n ℝ}
    (hF : (A - B * K).IsSchurStable) {u v : ℕ → n → ℝ} (hu : IsL2Signal u) (hv : IsL2Signal v)
    (i : ℕ) :
    costToGoLinearInf A B P K (u + v) i =
      costToGoLinearInf A B P K u i + costToGoLinearInf A B P K v i := by
  rw [costToGoLinearInf_def, costToGoLinearInf_def, costToGoLinearInf_def, ← smul_add]
  congr 1
  rw [← (summable_costToGoLinearInf A B P hF hu i).tsum_add
    (summable_costToGoLinearInf A B P hF hv i)]
  exact tsum_congr fun j ↦ by simp only [Pi.add_apply, mulVec_add]

private lemma offlineGInf_add {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ)
    (hF : (A - B * Matrix.lqrGain A B R P).IsSchurStable) {u v : ℕ → n → ℝ}
    (hu : IsL2Signal u) (hv : IsL2Signal v) (i : ℕ) :
    offlineGInf A B R P (u + v) i = offlineGInf A B R P u i + offlineGInf A B R P v i := by
  rw [offlineGInf_def, offlineGInf_def, offlineGInf_def,
    ← (summable_offlineGInf A B R P hF hu i).tsum_add
      (summable_offlineGInf A B R P hF hv i)]
  exact tsum_congr fun j ↦ by simp only [Pi.add_apply, mulVec_add]

private lemma sum_sqrt_dotProduct_mul_le {n : Type*} [Fintype n] (T : ℕ) (u v : ℕ → n → ℝ) :
    ∑ i ∈ Finset.range T, √(u i ⬝ᵥ u i) * √(v i ⬝ᵥ v i) ≤ finL2Norm T u * finL2Norm T v := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T)
    (fun i ↦ √(u i ⬝ᵥ u i)) (fun i ↦ √(v i ⬝ᵥ v i))
  have hsu : ∑ i ∈ Finset.range T, √(u i ⬝ᵥ u i) ^ 2 = ∑ i ∈ Finset.range T, u i ⬝ᵥ u i :=
    Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (dotProduct_self_nonneg' (u i))
  have hsv : ∑ i ∈ Finset.range T, √(v i ⬝ᵥ v i) ^ 2 = ∑ i ∈ Finset.range T, v i ⬝ᵥ v i :=
    Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (dotProduct_self_nonneg' (v i))
  rw [hsu, hsv] at hcs
  rw [finL2Norm_def T u, finL2Norm_def T v,
    ← Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ dotProduct_self_nonneg' (u i))]
  exact Real.le_sqrt_of_sq_le hcs

private lemma abs_sum_dotProduct_matrix_const_le {n : Type*} [Fintype n] [DecidableEq n]
    (T : ℕ) (M : Matrix n n ℝ) (u v : ℕ → n → ℝ) :
    |∑ i ∈ Finset.range T, u i ⬝ᵥ (M *ᵥ v i)| ≤ ‖M‖ * finL2Norm T u * finL2Norm T v := by
  have h1 : |∑ i ∈ Finset.range T, u i ⬝ᵥ (M *ᵥ v i)| ≤
      ‖M‖ * ∑ i ∈ Finset.range T, √(u i ⬝ᵥ u i) * √(v i ⬝ᵥ v i) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    exact (abs_dotProduct_mulVec_le M (u i) (v i)).trans_eq (mul_assoc _ _ _)
  exact (h1.trans (mul_le_mul_of_nonneg_left (sum_sqrt_dotProduct_mul_le T u v)
    (norm_nonneg M))).trans_eq (by ring)

private lemma abs_sum_initial_linear_le {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (P : Matrix n n ℝ) (K : Matrix m n ℝ)
    (x₀ : n → ℝ) (z : ℕ → n → ℝ) (hz : IsL2Signal z) {c lam : ℝ} (hc : 1 < c)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hbound : ∀ k ≥ 1, ‖(A - B * K) ^ k‖ ≤ c * lam ^ k)
    (T : ℕ) :
    |∑ i ∈ Finset.range T,
        2 * (x₀ ⬝ᵥ ((((A - B * K)ᵀ) ^ (i + 1)) *ᵥ (P *ᵥ z i)))| ≤
      2 * c * ‖P‖ * (lam / (1 - lam)) * √(x₀ ⬝ᵥ x₀) * infL2Norm z := by
  let F := A - B * K
  have h1_lam : 0 < 1 - lam := by linarith [hlam.2]
  have hstep : ∀ i : ℕ, |2 * (x₀ ⬝ᵥ (((Fᵀ) ^ (i + 1)) *ᵥ (P *ᵥ z i)))| ≤
      2 * c * ‖P‖ * √(x₀ ⬝ᵥ x₀) * (lam ^ (i + 1) * √(z i ⬝ᵥ z i)) := fun i ↦ by
    have hFT : ‖(Fᵀ) ^ (i + 1)‖ ≤ c * lam ^ (i + 1) := by
      rw [← Matrix.transpose_pow, l2_opNorm_transpose]; exact hbound (i + 1) (by omega)
    have hmat : ‖((Fᵀ) ^ (i + 1)) * P‖ ≤ c * lam ^ (i + 1) * ‖P‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hFT (norm_nonneg P))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mulVec_mulVec]
    calc 2 * |x₀ ⬝ᵥ ((((Fᵀ) ^ (i + 1)) * P) *ᵥ z i)|
        ≤ 2 * (‖((Fᵀ) ^ (i + 1)) * P‖ * √(x₀ ⬝ᵥ x₀) * √(z i ⬝ᵥ z i)) :=
          mul_le_mul_of_nonneg_left (abs_dotProduct_mulVec_le _ x₀ (z i)) (by norm_num)
      _ ≤ 2 * ((c * lam ^ (i + 1) * ‖P‖) * √(x₀ ⬝ᵥ x₀) * √(z i ⬝ᵥ z i)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hmat (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
            (by norm_num)
      _ = 2 * c * ‖P‖ * √(x₀ ⬝ᵥ x₀) * (lam ^ (i + 1) * √(z i ⬝ᵥ z i)) := by ring
  have hsum_le : |∑ i ∈ Finset.range T, 2 * (x₀ ⬝ᵥ (((Fᵀ) ^ (i + 1)) *ᵥ (P *ᵥ z i)))| ≤
      2 * c * ‖P‖ * √(x₀ ⬝ᵥ x₀) * ∑ i ∈ Finset.range T, lam ^ (i + 1) * √(z i ⬝ᵥ z i) := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hstep i)
  have hcs_sq : (∑ i ∈ Finset.range T, lam ^ (i + 1) * √(z i ⬝ᵥ z i)) ^ 2 ≤
      ((lam / (1 - lam)) * infL2Norm z) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T)
      (fun i ↦ lam ^ (i + 1)) (fun i ↦ √(z i ⬝ᵥ z i))
    have hgz : ∑ i ∈ Finset.range T, √(z i ⬝ᵥ z i) ^ 2 = finL2Norm T z ^ 2 := by
      rw [finL2Norm_sq T z]
      exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (dotProduct_self_nonneg' (z i))
    have hlam2 : ∑ i ∈ Finset.range T, (lam ^ (i + 1)) ^ 2 ≤ (lam / (1 - lam)) ^ 2 := by
      have heq : ∑ i ∈ Finset.range T, (lam ^ (i + 1)) ^ 2 =
          lam ^ 2 * ∑ i ∈ Finset.range T, (lam ^ 2) ^ i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hgeom : ∑ i ∈ Finset.range T, (lam ^ 2) ^ i ≤ (1 - lam ^ 2)⁻¹ :=
        ((summable_geometric_of_lt_one (sq_nonneg lam) (by nlinarith [hlam.1, hlam.2])).sum_le_tsum
          (Finset.range T) fun _ _ ↦ by positivity).trans_eq
            (tsum_geometric_of_lt_one (sq_nonneg lam) (by nlinarith [hlam.1, hlam.2]))
      have hden : lam ^ 2 * (1 - lam ^ 2)⁻¹ ≤ (lam / (1 - lam)) ^ 2 := by
        rw [← div_eq_mul_inv, div_pow, div_le_div_iff₀ (by nlinarith [hlam.1, hlam.2])
          (sq_pos_of_pos h1_lam)]
        exact mul_le_mul_of_nonneg_left
          (by nlinarith [hlam.1, hlam.2] : (1 - lam) ^ 2 ≤ 1 - lam ^ 2) (sq_nonneg lam)
      exact (heq ▸ mul_le_mul_of_nonneg_left hgeom (sq_nonneg lam)).trans hden
    rw [hgz] at hcs
    have hfz : finL2Norm T z ^ 2 ≤ infL2Norm z ^ 2 :=
      pow_le_pow_left₀ (finL2Norm_nonneg T z) (finL2Norm_le_infL2Norm_of_isL2Signal hz T) 2
    calc (∑ i ∈ Finset.range T, lam ^ (i + 1) * √(z i ⬝ᵥ z i)) ^ 2
        ≤ (∑ i ∈ Finset.range T, (lam ^ (i + 1)) ^ 2) * finL2Norm T z ^ 2 := hcs
      _ ≤ (lam / (1 - lam)) ^ 2 * infL2Norm z ^ 2 :=
          mul_le_mul hlam2 hfz (sq_nonneg _) (sq_nonneg _)
      _ = ((lam / (1 - lam)) * infL2Norm z) ^ 2 := by ring
  have hcs_lin : ∑ i ∈ Finset.range T, lam ^ (i + 1) * √(z i ⬝ᵥ z i) ≤
      (lam / (1 - lam)) * infL2Norm z := by
    have hlhs : 0 ≤ ∑ i ∈ Finset.range T, lam ^ (i + 1) * √(z i ⬝ᵥ z i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg hlam.1.le _) (Real.sqrt_nonneg _)
    have hrhs : 0 ≤ (lam / (1 - lam)) * infL2Norm z :=
      mul_nonneg (div_nonneg hlam.1.le h1_lam.le) (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq hlhs, ← Real.sqrt_sq hrhs]
    exact Real.sqrt_le_sqrt hcs_sq
  calc |∑ i ∈ Finset.range T, 2 * (x₀ ⬝ᵥ (((Fᵀ) ^ (i + 1)) *ᵥ (P *ᵥ z i)))|
      ≤ 2 * c * ‖P‖ * √(x₀ ⬝ᵥ x₀) * ∑ i ∈ Finset.range T, lam ^ (i + 1) * √(z i ⬝ᵥ z i) :=
        hsum_le
    _ ≤ 2 * c * ‖P‖ * √(x₀ ⬝ᵥ x₀) * ((lam / (1 - lam)) * infL2Norm z) :=
        mul_le_mul_of_nonneg_left hcs_lin
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (norm_nonneg P))
            (Real.sqrt_nonneg _))
    _ = 2 * c * ‖P‖ * (lam / (1 - lam)) * √(x₀ ⬝ᵥ x₀) * infL2Norm z := by ring

private lemma abs_sum_costToGoLinearInf_inner_le {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (P : Matrix n n ℝ) {K : Matrix m n ℝ}
    (hF : (A - B * K).IsSchurStable) {u z : ℕ → n → ℝ} (hu : IsL2Signal u) (hz : IsL2Signal z)
    {c lam : ℝ} (hc : 1 < c) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hbound : ∀ k ≥ 1, ‖(A - B * K) ^ k‖ ≤ c * lam ^ k) (T : ℕ) :
    |∑ i ∈ Finset.range T, u i ⬝ᵥ costToGoLinearInf A B P K z (i + 1)| ≤
      2 * c * ‖P‖ * (lam / (1 - lam)) * infL2Norm u * infL2Norm z := by
  let F := A - B * K
  obtain ⟨normP, hnormP⟩ : ∃ r : ℝ, r = ‖P‖ := ⟨‖P‖, rfl⟩
  have hnormP_nn : 0 ≤ normP := hnormP ▸ norm_nonneg P
  let M : ℕ → Matrix n n ℝ := fun k ↦ ((Fᵀ) ^ (k + 1)) * P
  let zS : ℕ → n → ℝ := fun t ↦ z (t + 1)
  let Vtrunc : ℕ → ℕ → n → ℝ := fun N i ↦
    (2 : ℝ) • ∑ j ∈ Finset.Ico i N, M (j - i) *ᵥ zS j
  have hlim_v : ∀ i : ℕ, Tendsto (fun N : ℕ ↦ Vtrunc N i) atTop
      (𝓝 (costToGoLinearInf A B P K z (i + 1))) := fun i ↦ by
    rw [costToGoLinearInf_def]
    have hlim :=
      ((summable_costToGoLinearInf A B P hF hz (i + 1)).hasSum.tendsto_sum_nat).const_smul (2 : ℝ)
    have hsub : Tendsto (fun N : ℕ ↦ N - i) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + i, fun N hN ↦ by omega⟩
    refine (hlim.comp hsub).congr' ?_
    filter_upwards [eventually_ge_atTop i] with N hNi
    dsimp only [Function.comp_apply, Vtrunc, M, zS, F]
    congr 1
    have hsum_eq := sum_range_add_eq_sum_Ico
      (fun j ↦ ((A - B * K)ᵀ ^ (j - i + 1)) *ᵥ (P *ᵥ z (j + 1))) hNi
    simp only [mulVec_mulVec] at hsum_eq ⊢
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hsum_eq
    rw [show i + k - i + 1 = k + 1 by omega, show i + k + 1 = i + 1 + k by omega]
  have hlim_sum : Tendsto (fun N : ℕ ↦ |∑ i ∈ Finset.range T, u i ⬝ᵥ Vtrunc N i|) atTop
      (𝓝 |∑ i ∈ Finset.range T, u i ⬝ᵥ costToGoLinearInf A B P K z (i + 1)|) :=
    (tendsto_finset_sum_atTop (Finset.range T) (fun i N ↦ u i ⬝ᵥ Vtrunc N i)
      (fun i ↦ u i ⬝ᵥ costToGoLinearInf A B P K z (i + 1)) fun i _ ↦
      ((continuous_const.dotProduct continuous_id).tendsto _).comp (hlim_v i)).abs
  refine le_of_tendsto hlim_sum (eventually_atTop.mpr ⟨T, fun N hNT ↦ ?_⟩)
  have hMN : ∑ k ∈ Finset.range N, ‖M k‖ ≤ (c * normP) * (lam / (1 - lam)) := by
    have hFT : ∀ k : ℕ, ‖M k‖ ≤ (c * normP) * lam ^ (k + 1) := fun k ↦ by
      have hk : ‖(Fᵀ) ^ (k + 1)‖ ≤ c * lam ^ (k + 1) := by
        rw [← Matrix.transpose_pow, l2_opNorm_transpose]; exact hbound (k + 1) (by omega)
      exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg P))).trans_eq
        (by rw [← hnormP]; ring)
    have hgeom1 : Summable (fun k : ℕ ↦ lam ^ (k + 1)) :=
      (summable_geometric_of_lt_one hlam.1.le hlam.2).comp_injective (add_left_injective 1)
    calc ∑ k ∈ Finset.range N, ‖M k‖ ≤ ∑ k ∈ Finset.range N, (c * normP) * lam ^ (k + 1) :=
          Finset.sum_le_sum fun k _ ↦ hFT k
      _ = (c * normP) * ∑ k ∈ Finset.range N, lam ^ (k + 1) := by rw [← Finset.mul_sum]
      _ ≤ (c * normP) * (lam / (1 - lam)) :=
          mul_le_mul_of_nonneg_left
            ((hgeom1.sum_le_tsum (Finset.range N) fun _ _ ↦ pow_nonneg hlam.1.le _).trans_eq
              (tsum_geom_succ hlam)) (mul_nonneg (by linarith) hnormP_nn)
  let uN : ℕ → n → ℝ := fun i ↦ if i < T then u i else 0
  have hrew : ∑ i ∈ Finset.range T, u i ⬝ᵥ Vtrunc N i =
      2 * ∑ i ∈ Finset.range N, uN i ⬝ᵥ (∑ j ∈ Finset.Ico i N, M (j - i) *ᵥ zS j) := by
    rw [← Finset.sum_range_add_sum_Ico _ hNT]
    have htail : ∑ i ∈ Finset.Ico T N, uN i ⬝ᵥ (∑ j ∈ Finset.Ico i N, M (j - i) *ᵥ zS j) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [uN, not_lt.mpr (Finset.mem_Ico.mp hi).1]
    rw [htail, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [uN, Finset.mem_range.mp hi, ↓reduceIte, Vtrunc, dotProduct_smul, smul_eq_mul]
  have huN_le : finL2Norm N uN ≤ infL2Norm u := by
    have h1 : finL2Norm N uN ≤ finL2Norm T u := by
      rw [finL2Norm_def N uN, finL2Norm_def T u]; refine Real.sqrt_le_sqrt ?_
      rw [← Finset.sum_range_add_sum_Ico _ hNT]
      have hz0 : ∑ i ∈ Finset.Ico T N, uN i ⬝ᵥ uN i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [uN, not_lt.mpr (Finset.mem_Ico.mp hi).1]
      rw [hz0, add_zero]
      exact (Finset.sum_congr rfl fun i hi ↦ by
        simp only [uN, Finset.mem_range.mp hi, ↓reduceIte]).le
    exact h1.trans (finL2Norm_le_infL2Norm_of_isL2Signal hu T)
  have hzS_le : finL2Norm N zS ≤ infL2Norm z := by
    have h1 : finL2Norm N zS ≤ finL2Norm (N + 1) z := by
      rw [finL2Norm_def N zS, finL2Norm_def (N + 1) z]; refine Real.sqrt_le_sqrt ?_
      rw [Finset.sum_range_succ']; exact le_add_of_nonneg_right (dotProduct_self_nonneg' _)
    exact h1.trans (finL2Norm_le_infL2Norm_of_isL2Signal hz (N + 1))
  rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← hnormP]
  calc 2 * |∑ i ∈ Finset.range N, uN i ⬝ᵥ (∑ j ∈ Finset.Ico i N, M (j - i) *ᵥ zS j)|
      ≤ 2 * ((∑ k ∈ Finset.range N, ‖M k‖) * finL2Norm N uN * finL2Norm N zS) :=
        mul_le_mul_of_nonneg_left (abs_sum_upperBlockToeplitz_le N M uN zS) (by norm_num)
    _ ≤ 2 * (((c * normP) * (lam / (1 - lam))) * infL2Norm u * infL2Norm z) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hMN huN_le (finL2Norm_nonneg _ _)
          (mul_nonneg (mul_nonneg (by linarith) hnormP_nn)
            (div_nonneg hlam.1.le (by linarith [hlam.2]))))
          hzS_le (finL2Norm_nonneg _ _)
          (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hnormP_nn)
            (div_nonneg hlam.1.le (by linarith [hlam.2]))) (Real.sqrt_nonneg _)))
          (by norm_num)
    _ = 2 * c * normP * (lam / (1 - lam)) * infL2Norm u * infL2Norm z := by ring

end PrivateHelpers

/-! ### Exact seven-term series decomposition and Theorem 1 -/

section InfiniteHorizonRegretBounds

variable {n m p : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- **Seven-term disturbance-reality gap expansion (`main.tex:361-369`)**: for any stabilizing
$\mathcal{H}_\infty$ ARE solution $(M, \gamma)$, stabilizing LQR DARE solution $P$, and
disturbance $w \in \mathcal{L}_2$, the infinite-horizon dynamic regret
$\mathcal{R}(\mathcal{H}_\infty, w)$ equals the limit as $T \to \infty$ of the partial sums of
$(a_i + b_i + c_i + d_i + e_i + f_i + g_i)$ expanded around $w^\star$ with
$\Delta w = w - w^\star$. -/
theorem infDynamicRegret_hinf_seven_term_tendsto [Fintype p] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QT P : Matrix n n ℝ} {C : Matrix p n ℝ}
    {γ : ℝ} {M : Matrix n n ℝ}
    (hQ : Q = Cᵀ * C) (hR : R.PosDef) (hQT : QT.PosSemidef) (hdet : Matrix.IsDetectable A C)
    (hP : Matrix.IsStabilizingDARE A B Q R P) (hARE : IsHInfStabilizingARE A B Q R γ M)
    (x₀ : n → ℝ) {w : ℕ → n → ℝ} (hw : IsL2Signal w) :
    let wStar := hinfWorstDisturbanceInf A B R γ M x₀
    let dw := disturbanceGapInf w wStar
    let KInf := hinfFeedbackGain A B R γ M
    let K := Matrix.lqrGain A B R P
    let FInf := A - B * KInf
    let F := A - B * K
    let PInf := Matrix.steinSeries FInf (Q + KInfᵀ * R * KInf)
    let vInf := costToGoLinearInf A B PInf KInf
    let v := costToGoLinearInf A B P K
    let G := offlineGInf A B R P
    let H := lqrQuadCoupling B R P
    let uInf := policyControl A B x₀ (staticFeedbackPolicy KInf) w
    Tendsto (fun T : ℕ ↦ ∑ i ∈ Finset.range T,
      (2 * (x₀ ⬝ᵥ (((FInfᵀ) ^ (i + 1)) *ᵥ (PInf *ᵥ dw i) -
            ((Fᵀ) ^ (i + 1)) *ᵥ (P *ᵥ dw i))) +
        wStar i ⬝ᵥ (vInf dw (i + 1) - v dw (i + 1)) +
        dw i ⬝ᵥ (vInf w (i + 1) - v w (i + 1)) +
        dw i ⬝ᵥ ((PInf - P) *ᵥ dw i) +
        2 * (dw i ⬝ᵥ ((PInf - P) *ᵥ wStar i)) +
        G dw i ⬝ᵥ (H *ᵥ G dw i) +
        2 * (G dw i ⬝ᵥ (H *ᵥ G wStar i)))) atTop
      (𝓝 (infDynamicRegret A B Q R QT x₀ uInf w)) := by
  intro wStar dw KInf K FInf F PInf vInf v G H uInf
  rcases Matrix.isStabilizingDARE_iff.mp hP with ⟨hP_psd, _, hF⟩
  have hFInf : FInf.IsSchurStable :=
    isSchurStable_hinfClosedLoop_of_isDetectable hARE hQ hR hdet
  have hQpsd : Q.PosSemidef := by
    let := Classical.decEq p
    rw [hQ]; rw [← conjTranspose_eq_transpose_of_trivial]
    simpa only [Matrix.mul_one] using Matrix.PosSemidef.one.conjTranspose_mul_mul_same C
  have hQsymm : Q.IsSymm := hQpsd.isHermitian.isSymm
  have hRsymm : R.IsSymm := hR.isHermitian.isSymm
  have hQTsymm : QT.IsSymm := hQT.isHermitian.isSymm
  have hKInf_symm : (Q + KInfᵀ * R * KInf).IsSymm := by
    refine hQsymm.add ?_
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hRsymm.eq, Matrix.mul_assoc]
  have hPInf_symm : PInf.IsSymm := hFInf.isSymm_steinSeries hKInf_symm
  have hPsymm : (PInf - P).IsSymm := hPInf_symm.sub hP_psd.isHermitian.isSymm
  have hHsymm : H.IsSymm := isSymm_lqrQuadCoupling B hR hP_psd
  have hwStar : IsL2Signal wStar := isL2Signal_hinfWorstDisturbanceInf hARE x₀
  have hdw : IsL2Signal dw := isL2Signal_disturbanceGapInf hw hwStar
  have hw_split : w = wStar + dw := by funext t; simp [dw, disturbanceGapInf]
  have hregret_w : infDynamicRegret A B Q R QT x₀ uInf w =
      x₀ ⬝ᵥ ((PInf - P) *ᵥ x₀) + x₀ ⬝ᵥ (vInf w 0 - v w 0) +
        (costToGoConstInf A B PInf KInf w 0 - offlineCostToGoConstInf A B R P w 0) := by
    rw [infDynamicRegret_eq_infHorizonCost_sub A B hQ hR hQT hdet hP hFInf x₀ hw,
      infHorizonCost_staticFeedback_eq_quadratic A B hQsymm hRsymm hQTsymm hFInf x₀ hw,
      infHorizonCost_offlineOptimalControl_eq_quadratic A B hR hP x₀ hw]
    dsimp only [PInf, vInf, v]
    rw [sub_mulVec, dotProduct_sub, dotProduct_sub]; ring
  have hregret_wStar :
      0 = x₀ ⬝ᵥ ((PInf - P) *ᵥ x₀) + x₀ ⬝ᵥ (vInf wStar 0 - v wStar 0) +
        (costToGoConstInf A B PInf KInf wStar 0 - offlineCostToGoConstInf A B R P wStar 0) := by
    have h0 := infDynamicRegret_hinf_worstDisturbance hARE hQ hR hQT hdet x₀
    rw [infDynamicRegret_eq_infHorizonCost_sub A B hQ hR hQT hdet hP hFInf x₀ hwStar,
      infHorizonCost_staticFeedback_eq_quadratic A B hQsymm hRsymm hQTsymm hFInf x₀ hwStar,
      infHorizonCost_offlineOptimalControl_eq_quadratic A B hR hP x₀ hwStar] at h0
    dsimp only [PInf, vInf, v]
    rw [sub_mulVec, dotProduct_sub, dotProduct_sub]
    linarith
  have hvInf_diff : vInf w 0 - vInf wStar 0 = vInf dw 0 := by
    have hadd := costToGoLinearInf_add A B PInf hFInf hwStar hdw 0
    rw [← hw_split] at hadd; dsimp only [vInf, KInf, PInf]; rw [hadd]; abel
  have hv_diff : v w 0 - v wStar 0 = v dw 0 := by
    have hadd := costToGoLinearInf_add A B P hF hwStar hdw 0
    rw [← hw_split] at hadd; dsimp only [v, K]; rw [hadd]; abel
  have ha_lim : Tendsto
      (fun T : ℕ ↦ ∑ i ∈ Finset.range T,
        2 * (x₀ ⬝ᵥ (((FInfᵀ) ^ (i + 1)) *ᵥ (PInf *ᵥ dw i) -
          ((Fᵀ) ^ (i + 1)) *ᵥ (P *ᵥ dw i))))
      atTop (𝓝 (x₀ ⬝ᵥ (vInf dw 0 - v dw 0))) := by
    have hs1 : Tendsto (fun T : ℕ ↦ ∑ i ∈ Finset.range T,
        ((FInfᵀ) ^ (i + 1)) *ᵥ (PInf *ᵥ dw i)) atTop
        (𝓝 (∑' i : ℕ, ((FInfᵀ) ^ (i + 1)) *ᵥ (PInf *ᵥ dw i))) := by
      simpa only [zero_add] using
        (summable_costToGoLinearInf A B PInf hFInf hdw 0).hasSum.tendsto_sum_nat
    have hs2 : Tendsto (fun T : ℕ ↦ ∑ i ∈ Finset.range T,
        ((Fᵀ) ^ (i + 1)) *ᵥ (P *ᵥ dw i)) atTop
        (𝓝 (∑' i : ℕ, ((Fᵀ) ^ (i + 1)) *ᵥ (P *ᵥ dw i))) := by
      simpa only [zero_add] using (summable_costToGoLinearInf A B P hF hdw 0).hasSum.tendsto_sum_nat
    have hdot := ((Continuous.dotProduct (continuous_const : Continuous fun _ : n → ℝ ↦ x₀)
      continuous_id).tendsto _).comp ((hs1.sub hs2).const_smul (2 : ℝ))
    have hlim_eq : (2 : ℝ) • ((∑' i : ℕ, ((FInfᵀ) ^ (i + 1)) *ᵥ (PInf *ᵥ dw i)) -
        ∑' i : ℕ, ((Fᵀ) ^ (i + 1)) *ᵥ (P *ᵥ dw i)) = vInf dw 0 - v dw 0 := by
      simp only [vInf, v, costToGoLinearInf_def, zero_add, smul_sub]
      dsimp only [FInf, F]
    rw [hlim_eq] at hdot
    refine hdot.congr fun T ↦ ?_
    simp only [Function.comp_apply, id_eq, dotProduct_smul, smul_eq_mul, dotProduct_sub,
      dotProduct_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  have hb_lim : Tendsto
      (fun T : ℕ ↦ ∑ i ∈ Finset.range T,
        (wStar i ⬝ᵥ (vInf dw (i + 1) - v dw (i + 1)) +
          dw i ⬝ᵥ (vInf w (i + 1) - v w (i + 1)) +
          dw i ⬝ᵥ ((PInf - P) *ᵥ dw i) +
          2 * (dw i ⬝ᵥ ((PInf - P) *ᵥ wStar i)) +
          G dw i ⬝ᵥ (H *ᵥ G dw i) +
          2 * (G dw i ⬝ᵥ (H *ᵥ G wStar i))))
      atTop (𝓝 ((costToGoConstInf A B PInf KInf w 0 -
          offlineCostToGoConstInf A B R P w 0) -
        (costToGoConstInf A B PInf KInf wStar 0 -
          offlineCostToGoConstInf A B R P wStar 0))) := by
    have hc1 := (summable_costToGoConstInf A B PInf hFInf hw 0).hasSum.tendsto_sum_nat
    have hc2 := (summable_offlineCostToGoConstInf A B R P hF hw 0).hasSum.tendsto_sum_nat
    have hc3 := (summable_costToGoConstInf A B PInf hFInf hwStar 0).hasSum.tendsto_sum_nat
    have hc4 := (summable_offlineCostToGoConstInf A B R P hF hwStar 0).hasSum.tendsto_sum_nat
    rw [← costToGoConstInf_def A B PInf KInf w 0] at hc1
    rw [← offlineCostToGoConstInf_def A B R P w 0] at hc2
    rw [← costToGoConstInf_def A B PInf KInf wStar 0] at hc3
    rw [← offlineCostToGoConstInf_def A B R P wStar 0] at hc4
    have hdiff := (hc1.sub hc2).sub (hc3.sub hc4)
    refine hdiff.congr fun T ↦ ?_
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [zero_add]
    have hwi : w i = wStar i + dw i := by simp [hw_split]
    have hvInf_i : vInf w (i + 1) = vInf wStar (i + 1) + vInf dw (i + 1) := by
      simpa only [← hw_split] using costToGoLinearInf_add A B PInf hFInf hwStar hdw (i + 1)
    have hv_i : v w (i + 1) = v wStar (i + 1) + v dw (i + 1) := by
      simpa only [← hw_split] using costToGoLinearInf_add A B P hF hwStar hdw (i + 1)
    have hG_i : G w i = G wStar i + G dw i := by
      simpa only [← hw_split] using offlineGInf_add A B R P hF hwStar hdw i
    have hbc : (w i ⬝ᵥ vInf w (i + 1) - w i ⬝ᵥ v w (i + 1)) -
          (wStar i ⬝ᵥ vInf wStar (i + 1) - wStar i ⬝ᵥ v wStar (i + 1)) =
        wStar i ⬝ᵥ (vInf dw (i + 1) - v dw (i + 1)) +
          dw i ⬝ᵥ (vInf w (i + 1) - v w (i + 1)) := by
      rw [hwi, hvInf_i, hv_i]
      simp only [dotProduct_add, add_dotProduct, dotProduct_sub]
      ring
    have hde : (w i ⬝ᵥ (PInf *ᵥ w i) - w i ⬝ᵥ (P *ᵥ w i)) -
          (wStar i ⬝ᵥ (PInf *ᵥ wStar i) - wStar i ⬝ᵥ (P *ᵥ wStar i)) =
        dw i ⬝ᵥ ((PInf - P) *ᵥ dw i) + 2 * (dw i ⬝ᵥ ((PInf - P) *ᵥ wStar i)) := by
      have h1 : w i ⬝ᵥ (PInf *ᵥ w i) - w i ⬝ᵥ (P *ᵥ w i) = w i ⬝ᵥ ((PInf - P) *ᵥ w i) := by
        rw [sub_mulVec, dotProduct_sub]
      have h2 : wStar i ⬝ᵥ (PInf *ᵥ wStar i) - wStar i ⬝ᵥ (P *ᵥ wStar i) =
          wStar i ⬝ᵥ ((PInf - P) *ᵥ wStar i) := by
        rw [sub_mulVec, dotProduct_sub]
      rw [h1, h2, hwi, add_comm (wStar i) (dw i), isSymm_add_dotProduct_mulVec_add hPsymm]; ring
    have hfg : G w i ⬝ᵥ (H *ᵥ G w i) - G wStar i ⬝ᵥ (H *ᵥ G wStar i) =
        G dw i ⬝ᵥ (H *ᵥ G dw i) + 2 * (G dw i ⬝ᵥ (H *ᵥ G wStar i)) := by
      rw [hG_i, add_comm (G wStar i) (G dw i), isSymm_add_dotProduct_mulVec_add hHsymm]; ring
    linarith
  have htot := ha_lim.add hb_lim
  have htarget : x₀ ⬝ᵥ (vInf dw 0 - v dw 0) +
      ((costToGoConstInf A B PInf KInf w 0 - offlineCostToGoConstInf A B R P w 0) -
        (costToGoConstInf A B PInf KInf wStar 0 - offlineCostToGoConstInf A B R P wStar 0)) =
      infDynamicRegret A B Q R QT x₀ uInf w := by
    have hlin : x₀ ⬝ᵥ (vInf w 0 - v w 0) - x₀ ⬝ᵥ (vInf wStar 0 - v wStar 0) =
        x₀ ⬝ᵥ (vInf dw 0 - v dw 0) := by
      rw [dotProduct_sub, dotProduct_sub, dotProduct_sub, ← hvInf_diff, ← hv_diff]
      simp only [dotProduct_sub]; ring
    linarith
  rw [htarget] at htot
  refine htot.congr fun T ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Theorem 1 (, `main.tex:342-416`)**: given a stabilizing
$\mathcal{H}_\infty$ ARE solution $(\bar{\gamma}, M)$, detectability, and $X \ge 0$, there exists
$c > 1$ from Gelfand's formula such that $k_1, k_2 \ge 0$ and
$\mathcal{R}(\mathcal{H}_\infty, w) \le k_1 \|\Delta w\| + k_2 \|\Delta w\|^2$ uniformly for all
admissible $x_0$ with $\|w^\star\| = 1$, $\|x_0\| \le X$, and all $w \in \bar{\mathcal{L}}_2$. -/
theorem hinf_infiniteHorizon_regret_bound [Fintype p] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QT P : Matrix n n ℝ} {C : Matrix p n ℝ}
    {γ X : ℝ} {M : Matrix n n ℝ}
    (hQ : Q = Cᵀ * C) (hR : R.PosDef) (hQT : QT.PosSemidef) (hdet : Matrix.IsDetectable A C)
    (hP : Matrix.IsStabilizingDARE A B Q R P) (hARE : IsHInfStabilizingARE A B Q R γ M)
    (hX : 0 ≤ X) :
    let KInf := hinfFeedbackGain A B R γ M
    let K := Matrix.lqrGain A B R P
    let PInf := Matrix.steinSeries (A - B * KInf) (Q + KInfᵀ * R * KInf)
    let H := lqrQuadCoupling B R P
    let lamInf := (1 + (A - B * KInf).realSpectralRadius) / 2
    let lam := (1 + (A - B * K).realSpectralRadius) / 2
    let lamBar := max lamInf lam
    ∃ c > 1,
      let k₁ := hinfRegretK1 PInf P H c lamBar lam X
      let k₂ := hinfRegretK2 PInf P H c lam
      0 ≤ k₁ ∧ 0 ≤ k₂ ∧
        ∀ (x₀ : n → ℝ), UnitSphereL2 (hinfWorstDisturbanceInf A B R γ M x₀) →
          √(x₀ ⬝ᵥ x₀) ≤ X → ∀ {w : ℕ → n → ℝ}, UnitBallL2 w →
            let wStar := hinfWorstDisturbanceInf A B R γ M x₀
            let uInf := policyControl A B x₀ (staticFeedbackPolicy KInf) w
            infDynamicRegret A B Q R QT x₀ uInf w ≤
              k₁ * infL2Norm (disturbanceGapInf w wStar) +
                k₂ * infL2Norm (disturbanceGapInf w wStar) ^ 2 := by
  intro KInf K PInf H lamInf lam lamBar
  rcases Matrix.isStabilizingDARE_iff.mp hP with ⟨_, _, hF⟩
  have hFInf : (A - B * KInf).IsSchurStable :=
    isSchurStable_hinfClosedLoop_of_isDetectable hARE hQ hR hdet
  have hρInf : (A - B * KInf).realSpectralRadius < 1 :=
    (realSpectralRadius_lt_one_iff_isSchurStable _).mpr hFInf
  have hρ : (A - B * K).realSpectralRadius < 1 :=
    (realSpectralRadius_lt_one_iff_isSchurStable _).mpr hF
  obtain ⟨c, hc, hF_bd, hFInf_bd⟩ := exists_joint_gelfand_pow_bound hρ hρInf
  refine ⟨c, hc, ?_⟩
  intro k₁ k₂
  have hlamInf : lamInf ∈ Set.Ioo (0 : ℝ) 1 := gelfand_decay_rate_mem_Ioo hρInf
  have hlam : lam ∈ Set.Ioo (0 : ℝ) 1 := gelfand_decay_rate_mem_Ioo hρ
  have h1_lam : 0 < 1 - lam := by linarith [hlam.2]
  have h1_lamInf : 0 < 1 - lamInf := by linarith [hlamInf.2]
  have hlamBar : lamBar ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hlamInf.1 (le_max_left _ _), max_lt hlamInf.2 hlam.2⟩
  have h1_lamBar : 0 < 1 - lamBar := by linarith [hlamBar.2]
  have hc0 : 0 ≤ c := by linarith
  have hmaxP : 0 ≤ max ‖PInf‖ ‖P‖ := le_trans (norm_nonneg PInf) (le_max_left _ _)
  refine ⟨hinfRegretK1_nonneg PInf P H hc0 hlamBar.1.le hlamBar.2 hX,
    hinfRegretK2_nonneg PInf P H, ?_⟩
  intro x₀ hwStar_sphere hx₀ w hw wStar uInf
  rcases (unitSphereL2_iff _).mp hwStar_sphere with ⟨hwStar_l2, hwStar_norm⟩
  let dw := disturbanceGapInf w wStar
  have hdw : IsL2Signal dw := isL2Signal_disturbanceGapInf hw.1 hwStar_l2
  have hdw_nn : 0 ≤ infL2Norm dw := Real.sqrt_nonneg _
  have hlim := infDynamicRegret_hinf_seven_term_tendsto A B hQ hR hQT hdet hP hARE x₀ hw.1
  dsimp only at hlim
  refine le_of_tendsto' hlim fun T ↦ ?_
  have hratioInf : lamInf / (1 - lamInf) ≤ lamBar / (1 - lamBar) :=
    div_one_sub_le_div_one_sub (le_max_left _ _) hlamBar.2
  have hratio : lam / (1 - lam) ≤ lamBar / (1 - lamBar) :=
    div_one_sub_le_div_one_sub (le_max_right _ _) hlamBar.2
  have hP_bd : ‖PInf - P‖ ≤ 2 * max ‖PInf‖ ‖P‖ :=
    (norm_sub_le PInf P).trans
      ((add_le_add (le_max_left ‖PInf‖ ‖P‖) (le_max_right ‖PInf‖ ‖P‖)).trans_eq (by ring))
  have ha1 := abs_sum_initial_linear_le A B PInf KInf x₀ dw hdw hc hlamInf hFInf_bd T
  have ha2 := abs_sum_initial_linear_le A B P K x₀ dw hdw hc hlam hF_bd T
  have hbar_coeff : 0 ≤ 2 * c * max ‖PInf‖ ‖P‖ * (lamBar / (1 - lamBar)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc0) hmaxP)
      (div_nonneg hlamBar.1.le h1_lamBar.le)
  have ha_bd : ∑ i ∈ Finset.range T,
      2 * (x₀ ⬝ᵥ ((((A - B * KInf)ᵀ) ^ (i + 1)) *ᵥ (PInf *ᵥ dw i) -
        (((A - B * K)ᵀ) ^ (i + 1)) *ᵥ (P *ᵥ dw i))) ≤
      4 * c * max ‖PInf‖ ‖P‖ * X * (lamBar / (1 - lamBar)) * infL2Norm dw := by
    have hsplit : ∑ i ∈ Finset.range T,
        2 * (x₀ ⬝ᵥ ((((A - B * KInf)ᵀ) ^ (i + 1)) *ᵥ (PInf *ᵥ dw i) -
          (((A - B * K)ᵀ) ^ (i + 1)) *ᵥ (P *ᵥ dw i))) =
        (∑ i ∈ Finset.range T, 2 * (x₀ ⬝ᵥ ((((A - B * KInf)ᵀ) ^ (i + 1)) *ᵥ (PInf *ᵥ dw i)))) -
        (∑ i ∈ Finset.range T, 2 * (x₀ ⬝ᵥ ((((A - B * K)ᵀ) ^ (i + 1)) *ᵥ (P *ᵥ dw i)))) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [dotProduct_sub]; ring
    have htri : (∑ i ∈ Finset.range T,
          2 * (x₀ ⬝ᵥ ((((A - B * KInf)ᵀ) ^ (i + 1)) *ᵥ (PInf *ᵥ dw i)))) -
          (∑ i ∈ Finset.range T, 2 * (x₀ ⬝ᵥ ((((A - B * K)ᵀ) ^ (i + 1)) *ᵥ (P *ᵥ dw i)))) ≤
        2 * c * ‖PInf‖ * (lamInf / (1 - lamInf)) * √(x₀ ⬝ᵥ x₀) * infL2Norm dw +
          2 * c * ‖P‖ * (lam / (1 - lam)) * √(x₀ ⬝ᵥ x₀) * infL2Norm dw := by
      linarith [le_abs_self (∑ i ∈ Finset.range T,
          2 * (x₀ ⬝ᵥ ((((A - B * KInf)ᵀ) ^ (i + 1)) *ᵥ (PInf *ᵥ dw i)))),
        neg_le_abs (∑ i ∈ Finset.range T,
          2 * (x₀ ⬝ᵥ ((((A - B * K)ᵀ) ^ (i + 1)) *ᵥ (P *ᵥ dw i))))]
    have hmono1 : 2 * c * ‖PInf‖ * (lamInf / (1 - lamInf)) * √(x₀ ⬝ᵥ x₀) * infL2Norm dw ≤
        2 * c * max ‖PInf‖ ‖P‖ * (lamBar / (1 - lamBar)) * X * infL2Norm dw := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) hratioInf
        (div_nonneg hlamInf.1.le h1_lamInf.le)
        (mul_nonneg (mul_nonneg (by norm_num) hc0) hmaxP)) hx₀
        (Real.sqrt_nonneg _) hbar_coeff) hdw_nn
    have hmono2 : 2 * c * ‖P‖ * (lam / (1 - lam)) * √(x₀ ⬝ᵥ x₀) * infL2Norm dw ≤
        2 * c * max ‖PInf‖ ‖P‖ * (lamBar / (1 - lamBar)) * X * infL2Norm dw := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) hratio
        (div_nonneg hlam.1.le h1_lam.le)
        (mul_nonneg (mul_nonneg (by norm_num) hc0) hmaxP)) hx₀
        (Real.sqrt_nonneg _) hbar_coeff) hdw_nn
    rw [hsplit]
    exact (htri.trans (add_le_add hmono1 hmono2)).trans_eq (by ring)
  have hbc_mono (u z : ℕ → n → ℝ) (hu : IsL2Signal u) (hz : IsL2Signal z) :
      ∑ i ∈ Finset.range T,
          u i ⬝ᵥ (costToGoLinearInf A B PInf KInf z (i + 1) - costToGoLinearInf A B P K z (i + 1)) ≤
        4 * c * max ‖PInf‖ ‖P‖ * (lamBar / (1 - lamBar)) * infL2Norm u * infL2Norm z := by
    have h1 := abs_sum_costToGoLinearInf_inner_le A B PInf hFInf hu hz hc hlamInf hFInf_bd T
    have h2 := abs_sum_costToGoLinearInf_inner_le A B P hF hu hz hc hlam hF_bd T
    have hsplit : ∑ i ∈ Finset.range T,
          u i ⬝ᵥ (costToGoLinearInf A B PInf KInf z (i + 1) -
            costToGoLinearInf A B P K z (i + 1)) =
        (∑ i ∈ Finset.range T, u i ⬝ᵥ costToGoLinearInf A B PInf KInf z (i + 1)) -
        (∑ i ∈ Finset.range T, u i ⬝ᵥ costToGoLinearInf A B P K z (i + 1)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ dotProduct_sub _ _ _
    have htri : (∑ i ∈ Finset.range T, u i ⬝ᵥ costToGoLinearInf A B PInf KInf z (i + 1)) -
          (∑ i ∈ Finset.range T, u i ⬝ᵥ costToGoLinearInf A B P K z (i + 1)) ≤
        2 * c * ‖PInf‖ * (lamInf / (1 - lamInf)) * infL2Norm u * infL2Norm z +
          2 * c * ‖P‖ * (lam / (1 - lam)) * infL2Norm u * infL2Norm z := by
      linarith [le_abs_self (∑ i ∈ Finset.range T,
          u i ⬝ᵥ costToGoLinearInf A B PInf KInf z (i + 1)),
        neg_le_abs (∑ i ∈ Finset.range T, u i ⬝ᵥ costToGoLinearInf A B P K z (i + 1))]
    have hu_nn : 0 ≤ infL2Norm u := Real.sqrt_nonneg _
    have hz_nn : 0 ≤ infL2Norm z := Real.sqrt_nonneg _
    have hm1 : 2 * c * ‖PInf‖ * (lamInf / (1 - lamInf)) * infL2Norm u * infL2Norm z ≤
        2 * c * max ‖PInf‖ ‖P‖ * (lamBar / (1 - lamBar)) * infL2Norm u * infL2Norm z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) hratioInf
        (div_nonneg hlamInf.1.le h1_lamInf.le)
        (mul_nonneg (mul_nonneg (by norm_num) hc0) hmaxP)) hu_nn) hz_nn
    have hm2 : 2 * c * ‖P‖ * (lam / (1 - lam)) * infL2Norm u * infL2Norm z ≤
        2 * c * max ‖PInf‖ ‖P‖ * (lamBar / (1 - lamBar)) * infL2Norm u * infL2Norm z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) hratio
        (div_nonneg hlam.1.le h1_lam.le)
        (mul_nonneg (mul_nonneg (by norm_num) hc0) hmaxP)) hu_nn) hz_nn
    rw [hsplit]
    exact (htri.trans (add_le_add hm1 hm2)).trans_eq (by ring)
  have hb_bd : ∑ i ∈ Finset.range T,
      wStar i ⬝ᵥ (costToGoLinearInf A B PInf KInf dw (i + 1) -
        costToGoLinearInf A B P K dw (i + 1)) ≤
      4 * c * max ‖PInf‖ ‖P‖ * (lamBar / (1 - lamBar)) * infL2Norm dw := by
    simpa only [hwStar_norm, mul_one, mul_comm (infL2Norm dw)] using
      (hbc_mono wStar dw hwStar_l2 hdw).trans_eq (by rw [hwStar_norm]; ring)
  have hc_bd : ∑ i ∈ Finset.range T,
      dw i ⬝ᵥ (costToGoLinearInf A B PInf KInf w (i + 1) -
        costToGoLinearInf A B P K w (i + 1)) ≤
      4 * c * max ‖PInf‖ ‖P‖ * (lamBar / (1 - lamBar)) * infL2Norm dw := by
    have hcoeff : 0 ≤ 4 * c * max ‖PInf‖ ‖P‖ * (lamBar / (1 - lamBar)) * infL2Norm dw :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc0) hmaxP)
        (div_nonneg hlamBar.1.le h1_lamBar.le)) hdw_nn
    exact (hbc_mono dw w hdw hw.1).trans
      ((mul_le_mul_of_nonneg_left hw.2 hcoeff).trans_eq (mul_one _))
  have hd_bd : ∑ i ∈ Finset.range T, dw i ⬝ᵥ ((PInf - P) *ᵥ dw i) ≤
      2 * max ‖PInf‖ ‖P‖ * infL2Norm dw ^ 2 := by
    have h1 := (le_abs_self _).trans (abs_sum_dotProduct_matrix_const_le T (PInf - P) dw dw)
    have h2 : ‖PInf - P‖ * finL2Norm T dw * finL2Norm T dw ≤
        (2 * max ‖PInf‖ ‖P‖) * infL2Norm dw * infL2Norm dw :=
      mul_le_mul (mul_le_mul hP_bd (finL2Norm_le_infL2Norm_of_isL2Signal hdw T)
        (finL2Norm_nonneg T dw) (by linarith [hmaxP]))
        (finL2Norm_le_infL2Norm_of_isL2Signal hdw T) (finL2Norm_nonneg T dw)
        (mul_nonneg (by linarith [hmaxP]) hdw_nn)
    exact (h1.trans h2).trans_eq (by ring)
  have he_bd : ∑ i ∈ Finset.range T, 2 * (dw i ⬝ᵥ ((PInf - P) *ᵥ wStar i)) ≤
      4 * max ‖PInf‖ ‖P‖ * infL2Norm dw := by
    rw [← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_sum_dotProduct_matrix_const_le T (PInf - P) dw wStar))
      (by norm_num : (0 : ℝ) ≤ 2)
    have h2 : 2 * (‖PInf - P‖ * finL2Norm T dw * finL2Norm T wStar) ≤
        2 * ((2 * max ‖PInf‖ ‖P‖) * infL2Norm dw * 1) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hP_bd
        (finL2Norm_le_infL2Norm_of_isL2Signal hdw T) (finL2Norm_nonneg T dw) (by linarith [hmaxP]))
        (hwStar_norm ▸ finL2Norm_le_infL2Norm_of_isL2Signal hwStar_l2 T)
        (finL2Norm_nonneg T wStar) (mul_nonneg (by linarith [hmaxP]) hdw_nn)) (by norm_num)
    exact (h1.trans h2).trans_eq (by ring)
  have hG_coeff : 0 ≤ c * ‖P‖ / (1 - lam) :=
    div_nonneg (mul_nonneg hc0 (norm_nonneg P)) h1_lam.le
  have hf_bd : ∑ i ∈ Finset.range T, offlineGInf A B R P dw i ⬝ᵥ (H *ᵥ offlineGInf A B R P dw i) ≤
      ‖H‖ * ‖P‖ ^ 2 * (c ^ 2 / (1 - lam) ^ 2) * infL2Norm dw ^ 2 := by
    have h1 := (le_abs_self _).trans
      (abs_sum_dotProduct_matrix_const_le T H (offlineGInf A B R P dw) (offlineGInf A B R P dw))
    have hG := finL2Norm_offlineGInf_le A B R P hF hdw hc hlam hF_bd T
    have h2 : ‖H‖ * finL2Norm T (offlineGInf A B R P dw) *
          finL2Norm T (offlineGInf A B R P dw) ≤
        ‖H‖ * ((c * ‖P‖ / (1 - lam)) * infL2Norm dw) *
          ((c * ‖P‖ / (1 - lam)) * infL2Norm dw) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hG (norm_nonneg H)) hG
        (finL2Norm_nonneg T _) (mul_nonneg (norm_nonneg H) (mul_nonneg hG_coeff hdw_nn))
    refine (h1.trans h2).trans_eq ?_
    field_simp [h1_lam.ne']
  have hg_bd : ∑ i ∈ Finset.range T,
      2 * (offlineGInf A B R P dw i ⬝ᵥ (H *ᵥ offlineGInf A B R P wStar i)) ≤
      2 * ‖H‖ * ‖P‖ ^ 2 * (c ^ 2 / (1 - lam) ^ 2) * infL2Norm dw := by
    rw [← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (abs_sum_dotProduct_matrix_const_le T H (offlineGInf A B R P dw)
        (offlineGInf A B R P wStar))) (by norm_num : (0 : ℝ) ≤ 2)
    have hG_dw := finL2Norm_offlineGInf_le A B R P hF hdw hc hlam hF_bd T
    have hG_wS : finL2Norm T (offlineGInf A B R P wStar) ≤ c * ‖P‖ / (1 - lam) := by
      simpa only [hwStar_norm, mul_one] using
        finL2Norm_offlineGInf_le A B R P hF hwStar_l2 hc hlam hF_bd T
    have h2 : 2 * (‖H‖ * finL2Norm T (offlineGInf A B R P dw) *
          finL2Norm T (offlineGInf A B R P wStar)) ≤
        2 * (‖H‖ * ((c * ‖P‖ / (1 - lam)) * infL2Norm dw) * (c * ‖P‖ / (1 - lam))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hG_dw (norm_nonneg H)) hG_wS
        (finL2Norm_nonneg T _) (mul_nonneg (norm_nonneg H) (mul_nonneg hG_coeff hdw_nn)))
        (by norm_num)
    refine (h1.trans h2).trans_eq ?_
    field_simp [h1_lam.ne']
  simp only [Finset.sum_add_distrib]
  have hsum7 : (((((_ + _) + _) + _) + _) + _) + _ ≤ _ :=
    add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      ha_bd hb_bd) hc_bd) hd_bd) he_bd) hf_bd) hg_bd
  dsimp only [k₁, k₂, dw]
  rw [hinfRegretK1_def, hinfRegretK2_def]
  exact hsum7.trans_eq (by ring)

/-- **Theorem 1 under stabilizability of `(A, B)` and detectability of `(A, C)` (`main.tex:121`,
`main.tex:342-416`)**: constructs the unique stabilizing DARE solution `P` from
`Matrix.existsUnique_isStabilizingDARE` and yields the uniform quadratic regret bound across all
stabilizing $\mathcal{H}_\infty$ ARE solutions $(\bar{\gamma}, M)$, admissible initial states $x_0$,
and disturbances $w \in \bar{\mathcal{L}}_2$. -/
theorem hinf_infiniteHorizon_regret_bound_of_stabilizable [Fintype p] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QT : Matrix n n ℝ}
    {C : Matrix p n ℝ} {X : ℝ}
    (hQ : Q = Cᵀ * C) (hR : R.PosDef) (hQT : QT.PosSemidef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A C) (hX : 0 ≤ X) :
    ∃ P : Matrix n n ℝ, Matrix.IsStabilizingDARE A B Q R P ∧
      ∀ {γ : ℝ} {M : Matrix n n ℝ}, IsHInfStabilizingARE A B Q R γ M →
        let KInf := hinfFeedbackGain A B R γ M
        let K := Matrix.lqrGain A B R P
        let PInf := Matrix.steinSeries (A - B * KInf) (Q + KInfᵀ * R * KInf)
        let H := lqrQuadCoupling B R P
        let lamInf := (1 + (A - B * KInf).realSpectralRadius) / 2
        let lam := (1 + (A - B * K).realSpectralRadius) / 2
        let lamBar := max lamInf lam
        ∃ c > 1,
          let k₁ := hinfRegretK1 PInf P H c lamBar lam X
          let k₂ := hinfRegretK2 PInf P H c lam
          0 ≤ k₁ ∧ 0 ≤ k₂ ∧
            ∀ (x₀ : n → ℝ), UnitSphereL2 (hinfWorstDisturbanceInf A B R γ M x₀) →
              √(x₀ ⬝ᵥ x₀) ≤ X → ∀ {w : ℕ → n → ℝ}, UnitBallL2 w →
                let wStar := hinfWorstDisturbanceInf A B R γ M x₀
                let uInf := policyControl A B x₀ (staticFeedbackPolicy KInf) w
                infDynamicRegret A B Q R QT x₀ uInf w ≤
                  k₁ * infL2Norm (disturbanceGapInf w wStar) +
                    k₂ * infL2Norm (disturbanceGapInf w wStar) ^ 2 := by
  obtain ⟨P, hP, _⟩ := Matrix.existsUnique_isStabilizingDARE (p := p) (A := A) (B := B)
    (C := C) hR hstab hdet
  rw [← hQ] at hP
  exact ⟨P, hP, fun hARE ↦ hinf_infiniteHorizon_regret_bound A B hQ hR hQT hdet hP hARE hX⟩

end InfiniteHorizonRegretBounds

end Papers.arxiv_2203_16237

end
