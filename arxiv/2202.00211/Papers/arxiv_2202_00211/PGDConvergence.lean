module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixuan He, Quan Gan, David Wipf, Gesine
   Reinert, Junchi Yan, Mihai Cucuringu, "GNNRank: Learning Global Rankings from Pairwise
   Comparisons via Directed Graph Neural Networks", arXiv:2202.00211 (v3),
   https://arxiv.org/abs/2202.00211. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00211.PGDLocalRate

/-!
# Necessary Spectral Conditions and Homogeneous Equivalence for Spherical PGD

This module completes the formalization of Vu et al. (2019), Theorem 1 (recalled in Appendix C of
`arXiv:2202.00211v3`) on top of `Papers.arxiv_2202_00211.PGDLocalRate`, proving the converse
cone-escape instability result (`vuThm1_nec`) for general linear terms $\mathbf{b}$ and the exact
biconditional equivalence (`vuThm1_iff_of_homogeneous`) between strict local minimality on the unit
sphere $\mathcal{S}^{m-1}$ and locally uniform Projected Gradient Descent (PGD) convergence in the
homogeneous regime $\mathbf{b} = \mathbf{0}$.

## Main declarations

- `Papers.arxiv_2202_00211.vuThm1_nec`: necessary spectral condition $\beta\nu < 1$ and
  $\nu \le \lambda_{m-1}(\mathbf{x}_*)$ whenever PGD with step size $\beta > 0$ ($\beta\nu \ne 1$)
  converges locally uniformly to a stationary point $\mathbf{x}_*$.
- `Papers.arxiv_2202_00211.vuThm1_iff_of_homogeneous`: in the homogeneous regime
  $\mathbf{b} = \mathbf{0}$, strict local minimality of a stationary point $\mathbf{x}_*$ on
  $\mathcal{S}^{m-1}$ holds if and only if there exists a step size $\beta > 0$ ($\beta\nu \ne 1$)
  for which PGD converges locally uniformly to $\mathbf{x}_*$.

## Source correspondence

Corresponds to `icml_arxiv.tex` (Appendix C, ,
lines 924–936).
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2202_00211

section PGDAndVuTheorem1

variable {m : ℕ}

/-- Geometric properties of the geodesic ray
$\mathbf{x}_0(s) = (1 + s^2)^{-1/2}(\mathbf{x}_* + s\mathbf{w})$ on $\mathcal{S}^{m-1}$
for $\mathbf{w} \perp \mathbf{x}_*$. -/
private lemma sphereRay_props {xStar w : EuclideanSpace ℝ (Fin m)}
    (hxStar : ‖xStar‖ ^ 2 = 1) (hw_norm : ‖w‖ ^ 2 = 1) (hw_perp : ⟪xStar, w⟫_ℝ = 0)
    {s : ℝ} (hs_pos : 0 < s) (hs_le : s ≤ 1) :
    let c_s := (Real.sqrt (1 + s ^ 2))⁻¹ - 1
    let s_s := s * (Real.sqrt (1 + s ^ 2))⁻¹
    let x₀ := (Real.sqrt (1 + s ^ 2))⁻¹ • (xStar + s • w)
    ‖x₀‖ ^ 2 = 1 ∧ ‖x₀‖ = 1 ∧ x₀ - xStar = c_s • xStar + s_s • w ∧
      0 < s_s ∧ s_s ≤ s ∧ |c_s| ≤ s_s ∧ |c_s| ≤ s ^ 2 ∧ ‖x₀ - xStar‖ ≤ 2 * s := by
  intro c_s s_s x₀
  have hx1 : ‖xStar‖ = 1 := by nlinarith [norm_nonneg xStar]
  have hw1 : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
  have hsqrt_pos : 0 < Real.sqrt (1 + s ^ 2) := by positivity
  have hsqrt_ge : 1 ≤ Real.sqrt (1 + s ^ 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + s ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg s])
  have hx₀_sph : ‖x₀‖ ^ 2 = 1 := by
    have hpos : 0 < 1 + s ^ 2 := by positivity
    have hin : ‖xStar + s • w‖ ^ 2 = 1 + s ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hxStar, hw_norm,
        inner_smul_right, hw_perp]
      ring
    dsimp [x₀]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
      Real.sq_sqrt hpos.le, hin, inv_mul_cancel₀ hpos.ne']
  have hx₀_norm1 : ‖x₀‖ = 1 := by nlinarith [norm_nonneg x₀]
  have hx₀_diff : x₀ - xStar = c_s • xStar + s_s • w := by
    dsimp [x₀, c_s, s_s]
    rw [smul_add, sub_smul, one_smul, smul_smul, mul_comm s _]
    abel
  have hc_eq : c_s = -s ^ 2 / (Real.sqrt (1 + s ^ 2) * (1 + Real.sqrt (1 + s ^ 2))) := by
    dsimp [c_s]
    have hne1 : Real.sqrt (1 + s ^ 2) ≠ 0 := hsqrt_pos.ne'
    have hne2 : 1 + Real.sqrt (1 + s ^ 2) ≠ 0 := by linarith
    field_simp [hne1, hne2]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + s ^ 2)]
  have hc_abs : |c_s| ≤ s ^ 2 := by
    rw [hc_eq, abs_div, abs_neg, abs_of_nonneg (sq_nonneg s),
      abs_of_pos (mul_pos hsqrt_pos (by linarith))]
    exact div_le_self (sq_nonneg s) (by nlinarith)
  have hs_s_pos : 0 < s_s := mul_pos hs_pos (inv_pos.mpr hsqrt_pos)
  have hs_s_le : s_s ≤ s := div_le_self hs_pos.le hsqrt_ge
  have hc_le_ss : |c_s| ≤ s_s := by
    rw [hc_eq, abs_div, abs_neg, abs_of_nonneg (sq_nonneg s),
      abs_of_pos (mul_pos hsqrt_pos (by linarith))]
    dsimp [s_s]
    rw [div_eq_mul_inv]
    exact le_trans (div_le_div_of_nonneg_left (sq_nonneg s) hsqrt_pos (by nlinarith))
      (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
  have hx₀_norm_le : ‖x₀ - xStar‖ ≤ 2 * s := by
    calc ‖x₀ - xStar‖ = ‖c_s • xStar + s_s • w‖ := by rw [hx₀_diff]
      _ ≤ ‖c_s • xStar‖ + ‖s_s • w‖ := norm_add_le _ _
      _ = |c_s| * ‖xStar‖ + |s_s| * ‖w‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ = |c_s| + s_s := by rw [hx1, hw1, mul_one, mul_one, abs_of_pos hs_s_pos]
      _ ≤ s ^ 2 + s := by linarith
      _ ≤ 2 * s := by nlinarith
  exact ⟨hx₀_sph, hx₀_norm1, hx₀_diff, hs_s_pos, hs_s_le, hc_le_ss, hc_abs, hx₀_norm_le⟩

/-- Opaque-projection cone-escape contradiction: if orthogonal projections `P_pos` and `P_neg`
separate an unstable eigendirection `w` (`ρ_pos > 1`) from the stable/neutral subspace (`≤ 1`),
then PGD cannot converge locally uniformly to `xStar`. -/
private lemma cone_escape_contradiction {B : Matrix (Fin m) (Fin m) ℝ}
    {b xStar w : EuclideanSpace ℝ (Fin m)} {ν β ρ_pos : ℝ}
    (P_pos P_neg : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (hm_pos : 0 < m) (hxStar : ‖xStar‖ ^ 2 = 1) (hx1 : ‖xStar‖ = 1)
    (hstat : matrixOp B xStar - b = ν • xStar) (hβ : 0 < β) (hβν : β * ν < 1)
    (hρ_gt : 1 < ρ_pos)
    (hP_pyth : ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ ^ 2 = ‖P_pos v‖ ^ 2 + ‖P_neg v‖ ^ 2)
    (hP_pos_norm_le : ∀ v : EuclideanSpace ℝ (Fin m), ‖P_pos v‖ ≤ ‖v‖)
    (hP_neg_norm_le : ∀ v : EuclideanSpace ℝ (Fin m), ‖P_neg v‖ ≤ ‖v‖)
    (hP_pos_sub : ∀ u w' : EuclideanSpace ℝ (Fin m), P_pos (u - w') = P_pos u - P_pos w')
    (hP_neg_sub : ∀ u w' : EuclideanSpace ℝ (Fin m), P_neg (u - w') = P_neg u - P_neg w')
    (hP_pos_A : ∀ d : EuclideanSpace ℝ (Fin m),
      ρ_pos * ‖P_pos d‖ ≤ ‖P_pos (pgdTangentLinearMap B xStar β ν d)‖)
    (hP_neg_A : ∀ d : EuclideanSpace ℝ (Fin m),
      ‖P_neg (pgdTangentLinearMap B xStar β ν d)‖ ≤ ‖P_neg d‖)
    (hw_perp : ⟪xStar, w⟫_ℝ = 0) (hw_norm : ‖w‖ ^ 2 = 1)
    (hP_pos_ray : ∀ c s : ℝ, P_pos (c • xStar + s • w) = s • w)
    (hP_neg_ray : ∀ c s : ℝ, P_neg (c • xStar + s • w) = c • xStar)
    (hloc : LocallyUniformPGD hm_pos B b xStar β) : False := by
  obtain ⟨δ, hδ_pos, hloc⟩ := hloc
  have h1βν : 0 < 1 - β * ν := sub_pos.mpr hβν
  let A := pgdTangentLinearMap B xStar β ν
  let L_op : ℝ := 1 + |β| * ‖matrixOp B‖
  have hL_pos : 1 ≤ L_op := by
    dsimp [L_op]; linarith [mul_nonneg (abs_nonneg β) (norm_nonneg (matrixOp B))]
  let C₂ : ℝ := (8 * L_op ^ 2) / (1 - β * ν) ^ 2 + (|β| * ‖matrixOp B‖) / (2 * (1 - β * ν)) + 1
  have hC₂_pos : 0 < C₂ := by positivity
  let C_lip : ℝ := 2 * L_op / (1 - β * ν) + 1
  have hClip_ge_one : 1 ≤ C_lip := by
    dsimp [C_lip]; linarith [div_nonneg (by positivity : 0 ≤ 2 * L_op) h1βν.le]
  let r : ℝ := min ((1 - β * ν) / (2 * L_op)) ((ρ_pos - 1) / (8 * C₂))
  have hr_pos : 0 < r :=
    lt_min (div_pos h1βν (by positivity)) (div_pos (by linarith) (by positivity))
  let θ : ℝ := (1 + ρ_pos) / 2
  have hθ_gt_one : 1 < θ := by dsimp [θ]; linarith
  have hcone_step : ∀ x : EuclideanSpace ℝ (Fin m),
      ‖x‖ ^ 2 = 1 → ‖x - xStar‖ < r → ‖P_neg (x - xStar)‖ ≤ ‖P_pos (x - xStar)‖ →
        ‖P_neg (pgdStep hm_pos B b β x - xStar)‖ ≤ ‖P_pos (pgdStep hm_pos B b β x - xStar)‖ ∧
          θ * ‖P_pos (x - xStar)‖ ≤ ‖P_pos (pgdStep hm_pos B b β x - xStar)‖ ∧
          ‖pgdStep hm_pos B b β x - xStar‖ ≤ C_lip * ‖x - xStar‖ := by
    intro x hx hx_lt hcone
    let d := x - xStar; let d' := pgdStep hm_pos B b β x - xStar; let e := d' - A d
    have hx_close : L_op * ‖d‖ ≤ (1 - β * ν) / 2 := by
      have := (le_div_iff₀' (by positivity : 0 < 2 * L_op)).mp (le_trans hx_lt.le (min_le_left _ _))
      linarith
    have hlip : ‖d'‖ ≤ C_lip * ‖d‖ :=
      le_trans (pgdStep_sub_norm_le hm_pos hxStar hstat hβν hx_close)
        (mul_le_mul_of_nonneg_right (by dsimp [C_lip]; linarith) (norm_nonneg _))
    have he_norm : ‖e‖ ≤ C₂ * ‖d‖ ^ 2 :=
      le_trans (pgdStep_sub_linear_norm_le hm_pos hxStar hstat hβν hx hx_close)
        (mul_le_mul_of_nonneg_right (by dsimp [C₂]; linarith) (sq_nonneg _))
    have hd_le_pos : ‖d‖ ≤ 2 * ‖P_pos d‖ := by
      have hsq : ‖d‖ ^ 2 ≤ (2 * ‖P_pos d‖) ^ 2 := by
        have hneg_sq : ‖P_neg d‖ ^ 2 ≤ ‖P_pos d‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcone 2
        linarith [hP_pyth d, sq_nonneg ‖P_pos d‖,
          show (2 * ‖P_pos d‖) ^ 2 = 4 * ‖P_pos d‖ ^ 2 by ring]
      exact le_of_sq_le_sq hsq (by positivity)
    have he_le_pos : ‖e‖ ≤ 4 * C₂ * ‖P_pos d‖ ^ 2 := by
      have hsq : ‖d‖ ^ 2 ≤ (2 * ‖P_pos d‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd_le_pos 2
      linarith [mul_le_mul_of_nonneg_left hsq hC₂_pos.le,
        show C₂ * (2 * ‖P_pos d‖) ^ 2 = 4 * C₂ * ‖P_pos d‖ ^ 2 by ring]
    have hpos_small : 4 * C₂ * ‖P_pos d‖ ≤ (ρ_pos - 1) / 2 := by
      have := (le_div_iff₀' (by positivity : 0 < 8 * C₂)).mp
        (le_trans (hP_pos_norm_le d) (le_trans hx_lt.le (min_le_right _ _)))
      linarith
    have hquad : 4 * C₂ * ‖P_pos d‖ ^ 2 ≤ ((ρ_pos - 1) / 2) * ‖P_pos d‖ := by
      calc 4 * C₂ * ‖P_pos d‖ ^ 2 = (4 * C₂ * ‖P_pos d‖) * ‖P_pos d‖ := by ring
        _ ≤ ((ρ_pos - 1) / 2) * ‖P_pos d‖ := mul_le_mul_of_nonneg_right hpos_small (norm_nonneg _)
    have hpos_lower : θ * ‖P_pos d‖ ≤ ‖P_pos d'‖ := by
      have htri : ‖P_pos (A d)‖ ≤ ‖P_pos d'‖ + ‖P_pos e‖ := by
        have : P_pos (A d) = P_pos d' - P_pos e := by
          rw [← hP_pos_sub, show d' - e = A d by dsimp [e]; abel]
        calc ‖P_pos (A d)‖ = ‖P_pos d' - P_pos e‖ := by rw [this]
          _ ≤ ‖P_pos d'‖ + ‖P_pos e‖ := norm_sub_le _ _
      have hpe : ‖P_pos e‖ ≤ ((ρ_pos - 1) / 2) * ‖P_pos d‖ :=
        le_trans (le_trans (hP_pos_norm_le e) he_le_pos) hquad
      have hpa := hP_pos_A d
      have hθ_eq : θ * ‖P_pos d‖ = ρ_pos * ‖P_pos d‖ - ((ρ_pos - 1) / 2) * ‖P_pos d‖ := by
        dsimp [θ]; ring
      linarith
    have hneg_upper : ‖P_neg d'‖ ≤ θ * ‖P_pos d‖ := by
      have htri : ‖P_neg d'‖ ≤ ‖P_neg (A d)‖ + ‖P_neg e‖ := by
        have hadd : P_neg d' = P_neg (A d) + P_neg e := by
          have hsub := hP_neg_sub d' (A d)
          have hde : d' - A d = e := rfl
          rw [hde] at hsub
          calc P_neg d' = P_neg (A d) + (P_neg d' - P_neg (A d)) := by abel
            _ = P_neg (A d) + P_neg e := by rw [hsub]
        calc ‖P_neg d'‖ = ‖P_neg (A d) + P_neg e‖ := by rw [hadd]
          _ ≤ ‖P_neg (A d)‖ + ‖P_neg e‖ := norm_add_le _ _
      have hne : ‖P_neg e‖ ≤ ((ρ_pos - 1) / 2) * ‖P_pos d‖ :=
        le_trans (le_trans (hP_neg_norm_le e) he_le_pos) hquad
      have hna := le_trans (hP_neg_A d) hcone
      have hθ_eq : θ * ‖P_pos d‖ = ‖P_pos d‖ + ((ρ_pos - 1) / 2) * ‖P_pos d‖ := by
        dsimp [θ]; ring
      linarith
    exact ⟨le_trans hneg_upper hpos_lower, hpos_lower, hlip⟩
  obtain ⟨T₀, hT₀⟩ := hloc (r / 2) (half_pos hr_pos)
  let s : ℝ := min 1 (min (δ / 4) (r / (4 * C_lip ^ T₀)))
  have hs_pos : 0 < s :=
    lt_min zero_lt_one (lt_min (by positivity) (div_pos hr_pos (by positivity)))
  have hw_norm1 : ‖w‖ = 1 := (sq_eq_one_iff.mp hw_norm).resolve_right (by linarith [norm_nonneg w])
  let c_s := (Real.sqrt (1 + s ^ 2))⁻¹ - 1
  let s_s := s * (Real.sqrt (1 + s ^ 2))⁻¹
  let x₀ : EuclideanSpace ℝ (Fin m) := (Real.sqrt (1 + s ^ 2))⁻¹ • (xStar + s • w)
  obtain ⟨hx₀_sph, hx₀_norm1, hx₀_diff, hs_s_pos, _, hc_le_ss, _, hx₀_norm_le⟩ :=
    sphereRay_props hxStar hw_norm hw_perp hs_pos (min_le_left _ _)
  have hx₀_lt_δ : ‖x₀ - xStar‖ < δ := by
    have : s ≤ δ / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hP_pos_x₀ : P_pos (x₀ - xStar) = s_s • w := by rw [hx₀_diff]; exact hP_pos_ray c_s s_s
  have hP_neg_x₀ : P_neg (x₀ - xStar) = c_s • xStar := by rw [hx₀_diff]; exact hP_neg_ray c_s s_s
  have hP_pos_x₀_norm : ‖P_pos (x₀ - xStar)‖ = s_s := by
    rw [hP_pos_x₀, norm_smul, Real.norm_of_nonneg hs_s_pos.le, hw_norm1, mul_one]
  have hcone_x₀ : ‖P_neg (x₀ - xStar)‖ ≤ ‖P_pos (x₀ - xStar)‖ := by
    rw [hP_neg_x₀, hP_pos_x₀_norm, norm_smul, Real.norm_eq_abs, hx1, mul_one]; exact hc_le_ss
  have hexit : ∃ t₁ : ℕ, r ≤ ‖pgdIter hm_pos B b β x₀ t₁ - xStar‖ := by
    by_contra hall; push Not at hall
    have hind : ∀ t : ℕ, ‖P_neg (pgdIter hm_pos B b β x₀ t - xStar)‖ ≤
          ‖P_pos (pgdIter hm_pos B b β x₀ t - xStar)‖ ∧
        θ ^ t * s_s ≤ ‖P_pos (pgdIter hm_pos B b β x₀ t - xStar)‖ := by
      intro t
      induction t with
      | zero => rw [pgdIter_zero, pow_zero, one_mul]; exact ⟨hcone_x₀, by rw [hP_pos_x₀_norm]⟩
      | succ k ih =>
          have hsph_k : ‖pgdIter hm_pos B b β x₀ k‖ ^ 2 = 1 := by
            rw [norm_pgdIter_eq_one hm_pos B b β hx₀_norm1 k, one_pow]
          have hst := hcone_step _ hsph_k (hall k) ih.1
          refine ⟨hst.1, ?_⟩
          calc θ ^ (k + 1) * s_s = θ * (θ ^ k * s_s) := by rw [pow_succ']; ring
            _ ≤ θ * ‖P_pos (pgdIter hm_pos B b β x₀ k - xStar)‖ :=
                mul_le_mul_of_nonneg_left ih.2 (by positivity)
            _ ≤ ‖P_pos (pgdIter hm_pos B b β x₀ (k + 1) - xStar)‖ := hst.2.1
    have htend_inf : Tendsto (fun t : ℕ ↦ θ ^ t * s_s) atTop atTop :=
      Tendsto.atTop_mul_const hs_s_pos (tendsto_pow_atTop_atTop_of_one_lt hθ_gt_one)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp htend_inf r)
    have hN_ge := hN N le_rfl
    have hN_le := le_trans (hind N).2 (hP_pos_norm_le _)
    linarith [hall N]
  obtain ⟨t₁, ht₁_ge⟩ := hexit
  have hstay : ∀ t ≤ T₀, ‖pgdIter hm_pos B b β x₀ t - xStar‖ ≤ C_lip ^ t * ‖x₀ - xStar‖ ∧
      ‖pgdIter hm_pos B b β x₀ t - xStar‖ < r := by
    have hCs : C_lip ^ T₀ * s ≤ r / 4 := by
      have hs_le_r : s ≤ r / (4 * C_lip ^ T₀) := le_trans (min_le_right _ _) (min_le_right _ _)
      have := (le_div_iff₀' (by positivity : 0 < 4 * C_lip ^ T₀)).mp hs_le_r; linarith
    intro t ht_le
    induction t with
    | zero =>
        rw [pgdIter_zero, pow_zero, one_mul]
        have hs_le_Cs : s ≤ C_lip ^ T₀ * s := by
          simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ hClip_ge_one) hs_pos.le
        exact ⟨le_rfl, by linarith⟩
    | succ k ih =>
        obtain ⟨hbound_k, hlt_k⟩ := ih (Nat.lt_of_succ_le ht_le).le
        have hx_close : (1 + |β| * ‖matrixOp B‖) * ‖pgdIter hm_pos B b β x₀ k - xStar‖ ≤
            (1 - β * ν) / 2 := by
          have := (le_div_iff₀' (by positivity : 0 < 2 * L_op)).mp
            (le_trans hlt_k.le (min_le_left _ _))
          linarith
        have hstep_k : ‖pgdIter hm_pos B b β x₀ (k + 1) - xStar‖ ≤
            C_lip * ‖pgdIter hm_pos B b β x₀ k - xStar‖ :=
          le_trans (pgdStep_sub_norm_le hm_pos hxStar hstat hβν hx_close)
            (mul_le_mul_of_nonneg_right (by dsimp [C_lip]; linarith) (norm_nonneg _))
        have hbound_succ : ‖pgdIter hm_pos B b β x₀ (k + 1) - xStar‖ ≤
            C_lip ^ (k + 1) * ‖x₀ - xStar‖ := by
          calc ‖pgdIter hm_pos B b β x₀ (k + 1) - xStar‖
              ≤ C_lip * (C_lip ^ k * ‖x₀ - xStar‖) :=
                le_trans hstep_k (mul_le_mul_of_nonneg_left hbound_k (by positivity))
            _ = C_lip ^ (k + 1) * ‖x₀ - xStar‖ := by rw [pow_succ']; ring
        refine ⟨hbound_succ, ?_⟩
        have hpow_le : C_lip ^ (k + 1) ≤ C_lip ^ T₀ := pow_le_pow_right₀ hClip_ge_one ht_le
        calc ‖pgdIter hm_pos B b β x₀ (k + 1) - xStar‖
            ≤ C_lip ^ T₀ * (2 * s) :=
              le_trans hbound_succ (mul_le_mul hpow_le hx₀_norm_le (norm_nonneg _) (by positivity))
          _ < r := by linarith [half_lt_self hr_pos]
  have ht₁_gt_T₀ : T₀ < t₁ := by by_contra hle; push Not at hle; linarith [(hstay t₁ hle).2]
  have ht₁_lt := hT₀ x₀ hx₀_sph hx₀_lt_δ t₁ ht₁_gt_T₀.le
  linarith

/-- Cone-escape instability helper: if $\beta\nu < 1$ and $\lambda_{m-1}(\mathbf{x}_*) < \nu$,
PGD cannot converge locally uniformly to $\mathbf{x}_*$. -/
private lemma pgd_unstable_eigenvalue_le {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    {b xStar : EuclideanSpace ℝ (Fin m)} {ν β : ℝ} (hm : 2 ≤ m)
    (hxStar : ‖xStar‖ ^ 2 = 1) (hstat : matrixOp B xStar - b = ν • xStar)
    (hβ : 0 < β) (hβν : β * ν < 1)
    (hloc : LocallyUniformPGD (by omega) B b xStar β) :
    ν ≤ tangentEigenvalues hB hxStar ⟨m - 2, by omega⟩ := by
  have hx1 : ‖xStar‖ = 1 :=
    (sq_eq_one_iff.mp hxStar).resolve_right (by linarith [norm_nonneg xStar])
  by_contra hlt
  push Not at hlt
  have h1βν : 0 < 1 - β * ν := sub_pos.mpr hβν
  let lam := tangentEigenvalues hB hxStar
  let wBasis := tangentEigenvectorBasis hB hxStar
  let μ : Fin (m - 1) → ℝ := fun i ↦ (1 - β * lam i) / (1 - β * ν)
  let i_min : Fin (m - 1) := ⟨m - 2, by omega⟩
  have hμ_min : 1 < μ i_min := (one_lt_div h1βν).mpr (by nlinarith)
  have hμ_min_abs : 1 < |μ i_min| := lt_of_lt_of_le hμ_min (le_abs_self _)
  let S_pos : Finset (Fin (m - 1)) := Finset.univ.filter (fun i ↦ 1 < |μ i|)
  have hi_mem : i_min ∈ S_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμ_min_abs⟩
  have hS_ne : S_pos.Nonempty := ⟨i_min, hi_mem⟩
  let ρ_pos : ℝ := S_pos.inf' hS_ne (fun i ↦ |μ i|)
  have hρ_gt : 1 < ρ_pos :=
    (Finset.lt_inf'_iff hS_ne).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
  let P_pos (v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
    ∑ i ∈ S_pos, ⟪(wBasis i).1, v⟫_ℝ • (wBasis i).1
  let P_neg (v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) := v - P_pos v
  have hw_inner : ∀ i j : Fin (m - 1),
      ⟪(wBasis i).1, (wBasis j).1⟫_ℝ = if i = j then 1 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ← Submodule.coe_inner, real_inner_self_eq_norm_sq,
        wBasis.orthonormal.1 i, one_pow]
    · rw [ite_eq_right hij]
      exact wBasis.orthonormal.2 hij
  have hinner_P_pos : ∀ (v : EuclideanSpace ℝ (Fin m)) (j : Fin (m - 1)),
      ⟪(wBasis j).1, P_pos v⟫_ℝ = if j ∈ S_pos then ⟪(wBasis j).1, v⟫_ℝ else 0 := by
    intro v j; dsimp [P_pos]; rw [inner_sum]
    have hterm : ∀ i ∈ S_pos,
        ⟪(wBasis j).1, ⟪(wBasis i).1, v⟫_ℝ • (wBasis i).1⟫_ℝ =
          if j = i then ⟪(wBasis j).1, v⟫_ℝ else 0 := fun i _ ↦ by
      rw [inner_smul_right, hw_inner j i]; split_ifs with hji
      · subst hji; ring
      · ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  have hP_orth : ∀ u v : EuclideanSpace ℝ (Fin m), ⟪P_pos u, P_neg v⟫_ℝ = 0 := by
    intro u v
    have h1 : P_pos u = ∑ i ∈ S_pos, ⟪(wBasis i).1, u⟫_ℝ • (wBasis i).1 := rfl
    have h2 : P_neg v = v - P_pos v := rfl
    rw [h1, real_inner_comm, inner_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [inner_smul_right, real_inner_comm (wBasis j).1 (P_neg v), h2, inner_sub_right,
      hinner_P_pos v j, ite_eq_left hj, sub_self, mul_zero]
  have hP_pyth : ∀ v : EuclideanSpace ℝ (Fin m),
      ‖v‖ ^ 2 = ‖P_pos v‖ ^ 2 + ‖P_neg v‖ ^ 2 := by
    intro v
    have hv : v = P_pos v + P_neg v := by dsimp [P_neg]; abel
    conv_lhs => rw [hv]
    rw [norm_add_sq_real, hP_orth v v, mul_zero, add_zero]
  have hP_pos_norm_le : ∀ v : EuclideanSpace ℝ (Fin m), ‖P_pos v‖ ≤ ‖v‖ := fun v ↦
    le_of_sq_le_sq (by linarith [hP_pyth v, sq_nonneg ‖P_neg v‖]) (norm_nonneg v)
  have hP_neg_norm_le : ∀ v : EuclideanSpace ℝ (Fin m), ‖P_neg v‖ ≤ ‖v‖ := fun v ↦
    le_of_sq_le_sq (by linarith [hP_pyth v, sq_nonneg ‖P_pos v‖]) (norm_nonneg v)
  have hP_pos_norm_sq : ∀ v : EuclideanSpace ℝ (Fin m),
      ‖P_pos v‖ ^ 2 = ∑ i ∈ S_pos, ⟪(wBasis i).1, v⟫_ℝ ^ 2 := by
    intro v
    have h1 : P_pos v = ∑ i ∈ S_pos, ⟪(wBasis i).1, v⟫_ℝ • (wBasis i).1 := rfl
    have h2 : ⟪P_pos v, P_pos v⟫_ℝ = ∑ j ∈ S_pos, ⟪(wBasis j).1, v⟫_ℝ ^ 2 := by
      conv_lhs => rhs; rw [h1]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [inner_smul_right, real_inner_comm (wBasis j).1 (P_pos v), hinner_P_pos v j,
        ite_eq_left hj]
      ring
    rw [← real_inner_self_eq_norm_sq, h2]
  have hP_neg_norm_sq : ∀ v : EuclideanSpace ℝ (Fin m),
      ‖P_neg v‖ ^ 2 = ⟪xStar, v⟫_ℝ ^ 2 +
        ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 1 < |μ i|), ⟪(wBasis i).1, v⟫_ℝ ^ 2 := by
    intro v
    let wSub : sphereTangentSubspace xStar :=
      ⟨tangentProj xStar v, tangentProj_mem_tangentSubspace hxStar v⟩
    have hv_decomp : v = ⟪xStar, v⟫_ℝ • xStar + wSub.1 := by simp [wSub, tangentProj_apply]
    have hv_norm : ‖v‖ ^ 2 = ⟪xStar, v⟫_ℝ ^ 2 + ‖wSub‖ ^ 2 := by
      conv_lhs => rw [hv_decomp]
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hxStar, mul_one]
      have horth : ⟪⟪xStar, v⟫_ℝ • xStar, wSub.1⟫_ℝ = 0 := by
        rw [inner_smul_left, RCLike.conj_to_real,
          (mem_sphereTangentSubspace_iff xStar _).mp wSub.2, mul_zero]
      have hw_coe : ‖wSub.1‖ = ‖wSub‖ := rfl
      rw [horth, hw_coe]; ring
    have hwSub_norm : ‖wSub‖ ^ 2 = ∑ i : Fin (m - 1), ⟪(wBasis i).1, v⟫_ℝ ^ 2 := by
      rw [← LinearIsometryEquiv.norm_map wBasis.repr, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [wBasis.repr_apply_apply]
      change ⟪(wBasis i).1, tangentProj xStar v⟫_ℝ ^ 2 = _
      rw [inner_tangentProj_comm, tangentProj_eq_self_of_mem (wBasis i).2]
    have hsplit_sum := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (m - 1) ↦ 1 < |μ i|) (fun i ↦ ⟪(wBasis i).1, v⟫_ℝ ^ 2)
    have hpyth := hP_pyth v
    have hpos_sq := hP_pos_norm_sq v
    dsimp [S_pos] at hpos_sq
    linarith
  have hP_pos_sub : ∀ u w : EuclideanSpace ℝ (Fin m), P_pos (u - w) = P_pos u - P_pos w := by
    intro u w; dsimp [P_pos]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [inner_sub_right, sub_smul]
  have hP_neg_sub : ∀ u w : EuclideanSpace ℝ (Fin m), P_neg (u - w) = P_neg u - P_neg w := by
    intro u w; dsimp [P_neg]; rw [hP_pos_sub]; abel
  let A := pgdTangentLinearMap B xStar β ν
  have hP_pos_A : ∀ d : EuclideanSpace ℝ (Fin m), ρ_pos * ‖P_pos d‖ ≤ ‖P_pos (A d)‖ := by
    intro d
    have hsq : (ρ_pos * ‖P_pos d‖) ^ 2 ≤ ‖P_pos (A d)‖ ^ 2 := by
      rw [mul_pow, hP_pos_norm_sq (A d), hP_pos_norm_sq d, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [inner_tangentEigenvector_pgdTangentLinearMap hB hxStar β ν d i, mul_pow]
      have hρ_le : ρ_pos ≤ |μ i| := Finset.inf'_le (fun j ↦ |μ j|) hi
      have hρ_sq : ρ_pos ^ 2 ≤ μ i ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (by positivity) hρ_le 2
      exact mul_le_mul_of_nonneg_right hρ_sq (sq_nonneg _)
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hP_neg_A : ∀ d : EuclideanSpace ℝ (Fin m), ‖P_neg (A d)‖ ≤ ‖P_neg d‖ := by
    intro d
    have hsq : ‖P_neg (A d)‖ ^ 2 ≤ ‖P_neg d‖ ^ 2 := by
      rw [hP_neg_norm_sq (A d), hP_neg_norm_sq d, inner_xStar_pgdTangentLinearMap B hxStar β ν d,
        sq, mul_zero, zero_add]
      have hsum_le : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 1 < |μ i|),
          ⟪(wBasis i).1, A d⟫_ℝ ^ 2 ≤
          ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 1 < |μ i|), ⟪(wBasis i).1, d⟫_ℝ ^ 2 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [inner_tangentEigenvector_pgdTangentLinearMap hB hxStar β ν d i, mul_pow]
        have hle1 : |μ i| ≤ 1 := not_lt.mp (Finset.mem_filter.mp hi).2
        have hμ_sq : μ i ^ 2 ≤ 1 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle1 2
        exact mul_le_of_le_one_left (sq_nonneg _) hμ_sq
      linarith [sq_nonneg ⟪xStar, d⟫_ℝ]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  let w : EuclideanSpace ℝ (Fin m) := (wBasis i_min).1
  have hw_perp : ⟪xStar, w⟫_ℝ = 0 := (mem_sphereTangentSubspace_iff xStar w).mp (wBasis i_min).2
  have hw_norm : ‖w‖ ^ 2 = 1 := by
    change ‖wBasis i_min‖ ^ 2 = 1; rw [wBasis.orthonormal.1 i_min, one_pow]
  have hP_pos_ray : ∀ c_r s_r : ℝ, P_pos (c_r • xStar + s_r • w) = s_r • w := by
    intro c_r s_r; dsimp [P_pos]
    have hinner_d : ∀ i : Fin (m - 1),
        ⟪(wBasis i).1, c_r • xStar + s_r • w⟫_ℝ = if i = i_min then s_r else 0 := fun i ↦ by
      rw [inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_comm xStar (wBasis i).1,
        (mem_sphereTangentSubspace_iff xStar (wBasis i).1).mp (wBasis i).2, mul_zero, zero_add]
      change _ * ⟪(wBasis i).1, (wBasis i_min).1⟫_ℝ = _
      rw [hw_inner i i_min]; split_ifs <;> ring
    have hterm : ∀ i ∈ S_pos,
        ⟪(wBasis i).1, c_r • xStar + s_r • w⟫_ℝ • (wBasis i).1 =
          if i = i_min then s_r • w else 0 := fun i _ ↦ by
      rw [hinner_d i]; split_ifs with hi
      · subst hi; rfl
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S_pos i_min, ite_eq_left hi_mem]
  have hP_neg_ray : ∀ c_r s_r : ℝ, P_neg (c_r • xStar + s_r • w) = c_r • xStar := by
    intro c_r s_r; dsimp [P_neg]; rw [hP_pos_ray]; abel
  exact cone_escape_contradiction P_pos P_neg (by omega) hxStar hx1 hstat hβ hβν hρ_gt
    hP_pyth hP_pos_norm_le hP_neg_norm_le hP_pos_sub hP_neg_sub hP_pos_A hP_neg_A
    hw_perp hw_norm hP_pos_ray hP_neg_ray hloc

/-- **Vu et al. (2019), Theorem 1 (necessary spectral condition)**:
If $\mathbf{x}_*$ is stationary with $\mathbf{B}\mathbf{x}_* - \mathbf{b} = \nu \mathbf{x}_*$ and
PGD with step size $\beta > 0$ ($\beta\nu \ne 1$) converges locally uniformly to $\mathbf{x}_*$ on
$\mathcal{S}^{m-1}$, then $\beta\nu < 1$ and $\nu \le \lambda_{m-1}(\mathbf{x}_*)$. -/
theorem vuThm1_nec {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    {b xStar : EuclideanSpace ℝ (Fin m)} {ν β : ℝ} (hm : 2 ≤ m)
    (hxStar : ‖xStar‖ ^ 2 = 1) (hstat : matrixOp B xStar - b = ν • xStar)
    (hβ : 0 < β) (hβν_ne : β * ν ≠ 1)
    (hloc : LocallyUniformPGD (by omega) B b xStar β) :
    β * ν < 1 ∧ ν ≤ tangentEigenvalues hB hxStar ⟨m - 2, by omega⟩ := by
  have hm_pos : 0 < m := by omega
  obtain ⟨δ, hδ_pos, hloc'⟩ := hloc
  have hxStar_ne : xStar ≠ 0 := fun h0 ↦ by simp [h0] at hxStar
  have hx1 : ‖xStar‖ = 1 :=
    (sq_eq_one_iff.mp hxStar).resolve_right (by linarith [norm_nonneg xStar])
  have hβν : β * ν < 1 := by
    have htend : Tendsto (pgdIter hm_pos B b β xStar) atTop (𝓝 xStar) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨T₀, hT₀⟩ := hloc' ε hε
      exact ⟨T₀, fun t ht ↦ by rw [dist_eq_norm]; exact hT₀ xStar hxStar (by simp [hδ_pos]) t ht⟩
    let g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
      fun x ↦ x - β • (matrixOp B x - b)
    have hg_cont : Continuous g :=
      continuous_id.sub (((matrixOp B).continuous.sub continuous_const).const_smul β)
    have hg_xStar : g xStar = (1 - β * ν) • xStar := by
      dsimp [g]; rw [hstat, sub_smul, one_smul, mul_smul]
    have h1βν_ne : 1 - β * ν ≠ 0 := sub_ne_zero.mpr (Ne.symm hβν_ne)
    have hu_ne : g xStar ≠ 0 := by rw [hg_xStar]; exact smul_ne_zero h1βν_ne hxStar_ne
    have hpgd_cont : ContinuousAt (pgdStep hm_pos B b β) xStar :=
      (continuousAt_sphereProj hm_pos hu_ne).comp hg_cont.continuousAt
    have htend1 : Tendsto (fun t ↦ pgdIter hm_pos B b β xStar (t + 1)) atTop (𝓝 xStar) :=
      (tendsto_add_atTop_iff_nat 1).mpr htend
    have htend2 : Tendsto (fun t ↦ pgdStep hm_pos B b β (pgdIter hm_pos B b β xStar t))
        atTop (𝓝 (pgdStep hm_pos B b β xStar)) := hpgd_cont.tendsto.comp htend
    have hfix : pgdStep hm_pos B b β xStar = xStar := tendsto_nhds_unique htend2 htend1
    have hfix_eq : sphereProj hm_pos ((1 - β * ν) • xStar) = xStar := by
      have h1 : sphereProj hm_pos (g xStar) = xStar := hfix
      rwa [hg_xStar] at h1
    have hu0_ne : (1 - β * ν) • xStar ≠ 0 := smul_ne_zero h1βν_ne hxStar_ne
    rw [sphereProj_of_ne_zero hm_pos hu0_ne, norm_smul, Real.norm_eq_abs, hx1, mul_one,
      smul_smul] at hfix_eq
    have hinner := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ ⟪xStar, v⟫_ℝ) hfix_eq
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hxStar, mul_one] at hinner
    have habs_pos : 0 < |1 - β * ν| := abs_pos.mpr h1βν_ne
    have heq_abs : 1 - β * ν = |1 - β * ν| := by
      have hmul := congrArg (fun r : ℝ ↦ |1 - β * ν| * r) hinner
      rwa [← mul_assoc, mul_inv_cancel₀ habs_pos.ne', one_mul, mul_one] at hmul
    linarith
  exact ⟨hβν, pgd_unstable_eigenvalue_le hB hm hxStar hstat hβ hβν ⟨δ, hδ_pos, hloc'⟩⟩

/-- **Vu et al. (2019), Theorem 1 (homogeneous exact equivalence, $\mathbf{b} = \mathbf{0}$)**:
When $\mathbf{b} = \mathbf{0}$, strict local minimality of a stationary point $\mathbf{x}_*$ on
$\mathcal{S}^{m-1}$ is equivalent to the existence of a step size $\beta > 0$ ($\beta\nu \ne 1$)
for which PGD converges locally uniformly to $\mathbf{x}_*$. -/
theorem vuThm1_iff_of_homogeneous {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    {xStar : EuclideanSpace ℝ (Fin m)} {ν : ℝ} (hm : 2 ≤ m)
    (hxStar : ‖xStar‖ ^ 2 = 1) (hstat : matrixOp B xStar = ν • xStar) :
    Optimization.IsStrictLocalMinOn (sphereQuadObj B 0) {x | ‖x‖ ^ 2 = 1} xStar ↔
      ∃ β > 0, β * ν ≠ 1 ∧ LocallyUniformPGD (by omega) B 0 xStar β := by
  have hm_pos : 0 < m := by omega
  have hstat0 : matrixOp B xStar - 0 = ν • xStar := by simpa using hstat
  rw [vuLemma2_strictLocalMin_iff_of_homogeneous hB hm hxStar hstat]
  refine ⟨vuThm1_exists_stepSize hB hm hxStar hstat0, ?_⟩
  rintro ⟨β, hβ, hβν_ne, hloc⟩
  obtain ⟨hβν, hle⟩ := vuThm1_nec hB hm hxStar hstat0 hβ hβν_ne hloc
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨δ, hδ_pos, hloc⟩ := hloc
  let i_min : Fin (m - 1) := ⟨m - 2, by omega⟩
  let w : EuclideanSpace ℝ (Fin m) := (tangentEigenvectorBasis hB hxStar i_min).1
  have hw_perp : ⟪xStar, w⟫_ℝ = 0 :=
    (mem_sphereTangentSubspace_iff xStar w).mp (tangentEigenvectorBasis hB hxStar i_min).2
  have hw_norm : ‖w‖ ^ 2 = 1 := by
    change ‖tangentEigenvectorBasis hB hxStar i_min‖ ^ 2 = 1
    rw [(tangentEigenvectorBasis hB hxStar).orthonormal.1 i_min, one_pow]
  have hw_eig : matrixOp B w = ν • w := by
    have hproj_eig : tangentProj xStar (matrixOp B w) = ν • w := by
      have h1 : tangentProjectedOperator B hxStar (tangentEigenvectorBasis hB hxStar i_min) =
          tangentEigenvalues hB hxStar i_min • tangentEigenvectorBasis hB hxStar i_min :=
        (isSymmetric_tangentProjectedOperator hB hxStar).apply_eigenvectorBasis
          (finrank_sphereTangentSubspace hxStar) i_min
      exact (congrArg Subtype.val h1).trans (by rw [← heq]; rfl)
    have hinner_x : ⟪xStar, matrixOp B w⟫_ℝ = 0 := by
      rw [inner_matrixOp_comm hB xStar w, hstat, inner_smul_left, RCLike.conj_to_real,
        hw_perp, mul_zero]
    have hdecomp : matrixOp B w =
        ⟪xStar, matrixOp B w⟫_ℝ • xStar + tangentProj xStar (matrixOp B w) := by
      simp [tangentProj_apply]
    rw [hdecomp, hinner_x, zero_smul, zero_add, hproj_eig]
  let s : ℝ := min (δ / 4) 1
  have hs_pos : 0 < s := lt_min (by positivity) zero_lt_one
  have hsqrt_pos : 0 < Real.sqrt (1 + s ^ 2) := by positivity
  let x₀ : EuclideanSpace ℝ (Fin m) := (Real.sqrt (1 + s ^ 2))⁻¹ • (xStar + s • w)
  obtain ⟨hx₀_sph, hx₀_norm1, _, _, _, _, _, hle_2s⟩ :=
    sphereRay_props hxStar hw_norm hw_perp hs_pos (min_le_right _ _)
  have hx₀_lt_δ : ‖x₀ - xStar‖ < δ := by linarith [min_le_left (δ / 4) 1]
  have hx₀_ne : x₀ ≠ xStar := by
    intro hxeq
    have hinner := congrArg (fun u ↦ ⟪w, u⟫_ℝ) hxeq
    simp only [x₀, inner_smul_right, inner_add_right, real_inner_comm xStar w, hw_perp,
      real_inner_self_eq_norm_sq, hw_norm, mul_one, zero_add] at hinner
    have hs0 : s = 0 :=
      (mul_eq_zero.mp (hinner : (Real.sqrt (1 + s ^ 2))⁻¹ * s = 0)).resolve_left
        (inv_ne_zero hsqrt_pos.ne')
    linarith
  have hx₀_eig : matrixOp B x₀ = ν • x₀ := by
    dsimp [x₀]
    rw [map_smul, map_add, map_smul, hstat, hw_eig, smul_add, smul_add,
      smul_smul, smul_smul, smul_smul, smul_smul]
    have h1 : ((Real.sqrt (1 + s ^ 2))⁻¹ * ν) • xStar = (ν * (Real.sqrt (1 + s ^ 2))⁻¹) • xStar :=
      by congr 1; ring
    have h2 : ((Real.sqrt (1 + s ^ 2))⁻¹ * s * ν) • w =
        (ν * ((Real.sqrt (1 + s ^ 2))⁻¹ * s)) • w := by congr 1; ring
    rw [h1, h2, ← smul_smul, ← smul_smul, ← smul_add]
  have hfix : ∀ t : ℕ, pgdIter hm_pos B 0 β x₀ t = x₀ := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
        have hsub : x₀ - (β * ν) • x₀ = (1 - β * ν) • x₀ := by rw [sub_smul, one_smul]
        rw [pgdIter_succ, ih, pgdStep_def, sub_zero, hx₀_eig, ← mul_smul, hsub,
          sphereProj_smul_pos hm_pos (sub_pos.mpr hβν) x₀,
          sphereProj_eq_self_of_norm_eq_one hm_pos hx₀_norm1]
  have hdiff_pos : 0 < ‖x₀ - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx₀_ne)
  obtain ⟨T₀, hT₀⟩ := hloc (‖x₀ - xStar‖ / 2) (half_pos hdiff_pos)
  have hT₀_lt := hT₀ x₀ hx₀_sph hx₀_lt_δ T₀ le_rfl
  rw [hfix T₀] at hT₀_lt
  linarith

end PGDAndVuTheorem1

end Papers.arxiv_2202_00211
