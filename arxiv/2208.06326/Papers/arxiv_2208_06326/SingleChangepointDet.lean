module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengnan Gao, Tengyao Wang, "Sparse change
   detection in high-dimensional linear regression", arXiv:2208.06326,
   https://arxiv.org/abs/2208.06326. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06326.AncillaryNorms
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Deterministic Single-Changepoint Reductions and Burn-In Boundary Counterexamples

Deterministic Section 5 reductions of Gao and Wang (`arXiv:2208.06326v1`) for single-changepoint
testing, projection estimation, and localization, plus counterexamples at `min(τ, 1 - τ) = α`.

## Main declarations
* `Papers.arxiv_2208_06326.mem_burnInGrid_of_strict`,
  `Papers.arxiv_2208_06326.burnInGrid_nonempty_of_lt`,
  `Papers.arxiv_2208_06326.exists_mem_burnInGrid_cusumFactor_ge`,
  `Papers.arxiv_2208_06326.sqrt_sum_sq_cusumFactor_ge`: burn-in grid and CUSUM signal bounds.
* `Papers.arxiv_2208_06326.primedStat_singleRegressionResponse_eq`,
  `Papers.arxiv_2208_06326.singleChangeTestPrime_eq_zero_of_null_bound`,
  `Papers.arxiv_2208_06326.singleChangeTestPrime_eq_one_of_bounds`: `Q'_t` and Theorem 2 bounds.
* `Papers.arxiv_2208_06326.sinAngle_charcoalProjPrime_le_of_bounds`,
  `Papers.arxiv_2208_06326.abs_argmaxFinset_sub_le_of_cusum_perturbation`,
  `Papers.arxiv_2208_06326.norm_restrictVec_compl_le_sinAngle`,
  `Papers.arxiv_2208_06326.charcoalProjPrime_fst_sub_le_of_bounds`,
  `Papers.arxiv_2208_06326.sampleSplit_inner_sub_le_of_bounds`: Proposition 3, Theorems 4–5.
* `Papers.arxiv_2208_06326.exists_burnInGrid_empty_at_half_counterexample`,
  `Papers.arxiv_2208_06326.exists_thm_localisationRate2_boundary_counterexample`: errata.

## Source correspondence
* `cpreg.tex`: lines 441–482, 961–1136 (`arXiv:2208.06326v1`).

## Formalization Notes
* Non-strict `min(τ, 1 - τ) ≥ α` fails at `α = τ = 1 / 2` (`burnInGrid = ∅`) and `α = τ = 1 / 4`
  (Theorem 4 rate violated); `0 < α < 1 / 2` and `0 < α < min(τ, 1 - τ)` repair the statements.
-/

public section
noncomputable section
namespace Papers.arxiv_2208_06326

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix

/-! ### 1. Burn-In Grid and CUSUM Signal Energy Bounds -/
private theorem burnInGrid_subset_Icc (n : ℕ) (α : ℝ) : burnInGrid n α ⊆ Finset.Icc 1 (n - 1) := by
  rw [burnInGrid_def]; exact Finset.filter_subset _ _
private theorem burnInGrid_card_le (n : ℕ) (α : ℝ) : ((burnInGrid n α).card : ℝ) ≤ (n : ℝ) := by
  exact_mod_cast (Finset.card_le_card (burnInGrid_subset_Icc n α)).trans (by simp)
private theorem sqrt_four_eq : √(4 : ℝ) = 2 := by rw [← Real.sqrt_sq zero_le_two]; norm_num
/-- Membership criterion for `burnInGrid n α`. -/
theorem mem_burnInGrid_of_strict {n z : ℕ} {α : ℝ} (hz1 : 1 ≤ z) (hzn : z ≤ n - 1)
    (hα1 : α * (n : ℝ) ≤ (z : ℝ)) (hα2 : (z : ℝ) ≤ (1 - α) * (n : ℝ)) : z ∈ burnInGrid n α :=
  mem_burnInGrid_iff.mpr ⟨⟨hz1, hzn⟩, hα1, hα2⟩
private theorem half_mem_burnInGrid {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2)
    (hn : 2 / (1 - 2 * α) < (n : ℝ)) : n / 2 ∈ burnInGrid n α := by
  have hgap : 0 < 1 - 2 * α := (by linarith); have hgap_n := (div_lt_iff₀ hgap).mp hn
  have hn2 : 2 < n := Nat.cast_lt.mp (((lt_div_iff₀ hgap).mpr (by push_cast; nlinarith)).trans hn)
  have h1 : (n : ℝ) ≤ 2 * ↑(n / 2) + 1 := by exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
  have h2 : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := (by exact_mod_cast (by omega : 2 * (n / 2) ≤ n))
  exact mem_burnInGrid_of_strict (by omega) (by omega) (by nlinarith) (by nlinarith)
/-- When `0 < α < 1 / 2` and `2 / (1 - 2 α) < n`, `burnInGrid n α` is nonempty of size `≤ n`. -/
theorem burnInGrid_nonempty_of_lt {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2)
    (hn : 2 / (1 - 2 * α) < (n : ℝ)) :
    (burnInGrid n α).Nonempty ∧ ((burnInGrid n α).card : ℝ) ≤ (n : ℝ) :=
  ⟨⟨n / 2, half_mem_burnInGrid hα0 hα hn⟩, burnInGrid_card_le n α⟩
private theorem cusumFactor_nonneg {n p z : ℕ} (hp : p ≤ n) (hz : z ≤ n) (t : ℕ) :
    0 ≤ cusumFactor n p z t := by
  have hnp : (0 : ℝ) ≤ (n : ℝ) - p := sub_nonneg.mpr (by exact_mod_cast hp)
  have hnz : (0 : ℝ) ≤ (n : ℝ) - z := sub_nonneg.mpr (by exact_mod_cast hz)
  rw [cusumFactor_def]; split_ifs <;> positivity
private theorem cusum_quarter_branch {n η₀ τ₀ num den rem fac : ℝ} (hη0 : 0 < η₀) (hτ0 : 0 < τ₀)
    (hn_pos : 0 < n) (hden : 0 < den) (h4η : 4 * η₀ ≤ fac) (hrem : τ₀ * n ≤ rem)
    (hnum : (1 / 4 : ℝ) * n ≤ num) (hden_lt : den ≤ n) :
    2 * η₀ * τ₀ * √n ≤ fac * √(num / (n * den)) * rem := by
  have hsq : 1 / (2 * √n) ≤ √(num / (n * den)) := by
    rw [← show √(1 / (4 * n)) = 1 / (2 * √n) by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul zero_le_four, sqrt_four_eq]]
    exact Real.sqrt_le_sqrt ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith))
  have hprod := mul_le_mul (mul_le_mul h4η hsq (by positivity) (by linarith)) hrem
    (by positivity) (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  linarith [show (4 * η₀) * (1 / (2 * √n)) * (τ₀ * n) = 2 * η₀ * τ₀ * √n by
    field_simp [(Real.sqrt_pos.mpr hn_pos).ne']; rw [Real.sq_sqrt hn_pos.le]; ring]
private theorem cusumFactor_ge_on_quarter {n p z t : ℕ} {τ₀ η₀ : ℝ} (hτ0 : 0 < τ₀) (hη0 : 0 < η₀)
    (hn_pos : 0 < (n : ℝ)) (hη : η₀ ≤ ((n : ℝ) - p) / n) (hz1 : τ₀ * n ≤ z)
    (hz2 : (z : ℝ) ≤ (1 - τ₀) * n) (ht1 : 1 ≤ t) (htn : t ≤ n - 1)
    (ht_low : (1 / 4 : ℝ) * n ≤ t) (ht_high : (t : ℝ) ≤ (3 / 4) * n) :
    2 * η₀ * τ₀ * √(n : ℝ) ≤ cusumFactor n p z t := by
  have htn_lt : (t : ℝ) < n := (by exact_mod_cast (by omega : t < n))
  have ht_pos : (0 : ℝ) < t := (by exact_mod_cast ht1)
  have h4η : 4 * η₀ ≤ 4 * ((n : ℝ) - p) / n := (by rw [mul_div_assoc]; linarith)
  rw [cusumFactor_def]; by_cases htz : t ≤ z
  · simp only [ht1, htz, and_self, ↓reduceIte]
    exact cusum_quarter_branch hη0 hτ0 hn_pos (by linarith) h4η (by linarith) ht_low (by linarith)
  · simp only [htz, Nat.lt_of_not_le htz, htn, and_false, and_self, ↓reduceIte]
    exact cusum_quarter_branch hη0 hτ0 hn_pos ht_pos h4η hz1 (by linarith) htn_lt.le
private theorem subgrid_Icc_bounds {n p z : ℕ} {τ₀ η₀ α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2)
    (hτ0 : 0 < τ₀) (hη0 : 0 < η₀) (hη : η₀ ≤ ((n : ℝ) - (p : ℝ)) / (n : ℝ))
    (hz1 : τ₀ * (n : ℝ) ≤ (z : ℝ)) (hz2 : (z : ℝ) ≤ (1 - τ₀) * (n : ℝ))
    (hn : 8 / (1 - 2 * α) ≤ (n : ℝ)) :
    ∃ L R : ℕ, L ≤ R ∧ ((1 - 2 * α) / 4) * (n : ℝ) ≤ ((Finset.Icc L R).card : ℝ) ∧
      ∀ t ∈ Finset.Icc L R, t ∈ burnInGrid n α ∧ 2 * η₀ * τ₀ * √(n : ℝ) ≤ cusumFactor n p z t := by
  have hgap : 0 < 1 - 2 * α := (by linarith); have hgap_n := (div_le_iff₀ hgap).mp hn
  have hn8 : (8 : ℝ) < n := ((lt_div_iff₀ hgap).mpr (by nlinarith)).trans_le hn
  have hn_pos : (0 : ℝ) < n := (by linarith); let a : ℝ := (1 + 2 * α) / 4
  let L : ℕ := Nat.ceil (a * n); let R : ℕ := Nat.floor ((1 - a) * n)
  have ha1 : 1 / 4 < a := (by dsimp [a]; linarith); have ha2 : a < 1 / 2 := (by dsimp [a]; linarith)
  have hL_ge := Nat.le_ceil (a * n); have hR_gt := Nat.sub_one_lt_floor ((1 - a) * n)
  have hL_lt : (L : ℝ) < a * n + 1 := Nat.ceil_lt_add_one (by nlinarith)
  have hR_le : (R : ℝ) ≤ (1 - a) * n := Nat.floor_le (by nlinarith)
  have hwidth : (1 - a) * n - a * n = ((1 - 2 * α) / 2) * n := (by dsimp [a]; ring)
  have hLR : L ≤ R := (Nat.cast_lt.mp (by linarith : (L : ℝ) < R)).le
  have hL2 : 2 < L := Nat.cast_lt.mp (by nlinarith : (2 : ℝ) < L)
  have hRn_lt : R < n := Nat.cast_lt.mp (by nlinarith : (R : ℝ) < n)
  refine ⟨L, R, hLR, ?_, fun t ht ↦ ?_⟩
  · rw [Nat.card_Icc, Nat.cast_sub (by omega : L ≤ R + 1), Nat.cast_add, Nat.cast_one]; linarith
  · obtain ⟨htL, htR⟩ := Finset.mem_Icc.mp ht
    have ht1 : (L : ℝ) ≤ t := Nat.cast_le.mpr htL; have ht2 : (t : ℝ) ≤ R := Nat.cast_le.mpr htR
    exact ⟨mem_burnInGrid_of_strict (by omega) (by omega) (by dsimp [a] at hL_ge; nlinarith)
      (by dsimp [a] at hR_le; nlinarith), cusumFactor_ge_on_quarter hτ0 hη0 hn_pos hη hz1 hz2
      (by omega) (by omega) (by nlinarith) (by nlinarith)⟩
/-- Peak CUSUM lower bound `cusumFactor n p z t₀ ≥ 2 η₀ τ₀ √n` on `burnInGrid n α`. -/
theorem exists_mem_burnInGrid_cusumFactor_ge {n p z : ℕ} {τ₀ η₀ α : ℝ} (hα0 : 0 < α)
    (hα : α < 1 / 2) (hτ0 : 0 < τ₀) (hη0 : 0 < η₀) (hη : η₀ ≤ ((n : ℝ) - (p : ℝ)) / (n : ℝ))
    (hz1 : τ₀ * (n : ℝ) ≤ (z : ℝ)) (hz2 : (z : ℝ) ≤ (1 - τ₀) * (n : ℝ))
    (hn : 8 / (1 - 2 * α) ≤ (n : ℝ)) :
    ∃ t₀ ∈ burnInGrid n α, 2 * η₀ * τ₀ * √(n : ℝ) ≤ cusumFactor n p z t₀ := by
  obtain ⟨L, R, hLR, _, hIcc⟩ := subgrid_Icc_bounds hα0 hα hτ0 hη0 hη hz1 hz2 hn
  exact ⟨L, (hIcc L (Finset.left_mem_Icc.mpr hLR)).1, (hIcc L (Finset.left_mem_Icc.mpr hLR)).2⟩
/-- Lower bound `η₀ τ₀ √(1 - 2 α) n ≤ √(∑_{t ∈ burnInGrid n α} γ_t^2)` (`cpreg.tex:1043`). -/
theorem sqrt_sum_sq_cusumFactor_ge {n p z : ℕ} {τ₀ η₀ α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2)
    (hτ0 : 0 < τ₀) (hη0 : 0 < η₀) (hη : η₀ ≤ ((n : ℝ) - (p : ℝ)) / (n : ℝ))
    (hz1 : τ₀ * (n : ℝ) ≤ (z : ℝ)) (hz2 : (z : ℝ) ≤ (1 - τ₀) * (n : ℝ))
    (hn : 8 / (1 - 2 * α) ≤ (n : ℝ)) :
    η₀ * τ₀ * √(1 - 2 * α) * (n : ℝ) ≤ √(∑ t : burnInGrid n α, (cusumFactor n p z t.1) ^ 2) := by
  have hgap : 0 < 1 - 2 * α := (by linarith)
  have hn_pos : (0 : ℝ) < n := (by positivity : (0 : ℝ) < 8 / (1 - 2 * α)).trans_le hn
  obtain ⟨L, R, _, hcard, hIcc⟩ := subgrid_Icc_bounds hα0 hα hτ0 hη0 hη hz1 hz2 hn
  rw [Finset.sum_coe_sort (burnInGrid n α) (fun t ↦ (cusumFactor n p z t) ^ 2),
    ← Real.sqrt_sq (by positivity : 0 ≤ η₀ * τ₀ * √(1 - 2 * α) * n)]
  refine Real.sqrt_le_sqrt (calc
    (η₀ * τ₀ * √(1 - 2 * α) * n) ^ 2 = (((1 - 2 * α) / 4) * n) * (2 * η₀ * τ₀ * √(n : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt hgap.le, Real.sq_sqrt hn_pos.le]; ring
    _ ≤ ∑ _t ∈ Finset.Icc L R, (2 * η₀ * τ₀ * √(n : ℝ)) ^ 2 :=
        (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)).trans_eq (by simp)
    _ ≤ ∑ t ∈ Finset.Icc L R, (cusumFactor n p z t) ^ 2 :=
        Finset.sum_le_sum fun t ht ↦ pow_le_pow_left₀ (by positivity) (hIcc t ht).2 2
    _ ≤ ∑ t ∈ burnInGrid n α, (cusumFactor n p z t) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ (hIcc t ht).1) fun _ _ _ ↦ sq_nonneg _)

/-! ### 2. Deterministic Signal/Noise Decomposition and Theorem 2 Reductions -/
/-- Signal-plus-noise decomposition of `Q'_t` when `X^\top X` is positive definite. -/
theorem primedStat_singleRegressionResponse_eq {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : (Xᵀ * X).PosDef) (z : ℕ) (β₁ β₂ : EuclideanSpace ℝ (Fin p))
    (ε : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    let A := canonicalSketch X; let Y := singleRegressionResponse X z β₁ β₂ ε
    primedStat n (sketchedDesign A X t) (sketchedResponse A Y) t =
      √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) •
        (((sketchedDesign A X t)ᵀ * sketchedDesign A X z).toEuclideanLin (singleChangeDiff β₁ β₂)) +
      √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) •
        ((sketchedDesign A X t)ᵀ.toEuclideanLin (Aᵀ.toEuclideanLin ε)) := by
  intro A Y; rw [primedStat_def,
    sketchedResponse_singleRegressionResponse (isComplementarySketch_canonicalSketch hX) z β₁ β₂ ε,
    map_add, smul_add]; congr 2; ext j
  exact congrFun (Matrix.mulVec_mulVec (singleChangeDiff β₁ β₂).ofLp
    (sketchedDesign A X t)ᵀ (sketchedDesign A X z)) j
/-- **Deterministic Theorem 2(1) reduction (`cpreg.tex:1008`)**: null bound implies test is `0`. -/
theorem singleChangeTestPrime_eq_zero_of_null_bound {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : EuclideanSpace ℝ (Fin n)) {α lam T : ℝ} (hT : 0 < T)
    (hQ : ∀ t ∈ burnInGrid n α, ∀ j : Fin p,
      |primedStat n (sketchedDesign (canonicalSketch X) X t)
        (sketchedResponse (canonicalSketch X) Y) t j| ≤ lam) :
    singleChangeTestPrime X Y α lam T = 0 := by
  let q := fun t ↦ primedStat n (sketchedDesign (canonicalSketch X) X t)
    (sketchedResponse (canonicalSketch X) Y) t
  rw [singleChangeTestPrime_def]; by_cases hpn : p < n
  · have hno : ¬ ∃ t ∈ burnInGrid n α, T ≤ ‖EuclideanSpace.softThreshold lam (q t)‖ := by
      rintro ⟨t, ht, hle⟩; rw [show EuclideanSpace.softThreshold lam (q t) = 0 by
        ext j; exact Real.softThreshold_of_abs_le (hQ t ht j), norm_zero] at hle; linarith
    dsimp [q] at hno; simp only [hpn, hno, ↓reduceIte]
  · simp only [hpn, ↓reduceIte]
/-- **Deterministic Theorem 2(2) reduction (`cpreg.tex:1010-1015`)**: peak signal gives test `1`. -/
theorem singleChangeTestPrime_eq_one_of_bounds {n p z k t₀ : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (Y : EuclideanSpace ℝ (Fin n)) {θ : EuclideanSpace ℝ (Fin p)} {α lam T E_sig : ℝ}
    (hp : p < n) (hlam : 0 ≤ lam) (hθk : l0Norm θ ≤ k) (ht : t₀ ∈ burnInGrid n α)
    (hsig : ‖restrictVec (l0Support θ) (primedStat n (sketchedDesign (canonicalSketch X) X t₀)
      (sketchedResponse (canonicalSketch X) Y) t₀ - cusumFactor n p z t₀ • θ)‖ ≤ E_sig)
    (hT : T ≤ cusumFactor n p z t₀ * ‖θ‖ - E_sig - √(k : ℝ) * lam) :
    singleChangeTestPrime X Y α lam T = 1 := by
  let f := fun t ↦ primedStat n (sketchedDesign (canonicalSketch X) X t)
    (sketchedResponse (canonicalSketch X) Y) t; let q := f t₀; let S := l0Support θ
  have hsoft_err : ‖restrictVec S (EuclideanSpace.softThreshold lam q - q)‖ ≤ √(k : ℝ) * lam := by
    rw [l0Norm_def] at hθk; refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_sq_restrictVec, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    refine ((Finset.sum_le_sum (g := fun _ ↦ lam ^ 2) fun j _ ↦ ?_).trans_eq
      ((Finset.sum_const _).trans (nsmul_eq_mul _ _))).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hθk) (sq_nonneg lam))
    simp only [PiLp.sub_apply, EuclideanSpace.softThreshold_apply]; exact (sq_abs _).symm.trans_le
      (pow_le_pow_left₀ (abs_nonneg _) (Real.abs_softThreshold_sub_self_le hlam (q j)) 2)
  have hdecomp : cusumFactor n p z t₀ • θ = restrictVec S (EuclideanSpace.softThreshold lam q) -
      restrictVec S (EuclideanSpace.softThreshold lam q - q) -
      restrictVec S (q - cusumFactor n p z t₀ • θ) := by
    ext j; by_cases hj : j ∈ S; exacts [by simp [hj], by
      simp [hj, show θ j = 0 by by_contra h; exact hj (mem_l0Support_iff.mpr h)]]
  have hlow : cusumFactor n p z t₀ * ‖θ‖ ≤ ‖cusumFactor n p z t₀ • θ‖ :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg θ)).trans_eq
      (by rw [norm_smul, Real.norm_eq_abs])
  have h1 := norm_sub_le (restrictVec S (EuclideanSpace.softThreshold lam q) -
    restrictVec S (EuclideanSpace.softThreshold lam q - q))
    (restrictVec S (q - cusumFactor n p z t₀ • θ)); rw [← hdecomp] at h1
  have h2 := norm_sub_le (restrictVec S (EuclideanSpace.softThreshold lam q))
    (restrictVec S (EuclideanSpace.softThreshold lam q - q))
  have h3 := norm_restrictVec_le S (EuclideanSpace.softThreshold lam q)
  have hex : ∃ t ∈ burnInGrid n α, T ≤ ‖EuclideanSpace.softThreshold lam (f t)‖ :=
    ⟨t₀, ht, by dsimp [q] at *; linarith⟩
  rw [singleChangeTestPrime_def]; dsimp [f] at hex; simp only [hp, hex, ↓reduceIte]

/-! ### 3. Deterministic Proposition 3 Singular-Vector Perturbation Reduction -/
/-- **Deterministic Proposition 3 reduction (`cpreg.tex:1019-1044`)**: Wedin `sin ∠` bound. -/
theorem sinAngle_charcoalProjPrime_le_of_bounds {n p m k z : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (Y : EuclideanSpace ℝ (Fin n))
    {θ : EuclideanSpace ℝ (Fin p)} {α lam : ℝ} (hθ : θ ≠ 0) (hθk : l0Norm θ ≤ k)
    (hγ : 0 < ∑ t : burnInGrid n α, (cusumFactor n p z t.1) ^ 2)
    (hQ : ∀ t ∈ burnInGrid n α, ∀ j : Fin p,
      |primedStat n (sketchedDesign A X t) (sketchedResponse A Y) t j -
        θ j * cusumFactor n p z t| ≤ lam) :
    sinAngle (canonicalLeadingLeftSingularVec (softThresholdMatrix lam (primedMatrix A X Y α))) θ ≤
      (4 * lam * √((k : ℝ) * ((burnInGrid n α).card : ℝ))) /
        (‖θ‖ * √(∑ t : burnInGrid n α, (cusumFactor n p z t.1) ^ 2)) := by
  have hp1 : 1 ≤ p := (by by_contra hp0; exact hθ (by ext j; exact Fin.elim0 ⟨j.1, by omega⟩))
  have hv := isLeadingLeftSingularVec_canonicalLeadingLeftSingularVec hp1
    (softThresholdMatrix lam (primedMatrix A X Y α))
  have hQ' : ∀ j : Fin p, ∀ t : burnInGrid n α,
      |primedMatrix A X Y α j t - θ j * cusumFactor n p z t.1| ≤ lam := fun j t ↦ by
    rw [primedMatrix_apply]; exact hQ t.1 t.2 j
  simpa only [Fintype.card_coe] using (sinAngle_le_of_softThresholdMatrix hθ hγ hθk hQ' hv).1

/-! ### 4. Deterministic Theorem 4 and Theorem 5 Localization Reductions -/
private theorem alignedUnit_spec {p : ℕ} (vHat θ : EuclideanSpace ℝ (Fin p)) (hv : ‖vHat‖ = 1) :
    let w := if 0 ≤ ⟪vHat, θ⟫_ℝ then vHat else -vHat
    ‖w‖ = 1 ∧ 0 ≤ ⟪w, θ⟫_ℝ ∧ sinAngle w θ = sinAngle vHat θ ∧
      ∀ u : EuclideanSpace ℝ (Fin p), |⟪w, u⟫_ℝ| = |⟪vHat, u⟫_ℝ| := by
  intro w; refine ⟨by dsimp [w]; split_ifs <;> simp [hv], ?_, ?_, fun u ↦ by
    dsimp [w]; split_ifs <;> simp [inner_neg_left]⟩
  · dsimp [w]; split_ifs with h; exacts [h, by rw [inner_neg_left]; linarith]
  · dsimp [w]; split_ifs
    exacts [rfl, by rw [sinAngle_def, sinAngle_def, inner_neg_left, norm_neg, neg_div, neg_sq]]
private theorem sum_abs_subset_le_sqrt {p : ℕ} (T : Finset (Fin p))
    (u : EuclideanSpace ℝ (Fin p)) : ∑ j ∈ T, |u j| ≤ √(T.card : ℝ) * ‖u‖ := by
  refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T (fun j ↦ |u j|) (fun _ ↦ (1 : ℝ))
  have hle : ∑ j ∈ T, (u j) ^ 2 ≤ ∑ j : Fin p, (u j) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (u j)
  simp only [mul_one, sq_abs, one_pow, Finset.sum_const, nsmul_eq_mul, Real.norm_eq_abs] at hcs ⊢
  exact hcs.trans ((mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)).trans_eq (mul_comm _ _))
/-- Unified CUSUM peak-perturbation localization bound (`cpreg.tex:1069-1084, 1126-1131`). -/
theorem abs_argmaxFinset_sub_le_of_cusum_perturbation {n p z : ℕ} {G : Finset ℕ} (hzG : z ∈ G)
    (hG : G ⊆ Finset.Icc 1 (n - 1)) (hp : p < n) {θ vHat : EuclideanSpace ℝ (Fin p)} (hθ : θ ≠ 0)
    (hv : ‖vHat‖ = 1) (hsin : sinAngle vHat θ ≤ 1 / 2) {f : ℕ → EuclideanSpace ℝ (Fin p)} {E : ℝ}
    (hf : ∀ t ∈ G, |⟪vHat, f t - cusumFactor n p z t • θ⟫_ℝ| ≤ E) :
    |(argmaxFinset G (fun t ↦ |⟪vHat, f t⟫_ℝ|) : ℝ) - (z : ℝ)| / (n : ℝ) ≤
      (2 * E) / ((((n : ℝ) - (p : ℝ)) / (n : ℝ)) *
        min ((z : ℝ) / (n : ℝ)) (((n : ℝ) - (z : ℝ)) / (n : ℝ)) * √(n : ℝ) * ‖θ‖) := by
  obtain ⟨hz1, hzn⟩ := Finset.mem_Icc.mp (hG hzG)
  let zHat := argmaxFinset G (fun t ↦ |⟪vHat, f t⟫_ℝ|)
  obtain ⟨hzHatG, hmax⟩ := argmaxFinset_mem_and_ge ⟨z, hzG⟩ (fun t ↦ |⟪vHat, f t⟫_ℝ|)
  obtain ⟨hzHat1, hzHatn⟩ := Finset.mem_Icc.mp (hG hzHatG)
  have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ; have hzn_lt : z < n := (by omega)
  have hnz_pos : (0 : ℝ) < (n : ℝ) - z := sub_pos.mpr (by exact_mod_cast hzn_lt)
  have hz_pos : (0 : ℝ) < z := (by exact_mod_cast hz1); have hn_pos : (0 : ℝ) < n := by linarith
  have hnp_pos : (0 : ℝ) < (n : ℝ) - p := sub_pos.mpr (by exact_mod_cast hp)
  let w := if 0 ≤ ⟪vHat, θ⟫_ℝ then vHat else -vHat
  obtain ⟨hw_unit, hw_inner_nn, hw_sin, hw_abs⟩ := alignedUnit_spec vHat θ hv
  have hcos_ge : (1 / 2 : ℝ) * ‖θ‖ ≤ ⟪w, θ⟫_ℝ := by
    have hsq := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr
      ((norm_sub_unit_le_two_mul_sinAngle_of_inner_nonneg hw_unit hθ hw_inner_nn).trans
        (by rw [hw_sin]; linarith : 2 * sinAngle w θ ≤ 1))
    rw [norm_sub_sq_real, hw_unit, show ‖‖θ‖⁻¹ • θ‖ = 1 by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hθ_pos, inv_mul_cancel₀ hθ_pos.ne'],
      real_inner_smul_right] at hsq
    exact (le_div_iff₀ hθ_pos).mp (by
      rw [show ⟪w, θ⟫_ℝ / ‖θ‖ = ‖θ‖⁻¹ * ⟪w, θ⟫_ℝ by ring]; dsimp [w] at *; linarith)
  have hfz : cusumFactor n p z z * ⟪w, θ⟫_ℝ - E ≤ |⟪w, f z⟫_ℝ| := by
    have h1 : |⟪w, f z - cusumFactor n p z z • θ⟫_ℝ| ≤ E := by rw [hw_abs]; exact hf z hzG
    rw [inner_sub_right, real_inner_smul_right] at h1
    linarith [(abs_le.mp h1).1, le_abs_self ⟪w, f z⟫_ℝ]
  have hfzHat : |⟪w, f zHat⟫_ℝ| ≤ cusumFactor n p z zHat * ⟪w, θ⟫_ℝ + E := by
    have h1 : |⟪w, f zHat - cusumFactor n p z zHat • θ⟫_ℝ| ≤ E := by rw [hw_abs]; exact hf _ hzHatG
    have hγ_nn := mul_nonneg (cusumFactor_nonneg hp.le hzn_lt.le zHat) hw_inner_nn
    rw [show ⟪w, f zHat⟫_ℝ = ⟪w, f zHat - cusumFactor n p z zHat • θ⟫_ℝ +
      cusumFactor n p z zHat * ⟪w, θ⟫_ℝ by rw [inner_sub_right, real_inner_smul_right]; ring]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hγ_nn]; linarith)
  have hmax_w : |⟪w, f z⟫_ℝ| ≤ |⟪w, f zHat⟫_ℝ| := by rw [hw_abs, hw_abs]; exact hmax z hzG
  have hγ_sub_nn := sub_nonneg.mpr (cusumFactor_le_at_changepoint hz1 hzn_lt hp.le hzHat1 hzHatn)
  have hdiff_θ : (cusumFactor n p z z - cusumFactor n p z zHat) * ‖θ‖ ≤ 4 * E := by
    linarith [mul_le_mul_of_nonneg_left hcos_ge hγ_sub_nn]
  have hcomb := (mul_le_mul_of_nonneg_right
    (cusumFactor_sub_ge (z := z) (t := zHat) hp.le hz1 hzn hzHat1 hzHatn) hθ_pos.le).trans hdiff_θ
  let D : ℝ := (((n : ℝ) - p) / n) * min ((z : ℝ) / n) (((n : ℝ) - z) / n) * √(n : ℝ) * ‖θ‖
  rw [le_div_iff₀ (by positivity)]
  linarith [show (|(zHat : ℝ) - z| / n) * D = (((n : ℝ) - p) / n) *
    min ((z : ℝ) / n) (((n : ℝ) - z) / n) * (|(zHat : ℝ) - z| / √(n : ℝ)) * ‖θ‖ by
      dsimp [D]; field_simp [(Real.sqrt_pos.mpr hn_pos).ne', hn_pos.ne']
      rw [Real.sq_sqrt hn_pos.le]]
/-- Off-support `ℓ_2` and `ℓ_1` bounds `‖v̂_{S^c}‖_2 ≤ sin ∠` and `∑_{S^c} |v̂_j| ≤ √p sin ∠`. -/
theorem norm_restrictVec_compl_le_sinAngle {p : ℕ} {vHat θ : EuclideanSpace ℝ (Fin p)}
    (hv : ‖vHat‖ = 1) (hθ : θ ≠ 0) : ‖restrictVec (l0Support θ)ᶜ vHat‖ ≤ sinAngle vHat θ ∧
      ∑ j ∈ (l0Support θ)ᶜ, |vHat j| ≤ √(p : ℝ) * sinAngle vHat θ := by
  let S := l0Support θ; have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  let v : EuclideanSpace ℝ (Fin p) := ‖θ‖⁻¹ • θ; let c : ℝ := ⟪vHat, v⟫_ℝ
  have hv_unit : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hθ_pos, inv_mul_cancel₀ hθ_pos.ne']
  have hrest_eq : restrictVec Sᶜ vHat = restrictVec Sᶜ (vHat - c • v) := by
    ext j; by_cases hj : j ∈ Sᶜ
    exacts [by simp [hj, v, show θ j = 0 by
      by_contra h; exact Finset.mem_compl.mp hj (mem_l0Support_iff.mpr h)], by simp [hj]]
  have hsq : ‖vHat - c • v‖ ^ 2 = 1 - c ^ 2 := by
    rw [norm_sub_sq_real, hv, norm_smul, Real.norm_eq_abs, hv_unit, mul_one, one_pow, sq_abs,
      real_inner_smul_right]; change 1 - 2 * (c * c) + c ^ 2 = 1 - c ^ 2; ring
  have hnorm_le : ‖restrictVec Sᶜ vHat‖ ≤ sinAngle vHat θ := by
    rw [hrest_eq, sinAngle_def, show ⟪vHat, θ⟫_ℝ / (‖vHat‖ * ‖θ‖) = c by
      dsimp [c, v]; rw [real_inner_smul_right, hv, one_mul, div_eq_inv_mul],
      ← hsq, Real.sqrt_sq (norm_nonneg _)]; exact norm_restrictVec_le Sᶜ _
  refine ⟨hnorm_le, ?_⟩; rw [show ∑ j ∈ Sᶜ, |vHat j| = ∑ j ∈ Sᶜ, |restrictVec Sᶜ vHat j| from
    Finset.sum_congr rfl fun j hj ↦ by simp [hj]]
  have hc_le : (Sᶜ.card : ℝ) ≤ p := by exact_mod_cast Sᶜ.card_le_univ.trans_eq (Fintype.card_fin p)
  exact (sum_abs_subset_le_sqrt Sᶜ (restrictVec Sᶜ vHat)).trans
    (mul_le_mul (Real.sqrt_le_sqrt hc_le) hnorm_le (norm_nonneg _) (Real.sqrt_nonneg _))
private theorem sum_abs_le_sqrt_add_two_mul_sqrt_mul_sinAngle {p k : ℕ}
    {vHat θ : EuclideanSpace ℝ (Fin p)} (hv : ‖vHat‖ = 1) (hθ : θ ≠ 0) (hθk : l0Norm θ ≤ k) :
    ∑ j : Fin p, |vHat j| ≤ √(k : ℝ) + 2 * √(p : ℝ) * sinAngle vHat θ := by
  let S := l0Support θ; rw [l0Norm_def] at hθk
  have hS : ∑ j ∈ S, |vHat j| ≤ √(k : ℝ) := (sum_abs_subset_le_sqrt S vHat).trans
    (by rw [hv, mul_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hθk))
  have hSc := (norm_restrictVec_compl_le_sinAngle hv hθ).2
  have hnn : 0 ≤ √(p : ℝ) * sinAngle vHat θ := (by rw [sinAngle_def]; positivity)
  rw [← Finset.sum_add_sum_compl S]; linarith
/-- **Deterministic Theorem 4 reduction (`cpreg.tex:1050-1084`)**: rate `λ^2 √k / (√n ‖θ‖_2^2)`. -/
theorem charcoalProjPrime_fst_sub_le_of_bounds {n p z k : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (Y : EuclideanSpace ℝ (Fin n)) {θ : EuclideanSpace ℝ (Fin p)} {η₀ α lam : ℝ}
    (hα0 : 0 < α) (hα : α < 1 / 2) (hη0 : 0 < η₀) (hn : 8 / (1 - 2 * α) ≤ (n : ℝ))
    (hη : η₀ ≤ ((n : ℝ) - (p : ℝ)) / (n : ℝ)) (hz : z ∈ burnInGrid n α) (hθ : θ ≠ 0)
    (hθk : l0Norm θ ≤ k) (hθ_lam : ‖θ‖ ≤ lam) (hQ : ∀ t ∈ burnInGrid n α, ∀ j : Fin p,
      |primedStat n (sketchedDesign (canonicalSketch X) X t)
        (sketchedResponse (canonicalSketch X) Y) t j - θ j * cusumFactor n p z t| ≤ lam) :
    |((charcoalProjPrime X Y lam α).1 : ℝ) - (z : ℝ)| / (n : ℝ) ≤
      ((2 + 16 / (η₀ * α * √(1 - 2 * α))) / (η₀ * α)) *
        (lam ^ 2 * √(k : ℝ) / (√(n : ℝ) * ‖θ‖ ^ 2)) := by
  obtain ⟨⟨_, hzn⟩, hzα1, hzα2⟩ := mem_burnInGrid_iff.mp hz
  have hgap : 0 < 1 - 2 * α := (by linarith); have hn_pos : (0 : ℝ) < n := by
    linarith [((lt_div_iff₀ hgap).mpr (by nlinarith : 8 * (1 - 2 * α) < 8)).trans_le hn]
  have hnp_pos : 0 < (n : ℝ) - p := (mul_pos hη0 hn_pos).trans_le ((le_div_iff₀ hn_pos).mp hη)
  have hp_lt : p < n := Nat.cast_lt.mp (by linarith : (p : ℝ) < n)
  have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ; have hlam_pos : 0 < lam := hθ_pos.trans_le hθ_lam
  have hp1 : 1 ≤ p := (by by_contra hp0; exact hθ (by ext j; exact Fin.elim0 ⟨j.1, by omega⟩))
  let c_gam : ℝ := η₀ * α * √(1 - 2 * α); have hc_gam_pos : 0 < c_gam := by positivity
  have hgam_ge : c_gam * n ≤ √(∑ t : burnInGrid n α, (cusumFactor n p z t.1) ^ 2) :=
    sqrt_sum_sq_cusumFactor_ge hα0 hα hα0 hη0 hη hzα1 hzα2 hn
  have hsum_pos : 0 < ∑ t : burnInGrid n α, (cusumFactor n p z t.1) ^ 2 := by
    by_contra hle; have h0 := le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [h0, Real.sqrt_zero] at hgam_ge; linarith [mul_pos hc_gam_pos hn_pos]
  let A := canonicalSketch X
  let q := fun t ↦ primedStat n (sketchedDesign A X t) (sketchedResponse A Y) t
  let vHat := canonicalLeadingLeftSingularVec (softThresholdMatrix lam (primedMatrix A X Y α))
  have hv_unit : ‖vHat‖ = 1 := (isLeadingLeftSingularVec_iff.mp
    (isLeadingLeftSingularVec_canonicalLeadingLeftSingularVec hp1
      (softThresholdMatrix lam (primedMatrix A X Y α)))).1
  have hsin_le : sinAngle vHat θ ≤ (4 / c_gam) * (lam * √(k : ℝ) / (√(n : ℝ) * ‖θ‖)) :=
    (sinAngle_charcoalProjPrime_le_of_bounds A X Y hθ hθk hsum_pos hQ).trans
      ((div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left (burnInGrid_card_le n α) (Nat.cast_nonneg k))) (by positivity))
        (by positivity) (mul_le_mul_of_nonneg_left hgam_ge hθ_pos.le)).trans_eq (by
          rw [Real.sqrt_mul (Nat.cast_nonneg k), ← mul_assoc]
          field_simp [hc_gam_pos.ne', hθ_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne', hn_pos.ne']
          rw [Real.sq_sqrt hn_pos.le]))
  have hgrid_ne : (burnInGrid n α).Nonempty := ⟨z, hz⟩
  rw [show (charcoalProjPrime X Y lam α).1 = argmaxFinset (burnInGrid n α) (fun t ↦ |⟪vHat, q t⟫_ℝ|)
    by rw [charcoalProjPrime_def]; simp only [hp_lt, hgrid_ne, ↓reduceIte, ↓reduceDIte]; rfl]
  have hηα_le1 : η₀ * α ≤ 1 := by
    have := hη.trans ((div_le_one hn_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) p])); nlinarith
  rcases le_or_gt (sinAngle vHat θ) (1 / 2) with hsin_half | hsin_gt
  · let E : ℝ := (1 + 8 / c_gam) * (lam ^ 2 * √(k : ℝ) / ‖θ‖)
    have hf_bound : ∀ t ∈ burnInGrid n α, |⟪vHat, q t - cusumFactor n p z t • θ⟫_ℝ| ≤ E :=
        fun t ht ↦ by
      let d := q t - cusumFactor n p z t • θ
      have hd : ∀ j : Fin p, |d j| ≤ lam := fun j ↦ by simpa [d, q, mul_comm] using hQ t ht j
      have hinner : |⟪vHat, d⟫_ℝ| ≤ (∑ j : Fin p, |vHat j|) * lam := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
          (by rw [← Finset.mul_sum, mul_comm]))
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hd j) (abs_nonneg _)
      let r := lam * √(k : ℝ) / ‖θ‖
      have hr : √(k : ℝ) ≤ r := (le_div_iff₀ hθ_pos).mpr
        ((mul_le_mul_of_nonneg_left hθ_lam (by positivity)).trans_eq (mul_comm _ _))
      have hp_le_n : √(p : ℝ) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hp_lt.le)
      have h2psin : 2 * √(p : ℝ) * sinAngle vHat θ ≤ (8 / c_gam) * r :=
        (mul_le_mul (mul_le_mul_of_nonneg_left hp_le_n zero_le_two) hsin_le
          (by rw [sinAngle_def]; positivity) (by positivity)).trans_eq (by
            dsimp [r]
            field_simp [hc_gam_pos.ne', hθ_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']; ring)
      have hl1 := (sum_abs_le_sqrt_add_two_mul_sqrt_mul_sinAngle hv_unit hθ hθk).trans
        (by linarith : √(k : ℝ) + 2 * √(p : ℝ) * sinAngle vHat θ ≤ r + (8 / c_gam) * r)
      exact hinner.trans ((mul_le_mul_of_nonneg_right hl1 hlam_pos.le).trans_eq
        (by dsimp [E, r]; ring))
    have hpeak := abs_argmaxFinset_sub_le_of_cusum_perturbation hz
      (burnInGrid_subset_Icc n α) hp_lt hθ hv_unit hsin_half hf_bound
    have hmin_ge : α ≤ min ((z : ℝ) / n) (((n : ℝ) - z) / n) :=
      le_min ((le_div_iff₀ hn_pos).mpr hzα1) ((le_div_iff₀ hn_pos).mpr (by linarith))
    have hden_le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hη hmin_ge hα0.le (by positivity)) (Real.sqrt_nonneg (n : ℝ))) hθ_pos.le
    refine hpeak.trans ((div_le_div_of_nonneg_left (by dsimp [E]; positivity) (by positivity)
      hden_le).trans_eq ?_)
    dsimp [E]; field_simp [hc_gam_pos.ne', hη0.ne', hα0.ne', (Real.sqrt_pos.mpr hn_pos).ne',
      hθ_pos.ne']; ring
  · set zHat := argmaxFinset (burnInGrid n α) (fun t ↦ |⟪vHat, q t⟫_ℝ|)
    obtain ⟨⟨_, hzHatn⟩, _, _⟩ := mem_burnInGrid_iff.mp (argmaxFinset_mem_and_ge hgrid_ne _).1
    have h1 : (zHat : ℝ) ≤ n := (by exact_mod_cast hzHatn.trans (Nat.sub_le n 1))
    have h2 : (z : ℝ) ≤ n := (by exact_mod_cast hzn.trans (Nat.sub_le n 1))
    have htriv : |(zHat : ℝ) - z| / n ≤ 1 := (div_le_one hn_pos).mpr (abs_le.mpr
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) zHat], by linarith [Nat.cast_nonneg (α := ℝ) z]⟩)
    have h1_lt : 1 < (8 / c_gam) * (lam * √(k : ℝ) / (√(n : ℝ) * ‖θ‖)) := by
      linarith [hsin_gt.trans_le hsin_le, show 2 * ((4 / c_gam) *
        (lam * √(k : ℝ) / (√(n : ℝ) * ‖θ‖))) =
        (8 / c_gam) * (lam * √(k : ℝ) / (√(n : ℝ) * ‖θ‖)) by ring]
    have hrat_le : lam * √(k : ℝ) / (√(n : ℝ) * ‖θ‖) ≤
        lam ^ 2 * √(k : ℝ) / (√(n : ℝ) * ‖θ‖ ^ 2) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr ((by ring_nf :
        lam * √(k : ℝ) * (√(n : ℝ) * ‖θ‖ ^ 2) = (lam * √(k : ℝ) * √(n : ℝ) * ‖θ‖) * ‖θ‖).trans_le
          ((mul_le_mul_of_nonneg_left hθ_lam (by positivity)).trans_eq (by ring)))
    have hconst_le : 8 / c_gam ≤ (2 + 16 / c_gam) / (η₀ * α) := by
      rw [le_div_iff₀ (by positivity)]; have hc8 : 0 < 8 / c_gam := by positivity
      linarith [(mul_le_mul_of_nonneg_left hηα_le1 hc8.le).trans_eq (mul_one _),
        show 16 / c_gam = 2 * (8 / c_gam) by ring]
    exact htriv.trans ((h1_lt.le.trans (mul_le_mul_of_nonneg_left hrat_le (by positivity))).trans
      (mul_le_mul_of_nonneg_right hconst_le (by positivity)))

/-- **Deterministic Theorem 5 decomposition (`cpreg.tex:1096-1103`)**: `S` + `S^c` + noise split. -/
theorem sampleSplit_inner_sub_le_of_bounds {n p z t : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : (Xᵀ * X).PosDef) (ht1 : 1 ≤ t) (htn : t ≤ n - 1)
    {β₁ β₂ vHat : EuclideanSpace ℝ (Fin p)} (hv : ‖vHat‖ = 1) {ε : EuclideanSpace ℝ (Fin n)}
    {E_sig E_off E_noise : ℝ} (hsig : ‖√((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) • restrictVec
      (l0Support (singleChangeDiff β₁ β₂)) ((((sketchedDesign (canonicalSketch X) X t)ᵀ *
        sketchedDesign (canonicalSketch X) X z) - expectedGramScale n p z t • 1).toEuclideanLin
        (singleChangeDiff β₁ β₂))‖ ≤ E_sig)
    (hoff : |√((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
      ⟪restrictVec (l0Support (singleChangeDiff β₁ β₂))ᶜ vHat, restrictVec
        (l0Support (singleChangeDiff β₁ β₂))ᶜ (((sketchedDesign (canonicalSketch X) X t)ᵀ *
          sketchedDesign (canonicalSketch X) X z).toEuclideanLin (singleChangeDiff β₁ β₂))⟫_ℝ| ≤
      E_off) (hnoise : |√((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) * ⟪vHat, (sketchedDesign
        (canonicalSketch X) X t)ᵀ.toEuclideanLin ((canonicalSketch X)ᵀ.toEuclideanLin ε)⟫_ℝ| ≤
      E_noise) :
    let A := canonicalSketch X; let Y := singleRegressionResponse X z β₁ β₂ ε
    let θ := singleChangeDiff β₁ β₂; let S := l0Support θ
    let s := √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ))))
    ⟪vHat, primedStat n (sketchedDesign A X t) (sketchedResponse A Y) t -
      cusumFactor n p z t • θ⟫_ℝ = ⟪restrictVec S vHat, s • restrictVec S
        ((((sketchedDesign A X t)ᵀ * sketchedDesign A X z) -
          expectedGramScale n p z t • 1).toEuclideanLin θ)⟫_ℝ +
      s * ⟪restrictVec Sᶜ vHat, restrictVec Sᶜ
        (((sketchedDesign A X t)ᵀ * sketchedDesign A X z).toEuclideanLin θ)⟫_ℝ +
      s * ⟪vHat, (sketchedDesign A X t)ᵀ.toEuclideanLin (Aᵀ.toEuclideanLin ε)⟫_ℝ ∧
    |⟪vHat, primedStat n (sketchedDesign A X t) (sketchedResponse A Y) t -
      cusumFactor n p z t • θ⟫_ℝ| ≤ E_sig + E_off + E_noise := by
  intro A Y θ S s; let W := sketchedDesign A X
  have hid : ⟪vHat, primedStat n (W t) (sketchedResponse A Y) t - cusumFactor n p z t • θ⟫_ℝ =
      ⟪restrictVec S vHat, s • restrictVec S ((((W t)ᵀ * W z) -
        expectedGramScale n p z t • 1).toEuclideanLin θ)⟫_ℝ +
      s * ⟪restrictVec Sᶜ vHat, restrictVec Sᶜ (((W t)ᵀ * W z).toEuclideanLin θ)⟫_ℝ +
      s * ⟪vHat, (W t)ᵀ.toEuclideanLin (Aᵀ.toEuclideanLin ε)⟫_ℝ := by
    rw [primedStat_singleRegressionResponse_eq hX z β₁ β₂ ε t,
      cusumFactor_eq_expectedGramScale_mul_sqrt ht1 htn (by omega)]
    let u := (((W t)ᵀ * W z) - expectedGramScale n p z t • 1).toEuclideanLin θ
    have hu : u = ((W t)ᵀ * W z).toEuclideanLin θ - expectedGramScale n p z t • θ := by
      ext j; change (((W t)ᵀ * W z - expectedGramScale n p z t • 1) *ᵥ θ.ofLp) j = _
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
    have hsub_eq : s • (((W t)ᵀ * W z).toEuclideanLin θ) +
        s • ((W t)ᵀ.toEuclideanLin (Aᵀ.toEuclideanLin ε)) - (expectedGramScale n p z t * s) • θ =
        s • u + s • ((W t)ᵀ.toEuclideanLin (Aᵀ.toEuclideanLin ε)) := by
      rw [hu, smul_sub, mul_comm (expectedGramScale n p z t) s, smul_smul]; abel
    have hsc_eq : restrictVec Sᶜ u = restrictVec Sᶜ (((W t)ᵀ * W z).toEuclideanLin θ) := by
      ext j; by_cases hj : j ∈ Sᶜ
      · simp only [restrictVec_apply, hj, ↓reduceIte]; change (((W t)ᵀ * W z -
          expectedGramScale n p z t • 1) *ᵥ θ.ofLp) j = (((W t)ᵀ * W z) *ᵥ θ.ofLp) j
        simp [Matrix.sub_mulVec, Matrix.smul_mulVec, show θ j = 0 by
          by_contra hne; exact Finset.mem_compl.mp hj (mem_l0Support_iff.mpr hne)]
      · simp [hj]
    have hsplit : ∀ (T : Finset (Fin p)) (x : EuclideanSpace ℝ (Fin p)),
        ⟪vHat, restrictVec T x⟫_ℝ = ⟪restrictVec T vHat, restrictVec T x⟫_ℝ := fun T x ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, restrictVec_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ T <;> simp [hj]
    rw [hsub_eq, ← restrictVec_add_compl S u, smul_add, inner_add_right, inner_add_right, hsc_eq,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, hsplit S u,
      hsplit Sᶜ _, real_inner_smul_right]
  refine ⟨hid, ?_⟩; rw [hid]
  have h1 : |⟪restrictVec S vHat, s • restrictVec S ((((W t)ᵀ * W z) -
      expectedGramScale n p z t • 1).toEuclideanLin θ)⟫_ℝ| ≤ E_sig :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul ((norm_restrictVec_le S vHat).trans_eq hv) hsig
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 hoff)) hnoise)

/-! ### 5. Counterexamples at the Non-Strict Burn-In Boundary -/
private theorem burnInGrid_half_odd_empty (p : ℕ) : burnInGrid (2 * p + 1) (1 / 2) = ∅ := by
  ext t; simp only [mem_burnInGrid_iff, Finset.notMem_empty, iff_false]; rintro ⟨_, h1, h2⟩
  rw [show ((2 * p + 1 : ℕ) : ℝ) = 2 * (p : ℝ) + 1 by push_cast; ring] at h1 h2
  have heq : 2 * t = 2 * p + 1 := by exact_mod_cast (by linarith : 2 * (t : ℝ) = 2 * (p : ℝ) + 1)
  omega
private theorem single_norm_and_l0Norm {p : ℕ} (j : Fin p) :
    ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin p))‖ = 1 ∧
      l0Norm (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin p)) = 1 :=
  ⟨by simp, by rw [l0Norm_def, show l0Support (EuclideanSpace.single j (1 : ℝ) :
    EuclideanSpace ℝ (Fin p)) = {j} by ext i; simp [mem_l0Support_iff, eq_comm],
    Finset.card_singleton]⟩
/-- **Counterexample at `α = τ = 1 / 2` (`cpreg.tex:444, 456`)**: empty burn-in grid. -/
theorem exists_burnInGrid_empty_at_half_counterexample :
    ∃ (n z : ℕ → ℕ) (τ η α : ℝ), IsSingleChangepointRegime n z τ η ∧
      (0 < α ∧ α ≤ min τ (1 - τ)) ∧ (∀ p : ℕ, burnInGrid (n p) α = ∅) ∧
      (∀ (p : ℕ) (X : Matrix (Fin (n p)) (Fin p) ℝ) (Y : EuclideanSpace ℝ (Fin (n p))) (lam T : ℝ),
        singleChangeTestPrime X Y α lam T = 0 ∧ charcoalProjPrime X Y lam α = (0, 0)) ∧
      (∀ p : ℕ, 2 ≤ p → ∃ θ : EuclideanSpace ℝ (Fin p), ‖θ‖ = 1 ∧ l0Norm θ = 1 ∧ l0Norm θ ≤ p / 2 ∧
        ∀ (X : Matrix (Fin (n p)) (Fin p) ℝ) (Y : EuclideanSpace ℝ (Fin (n p))) (lam : ℝ),
          √2 / 2 ≤ sinAngle (canonicalLeadingLeftSingularVec
            (softThresholdMatrix lam (primedMatrix (canonicalSketch X) X Y α))) θ) := by
  let n : ℕ → ℕ := fun p ↦ 2 * p + 1; let z : ℕ → ℕ := fun p ↦ p
  refine ⟨n, z, 1 / 2, 1 / 2, 1 / 2, ?_, by norm_num, burnInGrid_half_odd_empty, ?_, ?_⟩
  · rw [isSingleChangepointRegime_iff]
    have hinv0 : Tendsto (fun p : ℕ ↦ (1 / 2 : ℝ) / (2 * (p : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds)
    have hz_tend : Tendsto (fun p : ℕ ↦ (z p : ℝ) / (n p : ℝ)) atTop (𝓝 (1 / 2)) := by
      rw [show (fun p : ℕ ↦ (z p : ℝ) / (n p : ℝ)) =
          fun p : ℕ ↦ 1 / 2 - (1 / 2) / (2 * (p : ℝ) + 1) by
        ext p; have hp : (0 : ℝ) < 2 * p + 1 := by positivity
        dsimp [n, z]; push_cast; field_simp [hp.ne']; ring]
      simpa using tendsto_const_nhds.sub hinv0
    have hη_tend : Tendsto (fun p : ℕ ↦ ((n p : ℝ) - (p : ℝ)) / (n p : ℝ)) atTop (𝓝 (1 / 2)) := by
      rw [show (fun p : ℕ ↦ ((n p : ℝ) - p) / (n p)) = fun p ↦ 1 - (z p : ℝ) / (n p) by
        ext p; have hp : (0 : ℝ) < n p := by dsimp [n]; positivity
        dsimp [z]; field_simp [hp.ne']]
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hz_tend; norm_num at hsub; exact hsub
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, hz_tend, hη_tend⟩
    filter_upwards [eventually_ge_atTop 1] with p hp; dsimp [n, z]; omega
  · intro p X Y lam T; have hemp := burnInGrid_half_odd_empty p
    have hnot : ¬ (burnInGrid (n p) (1 / 2)).Nonempty := by dsimp [n]; rw [hemp]; simp
    exact ⟨by rw [singleChangeTestPrime_def]; dsimp only [n]; rw [hemp]; simp,
      by rw [charcoalProjPrime_def]; simp only [hnot, ↓reduceDIte, ite_self]⟩
  · intro p hp2; have hemp := burnInGrid_half_odd_empty p
    let M₀ : Matrix (Fin p) (burnInGrid (n p) (1 / 2)) ℝ := 0
    let u₀ : EuclideanSpace ℝ (Fin p) := canonicalLeadingLeftSingularVec M₀
    have hu₀_unit : ‖u₀‖ = 1 := (isLeadingLeftSingularVec_iff.mp
      (isLeadingLeftSingularVec_canonicalLeadingLeftSingularVec (by omega) M₀)).1
    let j₀ : Fin p := ⟨0, by omega⟩; let j₁ : Fin p := ⟨1, by omega⟩
    let jStar : Fin p := if |u₀ j₀| ≤ |u₀ j₁| then j₀ else j₁
    obtain ⟨hθ_norm, hθ_l0⟩ := single_norm_and_l0Norm jStar
    have hu₀_sq_pair : (u₀ j₀) ^ 2 + (u₀ j₁) ^ 2 ≤ 1 := by
      have hpair := (Finset.sum_pair (by simp [j₀, j₁, Fin.ext_iff])).symm.trans_le
        (Finset.sum_le_univ_sum_of_nonneg (s := {j₀, j₁}) fun j ↦ sq_nonneg (u₀ j))
      have hns := EuclideanSpace.norm_sq_eq u₀
      simp only [Real.norm_eq_abs, sq_abs, hu₀_unit, one_pow] at hns; linarith
    have hu₀_jstar : (u₀ jStar) ^ 2 ≤ 1 / 2 := by
      dsimp [jStar]; split_ifs with hle <;>
        [have h := pow_le_pow_left₀ (abs_nonneg _) hle 2;
         have h := pow_le_pow_left₀ (abs_nonneg _) (le_of_not_ge hle) 2] <;>
        (simp only [sq_abs] at h; linarith)
    refine ⟨EuclideanSpace.single jStar 1, hθ_norm, hθ_l0, by rw [hθ_l0]; omega, fun X Y lam ↦ ?_⟩
    rw [show softThresholdMatrix lam (primedMatrix (canonicalSketch X) X Y (1 / 2)) = M₀ by
      ext j t; exact False.elim (Finset.notMem_empty t.1 (hemp ▸ t.2))]
    change √2 / 2 ≤ sinAngle u₀ _; rw [sinAngle_def, hu₀_unit, hθ_norm, mul_one, div_one,
      show ⟪u₀, (EuclideanSpace.single jStar 1 : EuclideanSpace ℝ (Fin p))⟫_ℝ = u₀ jStar by
        simp [PiLp.inner_apply], show √2 / 2 = √(1 / 2 : ℝ) by
          rw [← sq_eq_sq₀ (by positivity) (by positivity), div_pow, Real.sq_sqrt zero_le_two,
            Real.sq_sqrt (by positivity)]; norm_num]; exact Real.sqrt_le_sqrt (by linarith)
/-- **Counterexample to Theorem 4 at `α = τ = 1 / 4` (`cpreg.tex:464`)**: `z(p) = p - ⌊p^{3/4}⌋`. -/
theorem exists_thm_localisationRate2_boundary_counterexample :
    ∃ (n z : ℕ → ℕ) (τ η α : ℝ), IsSingleChangepointRegime n z τ η ∧
      (0 < α ∧ α < 1 / 2 ∧ α ≤ min τ (1 - τ)) ∧ (∀ᶠ p in atTop, (burnInGrid (n p) α).Nonempty) ∧
      ∀ C c : ℝ, 0 < C → 0 < c → ∀ᶠ p in atTop,
        ∃ θ : EuclideanSpace ℝ (Fin p), ‖θ‖ = 1 ∧ l0Norm θ = 1 ∧ l0Norm θ ≤ p / 2 ∧
          ∀ (X : Matrix (Fin (n p)) (Fin p) ℝ) (Y : EuclideanSpace ℝ (Fin (n p))),
            C * ((c + 1) * Real.log (p : ℝ)) ^ 2 * √(1 : ℝ) / (√(n p : ℝ) * ‖θ‖ ^ 2) <
              |((charcoalProjPrime X Y ((c + 1) * Real.log (p : ℝ)) α).1 : ℝ) - (z p : ℝ)| /
                (n p : ℝ) := by
  let n : ℕ → ℕ := fun p ↦ 4 * p; let z : ℕ → ℕ := fun p ↦ p - Nat.floor ((p : ℝ) ^ (3 / 4 : ℝ))
  have hfloor_lt : ∀ {p : ℕ}, 2 ≤ p → Nat.floor ((p : ℝ) ^ (3 / 4 : ℝ)) < p := fun {p} hp2 ↦
    (Nat.floor_lt (by positivity)).mpr ((Real.rpow_lt_rpow_of_exponent_lt
      (by exact_mod_cast (by omega : 1 < p)) (by norm_num : (3 / 4 : ℝ) < 1)).trans_eq
        (Real.rpow_one _))
  have hgrid_mem : ∀ {p : ℕ}, 1 ≤ p → p ∈ burnInGrid (n p) (1 / 4) := fun {p} hp1 ↦
    mem_burnInGrid_of_strict hp1 (by dsimp [n]; omega)
      (by dsimp [n]; push_cast; linarith) (by dsimp [n]; push_cast; linarith)
  refine ⟨n, z, 1 / 4, 3 / 4, 1 / 4, ?_, by norm_num, ?_, ?_⟩
  · rw [isSingleChangepointRegime_iff]
    have herr0 : Tendsto (fun p : ℕ ↦ (p : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    have hfl_tend : Tendsto (fun p : ℕ ↦
        (Nat.floor ((p : ℝ) ^ (3 / 4 : ℝ)) : ℝ) / (4 * (p : ℝ))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr0
        (Eventually.of_forall fun _ ↦ by positivity) (by
          filter_upwards [eventually_ge_atTop 1] with p hp1; have hp0 : (0 : ℝ) < p := by positivity
          refine (div_le_div₀ (by positivity) (Nat.floor_le (by positivity)) hp0
            (by linarith)).trans_eq ?_
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hp0]; norm_num)
    have hz_tend : Tendsto (fun p : ℕ ↦ (z p : ℝ) / (n p : ℝ)) atTop (𝓝 (1 / 4)) := by
      refine (show Tendsto (fun p : ℕ ↦ 1 / 4 - (Nat.floor ((p : ℝ) ^ (3 / 4 : ℝ)) : ℝ) / (4 * p))
          atTop (𝓝 (1 / 4)) by simpa using tendsto_const_nhds.sub hfl_tend).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with p hp2; have hp0 : (0 : ℝ) < p := by positivity
      dsimp [n, z]; rw [Nat.cast_sub (hfloor_lt hp2).le, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hp0.ne']
    have hη_tend : Tendsto (fun p : ℕ ↦ ((n p : ℝ) - p) / (n p : ℝ)) atTop (𝓝 (3 / 4)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop 1] with p hp1; have hp0 : (0 : ℝ) < p := by positivity
        dsimp [n]; rw [Nat.cast_mul, Nat.cast_ofNat]; field_simp [hp0.ne']; ring)
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, hz_tend, hη_tend⟩
    filter_upwards [eventually_ge_atTop 2] with p hp2; have := hfloor_lt hp2; dsimp [n, z]; omega
  · filter_upwards [eventually_ge_atTop 1] with p hp1; exact ⟨p, hgrid_mem hp1⟩
  · intro C c hC hc; have hCc_pos : 0 < 2 * C * (c + 1) ^ 2 := by positivity
    have hlog_o : Tendsto (fun p : ℕ ↦ (Real.log (p : ℝ) / (p : ℝ) ^ (1 / 8 : ℝ)) ^ 2)
        atTop (𝓝 0) := by
      simpa using (((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).tendsto_div_nhds_zero
        ).comp tendsto_natCast_atTop_atTop).pow 2
    have hneg_o : Tendsto (fun p : ℕ ↦ (p : ℝ) ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 2,
      (tendsto_order.mp hlog_o).2 ((1 / 2) / (2 * C * (c + 1) ^ 2)) (by positivity),
      (tendsto_order.mp hneg_o).2 (1 / 2) (by norm_num)] with p hp2 hs1 hs2
    have hs1' := (lt_div_iff₀' hCc_pos).mp hs1
    obtain ⟨hθ_norm, hθ_l0⟩ := single_norm_and_l0Norm (⟨0, by omega⟩ : Fin p)
    refine ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, hθ_norm, hθ_l0, by rw [hθ_l0]; omega,
      fun X Y ↦ ?_⟩
    let lam := (c + 1) * Real.log (p : ℝ); have hp_lt_n : p < n p := (by dsimp [n]; omega)
    have hne : (burnInGrid (n p) (1 / 4)).Nonempty := ⟨p, hgrid_mem (by omega)⟩
    have hzHat_mem : (charcoalProjPrime X Y lam (1 / 4)).1 ∈ burnInGrid (n p) (1 / 4) := by
      rw [charcoalProjPrime_def]; simp only [hp_lt_n, hne, ↓reduceIte, ↓reduceDIte]
      exact (argmaxFinset_mem_and_ge hne _).1
    have hzHat_ge_p : (p : ℝ) ≤ ((charcoalProjPrime X Y lam (1 / 4)).1 : ℝ) := by
      have h := (mem_burnInGrid_iff.mp hzHat_mem).2.1; dsimp [n] at h; push_cast at h; linarith
    have hp_pos : (0 : ℝ) < p := (by positivity)
    have hfl_gt := Nat.sub_one_lt_floor ((p : ℝ) ^ (3 / 4 : ℝ))
    have hzp_eq : (z p : ℝ) = p - ⌊(p : ℝ) ^ (3 / 4 : ℝ)⌋₊ := Nat.cast_sub (hfloor_lt hp2).le
    have hdiff_gt : ((p : ℝ) ^ (3 / 4 : ℝ) - 1) / (4 * (p : ℝ)) <
        |((charcoalProjPrime X Y lam (1 / 4)).1 : ℝ) - (z p : ℝ)| / (n p : ℝ) := by
      rw [show (n p : ℝ) = 4 * (p : ℝ) by dsimp [n]; push_cast; rfl]
      exact div_lt_div_of_pos_right ((by linarith : (p : ℝ) ^ (3 / 4 : ℝ) - 1 <
        ((charcoalProjPrime X Y lam (1 / 4)).1 : ℝ) - (z p : ℝ)).trans_le (le_abs_self _))
        (by positivity)
    refine lt_trans ?_ hdiff_gt; rw [hθ_norm, one_pow, mul_one, Real.sqrt_one, mul_one,
      show √(n p : ℝ) = 2 * √(p : ℝ) by
        rw [show (n p : ℝ) = 4 * (p : ℝ) by dsimp [n]; push_cast; rfl,
          Real.sqrt_mul zero_le_four, sqrt_four_eq]]
    have hrpow_pos : 0 < (p : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hp_pos _
    rw [← mul_lt_mul_iff_right₀ (show 0 < 4 * (p : ℝ) ^ (1 / 4 : ℝ) by positivity)]
    have hrhs_id : 4 * (p : ℝ) ^ (1 / 4 : ℝ) * (((p : ℝ) ^ (3 / 4 : ℝ) - 1) / (4 * (p : ℝ))) =
        1 - (p : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [show 4 * (p : ℝ) ^ (1 / 4 : ℝ) * (((p : ℝ) ^ (3 / 4 : ℝ) - 1) / (4 * (p : ℝ))) =
        ((p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (3 / 4 : ℝ)) / p -
          (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (-1 : ℝ) by
            rw [Real.rpow_neg_one]; field_simp [hp_pos.ne'],
        ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
      norm_num; omega
    have hlhs_id : 4 * (p : ℝ) ^ (1 / 4 : ℝ) * (C * lam ^ 2 / (2 * √(p : ℝ))) =
        2 * C * (c + 1) ^ 2 * (Real.log (p : ℝ) / (p : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by
      have hpow2 : ((p : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = (p : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_num
      rw [show √(p : ℝ) = (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) by
        rw [← Real.rpow_add hp_pos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
          ← Real.sqrt_eq_rpow], div_pow, hpow2]; dsimp [lam]; field_simp [hrpow_pos.ne']; ring
    rw [hlhs_id, hrhs_id]; linarith

end Papers.arxiv_2208_06326
