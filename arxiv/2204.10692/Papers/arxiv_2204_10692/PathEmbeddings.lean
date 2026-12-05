module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Nohrouzian, Anatoliy Malyarenko,
   Ying Ni, "Constructing Trinomial Models Based on Cubature Method on Wiener Space:
   Applications to Pricing Financial Derivatives", arXiv:2204.10692 (v1),
   https://arxiv.org/abs/2204.10692. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.BrokenLine
public import Papers.arxiv_2204_10692.ContinuousCompactness
public import Papers.arxiv_2204_10692.RandomWalkCLT

/-!
# Continuous-Path Trinomial Embeddings and Finite-Horizon Atom Laws

This module formalizes the recombining lattice node-set characterizations from Sections 3 and 4.1
(Step 1) together with the continuous-path log-price and stock-price embeddings on `C([0, T], ℝ)`
and their `3 ^ n`-atom Borel probability measures from Section 4.1 (Step 2) and Section 6 of
Hossein Nohrouzian, Anatoliy Malyarenko, and Ying Ni, "Constructing Trinomial Models Based on
Cubature Method on Wiener Space: Applications to Pricing Financial Derivatives"
(`arXiv:2204.10692v1`):

1. **Recombining terminal node cardinality, dashed binomial sub-tree, and Step 1 exponential
   formulas (`Nohrouzianetal.tex:207-210, 414-422`)**:
   exact cardinality `2 * n + 1` of distinct terminal stock prices
   (`card_image_trinomialPathPrice`), even-parity binomial lattice reduction
   (`trinomialNodePrice_two_mul`), and Step 1 exponential step-count formulas
   (`trinomialPathPrice_exp_eq_counts`, `trinomialPathPrice_exp_eq_diff`).
2. **Continuous log-price and stock-price path embeddings (`Nohrouzianetal.tex:426-464`)**:
   affine rescaling `horizonToUnit`, piecewise-linear log-price path `trinomialLogPricePath` with
   initial value `Real.log S₀`, grid-step recurrence (`trinomialLogPricePath_node_succ`), floor
   linear-interpolation formula (`trinomialLogPricePath_apply_floor`), Donsker walk decomposition
   (`trinomialLogPricePath_eq_donskerWalk`), finite-word realization `trinomialFiniteLogPricePath`
   with `3 ^ n` distinct atoms (`injective_trinomialFiniteLogPricePath`,
   `ncard_range_trinomialFiniteLogPricePath`) and singleton mass `p_u ^ n_u * p_m ^ n_m * p_d ^ n_d`
   (`trinomialLogPriceMeasure_singleton`), log-linear and piecewise-linear stock price paths
   `trinomialPricePath` and `trinomialLinearPricePath`, target Brownian and geometric Brownian
   motion paths `brownianLogPricePath` and `gbmHorizonPath`, and Black's `r = 0` specializations.

## Main declarations

* `Papers.arxiv_2204_10692.card_image_trinomialPathPrice`,
  `Papers.arxiv_2204_10692.trinomialNodePrice_two_mul`,
  `Papers.arxiv_2204_10692.trinomialPathPrice_exp_eq_counts`,
  `Papers.arxiv_2204_10692.trinomialPathPrice_exp_eq_diff`.
* `Papers.arxiv_2204_10692.horizonToUnit`,
  `Papers.arxiv_2204_10692.trinomialLogPricePath`,
  `Papers.arxiv_2204_10692.trinomialFiniteLogPricePath`,
  `Papers.arxiv_2204_10692.injective_trinomialFiniteLogPricePath`,
  `Papers.arxiv_2204_10692.ncard_range_trinomialFiniteLogPricePath`,
  `Papers.arxiv_2204_10692.trinomialLogPriceMeasure_singleton`.
* `Papers.arxiv_2204_10692.trinomialPricePath`,
  `Papers.arxiv_2204_10692.trinomialLinearPricePath`,
  `Papers.arxiv_2204_10692.brownianLogPricePath`,
  `Papers.arxiv_2204_10692.gbmHorizonPath`,
  `Papers.arxiv_2204_10692.trinomialLogPriceMeasure`,
  `Papers.arxiv_2204_10692.trinomialPriceMeasure`,
  `Papers.arxiv_2204_10692.trinomialLinearPriceMeasure`.
* `Papers.arxiv_2204_10692.blackTrinomialLogIncrement`,
  `Papers.arxiv_2204_10692.blackTrinomialLogPricePath`,
  `Papers.arxiv_2204_10692.blackTrinomialPricePath`,
  `Papers.arxiv_2204_10692.blackTrinomialLinearPricePath`,
  `Papers.arxiv_2204_10692.forwardGbmHorizonPath`.

## Source correspondence

* Section 3 (`Nohrouzianetal.tex:207-210`, Figure 1 ):
  `card_image_trinomialPathPrice`, `trinomialNodePrice_two_mul`.
* Section 4.1, Steps 1 & 2 (`Nohrouzianetal.tex:414-464`):
  `trinomialPathPrice_exp_eq_counts`, `trinomialPathPrice_exp_eq_diff`,
  `trinomialLogPricePath`, `trinomialLogPricePath_node_succ`, `trinomialLogPricePath_apply_floor`,
  `trinomialFiniteLogPricePath`, `injective_trinomialFiniteLogPricePath`,
  `ncard_range_trinomialFiniteLogPricePath`, `trinomialLogPriceMeasure_singleton`,
  `trinomialPricePath`, `trinomialLinearPricePath`, `brownianLogPricePath`, `gbmHorizonPath`.
* Section 6 (`Nohrouzianetal.tex:790-800`):
  `blackTrinomialLogIncrement`, `blackTrinomialLogPricePath`, `blackTrinomialPricePath`,
  `blackTrinomialLinearPricePath`, `forwardGbmHorizonPath`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_10692

open Filter Finset MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BigOperators ENNReal NNReal Topology

/-! ### Recombining terminal node set, dashed binomial sub-tree, and Step 1 formulas -/

section LatticeNodeSet

private lemma exists_word_with_nodeIdx (n : ℕ) {j : ℕ} (hj : j ≤ 2 * n) :
    ∃ w : Fin n → Fin 3, n + wordUpCount w - wordDownCount w = j := by
  by_cases hnj : n ≤ j
  · let w : Fin n → Fin 3 := fun i ↦ if i.1 < j - n then stepUp else stepMid
    have hu : wordUpCount w = j - n := by
      rw [wordUpCount_def, wordStepCount_def]
      have hsub : (Finset.univ.filter fun i : Fin n ↦ w i = stepUp) =
          Finset.univ.filter (fun i : Fin n ↦ i.1 < j - n) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]
        split_ifs with h <;> simp [h, stepMid_def, stepUp_def]
      rw [hsub]
      have hcard : (Finset.univ.filter fun i : Fin n ↦ i.1 < j - n).card =
          (Finset.range (j - n)).card :=
        Finset.card_bij (fun i _ ↦ i.1)
          (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) (by omega)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      rw [hcard, Finset.card_range]
    have hd : wordDownCount w = 0 := by
      rw [wordDownCount_def, wordStepCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; dsimp [w]; split_ifs <;> decide
    exact ⟨w, by omega⟩
  · let w : Fin n → Fin 3 := fun i ↦ if i.1 < n - j then stepDown else stepMid
    have hd : wordDownCount w = n - j := by
      rw [wordDownCount_def, wordStepCount_def]
      have hsub : (Finset.univ.filter fun i : Fin n ↦ w i = stepDown) =
          Finset.univ.filter (fun i : Fin n ↦ i.1 < n - j) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]
        split_ifs with h <;> simp [h, stepMid_def, stepDown_def]
      rw [hsub]
      have hcard : (Finset.univ.filter fun i : Fin n ↦ i.1 < n - j).card =
          (Finset.range (n - j)).card :=
        Finset.card_bij (fun i _ ↦ i.1)
          (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) (by omega)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      rw [hcard, Finset.card_range]
    have hu : wordUpCount w = 0 := by
      rw [wordUpCount_def, wordStepCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; dsimp [w]; split_ifs <;> decide
    exact ⟨w, by omega⟩

/-- The image of all `3 ^ n` trinomial path prices at step `n` equals the `(2 * n + 1)`-element
recombining lattice image (`Nohrouzianetal.tex:207`). -/
theorem image_trinomialPathPrice_eq_image_range (S₀ : ℝ) {u₀ m₀ d₀ : ℝ}
    (hrec : u₀ * d₀ = m₀ ^ 2) (n : ℕ) :
    (Finset.univ : Finset (Fin n → Fin 3)).image (trinomialPathPrice S₀ u₀ m₀ d₀) =
      (Finset.range (2 * n + 1)).image (trinomialNodePrice S₀ u₀ m₀ d₀ n) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨n + wordUpCount w - wordDownCount w,
    by have := wordUpCount_le w; omega,
    (trinomialPathPrice_eq_trinomialNodePrice S₀ hrec w).symm.trans hw⟩, ?_⟩
  rintro ⟨j, hj, rfl⟩
  obtain ⟨w, hw⟩ := exists_word_with_nodeIdx n (Nat.lt_succ_iff.mp hj)
  exact ⟨w, (trinomialPathPrice_eq_trinomialNodePrice S₀ hrec w).trans (by rw [hw])⟩

/-- When `0 < S₀`, `0 < d₀ < u₀`, `0 < m₀`, and `u₀ * d₀ = m₀ ^ 2`, the `n`-step recombining
trinomial tree has exactly `2 * n + 1` distinct terminal asset prices (`Nohrouzianetal.tex:207`). -/
theorem card_image_trinomialPathPrice {S₀ u₀ m₀ d₀ : ℝ}
    (hS₀ : 0 < S₀) (hd₀ : 0 < d₀) (hdu : d₀ < u₀) (hm₀ : 0 < m₀)
    (hrec : u₀ * d₀ = m₀ ^ 2) (n : ℕ) :
    ((Finset.univ : Finset (Fin n → Fin 3)).image
      (trinomialPathPrice S₀ u₀ m₀ d₀)).card = 2 * n + 1 := by
  rw [image_trinomialPathPrice_eq_image_range S₀ hrec n,
    Finset.card_image_of_injOn, Finset.card_range]
  refine (strictMonoOn_trinomialNodePrice_of_pos hS₀ hd₀ hdu hm₀ hrec n).injOn.mono ?_
  intro j hj
  exact Nat.lt_succ_iff.mp (Finset.mem_coe.mp hj |> Finset.mem_range.mp)

/-- Even-parity nodes `(i, 2 * k)` (`k ≤ i`) in the recombining trinomial tree match the
recombining binomial sub-tree price `S₀ * u₀ ^ k * d₀ ^ (i - k)` (dashed arrows in Figure 1
, `Nohrouzianetal.tex:209, 234-260`). -/
theorem trinomialNodePrice_two_mul (S₀ : ℝ) {u₀ m₀ d₀ : ℝ} (hrec : u₀ * d₀ = m₀ ^ 2)
    {i k : ℕ} (hk : k ≤ i) :
    trinomialNodePrice S₀ u₀ m₀ d₀ i (2 * k) = S₀ * u₀ ^ k * d₀ ^ (i - k) := by
  have habd : k + 0 + (i - k) = i := by omega
  have h := pow_counts_eq_trinomialNodePrice S₀ hrec habd
  rw [pow_zero, mul_one, show i + k - (i - k) = 2 * k by omega] at h
  exact h.symm

/-- Step 1 exponential step-count representation of `trinomialPathPrice` (`Nohrouzianetal.tex:416`):
`S(t_n) = S₀ * exp (u * n_u + d * n_d + m * (n - n_u - n_d))`. -/
theorem trinomialPathPrice_exp_eq_counts (S₀ u m d : ℝ) {n : ℕ} (w : Fin n → Fin 3) :
    trinomialPathPrice S₀ (Real.exp u) (Real.exp m) (Real.exp d) w =
      S₀ * Real.exp (u * (wordUpCount w : ℝ) + d * (wordDownCount w : ℝ) +
        m * ((n : ℝ) - (wordUpCount w : ℝ) - (wordDownCount w : ℝ))) := by
  have hcnt := wordUpCount_add_mid_add_down w
  have hm_eq : (wordMidCount w : ℝ) = (n : ℝ) - (wordUpCount w : ℝ) - (wordDownCount w : ℝ) := by
    have hcast : (wordUpCount w : ℝ) + (wordMidCount w : ℝ) + (wordDownCount w : ℝ) = (n : ℝ) := by
      exact_mod_cast hcnt
    linarith
  rw [trinomialPathPrice_eq_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 2
  rw [hm_eq]
  ring

/-- Step 1 recombined exponential formula (`Nohrouzianetal.tex:421`): when `m = (u + d) / 2`,
`S(t_n) = S₀ * exp ((n_u - n_d) * (u - d) / 2 + n * (u + d) / 2)`. -/
theorem trinomialPathPrice_exp_eq_diff (S₀ u m d : ℝ) (hm : m = (u + d) / 2)
    {n : ℕ} (w : Fin n → Fin 3) :
    trinomialPathPrice S₀ (Real.exp u) (Real.exp m) (Real.exp d) w =
      S₀ * Real.exp (((wordUpCount w : ℝ) - (wordDownCount w : ℝ)) * (u - d) / 2 +
        (n : ℝ) * (u + d) / 2) := by
  rw [trinomialPathPrice_exp_eq_counts, hm]
  congr 2
  ring

end LatticeNodeSet

/-! ### Continuous path-space trinomial processes on `C(Set.Icc (0 : ℝ) T, ℝ)` -/

section PathSpaceEmbeddings

/-- Affine time-rescaling homeomorphism `Set.Icc (0 : ℝ) T ≃ₜ unitInterval` (`t ↦ t / T`). -/
noncomputable def horizonToUnit (T : ℝ) (hT : 0 < T) : Set.Icc (0 : ℝ) T ≃ₜ unitInterval where
  toFun t := ⟨t.1 / T, div_nonneg t.2.1 hT.le, (div_le_one hT).mpr t.2.2⟩
  invFun u := ⟨T * u.1, mul_nonneg hT.le u.2.1, mul_le_of_le_one_right hT.le u.2.2⟩
  left_inv t := Subtype.ext (mul_div_cancel₀ t.1 hT.ne')
  right_inv u := Subtype.ext (mul_div_cancel_left₀ u.1 hT.ne')
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Forward evaluation `(horizonToUnit T hT t : ℝ) = (t : ℝ) / T`. -/
@[simp, grind =] theorem horizonToUnit_apply (T : ℝ) (hT : 0 < T) (t : Set.Icc (0 : ℝ) T) :
    (horizonToUnit T hT t : ℝ) = (t : ℝ) / T := by rfl

/-- Inverse evaluation `((horizonToUnit T hT).symm u : ℝ) = T * (u : ℝ)`. -/
@[simp, grind =] theorem horizonToUnit_symm_apply (T : ℝ) (hT : 0 < T) (u : unitInterval) :
    ((horizonToUnit T hT).symm u : ℝ) = T * (u : ℝ) := by rfl

/-- Left endpoint `horizonToUnit T hT ⟨0, _⟩ = 0`. -/
@[simp] theorem horizonToUnit_zero (T : ℝ) (hT : 0 < T) :
    horizonToUnit T hT ⟨0, Set.left_mem_Icc.mpr hT.le⟩ = 0 := by ext; simp

/-- Right endpoint `horizonToUnit T hT ⟨T, _⟩ = 1`. -/
@[simp] theorem horizonToUnit_self (T : ℝ) (hT : 0 < T) :
    horizonToUnit T hT ⟨T, Set.right_mem_Icc.mpr hT.le⟩ = 1 := by ext; simp [div_self hT.ne']

/-- Grid-node evaluation `horizonToUnit T hT ⟨k * T / n, hk⟩ = ⟨k / n, hk'⟩`. -/
theorem horizonToUnit_grid (T : ℝ) (hT : 0 < T) {n k : ℕ}
    (hk : (k : ℝ) * T / n ∈ Set.Icc (0 : ℝ) T) (hk' : (k : ℝ) / n ∈ Set.Icc (0 : ℝ) 1) :
    horizonToUnit T hT ⟨(k : ℝ) * T / n, hk⟩ = ⟨(k : ℝ) / n, hk'⟩ := by
  ext; simp only [horizonToUnit_apply]; field_simp

/-- Continuous piecewise-linear log-price path `f_w ∈ C(Set.Icc (0 : ℝ) T, ℝ)`
(`Nohrouzianetal.tex:432-444`). -/
noncomputable def trinomialLogPricePath (S₀ r σ T c : ℝ) (hT : 0 < T) (n : ℕ)
    (w : ℕ → Fin 3) : C(Set.Icc (0 : ℝ) T, ℝ) :=
  ContinuousMap.const (Set.Icc (0 : ℝ) T) (Real.log S₀) +
    (ProbabilityTheory.brokenLine n
      (fun i ↦ trinomialLogIncrement r σ (T / (n : ℝ)) c i w)).comp
      (horizonToUnit T hT : C(Set.Icc (0 : ℝ) T, unitInterval))

/-- Definitional formula for `trinomialLogPricePath`. -/
theorem trinomialLogPricePath_def (S₀ r σ T c : ℝ) (hT : 0 < T) (n : ℕ) (w : ℕ → Fin 3) :
    trinomialLogPricePath S₀ r σ T c hT n w =
      ContinuousMap.const (Set.Icc (0 : ℝ) T) (Real.log S₀) +
        (ProbabilityTheory.brokenLine n
          (fun i ↦ trinomialLogIncrement r σ (T / (n : ℝ)) c i w)).comp
          (horizonToUnit T hT : C(Set.Icc (0 : ℝ) T, unitInterval)) := by rfl

/-- Pointwise evaluation of `trinomialLogPricePath S₀ r σ T c hT n w`. -/
@[simp, grind =] theorem trinomialLogPricePath_apply (S₀ r σ T c : ℝ) (hT : 0 < T) (n : ℕ)
    (w : ℕ → Fin 3) (t : Set.Icc (0 : ℝ) T) :
    trinomialLogPricePath S₀ r σ T c hT n w t =
      Real.log S₀ +
        ProbabilityTheory.brokenLine n (fun i ↦ trinomialLogIncrement r σ (T / (n : ℝ)) c i w)
          (horizonToUnit T hT t) := by
  simp only [trinomialLogPricePath_def, ContinuousMap.add_apply, ContinuousMap.const_apply,
    ContinuousMap.comp_apply]; rfl

/-- Floor linear-interpolation formula for `trinomialLogPricePath` (`Nohrouzianetal.tex:442`). -/
theorem trinomialLogPricePath_apply_floor (S₀ r σ T c : ℝ) (hT : 0 < T) (n : ℕ)
    (w : ℕ → Fin 3) (t : Set.Icc (0 : ℝ) T) :
    trinomialLogPricePath S₀ r σ T c hT n w t =
      Real.log S₀ +
        (∑ j ∈ Finset.range ⌊(n : ℝ) * ((t : ℝ) / T)⌋₊,
          trinomialLogIncrement r σ (T / (n : ℝ)) c j w) +
        ((n : ℝ) * ((t : ℝ) / T) - (⌊(n : ℝ) * ((t : ℝ) / T)⌋₊ : ℝ)) *
          trinomialLogIncrement r σ (T / (n : ℝ)) c ⌊(n : ℝ) * ((t : ℝ) / T)⌋₊ w := by
  rw [trinomialLogPricePath_apply, ProbabilityTheory.brokenLine_apply, horizonToUnit_apply,
    smul_eq_mul, add_assoc]

/-- At `n = 0`, `trinomialLogPricePath` is the constant path `Real.log S₀`. -/
@[simp] theorem trinomialLogPricePath_zero_steps (S₀ r σ T c : ℝ) (hT : 0 < T) (w : ℕ → Fin 3) :
    trinomialLogPricePath S₀ r σ T c hT 0 w =
      ContinuousMap.const (Set.Icc (0 : ℝ) T) (Real.log S₀) := by ext t; simp

/-- At `t = 0`, `trinomialLogPricePath` evaluates to `Real.log S₀` (`Nohrouzianetal.tex:435`). -/
theorem trinomialLogPricePath_apply_zero (S₀ r σ T c : ℝ) (hT : 0 < T) (n : ℕ)
    (w : ℕ → Fin 3) :
    trinomialLogPricePath S₀ r σ T c hT n w ⟨0, Set.left_mem_Icc.mpr hT.le⟩ = Real.log S₀ := by
  simp

/-- At `t = T`, `trinomialLogPricePath` evaluates to `Real.log S₀ + ∑ j < n, increment`. -/
theorem trinomialLogPricePath_apply_self (S₀ r σ T c : ℝ) (hT : 0 < T) (n : ℕ)
    (w : ℕ → Fin 3) :
    trinomialLogPricePath S₀ r σ T c hT n w ⟨T, Set.right_mem_Icc.mpr hT.le⟩ =
      Real.log S₀ + ∑ j ∈ Finset.range n, trinomialLogIncrement r σ (T / (n : ℝ)) c j w := by
  simp

private lemma grid_mem_unitInterval {T : ℝ} (hT : 0 < T) {n k : ℕ} (hn : 1 ≤ n)
    (hk : (k : ℝ) * T / n ∈ Set.Icc (0 : ℝ) T) : (k : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n), (div_le_one hn_pos).mpr ?_⟩
  have hk2 : (k : ℝ) * T / n ≤ T := hk.2
  rw [div_le_iff₀ hn_pos] at hk2
  exact (mul_le_mul_iff_left₀ hT).mp (by linarith)

/-- Grid-node evaluation of `trinomialLogPricePath` at `t_k = k * T / n`. -/
theorem trinomialLogPricePath_node (S₀ r σ T c : ℝ) (hT : 0 < T) {n k : ℕ} (hn : 1 ≤ n)
    (w : ℕ → Fin 3) (hk : (k : ℝ) * T / n ∈ Set.Icc (0 : ℝ) T) :
    trinomialLogPricePath S₀ r σ T c hT n w ⟨(k : ℝ) * T / n, hk⟩ =
      Real.log S₀ + ∑ j ∈ Finset.range k, trinomialLogIncrement r σ (T / (n : ℝ)) c j w := by
  rw [trinomialLogPricePath_apply, horizonToUnit_grid T hT hk (grid_mem_unitInterval hT hn hk),
    ProbabilityTheory.brokenLine_node hn _ (grid_mem_unitInterval hT hn hk)]

/-- Stepwise grid-node recurrence `f_w((k + 1) T / n) = f_w(k T / n) + ξ_k` for `k < n`
(`Nohrouzianetal.tex:438`). -/
theorem trinomialLogPricePath_node_succ (S₀ r σ T c : ℝ) (hT : 0 < T) {n k : ℕ} (hk : k < n)
    (w : ℕ → Fin 3) (hk0 : (k : ℝ) * T / n ∈ Set.Icc (0 : ℝ) T)
    (hk1 : ((k + 1 : ℕ) : ℝ) * T / n ∈ Set.Icc (0 : ℝ) T) :
    trinomialLogPricePath S₀ r σ T c hT n w ⟨((k + 1 : ℕ) : ℝ) * T / n, hk1⟩ =
      trinomialLogPricePath S₀ r σ T c hT n w ⟨(k : ℝ) * T / n, hk0⟩ +
        trinomialLogIncrement r σ (T / (n : ℝ)) c k w := by
  have hn : 1 ≤ n := by omega
  rw [trinomialLogPricePath_node S₀ r σ T c hT hn w hk1,
    trinomialLogPricePath_node S₀ r σ T c hT hn w hk0, Finset.sum_range_succ, add_assoc]

/-- Evaluation of `brokenLine n` on a constant sequence `(fun _ ↦ a)`. -/
theorem brokenLine_const_apply (n : ℕ) (a : ℝ) (u : unitInterval) :
    ProbabilityTheory.brokenLine n (fun _ : ℕ ↦ a) u = (n : ℝ) * (u : ℝ) * a := by
  simp only [ProbabilityTheory.brokenLine_apply, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, smul_eq_mul]; ring

/-- Decomposition of `trinomialLogPricePath` into linear drift plus rescaled Donsker walk. -/
theorem trinomialLogPricePath_eq_donskerWalk (S₀ r σ T c : ℝ) (hT : 0 < T) (hc : 0 ≤ c)
    {n : ℕ} (hn : 1 ≤ n) (w : ℕ → Fin 3) :
    trinomialLogPricePath S₀ r σ T c hT n w =
      ⟨fun t ↦ Real.log S₀ + (r - σ ^ 2 / 2) * (t : ℝ), by fun_prop⟩ +
        ((σ * Real.sqrt T) • ProbabilityTheory.donskerWalk n
          (fun i w ↦ Real.sqrt c * trinomialSignRV i w) w).comp
          (horizonToUnit T hT : C(Set.Icc (0 : ℝ) T, unitInterval)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  ext t
  simp only [trinomialLogPricePath_apply, ContinuousMap.add_apply, ContinuousMap.coe_mk,
    ContinuousMap.comp_apply, ContinuousMap.smul_apply, smul_eq_mul,
    ProbabilityTheory.donskerWalk_apply]
  have hsplit : (fun i ↦ trinomialLogIncrement r σ (T / (n : ℝ)) c i w) =
      (fun _ : ℕ ↦ (r - σ ^ 2 / 2) * (T / (n : ℝ))) +
        ((σ * Real.sqrt T * (Real.sqrt (n : ℝ))⁻¹) •
          fun i ↦ Real.sqrt c * trinomialSignRV i w) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, trinomialLogIncrement_eq]
    rw [show Real.sqrt (c * (T / (n : ℝ))) =
        Real.sqrt T * (Real.sqrt (n : ℝ))⁻¹ * Real.sqrt c by
      rw [Real.sqrt_mul hc, Real.sqrt_div hT.le]; ring]; ring
  rw [hsplit, ProbabilityTheory.brokenLine_add, ProbabilityTheory.brokenLine_smul,
    ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, brokenLine_const_apply,
    horizonToUnit_apply,
    show (n : ℝ) * ((t : ℝ) / T) * ((r - σ ^ 2 / 2) * (T / (n : ℝ))) =
      (r - σ ^ 2 / 2) * (t : ℝ) by field_simp [hT.ne', hn_pos.ne']]; ring

/-- Borel measurability of `trinomialLogPricePath S₀ r σ T c hT n`. -/
@[fun_prop] theorem measurable_trinomialLogPricePath (S₀ r σ T c : ℝ) (hT : 0 < T) (n : ℕ) :
    Measurable (trinomialLogPricePath S₀ r σ T c hT n) := by
  rw [ContinuousMap.measurable_iff_eval_of_dense dense_univ]
  intro t _; simp only [trinomialLogPricePath_apply, ProbabilityTheory.brokenLine_apply,
    smul_eq_mul]; fun_prop

/-- Finite-word continuous log-price path `f_w ∈ C(Set.Icc (0 : ℝ) T, ℝ)` on `Fin n → Fin 3`
(`Nohrouzianetal.tex:427-444`). -/
noncomputable def trinomialFiniteLogPricePath (S₀ r σ T c : ℝ) (hT : 0 < T) {n : ℕ}
    (w : Fin n → Fin 3) : C(Set.Icc (0 : ℝ) T, ℝ) :=
  trinomialLogPricePath S₀ r σ T c hT n (fun i ↦ if hi : i < n then w ⟨i, hi⟩ else stepMid)

/-- Definitional formula for `trinomialFiniteLogPricePath`. -/
theorem trinomialFiniteLogPricePath_def (S₀ r σ T c : ℝ) (hT : 0 < T) {n : ℕ}
    (w : Fin n → Fin 3) :
    trinomialFiniteLogPricePath S₀ r σ T c hT w =
      trinomialLogPricePath S₀ r σ T c hT n
        (fun i ↦ if hi : i < n then w ⟨i, hi⟩ else stepMid) := by rfl

/-- `trinomialLogPricePath` depends only on the first `n` coordinates of `w : ℕ → Fin 3`. -/
theorem trinomialLogPricePath_eq_finite (S₀ r σ T c : ℝ) (hT : 0 < T) (n : ℕ)
    (w : ℕ → Fin 3) :
    trinomialLogPricePath S₀ r σ T c hT n w =
      trinomialFiniteLogPricePath S₀ r σ T c hT (fun i : Fin n ↦ w i) := by
  ext t
  rw [trinomialFiniteLogPricePath_def, trinomialLogPricePath_apply, trinomialLogPricePath_apply]
  congr 1
  simp only [ProbabilityTheory.brokenLine_apply, smul_eq_mul]
  set u : unitInterval := horizonToUnit T hT t
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  · rcases eq_or_lt_of_le u.2.2 with hu1 | hu_lt
    · have hfl : ⌊(n : ℝ) * (u : ℝ)⌋₊ = n := by rw [hu1, mul_one, Nat.floor_natCast]
      rw [hfl, hu1, mul_one, sub_self, zero_mul, zero_mul, add_zero, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt := Finset.mem_range.mp hj
      simp only [trinomialLogIncrement_def, trinomialSignRV_def, dite_eq_left hj_lt]
    · have hfl_lt : ⌊(n : ℝ) * (u : ℝ)⌋₊ < n :=
        (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg n) u.2.1)).mpr
          (mul_lt_of_lt_one_right (Nat.cast_pos.mpr hn_pos) hu_lt)
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt := (Finset.mem_range.mp hj).trans hfl_lt
        simp only [trinomialLogIncrement_def, trinomialSignRV_def, dite_eq_left hj_lt]
      · congr 1
        simp only [trinomialLogIncrement_def, trinomialSignRV_def, dite_eq_left hfl_lt]

/-- For `0 < σ`, `0 < T`, and `0 < c`, the map `w ↦ trinomialFiniteLogPricePath S₀ r σ T c hT w`
is injective on `Fin n → Fin 3`: all `3 ^ n` words define distinct continuous trajectories in
`C(Set.Icc (0 : ℝ) T, ℝ)` (`Nohrouzianetal.tex:453-455`). -/
theorem injective_trinomialFiniteLogPricePath (S₀ r : ℝ) {σ T c : ℝ}
    (hσ : 0 < σ) (hT : 0 < T) (hc : 0 < c) (n : ℕ) :
    Function.Injective (trinomialFiniteLogPricePath S₀ r σ T c hT (n := n)) := by
  intro w₁ w₂ heq
  ext ⟨k, hk⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk0 : (k : ℝ) * T / n ∈ Set.Icc (0 : ℝ) T := by
    refine ⟨by positivity, (div_le_iff₀ hn_pos).mpr ?_⟩
    have hle : (k : ℝ) ≤ n := by exact_mod_cast hk.le
    linarith [mul_le_mul_of_nonneg_right hle hT.le]
  have hk1 : ((k + 1 : ℕ) : ℝ) * T / n ∈ Set.Icc (0 : ℝ) T := by
    refine ⟨by positivity, (div_le_iff₀ hn_pos).mpr ?_⟩
    have hle : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
    linarith [mul_le_mul_of_nonneg_right hle hT.le]
  let extW : (Fin n → Fin 3) → (ℕ → Fin 3) :=
    fun w i ↦ if hi : i < n then w ⟨i, hi⟩ else stepMid
  have h0 := ContinuousMap.congr_fun heq ⟨(k : ℝ) * T / n, hk0⟩
  have h1 := ContinuousMap.congr_fun heq ⟨((k + 1 : ℕ) : ℝ) * T / n, hk1⟩
  rw [trinomialFiniteLogPricePath_def, trinomialFiniteLogPricePath_def,
    trinomialLogPricePath_node_succ S₀ r σ T c hT hk (extW w₁) hk0 hk1,
    trinomialLogPricePath_node_succ S₀ r σ T c hT hk (extW w₂) hk0 hk1] at h1
  rw [trinomialFiniteLogPricePath_def, trinomialFiniteLogPricePath_def] at h0
  have hinc : trinomialLogIncrement r σ (T / (n : ℝ)) c k (extW w₁) =
      trinomialLogIncrement r σ (T / (n : ℝ)) c k (extW w₂) := by linarith
  rw [trinomialLogIncrement_eq, trinomialLogIncrement_eq] at hinc
  have hscale_pos : 0 < σ * Real.sqrt (c * (T / (n : ℝ))) :=
    mul_pos hσ (Real.sqrt_pos.mpr (mul_pos hc (div_pos hT hn_pos)))
  have hsign : trinomialSignRV k (extW w₁) = trinomialSignRV k (extW w₂) :=
    mul_left_cancel₀ hscale_pos.ne' (by linarith)
  simp only [trinomialSignRV_def, extW, dite_eq_left hk] at hsign
  rcases fin3_eq_step (w₁ ⟨k, hk⟩) with hs1 | hs1 | hs1 <;>
    rcases fin3_eq_step (w₂ ⟨k, hk⟩) with hs2 | hs2 | hs2 <;>
    rw [hs1, hs2] at hsign ⊢
  all_goals norm_num [stepDown_def, stepMid_def, stepUp_def] at hsign

/-- When `0 < σ`, `0 < T`, and `0 < c`, the set of continuous log-price trajectories
`{f_w | w : Fin n → Fin 3}` has exact cardinality `3 ^ n` (`Nohrouzianetal.tex:453-455`). -/
theorem ncard_range_trinomialFiniteLogPricePath (S₀ r : ℝ) {σ T c : ℝ}
    (hσ : 0 < σ) (hT : 0 < T) (hc : 0 < c) (n : ℕ) :
    (Set.range (trinomialFiniteLogPricePath S₀ r σ T c hT (n := n))).ncard = 3 ^ n := by
  rw [Set.ncard_range_of_injective (injective_trinomialFiniteLogPricePath S₀ r hσ hT hc n),
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Continuous log-linear stock price path `S^n(w) ∈ C(Set.Icc (0 : ℝ) T, ℝ)`. -/
noncomputable def trinomialPricePath (S₀ r σ T c : ℝ) (hT : 0 < T) (n : ℕ)
    (w : ℕ → Fin 3) : C(Set.Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t ↦ Real.exp (trinomialLogPricePath S₀ r σ T c hT n w t),
    Real.continuous_exp.comp (trinomialLogPricePath S₀ r σ T c hT n w).continuous⟩

/-- Definitional formula for `trinomialPricePath`. -/
theorem trinomialPricePath_def (S₀ r σ T c : ℝ) (hT : 0 < T) (n : ℕ) (w : ℕ → Fin 3) :
    trinomialPricePath S₀ r σ T c hT n w =
      ⟨fun t ↦ Real.exp (trinomialLogPricePath S₀ r σ T c hT n w t),
        Real.continuous_exp.comp (trinomialLogPricePath S₀ r σ T c hT n w).continuous⟩ := by rfl

/-- Pointwise evaluation of `trinomialPricePath`. -/
@[simp, grind =] theorem trinomialPricePath_apply (S₀ r σ T c : ℝ) (hT : 0 < T) (n : ℕ)
    (w : ℕ → Fin 3) (t : Set.Icc (0 : ℝ) T) :
    trinomialPricePath S₀ r σ T c hT n w t =
      Real.exp (trinomialLogPricePath S₀ r σ T c hT n w t) := by rfl

/-- Strict positivity of `trinomialPricePath`. -/
theorem trinomialPricePath_pos (S₀ r σ T c : ℝ) (hT : 0 < T) (n : ℕ) (w : ℕ → Fin 3)
    (t : Set.Icc (0 : ℝ) T) : 0 < trinomialPricePath S₀ r σ T c hT n w t := Real.exp_pos _

/-- Multiplicative representation `S^n(w)(t) = S₀ * exp (brokenLine n ... (t / T))`. -/
theorem trinomialPricePath_eq_mul_exp {S₀ : ℝ} (hS₀ : 0 < S₀) (r σ T c : ℝ) (hT : 0 < T)
    (n : ℕ) (w : ℕ → Fin 3) (t : Set.Icc (0 : ℝ) T) :
    trinomialPricePath S₀ r σ T c hT n w t =
      S₀ * Real.exp (ProbabilityTheory.brokenLine n
        (fun i ↦ trinomialLogIncrement r σ (T / (n : ℝ)) c i w) (horizonToUnit T hT t)) := by
  rw [trinomialPricePath_apply, trinomialLogPricePath_apply, Real.exp_add, Real.exp_log hS₀]

/-- At `t = 0`, `trinomialPricePath` evaluates to `S₀` (`0 < S₀`). -/
theorem trinomialPricePath_apply_zero {S₀ : ℝ} (hS₀ : 0 < S₀) (r σ T c : ℝ) (hT : 0 < T)
    (n : ℕ) (w : ℕ → Fin 3) :
    trinomialPricePath S₀ r σ T c hT n w ⟨0, Set.left_mem_Icc.mpr hT.le⟩ = S₀ := by
  rw [trinomialPricePath_apply, trinomialLogPricePath_apply_zero, Real.exp_log hS₀]

/-- At `t = T`, `trinomialPricePath` evaluates to `trinomialDiscretePrice` (`0 < S₀`). -/
theorem trinomialPricePath_apply_self {S₀ : ℝ} (hS₀ : 0 < S₀) (r σ T c : ℝ) (hT : 0 < T)
    (n : ℕ) (w : ℕ → Fin 3) :
    trinomialPricePath S₀ r σ T c hT n w ⟨T, Set.right_mem_Icc.mpr hT.le⟩ =
      trinomialDiscretePrice S₀ r σ (T / (n : ℝ)) c n w := by
  rw [trinomialPricePath_eq_mul_exp hS₀, horizonToUnit_self,
    ProbabilityTheory.brokenLine_apply_one, trinomialDiscretePrice_def, Real.exp_sum]

/-- Grid-node agreement for `trinomialPricePath`. -/
theorem trinomialPricePath_node {S₀ : ℝ} (hS₀ : 0 < S₀) (r σ T c : ℝ) (hT : 0 < T)
    {n k : ℕ} (hn : 1 ≤ n) (w : ℕ → Fin 3) (hk : (k : ℝ) * T / n ∈ Set.Icc (0 : ℝ) T) :
    trinomialPricePath S₀ r σ T c hT n w ⟨(k : ℝ) * T / n, hk⟩ =
      trinomialDiscretePrice S₀ r σ (T / (n : ℝ)) c k w := by
  rw [trinomialPricePath_apply, trinomialLogPricePath_node S₀ r σ T c hT hn w hk, Real.exp_add,
    Real.exp_log hS₀, trinomialDiscretePrice_def, Real.exp_sum]

/-- Borel measurability of `trinomialPricePath`. -/
@[fun_prop] theorem measurable_trinomialPricePath (S₀ r σ T c : ℝ) (hT : 0 < T) (n : ℕ) :
    Measurable (trinomialPricePath S₀ r σ T c hT n) := by
  rw [ContinuousMap.measurable_iff_eval_of_dense dense_univ]
  intro t _; exact Real.continuous_exp.measurable.comp
    ((continuous_eval_const t).measurable.comp (measurable_trinomialLogPricePath S₀ r σ T c hT n))

/-- Continuous piecewise-linear stock price path on `C(Set.Icc (0 : ℝ) T, ℝ)`. -/
noncomputable def trinomialLinearPricePath (S₀ r σ T c : ℝ) (hT : 0 < T) (n : ℕ)
    (w : ℕ → Fin 3) : C(Set.Icc (0 : ℝ) T, ℝ) :=
  ContinuousMap.const (Set.Icc (0 : ℝ) T) S₀ +
    (ProbabilityTheory.brokenLine n (fun j ↦
      trinomialDiscretePrice S₀ r σ (T / (n : ℝ)) c (j + 1) w -
        trinomialDiscretePrice S₀ r σ (T / (n : ℝ)) c j w)).comp
      (horizonToUnit T hT : C(Set.Icc (0 : ℝ) T, unitInterval))

/-- Definitional formula for `trinomialLinearPricePath`. -/
theorem trinomialLinearPricePath_def (S₀ r σ T c : ℝ) (hT : 0 < T) (n : ℕ) (w : ℕ → Fin 3) :
    trinomialLinearPricePath S₀ r σ T c hT n w =
      ContinuousMap.const (Set.Icc (0 : ℝ) T) S₀ +
        (ProbabilityTheory.brokenLine n (fun j ↦
          trinomialDiscretePrice S₀ r σ (T / (n : ℝ)) c (j + 1) w -
            trinomialDiscretePrice S₀ r σ (T / (n : ℝ)) c j w)).comp
          (horizonToUnit T hT : C(Set.Icc (0 : ℝ) T, unitInterval)) := by rfl

/-- Pointwise evaluation of `trinomialLinearPricePath`. -/
@[simp, grind =] theorem trinomialLinearPricePath_apply (S₀ r σ T c : ℝ) (hT : 0 < T) (n : ℕ)
    (w : ℕ → Fin 3) (t : Set.Icc (0 : ℝ) T) :
    trinomialLinearPricePath S₀ r σ T c hT n w t =
      S₀ + ProbabilityTheory.brokenLine n (fun j ↦
        trinomialDiscretePrice S₀ r σ (T / (n : ℝ)) c (j + 1) w -
          trinomialDiscretePrice S₀ r σ (T / (n : ℝ)) c j w) (horizonToUnit T hT t) := by
  simp only [trinomialLinearPricePath_def, ContinuousMap.add_apply, ContinuousMap.const_apply,
    ContinuousMap.comp_apply]; rfl

/-- At `n = 0`, `trinomialLinearPricePath` is the constant path `S₀`. -/
@[simp] theorem trinomialLinearPricePath_zero_steps (S₀ r σ T c : ℝ) (hT : 0 < T) (w : ℕ → Fin 3) :
    trinomialLinearPricePath S₀ r σ T c hT 0 w =
      ContinuousMap.const (Set.Icc (0 : ℝ) T) S₀ := by ext t; simp

/-- At `t = 0`, `trinomialLinearPricePath` evaluates to `S₀`. -/
theorem trinomialLinearPricePath_apply_zero (S₀ r σ T c : ℝ) (hT : 0 < T) (n : ℕ)
    (w : ℕ → Fin 3) :
    trinomialLinearPricePath S₀ r σ T c hT n w ⟨0, Set.left_mem_Icc.mpr hT.le⟩ = S₀ := by simp

/-- At `t = T`, `trinomialLinearPricePath` evaluates to `trinomialDiscretePrice`. -/
theorem trinomialLinearPricePath_apply_self (S₀ r σ T c : ℝ) (hT : 0 < T) (n : ℕ)
    (w : ℕ → Fin 3) :
    trinomialLinearPricePath S₀ r σ T c hT n w ⟨T, Set.right_mem_Icc.mpr hT.le⟩ =
      trinomialDiscretePrice S₀ r σ (T / (n : ℝ)) c n w := by
  rw [trinomialLinearPricePath_apply, horizonToUnit_self, ProbabilityTheory.brokenLine_apply_one,
    Finset.sum_range_sub (fun j ↦ trinomialDiscretePrice S₀ r σ (T / (n : ℝ)) c j w),
    trinomialDiscretePrice_zero, add_sub_cancel]

/-- Grid-node agreement for `trinomialLinearPricePath`. -/
theorem trinomialLinearPricePath_node (S₀ r σ T c : ℝ) (hT : 0 < T) {n k : ℕ} (hn : 1 ≤ n)
    (w : ℕ → Fin 3) (hk : (k : ℝ) * T / n ∈ Set.Icc (0 : ℝ) T) :
    trinomialLinearPricePath S₀ r σ T c hT n w ⟨(k : ℝ) * T / n, hk⟩ =
      trinomialDiscretePrice S₀ r σ (T / (n : ℝ)) c k w := by
  rw [trinomialLinearPricePath_apply, horizonToUnit_grid T hT hk (grid_mem_unitInterval hT hn hk),
    ProbabilityTheory.brokenLine_node hn _ (grid_mem_unitInterval hT hn hk),
    Finset.sum_range_sub (fun j ↦ trinomialDiscretePrice S₀ r σ (T / (n : ℝ)) c j w),
    trinomialDiscretePrice_zero, add_sub_cancel]

/-- Convex-combination interpolation formula for `trinomialLinearPricePath` on
`[k T / n, (k + 1) T / n]`. -/
theorem trinomialLinearPricePath_eq_convex_on_subinterval (S₀ r σ T c : ℝ) (hT : 0 < T)
    {n k : ℕ} (hk : k < n) (w : ℕ → Fin 3) {t : Set.Icc (0 : ℝ) T}
    (ht₁ : (k : ℝ) * T / n ≤ (t : ℝ)) (ht₂ : (t : ℝ) ≤ ((k : ℝ) + 1) * T / n) :
    trinomialLinearPricePath S₀ r σ T c hT n w t =
      (1 - ((n : ℝ) * ((t : ℝ) / T) - k)) *
          trinomialDiscretePrice S₀ r σ (T / (n : ℝ)) c k w +
        ((n : ℝ) * ((t : ℝ) / T) - k) *
          trinomialDiscretePrice S₀ r σ (T / (n : ℝ)) c (k + 1) w := by
  have hu₁ : (k : ℝ) / n ≤ (horizonToUnit T hT t : ℝ) := by
    rw [horizonToUnit_apply, le_div_iff₀ hT]
    linarith [show (k : ℝ) / n * T = (k : ℝ) * T / n by ring]
  have hu₂ : (horizonToUnit T hT t : ℝ) ≤ ((k : ℝ) + 1) / n := by
    rw [horizonToUnit_apply, div_le_iff₀ hT]
    linarith [show ((k : ℝ) + 1) * T / n = ((k : ℝ) + 1) / n * T by ring]
  rw [trinomialLinearPricePath_apply,
    ProbabilityTheory.brokenLine_eq_convex_on_subinterval hk _ hu₁ hu₂,
    horizonToUnit_apply, smul_eq_mul, smul_eq_mul,
    Finset.sum_range_sub (fun j ↦ trinomialDiscretePrice S₀ r σ (T / (n : ℝ)) c j w),
    Finset.sum_range_sub (fun j ↦ trinomialDiscretePrice S₀ r σ (T / (n : ℝ)) c j w),
    trinomialDiscretePrice_zero]; ring

/-- Borel measurability of `trinomialLinearPricePath`. -/
@[fun_prop] theorem measurable_trinomialLinearPricePath (S₀ r σ T c : ℝ) (hT : 0 < T) (n : ℕ) :
    Measurable (trinomialLinearPricePath S₀ r σ T c hT n) := by
  rw [ContinuousMap.measurable_iff_eval_of_dense dense_univ]
  intro t _; simp only [trinomialLinearPricePath_apply, ProbabilityTheory.brokenLine_apply,
    smul_eq_mul, trinomialDiscretePrice_def]; fun_prop

/-- Target Brownian log-price path `t ↦ Real.log S₀ + (r - σ ^ 2 / 2) * t + σ * B_t`. -/
noncomputable def brownianLogPricePath {Ω' : Type*} (S₀ r σ T : ℝ) (B : ℝ≥0 → Ω' → ℝ)
    (hcont : ∀ ω', Continuous (fun t ↦ B t ω')) (ω' : Ω') : C(Set.Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t ↦ Real.log S₀ + (r - σ ^ 2 / 2) * (t : ℝ) + σ * B (NNReal.mk t.1 t.2.1) ω',
    ((continuous_const.mul continuous_subtype_val).const_add (Real.log S₀)).add
      (continuous_const.mul ((hcont ω').comp
        (Continuous.subtype_mk continuous_subtype_val fun t ↦ t.2.1)))⟩

/-- Definitional formula for `brownianLogPricePath`. -/
theorem brownianLogPricePath_def {Ω' : Type*} (S₀ r σ T : ℝ) (B : ℝ≥0 → Ω' → ℝ)
    (hcont : ∀ ω', Continuous (fun t ↦ B t ω')) (ω' : Ω') :
    brownianLogPricePath S₀ r σ T B hcont ω' =
      ⟨fun t ↦ Real.log S₀ + (r - σ ^ 2 / 2) * (t : ℝ) + σ * B (NNReal.mk t.1 t.2.1) ω',
        ((continuous_const.mul continuous_subtype_val).const_add (Real.log S₀)).add
          (continuous_const.mul ((hcont ω').comp
            (Continuous.subtype_mk continuous_subtype_val fun t ↦ t.2.1)))⟩ := by rfl

/-- Pointwise evaluation of `brownianLogPricePath`. -/
@[simp, grind =] theorem brownianLogPricePath_apply {Ω' : Type*} (S₀ r σ T : ℝ)
    (B : ℝ≥0 → Ω' → ℝ) (hcont : ∀ ω', Continuous (fun t ↦ B t ω')) (ω' : Ω')
    (t : Set.Icc (0 : ℝ) T) :
    brownianLogPricePath S₀ r σ T B hcont ω' t =
      Real.log S₀ + (r - σ ^ 2 / 2) * (t : ℝ) + σ * B (NNReal.mk t.1 t.2.1) ω' := by rfl

/-- Almost-everywhere measurability of `brownianLogPricePath` when `B` is pre-Brownian. -/
theorem aemeasurable_brownianLogPricePath {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    (S₀ r σ T : ℝ) {B : ℝ≥0 → Ω' → ℝ} (hB : ProbabilityTheory.IsPreBrownianReal B P')
    (hcont : ∀ ω', Continuous (fun t ↦ B t ω')) :
    AEMeasurable (brownianLogPricePath S₀ r σ T B hcont) P' := by
  rw [ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ]
  intro t _; simp only [brownianLogPricePath_apply]
  exact ((hB.aemeasurable (NNReal.mk t.1 t.2.1)).const_mul σ).const_add _

/-- Target geometric Brownian motion path `t ↦ geometricBrownianMotion S₀ r σ B t`
(`Nohrouzianetal.tex:460-463`). -/
noncomputable def gbmHorizonPath {Ω' : Type*} (S₀ r σ T : ℝ) (B : ℝ≥0 → Ω' → ℝ)
    (hcont : ∀ ω', Continuous (fun t ↦ B t ω')) (ω' : Ω') : C(Set.Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t ↦ TauCeti.Probability.geometricBrownianMotion S₀ r σ B (NNReal.mk t.1 t.2.1) ω', by
    simp_rw [TauCeti.Probability.geometricBrownianMotion_def]
    exact continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_subtype_val).add
        (continuous_const.mul ((hcont ω').comp
          (Continuous.subtype_mk continuous_subtype_val _)))))⟩

/-- Definitional formula for `gbmHorizonPath`. -/
theorem gbmHorizonPath_def {Ω' : Type*} (S₀ r σ T : ℝ) (B : ℝ≥0 → Ω' → ℝ)
    (hcont : ∀ ω', Continuous (fun t ↦ B t ω')) (ω' : Ω') :
    gbmHorizonPath S₀ r σ T B hcont ω' =
      ⟨fun t ↦ TauCeti.Probability.geometricBrownianMotion S₀ r σ B (NNReal.mk t.1 t.2.1) ω', by
        simp_rw [TauCeti.Probability.geometricBrownianMotion_def]
        exact continuous_const.mul (Real.continuous_exp.comp
          ((continuous_const.mul continuous_subtype_val).add
            (continuous_const.mul ((hcont ω').comp
              (Continuous.subtype_mk continuous_subtype_val _)))))⟩ := by rfl

/-- Pointwise evaluation of `gbmHorizonPath`. -/
@[simp, grind =] theorem gbmHorizonPath_apply {Ω' : Type*} (S₀ r σ T : ℝ) (B : ℝ≥0 → Ω' → ℝ)
    (hcont : ∀ ω', Continuous (fun t ↦ B t ω')) (ω' : Ω') (t : Set.Icc (0 : ℝ) T) :
    gbmHorizonPath S₀ r σ T B hcont ω' t =
      TauCeti.Probability.geometricBrownianMotion S₀ r σ B (NNReal.mk t.1 t.2.1) ω' := by rfl

/-- Exponential relation `gbmHorizonPath = Real.exp ∘ brownianLogPricePath` (`0 < S₀`). -/
theorem gbmHorizonPath_eq_exp_brownianLogPricePath {Ω' : Type*} {S₀ : ℝ} (hS₀ : 0 < S₀)
    (r σ T : ℝ) (B : ℝ≥0 → Ω' → ℝ) (hcont : ∀ ω', Continuous (fun t ↦ B t ω')) (ω' : Ω')
    (t : Set.Icc (0 : ℝ) T) :
    gbmHorizonPath S₀ r σ T B hcont ω' t =
      Real.exp (brownianLogPricePath S₀ r σ T B hcont ω' t) := by
  rw [gbmHorizonPath_apply, TauCeti.Probability.geometricBrownianMotion_def,
    brownianLogPricePath_apply, add_assoc, Real.exp_add (Real.log S₀), Real.exp_log hS₀]
  rfl

/-- Almost-everywhere measurability of `gbmHorizonPath` when `B` is pre-Brownian. -/
theorem aemeasurable_gbmHorizonPath {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    (S₀ r σ T : ℝ) {B : ℝ≥0 → Ω' → ℝ} (hB : ProbabilityTheory.IsPreBrownianReal B P')
    (hcont : ∀ ω', Continuous (fun t ↦ B t ω')) :
    AEMeasurable (gbmHorizonPath S₀ r σ T B hcont) P' := by
  rw [ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ]
  intro t _; simp only [gbmHorizonPath_apply]
  simp_rw [TauCeti.Probability.geometricBrownianMotion_def]
  exact ((hB.aemeasurable (NNReal.mk t.1 t.2.1)).const_mul σ |>.const_add _).exp.const_mul S₀

/-- Induced `ProbabilityMeasure` on `C(Set.Icc (0 : ℝ) T, ℝ)` of `trinomialLogPricePath`
(`Nohrouzianetal.tex:453-457`). -/
noncomputable def trinomialLogPriceMeasure (S₀ r σ T c : ℝ) (hT : 0 < T) (hc : 1 ≤ c)
    (n : ℕ) : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ) :=
  processDistribution (P_inf c hc) (measurable_trinomialLogPricePath S₀ r σ T c hT n).aemeasurable

/-- Definitional formula for `trinomialLogPriceMeasure`. -/
theorem trinomialLogPriceMeasure_def (S₀ r σ T c : ℝ) (hT : 0 < T) (hc : 1 ≤ c) (n : ℕ) :
    trinomialLogPriceMeasure S₀ r σ T c hT hc n =
      processDistribution (P_inf c hc)
        (measurable_trinomialLogPricePath S₀ r σ T c hT n).aemeasurable := by rfl

/-- Underlying Borel measure of `trinomialLogPriceMeasure`. -/
@[simp] theorem coe_trinomialLogPriceMeasure (S₀ r σ T c : ℝ) (hT : 0 < T) (hc : 1 ≤ c) (n : ℕ) :
    ((trinomialLogPriceMeasure S₀ r σ T c hT hc n : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ)) :
        Measure C(Set.Icc (0 : ℝ) T, ℝ)) =
      (P_inf c hc).map (trinomialLogPricePath S₀ r σ T c hT n) := by
  rw [trinomialLogPriceMeasure_def, coe_processDistribution]

/-- Pushforward equivalence between `trinomialLogPriceMeasure` and the finite `3 ^ n`-word measure
`trinomialMeasure n c` under `trinomialFiniteLogPricePath`. -/
theorem map_trinomialFiniteLogPricePath_eq (S₀ r σ T : ℝ) {c : ℝ} (hT : 0 < T) (hc : 1 ≤ c)
    (n : ℕ) :
    (trinomialMeasure n c).map (trinomialFiniteLogPricePath S₀ r σ T c hT) =
      (trinomialLogPriceMeasure S₀ r σ T c hT hc n : Measure C(Set.Icc (0 : ℝ) T, ℝ)) := by
  rw [← map_prefix_P_inf hc n,
    Measure.map_map (Measurable.of_discrete) (by fun_prop), coe_trinomialLogPriceMeasure]
  exact congrArg (Measure.map · (P_inf c hc))
    (funext fun w ↦ (trinomialLogPricePath_eq_finite S₀ r σ T c hT n w).symm)

/-- Exact singleton atom formula for `trinomialLogPriceMeasure` (`Nohrouzianetal.tex:455-457`):
for `0 < σ`, `0 < T`, and `1 ≤ c`, the mass of each path atom `{f_w}` equals
`ENNReal.ofReal (wordProb (trinomialUpProb c) (trinomialMidProb c) (trinomialDownProb c) w)`. -/
theorem trinomialLogPriceMeasure_singleton (S₀ r : ℝ) {σ T c : ℝ}
    (hσ : 0 < σ) (hT : 0 < T) (hc : 1 ≤ c) {n : ℕ} (w : Fin n → Fin 3) :
    ((trinomialLogPriceMeasure S₀ r σ T c hT hc n :
        ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ)) :
        Measure C(Set.Icc (0 : ℝ) T, ℝ))
        {trinomialFiniteLogPricePath S₀ r σ T c hT w} =
      ENNReal.ofReal
        (wordProb (trinomialUpProb c) (trinomialMidProb c) (trinomialDownProb c) w) := by
  rw [← map_trinomialFiniteLogPricePath_eq S₀ r σ T hT hc n,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  have hpre : trinomialFiniteLogPricePath S₀ r σ T c hT ⁻¹'
      {trinomialFiniteLogPricePath S₀ r σ T c hT w} = {w} := by
    ext w'
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact (injective_trinomialFiniteLogPricePath S₀ r hσ hT (zero_lt_one.trans_le hc) n).eq_iff
  rw [hpre, trinomialMeasure_def, trinomialPathMeasure_def,
    ProbabilityTheory.finiteWeightMeasure_singleton]

/-- Induced `ProbabilityMeasure` on `C(Set.Icc (0 : ℝ) T, ℝ)` of `trinomialPricePath`. -/
noncomputable def trinomialPriceMeasure (S₀ r σ T c : ℝ) (hT : 0 < T) (hc : 1 ≤ c)
    (n : ℕ) : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ) :=
  processDistribution (P_inf c hc) (measurable_trinomialPricePath S₀ r σ T c hT n).aemeasurable

/-- Definitional formula for `trinomialPriceMeasure`. -/
theorem trinomialPriceMeasure_def (S₀ r σ T c : ℝ) (hT : 0 < T) (hc : 1 ≤ c) (n : ℕ) :
    trinomialPriceMeasure S₀ r σ T c hT hc n =
      processDistribution (P_inf c hc)
        (measurable_trinomialPricePath S₀ r σ T c hT n).aemeasurable := by rfl

/-- Underlying Borel measure of `trinomialPriceMeasure`. -/
@[simp] theorem coe_trinomialPriceMeasure (S₀ r σ T c : ℝ) (hT : 0 < T) (hc : 1 ≤ c) (n : ℕ) :
    ((trinomialPriceMeasure S₀ r σ T c hT hc n : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ)) :
        Measure C(Set.Icc (0 : ℝ) T, ℝ)) =
      (P_inf c hc).map (trinomialPricePath S₀ r σ T c hT n) := by
  rw [trinomialPriceMeasure_def, coe_processDistribution]

/-- Induced `ProbabilityMeasure` on `C(Set.Icc (0 : ℝ) T, ℝ)` of `trinomialLinearPricePath`. -/
noncomputable def trinomialLinearPriceMeasure (S₀ r σ T c : ℝ) (hT : 0 < T) (hc : 1 ≤ c)
    (n : ℕ) : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ) :=
  processDistribution (P_inf c hc)
    (measurable_trinomialLinearPricePath S₀ r σ T c hT n).aemeasurable

/-- Definitional formula for `trinomialLinearPriceMeasure`. -/
theorem trinomialLinearPriceMeasure_def (S₀ r σ T c : ℝ) (hT : 0 < T) (hc : 1 ≤ c) (n : ℕ) :
    trinomialLinearPriceMeasure S₀ r σ T c hT hc n =
      processDistribution (P_inf c hc)
        (measurable_trinomialLinearPricePath S₀ r σ T c hT n).aemeasurable := by rfl

/-- Underlying Borel measure of `trinomialLinearPriceMeasure`. -/
@[simp] theorem coe_trinomialLinearPriceMeasure (S₀ r σ T c : ℝ) (hT : 0 < T) (hc : 1 ≤ c)
    (n : ℕ) :
    ((trinomialLinearPriceMeasure S₀ r σ T c hT hc n :
        ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ)) :
        Measure C(Set.Icc (0 : ℝ) T, ℝ)) =
      (P_inf c hc).map (trinomialLinearPricePath S₀ r σ T c hT n) := by
  rw [trinomialLinearPriceMeasure_def, coe_processDistribution]

/-- Black's forward-rate trinomial logarithmic increment (`r = 0`, `Nohrouzianetal.tex:792-799`). -/
noncomputable def blackTrinomialLogIncrement (σ h c : ℝ) (i : ℕ) (w : ℕ → Fin 3) : ℝ :=
  trinomialLogIncrement 0 σ h c i w

/-- Definitional formula for `blackTrinomialLogIncrement`. -/
theorem blackTrinomialLogIncrement_def (σ h c : ℝ) (i : ℕ) (w : ℕ → Fin 3) :
    blackTrinomialLogIncrement σ h c i w = trinomialLogIncrement 0 σ h c i w := by rfl

/-- Black's forward-rate continuous log-price path (`r = 0`). -/
noncomputable def blackTrinomialLogPricePath (F₀ σ T c : ℝ) (hT : 0 < T) (n : ℕ)
    (w : ℕ → Fin 3) : C(Set.Icc (0 : ℝ) T, ℝ) :=
  trinomialLogPricePath F₀ 0 σ T c hT n w

/-- Definitional formula for `blackTrinomialLogPricePath`. -/
theorem blackTrinomialLogPricePath_def (F₀ σ T c : ℝ) (hT : 0 < T) (n : ℕ) (w : ℕ → Fin 3) :
    blackTrinomialLogPricePath F₀ σ T c hT n w = trinomialLogPricePath F₀ 0 σ T c hT n w := by rfl

/-- Black's forward-rate continuous log-linear price path (`r = 0`). -/
noncomputable def blackTrinomialPricePath (F₀ σ T c : ℝ) (hT : 0 < T) (n : ℕ)
    (w : ℕ → Fin 3) : C(Set.Icc (0 : ℝ) T, ℝ) :=
  trinomialPricePath F₀ 0 σ T c hT n w

/-- Definitional formula for `blackTrinomialPricePath`. -/
theorem blackTrinomialPricePath_def (F₀ σ T c : ℝ) (hT : 0 < T) (n : ℕ) (w : ℕ → Fin 3) :
    blackTrinomialPricePath F₀ σ T c hT n w = trinomialPricePath F₀ 0 σ T c hT n w := by rfl

/-- Black's forward-rate continuous piecewise-linear price path (`r = 0`). -/
noncomputable def blackTrinomialLinearPricePath (F₀ σ T c : ℝ) (hT : 0 < T) (n : ℕ)
    (w : ℕ → Fin 3) : C(Set.Icc (0 : ℝ) T, ℝ) :=
  trinomialLinearPricePath F₀ 0 σ T c hT n w

/-- Definitional formula for `blackTrinomialLinearPricePath`. -/
theorem blackTrinomialLinearPricePath_def (F₀ σ T c : ℝ) (hT : 0 < T) (n : ℕ) (w : ℕ → Fin 3) :
    blackTrinomialLinearPricePath F₀ σ T c hT n w =
      trinomialLinearPricePath F₀ 0 σ T c hT n w := by rfl

/-- Target forward geometric Brownian motion path (`r = 0`). -/
noncomputable def forwardGbmHorizonPath {Ω' : Type*} (F₀ σ T : ℝ) (B : ℝ≥0 → Ω' → ℝ)
    (hcont : ∀ ω', Continuous (fun t ↦ B t ω')) (ω' : Ω') : C(Set.Icc (0 : ℝ) T, ℝ) :=
  gbmHorizonPath F₀ 0 σ T B hcont ω'

/-- Definitional formula for `forwardGbmHorizonPath`. -/
theorem forwardGbmHorizonPath_def {Ω' : Type*} (F₀ σ T : ℝ) (B : ℝ≥0 → Ω' → ℝ)
    (hcont : ∀ ω', Continuous (fun t ↦ B t ω')) (ω' : Ω') :
    forwardGbmHorizonPath F₀ σ T B hcont ω' = gbmHorizonPath F₀ 0 σ T B hcont ω' := by rfl

end PathSpaceEmbeddings

end Papers.arxiv_2204_10692
