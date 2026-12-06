module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, "The sharp refined
   Bohr-Rogosinski inequalities for certain classes of harmonic mappings", arXiv:2212.05710,
   https://arxiv.org/abs/2212.05710. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05710.ClassWAlpha
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Theorem 2.3: Sharp Refined Bohr–Rogosinski Inequality
# for $\mathcal{W}^0_{\mathcal{H}}(\alpha)$

This module formalizes the boundary-distance lower bound
$d(f(0), \partial f(\mathbb{D})) \ge d_\alpha$, unique Bohr–Rogosinski radius
$R^{m, N, t}_{3, \mu, \lambda}(\alpha) \in (0, 1)$, and Theorem 2.3 of
Molla Basir Ahamed,
*The sharp refined Bohr-Rogosinski inequalities for certain classes of harmonic mappings*
(`arXiv:2212.05710`).
-/

public section

namespace Papers.arxiv_2212_05710

open Complex Filter Metric Set Topology
open scoped BigOperators Nat

section Theorem23

/-- Upper-bound radial majorant
$U_\alpha(r) = r + \sum_{k=0}^\infty \frac{2 r^{k+2}}{\alpha(k+2)^2 + (1-\alpha)(k+2)}$
for $\mathcal{W}^0_{\mathcal{H}}(\alpha)$. -/
@[expose] noncomputable def upperBoundWAlpha (α r : ℝ) : ℝ :=
  r + ∑' k : ℕ, 2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) * r ^ (k + 2)

/-- Definitional expansion of `upperBoundWAlpha`. -/
theorem upperBoundWAlpha_def (α r : ℝ) :
    upperBoundWAlpha α r =
      r + ∑' k : ℕ, 2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) * r ^ (k + 2) :=
  rfl

/-- Lower boundary-distance constant
$$d_\alpha = 1 + \sum_{j=0}^\infty \left(\frac{2(-1)^{2j+1}}{\alpha(2j+2)^2 + (1-\alpha)(2j+2)} +
  \frac{2(-1)^{2j+2}}{\alpha(2j+3)^2 + (1-\alpha)(2j+3)}\right)$$
for $\mathcal{W}^0_{\mathcal{H}}(\alpha)$ ($0 \le \alpha < 1$). Pairing consecutive terms makes the
series unconditionally summable for all $\alpha \ge 0$, including $\alpha = 0$ where
$d_0 = 2 - 2 \log 2$. -/
@[expose] noncomputable def lowerDistWAlpha (α : ℝ) : ℝ :=
  1 + ∑' j : ℕ,
    (2 * (-1 : ℝ) ^ (2 * j + 1) /
        (α * ((2 * j : ℝ) + 2) ^ 2 + (1 - α) * ((2 * j : ℝ) + 2)) +
      2 * (-1 : ℝ) ^ (2 * j + 2) /
        (α * ((2 * j + 1 : ℝ) + 2) ^ 2 + (1 - α) * ((2 * j + 1 : ℝ) + 2)))

/-- Determining function $\Phi^{N, m, \alpha}_{3, \mu, \lambda, t}(r)$ in Theorem 2.3,
separating the $n = 1$ summand $(|a_1| + |b_1|)^2 = 1$ from $n \ge 2$. -/
@[expose] noncomputable def phiWAlpha (N m : ℕ) (α μ lam : ℝ) (t : ℕ) (r : ℝ) : ℝ :=
  (upperBoundWAlpha α r) ^ m
    + (∑' k : ℕ, 2 / (α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ))) * r ^ (k + N))
    + (if t = 0 then 0
       else μ * (r ^ N / (1 - r)) *
         (1 + 4 * ∑ n ∈ Finset.Icc 2 t, 1 / (α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ)) ^ 2))
    + 4 * lam * (1 + r / (1 - r)) *
        (∑' k : ℕ, r ^ (2 * (k + (t + 1))) /
          (α * ((k : ℝ) + ((t : ℝ) + 1)) ^ 2 + (1 - α) * ((k : ℝ) + ((t : ℝ) + 1))) ^ 2)
    - lowerDistWAlpha α

/-- Definitional expansion of `phiWAlpha`. -/
theorem phiWAlpha_def (N m : ℕ) (α μ lam : ℝ) (t : ℕ) (r : ℝ) :
    phiWAlpha N m α μ lam t r =
      (upperBoundWAlpha α r) ^ m
        + (∑' k : ℕ,
            2 / (α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ))) * r ^ (k + N))
        + (if t = 0 then 0
           else μ * (r ^ N / (1 - r)) *
             (1 + 4 * ∑ n ∈ Finset.Icc 2 t, 1 / (α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ)) ^ 2))
        + 4 * lam * (1 + r / (1 - r)) *
            (∑' k : ℕ, r ^ (2 * (k + (t + 1))) /
              (α * ((k : ℝ) + ((t : ℝ) + 1)) ^ 2 + (1 - α) * ((k : ℝ) + ((t : ℝ) + 1))) ^ 2)
        - lowerDistWAlpha α :=
  rfl

/-- The unique root $R^{m, N, t}_{3, \mu, \lambda}(\alpha) \in (0, 1)$ of
$\Phi^{N, m, \alpha}_{3, \mu, \lambda, t}(r) = 0$. -/
noncomputable def bohrRadiusWAlpha (N m : ℕ) (α μ lam : ℝ) (t : ℕ) : ℝ :=
  Classical.epsilon fun r : ℝ ↦ r ∈ Ioo (0 : ℝ) 1 ∧ phiWAlpha N m α μ lam t r = 0

private lemma summable_inv_nat_add_two_sq :
    Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 2) ^ 2) := by
  have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) :=
    (hasSum_realDilog (x := 1) (by norm_num)).summable
  have h2 := h1.comp_injective (add_left_injective 1)
  refine h2.congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  push_cast
  ring

private lemma tsum_even_add_odd_real {f : ℕ → ℝ} (hf : Summable f) :
    (∑' j : ℕ, f (2 * j)) + (∑' j : ℕ, f (2 * j + 1)) = ∑' k : ℕ, f k := by
  have hev : Summable (fun j : ℕ ↦ f (2 * j)) :=
    hf.comp_injective (mul_right_injective₀ two_ne_zero)
  have hodd : Summable (fun j : ℕ ↦ f (2 * j + 1)) :=
    hf.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ two_ne_zero))
  have hpart : ∀ n : ℕ,
      ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1)) =
        ∑ k ∈ Finset.range (2 * n), f k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  have ht1 : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1)))
      atTop (𝓝 ((∑' j : ℕ, f (2 * j)) + (∑' j : ℕ, f (2 * j + 1)))) := by
    rw [← hev.tsum_add hodd]
    exact (hev.add hodd).hasSum.tendsto_sum_nat
  have ht2 : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (2 * n), f k)
      atTop (𝓝 (∑' k : ℕ, f k)) :=
    hf.hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  simp_rw [hpart] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-- Positivity of the shifted denominator `α * (k + 2)^2 + (1 - α) * (k + 2)` for `0 ≤ α`. -/
lemma wAlpha_shift_denom_pos {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    0 < α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2) := by
  have hid : α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2) =
      ((k : ℝ) + 2) * (α * ((k : ℝ) + 1) + 1) := by ring
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hfac : (1 : ℝ) ≤ α * ((k : ℝ) + 1) + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  rw [hid]
  nlinarith

/-- Lower bound `k + 2 ≤ α * (k + 2)^2 + (1 - α) * (k + 2)` for `0 ≤ α`. -/
lemma add_two_le_wAlpha_shift_denom {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    (k : ℝ) + 2 ≤ α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2) := by
  have hid : α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2) =
      ((k : ℝ) + 2) * (α * ((k : ℝ) + 1) + 1) := by ring
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hfac : (1 : ℝ) ≤ α * ((k : ℝ) + 1) + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  rw [hid]
  nlinarith

/-- Positivity and lower bound `k + N ≤ α * (k + N)^2 + (1 - α) * (k + N)` for `0 ≤ α`
and `1 ≤ N`. -/
lemma add_le_wAlpha_general_denom {α : ℝ} (hα : 0 ≤ α) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    (k : ℝ) + (N : ℝ) ≤ α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ)) := by
  have hid : α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ)) =
      ((k : ℝ) + (N : ℝ)) * (α * ((k : ℝ) + (N : ℝ) - 1) + 1) := by ring
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hkN : (1 : ℝ) ≤ (k : ℝ) + (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hfac : (1 : ℝ) ≤ α * ((k : ℝ) + (N : ℝ) - 1) + 1 := by nlinarith
  rw [hid]
  nlinarith

/-- Summability of `k ↦ 1 / (α * (k + N)^2 + (1 - α) * (k + N)) ^ 2` for `0 ≤ α` and `1 ≤ N`. -/
lemma summable_inv_wAlpha_denom_sq {α : ℝ} (hα : 0 ≤ α) {N : ℕ} (hN : 1 ≤ N) :
    Summable (fun k : ℕ ↦
      1 / (α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ))) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (summable_inv_nat_add_two_sq.mul_left 4)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hden_ge : (k : ℝ) + 1 ≤ α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ)) := by
    have h1 := add_le_wAlpha_general_denom hα hN k
    linarith
  have hsq : ((k : ℝ) + 2) ^ 2 ≤
      4 * (α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ))) ^ 2 := by
    nlinarith
  calc 1 / (α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ))) ^ 2
      ≤ 4 / ((k : ℝ) + 2) ^ 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by positivity)]
        linarith
    _ = 4 * (1 / ((k : ℝ) + 2) ^ 2) := by ring

/-- Summability of `k ↦ r ^ (2 * (k + N)) / (α * (k + N)^2 + (1 - α) * (k + N)) ^ 2` for
`0 ≤ α`, `0 ≤ r ≤ 1`, and `1 ≤ N`. -/
lemma summable_pow_sq_div_wAlpha_denom_sq {α : ℝ} (hα : 0 ≤ α) {N : ℕ} (hN : 1 ≤ N)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Summable (fun k : ℕ ↦
      r ^ (2 * (k + N)) /
        (α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ))) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (summable_inv_wAlpha_denom_sq hα hN)
  have hpow : r ^ (2 * (k + N)) ≤ 1 := pow_le_one₀ hr0 hr1
  exact div_le_div_of_nonneg_right hpow (sq_nonneg _)

/-- Each paired term in `lowerDistWAlpha α` is nonpositive and bounded in magnitude by
`4 / (j + 1) ^ 2` for all `0 ≤ α`. -/
lemma paired_alternating_wAlpha_bounds {α : ℝ} (hα : 0 ≤ α) (j : ℕ) :
    2 * (-1 : ℝ) ^ (2 * j + 1) /
        (α * ((2 * j : ℝ) + 2) ^ 2 + (1 - α) * ((2 * j : ℝ) + 2)) +
      2 * (-1 : ℝ) ^ (2 * j + 2) /
        (α * ((2 * j + 1 : ℝ) + 2) ^ 2 + (1 - α) * ((2 * j + 1 : ℝ) + 2)) ≤ 0 ∧
    ‖2 * (-1 : ℝ) ^ (2 * j + 1) /
        (α * ((2 * j : ℝ) + 2) ^ 2 + (1 - α) * ((2 * j : ℝ) + 2)) +
      2 * (-1 : ℝ) ^ (2 * j + 2) /
        (α * ((2 * j + 1 : ℝ) + 2) ^ 2 + (1 - α) * ((2 * j + 1 : ℝ) + 2))‖ ≤
      4 / ((j : ℝ) + 1) ^ 2 := by
  set d₀ : ℝ := α * ((2 * j : ℝ) + 2) ^ 2 + (1 - α) * ((2 * j : ℝ) + 2)
  set d₁ : ℝ := α * ((2 * j + 1 : ℝ) + 2) ^ 2 + (1 - α) * ((2 * j + 1 : ℝ) + 2)
  have hd₀_pos : 0 < d₀ := by simpa [d₀] using wAlpha_shift_denom_pos hα (2 * j)
  have hd₁_pos : 0 < d₁ := by simpa [d₁] using wAlpha_shift_denom_pos hα (2 * j + 1)
  have hsign1 : (-1 : ℝ) ^ (2 * j + 1) = -1 := by
    rw [pow_add, pow_mul]; norm_num
  have hsign2 : (-1 : ℝ) ^ (2 * j + 2) = 1 := by
    rw [pow_add, pow_mul]; norm_num
  have hdiff : d₁ - d₀ = 2 * α * ((2 * j : ℝ) + 2) + 1 := by
    dsimp only [d₀, d₁]; ring
  have hterm_eq : 2 * (-1 : ℝ) ^ (2 * j + 1) / d₀ + 2 * (-1 : ℝ) ^ (2 * j + 2) / d₁ =
      -(2 * (d₁ - d₀) / (d₀ * d₁)) := by
    rw [hsign1, hsign2]
    field_simp [hd₀_pos.ne', hd₁_pos.ne']
    ring
  have hdiff_pos : 0 < d₁ - d₀ := by
    rw [hdiff]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hfrac_pos : 0 < 2 * (d₁ - d₀) / (d₀ * d₁) :=
    div_pos (mul_pos (by norm_num) hdiff_pos) (mul_pos hd₀_pos hd₁_pos)
  refine ⟨hterm_eq ▸ (by linarith), ?_⟩
  rw [hterm_eq, Real.norm_eq_abs, abs_neg, abs_of_pos hfrac_pos]
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hd₀_ge : (2 * j : ℝ) + 2 ≤ d₀ := by
    simpa [d₀] using add_two_le_wAlpha_shift_denom hα (2 * j)
  have hd₁_fac : d₁ = ((2 * j : ℝ) + 3) * (α * ((2 * j : ℝ) + 2) + 1) := by
    dsimp only [d₁]; ring
  have hnum_le : 2 * (d₁ - d₀) ≤ 4 * (α * ((2 * j : ℝ) + 2) + 1) := by
    rw [hdiff]; nlinarith
  have hden_ge : 4 * ((j : ℝ) + 1) ^ 2 * (α * ((2 * j : ℝ) + 2) + 1) ≤ d₀ * d₁ := by
    rw [hd₁_fac]
    have hfac_pos : 0 < α * ((2 * j : ℝ) + 2) + 1 := by nlinarith
    have hprod_ge : 4 * ((j : ℝ) + 1) ^ 2 ≤ d₀ * ((2 * j : ℝ) + 3) := by nlinarith
    nlinarith
  have hfac_pos : 0 < α * ((2 * j : ℝ) + 2) + 1 := by nlinarith
  have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by linarith
  calc 2 * (d₁ - d₀) / (d₀ * d₁)
      ≤ (4 * (α * ((2 * j : ℝ) + 2) + 1)) /
          (4 * ((j : ℝ) + 1) ^ 2 * (α * ((2 * j : ℝ) + 2) + 1)) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    _ = 1 / ((j : ℝ) + 1) ^ 2 := by
        field_simp [hfac_pos.ne', hj1_pos.ne']
    _ ≤ 4 / ((j : ℝ) + 1) ^ 2 := by
        gcongr
        norm_num

/-- Summability of the paired alternating series in `lowerDistWAlpha α` for all `0 ≤ α`. -/
lemma summable_paired_alternating_wAlpha_denom {α : ℝ} (hα : 0 ≤ α) :
    Summable (fun j : ℕ ↦
      2 * (-1 : ℝ) ^ (2 * j + 1) /
          (α * ((2 * j : ℝ) + 2) ^ 2 + (1 - α) * ((2 * j : ℝ) + 2)) +
        2 * (-1 : ℝ) ^ (2 * j + 2) /
          (α * ((2 * j + 1 : ℝ) + 2) ^ 2 + (1 - α) * ((2 * j + 1 : ℝ) + 2))) := by
  have hbase : Summable (fun j : ℕ ↦ 16 * (1 / ((j : ℝ) + 2) ^ 2)) :=
    summable_inv_nat_add_two_sq.mul_left 16
  refine Summable.of_norm_bounded hbase fun j ↦ ?_
  have hb := (paired_alternating_wAlpha_bounds hα j).2
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hsq : ((j : ℝ) + 2) ^ 2 ≤ 4 * ((j : ℝ) + 1) ^ 2 := by nlinarith
  calc ‖2 * (-1 : ℝ) ^ (2 * j + 1) /
            (α * ((2 * j : ℝ) + 2) ^ 2 + (1 - α) * ((2 * j : ℝ) + 2)) +
          2 * (-1 : ℝ) ^ (2 * j + 2) /
            (α * ((2 * j + 1 : ℝ) + 2) ^ 2 + (1 - α) * ((2 * j + 1 : ℝ) + 2))‖
      ≤ 4 / ((j : ℝ) + 1) ^ 2 := hb
    _ ≤ 16 / ((j : ℝ) + 2) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
    _ = 16 * (1 / ((j : ℝ) + 2) ^ 2) := by ring

/-- For `0 < α`, `lowerDistWAlpha α` agrees with the ungrouped alternating series
`1 + ∑' k, 2 * (-1)^(k + 1) / (α * (k + 2)^2 + (1 - α) * (k + 2))`. -/
lemma lowerDistWAlpha_eq_tsum {α : ℝ} (hα : 0 < α) :
    lowerDistWAlpha α =
      1 + ∑' k : ℕ, 2 * (-1 : ℝ) ^ (k + 1) /
        (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) := by
  let f : ℕ → ℝ := fun k ↦ 2 * (-1 : ℝ) ^ (k + 1) /
    (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2))
  have hs : Summable f := by
    refine Summable.of_norm_bounded (summable_inv_nat_add_two_sq.mul_left (4 / α)) fun k ↦ ?_
    dsimp only [f]
    have hden_pos := wAlpha_shift_denom_pos hα.le k
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow,
      abs_neg, abs_one, one_pow, mul_one, abs_of_pos hden_pos]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hden_ge : α * ((k : ℝ) + 2) ^ 2 ≤
        2 * (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) := by
      have hid : 2 * (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) =
          ((k : ℝ) + 2) * (2 * α * ((k : ℝ) + 1) + 2) := by ring
      have hfac : α * ((k : ℝ) + 2) ≤ 2 * α * ((k : ℝ) + 1) + 2 := by nlinarith
      rw [hid]
      nlinarith
    calc 2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2))
        ≤ 4 / (α * ((k : ℝ) + 2) ^ 2) := by
          rw [div_le_div_iff₀ hden_pos (by positivity)]
          linarith
      _ = (4 / α) * (1 / ((k : ℝ) + 2) ^ 2) := by
          rw [div_mul_div_comm, mul_one]
  change lowerDistWAlpha α = 1 + ∑' k : ℕ, f k
  rw [← tsum_even_add_odd_real hs]
  have hev : Summable (fun j : ℕ ↦ f (2 * j)) :=
    hs.comp_injective (mul_right_injective₀ two_ne_zero)
  have hodd : Summable (fun j : ℕ ↦ f (2 * j + 1)) :=
    hs.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ two_ne_zero))
  rw [← hev.tsum_add hodd]
  unfold lowerDistWAlpha
  congr 1
  refine tsum_congr fun j ↦ ?_
  dsimp only [f]
  push_cast
  ring

/-- Positivity and upper bound `0 < lowerDistWAlpha α < 1` for all `0 ≤ α`. -/
lemma lowerDistWAlpha_pos_and_lt_one {α : ℝ} (hα : 0 ≤ α) :
    0 < lowerDistWAlpha α ∧ lowerDistWAlpha α < 1 := by
  let a : ℕ → ℝ := fun k ↦ 2 * (-1 : ℝ) ^ (k + 1) /
    (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2))
  let g : ℕ → ℝ := fun j ↦ a (2 * j) + a (2 * j + 1)
  have hg_sum : Summable g := by
    simpa [g, a] using summable_paired_alternating_wAlpha_denom hα
  have hlt1 : lowerDistWAlpha α < 1 := by
    have h0 : g 0 < 0 := by
      have hbounds := paired_alternating_wAlpha_bounds hα 0
      have hle : g 0 ≤ 0 := by
        dsimp only [g, a]
        simpa using hbounds.1
      refine lt_of_le_of_ne hle fun hzero ↦ ?_
      dsimp only [g, a] at hzero
      norm_num at hzero
      have hpos0 : 0 < α * 4 + (1 - α) * 2 := by linarith
      have hpos1 : 0 < α * 9 + (1 - α) * 3 := by linarith
      have heq : -2 / (α * 4 + (1 - α) * 2) + 2 / (α * 9 + (1 - α) * 3) =
          -(2 * (4 * α + 1) / ((α * 4 + (1 - α) * 2) * (α * 9 + (1 - α) * 3))) := by
        rw [div_add_div _ _ hpos0.ne' hpos1.ne', ← neg_div,
          div_eq_div_iff (mul_ne_zero hpos0.ne' hpos1.ne') (mul_ne_zero hpos0.ne' hpos1.ne')]
        ring
      rw [heq] at hzero
      have hpos_num : 0 < 2 * (4 * α + 1) / ((α * 4 + (1 - α) * 2) * (α * 9 + (1 - α) * 3)) := by
        positivity
      linarith
    have hts_lt : ∑' j : ℕ, g j < 0 := by
      have hsplit : g 0 + ∑' j : ℕ, g (j + 1) = ∑' j : ℕ, g j := by
        simpa using hg_sum.sum_add_tsum_nat_add 1
      have htail_nonpos : ∑' j : ℕ, g (j + 1) ≤ 0 := by
        refine tsum_nonpos fun j ↦ ?_
        dsimp only [g, a]
        have h := (paired_alternating_wAlpha_bounds hα (j + 1)).1
        convert h using 2 <;> push_cast <;> ring
      linarith
    have hdef : lowerDistWAlpha α = 1 + ∑' j : ℕ, g j := by
      unfold lowerDistWAlpha
      congr 1
      refine tsum_congr fun j ↦ ?_
      dsimp only [g, a]
      push_cast
      ring
    linarith
  let h : ℕ → ℝ := fun j ↦ a (2 * j + 1) + a (2 * j + 2)
  have hh_nonneg : ∀ j : ℕ, 0 ≤ h j := by
    intro j
    dsimp only [h, a]
    have hd1 : 0 < α * ((2 * j : ℝ) + 3) ^ 2 + (1 - α) * ((2 * j : ℝ) + 3) := by
      convert wAlpha_shift_denom_pos hα (2 * j + 1) using 2 <;> push_cast <;> ring
    have hd2 : 0 < α * ((2 * j : ℝ) + 4) ^ 2 + (1 - α) * ((2 * j : ℝ) + 4) := by
      convert wAlpha_shift_denom_pos hα (2 * j + 2) using 2 <;> push_cast <;> ring
    have hs1 : (-1 : ℝ) ^ (2 * j + 1 + 1) = 1 := by
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, pow_mul]; norm_num
    have hs2 : (-1 : ℝ) ^ (2 * j + 2 + 1) = -1 := by
      rw [show 2 * j + 2 + 1 = 2 * (j + 1) + 1 by omega, pow_add, pow_mul]; norm_num
    have h1 : 2 * (-1 : ℝ) ^ (2 * j + 1 + 1) /
        (α * ((2 * j + 1 : ℕ) + 2 : ℝ) ^ 2 + (1 - α) * ((2 * j + 1 : ℕ) + 2 : ℝ)) =
        2 / (α * ((2 * j : ℝ) + 3) ^ 2 + (1 - α) * ((2 * j : ℝ) + 3)) := by
      rw [hs1]; push_cast; ring
    have h2 : 2 * (-1 : ℝ) ^ (2 * j + 2 + 1) /
        (α * ((2 * j + 2 : ℕ) + 2 : ℝ) ^ 2 + (1 - α) * ((2 * j + 2 : ℕ) + 2 : ℝ)) =
        -(2 / (α * ((2 * j : ℝ) + 4) ^ 2 + (1 - α) * ((2 * j : ℝ) + 4))) := by
      rw [hs2]; push_cast; ring
    rw [h1, h2]
    have heq : 2 / (α * ((2 * j : ℝ) + 3) ^ 2 + (1 - α) * ((2 * j : ℝ) + 3)) +
        -(2 / (α * ((2 * j : ℝ) + 4) ^ 2 + (1 - α) * ((2 * j : ℝ) + 4))) =
        2 * (2 * α * ((2 * j : ℝ) + 3) + 1) /
          ((α * ((2 * j : ℝ) + 3) ^ 2 + (1 - α) * ((2 * j : ℝ) + 3)) *
           (α * ((2 * j : ℝ) + 4) ^ 2 + (1 - α) * ((2 * j : ℝ) + 4))) := by
      rw [← sub_eq_add_neg, div_sub_div _ _ hd1.ne' hd2.ne',
        div_eq_div_iff (mul_ne_zero hd1.ne' hd2.ne') (mul_ne_zero hd1.ne' hd2.ne')]
      ring
    rw [heq]
    have hnum_pos : 0 < 2 * (2 * α * ((2 * j : ℝ) + 3) + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    positivity
  have hsum_rel : ∀ m : ℕ,
      ∑ j ∈ Finset.range (m + 1), g j =
        a 0 + (∑ j ∈ Finset.range m, h j) + a (2 * m + 1) := by
    intro m
    induction m with
    | zero =>
      simp [g, h]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      dsimp only [g, h]
      have h1 : 2 * (m + 1) = 2 * m + 2 := by omega
      simp only [h1]
      ring
  have hlow_const : 0 < 1 + a 0 + h 0 := by
    dsimp only [h, a]
    norm_num
    have hden0 : α * 4 + (1 - α) * 2 = 2 * (α + 1) := by ring
    have hden1 : α * 9 + (1 - α) * 3 = 3 * (2 * α + 1) := by ring
    have hden2 : α * 16 + (1 - α) * 4 = 4 * (3 * α + 1) := by ring
    have h1a0 : 0 ≤ 1 + -2 / (α * 4 + (1 - α) * 2) := by
      rw [hden0]
      have heq : 1 + -2 / (2 * (α + 1)) = α / (α + 1) := by
        field_simp [(by linarith : α + 1 ≠ 0)]
        ring
      rw [heq]
      positivity
    have hh0 : 0 < 2 / (α * 9 + (1 - α) * 3) +
        -2 / (α * 16 + (1 - α) * 4) := by
      rw [hden1, hden2]
      have heq : 2 / (3 * (2 * α + 1)) + -2 / (4 * (3 * α + 1)) =
          (6 * α + 1) / (6 * (2 * α + 1) * (3 * α + 1)) := by
        field_simp [(by linarith : 2 * α + 1 ≠ 0), (by linarith : 3 * α + 1 ≠ 0)]
        ring
      rw [heq]
      positivity
    linarith
  have ht_g : Tendsto (fun m : ℕ ↦ 1 + ∑ j ∈ Finset.range (m + 1), g j) atTop
      (𝓝 (lowerDistWAlpha α)) := by
    have hdef : lowerDistWAlpha α = 1 + ∑' j : ℕ, g j := by
      unfold lowerDistWAlpha
      congr 1
      refine tsum_congr fun j ↦ ?_
      dsimp only [g, a]
      push_cast
      ring
    rw [hdef]
    exact tendsto_const_nhds.add ((hg_sum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))
  have hpos : 0 < lowerDistWAlpha α := by
    refine lt_of_lt_of_le hlow_const (ge_of_tendsto' ht_g fun m ↦ ?_)
    by_cases hm : 1 ≤ m
    · rw [hsum_rel m]
      have hsum_h : h 0 ≤ ∑ j ∈ Finset.range m, h j := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
        rw [show 1 + k = k + 1 by omega, Finset.sum_range_succ']
        linarith [Finset.sum_nonneg (s := Finset.range k) (fun i _ ↦ hh_nonneg (i + 1))]
      have ha_pos : 0 ≤ a (2 * m + 1) := by
        dsimp only [a]
        have hs : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
          rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]; norm_num
        rw [hs]
        have hd_pos := wAlpha_shift_denom_pos hα (2 * m + 1)
        positivity
      linarith
    · have hm0 : m = 0 := by omega
      subst hm0
      rw [hsum_rel 0]
      simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      dsimp only [h]
      have ha2 : a 2 ≤ 0 := by
        dsimp only [a]
        push_cast
        have hs : (-1 : ℝ) ^ (2 + 1) = -1 := by norm_num
        rw [hs]
        have hd_pos := wAlpha_shift_denom_pos hα 2
        have hnonneg : 0 ≤ 2 / (α * ((2 : ℝ) + 2) ^ 2 + (1 - α) * ((2 : ℝ) + 2)) :=
          div_nonneg (by norm_num) (by simpa using hd_pos.le)
        have heq : 2 * -1 / (α * ((2 : ℝ) + 2) ^ 2 + (1 - α) * ((2 : ℝ) + 2)) =
            -(2 / (α * ((2 : ℝ) + 2) ^ 2 + (1 - α) * ((2 : ℝ) + 2))) := by ring
        rw [heq]
        linarith
      linarith
  exact ⟨hpos, hlt1⟩

/-- Elementary bound `m * r ^ m * (1 - r) ≤ 1` for `0 ≤ r ≤ 1`. -/
lemma nat_mul_pow_mul_one_sub_le_one (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (m : ℝ) * r ^ m * (1 - r) ≤ 1 := by
  have hsum_ge : (m : ℝ) * r ^ m ≤ ∑ i ∈ Finset.range m, r ^ i := by
    have h1 : ∑ _i ∈ Finset.range m, r ^ m ≤ ∑ i ∈ Finset.range m, r ^ i :=
      Finset.sum_le_sum fun i hi ↦ pow_le_pow_of_le_one hr0 hr1 (Finset.mem_range.mp hi).le
    simpa using h1
  calc (m : ℝ) * r ^ m * (1 - r)
      ≤ (∑ i ∈ Finset.range m, r ^ i) * (1 - r) :=
        mul_le_mul_of_nonneg_right hsum_ge (by linarith)
    _ = 1 - r ^ m := geom_sum_mul_neg r m
    _ ≤ 1 := by linarith [pow_nonneg hr0 m]

/-- Radial Abel limit of the alternating lower-bound series as `r → 1⁻` for all `0 ≤ α`. -/
lemma tendsto_radial_lower_WAlpha {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun r : ℝ ↦ r + ∑' k : ℕ, 2 * (-1 : ℝ) ^ (k + 1) /
        (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) * r ^ (k + 2))
      (𝓝[<] 1) (𝓝 (lowerDistWAlpha α)) := by
  let a : ℕ → ℝ := fun k ↦ 2 * (-1) ^ (k + 1) /
    (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2))
  let g : ℕ → ℝ := fun j ↦ a (2 * j) + a (2 * j + 1)
  have hdom_g : Summable (fun j : ℕ ↦ 16 * (1 / ((j : ℝ) + 2) ^ 2)) :=
    summable_inv_nat_add_two_sq.mul_left 16
  have hdom_q : Summable (fun j : ℕ ↦ 2 * (1 / ((j : ℝ) + 2) ^ 2)) :=
    summable_inv_nat_add_two_sq.mul_left 2
  have hg_bound : ∀ j : ℕ, ‖g j‖ ≤ 16 * (1 / ((j : ℝ) + 2) ^ 2) := by
    intro j
    have hb := (paired_alternating_wAlpha_bounds hα j).2
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hsq : ((j : ℝ) + 2) ^ 2 ≤ 4 * ((j : ℝ) + 1) ^ 2 := by nlinarith
    calc ‖g j‖ ≤ 4 / ((j : ℝ) + 1) ^ 2 := by
          dsimp only [g, a]
          push_cast
          exact hb
      _ ≤ 16 / ((j : ℝ) + 2) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
      _ = 16 * (1 / ((j : ℝ) + 2) ^ 2) := by ring
  have hq_bound : ∀ (j : ℕ) {r : ℝ}, 0 ≤ r → r ≤ 1 →
      ‖2 * r ^ (2 * j + 2) * (1 - r) /
        (α * ((2 * j + 1 : ℝ) + 2) ^ 2 + (1 - α) * ((2 * j + 1 : ℝ) + 2))‖ ≤
        2 * (1 / ((j : ℝ) + 2) ^ 2) := by
    intro j r hr0 hr1
    have hd_pos : 0 < α * ((2 * j + 1 : ℝ) + 2) ^ 2 + (1 - α) * ((2 * j + 1 : ℝ) + 2) := by
      simpa using wAlpha_shift_denom_pos hα (2 * j + 1)
    have hd_ge : (2 * j + 1 : ℝ) + 2 ≤
        α * ((2 * j + 1 : ℝ) + 2) ^ 2 + (1 - α) * ((2 * j + 1 : ℝ) + 2) := by
      simpa using add_two_le_wAlpha_shift_denom hα (2 * j + 1)
    have hnonneg : 0 ≤ 2 * r ^ (2 * j + 2) * (1 - r) /
        (α * ((2 * j + 1 : ℝ) + 2) ^ 2 + (1 - α) * ((2 * j + 1 : ℝ) + 2)) := by
      have : 0 ≤ 1 - r := by linarith
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hnum : 2 * r ^ (2 * j + 2) * (1 - r) ≤ 2 / ((2 * j : ℝ) + 2) := by
      have hm := nat_mul_pow_mul_one_sub_le_one (2 * j + 2) hr0 hr1
      push_cast at hm
      have h2j : (0 : ℝ) < (2 * j : ℝ) + 2 := by positivity
      rw [le_div_iff₀ h2j]
      linarith
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hden : ((j : ℝ) + 2) ^ 2 ≤
        ((2 * j : ℝ) + 2) * (α * ((2 * j + 1 : ℝ) + 2) ^ 2 + (1 - α) * ((2 * j + 1 : ℝ) + 2)) := by
      nlinarith
    calc 2 * r ^ (2 * j + 2) * (1 - r) /
            (α * ((2 * j + 1 : ℝ) + 2) ^ 2 + (1 - α) * ((2 * j + 1 : ℝ) + 2))
        ≤ (2 / ((2 * j : ℝ) + 2)) /
            (α * ((2 * j + 1 : ℝ) + 2) ^ 2 + (1 - α) * ((2 * j + 1 : ℝ) + 2)) :=
          div_le_div_of_nonneg_right hnum hd_pos.le
      _ = 2 / (((2 * j : ℝ) + 2) *
            (α * ((2 * j + 1 : ℝ) + 2) ^ 2 + (1 - α) * ((2 * j + 1 : ℝ) + 2))) := by
          rw [div_div]
      _ ≤ 2 / ((j : ℝ) + 2) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
      _ = 2 * (1 / ((j : ℝ) + 2) ^ 2) := by ring
  have ht1 : Tendsto (fun r : ℝ ↦ ∑' j : ℕ, r ^ (2 * j + 2) * g j) (𝓝[<] 1)
      (𝓝 (∑' j : ℕ, g j)) := by
    refine tendsto_tsum_of_dominated_convergence hdom_g (fun j ↦ ?_) ?_
    · have hc : Continuous (fun r : ℝ ↦ r ^ (2 * j + 2) * g j) := by fun_prop
      convert (hc.tendsto 1).mono_left nhdsWithin_le_nhds using 2
      ring
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr j
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr.1.le _)]
      have hpow : r ^ (2 * j + 2) ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
      calc r ^ (2 * j + 2) * ‖g j‖
          ≤ 1 * ‖g j‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
        _ = ‖g j‖ := one_mul _
        _ ≤ 16 * (1 / ((j : ℝ) + 2) ^ 2) := hg_bound j
  have ht2 : Tendsto (fun r : ℝ ↦ ∑' j : ℕ,
      2 * r ^ (2 * j + 2) * (1 - r) /
        (α * ((2 * j + 1 : ℝ) + 2) ^ 2 + (1 - α) * ((2 * j + 1 : ℝ) + 2)))
      (𝓝[<] 1) (𝓝 0) := by
    rw [← (tsum_zero : (∑' _ : ℕ, (0 : ℝ)) = 0)]
    refine tendsto_tsum_of_dominated_convergence hdom_q (fun j ↦ ?_) ?_
    · have hc : Continuous (fun r : ℝ ↦ 2 * r ^ (2 * j + 2) * (1 - r) /
          (α * ((2 * j + 1 : ℝ) + 2) ^ 2 + (1 - α) * ((2 * j + 1 : ℝ) + 2))) := by
        fun_prop
      convert (hc.tendsto 1).mono_left nhdsWithin_le_nhds using 2
      ring
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr j
      exact hq_bound j hr.1.le hr.2.le
  have hlim_sub : Tendsto (fun r : ℝ ↦
      r + ((∑' j : ℕ, r ^ (2 * j + 2) * g j) -
        ∑' j : ℕ, 2 * r ^ (2 * j + 2) * (1 - r) /
          (α * ((2 * j + 1 : ℝ) + 2) ^ 2 + (1 - α) * ((2 * j + 1 : ℝ) + 2))))
      (𝓝[<] 1) (𝓝 (lowerDistWAlpha α)) := by
    have h1 : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hdef : lowerDistWAlpha α = 1 + ∑' j : ℕ, g j := by
      unfold lowerDistWAlpha
      congr 1
      refine tsum_congr fun j ↦ ?_
      dsimp only [g, a]
      push_cast
      ring
    rw [hdef]
    simpa [sub_zero] using h1.add (ht1.sub ht2)
  refine hlim_sub.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  change r + ((∑' j : ℕ, r ^ (2 * j + 2) * g j) -
      ∑' j : ℕ, 2 * r ^ (2 * j + 2) * (1 - r) /
        (α * ((2 * j + 1 : ℝ) + 2) ^ 2 + (1 - α) * ((2 * j + 1 : ℝ) + 2))) =
    r + ∑' k : ℕ, a k * r ^ (k + 2)
  congr 1
  have hs_r : Summable (fun k : ℕ ↦ a k * r ^ (k + 2)) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hr.1.le hr.2).mul_left 1)
      fun k ↦ ?_
    dsimp only [a]
    have hd_pos := wAlpha_shift_denom_pos hα k
    have hd_ge := add_two_le_wAlpha_shift_denom hα k
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_pos hd_pos,
      abs_of_nonneg (pow_nonneg hr.1.le _)]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hcoeff : 2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) ≤ 1 := by
      rw [div_le_one hd_pos]; linarith
    have hpow : r ^ (k + 2) ≤ r ^ k := pow_le_pow_of_le_one hr.1.le hr.2.le (by omega)
    nlinarith [pow_nonneg hr.1.le (k + 2)]
  have hs_pair : Summable (fun j : ℕ ↦ r ^ (2 * j + 2) * g j) := by
    refine Summable.of_norm_bounded hdom_g fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr.1.le _)]
    have hpow : r ^ (2 * j + 2) ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
    calc r ^ (2 * j + 2) * ‖g j‖
        ≤ 1 * ‖g j‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = ‖g j‖ := one_mul _
      _ ≤ 16 * (1 / ((j : ℝ) + 2) ^ 2) := hg_bound j
  have hs_q : Summable (fun j : ℕ ↦ 2 * r ^ (2 * j + 2) * (1 - r) /
      (α * ((2 * j + 1 : ℝ) + 2) ^ 2 + (1 - α) * ((2 * j + 1 : ℝ) + 2))) :=
    Summable.of_norm_bounded hdom_q fun j ↦ hq_bound j hr.1.le hr.2.le
  rw [← hs_pair.tsum_sub hs_q]
  symm
  rw [← tsum_even_add_odd_real hs_r]
  have hs_ev : Summable (fun j : ℕ ↦ a (2 * j) * r ^ (2 * j + 2)) :=
    hs_r.comp_injective (mul_right_injective₀ two_ne_zero)
  have hs_odd : Summable (fun j : ℕ ↦ a (2 * j + 1) * r ^ (2 * j + 1 + 2)) :=
    hs_r.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ two_ne_zero))
  rw [← hs_ev.tsum_add hs_odd]
  congr 1
  funext j
  dsimp only [g, a]
  push_cast
  have hs1 : (-1 : ℝ) ^ (2 * j + 1 + 1) = 1 := by
    rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, pow_mul]; norm_num
  rw [hs1]
  have hp : r ^ (2 * j + 1 + 2) = r ^ (2 * j + 2) * r := by ring
  rw [hp]
  ring

/-- Boundary distance lower bound `lowerDistWAlpha α ≤ d(f(0), ∂f(𝔻))` for every
`f = h + \overline{g} ∈ 𝒲⁰_ℋ(α)` with `0 ≤ α < 1`. -/
theorem IsClassWAlpha.boundaryDistAtZero_ge {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {h g : ℂ → ℂ} (hf : IsClassWAlpha α h g) :
    lowerDistWAlpha α ≤ boundaryDistAtZero (harmonicMap h g) := by
  refine ge_boundaryDistAtZero_of_harmonicMap_coeff_bound hf.1 (C := 2)
    (fun n hn ↦ ?_) (fun r hr z hz ↦ ?_) (tendsto_radial_lower_WAlpha hα0)
  · have hc := hf.norm_taylorCoeffZero_add_le hα0 hn
    have hid : α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ) = (n : ℝ) * (α * ((n : ℝ) - 1) + 1) := by ring
    have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hfac : (1 : ℝ) ≤ α * ((n : ℝ) - 1) + 1 := by nlinarith
    have hden_ge : (n : ℝ) ≤ α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ) := by
      rw [hid]; nlinarith
    exact hc.trans (div_le_div_of_nonneg_left (by norm_num) (by linarith) hden_ge)
  · have hz_ball : z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact hr.2
    have hlow := hf.norm_harmonicMap_ge hα0 hα1 hz_ball
    rwa [mem_sphere_zero_iff_norm.mp hz] at hlow

/-- Continuity of `phiWAlpha N m α μ lam t` on `[0, 1)` for `2 ≤ N`. -/
lemma continuousOn_phiWAlpha {N : ℕ} (hN : 2 ≤ N) (m : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (μ lam : ℝ) (t : ℕ) :
    ContinuousOn (phiWAlpha N m α μ lam t) (Ico 0 1) := by
  have hR_cont : ∀ R ∈ Ioo (0 : ℝ) 1, ContinuousOn (phiWAlpha N m α μ lam t) (Icc 0 R) := by
    intro R hR
    unfold phiWAlpha upperBoundWAlpha
    have hU : ContinuousOn (fun r : ℝ ↦
        r + ∑' k : ℕ, 2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) * r ^ (k + 2))
        (Icc 0 R) := by
      refine continuousOn_id.add (continuousOn_tsum
        (fun k ↦ (continuous_const.mul (continuous_pow (k + 2))).continuousOn)
        ((summable_geometric_of_lt_one hR.1.le hR.2).mul_left 2) fun k r hr ↦ ?_)
      have hd_pos := wAlpha_shift_denom_pos hα k
      have hd_ge := add_two_le_wAlpha_shift_denom hα k
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos (by norm_num) hd_pos),
        abs_of_nonneg (pow_nonneg hr.1 _)]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hcoeff : 2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) ≤ 2 := by
        rw [div_le_iff₀ hd_pos]; linarith
      have hpow : r ^ (k + 2) ≤ R ^ k :=
        (pow_le_pow_left₀ hr.1 hr.2 (k + 2)).trans
          (pow_le_pow_of_le_one hR.1.le hR.2.le (by omega))
      nlinarith [pow_nonneg hr.1 (k + 2)]
    have hT : ContinuousOn (fun r : ℝ ↦
        ∑' k : ℕ, 2 / (α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ))) * r ^ (k + N))
        (Icc 0 R) := by
      refine continuousOn_tsum
        (fun k ↦ (continuous_const.mul (continuous_pow (k + N))).continuousOn)
        ((summable_geometric_of_lt_one hR.1.le hR.2).mul_left 2) fun k r hr ↦ ?_
      have hden_ge : (1 : ℝ) ≤ α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ)) := by
        have h1 := add_le_wAlpha_general_denom hα (by omega : 1 ≤ N) k
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hden_pos : 0 < α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ)) := by
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos (by norm_num) hden_pos),
        abs_of_nonneg (pow_nonneg hr.1 _)]
      have hcoeff : 2 / (α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ))) ≤ 2 := by
        rw [div_le_iff₀ hden_pos]; linarith
      have hpow : r ^ (k + N) ≤ R ^ k :=
        (pow_le_pow_left₀ hr.1 hr.2 (k + N)).trans
          (pow_le_pow_of_le_one hR.1.le hR.2.le (by omega))
      nlinarith [pow_nonneg hr.1 (k + N)]
    have hQ : ContinuousOn (fun r : ℝ ↦
        ∑' k : ℕ, r ^ (2 * (k + (t + 1))) /
          (α * ((k : ℝ) + ((t : ℝ) + 1)) ^ 2 + (1 - α) * ((k : ℝ) + ((t : ℝ) + 1))) ^ 2)
        (Icc 0 R) := by
      refine continuousOn_tsum
        (fun k ↦ ((continuous_pow (2 * (k + (t + 1)))).div_const _).continuousOn)
        (summable_inv_wAlpha_denom_sq hα (by omega : 1 ≤ t + 1)) fun k r hr ↦ ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg hr.1 _), abs_of_nonneg (sq_nonneg _)]
      have hpow : r ^ (2 * (k + (t + 1))) ≤ 1 :=
        pow_le_one₀ hr.1 (hr.2.trans hR.2.le)
      have hterm := div_le_div_of_nonneg_right hpow (sq_nonneg
        (α * ((k : ℝ) + ((t : ℝ) + 1)) ^ 2 + (1 - α) * ((k : ℝ) + ((t : ℝ) + 1))))
      simpa using hterm
    have hrat : ContinuousOn (fun r : ℝ ↦ 1 - r) (Icc 0 R) :=
      (continuous_const.sub continuous_id).continuousOn
    have hne : ∀ r ∈ Icc 0 R, 1 - r ≠ 0 := fun r hr ↦ by linarith [hr.2, hR.2]
    refine (((((hU.pow m).add hT).add ?_).add
      (((continuousOn_const.mul (continuousOn_const.add
        (continuousOn_id.div hrat hne)))).mul hQ)).sub continuousOn_const)
    split_ifs
    · exact continuousOn_const
    · have hmu_term : ContinuousOn (fun r : ℝ ↦
          (μ * (1 + 4 * ∑ n ∈ Finset.Icc 2 t, 1 / (α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ)) ^ 2)) *
            (r ^ N / (1 - r))) (Icc 0 R) :=
        continuousOn_const.mul ((continuousOn_id.pow N).div hrat hne)
      refine hmu_term.congr fun r _ ↦ ?_
      ring
  intro r hr
  have hR_ex : ∃ R ∈ Ioo (0 : ℝ) 1, r < R :=
    ⟨(r + 1) / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, by linarith [hr.2]⟩
  obtain ⟨R, hR, hrR⟩ := hR_ex
  have hcont_ico : ContinuousOn (phiWAlpha N m α μ lam t) (Ico 0 R) :=
    (hR_cont R hR).mono Ico_subset_Icc_self
  have hnhds : Ico (0 : ℝ) R ∈ 𝓝[Ico 0 1] r := by
    have heq : Ico (0 : ℝ) R = Ico 0 1 ∩ Iio R := by
      ext x; simp only [mem_Ico, mem_inter_iff, mem_Iio]; constructor
      · rintro ⟨hx0, hxR⟩; exact ⟨⟨hx0, hxR.trans hR.2⟩, hxR⟩
      · rintro ⟨⟨hx0, _⟩, hxR⟩; exact ⟨hx0, hxR⟩
    rw [heq]
    exact inter_mem_nhdsWithin (Ico 0 1) (Iio_mem_nhds hrR)
  exact (hcont_ico.continuousWithinAt ⟨hr.1, hrR⟩).mono_of_mem_nhdsWithin hnhds

/-- Strict monotonicity of `phiWAlpha N m α μ lam t` on `[0, 1)` for `2 ≤ N`, `1 ≤ m`,
`0 ≤ α`, `0 ≤ μ`, and `0 ≤ lam`. -/
lemma strictMonoOn_phiWAlpha {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) {α μ lam : ℝ}
    (hα : 0 ≤ α) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) (t : ℕ) :
    StrictMonoOn (phiWAlpha N m α μ lam t) (Ico 0 1) := by
  intro r hr R hR hrR
  have hr0 : 0 ≤ r := hr.1
  have hR0 : 0 ≤ R := hR.1
  unfold phiWAlpha
  have hU_nonneg : 0 ≤ upperBoundWAlpha α r := by
    unfold upperBoundWAlpha
    refine add_nonneg hr0 (tsum_nonneg fun k ↦ ?_)
    exact mul_nonneg (div_nonneg (by norm_num) (wAlpha_shift_denom_pos hα k).le)
      (pow_nonneg hr0 _)
  have hU_lt : upperBoundWAlpha α r < upperBoundWAlpha α R := by
    unfold upperBoundWAlpha
    have hs1 : Summable (fun k : ℕ ↦
        2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) * r ^ (k + 2)) := by
      refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg
        (div_nonneg (by norm_num) (wAlpha_shift_denom_pos hα k).le) (pow_nonneg hr0 _))
        (fun k ↦ ?_) ((summable_geometric_of_lt_one hr.1 hr.2).mul_left 2)
      have hd_pos := wAlpha_shift_denom_pos hα k
      have hd_ge := add_two_le_wAlpha_shift_denom hα k
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hcoeff : 2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) ≤ 2 := by
        rw [div_le_iff₀ hd_pos]; linarith
      have hpow : r ^ (k + 2) ≤ r ^ k := pow_le_pow_of_le_one hr.1 hr.2.le (by omega)
      nlinarith [pow_nonneg hr.1 (k + 2)]
    have hs2 : Summable (fun k : ℕ ↦
        2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) * R ^ (k + 2)) := by
      refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg
        (div_nonneg (by norm_num) (wAlpha_shift_denom_pos hα k).le) (pow_nonneg hR0 _))
        (fun k ↦ ?_) ((summable_geometric_of_lt_one hR.1 hR.2).mul_left 2)
      have hd_pos := wAlpha_shift_denom_pos hα k
      have hd_ge := add_two_le_wAlpha_shift_denom hα k
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hcoeff : 2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) ≤ 2 := by
        rw [div_le_iff₀ hd_pos]; linarith
      have hpow : R ^ (k + 2) ≤ R ^ k := pow_le_pow_of_le_one hR.1 hR.2.le (by omega)
      nlinarith [pow_nonneg hR.1 (k + 2)]
    have hts := Summable.tsum_le_tsum (fun k ↦ by
      have hd_pos := wAlpha_shift_denom_pos hα k
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr.1 hrR.le (k + 2))
        (div_nonneg (by norm_num) hd_pos.le)) hs1 hs2
    linarith
  have hUm_lt : (upperBoundWAlpha α r) ^ m < (upperBoundWAlpha α R) ^ m :=
    pow_lt_pow_left₀ hU_lt hU_nonneg (by omega : m ≠ 0)
  have hT_le :
      (∑' k : ℕ, 2 / (α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ))) *
        r ^ (k + N)) ≤
      ∑' k : ℕ, 2 / (α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ))) *
        R ^ (k + N) := by
    have hden_ge : ∀ k : ℕ,
        (1 : ℝ) ≤ α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ)) := by
      intro k
      have h1 := add_le_wAlpha_general_denom hα (by omega : 1 ≤ N) k
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hs1 : Summable (fun k : ℕ ↦
        2 / (α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ))) * r ^ (k + N)) := by
      refine Summable.of_nonneg_of_le (fun k ↦ by have := hden_ge k; positivity) (fun k ↦ ?_)
        ((summable_geometric_of_lt_one hr.1 hr.2).mul_left 2)
      have hdg := hden_ge k
      have hcoeff : 2 / (α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ))) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hpow : r ^ (k + N) ≤ r ^ k := pow_le_pow_of_le_one hr.1 hr.2.le (by omega)
      nlinarith [pow_nonneg hr.1 (k + N)]
    have hs2 : Summable (fun k : ℕ ↦
        2 / (α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ))) * R ^ (k + N)) := by
      refine Summable.of_nonneg_of_le (fun k ↦ by have := hden_ge k; positivity) (fun k ↦ ?_)
        ((summable_geometric_of_lt_one hR.1 hR.2).mul_left 2)
      have hdg := hden_ge k
      have hcoeff : 2 / (α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ))) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hpow : R ^ (k + N) ≤ R ^ k := pow_le_pow_of_le_one hR.1 hR.2.le (by omega)
      nlinarith [pow_nonneg hR.1 (k + N)]
    exact Summable.tsum_le_tsum (fun k ↦ by
      have hdg := hden_ge k
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr.1 hrR.le (k + N)) (by positivity)) hs1 hs2
  have hmu_le : (if t = 0 then (0 : ℝ) else μ * (r ^ N / (1 - r)) *
      (1 + 4 * ∑ n ∈ Finset.Icc 2 t, 1 / (α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ)) ^ 2)) ≤
      if t = 0 then (0 : ℝ) else μ * (R ^ N / (1 - R)) *
        (1 + 4 * ∑ n ∈ Finset.Icc 2 t, 1 / (α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ)) ^ 2) := by
    split_ifs
    · exact le_rfl
    · have hsum_nonneg : 0 ≤ 1 + 4 * ∑ n ∈ Finset.Icc 2 t,
          1 / (α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ)) ^ 2 :=
        add_nonneg zero_le_one
          (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ by positivity))
      have h1R : 0 < 1 - R := by linarith [hR.2]
      have hrat : r ^ N / (1 - r) ≤ R ^ N / (1 - R) := by gcongr
      gcongr
  have hQ_nonneg : 0 ≤ ∑' k : ℕ, r ^ (2 * (k + (t + 1))) /
      (α * ((k : ℝ) + ((t : ℝ) + 1)) ^ 2 + (1 - α) * ((k : ℝ) + ((t : ℝ) + 1))) ^ 2 :=
    tsum_nonneg fun _ ↦ div_nonneg (pow_nonneg hr0 _) (sq_nonneg _)
  have hsQ1 : Summable (fun k : ℕ ↦ r ^ (2 * (k + (t + 1))) /
      (α * ((k : ℝ) + ((t : ℝ) + 1)) ^ 2 + (1 - α) * ((k : ℝ) + ((t : ℝ) + 1))) ^ 2) := by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
      summable_pow_sq_div_wAlpha_denom_sq hα (by omega : 1 ≤ t + 1) hr.1 hr.2.le
  have hsQ2 : Summable (fun k : ℕ ↦ R ^ (2 * (k + (t + 1))) /
      (α * ((k : ℝ) + ((t : ℝ) + 1)) ^ 2 + (1 - α) * ((k : ℝ) + ((t : ℝ) + 1))) ^ 2) := by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
      summable_pow_sq_div_wAlpha_denom_sq hα (by omega : 1 ≤ t + 1) hR.1 hR.2.le
  have hQ_le : (∑' k : ℕ, r ^ (2 * (k + (t + 1))) /
      (α * ((k : ℝ) + ((t : ℝ) + 1)) ^ 2 + (1 - α) * ((k : ℝ) + ((t : ℝ) + 1))) ^ 2) ≤
      ∑' k : ℕ, R ^ (2 * (k + (t + 1))) /
        (α * ((k : ℝ) + ((t : ℝ) + 1)) ^ 2 + (1 - α) * ((k : ℝ) + ((t : ℝ) + 1))) ^ 2 :=
    Summable.tsum_le_tsum (fun k ↦
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hr0 hrR.le _) (sq_nonneg _)) hsQ1 hsQ2
  have hrat_le : 1 + r / (1 - r) ≤ 1 + R / (1 - R) := by
    have h1R : 0 < 1 - R := by linarith [hR.2]
    gcongr
  have hrat_nonneg : 0 ≤ 1 + r / (1 - r) :=
    add_nonneg zero_le_one (div_nonneg hr0 (by linarith [hr.2]))
  have hlam_le : 4 * lam * (1 + r / (1 - r)) *
      (∑' k : ℕ, r ^ (2 * (k + (t + 1))) /
        (α * ((k : ℝ) + ((t : ℝ) + 1)) ^ 2 + (1 - α) * ((k : ℝ) + ((t : ℝ) + 1))) ^ 2) ≤
      4 * lam * (1 + R / (1 - R)) *
        (∑' k : ℕ, R ^ (2 * (k + (t + 1))) /
          (α * ((k : ℝ) + ((t : ℝ) + 1)) ^ 2 + (1 - α) * ((k : ℝ) + ((t : ℝ) + 1))) ^ 2) := by
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left
        (mul_le_mul hrat_le hQ_le hQ_nonneg (hrat_nonneg.trans hrat_le))
        (by positivity : 0 ≤ 4 * lam)
  linarith

/-- Existence and uniqueness of the Bohr–Rogosinski radius
$R^{m, N, t}_{3, \mu, \lambda}(\alpha) \in (0, 1)$ in Theorem 2.3. -/
theorem existsUnique_bohrRadiusWAlpha {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m)
    {α μ lam : ℝ} (hα : 0 ≤ α) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) (t : ℕ) :
    ∃! R : ℝ, R ∈ Ioo (0 : ℝ) 1 ∧ phiWAlpha N m α μ lam t R = 0 := by
  have hcont := continuousOn_phiWAlpha hN m hα μ lam t
  have hmono := strictMonoOn_phiWAlpha (t := t) hN hm hα hμ hlam
  have hzero : phiWAlpha N m α μ lam t 0 < 0 := by
    have h0_eq : phiWAlpha N m α μ lam t 0 = -lowerDistWAlpha α := by
      unfold phiWAlpha upperBoundWAlpha
      have hm0 : m ≠ 0 := by omega
      have hN0 : N ≠ 0 := by omega
      have hkN0 : ∀ k : ℕ, k + N ≠ 0 := fun _ ↦ by omega
      have ht0 : ∀ k : ℕ, 2 * (k + (t + 1)) ≠ 0 := fun _ ↦ by omega
      simp only [zero_pow (Nat.succ_ne_zero _), zero_pow hm0, zero_pow hN0,
        zero_pow (hkN0 _), zero_pow (ht0 _), zero_div, mul_zero, zero_mul, tsum_zero, ite_self,
        add_zero, sub_zero, zero_sub]
    rw [h0_eq]
    linarith [(lowerDistWAlpha_pos_and_lt_one hα).1]
  have hd0_pos : 0 < α * ((0 : ℝ) + 2) ^ 2 + (1 - α) * ((0 : ℝ) + 2) := by
    simpa using wAlpha_shift_denom_pos hα 0
  have hlt_lim : 1 < 1 + 2 / (α * ((0 : ℝ) + 2) ^ 2 + (1 - α) * ((0 : ℝ) + 2)) := by
    have : 0 < 2 / (α * ((0 : ℝ) + 2) ^ 2 + (1 - α) * ((0 : ℝ) + 2)) := by positivity
    linarith
  have ht_lim : Tendsto (fun r : ℝ ↦
      r + 2 / (α * ((0 : ℝ) + 2) ^ 2 + (1 - α) * ((0 : ℝ) + 2)) * r ^ 2)
      (𝓝[<] 1) (𝓝 (1 + 2 / (α * ((0 : ℝ) + 2) ^ 2 + (1 - α) * ((0 : ℝ) + 2)))) := by
    have hc : Continuous (fun r : ℝ ↦
        r + 2 / (α * ((0 : ℝ) + 2) ^ 2 + (1 - α) * ((0 : ℝ) + 2)) * r ^ 2) := by fun_prop
    have h1 : (1 : ℝ) + 2 / (α * ((0 : ℝ) + 2) ^ 2 + (1 - α) * ((0 : ℝ) + 2)) * (1 : ℝ) ^ 2 =
        1 + 2 / (α * ((0 : ℝ) + 2) ^ 2 + (1 - α) * ((0 : ℝ) + 2)) := by ring
    rw [← h1]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨r₁, hr₁_gt, hr₁_mem⟩ :=
    ((ht_lim.eventually (Ioi_mem_nhds hlt_lim)).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hr₁_pos : 0 < phiWAlpha N m α μ lam t r₁ := by
    have hr₁0 : 0 ≤ r₁ := hr₁_mem.1.le
    have hsU : Summable (fun k : ℕ ↦
        2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) * r₁ ^ (k + 2)) := by
      refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg
        (div_nonneg (by norm_num) (wAlpha_shift_denom_pos hα k).le) (pow_nonneg hr₁0 _))
        (fun k ↦ ?_) ((summable_geometric_of_lt_one hr₁0 hr₁_mem.2).mul_left 2)
      have hd_pos := wAlpha_shift_denom_pos hα k
      have hd_ge := add_two_le_wAlpha_shift_denom hα k
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hcoeff : 2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) ≤ 2 := by
        rw [div_le_iff₀ hd_pos]; linarith
      have hpow : r₁ ^ (k + 2) ≤ r₁ ^ k := pow_le_pow_of_le_one hr₁0 hr₁_mem.2.le (by omega)
      nlinarith [pow_nonneg hr₁0 (k + 2)]
    have hU_gt1 : 1 < upperBoundWAlpha α r₁ := by
      unfold upperBoundWAlpha
      have h0_le : 2 / (α * ((0 : ℝ) + 2) ^ 2 + (1 - α) * ((0 : ℝ) + 2)) * r₁ ^ 2 ≤
          ∑' k : ℕ, 2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) * r₁ ^ (k + 2) := by
        simpa using hsU.le_tsum 0 (fun k _ ↦ mul_nonneg
          (div_nonneg (by norm_num) (wAlpha_shift_denom_pos hα k).le) (pow_nonneg hr₁0 _))
      linarith
    have hUm_gt1 : 1 < (upperBoundWAlpha α r₁) ^ m := one_lt_pow₀ hU_gt1 (by omega)
    have hT_nonneg : 0 ≤ ∑' k : ℕ,
        2 / (α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ))) * r₁ ^ (k + N) := by
      refine tsum_nonneg fun k ↦ ?_
      have h1 := add_le_wAlpha_general_denom hα (by omega : 1 ≤ N) k
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hd_pos : 0 < α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ)) := by
        linarith
      exact mul_nonneg (div_nonneg (by norm_num) hd_pos.le) (pow_nonneg hr₁0 _)
    have hmu_nonneg : 0 ≤ if t = 0 then (0 : ℝ) else μ * (r₁ ^ N / (1 - r₁)) *
        (1 + 4 * ∑ n ∈ Finset.Icc 2 t, 1 / (α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ)) ^ 2) := by
      split_ifs
      · exact le_rfl
      · have hsum_nonneg : 0 ≤ 1 + 4 * ∑ n ∈ Finset.Icc 2 t,
            1 / (α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ)) ^ 2 :=
          add_nonneg zero_le_one
            (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ by positivity))
        have : 0 < 1 - r₁ := by linarith [hr₁_mem.2]
        positivity
    have hlam_nonneg : 0 ≤ 4 * lam * (1 + r₁ / (1 - r₁)) *
        (∑' k : ℕ, r₁ ^ (2 * (k + (t + 1))) /
          (α * ((k : ℝ) + ((t : ℝ) + 1)) ^ 2 + (1 - α) * ((k : ℝ) + ((t : ℝ) + 1))) ^ 2) := by
      have hQ_nonneg : 0 ≤ ∑' k : ℕ, r₁ ^ (2 * (k + (t + 1))) /
          (α * ((k : ℝ) + ((t : ℝ) + 1)) ^ 2 + (1 - α) * ((k : ℝ) + ((t : ℝ) + 1))) ^ 2 :=
        tsum_nonneg fun _ ↦ div_nonneg (pow_nonneg hr₁0 _) (sq_nonneg _)
      have : 0 < 1 - r₁ := by linarith [hr₁_mem.2]
      positivity
    unfold phiWAlpha
    linarith [(lowerDistWAlpha_pos_and_lt_one hα).2]
  have hsub : Icc (0 : ℝ) r₁ ⊆ Ico 0 1 := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hr₁_mem.2⟩
  obtain ⟨R, hR_mem, hR_eq⟩ :=
    intermediate_value_Icc hr₁_mem.1.le (hcont.mono hsub) ⟨hzero.le, hr₁_pos.le⟩
  have hR_pos : 0 < R := by
    rcases hR_mem.1.eq_or_lt with h0 | hp
    · rw [← h0] at hR_eq
      exact absurd hR_eq hzero.ne
    · exact hp
  have hR_Ioo : R ∈ Ioo (0 : ℝ) 1 := ⟨hR_pos, hR_mem.2.trans_lt hr₁_mem.2⟩
  refine ⟨R, ⟨hR_Ioo, hR_eq⟩, fun R' ⟨hR'_Ioo, hR'_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy R' R with hlt | rfl | hgt
  · exact absurd (hmono ⟨hR'_Ioo.1.le, hR'_Ioo.2⟩ ⟨hR_Ioo.1.le, hR_Ioo.2⟩ hlt)
      (by rw [hR'_eq, hR_eq]; exact lt_irrefl 0)
  · rfl
  · exact absurd (hmono ⟨hR_Ioo.1.le, hR_Ioo.2⟩ ⟨hR'_Ioo.1.le, hR'_Ioo.2⟩ hgt)
      (by rw [hR_eq, hR'_eq]; exact lt_irrefl 0)

/-- Specification of `bohrRadiusWAlpha N m α μ lam t`. -/
lemma bohrRadiusWAlpha_spec {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m)
    {α μ lam : ℝ} (hα : 0 ≤ α) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) (t : ℕ) :
    bohrRadiusWAlpha N m α μ lam t ∈ Ioo (0 : ℝ) 1 ∧
      phiWAlpha N m α μ lam t (bohrRadiusWAlpha N m α μ lam t) = 0 :=
  Classical.epsilon_spec (existsUnique_bohrRadiusWAlpha hN hm hα hμ hlam t).exists

/-- Termwise majorization of `S^f_{μ, λ, m, N}(z, r) - d_α` by
`phiWAlpha N m α μ lam ((N - 1) / 2) r` for `f = h + \overline{g} ∈ 𝒲⁰_ℋ(α)` and `2 ≤ N`. -/
lemma IsClassWAlpha.refinedBohrRogosinskiSum_sub_le_phiWAlpha {α μ lam : ℝ}
    (hα : 0 ≤ α) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) {h g : ℂ → ℂ} (hf : IsClassWAlpha α h g)
    {m N : ℕ} (hN : 2 ≤ N)
    {z : ℂ} {r : ℝ} (hz : z ∈ sphere (0 : ℂ) r) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    refinedBohrRogosinskiSum h g μ lam m N z r - lowerDistWAlpha α ≤
      phiWAlpha N m α μ lam ((N - 1) / 2) r := by
  set t : ℕ := (N - 1) / 2
  have hz_ball : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact hr1
  have hfz_pow : ‖harmonicMap h g z‖ ^ m ≤ (upperBoundWAlpha α r) ^ m := by
    have h1 := hf.norm_harmonicMap_le hα hz_ball
    rw [mem_sphere_zero_iff_norm.mp hz] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 m
  have hlin :
      (∑' k : ℕ, (‖taylorCoeffZero h (k + N)‖ + ‖taylorCoeffZero g (k + N)‖) * r ^ (k + N)) ≤
      ∑' k : ℕ, 2 / (α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ))) *
        r ^ (k + N) := by
    have hden_ge : ∀ k : ℕ,
        (1 : ℝ) ≤ α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ)) := by
      intro k
      have h1 := add_le_wAlpha_general_denom hα (by omega : 1 ≤ N) k
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hs_rhs : Summable (fun k : ℕ ↦
        2 / (α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ))) * r ^ (k + N)) := by
      refine Summable.of_nonneg_of_le (fun k ↦ by have := hden_ge k; positivity) (fun k ↦ ?_)
        ((summable_geometric_of_lt_one hr0 hr1).mul_left 2)
      have hdg := hden_ge k
      have hcoeff : 2 / (α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ))) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hpow : r ^ (k + N) ≤ r ^ k := pow_le_pow_of_le_one hr0 hr1.le (by omega)
      nlinarith [pow_nonneg hr0 (k + N)]
    have hterm : ∀ k : ℕ,
        (‖taylorCoeffZero h (k + N)‖ + ‖taylorCoeffZero g (k + N)‖) * r ^ (k + N) ≤
          2 / (α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ))) * r ^ (k + N) := by
      intro k
      have h2kN : 2 ≤ k + N := by omega
      have hc := hf.norm_taylorCoeffZero_add_le hα h2kN
      push_cast at hc
      gcongr
    exact Summable.tsum_le_tsum hterm
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm hs_rhs) hs_rhs
  have hquad_finite :
      (if t = 0 then (0 : ℝ)
       else μ * (r ^ N / (1 - r)) *
         ∑ n ∈ Finset.Icc 1 t, (‖taylorCoeffZero h n‖ + ‖taylorCoeffZero g n‖) ^ 2) ≤
      if t = 0 then (0 : ℝ)
      else μ * (r ^ N / (1 - r)) *
        (1 + 4 * ∑ n ∈ Finset.Icc 2 t, 1 / (α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ)) ^ 2) := by
    split_ifs with ht0
    · exact le_rfl
    · have ht1 : 1 ≤ t := by omega
      have hsplit := Finset.add_sum_erase (Finset.Icc 1 t)
        (fun n ↦ (‖taylorCoeffZero h n‖ + ‖taylorCoeffZero g n‖) ^ 2)
        (Finset.mem_Icc.mpr ⟨le_rfl, ht1⟩)
      have herase : (Finset.Icc 1 t).erase 1 = Finset.Icc 2 t := by
        ext n; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      rw [herase] at hsplit
      have hn1 : (‖taylorCoeffZero h 1‖ + ‖taylorCoeffZero g 1‖) ^ 2 = 1 := by
        simp [hf.1.taylorCoeffZero_fst_one, hf.1.taylorCoeffZero_snd_one]
      have hrest : ∑ n ∈ Finset.Icc 2 t, (‖taylorCoeffZero h n‖ + ‖taylorCoeffZero g n‖) ^ 2 ≤
          4 * ∑ n ∈ Finset.Icc 2 t, 1 / (α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have h2n : 2 ≤ n := (Finset.mem_Icc.mp hn).1
        have hc := hf.norm_taylorCoeffZero_add_le hα h2n
        calc (‖taylorCoeffZero h n‖ + ‖taylorCoeffZero g n‖) ^ 2
            ≤ (2 / (α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ))) ^ 2 := by gcongr
          _ = 4 * (1 / (α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ)) ^ 2) := by
              rw [div_pow]; ring
      have hsum_le : ∑ n ∈ Finset.Icc 1 t, (‖taylorCoeffZero h n‖ + ‖taylorCoeffZero g n‖) ^ 2 ≤
          1 + 4 * ∑ n ∈ Finset.Icc 2 t, 1 / (α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ)) ^ 2 := by
        linarith
      have hfac : 0 ≤ μ * (r ^ N / (1 - r)) :=
        mul_nonneg hμ (div_nonneg (pow_nonneg hr0 N) (by linarith))
      exact mul_le_mul_of_nonneg_left hsum_le hfac
  have hquad_tail :
      lam * (1 + r / (1 - r)) *
        (∑' k : ℕ, (‖taylorCoeffZero h (k + t + 1)‖ +
            ‖taylorCoeffZero g (k + t + 1)‖) ^ 2 * r ^ (2 * (k + t + 1))) ≤
      4 * lam * (1 + r / (1 - r)) *
        (∑' k : ℕ, r ^ (2 * (k + (t + 1))) /
          (α * ((k : ℝ) + ((t : ℝ) + 1)) ^ 2 + (1 - α) * ((k : ℝ) + ((t : ℝ) + 1))) ^ 2) := by
    have hs_rhs : Summable (fun k : ℕ ↦
        4 * (r ^ (2 * (k + (t + 1))) /
          (α * ((k : ℝ) + ((t : ℝ) + 1)) ^ 2 + (1 - α) * ((k : ℝ) + ((t : ℝ) + 1))) ^ 2)) := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
        (summable_pow_sq_div_wAlpha_denom_sq hα (by omega : 1 ≤ t + 1) hr0 hr1.le).mul_left 4
    have hterm : ∀ k : ℕ,
        (‖taylorCoeffZero h (k + t + 1)‖ +
            ‖taylorCoeffZero g (k + t + 1)‖) ^ 2 * r ^ (2 * (k + t + 1)) ≤
          4 * (r ^ (2 * (k + (t + 1))) /
            (α * ((k : ℝ) + ((t : ℝ) + 1)) ^ 2 + (1 - α) * ((k : ℝ) + ((t : ℝ) + 1))) ^ 2) := by
      intro k
      by_cases hkt : k + t + 1 = 1
      · have hk0 : k = 0 := by omega
        have ht0 : t = 0 := by omega
        rw [hk0, ht0]
        simp [hf.1.taylorCoeffZero_fst_one, hf.1.taylorCoeffZero_snd_one]
        nlinarith [sq_nonneg r]
      · have h2kt : 2 ≤ k + t + 1 := by omega
        have hc := hf.norm_taylorCoeffZero_add_le hα h2kt
        push_cast at hc
        rw [add_assoc (k : ℝ)] at hc
        have hidx : k + t + 1 = k + (t + 1) := by omega
        rw [hidx] at hc ⊢
        calc (‖taylorCoeffZero h (k + (t + 1))‖ +
                ‖taylorCoeffZero g (k + (t + 1))‖) ^ 2 * r ^ (2 * (k + (t + 1)))
            ≤ (2 / (α * ((k : ℝ) + ((t : ℝ) + 1)) ^ 2 +
                (1 - α) * ((k : ℝ) + ((t : ℝ) + 1)))) ^ 2 * r ^ (2 * (k + (t + 1))) := by gcongr
          _ = 4 * (r ^ (2 * (k + (t + 1))) /
                (α * ((k : ℝ) + ((t : ℝ) + 1)) ^ 2 +
                  (1 - α) * ((k : ℝ) + ((t : ℝ) + 1))) ^ 2) := by
              rw [div_pow]; ring
    have hts := Summable.tsum_le_tsum hterm
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm hs_rhs) hs_rhs
    rw [tsum_mul_left] at hts
    have hfac : 0 ≤ lam * (1 + r / (1 - r)) :=
      mul_nonneg hlam (add_nonneg zero_le_one (div_nonneg hr0 (by linarith)))
    calc lam * (1 + r / (1 - r)) *
            (∑' k : ℕ, (‖taylorCoeffZero h (k + t + 1)‖ +
                ‖taylorCoeffZero g (k + t + 1)‖) ^ 2 * r ^ (2 * (k + t + 1)))
        ≤ lam * (1 + r / (1 - r)) *
            (4 * ∑' k : ℕ, r ^ (2 * (k + (t + 1))) /
              (α * ((k : ℝ) + ((t : ℝ) + 1)) ^ 2 + (1 - α) * ((k : ℝ) + ((t : ℝ) + 1))) ^ 2) :=
          mul_le_mul_of_nonneg_left hts hfac
      _ = 4 * lam * (1 + r / (1 - r)) *
            (∑' k : ℕ, r ^ (2 * (k + (t + 1))) /
              (α * ((k : ℝ) + ((t : ℝ) + 1)) ^ 2 + (1 - α) * ((k : ℝ) + ((t : ℝ) + 1))) ^ 2) := by
          ring
  rw [refinedBohrRogosinskiSum_def]
  dsimp only
  change ‖harmonicMap h g z‖ ^ m +
      (∑' k : ℕ, (‖taylorCoeffZero h (k + N)‖ + ‖taylorCoeffZero g (k + N)‖) * r ^ (k + N)) +
      μ * (if t = 0 then (0 : ℝ) else 1) *
        (∑ n ∈ Finset.Icc 1 t, (‖taylorCoeffZero h n‖ + ‖taylorCoeffZero g n‖) ^ 2) *
        (r ^ N / (1 - r)) +
      lam * (1 + r / (1 - r)) *
        (∑' k : ℕ, (‖taylorCoeffZero h (k + t + 1)‖ +
          ‖taylorCoeffZero g (k + t + 1)‖) ^ 2 * r ^ (2 * (k + t + 1))) -
      lowerDistWAlpha α ≤ phiWAlpha N m α μ lam t r
  have hmu_rew :
      μ * (if t = 0 then (0 : ℝ) else 1) *
        (∑ n ∈ Finset.Icc 1 t, (‖taylorCoeffZero h n‖ + ‖taylorCoeffZero g n‖) ^ 2) *
        (r ^ N / (1 - r)) =
      if t = 0 then (0 : ℝ)
      else μ * (r ^ N / (1 - r)) *
        ∑ n ∈ Finset.Icc 1 t, (‖taylorCoeffZero h n‖ + ‖taylorCoeffZero g n‖) ^ 2 := by
    split_ifs <;> ring
  rw [hmu_rew]
  unfold phiWAlpha
  linarith

/-- **Theorem 2.3**: For every
$f = h + \overline{g} \in \mathcal{W}^0_{\mathcal{H}}(\alpha)$ with $0 \le \alpha < 1$,
$\mu, \lambda \ge 0$, $1 \le m$, and $N \ge 2$ (with $t = \lfloor (N - 1)/2 \rfloor$),
$$S^f_{\mu, \lambda, m, N}(z, r) \le d(f(0), \partial f(\mathbb{D}))$$
for all $|z| = r \le R^{m, N, t}_{3, \mu, \lambda}(\alpha)$. -/
theorem refinedBohrRogosinskiSum_le_of_isClassWAlpha {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) {m N : ℕ} (hm : 1 ≤ m) (hN : 2 ≤ N)
    {h g : ℂ → ℂ} (hf : IsClassWAlpha α h g)
    {z : ℂ} {r : ℝ} (hz : z ∈ sphere (0 : ℂ) r) (hr0 : 0 ≤ r)
    (hrR : r ≤ bohrRadiusWAlpha N m α μ lam ((N - 1) / 2)) :
    refinedBohrRogosinskiSum h g μ lam m N z r ≤ boundaryDistAtZero (harmonicMap h g) := by
  have hspec := bohrRadiusWAlpha_spec hN hm hα0 hμ hlam ((N - 1) / 2)
  have hr1 : r < 1 := hrR.trans_lt hspec.1.2
  have hle0 := (nonpos_and_pos_of_strictMono_root
    (strictMonoOn_phiWAlpha hN hm hα0 hμ hlam ((N - 1) / 2)) hspec.1 hspec.2).1 r ⟨hr0, hrR⟩
  have hdom := hf.refinedBohrRogosinskiSum_sub_le_phiWAlpha (m := m) hα0 hμ hlam hN hz hr0 hr1
  have hdist := hf.boundaryDistAtZero_ge hα0 hα1
  linarith

end Theorem23

end Papers.arxiv_2212_05710
