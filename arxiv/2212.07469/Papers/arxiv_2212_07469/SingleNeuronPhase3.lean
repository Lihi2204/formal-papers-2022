module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Sébastien Bubeck, Sinho
   Chewi, Yin Tat Lee, Felipe Suarez, Yi Zhang, "Learning threshold neurons via the "edge of
   stability"", arXiv:2212.07469 (v2), https://arxiv.org/abs/2212.07469v2. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2212_07469.Losses
public import Papers.arxiv_2212_07469.SingleNeuronBasic
public import Papers.arxiv_2212_07469.SingleNeuronCrossing

/-!
# Single-Neuron Linear Network: Phase 3 Convergence and $\beta = \top$ Edge of Stability

Formalization in Lean with standard Lean axioms of the basic Phase 3 convergence analysis
after crossing $y_t^2 < 2/\eta$ and the $\beta = \top$ edge-of-stability theorem.

## Main declarations

- `singleNeuron_phase3_from_post`, `singleNeuron_phase3`: Phase 3 convergence analysis from the
  post-crossing iterate and the repaired crossing bound including the pre-jump contribution
  $2\eta s_{t_{\mathrm{cr}}-1}^2$.
- `singleNeuron_eos_top`: edge-of-stability theorem for $\beta = \top$.

## Source correspondence

`main_neurips.tex` (`arXiv:2212.07469v2`, Section C.2):
- Proposition 1: `singleNeuron_phase3_from_post`, `singleNeuron_phase3`.
- Theorem 2 ($\beta = +\infty$): `singleNeuron_eos_top`.

## Formalization Notes

4. `main_neurips.tex` (`arXiv:2212.07469v2`, Proposition 1, line 1186): the statement of
   Proposition 1 omits the pre-jump contribution $\rho_{t_{\mathrm{cr}}}/\eta =
   2/\eta - y_{t_{\mathrm{cr}}}^2 \le 2\eta s_{t_{\mathrm{cr}}-1}^2$ from
   Lemma 8. `singleNeuron_phase3` retains the full lower bound including
   $-2\eta s_{t_{\mathrm{cr}}-1}^2$; see `SingleNeuronRefined.lean` for explicit counterexamples
   when that pre-jump term is omitted.
-/

public section

noncomputable section

open Filter InnerProductSpace Module Real Set
open scoped ContDiff Topology

namespace Papers.arxiv_2212_07469

/-! ### Phase 3 Convergence Analysis and $\beta = \top$ Edge of Stability -/

section Phase3Basic

private lemma abs_gdStepX_eq'' {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] (η x y : ℝ) :
    |gdStepX ℓ η x y| = abs (|x| - η * deriv ℓ (|x| * y) * y) := by
  rw [gdStepX_def]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx]
    have heq : x - η * deriv ℓ (x * y) * y = -(-x - η * deriv ℓ (-x * y) * y) := by
      have hneg : x * y = -(-x * y) := by ring
      rw [hneg, even_deriv_odd]
      ring
    rw [heq, abs_neg]

private lemma sum_geom_le_inv'' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, r ^ j ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hgeom : (∑ j ∈ Finset.range k, r ^ j) * (1 - r) = 1 - r ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  have hrk : 0 ≤ r ^ k := pow_nonneg hr0 k
  rw [le_div_iff₀ h1r]
  linarith

private lemma phase3_sum_sq_bound {η x_t₀ r : ℝ} (hη₀ : 0 ≤ η) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (g : ℕ → ℝ) (k : ℕ) (hg : ∀ j < k, |g j| ≤ r ^ j * |x_t₀|) :
    ∑ j ∈ Finset.range k, η * g j ^ 2 ≤ η * x_t₀ ^ 2 / (1 - r) := by
  have hterm : ∀ j ∈ Finset.range k, η * g j ^ 2 ≤ (η * x_t₀ ^ 2) * r ^ j := by
    intro j hj
    have hxj := hg j (Finset.mem_range.mp hj)
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hxj 2
    rw [sq_abs, mul_pow, sq_abs, ← pow_mul, mul_comm j 2, pow_mul] at h1
    have hp2 : (r ^ 2) ^ j ≤ r ^ j :=
      pow_le_pow_left₀ (sq_nonneg r) (by nlinarith only [hr0, hr1]) j
    have hx_sq : g j ^ 2 ≤ r ^ j * x_t₀ ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_right hp2 (sq_nonneg _))
    calc
      η * g j ^ 2 ≤ η * (r ^ j * x_t₀ ^ 2) := mul_le_mul_of_nonneg_left hx_sq hη₀
      _ = (η * x_t₀ ^ 2) * r ^ j := by ring
  have hsum1 : ∑ j ∈ Finset.range k, η * g j ^ 2 ≤
      (η * x_t₀ ^ 2) * ∑ j ∈ Finset.range k, r ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hgeom := sum_geom_le_inv'' hr0 hr1 k
  have h2 := mul_le_mul_of_nonneg_left hgeom (mul_nonneg hη₀ (sq_nonneg x_t₀))
  exact hsum1.trans (h2.trans_eq (mul_one_div _ _))

private lemma phase3_step_bounds {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {β : WithTop ℝ}
    (hβ : HasOriginRate ℓ β) {η x y M ε₀ c₀ : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hy_pos : 0 < y) (hxy : |x| < y)
    (hM : 0 < M) (hs_le : |x * y| ≤ M)
    (hε₀ : 0 < ε₀) (hlin : ∀ s, |s| < ε₀ → (1 / 2 : ℝ) * |s| ≤ |deriv ℓ s|)
    (_hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ 1 / 2) (hc₀_M : c₀ ≤ deriv ℓ ε₀ / (2 * M))
    (hy_lb : 1 / η ≤ y ^ 2) (hy_ub : y ^ 2 ≤ 2 / η) :
    |gdStepX ℓ η x y| ≤ (1 - c₀ * (2 - η * y ^ 2)) * |x| ∧
      |gdStepX ℓ η x y| ≤ |x| ∧
      |gdStepX ℓ η x y * gdStepY ℓ η x y| ≤ |x * y| ∧
      (2 - η * gdStepY ℓ η x y ^ 2) ≤ (2 - η * y ^ 2) + 4 * η * x ^ 2 := by
  set u := |x|
  set ρ := 2 - η * y ^ 2
  have hηy2_ge1 : 1 ≤ η * y ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hy_lb hη₀.le
    rwa [mul_one_div_cancel hη₀.ne'] at h1
  have hηy2_le2 : η * y ^ 2 ≤ 2 := by
    have h1 := (le_div_iff₀ hη₀).mp hy_ub
    linarith
  have hρ_nn : 0 ≤ ρ := by dsimp [ρ]; linarith
  have hρ_le1 : ρ ≤ 1 := by dsimp [ρ]; linarith
  have hx_con : |gdStepX ℓ η x y| ≤ (1 - c₀ * ρ) * u := by
    rw [abs_gdStepX_eq'']
    rcases eq_or_lt_of_le (abs_nonneg x) with hu0 | hu_pos
    · have hx0 : |x| = 0 := hu0.symm
      simp [u, hx0, deriv_zero_eq_zero]
    · set s := u * y
      have hs_pos : 0 < s := mul_pos hu_pos hy_pos
      have hs_le_M : s ≤ M := by
        have heq : s = |x * y| := by dsimp [s, u]; rw [abs_mul, abs_of_pos hy_pos]
        rwa [heq]
      have hd_le : deriv ℓ s ≤ s := by
        have h1 := abs_deriv_le_abs_of_hasOriginRate hβ s
        rwa [abs_of_nonneg (deriv_nonneg_of_nonneg hs_pos.le), abs_of_pos hs_pos] at h1
      have hlower : -((1 - c₀ * ρ) * u) ≤ u - η * deriv ℓ s * y := by
        have h1 : η * deriv ℓ s * y ≤ (2 - ρ) * u := by
          have ha : η * deriv ℓ s * y ≤ η * y ^ 2 * u := by
            calc
              η * deriv ℓ s * y ≤ η * (u * y) * y := by gcongr
              _ = η * y ^ 2 * u := by ring
          have hb : η * y ^ 2 = 2 - ρ := by dsimp [ρ]; ring
          rwa [hb] at ha
        have hrate : -(1 - c₀ * ρ) ≤ 1 - (2 - ρ) := by nlinarith [hc₀_le, hρ_nn]
        linarith [mul_le_mul_of_nonneg_right hrate hu_pos.le]
      have hupper : u - η * deriv ℓ s * y ≤ (1 - c₀ * ρ) * u := by
        by_cases hse : s < ε₀
        · have hd_ge : (1 / 2 : ℝ) * s ≤ deriv ℓ s := by
            have h1 := hlin s (by rwa [abs_of_pos hs_pos])
            rwa [abs_of_pos hs_pos, abs_of_nonneg (deriv_nonneg_of_nonneg hs_pos.le)] at h1
          have hstep : (1 / 2 : ℝ) * u ≤ η * deriv ℓ s * y := by
            calc
              (1 / 2 : ℝ) * u ≤ (1 / 2 : ℝ) * (η * y ^ 2) * u := by nlinarith
              _ = η * ((1 / 2 : ℝ) * s) * y := by dsimp [s]; ring
              _ ≤ η * deriv ℓ s * y := by gcongr
          have hrate : 1 / 2 ≤ 1 - c₀ * ρ := by nlinarith [hc₀_le, hρ_nn, hρ_le1]
          linarith [mul_le_mul_of_nonneg_right hrate hu_pos.le]
        · push Not at hse
          have hd_ge : deriv ℓ ε₀ ≤ deriv ℓ s := monotone_deriv hse
          have hy_ge_u : u / (η * M) ≤ y := by
            have h1 : u / M ≤ 1 / y := by
              rw [div_le_div_iff₀ hM hy_pos]
              linarith
            have h2 : (1 / η) * (u / M) ≤ y ^ 2 * (1 / y) :=
              mul_le_mul hy_lb h1 (div_nonneg hu_pos.le hM.le) (sq_nonneg y)
            have h3 : y ^ 2 * (1 / y) = y := by field_simp [hy_pos.ne']
            have h4 : (1 / η) * (u / M) = u / (η * M) := by ring
            linarith
          have hstep : (deriv ℓ ε₀ / M) * u ≤ η * deriv ℓ s * y := by
            calc
              (deriv ℓ ε₀ / M) * u = η * deriv ℓ ε₀ * (u / (η * M)) := by
                field_simp [hη₀.ne', hM.ne']
              _ ≤ η * deriv ℓ s * y :=
                mul_le_mul (mul_le_mul_of_nonneg_left hd_ge hη₀.le) hy_ge_u
                  (div_nonneg hu_pos.le (mul_pos hη₀ hM).le)
                  (mul_nonneg hη₀.le (deriv_nonneg_of_nonneg hs_pos.le))
          have hrate : c₀ * ρ ≤ deriv ℓ ε₀ / M := by
            have hc1 : c₀ * ρ ≤ c₀ := mul_le_of_le_one_right (by linarith) hρ_le1
            have hc2 : c₀ ≤ deriv ℓ ε₀ / M := hc₀_M.trans (by
              have hd_pos : 0 < deriv ℓ ε₀ := deriv_pos_of_pos hε₀
              rw [div_le_div_iff₀ (mul_pos two_pos hM) hM]
              linarith [mul_pos hd_pos hM])
            exact hc1.trans hc2
          linarith [mul_le_mul_of_nonneg_right hrate hu_pos.le]
      exact abs_le.mpr ⟨hlower, hupper⟩
  have hx_mono : |gdStepX ℓ η x y| ≤ u :=
    hx_con.trans (mul_le_of_le_one_left (abs_nonneg x) (by nlinarith [_hc₀, hρ_nn]))
  have hy_step_le : gdStepY ℓ η x y ≤ y := by
    rw [gdStepY_def]
    have hmul_nn : 0 ≤ deriv ℓ (x * y) * (x * y) := deriv_mul_nonneg (x * y)
    have hpx_nn : 0 ≤ deriv ℓ (x * y) * x :=
      nonneg_of_mul_nonneg_right (by linarith : 0 ≤ y * (deriv ℓ (x * y) * x)) hy_pos
    linarith [mul_nonneg hη₀.le hpx_nn]
  have hy_step_pos : 0 < gdStepY ℓ η x y := by
    have hmul_nn : 0 ≤ deriv ℓ (x * y) * (x * y) := deriv_mul_nonneg (x * y)
    have hp_abs : |deriv ℓ (x * y)| ≤ 1 := abs_deriv_le_one (x * y)
    have h1 : deriv ℓ (x * y) * (x * y) ≤ u * y := by
      calc
        deriv ℓ (x * y) * (x * y) ≤ |deriv ℓ (x * y) * (x * y)| := le_abs_self _
        _ = |deriv ℓ (x * y)| * (u * y) := by rw [abs_mul, abs_mul, abs_of_pos hy_pos]
        _ ≤ 1 * (u * y) := mul_le_mul_of_nonneg_right hp_abs (mul_nonneg (abs_nonneg x) hy_pos.le)
        _ = u * y := one_mul _
    have h2 : u * y < y ^ 2 := by rw [sq]; exact mul_lt_mul_of_pos_right hxy hy_pos
    have h3 : η * (deriv ℓ (x * y) * (x * y)) ≤ 1 * (deriv ℓ (x * y) * (x * y)) :=
      mul_le_mul_of_nonneg_right hη₁.le hmul_nn
    have hyprod : 0 < y * gdStepY ℓ η x y := by rw [gdStepY_def]; linarith
    exact pos_of_mul_pos_right hyprod hy_pos.le
  have hs_mono : |gdStepX ℓ η x y * gdStepY ℓ η x y| ≤ |x * y| := by
    rw [abs_mul, abs_mul, abs_of_pos hy_step_pos, abs_of_pos hy_pos]
    exact mul_le_mul hx_mono hy_step_le hy_step_pos.le (abs_nonneg x)
  have hρ_step : 2 - η * gdStepY ℓ η x y ^ 2 ≤ ρ + 4 * η * x ^ 2 := by
    have hmul_le : deriv ℓ (x * y) * (x * y) ≤ (x * y) ^ 2 := by
      have habs := abs_deriv_le_abs_of_hasOriginRate hβ (x * y)
      calc
        deriv ℓ (x * y) * (x * y) ≤ |deriv ℓ (x * y) * (x * y)| := le_abs_self _
        _ = |deriv ℓ (x * y)| * |x * y| := abs_mul _ _
        _ ≤ |x * y| * |x * y| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
        _ = (x * y) ^ 2 := by rw [← sq, sq_abs]
    have hsq : gdStepY ℓ η x y ^ 2 =
        y ^ 2 - 2 * η * (deriv ℓ (x * y) * (x * y)) + η ^ 2 * deriv ℓ (x * y) ^ 2 * x ^ 2 := by
      rw [gdStepY_def]; ring
    have hge : y ^ 2 - 2 * η * (x * y) ^ 2 ≤ gdStepY ℓ η x y ^ 2 := by
      rw [hsq]
      have h1 : 2 * η * (deriv ℓ (x * y) * (x * y)) ≤ 2 * η * (x * y) ^ 2 :=
        mul_le_mul_of_nonneg_left hmul_le (by linarith)
      have h2 : 0 ≤ η ^ 2 * deriv ℓ (x * y) ^ 2 * x ^ 2 := by positivity
      linarith
    have hη_ge : η * y ^ 2 - 2 * η ^ 2 * x ^ 2 * y ^ 2 ≤ η * gdStepY ℓ η x y ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hge hη₀.le
      linarith
    have h4 : 2 * η ^ 2 * x ^ 2 * y ^ 2 ≤ 4 * η * x ^ 2 := by
      have heq : 2 * η ^ 2 * x ^ 2 * y ^ 2 = (2 * η * x ^ 2) * (η * y ^ 2) := by ring
      rw [heq]
      calc
        (2 * η * x ^ 2) * (η * y ^ 2) ≤ (2 * η * x ^ 2) * 2 :=
            mul_le_mul_of_nonneg_left hηy2_le2 (by positivity)
        _ = 4 * η * x ^ 2 := by ring
    dsimp [ρ]
    linarith
  exact ⟨hx_con, hx_mono, hs_mono, hρ_step⟩

private lemma phase3_rho_trajectory_bound {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {β : WithTop ℝ}
    (hβ : HasOriginRate ℓ β) {η x₀ y₀ M ε₀ c₀ : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hxy : |x₀| < y₀) (hM : 0 < M)
    (hε₀ : 0 < ε₀) (hlin : ∀ s, |s| < ε₀ → (1 / 2 : ℝ) * |s| ≤ |deriv ℓ s|)
    (hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ 1 / 2) (hc₀_M : c₀ ≤ deriv ℓ ε₀ / (2 * M))
    {t_star : ℕ} (hy_lt : gdY ℓ η x₀ y₀ t_star ^ 2 < 2 / η)
    (hy_ge : (3 / 2 : ℝ) / η ≤ gdY ℓ η x₀ y₀ t_star ^ 2)
    (hs_star : |gdX ℓ η x₀ y₀ t_star * gdY ℓ η x₀ y₀ t_star| ≤ M)
    (hη_small : (5 + 3 / c₀) * M * η ≤ 1 / 2) :
    ∀ k : ℕ,
      1 / η ≤ gdY ℓ η x₀ y₀ (t_star + k) ^ 2 ∧
      2 - η * gdY ℓ η x₀ y₀ (t_star + k) ^ 2 ≤
        (2 - η * gdY ℓ η x₀ y₀ t_star ^ 2) +
          (5 + 3 / c₀) * η * |gdX ℓ η x₀ y₀ t_star * gdY ℓ η x₀ y₀ t_star| ∧
      |gdX ℓ η x₀ y₀ (t_star + k + 1)| ≤ |gdX ℓ η x₀ y₀ (t_star + k)| ∧
      |gdX ℓ η x₀ y₀ (t_star + k + 1) * gdY ℓ η x₀ y₀ (t_star + k + 1)| ≤
        |gdX ℓ η x₀ y₀ (t_star + k) * gdY ℓ η x₀ y₀ (t_star + k)| := by
  classical
  have hprop (t : ℕ) := gdY_pos_and_abs_gdX_lt (ℓ := ℓ) hη₀ hη₁ hxy t
  have hy_anti : Antitone (gdY ℓ η x₀ y₀) := gdY_antitone hη₀ hη₁ hxy
  set x : ℕ → ℝ := fun k ↦ gdX ℓ η x₀ y₀ (t_star + k)
  set y : ℕ → ℝ := fun k ↦ gdY ℓ η x₀ y₀ (t_star + k)
  set ρ : ℕ → ℝ := fun k ↦ 2 - η * y k ^ 2
  set s₀ : ℝ := |x 0 * y 0|
  have hy_ub_k : ∀ k : ℕ, y k ^ 2 ≤ 2 / η := fun k ↦ by
    have h1 : y k ≤ y 0 := hy_anti (Nat.le_add_right t_star k)
    exact (pow_le_pow_left₀ (hprop (t_star + k)).1.le h1 2).trans hy_lt.le
  have hρ0_le_half : ρ 0 ≤ 1 / 2 := by
    have h1 := (div_le_iff₀ hη₀).mp hy_ge
    dsimp [ρ, y]; linarith
  have hs0_le_M : s₀ ≤ M := by simpa [s₀, x, y] using hs_star
  have h4ηx0_sq : 4 * η * x 0 ^ 2 ≤ 3 * η ^ 2 * s₀ ^ 2 := by
    have hy0_ge1 : (3 / 2 : ℝ) ≤ η * y 0 ^ 2 := by
      have h1 := (div_le_iff₀ hη₀).mp hy_ge
      linarith
    have hid : (η * y 0 ^ 2) * (4 * η * x 0 ^ 2) = 4 * η ^ 2 * s₀ ^ 2 := by
      dsimp [s₀]
      rw [sq_abs, mul_pow]
      ring
    have hle1 : (3 / 2 : ℝ) * (4 * η * x 0 ^ 2) ≤ (η * y 0 ^ 2) * (4 * η * x 0 ^ 2) :=
      mul_le_mul_of_nonneg_right hy0_ge1 (by positivity)
    linarith [sq_nonneg (η * s₀)]
  have hηs0_le1 : η * s₀ ≤ 1 := by
    have h5 : (1 : ℝ) ≤ 5 + 3 / c₀ := by
      have hpos : 0 ≤ 3 / c₀ := by positivity
      linarith
    have h1 : η * s₀ ≤ η * M := mul_le_mul_of_nonneg_left hs0_le_M hη₀.le
    nlinarith
  have hηx0_sq : 4 * η * x 0 ^ 2 ≤ 4 * η * s₀ := by
    have h1 : 3 * η ^ 2 * s₀ ^ 2 = 3 * (η * s₀) * (η * s₀) := by ring
    have h2 : 3 * (η * s₀) * (η * s₀) ≤ 4 * 1 * (η * s₀) := by
      nlinarith [mul_nonneg hη₀.le (abs_nonneg (x 0 * y 0))]
    linarith
  have hρ_mono : ∀ a b : ℕ, a ≤ b → ρ a ≤ ρ b := fun a b hab ↦ by
    have hy_ab : y b ≤ y a := hy_anti (Nat.add_le_add_left hab t_star)
    have hsq : y b ^ 2 ≤ y a ^ 2 :=
      pow_le_pow_left₀ (hprop (t_star + b)).1.le hy_ab 2
    dsimp [ρ]
    nlinarith
  have hmain : ∀ K : ℕ,
      1 / η ≤ y K ^ 2 ∧
      ρ K ≤ ρ 0 + (5 + 3 / c₀) * η * s₀ ∧
      |x K| ≤ |x 0| ∧
      |x K * y K| ≤ s₀ := by
    intro K
    induction K using Nat.strongRecOn with
    | ind K ih =>
      cases K with
      | zero =>
        have hy0_1 : 1 / η ≤ y 0 ^ 2 :=
          (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 3 / 2) hη₀.le).trans hy_ge
        have hadd_nn : 0 ≤ (5 + 3 / c₀) * η * s₀ := by positivity
        exact ⟨hy0_1, by linarith, le_rfl, le_rfl⟩
      | succ m =>
        have hstep_j : ∀ j ≤ m,
            |x (j + 1)| ≤ (1 - c₀ * ρ j) * |x j| ∧
            |x (j + 1)| ≤ |x j| ∧
            |x (j + 1) * y (j + 1)| ≤ |x j * y j| ∧
            ρ (j + 1) ≤ ρ j + 4 * η * x j ^ 2 := fun j hjm ↦ by
          have ihj := ih j (Nat.lt_succ_of_le hjm)
          have hst := phase3_step_bounds hβ hη₀ hη₁ (hprop (t_star + j)).1
            (hprop (t_star + j)).2.1 hM (ihj.2.2.2.trans hs0_le_M) hε₀ hlin
            hc₀ hc₀_le hc₀_M ihj.1 (hy_ub_k j)
          simpa only [x, y, ρ, ← Nat.add_assoc, gdX_succ, gdY_succ] using hst
        have hxm1 : |x (m + 1)| ≤ |x 0| :=
          (hstep_j m le_rfl).2.1.trans (ih m (Nat.lt_succ_self m)).2.2.1
        have hsm1 : |x (m + 1) * y (m + 1)| ≤ s₀ :=
          (hstep_j m le_rfl).2.2.1.trans (ih m (Nat.lt_succ_self m)).2.2.2
        have hρ_m1 : ρ (m + 1) ≤ ρ 0 + (5 + 3 / c₀) * η * s₀ := by
          rcases eq_or_lt_of_le (abs_nonneg (x 0 * y 0)) with hs0_eq | hs0_pos
          · have hx0_zero : x 0 = 0 := by
              have hmul0 : x 0 * y 0 = 0 := abs_eq_zero.mp hs0_eq.symm
              exact (mul_eq_zero.mp hmul0).resolve_right (hprop (t_star + 0)).1.ne'
            have hxj_zero : ∀ j ≤ m + 1, x j = 0 := by
              intro j hj
              induction j with
              | zero => exact hx0_zero
              | succ j ihj =>
                have hle := (hstep_j j (Nat.le_of_succ_le_succ hj)).2.1
                rw [ihj (Nat.le_of_succ_le hj), abs_zero] at hle
                exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
            have hρ_const : ∀ j ≤ m + 1, ρ j ≤ ρ 0 := by
              intro j hj
              induction j with
              | zero => exact le_rfl
              | succ j ihj =>
                have hr := (hstep_j j (Nat.le_of_succ_le_succ hj)).2.2.2
                rw [hxj_zero j (Nat.le_of_succ_le hj)] at hr
                have hr' : ρ (j + 1) ≤ ρ j := by simpa using hr
                exact hr'.trans (ihj (Nat.le_of_succ_le hj))
            have hadd_nn : 0 ≤ (5 + 3 / c₀) * η * s₀ := by positivity
            linarith [hρ_const (m + 1) le_rfl]
          · set q : ℝ := η * s₀
            have hq_pos : 0 < q := mul_pos hη₀ hs0_pos
            by_cases hcross_q : ∃ j ≤ m + 1, ρ 0 + q ≤ ρ j
            · let j₀ := Nat.find hcross_q
              have hj₀_spec := Nat.find_spec hcross_q
              have hj₀_le : j₀ ≤ m + 1 := hj₀_spec.1
              have hj₀_ge : ρ 0 + q ≤ ρ j₀ := hj₀_spec.2
              have hj₀_pos : 0 < j₀ := by
                by_contra h0
                have h0' : j₀ = 0 := Nat.eq_zero_of_not_pos h0
                rw [h0'] at hj₀_ge
                linarith
              have hj₀_ub : ρ j₀ ≤ ρ 0 + 5 * q := by
                obtain ⟨u, hu_eq⟩ := Nat.exists_eq_succ_of_ne_zero hj₀_pos.ne'
                have hu_lt : u < j₀ := hu_eq ▸ Nat.lt_succ_self u
                have hu_not := Nat.find_min hcross_q hu_lt
                push Not at hu_not
                have hu_rho : ρ u < ρ 0 + q := hu_not (by omega)
                have hu_step := (hstep_j u (by omega)).2.2.2
                rw [show u + 1 = j₀ from hu_eq.symm] at hu_step
                have hxu_sq : x u ^ 2 ≤ x 0 ^ 2 := by
                  have hxu := (ih u (Nat.lt_of_lt_of_le hu_lt hj₀_le)).2.2.1
                  have hxu2 := pow_le_pow_left₀ (abs_nonneg _) hxu 2
                  rwa [sq_abs, sq_abs] at hxu2
                have h4xu : 4 * η * x u ^ 2 ≤ 4 * η * x 0 ^ 2 :=
                  mul_le_mul_of_nonneg_left hxu_sq (by positivity)
                have hq_eq : q = η * s₀ := rfl
                linarith
              have hq_le1 : c₀ * q ≤ 1 := by
                have h1 : (5 + 3 / c₀) * q ≤ 1 / 2 := by
                  dsimp [q]
                  calc
                    (5 + 3 / c₀) * (η * s₀) ≤ (5 + 3 / c₀) * (η * M) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left hs0_le_M hη₀.le) (by positivity)
                    _ = (5 + 3 / c₀) * M * η := by ring
                    _ ≤ 1 / 2 := hη_small
                have h2 : 5 * c₀ * q + 3 * q ≤ c₀ / 2 := by
                  have hmul := mul_le_mul_of_nonneg_left h1 hc₀.le
                  have heq : c₀ * ((5 + 3 / c₀) * q) = 5 * c₀ * q + 3 * q := by
                    field_simp [hc₀.ne']
                  linarith
                nlinarith [hc₀_le, hq_pos]
              set r_q : ℝ := 1 - c₀ * q
              have hr_q_nn : 0 ≤ r_q := by dsimp [r_q]; linarith
              have hr_q_lt1 : r_q < 1 := by dsimp [r_q]; linarith [mul_pos hc₀ hq_pos]
              obtain ⟨d, hd_eq⟩ := Nat.exists_eq_add_of_le hj₀_le
              have hx_decay_post : ∀ l ≤ d, |x (j₀ + l)| ≤ r_q ^ l * |x j₀| := by
                intro l hl
                induction l with
                | zero => simp
                | succ l ihl =>
                  have hlt_m : j₀ + l ≤ m := by omega
                  have hcon := (hstep_j (j₀ + l) hlt_m).1
                  have hρ_ge_q : q ≤ ρ (j₀ + l) := by
                    have hmon := hρ_mono j₀ (j₀ + l) (Nat.le_add_right j₀ l)
                    have hρ0_nn : 0 ≤ ρ 0 := by
                      have h1 := (le_div_iff₀ hη₀).mp hy_lt.le
                      dsimp [ρ, y]; linarith
                    linarith
                  have hfac : 1 - c₀ * ρ (j₀ + l) ≤ r_q := by
                    dsimp [r_q]
                    nlinarith
                  rw [Nat.add_succ, pow_succ', mul_assoc]
                  exact hcon.trans ((mul_le_mul_of_nonneg_right hfac (abs_nonneg _)).trans
                    (mul_le_mul_of_nonneg_left (ihl (Nat.le_of_succ_le hl)) hr_q_nn))
              have hρ_tele : ∀ l ≤ d,
                  ρ (j₀ + l) ≤ ρ j₀ + ∑ i ∈ Finset.range l, 4 * η * x (j₀ + i) ^ 2 := by
                intro l hl
                induction l with
                | zero => simp
                | succ l ihl =>
                  have hlt_m : j₀ + l ≤ m := by omega
                  have hst := (hstep_j (j₀ + l) hlt_m).2.2.2
                  have prev := ihl (Nat.le_of_succ_le hl)
                  rw [Finset.sum_range_succ, Nat.add_succ]
                  linarith
              have hsum_sq := phase3_sum_sq_bound (by positivity : 0 ≤ 4 * η) hr_q_nn hr_q_lt1
                (fun l ↦ x (j₀ + l)) d (fun l hl ↦ hx_decay_post l hl.le)
              have hxj0_sq : 4 * η * x j₀ ^ 2 ≤ 3 * q ^ 2 := by
                have hxj0 : |x j₀| ≤ |x 0| := by
                  rcases eq_or_lt_of_le hj₀_le with heq_m1 | hlt_m1
                  · rw [heq_m1]; exact hxm1
                  · exact (ih j₀ hlt_m1).2.2.1
                have hsq : x j₀ ^ 2 ≤ x 0 ^ 2 := by
                  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hxj0 2
                have h1 := (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 * η)).trans
                  h4ηx0_sq
                have heq : 3 * η ^ 2 * s₀ ^ 2 = 3 * q ^ 2 := by dsimp [q]; ring
                linarith
              have htail_ub : 4 * η * x j₀ ^ 2 / (1 - r_q) ≤ (3 / c₀) * q := by
                have h1r : 1 - r_q = c₀ * q := by dsimp [r_q]; ring
                rw [h1r]
                calc
                  4 * η * x j₀ ^ 2 / (c₀ * q) ≤ (3 * q ^ 2) / (c₀ * q) :=
                      div_le_div_of_nonneg_right hxj0_sq (mul_pos hc₀ hq_pos).le
                  _ = (3 / c₀) * q := by field_simp [hc₀.ne', hq_pos.ne']
              have hρ_d := hρ_tele d le_rfl
              rw [← hd_eq] at hρ_d
              have htot : ρ (m + 1) ≤ ρ 0 + 5 * q + (3 / c₀) * q := by linarith
              have heq_rhs : (5 + 3 / c₀) * η * s₀ = 5 * q + (3 / c₀) * q := by
                dsimp [q]; ring
              linarith
            · push Not at hcross_q
              have hlt_q := hcross_q (m + 1) le_rfl
              have hq_le : q ≤ (5 + 3 / c₀) * η * s₀ := by
                dsimp [q]
                have hge1 : (1 : ℝ) ≤ 5 + 3 / c₀ := by
                  have : 0 ≤ 3 / c₀ := by positivity
                  linarith
                nlinarith [mul_nonneg hη₀.le hs0_pos.le]
              linarith
        have hy_m1 : 1 / η ≤ y (m + 1) ^ 2 := by
          have hadd_le : (5 + 3 / c₀) * η * s₀ ≤ 1 / 2 := by
            calc
              (5 + 3 / c₀) * η * s₀ ≤ (5 + 3 / c₀) * η * M :=
                mul_le_mul_of_nonneg_left hs0_le_M (by positivity)
              _ = (5 + 3 / c₀) * M * η := by ring
              _ ≤ 1 / 2 := hη_small
          have hρ_le1 : ρ (m + 1) ≤ 1 := by linarith
          have hηy2 : 1 ≤ η * y (m + 1) ^ 2 := by dsimp [ρ] at hρ_le1; linarith
          rwa [div_le_iff₀ hη₀, mul_comm]
        exact ⟨hy_m1, hρ_m1, hxm1, hsm1⟩
  intro k
  have hk := hmain k
  have hst := phase3_step_bounds hβ hη₀ hη₁ (hprop (t_star + k)).1
    (hprop (t_star + k)).2.1 hM (hk.2.2.2.trans hs0_le_M) hε₀ hlin
    hc₀ hc₀_le hc₀_M hk.1 (hy_ub_k k)
  exact ⟨hk.1, hk.2.1, by simpa only [gdX_succ] using hst.2.1,
    by simpa only [gdX_succ, gdY_succ] using hst.2.2.1⟩

/-- Phase 3 convergence analysis starting from any post-crossing iterate $t_*$ with
$(3/2)/\eta \le y_{t_*}^2 < 2/\eta$ and $|s_{t_*}| \le M$: gradient descent converges to
$(0, y_\infty)$ with $y_{t_*}^2 - C |s_{t_*}| \le y_\infty^2 \le 2/\eta$, while maintaining
$1/\eta \le y_t^2$ and monotonic decrease of $|x_t|$ and $|s_t|$ for all $t \ge t_*$. -/
theorem singleNeuron_phase3_from_post {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ]
    {β : WithTop ℝ} (hβ : HasOriginRate ℓ β) {M : ℝ} (hM : 0 < M) :
    ∃ η₀ ∈ Ioo (0 : ℝ) 1, ∃ C > 0,
      ∀ {η x₀ y₀ : ℝ} {t_star : ℕ},
        0 < η → η ≤ η₀ → |x₀| < y₀ →
        gdY ℓ η x₀ y₀ t_star ^ 2 < 2 / η →
        (3 / 2 : ℝ) / η ≤ gdY ℓ η x₀ y₀ t_star ^ 2 →
        |gdX ℓ η x₀ y₀ t_star * gdY ℓ η x₀ y₀ t_star| ≤ M →
        ∃ y_inf > 0,
          Tendsto (gdX ℓ η x₀ y₀) atTop (𝓝 0) ∧
          Tendsto (gdY ℓ η x₀ y₀) atTop (𝓝 y_inf) ∧
          gdY ℓ η x₀ y₀ t_star ^ 2 - C * |gdX ℓ η x₀ y₀ t_star * gdY ℓ η x₀ y₀ t_star| ≤
            y_inf ^ 2 ∧
          y_inf ^ 2 ≤ 2 / η ∧
          (∀ t ≥ t_star,
            1 / η ≤ gdY ℓ η x₀ y₀ t ^ 2 ∧
            |gdX ℓ η x₀ y₀ (t + 1)| ≤ |gdX ℓ η x₀ y₀ t| ∧
            |gdX ℓ η x₀ y₀ (t + 1) * gdY ℓ η x₀ y₀ (t + 1)| ≤
              |gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t|) := by
  obtain ⟨ε₀, hε₀, hlin⟩ := exists_pos_linear_lower_bound_deriv (ℓ := ℓ)
  have hd₀ : 0 < deriv ℓ ε₀ := deriv_pos_of_pos hε₀
  let c₀ : ℝ := min (1 / 2) (deriv ℓ ε₀ / (2 * M))
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hc₀_le : c₀ ≤ 1 / 2 := min_le_left _ _
  have hc₀_M : c₀ ≤ deriv ℓ ε₀ / (2 * M) := min_le_right _ _
  let C : ℝ := 5 + 3 / c₀
  have hC : 0 < C := by dsimp [C]; positivity
  let η₀ : ℝ := min (1 / 2) (1 / (2 * C * M))
  have hη₀_pos : 0 < η₀ := by dsimp [η₀]; positivity
  have hη₀_lt1 : η₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨η₀, ⟨hη₀_pos, hη₀_lt1⟩, C, hC, ?_⟩
  intro η x₀ y₀ t_star hη_pos hη_le hxy hy_lt hy_ge hs_le
  have hη_lt1 : η < 1 := hη_le.trans_lt hη₀_lt1
  have hη_small : C * M * η ≤ 1 / 2 := by
    have h1 : η ≤ 1 / (2 * C * M) := hη_le.trans (min_le_right _ _)
    have h2 : C * M * η ≤ C * M * (1 / (2 * C * M)) :=
      mul_le_mul_of_nonneg_left h1 (mul_pos hC hM).le
    have h3 : C * M * (1 / (2 * C * M)) = 1 / 2 := by field_simp [hC.ne', hM.ne']
    exact h2.trans_eq h3
  have htraj := phase3_rho_trajectory_bound hβ hη_pos hη_lt1 hxy hM hε₀ hlin hc₀ hc₀_le hc₀_M
    hy_lt hy_ge hs_le hη_small
  obtain ⟨y_inf, hy_inf_pos, hx_tend, hy_tend⟩ := gd_converges (ℓ := ℓ) hη_pos hη_lt1 hxy
  have hy_anti : Antitone (gdY ℓ η x₀ y₀) := gdY_antitone hη_pos hη_lt1 hxy
  have hy_k_lb : ∀ k : ℕ,
      gdY ℓ η x₀ y₀ t_star ^ 2 - C * |gdX ℓ η x₀ y₀ t_star * gdY ℓ η x₀ y₀ t_star| ≤
        gdY ℓ η x₀ y₀ (t_star + k) ^ 2 := fun k ↦ by
    have hρ := (htraj k).2.1
    have hdiv := div_le_div_of_nonneg_right hρ hη_pos.le
    have heq1 : (2 - η * gdY ℓ η x₀ y₀ (t_star + k) ^ 2) / η =
        2 / η - gdY ℓ η x₀ y₀ (t_star + k) ^ 2 := by
      field_simp [hη_pos.ne']
    have heq2 : ((2 - η * gdY ℓ η x₀ y₀ t_star ^ 2) +
          C * η * |gdX ℓ η x₀ y₀ t_star * gdY ℓ η x₀ y₀ t_star|) / η =
        2 / η - gdY ℓ η x₀ y₀ t_star ^ 2 +
          C * |gdX ℓ η x₀ y₀ t_star * gdY ℓ η x₀ y₀ t_star| := by
      field_simp [hη_pos.ne']
    linarith
  have hy_inf_lb :
      gdY ℓ η x₀ y₀ t_star ^ 2 - C * |gdX ℓ η x₀ y₀ t_star * gdY ℓ η x₀ y₀ t_star| ≤
        y_inf ^ 2 := by
    have hshift : Tendsto (fun k : ℕ ↦ gdY ℓ η x₀ y₀ (t_star + k) ^ 2) atTop (𝓝 (y_inf ^ 2)) :=
      (hy_tend.pow 2).comp ((tendsto_add_atTop_nat t_star).congr fun k ↦ Nat.add_comm k t_star)
    exact ge_of_tendsto hshift (Eventually.of_forall hy_k_lb)
  have hy_inf_ub : y_inf ^ 2 ≤ 2 / η := by
    have hy_le : y_inf ≤ gdY ℓ η x₀ y₀ t_star :=
      le_of_tendsto hy_tend ((eventually_ge_atTop t_star).mono fun t ht ↦ hy_anti ht)
    exact (pow_le_pow_left₀ hy_inf_pos.le hy_le 2).trans hy_lt.le
  refine ⟨y_inf, hy_inf_pos, hx_tend, hy_tend, hy_inf_lb, hy_inf_ub, fun t ht ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hk := htraj k
  exact ⟨hk.1, hk.2.2.1, hk.2.2.2⟩

/-- Phase 3 convergence proposition including the pre-jump contribution:
when $t_{\mathrm{cr}} \ge 1$ satisfies $y_{t_{\mathrm{cr}}}^2 < 2/\eta \le y_{t_{\mathrm{cr}}-1}^2$
with bounded products $|s_{t_{\mathrm{cr}}-1}| \le M$ and $|s_{t_{\mathrm{cr}}}| \le M$, gradient
descent converges to $(0, y_\infty)$ with
$2/\eta - 2\eta s_{t_{\mathrm{cr}}-1}^2 - C |s_{t_{\mathrm{cr}}}| \le y_\infty^2 \le 2/\eta$. -/
theorem singleNeuron_phase3 {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ]
    {β : WithTop ℝ} (hβ : HasOriginRate ℓ β) {M : ℝ} (hM : 0 < M) :
    ∃ η₀ ∈ Ioo (0 : ℝ) 1, ∃ C > 0,
      ∀ {η x₀ y₀ : ℝ} {t_cr : ℕ},
        0 < η → η ≤ η₀ → |x₀| < y₀ →
        1 ≤ t_cr →
        gdY ℓ η x₀ y₀ t_cr ^ 2 < 2 / η →
        2 / η ≤ gdY ℓ η x₀ y₀ (t_cr - 1) ^ 2 →
        |gdX ℓ η x₀ y₀ (t_cr - 1) * gdY ℓ η x₀ y₀ (t_cr - 1)| ≤ M →
        |gdX ℓ η x₀ y₀ t_cr * gdY ℓ η x₀ y₀ t_cr| ≤ M →
        ∃ y_inf > 0,
          Tendsto (gdX ℓ η x₀ y₀) atTop (𝓝 0) ∧
          Tendsto (gdY ℓ η x₀ y₀) atTop (𝓝 y_inf) ∧
          2 / η - 2 * η * (gdX ℓ η x₀ y₀ (t_cr - 1) * gdY ℓ η x₀ y₀ (t_cr - 1)) ^ 2 -
              C * |gdX ℓ η x₀ y₀ t_cr * gdY ℓ η x₀ y₀ t_cr| ≤ y_inf ^ 2 ∧
          y_inf ^ 2 ≤ 2 / η := by
  obtain ⟨η₁, hη₁, C, hC, hpost⟩ := singleNeuron_phase3_from_post (ℓ := ℓ) hβ hM
  let η₀ : ℝ := min η₁ (1 / (2 * M))
  have hη₀_pos : 0 < η₀ := lt_min hη₁.1 (by positivity)
  have hη₀_lt1 : η₀ < 1 := (min_le_left _ _).trans_lt hη₁.2
  refine ⟨η₀, ⟨hη₀_pos, hη₀_lt1⟩, C, hC, ?_⟩
  intro η x₀ y₀ t_cr hη_pos hη_le hxy ht_cr hy_lt hy_prev_ge hs_prev hs_cr
  have h_gap : 2 / η - 2 * η * (gdX ℓ η x₀ y₀ (t_cr - 1) * gdY ℓ η x₀ y₀ (t_cr - 1)) ^ 2 ≤
      gdY ℓ η x₀ y₀ t_cr ^ 2 := by
    have hsucc : t_cr - 1 + 1 = t_cr := Nat.sub_add_cancel ht_cr
    simpa [hsucc] using singleNeuron_initial_gap hβ hη_pos.le hy_prev_ge
  have hy_32 : (3 / 2 : ℝ) / η ≤ gdY ℓ η x₀ y₀ t_cr ^ 2 := by
    have hs_sq : (gdX ℓ η x₀ y₀ (t_cr - 1) * gdY ℓ η x₀ y₀ (t_cr - 1)) ^ 2 ≤ M ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hs_prev 2
      rwa [sq_abs] at h1
    have hηM : η * M ≤ 1 / 2 := by
      have h1 : η ≤ 1 / (2 * M) := hη_le.trans (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_right h1 hM.le
      have h3 : (1 / (2 * M)) * M = 1 / 2 := by field_simp [hM.ne']
      linarith
    have h2ηs2 : 2 * η * (gdX ℓ η x₀ y₀ (t_cr - 1) * gdY ℓ η x₀ y₀ (t_cr - 1)) ^ 2 ≤
        (1 / 2 : ℝ) / η := by
      rw [le_div_iff₀ hη_pos]
      calc
        2 * η * (gdX ℓ η x₀ y₀ (t_cr - 1) * gdY ℓ η x₀ y₀ (t_cr - 1)) ^ 2 * η
          ≤ 2 * η * M ^ 2 * η := by gcongr
        _ = 2 * (η * M) ^ 2 := by ring
        _ ≤ 2 * (1 / 2 : ℝ) ^ 2 := by nlinarith [mul_pos hη_pos hM]
        _ = 1 / 2 := by norm_num
    have hdiff_eq : 2 / η - (1 / 2 : ℝ) / η = (3 / 2 : ℝ) / η := by ring
    linarith
  obtain ⟨y_inf, hy_inf_pos, hx_tend, hy_tend, hy_lb, hy_ub, _⟩ :=
    hpost hη_pos (hη_le.trans (min_le_left _ _)) hxy hy_lt hy_32 hs_cr
  exact ⟨y_inf, hy_inf_pos, hx_tend, hy_tend, by linarith, hy_ub⟩

/-- Edge-of-stability theorem for the $\beta = \top$ case: under `(A1)` and
`(A2)` with $\beta = \top$, if iterates do not hit $x_t = 0$ while $y_t^2 > 2/\eta$, gradient
descent initialized at $\sqrt{(2+\delta)/\eta}(\tilde x, \tilde y)$ converges to $(0, y_\infty)$
with top Hessian eigenvalue $y_\infty^2 \in [2/\eta - C \eta^{\mathrm{eosRateExponent}\,\top},
2/\eta]$. -/
theorem singleNeuron_eos_top {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ]
    (h_top : HasOriginRate ℓ ⊤)
    {xTil yTil δ : ℝ} (hx : 0 < xTil) (hyx : xTil < yTil) (hdiff : yTil ^ 2 - xTil ^ 2 = 1)
    (hδ : 0 < δ) :
    ∃ η₀ ∈ Ioo (0 : ℝ) 1, ∃ C > 0,
      ∀ {η : ℝ}, 0 < η → η ≤ η₀ →
        let x₀ := Real.sqrt ((2 + δ) / η) * xTil
        let y₀ := Real.sqrt ((2 + δ) / η) * yTil
        (∀ t : ℕ, 1 ≤ t → 2 / η < gdY ℓ η x₀ y₀ t ^ 2 → gdX ℓ η x₀ y₀ t ≠ 0) →
        ∃ y_inf > 0,
          Tendsto (gdX ℓ η x₀ y₀) atTop (𝓝 0) ∧
          Tendsto (gdY ℓ η x₀ y₀) atTop (𝓝 y_inf) ∧
          ((isSymmetric_hessian_singleNeuronObj (ℓ := ℓ) (z := !₂[0, y_inf])
            (by simpa using IsSingleNeuronLoss.contDiffAt_zero (ℓ := ℓ))).eigenvalues
            (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) 0 = y_inf ^ 2 ∧
          2 / η - C * η ^ eosRateExponent ⊤ ≤ y_inf ^ 2 ∧
          y_inf ^ 2 ≤ 2 / η := by
  obtain ⟨η_cq, hη_cq, C₁, hC₁, C₂, hC₂, C₃, hC₃, hcq⟩ :=
    singleNeuron_app_conserved_quantity (ℓ := ℓ) hx hyx hdiff
  set γ : ℝ := 2 + δ
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have hyTil_pos : 0 < yTil := hx.trans hyx
  let M : ℝ := C₂ * Real.sqrt (max γ⁻¹ γ * γ) * yTil
  have hM : 0 < M := by
    have hmax_pos : 0 < max γ⁻¹ γ := lt_max_of_lt_right hγ_pos
    dsimp [M]; positivity
  obtain ⟨η_p3, hη_p3, C_p3, hC_p3, hp3⟩ := singleNeuron_phase3 (ℓ := ℓ) h_top hM
  let η₀ : ℝ := min (η_cq / 2) (min η_p3 (δ / (2 * C₃ * γ)))
  have hη₀_pos : 0 < η₀ := by
    have h1 : 0 < η_cq := hη_cq.1
    have h2 : 0 < η_p3 := hη_p3.1
    dsimp [η₀]; positivity
  have hη₀_lt1 : η₀ < 1 := by
    have h1 : η_cq / 2 < 1 := by linarith [hη_cq.2]
    exact (min_le_left _ _).trans_lt h1
  let C_tot : ℝ := 2 * M ^ 2 + C_p3 * M
  have hC_tot : 0 < C_tot := by dsimp [C_tot]; positivity
  refine ⟨η₀, ⟨hη₀_pos, hη₀_lt1⟩, C_tot, hC_tot, ?_⟩
  intro η hη_pos hη_le
  dsimp only
  set x₀ := Real.sqrt (γ / η) * xTil
  set y₀ := Real.sqrt (γ / η) * yTil
  intro h_nz
  have hη_lt_cq : η < η_cq := by
    have h1 : η ≤ η_cq / 2 := hη_le.trans (min_le_left _ _)
    linarith [hη_cq.1]
  have hη_le_p3 : η ≤ η_p3 := hη_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη_lt1 : η < 1 := hη_le.trans_lt hη₀_lt1
  have hrt_pos : 0 < Real.sqrt (γ / η) := Real.sqrt_pos.mpr (div_pos hγ_pos hη_pos)
  have hx₀_pos : 0 < x₀ := mul_pos hrt_pos hx
  have hy₀_pos : 0 < y₀ := mul_pos hrt_pos hyTil_pos
  have hxy : |x₀| < y₀ := by
    rw [abs_of_pos hx₀_pos]
    exact mul_lt_mul_of_pos_left hyx hrt_pos
  have hD₀_eq : y₀ ^ 2 - x₀ ^ 2 = γ / η := by
    dsimp [x₀, y₀]
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos hγ_pos hη_pos).le]
    calc
      γ / η * yTil ^ 2 - γ / η * xTil ^ 2 = γ / η * (yTil ^ 2 - xTil ^ 2) := by ring
      _ = γ / η := by rw [hdiff, mul_one]
  have hy₀_gt : 2 / η < y₀ ^ 2 := by
    have hgt : 2 / η < γ / η := div_lt_div_of_pos_right (by dsimp [γ]; linarith) hη_pos
    linarith [sq_nonneg x₀]
  obtain ⟨t₀, _, hx_t₀_ge, hDiff_lb, _⟩ := hcq hγ_pos hη_pos hη_lt_cq
  have hy_t₀_gt : 2 / η < gdY ℓ η x₀ y₀ t₀ ^ 2 := by
    have hC₃η : C₃ * η * γ ≤ δ / 2 := by
      have h1 : η ≤ δ / (2 * C₃ * γ) :=
        hη_le.trans ((min_le_right _ _).trans (min_le_right _ _))
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hC₃ hγ_pos).le
      have h3 : C₃ * γ * (δ / (2 * C₃ * γ)) = δ / 2 := by
        field_simp [hC₃.ne', hγ_pos.ne']
      linarith
    have hlb : (2 + δ / 2) / η ≤ (1 - C₃ * η) * (γ / η) := by
      rw [div_le_iff₀ hη_pos]
      have heq : (1 - C₃ * η) * (γ / η) * η = γ - C₃ * η * γ := by
        field_simp [hη_pos.ne']
      rw [heq]
      dsimp [γ]
      linarith
    have hD_le : gdDiff ℓ η x₀ y₀ t₀ ≤ gdY ℓ η x₀ y₀ t₀ ^ 2 := by
      rw [gdDiff_def]; linarith [sq_nonneg (gdX ℓ η x₀ y₀ t₀)]
    have h2lt : 2 / η < (2 + δ / 2) / η := div_lt_div_of_pos_right (by linarith) hη_pos
    exact h2lt.trans_le (hlb.trans ((hD₀_eq ▸ hDiff_lb).trans hD_le))
  have hprop (t : ℕ) := gdY_pos_and_abs_gdX_lt (ℓ := ℓ) hη_pos hη_lt1 hxy t
  have hy_anti : Antitone (gdY ℓ η x₀ y₀) := gdY_antitone hη_pos hη_lt1 hxy
  have hs_ge_t₀ : ∀ t ≥ t₀, |gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t| ≤ M := fun t ht ↦ by
    have hy_le0 : gdY ℓ η x₀ y₀ t ≤ y₀ := by simpa using hy_anti (Nat.zero_le t)
    have hrt_prod : Real.sqrt (max γ⁻¹ γ * η) * Real.sqrt (γ / η) =
        Real.sqrt (max γ⁻¹ γ * γ) := by
      have hmax_nn : 0 ≤ max γ⁻¹ γ := le_max_of_le_right hγ_pos.le
      rw [← Real.sqrt_mul (mul_nonneg hmax_nn hη_pos.le)]
      congr 1
      field_simp [hη_pos.ne']
    rw [abs_mul, abs_of_pos (hprop t).1]
    calc
      |gdX ℓ η x₀ y₀ t| * gdY ℓ η x₀ y₀ t
        ≤ (C₂ * Real.sqrt (max γ⁻¹ γ * η)) * (Real.sqrt (γ / η) * yTil) :=
          mul_le_mul (hx_t₀_ge t ht) hy_le0 (hprop t).1.le (by positivity)
      _ = C₂ * (Real.sqrt (max γ⁻¹ γ * η) * Real.sqrt (γ / η)) * yTil := by ring
      _ = M := by rw [hrt_prod]
  rcases gd_crossing_time_or_limit hη_pos hη_lt1 hxy hx₀_pos.ne' hy₀_gt h_nz with
      ⟨y_inf, hy_inf_pos, hx_tend, hy_tend, hy_eq⟩ |
      ⟨t_cr, ht_cr_ge1, hy_cr_lt, hy_prev_ge, _⟩
  · have heig := maxEigenvalue_hessian_singleNeuronObj_zero_left y_inf
      (IsSingleNeuronLoss.contDiffAt_zero (ℓ := ℓ))
      (deriv_zero_eq_zero (ℓ := ℓ)) (IsSingleNeuronLoss.secondDeriv_zero (ℓ := ℓ))
    refine ⟨y_inf, hy_inf_pos, hx_tend, hy_tend, heig, ?_, hy_eq.le⟩
    rw [eosRateExponent_top, Real.rpow_zero, mul_one, hy_eq]
    linarith
  · have ht₀_lt_cr : t₀ < t_cr := by
      by_contra hge
      push Not at hge
      have h1 : gdY ℓ η x₀ y₀ t₀ ≤ gdY ℓ η x₀ y₀ t_cr := hy_anti hge
      have h2 : gdY ℓ η x₀ y₀ t₀ ^ 2 ≤ gdY ℓ η x₀ y₀ t_cr ^ 2 :=
        pow_le_pow_left₀ (hprop t₀).1.le h1 2
      linarith
    have ht₀_le_prev : t₀ ≤ t_cr - 1 := by omega
    have hs_prev : |gdX ℓ η x₀ y₀ (t_cr - 1) * gdY ℓ η x₀ y₀ (t_cr - 1)| ≤ M :=
      hs_ge_t₀ (t_cr - 1) ht₀_le_prev
    have hs_cr : |gdX ℓ η x₀ y₀ t_cr * gdY ℓ η x₀ y₀ t_cr| ≤ M :=
      hs_ge_t₀ t_cr ht₀_lt_cr.le
    obtain ⟨y_inf, hy_inf_pos, hx_tend, hy_tend, hy_lb, hy_ub⟩ :=
      hp3 hη_pos hη_le_p3 hxy ht_cr_ge1 hy_cr_lt hy_prev_ge hs_prev hs_cr
    have heig := maxEigenvalue_hessian_singleNeuronObj_zero_left y_inf
      (IsSingleNeuronLoss.contDiffAt_zero (ℓ := ℓ))
      (deriv_zero_eq_zero (ℓ := ℓ)) (IsSingleNeuronLoss.secondDeriv_zero (ℓ := ℓ))
    refine ⟨y_inf, hy_inf_pos, hx_tend, hy_tend, heig, ?_, hy_ub⟩
    rw [eosRateExponent_top, Real.rpow_zero, mul_one]
    have hs_prev_sq : (gdX ℓ η x₀ y₀ (t_cr - 1) * gdY ℓ η x₀ y₀ (t_cr - 1)) ^ 2 ≤ M ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hs_prev 2
      rwa [sq_abs] at h1
    have hterm1 : 2 * η * (gdX ℓ η x₀ y₀ (t_cr - 1) * gdY ℓ η x₀ y₀ (t_cr - 1)) ^ 2 ≤
        2 * M ^ 2 := by
      calc
        2 * η * (gdX ℓ η x₀ y₀ (t_cr - 1) * gdY ℓ η x₀ y₀ (t_cr - 1)) ^ 2
          ≤ 2 * 1 * M ^ 2 := by
            nlinarith [hη_lt1.le, hs_prev_sq,
              sq_nonneg (gdX ℓ η x₀ y₀ (t_cr - 1) * gdY ℓ η x₀ y₀ (t_cr - 1))]
        _ = 2 * M ^ 2 := by ring
    have hterm2 : C_p3 * |gdX ℓ η x₀ y₀ t_cr * gdY ℓ η x₀ y₀ t_cr| ≤ C_p3 * M :=
      mul_le_mul_of_nonneg_left hs_cr hC_p3.le
    dsimp [C_tot]
    linarith

end Phase3Basic

end Papers.arxiv_2212_07469

end
end
