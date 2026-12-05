module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Falini, Tadej Kanduc, Maria Lucia
   Sampoli, Alessandra Sestini, "IgA-BEM for 3D Helmholtz problems on multi-patch domains using
   B-spline tailored numerical integration", arXiv:2204.03940 (v1),
   https://arxiv.org/abs/2204.03940. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03940.QuadratureConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Near-Singularity Detection Threshold ($\eta_{\mathbf{j}}$ and $\delta_k$)

This module formalizes Section 4.5 of `arXiv:2204.03940v1` under standard Lean
axioms:

1. **Local and patch-level near-singularity thresholds**: definitions of `nearSingThreshold`
   ($\eta_{\mathbf{j}}$) and `patchNearSingThreshold` ($\delta_k$), together with the domination
   bound `nearSingThreshold_le_patchNearSingThreshold`.
2. **Preserved regular quadrature convergence order**: `regQuadErrorBound_nearSing_order_ge` proves
   that enforcing $\tilde{r}_{\min, \mathbf{j}}(\mathbf{x}) \ge \eta_{\mathbf{j}}$ maintains
   convergence order at least $\frac{5}{2} + \min\{p_1 + r_1, p_2 + r_2\}$ for `regQuadErrorBound`
   in $H = \max\{H_1, H_2\} \le 1$.

## Main declarations

* `Papers.arxiv_2204_03940.nearSingThreshold`,
  `Papers.arxiv_2204_03940.patchNearSingThreshold`,
  `Papers.arxiv_2204_03940.nearSingThreshold_le_patchNearSingThreshold`,
  `Papers.arxiv_2204_03940.regQuadErrorBound_nearSing_order_ge`

## Source correspondence

`Main_rev_all.tex` (`arXiv:2204.03940v1`):
* Section 4.5 (, lines 641–653): $\eta_{\mathbf{j}}$ (`nearSingThreshold`),
  $\delta_k$ (`patchNearSingThreshold`), and preserved convergence order
  $\frac{5}{2} + \min\{p_1 + r_1, p_2 + r_2\}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_03940

open Set

noncomputable section

/-- Local near-singularity distance threshold (, line 647):
$$\eta_{\mathbf{j}} := \max\left\{ H_{1, \mathbf{j}}^{\frac{1}{2(p_1 + r_1 + 2)}},\,
H_{2, \mathbf{j}}^{\frac{1}{2(p_2 + r_2 + 2)}} \right\},$$
where $r_i = \mathrm{evenParityBonus}(p_i)$. -/
def nearSingThreshold (p₁ p₂ : ℕ) (H₁ H₂ : ℝ) : ℝ :=
  max (H₁ ^ (1 / (2 * ((p₁ + evenParityBonus p₁ + 2 : ℕ) : ℝ))))
    (H₂ ^ (1 / (2 * ((p₂ + evenParityBonus p₂ + 2 : ℕ) : ℝ))))

theorem nearSingThreshold_def (p₁ p₂ : ℕ) (H₁ H₂ : ℝ) :
    nearSingThreshold p₁ p₂ H₁ H₂ =
      max (H₁ ^ (1 / (2 * ((p₁ + evenParityBonus p₁ + 2 : ℕ) : ℝ))))
        (H₂ ^ (1 / (2 * ((p₂ + evenParityBonus p₂ + 2 : ℕ) : ℝ)))) := by rfl

@[simp]
theorem nearSingThreshold_apply (p₁ p₂ : ℕ) (H₁ H₂ : ℝ) :
    nearSingThreshold p₁ p₂ H₁ H₂ =
      max (H₁ ^ (1 / (2 * ((p₁ + evenParityBonus p₁ + 2 : ℕ) : ℝ))))
        (H₂ ^ (1 / (2 * ((p₂ + evenParityBonus p₂ + 2 : ℕ) : ℝ)))) := by rfl

/-- Patch-level near-singularity threshold $\delta_k := \max_{\mathbf{j} \in \mathcal{I}_k}
\eta_{\mathbf{j}}$ (, line 652), formalized via `sSup` over the finite patch index
set $\mathcal{I}_k$. -/
def patchNearSingThreshold {I : Type*} (I_k : Finset I) (p₁ p₂ : ℕ) (H₁ H₂ : I → ℝ) : ℝ :=
  sSup ((fun j ↦ nearSingThreshold p₁ p₂ (H₁ j) (H₂ j)) '' (I_k : Set I))

theorem patchNearSingThreshold_def {I : Type*} (I_k : Finset I) (p₁ p₂ : ℕ) (H₁ H₂ : I → ℝ) :
    patchNearSingThreshold I_k p₁ p₂ H₁ H₂ =
      sSup ((fun j ↦ nearSingThreshold p₁ p₂ (H₁ j) (H₂ j)) '' (I_k : Set I)) := by rfl

@[simp]
theorem patchNearSingThreshold_apply {I : Type*} (I_k : Finset I) (p₁ p₂ : ℕ) (H₁ H₂ : I → ℝ) :
    patchNearSingThreshold I_k p₁ p₂ H₁ H₂ =
      sSup ((fun j ↦ nearSingThreshold p₁ p₂ (H₁ j) (H₂ j)) '' (I_k : Set I)) := by rfl

/-- Every index `j ∈ I_k` has `nearSingThreshold p₁ p₂ (H₁ j) (H₂ j) ≤
patchNearSingThreshold I_k p₁ p₂ H₁ H₂`. -/
theorem nearSingThreshold_le_patchNearSingThreshold {I : Type*} (I_k : Finset I) (p₁ p₂ : ℕ)
    (H₁ H₂ : I → ℝ) {j : I} (hj : j ∈ I_k) :
    nearSingThreshold p₁ p₂ (H₁ j) (H₂ j) ≤ patchNearSingThreshold I_k p₁ p₂ H₁ H₂ := by
  rw [patchNearSingThreshold_apply]
  exact le_csSup (I_k.finite_toSet.image _).bddAbove ⟨j, hj, rfl⟩

/-- **Threshold-enforced regular quadrature convergence order (, lines 645–649)**:
when the scaled minimum distance satisfies $\tilde{r}_{\min, \mathbf{j}}(\mathbf{x}) \ge
\eta_{\mathbf{j}}$ (`nearSingThreshold p₁ p₂ H₁ H₂`), and the derivative supremum norms of
$f = g U$ satisfy $\|\partial^{i_1, i_2} f\|_{\infty, R_{\mathbf{j}}} \le
K_{i_1, i_2} \tilde{r}_{\min, \mathbf{j}}^{-i_1 - i_2 - 1}$ for $(i_1, i_2) \in
\{(q_1 + 1, 0), (0, q_2 + 1), (q_1 + 1, q_2 + 1)\}$ (with $q_i = p_i + r_i$),
`regQuadErrorBound` achieves convergence order at least
$\frac{5}{2} + \min\{p_1 + r_1, p_2 + r_2\}$ in $H = \max\{H_1, H_2\} \le 1$. -/
theorem regQuadErrorBound_nearSing_order_ge (d₁ d₂ p₁ p₂ : ℕ) {ν₁ ν₂ : ℕ}
    (hν₁ : 2 ≤ ν₁) (hν₂ : 2 ≤ ν₂) {H₁ H₂ r_min K₁₀ K₀₁ K₁₁ : ℝ}
    (hH₁ : 0 < H₁) (hH₁_le : H₁ ≤ 1) (hH₂ : 0 < H₂) (hH₂_le : H₂ ≤ 1)
    (hK₁₀ : 0 ≤ K₁₀) (hK₀₁ : 0 ≤ K₀₁) (hK₁₁ : 0 ≤ K₁₁)
    (hr_ge : nearSingThreshold p₁ p₂ H₁ H₂ ≤ r_min)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (R_j : Set (EuclideanSpace ℝ (Fin 2)))
    (hf₁₀ : supNormOn (mixedPartial (p₁ + evenParityBonus p₁ + 1) 0 f) R_j ≤
      K₁₀ * r_min ^ (-(((p₁ + evenParityBonus p₁ + 2 : ℕ) : ℝ))))
    (hf₀₁ : supNormOn (mixedPartial 0 (p₂ + evenParityBonus p₂ + 1) f) R_j ≤
      K₀₁ * r_min ^ (-(((p₂ + evenParityBonus p₂ + 2 : ℕ) : ℝ))))
    (hf₁₁ : supNormOn
        (mixedPartial (p₁ + evenParityBonus p₁ + 1) (p₂ + evenParityBonus p₂ + 1) f) R_j ≤
      K₁₁ * r_min ^ (-(((p₁ + evenParityBonus p₁ + p₂ + evenParityBonus p₂ + 3 : ℕ) : ℝ)))) :
    let q₁ := p₁ + evenParityBonus p₁
    let q₂ := p₂ + evenParityBonus p₂
    let H := max H₁ H₂
    let C := (K₁₀ + K₀₁ + K₁₁) / (((d₁ + 1 : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ))
    regQuadErrorBound d₁ d₂ p₁ p₂ ν₁ ν₂ H₁ H₂ f R_j ≤
      C * H ^ ((5 : ℝ) / 2 + (min q₁ q₂ : ℕ)) := by
  intro q₁ q₂ H C
  let s₁ : ℝ := 1 / (2 * ((q₁ + 2 : ℕ) : ℝ))
  let s₂ : ℝ := 1 / (2 * ((q₂ + 2 : ℕ) : ℝ))
  have hs₁_pos : 0 < s₁ := by positivity
  have hs₂_pos : 0 < s₂ := by positivity
  have hr_ge₁ : H₁ ^ s₁ ≤ r_min := by
    refine le_trans ?_ hr_ge
    rw [nearSingThreshold_apply]
    exact le_max_left _ _
  have hr_ge₂ : H₂ ^ s₂ ≤ r_min := by
    refine le_trans ?_ hr_ge
    rw [nearSingThreshold_apply]
    exact le_max_right _ _
  have hr_pos : 0 < r_min := lt_of_lt_of_le (Real.rpow_pos_of_pos hH₁ _) hr_ge₁
  have hH_pos : 0 < H := lt_of_lt_of_le hH₁ (le_max_left H₁ H₂)
  have hH_le1 : H ≤ 1 := max_le hH₁_le hH₂_le
  have hν₁_ge1 : (1 : ℝ) ≤ (ν₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (ν₁ : ℝ) := by exact_mod_cast hν₁
    linarith
  have hν₂_ge1 : (1 : ℝ) ≤ (ν₂ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (ν₂ : ℝ) := by exact_mod_cast hν₂
    linarith
  have hpow₁ : (H₁ / ((ν₁ : ℝ) - 1)) ^ (q₁ + 1) ≤ H₁ ^ (q₁ + 1) :=
    pow_le_pow_left₀ (div_nonneg hH₁.le (by linarith)) (div_le_self hH₁.le hν₁_ge1) _
  have hpow₂ : (H₂ / ((ν₂ : ℝ) - 1)) ^ (q₂ + 1) ≤ H₂ ^ (q₂ + 1) :=
    pow_le_pow_left₀ (div_nonneg hH₂.le (by linarith)) (div_le_self hH₂.le hν₂_ge1) _
  have hr_neg₁ : r_min ^ (-((q₁ + 2 : ℕ) : ℝ)) ≤ H₁ ^ (-(1 / 2 : ℝ)) := by
    have hstep := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hH₁ s₁) hr_ge₁
      (by linarith : -((q₁ + 2 : ℕ) : ℝ) ≤ 0)
    have hexp : s₁ * (-((q₁ + 2 : ℕ) : ℝ)) = -(1 / 2 : ℝ) := by
      dsimp only [s₁]
      have hq : ((q₁ + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hq]
    rw [← Real.rpow_mul hH₁.le, hexp] at hstep
    exact hstep
  have hr_neg₂ : r_min ^ (-((q₂ + 2 : ℕ) : ℝ)) ≤ H₂ ^ (-(1 / 2 : ℝ)) := by
    have hstep := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hH₂ s₂) hr_ge₂
      (by linarith : -((q₂ + 2 : ℕ) : ℝ) ≤ 0)
    have hexp : s₂ * (-((q₂ + 2 : ℕ) : ℝ)) = -(1 / 2 : ℝ) := by
      dsimp only [s₂]
      have hq : ((q₂ + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hq]
    rw [← Real.rpow_mul hH₂.le, hexp] at hstep
    exact hstep
  have hr_neg₁₂ : r_min ^ (-((q₁ + q₂ + 3 : ℕ) : ℝ)) ≤
      H₁ ^ (-(1 / 2 : ℝ)) * H₂ ^ (-(1 / 2 : ℝ)) := by
    rcases le_or_gt 1 r_min with hr1 | hr1
    · have hle1 : r_min ^ (-((q₁ + q₂ + 3 : ℕ) : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith)
      have h1 : (1 : ℝ) ≤ H₁ ^ (-(1 / 2 : ℝ)) := by
        have h := Real.rpow_le_rpow_of_exponent_ge hH₁ hH₁_le (by norm_num : -(1 / 2 : ℝ) ≤ 0)
        simpa using h
      have h2 : (1 : ℝ) ≤ H₂ ^ (-(1 / 2 : ℝ)) := by
        have h := Real.rpow_le_rpow_of_exponent_ge hH₂ hH₂_le (by norm_num : -(1 / 2 : ℝ) ≤ 0)
        simpa using h
      exact hle1.trans (one_le_mul_of_one_le_of_one_le h1 h2)
    · have hsplit : -((q₁ + q₂ + 3 : ℕ) : ℝ) =
          (-((q₁ + 2 : ℕ) : ℝ) + -((q₂ + 2 : ℕ) : ℝ)) + 1 := by
        push_cast; ring
      rw [hsplit, Real.rpow_add hr_pos, Real.rpow_add hr_pos, Real.rpow_one]
      have hprod : r_min ^ (-((q₁ + 2 : ℕ) : ℝ)) * r_min ^ (-((q₂ + 2 : ℕ) : ℝ)) ≤
          H₁ ^ (-(1 / 2 : ℝ)) * H₂ ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul hr_neg₁ hr_neg₂ (by positivity) (by positivity)
      exact (mul_le_of_le_one_right (by positivity) hr1.le).trans hprod
  have hterm₁₀ : H₁ * H₂ *
        (supNormOn (mixedPartial (q₁ + 1) 0 f) R_j * (H₁ / ((ν₁ : ℝ) - 1)) ^ (q₁ + 1)) ≤
      K₁₀ * H ^ ((5 : ℝ) / 2 + (min q₁ q₂ : ℕ)) := by
    have hbase : H₁ * H₂ * (H₁ ^ (q₁ + 1) * r_min ^ (-((q₁ + 2 : ℕ) : ℝ))) ≤
        H ^ ((5 : ℝ) / 2 + (min q₁ q₂ : ℕ)) := by
      have hm : H₁ * H₂ * (H₁ ^ (q₁ + 1) * H₁ ^ (-(1 / 2 : ℝ))) =
          H₂ * H₁ ^ ((3 / 2 : ℝ) + (q₁ : ℝ)) := by
        rw [← Real.rpow_natCast H₁ (q₁ + 1)]
        have hadd : H₁ ^ ((q₁ + 1 : ℕ) : ℝ) * H₁ ^ (-(1 / 2 : ℝ)) =
            H₁ ^ ((1 / 2 : ℝ) + (q₁ : ℝ)) := by
          rw [← Real.rpow_add hH₁]; congr 1; push_cast; ring
        rw [hadd]
        have h1 : H₁ * H₂ * H₁ ^ ((1 / 2 : ℝ) + (q₁ : ℝ)) =
            H₂ * (H₁ ^ (1 : ℝ) * H₁ ^ ((1 / 2 : ℝ) + (q₁ : ℝ))) := by
          rw [Real.rpow_one]; ring
        rw [h1, ← Real.rpow_add hH₁]
        congr 2; ring
      have hm2 : H₂ * H₁ ^ ((3 / 2 : ℝ) + (q₁ : ℝ)) ≤
          H * H ^ ((3 / 2 : ℝ) + (q₁ : ℝ)) :=
        mul_le_mul (le_max_right H₁ H₂)
          (Real.rpow_le_rpow hH₁.le (le_max_left H₁ H₂) (by positivity))
          (by positivity) (by positivity)
      have hm3 : H * H ^ ((3 / 2 : ℝ) + (q₁ : ℝ)) = H ^ ((5 : ℝ) / 2 + (q₁ : ℝ)) := by
        calc H * H ^ ((3 / 2 : ℝ) + (q₁ : ℝ))
            = H ^ (1 : ℝ) * H ^ ((3 / 2 : ℝ) + (q₁ : ℝ)) := by rw [Real.rpow_one]
          _ = H ^ ((5 : ℝ) / 2 + (q₁ : ℝ)) := by
              rw [← Real.rpow_add hH_pos]; congr 1; ring
      have hsub1 : H₁ * H₂ * (H₁ ^ (q₁ + 1) * r_min ^ (-((q₁ + 2 : ℕ) : ℝ))) ≤
          H₁ * H₂ * (H₁ ^ (q₁ + 1) * H₁ ^ (-(1 / 2 : ℝ))) := by
        gcongr
      have hpow_le_H : H ^ ((5 : ℝ) / 2 + (q₁ : ℝ)) ≤ H ^ ((5 : ℝ) / 2 + (min q₁ q₂ : ℕ)) :=
        Real.rpow_le_rpow_of_exponent_ge hH_pos hH_le1 (by
          have : min q₁ q₂ ≤ q₁ := min_le_left q₁ q₂
          have : ((min q₁ q₂ : ℕ) : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast this
          linarith)
      exact hsub1.trans (hm ▸ hm2.trans (hm3 ▸ hpow_le_H))
    calc H₁ * H₂ * (supNormOn (mixedPartial (q₁ + 1) 0 f) R_j * (H₁ / ((ν₁ : ℝ) - 1)) ^ (q₁ + 1))
        ≤ H₁ * H₂ * ((K₁₀ * r_min ^ (-((q₁ + 2 : ℕ) : ℝ))) * H₁ ^ (q₁ + 1)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul hf₁₀ hpow₁ (by positivity) (by positivity)) (by positivity)
      _ = K₁₀ * (H₁ * H₂ * (H₁ ^ (q₁ + 1) * r_min ^ (-((q₁ + 2 : ℕ) : ℝ)))) := by ring
      _ ≤ K₁₀ * H ^ ((5 : ℝ) / 2 + (min q₁ q₂ : ℕ)) :=
          mul_le_mul_of_nonneg_left hbase hK₁₀
  have hterm₀₁ : H₁ * H₂ *
        (supNormOn (mixedPartial 0 (q₂ + 1) f) R_j * (H₂ / ((ν₂ : ℝ) - 1)) ^ (q₂ + 1)) ≤
      K₀₁ * H ^ ((5 : ℝ) / 2 + (min q₁ q₂ : ℕ)) := by
    have hbase : H₁ * H₂ * (H₂ ^ (q₂ + 1) * r_min ^ (-((q₂ + 2 : ℕ) : ℝ))) ≤
        H ^ ((5 : ℝ) / 2 + (min q₁ q₂ : ℕ)) := by
      have hm : H₁ * H₂ * (H₂ ^ (q₂ + 1) * H₂ ^ (-(1 / 2 : ℝ))) =
          H₁ * H₂ ^ ((3 / 2 : ℝ) + (q₂ : ℝ)) := by
        rw [← Real.rpow_natCast H₂ (q₂ + 1)]
        have hadd : H₂ ^ ((q₂ + 1 : ℕ) : ℝ) * H₂ ^ (-(1 / 2 : ℝ)) =
            H₂ ^ ((1 / 2 : ℝ) + (q₂ : ℝ)) := by
          rw [← Real.rpow_add hH₂]; congr 1; push_cast; ring
        rw [hadd]
        have h1 : H₁ * H₂ * H₂ ^ ((1 / 2 : ℝ) + (q₂ : ℝ)) =
            H₁ * (H₂ ^ (1 : ℝ) * H₂ ^ ((1 / 2 : ℝ) + (q₂ : ℝ))) := by
          rw [Real.rpow_one]; ring
        rw [h1, ← Real.rpow_add hH₂]
        congr 2; ring
      have hm2 : H₁ * H₂ ^ ((3 / 2 : ℝ) + (q₂ : ℝ)) ≤
          H * H ^ ((3 / 2 : ℝ) + (q₂ : ℝ)) :=
        mul_le_mul (le_max_left H₁ H₂)
          (Real.rpow_le_rpow hH₂.le (le_max_right H₁ H₂) (by positivity))
          (by positivity) (by positivity)
      have hm3 : H * H ^ ((3 / 2 : ℝ) + (q₂ : ℝ)) = H ^ ((5 : ℝ) / 2 + (q₂ : ℝ)) := by
        calc H * H ^ ((3 / 2 : ℝ) + (q₂ : ℝ))
            = H ^ (1 : ℝ) * H ^ ((3 / 2 : ℝ) + (q₂ : ℝ)) := by rw [Real.rpow_one]
          _ = H ^ ((5 : ℝ) / 2 + (q₂ : ℝ)) := by
              rw [← Real.rpow_add hH_pos]; congr 1; ring
      have hsub1 : H₁ * H₂ * (H₂ ^ (q₂ + 1) * r_min ^ (-((q₂ + 2 : ℕ) : ℝ))) ≤
          H₁ * H₂ * (H₂ ^ (q₂ + 1) * H₂ ^ (-(1 / 2 : ℝ))) := by
        gcongr
      have hpow_le_H : H ^ ((5 : ℝ) / 2 + (q₂ : ℝ)) ≤ H ^ ((5 : ℝ) / 2 + (min q₁ q₂ : ℕ)) :=
        Real.rpow_le_rpow_of_exponent_ge hH_pos hH_le1 (by
          have : min q₁ q₂ ≤ q₂ := min_le_right q₁ q₂
          have : ((min q₁ q₂ : ℕ) : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast this
          linarith)
      exact hsub1.trans (hm ▸ hm2.trans (hm3 ▸ hpow_le_H))
    calc H₁ * H₂ * (supNormOn (mixedPartial 0 (q₂ + 1) f) R_j * (H₂ / ((ν₂ : ℝ) - 1)) ^ (q₂ + 1))
        ≤ H₁ * H₂ * ((K₀₁ * r_min ^ (-((q₂ + 2 : ℕ) : ℝ))) * H₂ ^ (q₂ + 1)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul hf₀₁ hpow₂ (by positivity) (by positivity)) (by positivity)
      _ = K₀₁ * (H₁ * H₂ * (H₂ ^ (q₂ + 1) * r_min ^ (-((q₂ + 2 : ℕ) : ℝ)))) := by ring
      _ ≤ K₀₁ * H ^ ((5 : ℝ) / 2 + (min q₁ q₂ : ℕ)) :=
          mul_le_mul_of_nonneg_left hbase hK₀₁
  have hterm₁₁ : H₁ * H₂ *
        (supNormOn (mixedPartial (q₁ + 1) (q₂ + 1) f) R_j *
          (H₁ / ((ν₁ : ℝ) - 1)) ^ (q₁ + 1) * (H₂ / ((ν₂ : ℝ) - 1)) ^ (q₂ + 1)) ≤
      K₁₁ * H ^ ((5 : ℝ) / 2 + (min q₁ q₂ : ℕ)) := by
    have hbase : H₁ * H₂ * (H₁ ^ (q₁ + 1) * H₂ ^ (q₂ + 1) * r_min ^ (-((q₁ + q₂ + 3 : ℕ) : ℝ))) ≤
        H ^ ((5 : ℝ) / 2 + (min q₁ q₂ : ℕ)) := by
      have h1 : H₁ * H₂ * (H₁ ^ (q₁ + 1) * H₂ ^ (q₂ + 1) * r_min ^ (-((q₁ + q₂ + 3 : ℕ) : ℝ))) ≤
          H₁ * H₂ *
            (H₁ ^ (q₁ + 1) * H₂ ^ (q₂ + 1) * (H₁ ^ (-(1 / 2 : ℝ)) * H₂ ^ (-(1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hr_neg₁₂ (by positivity)) (by positivity)
      have h2 : H₁ * H₂ *
            (H₁ ^ (q₁ + 1) * H₂ ^ (q₂ + 1) * (H₁ ^ (-(1 / 2 : ℝ)) * H₂ ^ (-(1 / 2 : ℝ)))) =
          H₁ ^ ((3 / 2 : ℝ) + (q₁ : ℝ)) * H₂ ^ ((3 / 2 : ℝ) + (q₂ : ℝ)) := by
        rw [← Real.rpow_natCast H₁ (q₁ + 1), ← Real.rpow_natCast H₂ (q₂ + 1)]
        have ha : H₁ ^ (1 : ℝ) * (H₁ ^ ((q₁ + 1 : ℕ) : ℝ) * H₁ ^ (-(1 / 2 : ℝ))) =
            H₁ ^ ((3 / 2 : ℝ) + (q₁ : ℝ)) := by
          rw [← Real.rpow_add hH₁, ← Real.rpow_add hH₁]; congr 1; push_cast; ring
        have hb : H₂ ^ (1 : ℝ) * (H₂ ^ ((q₂ + 1 : ℕ) : ℝ) * H₂ ^ (-(1 / 2 : ℝ))) =
            H₂ ^ ((3 / 2 : ℝ) + (q₂ : ℝ)) := by
          rw [← Real.rpow_add hH₂, ← Real.rpow_add hH₂]; congr 1; push_cast; ring
        rw [← ha, ← hb, Real.rpow_one, Real.rpow_one]; ring
      have h3 : H₁ ^ ((3 / 2 : ℝ) + (q₁ : ℝ)) * H₂ ^ ((3 / 2 : ℝ) + (q₂ : ℝ)) ≤
          H ^ ((5 : ℝ) / 2 + (min q₁ q₂ : ℕ)) := by
        have hH2_le1 : H₂ ^ ((3 / 2 : ℝ) + (q₂ : ℝ)) ≤ H₂ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hH₂ hH₂_le (by linarith : (1 : ℝ) ≤ 3 / 2 + q₂)
        have hH2_leH : H₂ ^ ((3 / 2 : ℝ) + (q₂ : ℝ)) ≤ H ^ (1 : ℝ) := by
          refine hH2_le1.trans ?_
          rw [Real.rpow_one, Real.rpow_one]
          exact le_max_right H₁ H₂
        have hH1_le : H₁ ^ ((3 / 2 : ℝ) + (q₁ : ℝ)) * H₂ ^ ((3 / 2 : ℝ) + (q₂ : ℝ)) ≤
            H ^ ((3 / 2 : ℝ) + (q₁ : ℝ)) * H ^ (1 : ℝ) :=
          mul_le_mul (Real.rpow_le_rpow hH₁.le (le_max_left H₁ H₂) (by positivity))
            hH2_leH (by positivity) (by positivity)
        have hsum : H ^ ((3 / 2 : ℝ) + (q₁ : ℝ)) * H ^ (1 : ℝ) = H ^ ((5 : ℝ) / 2 + (q₁ : ℝ)) := by
          rw [← Real.rpow_add hH_pos]; congr 1; ring
        rw [hsum] at hH1_le
        exact hH1_le.trans (Real.rpow_le_rpow_of_exponent_ge hH_pos hH_le1 (by
          have : min q₁ q₂ ≤ q₁ := min_le_left q₁ q₂
          have : ((min q₁ q₂ : ℕ) : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast this
          linarith))
      exact h1.trans (h2 ▸ h3)
    have hmul_pow : (H₁ / ((ν₁ : ℝ) - 1)) ^ (q₁ + 1) * (H₂ / ((ν₂ : ℝ) - 1)) ^ (q₂ + 1) ≤
        H₁ ^ (q₁ + 1) * H₂ ^ (q₂ + 1) :=
      mul_le_mul hpow₁ hpow₂ (by positivity) (by positivity)
    have hf₁₁' : supNormOn (mixedPartial (q₁ + 1) (q₂ + 1) f) R_j ≤
        K₁₁ * r_min ^ (-((q₁ + q₂ + 3 : ℕ) : ℝ)) := by
      simpa only [q₁, q₂, Nat.add_assoc] using hf₁₁
    calc H₁ * H₂ * (supNormOn (mixedPartial (q₁ + 1) (q₂ + 1) f) R_j *
            (H₁ / ((ν₁ : ℝ) - 1)) ^ (q₁ + 1) * (H₂ / ((ν₂ : ℝ) - 1)) ^ (q₂ + 1))
        = H₁ * H₂ * (supNormOn (mixedPartial (q₁ + 1) (q₂ + 1) f) R_j *
            ((H₁ / ((ν₁ : ℝ) - 1)) ^ (q₁ + 1) * (H₂ / ((ν₂ : ℝ) - 1)) ^ (q₂ + 1))) := by ring
      _ ≤ H₁ * H₂ * ((K₁₁ * r_min ^ (-((q₁ + q₂ + 3 : ℕ) : ℝ))) *
            (H₁ ^ (q₁ + 1) * H₂ ^ (q₂ + 1))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul hf₁₁' hmul_pow (by positivity) (by positivity)) (by positivity)
      _ = K₁₁ * (H₁ * H₂ * (H₁ ^ (q₁ + 1) * H₂ ^ (q₂ + 1) * r_min ^ (-((q₁ + q₂ + 3 : ℕ) : ℝ)))) :=
          by ring
      _ ≤ K₁₁ * H ^ ((5 : ℝ) / 2 + (min q₁ q₂ : ℕ)) :=
          mul_le_mul_of_nonneg_left hbase hK₁₁
  let denom := ((d₁ + 1 : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ)
  have hdenom_pos : 0 < denom := by positivity
  rw [regQuadErrorBound_apply, qiErrorBoundFormula_apply]
  change (H₁ * H₂ / denom) * _ ≤ C * H ^ ((5 : ℝ) / 2 + (min q₁ q₂ : ℕ))
  calc (H₁ * H₂ / denom) *
        (supNormOn (mixedPartial (q₁ + 1) 0 f) R_j * (H₁ / ((ν₁ : ℝ) - 1)) ^ (q₁ + 1) +
          supNormOn (mixedPartial 0 (q₂ + 1) f) R_j * (H₂ / ((ν₂ : ℝ) - 1)) ^ (q₂ + 1) +
          supNormOn (mixedPartial (q₁ + 1) (q₂ + 1) f) R_j *
            (H₁ / ((ν₁ : ℝ) - 1)) ^ (q₁ + 1) * (H₂ / ((ν₂ : ℝ) - 1)) ^ (q₂ + 1))
      = denom⁻¹ * (H₁ * H₂ * (supNormOn (mixedPartial (q₁ + 1) 0 f) R_j *
            (H₁ / ((ν₁ : ℝ) - 1)) ^ (q₁ + 1)) +
          H₁ * H₂ * (supNormOn (mixedPartial 0 (q₂ + 1) f) R_j *
            (H₂ / ((ν₂ : ℝ) - 1)) ^ (q₂ + 1)) +
          H₁ * H₂ * (supNormOn (mixedPartial (q₁ + 1) (q₂ + 1) f) R_j *
            (H₁ / ((ν₁ : ℝ) - 1)) ^ (q₁ + 1) * (H₂ / ((ν₂ : ℝ) - 1)) ^ (q₂ + 1))) := by ring
    _ ≤ denom⁻¹ * (K₁₀ * H ^ ((5 : ℝ) / 2 + (min q₁ q₂ : ℕ)) +
          K₀₁ * H ^ ((5 : ℝ) / 2 + (min q₁ q₂ : ℕ)) +
          K₁₁ * H ^ ((5 : ℝ) / 2 + (min q₁ q₂ : ℕ))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add hterm₁₀ hterm₀₁) hterm₁₁)
          (by positivity)
    _ = C * H ^ ((5 : ℝ) / 2 + (min q₁ q₂ : ℕ)) := by
        simp only [C, denom, div_eq_mul_inv]; ring

end

end Papers.arxiv_2204_03940
