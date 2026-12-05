module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manuj Verma, Amit Priyadarshi, and
Saurabh Verma, "Fractal dimension for a class of complex-valued fractal interpolation
functions", arXiv:2204.03622 (v1), https://arxiv.org/abs/2204.03622. Original paper
copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2204_03622.HolderDimension
public import Papers.arxiv_2204_03622.OscillationDimension

/-!
# Box-Counting Dimensions of Complex-Valued `α`-Fractal Functions in Hölder Spaces

This module formalizes the exact componentwise `2 - σ` box-counting dimension theorem (together
with the `2 - σ` lower bound on the complex graph box dimensions) for complex-valued `α`-fractal
functions in `H^σ(J)` from Section 3 of Verma, Priyadarshi, and Verma (`arXiv:2204.03622v1`), as
well as a non-degenerate complex witness on `[0, 1]`.

## Main declarations

- `Dynamics.alphaFractal_component_hasBoxDim_and_complex_lowerBoxDim`: exact `2 - σ` box-counting
  dimension of the real and imaginary component graphs and `2 - σ` lower bound on the complex
  graph box dimensions (Theorem 3.11 / ).
- `Dynamics.exists_alphaFractal_holder_boxDim_witness`: concrete non-degenerate witness on `[0, 1]`
  with `σ = 1 / 2` where the real and imaginary component graphs have box dimension `3 / 2`.

## Source correspondence

Formalizes `arXiv:2204.03622v1` (`main.tex`, Section 3, lines 453–519):
- Section 3, Theorem 3.11 (, lines 453–519):
  `Dynamics.alphaFractal_component_hasBoxDim_and_complex_lowerBoxDim`,
  `Dynamics.exists_alphaFractal_holder_boxDim_witness`.

## Formalization Notes

- In Theorem 3.11 (, `arXiv:2204.03622v1`, `main.tex` line 463), the oscillation
  hypothesis is stated with `|t₁ - t₂| ^ σ` instead of Falconer's uniform scale bound `δ ^ σ` used
  on lines 501–516; `Dynamics.alphaFractal_component_hasBoxDim_and_complex_lowerBoxDim` uses the
  repaired `δ ^ σ` bound (see `Counterexamples.lean` for the counterexample to the un-repaired
  wording).
- In Theorem 3.11 (, `arXiv:2204.03622v1`, `main.tex` line 464), the final
  inequality writes `1 ≤ dim_H(G(f^α)) ≤ dim_B(G(f^α)) ≥ 2 - σ`, presupposing equality of lower
  and upper box dimensions; `Dynamics.alphaFractal_component_hasBoxDim_and_complex_lowerBoxDim`
  states `1 ≤ dimH (Set.graphOn (alphaFractal h) J)`,
  `dimH (Set.graphOn (alphaFractal h) J) ≤ Metric.lowerBoxDim (Set.graphOn (alphaFractal h) J)`,
  `ENNReal.ofReal (2 - σ) ≤ Metric.lowerBoxDim (Set.graphOn (alphaFractal h) J)`, and
  `ENNReal.ofReal (2 - σ) ≤ Metric.upperBoxDim (Set.graphOn (alphaFractal h) J)`.
-/

@[expose] public section

open Filter Function Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2204_03622

namespace Dynamics

open _root_.Dynamics

section HolderBoxDimension

private lemma fifSubInvMap_mem_node_Icc {M : ℕ} {x : Fin (M + 1) → ℝ} (hx : StrictMono x)
    (k : Fin M) {u : ℝ} (hu : u ∈ Icc (x k.castSucc) (x k.succ)) :
    fifSubInvMap x k u ∈ Icc (x 0) (x (Fin.last M)) := by
  rw [← image_fifSubMap_Icc hx k] at hu
  rcases hu with ⟨t, ht, rfl⟩; rwa [fifSubInvMap_fifSubMap hx k t]

private lemma abs_re_or_im_alphaFractal_sub_ge_on_subinterval {M : ℕ} [NeZero M]
    {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ} {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α)
    {σ l_b l_α k_fba : ℝ} (hσ : 0 < σ) (hlb : 0 < l_b) (hlα : 0 < l_α) (hkfba : 0 ≤ k_fba)
    (hb_hold : ∀ t₁ ∈ Icc (x 0) (x (Fin.last M)), ∀ t₂ ∈ Icc (x 0) (x (Fin.last M)),
      ‖b t₁ - b t₂‖ ≤ l_b * |t₁ - t₂| ^ σ)
    (hα_hold : ∀ k : Fin M, ∀ t₁ ∈ Icc (x 0) (x (Fin.last M)), ∀ t₂ ∈ Icc (x 0) (x (Fin.last M)),
      ‖α k t₁ - α k t₂‖ ≤ l_α * |t₁ - t₂| ^ σ)
    (hfa_hold : ∀ t₁ ∈ Icc (x 0) (x (Fin.last M)), ∀ t₂ ∈ Icc (x 0) (x (Fin.last M)),
      ‖alphaFractal h t₁ - alphaFractal h t₂‖ ≤ k_fba * |t₁ - t₂| ^ σ)
    (k : Fin M) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (x k.castSucc) (x k.succ))
    (ht₂ : t₂ ∈ Icc (x k.castSucc) (x k.succ)) :
    let J := Icc (x 0) (x (Fin.last M))
    let c := minFifScaleCoeff x
    let M_bound := alphaFractalSupBound x f b α
    let E := 2 * (k_fba + l_b) * alphaSupNorm x α * c ^ (-σ) +
      2 * (supNormOn J b + M_bound) * c ^ (-σ) * l_α
    |((alphaFractal h t₁).re - (f t₁).re) - ((alphaFractal h t₂).re - (f t₂).re)| ≤
        E * |t₁ - t₂| ^ σ ∧
      |((alphaFractal h t₁).im - (f t₁).im) - ((alphaFractal h t₂).im - (f t₂).im)| ≤
        E * |t₁ - t₂| ^ σ := by
  intro J c M_bound E
  let u₁ := fifSubInvMap x k t₁; let u₂ := fifSubInvMap x k t₂
  have hu₁ : u₁ ∈ J := fifSubInvMap_mem_node_Icc h.strictMono k ht₁
  have hu₂ : u₂ ∈ J := fifSubInvMap_mem_node_Icc h.strictMono k ht₂
  have hα_nn : 0 ≤ alphaSupNorm x α := alphaSupNorm_nonneg x α
  have hα_u₁ : ‖α k u₁‖ ≤ alphaSupNorm x α := norm_alpha_le_alphaSupNorm h.continuousOn_scale k hu₁
  have hb_u₂ : ‖b u₂‖ ≤ supNormOn J b := norm_le_supNormOn isCompact_Icc h.continuousOn_base hu₂
  have hfa_u₂ : ‖alphaFractal h u₂‖ ≤ M_bound := norm_alphaFractal_le_supBound h hu₂
  have hterm_bound (g₁ g₂ : ℝ → ℝ) (hg : ∀ a ∈ J, ∀ d ∈ J, |g₁ a - g₁ d| ≤ k_fba * |a - d| ^ σ)
      (hbg : ∀ a ∈ J, ∀ d ∈ J, |g₂ a - g₂ d| ≤ l_b * |a - d| ^ σ)
      (hα_comp : ℝ → ℝ) (hα_c_le : ∀ a ∈ J, |hα_comp a| ≤ alphaSupNorm x α)
      (hα_c_hold : ∀ a ∈ J, ∀ d ∈ J, |hα_comp a - hα_comp d| ≤ l_α * |a - d| ^ σ)
      (hb_c_le : ∀ a ∈ J, |g₂ a| ≤ supNormOn J b)
      (hfa_c_le : ∀ a ∈ J, |g₁ a| ≤ M_bound) :
      |hα_comp u₁ * (g₁ u₁ - g₂ u₁) - hα_comp u₂ * (g₁ u₂ - g₂ u₂)| ≤
        ((k_fba + l_b) * alphaSupNorm x α * c ^ (-σ) +
          (supNormOn J b + M_bound) * c ^ (-σ) * l_α) * |t₁ - t₂| ^ σ := by
    have hsplit : hα_comp u₁ * (g₁ u₁ - g₂ u₁) - hα_comp u₂ * (g₁ u₂ - g₂ u₂) =
        hα_comp u₁ * ((g₁ u₁ - g₁ u₂) - (g₂ u₁ - g₂ u₂)) +
          (hα_comp u₁ - hα_comp u₂) * (g₁ u₂ - g₂ u₂) := by ring
    have hu_pow : |u₁ - u₂| ^ σ ≤ |t₁ - t₂| ^ σ * c ^ (-σ) := by
      rw [Real.rpow_neg (minFifScaleCoeff_pos h.strictMono).le, ← div_eq_mul_inv]
      exact rpow_fifSubInvMap_sub_le h.strictMono hσ k t₁ t₂
    have ht_pow_nn : 0 ≤ |t₁ - t₂| ^ σ := Real.rpow_nonneg (abs_nonneg _) _
    have hc_neg_nn : 0 ≤ c ^ (-σ) := Real.rpow_nonneg (minFifScaleCoeff_pos h.strictMono).le _
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have hkl : 0 ≤ k_fba + l_b := by linarith
    have hlα0 : 0 ≤ l_α := hlα.le
    have hMb0 : 0 ≤ supNormOn J b + M_bound := by
      linarith [(abs_nonneg (g₂ u₂)).trans (hb_c_le u₂ hu₂),
        (abs_nonneg (g₁ u₂)).trans (hfa_c_le u₂ hu₂)]
    calc
      |hα_comp u₁ * ((g₁ u₁ - g₁ u₂) - (g₂ u₁ - g₂ u₂))| +
          |(hα_comp u₁ - hα_comp u₂) * (g₁ u₂ - g₂ u₂)|
          ≤ alphaSupNorm x α * (k_fba * |u₁ - u₂| ^ σ + l_b * |u₁ - u₂| ^ σ) +
              l_α * |u₁ - u₂| ^ σ * (M_bound + supNormOn J b) := by
            rw [abs_mul, abs_mul]
            exact add_le_add
              (mul_le_mul (hα_c_le u₁ hu₁)
                ((abs_sub _ _).trans (add_le_add (hg u₁ hu₁ u₂ hu₂) (hbg u₁ hu₁ u₂ hu₂)))
                (abs_nonneg _) hα_nn)
              (mul_le_mul (hα_c_hold u₁ hu₁ u₂ hu₂)
                ((abs_sub _ _).trans (add_le_add (hfa_c_le u₂ hu₂) (hb_c_le u₂ hu₂)))
                (abs_nonneg _) (mul_nonneg hlα0 (Real.rpow_nonneg (abs_nonneg _) _)))
      _ = (alphaSupNorm x α * (k_fba + l_b) + l_α * (supNormOn J b + M_bound)) *
            |u₁ - u₂| ^ σ := by ring
      _ ≤ (alphaSupNorm x α * (k_fba + l_b) + l_α * (supNormOn J b + M_bound)) *
            (|t₁ - t₂| ^ σ * c ^ (-σ)) :=
            mul_le_mul_of_nonneg_left hu_pow (add_nonneg (mul_nonneg hα_nn hkl)
              (mul_nonneg hlα0 hMb0))
      _ = ((k_fba + l_b) * alphaSupNorm x α * c ^ (-σ) +
            (supNormOn J b + M_bound) * c ^ (-σ) * l_α) * |t₁ - t₂| ^ σ := by ring
  have hfa_re (a : ℝ) (ha : a ∈ J) (d : ℝ) (hd : d ∈ J) :
      |(alphaFractal h a).re - (alphaFractal h d).re| ≤ k_fba * |a - d| ^ σ := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hfa_hold a ha d hd)
  have hfa_im (a : ℝ) (ha : a ∈ J) (d : ℝ) (hd : d ∈ J) :
      |(alphaFractal h a).im - (alphaFractal h d).im| ≤ k_fba * |a - d| ^ σ := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (hfa_hold a ha d hd)
  have hb_re (a : ℝ) (ha : a ∈ J) (d : ℝ) (hd : d ∈ J) :
      |(b a).re - (b d).re| ≤ l_b * |a - d| ^ σ := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hb_hold a ha d hd)
  have hb_im (a : ℝ) (ha : a ∈ J) (d : ℝ) (hd : d ∈ J) :
      |(b a).im - (b d).im| ≤ l_b * |a - d| ^ σ := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (hb_hold a ha d hd)
  have hα_re_le (a : ℝ) (ha : a ∈ J) : |(α k a).re| ≤ alphaSupNorm x α :=
    (Complex.abs_re_le_norm _).trans (norm_alpha_le_alphaSupNorm h.continuousOn_scale k ha)
  have hα_im_le (a : ℝ) (ha : a ∈ J) : |(α k a).im| ≤ alphaSupNorm x α :=
    (Complex.abs_im_le_norm _).trans (norm_alpha_le_alphaSupNorm h.continuousOn_scale k ha)
  have hα_re_hold (a : ℝ) (ha : a ∈ J) (d : ℝ) (hd : d ∈ J) :
      |(α k a).re - (α k d).re| ≤ l_α * |a - d| ^ σ := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hα_hold k a ha d hd)
  have hα_im_hold (a : ℝ) (ha : a ∈ J) (d : ℝ) (hd : d ∈ J) :
      |(α k a).im - (α k d).im| ≤ l_α * |a - d| ^ σ := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (hα_hold k a ha d hd)
  have hb_re_le (a : ℝ) (ha : a ∈ J) : |(b a).re| ≤ supNormOn J b :=
    (Complex.abs_re_le_norm _).trans (norm_le_supNormOn isCompact_Icc h.continuousOn_base ha)
  have hb_im_le (a : ℝ) (ha : a ∈ J) : |(b a).im| ≤ supNormOn J b :=
    (Complex.abs_im_le_norm _).trans (norm_le_supNormOn isCompact_Icc h.continuousOn_base ha)
  have hfa_re_le (a : ℝ) (ha : a ∈ J) : |(alphaFractal h a).re| ≤ M_bound :=
    (Complex.abs_re_le_norm _).trans (norm_alphaFractal_le_supBound h ha)
  have hfa_im_le (a : ℝ) (ha : a ∈ J) : |(alphaFractal h a).im| ≤ M_bound :=
    (Complex.abs_im_le_norm _).trans (norm_alphaFractal_le_supBound h ha)
  have hB11 := hterm_bound (fun a ↦ (alphaFractal h a).re) (fun a ↦ (b a).re)
    hfa_re hb_re (fun a ↦ (α k a).re) hα_re_le hα_re_hold hb_re_le hfa_re_le
  have hB22 := hterm_bound (fun a ↦ (alphaFractal h a).im) (fun a ↦ (b a).im)
    hfa_im hb_im (fun a ↦ (α k a).im) hα_im_le hα_im_hold hb_im_le hfa_im_le
  have hB12 := hterm_bound (fun a ↦ (alphaFractal h a).im) (fun a ↦ (b a).im)
    hfa_im hb_im (fun a ↦ (α k a).re) hα_re_le hα_re_hold hb_im_le hfa_im_le
  have hB21 := hterm_bound (fun a ↦ (alphaFractal h a).re) (fun a ↦ (b a).re)
    hfa_re hb_re (fun a ↦ (α k a).im) hα_im_le hα_im_hold hb_re_le hfa_re_le
  constructor
  · have heq : ((alphaFractal h t₁).re - (f t₁).re) - ((alphaFractal h t₂).re - (f t₂).re) =
        ((α k u₁).re * ((alphaFractal h u₁).re - (b u₁).re) -
            (α k u₂).re * ((alphaFractal h u₂).re - (b u₂).re)) -
          ((α k u₁).im * ((alphaFractal h u₁).im - (b u₁).im) -
            (α k u₂).im * ((alphaFractal h u₂).im - (b u₂).im)) := by
      rw [re_alphaFractal_eq_on_subinterval h k ht₁, re_alphaFractal_eq_on_subinterval h k ht₂]
      dsimp [u₁, u₂]; ring
    rw [heq]
    refine (abs_sub _ _).trans ((add_le_add hB11 hB22).trans_eq ?_)
    dsimp [E]; ring
  · have heq : ((alphaFractal h t₁).im - (f t₁).im) - ((alphaFractal h t₂).im - (f t₂).im) =
        ((α k u₁).re * ((alphaFractal h u₁).im - (b u₁).im) -
            (α k u₂).re * ((alphaFractal h u₂).im - (b u₂).im)) +
          ((α k u₁).im * ((alphaFractal h u₁).re - (b u₁).re) -
            (α k u₂).im * ((alphaFractal h u₂).re - (b u₂).re)) := by
      rw [im_alphaFractal_eq_on_subinterval h k ht₁, im_alphaFractal_eq_on_subinterval h k ht₂]
      dsimp [u₁, u₂]; ring
    rw [heq]
    refine (abs_add_le _ _).trans ((add_le_add hB12 hB21).trans_eq ?_)
    dsimp [E]; ring

private lemma abs_re_or_im_alphaFractal_subinterval_osc_of_small_alpha {M : ℕ} [NeZero M]
    {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ} {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α)
    {σ l_b l_α k_fba l_f₁ l_f₂ δ₀ : ℝ} (hσ : 0 < σ) (hlb : 0 < l_b) (hlα : 0 < l_α)
    (hkfba : 0 ≤ k_fba)
    (hb_hold : ∀ t₁ ∈ Icc (x 0) (x (Fin.last M)), ∀ t₂ ∈ Icc (x 0) (x (Fin.last M)),
      ‖b t₁ - b t₂‖ ≤ l_b * |t₁ - t₂| ^ σ)
    (hα_hold : ∀ k : Fin M, ∀ t₁ ∈ Icc (x 0) (x (Fin.last M)), ∀ t₂ ∈ Icc (x 0) (x (Fin.last M)),
      ‖α k t₁ - α k t₂‖ ≤ l_α * |t₁ - t₂| ^ σ)
    (hfa_hold : ∀ t₁ ∈ Icc (x 0) (x (Fin.last M)), ∀ t₂ ∈ Icc (x 0) (x (Fin.last M)),
      ‖alphaFractal h t₁ - alphaFractal h t₂‖ ≤ k_fba * |t₁ - t₂| ^ σ)
    (hosc₁ : ∀ t₁ ∈ Icc (x 0) (x (Fin.last M)), ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ t₂ ∈ Icc (x 0) (x (Fin.last M)), |t₁ - t₂| ≤ δ ∧ l_f₁ * δ ^ σ ≤ |(f t₁).re - (f t₂).re|)
    (hosc₂ : ∀ t₁ ∈ Icc (x 0) (x (Fin.last M)), ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ t₂ ∈ Icc (x 0) (x (Fin.last M)), |t₁ - t₂| ≤ δ ∧ l_f₂ * δ ^ σ ≤ |(f t₁).im - (f t₂).im|)
    (hsmall :
      let J := Icc (x 0) (x (Fin.last M))
      let c := minFifScaleCoeff x
      let M_bound := alphaFractalSupBound x f b α
      alphaHolderNorm x σ α <
        c ^ σ * min 1
          (min ((l_f₁ - 2 * (supNormOn J b + M_bound) * l_α * c ^ (-σ)) / (2 * (k_fba + l_b)))
            ((l_f₂ - 2 * (supNormOn J b + M_bound) * l_α * c ^ (-σ)) / (2 * (k_fba + l_b))))) :
    let J := Icc (x 0) (x (Fin.last M))
    let k₀ : Fin M := ⟨0, NeZero.pos M⟩
    let I₀ := Icc (x k₀.castSucc) (x k₀.succ)
    let c := minFifScaleCoeff x
    let M_bound := alphaFractalSupBound x f b α
    let E := 2 * (k_fba + l_b) * alphaSupNorm x α * c ^ (-σ) +
      2 * (supNormOn J b + M_bound) * c ^ (-σ) * l_α
    0 < l_f₁ - E ∧ 0 < l_f₂ - E ∧
      (∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ u : ℝ, Icc u (u + 2 * δ) ⊆ I₀ →
        ∃ t₁ ∈ Icc u (u + 2 * δ), ∃ t₂ ∈ Icc u (u + 2 * δ),
          (l_f₁ - E) * δ ^ σ ≤ |(alphaFractal h t₁).re - (alphaFractal h t₂).re|) ∧
      (∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ u : ℝ, Icc u (u + 2 * δ) ⊆ I₀ →
        ∃ t₁ ∈ Icc u (u + 2 * δ), ∃ t₂ ∈ Icc u (u + 2 * δ),
          (l_f₂ - E) * δ ^ σ ≤ |(alphaFractal h t₁).im - (alphaFractal h t₂).im|) := by
  intro J k₀ I₀ c M_bound E
  have hc_pos : 0 < c := minFifScaleCoeff_pos h.strictMono
  have hc_pow_pos : 0 < c ^ σ := Real.rpow_pos_of_pos hc_pos σ
  have hα_sup_le : alphaSupNorm x α ≤ alphaHolderNorm x σ α :=
    alphaSupNorm_le_alphaHolderNorm x σ α
  have hlt1 : alphaHolderNorm x σ α <
      c ^ σ * ((l_f₁ - 2 * (supNormOn J b + M_bound) * l_α * c ^ (-σ)) / (2 * (k_fba + l_b))) :=
    hsmall.trans_le (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (min_le_left _ _)) hc_pow_pos.le)
  have hlt2 : alphaHolderNorm x σ α <
      c ^ σ * ((l_f₂ - 2 * (supNormOn J b + M_bound) * l_α * c ^ (-σ)) / (2 * (k_fba + l_b))) :=
    hsmall.trans_le (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (min_le_right _ _)) hc_pow_pos.le)
  have hklb_pos : 0 < 2 * (k_fba + l_b) := by linarith
  have hL₁_pos : 0 < l_f₁ - E := by
    have h1 := (div_lt_iff₀' hc_pow_pos).mpr hlt1
    have h2 := (lt_div_iff₀ hklb_pos).mp h1
    have h3 : 2 * (k_fba + l_b) * (alphaSupNorm x α / c ^ σ) ≤
        2 * (k_fba + l_b) * (alphaHolderNorm x σ α / c ^ σ) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hα_sup_le hc_pow_pos.le) hklb_pos.le
    have h4 : 2 * (k_fba + l_b) * alphaSupNorm x α * c ^ (-σ) =
        2 * (k_fba + l_b) * (alphaSupNorm x α / c ^ σ) := by
      rw [Real.rpow_neg hc_pos.le, ← div_eq_mul_inv]; ring
    dsimp [E]; linarith
  have hL₂_pos : 0 < l_f₂ - E := by
    have h1 := (div_lt_iff₀' hc_pow_pos).mpr hlt2
    have h2 := (lt_div_iff₀ hklb_pos).mp h1
    have h3 : 2 * (k_fba + l_b) * (alphaSupNorm x α / c ^ σ) ≤
        2 * (k_fba + l_b) * (alphaHolderNorm x σ α / c ^ σ) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hα_sup_le hc_pow_pos.le) hklb_pos.le
    have h4 : 2 * (k_fba + l_b) * alphaSupNorm x α * c ^ (-σ) =
        2 * (k_fba + l_b) * (alphaSupNorm x α / c ^ σ) := by
      rw [Real.rpow_neg hc_pos.le, ← div_eq_mul_inv]; ring
    dsimp [E]; linarith
  have hE_nn : 0 ≤ E := by
    have hα_nn := alphaSupNorm_nonneg x α
    have hc_neg_nn : 0 ≤ c ^ (-σ) := Real.rpow_nonneg hc_pos.le _
    have hlα0 : 0 ≤ l_α := hlα.le
    have hMb0 : 0 ≤ supNormOn J b + M_bound := add_nonneg
      (supNormOn_nonneg isCompact_Icc (nonempty_Icc.mpr (h.strictMono.monotone (Fin.zero_le _)))
        h.continuousOn_base) (alphaFractalSupBound_nonneg h)
    dsimp [E]; positivity
  have hI₀_sub : I₀ ⊆ J := Icc_subset_Icc
    (h.strictMono.monotone (Fin.zero_le _)) (h.strictMono.monotone (Fin.le_last _))
  refine ⟨hL₁_pos, hL₂_pos, ?_, ?_⟩
  · intro δ hδ_pos hδ_lt u hu_sub
    have ht₁_u : u + δ ∈ Icc u (u + 2 * δ) := ⟨by linarith, by linarith⟩
    have ht₁_I₀ : u + δ ∈ I₀ := hu_sub ht₁_u
    obtain ⟨t₂, _, hdist, hosc⟩ := hosc₁ (u + δ) (hI₀_sub ht₁_I₀) δ hδ_pos hδ_lt
    rcases abs_le.mp hdist with ⟨hlo, hhi⟩
    have ht₂_u : t₂ ∈ Icc u (u + 2 * δ) := ⟨by linarith, by linarith⟩
    have hsub := (abs_re_or_im_alphaFractal_sub_ge_on_subinterval h hσ hlb hlα hkfba
      hb_hold hα_hold hfa_hold k₀ ht₁_I₀ (hu_sub ht₂_u)).1
    have hp := hsub.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hdist hσ.le) hE_nn)
    have htri := abs_add_le ((alphaFractal h (u + δ)).re - (alphaFractal h t₂).re)
      (((f (u + δ)).re - (alphaFractal h (u + δ)).re) - ((f t₂).re - (alphaFractal h t₂).re))
    rw [show (alphaFractal h (u + δ)).re - (alphaFractal h t₂).re +
        (((f (u + δ)).re - (alphaFractal h (u + δ)).re) - ((f t₂).re - (alphaFractal h t₂).re)) =
        (f (u + δ)).re - (f t₂).re by ring,
      show ((f (u + δ)).re - (alphaFractal h (u + δ)).re) - ((f t₂).re - (alphaFractal h t₂).re) =
        -(((alphaFractal h (u + δ)).re - (f (u + δ)).re) - ((alphaFractal h t₂).re - (f t₂).re))
        by ring,
      abs_neg] at htri
    exact ⟨u + δ, ht₁_u, t₂, ht₂_u, by dsimp [E, c, J, M_bound] at hp ⊢; linarith⟩
  · intro δ hδ_pos hδ_lt u hu_sub
    have ht₁_u : u + δ ∈ Icc u (u + 2 * δ) := ⟨by linarith, by linarith⟩
    have ht₁_I₀ : u + δ ∈ I₀ := hu_sub ht₁_u
    obtain ⟨t₂, _, hdist, hosc⟩ := hosc₂ (u + δ) (hI₀_sub ht₁_I₀) δ hδ_pos hδ_lt
    rcases abs_le.mp hdist with ⟨hlo, hhi⟩
    have ht₂_u : t₂ ∈ Icc u (u + 2 * δ) := ⟨by linarith, by linarith⟩
    have hsub := (abs_re_or_im_alphaFractal_sub_ge_on_subinterval h hσ hlb hlα hkfba
      hb_hold hα_hold hfa_hold k₀ ht₁_I₀ (hu_sub ht₂_u)).2
    have hp := hsub.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hdist hσ.le) hE_nn)
    have htri := abs_add_le ((alphaFractal h (u + δ)).im - (alphaFractal h t₂).im)
      (((f (u + δ)).im - (alphaFractal h (u + δ)).im) - ((f t₂).im - (alphaFractal h t₂).im))
    rw [show (alphaFractal h (u + δ)).im - (alphaFractal h t₂).im +
        (((f (u + δ)).im - (alphaFractal h (u + δ)).im) - ((f t₂).im - (alphaFractal h t₂).im)) =
        (f (u + δ)).im - (f t₂).im by ring,
      show ((f (u + δ)).im - (alphaFractal h (u + δ)).im) - ((f t₂).im - (alphaFractal h t₂).im) =
        -(((alphaFractal h (u + δ)).im - (f (u + δ)).im) - ((alphaFractal h t₂).im - (f t₂).im))
        by ring,
      abs_neg] at htri
    exact ⟨u + δ, ht₁_u, t₂, ht₂_u, by dsimp [E, c, J, M_bound] at hp ⊢; linarith⟩

/-- Componentwise exact box-counting dimensions `2 - σ`, Hausdorff-to-box dimension bounds, and
complex graph box-dimension lower bounds `2 - σ` for complex-valued `α`-fractal functions
(Theorem 3.11 / , repaired with Falconer's uniform oscillation bound `δ ^ σ`). -/
theorem alphaFractal_component_hasBoxDim_and_complex_lowerBoxDim {M : ℕ} [NeZero M]
    {x : Fin (M + 1) → ℝ} {f b : ℝ → ℂ} {α : Fin M → ℝ → ℂ} (h : IsAlphaFractalData x f b α)
    {σ l_f l_b l_α k_fba l_f₁ l_f₂ δ₀ : ℝ} (hσ : σ ∈ Ioc (0 : ℝ) 1)
    (hlf : 0 < l_f) (hlb : 0 < l_b) (hlα : 0 < l_α) (hlf₁ : 0 < l_f₁) (hlf₂ : 0 < l_f₂)
    (hδ₀ : 0 < δ₀)
    (hf_hold : ∀ t₁ ∈ Icc (x 0) (x (Fin.last M)), ∀ t₂ ∈ Icc (x 0) (x (Fin.last M)),
      ‖f t₁ - f t₂‖ ≤ l_f * |t₁ - t₂| ^ σ)
    (hb_hold : ∀ t₁ ∈ Icc (x 0) (x (Fin.last M)), ∀ t₂ ∈ Icc (x 0) (x (Fin.last M)),
      ‖b t₁ - b t₂‖ ≤ l_b * |t₁ - t₂| ^ σ)
    (hα_hold : ∀ k : Fin M, ∀ t₁ ∈ Icc (x 0) (x (Fin.last M)), ∀ t₂ ∈ Icc (x 0) (x (Fin.last M)),
      ‖α k t₁ - α k t₂‖ ≤ l_α * |t₁ - t₂| ^ σ)
    (hfa_hold : ∀ t₁ ∈ Icc (x 0) (x (Fin.last M)), ∀ t₂ ∈ Icc (x 0) (x (Fin.last M)),
      ‖alphaFractal h t₁ - alphaFractal h t₂‖ ≤ k_fba * |t₁ - t₂| ^ σ)
    (hosc₁ : ∀ t₁ ∈ Icc (x 0) (x (Fin.last M)), ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ t₂ ∈ Icc (x 0) (x (Fin.last M)), |t₁ - t₂| ≤ δ ∧ l_f₁ * δ ^ σ ≤ |(f t₁).re - (f t₂).re|)
    (hosc₂ : ∀ t₁ ∈ Icc (x 0) (x (Fin.last M)), ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ t₂ ∈ Icc (x 0) (x (Fin.last M)), |t₁ - t₂| ≤ δ ∧ l_f₂ * δ ^ σ ≤ |(f t₁).im - (f t₂).im|)
    (hsmall :
      let J := Icc (x 0) (x (Fin.last M))
      let c := minFifScaleCoeff x
      let M_bound := alphaFractalSupBound x f b α
      alphaHolderNorm x σ α <
        c ^ σ * min 1
          (min ((l_f₁ - 2 * (supNormOn J b + M_bound) * l_α * c ^ (-σ)) / (2 * (k_fba + l_b)))
            ((l_f₂ - 2 * (supNormOn J b + M_bound) * l_α * c ^ (-σ)) / (2 * (k_fba + l_b))))) :
    let J := Icc (x 0) (x (Fin.last M))
    (1 ≤ dimH (graphOn (fun t ↦ (alphaFractal h t).re) J) ∧
        dimH (graphOn (fun t ↦ (alphaFractal h t).re) J) ≤ ENNReal.ofReal (2 - σ) ∧
        Metric.HasBoxDim (graphOn (fun t ↦ (alphaFractal h t).re) J) (ENNReal.ofReal (2 - σ))) ∧
      (1 ≤ dimH (graphOn (fun t ↦ (alphaFractal h t).im) J) ∧
        dimH (graphOn (fun t ↦ (alphaFractal h t).im) J) ≤ ENNReal.ofReal (2 - σ) ∧
        Metric.HasBoxDim (graphOn (fun t ↦ (alphaFractal h t).im) J) (ENNReal.ofReal (2 - σ))) ∧
      1 ≤ dimH (graphOn (alphaFractal h) J) ∧
      dimH (graphOn (alphaFractal h) J) ≤ Metric.lowerBoxDim (graphOn (alphaFractal h) J) ∧
      ENNReal.ofReal (2 - σ) ≤ Metric.lowerBoxDim (graphOn (alphaFractal h) J) ∧
      ENNReal.ofReal (2 - σ) ≤ Metric.upperBoxDim (graphOn (alphaFractal h) J) := by
  intro J
  have _ := And.intro hlf (And.intro hlf₁ (And.intro hlf₂ hf_hold))
  have hx_lt : x 0 < x (Fin.last M) := h.strictMono (Fin.lt_def.mpr (NeZero.pos M))
  have hk_nn : 0 ≤ k_fba := by
    have h0 := (norm_nonneg _).trans
      (hfa_hold (x 0) (left_mem_Icc.mpr hx_lt.le) (x (Fin.last M)) (right_mem_Icc.mpr hx_lt.le))
    have hp : 0 < |x 0 - x (Fin.last M)| ^ σ :=
      Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hx_lt.ne)) σ
    exact nonneg_of_mul_nonneg_left h0 hp
  have hre_hold_nn :
      ∃ K : ℝ≥0, HolderOnWith K ⟨σ, hσ.1.le⟩ (fun t ↦ (alphaFractal h t).re) J := by
    refine ⟨Real.toNNReal k_fba, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
    change ENNReal.ofReal |(alphaFractal h t₁).re - (alphaFractal h t₂).re| ≤
      ↑(Real.toNNReal k_fba) * ENNReal.ofReal |t₁ - t₂| ^ σ
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hσ.1.le, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (Real.toNNReal k_fba).coe_nonneg,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.toNNReal k_fba).coe_nonneg
        (Real.rpow_nonneg (abs_nonneg _) _)),
      Real.coe_toNNReal _ hk_nn, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hfa_hold t₁ ht₁ t₂ ht₂)
  have him_hold_nn :
      ∃ K : ℝ≥0, HolderOnWith K ⟨σ, hσ.1.le⟩ (fun t ↦ (alphaFractal h t).im) J := by
    refine ⟨Real.toNNReal k_fba, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
    change ENNReal.ofReal |(alphaFractal h t₁).im - (alphaFractal h t₂).im| ≤
      ↑(Real.toNNReal k_fba) * ENNReal.ofReal |t₁ - t₂| ^ σ
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hσ.1.le, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (Real.toNNReal k_fba).coe_nonneg,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.toNNReal k_fba).coe_nonneg
        (Real.rpow_nonneg (abs_nonneg _) _)),
      Real.coe_toNNReal _ hk_nn, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (hfa_hold t₁ ht₁ t₂ ht₂)
  obtain ⟨K_re, hK_re⟩ := hre_hold_nn
  obtain ⟨K_im, hK_im⟩ := him_hold_nn
  have hre_cont : ContinuousOn (fun t ↦ (alphaFractal h t).re) J :=
    Complex.continuous_re.comp_continuousOn (continuousOn_alphaFractal h)
  have him_cont : ContinuousOn (fun t ↦ (alphaFractal h t).im) J :=
    Complex.continuous_im.comp_continuousOn (continuousOn_alphaFractal h)
  have hre_ub : Metric.upperBoxDim (graphOn (fun t ↦ (alphaFractal h t).re) J) ≤
      ENNReal.ofReal (2 - σ) :=
    HolderOnWith.upperBoxDim_graphOn_Icc_le hx_lt.le hσ.1 hσ.2 hK_re
  have him_ub : Metric.upperBoxDim (graphOn (fun t ↦ (alphaFractal h t).im) J) ≤
      ENNReal.ofReal (2 - σ) :=
    HolderOnWith.upperBoxDim_graphOn_Icc_le hx_lt.le hσ.1 hσ.2 hK_im
  let k₀ : Fin M := ⟨0, NeZero.pos M⟩
  let I₀ := Icc (x k₀.castSucc) (x k₀.succ)
  have hk₀_lt : x k₀.castSucc < x k₀.succ := h.strictMono Fin.castSucc_lt_succ
  have hI₀_sub : I₀ ⊆ J := Icc_subset_Icc
    (h.strictMono.monotone (Fin.zero_le _)) (h.strictMono.monotone (Fin.le_last _))
  obtain ⟨hL₁, hL₂, hosc_re, hosc_im⟩ :=
    abs_re_or_im_alphaFractal_subinterval_osc_of_small_alpha h hσ.1 hlb hlα hk_nn hb_hold hα_hold
      hfa_hold hosc₁ hosc₂ hsmall
  have hre_lb : ENNReal.ofReal (2 - σ) ≤
      Metric.lowerBoxDim (graphOn (fun t ↦ (alphaFractal h t).re) J) :=
    (Metric.two_sub_le_lowerBoxDim_graphOn_Icc_of_subinterval_oscillation hk₀_lt hσ hL₁ hδ₀
      (hre_cont.mono hI₀_sub) hosc_re).trans (Metric.lowerBoxDim_mono (image_mono hI₀_sub))
  have him_lb : ENNReal.ofReal (2 - σ) ≤
      Metric.lowerBoxDim (graphOn (fun t ↦ (alphaFractal h t).im) J) :=
    (Metric.two_sub_le_lowerBoxDim_graphOn_Icc_of_subinterval_oscillation hk₀_lt hσ hL₂ hδ₀
      (him_cont.mono hI₀_sub) hosc_im).trans (Metric.lowerBoxDim_mono (image_mono hI₀_sub))
  have hre_box :
      Metric.HasBoxDim (graphOn (fun t ↦ (alphaFractal h t).re) J) (ENNReal.ofReal (2 - σ)) :=
    Metric.hasBoxDim_iff.mpr
      ⟨le_antisymm ((Metric.lowerBoxDim_le_upperBoxDim _).trans hre_ub) hre_lb,
        le_antisymm hre_ub (hre_lb.trans (Metric.lowerBoxDim_le_upperBoxDim _))⟩
  have him_box :
      Metric.HasBoxDim (graphOn (fun t ↦ (alphaFractal h t).im) J) (ENNReal.ofReal (2 - σ)) :=
    Metric.hasBoxDim_iff.mpr
      ⟨le_antisymm ((Metric.lowerBoxDim_le_upperBoxDim _).trans him_ub) him_lb,
        le_antisymm him_ub (him_lb.trans (Metric.lowerBoxDim_le_upperBoxDim _))⟩
  have hre_dimH := (Metric.dimH_Icc_eq_one hx_lt).symm.trans_le
    (Metric.dimH_le_dimH_graphOn (fun t ↦ (alphaFractal h t).re) J)
  have him_dimH := (Metric.dimH_Icc_eq_one hx_lt).symm.trans_le
    (Metric.dimH_le_dimH_graphOn (fun t ↦ (alphaFractal h t).im) J)
  have hcx_dimH := (Metric.dimH_Icc_eq_one hx_lt).symm.trans_le
    (Metric.dimH_le_dimH_graphOn (alphaFractal h) J)
  have hre_dimH_le : dimH (graphOn (fun t ↦ (alphaFractal h t).re) J) ≤ ENNReal.ofReal (2 - σ) :=
    (Metric.dimH_le_lowerBoxDim _).trans_eq hre_box.lowerBoxDim_eq
  have him_dimH_le : dimH (graphOn (fun t ↦ (alphaFractal h t).im) J) ≤ ENNReal.ofReal (2 - σ) :=
    (Metric.dimH_le_lowerBoxDim _).trans_eq him_box.lowerBoxDim_eq
  have hfa_re_im :
      (fun t ↦ (((alphaFractal h t).re : ℂ) + ((alphaFractal h t).im : ℂ) * Complex.I)) =
        alphaFractal h :=
    funext fun t ↦ Complex.re_add_im (alphaFractal h t)
  have hcx_lbox := Complex.max_lowerBoxDim_graphOn_le
    (s := J) (fun t ↦ (alphaFractal h t).re) (fun t ↦ (alphaFractal h t).im)
  have hcx_ubox := Complex.max_upperBoxDim_graphOn_le
    (s := J) (fun t ↦ (alphaFractal h t).re) (fun t ↦ (alphaFractal h t).im)
  rw [hfa_re_im] at hcx_lbox hcx_ubox
  refine ⟨⟨hre_dimH, hre_dimH_le, hre_box⟩, ⟨him_dimH, him_dimH_le, him_box⟩,
    hcx_dimH, Metric.dimH_le_lowerBoxDim _, ?_, ?_⟩
  · exact hre_lb.trans ((le_max_left _ _).trans hcx_lbox)
  · exact (him_lb.trans (Metric.lowerBoxDim_le_upperBoxDim _)).trans
      ((le_max_right _ _).trans hcx_ubox)

/-- Non-vacuity witness for `Dynamics.alphaFractal_component_hasBoxDim_and_complex_lowerBoxDim` on
`[0, 1]` with `σ = 1 / 2`: a non-trivial complex-valued `α`-fractal function whose real and
imaginary component graphs both have exact box dimension `3 / 2` and whose complex graph has lower
box dimension at least `3 / 2`. -/
theorem exists_alphaFractal_holder_boxDim_witness :
    ∃ (x : Fin 3 → ℝ) (f b : ℝ → ℂ) (α : Fin 2 → ℝ → ℂ)
      (h : IsAlphaFractalData x f b α)
      (l_f l_b l_α k_fba l_f₁ l_f₂ δ₀ : ℝ),
      x 0 = 0 ∧ x (Fin.last 2) = 1 ∧
      (∃ t ∈ Icc (0 : ℝ) 1, b t ≠ f t) ∧
      (∃ t ∈ Icc (0 : ℝ) 1, alphaFractal h t ≠ f t) ∧
      (∀ (k : Fin 2), ∀ t ∈ Icc (0 : ℝ) 1, α k t ≠ 0) ∧
      0 < l_f ∧ 0 < l_b ∧ 0 < l_α ∧ 0 < k_fba ∧ 0 < l_f₁ ∧ 0 < l_f₂ ∧ 0 < δ₀ ∧
      (∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, ‖f t₁ - f t₂‖ ≤ l_f * |t₁ - t₂| ^ (1 / 2 : ℝ)) ∧
      (∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, ‖b t₁ - b t₂‖ ≤ l_b * |t₁ - t₂| ^ (1 / 2 : ℝ)) ∧
      (∀ (k : Fin 2), ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
        ‖α k t₁ - α k t₂‖ ≤ l_α * |t₁ - t₂| ^ (1 / 2 : ℝ)) ∧
      (∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
        ‖alphaFractal h t₁ - alphaFractal h t₂‖ ≤ k_fba * |t₁ - t₂| ^ (1 / 2 : ℝ)) ∧
      (∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ → δ < δ₀ →
        ∃ t₂ ∈ Icc (0 : ℝ) 1, |t₁ - t₂| ≤ δ ∧ l_f₁ * δ ^ (1 / 2 : ℝ) ≤ |(f t₁).re - (f t₂).re|) ∧
      (∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ → δ < δ₀ →
        ∃ t₂ ∈ Icc (0 : ℝ) 1, |t₁ - t₂| ≤ δ ∧ l_f₂ * δ ^ (1 / 2 : ℝ) ≤ |(f t₁).im - (f t₂).im|) ∧
      (let J := Icc (x 0) (x (Fin.last 2))
       let c := minFifScaleCoeff x
       let M_bound := alphaFractalSupBound x f b α
       alphaHolderNorm x (1 / 2) α <
         c ^ (1 / 2 : ℝ) * min 1
           (min ((l_f₁ - 2 * (supNormOn J b + M_bound) * l_α * c ^ (-(1 / 2 : ℝ))) /
                   (2 * (k_fba + l_b)))
             ((l_f₂ - 2 * (supNormOn J b + M_bound) * l_α * c ^ (-(1 / 2 : ℝ))) /
                   (2 * (k_fba + l_b))))) ∧
      Metric.HasBoxDim (graphOn (fun t ↦ (alphaFractal h t).re) (Icc 0 1))
        (ENNReal.ofReal (3 / 2)) ∧
      Metric.HasBoxDim (graphOn (fun t ↦ (alphaFractal h t).im) (Icc 0 1))
        (ENNReal.ofReal (3 / 2)) ∧
      ENNReal.ofReal (3 / 2) ≤ Metric.lowerBoxDim (graphOn (alphaFractal h) (Icc 0 1)) := by
  let x : Fin 3 → ℝ := fun n ↦ (n : ℝ) / 2
  have hx : StrictMono x := by
    intro a b hab
    dsimp [x]
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by norm_num)
  have hx0 : x 0 = 0 := by norm_num [x]
  have hx1 : x 1 = 1 / 2 := by norm_num [x]
  have hx2 : x (Fin.last 2) = 1 := by norm_num [x, Fin.last]
  have hJ_eq : Icc (x 0) (x (Fin.last 2)) = Icc (0 : ℝ) 1 := by rw [hx0, hx2]
  have hc_eq : minFifScaleCoeff x = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · exact (minFifScaleCoeff_le hx 0).trans_eq (by
        rw [fifScaleCoeff_apply]; norm_num [x, Fin.last])
    · rw [minFifScaleCoeff_def, show (1 / 2 : ℝ) = ((1 / 2 : ℝ≥0) : ℝ) by norm_num,
        NNReal.coe_le_coe, Finset.le_inf'_iff]
      intro k _
      have hk_val : fifScaleCoeff x k = 1 / 2 := by
        fin_cases k <;> rw [fifScaleCoeff_apply] <;> norm_num [x, Fin.last]
      rw [hk_val, Real.toNNReal_of_nonneg (by norm_num)]
      exact le_rfl
  let f : ℝ → ℂ := fun t ↦
    (Real.lacunaryHalfHolder t : ℂ) + (Real.lacunaryHalfHolder t : ℂ) * Complex.I
  let b : ℝ → ℂ := fun _ ↦ 0
  let C_lac : ℝ≥0 := 2 * (Real.lacBase : ℝ≥0) + 1
  have hf_hold_nn : HolderWith (C_lac + C_lac) (1 / 2 : ℝ≥0) f := by
    rw [← holderOnWith_univ]
    exact HolderOnWith.complex_add_mul_I
      (Real.holderWith_lacunaryHalfHolder.holderOnWith univ)
      (Real.holderWith_lacunaryHalfHolder.holderOnWith univ)
  let l_f : ℝ := ((C_lac + C_lac : ℝ≥0) : ℝ) + 1
  have hlf_pos : 0 < l_f := by positivity
  have hf_hold : ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
      ‖f t₁ - f t₂‖ ≤ l_f * |t₁ - t₂| ^ (1 / 2 : ℝ) := by
    intro t₁ _ t₂ _
    have hd := hf_hold_nn.edist_le t₁ t₂
    rw [edist_dist, edist_dist] at hd
    change ENNReal.ofReal (dist (f t₁) (f t₂)) ≤
      ↑(C_lac + C_lac) * ENNReal.ofReal (dist t₁ t₂) ^ (1 / 2 : ℝ) at hd
    rw [dist_eq_norm, Real.dist_eq,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (C_lac + C_lac).coe_nonneg, ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (C_lac + C_lac).coe_nonneg (Real.rpow_nonneg (abs_nonneg _) _))] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right (by dsimp [l_f]; linarith)
      (Real.rpow_nonneg (abs_nonneg _) _))
  obtain ⟨c₁, hc₁, δ₁, hδ₁, hosc_lac⟩ := Real.exists_lower_oscillation_lacunaryHalfHolder
  let c_pow : ℝ := (1 / 2 : ℝ) ^ (1 / 2 : ℝ)
  have hc_pow_pos : 0 < c_pow := Real.rpow_pos_of_pos (by norm_num) _
  have hc_neg_pos : 0 < (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hc_half : (1 / 2 : ℝ) ≤ c_pow := by
    dsimp [c_pow]
    exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq' (Real.rpow_one _)
  have hc_neg_le_two : (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 := by
    rw [Real.rpow_neg (by norm_num)]
    exact (inv_anti₀ (by norm_num) hc_half).trans_eq (by norm_num)
  let M_cap : ℝ := 2 * l_f + 1
  let l_α : ℝ := min 1 (c₁ / (32 * M_cap))
  have hlα_pos : 0 < l_α := lt_min zero_lt_one (div_pos hc₁ (by positivity))
  let k_fba : ℝ := 8 * l_f
  have hkfba_pos : 0 < k_fba := by positivity
  let ε : ℝ := min (1 / 16) (c_pow * (c₁ / 2) / (32 * (l_f + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (mul_pos hc_pow_pos (half_pos hc₁))
    (by positivity))
  have hε_le_sixteenth : ε ≤ 1 / 16 := min_le_left _ _
  let α : Fin 2 → ℝ → ℂ := fun _ _ ↦ (ε : ℂ)
  have hα_sem : alphaHolderSeminorm x (1 / 2) α = 0 := by
    rw [alphaHolderSeminorm_def, ← NNReal.coe_zero, NNReal.coe_inj]
    change (Finset.univ.sup fun k : Fin 2 ↦
      Real.toNNReal (holderSeminormOn (Icc (x 0) (x (Fin.last 2))) (1 / 2) (α k))) = ⊥
    rw [Finset.sup_eq_bot_iff]
    intro k _
    rw [bot_eq_zero, Real.toNNReal_eq_zero]
    exact holderSeminormOn_le_of_bound le_rfl fun _ _ _ _ ↦ by simp [α]
  have hα_sup : alphaSupNorm x α = ε := by
    rw [alphaSupNorm_def, hJ_eq]
    have hsup_k (k : Fin 2) : supNormOn (Icc 0 1) (α k) = ε := by
      refine le_antisymm ((supNormOn_le_iff isCompact_Icc (nonempty_Icc.mpr zero_le_one)
        continuousOn_const).mpr fun _ _ ↦ by
        simp [Complex.norm_real, abs_of_pos hε_pos]) ?_
      have h0 := norm_le_supNormOn isCompact_Icc (continuousOn_const (c := (ε : ℂ)))
        (left_mem_Icc.mpr zero_le_one)
      simpa [α, Complex.norm_real, abs_of_pos hε_pos] using h0
    simp only [hsup_k, Real.toNNReal_of_nonneg hε_pos.le]
    exact (congrArg NNReal.toReal
      (Finset.sup_const Finset.univ_nonempty (⟨ε, hε_pos.le⟩ : ℝ≥0))).trans rfl
  have hα_norm : alphaHolderNorm x (1 / 2) α = ε := by
    rw [alphaHolderNorm_def, hα_sup, hα_sem, add_zero]
  have hα_div_lt : alphaHolderNorm x (1 / 2) α / (minFifScaleCoeff x) ^ (1 / 2 : ℝ) < 1 := by
    rw [hα_norm, hc_eq, div_lt_iff₀ hc_pow_pos, one_mul]
    linarith
  have hf_cont : Continuous f :=
    (Complex.continuous_ofReal.comp Real.continuous_lacunaryHalfHolder).add
      ((Complex.continuous_ofReal.comp Real.continuous_lacunaryHalfHolder).mul continuous_const)
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 0 := by simp [f]
  have hdata : IsAlphaFractalData x f b α :=
    isAlphaFractalData_of_alphaHolderNorm_lt hx (by norm_num)
      hf_cont.continuousOn continuousOn_const
      (by rw [hx0, hf0]) (by rw [hx2, hf1])
      (fun _ ↦ continuousOn_const) hα_div_lt
  have hf_sup_le : supNormOn (Icc 0 1) f ≤ l_f := by
    refine (supNormOn_le_iff isCompact_Icc (nonempty_Icc.mpr zero_le_one)
      hf_cont.continuousOn).mpr fun t ht ↦ ?_
    have h0 := hf_hold t ht 0 (left_mem_Icc.mpr zero_le_one)
    rw [hf0, sub_zero, sub_zero, abs_of_nonneg ht.1] at h0
    exact h0.trans (mul_le_of_le_one_right hlf_pos.le
      (Real.rpow_le_one ht.1 ht.2 (by norm_num)))
  have hM_bound_le : alphaFractalSupBound x f b α ≤ M_cap := by
    rw [alphaFractalSupBound_def, hJ_eq, hα_sup]
    have hb0_eq : f - b = f := by ext t; simp [b]
    rw [hb0_eq]
    have hdiv_le : ε / (1 - ε) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hf_nn := supNormOn_nonneg isCompact_Icc (nonempty_Icc.mpr zero_le_one)
      hf_cont.continuousOn
    dsimp [M_cap]; nlinarith
  have hb_sup_zero : supNormOn (Icc (x 0) (x (Fin.last 2))) b = 0 := by
    rw [hJ_eq]
    refine le_antisymm ((supNormOn_le_iff isCompact_Icc (nonempty_Icc.mpr zero_le_one)
      continuousOn_const).mpr fun _ _ ↦ by simp)
      (supNormOn_nonneg isCompact_Icc (nonempty_Icc.mpr zero_le_one) continuousOn_const)
  have hsmall_wit :
      let J := Icc (x 0) (x (Fin.last 2))
      let c := minFifScaleCoeff x
      let M_bound := alphaFractalSupBound x f b α
      alphaHolderNorm x (1 / 2) α <
        c ^ (1 / 2 : ℝ) * min 1
          (min ((c₁ - 2 * (supNormOn J b + M_bound) * l_α * c ^ (-(1 / 2 : ℝ))) /
                  (2 * (k_fba + 1)))
            ((c₁ - 2 * (supNormOn J b + M_bound) * l_α * c ^ (-(1 / 2 : ℝ))) /
                  (2 * (k_fba + 1)))) := by
    dsimp only
    rw [hα_norm, hc_eq, hb_sup_zero, zero_add]
    have hnum_ge : c₁ / 2 ≤
        c₁ - 2 * alphaFractalSupBound x f b α * l_α * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hlα_le : l_α ≤ c₁ / (32 * M_cap) := min_le_right _ _
      have hM_nn := alphaFractalSupBound_nonneg hdata
      have hprod : 2 * alphaFractalSupBound x f b α * l_α * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          c₁ / 2 := by
        calc
          2 * alphaFractalSupBound x f b α * l_α * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))
              ≤ 2 * M_cap * (c₁ / (32 * M_cap)) * 2 := by
                have h1 :
                    2 * alphaFractalSupBound x f b α * l_α ≤ 2 * M_cap * (c₁ / (32 * M_cap)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hM_bound_le (by norm_num)) hlα_le
                    hlα_pos.le (by positivity)
                exact mul_le_mul h1 hc_neg_le_two hc_neg_pos.le (by positivity)
          _ = c₁ / 8 := by
                have hM_ne : M_cap ≠ 0 := by dsimp [M_cap]; linarith
                field_simp [hM_ne]; ring
          _ ≤ c₁ / 2 := by linarith
      linarith
    have hden_lt : 2 * (k_fba + 1) < 32 * (l_f + 1) := by
      dsimp [k_fba]; linarith
    have hq_gt : (c₁ / 2) / (32 * (l_f + 1)) <
        (c₁ - 2 * alphaFractalSupBound x f b α * l_α * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) /
          (2 * (k_fba + 1)) := by
      calc
        (c₁ / 2) / (32 * (l_f + 1))
            < (c₁ / 2) / (2 * (k_fba + 1)) :=
              div_lt_div_of_pos_left (half_pos hc₁) (by positivity) hden_lt
        _ ≤ _ := div_le_div_of_nonneg_right hnum_ge (by positivity)
    have hc₁_le : c₁ ≤ l_f := by
      let δ_test : ℝ := min (1 / 2) (δ₁ / 2)
      have hδt_pos : 0 < δ_test := lt_min (by norm_num) (half_pos hδ₁)
      have hδt_lt : δ_test < δ₁ := min_lt_iff.mpr (Or.inr (half_lt_self hδ₁))
      obtain ⟨t₂, ht₂, hdist, hosc⟩ :=
        hosc_lac 0 (left_mem_Icc.mpr zero_le_one) δ_test hδt_pos hδt_lt
      have h0 : ‖f 0 - f t₂‖ ≤ l_f * |0 - t₂| ^ (1 / 2 : ℝ) :=
        hf_hold 0 (left_mem_Icc.mpr zero_le_one) t₂ ht₂
      have hre_le : |Real.lacunaryHalfHolder 0 - Real.lacunaryHalfHolder t₂| ≤ ‖f 0 - f t₂‖ := by
        have hre_eq : Real.lacunaryHalfHolder 0 - Real.lacunaryHalfHolder t₂ = (f 0 - f t₂).re := by
          simp [f]
        rw [hre_eq]
        exact Complex.abs_re_le_norm _
      have hpow_le : |0 - t₂| ^ (1 / 2 : ℝ) ≤ δ_test ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (abs_nonneg _) hdist (by norm_num)
      have hpow_pos : 0 < δ_test ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hδt_pos _
      have hmul : c₁ * δ_test ^ (1 / 2 : ℝ) ≤ l_f * δ_test ^ (1 / 2 : ℝ) :=
        hosc.trans (hre_le.trans (h0.trans (mul_le_mul_of_nonneg_left hpow_le hlf_pos.le)))
      exact le_of_mul_le_mul_right hmul hpow_pos
    have hmin_lt : min 1 ((c₁ / 2) / (32 * (l_f + 1))) <
        min 1
          (min ((c₁ - 2 * alphaFractalSupBound x f b α * l_α * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) /
                  (2 * (k_fba + 1)))
            ((c₁ - 2 * alphaFractalSupBound x f b α * l_α * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) /
                  (2 * (k_fba + 1)))) := by
      rw [lt_min_iff, lt_min_iff]
      refine ⟨min_lt_iff.mpr (Or.inr ?_), ?_, ?_⟩
      · rw [div_lt_one (by positivity)]; linarith
      · exact (min_le_right _ _).trans_lt hq_gt
      · exact (min_le_right _ _).trans_lt hq_gt
    have hε_le_min : ε ≤ c_pow * min 1 ((c₁ / 2) / (32 * (l_f + 1))) := by
      rw [← div_le_iff₀' hc_pow_pos, le_min_iff]
      refine ⟨?_, ?_⟩
      · have h16 : ε ≤ 1 / 16 := hε_le_sixteenth
        rw [div_le_one hc_pow_pos]
        linarith
      · have hε_le2 : ε ≤ c_pow * (c₁ / 2) / (32 * (l_f + 1)) := min_le_right _ _
        rw [div_le_iff₀' hc_pow_pos]
        have heq_term : c_pow * ((c₁ / 2) / (32 * (l_f + 1))) =
            c_pow * (c₁ / 2) / (32 * (l_f + 1)) := by ring
        linarith
    exact hε_le_min.trans_lt (mul_lt_mul_of_pos_left hmin_lt hc_pow_pos)
  have hfa_hold : ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
      ‖alphaFractal hdata t₁ - alphaFractal hdata t₂‖ ≤ k_fba * |t₁ - t₂| ^ (1 / 2 : ℝ) := by
    have hα_hw (k : Fin 2) :
        ∃ K_α : ℝ≥0, HolderOnWith K_α ⟨1 / 2, by norm_num⟩ (α k) (Icc (x 0) (x (Fin.last 2))) := by
      refine ⟨Real.toNNReal 0, holderOnWith_of_norm_bound (by norm_num) le_rfl fun _ _ _ _ ↦ ?_⟩
      dsimp [α]; rw [sub_self, norm_zero, zero_mul]
    have hpt := holderOnWith_alphaFractal_with_bound hdata (by norm_num : (0 : ℝ) < 1 / 2)
      hlf_pos.le (le_rfl : (0 : ℝ) ≤ 0) (hJ_eq ▸ hf_hold)
      (fun _ _ _ _ ↦ by dsimp [b]; rw [sub_self, norm_zero, zero_mul])
      hα_hw hα_div_lt le_rfl le_rfl
    dsimp only at hpt
    rw [hα_norm, hα_sem, hc_eq, hJ_eq] at hpt
    set r₀ : ℝ := ε / c_pow
    have hr₀_nn : 0 ≤ r₀ := div_nonneg hε_pos.le hc_pow_pos.le
    have hε_div_le : r₀ ≤ 1 / 8 :=
      (div_le_iff₀ hc_pow_pos).mpr (by nlinarith)
    have h1r₀_ge : 7 / 8 ≤ 1 - r₀ := by linarith
    have hKbd_le : r₀ * (l_f + 0) / (1 - r₀) ≤ (1 / 7) * l_f := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hKbd_nn : 0 ≤ r₀ * (l_f + 0) / (1 - r₀) :=
      div_nonneg (mul_nonneg hr₀_nn (by linarith)) (by linarith)
    set S : ℝ := supNormOn (Icc 0 1) (f - alphaFractal hdata) +
      supNormOn (Icc 0 1) (alphaFractal hdata - f) + supNormOn (Icc 0 1) (f - b)
    have hC_le : r₀ * (2 * (r₀ * (l_f + 0) / (1 - r₀)) + l_f + 0) +
        0 / c_pow * S ≤ l_f := by
      rw [zero_div, zero_mul, add_zero]
      nlinarith
    have hB_le : (r₀ * (2 * (r₀ * (l_f + 0) / (1 - r₀)) + l_f + 0) + 0 / c_pow * S) /
        (1 - r₀) ≤ 2 * l_f := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    intro t₁ ht₁ t₂ ht₂
    refine (hpt t₁ ht₁ t₂ ht₂).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _))
    dsimp [k_fba]; linarith
  have hosc_re : ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ → δ < δ₁ →
      ∃ t₂ ∈ Icc (0 : ℝ) 1, |t₁ - t₂| ≤ δ ∧
        c₁ * δ ^ (1 / 2 : ℝ) ≤ |(f t₁).re - (f t₂).re| := by
    intro t₁ ht₁ δ hδ_pos hδ_lt
    obtain ⟨t₂, ht₂, hdist, hosc⟩ := hosc_lac t₁ ht₁ δ hδ_pos hδ_lt
    exact ⟨t₂, ht₂, hdist, by simpa [f] using hosc⟩
  have hosc_im : ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ → δ < δ₁ →
      ∃ t₂ ∈ Icc (0 : ℝ) 1, |t₁ - t₂| ≤ δ ∧
        c₁ * δ ^ (1 / 2 : ℝ) ≤ |(f t₁).im - (f t₂).im| := by
    intro t₁ ht₁ δ hδ_pos hδ_lt
    obtain ⟨t₂, ht₂, hdist, hosc⟩ := hosc_lac t₁ ht₁ δ hδ_pos hδ_lt
    exact ⟨t₂, ht₂, hdist, by simpa [f] using hosc⟩
  have hmain := alphaFractal_component_hasBoxDim_and_complex_lowerBoxDim hdata
    ⟨by norm_num, by norm_num⟩ hlf_pos zero_lt_one hlα_pos hc₁ hc₁ hδ₁
    (hJ_eq ▸ hf_hold)
    (fun _ _ _ _ ↦ by
      dsimp [b]; rw [sub_self, norm_zero, one_mul]
      exact Real.rpow_nonneg (abs_nonneg _) _)
    (fun _ _ _ _ _ ↦ by
      dsimp [α]; rw [sub_self, norm_zero]
      exact mul_nonneg hlα_pos.le (Real.rpow_nonneg (abs_nonneg _) _))
    (hJ_eq ▸ hfa_hold) (hJ_eq ▸ hosc_re) (hJ_eq ▸ hosc_im) hsmall_wit
  rw [hJ_eq, show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num] at hmain
  let t_pos : ℝ := 1 / (2 * (Real.lacBase : ℝ) ^ 2)
  have ht_pos_mem : t_pos ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    have hB2 : (1 : ℝ) ≤ 2 * (Real.lacBase : ℝ) ^ 2 := by
      rw [Real.lacBase_def]; norm_num
    exact div_le_one_of_le₀ hB2 (by positivity)
  have hlac_pos : 0 < Real.lacunaryHalfHolder t_pos :=
    Real.lacunaryHalfHolder_pos_at_inv_two_mul_sq
  have hbf_ne : b t_pos ≠ f t_pos := fun heq ↦ by
    have hre := congrArg Complex.re heq
    simp [b, f] at hre
    linarith
  have haf_witness : ∃ t ∈ Icc (0 : ℝ) 1, alphaFractal hdata t ≠ f t := by
    by_cases h1 : alphaFractal hdata t_pos = f t_pos
    · have hsub_t : fifSubMap x 0 t_pos = t_pos / 2 := by
        rw [fifSubMap_apply, fifShiftCoeff_apply, fifScaleCoeff_apply]; norm_num [x, Fin.last]; ring
      refine ⟨t_pos / 2, ⟨by linarith [ht_pos_mem.1], by linarith [ht_pos_mem.2]⟩, fun heq ↦ ?_⟩
      have heval := congrArg Complex.re (alphaFractal_fifSubMap hdata 0 (hJ_eq.symm ▸ ht_pos_mem))
      rw [hsub_t, heq, h1] at heval
      simp only [α, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
        sub_zero, b, sub_self, f, Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero]
        at heval
      nlinarith
    · exact ⟨t_pos, ht_pos_mem, h1⟩
  refine ⟨x, f, b, α, hdata, l_f, 1, l_α, k_fba, c₁, c₁, δ₁,
    hx0, hx2, ⟨t_pos, ht_pos_mem, hbf_ne⟩, haf_witness,
    fun _ _ _ ↦ Complex.ofReal_ne_zero.mpr hε_pos.ne',
    hlf_pos, zero_lt_one, hlα_pos, hkfba_pos, hc₁, hc₁, hδ₁,
    hf_hold,
    fun _ _ _ _ ↦ by
      dsimp [b]; rw [sub_self, norm_zero, one_mul]
      exact Real.rpow_nonneg (abs_nonneg _) _,
    fun _ _ _ _ _ ↦ by
      dsimp [α]; rw [sub_self, norm_zero]
      exact mul_nonneg hlα_pos.le (Real.rpow_nonneg (abs_nonneg _) _),
    hfa_hold, hosc_re, hosc_im, hsmall_wit, hmain.1.2.2, hmain.2.1.2.2, hmain.2.2.2.2.1⟩

end HolderBoxDimension

end Dynamics

end Papers.arxiv_2204_03622

end
