module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Ren, "Box dimension of the graphs of
   the generalized Weierstrass-type functions", arXiv:2210.12434,
   https://arxiv.org/abs/2210.12434, DOI: https://doi.org/10.3934/dcds.2023068. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12434.CubicRegime
public import Papers.arxiv_2210_12434.QuadraticOpenSet

/-!
# Main Box-Dimension Theorem for Generalized Weierstrass-Type Graphs

This module formalizes the quadratic-regime box-counting dimension theorem and the Main Theorem from
Sections 1 and 4 of Haojie Ren, *Box dimension of the graphs of the generalized Weierstrass-type
functions* (`arXiv:2210.12434v1`).

## Main declarations

- `Papers.arxiv_2210_12434.boxDim_weierstrassType_of_quadThreshold_lt`: explicit threshold form in
  the quadratic regime `quadThreshold L ε < b * lam ^ 2` with `0 < lam < 1 / 2`.
- `Papers.arxiv_2210_12434.exists_quad_threshold_boxDim_weierstrassType`: existential threshold
  form for `0 < lam < 1 / 2` and `c < b * lam ^ 2`.
- `Papers.arxiv_2210_12434.mainTheorem_boxDim_graphOnUnitInterval`: the Main Theorem on
  `Metric.graphOnUnitInterval (weierstrassType φ lam (b : ℝ))` for `b : ℕ`, `1 < b`, `0 < lam < 1`,
  and `c < b * lam ^ 2`.
- `Papers.arxiv_2210_12434.mainTheorem_boxDim_graphOnUnitInterval_int`: integer-exponent
  formulation for `b : ℤ` with `1 < b`.
- `Papers.arxiv_2210_12434.mainTheorem_boxDim_prod_graph`: product-graph formulation over `[0, 1)`
  in `ℝ × EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2210_12434.mainTheorem_boxDim_prod_graph_Icc`: closed-interval product-graph
  formulation over `[0, 1]` in `ℝ × EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- Section 4, proof of Main Theorem (lines 273–274, 352–354):
  `Papers.arxiv_2210_12434.boxDim_weierstrassType_of_quadThreshold_lt`,
  `Papers.arxiv_2210_12434.exists_quad_threshold_boxDim_weierstrassType`.
- Main Theorem (Section 1, lines 90–91):
  `Papers.arxiv_2210_12434.mainTheorem_boxDim_graphOnUnitInterval`,
  `Papers.arxiv_2210_12434.mainTheorem_boxDim_graphOnUnitInterval_int`,
  `Papers.arxiv_2210_12434.mainTheorem_boxDim_prod_graph`,
  `Papers.arxiv_2210_12434.mainTheorem_boxDim_prod_graph_Icc`.

## Formalization notes

In Section 4 line 352, the prose writes $\lambda \in (1/2, 1)$ instead of $[1/2, 1)$ when invoking
the cubic-regime reduction; `Papers.arxiv_2210_12434.mainTheorem_boxDim_graphOnUnitInterval`
handles $\lambda \in [1/2, 1)$ directly via
`Papers.arxiv_2210_12434.boxDim_weierstrassType_of_cubicThreshold_lt`.
-/

@[expose] public section

namespace Papers.arxiv_2210_12434

open Bornology Metric Set
open scoped ENNReal NNReal

/-! ### Quadratic-Regime Box-Counting Dimension (`0 < λ < 1 / 2`) -/

/-- Explicit quadratic-threshold box-counting dimension theorem for `weierstrassType` when
`φ` is `1`-periodic and `L`-Lipschitz, separates `Metric.ball 0 ε` from infinity, `1 < b`,
`0 < lam < 1 / 2`, and `quadThreshold L ε < b * lam ^ 2`. -/
theorem boxDim_weierstrassType_of_quadThreshold_lt
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ≥0} {ε lam : ℝ} {b : ℕ}
    (hsep : SeparatesBallFromInfty (Set.range φ) ε) (hlip : LipschitzWith L φ)
    (hper : Function.Periodic φ 1) (hb : 1 < b) (hlam0 : 0 < lam) (hlam_half : lam < 1 / 2)
    (hc : quadThreshold (L : ℝ) ε < (b : ℝ) * lam ^ 2) :
    Metric.lowerBoxDim (Metric.graphOnUnitInterval (weierstrassType φ lam (b : ℝ))) =
        ENNReal.ofReal (3 + 2 * Real.logb (b : ℝ) lam) ∧
      Metric.upperBoxDim (Metric.graphOnUnitInterval (weierstrassType φ lam (b : ℝ))) =
        ENNReal.ofReal (3 + 2 * Real.logb (b : ℝ) lam) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hlam1 : lam < 1 := by linarith
  have hLpos : 0 < (L : ℝ) := lipschitz_pos_of_separatesBallFromInfty hlip hper hsep
  have hDpos : 0 < Metric.diam (Set.range φ) :=
    diam_pos_of_separatesBallFromInfty
      (isBounded_range_of_continuous_periodic hlip.continuous hper) hsep
  have hc_max :
      max (quadThreshold (L : ℝ) ε) (2 * (L : ℝ) / Metric.diam (Set.range φ)) <
        (b : ℝ) * lam ^ 2 := by
    rwa [quadThreshold_max_eq hlip hper hsep]
  have h2L_lt : 2 * (L : ℝ) / Metric.diam (Set.range φ) < (b : ℝ) * lam ^ 2 :=
    (le_max_right _ _).trans_lt hc_max
  have h1lam_gt : 1 / 2 < 1 - lam := by linarith
  have hdiam : (L : ℝ) / (Metric.diam (Set.range φ) * (1 - lam)) < (b : ℝ) * lam := by
    have hdiv_lt : (L : ℝ) / (Metric.diam (Set.range φ) * (1 - lam)) <
        2 * (L : ℝ) / Metric.diam (Set.range φ) := by
      have hmul_lt : Metric.diam (Set.range φ) * (1 / 2) <
          Metric.diam (Set.range φ) * (1 - lam) := mul_lt_mul_of_pos_left h1lam_gt hDpos
      calc (L : ℝ) / (Metric.diam (Set.range φ) * (1 - lam))
          < (L : ℝ) / (Metric.diam (Set.range φ) * (1 / 2)) :=
            div_lt_div_of_pos_left hLpos (mul_pos hDpos (by norm_num)) hmul_lt
        _ = 2 * (L : ℝ) / Metric.diam (Set.range φ) := by ring
    have hpow_lt : (b : ℝ) * lam ^ 2 < (b : ℝ) * lam :=
      mul_lt_mul_of_pos_left (by nlinarith) hbpos
    exact hdiv_lt.trans (h2L_lt.trans hpow_lt)
  have hblam : 1 < (b : ℝ) * lam :=
    (one_lt_quadThreshold hLpos hsep.1).trans
      (quadThreshold_error_bounds hLpos hsep.1 hlam0 hlam1 hb hc).1
  exact boxDim_graph_weierstrassType_of_slice_ball hlip hper hb hlam0 hlam1 hblam hsep.1
    fun n hn k _ ↦ ⟨_, exists_ball_subset_image_Icc_of_quadratic hlip hper hsep hb hlam0 hlam1
      hdiam hc hn k⟩

/-- Existential quadratic-regime box-counting dimension theorem: if
`φ : ℝ → EuclideanSpace ℝ (Fin 2)` is `1`-periodic and Lipschitz with disconnected complement
`(Set.range φ)ᶜ`, then there exists `c ≥ 1` such that for every `b > 1` and `0 < lam < 1 / 2`
with `c < b * lam ^ 2`, the graph of `weierstrassType φ lam b` over `[0, 1)` has box-counting
dimension `3 + 2 * Real.logb b lam`. -/
theorem exists_quad_threshold_boxDim_weierstrassType
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hφ_lip : ∃ L : ℝ≥0, LipschitzWith L φ) (hφ_per : Function.Periodic φ 1)
    (hdisc : ¬ IsConnected (Set.range φ)ᶜ) :
    ∃ c : ℝ, 1 ≤ c ∧
      ∀ {b : ℕ} {lam : ℝ}, 1 < b → 0 < lam → lam < 1 / 2 → c < (b : ℝ) * lam ^ 2 →
        Metric.lowerBoxDim (Metric.graphOnUnitInterval (weierstrassType φ lam (b : ℝ))) =
            ENNReal.ofReal (3 + 2 * Real.logb (b : ℝ) lam) ∧
          Metric.upperBoxDim (Metric.graphOnUnitInterval (weierstrassType φ lam (b : ℝ))) =
            ENNReal.ofReal (3 + 2 * Real.logb (b : ℝ) lam) := by
  obtain ⟨L, hL_lip⟩ := hφ_lip
  obtain ⟨z₀, ε, hsep, _⟩ := exists_translate_separatesBallFromInfty hL_lip.continuous hφ_per hdisc
  let φ' : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ φ x - z₀
  have hφ'_lip : LipschitzWith L φ' := fun x y ↦ by
    simpa only [φ', edist_dist, dist_eq_norm, sub_sub_sub_cancel_right] using hL_lip x y
  have hφ'_per : Function.Periodic φ' 1 := fun x ↦ by simp only [φ', hφ_per x]
  have hLpos := lipschitz_pos_of_separatesBallFromInfty hφ'_lip hφ'_per hsep
  refine ⟨quadThreshold (L : ℝ) ε, (one_lt_quadThreshold hLpos hsep.1).le,
    fun {b lam} hb hlam0 hlam_half hc ↦ ?_⟩
  have hdim' := boxDim_weierstrassType_of_quadThreshold_lt hsep hφ'_lip hφ'_per hb hlam0
    hlam_half hc
  have hlam1 : lam < 1 := by linarith
  have hshift : weierstrassType φ lam (b : ℝ) =
      fun x ↦ weierstrassType φ' lam (b : ℝ) x + (1 - lam)⁻¹ • z₀ := by
    ext x
    rw [weierstrassType_sub_const hL_lip.continuous hφ_per (by rwa [abs_of_pos hlam0]) z₀ x,
      sub_add_cancel]
  rw [hshift, Metric.lowerBoxDim_graphOnUnitInterval_add_const,
    Metric.upperBoxDim_graphOnUnitInterval_add_const]
  exact hdim'

/-! ### Main Theorem -/

/-- **Main Theorem**: if `φ : ℝ → EuclideanSpace ℝ (Fin 2)` is `1`-periodic
and Lipschitz, and its complement `(Set.range φ)ᶜ` is not connected, then there exists a constant
`c > 0` depending only on `φ` such that for every integer `b > 1` and `0 < lam < 1` with
`c < b * lam ^ 2`, the graph of `weierstrassType φ lam b` over `[0, 1)` has lower and upper
box-counting dimension `3 + 2 * Real.logb b lam`. -/
theorem mainTheorem_boxDim_graphOnUnitInterval
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hφ_lip : ∃ L : ℝ≥0, LipschitzWith L φ) (hφ_per : Function.Periodic φ 1)
    (hdisc : ¬ IsConnected (Set.range φ)ᶜ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {b : ℕ} {lam : ℝ}, 1 < b → 0 < lam → lam < 1 → c < (b : ℝ) * lam ^ 2 →
        Metric.lowerBoxDim (Metric.graphOnUnitInterval (weierstrassType φ lam (b : ℝ))) =
            ENNReal.ofReal (3 + 2 * Real.logb (b : ℝ) lam) ∧
          Metric.upperBoxDim (Metric.graphOnUnitInterval (weierstrassType φ lam (b : ℝ))) =
            ENNReal.ofReal (3 + 2 * Real.logb (b : ℝ) lam) := by
  obtain ⟨L, hL_lip⟩ := hφ_lip
  obtain ⟨z₀, ε, hsep, _⟩ := exists_translate_separatesBallFromInfty hL_lip.continuous hφ_per hdisc
  let φ' : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ φ x - z₀
  have hφ'_lip : LipschitzWith L φ' := fun x y ↦ by
    simpa only [φ', edist_dist, dist_eq_norm, sub_sub_sub_cancel_right] using hL_lip x y
  have hφ'_per : Function.Periodic φ' 1 := fun x ↦ by simp only [φ', hφ_per x]
  have hLpos := lipschitz_pos_of_separatesBallFromInfty hφ'_lip hφ'_per hsep
  let c₀ := cubicThreshold (L : ℝ) ε
  let c₁ := quadThreshold (L : ℝ) ε
  have hc₀ : 1 < c₀ := one_lt_cubicThreshold hLpos hsep.1
  have hc₁ : 1 < c₁ := one_lt_quadThreshold hLpos hsep.1
  refine ⟨max (2 * c₀) c₁, lt_max_of_lt_right (zero_lt_one.trans hc₁),
    fun {b lam} hb hlam0 hlam1 hc ↦ ?_⟩
  have hshift : weierstrassType φ lam (b : ℝ) =
      fun x ↦ weierstrassType φ' lam (b : ℝ) x + (1 - lam)⁻¹ • z₀ := by
    ext x
    rw [weierstrassType_sub_const hL_lip.continuous hφ_per (by rwa [abs_of_pos hlam0]) z₀ x,
      sub_add_cancel]
  rw [hshift, Metric.lowerBoxDim_graphOnUnitInterval_add_const,
    Metric.upperBoxDim_graphOnUnitInterval_add_const]
  by_cases hlam_half : lam < 1 / 2
  · exact boxDim_weierstrassType_of_quadThreshold_lt hsep hφ'_lip hφ'_per hb hlam0 hlam_half
      ((le_max_right _ _).trans_lt hc)
  · push Not at hlam_half
    have h2c₀_lt : 2 * c₀ < (b : ℝ) * lam ^ 2 := (le_max_left _ _).trans_lt hc
    have hc₀_lt : c₀ < (b : ℝ) * lam ^ 3 := calc
      c₀ < (b : ℝ) * lam ^ 2 * (1 / 2) := by linarith
      _ ≤ (b : ℝ) * lam ^ 2 * lam := by gcongr
      _ = (b : ℝ) * lam ^ 3 := by ring
    exact boxDim_weierstrassType_of_cubicThreshold_lt hφ'_lip hφ'_per hsep hb hlam0 hlam1 hc₀_lt

/-- Integer-parameter formulation of the Main Theorem (`b : ℤ` with `1 < b`). -/
theorem mainTheorem_boxDim_graphOnUnitInterval_int
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hφ_lip : ∃ L : ℝ≥0, LipschitzWith L φ) (hφ_per : Function.Periodic φ 1)
    (hdisc : ¬ IsConnected (Set.range φ)ᶜ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {b : ℤ} {lam : ℝ}, 1 < b → 0 < lam → lam < 1 → c < (b : ℝ) * lam ^ 2 →
        Metric.lowerBoxDim (Metric.graphOnUnitInterval (weierstrassType φ lam (b : ℝ))) =
            ENNReal.ofReal (3 + 2 * Real.logb (b : ℝ) lam) ∧
          Metric.upperBoxDim (Metric.graphOnUnitInterval (weierstrassType φ lam (b : ℝ))) =
            ENNReal.ofReal (3 + 2 * Real.logb (b : ℝ) lam) := by
  obtain ⟨c, hc0, hmain⟩ := mainTheorem_boxDim_graphOnUnitInterval hφ_lip hφ_per hdisc
  refine ⟨c, hc0, fun {b lam} hb hlam0 hlam1 hc ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ b)
  exact hmain (by exact_mod_cast hb) hlam0 hlam1 (by exact_mod_cast hc)

/-- Product-graph formulation of the Main Theorem over `[0, 1)` in
`ℝ × EuclideanSpace ℝ (Fin 2)`. -/
theorem mainTheorem_boxDim_prod_graph
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hφ_lip : ∃ L : ℝ≥0, LipschitzWith L φ) (hφ_per : Function.Periodic φ 1)
    (hdisc : ¬ IsConnected (Set.range φ)ᶜ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {b : ℕ} {lam : ℝ}, 1 < b → 0 < lam → lam < 1 → c < (b : ℝ) * lam ^ 2 →
        Metric.lowerBoxDim
            ((fun s ↦ (s, weierstrassType φ lam (b : ℝ) s)) '' Set.Ico (0 : ℝ) 1 :
              Set (ℝ × EuclideanSpace ℝ (Fin 2))) =
            ENNReal.ofReal (3 + 2 * Real.logb (b : ℝ) lam) ∧
          Metric.upperBoxDim
              ((fun s ↦ (s, weierstrassType φ lam (b : ℝ) s)) '' Set.Ico (0 : ℝ) 1 :
                Set (ℝ × EuclideanSpace ℝ (Fin 2))) =
            ENNReal.ofReal (3 + 2 * Real.logb (b : ℝ) lam) := by
  obtain ⟨c, hc0, hmain⟩ := mainTheorem_boxDim_graphOnUnitInterval hφ_lip hφ_per hdisc
  refine ⟨c, hc0, fun hb hlam0 hlam1 hc ↦ ?_⟩
  rw [Metric.lowerBoxDim_prod_graph_eq_graphOnUnitInterval,
    Metric.upperBoxDim_prod_graph_eq_graphOnUnitInterval]
  exact hmain hb hlam0 hlam1 hc

/-- Closed-interval product-graph formulation of the Main Theorem over `[0, 1]` in
`ℝ × EuclideanSpace ℝ (Fin 2)`. -/
theorem mainTheorem_boxDim_prod_graph_Icc
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hφ_lip : ∃ L : ℝ≥0, LipschitzWith L φ) (hφ_per : Function.Periodic φ 1)
    (hdisc : ¬ IsConnected (Set.range φ)ᶜ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {b : ℕ} {lam : ℝ}, 1 < b → 0 < lam → lam < 1 → c < (b : ℝ) * lam ^ 2 →
        Metric.lowerBoxDim
            ((fun s ↦ (s, weierstrassType φ lam (b : ℝ) s)) '' Set.Icc (0 : ℝ) 1 :
              Set (ℝ × EuclideanSpace ℝ (Fin 2))) =
            ENNReal.ofReal (3 + 2 * Real.logb (b : ℝ) lam) ∧
          Metric.upperBoxDim
              ((fun s ↦ (s, weierstrassType φ lam (b : ℝ) s)) '' Set.Icc (0 : ℝ) 1 :
                Set (ℝ × EuclideanSpace ℝ (Fin 2))) =
            ENNReal.ofReal (3 + 2 * Real.logb (b : ℝ) lam) := by
  obtain ⟨L, hL_lip⟩ := hφ_lip
  obtain ⟨c, hc0, hmain⟩ := mainTheorem_boxDim_prod_graph ⟨L, hL_lip⟩ hφ_per hdisc
  refine ⟨c, hc0, fun {b lam} hb hlam0 hlam1 hc ↦ ?_⟩
  have hcont : Continuous (fun s : ℝ ↦ (s, weierstrassType φ lam (b : ℝ) s)) :=
    continuous_id.prodMk (continuous_weierstrassType hL_lip.continuous hφ_per
      (by rwa [abs_of_pos hlam0]))
  have hclosed : IsClosed
      ((fun s : ℝ ↦ (s, weierstrassType φ lam (b : ℝ) s)) '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image hcont).isClosed
  have hcl_eq : closure ((fun s : ℝ ↦ (s, weierstrassType φ lam (b : ℝ) s)) '' Set.Ico (0 : ℝ) 1) =
      (fun s : ℝ ↦ (s, weierstrassType φ lam (b : ℝ) s)) '' Set.Icc (0 : ℝ) 1 := by
    refine Subset.antisymm (closure_minimal (image_mono Ico_subset_Icc_self) hclosed) ?_
    simpa only [closure_Ico zero_lt_one.ne] using
      image_closure_subset_closure_image (s := Set.Ico (0 : ℝ) 1) hcont
  rw [← hcl_eq, Metric.lowerBoxDim_closure, Metric.upperBoxDim_closure]
  exact hmain hb hlam0 hlam1 hc

end Papers.arxiv_2210_12434
