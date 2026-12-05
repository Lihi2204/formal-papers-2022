module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Sanchez, Jorge Arroyo-Esquivel, and
   Juan Gabriel Calvo, "A mathematical model with nonlinear relapse: conditions for a
   forward-backward bifurcation", arXiv:2210.15481 (2022-10-17),
   https://arxiv.org/abs/2210.15481. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2210_15481.CubicBifurcation

import Mathlib.Topology.Algebra.Polynomial

/-!
# Forward-Backward Bifurcation Regions, Shifts, and Benchmark Witnesses

This module completes the formalization of Sections 3.2.2 and 3.2.3 of *A mathematical model with
nonlinear relapse: conditions for a forward-backward bifurcation* (`arXiv:2210.15481`), building on
`Papers.arxiv_2210_15481.CubicBifurcation`:

1. **Classification of 2, 3, and 1 positive equilibria**:
   - Unconditional necessary condition `1 < Rphi p` for two distinct positive roots or endemic
     equilibria (`Papers.arxiv_2210_15481.one_lt_Rphi_of_two_pos_roots`,
     `Papers.arxiv_2210_15481.one_lt_Rphi_of_two_pos_equilibria`).
   - Exact characterization of two distinct positive roots in the 2-fold regime
     (`Papers.arxiv_2210_15481.two_pos_roots_iff_thresholds`,
     `Papers.arxiv_2210_15481.two_pos_roots_of_Rc_lt_R0_lt_one`,
     `Papers.arxiv_2210_15481.two_pos_equilibria_of_Rc_lt_R0_lt_one`).
   - Unconditional three-equilibrium necessary condition
     (`Papers.arxiv_2210_15481.three_pos_roots_implies_thresholds`,
     `Papers.arxiv_2210_15481.three_pos_equilibria_implies_thresholds`) and sufficiency
     (`Papers.arxiv_2210_15481.three_pos_roots_of_thresholds`,
     `Papers.arxiv_2210_15481.three_pos_equilibria_of_thresholds`).
   - Unconditional and threshold unique-equilibrium theorems
     (`Papers.arxiv_2210_15481.unique_pos_root_of_forall_wronskian_lt`,
     `Papers.arxiv_2210_15481.unique_pos_root_of_thresholds_lt`,
     `Papers.arxiv_2210_15481.unique_pos_equilibrium_of_thresholds_lt`).
2. **Parameter shifts (`ν`, `φ`) and benchmark witnesses**:
   - Strict rightward shift of `R0Curve` in `ν` (`Papers.arxiv_2210_15481.R0Curve_strictMono_nu`)
     and strict leftward/rightward shift in `φ`
     (`Papers.arxiv_2210_15481.R0Curve_strictAnti_phi`).
   - Sub-threshold extinction criterion
     `Papers.arxiv_2210_15481.no_pos_equilibria_lt_one_of_cubicCoeff_nonneg`, instantiated on
     `Papers.arxiv_2210_15481.paperFig3bParams` (`ν = 4/5` and `ν = 1`, where `R_φ = 80/57 > 1`).
   - Multi-region witnesses for `Papers.arxiv_2210_15481.paperFig2Params` covering Regions 1–4
     and the `R₀ = 1` boundary.

## Main declarations

- `Papers.arxiv_2210_15481.one_lt_Rphi_of_two_pos_roots`,
  `Papers.arxiv_2210_15481.two_pos_roots_iff_thresholds`,
  `Papers.arxiv_2210_15481.two_pos_roots_of_Rc_lt_R0_lt_one`,
  `Papers.arxiv_2210_15481.three_pos_roots_implies_thresholds`,
  `Papers.arxiv_2210_15481.three_pos_roots_of_thresholds`,
  `Papers.arxiv_2210_15481.three_pos_equilibria_implies_thresholds`,
  `Papers.arxiv_2210_15481.three_pos_equilibria_of_thresholds`,
  `Papers.arxiv_2210_15481.unique_pos_root_of_forall_wronskian_lt`,
  `Papers.arxiv_2210_15481.unique_pos_root_of_thresholds_lt`.
- `Papers.arxiv_2210_15481.R0Curve_strictMono_nu`,
  `Papers.arxiv_2210_15481.R0Curve_strictAnti_phi`, `Papers.arxiv_2210_15481.cubicCoeff2AtOne`,
  `Papers.arxiv_2210_15481.cubicCoeff1AtOne`,
  `Papers.arxiv_2210_15481.no_pos_equilibria_lt_one_of_cubicCoeff_nonneg`,
  `Papers.arxiv_2210_15481.paperFig3b_no_pos_equilibria_lt_one`.
- `Papers.arxiv_2210_15481.paperFig2_region1_witness`,
  `Papers.arxiv_2210_15481.paperFig2_region2_witness`,
  `Papers.arxiv_2210_15481.paperFig2_boundary_R0_one_witness`,
  `Papers.arxiv_2210_15481.paperFig2_region3_witness`,
  `Papers.arxiv_2210_15481.paperFig2_region4_witness`.

## Source correspondence

- `JBD.tex`, Section 3.2.2:
  - Theorem  (lines 332–337):
    `Papers.arxiv_2210_15481.one_lt_Rphi_of_two_pos_roots`,
    `Papers.arxiv_2210_15481.two_pos_roots_iff_thresholds`,
    `Papers.arxiv_2210_15481.two_pos_roots_of_Rc_lt_R0_lt_one`.
  - Theorem  (lines 343–348):
    `Papers.arxiv_2210_15481.three_pos_roots_implies_thresholds`,
    `Papers.arxiv_2210_15481.three_pos_equilibria_implies_thresholds`.
  - Theorem  (lines 354–359):
    `Papers.arxiv_2210_15481.unique_pos_root_of_forall_wronskian_lt`,
    `Papers.arxiv_2210_15481.unique_pos_root_of_thresholds_lt`.
  - Figure 2 (, line 310): region witnesses for `κ = 1/5`, `3111/10000`, `19/60`,
    `321/1000`, `1/3`.
- `JBD.tex`, Section 3.2.3 (lines 362–387):
  - `Papers.arxiv_2210_15481.R0Curve_strictMono_nu`,
    `Papers.arxiv_2210_15481.R0Curve_strictAnti_phi`,
    `Papers.arxiv_2210_15481.no_pos_equilibria_lt_one_of_cubicCoeff_nonneg`,
    `Papers.arxiv_2210_15481.paperFig3b_no_pos_equilibria_lt_one`.

## Formalization Notes

- In `JBD.tex` (lines 332–337), Theorem `\ref{prop3}` states
  that `0 < R_c < R_0 < 1` and `R_\phi > 1` is necessary for two positive equilibria when
  `ν > 0`. Under the model's standing hypotheses, two distinct positive equilibria also occur at
  the boundary `R_0 = 1` whenever `R_c < 1 < R_0^*` (witnessed by
  `Papers.arxiv_2210_15481.paperFig2_boundary_R0_one_witness` at `paperFig2Params (19 / 60)`,
  where `R_0 = 1` and `R_\phi = 88 / 57 > 1`), as well as at `R_0 = R_0^* > 1` (and `R_0 = R_c > 1`
  when `1 < R_c`). Counting with multiplicity still yields two positive roots at `R_0 = 1` when
  `R_c < 1 < R_0^*`, because the third root is `0`.
- Theorem `\ref{prop5}` (lines 354–359) assumes `1 < R_0^* < R_0` and `R_\phi > 1`, where `R_0^*`
  requires existence of the upper positive fold point; `unique_pos_root_of_forall_wronskian_lt`
  shows that `1 < R_0` together with `R_0` exceeding all positive critical values of `R0Curve`
  already suffices unconditionally (without requiring `R_\phi > 1`). In line 358, `f(0) < 1` is a
  typographical error for `f(0) < 0`, and lines 336, 347, and 358 write `μ^2 (1 - R_0)` in place
  of `R_μ^2 (1 - R_0)`.
-/

@[expose] public section

open Filter Polynomial Set
open scoped Topology

noncomputable section

namespace Papers.arxiv_2210_15481

/-! ### 1. Classification of Positive Endemic Equilibria (`\ref{prop3}`–`\ref{prop5}`) -/

private lemma continuousOn_cubicPoly (p : RelapseParams) (s : Set ℝ) :
    ContinuousOn (cubicPoly p) s := by
  have h : cubicPoly p = fun a ↦ (cubicPolynomial p).eval a :=
    funext fun a ↦ (cubicPolynomial_eval p a).symm
  rw [h]
  exact (cubicPolynomial p).continuousOn

private lemma cubicPolynomial_ne_zero_of_pos_phi {p : RelapseParams} (hμ : 0 < p.μ)
    (hγ : 0 ≤ p.γ) (hφ : 0 < p.φ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ) :
    cubicPolynomial p ≠ 0 := by
  intro h0
  have hRμ_pos : 0 < Rmu p := (Rmu_pos_and_le_one hμ hγ).1
  have hR0_nn : 0 ≤ R0 p := R0_nonneg hβ hκ hμ hγ
  rcases eq_or_lt_of_le hR0_nn with hR0_zero | hR0_pos
  · have hc0 := congrArg (fun q : ℝ[X] ↦ q.eval 0) h0
    rw [cubicPolynomial_eval, cubicPoly_eval_zero, ← hR0_zero, sub_zero, mul_one, eval_zero] at hc0
    exact (pow_ne_zero 2 hRμ_pos.ne') hc0
  · have hc3 := congrArg (fun q : ℝ[X] ↦ q.coeff 3) h0
    have hRφ_pos : 0 < Rphi p := Rphi_pos hφ hμ hγ
    have h3 : (cubicPolynomial p).coeff 3 = cubicCoeff3 p := by
      rw [cubicPolynomial_def]
      simp [coeff_X_pow]
    rw [h3, cubicCoeff3_def, coeff_zero] at hc3
    exact (mul_pos (pow_pos hRφ_pos 2) hR0_pos).ne' hc3

/-- Unconditional necessary condition for two distinct positive roots of `cubicPoly p`:
`1 < R_φ p` (proved via Descartes' rule of signs when `0 < φ` and elementary linear analysis
when `φ = 0`). -/
theorem one_lt_Rphi_of_two_pos_roots {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ)
    (hφ : 0 ≤ p.φ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ) (hν : 0 ≤ p.ν) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ < r₂) (hroot₁ : cubicPoly p r₁ = 0) (hroot₂ : cubicPoly p r₂ = 0) :
    1 < Rphi p := by
  rcases eq_or_lt_of_le hφ with hφ0 | hφ_pos
  · exfalso
    have hRφ0 : Rphi p = 0 := by rw [Rphi_def, ← hφ0, zero_div]
    have hc3 : cubicCoeff3 p = 0 := by rw [cubicCoeff3_def, hRφ0]; ring
    have hc2 : cubicCoeff2 p = 0 := by rw [cubicCoeff2_def, hRφ0, zero_mul]
    have hdiff : cubicPoly p r₂ - cubicPoly p r₁ = cubicCoeff1 p * (r₂ - r₁) := by
      rw [cubicPoly_def, cubicPoly_def, hc3, hc2]; ring
    rw [hroot₁, hroot₂, sub_self] at hdiff
    have hc1_zero : cubicCoeff1 p = 0 := (mul_eq_zero.mp hdiff.symm).resolve_right (by linarith)
    obtain ⟨hRμ_pos, hRμ_le⟩ := Rmu_pos_and_le_one hμ hγ
    have hR0_nn : 0 ≤ R0 p := R0_nonneg hβ hκ hμ hγ
    have hc1_eq : cubicCoeff1 p = Rmu p * (p.ν * (1 - Rmu p) + R0 p) := by
      rw [cubicCoeff1_def, hRφ0]; ring
    have hc1_mul : Rmu p * (p.ν * (1 - Rmu p) + R0 p) = 0 := by rwa [← hc1_eq]
    have hsum0 : p.ν * (1 - Rmu p) + R0 p = 0 := (mul_eq_zero.mp hc1_mul).resolve_left hRμ_pos.ne'
    have hterm : 0 ≤ p.ν * (1 - Rmu p) := mul_nonneg hν (sub_nonneg.mpr hRμ_le)
    have hR0_zero : R0 p = 0 := by linarith
    have hc0_pos : 0 < cubicCoeff0 p := by
      rw [cubicCoeff0_def, hR0_zero, sub_zero, mul_one]; exact pow_pos hRμ_pos 2
    rw [cubicPoly_def, hc3, hc2, hc1_zero] at hroot₁
    linarith
  · by_contra hle
    push Not at hle
    have hcount := atMostOne_pos_root_of_Rphi_le_one hμ hγ hβ hκ hν hφ_pos hle
    have hP_ne : cubicPolynomial p ≠ 0 := cubicPolynomial_ne_zero_of_pos_phi hμ hγ hφ_pos hβ hκ
    let S : Finset ℝ := {r₁, r₂}
    have hr₁_ne : r₁ ∉ ({r₂} : Finset ℝ) := by simp [hr₁₂.ne]
    have hS_le : S.val ≤ (cubicPolynomial p).roots := by
      rw [← Multiset.prod_X_sub_C_dvd_iff_le_roots hP_ne, ← Finset.prod_eq_multiset_prod]
      refine Finset.prod_dvd_of_coprime
        (fun x _ y _ hxy ↦ pairwise_coprime_X_sub_C Function.injective_id hxy) fun x hx ↦ ?_
      rw [dvd_iff_isRoot, IsRoot, cubicPolynomial_eval]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    obtain ⟨rest, hrest⟩ := Multiset.le_iff_exists_add.mp hS_le
    have h2 : 2 ≤ (cubicPolynomial p).roots.countP (0 < ·) := by
      rw [hrest, Multiset.countP_add]
      have hS_cnt : S.val.countP (0 < ·) = 2 := by
        simp only [S]
        rw [Finset.insert_val_of_notMem hr₁_ne, Multiset.countP_cons_of_pos _ hr₁,
          Finset.singleton_val, show ({r₂} : Multiset ℝ) = r₂ ::ₘ 0 from rfl,
          Multiset.countP_cons_of_pos _ (lt_trans hr₁ hr₁₂), Multiset.countP_zero]
      omega
    omega

/-- Unconditional necessary condition for two distinct positive endemic equilibria (`x 1 > 0`)
of `rescaledRHS p`: `1 < R_φ p`. -/
theorem one_lt_Rphi_of_two_pos_equilibria {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ)
    (hφ : 0 ≤ p.φ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ) (hν : 0 ≤ p.ν)
    {x₁ x₂ : EuclideanSpace ℝ (Fin 3)} (hne : x₁ ≠ x₂) (hx₁ : 0 < x₁ 1) (hx₂ : 0 < x₂ 1)
    (heq₁ : rescaledRHS p x₁ = 0) (heq₂ : rescaledRHS p x₂ = 0) :
    1 < Rphi p := by
  obtain ⟨hpt₁, hr₁⟩ := (endemic_nu_pos_iff hμ hγ hφ hβ hκ hν hx₁).mp heq₁
  obtain ⟨hpt₂, hr₂⟩ := (endemic_nu_pos_iff hμ hγ hφ hβ hκ hν hx₂).mp heq₂
  have h12 : x₁ 1 ≠ x₂ 1 := fun heq ↦ hne (by rw [hpt₁, hpt₂, heq])
  rcases lt_or_gt_of_ne h12 with hlt | hgt
  · exact one_lt_Rphi_of_two_pos_roots hμ hγ hφ hβ hκ hν hx₁ hlt hr₁ hr₂
  · exact one_lt_Rphi_of_two_pos_roots hμ hγ hφ hβ hκ hν hx₂ hgt hr₂ hr₁

private lemma cubicPoly_neg_of_R0Curve_lt {p : RelapseParams} (hφ : 0 < Rphi p)
    (hμ : Rmu p ∈ Ioo 0 1) {a : ℝ} (ha : a ∈ Ico 0 (aMax p)) (hlt : R0Curve p a < R0 p) :
    cubicPoly p a < 0 := by
  have hneg : (aPoly p).eval a < 0 := aPoly_neg_of_mem_Ioo hφ hμ
    ⟨lt_of_lt_of_le (div_neg_of_neg_of_pos (neg_neg_of_pos hμ.1) hφ) ha.1, ha.2⟩
  have hdiv : (bPoly p).eval a = R0Curve p a * (-(aPoly p).eval a) := by
    rw [R0Curve_def, div_mul_cancel₀ _ (by linarith)]
  rw [cubicPoly_eq_R0_mul_aPoly_add_bPoly, hdiv]
  nlinarith

private lemma cubicPoly_pos_of_lt_R0Curve {p : RelapseParams} (hφ : 0 < Rphi p)
    (hμ : Rmu p ∈ Ioo 0 1) {a : ℝ} (ha : a ∈ Ico 0 (aMax p)) (hlt : R0 p < R0Curve p a) :
    0 < cubicPoly p a := by
  have hneg : (aPoly p).eval a < 0 := aPoly_neg_of_mem_Ioo hφ hμ
    ⟨lt_of_lt_of_le (div_neg_of_neg_of_pos (neg_neg_of_pos hμ.1) hφ) ha.1, ha.2⟩
  have hdiv : (bPoly p).eval a = R0Curve p a * (-(aPoly p).eval a) := by
    rw [R0Curve_def, div_mul_cancel₀ _ (by linarith)]
  rw [cubicPoly_eq_R0_mul_aPoly_add_bPoly, hdiv]
  nlinarith

private lemma existsUnique_root_Ioc_zero_a1 {p : RelapseParams} (hφ : 0 < Rphi p)
    (hμ : Rmu p ∈ Ioo 0 1) (hν : 0 < p.ν) {a₁ a₂ : ℝ} (hfb : IsForwardBackwardThresholds p a₁ a₂)
    (h1 : 1 < R0 p) (hle : R0 p ≤ R0Curve p a₁) :
    ∃! a, a ∈ Ioc 0 a₁ ∧ cubicPoly p a = 0 := by
  have hmono := strictMonoOn_R0Curve_Icc_zero hφ hμ hν hfb
  have huniq : ∀ x y, x ∈ Ioc 0 a₁ → cubicPoly p x = 0 → y ∈ Ioc 0 a₁ → cubicPoly p y = 0 → x = y :=
    fun x y hx hrx hy hry ↦ hmono.injOn ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ <| by
      rw [← (cubicPoly_eq_zero_iff_R0Curve hφ hμ
        ⟨hx.1.le, hx.2.trans_lt (hfb.2.1.trans hfb.2.2.1)⟩).mp hrx,
        ← (cubicPoly_eq_zero_iff_R0Curve hφ hμ
          ⟨hy.1.le, hy.2.trans_lt (hfb.2.1.trans hfb.2.2.1)⟩).mp hry]
  rcases eq_or_lt_of_le hle with heq | hlt
  · refine ⟨a₁, ⟨⟨hfb.1, le_rfl⟩, ?_⟩, fun y hy ↦ huniq y a₁ hy.1 hy.2 ⟨hfb.1, le_rfl⟩ ?_⟩
    all_goals exact (cubicPoly_eq_zero_iff_R0Curve hφ hμ
      ⟨hfb.1.le, hfb.2.1.trans hfb.2.2.1⟩).mpr heq
  · have hf0 : cubicPoly p 0 < 0 := by
      rw [cubicPoly_eval_zero]; exact mul_neg_of_pos_of_neg (pow_pos hμ.1 2) (sub_neg.mpr h1)
    have hf1 : 0 < cubicPoly p a₁ :=
      cubicPoly_pos_of_lt_R0Curve hφ hμ ⟨hfb.1.le, hfb.2.1.trans hfb.2.2.1⟩ hlt
    obtain ⟨r, hr, hrr⟩ := intermediate_value_Ioo hfb.1.le (continuousOn_cubicPoly p _) ⟨hf0, hf1⟩
    exact ⟨r, ⟨⟨hr.1, hr.2.le⟩, hrr⟩, fun y hy ↦ huniq y r hy.1 hy.2 ⟨hr.1, hr.2.le⟩ hrr⟩

private lemma existsUnique_root_Ioo_a1_a2 {p : RelapseParams} (hφ : 0 < Rphi p)
    (hμ : Rmu p ∈ Ioo 0 1) (hν : 0 < p.ν) {a₁ a₂ : ℝ} (hfb : IsForwardBackwardThresholds p a₁ a₂)
    (hlow : R0Curve p a₂ < R0 p) (hhigh : R0 p < R0Curve p a₁) :
    ∃! a, a ∈ Ioo a₁ a₂ ∧ cubicPoly p a = 0 := by
  have hanti := strictAntiOn_R0Curve_Icc hφ hμ hν hfb
  have hf1 : 0 < cubicPoly p a₁ :=
    cubicPoly_pos_of_lt_R0Curve hφ hμ ⟨hfb.1.le, hfb.2.1.trans hfb.2.2.1⟩ hhigh
  have hf2 : cubicPoly p a₂ < 0 :=
    cubicPoly_neg_of_R0Curve_lt hφ hμ ⟨(hfb.1.trans hfb.2.1).le, hfb.2.2.1⟩ hlow
  obtain ⟨r, hr, hrr⟩ :=
    intermediate_value_Ioo' hfb.2.1.le (continuousOn_cubicPoly p _) ⟨hf2, hf1⟩
  refine ⟨r, ⟨hr, hrr⟩, fun y hy ↦ hanti.injOn ⟨hy.1.1.le, hy.1.2.le⟩ ⟨hr.1.le, hr.2.le⟩ ?_⟩
  rw [← (cubicPoly_eq_zero_iff_R0Curve hφ hμ
      ⟨hfb.1.le.trans hy.1.1.le, hy.1.2.trans hfb.2.2.1⟩).mp hy.2,
    ← (cubicPoly_eq_zero_iff_R0Curve hφ hμ
      ⟨hfb.1.le.trans hr.1.le, hr.2.trans hfb.2.2.1⟩).mp hrr]

private lemma existsUnique_root_Ico_a2_aMax {p : RelapseParams} (hR0 : 0 ≤ R0 p) (hφ : 0 < Rphi p)
    (hμ : Rmu p ∈ Ioo 0 1) (hν : 0 < p.ν) {a₁ a₂ : ℝ} (hfb : IsForwardBackwardThresholds p a₁ a₂)
    (hle : R0Curve p a₂ ≤ R0 p) :
    ∃! a, a ∈ Ico a₂ (aMax p) ∧ cubicPoly p a = 0 := by
  have hmono := strictMonoOn_R0Curve_Ico hφ hμ hν hfb
  have huniq : ∀ x y, x ∈ Ico a₂ (aMax p) → cubicPoly p x = 0 → y ∈ Ico a₂ (aMax p) →
      cubicPoly p y = 0 → x = y := fun x y hx hrx hy hry ↦ hmono.injOn hx hy <| by
    rw [← (cubicPoly_eq_zero_iff_R0Curve hφ hμ
        ⟨(hfb.1.trans hfb.2.1).le.trans hx.1, hx.2⟩).mp hrx,
      ← (cubicPoly_eq_zero_iff_R0Curve hφ hμ
        ⟨(hfb.1.trans hfb.2.1).le.trans hy.1, hy.2⟩).mp hry]
  rcases eq_or_lt_of_le hle with heq | hlt
  · refine ⟨a₂, ⟨⟨le_rfl, hfb.2.2.1⟩, ?_⟩, fun y hy ↦ huniq y a₂ hy.1 hy.2 ⟨le_rfl, hfb.2.2.1⟩ ?_⟩
    all_goals exact (cubicPoly_eq_zero_iff_R0Curve hφ hμ
      ⟨(hfb.1.trans hfb.2.1).le, hfb.2.2.1⟩).mpr heq.symm
  · have hf2 : cubicPoly p a₂ < 0 :=
      cubicPoly_neg_of_R0Curve_lt hφ hμ ⟨(hfb.1.trans hfb.2.1).le, hfb.2.2.1⟩ hlt
    have hfM : 0 < cubicPoly p (aMax p) := cubicPoly_pos_of_aMax_le hR0 hφ hμ hν.le le_rfl
    obtain ⟨r, hr, hrr⟩ :=
      intermediate_value_Ioo hfb.2.2.1.le (continuousOn_cubicPoly p _) ⟨hf2, hfM⟩
    exact ⟨r, ⟨⟨hr.1.le, hr.2⟩, hrr⟩, fun y hy ↦ huniq y r hy.1 hy.2 ⟨hr.1.le, hr.2⟩ hrr⟩

private lemma no_cubic_root_Ioc_le_one {p : RelapseParams} (hφ : 0 < Rphi p)
    (hμ : Rmu p ∈ Ioo 0 1) (hν : 0 < p.ν) {a₁ a₂ : ℝ} (hfb : IsForwardBackwardThresholds p a₁ a₂)
    (hle : R0 p ≤ 1) : ∀ a ∈ Ioc 0 a₁, cubicPoly p a ≠ 0 := by
  have hmono1 := strictMonoOn_R0Curve_Icc_zero hφ hμ hν hfb
  intro a ha hroot
  have heq := (cubicPoly_eq_zero_iff_R0Curve hφ hμ
    ⟨ha.1.le, ha.2.trans_lt (hfb.2.1.trans hfb.2.2.1)⟩).mp hroot
  have hgt : 1 < R0Curve p a := by
    rw [← R0Curve_zero hμ.1.ne']
    exact hmono1 ⟨le_rfl, hfb.1.le⟩ ⟨ha.1.le, ha.2⟩ ha.1
  linarith

private lemma no_cubic_root_Ioc_gt {p : RelapseParams} (hφ : 0 < Rphi p)
    (hμ : Rmu p ∈ Ioo 0 1) (hν : 0 < p.ν) {a₁ a₂ : ℝ} (hfb : IsForwardBackwardThresholds p a₁ a₂)
    (hgt : R0Curve p a₁ < R0 p) : ∀ a ∈ Ioc 0 a₁, cubicPoly p a ≠ 0 := by
  have hmono1 := strictMonoOn_R0Curve_Icc_zero hφ hμ hν hfb
  intro a ha hroot
  have heq := (cubicPoly_eq_zero_iff_R0Curve hφ hμ
    ⟨ha.1.le, ha.2.trans_lt (hfb.2.1.trans hfb.2.2.1)⟩).mp hroot
  have hle := hmono1.monotoneOn ⟨ha.1.le, ha.2⟩ ⟨hfb.1.le, le_rfl⟩ ha.2
  linarith

private lemma no_cubic_root_Ioo_not_between {p : RelapseParams} (hφ : 0 < Rphi p)
    (hμ : Rmu p ∈ Ioo 0 1) (hν : 0 < p.ν) {a₁ a₂ : ℝ} (hfb : IsForwardBackwardThresholds p a₁ a₂)
    (hnot : R0 p ≤ R0Curve p a₂ ∨ R0Curve p a₁ ≤ R0 p) :
    ∀ a ∈ Ioo a₁ a₂, cubicPoly p a ≠ 0 := by
  have hanti2 := strictAntiOn_R0Curve_Icc hφ hμ hν hfb
  intro a ha hroot
  have heq := (cubicPoly_eq_zero_iff_R0Curve hφ hμ
    ⟨hfb.1.le.trans ha.1.le, ha.2.trans hfb.2.2.1⟩).mp hroot
  have h1 : R0Curve p a < R0Curve p a₁ :=
    hanti2 ⟨le_rfl, hfb.2.1.le⟩ ⟨ha.1.le, ha.2.le⟩ ha.1
  have h2 : R0Curve p a₂ < R0Curve p a :=
    hanti2 ⟨ha.1.le, ha.2.le⟩ ⟨hfb.2.1.le, le_rfl⟩ ha.2
  rcases hnot with hle | hge <;> linarith

private lemma no_cubic_root_Ico_lt {p : RelapseParams} (hφ : 0 < Rphi p)
    (hμ : Rmu p ∈ Ioo 0 1) (hν : 0 < p.ν) {a₁ a₂ : ℝ} (hfb : IsForwardBackwardThresholds p a₁ a₂)
    (hlt : R0 p < R0Curve p a₂) : ∀ a ∈ Ico a₂ (aMax p), cubicPoly p a ≠ 0 := by
  have hmono3 := strictMonoOn_R0Curve_Ico hφ hμ hν hfb
  intro a ha hroot
  have heq := (cubicPoly_eq_zero_iff_R0Curve hφ hμ
    ⟨(hfb.1.trans hfb.2.1).le.trans ha.1, ha.2⟩).mp hroot
  have hle := hmono3.monotoneOn ⟨le_rfl, hfb.2.2.1⟩ ha ha.1
  linarith

private lemma two_pos_roots_of_R0_le_one {p : RelapseParams} (hR0_nn : 0 ≤ R0 p)
    (hφ : 0 < Rphi p) (hμ : Rmu p ∈ Ioo 0 1) (hν : 0 < p.ν) {a₁ a₂ : ℝ}
    (hfb : IsForwardBackwardThresholds p a₁ a₂) (hle : R0 p ≤ 1)
    (hRc : R0Curve p a₂ < R0 p) :
    ∃ r₁ r₂, 0 < r₁ ∧ r₁ < r₂ ∧ ∀ a, 0 < a ∧ cubicPoly p a = 0 ↔ a = r₁ ∨ a = r₂ := by
  have h1_lt_star : 1 < R0Curve p a₁ := by
    rw [← R0Curve_zero hμ.1.ne']
    exact (strictMonoOn_R0Curve_Icc_zero hφ hμ hν hfb) ⟨le_rfl, hfb.1.le⟩
      ⟨hfb.1.le, le_rfl⟩ hfb.1
  obtain ⟨c₂, hc₂, hc₂_u⟩ :=
    existsUnique_root_Ioo_a1_a2 hφ hμ hν hfb hRc (lt_of_le_of_lt hle h1_lt_star)
  obtain ⟨c₃, hc₃, hc₃_u⟩ := existsUnique_root_Ico_a2_aMax hR0_nn hφ hμ hν hfb hRc.le
  refine ⟨c₂, c₃, lt_trans hfb.1 hc₂.1.1, lt_of_lt_of_le hc₂.1.2 hc₃.1.1, fun a ↦ ?_⟩
  constructor
  · rintro ⟨ha_pos, haroot⟩
    obtain ⟨ha_mem, _⟩ :=
      mem_Ioo_aMax_and_R0Curve_eq_of_pos_root hR0_nn hφ hμ hν.le ha_pos haroot
    rcases le_or_gt a a₁ with ha1 | ha1
    · exact absurd haroot (no_cubic_root_Ioc_le_one hφ hμ hν hfb hle a ⟨ha_pos, ha1⟩)
    · rcases lt_or_ge a a₂ with ha2 | ha2
      · exact Or.inl (hc₂_u a ⟨⟨ha1, ha2⟩, haroot⟩)
      · exact Or.inr (hc₃_u a ⟨⟨ha2, ha_mem.2⟩, haroot⟩)
  · rintro (rfl | rfl)
    · exact ⟨lt_trans hfb.1 hc₂.1.1, hc₂.2⟩
    · exact ⟨lt_of_lt_of_le (lt_trans hfb.1 hfb.2.1) hc₃.1.1, hc₃.2⟩

private lemma two_pos_roots_of_fold_eq {p : RelapseParams} (hR0_nn : 0 ≤ R0 p)
    (hφ : 0 < Rphi p) (hμ : Rmu p ∈ Ioo 0 1) (hν : 0 < p.ν) {a₁ a₂ : ℝ}
    (hfb : IsForwardBackwardThresholds p a₁ a₂) (h1 : 1 < R0 p)
    (hfold : R0 p = R0Curve p a₂ ∨ R0 p = R0Curve p a₁) :
    ∃ r₁ r₂, 0 < r₁ ∧ r₁ < r₂ ∧ ∀ a, 0 < a ∧ cubicPoly p a = 0 ↔ a = r₁ ∨ a = r₂ := by
  have hmono1 := strictMonoOn_R0Curve_Icc_zero hφ hμ hν hfb
  have hanti2 := strictAntiOn_R0Curve_Icc hφ hμ hν hfb
  have hmono3 := strictMonoOn_R0Curve_Ico hφ hμ hν hfb
  have hRc_lt_star : R0Curve p a₂ < R0Curve p a₁ :=
    hanti2 ⟨le_rfl, hfb.2.1.le⟩ ⟨hfb.2.1.le, le_rfl⟩ hfb.2.1
  rcases hfold with hEq_c | hEq_s
  · obtain ⟨c₁, hc₁, hc₁_u⟩ :=
      existsUnique_root_Ioc_zero_a1 hφ hμ hν hfb h1 (hEq_c ▸ hRc_lt_star.le)
    have hc₁_lt1 : c₁ < a₁ := by
      rcases lt_or_eq_of_le hc₁.1.2 with hlt | heq1
      · exact hlt
      · exfalso
        have hce := (cubicPoly_eq_zero_iff_R0Curve hφ hμ
          ⟨hfb.1.le, hfb.2.1.trans hfb.2.2.1⟩).mp (heq1 ▸ hc₁.2)
        linarith [hRc_lt_star]
    have ha₂_root : cubicPoly p a₂ = 0 := (cubicPoly_eq_zero_iff_R0Curve hφ hμ
      ⟨(hfb.1.trans hfb.2.1).le, hfb.2.2.1⟩).mpr hEq_c
    refine ⟨c₁, a₂, hc₁.1.1, lt_trans hc₁_lt1 hfb.2.1, fun a ↦ ?_⟩
    constructor
    · rintro ⟨ha_pos, haroot⟩
      obtain ⟨ha_mem, ha_eq⟩ :=
        mem_Ioo_aMax_and_R0Curve_eq_of_pos_root hR0_nn hφ hμ hν.le ha_pos haroot
      rcases le_or_gt a a₁ with ha1 | ha1
      · exact Or.inl (hc₁_u a ⟨⟨ha_pos, ha1⟩, haroot⟩)
      · rcases lt_or_ge a a₂ with ha2 | ha2
        · exact absurd haroot
            (no_cubic_root_Ioo_not_between hφ hμ hν hfb (Or.inl hEq_c.le) a ⟨ha1, ha2⟩)
        · exact Or.inr (hmono3.injOn ⟨ha2, ha_mem.2⟩ ⟨le_rfl, hfb.2.2.1⟩
            (ha_eq.symm.trans hEq_c))
    · rintro (rfl | rfl)
      · exact ⟨hc₁.1.1, hc₁.2⟩
      · exact ⟨hfb.1.trans hfb.2.1, ha₂_root⟩
  · have ha₁_root : cubicPoly p a₁ = 0 := (cubicPoly_eq_zero_iff_R0Curve hφ hμ
      ⟨hfb.1.le, hfb.2.1.trans hfb.2.2.1⟩).mpr hEq_s
    obtain ⟨c₃, hc₃, hc₃_u⟩ :=
      existsUnique_root_Ico_a2_aMax hR0_nn hφ hμ hν hfb (hEq_s ▸ hRc_lt_star.le)
    have hc₃_gt2 : a₂ < c₃ := by
      rcases lt_or_eq_of_le hc₃.1.1 with hlt | heq2
      · exact hlt
      · exfalso
        have hce := (cubicPoly_eq_zero_iff_R0Curve hφ hμ
          ⟨(hfb.1.trans hfb.2.1).le, hfb.2.2.1⟩).mp (heq2 ▸ hc₃.2)
        linarith [hRc_lt_star]
    refine ⟨a₁, c₃, hfb.1, lt_trans hfb.2.1 hc₃_gt2, fun a ↦ ?_⟩
    constructor
    · rintro ⟨ha_pos, haroot⟩
      obtain ⟨ha_mem, ha_eq⟩ :=
        mem_Ioo_aMax_and_R0Curve_eq_of_pos_root hR0_nn hφ hμ hν.le ha_pos haroot
      rcases le_or_gt a a₁ with ha1 | ha1
      · exact Or.inl (hmono1.injOn ⟨ha_pos.le, ha1⟩ ⟨hfb.1.le, le_rfl⟩
          (ha_eq.symm.trans hEq_s))
      · rcases lt_or_ge a a₂ with ha2 | ha2
        · exact absurd haroot
            (no_cubic_root_Ioo_not_between hφ hμ hν hfb (Or.inr hEq_s.symm.le) a ⟨ha1, ha2⟩)
        · exact Or.inr (hc₃_u a ⟨⟨ha2, ha_mem.2⟩, haroot⟩)
    · rintro (rfl | rfl)
      · exact ⟨hfb.1, ha₁_root⟩
      · exact ⟨lt_of_lt_of_le (lt_trans hfb.1 hfb.2.1) hc₃.1.1, hc₃.2⟩

/-- Exact characterization of two distinct positive roots of `cubicPoly p` under the 2-fold
regime `IsForwardBackwardThresholds p a₁ a₂`: `1 < R_φ p` and either `R_c < R₀ < 1`, or
`R₀ = 1` with `R_c < 1 < R₀^*`, or `1 < R₀` with `R₀ = R_c` or `R₀ = R₀^*`. -/
theorem two_pos_roots_iff_thresholds {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 < p.γ)
    (hφ : 0 < p.φ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ) (hν : 0 < p.ν) {a₁ a₂ : ℝ}
    (hfb : IsForwardBackwardThresholds p a₁ a₂) :
    (∃ r₁ r₂, 0 < r₁ ∧ r₁ < r₂ ∧ ∀ a, 0 < a ∧ cubicPoly p a = 0 ↔ a = r₁ ∨ a = r₂) ↔
      1 < Rphi p ∧
        ((R0Curve p a₂ < R0 p ∧ R0 p < 1) ∨
          (R0 p = 1 ∧ R0Curve p a₂ < 1 ∧ 1 < R0Curve p a₁) ∨
          (1 < R0 p ∧ (R0 p = R0Curve p a₂ ∨ R0 p = R0Curve p a₁))) := by
  have hRφ_pos : 0 < Rphi p := Rphi_pos hφ hμ hγ.le
  have hRμ_mem : Rmu p ∈ Ioo 0 1 := Rmu_mem_Ioo hμ hγ
  have hR0_nn : 0 ≤ R0 p := R0_nonneg hβ hκ hμ hγ.le
  have hmono1 := strictMonoOn_R0Curve_Icc_zero hRφ_pos hRμ_mem hν hfb
  have hanti2 := strictAntiOn_R0Curve_Icc hRφ_pos hRμ_mem hν hfb
  have hmono3 := strictMonoOn_R0Curve_Ico hRφ_pos hRμ_mem hν hfb
  have h1_lt_star : 1 < R0Curve p a₁ := by
    rw [← R0Curve_zero hRμ_mem.1.ne']
    exact hmono1 ⟨le_rfl, hfb.1.le⟩ ⟨hfb.1.le, le_rfl⟩ hfb.1
  constructor
  · rintro ⟨r₁, r₂, hr₁_pos, hr₁₂, hiff⟩
    have hr₁_root : cubicPoly p r₁ = 0 := ((hiff r₁).mpr (Or.inl rfl)).2
    have hr₂_root : cubicPoly p r₂ = 0 := ((hiff r₂).mpr (Or.inr rfl)).2
    refine ⟨one_lt_Rphi_of_two_pos_roots hμ hγ.le hφ.le hβ hκ hν.le hr₁_pos hr₁₂
      hr₁_root hr₂_root, ?_⟩
    obtain ⟨hr₁_mem, hr₁_eq⟩ :=
      mem_Ioo_aMax_and_R0Curve_eq_of_pos_root hR0_nn hRφ_pos hRμ_mem hν.le hr₁_pos hr₁_root
    obtain ⟨hr₂_mem, hr₂_eq⟩ := mem_Ioo_aMax_and_R0Curve_eq_of_pos_root hR0_nn hRφ_pos hRμ_mem hν.le
      (lt_trans hr₁_pos hr₁₂) hr₂_root
    have hle_one_Rc : R0 p ≤ 1 → R0Curve p a₂ < R0 p := fun hle ↦ by
      have hr₁_not1 := no_cubic_root_Ioc_le_one hRφ_pos hRμ_mem hν hfb hle r₁
      have hr₁_gt1 : a₁ < r₁ := by
        by_contra hle1; push Not at hle1; exact hr₁_not1 ⟨hr₁_pos, hle1⟩ hr₁_root
      have hr₁_lt2 : r₁ < a₂ := by
        by_contra hge; push Not at hge
        have hinj := hmono3.injOn ⟨hge, hr₁_mem.2⟩ ⟨by linarith, hr₂_mem.2⟩
          (hr₁_eq.symm.trans hr₂_eq)
        linarith
      have hRc_lt : R0Curve p a₂ < R0Curve p r₁ :=
        hanti2 ⟨hr₁_gt1.le, hr₁_lt2.le⟩ ⟨hfb.2.1.le, le_rfl⟩ hr₁_lt2
      exact hr₁_eq ▸ hRc_lt
    rcases lt_trichotomy (R0 p) 1 with hR0_lt | hR0_eq | hR0_gt
    · exact Or.inl ⟨hle_one_Rc hR0_lt.le, hR0_lt⟩
    · exact Or.inr (Or.inl ⟨hR0_eq, hR0_eq ▸ hle_one_Rc hR0_eq.le, h1_lt_star⟩)
    · refine Or.inr (Or.inr ⟨hR0_gt, ?_⟩)
      by_contra hnot
      push Not at hnot
      rcases lt_or_gt_of_ne hnot.1 with hlt_c | hgt_c
      · have hle1 : ∀ x, 0 < x → cubicPoly p x = 0 → x ∈ Ioo 0 (aMax p) → x ≤ a₁ :=
          fun x _ hrx hxm ↦ by
            by_contra h1; push Not at h1
            rcases lt_or_ge x a₂ with h2 | h2
            · exact no_cubic_root_Ioo_not_between hRφ_pos hRμ_mem hν hfb (Or.inl hlt_c.le)
                x ⟨h1, h2⟩ hrx
            · exact no_cubic_root_Ico_lt hRφ_pos hRμ_mem hν hfb hlt_c x ⟨h2, hxm.2⟩ hrx
        have hinj := hmono1.injOn ⟨hr₁_pos.le, hle1 r₁ hr₁_pos hr₁_root hr₁_mem⟩
          ⟨(hr₁_pos.trans hr₁₂).le, hle1 r₂ (hr₁_pos.trans hr₁₂) hr₂_root hr₂_mem⟩
          (hr₁_eq.symm.trans hr₂_eq)
        linarith
      · rcases lt_or_gt_of_ne hnot.2 with hlt_s | hgt_s
        · obtain ⟨c₁, hc₁, _⟩ :=
            existsUnique_root_Ioc_zero_a1 hRφ_pos hRμ_mem hν hfb hR0_gt hlt_s.le
          obtain ⟨c₂, hc₂, _⟩ := existsUnique_root_Ioo_a1_a2 hRφ_pos hRμ_mem hν hfb hgt_c hlt_s
          obtain ⟨c₃, hc₃, _⟩ :=
            existsUnique_root_Ico_a2_aMax hR0_nn hRφ_pos hRμ_mem hν hfb hgt_c.le
          have h12 : c₁ < c₂ := lt_of_le_of_lt hc₁.1.2 hc₂.1.1
          have h23 : c₂ < c₃ := lt_of_lt_of_le hc₂.1.2 hc₃.1.1
          rcases (hiff c₁).mp ⟨hc₁.1.1, hc₁.2⟩ with rfl | rfl <;>
            rcases (hiff c₂).mp ⟨lt_trans hfb.1 hc₂.1.1, hc₂.2⟩ with h2a | h2b <;>
            rcases (hiff c₃).mp
              ⟨lt_of_lt_of_le (lt_trans hfb.1 hfb.2.1) hc₃.1.1, hc₃.2⟩ with h3a | h3b <;>
            linarith
        · have hr₁_ge2 : a₂ ≤ r₁ := by
            by_contra h2; push Not at h2
            rcases le_or_gt r₁ a₁ with h1 | h1
            · exact no_cubic_root_Ioc_gt hRφ_pos hRμ_mem hν hfb hgt_s r₁ ⟨hr₁_pos, h1⟩ hr₁_root
            · exact no_cubic_root_Ioo_not_between hRφ_pos hRμ_mem hν hfb (Or.inr hgt_s.le)
                r₁ ⟨h1, h2⟩ hr₁_root
          have hinj := hmono3.injOn ⟨hr₁_ge2, hr₁_mem.2⟩ ⟨by linarith, hr₂_mem.2⟩
            (hr₁_eq.symm.trans hr₂_eq)
          linarith
  · rintro ⟨_, ⟨hRc_lt, hR0_lt⟩ | ⟨hR0_eq, hRc_lt, _⟩ | ⟨hR0_gt, hfold⟩⟩
    · exact two_pos_roots_of_R0_le_one hR0_nn hRφ_pos hRμ_mem hν hfb hR0_lt.le hRc_lt
    · exact two_pos_roots_of_R0_le_one hR0_nn hRφ_pos hRμ_mem hν hfb hR0_eq.le (hR0_eq ▸ hRc_lt)
    · exact two_pos_roots_of_fold_eq hR0_nn hRφ_pos hRμ_mem hν hfb hR0_gt hfold

/-- Direct sufficiency for exact 2 distinct positive roots in Region 2 (`R_c < R₀ < 1`). -/
theorem two_pos_roots_of_Rc_lt_R0_lt_one {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 < p.γ)
    (hφ : 0 < p.φ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ) (hν : 0 < p.ν) {a₁ a₂ : ℝ}
    (hfb : IsForwardBackwardThresholds p a₁ a₂) (hRc : R0Curve p a₂ < R0 p) (hR0 : R0 p < 1) :
    ∃ r₁ r₂, 0 < r₁ ∧ r₁ < r₂ ∧ ∀ a, 0 < a ∧ cubicPoly p a = 0 ↔ a = r₁ ∨ a = r₂ := by
  have hRφ_pos : 0 < Rphi p := Rphi_pos hφ hμ hγ.le
  have hRμ_mem : Rmu p ∈ Ioo 0 1 := Rmu_mem_Ioo hμ hγ
  have hR0_nn : 0 ≤ R0 p := R0_nonneg hβ hκ hμ hγ.le
  have h1_lt_star : 1 < R0Curve p a₁ := by
    rw [← R0Curve_zero hRμ_mem.1.ne']
    exact (strictMonoOn_R0Curve_Icc_zero hRφ_pos hRμ_mem hν hfb) ⟨le_rfl, hfb.1.le⟩
      ⟨hfb.1.le, le_rfl⟩ hfb.1
  obtain ⟨c₂, hc₂, _⟩ :=
    existsUnique_root_Ioo_a1_a2 hRφ_pos hRμ_mem hν hfb hRc (lt_trans hR0 h1_lt_star)
  obtain ⟨c₃, hc₃, _⟩ :=
    existsUnique_root_Ico_a2_aMax hR0_nn hRφ_pos hRμ_mem hν hfb hRc.le
  have hRφ_gt := one_lt_Rphi_of_two_pos_roots hμ hγ.le hφ.le hβ hκ hν.le
    (lt_trans hfb.1 hc₂.1.1) (lt_of_lt_of_le hc₂.1.2 hc₃.1.1) hc₂.2 hc₃.2
  exact (two_pos_roots_iff_thresholds hμ hγ hφ hβ hκ hν hfb).mpr
    ⟨hRφ_gt, Or.inl ⟨hRc, hR0⟩⟩

/-- Direct sufficiency for exact 2 distinct positive endemic equilibria in `ODE.massSimplex`
in Region 2 (`R_c < R₀ < 1`). -/
theorem two_pos_equilibria_of_Rc_lt_R0_lt_one {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 < p.γ)
    (hφ : 0 < p.φ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ) (hν : 0 < p.ν) {a₁ a₂ : ℝ}
    (hfb : IsForwardBackwardThresholds p a₁ a₂) (hRc : R0Curve p a₂ < R0 p) (hR0 : R0 p < 1) :
    ∃ x₁ x₂ : EuclideanSpace ℝ (Fin 3), x₁ ≠ x₂ ∧
      x₁ ∈ ODE.massSimplex (Fin 3) 1 ∧ x₂ ∈ ODE.massSimplex (Fin 3) 1 ∧
      0 < x₁ 1 ∧ 0 < x₂ 1 ∧ rescaledRHS p x₁ = 0 ∧ rescaledRHS p x₂ = 0 ∧
      ∀ x ∈ ODE.nonnegOrthant (Fin 3), 0 < x 1 → rescaledRHS p x = 0 → x = x₁ ∨ x = x₂ := by
  obtain ⟨r₁, r₂, hr₁, hr₁₂, hiff⟩ :=
    two_pos_roots_of_Rc_lt_R0_lt_one hμ hγ hφ hβ hκ hν hfb hRc hR0
  have hm₁ := (endemicPointNuPos_mem_massSimplex hμ hγ.le hφ.le hβ hκ hν.le hr₁
    ((hiff r₁).mpr (Or.inl rfl)).2).2
  have hm₂ := (endemicPointNuPos_mem_massSimplex hμ hγ.le hφ.le hβ hκ hν.le (lt_trans hr₁ hr₁₂)
    ((hiff r₂).mpr (Or.inr rfl)).2).2
  have heq₁ : rescaledRHS p (endemicPointNuPos p r₁) = 0 :=
    (endemic_nu_pos_iff hμ hγ.le hφ.le hβ hκ hν.le (by simpa using hr₁)).mpr
      ⟨rfl, ((hiff r₁).mpr (Or.inl rfl)).2⟩
  have heq₂ : rescaledRHS p (endemicPointNuPos p r₂) = 0 :=
    (endemic_nu_pos_iff hμ hγ.le hφ.le hβ hκ hν.le (by simpa using lt_trans hr₁ hr₁₂)).mpr
      ⟨rfl, ((hiff r₂).mpr (Or.inr rfl)).2⟩
  refine ⟨endemicPointNuPos p r₁, endemicPointNuPos p r₂, ?_, hm₁, hm₂, ?_, ?_, heq₁, heq₂, ?_⟩
  · intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h; simp at this; linarith
  · simpa using hr₁
  · simpa using lt_trans hr₁ hr₁₂
  · intro x _ hx1 hrhs
    obtain ⟨hpt, hroot⟩ := (endemic_nu_pos_iff hμ hγ.le hφ.le hβ hκ hν.le hx1).mp hrhs
    rcases (hiff (x 1)).mp ⟨hx1, hroot⟩ with he | he
    · exact Or.inl (by rw [hpt, he])
    · exact Or.inr (by rw [hpt, he])

/-- Unconditional three-equilibrium necessary condition: if `cubicPoly p` has three distinct
positive roots `0 < r₁ < r₂ < r₃`, then `1 < R₀ p`, `1 < R_φ p`, and there exist fold points
`a₁ ∈ (r₁, r₂)` and `a₂ ∈ (r₂, r₃)` witnessing `IsForwardBackwardThresholds p a₁ a₂` with
`R_c < R₀ < R₀^*`. -/
theorem three_pos_roots_implies_thresholds {p : RelapseParams} (hν : 0 < p.ν) (hμ : 0 < p.μ)
    (hγ : 0 < p.γ) (hφ : 0 < p.φ) (hβ : 0 < p.β) (hκ : 0 < p.κ) {r₁ r₂ r₃ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃)
    (hroot₁ : cubicPoly p r₁ = 0) (hroot₂ : cubicPoly p r₂ = 0) (hroot₃ : cubicPoly p r₃ = 0) :
    1 < R0 p ∧ 1 < Rphi p ∧
      ∃ a₁ ∈ Ioo r₁ r₂, ∃ a₂ ∈ Ioo r₂ r₃,
        IsForwardBackwardThresholds p a₁ a₂ ∧
          R0Curve p a₂ < R0 p ∧ R0 p < R0Curve p a₁ := by
  have hRφ_pos : 0 < Rphi p := Rphi_pos hφ hμ hγ.le
  have hRμ_mem : Rmu p ∈ Ioo 0 1 := Rmu_mem_Ioo hμ hγ
  have hR0_pos : 0 < R0 p := R0_pos hβ hκ hμ hγ.le
  have hRφ_gt : 1 < Rphi p :=
    one_lt_Rphi_of_two_pos_roots hμ hγ.le hφ.le hβ.le hκ.le hν.le hr₁ hr₁₂ hroot₁ hroot₂
  have hc3 : 0 < cubicCoeff3 p := by rw [cubicCoeff3_def]; positivity
  have hP_ne : cubicPolynomial p ≠ 0 :=
    cubicPolynomial_ne_zero_of_pos_phi hμ hγ.le hφ hβ.le hκ.le
  have hdeg : (cubicPolynomial p).natDegree = 3 := by
    rw [cubicPolynomial_def]; compute_degree!; exact hc3.ne'
  have hlc : (cubicPolynomial p).leadingCoeff = cubicCoeff3 p := by
    rw [leadingCoeff, hdeg, cubicPolynomial_def]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  let S : Finset ℝ := {r₁, r₂, r₃}
  have hr₁_ne : r₁ ∉ ({r₂, r₃} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> linarith
  have hr₂_ne : r₂ ∉ ({r₃} : Finset ℝ) := by simp [hr₂₃.ne]
  have hS_card : S.card = 3 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem hr₁_ne, Finset.card_insert_of_notMem hr₂_ne,
      Finset.card_singleton]
  have hS_le : S.val ≤ (cubicPolynomial p).roots := by
    rw [← Multiset.prod_X_sub_C_dvd_iff_le_roots hP_ne, ← Finset.prod_eq_multiset_prod]
    refine Finset.prod_dvd_of_coprime
      (fun x _ y _ hxy ↦ pairwise_coprime_X_sub_C Function.injective_id hxy) fun x hx ↦ ?_
    rw [dvd_iff_isRoot, IsRoot, cubicPolynomial_eval]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard_eq : (cubicPolynomial p).roots.card = 3 :=
    le_antisymm ((card_roots' _).trans_eq hdeg) (hS_card ▸ Multiset.card_le_card hS_le)
  have hroots_eq : (cubicPolynomial p).roots = S.val :=
    Multiset.eq_of_le_of_card_le hS_le (by simp [hS_card, hcard_eq]) |>.symm
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C (hcard_eq.trans hdeg.symm)
  rw [hroots_eq, ← Finset.prod_eq_multiset_prod] at hsplit
  have h0_eval := congrArg (fun q : ℝ[X] ↦ q.eval 0) hsplit
  simp only [cubicPolynomial_eval, cubicPoly_eval_zero, hlc, eval_mul, eval_C, eval_prod,
    eval_sub, eval_X] at h0_eval
  dsimp only [S] at h0_eval
  rw [Finset.prod_insert hr₁_ne, Finset.prod_insert hr₂_ne, Finset.prod_singleton] at h0_eval
  have hR0_gt : 1 < R0 p := by
    have hneg : Rmu p ^ 2 * (1 - R0 p) < 0 := by
      rw [← h0_eval]
      have hprod : 0 < cubicCoeff3 p * r₁ * r₂ * r₃ :=
        mul_pos (mul_pos (mul_pos hc3 hr₁) (lt_trans hr₁ hr₁₂)) (lt_trans (lt_trans hr₁ hr₁₂) hr₂₃)
      linarith
    have : 1 - R0 p < 0 := by
      by_contra hle; push Not at hle
      have : 0 ≤ Rmu p ^ 2 * (1 - R0 p) := mul_nonneg (sq_nonneg _) hle
      linarith
    linarith
  obtain ⟨hr₁_mem, hr₁_eq⟩ :=
    mem_Ioo_aMax_and_R0Curve_eq_of_pos_root hR0_pos.le hRφ_pos hRμ_mem hν.le hr₁ hroot₁
  obtain ⟨hr₂_mem, hr₂_eq⟩ :=
    mem_Ioo_aMax_and_R0Curve_eq_of_pos_root hR0_pos.le hRφ_pos hRμ_mem hν.le
      (lt_trans hr₁ hr₁₂) hroot₂
  obtain ⟨hr₃_mem, hr₃_eq⟩ :=
    mem_Ioo_aMax_and_R0Curve_eq_of_pos_root hR0_pos.le hRφ_pos hRμ_mem hν.le
      (lt_trans (lt_trans hr₁ hr₁₂) hr₂₃) hroot₃
  have hderiv : ∀ x ∈ Ioo 0 (aMax p),
      HasDerivAt (R0Curve p) (-(wronskianPoly p).eval x / ((aPoly p).eval x) ^ 2) x :=
    fun x hx ↦ hasDerivAt_R0Curve (aPoly_neg_of_mem_Ioo hRφ_pos hRμ_mem
      ⟨lt_trans (div_neg_of_neg_of_pos (neg_neg_of_pos hRμ_mem.1) hRφ_pos) hx.1, hx.2⟩).ne
  have hcont12 : ContinuousOn (R0Curve p) (Icc r₁ r₂) :=
    continuousOn_R0Curve hRφ_pos hRμ_mem fun x hx ↦
      ⟨hr₁.le.trans hx.1, hx.2.trans_lt hr₂_mem.2⟩
  have hcont23 : ContinuousOn (R0Curve p) (Icc r₂ r₃) :=
    continuousOn_R0Curve hRφ_pos hRμ_mem fun x hx ↦
      ⟨(lt_trans hr₁ hr₁₂).le.trans hx.1, hx.2.trans_lt hr₃_mem.2⟩
  obtain ⟨a₁, ha₁, hda₁⟩ := exists_hasDerivAt_eq_zero hr₁₂ hcont12 (hr₁_eq.symm.trans hr₂_eq)
    (fun x hx ↦ hderiv x ⟨lt_trans hr₁ hx.1, hx.2.trans hr₂_mem.2⟩)
  obtain ⟨a₂, ha₂, hda₂⟩ := exists_hasDerivAt_eq_zero hr₂₃ hcont23 (hr₂_eq.symm.trans hr₃_eq)
    (fun x hx ↦ hderiv x ⟨lt_trans (lt_trans hr₁ hr₁₂) hx.1, hx.2.trans hr₃_mem.2⟩)
  have ha₁_neg : (aPoly p).eval a₁ ≠ 0 := (aPoly_neg_of_mem_Ioo hRφ_pos hRμ_mem
    ⟨lt_trans (div_neg_of_neg_of_pos (neg_neg_of_pos hRμ_mem.1) hRφ_pos) (lt_trans hr₁ ha₁.1),
      ha₁.2.trans hr₂_mem.2⟩).ne
  have ha₂_neg : (aPoly p).eval a₂ ≠ 0 := (aPoly_neg_of_mem_Ioo hRφ_pos hRμ_mem
    ⟨lt_trans (div_neg_of_neg_of_pos (neg_neg_of_pos hRμ_mem.1) hRφ_pos)
      (lt_trans (lt_trans hr₁ hr₁₂) ha₂.1), ha₂.2.trans hr₃_mem.2⟩).ne
  have hWa₁ : (wronskianPoly p).eval a₁ = 0 := by
    have hz := (div_eq_zero_iff.mp hda₁).resolve_right (pow_ne_zero 2 ha₁_neg)
    linarith
  have hWa₂ : (wronskianPoly p).eval a₂ = 0 := by
    have hz := (div_eq_zero_iff.mp hda₂).resolve_right (pow_ne_zero 2 ha₂_neg)
    linarith
  have hfb : IsForwardBackwardThresholds p a₁ a₂ :=
    ⟨lt_trans hr₁ ha₁.1, lt_trans ha₁.2 ha₂.1, lt_trans ha₂.2 hr₃_mem.2, hWa₁, hWa₂⟩
  have hlt1 : R0Curve p r₁ < R0Curve p a₁ :=
    (strictMonoOn_R0Curve_Icc_zero hRφ_pos hRμ_mem hν hfb)
      ⟨hr₁.le, ha₁.1.le⟩ ⟨hfb.1.le, le_rfl⟩ ha₁.1
  have hlt2 : R0Curve p a₂ < R0Curve p r₂ :=
    (strictAntiOn_R0Curve_Icc hRφ_pos hRμ_mem hν hfb)
      ⟨ha₁.2.le, ha₂.1.le⟩ ⟨hfb.2.1.le, le_rfl⟩ ha₂.1
  exact ⟨hR0_gt, hRφ_gt, a₁, ha₁, a₂, ha₂, hfb, by linarith, by linarith⟩

/-- Sufficiency for exact 3 distinct positive roots in Region 3 (`max 1 R_c < R₀ < R₀^*`). -/
theorem three_pos_roots_of_thresholds {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 < p.γ)
    (hφ : 0 < p.φ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ) (hν : 0 < p.ν) {a₁ a₂ : ℝ}
    (hfb : IsForwardBackwardThresholds p a₁ a₂) (h1 : 1 < R0 p) (hRc : R0Curve p a₂ < R0 p)
    (hStar : R0 p < R0Curve p a₁) :
    ∃ r₁ r₂ r₃, 0 < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃ ∧
      ∀ a, 0 < a ∧ cubicPoly p a = 0 ↔ a = r₁ ∨ a = r₂ ∨ a = r₃ := by
  have hRφ_pos : 0 < Rphi p := Rphi_pos hφ hμ hγ.le
  have hRμ_mem : Rmu p ∈ Ioo 0 1 := Rmu_mem_Ioo hμ hγ
  have hR0_nn : 0 ≤ R0 p := R0_nonneg hβ hκ hμ hγ.le
  obtain ⟨c₁, hc₁, hc₁_u⟩ := existsUnique_root_Ioc_zero_a1 hRφ_pos hRμ_mem hν hfb h1 hStar.le
  obtain ⟨c₂, hc₂, hc₂_u⟩ := existsUnique_root_Ioo_a1_a2 hRφ_pos hRμ_mem hν hfb hRc hStar
  obtain ⟨c₃, hc₃, hc₃_u⟩ := existsUnique_root_Ico_a2_aMax hR0_nn hRφ_pos hRμ_mem hν hfb hRc.le
  refine ⟨c₁, c₂, c₃, hc₁.1.1, lt_of_le_of_lt hc₁.1.2 hc₂.1.1, lt_of_lt_of_le hc₂.1.2 hc₃.1.1,
    fun a ↦ ?_⟩
  constructor
  · rintro ⟨ha_pos, haroot⟩
    obtain ⟨ha_mem, _⟩ :=
      mem_Ioo_aMax_and_R0Curve_eq_of_pos_root hR0_nn hRφ_pos hRμ_mem hν.le ha_pos haroot
    rcases le_or_gt a a₁ with ha1 | ha1
    · exact Or.inl (hc₁_u a ⟨⟨ha_pos, ha1⟩, haroot⟩)
    · rcases lt_or_ge a a₂ with ha2 | ha2
      · exact Or.inr (Or.inl (hc₂_u a ⟨⟨ha1, ha2⟩, haroot⟩))
      · exact Or.inr (Or.inr (hc₃_u a ⟨⟨ha2, ha_mem.2⟩, haroot⟩))
  · rintro (rfl | rfl | rfl)
    · exact ⟨hc₁.1.1, hc₁.2⟩
    · exact ⟨lt_trans hfb.1 hc₂.1.1, hc₂.2⟩
    · exact ⟨lt_of_lt_of_le (lt_trans hfb.1 hfb.2.1) hc₃.1.1, hc₃.2⟩

/-- Equilibrium-level necessary condition for three distinct positive endemic equilibria: if
`rescaledRHS p` has three equilibria `x₁, x₂, x₃` with `0 < x₁ 1 < x₂ 1 < x₃ 1`, then
`1 < R₀ p`, `1 < R_φ p`, and there exist fold points `a₁ ∈ (x₁ 1, x₂ 1)` and `a₂ ∈ (x₂ 1, x₃ 1)`
witnessing `IsForwardBackwardThresholds p a₁ a₂` with `R_c < R₀ < R₀^*`. -/
theorem three_pos_equilibria_implies_thresholds {p : RelapseParams} (hν : 0 < p.ν) (hμ : 0 < p.μ)
    (hγ : 0 < p.γ) (hφ : 0 < p.φ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ)
    {x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 3)}
    (hx₁ : 0 < x₁ 1) (hx₁₂ : x₁ 1 < x₂ 1) (hx₂₃ : x₂ 1 < x₃ 1)
    (heq₁ : rescaledRHS p x₁ = 0) (heq₂ : rescaledRHS p x₂ = 0) (heq₃ : rescaledRHS p x₃ = 0) :
    1 < R0 p ∧ 1 < Rphi p ∧
      ∃ a₁ ∈ Ioo (x₁ 1) (x₂ 1), ∃ a₂ ∈ Ioo (x₂ 1) (x₃ 1),
        IsForwardBackwardThresholds p a₁ a₂ ∧
          R0Curve p a₂ < R0 p ∧ R0 p < R0Curve p a₁ := by
  have hr₁ := ((endemic_nu_pos_iff hμ hγ.le hφ.le hβ hκ hν.le hx₁).mp heq₁).2
  have hr₂ := ((endemic_nu_pos_iff hμ hγ.le hφ.le hβ hκ hν.le (hx₁.trans hx₁₂)).mp heq₂).2
  have hr₃ :=
    ((endemic_nu_pos_iff hμ hγ.le hφ.le hβ hκ hν.le ((hx₁.trans hx₁₂).trans hx₂₃)).mp heq₃).2
  have hR0_ne : R0 p ≠ 0 := fun hR0 ↦ by
    obtain ⟨hRμ_pos, hRμ_le⟩ := Rmu_pos_and_le_one hμ hγ.le
    have hRφ_nn : 0 ≤ Rphi p := Rphi_nonneg hφ.le hμ hγ.le
    have h1_Rμ : 0 ≤ 1 - Rmu p := sub_nonneg.mpr hRμ_le
    have hc3 : cubicCoeff3 p = 0 := by rw [cubicCoeff3_def, hR0, mul_zero]
    have hc2 : 0 ≤ cubicCoeff2 p := by rw [cubicCoeff2_def, hR0]; norm_num; positivity
    have hc1 : 0 ≤ cubicCoeff1 p := by rw [cubicCoeff1_def, hR0]; norm_num; positivity
    have hc0 : 0 < cubicCoeff0 p := by rw [cubicCoeff0_def, hR0]; positivity
    have hpos : 0 < cubicPoly p (x₁ 1) := by
      rw [cubicPoly_def, hc3, zero_mul, zero_add]
      have t2 : 0 ≤ cubicCoeff2 p * x₁ 1 ^ 2 := by positivity
      have t1 : 0 ≤ cubicCoeff1 p * x₁ 1 := by positivity
      linarith
    exact hpos.ne' hr₁
  have hβ_pos : 0 < p.β :=
    lt_of_le_of_ne hβ fun h0 ↦ hR0_ne (by rw [R0_def, ← h0, zero_mul, zero_div])
  have hκ_pos : 0 < p.κ :=
    lt_of_le_of_ne hκ fun h0 ↦ hR0_ne (by rw [R0_def, ← h0, mul_zero, zero_div])
  exact three_pos_roots_implies_thresholds hν hμ hγ hφ hβ_pos hκ_pos hx₁ hx₁₂ hx₂₃ hr₁ hr₂ hr₃

/-- Equilibrium-level sufficiency for three distinct positive endemic equilibria in
`ODE.massSimplex (Fin 3) 1` in Region 3 (`max 1 R_c < R₀ < R₀^*`). -/
theorem three_pos_equilibria_of_thresholds {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 < p.γ)
    (hφ : 0 < p.φ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ) (hν : 0 < p.ν) {a₁ a₂ : ℝ}
    (hfb : IsForwardBackwardThresholds p a₁ a₂) (h1 : 1 < R0 p) (hRc : R0Curve p a₂ < R0 p)
    (hStar : R0 p < R0Curve p a₁) :
    ∃ x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 3),
      x₁ ∈ ODE.massSimplex (Fin 3) 1 ∧ x₂ ∈ ODE.massSimplex (Fin 3) 1 ∧
      x₃ ∈ ODE.massSimplex (Fin 3) 1 ∧
      0 < x₁ 1 ∧ x₁ 1 < x₂ 1 ∧ x₂ 1 < x₃ 1 ∧
      rescaledRHS p x₁ = 0 ∧ rescaledRHS p x₂ = 0 ∧ rescaledRHS p x₃ = 0 ∧
      ∀ x ∈ ODE.nonnegOrthant (Fin 3), 0 < x 1 → rescaledRHS p x = 0 →
        x = x₁ ∨ x = x₂ ∨ x = x₃ := by
  obtain ⟨r₁, r₂, r₃, hr₁, hr₁₂, hr₂₃, hiff⟩ :=
    three_pos_roots_of_thresholds hμ hγ hφ hβ hκ hν hfb h1 hRc hStar
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  have hr₃ : 0 < r₃ := hr₂.trans hr₂₃
  have hroot₁ : cubicPoly p r₁ = 0 := ((hiff r₁).mpr (Or.inl rfl)).2
  have hroot₂ : cubicPoly p r₂ = 0 := ((hiff r₂).mpr (Or.inr (Or.inl rfl))).2
  have hroot₃ : cubicPoly p r₃ = 0 := ((hiff r₃).mpr (Or.inr (Or.inr rfl))).2
  refine ⟨endemicPointNuPos p r₁, endemicPointNuPos p r₂, endemicPointNuPos p r₃,
    (endemicPointNuPos_mem_massSimplex hμ hγ.le hφ.le hβ hκ hν.le hr₁ hroot₁).2,
    (endemicPointNuPos_mem_massSimplex hμ hγ.le hφ.le hβ hκ hν.le hr₂ hroot₂).2,
    (endemicPointNuPos_mem_massSimplex hμ hγ.le hφ.le hβ hκ hν.le hr₃ hroot₃).2,
    hr₁, hr₁₂, hr₂₃,
    (endemic_nu_pos_iff hμ hγ.le hφ.le hβ hκ hν.le (by simpa using hr₁)).mpr ⟨rfl, hroot₁⟩,
    (endemic_nu_pos_iff hμ hγ.le hφ.le hβ hκ hν.le (by simpa using hr₂)).mpr ⟨rfl, hroot₂⟩,
    (endemic_nu_pos_iff hμ hγ.le hφ.le hβ hκ hν.le (by simpa using hr₃)).mpr ⟨rfl, hroot₃⟩,
    fun x _ hx1 hrhs ↦ ?_⟩
  obtain ⟨hpt, hroot⟩ := (endemic_nu_pos_iff hμ hγ.le hφ.le hβ hκ hν.le hx1).mp hrhs
  rcases (hiff (x 1)).mp ⟨hx1, hroot⟩ with he | he | he
  · exact Or.inl (by rw [hpt, he])
  · exact Or.inr (Or.inl (by rw [hpt, he]))
  · exact Or.inr (Or.inr (by rw [hpt, he]))

/-- Unconditional uniqueness threshold theorem: if `1 < R₀` and `R₀` strictly exceeds every
critical value of `R0Curve p` on `(0, aMax p)`, then `cubicPoly p` has a unique positive root. -/
theorem unique_pos_root_of_forall_wronskian_lt {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 < p.γ)
    (hφ : 0 < p.φ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ) (hν : 0 ≤ p.ν) (hR0 : 1 < R0 p)
    (hcrit : ∀ a ∈ Ioo 0 (aMax p), (wronskianPoly p).eval a = 0 → R0Curve p a < R0 p) :
    ∃! a, 0 < a ∧ cubicPoly p a = 0 := by
  have hRφ_pos : 0 < Rphi p := Rphi_pos hφ hμ hγ.le
  have hRμ_mem : Rmu p ∈ Ioo 0 1 := Rmu_mem_Ioo hμ hγ
  have hR0_nn : 0 ≤ R0 p := R0_nonneg hβ hκ hμ hγ.le
  have no_two : ∀ x y, 0 < x → cubicPoly p x = 0 → 0 < y → cubicPoly p y = 0 →
      x < y → False := by
    intro b a₀ hb_pos hb_root ha₀_pos ha₀_root hlt
    obtain ⟨hb_mem, hb_eq⟩ :=
      mem_Ioo_aMax_and_R0Curve_eq_of_pos_root hR0_nn hRφ_pos hRμ_mem hν hb_pos hb_root
    obtain ⟨ha₀_Ioo, ha₀_eq⟩ :=
      mem_Ioo_aMax_and_R0Curve_eq_of_pos_root hR0_nn hRφ_pos hRμ_mem hν ha₀_pos ha₀_root
    have hcont : ContinuousOn (R0Curve p) (Icc 0 a₀) :=
      continuousOn_R0Curve hRφ_pos hRμ_mem fun x hx ↦ ⟨hx.1, hx.2.trans_lt ha₀_Ioo.2⟩
    obtain ⟨m, hmK, hm_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr ha₀_pos.le⟩ hcont
    have hR0_le_m : R0 p ≤ R0Curve p m := by
      rw [hb_eq]; exact hm_max ⟨hb_pos.le, hlt.le⟩
    have hR0_0 : R0Curve p 0 = 1 := R0Curve_zero hRμ_mem.1.ne'
    have local_max_crit : ∀ z ∈ Ioo 0 a₀, IsMaxOn (R0Curve p) (Icc 0 a₀) z →
        (wronskianPoly p).eval z = 0 := by
      intro z hz hzmax
      have hnhds : Icc 0 a₀ ∈ 𝓝 z :=
        mem_nhds_iff.mpr ⟨Ioo 0 a₀, Ioo_subset_Icc_self, isOpen_Ioo, hz⟩
      have hz_Ioo : z ∈ Ioo 0 (aMax p) := ⟨hz.1, hz.2.trans ha₀_Ioo.2⟩
      have ha_neg : (aPoly p).eval z ≠ 0 := (aPoly_neg_of_mem_Ioo hRφ_pos hRμ_mem
        ⟨lt_trans (div_neg_of_neg_of_pos (neg_neg_of_pos hRμ_mem.1) hRφ_pos) hz_Ioo.1,
          hz_Ioo.2⟩).ne
      have hd0 := (hzmax.isLocalMax hnhds).hasDerivAt_eq_zero (hasDerivAt_R0Curve ha_neg)
      have hnum := (div_eq_zero_iff.mp hd0).resolve_right (pow_ne_zero 2 ha_neg)
      linarith
    rcases eq_or_lt_of_le hR0_le_m with heq | hm_gt
    · have hb_max : IsMaxOn (R0Curve p) (Icc 0 a₀) b := fun x hx ↦ by
        calc R0Curve p x ≤ R0Curve p m := hm_max hx
          _ = R0 p := heq.symm
          _ = R0Curve p b := hb_eq
      have hWb := local_max_crit b ⟨hb_pos, hlt⟩ hb_max
      linarith [hcrit b hb_mem hWb]
    · have hm_ne0 : m ≠ 0 := fun h0 ↦ by rw [h0, hR0_0] at hm_gt; linarith
      have hm_nea₀ : m ≠ a₀ := fun ha ↦ by rw [ha, ← ha₀_eq] at hm_gt; linarith
      have hm_Ioo : m ∈ Ioo 0 a₀ :=
        ⟨lt_of_le_of_ne hmK.1 hm_ne0.symm, lt_of_le_of_ne hmK.2 hm_nea₀⟩
      have hWm := local_max_crit m hm_Ioo hm_max
      linarith [hcrit m ⟨hm_Ioo.1, hm_Ioo.2.trans ha₀_Ioo.2⟩ hWm]
  obtain ⟨a₀, ha₀_mem, ha₀_root⟩ := exists_pos_equilibrium_of_one_lt_R0 hR0 hμ hγ.le hφ.le hν
  refine ⟨a₀, ⟨ha₀_mem.1, ha₀_root⟩, fun b ⟨hb_pos, hb_root⟩ ↦ ?_⟩
  rcases lt_trichotomy b a₀ with hlt | rfl | hgt
  · exact absurd hlt (no_two b a₀ hb_pos hb_root ha₀_mem.1 ha₀_root)
  · rfl
  · exact absurd hgt (no_two a₀ b ha₀_mem.1 ha₀_root hb_pos hb_root)

/-- Uniqueness threshold theorem in the 2-fold regime: if `IsForwardBackwardThresholds p a₁ a₂`
and `R₀^* = R0Curve p a₁ < R₀ p`, then `1 < R0Curve p a₁ < R₀ p` and `cubicPoly p` has a unique
positive root. -/
theorem unique_pos_root_of_thresholds_lt {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 < p.γ)
    (hφ : 0 < p.φ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ) (hν : 0 < p.ν) {a₁ a₂ : ℝ}
    (hfb : IsForwardBackwardThresholds p a₁ a₂) (hR0 : R0Curve p a₁ < R0 p) :
    1 < R0Curve p a₁ ∧ ∃! a, 0 < a ∧ cubicPoly p a = 0 := by
  have hRφ_pos : 0 < Rphi p := Rphi_pos hφ hμ hγ.le
  have hRμ_mem : Rmu p ∈ Ioo 0 1 := Rmu_mem_Ioo hμ hγ
  have h1_lt : 1 < R0Curve p a₁ := by
    rw [← R0Curve_zero hRμ_mem.1.ne']
    exact (strictMonoOn_R0Curve_Icc_zero hRφ_pos hRμ_mem hν hfb) ⟨le_rfl, hfb.1.le⟩
      ⟨hfb.1.le, le_rfl⟩ hfb.1
  have hRc_lt : R0Curve p a₂ < R0Curve p a₁ :=
    (strictAntiOn_R0Curve_Icc hRφ_pos hRμ_mem hν hfb) ⟨le_rfl, hfb.2.1.le⟩
      ⟨hfb.2.1.le, le_rfl⟩ hfb.2.1
  have hsigns := (wronskianPoly_signs_of_thresholds hRφ_pos hRμ_mem hν hfb).2.2.2
  refine ⟨h1_lt, unique_pos_root_of_forall_wronskian_lt hμ hγ hφ hβ hκ hν.le
    (lt_trans h1_lt hR0) fun a ha hWa ↦ ?_⟩
  rcases hsigns a ⟨ha.1.le, ha.2⟩ hWa with rfl | rfl
  · exact hR0
  · exact lt_trans hRc_lt hR0

/-- Unique positive endemic equilibrium in `ODE.nonnegOrthant (Fin 3)` (automatically lying in
`ODE.massSimplex (Fin 3) 1` via `endemicPointNuPos_mem_massSimplex` and `sum_rescaledRHS`) under
`0 < p.μ, p.γ, p.φ, p.ν`, `0 ≤ p.β, p.κ`, `IsForwardBackwardThresholds p a₁ a₂`, and
`R0Curve p a₁ < R0 p`. -/
theorem unique_pos_equilibrium_of_thresholds_lt {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 < p.γ)
    (hφ : 0 < p.φ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ) (hν : 0 < p.ν) {a₁ a₂ : ℝ}
    (hfb : IsForwardBackwardThresholds p a₁ a₂) (hR0 : R0Curve p a₁ < R0 p) :
    ∃! x : EuclideanSpace ℝ (Fin 3), x ∈ ODE.nonnegOrthant (Fin 3) ∧ 0 < x 1 ∧
      rescaledRHS p x = 0 := by
  obtain ⟨a, ha, ha_u⟩ := (unique_pos_root_of_thresholds_lt hμ hγ hφ hβ hκ hν hfb hR0).2
  have hm := (endemicPointNuPos_mem_massSimplex hμ hγ.le hφ.le hβ hκ hν.le ha.1 ha.2).2
  have heq : rescaledRHS p (endemicPointNuPos p a) = 0 :=
    (endemic_nu_pos_iff hμ hγ.le hφ.le hβ hκ hν.le (by simpa using ha.1)).mpr ⟨rfl, ha.2⟩
  refine ⟨endemicPointNuPos p a, ⟨hm.1, by simpa using ha.1, heq⟩, ?_⟩
  rintro x ⟨_, hx1, hrhs⟩
  obtain ⟨hpt, hroot⟩ := (endemic_nu_pos_iff hμ hγ.le hφ.le hβ hκ hν.le hx1).mp hrhs
  rw [hpt, ha_u (x 1) ⟨hx1, hroot⟩]

/-! ### 2. Parameter Shifts (`ν`, `φ`) and Numerical Benchmarks (Section 3.2.3) -/

/-- Strict rightward shift of `R0Curve` as willingness `ν` increases (for fixed `μ, γ, φ`). -/
theorem R0Curve_strictMono_nu {p₁ p₂ : RelapseParams} (hμ_eq : p₁.μ = p₂.μ)
    (hγ_eq : p₁.γ = p₂.γ) (hφ_eq : p₁.φ = p₂.φ) (hμ : 0 < p₁.μ) (hγ : 0 < p₁.γ)
    (hφ : 0 < p₁.φ) (hν : p₁.ν < p₂.ν) {a : ℝ} (ha : a ∈ Ioo 0 (aMax p₁)) :
    R0Curve p₁ a < R0Curve p₂ a := by
  have hRμ_eq : Rmu p₁ = Rmu p₂ := by rw [Rmu_def, Rmu_def, hμ_eq, hγ_eq]
  have hRφ_eq : Rphi p₁ = Rphi p₂ := by rw [Rphi_def, Rphi_def, hφ_eq, hμ_eq, hγ_eq]
  have ha_eq : aPoly p₁ = aPoly p₂ := by rw [aPoly_def, aPoly_def, qPoly_def, qPoly_def,
    hRφ_eq, hRμ_eq]
  have hRφ_pos : 0 < Rphi p₁ := Rphi_pos hφ hμ hγ.le
  have hRμ_mem : Rmu p₁ ∈ Ioo 0 1 := Rmu_mem_Ioo hμ hγ
  have ha_neg : (aPoly p₁).eval a < 0 := aPoly_neg_of_mem_Ioo hRφ_pos hRμ_mem
    ⟨lt_trans (div_neg_of_neg_of_pos (neg_neg_of_pos hRμ_mem.1) hRφ_pos) ha.1, ha.2⟩
  have hb_lt : (bPoly p₁).eval a < (bPoly p₂).eval a := by
    rw [bPoly_eval, bPoly_eval, hRμ_eq, hRφ_eq]
    have hRμ2 : 0 < Rmu p₂ := hRμ_eq ▸ hRμ_mem.1
    have hRφ2 : 0 < Rphi p₂ := hRφ_eq ▸ hRφ_pos
    have h1 : 0 < Rmu p₂ * (Rphi p₂ * a + 1) :=
      mul_pos hRμ2 (add_pos (mul_pos hRφ2 ha.1) one_pos)
    have h2 : p₁.ν * (1 - Rmu p₂) * a < p₂.ν * (1 - Rmu p₂) * a := by
      have h1m : 0 < 1 - Rmu p₂ := by rw [← hRμ_eq]; exact sub_pos.mpr hRμ_mem.2
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hν h1m) ha.1
    exact mul_lt_mul_of_pos_left (by linarith) h1
  rw [R0Curve_def, R0Curve_def, ← ha_eq]
  exact div_lt_div_of_pos_right hb_lt (by linarith)

/-- Strict leftward/rightward shift of `R0Curve` as relapse rate `φ` varies (for fixed `μ, γ, ν`):
increasing `φ` expands `(0, aMax)` and strictly lowers `R0Curve`, so reducing `φ` shifts the
bifurcation curve strictly rightwards. -/
theorem R0Curve_strictAnti_phi {p₁ p₂ : RelapseParams} (hμ_eq : p₁.μ = p₂.μ)
    (hγ_eq : p₁.γ = p₂.γ) (hν_eq : p₁.ν = p₂.ν) (hμ : 0 < p₁.μ) (hγ : 0 < p₁.γ)
    (hν : 0 ≤ p₁.ν) (hφ₁ : 0 < p₁.φ) (hφ : p₁.φ < p₂.φ) {a : ℝ} (ha : a ∈ Ioo 0 (aMax p₁)) :
    a ∈ Ioo 0 (aMax p₂) ∧ R0Curve p₂ a < R0Curve p₁ a := by
  have hRμ_eq : Rmu p₁ = Rmu p₂ := by rw [Rmu_def, Rmu_def, hμ_eq, hγ_eq]
  have hRφ_pos₁ : 0 < Rphi p₁ := Rphi_pos hφ₁ hμ hγ.le
  have hRφ_lt : Rphi p₁ < Rphi p₂ := by
    rw [Rphi_def, Rphi_def, hμ_eq, hγ_eq]
    exact div_lt_div_of_pos_right hφ (by linarith)
  have hRφ_pos₂ : 0 < Rphi p₂ := lt_trans hRφ_pos₁ hRφ_lt
  have hRμ_mem₁ : Rmu p₁ ∈ Ioo 0 1 := Rmu_mem_Ioo hμ hγ
  have hRμ_mem₂ : Rmu p₂ ∈ Ioo 0 1 := hRμ_eq ▸ hRμ_mem₁
  have ha_lt1 : a < 1 := lt_trans ha.2 (aMax_mem_Ioo hRφ_pos₁ hRμ_mem₁).2
  have hq1_pos : 0 < (qPoly p₁).eval a := by
    rw [qPoly_eval_factor hRφ_pos₁ hRμ_mem₁.1]
    have hmin1 : aMin p₁ < 0 := lt_trans (aMin_mem_Ioo hRφ_pos₁ hRμ_mem₁).2
      (div_neg_of_neg_of_pos (neg_neg_of_pos hRμ_mem₁.1) hRφ_pos₁)
    exact mul_pos (mul_pos hRφ_pos₁ (by linarith [ha.1])) (sub_pos.mpr ha.2)
  have hq2_gt : (qPoly p₁).eval a < (qPoly p₂).eval a := by
    rw [qPoly_eval, qPoly_eval, ← hRμ_eq]
    have hdiff : (Rphi p₂ * a + Rmu p₁ - Rphi p₂ * a ^ 2 - a) -
        (Rphi p₁ * a + Rmu p₁ - Rphi p₁ * a ^ 2 - a) =
        (Rphi p₂ - Rphi p₁) * a * (1 - a) := by ring
    have hpos : 0 < (Rphi p₂ - Rphi p₁) * a * (1 - a) :=
      mul_pos (mul_pos (sub_pos.mpr hRφ_lt) ha.1) (sub_pos.mpr ha_lt1)
    linarith
  have hq2_pos : 0 < (qPoly p₂).eval a := lt_trans hq1_pos hq2_gt
  have ha_lt_max2 : a < aMax p₂ := by
    rw [qPoly_eval_factor hRφ_pos₂ hRμ_mem₂.1] at hq2_pos
    have hmin2 : aMin p₂ < 0 := lt_trans (aMin_mem_Ioo hRφ_pos₂ hRμ_mem₂).2
      (div_neg_of_neg_of_pos (neg_neg_of_pos hRμ_mem₂.1) hRφ_pos₂)
    nlinarith [mul_pos hRφ_pos₂ (show 0 < a - aMin p₂ by linarith [ha.1])]
  set m := Rmu p₁
  set n := p₁.ν * (1 - m)
  set x₁ := Rphi p₁
  set x₂ := Rphi p₂
  have hm : m ∈ Ioo 0 1 := hRμ_mem₁
  have hm_pos : 0 < m := hm.1
  have hx1_pos : 0 < x₁ := hRφ_pos₁
  have hx2_pos : 0 < x₂ := hRφ_pos₂
  have ha_pos : 0 < a := ha.1
  have hn : 0 ≤ n := mul_nonneg hν (sub_nonneg.mpr hm.2.le)
  have hlin1 : 0 < x₁ * a + m := by positivity
  have hlin2 : 0 < x₂ * a + m := by positivity
  have hfac1 : (x₂ * a + 1) / (qPoly p₂).eval a < (x₁ * a + 1) / (qPoly p₁).eval a := by
    rw [div_lt_div_iff₀ hq2_pos hq1_pos]
    have hq_diff : (x₁ * a + 1) * (qPoly p₂).eval a - (x₂ * a + 1) * (qPoly p₁).eval a =
        (x₂ - x₁) * a * (1 - m) := by
      rw [qPoly_eval, qPoly_eval, ← hRμ_eq]; ring
    have hpos : 0 < (x₂ - x₁) * a * (1 - m) :=
      mul_pos (mul_pos (sub_pos.mpr hRφ_lt) ha.1) (sub_pos.mpr hm.2)
    linarith
  have hfac2 : (x₂ * a + m + n * a) / (x₂ * a + m) ≤ (x₁ * a + m + n * a) / (x₁ * a + m) := by
    rw [div_le_div_iff₀ hlin2 hlin1]
    have hdiff : (x₁ * a + m + n * a) * (x₂ * a + m) - (x₂ * a + m + n * a) * (x₁ * a + m) =
        n * a ^ 2 * (x₂ - x₁) := by ring
    have hnn : 0 ≤ n * a ^ 2 * (x₂ - x₁) :=
      mul_nonneg (mul_nonneg hn (sq_nonneg a)) (sub_nonneg.mpr hRφ_lt.le)
    linarith
  have hr1 : R0Curve p₁ a =
      m * ((x₁ * a + 1) / (qPoly p₁).eval a) * ((x₁ * a + m + n * a) / (x₁ * a + m)) := by
    rw [R0Curve_def, bPoly_eval, aPoly_eval]
    dsimp only [m, n, x₁] at hlin1 ⊢
    field_simp [hq1_pos.ne', hlin1.ne']
  have hr2 : R0Curve p₂ a =
      m * ((x₂ * a + 1) / (qPoly p₂).eval a) * ((x₂ * a + m + n * a) / (x₂ * a + m)) := by
    rw [R0Curve_def, bPoly_eval, aPoly_eval, ← hRμ_eq, ← hν_eq]
    dsimp only [m, n, x₂] at hlin2 ⊢
    field_simp [hq2_pos.ne', hlin2.ne']
  refine ⟨⟨ha.1, ha_lt_max2⟩, ?_⟩
  rw [hr1, hr2]
  have hA2 : 0 < m * ((x₂ * a + 1) / (qPoly p₂).eval a) :=
    mul_pos hm_pos (div_pos (by positivity) hq2_pos)
  have hA1 : m * ((x₂ * a + 1) / (qPoly p₂).eval a) < m * ((x₁ * a + 1) / (qPoly p₁).eval a) :=
    mul_lt_mul_of_pos_left hfac1 hm_pos
  have hB2 : 0 < (x₂ * a + m + n * a) / (x₂ * a + m) :=
    div_pos (by linarith [mul_nonneg hn ha.1.le]) hlin2
  nlinarith [mul_lt_mul_of_pos_right hA1 hB2,
    mul_le_mul_of_nonneg_left hfac2
      (by positivity : 0 ≤ m * ((x₁ * a + 1) / (qPoly p₁).eval a))]

/-- Cubic coefficient `x₂` evaluated at `R₀ = 1`. -/
def cubicCoeff2AtOne (p : RelapseParams) : ℝ :=
  Rphi p * (1 - Rphi p + Rmu p * (1 + Rphi p) + p.ν * Rmu p * (1 - Rmu p))

theorem cubicCoeff2AtOne_def (p : RelapseParams) :
    cubicCoeff2AtOne p =
      Rphi p * (1 - Rphi p + Rmu p * (1 + Rphi p) + p.ν * Rmu p * (1 - Rmu p)) := rfl

/-- Cubic coefficient `x₁` evaluated at `R₀ = 1`. -/
def cubicCoeff1AtOne (p : RelapseParams) : ℝ :=
  Rmu p * (p.ν * (1 - Rmu p) + (1 - Rphi p) + Rmu p * Rphi p)

theorem cubicCoeff1AtOne_def (p : RelapseParams) :
    cubicCoeff1AtOne p = Rmu p * (p.ν * (1 - Rmu p) + (1 - Rphi p) + Rmu p * Rphi p) := rfl

/-- Sufficient condition on `(φ, ν)` (`0 ≤ x₂|_{R₀=1} ∧ 0 ≤ x₁|_{R₀=1}` or nonpositive quadratic
discriminant `(x₂|_{R₀=1})² ≤ 4 R_φ² x₁|_{R₀=1}`) guaranteeing zero positive roots for all
`R₀ < 1`. -/
theorem no_pos_equilibria_lt_one_of_cubicCoeff_nonneg {p : RelapseParams} (hμ : 0 < p.μ)
    (hγ : 0 < p.γ) (hφ : 0 < p.φ) (hβ : 0 ≤ p.β) (hκ : 0 ≤ p.κ) (hν : 0 ≤ p.ν)
    (hR0 : R0 p < 1)
    (hsuff : (0 ≤ cubicCoeff2AtOne p ∧ 0 ≤ cubicCoeff1AtOne p) ∨
      cubicCoeff2AtOne p ^ 2 ≤ 4 * Rphi p ^ 2 * cubicCoeff1AtOne p)
    {a : ℝ} (ha : 0 < a) :
    cubicPoly p a ≠ 0 := by
  have hRφ_pos : 0 < Rphi p := Rphi_pos hφ hμ hγ.le
  have hRμ_mem : Rmu p ∈ Ioo 0 1 := Rmu_mem_Ioo hμ hγ
  have hR0_nn : 0 ≤ R0 p := R0_nonneg hβ hκ hμ hγ.le
  rcases le_or_gt (aMax p) a with hge | hlt
  · exact (cubicPoly_pos_of_aMax_le hR0_nn hRφ_pos hRμ_mem hν hge).ne'
  · have ha_neg : (aPoly p).eval a < 0 := aPoly_neg_of_mem_Ioo hRφ_pos hRμ_mem
      ⟨lt_trans (div_neg_of_neg_of_pos (neg_neg_of_pos hRμ_mem.1) hRφ_pos) ha, hlt⟩
    have h1_eq : (aPoly p).eval a + (bPoly p).eval a =
        a * (Rphi p ^ 2 * a ^ 2 + cubicCoeff2AtOne p * a + cubicCoeff1AtOne p) := by
      rw [aPoly_eval, qPoly_eval, bPoly_eval, cubicCoeff2AtOne_def, cubicCoeff1AtOne_def]
      ring
    have hquad_nn : 0 ≤ Rphi p ^ 2 * a ^ 2 + cubicCoeff2AtOne p * a + cubicCoeff1AtOne p := by
      rcases hsuff with ⟨h2, h1⟩ | hdisc
      · positivity
      · have hsq : 4 * Rphi p ^ 2 *
            (Rphi p ^ 2 * a ^ 2 + cubicCoeff2AtOne p * a + cubicCoeff1AtOne p) =
            (2 * Rphi p ^ 2 * a + cubicCoeff2AtOne p) ^ 2 +
              (4 * Rphi p ^ 2 * cubicCoeff1AtOne p - cubicCoeff2AtOne p ^ 2) := by ring
        have hpos4 : 0 < 4 * Rphi p ^ 2 := by positivity
        nlinarith [sq_nonneg (2 * Rphi p ^ 2 * a + cubicCoeff2AtOne p)]
    have hsum_nn : 0 ≤ (aPoly p).eval a + (bPoly p).eval a := by
      rw [h1_eq]; exact mul_nonneg ha.le hquad_nn
    have hlt_cubic : (aPoly p).eval a + (bPoly p).eval a < cubicPoly p a := by
      rw [cubicPoly_eq_R0_mul_aPoly_add_bPoly]
      nlinarith
    linarith

private lemma paperFig3b_ratios (κ : ℝ) :
    Rmu (paperFig3bParams κ) = 1 / 19 ∧ Rphi (paperFig3bParams κ) = 80 / 57 ∧
      R0 (paperFig3bParams κ) = 60 / 19 * κ ∧ (paperFig3bParams κ).ν = 4 / 5 := by
  simp only [Rmu_def, Rphi_def, R0_def, paperFig3bParams_def]
  exact ⟨by norm_num, by norm_num, by ring, trivial⟩

/-- Instantiation of `no_pos_equilibria_lt_one_of_cubicCoeff_nonneg` on `paperFig3bParams κ`
(`φ = 0.004`, `ν = 0.8`) and on `{ paperFig3bParams κ with ν := 1 }` (`ν = 1`): in both cases
`R_φ = 80 / 57 > 1`, yet `0 ≤ κ < 19 / 60` (`R₀ < 1`) admits zero positive equilibria. -/
theorem paperFig3b_no_pos_equilibria_lt_one {κ : ℝ} (hκ₀ : 0 ≤ κ) (hκ₁ : κ < 19 / 60) :
    let p₁ := paperFig3bParams κ
    let p₂ := { paperFig3bParams κ with ν := 1 }
    1 < Rphi p₁ ∧ R0 p₁ < 1 ∧ (∀ a, 0 < a → cubicPoly p₁ a ≠ 0) ∧
    1 < Rphi p₂ ∧ R0 p₂ < 1 ∧ (∀ a, 0 < a → cubicPoly p₂ a ≠ 0) := by
  dsimp only
  set p₁ := paperFig3bParams κ
  set p₂ := { paperFig3bParams κ with ν := 1 }
  obtain ⟨hRμ₁, hRφ₁, hR0₁, hν₁⟩ := paperFig3b_ratios κ
  have hRμ₂ : Rmu p₂ = 1 / 19 := by
    rw [Rmu_def]; simpa only [p₂, paperFig3bParams_def] using by norm_num
  have hRφ₂ : Rphi p₂ = 80 / 57 := by
    rw [Rphi_def]; simpa only [p₂, paperFig3bParams_def] using by norm_num
  have hR0₂ : R0 p₂ = 60 / 19 * κ := by
    rw [R0_def]; simp only [p₂, paperFig3bParams_def]; ring
  have hdisc₁ : cubicCoeff2AtOne p₁ ^ 2 ≤ 4 * Rphi p₁ ^ 2 * cubicCoeff1AtOne p₁ := by
    rw [cubicCoeff2AtOne_def, cubicCoeff1AtOne_def, hRμ₁, hRφ₁, hν₁]; norm_num
  have hdisc₂ : cubicCoeff2AtOne p₂ ^ 2 ≤ 4 * Rphi p₂ ^ 2 * cubicCoeff1AtOne p₂ := by
    rw [cubicCoeff2AtOne_def, cubicCoeff1AtOne_def, hRμ₂, hRφ₂]
    dsimp [p₂]
    norm_num
  have hp1_pos : 0 < p₁.μ ∧ 0 < p₁.γ ∧ 0 < p₁.φ ∧ 0 ≤ p₁.β := by
    simp only [p₁, paperFig3bParams_def]; norm_num
  have hp2_pos : 0 < p₂.μ ∧ 0 < p₂.γ ∧ 0 < p₂.φ ∧ 0 ≤ p₂.β := by
    simp only [p₂, paperFig3bParams_def]; norm_num
  refine ⟨by rw [hRφ₁]; norm_num, by rw [hR0₁]; linarith, fun a ha ↦ ?_,
    by rw [hRφ₂]; norm_num, by rw [hR0₂]; linarith, fun a ha ↦ ?_⟩
  · exact no_pos_equilibria_lt_one_of_cubicCoeff_nonneg hp1_pos.1 hp1_pos.2.1 hp1_pos.2.2.1
      hp1_pos.2.2.2 hκ₀ (by rw [hν₁]; norm_num) (by rw [hR0₁]; linarith) (Or.inr hdisc₁) ha
  · exact no_pos_equilibria_lt_one_of_cubicCoeff_nonneg hp2_pos.1 hp2_pos.2.1 hp2_pos.2.2.1
      hp2_pos.2.2.2 hκ₀ (by dsimp [p₂]; norm_num) (by rw [hR0₂]; linarith) (Or.inr hdisc₂) ha

private lemma paperFig2_params_pos {κ : ℝ} (hκ : 0 ≤ κ) :
    0 < (paperFig2Params κ).μ ∧ 0 < (paperFig2Params κ).γ ∧
      0 < (paperFig2Params κ).φ ∧ 0 ≤ (paperFig2Params κ).β ∧ 0 ≤ (paperFig2Params κ).κ ∧
      0 < (paperFig2Params κ).ν := by
  simp only [paperFig2Params_def]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hκ,
    by norm_num⟩

private lemma paperFig2_R0 (κ : ℝ) : R0 (paperFig2Params κ) = 60 / 19 * κ := by
  rw [R0_def, paperFig2Params_def]; ring

/-- Region 1 benchmark witness (`paperFig2Params (1 / 5)`, `R₀ = 12 / 19 < R_c`): zero positive
roots and zero positive endemic equilibria. -/
theorem paperFig2_region1_witness :
    let p := paperFig2Params (1 / 5)
    R0 p = 12 / 19 ∧ (∀ a, 0 < a → cubicPoly p a ≠ 0) ∧
      (¬ ∃ x ∈ ODE.nonnegOrthant (Fin 3), 0 < x 1 ∧ rescaledRHS p x = 0) := by
  dsimp only
  set p := paperFig2Params (1 / 5)
  obtain ⟨hμ, hγ, hφ, hβ, hκ, hν⟩ := paperFig2_params_pos (by norm_num : (0 : ℝ) ≤ 1 / 5)
  have hR0 : R0 p = 12 / 19 := by rw [paperFig2_R0]; norm_num
  obtain ⟨a₁, _, a₂, _, hfb, hRc_gt, _, _, _, _⟩ := paperFig2_thresholds (1 / 5)
  have hRφ_pos : 0 < Rphi p := Rphi_pos hφ hμ hγ.le
  have hRμ_mem : Rmu p ∈ Ioo 0 1 := Rmu_mem_Ioo hμ hγ
  have hno : ∀ a, 0 < a → cubicPoly p a ≠ 0 := fun a ha haroot ↦ by
    have hR0_nn : 0 ≤ R0 p := by rw [hR0]; norm_num
    obtain ⟨ha_mem, ha_eq⟩ :=
      mem_Ioo_aMax_and_R0Curve_eq_of_pos_root hR0_nn hRφ_pos hRμ_mem hν.le ha haroot
    have hmono1 := strictMonoOn_R0Curve_Icc_zero hRφ_pos hRμ_mem hν hfb
    have hanti2 := strictAntiOn_R0Curve_Icc hRφ_pos hRμ_mem hν hfb
    have hmono3 := strictMonoOn_R0Curve_Ico hRφ_pos hRμ_mem hν hfb
    rcases le_or_gt a a₁ with ha1 | ha1
    · have h1 := hmono1 ⟨le_rfl, hfb.1.le⟩ ⟨ha.le, ha1⟩ ha
      rw [R0Curve_zero hRμ_mem.1.ne'] at h1
      linarith [hR0]
    · rcases lt_or_ge a a₂ with ha2 | ha2
      · have h2 := hanti2 ⟨ha1.le, ha2.le⟩ ⟨hfb.2.1.le, le_rfl⟩ ha2
        linarith [hR0, hRc_gt]
      · have h3 := hmono3.monotoneOn ⟨le_rfl, hfb.2.2.1⟩ ⟨ha2, ha_mem.2⟩ ha2
        linarith [hR0, hRc_gt]
  refine ⟨hR0, hno, ?_⟩
  rintro ⟨x, _, hx1, hrhs⟩
  have hroot := ((endemic_nu_pos_iff hμ hγ.le hφ.le hβ hκ hν.le hx1).mp hrhs).2
  exact hno (x 1) hx1 hroot

/-- Region 2 benchmark witness (`paperFig2Params (3111 / 10000)`, `R_c < R₀ = 9333 / 9500 < 1`):
exactly two distinct positive roots. -/
theorem paperFig2_region2_witness :
    let p := paperFig2Params (3111 / 10000)
    R0 p = 9333 / 9500 ∧ R0 p < 1 ∧
      ∃ r₁ r₂, 0 < r₁ ∧ r₁ < r₂ ∧ ∀ a, 0 < a ∧ cubicPoly p a = 0 ↔ a = r₁ ∨ a = r₂ := by
  dsimp only
  set p := paperFig2Params (3111 / 10000)
  obtain ⟨hμ, hγ, hφ, hβ, hκ, hν⟩ := paperFig2_params_pos (by norm_num : (0 : ℝ) ≤ 3111 / 10000)
  have hR0 : R0 p = 9333 / 9500 := by rw [paperFig2_R0]; norm_num
  obtain ⟨_, _, _, _, hfb, _, hRc_lt, _, _, _⟩ := paperFig2_thresholds (3111 / 10000)
  exact ⟨hR0, by rw [hR0]; norm_num, two_pos_roots_of_Rc_lt_R0_lt_one hμ hγ hφ hβ hκ hν hfb
    (by rw [hR0]; exact hRc_lt) (by rw [hR0]; norm_num)⟩

/-- Boundary `R₀ = 1` benchmark witness (`paperFig2Params (19 / 60)`): `R₀ = 1` and `cubicPoly`
still admits exactly two distinct positive roots (counterexample to strict `R₀ < 1` necessity). -/
theorem paperFig2_boundary_R0_one_witness :
    let p := paperFig2Params (19 / 60)
    R0 p = 1 ∧ 1 < Rphi p ∧
      ∃ r₁ r₂, 0 < r₁ ∧ r₁ < r₂ ∧ ∀ a, 0 < a ∧ cubicPoly p a = 0 ↔ a = r₁ ∨ a = r₂ := by
  dsimp only
  set p := paperFig2Params (19 / 60)
  obtain ⟨hμ, hγ, hφ, hβ, hκ, hν⟩ := paperFig2_params_pos (by norm_num : (0 : ℝ) ≤ 19 / 60)
  have hR0 : R0 p = 1 := by rw [paperFig2_R0]; norm_num
  have hRφ : 1 < Rphi p := by rw [Rphi_def]; dsimp only [p]; rw [paperFig2Params_def]; norm_num
  obtain ⟨_, _, _, _, hfb, _, _, hRc_lt_1, h1_lt_star, _⟩ := paperFig2_thresholds (19 / 60)
  refine ⟨hR0, hRφ, (two_pos_roots_iff_thresholds hμ hγ hφ hβ hκ hν hfb).mpr ?_⟩
  exact ⟨hRφ, Or.inr (Or.inl ⟨hR0, hRc_lt_1, lt_trans (by norm_num) h1_lt_star⟩)⟩

/-- Region 3 benchmark witness (`paperFig2Params (321 / 1000)`, `1 < R₀ = 963 / 950 < R₀^*`):
exactly three distinct positive roots. -/
theorem paperFig2_region3_witness :
    let p := paperFig2Params (321 / 1000)
    R0 p = 963 / 950 ∧ 1 < R0 p ∧
      ∃ r₁ r₂ r₃, 0 < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃ ∧
        ∀ a, 0 < a ∧ cubicPoly p a = 0 ↔ a = r₁ ∨ a = r₂ ∨ a = r₃ := by
  dsimp only
  set p := paperFig2Params (321 / 1000)
  obtain ⟨hμ, hγ, hφ, hβ, hκ, hν⟩ := paperFig2_params_pos (by norm_num : (0 : ℝ) ≤ 321 / 1000)
  have hR0 : R0 p = 963 / 950 := by rw [paperFig2_R0]; norm_num
  obtain ⟨_, _, _, _, hfb, _, _, hRc_lt_1, h963_lt, _⟩ := paperFig2_thresholds (321 / 1000)
  exact ⟨hR0, by rw [hR0]; norm_num, three_pos_roots_of_thresholds hμ hγ hφ hβ hκ hν hfb
    (by rw [hR0]; norm_num) (lt_trans hRc_lt_1 (by rw [hR0]; norm_num))
    (by rw [hR0]; exact h963_lt)⟩

/-- Region 4 benchmark witness (`paperFig2Params (1 / 3)`, `1 < R₀^* < R₀ = 20 / 19`): unique
positive root and unique positive endemic equilibrium. -/
theorem paperFig2_region4_witness :
    let p := paperFig2Params (1 / 3)
    R0 p = 20 / 19 ∧ (∃! a, 0 < a ∧ cubicPoly p a = 0) ∧
      (∃! x : EuclideanSpace ℝ (Fin 3), x ∈ ODE.nonnegOrthant (Fin 3) ∧ 0 < x 1 ∧
        rescaledRHS p x = 0) := by
  dsimp only
  set p := paperFig2Params (1 / 3)
  obtain ⟨hμ, hγ, hφ, hβ, hκ, hν⟩ := paperFig2_params_pos (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hR0 : R0 p = 20 / 19 := by rw [paperFig2_R0]; norm_num
  obtain ⟨_, _, _, _, hfb, _, _, _, _, hStar_lt⟩ := paperFig2_thresholds (1 / 3)
  exact ⟨hR0,
    (unique_pos_root_of_thresholds_lt hμ hγ hφ hβ hκ hν hfb (by rw [hR0]; exact hStar_lt)).2,
    unique_pos_equilibrium_of_thresholds_lt hμ hγ hφ hβ hκ hν hfb (by rw [hR0]; exact hStar_lt)⟩

end Papers.arxiv_2210_15481

end
