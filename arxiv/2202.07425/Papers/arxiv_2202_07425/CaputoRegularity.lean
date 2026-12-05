module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George A. Anastassiou, "Algebraic function based Banach space valued ordinary and fractional
neural network approximations", arXiv:2202.07425 (v1), https://arxiv.org/abs/2202.07425.
Original paper copyright (c) 2022 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2202_07425.FractionalPrelims

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Regularity, Bounds, and Two-Point Taylor Remainder for Caputo–Bochner Derivatives

Formalizes Propositions 22–25 (–), Corollary 26,
Remark 29 (, eqs. –), and Theorem 13 (,
eq. ) of George A. Anastassiou, *"Algebraic function based Banach space valued ordinary
and fractional neural network approximations"* (`arXiv:2202.07425v1`):

- single-variable continuity in the evaluation point for all $\alpha > 0$, continuity in the
  anchor point for $W^{m,\infty}$ functions, and joint continuity on $[a, b]^2$ for $\alpha
  \notin \mathbb{N}$ with counterexamples at $\alpha = 1$;
- $W^{m,\infty}$ pointwise, modulus, and supremum bounds on left and right Caputo derivatives
  (, eqs. –);
- two-point $C^N$ Banach-space Taylor formula with subtracted-derivative Bochner integral remainder
  (, eq. ).

## Main declarations

- `Papers.arxiv_2202_07425.continuousOn_caputoLeft_prod`,
  `Papers.arxiv_2202_07425.continuousOn_caputoRight_prod`,
  `Papers.arxiv_2202_07425.caputoLeft_prod_nat_counterexample`,
  `Papers.arxiv_2202_07425.caputoRight_prod_nat_counterexample`,
  `Papers.arxiv_2202_07425.continuousOn_caputoLeftWithin`,
  `Papers.arxiv_2202_07425.continuousOn_caputoRightWithin`,
  `Papers.arxiv_2202_07425.continuousOn_caputoLeft_left`,
  `Papers.arxiv_2202_07425.continuousOn_caputoRight_right`,
  `Papers.arxiv_2202_07425.continuousOn_caputoLeft_anchor`,
  `Papers.arxiv_2202_07425.continuousOn_caputoRight_anchor`
- `Papers.arxiv_2202_07425.norm_caputoLeft_le`, `Papers.arxiv_2202_07425.norm_caputoRight_le`,
  `Papers.arxiv_2202_07425.modulusOn_caputoLeft_le`,
  `Papers.arxiv_2202_07425.modulusOn_caputoRight_le`,
  `Papers.arxiv_2202_07425.sSup_modulusOn_caputoLeft_le`,
  `Papers.arxiv_2202_07425.sSup_modulusOn_caputoRight_le`
- `Papers.arxiv_2202_07425.taylor_within_eq_sum_add_integral_sub`

## Source correspondence

- Propositions 22 & 23: `continuousOn_caputoLeftWithin`,
  `continuousOn_caputoRightWithin` (plus half-line / interior / non-integer variants
  `continuousOn_caputoLeft_Ico`, `continuousOn_caputoRight_Ioc`, `continuousOn_caputoLeft_left`,
  `continuousOn_caputoRight_right`, `continuousOn_caputoLeft_left_of_not_nat`,
  `continuousOn_caputoRight_right_of_not_nat`)
- Propositions 24 & 25 (, , eqs. –):
  `continuousOn_caputoLeft_anchor`, `continuousOn_caputoRight_anchor`
- Corollary 26: `continuousOn_caputoLeft_prod`, `continuousOn_caputoRight_prod`,
  `caputoLeft_prod_nat_counterexample`, `caputoRight_prod_nat_counterexample`
- Remark 29 (, eqs. –): `norm_caputoLeft_le`,
  `norm_caputoRight_le`, `modulusOn_caputoLeft_le`, `modulusOn_caputoRight_le`,
  `sSup_modulusOn_caputoLeft_le`, `sSup_modulusOn_caputoRight_le`
- Theorem 13 (, eq. ): `taylor_within_eq_sum_add_integral_sub`

## Formalization Notes

- Corollary 26: states joint continuity of
  $(x, x_0) \mapsto (D_{\ast x_0}^\alpha f)(x)$ and $(x, x_0) \mapsto (D_{x_0-}^\alpha f)(x)$ on
  $[a, b]^2$ for $\alpha > 0$ and $f \in C^{\lceil \alpha \rceil}([a, b], E)$ without excluding
  $\alpha \in \mathbb{N}$. Under Convention , for $\alpha = 1$ and $f(t) = t$ on
  $[0, 1]^2$, $(D_{\ast x_0}^1 f)(x)$
  equals $1$ for $x \ge x_0$ and $0$ for $x < x_0$, jumping across the diagonal $x = x_0$
  (`caputoLeft_prod_nat_counterexample`, `caputoRight_prod_nat_counterexample`). Requiring
  $\alpha \ne \lceil \alpha \rceil$ restores joint continuity (`continuousOn_caputoLeft_prod`,
  `continuousOn_caputoRight_prod`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff Pointwise

namespace Papers.arxiv_2202_07425

/-! ### Continuity and Bounds of Fractional Derivatives -/

section CaputoRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private lemma exists_continuous_ext_Icc {a b : ℝ} {g : ℝ → E} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) :
    ∃ gext : ℝ → E, Continuous gext ∧ EqOn gext g (Icc a b) ∧ ∃ M ≥ 0, ∀ t, ‖gext t‖ ≤ M := by
  let clamp : ℝ → ℝ := fun t ↦ max a (min b t)
  have hmem : ∀ t, clamp t ∈ Icc a b := fun t ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hcont : Continuous fun t ↦ g (clamp t) :=
    hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmem
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine ⟨fun t ↦ g (clamp t), hcont, fun t ht ↦ ?_, M,
    (norm_nonneg (g a)).trans (hM a ⟨le_rfl, hab⟩), fun t ↦ hM (clamp t) (hmem t)⟩
  simp [clamp, min_eq_right ht.2, max_eq_right ht.1]

private lemma iteratedDerivWithin_Icc_eq_iteratedDeriv {N : ℕ} {a b t : ℝ} {f : ℝ → E}
    (ht : t ∈ Ioo a b) :
    iteratedDerivWithin N f (Icc a b) t = iteratedDeriv N f t := by
  have hset : Icc a b =ᶠ[𝓝 t] univ := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact ⟨fun _ ↦ trivial, fun _ ↦ Ioo_subset_Icc_self hu⟩
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedFDerivWithin_congr_set hset,
    ← iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_univ]

/-- Joint continuity of $(x, x_0) \mapsto (D_{\ast x_0}^\alpha f)(x)$ on $[a, b]^2$ for
$\alpha \notin \mathbb{N}$ and $f \in C^{\lceil \alpha \rceil}([a, b], E)$. -/
theorem continuousOn_caputoLeft_prod {α a b : ℝ} {f : ℝ → E}
    (hα_not_nat : α ≠ (Nat.ceil α : ℝ))
    (hf : ContDiffOn ℝ (Nat.ceil α) f (Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ caputoLeft α p.2 f p.1) (Icc a b ×ˢ Icc a b) := by
  rcases lt_or_ge b a with hba | hab
  · have hemp : Icc a b ×ˢ Icc a b = ∅ := by
      ext p; simp only [mem_prod, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      intro hp1 _; linarith [hp1.1, hp1.2]
    rw [hemp]
    exact continuousOn_empty _
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have hsing : Icc a a ×ˢ Icc a a = {(a, a)} := by
      ext p; simp [le_antisymm_iff]
    rw [hsing]
    exact continuousOn_singleton _ _
  set m : ℕ := Nat.ceil α
  set γ : ℝ := (m : ℝ) - α
  have hγ_pos : 0 < γ := sub_pos.mpr (lt_of_le_of_ne (Nat.le_ceil α) hα_not_nat)
  let g : ℝ → E := iteratedDerivWithin m f (Icc a b)
  have hg_cont : ContinuousOn g (Icc a b) :=
    hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab_lt)
  obtain ⟨gext, hgext_cont, hgext_eq, M, hM_nn, hgext_le⟩ :=
    exists_continuous_ext_Icc hab hg_cont
  let μ : Measure ℝ := volume.restrict (Ioo 0 (b - a))
  let K : (ℝ × ℝ) → ℝ → E := fun p u ↦
    (Ioo 0 (p.1 - p.2)).indicator (fun u ↦ (u ^ (γ - 1) / Real.Gamma γ) • gext (p.1 - u)) u
  have hG : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ_pos
  have hdom : Integrable (fun u : ℝ ↦ (M / Real.Gamma γ) * u ^ (γ - 1)) μ := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (γ - 1)) volume 0 (b - a) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le
      (sub_pos.mpr hab_lt).le).mp h0).const_mul _
  have hcont : Continuous (fun p : ℝ × ℝ ↦ ∫ u, K p u ∂μ) := by
    rw [continuous_iff_continuousAt]
    intro p₀
    refine continuousAt_of_dominated ?_ ?_ hdom ?_
    · exact Eventually.of_forall fun p ↦ AEStronglyMeasurable.indicator
        ((((measurable_id.pow_const (γ - 1)).div_const _).aestronglyMeasurable).smul
          (hgext_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        measurableSet_Ioo
    · refine Eventually.of_forall fun p ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      by_cases hup : u ∈ Ioo 0 (p.1 - p.2)
      · simp only [K, indicator_of_mem hup, norm_smul, Real.norm_eq_abs, abs_div,
          abs_of_pos (Real.rpow_pos_of_pos hu.1 _), abs_of_pos hG]
        calc u ^ (γ - 1) / Real.Gamma γ * ‖gext (p.1 - u)‖
            ≤ u ^ (γ - 1) / Real.Gamma γ * M :=
              mul_le_mul_of_nonneg_left (hgext_le _) (div_nonneg (Real.rpow_nonneg hu.1.le _) hG.le)
          _ = M / Real.Gamma γ * u ^ (γ - 1) := by ring
      · simp only [K, indicator_of_notMem hup, norm_zero]
        exact mul_nonneg (div_nonneg hM_nn hG.le) (Real.rpow_nonneg hu.1.le _)
    · have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ p₀.1 - p₀.2 := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hne] with u hu hne'
      rcases lt_or_gt_of_ne hne' with hlt_u | hgt_u
      · have hcont_pt : ContinuousAt
            (fun p : ℝ × ℝ ↦ (u ^ (γ - 1) / Real.Gamma γ) • gext (p.1 - u)) p₀ :=
          continuousAt_const.smul (hgext_cont.continuousAt.comp
            (continuousAt_fst.sub continuousAt_const))
        refine hcont_pt.congr ?_
        have hopen : IsOpen {p : ℝ × ℝ | u < p.1 - p.2} :=
          isOpen_lt continuous_const (continuous_fst.sub continuous_snd)
        filter_upwards [hopen.mem_nhds hlt_u] with p hp
        dsimp only [K]
        rw [indicator_of_mem (s := Ioo 0 (p.1 - p.2)) ⟨hu.1, hp⟩]
      · refine (continuousAt_const (y := (0 : E))).congr ?_
        have hopen : IsOpen {p : ℝ × ℝ | p.1 - p.2 < u} :=
          isOpen_lt (continuous_fst.sub continuous_snd) continuous_const
        filter_upwards [hopen.mem_nhds hgt_u] with p hp
        dsimp only [K]
        rw [indicator_of_notMem (s := Ioo 0 (p.1 - p.2))
          fun h ↦ by linarith [h.2, mem_ofPred.mp hp]]
  refine hcont.continuousOn.congr fun p hp ↦ ?_
  rcases p with ⟨x, x₀⟩
  rcases hp with ⟨hx, hx₀⟩
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · rw [caputoLeft_of_lt hlt]
    have hemp : Ioo (0 : ℝ) (x - x₀) = ∅ := Ioo_eq_empty_of_le (by linarith)
    simp [K, hemp]
  · rw [caputoLeft_self hα_not_nat]
    simp [K]
  · have hsub : Ioo (0 : ℝ) (x - x₀) ⊆ Ioo 0 (b - a) :=
      Ioo_subset_Ioo_right (by linarith [hx.2, hx₀.1])
    dsimp only [K]
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u ↦ (u ^ (γ - 1) / Real.Gamma γ) • gext (x - u)) x (a := x₀) (b := x)
    simp only [sub_self] at hcomp
    rw [caputoLeft_of_not_nat hgt.le hα_not_nat, MeasureTheory.caputoDerivOrder_def,
      riemannLiouvilleIntegral_def]
    have h1 : (∫ t in Ioo x₀ x, ((x - t) ^ (γ - 1) / Real.Gamma γ) • iteratedDeriv m f t) =
        ∫ t in Ioo x₀ x, ((x - t) ^ (γ - 1) / Real.Gamma γ) • gext (x - (x - t)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have ht_ab : t ∈ Ioo a b := ⟨hx₀.1.trans_lt ht.1, ht.2.trans_le hx.2⟩
      rw [sub_sub_cancel, hgext_eq (Ioo_subset_Icc_self ht_ab)]
      dsimp only [g]
      rw [iteratedDerivWithin_Icc_eq_iteratedDeriv ht_ab]
    rw [h1]
    symm
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (sub_pos.mpr hgt).le,
      ← intervalIntegral.integral_of_le hgt.le, ← hcomp]

/-- Joint continuity of $(x, x_0) \mapsto (D_{x_0-}^\alpha f)(x)$ on $[a, b]^2$ for
$\alpha \notin \mathbb{N}$ and $f \in C^{\lceil \alpha \rceil}([a, b], E)$. -/
theorem continuousOn_caputoRight_prod {α a b : ℝ} {f : ℝ → E}
    (hα_not_nat : α ≠ (Nat.ceil α : ℝ))
    (hf : ContDiffOn ℝ (Nat.ceil α) f (Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ caputoRight α p.2 f p.1) (Icc a b ×ˢ Icc a b) := by
  let g : ℝ → E := fun s ↦ f (a + b - s)
  have hg : ContDiffOn ℝ (Nat.ceil α) g (Icc a b) :=
    hf.comp (contDiff_const.sub contDiff_id).contDiffOn fun s hs ↦
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hcont := continuousOn_caputoLeft_prod hα_not_nat hg
  have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (a + b - p.1, a + b - p.2))
      (Icc a b ×ˢ Icc a b) :=
    ((continuous_const.sub continuous_fst).prodMk
      (continuous_const.sub continuous_snd)).continuousOn
  have hcomp : ContinuousOn (fun p : ℝ × ℝ ↦ caputoLeft α (a + b - p.2) g (a + b - p.1))
      (Icc a b ×ˢ Icc a b) :=
    hcont.comp hmap fun _ hp ↦ ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩,
      ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩
  refine hcomp.congr fun p hp ↦ ?_
  rcases p with ⟨x, x₀⟩
  rcases hp with ⟨_, _⟩
  dsimp only
  rcases lt_trichotomy x₀ x with hlt | rfl | hgt
  · rw [caputoRight_of_gt hlt, caputoLeft_of_lt (by linarith)]
  · rw [caputoRight_self hα_not_nat, caputoLeft_self hα_not_nat]
  · rw [caputoRight_of_not_nat hgt.le hα_not_nat,
      caputoLeft_of_not_nat (by linarith) hα_not_nat]
    simpa [g, show (a + b - x₀) + x₀ = a + b by ring] using
      MeasureTheory.caputoDerivRightOrder_eq_left_comp_sub (Nat.ceil α) α (a + b - x₀) x₀ f x

/-- Counterexample showing that joint continuity of $(x, x_0) \mapsto (D_{\ast x_0}^\alpha f)(x)$
on $[a, b]^2$ fails at integer order $\alpha = 1$: for $f(t) = t$ on $[0, 1]^2$,
$(D_{\ast x_0}^1 f)(x)$ equals $1$ for $x \ge x_0$ and $0$ for $x < x_0$. -/
theorem caputoLeft_prod_nat_counterexample :
    ContDiff ℝ 1 (fun t : ℝ ↦ t) ∧
      ¬ ContinuousOn (fun p : ℝ × ℝ ↦ caputoLeft 1 p.2 (fun t : ℝ ↦ t) p.1)
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  refine ⟨contDiff_id, fun hcont ↦ ?_⟩
  have hp₀ : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    simp; norm_num
  have hval_diag : caputoLeft 1 (1 / 2) (fun t : ℝ ↦ t) (1 / 2) = 1 := by
    have hcap := caputoLeft_nat 1 (x₀ := (1 / 2 : ℝ)) (x := (1 / 2 : ℝ)) le_rfl
      (f := fun t : ℝ ↦ t) contDiff_id.contDiffAt
    norm_num [iteratedDeriv_one] at hcap
    exact hcap
  rw [Metric.continuousOn_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont (1 / 2, 1 / 2) hp₀ (1 / 2) (by norm_num)
  let r : ℝ := min (δ / 2) (1 / 4)
  have hr_pos : 0 < r := lt_min (half_pos hδ) (by norm_num)
  have hr_le1 : r ≤ 1 / 4 := min_le_right _ _
  have hr_lt : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hp : ((1 / 2 - r : ℝ), (1 / 2 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    simp only [mem_prod, mem_Icc]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩
  have hdist : dist ((1 / 2 - r : ℝ), (1 / 2 : ℝ)) ((1 / 2 : ℝ), (1 / 2 : ℝ)) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp [abs_of_pos hr_pos, hr_lt, hδ]
  have hlt := hball _ hp hdist
  have hval_off : caputoLeft 1 (1 / 2) (fun t : ℝ ↦ t) (1 / 2 - r) = 0 :=
    caputoLeft_of_lt (by linarith) _
  rw [hval_off, hval_diag, Real.dist_eq] at hlt
  norm_num at hlt

/-- Counterexample showing that joint continuity of $(x, x_0) \mapsto (D_{x_0-}^\alpha f)(x)$
on $[a, b]^2$ fails at integer order $\alpha = 1$: for $f(t) = t$ on $[0, 1]^2$,
$(D_{x_0-}^1 f)(x)$ equals $-1$ for $x \le x_0$ and $0$ for $x > x_0$. -/
theorem caputoRight_prod_nat_counterexample :
    ContDiff ℝ 1 (fun t : ℝ ↦ t) ∧
      ¬ ContinuousOn (fun p : ℝ × ℝ ↦ caputoRight 1 p.2 (fun t : ℝ ↦ t) p.1)
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  refine ⟨contDiff_id, fun hcont ↦ ?_⟩
  have hp₀ : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    simp; norm_num
  have hval_diag : caputoRight 1 (1 / 2) (fun t : ℝ ↦ t) (1 / 2) = -1 := by
    have hcap := caputoRight_nat 1 (x₀ := (1 / 2 : ℝ)) (x := (1 / 2 : ℝ)) le_rfl
      (f := fun t : ℝ ↦ t) contDiff_id.contDiffAt
    norm_num [iteratedDeriv_one] at hcap
    exact hcap
  rw [Metric.continuousOn_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont (1 / 2, 1 / 2) hp₀ (1 / 2) (by norm_num)
  let r : ℝ := min (δ / 2) (1 / 4)
  have hr_pos : 0 < r := lt_min (half_pos hδ) (by norm_num)
  have hr_le1 : r ≤ 1 / 4 := min_le_right _ _
  have hr_lt : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hp : ((1 / 2 + r : ℝ), (1 / 2 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    simp only [mem_prod, mem_Icc]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩
  have hdist : dist ((1 / 2 + r : ℝ), (1 / 2 : ℝ)) ((1 / 2 : ℝ), (1 / 2 : ℝ)) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp [abs_of_pos hr_pos, hr_lt, hδ]
  have hlt := hball _ hp hdist
  have hval_off : caputoRight 1 (1 / 2) (fun t : ℝ ↦ t) (1 / 2 + r) = 0 :=
    caputoRight_of_gt (by linarith) _
  rw [hval_off, hval_diag, Real.dist_eq] at hlt
  norm_num at hlt

/-- Continuity of $x \mapsto (D_{\ast a}^\alpha f)(x)$ on $[a, b]$ for $\alpha > 0$ and
$f \in C^{\lceil \alpha \rceil}([a, \infty), E)$. -/
theorem continuousOn_caputoLeft_left {α a b : ℝ} {f : ℝ → E}
    (hf : ContDiffOn ℝ (Nat.ceil α) f (Ici a)) (hab : a ≤ b) :
    ContinuousOn (caputoLeft α a f) (Icc a b) := by
  by_cases hα_nat : α = (Nat.ceil α : ℝ)
  · have hcont : ContinuousOn (iteratedDerivWithin (Nat.ceil α) f (Ici a)) (Icc a b) :=
      (hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Ici a)).mono Icc_subset_Ici_self
    refine hcont.congr fun x hx ↦ ?_
    rw [caputoLeft_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt.mpr hx.1 h)),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hα_nat)]
  · exact (continuousOn_caputoLeft_prod hα_nat (hf.mono Icc_subset_Ici_self)).comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨hx, ⟨le_rfl, hab⟩⟩

/-- Continuity of $x \mapsto (D_{\ast a}^\alpha f)(x)$ on $[a, b]$ for $\alpha \notin \mathbb{N}$
and $f \in C^{\lceil \alpha \rceil}([a, b], E)$. -/
theorem continuousOn_caputoLeft_left_of_not_nat {α a b : ℝ} {f : ℝ → E}
    (hα_not_nat : α ≠ (Nat.ceil α : ℝ))
    (hf : ContDiffOn ℝ (Nat.ceil α) f (Icc a b)) (hab : a ≤ b) :
    ContinuousOn (caputoLeft α a f) (Icc a b) :=
  (continuousOn_caputoLeft_prod hα_not_nat hf).comp
    (continuous_id.prodMk continuous_const).continuousOn
    fun _ hx ↦ ⟨hx, ⟨le_rfl, hab⟩⟩

/-- Continuity of $x \mapsto (D_{b-}^\alpha f)(x)$ on $[a, b]$ for $\alpha > 0$ and
$f \in C^{\lceil \alpha \rceil}((-\infty, b], E)$. -/
theorem continuousOn_caputoRight_right {α a b : ℝ} {f : ℝ → E}
    (hf : ContDiffOn ℝ (Nat.ceil α) f (Iic b)) (hab : a ≤ b) :
    ContinuousOn (caputoRight α b f) (Icc a b) := by
  let g : ℝ → E := fun s ↦ f (2 * b - s)
  have hg : ContDiffOn ℝ (Nat.ceil α) g (Ici b) :=
    hf.comp (contDiff_const.sub contDiff_id).contDiffOn fun s hs ↦ by
      simp only [mem_Ici] at hs
      simp only [mem_Iic]
      linarith
  have hcont := continuousOn_caputoLeft_left (a := b) (b := 2 * b - a) hg (by linarith)
  have hmap : ContinuousOn (fun x : ℝ ↦ 2 * b - x) (Icc a b) :=
    (continuous_const.sub continuous_id).continuousOn
  refine (hcont.comp hmap fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩).congr fun x _ ↦ ?_
  rw [caputoRight_def]
  rfl

/-- Continuity of $x \mapsto (D_{b-}^\alpha f)(x)$ on $[a, b]$ for $\alpha \notin \mathbb{N}$
and $f \in C^{\lceil \alpha \rceil}([a, b], E)$. -/
theorem continuousOn_caputoRight_right_of_not_nat {α a b : ℝ} {f : ℝ → E}
    (hα_not_nat : α ≠ (Nat.ceil α : ℝ))
    (hf : ContDiffOn ℝ (Nat.ceil α) f (Icc a b)) (hab : a ≤ b) :
    ContinuousOn (caputoRight α b f) (Icc a b) :=
  (continuousOn_caputoRight_prod hα_not_nat hf).comp
    (continuous_id.prodMk continuous_const).continuousOn
    fun _ hx ↦ ⟨hx, ⟨hab, le_rfl⟩⟩

/-- Continuity of the interval-intrinsic left Caputo derivative
$x \mapsto (D_{\ast a}^\alpha f)(x)$ on $[a, b]$ for all $\alpha \in \mathbb{R}$ (including
integer orders) and $f \in C^{\lceil \alpha \rceil}([a, b], E)$ (Proposition ). -/
theorem continuousOn_caputoLeftWithin {α a b : ℝ} {f : ℝ → E}
    (hf : ContDiffOn ℝ (Nat.ceil α) f (Icc a b)) (hab : a ≤ b) :
    ContinuousOn (caputoLeftWithin α a b f) (Icc a b) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · rw [Icc_self]
    exact continuousOn_singleton _ _
  · by_cases hα_nat : α = (Nat.ceil α : ℝ)
    · have hcont : ContinuousOn (iteratedDerivWithin (Nat.ceil α) f (Icc a b)) (Icc a b) :=
        hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab_lt)
      refine hcont.congr fun x hx ↦ ?_
      rw [caputoLeftWithin_def, ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hx.1 h),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hα_nat)]
    · refine (continuousOn_caputoLeft_left_of_not_nat hα_nat hf hab).congr fun x _ ↦ ?_
      exact caputoLeftWithin_of_not_nat hα_nat f

/-- Continuity of the interval-intrinsic right Caputo derivative
$x \mapsto (D_{b-}^\alpha f)(x)$ on $[a, b]$ for all $\alpha \in \mathbb{R}$ (including
integer orders) and $f \in C^{\lceil \alpha \rceil}([a, b], E)$ (Proposition ). -/
theorem continuousOn_caputoRightWithin {α a b : ℝ} {f : ℝ → E}
    (hf : ContDiffOn ℝ (Nat.ceil α) f (Icc a b)) (hab : a ≤ b) :
    ContinuousOn (caputoRightWithin α a b f) (Icc a b) := by
  let g : ℝ → E := fun s ↦ f (2 * b - s)
  have hg : ContDiffOn ℝ (Nat.ceil α) g (Icc b (2 * b - a)) :=
    hf.comp (contDiff_const.sub contDiff_id).contDiffOn fun s hs ↦
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hcont := continuousOn_caputoLeftWithin (α := α) hg (by linarith)
  have hmap : ContinuousOn (fun x : ℝ ↦ 2 * b - x) (Icc a b) :=
    (continuous_const.sub continuous_id).continuousOn
  refine (hcont.comp hmap fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩).congr fun x _ ↦ ?_
  rw [caputoRightWithin_def]
  rfl

/-- Continuity of $x \mapsto (D_{\ast a}^\alpha f)(x)$ on $[a, b)$ for all $\alpha \in \mathbb{R}$
and $f \in C^{\lceil \alpha \rceil}([a, b], E)$ with $a < b$. -/
theorem continuousOn_caputoLeft_Ico {α a b : ℝ} {f : ℝ → E}
    (hf : ContDiffOn ℝ (Nat.ceil α) f (Icc a b)) (hab : a < b) :
    ContinuousOn (caputoLeft α a f) (Ico a b) :=
  ((continuousOn_caputoLeftWithin hf hab.le).mono Ico_subset_Icc_self).congr fun _ hx ↦
    (caputoLeftWithin_eq_caputoLeft_of_lt hx.2 f).symm

/-- Continuity of $x \mapsto (D_{b-}^\alpha f)(x)$ on $(a, b]$ for all $\alpha \in \mathbb{R}$
and $f \in C^{\lceil \alpha \rceil}([a, b], E)$ with $a < b$. -/
theorem continuousOn_caputoRight_Ioc {α a b : ℝ} {f : ℝ → E}
    (hf : ContDiffOn ℝ (Nat.ceil α) f (Icc a b)) (hab : a < b) :
    ContinuousOn (caputoRight α b f) (Ioc a b) :=
  ((continuousOn_caputoRightWithin hf hab.le).mono Ioc_subset_Icc_self).congr fun _ hx ↦
    (caputoRightWithin_eq_caputoRight_of_gt hx.1 f).symm

omit [NormedSpace ℝ E] in
private lemma ae_norm_le_eLpNorm_toReal {g : ℝ → E} {s : Set ℝ}
    (hg : MemLp g ⊤ (volume.restrict s)) :
    ∀ᵐ t ∂(volume.restrict s), ‖g t‖ ≤ (eLpNorm g ⊤ (volume.restrict s)).toReal := by
  have heq : eLpNorm g ⊤ (volume.restrict s) = eLpNormEssSup g (volume.restrict s) :=
    eLpNorm_exponent_top hg.aestronglyMeasurable
  have hne : eLpNormEssSup g (volume.restrict s) ≠ ⊤ := heq ▸ hg.eLpNorm_ne_top
  rw [heq]
  filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := volume.restrict s)] with t ht
  have hto := ENNReal.toReal_mono hne ht
  simpa using hto

/-- Continuity of the anchored left Caputo derivative $x_0 \mapsto (D_{\ast x_0}^\alpha f)(x)$ on
$[a, b]$ for $\alpha \notin \mathbb{N}$ and $f^{(m)} \in L^\infty([a, b], E)$
($m = \lceil \alpha \rceil$). -/
theorem continuousOn_caputoLeft_anchor {α a b x : ℝ} {f : ℝ → E}
    (hα_not_nat : α ≠ (Nat.ceil α : ℝ))
    (hf : MemLp (iteratedDeriv (Nat.ceil α) f) ⊤ (volume.restrict (Icc a b)))
    (hx : x ∈ Icc a b) :
    ContinuousOn (fun x₀ ↦ caputoLeft α x₀ f x) (Icc a b) := by
  set m : ℕ := Nat.ceil α
  set γ : ℝ := (m : ℝ) - α
  have hγ_pos : 0 < γ := sub_pos.mpr (lt_of_le_of_ne (Nat.le_ceil α) hα_not_nat)
  let g : ℝ → E := iteratedDeriv m f
  let M : ℝ := (eLpNorm g ⊤ (volume.restrict (Icc a b))).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hae_g : ∀ᵐ t ∂(volume.restrict (Icc a b)), ‖g t‖ ≤ M := ae_norm_le_eLpNorm_toReal hf
  let μ : Measure ℝ := volume.restrict (Ioo a x)
  let K : ℝ → ℝ → E := fun x₀ t ↦
    (Ioo x₀ x).indicator (fun t ↦ ((x - t) ^ (γ - 1) / Real.Gamma γ) • g t) t
  have hG : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ_pos
  have hsub_ab : Ioo a x ⊆ Icc a b := fun t ht ↦ ⟨ht.1.le, ht.2.le.trans hx.2⟩
  have hdom : Integrable (fun t : ℝ ↦ (M / Real.Gamma γ) * (x - t) ^ (γ - 1)) μ := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (γ - 1)) volume 0 (x - a) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h1 : IntervalIntegrable (fun t : ℝ ↦ (x - t) ^ (γ - 1)) volume a x := by
      have hcomp := (h0.comp_sub_left x).symm
      simpa using hcomp
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1).mp h1).const_mul _
  have hg_meas : AEStronglyMeasurable g μ :=
    hf.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub_ab le_rfl)
  have hcont : Continuous (fun x₀ : ℝ ↦ ∫ t, K x₀ t ∂μ) := by
    rw [continuous_iff_continuousAt]
    intro x₀
    refine continuousAt_of_dominated ?_ ?_ hdom ?_
    · exact Eventually.of_forall fun y₀ ↦ AEStronglyMeasurable.indicator
        ((((measurable_const.sub measurable_id).pow_const (γ - 1)).div_const
          _).aestronglyMeasurable.smul hg_meas)
        measurableSet_Ioo
    · refine Eventually.of_forall fun y₀ ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae_restrict_of_subset hsub_ab hae_g] with t ht hgt
      by_cases hmem : t ∈ Ioo y₀ x
      · simp only [K, indicator_of_mem hmem, norm_smul, Real.norm_eq_abs, abs_div,
          abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _), abs_of_pos hG]
        calc (x - t) ^ (γ - 1) / Real.Gamma γ * ‖g t‖
            ≤ (x - t) ^ (γ - 1) / Real.Gamma γ * M :=
              mul_le_mul_of_nonneg_left hgt
                (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) hG.le)
          _ = M / Real.Gamma γ * (x - t) ^ (γ - 1) := by ring
      · simp only [K, indicator_of_notMem hmem, norm_zero]
        exact mul_nonneg (div_nonneg hM_nn hG.le) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
    · have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ x₀ := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hne] with t ht hne'
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · refine (continuousAt_const (y := (0 : E))).congr ?_
        filter_upwards [Ioi_mem_nhds hlt] with y₀ hy₀
        dsimp only [K]
        rw [indicator_of_notMem (s := Ioo y₀ x) fun h ↦ by linarith [h.1, mem_Ioi.mp hy₀]]
      · refine (continuousAt_const (y := ((x - t) ^ (γ - 1) / Real.Gamma γ) • g t)).congr ?_
        filter_upwards [Iio_mem_nhds hgt] with y₀ hy₀
        dsimp only [K]
        rw [indicator_of_mem (s := Ioo y₀ x) ⟨mem_Iio.mp hy₀, ht.2⟩]
  refine hcont.continuousOn.congr fun x₀ hx₀ ↦ ?_
  dsimp only
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · rw [caputoLeft_of_lt hlt]
    have hemp : Ioo x₀ x = ∅ := Ioo_eq_empty_of_le hlt.le
    simp [K, hemp]
  · rw [caputoLeft_self hα_not_nat]
    simp [K]
  · have hsub : Ioo x₀ x ⊆ Ioo a x := Ioo_subset_Ioo_left hx₀.1
    dsimp only [K]
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
      caputoLeft_of_not_nat hgt.le hα_not_nat, MeasureTheory.caputoDerivOrder_def,
      riemannLiouvilleIntegral_def]

/-- Continuity of the anchored right Caputo derivative $x_0 \mapsto (D_{x_0-}^\alpha f)(x)$ on
$[a, b]$ for $\alpha \notin \mathbb{N}$ and $f^{(m)} \in L^\infty([a, b], E)$
($m = \lceil \alpha \rceil$). -/
theorem continuousOn_caputoRight_anchor {α a b x : ℝ} {f : ℝ → E}
    (hα_not_nat : α ≠ (Nat.ceil α : ℝ))
    (hf : MemLp (iteratedDeriv (Nat.ceil α) f) ⊤ (volume.restrict (Icc a b)))
    (hx : x ∈ Icc a b) :
    ContinuousOn (fun x₀ ↦ caputoRight α x₀ f x) (Icc a b) := by
  set m : ℕ := Nat.ceil α
  let g : ℝ → E := fun s ↦ f (a + b - s)
  have hg_deriv : iteratedDeriv m g =
      fun s ↦ (-1 : ℝ) ^ m • iteratedDeriv m f (a + b - s) := by
    ext s
    exact congrFun (iteratedDeriv_comp_const_sub m f (a + b)) s
  have hmp : MeasurePreserving (fun s : ℝ ↦ a + b - s)
      (volume.restrict (Icc a b)) (volume.restrict (Icc a b)) := by
    have hmp0 := (Measure.measurePreserving_sub_left (volume : Measure ℝ) (a + b)).restrict_preimage
      (s := Icc a b) measurableSet_Icc
    have hpre : (fun s : ℝ ↦ a + b - s) ⁻¹' Icc a b = Icc a b := by
      ext s; simp only [mem_preimage, mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rwa [hpre] at hmp0
  have hg_mem : MemLp (iteratedDeriv m g) ⊤ (volume.restrict (Icc a b)) := by
    rw [hg_deriv]
    exact (hf.comp_measurePreserving hmp).const_smul ((-1 : ℝ) ^ m)
  have hx' : a + b - x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hcont := continuousOn_caputoLeft_anchor hα_not_nat hg_mem hx'
  have hmap : ContinuousOn (fun x₀ : ℝ ↦ a + b - x₀) (Icc a b) :=
    (continuous_const.sub continuous_id).continuousOn
  refine (hcont.comp hmap
    fun x₀ hx₀ ↦ ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩).congr fun x₀ hx₀ ↦ ?_
  dsimp only [Function.comp_def]
  rcases lt_trichotomy x₀ x with hlt | rfl | hgt
  · rw [caputoRight_of_gt hlt, caputoLeft_of_lt (by linarith)]
  · rw [caputoRight_self hα_not_nat, caputoLeft_self hα_not_nat]
  · rw [caputoRight_of_not_nat hgt.le hα_not_nat,
      caputoLeft_of_not_nat (by linarith) hα_not_nat]
    simpa [g, show (a + b - x₀) + x₀ = a + b by ring] using
      MeasureTheory.caputoDerivRightOrder_eq_left_comp_sub m α (a + b - x₀) x₀ f x

private lemma norm_riemannLiouvilleIntegral_le_ae {α a x M : ℝ} {g : ℝ → E}
    (hα : 0 < α) (hax : a ≤ x)
    (hM : ∀ᵐ t ∂(volume.restrict (Ioo a x)), ‖g t‖ ≤ M) :
    ‖riemannLiouvilleIntegral α a g x‖ ≤ M * (x - a) ^ α / Real.Gamma (α + 1) := by
  rcases eq_or_lt_of_le hax with rfl | hlt
  · simp [Real.zero_rpow hα.ne']
  · have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    have hdom : IntegrableOn (fun t : ℝ ↦ (M / Real.Gamma α) * (x - t) ^ (α - 1)) (Ioo a x) := by
      have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 (x - a) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have h1 : IntervalIntegrable (fun t : ℝ ↦ (x - t) ^ (α - 1)) volume a x := by
        have hcomp := (h0.comp_sub_left x).symm
        simpa using hcomp
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mp h1).const_mul _
    calc ‖riemannLiouvilleIntegral α a g x‖
        ≤ ∫ t in Ioo a x, (M / Real.Gamma α) * (x - t) ^ (α - 1) := by
          refine norm_integral_le_of_norm_le hdom ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo, hM] with t ht hgt
          have hxt : 0 < x - t := sub_pos.mpr ht.2
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hxt _),
            abs_of_pos hG]
          calc (x - t) ^ (α - 1) / Real.Gamma α * ‖g t‖
              ≤ (x - t) ^ (α - 1) / Real.Gamma α * M :=
                mul_le_mul_of_nonneg_left hgt (by positivity)
            _ = M / Real.Gamma α * (x - t) ^ (α - 1) := by ring
      _ = M * (x - a) ^ α / Real.Gamma (α + 1) := by
          rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hlt.le]
          have hcomp := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (α - 1)) x
            (a := a) (b := x)
          simp only [sub_self] at hcomp
          rw [hcomp, integral_rpow (Or.inl (by linarith)), sub_add_cancel,
            Real.zero_rpow hα.ne', sub_zero, Real.Gamma_add_one hα.ne']
          field_simp [hα.ne', hG.ne']

/-- Pointwise $W^{m,\infty}$ bound on the anchored left Caputo derivative:
for $\alpha \notin \mathbb{N}$, $N = \lceil \alpha \rceil$,
$f^{(N)} \in L^\infty([a, b], E)$, and $a \le x_0 \le y \le b$,
$\|(D_{\ast x_0}^\alpha f)(y)\| \le
\frac{\|f^{(N)}\|_{L^\infty([a, b], E)}}{\Gamma(N - \alpha + 1)} (y - x_0)^{N - \alpha}$. -/
theorem norm_caputoLeft_le {α a b x₀ y : ℝ} {f : ℝ → E}
    (hα_not_nat : α ≠ (Nat.ceil α : ℝ))
    (hf : MemLp (iteratedDeriv (Nat.ceil α) f) ⊤ (volume.restrict (Icc a b)))
    (hx₀ : x₀ ∈ Icc a b) (hy : y ∈ Icc a b) (hx₀y : x₀ ≤ y) :
    ‖caputoLeft α x₀ f y‖ ≤
      (eLpNorm (iteratedDeriv (Nat.ceil α) f) ⊤ (volume.restrict (Icc a b))).toReal *
        (y - x₀) ^ ((Nat.ceil α : ℝ) - α) / Real.Gamma ((Nat.ceil α : ℝ) - α + 1) := by
  set N : ℕ := Nat.ceil α
  have hN_lt : α < (N : ℝ) := lt_of_le_of_ne (Nat.le_ceil α) hα_not_nat
  rcases eq_or_lt_of_le hx₀y with rfl | hx₀y_lt
  · simp [caputoLeft_self hα_not_nat, Real.zero_rpow (sub_pos.mpr hN_lt).ne']
  · have hsub : Ioo x₀ y ⊆ Icc a b := fun t ht ↦ ⟨hx₀.1.trans ht.1.le, ht.2.le.trans hy.2⟩
    rw [caputoLeft_of_not_nat hx₀y hα_not_nat, MeasureTheory.caputoDerivOrder_def]
    exact norm_riemannLiouvilleIntegral_le_ae (sub_pos.mpr hN_lt) hx₀y
      (ae_restrict_of_ae_restrict_of_subset hsub (ae_norm_le_eLpNorm_toReal hf))

/-- Pointwise $W^{m,\infty}$ bound on the anchored right Caputo derivative:
for $\alpha \notin \mathbb{N}$, $N = \lceil \alpha \rceil$,
$f^{(N)} \in L^\infty([a, b], E)$, and $a \le y \le x_0 \le b$,
$\|(D_{x_0-}^\alpha f)(y)\| \le
\frac{\|f^{(N)}\|_{L^\infty([a, b], E)}}{\Gamma(N - \alpha + 1)} (x_0 - y)^{N - \alpha}$. -/
theorem norm_caputoRight_le {α a b x₀ y : ℝ} {f : ℝ → E}
    (hα_not_nat : α ≠ (Nat.ceil α : ℝ))
    (hf : MemLp (iteratedDeriv (Nat.ceil α) f) ⊤ (volume.restrict (Icc a b)))
    (hx₀ : x₀ ∈ Icc a b) (hy : y ∈ Icc a b) (hyx₀ : y ≤ x₀) :
    ‖caputoRight α x₀ f y‖ ≤
      (eLpNorm (iteratedDeriv (Nat.ceil α) f) ⊤ (volume.restrict (Icc a b))).toReal *
        (x₀ - y) ^ ((Nat.ceil α : ℝ) - α) / Real.Gamma ((Nat.ceil α : ℝ) - α + 1) := by
  set N : ℕ := Nat.ceil α
  have hN_lt : α < (N : ℝ) := lt_of_le_of_ne (Nat.le_ceil α) hα_not_nat
  rcases eq_or_lt_of_le hyx₀ with rfl | hyx₀_lt
  · simp [caputoRight_self hα_not_nat, Real.zero_rpow (sub_pos.mpr hN_lt).ne']
  · rw [caputoRight_of_not_nat hyx₀ hα_not_nat, MeasureTheory.caputoDerivRightOrder_def,
      norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      MeasureTheory.riemannLiouvilleIntegralRight_eq_left_comp_sub ((N : ℝ) - α) y x₀ _ y,
      show y + x₀ - y = x₀ by ring]
    refine norm_riemannLiouvilleIntegral_le_ae (sub_pos.mpr hN_lt) hyx₀ ?_
    have hmp : MeasurePreserving (fun t : ℝ ↦ y + x₀ - t)
        (volume.restrict (Ioo y x₀)) (volume.restrict (Ioo y x₀)) := by
      have hmp0 :=
        (Measure.measurePreserving_sub_left (volume : Measure ℝ) (y + x₀)).restrict_preimage
          (s := Ioo y x₀) measurableSet_Ioo
      have hpre : (fun t : ℝ ↦ y + x₀ - t) ⁻¹' Ioo y x₀ = Ioo y x₀ := by
        ext t; simp only [mem_preimage, mem_Ioo]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      rwa [hpre] at hmp0
    have hsub : Ioo y x₀ ⊆ Icc a b := fun t ht ↦ ⟨hy.1.trans ht.1.le, ht.2.le.trans hx₀.2⟩
    have hae := ae_restrict_of_ae_restrict_of_subset hsub (ae_norm_le_eLpNorm_toReal hf)
    exact hmp.quasiMeasurePreserving.ae hae

/-- `BddAbove` helpers for sliding sup-norms and moduli of Caputo derivatives. -/
theorem bddAbove_supNormOn_caputoRight {α a b : ℝ} {f : ℝ → E}
    (hα_not_nat : α ≠ (Nat.ceil α : ℝ))
    (hf : MemLp (iteratedDeriv (Nat.ceil α) f) ⊤ (volume.restrict (Icc a b))) :
    BddAbove ((fun x : ℝ ↦ supNormOn (caputoRight α x f) a x) '' Icc a b) := by
  set N : ℕ := Nat.ceil α
  have hN_lt : α < (N : ℝ) := lt_of_le_of_ne (Nat.le_ceil α) hα_not_nat
  refine ⟨(eLpNorm (iteratedDeriv N f) ⊤ (volume.restrict (Icc a b))).toReal *
    (max (b - a) 0) ^ ((N : ℝ) - α) / Real.Gamma ((N : ℝ) - α + 1), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hM_nn : 0 ≤ (eLpNorm (iteratedDeriv N f) ⊤ (volume.restrict (Icc a b))).toReal :=
    ENNReal.toReal_nonneg
  have hG_pos : 0 < Real.Gamma ((N : ℝ) - α + 1) := Real.Gamma_pos_of_pos (by linarith)
  refine supNormOn_le (by positivity) fun y hy ↦ ?_
  refine (norm_caputoRight_le hα_not_nat hf hx ⟨hy.1, hy.2.trans hx.2⟩ hy.2).trans ?_
  have hxy : 0 ≤ x - y := sub_nonneg.mpr hy.2
  gcongr
  exact (sub_le_sub hx.2 hy.1).trans (le_max_left _ _)

theorem bddAbove_supNormOn_caputoLeft {α a b : ℝ} {f : ℝ → E}
    (hα_not_nat : α ≠ (Nat.ceil α : ℝ))
    (hf : MemLp (iteratedDeriv (Nat.ceil α) f) ⊤ (volume.restrict (Icc a b))) :
    BddAbove ((fun x : ℝ ↦ supNormOn (caputoLeft α x f) x b) '' Icc a b) := by
  set N : ℕ := Nat.ceil α
  have hN_lt : α < (N : ℝ) := lt_of_le_of_ne (Nat.le_ceil α) hα_not_nat
  refine ⟨(eLpNorm (iteratedDeriv N f) ⊤ (volume.restrict (Icc a b))).toReal *
    (max (b - a) 0) ^ ((N : ℝ) - α) / Real.Gamma ((N : ℝ) - α + 1), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hM_nn : 0 ≤ (eLpNorm (iteratedDeriv N f) ⊤ (volume.restrict (Icc a b))).toReal :=
    ENNReal.toReal_nonneg
  have hG_pos : 0 < Real.Gamma ((N : ℝ) - α + 1) := Real.Gamma_pos_of_pos (by linarith)
  refine supNormOn_le (by positivity) fun y hy ↦ ?_
  refine (norm_caputoLeft_le hα_not_nat hf hx ⟨hx.1.trans hy.1, hy.2⟩ hy.1).trans ?_
  have hyx : 0 ≤ y - x := sub_nonneg.mpr hy.1
  gcongr
  exact (sub_le_sub hy.2 hx.1).trans (le_max_left _ _)

/-- `BddAbove` for sliding right Caputo sup-norms under `ContDiffOn`. -/
theorem bddAbove_supNormOn_caputoRight_of_contDiffOn {α a b : ℝ} {f : ℝ → E}
    (hα_not_nat : α ≠ (Nat.ceil α : ℝ))
    (hf : ContDiffOn ℝ (Nat.ceil α) f (Icc a b)) :
    BddAbove ((fun x : ℝ ↦ supNormOn (caputoRight α x f) a x) '' Icc a b) := by
  rcases lt_or_ge b a with hba | _
  · have hemp : (Icc a b : Set ℝ) = ∅ := Icc_eq_empty_of_lt hba
    simp [hemp]
  · obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (continuousOn_caputoRight_prod hα_not_nat hf)
    refine ⟨max M 0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    refine supNormOn_le (le_max_right _ _) fun y hy ↦ ?_
    exact (hM (y, x) ⟨⟨hy.1, hy.2.trans hx.2⟩, hx⟩).trans (le_max_left _ _)

/-- `BddAbove` for sliding left Caputo sup-norms under `ContDiffOn`. -/
theorem bddAbove_supNormOn_caputoLeft_of_contDiffOn {α a b : ℝ} {f : ℝ → E}
    (hα_not_nat : α ≠ (Nat.ceil α : ℝ))
    (hf : ContDiffOn ℝ (Nat.ceil α) f (Icc a b)) :
    BddAbove ((fun x : ℝ ↦ supNormOn (caputoLeft α x f) x b) '' Icc a b) := by
  rcases lt_or_ge b a with hba | _
  · have hemp : (Icc a b : Set ℝ) = ∅ := Icc_eq_empty_of_lt hba
    simp [hemp]
  · obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (continuousOn_caputoLeft_prod hα_not_nat hf)
    refine ⟨max M 0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    refine supNormOn_le (le_max_right _ _) fun y hy ↦ ?_
    exact (hM (y, x) ⟨⟨hx.1.trans hy.1, hy.2⟩, hx⟩).trans (le_max_left _ _)

theorem bddAbove_modulusOn_caputoRight {α a b : ℝ} {f : ℝ → E}
    (hα_not_nat : α ≠ (Nat.ceil α : ℝ))
    (hf : ContDiffOn ℝ (Nat.ceil α) f (Icc a b)) (δ : ℝ) :
    BddAbove ((fun x : ℝ ↦ modulusOn (caputoRight α x f) a x δ) '' Icc a b) := by
  rcases lt_or_ge b a with hba | _
  · have hemp : (Icc a b : Set ℝ) = ∅ := Icc_eq_empty_of_lt hba
    simp [hemp]
  · exact isCompact_Icc.bddAbove_image
      (continuousOn_modulusOn_left δ (continuousOn_caputoRight_prod hα_not_nat hf))

theorem bddAbove_modulusOn_caputoLeft {α a b : ℝ} {f : ℝ → E}
    (hα_not_nat : α ≠ (Nat.ceil α : ℝ))
    (hf : ContDiffOn ℝ (Nat.ceil α) f (Icc a b)) (δ : ℝ) :
    BddAbove ((fun x : ℝ ↦ modulusOn (caputoLeft α x f) x b δ) '' Icc a b) := by
  rcases lt_or_ge b a with hba | _
  · have hemp : (Icc a b : Set ℝ) = ∅ := Icc_eq_empty_of_lt hba
    simp [hemp]
  · exact isCompact_Icc.bddAbove_image
      (continuousOn_modulusOn_right δ (continuousOn_caputoLeft_prod hα_not_nat hf))

private lemma caputoModulusBound_nonneg {α a b : ℝ} (f : ℝ → E)
    (hα_not_nat : α ≠ (Nat.ceil α : ℝ)) (hab : a ≤ b) :
    0 ≤ 2 * (eLpNorm (iteratedDeriv (Nat.ceil α) f) ⊤ (volume.restrict (Icc a b))).toReal /
        Real.Gamma ((Nat.ceil α : ℝ) - α + 1) *
        (b - a) ^ ((Nat.ceil α : ℝ) - α) := by
  have hN_lt : α < (Nat.ceil α : ℝ) := lt_of_le_of_ne (Nat.le_ceil α) hα_not_nat
  have hM_nn :
      0 ≤ (eLpNorm (iteratedDeriv (Nat.ceil α) f) ⊤ (volume.restrict (Icc a b))).toReal :=
    ENNReal.toReal_nonneg
  have hG_pos : 0 < Real.Gamma ((Nat.ceil α : ℝ) - α + 1) :=
    Real.Gamma_pos_of_pos (by linarith)
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  positivity

/-- Modulus bound for the anchored left Caputo derivative under $f^{(N)} \in L^\infty([a, b], E)$:
for $\alpha \notin \mathbb{N}$, $N = \lceil \alpha \rceil$, and $x_0 \in [a, b]$,
$\omega_1(D_{\ast x_0}^\alpha f, \delta)_{[x_0, b]} \le
\frac{2 \|f^{(N)}\|_{L^\infty([a, b], E)}}{\Gamma(N - \alpha + 1)} (b - a)^{N - \alpha}$. -/
theorem modulusOn_caputoLeft_le {α a b x₀ : ℝ} {f : ℝ → E}
    (hα_not_nat : α ≠ (Nat.ceil α : ℝ))
    (hf : MemLp (iteratedDeriv (Nat.ceil α) f) ⊤ (volume.restrict (Icc a b)))
    (hx₀ : x₀ ∈ Icc a b) (δ : ℝ) :
    modulusOn (caputoLeft α x₀ f) x₀ b δ ≤
      2 * (eLpNorm (iteratedDeriv (Nat.ceil α) f) ⊤ (volume.restrict (Icc a b))).toReal /
        Real.Gamma ((Nat.ceil α : ℝ) - α + 1) *
        (b - a) ^ ((Nat.ceil α : ℝ) - α) := by
  refine modulusOn_le (caputoModulusBound_nonneg f hα_not_nat (hx₀.1.trans hx₀.2))
    fun u hu v hv _ ↦ ?_
  set N : ℕ := Nat.ceil α
  have hN_lt : α < (N : ℝ) := lt_of_le_of_ne (Nat.le_ceil α) hα_not_nat
  have hM_nn : 0 ≤ (eLpNorm (iteratedDeriv N f) ⊤ (volume.restrict (Icc a b))).toReal :=
    ENNReal.toReal_nonneg
  have hG_pos : 0 < Real.Gamma ((N : ℝ) - α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h1 := norm_caputoLeft_le hα_not_nat hf hx₀ ⟨hx₀.1.trans hu.1, hu.2⟩ hu.1
  have h2 := norm_caputoLeft_le hα_not_nat hf hx₀ ⟨hx₀.1.trans hv.1, hv.2⟩ hv.1
  have h1' : (u - x₀) ^ ((N : ℝ) - α) ≤ (b - a) ^ ((N : ℝ) - α) :=
    Real.rpow_le_rpow (sub_nonneg.mpr hu.1) (by linarith [hu.2, hx₀.1]) (by linarith)
  have h2' : (v - x₀) ^ ((N : ℝ) - α) ≤ (b - a) ^ ((N : ℝ) - α) :=
    Real.rpow_le_rpow (sub_nonneg.mpr hv.1) (by linarith [hv.2, hx₀.1]) (by linarith)
  calc ‖caputoLeft α x₀ f u - caputoLeft α x₀ f v‖
      ≤ ‖caputoLeft α x₀ f u‖ + ‖caputoLeft α x₀ f v‖ := norm_sub_le _ _
    _ ≤ (eLpNorm (iteratedDeriv N f) ⊤ (volume.restrict (Icc a b))).toReal *
          (u - x₀) ^ ((N : ℝ) - α) / Real.Gamma ((N : ℝ) - α + 1) +
        (eLpNorm (iteratedDeriv N f) ⊤ (volume.restrict (Icc a b))).toReal *
          (v - x₀) ^ ((N : ℝ) - α) / Real.Gamma ((N : ℝ) - α + 1) := add_le_add h1 h2
    _ ≤ (eLpNorm (iteratedDeriv N f) ⊤ (volume.restrict (Icc a b))).toReal *
          (b - a) ^ ((N : ℝ) - α) / Real.Gamma ((N : ℝ) - α + 1) +
        (eLpNorm (iteratedDeriv N f) ⊤ (volume.restrict (Icc a b))).toReal *
          (b - a) ^ ((N : ℝ) - α) / Real.Gamma ((N : ℝ) - α + 1) := by gcongr
    _ = 2 * (eLpNorm (iteratedDeriv N f) ⊤ (volume.restrict (Icc a b))).toReal /
          Real.Gamma ((N : ℝ) - α + 1) * (b - a) ^ ((N : ℝ) - α) := by ring

/-- Modulus bound for the anchored right Caputo derivative under $f^{(N)} \in L^\infty([a, b], E)$:
for $\alpha \notin \mathbb{N}$, $N = \lceil \alpha \rceil$, and $x_0 \in [a, b]$,
$\omega_1(D_{x_0-}^\alpha f, \delta)_{[a, x_0]} \le
\frac{2 \|f^{(N)}\|_{L^\infty([a, b], E)}}{\Gamma(N - \alpha + 1)} (b - a)^{N - \alpha}$. -/
theorem modulusOn_caputoRight_le {α a b x₀ : ℝ} {f : ℝ → E}
    (hα_not_nat : α ≠ (Nat.ceil α : ℝ))
    (hf : MemLp (iteratedDeriv (Nat.ceil α) f) ⊤ (volume.restrict (Icc a b)))
    (hx₀ : x₀ ∈ Icc a b) (δ : ℝ) :
    modulusOn (caputoRight α x₀ f) a x₀ δ ≤
      2 * (eLpNorm (iteratedDeriv (Nat.ceil α) f) ⊤ (volume.restrict (Icc a b))).toReal /
        Real.Gamma ((Nat.ceil α : ℝ) - α + 1) *
        (b - a) ^ ((Nat.ceil α : ℝ) - α) := by
  refine modulusOn_le (caputoModulusBound_nonneg f hα_not_nat (hx₀.1.trans hx₀.2))
    fun u hu v hv _ ↦ ?_
  set N : ℕ := Nat.ceil α
  have hN_lt : α < (N : ℝ) := lt_of_le_of_ne (Nat.le_ceil α) hα_not_nat
  have hM_nn : 0 ≤ (eLpNorm (iteratedDeriv N f) ⊤ (volume.restrict (Icc a b))).toReal :=
    ENNReal.toReal_nonneg
  have hG_pos : 0 < Real.Gamma ((N : ℝ) - α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h1 := norm_caputoRight_le hα_not_nat hf hx₀ ⟨hu.1, hu.2.trans hx₀.2⟩ hu.2
  have h2 := norm_caputoRight_le hα_not_nat hf hx₀ ⟨hv.1, hv.2.trans hx₀.2⟩ hv.2
  have h1' : (x₀ - u) ^ ((N : ℝ) - α) ≤ (b - a) ^ ((N : ℝ) - α) :=
    Real.rpow_le_rpow (sub_nonneg.mpr hu.2) (by linarith [hx₀.2, hu.1]) (by linarith)
  have h2' : (x₀ - v) ^ ((N : ℝ) - α) ≤ (b - a) ^ ((N : ℝ) - α) :=
    Real.rpow_le_rpow (sub_nonneg.mpr hv.2) (by linarith [hx₀.2, hv.1]) (by linarith)
  calc ‖caputoRight α x₀ f u - caputoRight α x₀ f v‖
      ≤ ‖caputoRight α x₀ f u‖ + ‖caputoRight α x₀ f v‖ := norm_sub_le _ _
    _ ≤ (eLpNorm (iteratedDeriv N f) ⊤ (volume.restrict (Icc a b))).toReal *
          (x₀ - u) ^ ((N : ℝ) - α) / Real.Gamma ((N : ℝ) - α + 1) +
        (eLpNorm (iteratedDeriv N f) ⊤ (volume.restrict (Icc a b))).toReal *
          (x₀ - v) ^ ((N : ℝ) - α) / Real.Gamma ((N : ℝ) - α + 1) := add_le_add h1 h2
    _ ≤ (eLpNorm (iteratedDeriv N f) ⊤ (volume.restrict (Icc a b))).toReal *
          (b - a) ^ ((N : ℝ) - α) / Real.Gamma ((N : ℝ) - α + 1) +
        (eLpNorm (iteratedDeriv N f) ⊤ (volume.restrict (Icc a b))).toReal *
          (b - a) ^ ((N : ℝ) - α) / Real.Gamma ((N : ℝ) - α + 1) := by gcongr
    _ = 2 * (eLpNorm (iteratedDeriv N f) ⊤ (volume.restrict (Icc a b))).toReal /
          Real.Gamma ((N : ℝ) - α + 1) * (b - a) ^ ((N : ℝ) - α) := by ring

/-- Supremum bound over $x_0 \in [a, b]$ on the left Caputo modulus under
$f^{(N)} \in L^\infty([a, b], E)$:
$\sup_{x_0 \in [a, b]} \omega_1(D_{\ast x_0}^\alpha f, \delta)_{[x_0, b]} \le
\frac{2 \|f^{(N)}\|_{L^\infty([a, b], E)}}{\Gamma(N - \alpha + 1)} (b - a)^{N - \alpha}$. -/
theorem sSup_modulusOn_caputoLeft_le {α a b : ℝ} {f : ℝ → E}
    (hα_not_nat : α ≠ (Nat.ceil α : ℝ))
    (hf : MemLp (iteratedDeriv (Nat.ceil α) f) ⊤ (volume.restrict (Icc a b)))
    (hab : a ≤ b) (δ : ℝ) :
    sSup ((fun x₀ : ℝ ↦ modulusOn (caputoLeft α x₀ f) x₀ b δ) '' Icc a b) ≤
      2 * (eLpNorm (iteratedDeriv (Nat.ceil α) f) ⊤ (volume.restrict (Icc a b))).toReal /
        Real.Gamma ((Nat.ceil α : ℝ) - α + 1) *
        (b - a) ^ ((Nat.ceil α : ℝ) - α) := by
  refine Real.sSup_le ?_ (caputoModulusBound_nonneg f hα_not_nat hab)
  rintro _ ⟨x₀, hx₀, rfl⟩
  exact modulusOn_caputoLeft_le hα_not_nat hf hx₀ δ

/-- Supremum bound over $x_0 \in [a, b]$ on the right Caputo modulus under
$f^{(N)} \in L^\infty([a, b], E)$:
$\sup_{x_0 \in [a, b]} \omega_1(D_{x_0-}^\alpha f, \delta)_{[a, x_0]} \le
\frac{2 \|f^{(N)}\|_{L^\infty([a, b], E)}}{\Gamma(N - \alpha + 1)} (b - a)^{N - \alpha}$. -/
theorem sSup_modulusOn_caputoRight_le {α a b : ℝ} {f : ℝ → E}
    (hα_not_nat : α ≠ (Nat.ceil α : ℝ))
    (hf : MemLp (iteratedDeriv (Nat.ceil α) f) ⊤ (volume.restrict (Icc a b)))
    (hab : a ≤ b) (δ : ℝ) :
    sSup ((fun x₀ : ℝ ↦ modulusOn (caputoRight α x₀ f) a x₀ δ) '' Icc a b) ≤
      2 * (eLpNorm (iteratedDeriv (Nat.ceil α) f) ⊤ (volume.restrict (Icc a b))).toReal /
        Real.Gamma ((Nat.ceil α : ℝ) - α + 1) *
        (b - a) ^ ((Nat.ceil α : ℝ) - α) := by
  refine Real.sSup_le ?_ (caputoModulusBound_nonneg f hα_not_nat hab)
  rintro _ ⟨x₀, hx₀, rfl⟩
  exact modulusOn_caputoRight_le hα_not_nat hf hx₀ δ

/-- Two-point $E$-valued Taylor's formula with Bochner integral remainder on $[a, b]$:
for $N \ge 1$, $f \in C^N([a, b], E)$, and $x, y \in [a, b]$,
$f(x) = \sum_{i = 0}^N \frac{(x - y)^i}{i!} f_{[a, b]}^{(i)}(y) +
\frac{1}{(N - 1)!} \int_y^x (x - t)^{N - 1}
\bigl(f_{[a, b]}^{(N)}(t) - f_{[a, b]}^{(N)}(y)\bigr)\,\mathrm{d}t$. -/
theorem taylor_within_eq_sum_add_integral_sub [CompleteSpace E] {N : ℕ} {a b x y : ℝ}
    {f : ℝ → E} (hN : 1 ≤ N) (hf : ContDiffOn ℝ N f (Icc a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    f x = (∑ i ∈ Finset.range (N + 1),
        ((x - y) ^ i / (i.factorial : ℝ)) • iteratedDerivWithin i f (Icc a b) y) +
      ((1 / ((N - 1).factorial : ℝ)) • ∫ t in y..x, (x - t) ^ (N - 1) •
        (iteratedDerivWithin N f (Icc a b) t - iteratedDerivWithin N f (Icc a b) y)) := by
  rcases N with _ | m
  · omega
  simp only [Nat.add_sub_cancel]
  rcases eq_or_ne y x with rfl | hyx
  · rw [Finset.sum_range_succ']
    simp
  · have hab : a < b := by
      rcases lt_or_gt_of_ne hyx with hlt | hgt
      · exact hy.1.trans_lt (hlt.trans_le hx.2)
      · exact hx.1.trans_lt (hgt.trans_le hy.2)
    have hsub : uIcc y x ⊆ Icc a b := uIcc_subset_Icc hy hx
    have htay := taylor_integral_remainder (hf.mono hsub)
    rw [taylor_within_apply] at htay
    have hder_y : ∀ k ≤ m + 1,
        iteratedDerivWithin k f (uIcc y x) y = iteratedDerivWithin k f (Icc a b) y := by
      intro k hk
      rcases eq_or_lt_of_le hy.1 with hay | hay
      · have hyx_lt : y < x := lt_of_le_of_ne (hay ▸ hx.1) hyx
        have hset : uIcc y x =ᶠ[𝓝 y] Icc a b := by
          rw [uIcc_of_le hyx_lt.le]
          filter_upwards [Iio_mem_nhds hyx_lt] with s hs
          exact ⟨fun h ↦ ⟨hay ▸ h.1, h.2.trans hx.2⟩,
            fun h ↦ ⟨hay ▸ h.1, (mem_Iio.mp hs).le⟩⟩
        simp only [iteratedDerivWithin_eq_iteratedFDerivWithin,
          iteratedFDerivWithin_congr_set hset]
      · rcases eq_or_lt_of_le hy.2 with hyb | hyb
        · have hxy_lt : x < y := lt_of_le_of_ne (hyb ▸ hx.2) (Ne.symm hyx)
          have hset : uIcc y x =ᶠ[𝓝 y] Icc a b := by
            rw [uIcc_of_ge hxy_lt.le]
            filter_upwards [Ioi_mem_nhds hxy_lt] with s hs
            exact ⟨fun h ↦ ⟨hx.1.trans h.1, hyb ▸ h.2⟩,
              fun h ↦ ⟨(mem_Ioi.mp hs).le, hyb ▸ h.2⟩⟩
          simp only [iteratedDerivWithin_eq_iteratedFDerivWithin,
            iteratedFDerivWithin_congr_set hset]
        · have hcd : ContDiffAt ℝ k f y :=
            (hf.contDiffAt (Icc_mem_nhds hay hyb)).of_le (by exact_mod_cast hk)
          rw [uIcc, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (min_lt_max.mpr hyx)) hcd
              left_mem_uIcc,
            iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hcd hy]
    have hsum_eq : (∑ k ∈ Finset.range (m + 1),
          ((k.factorial : ℝ)⁻¹ * (x - y) ^ k) • iteratedDerivWithin k f (uIcc y x) y) =
        ∑ i ∈ Finset.range (m + 1),
          ((x - y) ^ i / (i.factorial : ℝ)) • iteratedDerivWithin i f (Icc a b) y := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [div_eq_inv_mul, hder_y k (Nat.le_of_lt (Finset.mem_range.mp hk))]
    have hg_cont : ContinuousOn (iteratedDerivWithin (m + 1) f (Icc a b)) (uIcc y x) :=
      (hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)).mono hsub
    have hrem_eq : (∫ t in y..x, ((x - t) ^ m / (m.factorial : ℝ)) •
          iteratedDerivWithin (m + 1) f (uIcc y x) t) =
        (1 / (m.factorial : ℝ)) • ∫ t in y..x,
          (x - t) ^ m • iteratedDerivWithin (m + 1) f (Icc a b) t := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr_ae ?_
      have hne1 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ y := ae_iff.mpr (by simp)
      have hne2 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ x := ae_iff.mpr (by simp)
      filter_upwards [hne1, hne2] with t hty htx ht_mem
      have ht_uicc : t ∈ uIcc y x := uIoc_subset_uIcc ht_mem
      have ht_uoo : t ∈ Ioo (min y x) (max y x) := by
        rw [uIcc] at ht_uicc
        refine ⟨lt_of_le_of_ne ht_uicc.1 ?_, lt_of_le_of_ne ht_uicc.2 ?_⟩
        · rcases min_cases y x with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hty.symm, htx.symm]
        · rcases max_cases y x with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hty, htx]
      have hset1 : uIcc y x =ᶠ[𝓝 t] univ := by
        rw [uIcc]
        filter_upwards [Ioo_mem_nhds ht_uoo.1 ht_uoo.2] with u hu
        exact ⟨fun _ ↦ trivial, fun _ ↦ Ioo_subset_Icc_self hu⟩
      have ht_ab : t ∈ Ioo a b := by
        have ht_icc : t ∈ Icc a b := hsub ht_uicc
        refine ⟨lt_of_le_of_ne ht_icc.1 ?_, lt_of_le_of_ne ht_icc.2 ?_⟩
        · rintro rfl
          rcases min_cases y x with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith [hy.1, hx.1, ht_uoo.1]
        · rintro rfl
          rcases max_cases y x with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith [hy.2, hx.2, ht_uoo.2]
      have hset2 : Icc a b =ᶠ[𝓝 t] univ := by
        filter_upwards [Ioo_mem_nhds ht_ab.1 ht_ab.2] with u hu
        exact ⟨fun _ ↦ trivial, fun _ ↦ Ioo_subset_Icc_self hu⟩
      simp only [iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_congr_set hset1, iteratedFDerivWithin_congr_set hset2,
        div_eq_inv_mul, smul_smul, mul_one]
    have hint1 : IntervalIntegrable
        (fun t ↦ (x - t) ^ m • iteratedDerivWithin (m + 1) f (Icc a b) t) volume y x :=
      ((continuousOn_const.sub continuousOn_id).pow m |>.smul hg_cont).intervalIntegrable
    have hint2 : IntervalIntegrable
        (fun t ↦ (x - t) ^ m • iteratedDerivWithin (m + 1) f (Icc a b) y) volume y x :=
      ((continuousOn_const.sub continuousOn_id).pow m |>.smul continuousOn_const).intervalIntegrable
    have hpow_int : (∫ t in y..x, (x - t) ^ m) = (x - y) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
      have hcomp := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ m) x (a := y) (b := x)
      rw [sub_self] at hcomp
      rw [hcomp, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
      push_cast
      rfl
    have hconst_int : (1 / (m.factorial : ℝ)) •
          ∫ t in y..x, (x - t) ^ m • iteratedDerivWithin (m + 1) f (Icc a b) y =
        ((x - y) ^ (m + 1) / ((m + 1).factorial : ℝ)) •
          iteratedDerivWithin (m + 1) f (Icc a b) y := by
      rw [intervalIntegral.integral_smul_const, hpow_int, smul_smul, Nat.factorial_succ]
      congr 1
      push_cast
      field_simp
    rw [hsum_eq, hrem_eq] at htay
    have hfx : f x = (∑ i ∈ Finset.range (m + 1),
          ((x - y) ^ i / (i.factorial : ℝ)) • iteratedDerivWithin i f (Icc a b) y) +
        (1 / (m.factorial : ℝ)) • ∫ t in y..x,
          (x - t) ^ m • iteratedDerivWithin (m + 1) f (Icc a b) t :=
      eq_add_of_sub_eq' htay
    have hint_diff : (∫ t in y..x,
          (x - t) ^ m • (iteratedDerivWithin (m + 1) f (Icc a b) t -
            iteratedDerivWithin (m + 1) f (Icc a b) y)) =
        (∫ t in y..x, (x - t) ^ m • iteratedDerivWithin (m + 1) f (Icc a b) t) -
        (∫ t in y..x, (x - t) ^ m • iteratedDerivWithin (m + 1) f (Icc a b) y) := by
      simp_rw [smul_sub]
      exact intervalIntegral.integral_sub hint1 hint2
    rw [Finset.sum_range_succ, hint_diff, smul_sub, hconst_int, add_assoc, add_sub_cancel, ← hfx]

end CaputoRegularity

end Papers.arxiv_2202_07425
