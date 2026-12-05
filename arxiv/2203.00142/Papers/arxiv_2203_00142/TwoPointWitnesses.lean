module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuchen Li, Hansol Park, "Mean field
   Kuramoto models on graphs", arXiv:2203.00142v1, https://arxiv.org/abs/2203.00142. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00142.TwoPointDynamics

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Two-Point Kuramoto Erratum Counterexamples and Proposition 3.3 Non-Vacuity Witnesses

ODE existence constructions (via `ODE.globalSolution`) providing in-domain counterexamples to
literal `\eqref{F-15-1}` and non-vacuity witnesses for all three Proposition 3.3 regimes
(`α = 2`, `α > 2`, and `0 < α < 2`) across arbitrary Kuramoto coupling `κ : ℝ` (in particular
positive coupling `κ > 0`) for `arXiv:2203.00142v1` (*Mean field Kuramoto models on graphs* by
Wuchen Li and Hansol Park) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_00142.literalF151_not_conserves_hamiltonian`,
  `Papers.arxiv_2203_00142.literalF151_alpha_two_finite_time_hitting`: in-domain `θ(u) = (1-u)^2`
  counterexamples for arbitrary `κ : ℝ` (including `κ > 0`) showing literal `\eqref{F-15-1}` fails
  to conserve `twoPointHamiltonian` and hits `r = 1` in finite time.
* `Papers.arxiv_2203_00142.twoPointSecondOrder_pow_two_nonvacuity`,
  `Papers.arxiv_2203_00142.twoPointSecondOrder_pow_gt_two_nonvacuity`,
  `Papers.arxiv_2203_00142.twoPointSecondOrderOn_pow_lt_two_nonvacuity`: ODE non-vacuity
  witnesses for all three Proposition 3.3 regimes with arbitrary coupling `κ : ℝ`.

## Source correspondence

- Source file: `perturbation_220301_.tex` (`arXiv:2203.00142v1`).
- Section 3.3 (, `\eqref{F-15-1}`–`\eqref{F-15-3}`, Proposition 3.3).
-/

public section

namespace Papers.arxiv_2203_00142

open Set Filter Topology
open scoped BigOperators

section LiteralF151Counterexamples

private lemma mvt_le_of_hasDerivAt_le {g g' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Ico a b, HasDerivAt g (g' t) t) (hcont_b : ContinuousWithinAt g (Iic b) b)
    (hub : ∀ t ∈ Ioo a b, g' t ≤ M) : g b - g a ≤ M * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hcont : ContinuousOn g (Icc a b) := fun t ht ↦ (eq_or_lt_of_le ht.2).elim
      (fun h ↦ by subst h; exact hcont_b.mono Icc_subset_Iic_self)
      (fun h ↦ (hd t ⟨ht.1, h⟩).continuousAt.continuousWithinAt)
    obtain ⟨c, hc, hceq⟩ :=
      exists_hasDerivAt_eq_slope g g' hlt hcont fun t ht ↦ hd t ⟨ht.1.le, ht.2⟩
    have h1 := mul_le_mul_of_nonneg_right (hceq.symm ▸ hub c hc) (sub_pos.mpr hlt).le
    rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at h1

private lemma mvt_ge_of_le_hasDerivAt {g g' : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Ico a b, HasDerivAt g (g' t) t) (hcont_b : ContinuousWithinAt g (Iic b) b)
    (hlb : ∀ t ∈ Ioo a b, m ≤ g' t) : m * (b - a) ≤ g b - g a := by
  have h := mvt_le_of_hasDerivAt_le (g := fun t ↦ -g t) (g' := fun t ↦ -g' t) (M := -m) hab
    (fun t ht ↦ (hd t ht).neg) hcont_b.neg (fun t ht ↦ neg_le_neg (hlb t ht))
  linarith

private lemma hasDerivAt_one_sub_rpow {α u : ℝ} (hu : u < 1) :
    HasDerivAt (fun x : ℝ ↦ (1 - x) ^ α) (-α * (1 - u) ^ (α - 1)) u :=
  (((hasDerivAt_id u).const_sub 1).rpow_const (p := α) (Or.inl (sub_pos.mpr hu).ne')).congr_deriv
    (by simp only [id_eq]; ring)

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).exp

private noncomputable def clampIcc (a b x : ℝ) : ℝ := max a (min b x)

private lemma clampIcc_mem_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    clampIcc a b x ∈ Icc a b :=
  ⟨le_max_left a _, max_le hab (min_le_left b x)⟩

private lemma clampIcc_eq_self {a b x : ℝ} (hx : x ∈ Icc a b) : clampIcc a b x = x := by
  rw [clampIcc, min_eq_right hx.2, max_eq_right hx.1]

private lemma abs_clampIcc_sub_le (a b x y : ℝ) :
    |clampIcc a b x - clampIcc a b y| ≤ |x - y| := by
  have hmin : ∀ c u v : ℝ, |min c u - min c v| ≤ |u - v| := fun c u v ↦
    abs_sub_le_iff.mpr
      ⟨by rcases le_total c u with hu | hu <;> rcases le_total c v with hv | hv <;>
            simp only [min_eq_left, min_eq_right, *] <;>
            linarith [le_abs_self (u - v), neg_le_abs (u - v)],
       by rcases le_total c u with hu | hu <;> rcases le_total c v with hv | hv <;>
            simp only [min_eq_left, min_eq_right, *] <;>
            linarith [le_abs_self (u - v), neg_le_abs (u - v)]⟩
  have hmax : ∀ c u v : ℝ, |max c u - max c v| ≤ |u - v| := fun c u v ↦
    abs_sub_le_iff.mpr
      ⟨by rcases le_total c u with hu | hu <;> rcases le_total c v with hv | hv <;>
            simp only [max_eq_left, max_eq_right, *] <;>
            linarith [le_abs_self (u - v), neg_le_abs (u - v)],
       by rcases le_total c u with hu | hu <;> rcases le_total c v with hv | hv <;>
            simp only [max_eq_left, max_eq_right, *] <;>
            linarith [le_abs_self (u - v), neg_le_abs (u - v)]⟩
  exact (hmax a (min b x) (min b y)).trans (hmin b x y)

private lemma exists_lip_rpow_Icc {c p : ℝ} (hc0 : 0 ≤ c) (hp : 0 < p) (hcp : c = 0 → 1 ≤ p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc c 1, ∀ y ∈ Icc c 1, |x ^ p - y ^ p| ≤ K * |x - y| := by
  let K : ℝ := if c = 0 then p else p * max 1 (c ^ (p - 1))
  have hK : 0 ≤ K := by dsimp [K]; split_ifs <;> positivity
  refine ⟨K, hK, fun x hx y hy ↦ ?_⟩
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (x ^ p), abs_sub_comm x]
    exact this y hy x hx (le_of_not_ge hxy)
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
      (fun t : ℝ ↦ p * t ^ (p - 1)) hlt
      (fun _ _ ↦ (Real.continuous_rpow_const hp.le).continuousAt.continuousWithinAt)
      (fun t ht ↦ ((hasDerivAt_id t).rpow_const (p := p)
        (Or.inl (hc0.trans_lt (hx.1.trans_lt ht.1)).ne')).congr_deriv (by simp))
    have hξ0 : 0 ≤ ξ := hc0.trans (hx.1.trans hξ.1.le)
    have hξ_le : ξ ^ (p - 1) ≤ if c = 0 then (1 : ℝ) else max 1 (c ^ (p - 1)) := by
      split_ifs with hc_eq
      · exact Real.rpow_le_one hξ0 (hξ.2.le.trans hy.2) (sub_nonneg.mpr (hcp hc_eq))
      · rcases le_total 1 p with hp1 | hp1
        · exact (Real.rpow_le_one hξ0 (hξ.2.le.trans hy.2) (sub_nonneg.mpr hp1)).trans
            (le_max_left _ _)
        · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_eq)
          exact (Real.rpow_le_rpow_of_nonpos hc_pos (hx.1.trans hξ.1.le)
            (sub_nonpos.mpr hp1)).trans (le_max_right _ _)
    have hdiff : y ^ p - x ^ p = (p * ξ ^ (p - 1)) * (y - x) := by
      have h := hξeq.symm
      rw [div_eq_iff (sub_pos.mpr hlt).ne'] at h
      exact h
    have hnn_d : 0 ≤ (p * ξ ^ (p - 1)) * (y - x) :=
      mul_nonneg (mul_nonneg hp.le (Real.rpow_nonneg hξ0 _)) (sub_pos.mpr hlt).le
    rw [abs_sub_comm, abs_of_nonneg (hdiff ▸ hnn_d), hdiff, abs_sub_comm x y,
      abs_of_pos (sub_pos.mpr hlt)]
    have hK_eq : p * (if c = 0 then (1 : ℝ) else max 1 (c ^ (p - 1))) = K := by
      dsimp [K]; split_ifs <;> ring
    calc p * ξ ^ (p - 1) * (y - x)
        ≤ (p * (if c = 0 then (1 : ℝ) else max 1 (c ^ (p - 1)))) * (y - x) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_le hp.le)
            (sub_pos.mpr hlt).le
      _ = K * (y - x) := by rw [hK_eq]

private lemma abs_sqrt_sub_le {m x y : ℝ} (hm : 0 < m) (hx : m ^ 2 ≤ x) (hy : m ^ 2 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ |x - y| / (2 * m) := by
  have hx_ge : m ≤ Real.sqrt x := (Real.sqrt_sq hm.le).symm.trans_le (Real.sqrt_le_sqrt hx)
  have hy_ge : m ≤ Real.sqrt y := (Real.sqrt_sq hm.le).symm.trans_le (Real.sqrt_le_sqrt hy)
  have hsum_pos : 0 < Real.sqrt x + Real.sqrt y := by linarith
  have hsum_ge : 2 * m ≤ Real.sqrt x + Real.sqrt y := by linarith
  have hsq : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = x - y := by
    have h1 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith [sq_nonneg m])
    have h2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt (by linarith [sq_nonneg m])
    nlinarith
  have habs : |Real.sqrt x - Real.sqrt y| * (Real.sqrt x + Real.sqrt y) = |x - y| := by
    rw [← abs_of_pos hsum_pos, ← abs_mul, hsq]
  calc |Real.sqrt x - Real.sqrt y|
      = |x - y| / (Real.sqrt x + Real.sqrt y) := by
        rw [← habs]; field_simp [hsum_pos.ne']
    _ ≤ |x - y| / (2 * m) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos two_pos hm) hsum_ge

private noncomputable def twoPointRadBody (κ α ω δ u : ℝ) : ℝ :=
  ω ^ 2 + κ ^ 2 * (2 * clampIcc 0 (1 - δ) u - 1) ^ 2 * (1 - clampIcc 0 (1 - δ) u) ^ α

private noncomputable def twoPointRad (κ α ω δ u : ℝ) : ℝ :=
  Real.sqrt (twoPointRadBody κ α ω δ u)

private lemma twoPointRadBody_ge (κ α ω δ u : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ < 1) :
    ω ^ 2 ≤ twoPointRadBody κ α ω δ u := by
  have hsub : 0 ≤ 1 - clampIcc 0 (1 - δ) u := by
    have hm := clampIcc_mem_Icc (sub_nonneg.mpr hδ.le) u
    linarith [hm.2]
  have hrpow : 0 ≤ (1 - clampIcc 0 (1 - δ) u) ^ α := Real.rpow_nonneg hsub α
  have hnn : 0 ≤ κ ^ 2 * (2 * clampIcc 0 (1 - δ) u - 1) ^ 2 *
      (1 - clampIcc 0 (1 - δ) u) ^ α := mul_nonneg (by positivity) hrpow
  dsimp [twoPointRadBody]; linarith

private lemma twoPointRad_ge (κ α ω δ u : ℝ) (hω : 0 < ω) (hδ0 : 0 ≤ δ) (hδ : δ < 1) :
    ω ≤ twoPointRad κ α ω δ u :=
  (Real.sqrt_sq hω.le).symm.trans_le (Real.sqrt_le_sqrt (twoPointRadBody_ge κ α ω δ u hδ0 hδ))

private lemma twoPointRad_le (κ α ω δ u : ℝ) (hα : 0 < α) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    twoPointRad κ α ω δ u ≤ Real.sqrt (ω ^ 2 + κ ^ 2) := by
  have hc := clampIcc_mem_Icc (sub_nonneg.mpr hδ1.le) u
  have hc1 : clampIcc 0 (1 - δ) u ≤ 1 := hc.2.trans (by linarith)
  have hsq : (2 * clampIcc 0 (1 - δ) u - 1) ^ 2 ≤ 1 := by nlinarith [hc.1, hc1]
  have hs0 : 0 ≤ 1 - clampIcc 0 (1 - δ) u := by linarith
  have hs1 : 1 - clampIcc 0 (1 - δ) u ≤ 1 := by linarith [hc.1]
  have hp_le : (1 - clampIcc 0 (1 - δ) u) ^ α ≤ 1 := Real.rpow_le_one hs0 hs1 hα.le
  have hp_nn : 0 ≤ (1 - clampIcc 0 (1 - δ) u) ^ α := Real.rpow_nonneg hs0 α
  have hprod : κ ^ 2 * (2 * clampIcc 0 (1 - δ) u - 1) ^ 2 * (1 - clampIcc 0 (1 - δ) u) ^ α ≤
      κ ^ 2 := by
    calc κ ^ 2 * (2 * clampIcc 0 (1 - δ) u - 1) ^ 2 * (1 - clampIcc 0 (1 - δ) u) ^ α
        ≤ (κ ^ 2 * 1) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq (sq_nonneg κ)) hp_le hp_nn (by positivity)
      _ = κ ^ 2 := by ring
  exact Real.sqrt_le_sqrt (by dsimp [twoPointRadBody]; linarith)

private lemma twoPointRad_eq_of_mem {κ α ω δ u : ℝ} (hu : u ∈ Icc 0 (1 - δ)) :
    twoPointRad κ α ω δ u = Real.sqrt (ω ^ 2 + κ ^ 2 * (2 * u - 1) ^ 2 * (1 - u) ^ α) := by
  rw [twoPointRad, twoPointRadBody, clampIcc_eq_self hu]

private lemma lipschitz_twoPointRad {κ α ω δ : ℝ} (hα : 0 < α) (hω : 0 < ω) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hδα : δ = 0 → 1 ≤ α) :
    ∃ K : NNReal, LipschitzWith K (twoPointRad κ α ω δ) := by
  obtain ⟨K₂, hK₂, hrpow⟩ := exists_lip_rpow_Icc hδ0 hα hδα
  let L : ℝ := κ ^ 2 * (4 + K₂) / (2 * ω)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨⟨L, hL⟩, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq]
  change |twoPointRad κ α ω δ u₁ - twoPointRad κ α ω δ u₂| ≤ L * |u₁ - u₂|
  let c₁ := clampIcc 0 (1 - δ) u₁
  let c₂ := clampIcc 0 (1 - δ) u₂
  let s₁ := 1 - c₁
  let s₂ := 1 - c₂
  have hc₁ := clampIcc_mem_Icc (sub_nonneg.mpr hδ1.le) u₁
  have hc₂ := clampIcc_mem_Icc (sub_nonneg.mpr hδ1.le) u₂
  have hs₁ : s₁ ∈ Icc δ 1 := ⟨by linarith [hc₁.2], by linarith [hc₁.1]⟩
  have hs₂ : s₂ ∈ Icc δ 1 := ⟨by linarith [hc₂.2], by linarith [hc₂.1]⟩
  have hc_sub : |c₁ - c₂| ≤ |u₁ - u₂| := abs_clampIcc_sub_le 0 (1 - δ) u₁ u₂
  have hs_sub : |s₁ - s₂| ≤ |u₁ - u₂| := by
    rw [show s₁ - s₂ = -(c₁ - c₂) by dsimp [s₁, s₂]; ring, abs_neg]; exact hc_sub
  have hg_bd : |(2 * c₂ - 1) ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hc₂.1, hc₂.2]
  have hg_sub : |(2 * c₁ - 1) ^ 2 - (2 * c₂ - 1) ^ 2| ≤ 4 * |u₁ - u₂| := by
    rw [show (2 * c₁ - 1) ^ 2 - (2 * c₂ - 1) ^ 2 = 4 * (c₁ + c₂ - 1) * (c₁ - c₂) by ring,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hmid : |c₁ + c₂ - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hc₁.1, hc₂.1],
      by linarith [hc₁.2, hc₂.2, hδ0]⟩
    calc 4 * |c₁ + c₂ - 1| * |c₁ - c₂| ≤ 4 * 1 * |u₁ - u₂| :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmid (by norm_num)) hc_sub (abs_nonneg _)
            (by norm_num)
      _ = 4 * |u₁ - u₂| := by ring
  have hs_bd : |s₁ ^ α| ≤ 1 := by
    have h0 : 0 ≤ s₁ := hδ0.trans hs₁.1
    rw [abs_of_nonneg (Real.rpow_nonneg h0 α)]
    exact Real.rpow_le_one h0 hs₁.2 hα.le
  have hs_pow : |s₁ ^ α - s₂ ^ α| ≤ K₂ * |u₁ - u₂| :=
    (hrpow s₁ hs₁ s₂ hs₂).trans (mul_le_mul_of_nonneg_left hs_sub hK₂)
  have hP_sub : |(2 * c₁ - 1) ^ 2 * s₁ ^ α - (2 * c₂ - 1) ^ 2 * s₂ ^ α| ≤
      (4 + K₂) * |u₁ - u₂| := by
    have hsplit : (2 * c₁ - 1) ^ 2 * s₁ ^ α - (2 * c₂ - 1) ^ 2 * s₂ ^ α =
        ((2 * c₁ - 1) ^ 2 - (2 * c₂ - 1) ^ 2) * s₁ ^ α +
          (2 * c₂ - 1) ^ 2 * (s₁ ^ α - s₂ ^ α) := by ring
    calc |(2 * c₁ - 1) ^ 2 * s₁ ^ α - (2 * c₂ - 1) ^ 2 * s₂ ^ α|
        ≤ |((2 * c₁ - 1) ^ 2 - (2 * c₂ - 1) ^ 2) * s₁ ^ α| +
            |(2 * c₂ - 1) ^ 2 * (s₁ ^ α - s₂ ^ α)| := by rw [hsplit]; exact abs_add_le _ _
      _ = |(2 * c₁ - 1) ^ 2 - (2 * c₂ - 1) ^ 2| * |s₁ ^ α| +
            |(2 * c₂ - 1) ^ 2| * |s₁ ^ α - s₂ ^ α| := by rw [abs_mul, abs_mul]
      _ ≤ (4 * |u₁ - u₂|) * 1 + 1 * (K₂ * |u₁ - u₂|) :=
          add_le_add (mul_le_mul hg_sub hs_bd (abs_nonneg _) (by positivity))
            (mul_le_mul hg_bd hs_pow (abs_nonneg _) zero_le_one)
      _ = (4 + K₂) * |u₁ - u₂| := by ring
  have hW_sub : |twoPointRadBody κ α ω δ u₁ - twoPointRadBody κ α ω δ u₂| ≤
      κ ^ 2 * (4 + K₂) * |u₁ - u₂| := by
    have heq : twoPointRadBody κ α ω δ u₁ - twoPointRadBody κ α ω δ u₂ =
        κ ^ 2 * ((2 * c₁ - 1) ^ 2 * s₁ ^ α - (2 * c₂ - 1) ^ 2 * s₂ ^ α) := by
      dsimp [twoPointRadBody, c₁, c₂, s₁, s₂]; ring
    rw [heq, abs_mul, abs_sq]
    calc κ ^ 2 * |(2 * c₁ - 1) ^ 2 * s₁ ^ α - (2 * c₂ - 1) ^ 2 * s₂ ^ α|
        ≤ κ ^ 2 * ((4 + K₂) * |u₁ - u₂|) := mul_le_mul_of_nonneg_left hP_sub (sq_nonneg κ)
      _ = κ ^ 2 * (4 + K₂) * |u₁ - u₂| := by ring
  have hrad_le := abs_sqrt_sub_le hω
    (twoPointRadBody_ge κ α ω δ u₁ hδ0 hδ1) (twoPointRadBody_ge κ α ω δ u₂ hδ0 hδ1)
  calc |twoPointRad κ α ω δ u₁ - twoPointRad κ α ω δ u₂|
      ≤ |twoPointRadBody κ α ω δ u₁ - twoPointRadBody κ α ω δ u₂| / (2 * ω) := hrad_le
    _ ≤ (κ ^ 2 * (4 + K₂) * |u₁ - u₂|) / (2 * ω) :=
        div_le_div_of_nonneg_right hW_sub (by positivity)
    _ = L * |u₁ - u₂| := by dsimp [L]; ring

private lemma exists_ode_solution {v : ℝ → ℝ} (hv : ∃ K : NNReal, LipschitzWith K v)
    (x₀ : ℝ) :
    ∃ (K : NNReal) (r : ℝ → ℝ),
      LipschitzWith K v ∧ r 0 = x₀ ∧ (∀ t : ℝ, HasDerivAt r (v (r t)) t) ∧ Continuous r :=
  let ⟨K, hK⟩ := hv
  ⟨K, ODE.globalSolution v hK x₀, hK, ODE.globalSolution_zero v hK x₀,
    ODE.hasDerivAt_globalSolution v hK x₀, ODE.continuous_globalSolution_apply v hK x₀⟩

private lemma exists_literalF151_counterexample (κ : ℝ) :
    let θ : ℝ → ℝ := fun u ↦ (1 - u) ^ 2
    ∃ T_star ∈ Ioc (0 : ℝ) 2, ∃ r S : ℝ → ℝ,
      (r 0 = 1 / 2 ∧ S 0 = 1 ∧ twoPointHamiltonian κ θ (r 0) (S 0) = 1 / 8 ∧
        0 < twoPointHamiltonian κ θ (r 0) (S 0)) ∧
      (∀ t ∈ Ico 0 T_star, r t ∈ Ioo 0 1) ∧
      (∀ t ∈ Ico 0 T_star, HasDerivAt r (S t * θ (r t)) t ∧
        HasDerivAt S (2 * κ ^ 2 * (2 * r t - 1) * θ (r t) -
          (S t ^ 2 - κ ^ 2 * (2 * r t - 1) ^ 2) * deriv θ (r t)) t) ∧
      (twoPointHamiltonian κ θ (r 0) (S 0) <
          twoPointHamiltonian κ θ (r (T_star / 2)) (S (T_star / 2)) ∧
        twoPointHamiltonian κ θ (r (T_star / 2)) (S (T_star / 2)) ≠
          twoPointHamiltonian κ θ (r 0) (S 0)) ∧
      (r T_star = 1 ∧ Tendsto r (𝓝[<] T_star) (𝓝 1)) := by
  intro θ
  obtain ⟨_, r, _, hr0, hr_d, hr_cont⟩ := exists_ode_solution
    (lipschitz_twoPointRad (κ := κ) (α := 4) (ω := 1 / 4) (δ := 0)
      (by norm_num) (by norm_num) le_rfl zero_lt_one fun _ ↦ by norm_num)
    (1 / 2)
  have hv_lb : ∀ u : ℝ, 1 / 4 ≤ twoPointRad κ 4 (1 / 4) 0 u :=
    fun u ↦ twoPointRad_ge κ 4 (1 / 4) 0 u (by norm_num) le_rfl zero_lt_one
  have hr_mono : StrictMono r := fun a b hab ↦ by
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope r (fun s ↦ twoPointRad κ 4 (1 / 4) 0 (r s))
      hab hr_cont.continuousOn fun s _ ↦ hr_d s
    have h1 := mul_pos (lt_of_lt_of_le (by norm_num) (hc.symm ▸ hv_lb (r c))) (sub_pos.mpr hab)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')] at h1; linarith
  have hr2 : 1 ≤ r 2 := by
    have h := mvt_ge_of_le_hasDerivAt (g := r)
      (g' := fun s ↦ twoPointRad κ 4 (1 / 4) 0 (r s)) (m := 1 / 4)
      (by norm_num : (0 : ℝ) ≤ 2) (fun s _ ↦ hr_d s) hr_cont.continuousAt.continuousWithinAt
      fun c _ ↦ hv_lb (r c)
    linarith
  obtain ⟨T_star, hT_mem, hT_eq⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 2 by norm_num)
    hr_cont.continuousOn ⟨by linarith, hr2⟩
  have hT_pos : 0 < T_star := lt_of_le_of_ne hT_mem.1 fun h0 ↦ by
    rw [← h0, hr0] at hT_eq; norm_num at hT_eq
  have hT_Ioc : T_star ∈ Ioc (0 : ℝ) 2 := ⟨hT_pos, hT_mem.2⟩
  have hr_Ioo : ∀ t ∈ Ico 0 T_star, r t ∈ Ioo 0 1 := fun t ht ↦
    ⟨by linarith [hr_mono.monotone ht.1], hT_eq ▸ hr_mono ht.2⟩
  let S : ℝ → ℝ := fun t ↦
    Real.sqrt (1 / 16 + κ ^ 2 * (2 * r t - 1) ^ 2 * (1 - r t) ^ 4) / (1 - r t) ^ 2
  have hS0 : S 0 = 1 := by
    have hsq16 : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp [S]; rw [hr0]; norm_num [hsq16]
  have hS_sq : ∀ t, r t < 1 →
      S t ^ 2 = 1 / (16 * (1 - r t) ^ 4) + κ ^ 2 * (2 * r t - 1) ^ 2 := fun t hlt ↦ by
    have h1ne : 1 - r t ≠ 0 := (sub_pos.mpr hlt).ne'
    have hrad_nn : 0 ≤ 1 / 16 + κ ^ 2 * (2 * r t - 1) ^ 2 * (1 - r t) ^ 4 := by positivity
    dsimp [S]; rw [div_pow, Real.sq_sqrt hrad_nn]
    field_simp [h1ne]
  have hH_val : ∀ t, r t < 1 → twoPointHamiltonian κ θ (r t) (S t) = 1 / (32 * (1 - r t) ^ 2) :=
    fun t hlt ↦ by
      have h1ne : 1 - r t ≠ 0 := (sub_pos.mpr hlt).ne'
      rw [twoPointHamiltonian_def, hS_sq t hlt]
      dsimp [θ]; field_simp [h1ne]; ring
  have hH0 : twoPointHamiltonian κ θ (r 0) (S 0) = 1 / 8 := by
    rw [hH_val 0 (by linarith), hr0]; norm_num
  have hsol : ∀ t ∈ Ico 0 T_star, HasDerivAt r (S t * θ (r t)) t ∧
      HasDerivAt S (2 * κ ^ 2 * (2 * r t - 1) * θ (r t) -
        (S t ^ 2 - κ ^ 2 * (2 * r t - 1) ^ 2) * deriv θ (r t)) t := fun t ht ↦ by
    have hmem := hr_Ioo t ht
    have h1pos : 0 < 1 - r t := sub_pos.mpr hmem.2
    have h1ne : 1 - r t ≠ 0 := h1pos.ne'
    have hr_mem : r t ∈ Icc (0 : ℝ) (1 - 0) := ⟨hmem.1.le, by linarith [hmem.2]⟩
    have hv_eq : twoPointRad κ 4 (1 / 4) 0 (r t) = S t * θ (r t) := by
      rw [twoPointRad_eq_of_mem hr_mem, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      have hsq : (1 / 4 : ℝ) ^ 2 = 1 / 16 := by norm_num
      dsimp [S, θ]; rw [hsq]; field_simp [h1ne]
    have hr_d' : HasDerivAt r (S t * θ (r t)) t := (hr_d t).congr_deriv hv_eq
    have hrad_pos : 0 < 1 / 16 + κ ^ 2 * (2 * r t - 1) ^ 2 * (1 - r t) ^ 4 := by positivity
    have hr_diff : DifferentiableAt ℝ r t := hr_d'.differentiableAt
    have hrad_diff : DifferentiableAt ℝ
        (fun s ↦ 1 / 16 + κ ^ 2 * (2 * r s - 1) ^ 2 * (1 - r s) ^ 4) t :=
      (((((hr_diff.const_mul 2).sub_const 1).fun_pow 2).const_mul (κ ^ 2)).fun_mul
        ((differentiableAt_const (1 : ℝ) |>.fun_sub hr_diff).fun_pow 4)).const_add (1 / 16)
    have hS_diff : DifferentiableAt ℝ S t :=
      (hrad_diff.sqrt hrad_pos.ne').div
        ((differentiableAt_const (1 : ℝ) |>.fun_sub hr_diff).fun_pow 2) (pow_ne_zero 2 h1ne)
    have hS_pos : 0 < S t := div_pos (Real.sqrt_pos.mpr hrad_pos) (pow_pos h1pos 2)
    have hS_sq_d : HasDerivAt (fun s ↦ S s ^ 2) (2 * S t * deriv S t) t :=
      (hS_diff.hasDerivAt.fun_pow 2).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    let Q : ℝ → ℝ := fun s ↦ (1 / 16 : ℝ) * ((1 - r s) ^ 4)⁻¹ + κ ^ 2 * (2 * r s - 1) ^ 2
    have hpow4 : HasDerivAt (fun s ↦ (1 - r s) ^ 4)
        (-4 * (1 - r t) ^ 3 * (S t * θ (r t))) t :=
      ((hr_d'.const_sub 1).fun_pow 4).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    have hinv : HasDerivAt (fun s ↦ ((1 - r s) ^ 4)⁻¹)
        (-(-4 * (1 - r t) ^ 3 * (S t * θ (r t))) / ((1 - r t) ^ 4) ^ 2) t :=
      hpow4.inv (pow_ne_zero 4 h1ne)
    have hquad : HasDerivAt (fun s ↦ κ ^ 2 * (2 * r s - 1) ^ 2)
        (4 * κ ^ 2 * (2 * r t - 1) * (S t * θ (r t))) t :=
      ((((hr_d'.const_mul 2).sub_const 1).fun_pow 2).const_mul (κ ^ 2)).congr_deriv
        (by simp only [Nat.cast_ofNat]; ring)
    have hQ_d : HasDerivAt Q
        ((1 / 16 : ℝ) * (-(-4 * (1 - r t) ^ 3 * (S t * θ (r t))) / ((1 - r t) ^ 4) ^ 2) +
          4 * κ ^ 2 * (2 * r t - 1) * (S t * θ (r t))) t :=
      (hinv.const_mul (1 / 16 : ℝ)).fun_add hquad
    have hev : (fun s ↦ S s ^ 2) =ᶠ[𝓝 t] Q := by
      filter_upwards [hr_cont.continuousAt.eventually (isOpen_Iio.mem_nhds hmem.2)] with s hs
      dsimp [Q]; rw [hS_sq s hs, one_div, mul_inv]; ring
    have huniq := hS_sq_d.unique (hQ_d.congr_of_eventuallyEq hev)
    have hθ_d : deriv θ (r t) = -2 * (1 - r t) :=
      ((((hasDerivAt_id (r t)).const_sub 1).fun_pow 2).congr_deriv (by simp)).deriv
    have hdiff_sq : S t ^ 2 - κ ^ 2 * (2 * r t - 1) ^ 2 = 1 / (16 * (1 - r t) ^ 4) := by
      rw [hS_sq t hmem.2]; ring
    have hcalc : 2 * S t * deriv S t =
        2 * S t * (2 * κ ^ 2 * (2 * r t - 1) * θ (r t) -
          (S t ^ 2 - κ ^ 2 * (2 * r t - 1) ^ 2) * deriv θ (r t)) := by
      rw [huniq, hθ_d, hdiff_sq]; dsimp [θ]; field_simp [h1ne]; ring
    have hderiv_S : deriv S t = 2 * κ ^ 2 * (2 * r t - 1) * θ (r t) -
        (S t ^ 2 - κ ^ 2 * (2 * r t - 1) ^ 2) * deriv θ (r t) :=
      mul_left_cancel₀ (mul_ne_zero two_ne_zero hS_pos.ne') hcalc
    exact ⟨hr_d', hS_diff.hasDerivAt.congr_deriv hderiv_S⟩
  have ht1_lt : r (T_star / 2) < 1 := hT_eq ▸ hr_mono (by linarith)
  have ht1_gt : 1 / 2 < r (T_star / 2) := hr0 ▸ hr_mono (by linarith)
  have hH_lt : twoPointHamiltonian κ θ (r 0) (S 0) <
      twoPointHamiltonian κ θ (r (T_star / 2)) (S (T_star / 2)) := by
    rw [hH0, hH_val (T_star / 2) ht1_lt]
    have hpos1 : 0 < 1 - r (T_star / 2) := sub_pos.mpr ht1_lt
    have hden_pos : 0 < 32 * (1 - r (T_star / 2)) ^ 2 := by positivity
    have hden_lt : 32 * (1 - r (T_star / 2)) ^ 2 < 8 := by nlinarith
    rw [lt_div_iff₀ hden_pos]; linarith
  have htend : Tendsto r (𝓝[<] T_star) (𝓝 1) := by
    simpa [hT_eq] using
      hr_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] T_star ≤ 𝓝 T_star)
  exact ⟨T_star, hT_Ioc, r, S, ⟨hr0, hS0, hH0, by linarith⟩, hr_Ioo, hsol,
    ⟨hH_lt, hH_lt.ne'⟩, hT_eq, htend⟩

/-- Counterexample for positive Kuramoto coupling `κ > 0` with `θ(u) = (1 - u)^2` and
`r(t) ∈ (0, 1)` on `[0, T_*]` (`T_* ∈ (0, 2]`), showing literal `\eqref{F-15-1}` fails to conserve
`twoPointHamiltonian`. -/
theorem literalF151_not_conserves_hamiltonian (κ : ℝ) :
    let θ : ℝ → ℝ := fun u ↦ (1 - u) ^ 2
    ∃ T_star ∈ Ioc (0 : ℝ) 2, ∃ t₁ ∈ Ioo 0 T_star, ∃ r S : ℝ → ℝ,
      r 0 = 1 / 2 ∧ S 0 = 1 ∧
      (∀ t ∈ Ico 0 T_star, r t ∈ Ioo 0 1) ∧
      (∀ t ∈ Ico 0 T_star, HasDerivAt r (S t * θ (r t)) t ∧
        HasDerivAt S (2 * κ ^ 2 * (2 * r t - 1) * θ (r t) -
          (S t ^ 2 - κ ^ 2 * (2 * r t - 1) ^ 2) * deriv θ (r t)) t) ∧
      twoPointHamiltonian κ θ (r t₁) (S t₁) ≠ twoPointHamiltonian κ θ (r 0) (S 0) := by
  intro θ
  obtain ⟨T_star, hT, r, S, ⟨hr0, hS0, _⟩, hr_Ioo, hsol, ⟨_, hneq⟩, _⟩ :=
    exists_literalF151_counterexample κ
  exact ⟨T_star, hT, T_star / 2, ⟨half_pos hT.1, half_lt_self hT.1⟩,
    r, S, hr0, hS0, hr_Ioo, hsol, hneq⟩

/-- **Section 3.3 `\eqref{F-15-1}` Erratum Counterexample (`α = 2`)**: for any `κ > 0`,
`θ(u) = (1 - u)^2`, `r(0) = 1/2`, `S(0) = 1`:
1. There exist `T_* ∈ (0, 2]` and `(r, S)` solving literal `\eqref{F-15-1}` on `Ico 0 T_*` with
   `r(t) ∈ (0, 1)`, `H₀ = 1/8 > 0`, failing to conserve `H` at `T_* / 2`, and hitting `r(T_*) = 1`
   with `lim_{t → T_*⁻} r(t) = 1`.
2. Any global solution `(r', S')` of `SolvesTwoPointLiteralF151 κ θ r' S'` with `r' 0 = 1/2` and
   `0 < S' 0` reaches `r' T = 1` at some `T ∈ (0, 2 / S' 0]`, contradicting `\eqref{F-15-3}`'s
   exponential decay. -/
theorem literalF151_alpha_two_finite_time_hitting (κ : ℝ) :
    let θ : ℝ → ℝ := fun u ↦ (1 - u) ^ 2
    (∃ T_star ∈ Ioc (0 : ℝ) 2, ∃ r S : ℝ → ℝ,
      (r 0 = 1 / 2 ∧ S 0 = 1 ∧ twoPointHamiltonian κ θ (r 0) (S 0) = 1 / 8 ∧
        0 < twoPointHamiltonian κ θ (r 0) (S 0)) ∧
      (∀ t ∈ Ico 0 T_star, r t ∈ Ioo 0 1) ∧
      (∀ t ∈ Ico 0 T_star, HasDerivAt r (S t * θ (r t)) t ∧
        HasDerivAt S (2 * κ ^ 2 * (2 * r t - 1) * θ (r t) -
          (S t ^ 2 - κ ^ 2 * (2 * r t - 1) ^ 2) * deriv θ (r t)) t) ∧
      (twoPointHamiltonian κ θ (r 0) (S 0) <
          twoPointHamiltonian κ θ (r (T_star / 2)) (S (T_star / 2)) ∧
        twoPointHamiltonian κ θ (r (T_star / 2)) (S (T_star / 2)) ≠
          twoPointHamiltonian κ θ (r 0) (S 0)) ∧
      (r T_star = 1 ∧ Tendsto r (𝓝[<] T_star) (𝓝 1))) ∧
    (∀ r' S', SolvesTwoPointLiteralF151 κ θ r' S' → r' 0 = 1 / 2 → 0 < S' 0 →
      ∃ T ∈ Ioc 0 (2 / S' 0), r' T = 1) := by
  intro θ
  refine ⟨exists_literalF151_counterexample κ, fun r' S' hsol hr'0 hS'0 ↦ ?_⟩
  have hθ_diff : ∀ u : ℝ, DifferentiableAt ℝ θ u :=
    fun u ↦ (differentiableAt_const (1 : ℝ) |>.fun_sub differentiableAt_id).fun_pow 2
  have hinv := (literalF151_hamiltonian_deriv_and_invariant hsol fun t _ ↦ hθ_diff (r' t)).2
  have hsq_ge : ∀ t ≥ 0, (S' 0 / 4) ^ 2 ≤ (S' t * θ (r' t)) ^ 2 := fun t ht ↦ by
    have h0 : θ (r' 0) ^ 2 * (S' 0 ^ 2 - κ ^ 2 * (2 * r' 0 - 1) ^ 2) = (S' 0 / 4) ^ 2 := by
      rw [hr'0]; dsimp [θ]; ring
    have h1 := hinv t ht
    rw [h0] at h1
    have hnn : 0 ≤ κ ^ 2 * (2 * r' t - 1) ^ 2 * θ (r' t) ^ 2 := by positivity
    nlinarith [show (S' t * θ (r' t)) ^ 2 =
      θ (r' t) ^ 2 * (S' t ^ 2 - κ ^ 2 * (2 * r' t - 1) ^ 2) +
        κ ^ 2 * (2 * r' t - 1) ^ 2 * θ (r' t) ^ 2 by ring]
  have hf_cont : ContinuousOn (fun s ↦ S' s * θ (r' s)) (Ici 0) := fun s hs ↦
    ((hsol.deriv_S s hs).continuousAt.continuousWithinAt).mul
      ((hθ_diff (r' s)).continuousAt.comp (hsol.deriv_r s hs).continuousAt).continuousWithinAt
  have hf0 : S' 0 * θ (r' 0) = S' 0 / 4 := by rw [hr'0]; dsimp [θ]; ring
  have hge : ∀ t ≥ 0, S' 0 / 4 ≤ S' t * θ (r' t) := fun t ht ↦ by
    by_contra hlt
    have hneg : S' t * θ (r' t) ≤ -(S' 0 / 4) := by nlinarith [hsq_ge t ht, not_le.mp hlt]
    have h0mem : (0 : ℝ) ∈ Icc (S' t * θ (r' t)) (S' 0 * θ (r' 0)) := by
      rw [hf0]; exact ⟨by linarith, by linarith⟩
    obtain ⟨c, hc, hc0⟩ :=
      intermediate_value_Icc' ht (hf_cont.mono Icc_subset_Ici_self) h0mem
    have h2 := hsq_ge c hc.1
    dsimp only at hc0; rw [hc0] at h2; nlinarith [hS'0]
  let Tup : ℝ := 2 / S' 0
  have hTup_pos : 0 < Tup := div_pos two_pos hS'0
  have hr_up : 1 ≤ r' Tup := by
    have hm := mvt_ge_of_le_hasDerivAt (g := r') (g' := fun s ↦ S' s * θ (r' s)) hTup_pos.le
      (fun s hs ↦ hsol.deriv_r s hs.1)
      (hsol.deriv_r Tup hTup_pos.le).continuousAt.continuousWithinAt
      fun c hc ↦ hge c hc.1.le
    have hprod : (S' 0 / 4) * Tup = 1 / 2 := by dsimp [Tup]; field_simp [hS'0.ne']; ring
    linarith
  have hr'_cont : ContinuousOn r' (Icc 0 Tup) :=
    fun s hs ↦ (hsol.deriv_r s hs.1).continuousAt.continuousWithinAt
  obtain ⟨T, hT_mem, hT_eq⟩ := intermediate_value_Icc hTup_pos.le hr'_cont
    ⟨by linarith, hr_up⟩
  exact ⟨T, ⟨lt_of_le_of_ne hT_mem.1 fun h0 ↦ by rw [← h0, hr'0] at hT_eq; norm_num at hT_eq,
    hT_mem.2⟩, hT_eq⟩


end LiteralF151Counterexamples

section NonvacuityWitnesses

private noncomputable def twoPointVec (κ α ω δ u : ℝ) : ℝ :=
  (1 - clampIcc 0 (1 - δ) u) ^ (α / 2) * twoPointRad κ α ω δ u

private lemma twoPointVec_nonneg {κ α ω δ u : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hω : 0 < ω) :
    0 ≤ twoPointVec κ α ω δ u := by
  have hm := clampIcc_mem_Icc (sub_nonneg.mpr hδ1.le) u
  exact mul_nonneg (Real.rpow_nonneg (by linarith [hm.2]) _)
    (hω.le.trans (twoPointRad_ge κ α ω δ u hω hδ0 hδ1))

private lemma twoPointVec_le {κ α ω δ u : ℝ} (hα : 0 < α) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    twoPointVec κ α ω δ u ≤ Real.sqrt (ω ^ 2 + κ ^ 2) := by
  have hc := clampIcc_mem_Icc (sub_nonneg.mpr hδ1.le) u
  have hs0 : 0 ≤ 1 - clampIcc 0 (1 - δ) u := by linarith [hc.2]
  have hs1 : 1 - clampIcc 0 (1 - δ) u ≤ 1 := by linarith [hc.1]
  have hp_le : (1 - clampIcc 0 (1 - δ) u) ^ (α / 2) ≤ 1 :=
    Real.rpow_le_one hs0 hs1 (half_pos hα).le
  have hrad_le := twoPointRad_le κ α ω δ u hα hδ0 hδ1
  have hrad_nn : 0 ≤ twoPointRad κ α ω δ u :=
    Real.sqrt_nonneg _
  calc twoPointVec κ α ω δ u
      ≤ 1 * Real.sqrt (ω ^ 2 + κ ^ 2) :=
        mul_le_mul hp_le hrad_le hrad_nn zero_le_one
    _ = Real.sqrt (ω ^ 2 + κ ^ 2) := one_mul _

private lemma twoPointVec_one_zero {κ α ω : ℝ} (hα : 0 < α) :
    twoPointVec κ α ω 0 1 = 0 := by
  have h1 : clampIcc 0 (1 - (0 : ℝ)) 1 = 1 :=
    clampIcc_eq_self ⟨zero_le_one, by linarith⟩
  dsimp [twoPointVec]
  rw [h1, sub_self, Real.zero_rpow (half_pos hα).ne', zero_mul]

private lemma lipschitz_twoPointVec {κ α ω δ : ℝ} (hα : 0 < α) (hω : 0 < ω) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hδα : δ = 0 → 2 ≤ α) :
    ∃ K : NNReal, LipschitzWith K (twoPointVec κ α ω δ) := by
  have hδα1 : δ = 0 → 1 ≤ α := fun h ↦ by linarith [hδα h]
  have hδα_half : δ = 0 → 1 ≤ α / 2 := fun h ↦ by linarith [hδα h]
  obtain ⟨K₁, hK₁, hrpow⟩ := exists_lip_rpow_Icc hδ0 (half_pos hα) hδα_half
  obtain ⟨Krad, hKrad⟩ := lipschitz_twoPointRad (κ := κ) hα hω hδ0 hδ1 hδα1
  let M : ℝ := Real.sqrt (ω ^ 2 + κ ^ 2)
  let L : ℝ := M * K₁ + (Krad : ℝ)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨⟨L, hL⟩, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq]
  change |twoPointVec κ α ω δ u₁ - twoPointVec κ α ω δ u₂| ≤ L * |u₁ - u₂|
  let c₁ := clampIcc 0 (1 - δ) u₁
  let c₂ := clampIcc 0 (1 - δ) u₂
  let s₁ := 1 - c₁
  let s₂ := 1 - c₂
  have hc₁ := clampIcc_mem_Icc (sub_nonneg.mpr hδ1.le) u₁
  have hc₂ := clampIcc_mem_Icc (sub_nonneg.mpr hδ1.le) u₂
  have hs₁ : s₁ ∈ Icc δ 1 := ⟨by linarith [hc₁.2], by linarith [hc₁.1]⟩
  have hs₂ : s₂ ∈ Icc δ 1 := ⟨by linarith [hc₂.2], by linarith [hc₂.1]⟩
  have hs_sub : |s₁ - s₂| ≤ |u₁ - u₂| := by
    rw [show s₁ - s₂ = -(c₁ - c₂) by dsimp [s₁, s₂]; ring, abs_neg]
    exact abs_clampIcc_sub_le 0 (1 - δ) u₁ u₂
  have hp_sub : |s₁ ^ (α / 2) - s₂ ^ (α / 2)| ≤ K₁ * |u₁ - u₂| :=
    (hrpow s₁ hs₁ s₂ hs₂).trans (mul_le_mul_of_nonneg_left hs_sub hK₁)
  have hp_bd : |s₂ ^ (α / 2)| ≤ 1 := by
    have h0 : 0 ≤ s₂ := hδ0.trans hs₂.1
    rw [abs_of_nonneg (Real.rpow_nonneg h0 _)]
    exact Real.rpow_le_one h0 hs₂.2 (half_pos hα).le
  have hrad_bd : |twoPointRad κ α ω δ u₁| ≤ M := by
    rw [abs_of_nonneg (hω.le.trans (twoPointRad_ge κ α ω δ u₁ hω hδ0 hδ1))]
    exact twoPointRad_le κ α ω δ u₁ hα hδ0 hδ1
  have hrad_sub : |twoPointRad κ α ω δ u₁ - twoPointRad κ α ω δ u₂| ≤
      (Krad : ℝ) * |u₁ - u₂| := by
    simpa only [Real.dist_eq] using hKrad.dist_le_mul u₁ u₂
  have hsplit : twoPointVec κ α ω δ u₁ - twoPointVec κ α ω δ u₂ =
      (s₁ ^ (α / 2) - s₂ ^ (α / 2)) * twoPointRad κ α ω δ u₁ +
        s₂ ^ (α / 2) * (twoPointRad κ α ω δ u₁ - twoPointRad κ α ω δ u₂) := by
    dsimp [twoPointVec, s₁, s₂, c₁, c₂]; ring
  calc |twoPointVec κ α ω δ u₁ - twoPointVec κ α ω δ u₂|
      ≤ |(s₁ ^ (α / 2) - s₂ ^ (α / 2)) * twoPointRad κ α ω δ u₁| +
          |s₂ ^ (α / 2) * (twoPointRad κ α ω δ u₁ - twoPointRad κ α ω δ u₂)| := by
          rw [hsplit]; exact abs_add_le _ _
    _ = |s₁ ^ (α / 2) - s₂ ^ (α / 2)| * |twoPointRad κ α ω δ u₁| +
          |s₂ ^ (α / 2)| * |twoPointRad κ α ω δ u₁ - twoPointRad κ α ω δ u₂| := by
          rw [abs_mul, abs_mul]
    _ ≤ (K₁ * |u₁ - u₂|) * M + 1 * ((Krad : ℝ) * |u₁ - u₂|) :=
        add_le_add (mul_le_mul hp_sub hrad_bd (abs_nonneg _) (by positivity))
          (mul_le_mul hp_bd hrad_sub (abs_nonneg _) zero_le_one)
    _ = L * |u₁ - u₂| := by dsimp [L]; ring

private noncomputable def twoPointS (κ α ω : ℝ) (r : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (ω ^ 2 + κ ^ 2 * (2 * r t - 1) ^ 2 * (1 - r t) ^ α) / (1 - r t) ^ (α / 2)

private lemma twoPointS_pos {κ α ω : ℝ} (hω : 0 < ω) {r : ℝ → ℝ} {t : ℝ} (hlt : r t < 1) :
    0 < twoPointS κ α ω r t := by
  have hu := sub_pos.mpr hlt
  have hrad : 0 < ω ^ 2 + κ ^ 2 * (2 * r t - 1) ^ 2 * (1 - r t) ^ α :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hω)
      (mul_nonneg (by positivity) (Real.rpow_nonneg hu.le α))
  exact div_pos (Real.sqrt_pos.mpr hrad) (Real.rpow_pos_of_pos hu _)

private lemma twoPointS_sq {κ α ω : ℝ} {r : ℝ → ℝ} {t : ℝ} (hlt : r t < 1) :
    twoPointS κ α ω r t ^ 2 = ω ^ 2 * (1 - r t) ^ (-α) + κ ^ 2 * (2 * r t - 1) ^ 2 := by
  have hu := sub_pos.mpr hlt
  have hrad_nn : 0 ≤ ω ^ 2 + κ ^ 2 * (2 * r t - 1) ^ 2 * (1 - r t) ^ α :=
    add_nonneg (sq_nonneg ω) (mul_nonneg (by positivity) (Real.rpow_nonneg hu.le α))
  have hpow_sq : ((1 - r t) ^ (α / 2)) ^ 2 = (1 - r t) ^ α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]; ring_nf
  have hpow_ne : (1 - r t) ^ α ≠ 0 := (Real.rpow_pos_of_pos hu α).ne'
  rw [twoPointS, div_pow, Real.sq_sqrt hrad_nn, hpow_sq, add_div,
    mul_div_cancel_right₀ _ hpow_ne, Real.rpow_neg hu.le, div_eq_mul_inv]

private lemma twoPointHamiltonian_twoPointS {κ α ω : ℝ} {r : ℝ → ℝ} {t : ℝ} (hlt : r t < 1) :
    twoPointHamiltonian κ (fun u ↦ (1 - u) ^ α) (r t) (twoPointS κ α ω r t) = ω ^ 2 / 2 := by
  have hu := sub_pos.mpr hlt
  have hpow_ne : (1 - r t) ^ α ≠ 0 := (Real.rpow_pos_of_pos hu α).ne'
  rw [twoPointHamiltonian_def, twoPointS_sq hlt, Real.rpow_neg hu.le]
  field_simp [hpow_ne]; ring

private lemma twoPointVec_eq_twoPointS_mul {κ α ω δ : ℝ} {r : ℝ → ℝ} {t : ℝ}
    (hr_mem : r t ∈ Icc 0 (1 - δ)) (hlt : r t < 1) :
    twoPointVec κ α ω δ (r t) = twoPointS κ α ω r t * (1 - r t) ^ α := by
  have hu := sub_pos.mpr hlt
  have hpow_mul : (1 - r t) ^ (α / 2) * (1 - r t) ^ (α / 2) = (1 - r t) ^ α := by
    rw [← Real.rpow_add hu]; ring_nf
  have hpow_ne : (1 - r t) ^ (α / 2) ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
  rw [twoPointVec, clampIcc_eq_self hr_mem, twoPointRad_eq_of_mem hr_mem, twoPointS]
  calc (1 - r t) ^ (α / 2) *
        Real.sqrt (ω ^ 2 + κ ^ 2 * (2 * r t - 1) ^ 2 * (1 - r t) ^ α)
      = (Real.sqrt (ω ^ 2 + κ ^ 2 * (2 * r t - 1) ^ 2 * (1 - r t) ^ α) /
          (1 - r t) ^ (α / 2)) * ((1 - r t) ^ (α / 2) * (1 - r t) ^ (α / 2)) := by
        field_simp [hpow_ne]
    _ = _ := by rw [hpow_mul]

private lemma hasDerivAt_twoPoint_S_from_r {κ α ω : ℝ} (hω : 0 < ω) {r S : ℝ → ℝ} {t : ℝ}
    (hrt1 : r t < 1) (hS_eq : ∀ s, r s < 1 → S s = twoPointS κ α ω r s)
    (hS_sq_eq : ∀ s, r s < 1 →
      S s ^ 2 = ω ^ 2 * (1 - r s) ^ (-α) + κ ^ 2 * (2 * r s - 1) ^ 2)
    (hS_pos : 0 < S t) (hr_d : HasDerivAt r (S t * (1 - r t) ^ α) t) :
    let θ : ℝ → ℝ := fun u ↦ (1 - u) ^ α
    HasDerivAt S
      (2 * κ ^ 2 * (2 * r t - 1) * θ (r t) -
        (1 / 2 : ℝ) * (S t ^ 2 - κ ^ 2 * (2 * r t - 1) ^ 2) * deriv θ (r t)) t := by
  intro θ
  have hu : 0 < 1 - r t := sub_pos.mpr hrt1
  have hr_diff : DifferentiableAt ℝ r t := hr_d.differentiableAt
  have h1sub_d : HasDerivAt (fun s ↦ 1 - r s) (-(S t * θ (r t))) t := hr_d.const_sub 1
  have hpow1_diff : DifferentiableAt ℝ (fun s ↦ (1 - r s) ^ α) t :=
    (h1sub_d.rpow_const (Or.inl hu.ne')).differentiableAt
  have hpow2_diff : DifferentiableAt ℝ (fun s ↦ (1 - r s) ^ (α / 2)) t :=
    (h1sub_d.rpow_const (Or.inl hu.ne')).differentiableAt
  have hrad_pos : 0 < ω ^ 2 + κ ^ 2 * (2 * r t - 1) ^ 2 * (1 - r t) ^ α :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hω)
      (mul_nonneg (by positivity) (Real.rpow_nonneg hu.le α))
  have hrad_diff : DifferentiableAt ℝ
      (fun s ↦ ω ^ 2 + κ ^ 2 * (2 * r s - 1) ^ 2 * (1 - r s) ^ α) t :=
    (((((hr_diff.const_mul 2).sub_const 1).fun_pow 2).const_mul (κ ^ 2)).fun_mul
      hpow1_diff).const_add (ω ^ 2)
  have hS0_diff : DifferentiableAt ℝ (twoPointS κ α ω r) t :=
    (hrad_diff.sqrt hrad_pos.ne').div hpow2_diff (Real.rpow_pos_of_pos hu _).ne'
  have hnhds : {s | r s < 1} ∈ 𝓝 t :=
    hr_diff.continuousAt.eventually (isOpen_Iio.mem_nhds hrt1)
  have hS_diff : DifferentiableAt ℝ S t :=
    hS0_diff.congr_of_eventuallyEq (Eventually.mono hnhds fun s hs ↦ hS_eq s hs)
  have hS_sq_d : HasDerivAt (fun s ↦ S s ^ 2) (2 * S t * deriv S t) t :=
    (hS_diff.hasDerivAt.fun_pow 2).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
  let Q : ℝ → ℝ := fun s ↦ ω ^ 2 * (1 - r s) ^ (-α) + κ ^ 2 * (2 * r s - 1) ^ 2
  have hpow_neg_d : HasDerivAt (fun s ↦ (1 - r s) ^ (-α))
      ((-α) * (1 - r t) ^ (-α - 1) * (-(S t * θ (r t)))) t :=
    (h1sub_d.rpow_const (Or.inl hu.ne')).congr_deriv (by ring)
  have hquad_d : HasDerivAt (fun s ↦ κ ^ 2 * (2 * r s - 1) ^ 2)
      (4 * κ ^ 2 * (2 * r t - 1) * (S t * θ (r t))) t :=
    ((((hr_d.const_mul 2).sub_const 1).fun_pow 2).const_mul (κ ^ 2)).congr_deriv
      (by simp only [Nat.cast_ofNat]; ring)
  have hQ_d : HasDerivAt Q
      (ω ^ 2 * ((-α) * (1 - r t) ^ (-α - 1) * (-(S t * θ (r t)))) +
        4 * κ ^ 2 * (2 * r t - 1) * (S t * θ (r t))) t :=
    (hpow_neg_d.const_mul (ω ^ 2)).fun_add hquad_d
  have hev : (fun s ↦ S s ^ 2) =ᶠ[𝓝 t] Q :=
    Eventually.mono hnhds fun s hs ↦ hS_sq_eq s hs
  have huniq := hS_sq_d.unique (hQ_d.congr_of_eventuallyEq hev)
  have hω_sq : ω ^ 2 = (S t ^ 2 - κ ^ 2 * (2 * r t - 1) ^ 2) * (1 - r t) ^ α := by
    have h1 := hS_sq_eq t hrt1
    rw [Real.rpow_neg hu.le] at h1
    have hne : (1 - r t) ^ α ≠ 0 := (Real.rpow_pos_of_pos hu α).ne'
    field_simp [hne] at h1 ⊢; linarith
  have hexp_comb :
      (1 - r t) ^ α * (1 - r t) ^ (-α - 1) * (1 - r t) ^ α = (1 - r t) ^ (α - 1) := by
    rw [← Real.rpow_add hu, ← Real.rpow_add hu]; congr 1; ring
  have hθ_d : deriv θ (r t) = -α * (1 - r t) ^ (α - 1) := (hasDerivAt_one_sub_rpow hrt1).deriv
  have hterm1 : ω ^ 2 * ((-α) * (1 - r t) ^ (-α - 1) * (-(S t * θ (r t)))) =
      2 * S t * (-(1 / 2 : ℝ) * (S t ^ 2 - κ ^ 2 * (2 * r t - 1) ^ 2) * deriv θ (r t)) := by
    rw [hω_sq, hθ_d]
    calc ((S t ^ 2 - κ ^ 2 * (2 * r t - 1) ^ 2) * (1 - r t) ^ α) *
          ((-α) * (1 - r t) ^ (-α - 1) * -(S t * (1 - r t) ^ α))
        = S t * (S t ^ 2 - κ ^ 2 * (2 * r t - 1) ^ 2) * α *
            ((1 - r t) ^ α * (1 - r t) ^ (-α - 1) * (1 - r t) ^ α) := by ring
      _ = S t * (S t ^ 2 - κ ^ 2 * (2 * r t - 1) ^ 2) * α * (1 - r t) ^ (α - 1) := by
            rw [hexp_comb]
      _ = 2 * S t *
            (-(1 / 2 : ℝ) * (S t ^ 2 - κ ^ 2 * (2 * r t - 1) ^ 2) *
              (-α * (1 - r t) ^ (α - 1))) := by ring
  have hcalc : 2 * S t * deriv S t =
      2 * S t * (2 * κ ^ 2 * (2 * r t - 1) * θ (r t) -
        (1 / 2 : ℝ) * (S t ^ 2 - κ ^ 2 * (2 * r t - 1) ^ 2) * deriv θ (r t)) := by
    rw [huniq, hterm1]; ring
  have hderiv_S : deriv S t = 2 * κ ^ 2 * (2 * r t - 1) * θ (r t) -
      (1 / 2 : ℝ) * (S t ^ 2 - κ ^ 2 * (2 * r t - 1) ^ 2) * deriv θ (r t) :=
    mul_left_cancel₀ (mul_ne_zero two_ne_zero hS_pos.ne') hcalc
  exact hS_diff.hasDerivAt.congr_deriv hderiv_S

private lemma exists_twoPointSecondOrder_rpow {κ α r₀ ω : ℝ} (hα : 2 ≤ α)
    (hr₀ : r₀ ∈ Ioo 0 1) (hω : 0 < ω) :
    let θ : ℝ → ℝ := fun u ↦ (1 - u) ^ α
    ∃ r S : ℝ → ℝ,
      SolvesTwoPointSecondOrder κ θ r S ∧ r 0 = r₀ ∧ 0 < S 0 ∧
        twoPointHamiltonian κ θ (r 0) (S 0) = ω ^ 2 / 2 ∧
        0 < twoPointHamiltonian κ θ (r 0) (S 0) ∧ ∀ t ≥ 0, r t ∈ Ioo 0 1 := by
  intro θ
  have hα_pos : 0 < α := by linarith
  obtain ⟨K, r, hV_lip, hr0, hr_d, hr_cont⟩ := exists_ode_solution
    (lipschitz_twoPointVec (κ := κ) hα_pos hω le_rfl zero_lt_one fun _ ↦ hα) r₀
  have hr_ge : ∀ t ≥ 0, r₀ ≤ r t := fun t ht ↦ by
    have hm := mvt_ge_of_le_hasDerivAt (g := r)
      (g' := fun s ↦ twoPointVec κ α ω 0 (r s)) (m := 0) ht
      (fun s _ ↦ hr_d s) hr_cont.continuousAt.continuousWithinAt
      fun c _ ↦ twoPointVec_nonneg le_rfl zero_lt_one hω
    linarith
  have hr_lt : ∀ t ≥ 0, r t < 1 := fun T hT ↦ by
    by_contra hnot
    let Sbad : Set ℝ := {t ∈ Icc 0 T | 1 ≤ r t}
    have hSbad_closed : IsClosed Sbad :=
      isClosed_Icc.inter (isClosed_Ici.preimage hr_cont)
    have hbdd : BddBelow Sbad := ⟨0, fun _ hx ↦ hx.1.1⟩
    let t₀ : ℝ := sInf Sbad
    have ht₀ : t₀ ∈ Sbad := hSbad_closed.csInf_mem ⟨T, ⟨hT, le_rfl⟩, not_lt.mp hnot⟩ hbdd
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1.1
      fun h0 ↦ by have : 1 ≤ r 0 := h0 ▸ ht₀.2; linarith [hr₀.2]
    have hbefore : ∀ s ∈ Ico 0 t₀, r s < 1 := fun s hs ↦ by
      by_contra hge
      exact (not_le_of_gt hs.2) (csInf_le hbdd ⟨⟨hs.1, hs.2.le.trans ht₀.1.2⟩, not_lt.mp hge⟩)
    let g : ℝ → ℝ := fun s ↦ (1 - r s) * Real.exp ((K : ℝ) * s)
    have hg_d : ∀ c ∈ Ioo 0 t₀,
        HasDerivAt g (((K : ℝ) * (1 - r c) - twoPointVec κ α ω 0 (r c)) *
          Real.exp ((K : ℝ) * c)) c :=
      fun c _ ↦ (((hr_d c).const_sub 1).fun_mul (hasDerivAt_exp_mul (K : ℝ) c)).congr_deriv
        (by ring)
    have hg_nn : ∀ c ∈ Ioo 0 t₀,
        0 ≤ ((K : ℝ) * (1 - r c) - twoPointVec κ α ω 0 (r c)) * Real.exp ((K : ℝ) * c) :=
      fun c hc ↦ by
        have hlt1 : r c < 1 := hbefore c ⟨hc.1.le, hc.2⟩
        have hdist : |twoPointVec κ α ω 0 (r c) - twoPointVec κ α ω 0 1| ≤
            (K : ℝ) * |r c - 1| := by
          simpa only [Real.dist_eq] using hV_lip.dist_le_mul (r c) 1
        have hV1 : twoPointVec κ α ω 0 1 = 0 := twoPointVec_one_zero hα_pos
        have hVnn : 0 ≤ twoPointVec κ α ω 0 (r c) := twoPointVec_nonneg le_rfl zero_lt_one hω
        rw [hV1, sub_zero, abs_of_nonneg hVnn, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt1)]
          at hdist
        exact mul_nonneg (by linarith) (Real.exp_pos _).le
    have hg_cont : Continuous g :=
      (continuous_const.sub hr_cont).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hm := mvt_ge_of_le_hasDerivAt (g := g)
      (g' := fun c ↦ ((K : ℝ) * (1 - r c) - twoPointVec κ α ω 0 (r c)) *
        Real.exp ((K : ℝ) * c)) (m := 0) ht₀_pos.le
      (fun s _ ↦ (((hr_d s).const_sub 1).fun_mul (hasDerivAt_exp_mul (K : ℝ) s)).congr_deriv
        (by ring))
      hg_cont.continuousAt.continuousWithinAt hg_nn
    have hg0 : 0 < g 0 := by
      dsimp [g]; rw [mul_zero, Real.exp_zero, mul_one, hr0]; linarith [hr₀.2]
    have hgt₀ : g t₀ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht₀.2) (Real.exp_pos _).le
    linarith
  have hr_Ioo : ∀ t ≥ 0, r t ∈ Ioo 0 1 := fun t ht ↦
    ⟨hr₀.1.trans_le (hr_ge t ht), hr_lt t ht⟩
  let S : ℝ → ℝ := twoPointS κ α ω r
  have hr_deriv : ∀ t ≥ 0, HasDerivAt r (S t * θ (r t)) t := fun t ht ↦ by
    have hmem := hr_Ioo t ht
    have hr_mem : r t ∈ Icc (0 : ℝ) (1 - 0) := ⟨hmem.1.le, by linarith [hmem.2]⟩
    exact (hr_d t).congr_deriv (twoPointVec_eq_twoPointS_mul hr_mem hmem.2)
  have hS0 : 0 < S 0 := twoPointS_pos hω (hr_Ioo 0 le_rfl).2
  have hH0 : twoPointHamiltonian κ θ (r 0) (S 0) = ω ^ 2 / 2 :=
    twoPointHamiltonian_twoPointS (hr_Ioo 0 le_rfl).2
  refine ⟨r, S, ⟨hr_deriv, fun t ht ↦ ?_⟩, hr0, hS0, hH0,
    hH0 ▸ div_pos (sq_pos_of_pos hω) two_pos, hr_Ioo⟩
  exact hasDerivAt_twoPoint_S_from_r hω (hr_lt t ht) (fun _ _ ↦ rfl)
    (fun s hs ↦ twoPointS_sq hs) (twoPointS_pos hω (hr_lt t ht)) (hr_deriv t ht)

/-- Global non-vacuity witness for `twoPointSecondOrder_pow_two_exp_decay` with genuine positive
Kuramoto coupling `κ > 0` and `θ(u) = (1 - u)^2`: for any `r₀ ∈ (0, 1)` and `ω > 0`, a global
solution `(r, S)` of `SolvesTwoPointSecondOrder κ θ r S` exists via `ODE.globalSolution`, stays
in `(0, 1)`, satisfies `r 0 = r₀`, `0 < S 0`, `H₀ = ω² / 2 > 0`, and exhibits the exponential
asymptotic limit `(1 - r(t)) exp(√(2 H₀) t) → C > 0`. -/
theorem twoPointSecondOrder_pow_two_nonvacuity (κ : ℝ) {r₀ ω : ℝ}
    (hr₀ : r₀ ∈ Ioo 0 1) (hω : 0 < ω) :
    let θ : ℝ → ℝ := fun u ↦ (1 - u) ^ 2
    ∃ r S : ℝ → ℝ,
      SolvesTwoPointSecondOrder κ θ r S ∧ r 0 = r₀ ∧ 0 < S 0 ∧
        twoPointHamiltonian κ θ (r 0) (S 0) = ω ^ 2 / 2 ∧
        0 < twoPointHamiltonian κ θ (r 0) (S 0) ∧
        (∀ t ≥ 0, r t ∈ Ioo 0 1) ∧
        ∃ C > 0, Tendsto (fun t ↦ (1 - r t) * Real.exp (Real.sqrt (2 * (ω ^ 2 / 2)) * t))
          atTop (𝓝 C) := by
  intro θ
  obtain ⟨r, S, hsol_rpow, hr0, hS0, hH0_rpow, hH0_pos, hr_Ioo⟩ :=
    exists_twoPointSecondOrder_rpow (κ := κ) (α := 2) le_rfl hr₀ hω
  have hθ_eq : (fun u : ℝ ↦ (1 - u) ^ (2 : ℝ)) = θ := by
    funext u; exact Real.rpow_two (1 - u)
  rw [hθ_eq] at hsol_rpow hH0_rpow hH0_pos
  have hr0_mem : r 0 ∈ Ioo 0 1 := hr0 ▸ hr₀
  obtain ⟨_, C, hC_pos, hlim⟩ :=
    twoPointSecondOrder_pow_two_exp_decay hsol_rpow hr0_mem hS0 hH0_pos
  rw [hH0_rpow] at hlim
  exact ⟨r, S, hsol_rpow, hr0, hS0, hH0_rpow, hH0_pos, hr_Ioo, C, hC_pos, hlim⟩

/-- Global non-vacuity witness for `twoPointSecondOrder_pow_gt_two_alg_decay` with genuine positive
Kuramoto coupling `κ > 0` and `θ(u) = (1 - u)^α` (`α > 2`): for any `r₀ ∈ (0, 1)` and `ω > 0`,
a global solution `(r, S)` of `SolvesTwoPointSecondOrder κ θ r S` exists via `ODE.globalSolution`,
stays in `(0, 1)`, and satisfies `r 0 = r₀`, `0 < S 0`, and `H₀ = ω² / 2 > 0`. -/
theorem twoPointSecondOrder_pow_gt_two_nonvacuity (κ : ℝ) {α r₀ ω : ℝ} (hα : 2 < α)
    (hr₀ : r₀ ∈ Ioo 0 1) (hω : 0 < ω) :
    let θ : ℝ → ℝ := fun u ↦ (1 - u) ^ α
    ∃ r S : ℝ → ℝ,
      SolvesTwoPointSecondOrder κ θ r S ∧ r 0 = r₀ ∧ 0 < S 0 ∧
        twoPointHamiltonian κ θ (r 0) (S 0) = ω ^ 2 / 2 ∧
        0 < twoPointHamiltonian κ θ (r 0) (S 0) ∧ ∀ t ≥ 0, r t ∈ Ioo 0 1 :=
  exists_twoPointSecondOrder_rpow hα.le hr₀ hω

/-- Bounded-interval non-vacuity witness for `twoPointSecondOrder_pow_lt_two_finite_time` with
genuine positive Kuramoto coupling `κ > 0` and `θ(u) = (1 - u)^α` (`0 < α < 2`): for any
`r₀ ∈ (0, 1)` and `ω > 0`, there exist `T > 0` and `(r, S)` solving
`SolvesTwoPointSecondOrderOn T κ θ r S` with `r t ∈ (0, 1)` on `Icc 0 T`, `r 0 = r₀`, `0 < S 0`,
and `H₀ = ω² / 2 > 0`. -/
theorem twoPointSecondOrderOn_pow_lt_two_nonvacuity (κ : ℝ) {α r₀ ω : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hr₀ : r₀ ∈ Ioo 0 1) (hω : 0 < ω) :
    let θ : ℝ → ℝ := fun u ↦ (1 - u) ^ α
    ∃ T > 0, ∃ r S : ℝ → ℝ,
      SolvesTwoPointSecondOrderOn T κ θ r S ∧ r 0 = r₀ ∧ 0 < S 0 ∧
        twoPointHamiltonian κ θ (r 0) (S 0) = ω ^ 2 / 2 ∧
        0 < twoPointHamiltonian κ θ (r 0) (S 0) ∧ (∀ t ∈ Icc 0 T, r t ∈ Ioo 0 1) ∧
        T < (1 - r₀) ^ (1 - α / 2) / ((1 - α / 2) * Real.sqrt (2 * (ω ^ 2 / 2))) := by
  intro θ
  let δ : ℝ := (1 - r₀) / 2
  have hδ0 : 0 ≤ δ := by dsimp [δ]; linarith [hr₀.2]
  have hδ1 : δ < 1 := by dsimp [δ]; linarith [hr₀.1, hr₀.2]
  obtain ⟨_, r, _, hr0, hr_d, hr_cont⟩ := exists_ode_solution
    (lipschitz_twoPointVec (κ := κ) hα0 hω hδ0 hδ1 fun h ↦ by
      dsimp [δ] at h; linarith [hr₀.2])
    r₀
  let M : ℝ := Real.sqrt (ω ^ 2 + κ ^ 2)
  have hM_pos : 0 < M :=
    Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hω) (sq_nonneg κ))
  let T : ℝ := (1 - r₀) / (2 * M)
  have hT_pos : 0 < T := div_pos (sub_pos.mpr hr₀.2) (mul_pos two_pos hM_pos)
  have hr_box : ∀ t ∈ Icc 0 T, r t ∈ Icc r₀ (1 - δ) := fun t ht ↦ by
    have hge := mvt_ge_of_le_hasDerivAt (g := r)
      (g' := fun s ↦ twoPointVec κ α ω δ (r s)) (m := 0) ht.1
      (fun s _ ↦ hr_d s) hr_cont.continuousAt.continuousWithinAt
      fun c _ ↦ twoPointVec_nonneg hδ0 hδ1 hω
    have hle := mvt_le_of_hasDerivAt_le (g := r)
      (g' := fun s ↦ twoPointVec κ α ω δ (r s)) (M := M) ht.1
      (fun s _ ↦ hr_d s) hr_cont.continuousAt.continuousWithinAt
      fun c _ ↦ twoPointVec_le hα0 hδ0 hδ1
    have hMT : M * t ≤ (1 - r₀) / 2 := by
      have ht1 : M * t ≤ M * T := mul_le_mul_of_nonneg_left ht.2 hM_pos.le
      have hMT_eq : M * T = (1 - r₀) / 2 := by
        dsimp [T]; field_simp [hM_pos.ne']
      linarith
    refine ⟨by linarith, ?_⟩
    dsimp [δ]; linarith
  have hr_Ioo : ∀ t ∈ Icc 0 T, r t ∈ Ioo 0 1 := fun t ht ↦
    have hm := hr_box t ht
    ⟨hr₀.1.trans_le hm.1, by dsimp [δ] at hm; linarith [hm.2, hr₀.2]⟩
  let S : ℝ → ℝ := twoPointS κ α ω r
  have hr_deriv : ∀ t ∈ Icc 0 T, HasDerivAt r (S t * θ (r t)) t := fun t ht ↦ by
    have hbox := hr_box t ht
    have hmem := hr_Ioo t ht
    have hr_mem : r t ∈ Icc 0 (1 - δ) := ⟨hr₀.1.le.trans hbox.1, hbox.2⟩
    exact (hr_d t).congr_deriv (twoPointVec_eq_twoPointS_mul hr_mem hmem.2)
  have hS0 : 0 < S 0 := twoPointS_pos hω (hr_Ioo 0 ⟨le_rfl, hT_pos.le⟩).2
  have hH0 : twoPointHamiltonian κ θ (r 0) (S 0) = ω ^ 2 / 2 :=
    twoPointHamiltonian_twoPointS (hr_Ioo 0 ⟨le_rfl, hT_pos.le⟩).2
  have hsol : SolvesTwoPointSecondOrderOn T κ θ r S := ⟨hr_deriv, fun t ht ↦
    hasDerivAt_twoPoint_S_from_r hω (hr_Ioo t ht).2 (fun _ _ ↦ rfl)
      (fun s hs ↦ twoPointS_sq hs) (twoPointS_pos hω (hr_Ioo t ht).2) (hr_deriv t ht)⟩
  have hH0_pos : 0 < twoPointHamiltonian κ θ (r 0) (S 0) :=
    hH0 ▸ div_pos (sq_pos_of_pos hω) two_pos
  have hT_lt := (twoPointSecondOrder_pow_lt_two_finite_time hα0 hα2 (hr0 ▸ hr₀) hS0
    hH0_pos).1 T hT_pos.le hsol (fun t ht ↦ (hr_Ioo t ht).2)
  rw [hH0, hr0] at hT_lt
  exact ⟨T, hT_pos, r, S, hsol, hr0, hS0, hH0, hH0_pos, hr_Ioo, hT_lt⟩

end NonvacuityWitnesses

end Papers.arxiv_2203_00142
