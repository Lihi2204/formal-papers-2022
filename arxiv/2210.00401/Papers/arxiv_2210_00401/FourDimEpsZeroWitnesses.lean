module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rim Adenane, Eric Avila-Vales, Florin
   Avram, Andrei Halanay, Angel G. C. Pérez, "On a three-dimensional and two four-dimensional
   oncolytic viro-therapy models", arXiv:2210.00401, https://arxiv.org/abs/2210.00401, DOI:
   https://doi.org/10.1007/s40590-023-00534-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00401.Defs
public import Papers.arxiv_2210_00401.ThreeDimModel
public import Papers.arxiv_2210_00401.FourDimEpsZero

import PaperLib.Analysis.ODE.QuarticRouthHurwitz
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Analysis.ODE.SpectralInstability
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2210_00401.FourDimBoundedness
import Papers.arxiv_2210_00401.FourDimBoundary

/-!
# Discrepancy and `BiifT17` Bifurcation Witnesses for `eps = 0` (`arXiv:2210.00401`)

Formalization of the discrepancy witnesses (`inter.tex:16, 23, 26-28, 42-55`) and
`BiifT17` benchmark threshold, bistability (`b = 9.5`, `b = 10`), and limit-cycle-regime absence
of stable attractors (`b = 23`) for `viroField ... 0` (`inter.tex:68-97, 162-209`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Algebraic and locus discrepancies: `eps0A2_paper_literal_ne`,
  `eps0_sign_changes_paper_literal_counterexample`, `eps0Dis_paper_literal_ne_biifT17`,
  `eps0YStarRatio_paper_literal_ne`, `lst0_nonreal_b12_counterexample`, `lst0_endpoint_not_hurwitz`.
- `BiifT17` benchmark thresholds and phase-regime witnesses: `biifT17_thresholds`,
  `biifT17_b9_5_bistability`, `biifT17_b10_bistability`, `biifT17_b23_no_stable_attractor`.

## Source correspondence

- `inter.tex:16, 23, 26-28, 42-55`: `eps0A2_paper_literal_ne`..`lst0_endpoint_not_hurwitz`.
- `inter.tex:68-97, 162-209` (`BiifT17`, `fig:P22`, `fig:PHI`): `biifT17_thresholds`,
  `biifT17_b9_5_bistability`, `biifT17_b10_bistability`, `biifT17_b23_no_stable_attractor`.
-/

public section

open Filter Matrix Metric Polynomial Set Topology

namespace Papers.arxiv_2210_00401

private lemma fin4_cases_w (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma isLocalAsympStableOn_of_las {f : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    {Ω : Set (Fin 4 → ℝ)} {x₀ : Fin 4 → ℝ} (hx₀ : x₀ ∈ Ω)
    (h : ODE.IsLocallyAsymptoticallyStable f x₀) : ODE.IsLocalAsympStableOn f Ω x₀ := by
  obtain ⟨hlyap, δ, hδ, hattr⟩ := h
  refine ⟨⟨hx₀, hlyap.1, fun ε hε ↦ ?_⟩, δ, hδ, fun x hx h0 ↦
    hattr x (hx.mono_domain (subset_univ _)) h0⟩
  obtain ⟨δ₁, hδ₁, hstay⟩ := hlyap.2 ε hε
  exact ⟨δ₁, hδ₁, fun T hT x hx h0 t ht ↦ hstay T hT x (hx.mono_domain (subset_univ _)) h0 t ht⟩

/-! ### 1. Algebraic and Locus Discrepancies for `ε = 0` (`inter.tex:16, 23, 26-28, 42-55`) -/

/-- **Discrepancy (`inter.tex:16`)**: both literal formulas for `a_2` differ from true
`eps0A2` generically and on the `BiifT17` benchmark parameters. -/
theorem eps0A2_paper_literal_ne :
    (∀ {lam beta rho betaY betaV c : ℝ},
      rho ≠ 0 → betaY ≠ 0 → betaV ≠ 0 → c ≠ 0 → betaY ≠ betaV →
      eps0A2PaperLiteral1 lam beta rho betaY c ≠ eps0A2 lam beta rho betaY betaV c) ∧
    (let lam : ℝ := 36 / 100; let beta : ℝ := 11 / 100; let delta : ℝ := 2 / 10
     let betaV : ℝ := 16 / 100; let betaY : ℝ := 48 / 100; let rho : ℝ := 5 / 4
     let c : ℝ := 36 / 1000
     eps0A2 lam beta rho betaY betaV c = -1593 / 550 ∧
       eps0A2PaperLiteral1 lam beta rho betaY c = -1659 / 550 ∧
       eps0A2PaperLiteral2 beta rho betaY delta c = -907 / 550 ∧
       eps0A2PaperLiteral1 lam beta rho betaY c ≠ eps0A2 lam beta rho betaY betaV c ∧
       eps0A2PaperLiteral2 beta rho betaY delta c ≠ eps0A2 lam beta rho betaY betaV c) := by
  refine ⟨fun {lam beta rho betaY betaV c} hrho hbetaY hbetaV hc hne heq ↦ ?_,
    by norm_num [eps0A2_def, eps0A2PaperLiteral1_def, eps0A2PaperLiteral2_def,
      eps0Ye_def, bCrit_def]⟩
  have hye_ne : eps0Ye rho betaY c ≠ 0 := by
    rw [eps0Ye_def]; exact div_ne_zero hc (mul_ne_zero hrho hbetaY)
  rw [eps0A2PaperLiteral1_def, eps0A2_def] at heq
  have hsub : eps0Ye rho betaY c * (1 - betaY / betaV) = 0 := by linear_combination heq
  have h1 := (mul_eq_zero.mp hsub).resolve_left hye_ne
  exact hne (by field_simp [hbetaV] at h1; linarith)

/-- **Discrepancy (`inter.tex:23`)**: the literal `inter.tex:23` bound
`max ((b_0 - 1) / b_0) (b_0 - β_v / (β β_y))` fails at parameters admitting two distinct
interior equilibria in `posOrthant4`, while the corrected bound holds. -/
theorem eps0_sign_changes_paper_literal_counterexample :
    let lam : ℝ := 10; let beta : ℝ := 1; let delta : ℝ := 1 / 10
    let betaY : ℝ := 1; let betaV : ℝ := 2; let rho : ℝ := 1; let c : ℝ := 1 / 2
    let b : ℝ := 2
    let b0 := bCrit 1 beta delta
    max ((b0 - 1) / b0) (b0 - betaV / (beta * betaY)) < eps0Ye rho betaY c ∧
      eps0Ye rho betaY c <
        max (lam / (beta * betaY / betaV + lam))
          (b0 - betaV / (beta * betaY)) ∧
      ∃ u1 u2 : Fin 4 → ℝ, u1 ∈ posOrthant4 ∧ u2 ∈ posOrthant4 ∧ u1 ≠ u2 ∧
        viroField lam 1 beta rho betaY 1 b delta betaV c 0 u1 = 0 ∧
        viroField lam 1 beta rho betaY 1 b delta betaV c 0 u2 = 0 := by
  intro lam beta delta betaY betaV rho c b b0
  have hye_gt : max ((b0 - 1) / b0) (b0 - betaV / (beta * betaY)) < eps0Ye rho betaY c := by
    norm_num [b0, bCrit_def, eps0Ye_def, lam, beta, delta, betaY, betaV, rho, c]
  have hye_lt : eps0Ye rho betaY c <
      max (lam / (beta * betaY / betaV + lam)) (b0 - betaV / (beta * betaY)) := by
    norm_num [b0, bCrit_def, eps0Ye_def, lam, beta, delta, betaY, betaV, rho, c]
  let P := eps0P lam beta rho betaY b delta betaV c
  have hcont : Continuous P := by dsimp [P]; simp only [eps0P_def]; fun_prop
  have hP1 : 0 < P 1 := by
    dsimp [P]; rw [eps0P_apply]
    norm_num [eps0A2_def, eps0A1_def, eps0A0_def, eps0Ye_def, bCrit_def,
      lam, beta, delta, betaY, betaV, rho, c]
  have hP2 : P 2 < 0 := by
    dsimp [P]; rw [eps0P_apply]
    norm_num [eps0A2_def, eps0A1_def, eps0A0_def, eps0Ye_def, bCrit_def,
      lam, beta, delta, betaY, betaV, rho, c]
  have hP4 : 0 < P 4 := by
    dsimp [P]; rw [eps0P_apply]
    norm_num [eps0A2_def, eps0A1_def, eps0A0_def, eps0Ye_def, bCrit_def,
      lam, beta, delta, betaY, betaV, rho, c]
  obtain ⟨v1, hv1_mem, hv1_eq⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2)
    hcont.continuousOn ⟨hP2.le, hP1.le⟩
  obtain ⟨v2, hv2_mem, hv2_eq⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 4)
    hcont.continuousOn ⟨hP2.le, hP4.le⟩
  have hv1_lt2 : v1 < 2 := lt_of_le_of_ne hv1_mem.2 fun h ↦ by rw [h] at hv1_eq; linarith
  have h2_lt_v2 : 2 < v2 := lt_of_le_of_ne hv2_mem.1 fun h ↦ by rw [← h] at hv2_eq; linarith
  have hbd : eps0VBound lam beta rho betaY b delta c = 5 := by
    norm_num [eps0VBound_def, eps0Ye_def, lam, beta, delta, betaY, rho, c, b]
  have hye_lt1 : eps0Ye rho betaY c < 1 := by norm_num [eps0Ye_def, rho, betaY, c]
  have hu1 := (eps0_interior_equilibrium_iff (b := b) (by positivity : 0 < lam)
    (by positivity : 0 < beta) (by positivity : 0 < rho) (by positivity : 0 < betaY)
    (by positivity : 0 < delta) (by positivity : 0 < betaV) (by positivity : 0 < c)
    (eps0EquilibriumOfV lam beta rho betaY b delta betaV c v1)).mpr
    ⟨hye_lt1, by norm_num [b], eps0EquilibriumOfV_apply_one ..,
      by rw [eps0EquilibriumOfV_apply_two]
         exact ⟨by linarith [hv1_mem.1], by rw [hbd]; linarith [hv1_mem.2]⟩,
      by rw [eps0EquilibriumOfV_apply_two]; exact hv1_eq,
      by rw [eps0EquilibriumOfV_apply_two]⟩
  have hu2 := (eps0_interior_equilibrium_iff (b := b) (by positivity : 0 < lam)
    (by positivity : 0 < beta) (by positivity : 0 < rho) (by positivity : 0 < betaY)
    (by positivity : 0 < delta) (by positivity : 0 < betaV) (by positivity : 0 < c)
    (eps0EquilibriumOfV lam beta rho betaY b delta betaV c v2)).mpr
    ⟨hye_lt1, by norm_num [b], eps0EquilibriumOfV_apply_one ..,
      by rw [eps0EquilibriumOfV_apply_two]
         exact ⟨by linarith [hv2_mem.1], by rw [hbd]; linarith [hv2_mem.2]⟩,
      by rw [eps0EquilibriumOfV_apply_two]; exact hv2_eq,
      by rw [eps0EquilibriumOfV_apply_two]⟩
  have hne : eps0EquilibriumOfV lam beta rho betaY b delta betaV c v1 ≠
      eps0EquilibriumOfV lam beta rho betaY b delta betaV c v2 := fun h ↦ by
    have := congrFun h 2; simp only [eps0EquilibriumOfV_apply_two] at this; linarith
  exact ⟨hye_gt, hye_lt, _, _, hu1.1, hu2.1, hne, hu1.2, hu2.2⟩

/-- **Discrepancy (`inter.tex:26-28`)**: on `BiifT17`, the literal minus branch evaluates
below `-10` where `Dis < 0` (missing the true root `b_{1*} ∈ (-0.007, -0.006)`). -/
theorem eps0Dis_paper_literal_ne_biifT17 :
    let lam : ℝ := 36 / 100; let beta : ℝ := 11 / 100; let delta : ℝ := 2 / 10
    let betaV : ℝ := 16 / 100; let betaY : ℝ := 48 / 100; let rho : ℝ := 5 / 4
    let c : ℝ := 36 / 1000
    let bLit := eps0DisMinusPaperLiteral lam beta rho betaY delta betaV c
    bLit < -10 ∧ eps0Dis lam beta rho betaY bLit delta betaV c < 0 ∧
      eps0Dis lam beta rho betaY bLit delta betaV c ≠ 0 := by
  intro lam beta delta betaV betaY rho c bLit
  set Q := eps0DisRadicand lam beta rho betaY delta betaV c
  set L := eps0DisLin lam beta rho betaY delta betaV c
  set D := eps0DisDenom lam beta rho betaY betaV c
  set R := 2 * beta * (rho * betaY) * betaY * Real.sqrt (Q ^ 3)
  have hQ_pos : 0 < Q := by
    norm_num [Q, eps0DisRadicand_def, lam, beta, delta, betaV, betaY, rho, c]
  have hL_pos : 0 < L := by norm_num [L, eps0DisLin_def, lam, beta, delta, betaV, betaY, rho, c]
  have hD_pos : 0 < D := by norm_num [D, eps0DisDenom_def, lam, beta, betaV, betaY, rho, c]
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hR_sq : R ^ 2 = 4 * beta ^ 2 * (rho * betaY) ^ 2 * betaY ^ 2 * Q ^ 3 := by
    dsimp [R]; rw [mul_pow, Real.sq_sqrt (pow_nonneg hQ_pos.le 3)]; ring
  have hL_lt_R : L < R := by
    have hsq : L ^ 2 < R ^ 2 := by
      rw [hR_sq]
      norm_num [L, Q, eps0DisLin_def, eps0DisRadicand_def,
        lam, beta, delta, betaV, betaY, rho, c]
    nlinarith
  have h10 : 10 * D < 2 * L := by
    norm_num [D, L, eps0DisDenom_def, eps0DisLin_def, lam, beta, delta, betaV, betaY, rho, c]
  have hlit_eq : bLit = -(R + L) / D := by
    dsimp [bLit, R, L, D]; rw [eps0DisMinusPaperLiteral_def]
  have hlt10 : bLit < -10 := by
    rw [hlit_eq, div_lt_iff₀ hD_pos]; linarith
  have hdis_neg : eps0Dis lam beta rho betaY bLit delta betaV c < 0 := by
    rw [eps0Dis_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    refine div_neg_of_neg_of_pos ?_ (by norm_num [lam, beta, betaV, betaY, rho])
    have hsub : D * bLit - L = -(R + 2 * L) := by
      rw [hlit_eq, mul_div_cancel₀ _ hD_pos.ne']; ring
    change 4 * beta ^ 2 * (rho * betaY) ^ 2 * betaY ^ 2 * Q ^ 3 - (D * bLit - L) ^ 2 < 0
    rw [← hR_sq, hsub]; nlinarith
  exact ⟨hlt10, hdis_neg, hdis_neg.ne⟩

/-- **Discrepancy (`inter.tex:51`)**: the literal formula with `(1 - R_0)` equals
`-y_*(b) / y_e` and is negative (hence `< 1`) whenever `R_0 > 1`, even on `BiifT17` at `b = 5`
where `y_*(b) / y_e > 1`. -/
theorem eps0YStarRatio_paper_literal_ne :
    (∀ {lam beta b delta rho betaY c : ℝ},
      lam ≠ 0 → beta ≠ 0 → rho ≠ 0 → betaY ≠ 0 → delta ≠ 0 → c ≠ 0 →
      b ≠ 1 → b ≠ bCrit 1 beta delta →
      (b - 1) * beta + delta * lam ≠ 0 → beta + delta ≠ 0 →
      eps0YStarRatioPaperLiteral lam beta b delta rho betaY c =
        -eps0YStarRatio lam beta b delta rho betaY c ∧
      eps0YStarRatioPaperLiteral lam beta b delta rho betaY c ≠
        eps0YStarRatio lam beta b delta rho betaY c) ∧
    (let lam : ℝ := 36 / 100; let beta : ℝ := 11 / 100; let delta : ℝ := 2 / 10
     let betaY : ℝ := 48 / 100; let rho : ℝ := 5 / 4; let c : ℝ := 36 / 1000
     let b : ℝ := 5
     eps0YStarRatioPaperLiteral lam beta b delta rho betaY c < 0 ∧
       1 < eps0YStarRatio lam beta b delta rho betaY c) := by
  refine ⟨fun {lam beta b delta rho betaY c} hlam hbeta hrho hbetaY hdelta hc hb1 hbc hden hbd ↦
    ?_, by norm_num [eps0YStarRatioPaperLiteral_def, eps0YStarRatio_def, viralEStar_apply_one,
      eps0Ye_def, basicReprNumber_def]⟩
  have hb_sub : b - 1 ≠ 0 := sub_ne_zero.mpr hb1
  have hrep := eps0YStarRatio_eq_repaired (lam := lam) (beta := beta) (b := b) (delta := delta)
    (rho := rho) (betaY := betaY) (c := c) hbeta hc hb_sub hden hbd
  have heq : eps0YStarRatioPaperLiteral lam beta b delta rho betaY c =
      -eps0YStarRatio lam beta b delta rho betaY c := by
    rw [eps0YStarRatioPaperLiteral_def, hrep]; ring
  have hR0_ne : basicReprNumber 1 beta b delta - 1 ≠ 0 := by
    rw [basicReprNumber_sub_one_eq (by simpa using hbd), one_mul]
    refine div_ne_zero (fun h0 ↦ hbc ?_) (by simpa using hbd)
    rw [bCrit_def, mul_one]; field_simp [hbeta]; linarith
  have hrat_ne : eps0YStarRatio lam beta b delta rho betaY c ≠ 0 := by
    rw [hrep]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hdelta hlam) (mul_ne_zero hrho hbetaY))
        hbd) hR0_ne)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hb_sub hbeta) hc) hden)
  exact ⟨heq, fun h ↦ hrat_ne (by linarith)⟩

/-- **Discrepancy (`inter.tex:42-55`, Lemma `l:lst0`)**: when `eps0CritDiscr < 0`,
`\eqref{b12}` has negative radicand (`b_{1,2}` are nonreal), yet `E_*` has Hurwitz-stable Jacobian
and is locally asymptotically stable throughout `(b_0, b_H)`. -/
theorem lst0_nonreal_b12_counterexample :
    let lam : ℝ := 1; let beta : ℝ := 1; let rho : ℝ := 1; let betaY : ℝ := 1
    let delta : ℝ := 1; let betaV : ℝ := 1; let c : ℝ := 1
    eps0CritDiscr lam rho betaY c = -4 ∧ eps0CritDiscr lam rho betaY c < 0 ∧
      ∃ b_H : ℝ, bCrit 1 beta delta < b_H ∧ viral3Phi lam beta delta b_H = 0 ∧
        3 ∈ Ioo (bCrit 1 beta delta) b_H ∧
        (∀ b ∈ Ioo (bCrit 1 beta delta) b_H,
          (viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0
              (viroEStar lam 1 beta 1 b delta)).IsHurwitzStable ∧
            ODE.IsLocallyAsymptoticallyStable
              (viroField lam 1 beta rho betaY 1 b delta betaV c 0)
              (viroEStar lam 1 beta 1 b delta)) := by
  intro lam beta rho betaY delta betaV c
  have hdisc_eq : eps0CritDiscr lam rho betaY c = -4 := by norm_num [eps0CritDiscr_def]
  have hdisc_neg : eps0CritDiscr lam rho betaY c < 0 := by linarith
  obtain ⟨b_H, ⟨hbH0, hbH⟩, _⟩ := viral3Phi_existsUnique_root_gt_bCrit one_pos one_pos one_pos
  have hb0 : bCrit 1 beta delta = 2 := by norm_num [bCrit_def]
  have hphi3 : 0 < viral3Phi lam beta delta 3 := by
    norm_num [viral3Phi_def, viral3PhiB4_def, viral3PhiB3_def, viral3PhiB2_def,
      viral3PhiB1_def, viral3PhiB0_def]
  have h3_lt : (3 : ℝ) < b_H :=
    (viral3Phi_pos_iff_lt_root one_pos one_pos one_pos hbH0 hbH (by rw [hb0]; norm_num)).mp hphi3
  refine ⟨hdisc_eq, hdisc_neg, b_H, hbH0, hbH, ⟨by rw [hb0]; norm_num, h3_lt⟩, fun b hb ↦ ?_⟩
  have hb1 : 1 < b := (one_lt_bCrit one_pos one_pos one_pos).trans hb.1
  have hJ := (isHurwitzStable_viroJacobian_viroEStar_epsZero_of_critDiscr_neg
    (betaV := betaV) one_pos one_pos one_pos one_pos one_pos one_pos hdisc_neg hbH0 hbH hb1).mpr hb
  exact ⟨hJ, (isLocallyAsymptoticallyStable_viroEStar_epsZero one_pos one_pos one_pos hb.1 hJ).1⟩

/-- **Discrepancy (`inter.tex:42-44`, Lemma `l:lst0`)**: at either endpoint `b = b_1` or
`b = b_2` (which belong to `(b_1, b_2)^c`), `J_4(E_*)` has zero eigenvalue (`det = 0`) and fails
Hurwitz stability; instantiated on `BiifT17`. -/
theorem lst0_endpoint_not_hurwitz :
    (∀ {lam beta rho betaY delta betaV c b : ℝ},
      0 < lam → 0 < beta → 0 < rho → 0 < betaY → 0 < delta → 0 < c →
      0 ≤ eps0CritDiscr lam rho betaY c → bCrit 1 beta delta < b →
      (b = eps0B1 lam beta rho betaY delta c ∨ b = eps0B2 lam beta rho betaY delta c) →
      (viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0
          (viroEStar lam 1 beta 1 b delta)).det = 0 ∧
        ¬ (viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0
            (viroEStar lam 1 beta 1 b delta)).IsHurwitzStable) ∧
    (let lam : ℝ := 36 / 100; let beta : ℝ := 11 / 100; let delta : ℝ := 2 / 10
     let betaV : ℝ := 16 / 100; let betaY : ℝ := 48 / 100; let rho : ℝ := 5 / 4
     let c : ℝ := 36 / 1000
     let b1 := eps0B1 lam beta rho betaY delta c
     let b2 := eps0B2 lam beta rho betaY delta c
     bCrit 1 beta delta < b1 ∧ b1 < b2 ∧
       (viroJacobian lam 1 beta rho betaY 1 b1 delta betaV c 0
           (viroEStar lam 1 beta 1 b1 delta)).det = 0 ∧
       ¬ (viroJacobian lam 1 beta rho betaY 1 b1 delta betaV c 0
           (viroEStar lam 1 beta 1 b1 delta)).IsHurwitzStable ∧
       (viroJacobian lam 1 beta rho betaY 1 b2 delta betaV c 0
           (viroEStar lam 1 beta 1 b2 delta)).det = 0 ∧
       ¬ (viroJacobian lam 1 beta rho betaY 1 b2 delta betaV c 0
           (viroEStar lam 1 beta 1 b2 delta)).IsHurwitzStable) := by
  have hgen : ∀ {lam beta rho betaY delta betaV c b : ℝ},
      0 < lam → 0 < beta → 0 < rho → 0 < betaY → 0 < delta → 0 < c →
      0 ≤ eps0CritDiscr lam rho betaY c → bCrit 1 beta delta < b →
      (b = eps0B1 lam beta rho betaY delta c ∨ b = eps0B2 lam beta rho betaY delta c) →
      (viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0
          (viroEStar lam 1 beta 1 b delta)).det = 0 ∧
        ¬ (viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0
            (viroEStar lam 1 beta 1 b delta)).IsHurwitzStable := by
    intro lam beta rho betaY delta betaV c b hlam hbeta hrho hbetaY hdelta hc hdisc hb0 hb_ep
    have hq0 : beta ^ 2 * c * (b - 1) ^ 2 + delta * lam * beta * (c - rho * betaY) * (b - 1) +
        delta ^ 2 * lam * (rho * betaY) = 0 := by
      rw [eps0_critQuad_eq_mul_b1_b2 hlam.le hbeta hc hdisc]
      rcases hb_ep with rfl | rfl <;> ring
    have hy_eq : viralEStar lam 1 beta 1 b delta 1 = eps0Ye rho betaY c :=
      (eps0_yStar_cmp_ye_iff_quadratic hlam hbeta hrho hbetaY hdelta hc hb0).2.2.mpr hq0
    have hd0 : rho * betaY * viroEStar lam 1 beta 1 b delta 1 - c = 0 := by
      rw [viroEStar_apply_one, ← viralEStar_apply_one (K := 1) (gamma := 1), hy_eq, eps0Ye_def]
      field_simp [hrho.ne', hbetaY.ne']; ring
    set J4 := viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0 (viroEStar lam 1 beta 1 b delta)
    have hchar := viroJacobian_viroEStar_epsZero_charpoly lam beta rho betaY b delta betaV c
    rw [hd0, map_zero, sub_zero] at hchar
    have hdet0 : J4.det = 0 := by
      have hev := congrArg (fun P : ℝ[X] ↦ P.eval 0) hchar
      rw [Matrix.eval_charpoly_fin_four] at hev
      simpa using hev
    have hnot : ¬ J4.IsHurwitzStable := fun hH ↦ by
      have hpos := (Matrix.isHurwitzStable_fin_four_iff_minimal J4).mp hH
      linarith [hdet0, hpos.2.2.1]
    exact ⟨hdet0, hnot⟩
  refine ⟨hgen, ?_⟩
  intro lam beta delta betaV betaY rho c b1 b2
  have hdisc : 0 ≤ eps0CritDiscr lam rho betaY c := by
    norm_num [eps0CritDiscr_def, lam, rho, betaY, c]
  have hsq_pos : 0 < Real.sqrt (lam * eps0CritDiscr lam rho betaY c) := by
    rw [Real.sqrt_pos]; norm_num [eps0CritDiscr_def, lam, rho, betaY, c]
  have hdisc_lt : lam * eps0CritDiscr lam rho betaY c < (101 / 1000) ^ 2 := by
    norm_num [eps0CritDiscr_def, lam, rho, betaY, c]
  have hsq_lt : Real.sqrt (lam * eps0CritDiscr lam rho betaY c) < 101 / 1000 :=
    (Real.sqrt_lt' (by norm_num)).mpr hdisc_lt
  have hb0_lt : bCrit 1 beta delta < b1 := by
    dsimp only [b1]
    rw [eps0B1_def, bCrit_def]
    have hval1 : 1 + delta / (beta * 1) = 31 / 11 := by norm_num [beta, delta]
    have hval2 : 2 * beta * c - delta * lam * (c - rho * betaY) = 3033 / 62500 := by
      norm_num [lam, beta, rho, betaY, delta, c]
    have hden : 2 * beta * c = 792 / 100000 := by norm_num [beta, c]
    have hdel : delta = 2 / 10 := by norm_num [delta]
    rw [hval1, hval2, hden, hdel]
    linarith
  have hb12 : b1 < b2 := by
    dsimp [b1, b2]; rw [eps0B1_def, eps0B2_def]
    have hden : 0 < 2 * beta * c := by norm_num [beta, c]
    rw [div_lt_div_iff_of_pos_right hden]
    nlinarith [show (0 : ℝ) < delta by norm_num [delta]]
  have hb0_lt2 : bCrit 1 beta delta < b2 := hb0_lt.trans hb12
  obtain ⟨hd1, hn1⟩ := hgen (betaV := betaV) (by norm_num [lam]) (by norm_num [beta])
    (by norm_num [rho]) (by norm_num [betaY]) (by norm_num [delta]) (by norm_num [c])
    hdisc hb0_lt (Or.inl rfl)
  obtain ⟨hd2, hn2⟩ := hgen (betaV := betaV) (by norm_num [lam]) (by norm_num [beta])
    (by norm_num [rho]) (by norm_num [betaY]) (by norm_num [delta]) (by norm_num [c])
    hdisc hb0_lt2 (Or.inr rfl)
  exact ⟨hb0_lt, hb12, hd1, hn1, hd2, hn2⟩

/-! ### 2. `BiifT17` Bifurcation, Bistability, and No-Attractor Witnesses (`inter.tex:68-209`) -/

private noncomputable def b17P (b v : ℝ) : ℝ :=
  eps0P (36 / 100) (11 / 100) (5 / 4) (48 / 100) b (2 / 10) (16 / 100) (36 / 1000) v

private noncomputable def b17F (b : ℝ) : (Fin 4 → ℝ) → Fin 4 → ℝ :=
  viroField (36 / 100) 1 (11 / 100) (5 / 4) (48 / 100) 1 b (2 / 10) (16 / 100) (36 / 1000) 0

private noncomputable def b17U (b v : ℝ) : Fin 4 → ℝ :=
  eps0EquilibriumOfV (36 / 100) (11 / 100) (5 / 4) (48 / 100) b (2 / 10) (16 / 100) (36 / 1000) v

private noncomputable def b17J (b : ℝ) (u : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  viroJacobian (36 / 100) 1 (11 / 100) (5 / 4) (48 / 100) 1 b (2 / 10) (16 / 100) (36 / 1000) 0 u

private noncomputable def b17C3 (x z : ℝ) : ℝ :=
  6 / 5 + 16 / 25 * z + 47 / 100 * x

private noncomputable def b17C2P (x v z : ℝ) : ℝ :=
  1 / 5 + 854 / 3125 * z + 48 / 625 * z ^ 2 + 271 / 500 * x + 177 / 625 * x * z +
    11 / 400 * x * v + 99 / 2500 * x ^ 2

private noncomputable def b17C2N (b x : ℝ) : ℝ :=
  11 / 100 * b * x

private noncomputable def b17C1P (b x v z : ℝ) : ℝ :=
  54 / 15625 * z + 216 / 78125 * z ^ 2 + 9 / 125 * x + 15669 / 156250 * x * z +
    432 / 15625 * x * z ^ 2 + 693 / 62500 * x * v * z + 99 / 2500 * x ^ 2 +
    297 / 15625 * x ^ 2 * z + 121 / 10000 * b * x * v

private noncomputable def b17C1N (b x v : ℝ) : ℝ :=
  209 / 50000 * x * v + 99 / 2500 * b * x ^ 2

private noncomputable def b17C0P (x v z : ℝ) : ℝ :=
  486 / 390625 * x * z + 1944 / 1953125 * x * z ^ 2 + 2673 / 3906250 * x ^ 2 * z +
    297 / 78125 * x ^ 2 * v * z

private noncomputable def b17C0N (x v z : ℝ) : ℝ :=
  3267 / 15625000 * x * v * z + 363 / 312500 * x * v ^ 2 * z

private lemma b17P_eval (b v : ℝ) :
    b17P b v =
      v ^ 3 - 1593 / 550 * v ^ 2 + 12123 / 75625 * v + 972 / 3025 * b := by
  dsimp [b17P]
  rw [eps0P_apply, eps0A2_def, eps0A1_def, eps0A0_def, eps0Ye_def, bCrit_def]
  ring

private lemma b17J_charpoly_coeffs {b v : ℝ} (hb : 1 < b)
    (hv_mem : v ∈ Ioo (0 : ℝ)
      (eps0VBound (36 / 100) (11 / 100) (5 / 4) (48 / 100) b (2 / 10) (36 / 1000)))
    (hP : b17P b v = 0) :
    let u := b17U b v; let J := b17J b u
    (-J.trace) = b17C3 (u 0) (u 3) ∧
      J.principalMinorSum 2 = b17C2P (u 0) v (u 3) - b17C2N b (u 0) ∧
      (-J.principalMinorSum 3) = b17C1P b (u 0) v (u 3) - b17C1N b (u 0) v ∧
      J.det = b17C0P (u 0) v (u 3) - b17C0N (u 0) v (u 3) := by
  intro u J
  obtain ⟨hu_pos, hfield⟩ := (eps0_interior_equilibrium_iff (by norm_num : (0 : ℝ) < 36 / 100)
    (by norm_num : (0 : ℝ) < 11 / 100) (by norm_num : (0 : ℝ) < 5 / 4)
    (by norm_num : (0 : ℝ) < 48 / 100) (by norm_num : (0 : ℝ) < 2 / 10)
    (by norm_num : (0 : ℝ) < 16 / 100) (by norm_num : (0 : ℝ) < 36 / 1000) u).mpr
    ⟨by norm_num [eps0Ye_def], hb, by simp [u, b17U, eps0Ye_def],
      by simpa [u, b17U] using hv_mem, by simpa [u, b17U, b17P] using hP,
      by simp [u, b17U]⟩
  rw [mem_posOrthant4_iff] at hu_pos
  have h0 := congrFun hfield 0; simp only [viroField_apply_zero, Pi.zero_apply] at h0
  have h0_div := mul_left_cancel₀ (hu_pos 0).ne' (by linear_combination h0 :
    u 0 * ((36 / 100 : ℝ) * (1 - (u 0 + u 1)) - (11 / 100) * u 2) = u 0 * 0)
  have hj00 : J 0 0 = -(36 / 100) * u 0 := by
    dsimp [J, b17J]; rw [viroJacobian_0_0]; linear_combination h0_div
  have hu1 : u 1 = 3 / 50 := by
    dsimp [u, b17U]; rw [eps0EquilibriumOfV_apply_one, eps0Ye_def]; norm_num
  have hu2 : u 2 = v := eps0EquilibriumOfV_apply_two ..
  obtain ⟨h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ :
      J 0 1 = -(36 / 100) * u 0 ∧ J 0 2 = -(11 / 100) * u 0 ∧ J 0 3 = 0 ∧
      J 1 0 = (11 / 100) * v ∧ J 1 1 = -1 - (48 / 100) * u 3 ∧ J 1 2 = (11 / 100) * u 0 ∧
      J 1 3 = -(48 / 100) * (3 / 50) ∧ J 2 0 = -(11 / 100) * v ∧ J 2 1 = b ∧
      J 2 2 = -(11 / 100) * u 0 - (2 / 10) - (16 / 100) * u 3 ∧ J 2 3 = -(16 / 100) * v ∧
      J 3 0 = 0 ∧ J 3 1 = (5 / 4) * (48 / 100) * u 3 ∧ J 3 2 = 0 ∧ J 3 3 = 0 := by
    simp [J, b17J, hu1, hu2]; ring
  refine ⟨by rw [Matrix.trace_fin_four, hj00, h11, h22, h33]; dsimp [b17C3]; ring,
    by rw [Matrix.principalMinorSum_two_fin_four, hj00, h01, h02, h03, h10, h11, h12, h13,
      h20, h21, h22, h23, h30, h31, h32, h33]; dsimp [b17C2P, b17C2N]; ring,
    by rw [Matrix.principalMinorSum_three_fin_four, hj00, h01, h02, h03, h10, h11, h12, h13,
      h20, h21, h22, h23, h30, h31, h32, h33]; dsimp [b17C1P, b17C1N]; ring,
    by rw [Matrix.det_fin_four_quartic_routh_hurwitz, hj00, h01, h02, h03, h10, h11, h12, h13,
      h20, h21, h22, h23, h30, h31, h32, h33]; dsimp [b17C0P, b17C0N]; ring⟩

private def b17BoundsOk (b xlo xhi vlo vhi zlo zhi : ℝ) : Prop :=
  1 < b ∧ 0 ≤ xlo ∧ 0 < vlo ∧ vlo ≤ vhi ∧
    vhi < eps0VBound (36 / 100) (11 / 100) (5 / 4) (48 / 100) b (2 / 10) (36 / 1000) ∧
    0 ≤ zlo ∧
    xlo ≤ 1 - 3 / 50 - vhi * (11 / 100) / (36 / 100) ∧
    1 - 3 / 50 - vlo * (11 / 100) / (36 / 100) ≤ xhi ∧
    zlo ≤ ((3 / 50) * (b - 1) - vhi * (2 / 10)) / ((3 / 50) * (48 / 100) + vhi * (16 / 100)) ∧
    ((3 / 50) * (b - 1) - vlo * (2 / 10)) / ((3 / 50) * (48 / 100) + vlo * (16 / 100)) ≤ zhi

private lemma b17_eq_in_interval {b xlo xhi vlo vhi zlo zhi : ℝ}
    (hbds : b17BoundsOk b xlo xhi vlo vhi zlo zhi)
    (hchg : (0 < b17P b vlo ∧ b17P b vhi < 0) ∨ (b17P b vlo < 0 ∧ 0 < b17P b vhi)) :
    ∃ v ∈ Ioo vlo vhi, let u := b17U b v; let J := b17J b u
      u ∈ posOrthant4 ∧ b17F b u = 0 ∧ u 0 ∈ Icc xlo xhi ∧ u 3 ∈ Icc zlo zhi ∧
      (-J.trace) = b17C3 (u 0) (u 3) ∧
      J.principalMinorSum 2 = b17C2P (u 0) v (u 3) - b17C2N b (u 0) ∧
      (-J.principalMinorSum 3) = b17C1P b (u 0) v (u 3) - b17C1N b (u 0) v ∧
      J.det = b17C0P (u 0) v (u 3) - b17C0N (u 0) v (u 3) := by
  rcases hbds with ⟨hb, _, hvlo, hvlohi, hvhi_bd, _, hx1, hx2, hz1, hz2⟩
  have hcont : ContinuousOn (b17P b) (Icc vlo vhi) :=
    (show Continuous fun w ↦ b17P b w from by simp only [b17P_eval]; fun_prop).continuousOn
  obtain ⟨v, hv_Icc, hv_root⟩ : ∃ v ∈ Icc vlo vhi, b17P b v = 0 := hchg.elim
    (fun h ↦ intermediate_value_Icc' hvlohi hcont ⟨h.2.le, h.1.le⟩)
    (fun h ↦ intermediate_value_Icc hvlohi hcont ⟨h.1.le, h.2.le⟩)
  have hv_Ioo : v ∈ Ioo vlo vhi := by
    rcases hchg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨lt_of_le_of_ne hv_Icc.1
      (fun h ↦ by subst h; linarith), lt_of_le_of_ne hv_Icc.2 (fun h ↦ by subst h; linarith)⟩
  have hv0 : 0 < v := hvlo.trans hv_Ioo.1
  have hv_yb : v ∈ Ioo (0 : ℝ)
      (eps0VBound (36 / 100) (11 / 100) (5 / 4) (48 / 100) b (2 / 10) (36 / 1000)) :=
    ⟨hv0, hv_Ioo.2.trans hvhi_bd⟩
  obtain ⟨hu_pos, hu_field⟩ := (eps0_interior_equilibrium_iff (by norm_num : (0 : ℝ) < 36 / 100)
    (by norm_num : (0 : ℝ) < 11 / 100) (by norm_num : (0 : ℝ) < 5 / 4)
    (by norm_num : (0 : ℝ) < 48 / 100) (by norm_num : (0 : ℝ) < 2 / 10)
    (by norm_num : (0 : ℝ) < 16 / 100) (by norm_num : (0 : ℝ) < 36 / 1000) (b17U b v)).mpr
    ⟨by norm_num [eps0Ye_def], hb, by simp [b17U, eps0Ye_def],
      by simpa [b17U] using hv_yb, by simpa [b17U, b17P] using hv_root, by simp [b17U]⟩
  have hXeq : ∀ w : ℝ, b17U b w 0 = 1 - 3 / 50 - w * (11 / 100) / (36 / 100) := fun w ↦ by
    rw [b17U, eps0EquilibriumOfV_apply_zero, eps0H_apply, eps0Ye_def]; ring
  have hZeq : ∀ w : ℝ, b17U b w 3 =
      ((3 / 50) * (b - 1) - w * (2 / 10)) / ((3 / 50) * (48 / 100) + w * (16 / 100)) := fun w ↦ by
    rw [b17U, eps0EquilibriumOfV_apply_three, eps0F_apply, eps0G_apply, eps0Ye_def]; ring
  have hvhi_f : 0 < (3 / 50) * (b - 1) - vhi * (2 / 10) := by
    have hvhi2 : vhi < (3 / 50 : ℝ) * (b - 1) / (2 / 10) :=
      hvhi_bd.trans_le (by
        rw [eps0VBound_def, show eps0Ye (5 / 4) (48 / 100) (36 / 1000) = 3 / 50 by
          rw [eps0Ye_def]; norm_num]
        exact min_le_right _ _)
    rw [lt_div_iff₀ (by norm_num)] at hvhi2; linarith
  have hvlo_pos : 0 < (3 / 50 : ℝ) * (48 / 100) + vlo * (16 / 100) := by linarith
  have hv_pos_den : 0 < (3 / 50 : ℝ) * (48 / 100) + v * (16 / 100) := by linarith [hv_Ioo.1]
  have hv_f_pos : 0 < (3 / 50) * (b - 1) - v * (2 / 10) := by linarith [hv_Ioo.2]
  obtain ⟨hc3, hc2, hc1, hc0⟩ := b17J_charpoly_coeffs hb hv_yb hv_root
  have hx_lo : xlo ≤ b17U b v 0 := hx1.trans (by rw [hXeq]; linarith [hv_Ioo.2])
  have hx_hi : b17U b v 0 ≤ xhi := le_trans (by rw [hXeq]; linarith [hv_Ioo.1]) hx2
  have hvhi_den : 0 < (3 / 50 : ℝ) * (48 / 100) + vhi * (16 / 100) := by
    linarith [hv_Ioo.1, hv_Ioo.2]
  have hz_lo : zlo ≤ b17U b v 3 := by
    refine hz1.trans ?_
    rw [hZeq, div_le_div_iff₀ hvhi_den hv_pos_den]
    nlinarith [hv_Ioo.2, hvhi_f, hvhi_den]
  have hz_hi : b17U b v 3 ≤ zhi := by
    refine le_trans ?_ hz2
    rw [hZeq, div_le_div_iff₀ hv_pos_den hvlo_pos]
    nlinarith [hv_Ioo.1, hv_f_pos, hvlo_pos]
  exact ⟨v, hv_Ioo, hu_pos, hu_field, ⟨hx_lo, hx_hi⟩, ⟨hz_lo, hz_hi⟩, hc3, hc2, hc1, hc0⟩

private lemma b17_stable_witness {b xlo xhi vlo vhi zlo zhi : ℝ}
    (hbds : b17BoundsOk b xlo xhi vlo vhi zlo zhi)
    (hP1 : 0 < b17P b vlo) (hP2 : b17P b vhi < 0)
    (hH : 0 < b17C3 xlo zlo ∧ 0 < b17C2P xlo vlo zlo - b17C2N b xhi ∧
      0 < b17C1P b xlo vlo zlo - b17C1N b xhi vhi ∧
      0 < b17C0P xlo vlo zlo - b17C0N xhi vhi zhi ∧
      0 < b17C3 xlo zlo * (b17C2P xlo vlo zlo - b17C2N b xhi) *
          (b17C1P b xlo vlo zlo - b17C1N b xhi vhi) -
          (b17C1P b xhi vhi zhi - b17C1N b xlo vlo) ^ 2 -
          b17C3 xhi zhi ^ 2 * (b17C0P xhi vhi zhi - b17C0N xlo vlo zlo)) :
    ∃ u ∈ posOrthant4, b17F b u = 0 ∧ u 2 ∈ Ioo vlo vhi ∧ (b17J b u).IsHurwitzStable ∧
      ODE.IsLocallyAsymptoticallyStable (b17F b) u ∧
      ODE.IsLocalAsympStableOn (b17F b) posOrthant4 u ∧
      ODE.IsLocalAsympStableOn (b17F b) nonnegOrthant4 u := by
  have ⟨hb, hx0, hvlo, _, _, hz0, _⟩ := hbds; rcases hH with ⟨hc3, hc2, hc1, hc0, hH3⟩
  obtain ⟨v, hv_Ioo, hu_pos, hu_f, hX, hZ, hc3_eq, hc2_eq, hc1_eq, hc0_eq⟩ :=
    b17_eq_in_interval hbds (Or.inl ⟨hP1, hP2⟩)
  set u := b17U b v; set J := b17J b u
  have hb0 : 0 ≤ b := (zero_lt_one.trans hb).le; have hv0 : 0 ≤ v := (hvlo.trans hv_Ioo.1).le
  have hu0 : 0 ≤ u 0 := hx0.trans hX.1; have hu3 : 0 ≤ u 3 := hz0.trans hZ.1
  have hxhi : 0 ≤ xhi := hu0.trans hX.2; have hvhi : 0 ≤ vhi := hv0.trans hv_Ioo.2.le
  have hzhi : 0 ≤ zhi := hu3.trans hZ.2
  obtain ⟨hc3_lo, hc3_hi, hc2_lo, hc1_lo, hc1_hi, hc0_lo, hc0_hi⟩ :
      b17C3 xlo zlo ≤ -J.trace ∧ -J.trace ≤ b17C3 xhi zhi ∧
      b17C2P xlo vlo zlo - b17C2N b xhi ≤ J.principalMinorSum 2 ∧
      b17C1P b xlo vlo zlo - b17C1N b xhi vhi ≤ -J.principalMinorSum 3 ∧
      -J.principalMinorSum 3 ≤ b17C1P b xhi vhi zhi - b17C1N b xlo vlo ∧
      b17C0P xlo vlo zlo - b17C0N xhi vhi zhi ≤ J.det ∧
      J.det ≤ b17C0P xhi vhi zhi - b17C0N xlo vlo zlo := by
    rw [hc3_eq, hc2_eq, hc1_eq, hc0_eq]
    dsimp [b17C3, b17C2P, b17C2N, b17C1P, b17C1N, b17C0P, b17C0N]
    refine ⟨by linarith [hX.1, hZ.1], by linarith [hX.2, hZ.2], ?_, ?_, ?_, ?_, ?_⟩ <;>
      gcongr <;> linarith only [hX.1, hX.2, hv_Ioo.1, hv_Ioo.2, hZ.1, hZ.2]
  have h1 := hc3.trans_le hc3_lo; have h2 := hc2.trans_le hc2_lo
  have h3 := hc1.trans_le hc1_lo; have h4 := hc0.trans_le hc0_lo
  have hHp : b17C3 xlo zlo * (b17C2P xlo vlo zlo - b17C2N b xhi) *
      (b17C1P b xlo vlo zlo - b17C1N b xhi vhi) ≤
      (-J.trace) * J.principalMinorSum 2 * (-J.principalMinorSum 3) := by gcongr
  have hHs1 : (-J.principalMinorSum 3) ^ 2 ≤
      (b17C1P b xhi vhi zhi - b17C1N b xlo vlo) ^ 2 := by gcongr
  have hHs2 : (-J.trace) ^ 2 * J.det ≤
      b17C3 xhi zhi ^ 2 * (b17C0P xhi vhi zhi - b17C0N xlo vlo zlo) := by gcongr
  have hJ : J.IsHurwitzStable := (Matrix.isHurwitzStable_fin_four_iff_minimal J).mpr
    ⟨by linarith, by linarith, h4, by linarith⟩
  have hlas := isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable hu_f
    (hasFDerivAt_viroField (36 / 100) 1 (11 / 100) (5 / 4) (48 / 100) 1 b (2 / 10)
      (16 / 100) (36 / 1000) 0 u) hJ
  have hpos := (ODE.isLocalAsympStableOn_iff_isLocallyAsymptoticallyStable_of_isOpen
    isOpen_posOrthant4 hu_pos).mpr hlas
  have hnn := isLocalAsympStableOn_of_las (posOrthant4_subset_nonnegOrthant4 hu_pos) hlas
  exact ⟨u, hu_pos, hu_f, by simpa [u, b17U] using hv_Ioo, hJ, hlas, hpos, hnn⟩

private lemma b17_bistability_pack {b vlo₁ vhi₁ vlo₂ vhi₂ xlo₁ xhi₁ zlo₁ zhi₁ : ℝ}
    (hb : 1 < b) (hgap : vhi₁ ≤ vlo₂)
    (hbds1 : b17BoundsOk b xlo₁ xhi₁ vlo₁ vhi₁ zlo₁ zhi₁)
    (hP1_lo : 0 < b17P b vlo₁) (hP1_hi : b17P b vhi₁ < 0)
    (hH1 : 0 < b17C3 xlo₁ zlo₁ ∧ 0 < b17C2P xlo₁ vlo₁ zlo₁ - b17C2N b xhi₁ ∧
      0 < b17C1P b xlo₁ vlo₁ zlo₁ - b17C1N b xhi₁ vhi₁ ∧
      0 < b17C0P xlo₁ vlo₁ zlo₁ - b17C0N xhi₁ vhi₁ zhi₁ ∧
      0 < b17C3 xlo₁ zlo₁ * (b17C2P xlo₁ vlo₁ zlo₁ - b17C2N b xhi₁) *
          (b17C1P b xlo₁ vlo₁ zlo₁ - b17C1N b xhi₁ vhi₁) -
          (b17C1P b xhi₁ vhi₁ zhi₁ - b17C1N b xlo₁ vlo₁) ^ 2 -
          b17C3 xhi₁ zhi₁ ^ 2 * (b17C0P xhi₁ vhi₁ zhi₁ - b17C0N xlo₁ vlo₁ zlo₁))
    (hvlo₂ : 0 < vlo₂) (hvlohi₂ : vlo₂ ≤ vhi₂)
    (hvhi₂_bd :
      vhi₂ < eps0VBound (36 / 100) (11 / 100) (5 / 4) (48 / 100) b (2 / 10) (36 / 1000))
    (hP2_lo : b17P b vlo₂ < 0) (hP2_hi : 0 < b17P b vhi₂)
    (hb0_lt : bCrit 1 (11 / 100) (2 / 10) < b) (hEStar_J : (b17J b (viroEStar (36 / 100) 1
      (11 / 100) 1 b (2 / 10))).IsHurwitzStable)
    (hR0 : 1 < basicReprNumber 1 (11 / 100) b (2 / 10)) :
    let f := b17F b
    let S : Set (Fin 4 → ℝ) := {u ∈ posOrthant4 | f u = 0}
    ∃ u₁ u₂ : Fin 4 → ℝ, u₁ 2 < u₂ 2 ∧ S = {u₁, u₂} ∧ S.ncard = 2 ∧
      (u₁ ∈ S ∧ u₁ 2 ∈ Ioo vlo₁ vhi₁ ∧ (b17J b u₁).IsHurwitzStable ∧
        ODE.IsLocallyAsymptoticallyStable f u₁ ∧
        ODE.IsLocalAsympStableOn f posOrthant4 u₁ ∧
        ODE.IsLocalAsympStableOn f nonnegOrthant4 u₁) ∧
      (u₂ ∈ S ∧ u₂ 2 ∈ Ioo vlo₂ vhi₂ ∧
        (b17J b u₂).det < 0 ∧ ¬ (b17J b u₂).IsHurwitzStable ∧
        ODE.IsLocalUnstableOn f posOrthant4 u₂ ∧
        ODE.IsLocalUnstableOn f nonnegOrthant4 u₂ ∧
        ¬ ODE.IsLyapunovStable f u₂) ∧
      ((b17J b (viroEStar (36 / 100) 1 (11 / 100) 1 b (2 / 10))).IsHurwitzStable ∧
        ODE.IsLocallyAsymptoticallyStable f (viroEStar (36 / 100) 1 (11 / 100) 1 b (2 / 10)) ∧
        ODE.IsLocalAsympStableOn f nonnegOrthant4
          (viroEStar (36 / 100) 1 (11 / 100) 1 b (2 / 10))) ∧
      (ODE.IsLocalUnstableOn f nonnegOrthant4 (viroE0) ∧ ¬ ODE.IsLyapunovStable f (viroE0)) ∧
      (ODE.IsLocalUnstableOn f nonnegOrthant4 (viroEK 1) ∧
        ¬ ODE.IsLyapunovStable f (viroEK 1)) := by
  intro f S
  obtain ⟨u₁, hu₁_pos, hu₁_f, hv₁, hJ1, hlas1, hpos1, hnn1⟩ :=
    b17_stable_witness hbds1 hP1_lo hP1_hi hH1
  have hcont : ContinuousOn (b17P b) (Icc vlo₂ vhi₂) :=
    (show Continuous fun w ↦ b17P b w from by simp only [b17P_eval]; fun_prop).continuousOn
  obtain ⟨v₂, hv₂_Icc, hv₂_root⟩ :=
    intermediate_value_Icc hvlohi₂ hcont ⟨hP2_lo.le, hP2_hi.le⟩
  have hv₂_Ioo : v₂ ∈ Ioo vlo₂ vhi₂ :=
    ⟨lt_of_le_of_ne hv₂_Icc.1 (fun h ↦ by subst h; linarith),
     lt_of_le_of_ne hv₂_Icc.2 (fun h ↦ by subst h; linarith)⟩
  let u₂ := b17U b v₂
  have hv₂_yb : v₂ ∈ Ioo (0 : ℝ)
      (eps0VBound (36 / 100) (11 / 100) (5 / 4) (48 / 100) b (2 / 10) (36 / 1000)) :=
    ⟨hvlo₂.trans hv₂_Ioo.1, hv₂_Ioo.2.trans hvhi₂_bd⟩
  obtain ⟨hu₂_pos, hu₂_f⟩ := (eps0_interior_equilibrium_iff (by norm_num : (0 : ℝ) < 36 / 100)
    (by norm_num : (0 : ℝ) < 11 / 100) (by norm_num : (0 : ℝ) < 5 / 4)
    (by norm_num : (0 : ℝ) < 48 / 100) (by norm_num : (0 : ℝ) < 2 / 10)
    (by norm_num : (0 : ℝ) < 16 / 100) (by norm_num : (0 : ℝ) < 36 / 1000) u₂).mpr
    ⟨by norm_num [eps0Ye_def], hb, by simp [u₂, b17U, eps0Ye_def],
      by simpa [u₂, b17U] using hv₂_yb, by simpa [u₂, b17U, b17P] using hv₂_root,
      by simp [u₂, b17U]⟩
  have hv₂_coord : u₂ 2 ∈ Ioo vlo₂ vhi₂ := by simpa [u₂, b17U] using hv₂_Ioo
  have h12 : u₁ 2 < u₂ 2 := hv₁.2.trans_le (hgap.trans hv₂_coord.1.le)
  have hne : u₁ ≠ u₂ := fun h ↦ h12.ne (congrFun h 2)
  have hno := eps0_no_stability_exchange_of_two_interior_eq (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hu₁_pos hu₁_f hu₂_pos hu₂_f h12
  obtain ⟨_, hS_fin, hS_le⟩ := eps0_at_most_two_interior_equilibria (b := b)
    (by norm_num : (0 : ℝ) < 36 / 100) (by norm_num : (0 : ℝ) < 11 / 100)
    (by norm_num : (0 : ℝ) < 5 / 4) (by norm_num : (0 : ℝ) < 48 / 100)
    (by norm_num : (0 : ℝ) < 2 / 10) (by norm_num : (0 : ℝ) < 16 / 100)
    (by norm_num : (0 : ℝ) < 36 / 1000)
  let F : Finset (Fin 4 → ℝ) := {u₁, u₂}
  have hF_sub : F ⊆ hS_fin.toFinset := fun u hu ↦ by
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hu
    rw [Set.Finite.mem_toFinset]; rcases hu with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
  have hF_card : F.card = 2 := Finset.card_pair hne
  have hS_le' : hS_fin.toFinset.card ≤ 2 := by
    rwa [← hS_fin.coe_toFinset, Set.ncard_coe_finset] at hS_le
  have hS_eq : S = (F : Set (Fin 4 → ℝ)) := by
    dsimp only [S, f, b17F]
    rw [← hS_fin.coe_toFinset, ← Finset.eq_of_subset_of_card_le hF_sub (by omega)]
  obtain ⟨hEStar_las, hEStar_nn⟩ := isLocallyAsymptoticallyStable_viroEStar_epsZero
    (betaV := 16 / 100) (rho := 5 / 4) (betaY := 48 / 100) (c := 36 / 1000)
    (by norm_num) (by norm_num) (by norm_num) hb0_lt hEStar_J
  have hb0_pos : 0 ≤ b := (zero_lt_one.trans hb).le
  exact ⟨u₁, u₂, h12, by simpa [F] using hS_eq, by rw [hS_eq, Set.ncard_coe_finset, hF_card],
    ⟨⟨hu₁_pos, hu₁_f⟩, hv₁, hJ1, hlas1, hpos1, hnn1⟩,
    ⟨⟨hu₂_pos, hu₂_f⟩, hv₂_coord, hno.2.2.2.1, hno.2.2.2.2.1,
      hno.2.2.2.2.2.1, hno.2.2.2.2.2.2.1, hno.2.2.2.2.2.2.2⟩,
    ⟨hEStar_J, hEStar_las, hEStar_nn⟩,
    ⟨isLocalUnstableOn_viroE0_nonnegOrthant4 (by norm_num) one_pos (by norm_num) zero_le_one
        hb0_pos,
      not_isLyapunovStable_viroE0 (by norm_num)⟩,
    ⟨isLocalUnstableOn_viroEK_nonnegOrthant4_of_one_lt_R0 one_pos (by norm_num) (by norm_num)
        one_pos hb0_pos (by norm_num) (by norm_num) hR0,
      not_isLyapunovStable_viroEK_of_one_lt_R0 one_pos (by norm_num) one_pos (by norm_num) hR0⟩⟩

/-- **`BiifT17` threshold summary (`inter.tex:68-97`)**: verifies `y_e = 3/50`, `b_0 = 31/11`,
positive critical discriminant, certified IVT intervals for `b_{1*}`, `b_{2*}`, `b_H`, `b_1`, and
`b_2`, and the strict ordering `b_{1*} < 0 < b_0 < b_1 < b_2 < b_{2*} < b_H`. -/
theorem biifT17_thresholds :
    let lam : ℝ := 36 / 100; let beta : ℝ := 11 / 100; let delta : ℝ := 2 / 10
    let betaV : ℝ := 16 / 100; let betaY : ℝ := 48 / 100; let rho : ℝ := 5 / 4
    let c : ℝ := 36 / 1000
    let b0 := bCrit 1 beta delta
    let b1 := eps0B1 lam beta rho betaY delta c
    let b2 := eps0B2 lam beta rho betaY delta c
    eps0Ye rho betaY c = 3 / 50 ∧ b0 = 31 / 11 ∧ 0 < eps0CritDiscr lam rho betaY c ∧
      (∃ b1s ∈ Ioo (-7 / 1000 : ℝ) (-6 / 1000), eps0Dis lam beta rho betaY b1s delta betaV c = 0) ∧
      (∃ b2s ∈ Ioo (1024 / 100 : ℝ) (1025 / 100),
        eps0Dis lam beta rho betaY b2s delta betaV c = 0) ∧
      (∃! b_H : ℝ, b0 < b_H ∧ viral3Phi lam beta delta b_H = 0) ∧
      (∃ b_H : ℝ, b0 < b_H ∧ viral3Phi lam beta delta b_H = 0 ∧
        b_H ∈ Ioo (1901 / 100 : ℝ) (1902 / 100)) ∧
      b1 ∈ Ioo (358 / 100 : ℝ) (359 / 100) ∧ b2 ∈ Ioo (866 / 100 : ℝ) (867 / 100) ∧
      (∃ b1s b2s b_H : ℝ,
        eps0Dis lam beta rho betaY b1s delta betaV c = 0 ∧
        eps0Dis lam beta rho betaY b2s delta betaV c = 0 ∧
        b0 < b_H ∧ viral3Phi lam beta delta b_H = 0 ∧
        b1s < 0 ∧ 0 < b0 ∧ b0 < b1 ∧ b1 < b2 ∧ b2 < b2s ∧ b2s < b_H) := by
  intro lam beta delta betaV betaY rho c b0 b1 b2
  have hye : eps0Ye rho betaY c = 3 / 50 := by norm_num [eps0Ye_def, rho, betaY, c]
  have hb0 : b0 = 31 / 11 := by norm_num [b0, bCrit_def, beta, delta]
  have hdisc : 0 < eps0CritDiscr lam rho betaY c := by
    norm_num [eps0CritDiscr_def, lam, rho, betaY, c]
  have hdis_cont : Continuous fun b : ℝ ↦ eps0Dis lam beta rho betaY b delta betaV c := by
    simp only [eps0Dis_def, Cubic.discr, eps0A0_def]; fun_prop
  have hd_m7 : eps0Dis lam beta rho betaY (-7 / 1000) delta betaV c < 0 := by
    norm_num [eps0Dis_def, Cubic.discr, eps0A2_def, eps0A1_def, eps0A0_def, eps0Ye_def,
      bCrit_def, lam, beta, delta, betaV, betaY, rho, c]
  have hd_m6 : 0 < eps0Dis lam beta rho betaY (-6 / 1000) delta betaV c := by
    norm_num [eps0Dis_def, Cubic.discr, eps0A2_def, eps0A1_def, eps0A0_def, eps0Ye_def,
      bCrit_def, lam, beta, delta, betaV, betaY, rho, c]
  have hd_1024 : 0 < eps0Dis lam beta rho betaY (1024 / 100) delta betaV c := by
    norm_num [eps0Dis_def, Cubic.discr, eps0A2_def, eps0A1_def, eps0A0_def, eps0Ye_def,
      bCrit_def, lam, beta, delta, betaV, betaY, rho, c]
  have hd_1025 : eps0Dis lam beta rho betaY (1025 / 100) delta betaV c < 0 := by
    norm_num [eps0Dis_def, Cubic.discr, eps0A2_def, eps0A1_def, eps0A0_def, eps0Ye_def,
      bCrit_def, lam, beta, delta, betaV, betaY, rho, c]
  obtain ⟨b1s, hb1s_Icc, hb1s_eq⟩ := intermediate_value_Icc
    (by norm_num : (-7 / 1000 : ℝ) ≤ -6 / 1000) hdis_cont.continuousOn ⟨hd_m7.le, hd_m6.le⟩
  have hb1s_Ioo : b1s ∈ Ioo (-7 / 1000 : ℝ) (-6 / 1000) :=
    ⟨lt_of_le_of_ne hb1s_Icc.1 (fun h ↦ by subst h; linarith),
     lt_of_le_of_ne hb1s_Icc.2 (fun h ↦ by subst h; linarith)⟩
  obtain ⟨b2s, hb2s_Icc, hb2s_eq⟩ := intermediate_value_Icc'
    (by norm_num : (1024 / 100 : ℝ) ≤ 1025 / 100) hdis_cont.continuousOn ⟨hd_1025.le, hd_1024.le⟩
  have hb2s_Ioo : b2s ∈ Ioo (1024 / 100 : ℝ) (1025 / 100) :=
    ⟨lt_of_le_of_ne hb2s_Icc.1 (fun h ↦ by subst h; linarith),
     lt_of_le_of_ne hb2s_Icc.2 (fun h ↦ by subst h; linarith)⟩
  have huniq := viral3Phi_existsUnique_root_gt_bCrit (lam := lam) (beta := beta) (delta := delta)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨b_H, ⟨hbH0, hbH⟩, hbH_uniq⟩ := huniq
  have hphi_1901 : 0 < viral3Phi lam beta delta (1901 / 100) := by
    norm_num [viral3Phi_def, viral3PhiB4_def, viral3PhiB3_def, viral3PhiB2_def,
      viral3PhiB1_def, viral3PhiB0_def, lam, beta, delta]
  have hphi_1902 : viral3Phi lam beta delta (1902 / 100) < 0 := by
    norm_num [viral3Phi_def, viral3PhiB4_def, viral3PhiB3_def, viral3PhiB2_def,
      viral3PhiB1_def, viral3PhiB0_def, lam, beta, delta]
  have hbH_lo : (1901 / 100 : ℝ) < b_H := (viral3Phi_pos_iff_lt_root (by norm_num) (by norm_num)
    (by norm_num) hbH0 hbH (by rw [← show b0 = bCrit 1 beta delta from rfl, hb0]; norm_num)).mp
    hphi_1901
  have hbH_hi : b_H < 1902 / 100 := by
    by_contra hge; push Not at hge
    have hlt_1902 : bCrit 1 beta delta ≤ 1902 / 100 := by
      rw [← show b0 = bCrit 1 beta delta from rfl, hb0]; norm_num
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [← heq] at hbH; linarith
    · exact absurd ((viral3Phi_pos_iff_lt_root (by norm_num) (by norm_num) (by norm_num)
        hbH0 hbH hlt_1902).mpr hlt) (not_lt_of_gt hphi_1902)
  have hrad_lo : (10060 / 100000 : ℝ) < Real.sqrt (lam * eps0CritDiscr lam rho betaY c) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num [eps0CritDiscr_def, lam, rho, betaY, c]
  have hrad_hi : Real.sqrt (lam * eps0CritDiscr lam rho betaY c) < 10061 / 100000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num [eps0CritDiscr_def, lam, rho, betaY, c]
  have hb1_Ioo : b1 ∈ Ioo (358 / 100 : ℝ) (359 / 100) := by
    have hval1 : 2 * beta * c - delta * lam * (c - rho * betaY) = 3033 / 62500 := by
      norm_num [lam, beta, rho, betaY, delta, c]
    have hden : 2 * beta * c = 792 / 100000 := by norm_num [beta, c]
    have hdel : delta = 2 / 10 := by norm_num [delta]
    dsimp [b1]; rw [eps0B1_def, hval1, hden, hdel]
    constructor <;> linarith
  have hb2_Ioo : b2 ∈ Ioo (866 / 100 : ℝ) (867 / 100) := by
    have hval1 : 2 * beta * c - delta * lam * (c - rho * betaY) = 3033 / 62500 := by
      norm_num [lam, beta, rho, betaY, delta, c]
    have hden : 2 * beta * c = 792 / 100000 := by norm_num [beta, c]
    have hdel : delta = 2 / 10 := by norm_num [delta]
    dsimp [b2]; rw [eps0B2_def, hval1, hden, hdel]
    constructor <;> linarith
  refine ⟨hye, hb0, hdisc, ⟨b1s, hb1s_Ioo, hb1s_eq⟩, ⟨b2s, hb2s_Ioo, hb2s_eq⟩,
    ⟨b_H, ⟨hbH0, hbH⟩, hbH_uniq⟩, ⟨b_H, hbH0, hbH, hbH_lo, hbH_hi⟩, hb1_Ioo, hb2_Ioo, b1s, b2s,
    b_H, hb1s_eq, hb2s_eq, hbH0, hbH, by linarith [hb1s_Ioo.2], by linarith [hb0],
    by linarith [hb0, hb1_Ioo.1], by linarith [hb1_Ioo.2, hb2_Ioo.1],
    by linarith [hb2_Ioo.2, hb2s_Ioo.1], by linarith [hb2s_Ioo.2, hbH_lo]⟩

/-- **`BiifT17` bistability witness at `b = 9.5 ∈ (b_2, b_{2*})`** (`inter.tex:166-190`, Fig.
`P22`): exact classification `S = {u₁, u₂}` (`S.ncard = 2`), `E_im = u₁` (`v ∈ (1.59, 1.60)`)
Hurwitz stable and LAS, `E_+ = u₂` (`v ∈ (2.18, 2.19)`) unstable (`det < 0`), `E_*` LAS, and
`E_0, E_K` unstable. -/
theorem biifT17_b9_5_bistability :
    let lam : ℝ := 36 / 100; let beta : ℝ := 11 / 100; let delta : ℝ := 2 / 10
    let betaV : ℝ := 16 / 100; let betaY : ℝ := 48 / 100; let rho : ℝ := 5 / 4
    let c : ℝ := 36 / 1000; let b : ℝ := 19 / 2
    let f := viroField lam 1 beta rho betaY 1 b delta betaV c 0
    let S : Set (Fin 4 → ℝ) := {u ∈ posOrthant4 | f u = 0}
    0 < eps0Dis lam beta rho betaY b delta betaV c ∧
      ∃ u₁ u₂ : Fin 4 → ℝ, u₁ 2 < u₂ 2 ∧ S = {u₁, u₂} ∧ S.ncard = 2 ∧
        (u₁ ∈ S ∧ u₁ 2 ∈ Ioo (159 / 100 : ℝ) (160 / 100) ∧
          (viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0 u₁).IsHurwitzStable ∧
          ODE.IsLocallyAsymptoticallyStable f u₁ ∧
          ODE.IsLocalAsympStableOn f posOrthant4 u₁ ∧
          ODE.IsLocalAsympStableOn f nonnegOrthant4 u₁) ∧
        (u₂ ∈ S ∧ u₂ 2 ∈ Ioo (218 / 100 : ℝ) (219 / 100) ∧
          (viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0 u₂).det < 0 ∧
          ¬ (viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0 u₂).IsHurwitzStable ∧
          ODE.IsLocalUnstableOn f posOrthant4 u₂ ∧
          ODE.IsLocalUnstableOn f nonnegOrthant4 u₂ ∧
          ¬ ODE.IsLyapunovStable f u₂) ∧
        ((viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0
            (viroEStar lam 1 beta 1 b delta)).IsHurwitzStable ∧
          ODE.IsLocallyAsymptoticallyStable f (viroEStar lam 1 beta 1 b delta) ∧
          ODE.IsLocalAsympStableOn f nonnegOrthant4 (viroEStar lam 1 beta 1 b delta)) ∧
        (ODE.IsLocalUnstableOn f nonnegOrthant4 (viroE0) ∧ ¬ ODE.IsLyapunovStable f (viroE0)) ∧
        (ODE.IsLocalUnstableOn f nonnegOrthant4 (viroEK 1) ∧
          ¬ ODE.IsLyapunovStable f (viroEK 1)) := by
  have hdis : 0 < eps0Dis (36 / 100) (11 / 100) (5 / 4) (48 / 100) (19 / 2)
      (2 / 10) (16 / 100) (36 / 1000) := by
    norm_num [eps0Dis_def, Cubic.discr, eps0A2_def, eps0A1_def, eps0A0_def, eps0Ye_def,
      bCrit_def]
  obtain ⟨_, _, hdisc, _, _, _, ⟨b_H, hbH0, hbH, hbH_lo, _⟩, _, hb2_Ioo, _⟩ := biifT17_thresholds
  have hJ_EStar :
      (b17J (19 / 2) (viroEStar (36 / 100) 1 (11 / 100) 1 (19 / 2) (2 / 10))).IsHurwitzStable := by
    refine (isHurwitzStable_viroJacobian_viroEStar_epsZero_iff_sdiff_Icc (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hdisc.le hbH0 hbH
      (by norm_num)).mpr ⟨⟨by norm_num [bCrit_def], by linarith⟩, ?_⟩
    simp only [mem_Icc, not_and, not_le]; intro _; exact hb2_Ioo.2.trans (by norm_num)
  refine ⟨hdis, b17_bistability_pack (b := 19 / 2) (by norm_num) (by norm_num)
    (xlo₁ := 451 / 1000) (xhi₁ := 455 / 1000) (vlo₁ := 159 / 100) (vhi₁ := 160 / 100)
    (zlo₁ := 667 / 1000) (zhi₁ := 678 / 1000)
    (by norm_num [b17BoundsOk, eps0VBound_def, eps0Ye_def])
    (by norm_num [b17P_eval]) (by norm_num [b17P_eval])
    (by norm_num [b17C3, b17C2P, b17C2N, b17C1P, b17C1N, b17C0P, b17C0N])
    (by norm_num) (by norm_num) (by norm_num [eps0VBound_def, eps0Ye_def])
    (by norm_num [b17P_eval]) (by norm_num [b17P_eval])
    (by norm_num [bCrit_def]) hJ_EStar (by norm_num [basicReprNumber_def])⟩

/-- **`BiifT17` bistability witness at `b = 10 ∈ (b_2, b_{2*})`** (`inter.tex:186`, Fig.
`fig:P22(c)`): exact classification `S = {u₁, u₂}` (`S.ncard = 2`), `E_im = u₁` (`v ∈ (1.72, 1.74)`)
Hurwitz stable and LAS, `E_+ = u₂` (`v ∈ (2.06, 2.07)`) unstable (`det < 0`), `E_*` LAS, and
`E_0, E_K` unstable. -/
theorem biifT17_b10_bistability :
    let lam : ℝ := 36 / 100; let beta : ℝ := 11 / 100; let delta : ℝ := 2 / 10
    let betaV : ℝ := 16 / 100; let betaY : ℝ := 48 / 100; let rho : ℝ := 5 / 4
    let c : ℝ := 36 / 1000; let b : ℝ := 10
    let f := viroField lam 1 beta rho betaY 1 b delta betaV c 0
    let S : Set (Fin 4 → ℝ) := {u ∈ posOrthant4 | f u = 0}
    0 < eps0Dis lam beta rho betaY b delta betaV c ∧
      ∃ u₁ u₂ : Fin 4 → ℝ, u₁ 2 < u₂ 2 ∧ S = {u₁, u₂} ∧ S.ncard = 2 ∧
        (u₁ ∈ S ∧ u₁ 2 ∈ Ioo (172 / 100 : ℝ) (174 / 100) ∧
          (viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0 u₁).IsHurwitzStable ∧
          ODE.IsLocallyAsymptoticallyStable f u₁ ∧
          ODE.IsLocalAsympStableOn f posOrthant4 u₁ ∧
          ODE.IsLocalAsympStableOn f nonnegOrthant4 u₁) ∧
        (u₂ ∈ S ∧ u₂ 2 ∈ Ioo (206 / 100 : ℝ) (207 / 100) ∧
          (viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0 u₂).det < 0 ∧
          ¬ (viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0 u₂).IsHurwitzStable ∧
          ODE.IsLocalUnstableOn f posOrthant4 u₂ ∧
          ODE.IsLocalUnstableOn f nonnegOrthant4 u₂ ∧
          ¬ ODE.IsLyapunovStable f u₂) ∧
        ((viroJacobian lam 1 beta rho betaY 1 b delta betaV c 0
            (viroEStar lam 1 beta 1 b delta)).IsHurwitzStable ∧
          ODE.IsLocallyAsymptoticallyStable f (viroEStar lam 1 beta 1 b delta) ∧
          ODE.IsLocalAsympStableOn f nonnegOrthant4 (viroEStar lam 1 beta 1 b delta)) ∧
        (ODE.IsLocalUnstableOn f nonnegOrthant4 (viroE0) ∧ ¬ ODE.IsLyapunovStable f (viroE0)) ∧
        (ODE.IsLocalUnstableOn f nonnegOrthant4 (viroEK 1) ∧
          ¬ ODE.IsLyapunovStable f (viroEK 1)) := by
  have hdis : 0 < eps0Dis (36 / 100) (11 / 100) (5 / 4) (48 / 100) 10
      (2 / 10) (16 / 100) (36 / 1000) := by
    norm_num [eps0Dis_def, Cubic.discr, eps0A2_def, eps0A1_def, eps0A0_def, eps0Ye_def,
      bCrit_def]
  obtain ⟨_, _, hdisc, _, _, _, ⟨b_H, hbH0, hbH, hbH_lo, _⟩, _, hb2_Ioo, _⟩ := biifT17_thresholds
  have hJ_EStar : (b17J 10 (viroEStar (36 / 100) 1 (11 / 100) 1 10 (2 / 10))).IsHurwitzStable := by
    refine (isHurwitzStable_viroJacobian_viroEStar_epsZero_iff_sdiff_Icc (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hdisc.le hbH0 hbH
      (by norm_num)).mpr ⟨⟨by norm_num [bCrit_def], by linarith⟩, ?_⟩
    simp only [mem_Icc, not_and, not_le]; intro _; exact hb2_Ioo.2.trans (by norm_num)
  refine ⟨hdis, b17_bistability_pack (b := 10) (by norm_num) (by norm_num)
    (xlo₁ := 408 / 1000) (xhi₁ := 415 / 1000) (vlo₁ := 172 / 100) (vhi₁ := 174 / 100)
    (zlo₁ := 625 / 1000) (zhi₁ := 645 / 1000)
    (by norm_num [b17BoundsOk, eps0VBound_def, eps0Ye_def])
    (by norm_num [b17P_eval]) (by norm_num [b17P_eval])
    (by norm_num [b17C3, b17C2P, b17C2N, b17C1P, b17C1N, b17C0P, b17C0N])
    (by norm_num) (by norm_num) (by norm_num [eps0VBound_def, eps0Ye_def])
    (by norm_num [b17P_eval]) (by norm_num [b17P_eval])
    (by norm_num [bCrit_def]) hJ_EStar (by norm_num [basicReprNumber_def])⟩

/-- **`BiifT17` limit-cycle regime `b = 23 > b_H` (`inter.tex:195-209`, Fig. `PHI`)**:
`Dis(23) < 0`, `b_H < 23`, there are zero interior equilibria in `posOrthant4` (`P(23, v) > 0` for
all `v ≥ 0`), and every equilibrium in `nonnegOrthant4` (`E_0`, `E_K`, `E_*`) is unstable on
`nonnegOrthant4` and not Lyapunov stable. -/
theorem biifT17_b23_no_stable_attractor :
    let lam : ℝ := 36 / 100; let beta : ℝ := 11 / 100; let delta : ℝ := 2 / 10
    let betaV : ℝ := 16 / 100; let betaY : ℝ := 48 / 100; let rho : ℝ := 5 / 4
    let c : ℝ := 36 / 1000; let b : ℝ := 23
    let f := viroField lam 1 beta rho betaY 1 b delta betaV c 0
    eps0Dis lam beta rho betaY b delta betaV c < 0 ∧
      (∃ b_H : ℝ, bCrit 1 beta delta < b_H ∧ viral3Phi lam beta delta b_H = 0 ∧ b_H < b) ∧
      (∀ v ≥ (0 : ℝ), 0 < eps0P lam beta rho betaY b delta betaV c v) ∧
      {u ∈ posOrthant4 | f u = 0} = ∅ ∧
      (∀ u ∈ nonnegOrthant4, f u = 0 →
        ODE.IsLocalUnstableOn f nonnegOrthant4 u ∧ ¬ ODE.IsLyapunovStable f u) ∧
      (ODE.IsLocalUnstableOn f nonnegOrthant4 (viroE0) ∧ ¬ ODE.IsLyapunovStable f (viroE0)) ∧
      (ODE.IsLocalUnstableOn f nonnegOrthant4 (viroEK 1) ∧
        ¬ ODE.IsLyapunovStable f (viroEK 1)) ∧
      (ODE.IsLocalUnstableOn f nonnegOrthant4 (viroEStar lam 1 beta 1 b delta) ∧
        ¬ ODE.IsLyapunovStable f (viroEStar lam 1 beta 1 b delta)) := by
  intro lam beta delta betaV betaY rho c b f
  have hdis : eps0Dis lam beta rho betaY b delta betaV c < 0 := by
    norm_num [eps0Dis_def, Cubic.discr, eps0A2_def, eps0A1_def, eps0A0_def, eps0Ye_def,
      bCrit_def, lam, beta, delta, betaV, betaY, rho, c, b]
  obtain ⟨_, _, _, _, _, _, ⟨b_H, hbH0, hbH, _, hbH_hi⟩, _, _, _⟩ := biifT17_thresholds
  have hbH_lt : b_H < b := hbH_hi.trans (by norm_num [b])
  have hP_pos : ∀ v ≥ (0 : ℝ), 0 < eps0P lam beta rho betaY b delta betaV c v := fun v hv ↦ by
    have hsplit : eps0P lam beta rho betaY b delta betaV c v =
        v * (v - 2) ^ 2 + ((607 / 550) * v ^ 2 - (290377 / 75625) * v + 22356 / 3025) := by
      rw [eps0P_apply, eps0A2_def, eps0A1_def, eps0A0_def, eps0Ye_def, bCrit_def]
      dsimp [lam, beta, delta, betaV, betaY, rho, c, b]; ring
    have hquad_pos : 0 < (607 / 550 : ℝ) * v ^ 2 - (290377 / 75625) * v + 22356 / 3025 := by
      nlinarith [sq_nonneg ((607 / 550 : ℝ) * v - 290377 / 151250)]
    rw [hsplit]
    linarith [mul_nonneg hv (sq_nonneg (v - 2))]
  have hS_empty : {u ∈ posOrthant4 | f u = 0} = ∅ := by
    ext u; simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hu, hf⟩
    obtain ⟨_, _, _, hv_mem, hPv, _⟩ := (eps0_interior_equilibrium_iff (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) u).mp ⟨hu, hf⟩
    linarith [hP_pos (u 2) hv_mem.1.le, hPv]
  have hE0 : ODE.IsLocalUnstableOn f nonnegOrthant4 (viroE0) ∧
      ¬ ODE.IsLyapunovStable f (viroE0) :=
    ⟨isLocalUnstableOn_viroE0_nonnegOrthant4 (by norm_num) one_pos (by norm_num) zero_le_one
        (by norm_num),
      not_isLyapunovStable_viroE0 (by norm_num)⟩
  have hR0 : 1 < basicReprNumber 1 beta b delta := by norm_num [basicReprNumber_def, beta, b, delta]
  have hEK : ODE.IsLocalUnstableOn f nonnegOrthant4 (viroEK 1) ∧
      ¬ ODE.IsLyapunovStable f (viroEK 1) :=
    ⟨isLocalUnstableOn_viroEK_nonnegOrthant4_of_one_lt_R0 one_pos (by norm_num) (by norm_num)
        one_pos (by norm_num) (by norm_num) (by norm_num) hR0,
      not_isLyapunovStable_viroEK_of_one_lt_R0 one_pos (by norm_num) one_pos (by norm_num) hR0⟩
  have hEStar : ODE.IsLocalUnstableOn f nonnegOrthant4 (viroEStar lam 1 beta 1 b delta) ∧
      ¬ ODE.IsLyapunovStable f (viroEStar lam 1 beta 1 b delta) :=
    isLocalUnstableOn_viroEStar_epsZero_of_bH_lt (by norm_num) (by norm_num) (by norm_num)
      hbH0 hbH hbH_lt
  have hall_eq : ∀ u ∈ nonnegOrthant4, f u = 0 →
      ODE.IsLocalUnstableOn f nonnegOrthant4 u ∧ ¬ ODE.IsLyapunovStable f u := by
    intro u hunn hf
    have h03 : u 0 = 0 ∨ u 3 = 0 := by
      by_contra hnot; push Not at hnot
      have hu0 : 0 < u 0 := lt_of_le_of_ne (mem_nonnegOrthant4_iff.mp hunn 0) hnot.1.symm
      have hu3 : 0 < u 3 := lt_of_le_of_ne (mem_nonnegOrthant4_iff.mp hunn 3) hnot.2.symm
      have h3 : u 3 * (rho * betaY * u 1 - c) = 0 := by
        simpa [f, viroField_apply_three] using congrFun hf 3
      have hy_pos : 0 < u 1 := by
        have hy_eq : u 1 = c / (rho * betaY) := by
          rw [eq_div_iff (by positivity : rho * betaY ≠ 0)]
          linarith [(mul_eq_zero.mp h3).resolve_left hu3.ne']
        rw [hy_eq]; positivity
      have hu2 : 0 < u 2 := by
        refine lt_of_le_of_ne (mem_nonnegOrthant4_iff.mp hunn 2) fun hv0 ↦ ?_
        have h1 : beta * u 0 * u 2 - u 1 - betaY * u 1 * u 3 = 0 := by
          simpa [f, viroField_apply_one] using congrFun hf 1
        rw [← hv0, mul_zero, zero_sub] at h1
        linarith [mul_pos (mul_pos (by norm_num : 0 < betaY) hy_pos) hu3]
      have hu_pos : u ∈ posOrthant4 := mem_posOrthant4_iff.mpr fun i ↦ by
        rcases fin4_cases_w i with rfl | rfl | rfl | rfl
        exacts [hu0, hy_pos, hu2, hu3]
      have : u ∈ ({u ∈ posOrthant4 | f u = 0} : Set (Fin 4 → ℝ)) := ⟨hu_pos, hf⟩
      rw [hS_empty] at this; exact this
    rcases viroField_eq_zero_of_zero_or_three (Or.inl rfl) (by norm_num) one_ne_zero
      (by norm_num) (by norm_num) (by norm_num) one_ne_zero (by norm_num [b]) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hf h03 with rfl | rfl | rfl | rfl
    · exact hE0
    · exact hEK
    · exact hEStar
    · exact absurd hunn (viroEN_mem_not_nonnegOrthant4 0 one_pos (by norm_num))
  exact ⟨hdis, ⟨b_H, hbH0, hbH, hbH_lt⟩, hP_pos, hS_empty, hall_eq, hE0, hEK, hEStar⟩

end Papers.arxiv_2210_00401
