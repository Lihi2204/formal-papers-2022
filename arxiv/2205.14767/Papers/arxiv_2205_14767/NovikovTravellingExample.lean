module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. E. Barnes, A. N. W. Hone, M.
   Senthilvelan, S. Stalin, "Similarity reductions of peakon equations: integrable cubic
   equations", arXiv:2205.14767 (v1), https://arxiv.org/abs/2205.14767v1, DOI:
   https://doi.org/10.1088/1751-8121/ac9653. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14767.NovikovTravellingSpacetime
import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization

/-!
# Example 3.3: Unconditional Global Periodic Travelling-Wave Solution of Novikov's Equation

This module formalizes Example 3.3 (`\label{vntravplot}`, Section 3.2) of L. E. Barnes, A. N. W.
Hone, M. Senthilvelan, and S. Stalin, *Similarity reductions of peakon equations: integrable cubic
equations* (`arXiv:2205.14767v1`), under standard Lean axioms.

On the canonical rectangular lattice `exampleCubicLattice` (`g₂ = 4`, `g₃ = -1`), intermediate
value existence produces the exact real parameter `W ∈ (1, halfPeriod₁.re)` satisfying `℘(W) = 1`
and `℘'(W) = -1` (hence `℘''(W) = 4`, `c̃ = 1 / 8`, `e = 3 / 4`, `c = √23 / (8 √2)`), together
with complex-conjugate pole parameters `Wplus`, `Wminus = star Wplus` satisfying `℘(W±) = 1 ± √2 i`
and `℘'(W+) = -√23 i`. Applying `novikovTrav_global_periodic_solves_novikov` yields an unconditional
global $C^\infty$ bounded non-constant $T$-periodic Novikov travelling-wave solution on
$\mathbb{R} \times \mathbb{R}$ with exact real period
$T = 2\big(\omega_1(\zeta_L(W_+) + \zeta_L(W_-)) - (W_+ + W_-)\zeta_L(\omega_1)\big) > 0$.

## Main declarations

* `Papers.arxiv_2205_14767.novikovTravExample33_exists_W`,
* `Papers.arxiv_2205_14767.novikovTravExample33_exists_Wpm`,
* `Papers.arxiv_2205_14767.novikovTravExample33_exists_global_periodic_solution`.

## Source correspondence

* `cubicpeakonreduction.tex`: Section 3.2, Example 3.3
  (`\label{vntravplot}`, lines 1584–1645).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter PeriodPair Set Topology
open scoped ContDiff

namespace Papers.arxiv_2205_14767

private lemma complex_eq_ofReal_of_im_eq_zero {z : ℂ} (hz : z.im = 0) : z = (z.re : ℂ) :=
  Complex.ext rfl hz

/-- **Existence of the Example 3.3 parameter `W` and velocity `c`**: on `L = exampleCubicLattice`
(`g₂ = 4`, `g₃ = -1`), there exists `W ∈ (1, L.halfPeriod₁.re)` such that `(W : ℂ) ∉ L.lattice`,
`℘[L] (W : ℂ) = 1`, `℘'[L] (W : ℂ) = -1`, `deriv ℘'[L] (W : ℂ) = 4`,
`novikovTravCtilde L (W : ℂ) = 1 / 8`, `novikovTravConstE L (W : ℂ) = 3 / 4`, and
`c = Real.sqrt 23 / (8 * Real.sqrt 2) > 0` satisfies `(c : ℂ) ^ 2 = 23 / 128`. -/
theorem novikovTravExample33_exists_W :
    let L := exampleCubicLattice
    ∃ W : ℝ, 1 < W ∧ W < L.halfPeriod₁.re ∧ (W : ℂ) ∉ L.lattice ∧
      ℘[L] (W : ℂ) = 1 ∧ ℘'[L] (W : ℂ) = -1 ∧
      deriv ℘'[L] (W : ℂ) = 4 ∧ novikovTravCtilde L (W : ℂ) = 1 / 8 ∧
      novikovTravConstE L (W : ℂ) = 3 / 4 ∧
      novikovTravVelocityCSq L (W : ℂ) = 23 / 128 ∧
      ((Real.sqrt 23 / (8 * Real.sqrt 2) : ℝ) : ℂ) ^ 2 = novikovTravVelocityCSq L (W : ℂ) := by
  let L := exampleCubicLattice
  have hL := exampleCubicLattice_isRectangularBasis
  obtain ⟨h1_lt_h1, -, hP1_gt, -, -, -, -⟩ := exampleCubicLattice_halfPeriod₁_gt_one
  obtain ⟨-, -, -, -, he₁_gt, he₁_lt, -, -, -⟩ := exampleCubicLattice_roots
  let p : ℝ → ℝ := fun t ↦ (℘[L] (t : ℂ)).re
  have hp_cont : ContinuousOn p (Set.Icc 1 L.halfPeriod₁.re) := fun t ht ↦ by
    have ht_not : (t : ℂ) ∉ L.lattice :=
      hL.real_notMem_lattice_of_Ioc (by linarith [ht.1]) ht.2
    have h_an : ContinuousAt (fun x : ℂ ↦ ℘[L] x) (t : ℂ) :=
      (L.analyticOnNhd_weierstrassP (t : ℂ) ht_not).continuousAt
    exact (Complex.continuous_re.continuousAt.comp
      (h_an.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have hp_h1 : p L.halfPeriod₁.re = L.e₁.re := by
    dsimp only [p]; rw [L.e₁_def, ← hL.halfPeriod₁_eq_ofReal]
  have h1_mem : (1 : ℝ) ∈ Set.Icc (p L.halfPeriod₁.re) (p 1) := by
    rw [hp_h1]; exact ⟨he₁_lt.le, by simpa [p] using hP1_gt.le.trans' (by norm_num)⟩
  obtain ⟨W, hW_mem, hWp_re⟩ :=
    intermediate_value_Icc' h1_lt_h1.le hp_cont h1_mem
  have hW_gt : 1 < W := lt_of_le_of_ne hW_mem.1 fun h ↦ by
    rw [← h] at hWp_re; dsimp only [p] at hWp_re; norm_num at hWp_re; linarith
  have hW_lt : W < L.halfPeriod₁.re := lt_of_le_of_ne hW_mem.2 fun h ↦ by
    rw [h, hp_h1] at hWp_re; linarith
  have hW_notMem : (W : ℂ) ∉ L.lattice :=
    hL.real_notMem_lattice_of_Ioc (by linarith) hW_lt.le
  have h℘W : ℘[L] (W : ℂ) = 1 := by
    refine Complex.ext ?_ (weierstrassP_real_im hL.g₂_im hL.g₃_im W)
    exact_mod_cast hWp_re
  have hD_im : (℘'[L] (W : ℂ)).im = 0 := derivWeierstrassP_real_im hL.g₂_im hL.g₃_im W
  have hD_sq : (℘'[L] (W : ℂ)).re ^ 2 = 1 := by
    have hsq := L.derivWeierstrassP_sq (W : ℂ) hW_notMem
    rw [exampleCubicLattice_g₂, exampleCubicLattice_g₃, h℘W,
      complex_eq_ofReal_of_im_eq_zero hD_im] at hsq
    have hre : (((℘'[L] (W : ℂ)).re ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      push_cast; linear_combination hsq
    exact_mod_cast hre
  have hD_neg : (℘'[L] (W : ℂ)).re < 0 :=
    hL.derivWeierstrassP_real_re_neg_of_Ioo (by linarith) hW_lt
  have hD_re : (℘'[L] (W : ℂ)).re = -1 := by nlinarith
  have h℘'W : ℘'[L] (W : ℂ) = -1 := by
    rw [complex_eq_ofReal_of_im_eq_zero hD_im, hD_re]; norm_num
  obtain ⟨hW'', hct, he, hc2, -⟩ := novikovTravExample_params L hW_notMem
    exampleCubicLattice_g₂ exampleCubicLattice_g₃ h℘W h℘'W
  have hc_sq : ((Real.sqrt 23 / (8 * Real.sqrt 2) : ℝ) : ℂ) ^ 2 = 23 / 128 := by
    have hc_re : (Real.sqrt 23 / (8 * Real.sqrt 2)) ^ 2 = 23 / 128 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    rw [← Complex.ofReal_pow, hc_re]; norm_num
  exact ⟨W, hW_gt, hW_lt, hW_notMem, h℘W, h℘'W, hW'', hct, he, hc2, hc_sq.trans hc2.symm⟩

/-- **Existence of complex-conjugate pole parameters `Wplus`, `Wminus` for Example 3.3**: for the
Example 3.3 parameter `W` on `L = exampleCubicLattice`, there exist `Wplus, Wminus ∉ L.lattice`
with `Wminus = star Wplus`, `℘[L] Wplus = 1 + √2 i`, `℘[L] Wminus = 1 - √2 i`,
`℘'[L] Wplus = -√23 i = -℘'[L] Wminus`, and the exact Vieta and residue-matching identities
(3.20)–(3.23). -/
theorem novikovTravExample33_exists_Wpm {W : ℝ} (hW : (W : ℂ) ∉ exampleCubicLattice.lattice)
    (h℘W : ℘[exampleCubicLattice] (W : ℂ) = 1) (h℘'W : ℘'[exampleCubicLattice] (W : ℂ) = -1) :
    let L := exampleCubicLattice
    let c : ℝ := Real.sqrt 23 / (8 * Real.sqrt 2)
    ∃ Wplus Wminus : ℂ, Wplus ∉ L.lattice ∧ Wminus ∉ L.lattice ∧ Wminus = star Wplus ∧
      ℘[L] Wplus = 1 + (Real.sqrt 2 : ℂ) * Complex.I ∧
      ℘[L] Wminus = 1 - (Real.sqrt 2 : ℂ) * Complex.I ∧
      ℘'[L] Wplus = -(Real.sqrt 23 : ℂ) * Complex.I ∧
      ℘'[L] Wplus + ℘'[L] Wminus = 0 ∧
      ℘[L] Wplus + ℘[L] Wminus = 2 * ℘[L] (W : ℂ) ∧
      ℘[L] Wplus * ℘[L] Wminus = ℘[L] (W : ℂ) ^ 2 + 1 / (4 * novikovTravCtilde L (W : ℂ)) ∧
      ℘[L] Wplus ≠ ℘[L] Wminus ∧
      ℘'[L] Wplus =
        (c : ℂ) / (2 * novikovTravCtilde L (W : ℂ) ^ 2 * (℘[L] Wplus - ℘[L] Wminus)) ∧
      ℘'[L] Wminus = -℘'[L] Wplus := by
  let L := exampleCubicLattice
  have hL := exampleCubicLattice_isRectangularBasis
  obtain ⟨-, hct, -, -, hsum_p, hprod_p, hcubic_p, -⟩ :=
    novikovTravExample_params L hW exampleCubicLattice_g₂ exampleCubicLattice_g₃ h℘W h℘'W
  let pPlus : ℂ := 1 + (Real.sqrt 2 : ℂ) * Complex.I
  let pMinus : ℂ := 1 - (Real.sqrt 2 : ℂ) * Complex.I
  obtain ⟨W₀, hW₀_not, h℘W₀⟩ := L.exists_weierstrassP_eq pPlus
  have hW₀'_sq : ℘'[L] W₀ ^ 2 = (-(Real.sqrt 23 : ℂ) * Complex.I) ^ 2 := by
    have hsq := L.derivWeierstrassP_sq W₀ hW₀_not
    rw [h℘W₀] at hsq
    have h23 : (-(Real.sqrt 23 : ℂ) * Complex.I) ^ 2 = -23 := by
      have hs23 : (Real.sqrt 23 : ℂ) ^ 2 = 23 := by norm_cast; exact Real.sq_sqrt (by norm_num)
      linear_combination Complex.I ^ 2 * hs23 + 23 * Complex.I_sq
    rw [hsq, hcubic_p, h23]
  let Wplus : ℂ := if ℘'[L] W₀ = -(Real.sqrt 23 : ℂ) * Complex.I then W₀ else -W₀
  let Wminus : ℂ := star Wplus
  have hWp_not : Wplus ∉ L.lattice := by
    dsimp only [Wplus]; split_ifs
    · exact hW₀_not
    · rwa [L.lattice.neg_mem_iff]
  have hWm_not : Wminus ∉ L.lattice := by
    dsimp only [Wminus]
    rwa [conj_mem_lattice_iff_of_real_invariants hL.g₂_im hL.g₃_im]
  have h℘Wp : ℘[L] Wplus = pPlus := by
    dsimp only [Wplus]; split_ifs
    · exact h℘W₀
    · rw [L.weierstrassP_neg, h℘W₀]
  have h℘'Wp : ℘'[L] Wplus = -(Real.sqrt 23 : ℂ) * Complex.I := by
    dsimp only [Wplus]; split_ifs with h
    · exact h
    · rw [L.derivWeierstrassP_neg]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hW₀'_sq with h1 | h2
      · exact False.elim (h h1)
      · rw [h2]; ring
  have h℘Wm : ℘[L] Wminus = pMinus := by
    dsimp only [Wminus]
    rw [weierstrassP_conj_of_real_invariants hL.g₂_im hL.g₃_im Wplus, h℘Wp]
    dsimp only [pPlus, pMinus]
    simp only [Complex.star_def, map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have h℘'Wm : ℘'[L] Wminus = -℘'[L] Wplus := by
    dsimp only [Wminus]
    rw [derivWeierstrassP_conj_of_real_invariants hL.g₂_im hL.g₃_im Wplus, h℘'Wp]
    simp only [Complex.star_def, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hWp_ne_Wm : ℘[L] Wplus ≠ ℘[L] Wminus := by
    intro h0
    have him := congrArg Complex.im h0
    rw [h℘Wp, h℘Wm] at him
    dsimp only [pPlus, pMinus] at him
    simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, zero_add, zero_sub] at him
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hres : ℘'[L] Wplus =
      ((Real.sqrt 23 / (8 * Real.sqrt 2) : ℝ) : ℂ) /
        (2 * novikovTravCtilde L (W : ℂ) ^ 2 * (℘[L] Wplus - ℘[L] Wminus)) := by
    have hdiff : ℘[L] Wplus - ℘[L] Wminus = 2 * (Real.sqrt 2 : ℂ) * Complex.I := by
      rw [h℘Wp, h℘Wm]; dsimp only [pPlus, pMinus]; ring
    have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hden_ne : 2 * novikovTravCtilde L (W : ℂ) ^ 2 * (℘[L] Wplus - ℘[L] Wminus) ≠ 0 := by
      rw [hct, hdiff]
      exact mul_ne_zero (mul_ne_zero two_ne_zero (by norm_num))
        (mul_ne_zero (mul_ne_zero two_ne_zero hs2_ne) Complex.I_ne_zero)
    rw [h℘'Wp, eq_div_iff hden_ne, hct, hdiff]
    have hs2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
    push_cast
    field_simp [hs2_ne]
    rw [hs2_sq, Complex.I_sq]; ring
  exact ⟨Wplus, Wminus, hWp_not, hWm_not, rfl, h℘Wp, h℘Wm, h℘'Wp, by rw [h℘'Wm]; ring,
    h℘Wp ▸ h℘Wm ▸ hsum_p, h℘Wp ▸ h℘Wm ▸ hprod_p, hWp_ne_Wm, hres, h℘'Wm⟩

/-- **Example 3.3 unconditional existence of a global smooth bounded non-constant periodic Novikov
travelling-wave solution**: for `L = exampleCubicLattice` ($g_2 = 4, g_3 = -1$), the Example 3.3
parameter `W` ($\wp_L(W) = 1$, $\wp'_L(W) = -1$, $\tilde{c} = 1 / 8$, $e = 3 / 4$), velocity
$c = \frac{\sqrt{23}}{8\sqrt{2}} > 0$, and conjugate pole parameters $W_+ = \overline{W}_-$
($\wp_L(W_\pm) = 1 \pm \sqrt{2}\,\mathrm{i}$, $\wp'_L(W_+) = -\sqrt{23}\,\mathrm{i}$), there exist
a global $C^\infty$ non-constant bounded $T$-periodic profile $U : \mathbb{R} \to \mathbb{R}$ with
exact real period $T = 2\big(\omega_1(\zeta_L(W_+) + \zeta_L(W_-)) - (W_+ +
W_-)\zeta_L(\omega_1)\big) > 0$, solving both `IsNovikovMomentumSolOn` and
`IsNovikovExpandedSolOn` globally on $\mathbb{R} \times \mathbb{R}$. -/
theorem novikovTravExample33_exists_global_periodic_solution :
    ∃ (L : PeriodPair) (W : ℝ) (Wplus Wminus : ℂ) (U : ℝ → ℝ) (T B : ℝ),
      L.g₂ = 4 ∧ L.g₃ = -1 ∧ IsRectangularBasis L ∧
      (W : ℂ) ∉ L.lattice ∧ ℘[L] (W : ℂ) = 1 ∧ ℘'[L] (W : ℂ) = -1 ∧
      novikovTravCtilde L (W : ℂ) = 1 / 8 ∧ novikovTravConstE L (W : ℂ) = 3 / 4 ∧
      Wplus ∉ L.lattice ∧ Wminus ∉ L.lattice ∧ Wminus = star Wplus ∧
      ℘[L] Wplus = 1 + (Real.sqrt 2 : ℂ) * Complex.I ∧
      ℘[L] Wminus = 1 - (Real.sqrt 2 : ℂ) * Complex.I ∧
      ℘'[L] Wplus = -(Real.sqrt 23 : ℂ) * Complex.I ∧
      0 < T ∧
      (T : ℂ) = 2 * (L.halfPeriod₁ * (L.weierstrassZeta Wplus + L.weierstrassZeta Wminus) -
        (Wplus + Wminus) * L.weierstrassZeta L.halfPeriod₁) ∧
      ContDiff ℝ ∞ U ∧ Function.Periodic U T ∧
      (∀ z : ℝ, |U z| ≤ B) ∧ (∃ z₁ z₂ : ℝ, U z₁ ≠ U z₂) ∧
      (∀ s : ℝ, U (novikovTravRealCoordZ L Wplus Wminus 0 L.halfPeriod₃ s) =
        (novikovTravProfileR L (W : ℂ) ((s : ℂ) + L.halfPeriod₃)).re /
          Real.sqrt (novikovTravProfileQ L ((Real.sqrt 23 / (8 * Real.sqrt 2) : ℝ) : ℂ)
            (W : ℂ) ((s : ℂ) + L.halfPeriod₃)).re) ∧
      (∀ z : ℝ, helmholtzMomentum U z ^ 2 *
        (U z ^ 2 - Real.sqrt 23 / (8 * Real.sqrt 2)) ^ 3 = -(1 / 8 : ℝ) ^ 3) ∧
      IsNovikovMomentumSolOn (travellingWaveAnsatz (Real.sqrt 23 / (8 * Real.sqrt 2)) U)
        Set.univ ∧
      IsNovikovExpandedSolOn (travellingWaveAnsatz (Real.sqrt 23 / (8 * Real.sqrt 2)) U)
        Set.univ := by
  let L := exampleCubicLattice
  have hL := exampleCubicLattice_isRectangularBasis
  obtain ⟨W, -, -, hW_not, h℘W, h℘'W, hW''_val, hct, he, hc2, hc2'⟩ :=
    novikovTravExample33_exists_W
  obtain ⟨Wplus, Wminus, hWp_not, hWm_not, hWm_eq, h℘Wp, h℘Wm, h℘'Wp, -, hsum, hprod, hWp_ne_Wm,
    hWp', hWm'⟩ := novikovTravExample33_exists_Wpm hW_not h℘W h℘'W
  let c : ℝ := Real.sqrt 23 / (8 * Real.sqrt 2)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hW'' : deriv ℘'[L] (W : ℂ) ≠ 0 := by rw [hW''_val]; norm_num
  have hct_pos : 0 < (novikovTravCtilde L (W : ℂ)).re := by rw [hct]; norm_num
  obtain ⟨U, T, B, hT_pos, hT_eq, hU_cd, hU_per, hU_bdd, hU_param, hfirst, hmom, hexp⟩ :=
    novikovTrav_global_periodic_solves_novikov L hL W Wplus Wminus 0 c 1 (by norm_num) hc_pos
      hW_not hW'' hct_pos hc2' hWp_not hWm_not hsum hprod hWp_ne_Wm hWp' hWm'
  have hT_im : (2 * (L.halfPeriod₁ * (L.weierstrassZeta Wplus + L.weierstrassZeta Wminus) -
      (Wplus + Wminus) * L.weierstrassZeta L.halfPeriod₁)).im = 0 := by
    have hh1_im : L.halfPeriod₁.im = 0 := by rw [hL.halfPeriod₁_eq_ofReal, Complex.ofReal_im]
    have hζsum_im : (L.weierstrassZeta Wplus + L.weierstrassZeta Wminus).im = 0 := by
      rw [hWm_eq]; exact weierstrassZeta_add_conj_im hL.g₂_im hL.g₃_im Wplus
    have hWsum_im : (Wplus + Wminus).im = 0 := by rw [hWm_eq]; simp
    have hζh1_im := hL.weierstrassZeta_halfPeriod₁_im
    rw [complex_eq_ofReal_of_im_eq_zero hζh1_im, complex_eq_ofReal_of_im_eq_zero hh1_im,
      complex_eq_ofReal_of_im_eq_zero hζsum_im, complex_eq_ofReal_of_im_eq_zero hWsum_im]
    norm_cast
  have hT_complex : (T : ℂ) = 2 * (L.halfPeriod₁ * (L.weierstrassZeta Wplus +
      L.weierstrassZeta Wminus) - (Wplus + Wminus) * L.weierstrassZeta L.halfPeriod₁) := by
    rw [hT_eq]; exact (complex_eq_ofReal_of_im_eq_zero hT_im).symm
  have hnonconst : ∃ z₁ z₂ : ℝ, U z₁ ≠ U z₂ := by
    let ζ : ℝ → ℝ := novikovTravRealCoordZ L Wplus Wminus 0 L.halfPeriod₃
    refine ⟨ζ 0, ζ L.halfPeriod₁.re, fun heq ↦ ?_⟩
    have hU0 := hU_param 0
    have hU1 := hU_param L.halfPeriod₁.re
    simp only [one_mul] at hU0 hU1
    let R0 := (novikovTravProfileR L (W : ℂ) ((0 : ℂ) + L.halfPeriod₃)).re
    let R1 := (novikovTravProfileR L (W : ℂ) ((L.halfPeriod₁.re : ℂ) + L.halfPeriod₃)).re
    let Q0 := (novikovTravProfileQ L (c : ℂ) (W : ℂ) ((0 : ℂ) + L.halfPeriod₃)).re
    let Q1 := (novikovTravProfileQ L (c : ℂ) (W : ℂ) ((L.halfPeriod₁.re : ℂ) + L.halfPeriod₃)).re
    have hR0_eq : R0 = (1 - L.e₃.re) / 4 := by
      dsimp only [R0]
      rw [novikovTravProfileR_def, hct, h℘W, zero_add, ← L.e₃_def]
      norm_num; ring
    have harg1 : (L.halfPeriod₁.re : ℂ) + L.halfPeriod₃ =
        L.halfPeriod₂ + (⟨L.ω₁, L.ω₁_mem_lattice⟩ : L.lattice) := by
      rw [← hL.halfPeriod₁_eq_ofReal, L.halfPeriod₁_def, L.halfPeriod₂_def, L.halfPeriod₃_def]
      ring
    have hR1_eq : R1 = (1 - L.e₂.re) / 4 := by
      dsimp only [R1]
      rw [novikovTravProfileR_def, hct, h℘W, harg1, L.weierstrassP_add_coe, ← L.e₂_def]
      norm_num; ring
    obtain ⟨he₂_gt, he₂_lt, he₃_gt, he₃_lt, -, -, -, he₂_im, he₃_im⟩ := exampleCubicLattice_roots
    have hR0_pos : 0 < R0 := by rw [hR0_eq]; linarith
    have hR0_lt_R1 : R0 < R1 := by rw [hR0_eq, hR1_eq]; linarith
    have hR0c : novikovTravProfileR L (W : ℂ) ((0 : ℂ) + L.halfPeriod₃) = (R0 : ℂ) := by
      rw [novikovTravProfileR_def, hct, h℘W, zero_add, ← L.e₃_def,
        complex_eq_ofReal_of_im_eq_zero he₃_im, hR0_eq]
      push_cast; ring
    have hR1c : novikovTravProfileR L (W : ℂ) ((L.halfPeriod₁.re : ℂ) + L.halfPeriod₃) =
        (R1 : ℂ) := by
      rw [novikovTravProfileR_def, hct, h℘W, harg1, L.weierstrassP_add_coe, ← L.e₂_def,
        complex_eq_ofReal_of_im_eq_zero he₂_im, hR1_eq]
      push_cast; ring
    have hQ0_eq : Q0 = (R0 ^ 2 + 1 / 8) / c := by
      dsimp only [Q0]
      rw [novikovTravProfileQ_def, hR0c, hct,
        show ((R0 : ℂ) ^ 2 + 1 / 8) / (c : ℂ) = (((R0 ^ 2 + 1 / 8) / c : ℝ) : ℂ) by
          push_cast; ring,
        Complex.ofReal_re]
    have hQ1_eq : Q1 = (R1 ^ 2 + 1 / 8) / c := by
      dsimp only [Q1]
      rw [novikovTravProfileQ_def, hR1c, hct,
        show ((R1 : ℂ) ^ 2 + 1 / 8) / (c : ℂ) = (((R1 ^ 2 + 1 / 8) / c : ℝ) : ℂ) by
          push_cast; ring,
        Complex.ofReal_re]
    have hQ0_pos : 0 < Q0 := by rw [hQ0_eq]; positivity
    have hQ1_pos : 0 < Q1 := by rw [hQ1_eq]; positivity
    have hU0_sq : U (ζ 0) ^ 2 = R0 ^ 2 / Q0 := by
      rw [hU0]; dsimp only [R0, Q0]; simp only [Complex.ofReal_zero]
      rw [div_pow, Real.sq_sqrt hQ0_pos.le]
    have hU1_sq : U (ζ L.halfPeriod₁.re) ^ 2 = R1 ^ 2 / Q1 := by
      rw [hU1]; dsimp only [R1, Q1]
      rw [div_pow, Real.sq_sqrt hQ1_pos.le]
    have hsq_eq : R0 ^ 2 / ((R0 ^ 2 + 1 / 8) / c) = R1 ^ 2 / ((R1 ^ 2 + 1 / 8) / c) := by
      rw [← hQ0_eq, ← hQ1_eq, ← hU0_sq, ← hU1_sq, heq]
    have hcross : R0 ^ 2 * (R1 ^ 2 + 1 / 8) = R1 ^ 2 * (R0 ^ 2 + 1 / 8) := by
      field_simp [hc_pos.ne'] at hsq_eq
      linarith
    nlinarith
  have hct_re : (novikovTravCtilde L (W : ℂ)).re = 1 / 8 := by rw [hct]; norm_num
  exact ⟨L, W, Wplus, Wminus, U, T, B, exampleCubicLattice_g₂, exampleCubicLattice_g₃, hL,
    hW_not, h℘W, h℘'W, hct, he, hWp_not, hWm_not, hWm_eq, h℘Wp, h℘Wm, h℘'Wp, hT_pos,
    hT_complex, hU_cd, hU_per, hU_bdd, hnonconst,
    fun s ↦ by simpa only [one_mul] using hU_param s,
    fun z ↦ by have hz := hfirst z; rwa [hct_re] at hz, hmom, hexp⟩

end Papers.arxiv_2205_14767

end
