module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "Towards the Generalized
   Riemann Hypothesis using only zeros of the Riemann zeta function", arXiv:2205.04576,
   https://arxiv.org/abs/2205.04576, DOI: https://doi.org/10.1007/s40993-023-00426-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04576.ZetaZeroCount

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Zeta Zero Phase $\mathcal{Z}(\rho)$ and Zero-Ordinate Summability Bounds

This module defines the zeta zero phase factor
$\mathcal{Z}(\rho) = \lim_{T \to \mathrm{Im}\,\rho} \overline{\mathbf{e}(S(T))}$, identifies it
with $\mathbf{e}(\theta(\mathrm{Im}\,\rho) / \pi)$ for all $\mathrm{Im}\,\rho \ne 0$, establishes
its unit modulus, conjugation symmetry, and $O((\mathrm{Im}\,\rho)^{-1})$ asymptotic comparison
with $\mathbf{e}(\mathrm{main}(\mathrm{Im}\,\rho))$, and records positive lower bounds,
$p$-summability ($p > 1$), and $O(T \log T)$ counting bounds for nontrivial zero ordinates.

## Main declarations

- `Papers.arxiv_2205_04576.zetaZeroPhase`, `zetaZeroPhase_def`,
  `zetaZeroPhase_eq_fourierChar_riemannSiegelTheta`, `tendsto_conj_fourierChar_zetaArgS_nhdsNE`,
  `norm_zetaZeroPhase`, `norm_zetaZeroPhase_zetaZeroVal`, `zetaZeroPhase_conj`,
  `exists_norm_fourierChar_main_sub_zetaZeroPhase_le`: the phase factor $\mathcal{Z}(\rho)$ and its
  exact and asymptotic properties.
- `Papers.arxiv_2205_04576.exists_pos_le_abs_zetaZeroVal_im`,
  `summable_abs_zetaZeroVal_im_rpow`, `exists_card_zetaZeroIdx_im_mem_Icc_le`:
  global lower bound, $p$-summability ($p > 1$), and $O(T \log T)$ counting bound on nontrivial
  zero ordinates.

## Source correspondence

- `RH_versus_GRH_v02-uncommented.tex` (`arXiv:2205.04576`),
  Equation (`\label{eq:Zrho-defn}`, lines 166–170) and Section 4 (lines 715–736):
  `zetaZeroPhase`, `tendsto_conj_fourierChar_zetaArgS_nhdsNE`,
  `zetaZeroPhase_eq_fourierChar_riemannSiegelTheta`,
  `exists_norm_fourierChar_main_sub_zetaZeroPhase_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2205_04576

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate

/-! ### 1. Odd Symmetry of `riemannSiegelTheta` and Zeta Zero Phase `zetaZeroPhase` -/

private lemma logGamma_conj {z : ℂ} (hz : z ∈ slitPlane) :
    TauCeti.logGamma (conj z) = conj (TauCeti.logGamma z) := by
  have hconj_slit : ∀ w ∈ slitPlane, conj w ∈ slitPlane := fun w hw ↦ by
    rw [Complex.mem_slitPlane_iff] at hw ⊢
    rcases hw with hre | him
    · exact Or.inl (by simpa using hre)
    · exact Or.inr (by simpa using him)
  let L : ℂ → ℂ := star ∘ TauCeti.logGamma ∘ conj
  have hL_diff : DifferentiableOn ℂ L slitPlane := by
    intro w hw
    have hdiff_cw : DifferentiableAt ℂ TauCeti.logGamma (conj w) :=
      TauCeti.differentiableOn_logGamma.differentiableAt
        (isOpen_slitPlane.mem_nhds (hconj_slit w hw))
    exact (differentiableAt_star_conj_iff.mpr hdiff_cw).differentiableWithinAt
  have hL_exp : ∀ w ∈ slitPlane, Complex.exp (L w) = Complex.Gamma w := by
    intro w hw
    change Complex.exp (conj (TauCeti.logGamma (conj w))) = Complex.Gamma w
    rw [Complex.exp_conj, TauCeti.exp_logGamma (hconj_slit w hw), ← Complex.Gamma_conj, conj_conj]
  have hL_two : L 2 = 0 := by
    change conj (TauCeti.logGamma (conj (2 : ℂ))) = 0
    rw [map_ofNat, TauCeti.logGamma_two, map_zero]
  have heq := TauCeti.eqOn_logGamma hL_diff hL_exp hL_two (hconj_slit z hz)
  change conj (TauCeti.logGamma (conj (conj z))) = TauCeti.logGamma (conj z) at heq
  rw [conj_conj] at heq
  exact heq.symm

/-- Odd symmetry $\theta(-T) = -\theta(T)$ of the Riemann–Siegel theta function on $\mathbb{R}$. -/
theorem riemannSiegelTheta_neg (T : ℝ) :
    ExplicitPrimeAbundancy.riemannSiegelTheta (-T) =
      -ExplicitPrimeAbundancy.riemannSiegelTheta T := by
  rw [ExplicitPrimeAbundancy.riemannSiegelTheta_eq, ExplicitPrimeAbundancy.riemannSiegelTheta_eq]
  set z : ℂ := (1 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I
  have hz_slit : z ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [z]))
  have hcz : (1 / 4 : ℂ) + ((-T / 2 : ℝ) : ℂ) * I = conj z := by
    simp only [z, map_add, map_mul, map_div₀, map_one, map_ofNat, conj_ofReal, conj_I]
    push_cast
    ring
  rw [hcz, logGamma_conj hz_slit, conj_im]
  ring

private lemma fourierChar_intCast_add (k : ℤ) (u : ℝ) :
    Real.fourierChar ((k : ℝ) + u) = Real.fourierChar u := by
  rw [AddChar.map_add_eq_mul]
  have hk : Real.fourierChar (k : ℝ) = 1 := by
    rw [Real.fourierChar_apply', Circle.exp_two_pi_mul_int]
  rw [hk, one_mul]

private lemma eventuallyEq_conj_fourierChar_zetaArgS_of_pos {γ : ℝ} (hγ : 0 < γ) :
    (fun T : ℝ ↦ starRingEnd ℂ (Real.fourierChar (zetaArgS T) : ℂ)) =ᶠ[𝓝[≠] γ]
      (fun T : ℝ ↦
        (Real.fourierChar (ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi) : ℂ)) := by
  obtain ⟨δ, hδ_pos, hδ_half, hleft, hright⟩ := exists_pos_zetaZeroCount_local_const hγ
  have hmem : Set.Ioo (γ - δ) (γ + δ) \ {γ} ∈ 𝓝[≠] γ :=
    Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)))
      self_mem_nhdsWithin
  filter_upwards [hmem] with T ⟨hT_ioo, hT_ne⟩
  rw [Set.mem_singleton_iff] at hT_ne
  rw [Circle.starRingEnd_addChar]
  congr 1
  rcases lt_or_gt_of_ne hT_ne with hlt | hgt
  · obtain ⟨hav, hcnt⟩ := hleft T ⟨hT_ioo.1, hlt⟩
    have hT_pos : 0 < T := by linarith [hT_ioo.1]
    rw [zetaArgS_eq_zetaZeroCountMid_sub hT_pos, zetaZeroCountMid_eq_of_avoid hT_pos hav, hcnt]
    have harg : -((zetaZeroCount γ : ℝ) -
        ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi - 1) =
        (((1 : ℤ) - (zetaZeroCount γ : ℤ) : ℤ) : ℝ) +
          ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi := by
      push_cast
      ring
    rw [harg, fourierChar_intCast_add]
  · obtain ⟨hav, hcnt⟩ := hright T ⟨hgt, hT_ioo.2⟩
    have hT_pos : 0 < T := hγ.trans hgt
    rw [zetaArgS_eq_zetaZeroCountMid_sub hT_pos, zetaZeroCountMid_eq_of_avoid hT_pos hav, hcnt]
    have harg : -(((zetaZeroCount γ + zetaOrdinateMult γ : ℕ) : ℝ) -
        ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi - 1) =
        (((1 : ℤ) - (zetaZeroCount γ : ℤ) - (zetaOrdinateMult γ : ℤ) : ℤ) : ℝ) +
          ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi := by
      push_cast
      ring
    rw [harg, fourierChar_intCast_add]

private lemma eventuallyEq_conj_fourierChar_zetaArgS {γ : ℝ} (hγ : γ ≠ 0) :
    (fun T : ℝ ↦ starRingEnd ℂ (Real.fourierChar (zetaArgS T) : ℂ)) =ᶠ[𝓝[≠] γ]
      (fun T : ℝ ↦
        (Real.fourierChar (ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi) : ℂ)) := by
  rcases lt_or_gt_of_ne hγ with hneg | hpos
  · have hpos' : 0 < -γ := neg_pos.mpr hneg
    have hneg_map : Filter.Tendsto Neg.neg (𝓝[≠] γ) (𝓝[≠] (-γ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun t (ht : t ≠ γ) ↦ neg_injective.ne ht)
    have hev := hneg_map.eventually (eventuallyEq_conj_fourierChar_zetaArgS_of_pos hpos')
    filter_upwards [hev] with T hT
    change starRingEnd ℂ (Real.fourierChar (zetaArgS (-T)) : ℂ) =
      (Real.fourierChar (ExplicitPrimeAbundancy.riemannSiegelTheta (-T) / Real.pi) : ℂ) at hT
    have hconj := congrArg (starRingEnd ℂ) hT
    rw [RingHomCompTriple.comp_apply, RingHom.id_apply, Circle.starRingEnd_addChar,
      riemannSiegelTheta_neg, neg_div, neg_neg, zetaArgS_neg] at hconj
    rw [Circle.starRingEnd_addChar]
    exact hconj
  · exact eventuallyEq_conj_fourierChar_zetaArgS_of_pos hpos

/-- Zeta zero phase factor $\mathcal{Z}(\rho) = \lim_{T \to \mathrm{Im}\,\rho}
\overline{\mathbf{e}(S(T))}$ defined via the punctured-neighborhood limit along
`𝓝[≠] ρ.im`. -/
noncomputable def zetaZeroPhase (ρ : ℂ) : ℂ :=
  limUnder (𝓝[≠] ρ.im) (fun T : ℝ ↦ starRingEnd ℂ (Real.fourierChar (zetaArgS T) : ℂ))

/-- Defining formula for `zetaZeroPhase`. -/
theorem zetaZeroPhase_def (ρ : ℂ) :
    zetaZeroPhase ρ =
      limUnder (𝓝[≠] ρ.im) (fun T : ℝ ↦ starRingEnd ℂ (Real.fourierChar (zetaArgS T) : ℂ)) := by
  rfl

/-- For every $\rho \in \mathbb{C}$ with $\mathrm{Im}\,\rho \ne 0$, `zetaZeroPhase ρ` equals
$\mathbf{e}(\theta(\mathrm{Im}\,\rho) / \pi)$. -/
theorem zetaZeroPhase_eq_fourierChar_riemannSiegelTheta {ρ : ℂ} (hρ : ρ.im ≠ 0) :
    zetaZeroPhase ρ =
      (Real.fourierChar (ExplicitPrimeAbundancy.riemannSiegelTheta ρ.im / Real.pi) : ℂ) := by
  have hcont : Continuous (fun T : ℝ ↦
      (Real.fourierChar (ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi) : ℂ)) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (ExplicitPrimeAbundancy.continuous_riemannSiegelTheta.div_const Real.pi))
  have htend : Filter.Tendsto
      (fun T : ℝ ↦ starRingEnd ℂ (Real.fourierChar (zetaArgS T) : ℂ)) (𝓝[≠] ρ.im)
      (𝓝 (Real.fourierChar (ExplicitPrimeAbundancy.riemannSiegelTheta ρ.im / Real.pi) : ℂ)) :=
    (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventuallyEq_conj_fourierChar_zetaArgS hρ).symm
  rw [zetaZeroPhase_def]
  exact htend.limUnder_eq

/-- For every $\rho \in \mathbb{C}$ with $\mathrm{Im}\,\rho \ne 0$,
$\overline{\mathbf{e}(S(T))} \to \mathcal{Z}(\rho)$ as $T \to \mathrm{Im}\,\rho$ along
`𝓝[≠] ρ.im`. -/
theorem tendsto_conj_fourierChar_zetaArgS_nhdsNE {ρ : ℂ} (hρ : ρ.im ≠ 0) :
    Filter.Tendsto (fun T : ℝ ↦ starRingEnd ℂ (Real.fourierChar (zetaArgS T) : ℂ))
      (𝓝[≠] ρ.im) (𝓝 (zetaZeroPhase ρ)) := by
  rw [zetaZeroPhase_eq_fourierChar_riemannSiegelTheta hρ]
  have hcont : Continuous (fun T : ℝ ↦
      (Real.fourierChar (ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi) : ℂ)) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (ExplicitPrimeAbundancy.continuous_riemannSiegelTheta.div_const Real.pi))
  exact (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (eventuallyEq_conj_fourierChar_zetaArgS hρ).symm

/-- `zetaZeroPhase ρ` has unit modulus whenever $\mathrm{Im}\,\rho \ne 0$. -/
theorem norm_zetaZeroPhase {ρ : ℂ} (hρ : ρ.im ≠ 0) : ‖zetaZeroPhase ρ‖ = 1 := by
  rw [zetaZeroPhase_eq_fourierChar_riemannSiegelTheta hρ]
  exact Circle.norm_coe _

@[simp, grind =]
theorem norm_zetaZeroPhase_zetaZeroVal (i : ZetaZeroIdx) :
    ‖zetaZeroPhase (zetaZeroVal i)‖ = 1 :=
  norm_zetaZeroPhase (zetaZeroVal_mem_criticalStrip i).2.2

/-- Conjugation symmetry $\mathcal{Z}(\overline{\rho}) = \overline{\mathcal{Z}(\rho)}$ for every
$\rho \in \mathbb{C}$ with $\mathrm{Im}\,\rho \ne 0$. -/
theorem zetaZeroPhase_conj {ρ : ℂ} (hρ : ρ.im ≠ 0) :
    zetaZeroPhase (starRingEnd ℂ ρ) = starRingEnd ℂ (zetaZeroPhase ρ) := by
  have hconj_im : (starRingEnd ℂ ρ).im ≠ 0 := by simpa using hρ
  rw [zetaZeroPhase_eq_fourierChar_riemannSiegelTheta hconj_im,
    zetaZeroPhase_eq_fourierChar_riemannSiegelTheta hρ, Circle.starRingEnd_addChar]
  congr 1
  rw [starRingEnd_apply, Complex.star_def, conj_im, riemannSiegelTheta_neg, neg_div]

private lemma norm_fourierChar_sub_le (x y : ℝ) :
    ‖(Real.fourierChar x : ℂ) - (Real.fourierChar y : ℂ)‖ ≤ 2 * Real.pi * |x - y| := by
  have hexp_one : ∀ θ : ℝ, ‖Complex.exp ((θ : ℂ) * I) - 1‖ ≤ |θ| := by
    intro θ
    have hsq : ‖Complex.exp ((θ : ℂ) * I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (Complex.exp ((θ : ℂ) * I) - 1).re = Real.cos θ - 1 := by
        rw [sub_re, exp_ofReal_mul_I_re, one_re]
      have him : (Complex.exp ((θ : ℂ) * I) - 1).im = Real.sin θ := by
        rw [sub_im, exp_ofReal_mul_I_im, one_im, sub_zero]
      rw [hre, him]
      have htrig : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
          4 * Real.sin (θ / 2) ^ 2 := by
        have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
          have hdouble : Real.cos (2 * (θ / 2)) =
              Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := Real.cos_two_mul' (θ / 2)
          have htwo : 2 * (θ / 2) = θ := by ring
          rw [htwo] at hdouble
          have hpyth_half := Real.cos_sq_add_sin_sq (θ / 2)
          linarith
        have hpyth := Real.cos_sq_add_sin_sq θ
        nlinarith
      rw [htrig, sq_abs]
      calc 4 * Real.sin (θ / 2) ^ 2 ≤ 4 * (θ / 2) ^ 2 :=
            mul_le_mul_of_nonneg_left Real.sin_sq_le_sq (by norm_num)
        _ = θ ^ 2 := by ring
    exact nonneg_le_nonneg_of_sq_le_sq (abs_nonneg θ) (by linarith)
  have hfact : (Real.fourierChar x : ℂ) - (Real.fourierChar y : ℂ) =
      (Real.fourierChar y : ℂ) * ((Real.fourierChar (x - y) : ℂ) - 1) := by
    rw [mul_sub, mul_one, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, add_sub_cancel]
  rw [hfact, norm_mul, Circle.norm_coe, one_mul, Real.fourierChar_apply]
  refine (hexp_one (2 * Real.pi * (x - y))).trans_eq ?_
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]

/-- Uniform $O((\mathrm{Im}\,\rho)^{-1})$ asymptotic approximation
$\|\mathbf{e}(\mathrm{main}(\mathrm{Im}\,\rho)) - \mathcal{Z}(\rho)\| \le
C (\mathrm{Im}\,\rho)^{-1}$ for all $\rho \in \mathbb{C}$ with $\mathrm{Im}\,\rho > 0$. -/
theorem exists_norm_fourierChar_main_sub_zetaZeroPhase_le :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℂ, 0 < ρ.im →
      ‖(Real.fourierChar (riemannVonMangoldtMain ρ.im) : ℂ) - zetaZeroPhase ρ‖ ≤ C * (ρ.im)⁻¹ := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_abs_riemannSiegelTheta_div_pi_add_one_sub_main_le
  refine ⟨2 * Real.pi * C₀, by positivity, fun ρ hρ ↦ ?_⟩
  rw [zetaZeroPhase_eq_fourierChar_riemannSiegelTheta hρ.ne']
  have hper : Real.fourierChar (ExplicitPrimeAbundancy.riemannSiegelTheta ρ.im / Real.pi) =
      Real.fourierChar (ExplicitPrimeAbundancy.riemannSiegelTheta ρ.im / Real.pi + 1) := by
    rw [add_comm]
    simpa using (fourierChar_intCast_add 1
      (ExplicitPrimeAbundancy.riemannSiegelTheta ρ.im / Real.pi)).symm
  rw [hper]
  calc ‖(Real.fourierChar (riemannVonMangoldtMain ρ.im) : ℂ) -
          (Real.fourierChar (ExplicitPrimeAbundancy.riemannSiegelTheta ρ.im / Real.pi + 1) : ℂ)‖
      ≤ 2 * Real.pi * |riemannVonMangoldtMain ρ.im -
          (ExplicitPrimeAbundancy.riemannSiegelTheta ρ.im / Real.pi + 1)| :=
        norm_fourierChar_sub_le _ _
    _ = 2 * Real.pi * |(ExplicitPrimeAbundancy.riemannSiegelTheta ρ.im / Real.pi + 1) -
          riemannVonMangoldtMain ρ.im| := by rw [abs_sub_comm]
    _ ≤ 2 * Real.pi * (C₀ * (ρ.im)⁻¹) :=
        mul_le_mul_of_nonneg_left (hC₀ ρ.im hρ) (by positivity)
    _ = (2 * Real.pi * C₀) * (ρ.im)⁻¹ := by ring

/-! ### 2. Zero-Ordinate Lower Bounds, Summability, and Counting Bounds -/

/-- There exists a uniform positive constant $c > 0$ such that $|\mathrm{Im}\,\rho| \ge c$ for
every nontrivial zero $\rho$ of $\zeta(s)$. -/
theorem exists_pos_le_abs_zetaZeroVal_im :
    ∃ c : ℝ, 0 < c ∧ ∀ i : ZetaZeroIdx, c ≤ |(zetaZeroVal i).im| := by
  classical
  let F : Finset ZetaZeroIdx := (finite_zetaZeroIdx_im_mem_Icc (-1) 1).toFinset
  by_cases hne : F.Nonempty
  · refine ⟨min 1 (F.inf' hne fun i ↦ |(zetaZeroVal i).im|), ?_, fun i ↦ ?_⟩
    · refine lt_min zero_lt_one ((Finset.lt_inf'_iff hne).mpr fun i _ ↦ ?_)
      exact abs_pos.mpr (zetaZeroVal_mem_criticalStrip i).2.2
    · by_cases hi : i ∈ F
      · exact (min_le_right 1 _).trans (Finset.inf'_le (fun j ↦ |(zetaZeroVal j).im|) hi)
      · rw [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc] at hi
        have hgt : 1 < |(zetaZeroVal i).im| := by
          rcases lt_or_ge (zetaZeroVal i).im (-1) with hlt | hge
          · rw [abs_of_neg (by linarith)]; linarith
          · have hgt1 : 1 < (zetaZeroVal i).im := by
              by_contra hle
              exact hi ⟨hge, not_lt.mp hle⟩
            rw [abs_of_pos (by linarith)]; exact hgt1
        exact (min_le_left 1 _).trans hgt.le
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun i ↦ ?_⟩
    have hi : i ∉ F := by simp [hne]
    rw [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc] at hi
    rcases lt_or_ge (zetaZeroVal i).im (-1) with hlt | hge
    · rw [abs_of_neg (by linarith)]; linarith
    · have hgt1 : 1 < (zetaZeroVal i).im := by
        by_contra hle
        exact hi ⟨hge, not_lt.mp hle⟩
      rw [abs_of_pos (by linarith)]; exact hgt1.le

/-- For every exponent $p > 1$, the reciprocal powers $|\mathrm{Im}\,\rho|^{-p}$ are summable over
all nontrivial zeros $\rho$ of $\zeta(s)$ (counted with multiplicity). -/
theorem summable_abs_zetaZeroVal_im_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun i : ZetaZeroIdx ↦ |(zetaZeroVal i).im| ^ (-p)) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_le_abs_zetaZeroVal_im
  have hK_pos : 0 < (1 / c + 1) ^ p := by positivity
  refine Summable.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_)
    ((summable_zetaZeroVal_norm_rpow hp).mul_left ((1 / c + 1) ^ p))
  have him_pos : 0 < |(zetaZeroVal i).im| := lt_of_lt_of_le hc_pos (hc i)
  have hnorm_pos : 0 < ‖zetaZeroVal i‖ := norm_pos_iff.mpr (zetaZeroVal_ne_zero i)
  have hnorm_le : ‖zetaZeroVal i‖ ≤ (1 / c + 1) * |(zetaZeroVal i).im| := by
    have hre_lt : |(zetaZeroVal i).re| < 1 := by
      have hs := zetaZeroVal_mem_criticalStrip i
      rw [abs_of_pos hs.1]
      exact hs.2.1
    have hnorm_tri : ‖zetaZeroVal i‖ ≤ |(zetaZeroVal i).re| + |(zetaZeroVal i).im| := by
      simpa [Real.norm_eq_abs] using Complex.norm_le_abs_re_add_abs_im (zetaZeroVal i)
    have h1_le : (1 : ℝ) ≤ (1 / c) * |(zetaZeroVal i).im| := by
      rw [one_div, inv_mul_eq_div, one_le_div hc_pos]
      exact hc i
    nlinarith
  have hpow : ((1 / c + 1) * |(zetaZeroVal i).im|) ^ (-p) ≤ ‖zetaZeroVal i‖ ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos hnorm_pos hnorm_le (by linarith)
  rw [Real.mul_rpow (by positivity) him_pos.le,
    Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 / c + 1)] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow hK_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul] at hmul
  exact hmul

/-- The number of nontrivial zeros of $\zeta(s)$ (with multiplicity) with imaginary part in
$[0, T]$ satisfies an explicit $O(T \log T)$ bound for all $T \ge 2$. -/
theorem exists_card_zetaZeroIdx_im_mem_Icc_le :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      ((finite_zetaZeroIdx_im_mem_Icc 0 T).toFinset.card : ℝ) ≤ C * T * Real.log T := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let M₁₀ : ℝ := ((finite_zetaZeroIdx_im_mem_Icc 0 11).toFinset.card : ℝ)
  let C : ℝ := max (M₁₀ / (2 * Real.log 2) + 1) 100
  refine ⟨C, lt_max_of_lt_right (by norm_num), fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hlogT_ge : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hlogT_pos : 0 < Real.log T := hlog2.trans_le hlogT_ge
  rcases lt_or_ge T 10 with hlt10 | hge10
  · have hsub : (finite_zetaZeroIdx_im_mem_Icc 0 T).toFinset ⊆
        (finite_zetaZeroIdx_im_mem_Icc 0 11).toFinset := by
      intro i hi
      rw [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc] at hi ⊢
      exact ⟨hi.1, by linarith [hi.2]⟩
    have hcard_le : ((finite_zetaZeroIdx_im_mem_Icc 0 T).toFinset.card : ℝ) ≤ M₁₀ := by
      dsimp only [M₁₀]
      exact_mod_cast Finset.card_le_card hsub
    have hM_le : M₁₀ ≤ C * (2 * Real.log 2) := by
      have h1 : M₁₀ / (2 * Real.log 2) ≤ C :=
        (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
      exact (div_le_iff₀ (by positivity)).mp h1
    have h2log2_le : 2 * Real.log 2 ≤ T * Real.log T :=
      mul_le_mul hT hlogT_ge hlog2.le hT_pos.le
    calc ((finite_zetaZeroIdx_im_mem_Icc 0 T).toFinset.card : ℝ)
        ≤ M₁₀ := hcard_le
      _ ≤ C * (2 * Real.log 2) := hM_le
      _ ≤ C * (T * Real.log T) := mul_le_mul_of_nonneg_left h2log2_le (by positivity)
      _ = C * T * Real.log T := by ring
  · have hsub : (finite_zetaZeroIdx_im_mem_Icc 0 T).toFinset ⊆
        (finite_zetaZeroIdx_im_mem_Ioo 0 (T + 1)).toFinset := by
      intro i hi
      rw [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc] at hi
      rw [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Ioo]
      have hne0 : (zetaZeroVal i).im ≠ 0 := (zetaZeroVal_mem_criticalStrip i).2.2
      exact ⟨lt_of_le_of_ne hi.1 (Ne.symm hne0), by linarith [hi.2]⟩
    have hcard_le : ((finite_zetaZeroIdx_im_mem_Icc 0 T).toFinset.card : ℝ) ≤
        (zetaZeroCount (T + 1) : ℝ) := by
      rw [zetaZeroCount_eq_card]
      exact_mod_cast Finset.card_le_card hsub
    have hbd := abs_zetaZeroCount_sub_main_le (T := T + 1) (by linarith)
    have hcnt_le : (zetaZeroCount (T + 1) : ℝ) ≤
        riemannVonMangoldtMain (T + 1) + 5 * Real.log (T + 1) + 22 := by
      linarith [(abs_le.mp hbd).2]
    have hlogT1 : Real.log (T + 1) ≤ 2 * Real.log T := by
      have hT1_le : T + 1 ≤ T ^ 2 := by nlinarith
      calc Real.log (T + 1) ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) hT1_le
        _ = 2 * Real.log T := by rw [Real.log_pow]; ring
    have hmain_le : riemannVonMangoldtMain (T + 1) ≤ T * Real.log T + 1 := by
      rw [riemannVonMangoldtMain_eq]
      have hdiv_le : (T + 1) / (2 * Real.pi * Real.exp 1) ≤ T := by
        rw [div_le_iff₀ (by positivity)]
        have h2pie : 2 ≤ 2 * Real.pi * Real.exp 1 := by
          have := Real.two_le_pi
          have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
          nlinarith
        nlinarith
      have hlog_le : Real.log ((T + 1) / (2 * Real.pi * Real.exp 1)) ≤ Real.log T :=
        Real.log_le_log (by positivity) hdiv_le
      have hfrac_le : (T + 1) / (2 * Real.pi) ≤ T := by
        rw [div_le_iff₀ (by positivity)]
        have := Real.two_le_pi
        nlinarith
      have hmul_le : ((T + 1) / (2 * Real.pi)) *
          Real.log ((T + 1) / (2 * Real.pi * Real.exp 1)) ≤ T * Real.log T := by
        rcases le_or_gt (Real.log ((T + 1) / (2 * Real.pi * Real.exp 1))) 0 with hle0 | hgt0
        · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle0).trans (by positivity)
        · exact mul_le_mul hfrac_le hlog_le hgt0.le hT_pos.le
      linarith
    have h100_le : (100 : ℝ) ≤ C := le_max_right _ _
    have hTlogT_ge : 2 ≤ T * Real.log T := by
      have hlog10 : (1 : ℝ) ≤ Real.log T := by
        rw [Real.le_log_iff_exp_le hT_pos]
        exact (Real.exp_one_lt_d9.le).trans (by linarith)
      nlinarith
    have hlogT_le_TlogT : Real.log T ≤ T * Real.log T := by nlinarith
    have htot : riemannVonMangoldtMain (T + 1) + 5 * Real.log (T + 1) + 22 ≤
        100 * T * Real.log T := by
      nlinarith
    calc ((finite_zetaZeroIdx_im_mem_Icc 0 T).toFinset.card : ℝ)
        ≤ (zetaZeroCount (T + 1) : ℝ) := hcard_le
      _ ≤ riemannVonMangoldtMain (T + 1) + 5 * Real.log (T + 1) + 22 := hcnt_le
      _ ≤ 100 * T * Real.log T := htot
      _ ≤ C * T * Real.log T := by nlinarith

end Papers.arxiv_2205_04576
