/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Navas, Ebner Pineda, Wilfredo O.
   Urbina, "Boundedness of the Gaussian Riesz Potentials on Gaussian variable Lebesgue spaces",
   arXiv:2208.11864, https://arxiv.org/abs/2208.11864. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11864.Defs
public import PaperLib.Analysis.VariableLebesgue.MaximalLogHolder

/-!
# Variable-Exponent Luxemburg Norm API and Gaussian–Lebesgue Bridge

Formalizes the variable-exponent Luxemburg norm properties, Hölder's inequality, norm
characterization by duality (`\label{ineq2}`), real-valued Hardy–Littlewood maximal boundedness,
and the mutual norm/modular bridge between the Gaussian variable Lebesgue space
$L^{p(\cdot)}(\mathbb{R}^d, \gamma_d)$ (`MeasureTheory.varLpNorm _ _ (gaussianMeasure d)`) and
weighted Lebesgue variable spaces (`MeasureTheory.VariableLebesgue.varLpNorm`) from Section 1
and Section 2 of Navas, Pineda, and Urbina (`arXiv:2208.11864`).

## Main declarations

- `Papers.«arxiv-2208.11864».varLpNorm_mono`,
  `Papers.«arxiv-2208.11864».varLpNorm_const_mul`,
  `Papers.«arxiv-2208.11864».varLpNorm_eq_zero_iff_ae`,
  `Papers.«arxiv-2208.11864».varModular_div_varLpNorm_le_one`,
  `Papers.«arxiv-2208.11864».varLpNorm_add_le`,
  `Papers.«arxiv-2208.11864».varLpNorm_holder_lintegral_le`,
  `Papers.«arxiv-2208.11864».varLpNorm_le_two_mul_iSup_lintegral`,
  `Papers.«arxiv-2208.11864».MemClassB.varLpNorm_hardyLittlewoodMaximal_le`.
- `Papers.«arxiv-2208.11864».gaussianMeasure_absolutelyContinuous_volume`,
  `Papers.«arxiv-2208.11864».volume_absolutelyContinuous_gaussianMeasure`,
  `Papers.«arxiv-2208.11864».ae_gaussianMeasure_iff`,
  `Papers.«arxiv-2208.11864».aestronglyMeasurable_gaussianMeasure_iff`,
  `Papers.«arxiv-2208.11864».aemeasurable_gaussianMeasure_iff`,
  `Papers.«arxiv-2208.11864».isBoundedExponent_gaussianMeasure`,
  `Papers.«arxiv-2208.11864».eVarLpModular_gaussianMeasure_eq`,
  `Papers.«arxiv-2208.11864».integrable_rpow_mul_gaussianDensity_iff`,
  `Papers.«arxiv-2208.11864».varLpModular_gaussianMeasure_eq`,
  `Papers.«arxiv-2208.11864».eVarLpNorm_gaussianMeasure_le_varLpNorm`,
  `Papers.«arxiv-2208.11864».varLpNorm_le_const_mul_eVarLpNorm_gaussianMeasure`,
  `Papers.«arxiv-2208.11864».memVarLp_gaussianMeasure_iff_variableLebesgue`,
  `Papers.«arxiv-2208.11864».varLpNorm_gaussianMeasure_le_of_modular_le`,
  `Papers.«arxiv-2208.11864».varLpNorm_gaussianMeasure_homogeneous_le`.

## Source correspondence

- `main.tex`:
  - Definitions 1.4–1.5 (lines 147–161) and line 545 (`\label{ineq2}`): Luxemburg norm API
    and duality characterization `varLpNorm_le_two_mul_iSup_lintegral`.
  - Lines 566–584 and Section 2 modular-to-norm scaling: Gaussian-to-Lebesgue bridge lemmas.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_11864

open Filter MeasureTheory MeasureTheory.VariableLebesgue Set
open scoped ENNReal NNReal Topology

/-! ### Variable-exponent Luxemburg norm API, Hölder inequality, and duality -/

section LuxemburgNormAPI

variable {d : ℕ} {q : EuclideanSpace ℝ (Fin d) → ℝ}
  {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- Pointwise monotonicity of `varLpNorm` when `0 ≤ q x` everywhere. -/
theorem varLpNorm_mono (hq : ∀ x, 0 ≤ q x) {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : ∀ x, |f₁ x| ≤ |f₂ x|) :
    varLpNorm q Ω f₁ ≤ varLpNorm q Ω f₂ := by
  rw [← varLpNormENNReal_ofReal_abs, ← varLpNormENNReal_ofReal_abs]
  exact varLpNormENNReal_mono hq fun x ↦ ENNReal.ofReal_le_ofReal (hfg x)

/-- Positive scalar homogeneity of `varLpNorm` when `0 < q x` everywhere. -/
theorem varLpNorm_const_mul (hq : ∀ x, 0 < q x) (c : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    varLpNorm q Ω (fun x ↦ c * f x) = ENNReal.ofReal |c| * varLpNorm q Ω f := by
  rw [← varLpNormENNReal_ofReal_abs, ← varLpNormENNReal_ofReal_abs]
  simp_rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg c)]
  exact varLpNormENNReal_const_mul hq ENNReal.ofReal_ne_top

/-- Nullity characterization for `VariableLebesgue.varLpNorm`. -/
lemma varLpNorm_eq_zero_iff_ae (hq : MemP0 q)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict Ω)) :
    varLpNorm q Ω f = 0 ↔ f =ᵐ[volume.restrict Ω] 0 := by
  refine ⟨fun h0 ↦ ?_, fun hae ↦ ?_⟩
  · have hmod0 : varModular q Ω f = 0 := by
      refine nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
      rw [zero_add]
      have hε_pos : (0 : ℝ) < ε := hε
      let δ : ℝ := min ((ε : ℝ) ^ (1 / expInfUniv q)) 1
      have hδ0 : 0 < δ := lt_min (Real.rpow_pos_of_pos hε_pos _) zero_lt_one
      have hδ1 : δ ≤ 1 := min_le_right _ _
      have hlt : varLpNorm q Ω f < ENNReal.ofReal δ := by
        rw [h0]; exact ENNReal.ofReal_pos.mpr hδ0
      rw [varLpNorm_def] at hlt
      obtain ⟨η, ⟨hη0, hηtop, hmod⟩, hηlt⟩ := sInf_lt_iff.mp hlt
      have hηr0 : 0 < η.toReal := ENNReal.toReal_pos hη0.ne' hηtop.ne
      have hηr_le : η.toReal ≤ δ := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hηlt.le
        rwa [ENNReal.toReal_ofReal hδ0.le] at this
      have hηr1 : η.toReal ≤ 1 := hηr_le.trans hδ1
      have hpt : ∀ x, ENNReal.ofReal |f x| ^ q x ≤
          ENNReal.ofReal δ ^ expInfUniv q * ENNReal.ofReal |f x / η.toReal| ^ q x := by
        intro x
        have heq : |f x| = η.toReal * |f x / η.toReal| := by
          rw [abs_div, abs_of_pos hηr0, mul_div_cancel₀ _ hηr0.ne']
        rw [heq, ENNReal.ofReal_mul hηr0.le,
          ENNReal.mul_rpow_of_nonneg _ _ (hq.pos x).le]
        refine mul_le_mul_left ?_ (ENNReal.ofReal |f x / η.toReal| ^ q x)
        have hη_le1 : ENNReal.ofReal η.toReal ≤ 1 := ENNReal.ofReal_le_one.mpr hηr1
        exact (ENNReal.rpow_le_rpow_of_exponent_ge hη_le1 (hq.expInfUniv_le x)).trans
          (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hηr_le) hq.2.1.le)
      calc varModular q Ω f
          ≤ ∫⁻ x in Ω, ENNReal.ofReal δ ^ expInfUniv q *
              ENNReal.ofReal |f x / η.toReal| ^ q x := lintegral_mono hpt
        _ = ENNReal.ofReal δ ^ expInfUniv q * varModular q Ω (fun x ↦ f x / η.toReal) :=
            lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg hq.2.1.le ENNReal.ofReal_ne_top)
        _ ≤ ENNReal.ofReal δ ^ expInfUniv q * 1 := mul_le_mul_right hmod _
        _ ≤ (ε : ℝ≥0∞) := by
            rw [mul_one, ENNReal.ofReal_rpow_of_pos hδ0, ← ENNReal.ofReal_coe_nnreal]
            refine ENNReal.ofReal_le_ofReal ?_
            calc δ ^ expInfUniv q
                ≤ ((ε : ℝ) ^ (1 / expInfUniv q)) ^ expInfUniv q :=
                  Real.rpow_le_rpow hδ0.le (min_le_left _ _) hq.2.1.le
              _ = (ε : ℝ) := by
                  rw [← Real.rpow_mul hε_pos.le, one_div_mul_cancel hq.2.1.ne', Real.rpow_one]
    have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal |f x| ^ q x) (volume.restrict Ω) :=
      (ENNReal.measurable_ofReal.comp_aemeasurable hf.norm.aemeasurable).pow hq.1.aemeasurable
    filter_upwards [(lintegral_eq_zero_iff' hmeas).mp hmod0] with x hx
    have h0' : ENNReal.ofReal |f x| = 0 := by
      by_contra hne
      exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hne) ENNReal.ofReal_ne_top (p := q x)).ne' hx
    exact abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp h0') (abs_nonneg _))
  · rw [← varLpNormENNReal_ofReal_abs]
    exact (varLpNormENNReal_congr_ae (hae.mono fun x hx ↦ by simp [hx])).trans
      (varLpNormENNReal_zero hq.pos)

/-- Exact unit-ball modular bound at the Luxemburg norm: for `q ∈ mathscr{P}_0` and
`f ∈ L^{q(·)}(Ω)` with `varLpNorm q Ω f ≠ 0`,
`varModular q Ω (f / (varLpNorm q Ω f).toReal) ≤ 1`. -/
theorem varModular_div_varLpNorm_le_one (hq : MemP0 q)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemVarLp q Ω f)
    (h0 : varLpNorm q Ω f ≠ 0) :
    varModular q Ω (fun x ↦ f x / (varLpNorm q Ω f).toReal) ≤ 1 := by
  set r := varLpNorm q Ω f
  have hr_lt : r < ⊤ := (memVarLp_iff_varLpNorm_lt_top hq hf.1).mp hf
  have hr_pos : 0 < r := pos_iff_ne_zero.mpr h0
  have hrr_pos : 0 < r.toReal := ENNReal.toReal_pos h0 hr_lt.ne
  let η : ℕ → ℝ≥0∞ := fun n ↦ r * ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1))
  have hη_toReal : ∀ n : ℕ, (η n).toReal = r.toReal * (1 + 1 / ((n : ℝ) + 1)) := fun n ↦ by
    dsimp only [η]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hηr_pos : ∀ n : ℕ, 0 < (η n).toReal := fun n ↦ by
    rw [hη_toReal]; positivity
  have hη_bound : ∀ n : ℕ, varModular q Ω (fun x ↦ f x / (η n).toReal) ≤ 1 := by
    intro n
    have h1 : (1 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right 1 (by positivity)
    have hr_lt_η : r < η n := by
      simpa [η] using ENNReal.mul_lt_mul_right hr_pos.ne' hr_lt.ne (ENNReal.one_lt_ofReal.mpr h1)
    have hη_top : η n < ⊤ := ENNReal.mul_lt_top hr_lt ENNReal.ofReal_lt_top
    dsimp only [r] at hr_lt_η
    rw [VariableLebesgue.varLpNorm_def] at hr_lt_η
    obtain ⟨ξ, ⟨hξ0, hξtop, hmod⟩, hξlt⟩ := sInf_lt_iff.mp hr_lt_η
    have hξr : 0 < ξ.toReal := ENNReal.toReal_pos hξ0.ne' hξtop.ne
    have hle : ξ.toReal ≤ (η n).toReal := ENNReal.toReal_mono hη_top.ne hξlt.le
    refine (varModular_mono (fun x ↦ (hq.pos x).le) fun x ↦ ?_).trans hmod
    rw [abs_div, abs_div, abs_of_pos (hηr_pos n), abs_of_pos hξr]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hξr hle
  have hmono : ∀ x, Monotone (fun n ↦ ENNReal.ofReal |f x / (η n).toReal| ^ q x) := by
    intro x m n hmn
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (hq.pos x).le
    rw [abs_div, abs_div, abs_of_pos (hηr_pos m), abs_of_pos (hηr_pos n)]
    refine div_le_div_of_nonneg_left (abs_nonneg _) (hηr_pos n) ?_
    rw [hη_toReal, hη_toReal]
    gcongr
  have hsup : ∀ x, (⨆ n, ENNReal.ofReal |f x / (η n).toReal| ^ q x) =
      ENNReal.ofReal |f x / r.toReal| ^ q x := by
    intro x
    have htend_den : Tendsto (fun n : ℕ ↦ (η n).toReal) atTop (𝓝 r.toReal) := by
      simp_rw [hη_toReal, one_div]
      simpa using (tendsto_const_nhds (x := r.toReal)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat)
    have htend_real : Tendsto (fun n : ℕ ↦ |f x / (η n).toReal| ^ q x)
        atTop (𝓝 (|f x / r.toReal| ^ q x)) :=
      ((Real.continuousAt_rpow_const |f x / r.toReal| (q x)
        (Or.inr (hq.pos x).le)).tendsto).comp
        (((continuousAt_const.div continuousAt_id hrr_pos.ne').abs.tendsto).comp htend_den)
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal |f x / (η n).toReal| ^ q x)
        atTop (𝓝 (ENNReal.ofReal |f x / r.toReal| ^ q x)) := by
      simp_rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (hq.pos x).le]
      exact (ENNReal.continuous_ofReal.tendsto _).comp htend_real
    exact tendsto_nhds_unique (tendsto_atTop_iSup (hmono x)) htend
  have hmeas : ∀ n : ℕ, AEMeasurable (fun x ↦ ENNReal.ofReal |f x / (η n).toReal| ^ q x)
      (volume.restrict Ω) := fun n ↦ by
    have hpos_n := hηr_pos n
    simpa [Real.norm_eq_abs, abs_div, abs_of_pos hpos_n] using
      ((ENNReal.measurable_ofReal.comp_aemeasurable
        (hf.1.norm.aemeasurable.div_const (η n).toReal)).pow hq.1.aemeasurable)
  rw [varModular_def]
  simp_rw [← hsup]
  rw [lintegral_iSup' hmeas (Eventually.of_forall fun x ↦ hmono x)]
  exact iSup_le hη_bound

/-- Triangle inequality for `varLpNorm` on `MemVarLp` when `q ∈ mathscr{P}_1`. -/
theorem varLpNorm_add_le (hq : MemP1 q) {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : MemVarLp q Ω f₁) (hf₂ : MemVarLp q Ω f₂) :
    varLpNorm q Ω (fun x ↦ f₁ x + f₂ x) ≤ varLpNorm q Ω f₁ + varLpNorm q Ω f₂ := by
  have hP0 := hq.memP0
  have h1_lt : varLpNorm q Ω f₁ < ⊤ := (memVarLp_iff_varLpNorm_lt_top hP0 hf₁.1).mp hf₁
  have h2_lt : varLpNorm q Ω f₂ < ⊤ := (memVarLp_iff_varLpNorm_lt_top hP0 hf₂.1).mp hf₂
  by_cases ha0 : varLpNorm q Ω f₁ = 0
  · rw [ha0, zero_add, ← varLpNormENNReal_ofReal_abs, ← varLpNormENNReal_ofReal_abs]
    refine (varLpNormENNReal_congr_ae ?_).le
    filter_upwards [(varLpNorm_eq_zero_iff_ae hP0 hf₁.1).mp ha0] with x hx
    simp [hx]
  · by_cases hb0 : varLpNorm q Ω f₂ = 0
    · rw [hb0, add_zero, ← varLpNormENNReal_ofReal_abs, ← varLpNormENNReal_ofReal_abs]
      refine (varLpNormENNReal_congr_ae ?_).le
      filter_upwards [(varLpNorm_eq_zero_iff_ae hP0 hf₂.1).mp hb0] with x hx
      simp [hx]
    · set a := (varLpNorm q Ω f₁).toReal
      set b := (varLpNorm q Ω f₂).toReal
      have ha_pos : 0 < a := ENNReal.toReal_pos ha0 h1_lt.ne
      have hb_pos : 0 < b := ENNReal.toReal_pos hb0 h2_lt.ne
      have hab_pos : 0 < a + b := add_pos ha_pos hb_pos
      have hab_eq : ENNReal.ofReal (a + b) = varLpNorm q Ω f₁ + varLpNorm q Ω f₂ := by
        rw [ENNReal.ofReal_add ha_pos.le hb_pos.le,
          ENNReal.ofReal_toReal h1_lt.ne, ENNReal.ofReal_toReal h2_lt.ne]
      rw [← hab_eq]
      refine varLpNorm_le_of_varModular_le_one (ENNReal.ofReal_pos.mpr hab_pos)
        ENNReal.ofReal_lt_top ?_
      rw [ENNReal.toReal_ofReal hab_pos.le, varModular_def]
      have ht : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab_pos.ne']
      have hpt : ∀ x, ENNReal.ofReal |(f₁ x + f₂ x) / (a + b)| ^ q x ≤
          ENNReal.ofReal (a / (a + b)) * ENNReal.ofReal |f₁ x / a| ^ q x +
            ENNReal.ofReal (b / (a + b)) * ENNReal.ofReal |f₂ x / b| ^ q x := by
        intro x
        have hcomb : |(f₁ x + f₂ x) / (a + b)| ≤
            (a / (a + b)) * |f₁ x / a| + (b / (a + b)) * |f₂ x / b| := by
          rw [abs_div, abs_of_pos hab_pos, abs_div, abs_of_pos ha_pos, abs_div, abs_of_pos hb_pos]
          have h1 : (a / (a + b)) * (|f₁ x| / a) = |f₁ x| / (a + b) := by
            field_simp [ha_pos.ne', hab_pos.ne']
          have h2 : (b / (a + b)) * (|f₂ x| / b) = |f₂ x| / (a + b) := by
            field_simp [hb_pos.ne', hab_pos.ne']
          rw [h1, h2, ← add_div]
          exact div_le_div_of_nonneg_right (abs_add_le _ _) hab_pos.le
        have hconv := (convexOn_rpow (hq.one_le x)).2
          (mem_Ici.mpr (abs_nonneg (f₁ x / a))) (mem_Ici.mpr (abs_nonneg (f₂ x / b)))
          (by positivity) (by positivity) ht
        simp only [smul_eq_mul] at hconv
        have hrhs_nn : 0 ≤ (a / (a + b)) * |f₁ x / a| ^ q x +
            (b / (a + b)) * |f₂ x / b| ^ q x := by positivity
        calc ENNReal.ofReal |(f₁ x + f₂ x) / (a + b)| ^ q x
            = ENNReal.ofReal (|(f₁ x + f₂ x) / (a + b)| ^ q x) :=
              ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (hP0.pos x).le
          _ ≤ ENNReal.ofReal ((a / (a + b)) * |f₁ x / a| ^ q x +
                (b / (a + b)) * |f₂ x / b| ^ q x) :=
              ENNReal.ofReal_le_ofReal
                ((Real.rpow_le_rpow (abs_nonneg _) hcomb (hP0.pos x).le).trans hconv)
          _ = ENNReal.ofReal (a / (a + b)) * ENNReal.ofReal |f₁ x / a| ^ q x +
                ENNReal.ofReal (b / (a + b)) * ENNReal.ofReal |f₂ x / b| ^ q x := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (hP0.pos x).le,
                ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (hP0.pos x).le]
      have hm1 : AEMeasurable
          (fun x ↦ ENNReal.ofReal (a / (a + b)) * ENNReal.ofReal |f₁ x / a| ^ q x)
          (volume.restrict Ω) := by
        simpa [Real.norm_eq_abs, abs_div, abs_of_pos ha_pos] using
          ((ENNReal.measurable_ofReal.comp_aemeasurable
            (hf₁.1.norm.aemeasurable.div_const a)).pow
              hq.1.aemeasurable).const_mul (ENNReal.ofReal (a / (a + b)))
      calc ∫⁻ x in Ω, ENNReal.ofReal |(f₁ x + f₂ x) / (a + b)| ^ q x
          ≤ ∫⁻ x in Ω, (ENNReal.ofReal (a / (a + b)) * ENNReal.ofReal |f₁ x / a| ^ q x +
              ENNReal.ofReal (b / (a + b)) * ENNReal.ofReal |f₂ x / b| ^ q x) :=
            lintegral_mono hpt
        _ = ENNReal.ofReal (a / (a + b)) * varModular q Ω (fun x ↦ f₁ x / a) +
              ENNReal.ofReal (b / (a + b)) * varModular q Ω (fun x ↦ f₂ x / b) := by
            rw [lintegral_add_left' hm1,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              varModular_def, varModular_def]
        _ ≤ ENNReal.ofReal (a / (a + b)) * 1 + ENNReal.ofReal (b / (a + b)) * 1 :=
            add_le_add (mul_le_mul_right (varModular_div_varLpNorm_le_one hP0 hf₁ ha0) _)
              (mul_le_mul_right (varModular_div_varLpNorm_le_one hP0 hf₂ hb0) _)
        _ = 1 := by
            rw [mul_one, mul_one, ← ENNReal.ofReal_add (by positivity) (by positivity),
              ht, ENNReal.ofReal_one]

/-- Variable-exponent Hölder inequality on `ℝ^d`: for `p ∈ mathscr{P}(ℝ^d)`,
`∫⁻ |f| |g| ≤ 2 ‖f‖_{L^{p(·)}} ‖g‖_{L^{p'(·)}}`. -/
theorem varLpNorm_holder_lintegral_le {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : MemP p) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemVarLp p Set.univ f) (hg : MemVarLp (conjExponent p) Set.univ g) :
    ∫⁻ x, ENNReal.ofReal |f x| * ENNReal.ofReal |g x| ≤
      2 * varLpNorm p Set.univ f * varLpNorm (conjExponent p) Set.univ g := by
  have hp' := hp.conjExponent
  have hP0 := hp.memP1.memP0
  have hP'0 := hp'.memP1.memP0
  set A := varLpNorm p Set.univ f
  set B := varLpNorm (conjExponent p) Set.univ g
  have hA_lt : A < ⊤ := (memVarLp_iff_varLpNorm_lt_top hP0 hf.1).mp hf
  have hB_lt : B < ⊤ := (memVarLp_iff_varLpNorm_lt_top hP'0 hg.1).mp hg
  by_cases hA0 : A = 0
  · have hae : f =ᵐ[volume] 0 := by
      simpa using (varLpNorm_eq_zero_iff_ae hP0 hf.1).mp hA0
    have hlhs : ∫⁻ x, ENNReal.ofReal |f x| * ENNReal.ofReal |g x| = 0 :=
      (lintegral_congr_ae (hae.mono fun x hx ↦ by simp [hx])).trans lintegral_zero
    rw [hlhs]; exact zero_le
  · by_cases hB0 : B = 0
    · have hae : g =ᵐ[volume] 0 := by
        simpa using (varLpNorm_eq_zero_iff_ae hP'0 hg.1).mp hB0
      have hlhs : ∫⁻ x, ENNReal.ofReal |f x| * ENNReal.ofReal |g x| = 0 :=
        (lintegral_congr_ae (hae.mono fun x hx ↦ by simp [hx])).trans lintegral_zero
      rw [hlhs]; exact zero_le
    · set a := A.toReal
      set b := B.toReal
      have ha_pos : 0 < a := ENNReal.toReal_pos hA0 hA_lt.ne
      have hb_pos : 0 < b := ENNReal.toReal_pos hB0 hB_lt.ne
      have hmod_f := varModular_div_varLpNorm_le_one hP0 hf hA0
      have hmod_g := varModular_div_varLpNorm_le_one hP'0 hg hB0
      rw [varModular_def, Measure.restrict_univ] at hmod_f hmod_g
      have hpt : ∀ x, ENNReal.ofReal (|f x| / a) * ENNReal.ofReal (|g x| / b) ≤
          ENNReal.ofReal |f x / a| ^ p x + ENNReal.ofReal |g x / b| ^ conjExponent p x := by
        intro x
        have hconj : Real.HolderConjugate (p x) (conjExponent p x) :=
          (Real.holderConjugate_iff_eq_conjExponent (hp.one_lt x)).mpr rfl
        have hy := hconj.mul_le_rpow_div_add_rpow_div
          (div_nonneg (abs_nonneg (f x)) ha_pos.le) (div_nonneg (abs_nonneg (g x)) hb_pos.le)
        have h1 : (|f x| / a) ^ p x / p x ≤ |f x / a| ^ p x := by
          rw [abs_div, abs_of_pos ha_pos]
          exact div_le_self (Real.rpow_nonneg (by positivity) _) (hp.one_lt x).le
        have h2 : (|g x| / b) ^ conjExponent p x / conjExponent p x ≤
            |g x / b| ^ conjExponent p x := by
          rw [abs_div, abs_of_pos hb_pos]
          exact div_le_self (Real.rpow_nonneg (by positivity) _) (hp'.one_lt x).le
        rw [← ENNReal.ofReal_mul (by positivity)]
        calc ENNReal.ofReal ((|f x| / a) * (|g x| / b))
            ≤ ENNReal.ofReal (|f x / a| ^ p x + |g x / b| ^ conjExponent p x) :=
              ENNReal.ofReal_le_ofReal (hy.trans (add_le_add h1 h2))
          _ = ENNReal.ofReal |f x / a| ^ p x + ENNReal.ofReal |g x / b| ^ conjExponent p x := by
              rw [ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _)
                (Real.rpow_nonneg (abs_nonneg _) _),
                ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (hP0.pos x).le,
                ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (hP'0.pos x).le]
      have hm_f : AEMeasurable (fun x ↦ ENNReal.ofReal |f x / a| ^ p x) volume := by
        simpa [Real.norm_eq_abs, abs_div, abs_of_pos ha_pos] using
          ((ENNReal.measurable_ofReal.comp_aemeasurable
            (hf.1.norm.aemeasurable.div_const a)).pow hp.1.aemeasurable)
      have hscaled : ∫⁻ x, ENNReal.ofReal (|f x| / a) * ENNReal.ofReal (|g x| / b) ≤ 2 := by
        calc ∫⁻ x, ENNReal.ofReal (|f x| / a) * ENNReal.ofReal (|g x| / b)
            ≤ ∫⁻ x, (ENNReal.ofReal |f x / a| ^ p x +
                ENNReal.ofReal |g x / b| ^ conjExponent p x) := lintegral_mono hpt
          _ = (∫⁻ x, ENNReal.ofReal |f x / a| ^ p x) +
                ∫⁻ x, ENNReal.ofReal |g x / b| ^ conjExponent p x :=
              lintegral_add_left' hm_f _
          _ ≤ 1 + 1 := add_le_add hmod_f hmod_g
          _ = 2 := one_add_one_eq_two
      have hfactor : ∀ x, ENNReal.ofReal |f x| * ENNReal.ofReal |g x| =
          (A * B) * (ENNReal.ofReal (|f x| / a) * ENNReal.ofReal (|g x| / b)) := by
        intro x
        have hAB : A * B = ENNReal.ofReal a * ENNReal.ofReal b := by
          dsimp only [a, b]
          rw [ENNReal.ofReal_toReal hA_lt.ne, ENNReal.ofReal_toReal hB_lt.ne]
        rw [hAB, ← ENNReal.ofReal_mul ha_pos.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (mul_nonneg ha_pos.le hb_pos.le)]
        congr 1
        field_simp [ha_pos.ne', hb_pos.ne']
      simp_rw [hfactor]
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hA_lt.ne hB_lt.ne)]
      calc (A * B) * ∫⁻ x, ENNReal.ofReal (|f x| / a) * ENNReal.ofReal (|g x| / b)
          ≤ (A * B) * 2 := mul_le_mul_right hscaled _
        _ = 2 * A * B := by ring

/-- Norm characterization by duality (`\label{ineq2}`): for `p ∈ mathscr{P}(ℝ^d)` and a.e.
strongly measurable `f`, `‖f‖_{L^{p(·)}} ≤ 2 sup_{‖g‖_{L^{p'(·)}} ≤ 1} ∫ |f| |g|`. -/
theorem varLpNorm_le_two_mul_iSup_lintegral {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : MemP p) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    varLpNorm p Set.univ f ≤
      2 * ⨆ (g : EuclideanSpace ℝ (Fin d) → ℝ)
            (_ : MemVarLp (conjExponent p) Set.univ g)
            (_ : varLpNorm (conjExponent p) Set.univ g ≤ 1),
          ∫⁻ x, ENNReal.ofReal |f x| * ENNReal.ofReal |g x| := by
  classical
  let S : ℝ≥0∞ :=
    ⨆ (g : EuclideanSpace ℝ (Fin d) → ℝ)
      (_ : MemVarLp (conjExponent p) Set.univ g)
      (_ : varLpNorm (conjExponent p) Set.univ g ≤ 1),
      ∫⁻ x, ENNReal.ofReal |f x| * ENNReal.ofReal |g x|
  change varLpNorm p Set.univ f ≤ 2 * S
  have hp' := hp.conjExponent
  have hP0 := hp.memP1.memP0
  have hP'0 := hp'.memP1.memP0
  let f₀ : EuclideanSpace ℝ (Fin d) → ℝ := hf.mk f
  have hf₀_meas : Measurable f₀ := hf.stronglyMeasurable_mk.measurable
  have hff₀ : f =ᵐ[volume] f₀ := hf.ae_eq_mk
  have hnorm_eq : varLpNorm p Set.univ f = varLpNorm p Set.univ f₀ := by
    rw [← varLpNormENNReal_ofReal_abs, ← varLpNormENNReal_ofReal_abs]
    refine varLpNormENNReal_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hff₀] with x hx
    simp [hx]
  have hr_bound : ∀ r : ℝ, 0 < r → ENNReal.ofReal r < varLpNorm p Set.univ f →
      ENNReal.ofReal r ≤ S := by
    intro r hr hlt
    rw [hnorm_eq] at hlt
    have hmod_gt1 : 1 < varModular p Set.univ (fun x ↦ f₀ x / r) := by
      by_contra hle
      push Not at hle
      exact not_lt.mpr (varLpNorm_le_of_varModular_le_one (ENNReal.ofReal_pos.mpr hr)
        ENNReal.ofReal_lt_top (by simpa [ENNReal.toReal_ofReal hr.le] using hle)) hlt
    let E : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1) ∩
        {x | |f₀ x / r| ≤ (n : ℝ) + 1}
    have hE_meas : ∀ n : ℕ, MeasurableSet (E n) := fun n ↦
      Metric.isOpen_ball.measurableSet.inter
        (measurableSet_le (hf₀_meas.div_const r).norm measurable_const)
    have hE_mono : Monotone E := by
      intro m n hmn x hx
      have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      exact ⟨Metric.ball_subset_ball hmn' hx.1, hx.2.trans hmn'⟩
    have hE_union : (⋃ n : ℕ, E n) = Set.univ := by
      ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt (max ‖x‖ |f₀ x / r|)
      refine ⟨n, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]
        exact (le_max_left _ _).trans_lt (hn.trans (by linarith))
      · exact (le_max_right _ _).trans (hn.le.trans (by linarith))
    let I : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ x in E n, ENNReal.ofReal |f₀ x / r| ^ p x
    have hI_sup : (⨆ n : ℕ, I n) = varModular p Set.univ (fun x ↦ f₀ x / r) := by
      rw [varModular_def, Measure.restrict_univ]
      have hind_eq : ∀ n : ℕ, (∫⁻ x, (E n).indicator (fun y ↦ ENNReal.ofReal ‖f₀ y / r‖ ^ p y) x) =
          I n := fun n ↦ by
        simp_rw [Real.norm_eq_abs]
        exact lintegral_indicator (hE_meas n) _
      have hmeas_ind : ∀ n : ℕ, AEMeasurable
          (fun y ↦ (E n).indicator (fun z ↦ ENNReal.ofReal ‖f₀ z / r‖ ^ p z) y) volume :=
        fun n ↦ (((hf₀_meas.div_const r).norm.ennreal_ofReal.pow hp.1).indicator
          (hE_meas n)).aemeasurable
      simp_rw [← hind_eq, ← Real.norm_eq_abs]
      rw [← lintegral_iSup' hmeas_ind
        (Eventually.of_forall fun x m n hmn ↦
          Set.indicator_le_indicator_of_subset (hE_mono hmn)
            (fun _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ _)) x)]
      refine lintegral_congr fun x ↦ ?_
      have hx : x ∈ ⋃ n : ℕ, E n := hE_union ▸ mem_univ x
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      refine le_antisymm (iSup_le fun k ↦ Set.indicator_apply_le fun _ ↦ le_rfl) ?_
      exact (by simp [hn] : ENNReal.ofReal ‖f₀ x / r‖ ^ p x =
        (E n).indicator (fun y ↦ ENNReal.ofReal ‖f₀ y / r‖ ^ p y) x).trans_le
        (le_iSup (fun k ↦ (E k).indicator (fun y ↦ ENNReal.ofReal ‖f₀ y / r‖ ^ p y) x) n)
    rw [← hI_sup] at hmod_gt1
    obtain ⟨n, hn_gt1⟩ := lt_iSup_iff.mp hmod_gt1
    have hn_lt_top : I n < ⊤ := by
      let B_bd : ℝ := ((n : ℝ) + 1) ^ expSupUniv p
      have hB_nn : 0 ≤ B_bd := Real.rpow_nonneg (by positivity) _
      calc I n ≤ ∫⁻ _ in E n, ENNReal.ofReal B_bd := by
            refine setLIntegral_mono' (hE_meas n) fun x hx ↦ ?_
            rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (hP0.pos x).le]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : |f₀ x / r| ^ p x ≤ ((n : ℝ) + 1) ^ p x :=
              Real.rpow_le_rpow (abs_nonneg _) hx.2 (hP0.pos x).le
            exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (hP0.le_expSupUniv x))
        _ = ENNReal.ofReal B_bd * volume (E n) := setLIntegral_const (E n) (ENNReal.ofReal B_bd)
        _ ≤ ENNReal.ofReal B_bd * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d))
              ((n : ℝ) + 1)) :=
            mul_le_mul_right (measure_mono inter_subset_left) _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
    let M : ℝ := (I n).toReal
    have hM_gt1 : 1 < M := by
      have := ENNReal.toReal_strict_mono hn_lt_top.ne hn_gt1
      simpa [M] using this
    have hM_pos : 0 < M := zero_lt_one.trans hM_gt1
    let g : EuclideanSpace ℝ (Fin d) → ℝ :=
      (E n).indicator fun x ↦ (|f₀ x / r| ^ (p x - 1)) / M
    have hg_meas : Measurable g :=
      (((hf₀_meas.div_const r).norm.pow (hp.1.sub measurable_const)).div_const M).indicator
        (hE_meas n)
    have hg_mod : varModular (conjExponent p) Set.univ g ≤ 1 := by
      rw [varModular_def, Measure.restrict_univ]
      have hpt_g : ∀ x, ENNReal.ofReal |g x| ^ conjExponent p x ≤
          (E n).indicator (fun y ↦ (ENNReal.ofReal M)⁻¹ * ENNReal.ofReal |f₀ y / r| ^ p y) x := by
        intro x
        dsimp only [g]
        by_cases hx : x ∈ E n
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
          have hbase_nn : 0 ≤ |f₀ x / r| := abs_nonneg _
          have hnum_nn : 0 ≤ |f₀ x / r| ^ (p x - 1) := Real.rpow_nonneg hbase_nn _
          rw [abs_of_nonneg (div_nonneg hnum_nn hM_pos.le),
            ENNReal.ofReal_rpow_of_nonneg (div_nonneg hnum_nn hM_pos.le) (hP'0.pos x).le,
            ENNReal.ofReal_rpow_of_nonneg hbase_nn (hP0.pos x).le,
            ← ENNReal.ofReal_inv_of_pos hM_pos,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hM_pos.le)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.div_rpow hnum_nn hM_pos.le, ← Real.rpow_mul hbase_nn]
          have hexp_eq : (p x - 1) * conjExponent p x = p x := by
            rw [conjExponent_apply]
            field_simp [(sub_pos.mpr (hp.one_lt x)).ne']
          rw [hexp_eq, div_eq_mul_inv, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hbase_nn _)
          exact inv_anti₀ hM_pos
            ((Real.rpow_one M).symm.trans_le
              (Real.rpow_le_rpow_of_exponent_le hM_gt1.le (hp'.one_lt x).le))
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx,
            abs_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (hP'0.pos x)]
      calc ∫⁻ x, ENNReal.ofReal |g x| ^ conjExponent p x
          ≤ ∫⁻ x, (E n).indicator
              (fun y ↦ (ENNReal.ofReal M)⁻¹ * ENNReal.ofReal |f₀ y / r| ^ p y) x :=
            lintegral_mono hpt_g
        _ = (ENNReal.ofReal M)⁻¹ * I n := by
            rw [lintegral_indicator (hE_meas n),
              lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hM_pos).ne')]
        _ = 1 := by
            rw [← ENNReal.ofReal_toReal hn_lt_top.ne]
            exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hM_pos).ne' ENNReal.ofReal_ne_top
    have hg_norm : varLpNorm (conjExponent p) Set.univ g ≤ 1 :=
      varLpNorm_le_of_varModular_le_one zero_lt_one ENNReal.one_lt_top (by simpa using hg_mod)
    have hg_mem : MemVarLp (conjExponent p) Set.univ g :=
      ⟨hg_meas.aestronglyMeasurable, 1, zero_lt_one,
        by simpa using hg_mod.trans_lt ENNReal.one_lt_top⟩
    have hpair : ∫⁻ x, ENNReal.ofReal |f x| * ENNReal.ofReal |g x| = ENNReal.ofReal r := by
      have hae_pair : (fun x ↦ ENNReal.ofReal |f x| * ENNReal.ofReal |g x|) =ᵐ[volume]
          (E n).indicator (fun x ↦ ENNReal.ofReal (r / M) * ENNReal.ofReal |f₀ x / r| ^ p x) := by
        filter_upwards [hff₀] with x hx
        rw [hx]
        dsimp only [g]
        by_cases hxn : x ∈ E n
        · rw [Set.indicator_of_mem hxn, Set.indicator_of_mem hxn]
          have hbase_nn : 0 ≤ |f₀ x / r| := abs_nonneg _
          have hnum_nn : 0 ≤ |f₀ x / r| ^ (p x - 1) := Real.rpow_nonneg hbase_nn _
          rw [abs_of_nonneg (div_nonneg hnum_nn hM_pos.le),
            ← ENNReal.ofReal_mul (abs_nonneg _),
            ENNReal.ofReal_rpow_of_nonneg hbase_nn (hP0.pos x).le,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hf_eq : |f₀ x| = r * |f₀ x / r| := by
            rw [abs_div, abs_of_pos hr, mul_div_cancel₀ _ hr.ne']
          rw [hf_eq, show r * |f₀ x / r| * (|f₀ x / r| ^ (p x - 1) / M) =
              (r / M) * (|f₀ x / r| * |f₀ x / r| ^ (p x - 1)) by ring]
          congr 1
          by_cases hb0 : |f₀ x / r| = 0
          · simp [hb0, Real.zero_rpow (hP0.pos x).ne']
          · rw [← Real.rpow_one_add' hbase_nn (by linarith [hp.one_lt x])]
            congr 1; ring
        · rw [Set.indicator_of_notMem hxn, Set.indicator_of_notMem hxn]; simp
      rw [lintegral_congr_ae hae_pair, lintegral_indicator (hE_meas n),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      change ENNReal.ofReal (r / M) * I n = ENNReal.ofReal r
      rw [← ENNReal.ofReal_toReal hn_lt_top.ne]
      change ENNReal.ofReal (r / M) * ENNReal.ofReal M = ENNReal.ofReal r
      rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hM_pos.ne']
    exact hpair.symm.trans_le (le_iSup₂_of_le g hg_mem (le_iSup_of_le hg_norm le_rfl))
  by_cases htop : varLpNorm p Set.univ f = ⊤
  · have hS_top : S = ⊤ := eq_top_iff.mpr <| le_of_forall_lt fun c hc ↦ by
      set r : ℝ := c.toReal + 1
      have hr : 0 < r := by positivity
      exact (by simpa [ENNReal.ofReal_toReal hc.ne] using
        (ENNReal.ofReal_lt_ofReal_iff hr).mpr (lt_add_one c.toReal) :
        c < ENNReal.ofReal r).trans_le (hr_bound r hr (htop ▸ ENNReal.ofReal_lt_top))
    rw [htop, hS_top]; simp
  · by_cases hzero : varLpNorm p Set.univ f = 0
    · rw [hzero]; exact zero_le
    · have hnorm_pos : 0 < (varLpNorm p Set.univ f).toReal := ENNReal.toReal_pos hzero htop
      have hle_S : varLpNorm p Set.univ f ≤ S := by
        rw [← ENNReal.ofReal_toReal htop]
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        have hε_pos : (0 : ℝ) < ε := hε
        by_cases hlt_eps : (varLpNorm p Set.univ f).toReal ≤ (ε : ℝ)
        · exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (by simp)
        · push Not at hlt_eps
          set r : ℝ := (varLpNorm p Set.univ f).toReal - (ε : ℝ)
          have hr_pos : 0 < r := sub_pos.mpr hlt_eps
          have hr_lt : ENNReal.ofReal r < varLpNorm p Set.univ f := by
            rw [← ENNReal.ofReal_toReal htop]
            exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hzero htop)).mpr
              (sub_lt_self _ hε_pos)
          have h1 := hr_bound r hr_pos hr_lt
          calc ENNReal.ofReal (varLpNorm p Set.univ f).toReal
              = ENNReal.ofReal (r + (ε : ℝ)) := by congr 1; dsimp only [r]; ring
            _ = ENNReal.ofReal r + (ε : ℝ≥0∞) := by
                rw [ENNReal.ofReal_add hr_pos.le (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
            _ ≤ S + (ε : ℝ≥0∞) := add_le_add_left h1 _
      calc varLpNorm p Set.univ f
          ≤ S := hle_S
        _ = 1 * S := (one_mul S).symm
        _ ≤ 2 * S := mul_le_mul_of_nonneg_right one_le_two (zero_le : (0 : ℝ≥0∞) ≤ S)

/-- Boundedness of the real-valued Hardy–Littlewood maximal operator
`x ↦ (hardyLittlewoodMaximal f x).toReal` on `L^{q(·)}(ℝ^d)` for `q ∈ mathscr{B}(ℝ^d)`. -/
theorem MemClassB.varLpNorm_hardyLittlewoodMaximal_le
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : MemClassB q) :
    ∃ C > 0, ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, MemVarLp q Set.univ f →
      varLpNorm q Set.univ (fun x ↦ (hardyLittlewoodMaximal f x).toReal) ≤
        ENNReal.ofReal C * varLpNorm q Set.univ f := by
  obtain ⟨C, hC, hbd⟩ := hq.varLpNormENNReal_hardyLittlewoodMaximal_le
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  have hP0 := hq.memP.memP1.memP0
  have hf_lt : varLpNorm q Set.univ f < ⊤ := (memVarLp_iff_varLpNorm_lt_top hP0 hf.1).mp hf
  have hM_lt : varLpNormENNReal q Set.univ (hardyLittlewoodMaximal f) < ⊤ :=
    (hbd f hf).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_lt)
  rw [← varLpNormENNReal_eq_varLpNorm_toReal hP0
    (measurable_hardyLittlewoodMaximal f).aemeasurable hM_lt]
  exact hbd f hf

end LuxemburgNormAPI

/-! ### Gaussian measure mutual absolute continuity and norm bridge -/

section GaussianLebesgueBridge

variable {d : ℕ}

/-- `gaussianMeasure d` is absolutely continuous with respect to Lebesgue measure `volume`. -/
lemma gaussianMeasure_absolutelyContinuous_volume (d : ℕ) :
    gaussianMeasure d ≪ volume := by
  rw [gaussianMeasure_def]
  exact withDensity_absolutelyContinuous _ _

/-- Lebesgue measure `volume` is absolutely continuous with respect to `gaussianMeasure d`. -/
lemma volume_absolutelyContinuous_gaussianMeasure (d : ℕ) :
    volume ≪ gaussianMeasure d := by
  intro s hs
  obtain ⟨t, hst, ht_meas, ht_null⟩ := exists_measurable_superset_of_null hs
  rw [gaussianMeasure_def, withDensity_apply _ ht_meas, ← lintegral_indicator ht_meas,
    lintegral_eq_zero_iff ((measurable_gaussianDensity d).ennreal_ofReal.indicator ht_meas)]
    at ht_null
  have hvol_t : volume t = 0 := by
    rw [show t = {x | ¬ ¬ (x ∈ t)} from by ext; simp, ← ae_iff]
    filter_upwards [ht_null] with x hx hxt
    rw [Set.indicator_of_mem hxt] at hx
    exact (ENNReal.ofReal_pos.mpr (gaussianDensity_pos d x)).ne' hx
  exact measure_mono_null hst hvol_t

/-- Equivalence of almost-everywhere predicates under `gaussianMeasure d` and `volume`. -/
lemma ae_gaussianMeasure_iff {P : EuclideanSpace ℝ (Fin d) → Prop} :
    (∀ᵐ x ∂gaussianMeasure d, P x) ↔ (∀ᵐ x ∂volume, P x) := by
  simp only [ae_iff]
  exact ⟨fun h ↦ volume_absolutelyContinuous_gaussianMeasure d h,
    fun h ↦ gaussianMeasure_absolutelyContinuous_volume d h⟩

/-- Equivalence of a.e. strong measurability under `gaussianMeasure d` and `volume`. -/
lemma aestronglyMeasurable_gaussianMeasure_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    AEStronglyMeasurable f (gaussianMeasure d) ↔ AEStronglyMeasurable f volume :=
  ⟨fun h ↦ h.mono_ac (volume_absolutelyContinuous_gaussianMeasure d),
    fun h ↦ h.mono_ac (gaussianMeasure_absolutelyContinuous_volume d)⟩

/-- Equivalence of a.e. measurability under `gaussianMeasure d` and `volume`. -/
lemma aemeasurable_gaussianMeasure_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    AEMeasurable f (gaussianMeasure d) ↔ AEMeasurable f volume :=
  ⟨fun h ↦ h.mono_ac (volume_absolutelyContinuous_gaussianMeasure d),
    fun h ↦ h.mono_ac (gaussianMeasure_absolutelyContinuous_volume d)⟩

/-- Constructing `MeasureTheory.IsBoundedExponent` on `gaussianMeasure d` from pointwise bounds
and Lebesgue a.e. measurability. -/
lemma isBoundedExponent_gaussianMeasure {p : EuclideanSpace ℝ (Fin d) → ℝ} {pMin pMax : ℝ}
    (hpMin : 1 ≤ pMin) (hpMax : pMin ≤ pMax) (hp_meas : AEMeasurable p volume)
    (hbd : ∀ x, p x ∈ Set.Icc pMin pMax) :
    MeasureTheory.IsBoundedExponent p (gaussianMeasure d) pMin pMax :=
  ⟨hpMin, hpMax, aemeasurable_gaussianMeasure_iff.mpr hp_meas, ae_of_all _ hbd⟩

private lemma rpow_mul_gaussianDensity_eq {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_pos : ∀ x, 0 < p x) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    |u x| ^ p x * gaussianDensity d x =
      Real.pi ^ (-(d : ℝ) / 2) * |u x * Real.exp (-‖x‖ ^ 2 / p x)| ^ p x := by
  rw [gaussianDensity_def, abs_mul, abs_of_pos (Real.exp_pos _),
    Real.mul_rpow (abs_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul,
    div_mul_cancel₀ _ (hp_pos x).ne']
  ring

private lemma enorm_rpow_mul_gaussianDensity_eq {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_pos : ∀ x, 0 < p x) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (gaussianDensity d x) * ‖u x‖ₑ ^ p x =
      ENNReal.ofReal (Real.pi ^ (-(d : ℝ) / 2)) *
        ENNReal.ofReal |u x * Real.exp (-‖x‖ ^ 2 / p x)| ^ p x := by
  have hpi_nn : 0 ≤ Real.pi ^ (-(d : ℝ) / 2) := (Real.rpow_pos_of_pos Real.pi_pos _).le
  have hnorm_u : ‖u x‖ₑ = ENNReal.ofReal |u x| := Real.eNorm_eq_ofReal_abs (u x)
  rw [hnorm_u, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (hp_pos x).le,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (hp_pos x).le,
    ← ENNReal.ofReal_mul (gaussianDensity_pos d x).le,
    ← ENNReal.ofReal_mul hpi_nn, mul_comm (gaussianDensity d x),
    rpow_mul_gaussianDensity_eq hp_pos u x]

/-- Exact relation between `MeasureTheory.eVarLpModular` under `gaussianMeasure d` and
`VariableLebesgue.varModular` of the Gaussian-weighted function `u * exp (-‖·‖ ^ 2 / p)`. -/
lemma eVarLpModular_gaussianMeasure_eq {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_pos : ∀ x, 0 < p x) (hp_meas : AEMeasurable p volume)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : AEStronglyMeasurable u volume) :
    MeasureTheory.eVarLpModular p u (gaussianMeasure d) =
      ENNReal.ofReal (Real.pi ^ (-(d : ℝ) / 2)) *
        VariableLebesgue.varModular p Set.univ
          (fun x ↦ u x * Real.exp (-‖x‖ ^ 2 / p x)) := by
  rw [MeasureTheory.eVarLpModular_def, gaussianMeasure_def,
    lintegral_withDensity_eq_lintegral_mul₀
      (measurable_gaussianDensity d).ennreal_ofReal.aemeasurable
      (hu.eNorm.pow hp_meas),
    VariableLebesgue.varModular_def, Measure.restrict_univ,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun x ↦ enorm_rpow_mul_gaussianDensity_eq hp_pos u x

/-- Equivalence of Lebesgue integrability of `|u|^p * gaussianDensity d` and the
Gaussian-weighted Lebesgue modular integrand `|u * exp (-‖·‖ ^ 2 / p)|^p`. -/
lemma integrable_rpow_mul_gaussianDensity_iff {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_pos : ∀ x, 0 < p x) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    Integrable (fun x ↦ |u x| ^ p x * gaussianDensity d x) volume ↔
      Integrable (fun x ↦ |u x * Real.exp (-‖x‖ ^ 2 / p x)| ^ p x) volume := by
  have hpi_ne : Real.pi ^ (-(d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  simp_rw [rpow_mul_gaussianDensity_eq hp_pos]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hpi_ne) _

/-- Evaluation of `MeasureTheory.varLpModular` under `gaussianMeasure d` as a Lebesgue integral
against `gaussianDensity d`. -/
lemma varLpModular_gaussianMeasure_eq {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_pos : ∀ x, 0 < p x) (hp_meas : AEMeasurable p volume)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : AEStronglyMeasurable u volume)
    (hint : Integrable (fun x ↦ |u x| ^ p x * gaussianDensity d x) volume) :
    MeasureTheory.varLpModular p u (gaussianMeasure d) =
      ∫ x, |u x| ^ p x * gaussianDensity d x := by
  have heq_int : ∫ x, |u x| ^ p x * gaussianDensity d x =
      Real.pi ^ (-(d : ℝ) / 2) *
        ∫ x, |u x * Real.exp (-‖x‖ ^ 2 / p x)| ^ p x := by
    simp_rw [rpow_mul_gaussianDensity_eq hp_pos]; exact integral_const_mul _ _
  have hint_v : Integrable (fun x ↦ |u x * Real.exp (-‖x‖ ^ 2 / p x)| ^ p x) volume :=
    (integrable_rpow_mul_gaussianDensity_iff hp_pos u).mp hint
  have he_eq : MeasureTheory.eVarLpModular p u (gaussianMeasure d) =
      ENNReal.ofReal (∫ x, |u x| ^ p x * gaussianDensity d x) := by
    rw [eVarLpModular_gaussianMeasure_eq hp_pos hp_meas hu,
      VariableLebesgue.varModular_def, Measure.restrict_univ, heq_int,
      ENNReal.ofReal_mul (Real.rpow_pos_of_pos Real.pi_pos _).le]
    congr 1
    have hcongr : (fun x ↦ ENNReal.ofReal |u x * Real.exp (-‖x‖ ^ 2 / p x)| ^ p x) =
        fun x ↦ ENNReal.ofReal (|u x * Real.exp (-‖x‖ ^ 2 / p x)| ^ p x) := by
      ext x; rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (hp_pos x).le]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_v
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  rw [MeasureTheory.varLpModular_eq_toReal_eVarLpModular
    (aestronglyMeasurable_gaussianMeasure_iff.mpr hu)
    (aemeasurable_gaussianMeasure_iff.mpr hp_meas)
    (ae_of_all _ fun x ↦ (hp_pos x).le) (he_eq ▸ ENNReal.ofReal_lt_top), he_eq,
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (gaussianDensity_pos d x).le)]

/-- Upper bound `MeasureTheory.eVarLpNorm p u (gaussianMeasure d) ≤ VariableLebesgue.varLpNorm`
for the Gaussian-weighted function `u * exp (-‖·‖ ^ 2 / p)`. -/
lemma eVarLpNorm_gaussianMeasure_le_varLpNorm {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_pos : ∀ x, 0 < p x) (hp_meas : AEMeasurable p volume)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : AEStronglyMeasurable u volume) :
    MeasureTheory.eVarLpNorm p u (gaussianMeasure d) ≤
      VariableLebesgue.varLpNorm p Set.univ (fun x ↦ u x * Real.exp (-‖x‖ ^ 2 / p x)) := by
  rw [VariableLebesgue.varLpNorm_def]
  refine le_sInf fun η hη ↦ ?_
  obtain ⟨hη0, hηtop, hmod⟩ := hη
  have hηr0 : 0 < η.toReal := ENNReal.toReal_pos hη0.ne' hηtop.ne
  let r : NNReal := η.toNNReal
  have hr_pos : 0 < r := ENNReal.toNNReal_pos hη0.ne' hηtop.ne
  have hr_coe : (r : ℝ≥0∞) = η := ENNReal.coe_toNNReal hηtop.ne
  have hr_real : (r : ℝ) = η.toReal := rfl
  have hpi_le1 : ENNReal.ofReal (Real.pi ^ (-(d : ℝ) / 2)) ≤ 1 := by
    rw [ENNReal.ofReal_le_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_two.trans Real.two_le_pi)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) zero_le_two)
  have hu_div : AEStronglyMeasurable (fun x ↦ u x / η.toReal) volume :=
    (hu.mul aestronglyMeasurable_const).congr (ae_of_all _ fun x ↦ (div_eq_mul_inv (u x) _).symm)
  have hdiv_mod : (∫⁻ x, (‖u x‖ₑ / (r : ℝ≥0∞)) ^ p x ∂gaussianMeasure d) ≤ 1 := by
    have hrew : (∫⁻ x, (‖u x‖ₑ / (r : ℝ≥0∞)) ^ p x ∂gaussianMeasure d) =
        MeasureTheory.eVarLpModular p (fun x ↦ u x / η.toReal) (gaussianMeasure d) := by
      rw [MeasureTheory.eVarLpModular_def]
      refine lintegral_congr fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_div, abs_of_pos hηr0,
        ← hr_real, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_div_of_pos (show (0 : ℝ) < r from hr_pos)]
    rw [hrew, eVarLpModular_gaussianMeasure_eq hp_pos hp_meas hu_div]
    have hfun_eq : (fun x ↦ (u x / η.toReal) * Real.exp (-‖x‖ ^ 2 / p x)) =
        (fun x ↦ (u x * Real.exp (-‖x‖ ^ 2 / p x)) / η.toReal) := by
      ext x; ring
    rw [hfun_eq]
    calc ENNReal.ofReal (Real.pi ^ (-(d : ℝ) / 2)) *
            VariableLebesgue.varModular p Set.univ
              (fun x ↦ (u x * Real.exp (-‖x‖ ^ 2 / p x)) / η.toReal)
        ≤ 1 * 1 := mul_le_mul' hpi_le1 hmod
      _ = 1 := one_mul 1
  rw [← hr_coe, MeasureTheory.eVarLpNorm_def]
  exact iInf₂_le_of_le r hr_pos (iInf_le _ hdiv_mod)

/-- Reverse comparison: `VariableLebesgue.varLpNorm` of the Gaussian-weighted function
`u * exp (-‖·‖ ^ 2 / p)` is bounded by `π ^ (d / (2 * pMin))` times
`MeasureTheory.eVarLpNorm p u (gaussianMeasure d)`. -/
lemma varLpNorm_le_const_mul_eVarLpNorm_gaussianMeasure {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {pMin pMax : ℝ} (hpMin : 1 ≤ pMin)
    (hp_meas : AEMeasurable p volume) (hbd : ∀ x, p x ∈ Set.Icc pMin pMax)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : AEStronglyMeasurable u volume) :
    VariableLebesgue.varLpNorm p Set.univ (fun x ↦ u x * Real.exp (-‖x‖ ^ 2 / p x)) ≤
      ENNReal.ofReal (Real.pi ^ ((d : ℝ) / (2 * pMin))) *
        MeasureTheory.eVarLpNorm p u (gaussianMeasure d) := by
  have hpMin_pos : 0 < pMin := zero_lt_one.trans_le hpMin
  have hp_pos : ∀ x, 0 < p x := fun x ↦ hpMin_pos.trans_le (hbd x).1
  let K : ℝ := Real.pi ^ ((d : ℝ) / (2 * pMin))
  have hK_ge1 : 1 ≤ K :=
    Real.one_le_rpow (one_le_two.trans Real.two_le_pi)
      (div_nonneg (Nat.cast_nonneg d) (by positivity))
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge1
  have hKe_pos : ENNReal.ofReal K ≠ 0 := (ENNReal.ofReal_pos.mpr hK_pos).ne'
  rw [← ENNReal.inv_mul_le_iff hKe_pos ENNReal.ofReal_ne_top, MeasureTheory.eVarLpNorm_def]
  refine le_iInf fun r ↦ le_iInf fun hr ↦ le_iInf fun hr_mod ↦ ?_
  rw [ENNReal.inv_mul_le_iff hKe_pos ENNReal.ofReal_ne_top]
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ u x * Real.exp (-‖x‖ ^ 2 / p x)
  have hr_pos : (0 : ℝ) < r := hr
  have hKr_pos : 0 < K * r := mul_pos hK_pos hr_pos
  have hKr_e_pos : 0 < ENNReal.ofReal K * (r : ℝ≥0∞) :=
    ENNReal.mul_pos hKe_pos (ENNReal.coe_pos.mpr hr).ne'
  have hKr_e_top : ENNReal.ofReal K * (r : ℝ≥0∞) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top
  refine VariableLebesgue.varLpNorm_le_of_varModular_le_one hKr_e_pos hKr_e_top ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK_pos.le, ENNReal.coe_toReal]
  rw [VariableLebesgue.varModular_def, Measure.restrict_univ]
  have hpt : ∀ x, ENNReal.ofReal |v x / (K * r)| ^ p x ≤
      ENNReal.ofReal (Real.pi ^ (-(d : ℝ) / 2)) * ENNReal.ofReal |v x / (r : ℝ)| ^ p x := by
    intro x
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (hp_pos x).le,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (hp_pos x).le,
      ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos Real.pi_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow_ge : Real.pi ^ ((d : ℝ) / 2) ≤ K ^ p x := by
      calc Real.pi ^ ((d : ℝ) / 2)
          = (Real.pi ^ ((d : ℝ) / (2 * pMin))) ^ pMin := by
            rw [← Real.rpow_mul Real.pi_pos.le]; congr 1; field_simp [hpMin_pos.ne']
        _ = K ^ pMin := rfl
        _ ≤ K ^ p x := Real.rpow_le_rpow_of_exponent_le hK_ge1 (hbd x).1
    have hdiv_eq : |v x / (K * r)| ^ p x = (K ^ p x)⁻¹ * |v x / (r : ℝ)| ^ p x := by
      rw [show v x / (K * r) = (v x / r) / K by ring, abs_div, abs_of_pos hK_pos,
        Real.div_rpow (abs_nonneg _) hK_pos.le, div_eq_inv_mul]
    rw [hdiv_eq]
    have hinv_le : (K ^ p x)⁻¹ ≤ Real.pi ^ (-(d : ℝ) / 2) := by
      rw [show Real.pi ^ (-(d : ℝ) / 2) = (Real.pi ^ ((d : ℝ) / 2))⁻¹ by
        rw [← Real.rpow_neg Real.pi_pos.le]; congr 1; ring]
      exact inv_anti₀ (Real.rpow_pos_of_pos Real.pi_pos _) hpow_ge
    exact mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg (abs_nonneg _) _)
  have hmod_r : MeasureTheory.eVarLpModular p (fun x ↦ u x / (r : ℝ)) (gaussianMeasure d) ≤ 1 := by
    rw [MeasureTheory.eVarLpModular_def]
    refine le_trans (le_of_eq (lintegral_congr fun x ↦ ?_)) hr_mod
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_div, abs_of_pos hr_pos,
      ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_div_of_pos hr_pos]
  have hu_div_r : AEStronglyMeasurable (fun x ↦ u x / (r : ℝ)) volume :=
    (hu.mul aestronglyMeasurable_const).congr (ae_of_all _ fun x ↦ (div_eq_mul_inv (u x) _).symm)
  rw [eVarLpModular_gaussianMeasure_eq hp_pos hp_meas hu_div_r,
    VariableLebesgue.varModular_def, Measure.restrict_univ] at hmod_r
  have hfun_eq (x) : (u x / (r : ℝ)) * Real.exp (-‖x‖ ^ 2 / p x) = v x / (r : ℝ) := by
    dsimp [v]; ring
  simp_rw [hfun_eq] at hmod_r
  change ∫⁻ x, ENNReal.ofReal |v x / (K * r)| ^ p x ≤ 1
  calc ∫⁻ x, ENNReal.ofReal |v x / (K * r)| ^ p x
      ≤ ∫⁻ x, ENNReal.ofReal (Real.pi ^ (-(d : ℝ) / 2)) *
          ENNReal.ofReal |v x / (r : ℝ)| ^ p x := lintegral_mono hpt
    _ = ENNReal.ofReal (Real.pi ^ (-(d : ℝ) / 2)) *
          ∫⁻ x, ENNReal.ofReal |v x / (r : ℝ)| ^ p x :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ 1 := hmod_r

/-- Equivalence of Gaussian `MeasureTheory.MemVarLp` and weighted Lebesgue
`VariableLebesgue.MemVarLp`. -/
lemma memVarLp_gaussianMeasure_iff_variableLebesgue {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp0 : VariableLebesgue.MemP0 p)
    {pMin pMax : ℝ} (hpMin : 1 ≤ pMin) (hbd : ∀ x, p x ∈ Set.Icc pMin pMax)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : AEStronglyMeasurable u volume) :
    MeasureTheory.MemVarLp p u (gaussianMeasure d) ↔
      VariableLebesgue.MemVarLp p Set.univ (fun x ↦ u x * Real.exp (-‖x‖ ^ 2 / p x)) := by
  have hp_pos : ∀ x, 0 < p x := hp0.pos
  have hv_meas : AEStronglyMeasurable (fun x ↦ u x * Real.exp (-‖x‖ ^ 2 / p x))
      (volume.restrict Set.univ) := by
    rw [Measure.restrict_univ]
    exact hu.mul (Real.measurable_exp.comp_aemeasurable
      ((continuous_norm.pow 2).neg.measurable.aemeasurable.div
        hp0.1.aemeasurable)).aestronglyMeasurable
  rw [MeasureTheory.memVarLp_iff, aestronglyMeasurable_gaussianMeasure_iff,
    VariableLebesgue.memVarLp_iff_varLpNorm_lt_top hp0 hv_meas]
  refine ⟨fun ⟨_, hlt⟩ ↦ ?_, fun hlt ↦ ⟨hu, ?_⟩⟩
  · exact (varLpNorm_le_const_mul_eVarLpNorm_gaussianMeasure hpMin hp0.1.aemeasurable
      hbd hu).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt)
  · exact (eVarLpNorm_gaussianMeasure_le_varLpNorm hp_pos hp0.1.aemeasurable hu).trans_lt hlt

/-- Turning an integrable modular bound `∫ |u|^p γ_d ≤ C` into `MemVarLp` and `varLpNorm ≤ max 1 C`
on `gaussianMeasure d`. -/
lemma varLpNorm_gaussianMeasure_le_of_modular_le {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {pMin pMax C : ℝ}
    (hp : MeasureTheory.IsBoundedExponent p (gaussianMeasure d) pMin pMax)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : AEStronglyMeasurable u volume)
    (hint : Integrable (fun x ↦ |u x| ^ p x * gaussianDensity d x) volume)
    (hmod : (∫ x, |u x| ^ p x * gaussianDensity d x) ≤ C) :
    MeasureTheory.MemVarLp p u (gaussianMeasure d) ∧
      MeasureTheory.varLpNorm p u (gaussianMeasure d) ≤ max 1 C := by
  let K : ℝ := max 1 C
  have hK1 : 1 ≤ K := le_max_left 1 C
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  let rnn : NNReal := ⟨K, hK_pos.le⟩
  have hrnn_pos : 0 < rnn := hK_pos
  have hp_meas : AEMeasurable p volume := aemeasurable_gaussianMeasure_iff.mp hp.aemeasurable
  have hp_ae : ∀ᵐ x ∂volume, 1 ≤ p x := ae_gaussianMeasure_iff.mp hp.ae_one_le
  have hpt : ∀ᵐ x ∂volume, |u x / K| ^ p x * gaussianDensity d x ≤
      K⁻¹ * (|u x| ^ p x * gaussianDensity d x) := by
    filter_upwards [hp_ae] with x hx
    rw [abs_div, abs_of_pos hK_pos, Real.div_rpow (abs_nonneg _) hK_pos.le]
    have hK_pow : K ≤ K ^ p x := by
      simpa using Real.rpow_le_rpow_of_exponent_le hK1 hx
    calc |u x| ^ p x / K ^ p x * gaussianDensity d x
        = (K ^ p x)⁻¹ * (|u x| ^ p x * gaussianDensity d x) := by ring
      _ ≤ K⁻¹ * (|u x| ^ p x * gaussianDensity d x) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hK_pos hK_pow)
            (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (gaussianDensity_pos d x).le)
  have hu_div_K : AEStronglyMeasurable (fun x ↦ u x / K) volume :=
    (hu.mul aestronglyMeasurable_const).congr (ae_of_all _ fun x ↦ (div_eq_mul_inv (u x) _).symm)
  have hint_div : Integrable (fun x ↦ |u x / K| ^ p x * gaussianDensity d x) volume := by
    refine (hint.const_mul K⁻¹).mono' ?_ ?_
    · exact ((hu_div_K.norm.aemeasurable.pow hp_meas).aestronglyMeasurable.mul
        (measurable_gaussianDensity d).aestronglyMeasurable)
    · filter_upwards [hpt] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (gaussianDensity_pos d x).le)]
      exact hx
  have hmod_div : (∫ x, |u x / K| ^ p x * gaussianDensity d x) ≤ 1 := by
    calc ∫ x, |u x / K| ^ p x * gaussianDensity d x
        ≤ ∫ x, K⁻¹ * (|u x| ^ p x * gaussianDensity d x) :=
          integral_mono_ae hint_div (hint.const_mul K⁻¹) hpt
      _ = K⁻¹ * ∫ x, |u x| ^ p x * gaussianDensity d x := integral_const_mul _ _
      _ ≤ K⁻¹ * C := mul_le_mul_of_nonneg_left hmod (inv_nonneg.mpr hK_pos.le)
      _ ≤ K⁻¹ * K := mul_le_mul_of_nonneg_left (le_max_right 1 C) (inv_nonneg.mpr hK_pos.le)
      _ = 1 := inv_mul_cancel₀ hK_pos.ne'
  have hu_gm : AEStronglyMeasurable u (gaussianMeasure d) :=
    aestronglyMeasurable_gaussianMeasure_iff.mpr hu
  have he_le : MeasureTheory.eVarLpNorm p u (gaussianMeasure d) ≤ (rnn : ℝ≥0∞) := by
    rw [MeasureTheory.eVarLpNorm_le_coe_iff hp hu_gm hrnn_pos]
    have hl : (∫⁻ x, (‖u x‖ₑ / (rnn : ℝ≥0∞)) ^ p x ∂gaussianMeasure d) =
        MeasureTheory.eVarLpModular p (fun x ↦ u x / K) (gaussianMeasure d) := by
      rw [MeasureTheory.eVarLpModular_def]
      refine lintegral_congr fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_div, abs_of_pos hK_pos,
        show (rnn : ℝ≥0∞) = ENNReal.ofReal K from ENNReal.ofReal_coe_nnreal.symm,
        ENNReal.ofReal_div_of_pos hK_pos]
    rw [hl, MeasureTheory.eVarLpModular_def, gaussianMeasure_def,
      lintegral_withDensity_eq_lintegral_mul₀
        (measurable_gaussianDensity d).ennreal_ofReal.aemeasurable
        (hu_div_K.eNorm.pow hp_meas)]
    have hcongr : (fun x ↦ ENNReal.ofReal (gaussianDensity d x) * ‖u x / K‖ₑ ^ p x) =ᵐ[volume]
        (fun x ↦ ENNReal.ofReal (|u x / K| ^ p x * gaussianDensity d x)) := by
      filter_upwards [hp.ae_nonneg |> ae_gaussianMeasure_iff.mp] with x hpx
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpx,
        ← ENNReal.ofReal_mul (gaussianDensity_pos d x).le, mul_comm]
    simp_rw [Pi.mul_apply]
    rw [lintegral_congr_ae hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hint_div
        (Eventually.of_forall fun x ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (gaussianDensity_pos d x).le),
      ENNReal.ofReal_le_one]
    exact hmod_div
  refine ⟨⟨hu_gm, he_le.trans_lt ENNReal.coe_lt_top⟩, ?_⟩
  rw [MeasureTheory.varLpNorm_def]
  exact (ENNReal.toReal_mono ENNReal.coe_ne_top he_le).trans_eq rfl

/-- Converting a unit-modular bound on a sublinear/homogeneous operator `T` into `MemVarLp` and
`varLpNorm` boundedness on `L^{p(·)}(ℝ^d, γ_d)`. -/
lemma varLpNorm_gaussianMeasure_homogeneous_le {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {pMin pMax C_mod : ℝ}
    (hp : MeasureTheory.IsBoundedExponent p (gaussianMeasure d) pMin pMax)
    (T : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (hT_zero : ∀ f, AEStronglyMeasurable f volume → f =ᵐ[volume] 0 → T f =ᵐ[volume] 0)
    (hT_meas : ∀ f, MeasureTheory.MemVarLp p f (gaussianMeasure d) →
      AEStronglyMeasurable (T f) volume)
    (hT_scale : ∀ f (r : ℝ), 0 < r → MeasureTheory.MemVarLp p f (gaussianMeasure d) →
      ∀ᵐ x ∂volume, |T f x| ≤ r * |T (fun y ↦ f y / r) x|)
    (hT_mod : ∀ g, AEStronglyMeasurable g volume →
      Integrable (fun y ↦ |g y| ^ p y * gaussianDensity d y) volume →
      (∫ y, |g y| ^ p y * gaussianDensity d y) ≤ 1 →
      Integrable (fun x ↦ |T g x| ^ p x * gaussianDensity d x) volume ∧
        (∫ x, |T g x| ^ p x * gaussianDensity d x) ≤ C_mod) :
    ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      MeasureTheory.MemVarLp p f (gaussianMeasure d) →
      MeasureTheory.MemVarLp p (T f) (gaussianMeasure d) ∧
        MeasureTheory.varLpNorm p (T f) (gaussianMeasure d) ≤
          max 1 C_mod * MeasureTheory.varLpNorm p f (gaussianMeasure d) := by
  intro f hf
  by_cases hf0 : MeasureTheory.varLpNorm p f (gaussianMeasure d) = 0
  · have hae_gm : f =ᵐ[gaussianMeasure d] 0 :=
      (MeasureTheory.varLpNorm_eq_zero_iff_ae_eq_zero hp hf).mp hf0
    have hae_vol : f =ᵐ[volume] 0 := ae_gaussianMeasure_iff.mp hae_gm
    have hT0_vol : T f =ᵐ[volume] 0 :=
      hT_zero f (aestronglyMeasurable_gaussianMeasure_iff.mp hf.1) hae_vol
    have hT0_gm : T f =ᵐ[gaussianMeasure d] 0 := ae_gaussianMeasure_iff.mpr hT0_vol
    refine ⟨(MeasureTheory.MemVarLp.zero hp.ae_pos).congr_ae hT0_gm.symm, ?_⟩
    rw [MeasureTheory.varLpNorm_congr_ae hT0_gm, MeasureTheory.varLpNorm_def,
      MeasureTheory.eVarLpNorm_zero hp.ae_pos, ENNReal.toReal_zero, hf0, mul_zero]
  · set r : ℝ := MeasureTheory.varLpNorm p f (gaussianMeasure d)
    have hr_pos : 0 < r := lt_of_le_of_ne (MeasureTheory.varLpNorm_nonneg _ _ _) (Ne.symm hf0)
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ f y / r
    have hg_eq : g = r⁻¹ • f := by ext y; simp [g, div_eq_mul_inv, mul_comm]
    have hg_mem : MeasureTheory.MemVarLp p g (gaussianMeasure d) := by
      rw [hg_eq]; exact hf.const_smul hp.ae_pos r⁻¹
    have hg_meas : AEStronglyMeasurable g volume :=
      aestronglyMeasurable_gaussianMeasure_iff.mp hg_mem.1
    have hp_meas : AEMeasurable p volume := aemeasurable_gaussianMeasure_iff.mp hp.aemeasurable
    have hp_ae_pos : ∀ᵐ y ∂volume, 0 < p y := ae_gaussianMeasure_iff.mp hp.ae_pos
    have hg_rpow_int : Integrable (fun y ↦ |g y| ^ p y) (gaussianMeasure d) := by
      simpa only [Real.norm_eq_abs] using
        ((MeasureTheory.memVarLp_iff_integrable_rpow hp).mp hg_mem).2
    have hg_int_vol : Integrable (fun y ↦ |g y| ^ p y * gaussianDensity d y) volume := by
      rw [gaussianMeasure_def, integrable_withDensity_iff
        (measurable_gaussianDensity d).ennreal_ofReal] at hg_rpow_int
      · refine hg_rpow_int.congr (Eventually.of_forall fun y ↦ ?_)
        dsimp only; rw [ENNReal.toReal_ofReal (gaussianDensity_pos d y).le, mul_comm]
      · exact ae_of_all _ fun y ↦ ENNReal.ofReal_lt_top
    have hg_mod_eq : MeasureTheory.varLpModular p g (gaussianMeasure d) =
        ∫ y, |g y| ^ p y * gaussianDensity d y := by
      have heq_of : MeasureTheory.eVarLpModular p g (gaussianMeasure d) =
          ENNReal.ofReal (∫ y, |g y| ^ p y * gaussianDensity d y) := by
        have hcongr : (fun x ↦ ENNReal.ofReal (gaussianDensity d x) * ‖g x‖ₑ ^ p x) =ᵐ[volume]
            (fun y ↦ ENNReal.ofReal (|g y| ^ p y * gaussianDensity d y)) := by
          filter_upwards [hp_ae_pos] with y hy
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hy.le,
            ← ENNReal.ofReal_mul (gaussianDensity_pos d y).le, mul_comm]
        rw [MeasureTheory.eVarLpModular_def, gaussianMeasure_def,
          lintegral_withDensity_eq_lintegral_mul₀
            (measurable_gaussianDensity d).ennreal_ofReal.aemeasurable
            (hg_meas.eNorm.pow hp_meas)]
        simp_rw [Pi.mul_apply]
        rw [lintegral_congr_ae hcongr,
          ← ofReal_integral_eq_lintegral_ofReal hg_int_vol (Eventually.of_forall fun y ↦
            mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (gaussianDensity_pos d y).le)]
      rw [MeasureTheory.varLpModular_eq_toReal_eVarLpModular hg_mem.1 hp.aemeasurable hp.ae_nonneg
        (heq_of ▸ ENNReal.ofReal_lt_top), heq_of,
        ENNReal.toReal_ofReal (integral_nonneg fun y ↦
          mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (gaussianDensity_pos d y).le)]
    have hg_mod_one : (∫ y, |g y| ^ p y * gaussianDensity d y) = 1 := by
      rw [← hg_mod_eq, ← MeasureTheory.varLpModular_div_varLpNorm_eq_one hp hf hf0,
        MeasureTheory.varLpModular_def]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hr_pos]
      rfl
    obtain ⟨hTg_int, hTg_mod⟩ := hT_mod g hg_meas hg_int_vol hg_mod_one.le
    obtain ⟨hTg_mem, hTg_norm⟩ := varLpNorm_gaussianMeasure_le_of_modular_le hp
      (hT_meas g hg_mem) hTg_int hTg_mod
    have hscale_gm : ∀ᵐ x ∂gaussianMeasure d, ‖T f x‖ₑ ≤ ‖(r • T g) x‖ₑ := by
      refine (ae_gaussianMeasure_iff.mpr (hT_scale f r hr_pos hf)).mono fun x hx ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, Pi.smul_apply, smul_eq_mul,
        abs_mul, abs_of_pos hr_pos]
      exact ENNReal.ofReal_le_ofReal hx
    have hTf_e_le : MeasureTheory.eVarLpNorm p (T f) (gaussianMeasure d) ≤
        ENNReal.ofReal r * MeasureTheory.eVarLpNorm p (T g) (gaussianMeasure d) := by
      calc MeasureTheory.eVarLpNorm p (T f) (gaussianMeasure d)
          ≤ MeasureTheory.eVarLpNorm p (r • T g) (gaussianMeasure d) :=
            MeasureTheory.eVarLpNorm_mono_ae hp.ae_nonneg hscale_gm
        _ = ENNReal.ofReal r * MeasureTheory.eVarLpNorm p (T g) (gaussianMeasure d) := by
            rw [MeasureTheory.eVarLpNorm_const_smul hp.ae_pos, Real.eNorm_eq_ofReal_abs,
              abs_of_pos hr_pos]
    refine ⟨⟨aestronglyMeasurable_gaussianMeasure_iff.mpr (hT_meas f hf),
      hTf_e_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hTg_mem.2)⟩, ?_⟩
    calc MeasureTheory.varLpNorm p (T f) (gaussianMeasure d)
        = (MeasureTheory.eVarLpNorm p (T f) (gaussianMeasure d)).toReal := rfl
      _ ≤ (ENNReal.ofReal r * MeasureTheory.eVarLpNorm p (T g) (gaussianMeasure d)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hTg_mem.2.ne) hTf_e_le
      _ = r * MeasureTheory.varLpNorm p (T g) (gaussianMeasure d) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr_pos.le, MeasureTheory.varLpNorm_def]
      _ ≤ r * max 1 C_mod := mul_le_mul_of_nonneg_left hTg_norm hr_pos.le
      _ = max 1 C_mod * r := mul_comm _ _

end GaussianLebesgueBridge

end Papers.arxiv_2208_11864
