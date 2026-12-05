module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael W. Fisher, Gabriela Hug, Florian
   Dörfler, "Approximation by Simple Poles -- Part I: Density and Geometric Convergence Rate in
   Hardy Space", arXiv:2207.03982 (v1), https://arxiv.org/abs/2207.03982. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2207_03982.PoleSelection
public import Papers.arxiv_2207_03982.SpiralCovering

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.RatFunc.Degree

/-!
# Source Counterexamples and MIMO Benchmark (`arXiv:2207.03982v1`)

Formalizes the non-distinct-pole counterexample to Lemma 3 (`\label{lem:second}`) and Corollary 2
(`\label{cor:siso}`), the unnormalized outermost spiral-pole limit disproof for Corollary 4
(`\label{cor:poles}`, eq. (2)), and the non-degenerate $2 \times 2$ MIMO transfer function
`benchmarkMIMO` jointly satisfying `PolesInClosedBall` and `AssumptionA1`–`AssumptionA5`, proved
under standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Polynomial Set Topology
open scoped BigOperators ComplexConjugate Matrix Real

namespace Papers.arxiv_2207_03982

/-! ### 1. Counterexample 1: Omitted Pairwise-Distinctness in Lemma 3 and Corollary 2 -/

section CounterexampleSISO

private lemma norm_double_pole_approx_ge_one_exists (c : Fin 2 → ℂ) :
    ∃ z ∈ Complex.unitCircleSet,
      1 ≤ ‖(∑ i : Fin 2, c i * (z - (0 : ℂ))⁻¹) - ((z - 0) ^ 2)⁻¹‖ := by
  let f : ℂ → ℂ := fun z ↦ (∑ i : Fin 2, c i * (z - (0 : ℂ))⁻¹) - ((z - 0) ^ 2)⁻¹
  have hsum : f 1 + f (-1) = -2 := by simp only [f, Fin.sum_univ_two, sub_zero]; norm_num; ring
  have htri : (2 : ℝ) ≤ ‖f 1‖ + ‖f (-1)‖ := by
    calc (2 : ℝ) = ‖(-2 : ℂ)‖ := by norm_num
      _ = ‖f 1 + f (-1)‖ := by rw [hsum]
      _ ≤ ‖f 1‖ + ‖f (-1)‖ := norm_add_le _ _
  by_cases h : 1 ≤ ‖f 1‖
  · exact ⟨1, by simp, h⟩
  · exact ⟨-1, by simp, by dsimp only [f] at htri h; linarith⟩
private lemma continuousOn_double_pole_approx (c : Fin 2 → ℂ) :
    ContinuousOn (fun z : ℂ ↦ (∑ i : Fin 2, c i * (z - (0 : ℂ))⁻¹) - ((z - 0) ^ 2)⁻¹)
      Complex.unitCircleSet := by
  have hne : ∀ z ∈ Complex.unitCircleSet, z - (0 : ℂ) ≠ 0 := fun z hz h0 ↦ by
    have hnorm := Complex.mem_unitCircleSet_iff.mp hz; rw [sub_zero] at h0; simp [h0] at hnorm
  have hinv : ContinuousOn (fun z : ℂ ↦ (z - (0 : ℂ))⁻¹) Complex.unitCircleSet :=
    (continuousOn_id.sub continuousOn_const).inv₀ hne
  simp only [Fin.sum_univ_two]
  exact ((continuousOn_const.mul hinv).add (continuousOn_const.mul hinv)).sub
    (((continuousOn_id.sub continuousOn_const).pow 2).inv₀ fun z hz ↦ pow_ne_zero 2 (hne z hz))
private lemma one_le_scalarHardyH2Norm_double_pole_approx (c : Fin 2 → ℂ) :
    1 ≤ scalarHardyH2Norm
      (fun z ↦ (∑ i : Fin 2, c i * (z - (0 : ℂ))⁻¹) - ((z - 0) ^ 2)⁻¹) := by
  let f : ℂ → ℂ := fun z ↦ (∑ i : Fin 2, c i * (z - (0 : ℂ))⁻¹) - ((z - 0) ^ 2)⁻¹
  let a : ℂ := c 0 + c 1; let g : ℂ → ℂ := fun z ↦ 1 - a * z
  have hg : Complex.IsInUnitDiskHardy g := by
    simpa only [g, smul_eq_mul, id_eq] using
      (Complex.isInUnitDiskHardy_const (1 : ℂ)).sub (Complex.isInUnitDiskHardy_id.smul a)
  have hint_g : ∫ z, g z ∂Complex.unitCircleMeasure = 1 := by
    simpa [g] using Complex.integral_unitCircleMeasure_disk hg
  have hint_re : ∫ z, (g z).re ∂Complex.unitCircleMeasure = 1 := by
    simpa [Complex.reCLM_apply, hint_g] using
      Complex.reCLM.integral_comp_comm hg.integrable_unitCircleMeasure
  have hpt : ∀ z : ℂ, 2 * (g z).re - 1 ≤ ‖g z‖ ^ 2 := fun z ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg ((g z).re - 1), sq_nonneg (g z).im]
  let : IsProbabilityMeasure Complex.unitCircleMeasure :=
    Complex.isProbabilityMeasure_unitCircleMeasure
  have hire : Integrable (fun z ↦ (g z).re) Complex.unitCircleMeasure :=
    Complex.reCLM.integrable_comp hg.integrable_unitCircleMeasure
  have hmono := integral_mono (f := fun z ↦ 2 * (g z).re - 1) (g := fun z ↦ ‖g z‖ ^ 2)
    ((hire.const_mul 2).sub (integrable_const (1 : ℝ))) hg.integrable_norm_sq_unitCircleMeasure hpt
  rw [integral_sub (f := fun z ↦ 2 * (g z).re) (g := fun _ ↦ (1 : ℝ))
      (hire.const_mul 2) (integrable_const (1 : ℝ)),
    integral_const_mul, hint_re, integral_const, probReal_univ, smul_eq_mul, mul_one] at hmono
  have hae_eq : (fun z ↦ ‖f z‖ ^ 2) =ᵐ[Complex.unitCircleMeasure] fun z ↦ ‖g z‖ ^ 2 := by
    filter_upwards [Complex.ae_mem_unitCircleSet] with z hz
    have hz1 : ‖z‖ = 1 := Complex.mem_unitCircleSet_iff.mp hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz1 ▸ one_ne_zero)
    have hfg : (-z ^ 2) * f z = g z := by
      dsimp only [f, g, a]; rw [Fin.sum_univ_two]; simp only [sub_zero]; field_simp [hz0]; ring
    rw [show ‖g z‖ = ‖f z‖ by rw [← hfg, norm_mul, norm_neg, norm_pow, hz1, one_pow, one_mul]]
  rw [scalarHardyH2Norm_def, ← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by rw [integral_congr_ae hae_eq]; linarith)

/-- Counterexample to Lemma 3 (`\label{lem:second}`) and Corollary 2 (`\label{cor:siso}`) of
`arXiv:2207.03982v1` when $p_1, \dots, p_m$ are not assumed pairwise distinct: for $m = 2$,
$r = 1 / 2$, $p_1 = p_2 = 0$, and $q = 0$, all stated hypotheses hold and the stated upper bounds
of Lemma 3 and Corollary 2 equal $0$ (with positive denominators), yet for every choice of scalar
weights $c_1, c_2 \in \mathbb{C}$, the approximation error to $(z - q)^{-2} = z^{-2}$ is at least
$1$ at some point of $\mathbb{T}$, in $\mathcal{H}_\infty$, and in $\mathcal{H}_2$. -/
theorem counterexample_siso_nonDistinct_poles :
    let p : Fin 2 → ℂ := fun _ ↦ 0
    (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧
    ((∀ i : Fin 2, p i ∈ Metric.closedBall (0 : ℂ) (1 / 2)) ∧
      (∀ i : Fin 2, p i ∈ Complex.openUnitDisk)) ∧
    (0 : ℂ) ∈ Complex.openUnitDisk ∧
    (poleSetMaxDist 0 (Finset.univ.image p) = 0 ∧
      poleSetMaxDist 0 (Finset.univ.image p) < 1) ∧
    Metric.infDist (0 : ℂ) Complex.unitCircleSet = 1 ∧
    (((‖(0 : ℂ)‖ + 2) ^ 2 - (‖(0 : ℂ)‖ + 1) ^ 2) /
        (Metric.infDist (0 : ℂ) Complex.unitCircleSet ^ 2 * (1 - 1 / 2) ^ 2)) *
      poleSetMaxDist 0 (Finset.univ.image p) = 0 ∧
    (∑ k ∈ Finset.Icc 1 2, ∑ S ∈ (Finset.univ : Finset (Fin 2)).powersetCard k,
      ∑ i ∈ Finset.Icc 1 k, ∑ T ∈ S.powersetCard i,
        ‖(0 : ℂ)‖ ^ (k - i) * ∏ j ∈ T, ‖p j - 0‖) = 0 ∧
    (∑ k ∈ Finset.Icc 1 2, ∑ S ∈ (Finset.univ : Finset (Fin 2)).powersetCard k,
      ∑ i ∈ Finset.Icc 1 k, ∑ T ∈ S.powersetCard i,
        ‖(0 : ℂ)‖ ^ (k - i) * ∏ j ∈ T, ‖p j - 0‖) /
      (Metric.infDist (0 : ℂ) Complex.unitCircleSet ^ 2 *
        ∏ i : Fin 2, Metric.infDist (p i) Complex.unitCircleSet) = 0 ∧
    ∀ c : Fin 2 → ℂ,
      (∃ z ∈ Complex.unitCircleSet,
        1 ≤ ‖(∑ i : Fin 2, c i * (z - p i)⁻¹) - ((z - 0) ^ 2)⁻¹‖) ∧
      1 ≤ scalarHardyHInfNorm (fun z ↦ (∑ i : Fin 2, c i * (z - p i)⁻¹) - ((z - 0) ^ 2)⁻¹) ∧
      1 ≤ scalarHardyH2Norm (fun z ↦ (∑ i : Fin 2, c i * (z - p i)⁻¹) - ((z - 0) ^ 2)⁻¹) := by
  dsimp only
  have hp_dist : poleSetMaxDist 0 (Finset.univ.image fun _ : Fin 2 ↦ (0 : ℂ)) = 0 := by
    refine le_antisymm ((poleSetMaxDist_le_iff le_rfl).mpr fun x hx ↦ ?_)
      (poleSetMaxDist_nonneg _ _)
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx; simp
  have hinf0 : Metric.infDist (0 : ℂ) Complex.unitCircleSet = 1 := by
    simpa using infDist_unitCircleSet_of_norm_le_one (by simp : ‖(0 : ℂ)‖ ≤ 1)
  have hlem3_num : (∑ k ∈ Finset.Icc 1 2, ∑ S ∈ (Finset.univ : Finset (Fin 2)).powersetCard k,
      ∑ i ∈ Finset.Icc 1 k, ∑ T ∈ S.powersetCard i,
        ‖(0 : ℂ)‖ ^ (k - i) * ∏ _j ∈ T, ‖(0 : ℂ) - 0‖) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun S _ ↦
      Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun T hT ↦ ?_
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp
      ((Finset.mem_powersetCard.mp hT).2 ▸ (Finset.mem_Icc.mp hi).1)
    rw [Finset.prod_eq_zero hj₀ (by simp), mul_zero]
  refine ⟨by norm_num, ⟨fun _ ↦ by norm_num, fun _ ↦ by simp⟩, by simp,
    ⟨hp_dist, hp_dist ▸ zero_lt_one⟩, hinf0, by rw [hp_dist, mul_zero], hlem3_num,
    by rw [hlem3_num, zero_div], fun c ↦ ?_⟩
  obtain ⟨z₀, hz₀, hge1⟩ := norm_double_pole_approx_ge_one_exists c
  exact ⟨⟨z₀, hz₀, hge1⟩, hge1.trans (norm_le_scalarHardyHInfNorm_of_continuousOn
    (continuousOn_double_pole_approx c) hz₀), one_le_scalarHardyH2Norm_double_pole_approx c⟩

end CounterexampleSISO

/-! ### 2. Counterexample 2: Outermost Consecutive Spiral Pole Distance -/

section CounterexampleSpiral

/-- Disproof of an unnormalized constant-target interpretation of eq. (2) in Corollary 4
(`\label{cor:poles}`, `part1_v2.tex:2682`): for every $m_0 \in \mathbb{N}$, $2\pi c_{m_0} > 0$,
whereas the outermost consecutive spiral pole distance $d(p_{n-1}, p_n)$ for $m = 2n$ converges
to $0$ and therefore does not converge to $2\pi c_{m_0}$. -/
theorem counterexample_outermost_spiralPole_unnormalized (m₀ : ℕ) :
    0 < 2 * Real.pi * spiralConst m₀ ∧
      ¬ Tendsto (fun n : ℕ ↦ dist (spiralPole (2 * n) (n - 1)) (spiralPole (2 * n) n))
        atTop (𝓝 (2 * Real.pi * spiralConst m₀)) := by
  have hpos : 0 < 2 * Real.pi * spiralConst m₀ := mul_pos Real.two_pi_pos (spiralConst_pos m₀)
  exact ⟨hpos, fun ht ↦ hpos.ne' (tendsto_nhds_unique ht tendsto_dist_spiralPole_outermost_zero)⟩

end CounterexampleSpiral

/-! ### 3. Non-Degenerate $2 \times 2$ MIMO Transfer Function Benchmark -/

section BenchmarkMIMO

private lemma inv_algebraMap_num_denom {P : ℝ[X]} (hP : P.Monic) :
    ((algebraMap ℝ[X] (RatFunc ℝ) P)⁻¹).num = 1 ∧
      ((algebraMap ℝ[X] (RatFunc ℝ) P)⁻¹).denom = P := by
  let x : RatFunc ℝ := (algebraMap ℝ[X] (RatFunc ℝ) P)⁻¹
  have hx_div : x = algebraMap ℝ[X] (RatFunc ℝ) 1 / algebraMap ℝ[X] (RatFunc ℝ) P := by simp [x]
  have hdvd1 : x.denom ∣ P := hx_div ▸ RatFunc.denom_div_dvd 1 P
  have hmul : x.num * P = 1 * x.denom := (RatFunc.num_mul_eq_mul_denom_iff hP.ne_zero).mpr hx_div
  have hdvd2 : P ∣ x.denom := ⟨x.num, by linear_combination -hmul⟩
  have hden : x.denom = P :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le hP (RatFunc.monic_denom x) hdvd2
      (Polynomial.natDegree_le_of_dvd hdvd1 hP.ne_zero)
  exact ⟨mul_right_cancel₀ hP.ne_zero (hmul.trans (congrArg (1 * ·) hden)), hden⟩

private lemma monic_quad_quarter : (X ^ 2 + C (1 / 4 : ℝ) : ℝ[X]).Monic :=
  (Polynomial.monic_X_pow 2).add_of_left (Polynomial.degree_C_le.trans_lt (by simp))
private lemma map_quad_quarter_eq_mul :
    ((X ^ 2 + C (1 / 4 : ℝ) : ℝ[X]).map Complex.ofRealHom) =
      (X - C (Complex.I / 2)) * (X - C (-Complex.I / 2)) := by
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    map_div₀, map_one, map_ofNat]
  rw [neg_div, map_neg, show (X - C (Complex.I / 2)) * (X - -C (Complex.I / 2)) =
    X ^ 2 - C (Complex.I / 2) ^ 2 by ring, ← map_pow,
    show (Complex.I / 2) ^ 2 = -(1 / 4 : ℂ) by rw [div_pow, Complex.I_sq]; norm_num,
    map_neg, sub_neg_eq_add]
private lemma hasRootsInUnitDisk_half : (X - C (1 / 2 : ℝ)).HasRootsInUnitDisk := by
  rw [Polynomial.hasRootsInUnitDisk_iff]; intro z hz
  simp only [map_sub, aeval_X, aeval_C, Complex.real_smul, Algebra.algebraMap_eq_smul_one] at hz
  rw [show z = (1 / 2 : ℂ) from sub_eq_zero.mp (by simpa using hz)]; norm_num
private lemma hasRootsInUnitDisk_quad_quarter : (X ^ 2 + C (1 / 4 : ℝ)).HasRootsInUnitDisk := by
  rw [show (X ^ 2 + C (1 / 4 : ℝ) : ℝ[X]) = X ^ 2 + C 0 * X + C (1 / 4 : ℝ) by simp,
    Polynomial.hasRootsInUnitDisk_quadratic_iff]; norm_num
private lemma rootMultiplicity_X_sub_C_le_one (a q : ℂ) : (X - C a).rootMultiplicity q ≤ 1 := by
  rw [Polynomial.rootMultiplicity_X_sub_C]; split_ifs <;> decide
private lemma rootMultiplicity_X_sub_C_sq_self (a : ℂ) :
    ((X - C a) ^ 2).rootMultiplicity a = 2 := by
  rw [sq, Polynomial.rootMultiplicity_mul
    (mul_ne_zero (Polynomial.X_sub_C_ne_zero a) (Polynomial.X_sub_C_ne_zero a))]
  simp [Polynomial.rootMultiplicity_X_sub_C]

/-- Non-degenerate $2 \times 2$ MIMO strictly proper stable real rational transfer function matrix
with a repeated real pole at $1 / 2$ of multiplicity $2$ in entry $(0, 0)$, off-diagonal coupling
$(z - 1 / 2)^{-1}$ in entry $(0, 1)$, zero in entry $(1, 0)$, and non-real conjugate poles at
$\pm i / 2$ in entry $(1, 1)$. -/
def benchmarkMIMO : StrictlyProperTransferFun (Fin 2) (Fin 2) where
  entry := !![(algebraMap ℝ[X] (RatFunc ℝ) ((X - C (1 / 2 : ℝ)) ^ 2))⁻¹,
      (algebraMap ℝ[X] (RatFunc ℝ) (X - C (1 / 2 : ℝ)))⁻¹;
    0, (algebraMap ℝ[X] (RatFunc ℝ) (X ^ 2 + C (1 / 4 : ℝ)))⁻¹]
  stable i j := by
    fin_cases i <;> fin_cases j <;> dsimp
    · rw [(inv_algebraMap_num_denom ((Polynomial.monic_X_sub_C (1 / 2 : ℝ)).pow 2)).2, sq,
        Polynomial.hasRootsInUnitDisk_mul_iff]
      exact ⟨hasRootsInUnitDisk_half, hasRootsInUnitDisk_half⟩
    · rw [(inv_algebraMap_num_denom (Polynomial.monic_X_sub_C (1 / 2 : ℝ))).2]
      exact hasRootsInUnitDisk_half
    · intro z hz; simp at hz
    · rw [(inv_algebraMap_num_denom monic_quad_quarter).2]; exact hasRootsInUnitDisk_quad_quarter
  strictlyProper i j := by
    fin_cases i <;> fin_cases j <;> dsimp
    · obtain ⟨hnum, hden⟩ :=
        inv_algebraMap_num_denom ((Polynomial.monic_X_sub_C (1 / 2 : ℝ)).pow 2)
      rw [hnum, hden]; simp [Polynomial.degree_X_sub_C]
    · obtain ⟨hnum, hden⟩ := inv_algebraMap_num_denom (Polynomial.monic_X_sub_C (1 / 2 : ℝ))
      rw [hnum, hden]; simp [Polynomial.degree_X_sub_C]
    · simp
    · obtain ⟨hnum, hden⟩ := inv_algebraMap_num_denom monic_quad_quarter
      rw [hnum, hden, Polynomial.degree_one,
        Polynomial.degree_eq_natDegree monic_quad_quarter.ne_zero,
        show (X ^ 2 + C (1 / 4 : ℝ) : ℝ[X]).natDegree = 2 by compute_degree!]
      exact WithBot.coe_pos.mpr two_pos

/-- Defining equation for `benchmarkMIMO.entry`. -/
theorem benchmarkMIMO_entry_def :
    benchmarkMIMO.entry = !![(algebraMap ℝ[X] (RatFunc ℝ) ((X - C (1 / 2 : ℝ)) ^ 2))⁻¹,
        (algebraMap ℝ[X] (RatFunc ℝ) (X - C (1 / 2 : ℝ)))⁻¹;
      0, (algebraMap ℝ[X] (RatFunc ℝ) (X ^ 2 + C (1 / 4 : ℝ)))⁻¹] := by rfl

/-- `benchmarkMIMO` is nonzero. -/
theorem benchmarkMIMO_ne_zero : benchmarkMIMO ≠ 0 := by
  intro h0
  have hentry := congrFun (congrFun (congrArg StrictlyProperTransferFun.entry h0) 0) 1
  simp only [benchmarkMIMO_entry_def, StrictlyProperTransferFun.zero_entry, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.zero_apply,
    inv_eq_zero] at hentry
  exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero (1 / 2 : ℝ)) hentry

private lemma benchmarkMIMO_map_denom_00 :
    ((benchmarkMIMO.entry 0 0).denom.map Complex.ofRealHom) = (X - C (1 / 2 : ℂ)) ^ 2 := by
  dsimp [benchmarkMIMO]
  rw [(inv_algebraMap_num_denom ((Polynomial.monic_X_sub_C (1 / 2 : ℝ)).pow 2)).2]; simp
private lemma benchmarkMIMO_map_denom_01 :
    ((benchmarkMIMO.entry 0 1).denom.map Complex.ofRealHom) = X - C (1 / 2 : ℂ) := by
  dsimp [benchmarkMIMO]
  rw [(inv_algebraMap_num_denom (Polynomial.monic_X_sub_C (1 / 2 : ℝ))).2]; simp
private lemma benchmarkMIMO_map_denom_10 :
    ((benchmarkMIMO.entry 1 0).denom.map Complex.ofRealHom) = 1 := by simp [benchmarkMIMO]
private lemma benchmarkMIMO_map_denom_11 :
    ((benchmarkMIMO.entry 1 1).denom.map Complex.ofRealHom) =
      (X - C (Complex.I / 2)) * (X - C (-Complex.I / 2)) := by
  dsimp [benchmarkMIMO]
  rw [(inv_algebraMap_num_denom monic_quad_quarter).2]; exact map_quad_quarter_eq_mul

/-- All three target poles $1 / 2$, $i / 2$, and $-i / 2$ belong to `benchmarkMIMO.poles`. -/
theorem mem_poles_benchmarkMIMO :
    (1 / 2 : ℂ) ∈ benchmarkMIMO.poles ∧ (Complex.I / 2) ∈ benchmarkMIMO.poles ∧
      (-Complex.I / 2) ∈ benchmarkMIMO.poles := by
  have hev (p : ℝ[X]) (z : ℂ) : Polynomial.aeval z p = (p.map Complex.ofRealHom).eval z := by
    rw [Polynomial.eval_map]; rfl
  refine ⟨(benchmarkMIMO.mem_poles_iff _).mpr
      ⟨0, 1, by rw [hev]; simp [benchmarkMIMO_map_denom_01]⟩,
    (benchmarkMIMO.mem_poles_iff _).mpr ⟨1, 1, by rw [hev]; simp [benchmarkMIMO_map_denom_11]⟩,
    (benchmarkMIMO.mem_poles_iff _).mpr ⟨1, 1, by rw [hev]; simp [benchmarkMIMO_map_denom_11]⟩⟩

/-- Exact complex pole set of `benchmarkMIMO`. -/
theorem poles_benchmarkMIMO : benchmarkMIMO.poles = {1 / 2, Complex.I / 2, -Complex.I / 2} := by
  have hev (p : ℝ[X]) (z : ℂ) : Polynomial.aeval z p = (p.map Complex.ofRealHom).eval z := by
    rw [Polynomial.eval_map]; rfl
  refine Finset.Subset.antisymm (fun q hq ↦ ?_) fun q hq ↦ ?_
  · obtain ⟨i, j, hij⟩ := (benchmarkMIMO.mem_poles_iff q).mp hq; rw [hev] at hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one] at hij
    · simp only [benchmarkMIMO_map_denom_00, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sq_eq_zero_iff, sub_eq_zero] at hij; simp [hij]
    · simp only [benchmarkMIMO_map_denom_01, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] at hij; simp [hij]
    · simp [benchmarkMIMO_map_denom_10] at hij
    · simp only [benchmarkMIMO_map_denom_11, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hij
      rcases hij with rfl | rfl <;> simp
  · obtain ⟨h1, h2, h3⟩ := mem_poles_benchmarkMIMO
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> assumption

/-- The repeated pole $1 / 2$ of `benchmarkMIMO` has exact pole multiplicity $2$. -/
theorem poleMultiplicity_benchmarkMIMO_half : benchmarkMIMO.poleMultiplicity (1 / 2 : ℂ) = 2 := by
  rw [StrictlyProperTransferFun.poleMultiplicity_def]
  refine le_antisymm (Finset.sup_le fun ⟨i, j⟩ _ ↦ ?_) ?_
  · fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
    · simp only [benchmarkMIMO_map_denom_00, rootMultiplicity_X_sub_C_sq_self, le_rfl]
    · simp only [benchmarkMIMO_map_denom_01, Polynomial.rootMultiplicity_X_sub_C, ↓reduceIte]
      decide
    · simp only [benchmarkMIMO_map_denom_10]
      rw [Polynomial.rootMultiplicity_eq_zero (by simp)]; exact Nat.zero_le 2
    · simp only [benchmarkMIMO_map_denom_11]; rw [Polynomial.rootMultiplicity_eq_zero]
      · exact Nat.zero_le 2
      · rw [Polynomial.IsRoot.def]
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          mul_eq_zero, sub_eq_zero, not_or]
        constructor <;> intro h <;> have him := congrArg Complex.im h <;> norm_num at him
  · refine le_trans ?_ (Finset.le_sup (f := fun p : Fin 2 × Fin 2 ↦
      ((benchmarkMIMO.entry p.1 p.2).denom.map Complex.ofRealHom).rootMultiplicity (1 / 2))
      (Finset.mem_univ (0, 0)))
    simp only [benchmarkMIMO_map_denom_00, rootMultiplicity_X_sub_C_sq_self, le_rfl]

/-- `benchmarkMIMO` has maximum pole multiplicity $2$. -/
theorem maxPoleMultiplicity_benchmarkMIMO : benchmarkMIMO.maxPoleMultiplicity = 2 := by
  refine le_antisymm ?_ (by simpa only [poleMultiplicity_benchmarkMIMO_half] using
    benchmarkMIMO.poleMultiplicity_le_maxPoleMultiplicity (1 / 2 : ℂ))
  rw [StrictlyProperTransferFun.maxPoleMultiplicity_def]; refine Finset.sup_le fun q _ ↦ ?_
  rw [StrictlyProperTransferFun.poleMultiplicity_def]; refine Finset.sup_le fun ⟨i, j⟩ _ ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
  · simp only [benchmarkMIMO_map_denom_00]; rw [sq, Polynomial.rootMultiplicity_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))]
    linarith [rootMultiplicity_X_sub_C_le_one (1 / 2) q]
  · simp only [benchmarkMIMO_map_denom_01]; linarith [rootMultiplicity_X_sub_C_le_one (1 / 2) q]
  · simp only [benchmarkMIMO_map_denom_10]
    rw [Polynomial.rootMultiplicity_eq_zero (by simp)]; exact Nat.zero_le 2
  · simp only [benchmarkMIMO_map_denom_11]; rw [Polynomial.rootMultiplicity_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))]
    linarith [rootMultiplicity_X_sub_C_le_one (Complex.I / 2) q,
      rootMultiplicity_X_sub_C_le_one (-Complex.I / 2) q]

/-- Explicit conjugation-closed candidate pole set
$\mathcal{P} = \{2 / 5, 3 / 5, i / 3, -i / 3\} \subset \overline{B}_{3/5}$. -/
def benchmarkPoleSet : Finset ℂ := {2 / 5, 3 / 5, Complex.I / 3, -Complex.I / 3}
/-- Defining equation for `benchmarkPoleSet`. -/
theorem benchmarkPoleSet_def :
    benchmarkPoleSet = {2 / 5, 3 / 5, Complex.I / 3, -Complex.I / 3} := by rfl
/-- Explicit finite set $\sigma = \{0, -1 / 4\} \subset \mathbb{D}$ of plant poles. -/
def benchmarkPlantPoles : Finset ℂ := {0, -1 / 4}
/-- Defining equation for `benchmarkPlantPoles`. -/
theorem benchmarkPlantPoles_def : benchmarkPlantPoles = {0, -1 / 4} := by rfl

/-- `benchmarkPoleSet` contains $4$ distinct complex poles. -/
theorem card_benchmarkPoleSet : benchmarkPoleSet.card = 4 := by
  have hre {z w : ℂ} (h : z.re ≠ w.re) : z ≠ w := fun e ↦ h (congrArg Complex.re e)
  have him {z w : ℂ} (h : z.im ≠ w.im) : z ≠ w := fun e ↦ h (congrArg Complex.im e)
  simp [benchmarkPoleSet_def, show (2 / 5 : ℂ) ≠ 3 / 5 by norm_num,
    hre (z := 2 / 5) (w := Complex.I / 3) (by norm_num),
    hre (z := 2 / 5) (w := -Complex.I / 3) (by norm_num),
    hre (z := 3 / 5) (w := Complex.I / 3) (by norm_num),
    hre (z := 3 / 5) (w := -Complex.I / 3) (by norm_num),
    him (z := Complex.I / 3) (w := -Complex.I / 3) (by norm_num)]

private lemma dist_lt_one_of_mem_benchmark {p q : ℂ}
    (hp : p ∈ benchmarkPoleSet) (hq : q ∈ benchmarkMIMO.poles) : dist p q < 1 := by
  have hq_b : 0 ≤ q.re ∧ q.re ≤ 1 / 2 ∧ |q.im| ≤ 1 / 2 := by
    rw [poles_benchmarkMIMO] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  refine lt_of_pow_lt_pow_left₀ 2 zero_le_one (show dist p q ^ 2 < 1 ^ 2 by
    rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    rw [benchmarkPoleSet_def] at hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    obtain ⟨hq1, hq2, hq3⟩ := hq_b; obtain ⟨hq3l, hq3u⟩ := abs_le.mp hq3
    rcases hp with rfl | rfl | rfl | rfl <;> simp <;> nlinarith)

/-- Joint non-vacuity witness: `benchmarkMIMO`, `benchmarkPoleSet`, and `benchmarkPlantPoles`
simultaneously satisfy `PolesInClosedBall` (for $r = 3 / 5$), `AssumptionA1`, `AssumptionA2`,
`AssumptionA3`, `AssumptionA4`, and `AssumptionA5` (with positive plant-pole separation margin
`plantSeparationDelta`). -/
theorem benchmarkMIMO_joint_assumptions :
    PolesInClosedBall benchmarkPoleSet (3 / 5) ∧ AssumptionA1 benchmarkPoleSet ∧
    AssumptionA2 benchmarkMIMO benchmarkPoleSet ∧ AssumptionA3 benchmarkPoleSet ∧
    AssumptionA4 benchmarkMIMO benchmarkPoleSet ∧
    AssumptionA5 benchmarkMIMO benchmarkPoleSet benchmarkPlantPoles
      (fun q ↦ closestPoles benchmarkPoleSet q (benchmarkMIMO.poleMultiplicity q)) ∧
    0 < plantSeparationDelta benchmarkMIMO benchmarkPlantPoles
      (fun q ↦ closestPoles benchmarkPoleSet q (benchmarkMIMO.poleMultiplicity q)) := by
  have hball : PolesInClosedBall benchmarkPoleSet (3 / 5) := by
    rw [polesInClosedBall_def]; refine ⟨by norm_num, by norm_num, fun p hp ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]; rw [Finset.mem_coe, benchmarkPoleSet_def] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp <;> norm_num
  have hA1 : AssumptionA1 benchmarkPoleSet := by rw [assumptionA1_def]; exact ⟨3 / 5, hball⟩
  have hA2 : AssumptionA2 benchmarkMIMO benchmarkPoleSet := by
    rw [assumptionA2_def, maxPoleMultiplicity_benchmarkMIMO, card_benchmarkPoleSet]; decide
  have hA3 : AssumptionA3 benchmarkPoleSet := by
    rw [assumptionA3_def]; intro p hp; rw [benchmarkPoleSet_def] at hp ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    rcases hp with rfl | rfl | rfl | rfl <;> simp [neg_div]
  have hA4 : AssumptionA4 benchmarkMIMO benchmarkPoleSet := by
    rw [assumptionA4_def, poleMaxDist_lt_iff one_pos]; intro q hq
    rw [poleApproxDist_def, poleSetMaxDist_lt_iff one_pos]
    exact fun p hp ↦ dist_lt_one_of_mem_benchmark (closestPoles_subset _ _ _ hp) hq
  have hA5 : AssumptionA5 benchmarkMIMO benchmarkPoleSet benchmarkPlantPoles
      (fun q ↦ closestPoles benchmarkPoleSet q (benchmarkMIMO.poleMultiplicity q)) := by
    rw [assumptionA5_def]; refine ⟨fun lam hlam ↦ ?_,
      fun q _ ↦ closestPoles_isClosestPoleSubset _ _ _, fun q _ lam hlam _ hmem ↦ ?_⟩
    · rw [Finset.mem_coe, benchmarkPlantPoles_def] at hlam
      simp only [Finset.mem_insert, Finset.mem_singleton] at hlam
      rcases hlam with rfl | rfl
      · simp
      · simp; norm_num
    · have hp := closestPoles_subset _ _ _ hmem
      rw [benchmarkPoleSet_def] at hp; rw [benchmarkPlantPoles_def] at hlam
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hlam
      have hp_prop : lam ≠ 0 ∧ 0 ≤ lam.re := by
        rcases hp with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_⟩ <;> norm_num
      rcases hlam with rfl | rfl
      · exact hp_prop.1 rfl
      · linarith [hp_prop.2, show (-1 / 4 : ℂ).re < 0 by norm_num]
  exact ⟨hball, hA1, hA2, hA3, hA4, hA5, (plantSeparationDelta_pos_and_le hA2 hA5).1⟩

end BenchmarkMIMO

end Papers.arxiv_2207_03982
