module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Raymond Cheng and Christopher Felder,
"On Interpolation by Functions in \ell_A^p", arXiv:2210.05823 (v1),
https://arxiv.org/abs/2210.05823. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2210_05823.BirkhoffJames

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic

/-!
# Multiplier Algebra $\mathscr{M}_p$, the $p$-Pseudohyperbolic Quasimetric, and Weak Separation

Section 6 of Raymond Cheng and Christopher Felder, *On Interpolation by
Functions in $\ell_A^p$* (`arXiv:2210.05823v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_05823.LpAnalytic.multiplierCLM`,
  `Papers.arxiv_2210_05823.LpAnalytic.norm_multiplierCLM`,
  `Papers.arxiv_2210_05823.LpAnalytic.ofL1`,
  `Papers.arxiv_2210_05823.LpAnalytic.norm_apply_le_multiplierNorm`: bounded multiplication
  operator realization of $\mathscr{M}_p$, contractive inclusion $\ell^1_A \hookrightarrow
  \mathscr{M}_p$, and uniform $H^\infty(\mathbb{D})$ bound on multipliers.
* `Papers.arxiv_2210_05823.LpAnalytic.norm_apply_le_multiplierNorm_mul_norm_of_apply_zero`,
  `Papers.arxiv_2210_05823.LpAnalytic.norm_apply_le_mul_norm_of_apply_zero`: $p$-Schwarz bounds
  $|\varphi(z)| \le \|\varphi\|_{\mathscr{M}_p} |z|$ and $|\varphi(z)| \le M |z|$ for multipliers
  vanishing at the origin.
* `Papers.arxiv_2210_05823.pseudoHyperbolicP_le_mul_pseudoHyperbolicExpr`,
  `Papers.arxiv_2210_05823.pseudoHyperbolicExpr_le_mul_pseudoHyperbolicP`,
  `Papers.arxiv_2210_05823.isAsymmetricQuasimetricOn_pseudoHyperbolicP`,
  `Papers.arxiv_2210_05823.exists_mem_ball_pseudoHyperbolicP_ne_comm`: two-sided comparability of
  $\rho_p$ with the classical pseudohyperbolic metric $\rho_2$, asymmetric quasimetric property on
  $\mathbb{D}$, and asymmetry for $p \ne 2$.
* `Papers.arxiv_2210_05823.LpAnalytic.pseudoHyperbolicP_map_le_of_multiplierNorm_le_one`,
  `Papers.arxiv_2210_05823.LpAnalytic.exists_const_pseudoHyperbolicP_map_le`: $p$-Schwarz--Pick
  estimates for contractive multipliers in $\mathscr{M}_p$.
* `Papers.arxiv_2210_05823.LpAnalytic.pDiskFactor`,
  `Papers.arxiv_2210_05823.LpAnalytic.norm_pDiskFactor`,
  `Papers.arxiv_2210_05823.LpAnalytic.norm_pDiskFactor_le`,
  `Papers.arxiv_2210_05823.LpAnalytic.isPInner_ofL1_pDiskFactor`,
  `Papers.arxiv_2210_05823.LpAnalytic.norm_apply_zero_le_of_apply_eq_zero`: single-zero
  multiplier $\psi_{p,\alpha}(z) = \frac{z - \alpha}{1 - \alpha^{\langle q - 1 \rangle} z} \in
  \ell^1_A$, closed-form $\ell^1_A$ norm, uniform bound $\|\psi_{p,\alpha}\|_1 \le 1 + p$,
  $p$-innerness in $\ell^p_A$, and extremal origin-modulus property among functions vanishing at
  $\alpha$.
* `Papers.arxiv_2210_05823.LpAnalytic.isWeaklySeparatedByMultipliers_iff_pos_iInf`,
  `Papers.arxiv_2210_05823.LpAnalytic.isWeaklySeparatedByMultipliers_iff_exists_le`,
  `Papers.arxiv_2210_05823.LpAnalytic.isWeaklySeparatedByMultipliers_iff_pseudoHyperbolicExpr`:
  characterization of sequences weakly separated by $\mathscr{M}_p$ via
  $\inf_{j \ne k} \rho_p(z_j, z_k) > 0$ (and equivalence with classical $\rho_2$ separation),
  together with the boundary-approaching sequence witness
  `Papers.arxiv_2210_05823.LpAnalytic.isWeaklySeparatedByMultipliers_one_sub_two_pow_inv`.

## Source correspondence

* `Cheng_Felder_Interpolation.tex`, Section 6 (`\label{weak-separation}`, lines 1116--1122, 1257,
  1350--1351): `LpAnalytic.multiplierCLM`, `LpAnalytic.norm_multiplierCLM`, `LpAnalytic.ofL1`,
  `LpAnalytic.isMultiplier_ofL1`, `LpAnalytic.multiplierNorm_ofL1_le`,
  `LpAnalytic.norm_apply_le_multiplierNorm`.
* `Cheng_Felder_Interpolation.tex`, Section 6 (lines 1139--1163, Proposition 6.2):
  `pseudoHyperbolicP_two`, `pseudoHyperbolicP_eq_of_ne_zero`,
  `exists_mem_ball_pseudoHyperbolicP_ne_comm`, `pseudoHyperbolicP_le_mul_pseudoHyperbolicExpr`,
  `pseudoHyperbolicExpr_le_mul_pseudoHyperbolicP`, `isAsymmetricQuasimetricOn_pseudoHyperbolicP`.
* `Cheng_Felder_Interpolation.tex`, Section 6 (lines 1144--1153, 1334--1350):
  `LpAnalytic.pDiskFactor`, `LpAnalytic.norm_pDiskFactor`, `LpAnalytic.norm_pDiskFactor_le`,
  `LpAnalytic.isPInner_ofL1_pDiskFactor`, `LpAnalytic.norm_apply_zero_le_of_apply_eq_zero`.
* `Cheng_Felder_Interpolation.tex`, Section 6 (`\label{p-SL}`, Lemma 6.3, lines 1249--1270):
  `LpAnalytic.norm_apply_le_multiplierNorm_mul_norm_of_apply_zero`,
  `LpAnalytic.norm_apply_le_mul_norm_of_apply_zero`.
* `Cheng_Felder_Interpolation.tex`, Section 6 (`\label{p-SPL}`, Lemma 6.4, lines 1273--1308):
  `LpAnalytic.pseudoHyperbolicP_map_le_of_multiplierNorm_le_one`,
  `LpAnalytic.exists_const_pseudoHyperbolicP_map_le`.
* `Cheng_Felder_Interpolation.tex`, Section 6 (`\label{weak-sep}`, Theorem 6.5, lines 1244--1247,
  1314--1362): `LpAnalytic.isWeaklySeparatedByMultipliers_iff_pos_iInf`,
  `LpAnalytic.isWeaklySeparatedByMultipliers_iff_exists_le`,
  `LpAnalytic.isWeaklySeparatedByMultipliers_iff_pseudoHyperbolicExpr`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_05823

open Complex Filter Metric Set
open scoped ComplexConjugate ENNReal NNReal Real Topology

/-! ### Section 6A: Multiplier Algebra $\mathscr{M}_p$, $\ell^1_A$ Multipliers, and $p$-Schwarz -/

namespace LpAnalytic

section MultiplierAlgebra

variable {p : ℝ} [Fact (1 ≤ p)]

private noncomputable def mulLinearMap {φ : LpAnalytic p} (hφ : IsMultiplier p φ) :
    LpAnalytic p →ₗ[ℂ] LpAnalytic p where
  toFun f := (isMultiplier_iff.mp hφ f).choose
  map_add' f₁ f₂ := ext_ball fun z hz ↦ by
    rw [(isMultiplier_iff.mp hφ (f₁ + f₂)).choose_spec z hz, add_apply, add_apply,
      (isMultiplier_iff.mp hφ f₁).choose_spec z hz, (isMultiplier_iff.mp hφ f₂).choose_spec z hz,
      mul_add]
  map_smul' c f := ext_ball fun z hz ↦ by
    rw [(isMultiplier_iff.mp hφ (c • f)).choose_spec z hz, smul_apply, RingHom.id_apply, smul_apply,
      (isMultiplier_iff.mp hφ f).choose_spec z hz, mul_left_comm]

/-- Continuous linear multiplication operator $M_\varphi : \ell^p_A \to \ell^p_A$ induced by a
multiplier $\varphi \in \mathscr{M}_p$ ($p \ge 1$), constructed via the closed graph theorem. -/
noncomputable def multiplierCLM {φ : LpAnalytic p} (hφ : IsMultiplier p φ) :
    LpAnalytic p →L[ℂ] LpAnalytic p :=
  ContinuousLinearMap.ofSeqClosedGraph (g := mulLinearMap hφ) fun u f g hu hMu ↦
    ext_ball fun z hz ↦ by
      have h1 : Tendsto (fun n ↦ evalCLM p z hz (mulLinearMap hφ (u n))) atTop (𝓝 (g z)) := by
        simpa only [Function.comp_def, evalCLM_apply] using
          ((evalCLM p z hz).continuous.tendsto g).comp hMu
      have h2 : Tendsto (fun n ↦ evalCLM p z hz (mulLinearMap hφ (u n))) atTop
          (𝓝 (φ z * f z)) := by
        have heq : (fun n ↦ evalCLM p z hz (mulLinearMap hφ (u n))) = fun n ↦ φ z * u n z :=
          funext fun n ↦ by
            rw [evalCLM_apply]; exact (isMultiplier_iff.mp hφ (u n)).choose_spec z hz
        rw [heq]
        have hev : Tendsto (fun n ↦ u n z) atTop (𝓝 (f z)) := by
          simpa only [Function.comp_def, evalCLM_apply] using
            ((evalCLM p z hz).continuous.tendsto f).comp hu
        exact hev.const_mul (φ z)
      exact (tendsto_nhds_unique h1 h2).trans ((isMultiplier_iff.mp hφ f).choose_spec z hz).symm

@[simp, grind =] theorem multiplierCLM_apply {φ : LpAnalytic p} (hφ : IsMultiplier p φ)
    (f : LpAnalytic p) (z : ℂ) : multiplierCLM hφ f z = φ z * f z := by
  have happ : multiplierCLM hφ f = (isMultiplier_iff.mp hφ f).choose := by
    change (ContinuousLinearMap.ofSeqClosedGraph _ : LpAnalytic p → LpAnalytic p) f = _
    rw [ContinuousLinearMap.coeFn_ofSeqClosedGraph]; rfl
  rw [happ]; by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact (isMultiplier_iff.mp hφ f).choose_spec z hz
  · rw [((isMultiplier_iff.mp hφ f).choose).eq_zero_of_notMem hz, φ.eq_zero_of_notMem hz, zero_mul]

/-- Uniqueness of the product in $\ell^p_A$ for a multiplier $\varphi \in \mathscr{M}_p$. -/
theorem eq_multiplierCLM {φ : LpAnalytic p} (hφ : IsMultiplier p φ) {f g : LpAnalytic p}
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, g z = φ z * f z) : g = multiplierCLM hφ f :=
  ext_ball fun z hz ↦ (hfg z hz).trans (multiplierCLM_apply hφ f z).symm

private lemma multiplierNormSet_bddAbove {φ : LpAnalytic p} (hφ : IsMultiplier p φ) :
    BddAbove {r : ℝ | ∃ (f g : LpAnalytic p), ‖f‖ = 1 ∧
      (∀ z ∈ ball (0 : ℂ) 1, g z = φ z * f z) ∧ r = ‖g‖} := by
  refine ⟨‖multiplierCLM hφ‖, fun r ⟨f, g, hf1, hfg, hr⟩ ↦ ?_⟩
  rw [hr, eq_multiplierCLM hφ hfg]; simpa [hf1] using (multiplierCLM hφ).le_opNorm f

private lemma norm_mem_multiplierNormSet {φ : LpAnalytic p} :
    ‖φ‖ ∈ {r : ℝ | ∃ (f g : LpAnalytic p), ‖f‖ = 1 ∧
      (∀ z ∈ ball (0 : ℂ) 1, g z = φ z * f z) ∧ r = ‖g‖} :=
  ⟨const p 1, φ, by simp, fun z hz ↦ by simp [hz], rfl⟩

/-- Nonnegativity of `multiplierNorm φ` for every $\varphi \in \ell^p_A$ ($p \ge 1$). -/
theorem multiplierNorm_nonneg (φ : LpAnalytic p) : 0 ≤ multiplierNorm φ := by
  rw [multiplierNorm_def]; exact Real.sSup_nonneg fun r ⟨_, g, _, _, hr⟩ ↦ hr ▸ norm_nonneg g

/-- Lower bound $\|\varphi\|_p \le \|\varphi\|_{\mathscr{M}_p}$ for $\varphi \in \mathscr{M}_p$. -/
theorem norm_le_multiplierNorm {φ : LpAnalytic p} (hφ : IsMultiplier p φ) :
    ‖φ‖ ≤ multiplierNorm φ := by
  rw [multiplierNorm_def]; exact le_csSup (multiplierNormSet_bddAbove hφ) norm_mem_multiplierNormSet

/-- Operator-norm identity $\|M_\varphi\|_{\mathcal{B}(\ell^p_A)} = \|\varphi\|_{\mathscr{M}_p}$. -/
@[simp] theorem norm_multiplierCLM {φ : LpAnalytic p} (hφ : IsMultiplier p φ) :
    ‖multiplierCLM hφ‖ = multiplierNorm φ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (multiplierNorm_nonneg φ) fun f ↦ ?_
    rcases eq_or_ne f 0 with rfl | hf; · simp
    have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
    let u : LpAnalytic p := ((‖f‖ : ℂ)⁻¹) • f
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hf_pos.le,
        inv_mul_cancel₀ hf_pos.ne']
    have hu_mem : ‖multiplierCLM hφ u‖ ∈ {r : ℝ | ∃ (f₀ g₀ : LpAnalytic p), ‖f₀‖ = 1 ∧
        (∀ z ∈ ball (0 : ℂ) 1, g₀ z = φ z * f₀ z) ∧ r = ‖g₀‖} :=
      ⟨u, multiplierCLM hφ u, hu_norm, fun z _ ↦ multiplierCLM_apply hφ u z, rfl⟩
    have hle : ‖multiplierCLM hφ u‖ ≤ multiplierNorm φ := by
      rw [multiplierNorm_def]; exact le_csSup (multiplierNormSet_bddAbove hφ) hu_mem
    have hsmul : ‖multiplierCLM hφ u‖ = ‖f‖⁻¹ * ‖multiplierCLM hφ f‖ := by
      dsimp [u]; rw [map_smul, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hf_pos.le]
    rwa [hsmul, inv_mul_le_iff₀ hf_pos, mul_comm] at hle
  · rw [multiplierNorm_def]; refine csSup_le ⟨‖φ‖, norm_mem_multiplierNormSet⟩ ?_
    rintro r ⟨f, g, hf1, hfg, rfl⟩
    rw [eq_multiplierCLM hφ hfg]; simpa [hf1] using (multiplierCLM hφ).le_opNorm f

/-- Multiplicative norm inequality $\|\varphi f\|_p \le \|\varphi\|_{\mathscr{M}_p} \|f\|_p$. -/
theorem norm_mul_le_multiplierNorm {φ : LpAnalytic p} (hφ : IsMultiplier p φ) {f g : LpAnalytic p}
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, g z = φ z * f z) : ‖g‖ ≤ multiplierNorm φ * ‖f‖ := by
  rw [eq_multiplierCLM hφ hfg, ← norm_multiplierCLM hφ]; exact (multiplierCLM hφ).le_opNorm f

/-- Pointwise $H^\infty(\mathbb{D})$ bound $\|\varphi(z)\| \le \|\varphi\|_{\mathscr{M}_p}$ for
every multiplier $\varphi \in \mathscr{M}_p$ ($p \ge 1$) and $z \in \mathbb{C}$. -/
theorem norm_apply_le_multiplierNorm {φ : LpAnalytic p} (hφ : IsMultiplier p φ) (z : ℂ) :
    ‖φ z‖ ≤ multiplierNorm φ := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · let T := multiplierCLM hφ
    have hiter : ∀ n : ℕ, (T^[n] (const p 1)) z = (φ z) ^ n := fun n ↦ by
      induction n with
      | zero => simp [const_apply_of_mem p 1 hz]
      | succ n ih => rw [Function.iterate_succ_apply', multiplierCLM_apply, ih, pow_succ']
    have hnorm_iter : ∀ n : ℕ, ‖T^[n] (const p 1)‖ ≤ (multiplierNorm φ) ^ n := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', pow_succ']
        exact (T.le_opNorm _).trans (by
          rw [norm_multiplierCLM]; exact mul_le_mul_of_nonneg_left ih (multiplierNorm_nonneg φ))
    have hpow_le : ∀ n : ℕ, ‖φ z‖ ^ n ≤ ‖evalCLM p z hz‖ * (multiplierNorm φ) ^ n := fun n ↦ by
      calc ‖φ z‖ ^ n = ‖evalCLM p z hz (T^[n] (const p 1))‖ := by
            rw [evalCLM_apply, hiter n, norm_pow]
        _ ≤ ‖evalCLM p z hz‖ * ‖T^[n] (const p 1)‖ := (evalCLM p z hz).le_opNorm _
        _ ≤ ‖evalCLM p z hz‖ * (multiplierNorm φ) ^ n :=
            mul_le_mul_of_nonneg_left (hnorm_iter n) (norm_nonneg _)
    by_contra! hgt
    rcases (multiplierNorm_nonneg φ).eq_or_lt with hM0 | hM_pos
    · have h1 := hpow_le 1; rw [← hM0, pow_one, pow_one, mul_zero] at h1; linarith
    · have hrat_gt : 1 < ‖φ z‖ / multiplierNorm φ := (one_lt_div hM_pos).mpr hgt
      have hrat_le : ∀ n : ℕ, (‖φ z‖ / multiplierNorm φ) ^ n ≤ ‖evalCLM p z hz‖ := fun n ↦ by
        rw [div_pow, div_le_iff₀ (pow_pos hM_pos n)]; exact hpow_le n
      obtain ⟨N, hN⟩ :=
        ((tendsto_pow_atTop_atTop_of_one_lt hrat_gt).eventually_gt_atTop ‖evalCLM p z hz‖).exists
      linarith [hrat_le N]
  · rw [φ.eq_zero_of_notMem hz, _root_.norm_zero]; exact multiplierNorm_nonneg φ

end MultiplierAlgebra

section OfL1AndSchwarz

variable (p : ℝ) [Fact (1 ≤ p)]

/-- Canonical inclusion of $\ell^1_A$ into $\ell^p_A$ ($p \ge 1$). -/
noncomputable def ofL1 (ψ : LpAnalytic 1) : LpAnalytic p := l1Mul p ψ (const p 1)

theorem ofL1_def (ψ : LpAnalytic 1) : ofL1 p ψ = l1Mul p ψ (const p 1) := by rfl

@[simp, grind =] theorem ofL1_apply (ψ : LpAnalytic 1) (z : ℂ) : ofL1 p ψ z = ψ z := by
  rw [ofL1_def, l1Mul_apply]; by_cases hz : z ∈ ball (0 : ℂ) 1
  · rw [const_apply_of_mem p 1 hz, mul_one]
  · rw [ψ.eq_zero_of_notMem hz, zero_mul]

@[simp, grind =] theorem ofL1_coeff (ψ : LpAnalytic 1) (n : ℕ) : (ofL1 p ψ).coeff n = ψ.coeff n :=
  by rw [coeff_def, coeff_def, show (⇑(ofL1 p ψ) : ℂ → ℂ) = ⇑ψ from funext (ofL1_apply p ψ)]

theorem ofL1_smul (c : ℂ) (ψ : LpAnalytic 1) : ofL1 p (c • ψ) = c • ofL1 p ψ := by ext z; simp

/-- Contractivity $\|i_p(\psi)\|_p \le \|\psi\|_1$ of $\ell^1_A \hookrightarrow \ell^p_A$. -/
theorem norm_ofL1_le (ψ : LpAnalytic 1) : ‖ofL1 p ψ‖ ≤ ‖ψ‖ := by
  simpa [ofL1_def] using norm_l1Mul_le p ψ (const p 1)

/-- Every element of $\ell^1_A$ defines a multiplier in $\mathscr{M}_p$ ($p \ge 1$). -/
theorem isMultiplier_ofL1 (ψ : LpAnalytic 1) : IsMultiplier p (ofL1 p ψ) :=
  isMultiplier_iff.mpr fun f ↦ ⟨l1Mul p ψ f, fun z _ ↦ by simp⟩

/-- Contractive embedding $\ell^1_A \hookrightarrow \mathscr{M}_p$:
$\|\psi\|_{\mathscr{M}_p} \le \|\psi\|_1$ ($p \ge 1$). -/
theorem multiplierNorm_ofL1_le (ψ : LpAnalytic 1) : multiplierNorm (ofL1 p ψ) ≤ ‖ψ‖ := by
  rw [← norm_multiplierCLM (isMultiplier_ofL1 p ψ)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ψ) fun f ↦ ?_
  rw [(eq_multiplierCLM (isMultiplier_ofL1 p ψ) (g := l1Mul p ψ f) fun z _ ↦ by simp).symm]
  exact norm_l1Mul_le p ψ f

end OfL1AndSchwarz

/-- Sharp **$p$-Schwarz bound on $\mathscr{M}_p$**: if $1 < p < \infty$ and $\varphi \in
\mathscr{M}_p$ satisfies $\varphi(0) = 0$, then $\|\varphi(z)\| \le \|\varphi\|_{\mathscr{M}_p}
\|z\|$ for every $z \in B(0, 1)$. -/
theorem norm_apply_le_multiplierNorm_mul_norm_of_apply_zero {p : ℝ} (hp : 1 < p)
    {φ : LpAnalytic p} (hφ : IsMultiplier p φ) (h0 : φ 0 = 0) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ‖φ z‖ ≤ multiplierNorm φ * ‖z‖ := by
  have hfact : Fact (1 ≤ p) := ⟨hp.le⟩
  have hmaps : MapsTo φ (ball (0 : ℂ) 1) (closedBall (φ 0) (multiplierNorm φ)) := fun w _ ↦ by
    rw [h0, mem_closedBall_zero_iff]; exact norm_apply_le_multiplierNorm hφ w
  simpa [h0, div_one] using Complex.dist_le_div_mul_dist_of_mapsTo_ball φ.differentiableOn hmaps hz

/-- **$p$-Schwarz bound on $\mathscr{M}_p$**: if $1 < p < \infty$, $\varphi \in \mathscr{M}_p$
satisfies $\|\varphi\|_{\mathscr{M}_p} \le M$ and $\varphi(0) = 0$, then $\|\varphi(z)\| \le M
\|z\|$ for every $z \in B(0, 1)$. -/
theorem norm_apply_le_mul_norm_of_apply_zero {p M : ℝ} (hp : 1 < p) {φ : LpAnalytic p}
    (hφ : IsMultiplier p φ) (hM : multiplierNorm φ ≤ M) (h0 : φ 0 = 0) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ‖φ z‖ ≤ M * ‖z‖ :=
  (norm_apply_le_multiplierNorm_mul_norm_of_apply_zero hp hφ h0 hz).trans
    (mul_le_mul_of_nonneg_right hM (norm_nonneg z))

end LpAnalytic

/-! ### Section 6B: Generalized $p$-Pseudohyperbolic Distance $\rho_p$ and Quasimetric Property -/

section PseudoHyperbolicQuasimetric

@[simp] theorem pseudoHyperbolicP_nonneg (p : ℝ) (z₁ z₂ : ℂ) :
    0 ≤ pseudoHyperbolicP p z₁ z₂ := by rw [pseudoHyperbolicP_def]; exact norm_nonneg _

@[simp] theorem pseudoHyperbolicP_self (p : ℝ) (z : ℂ) : pseudoHyperbolicP p z z = 0 := by
  rw [pseudoHyperbolicP_def]; simp

@[simp] theorem pseudoHyperbolicP_zero_right (p : ℝ) (z : ℂ) : pseudoHyperbolicP p z 0 = ‖z‖ := by
  rw [pseudoHyperbolicP_def]; simp

@[simp] theorem pseudoHyperbolicP_zero_left (p : ℝ) (z : ℂ) : pseudoHyperbolicP p 0 z = ‖z‖ := by
  rw [pseudoHyperbolicP_def]; simp

/-- At $p = 2$, `pseudoHyperbolicP 2` coincides with the classical pseudohyperbolic distance
`TauCeti.pseudoHyperbolicExpr`. -/
@[simp] theorem pseudoHyperbolicP_two (z₁ z₂ : ℂ) :
    pseudoHyperbolicP 2 z₁ z₂ = TauCeti.pseudoHyperbolicExpr z₁ z₂ := by
  rw [pseudoHyperbolicP_def, show (2 - 1 : ℝ)⁻¹ = 1 by norm_num, signedPow_one_right,
    TauCeti.pseudoHyperbolicExpr_def]

/-- Explicit conjugate-exponent representation
$\rho_p(z_1, z_2) = \left|\frac{z_1 - z_2}{1 - |z_2|^{q - 2} \overline{z_2} z_1}\right|$ for
$z_2 \ne 0$ and Hölder-conjugate exponents $p, q \in (1, \infty)$. -/
theorem pseudoHyperbolicP_eq_of_ne_zero {p q : ℝ} (hpq : p.HolderConjugate q) (z₁ : ℂ) {z₂ : ℂ}
    (hz₂ : z₂ ≠ 0) :
    pseudoHyperbolicP p z₁ z₂ =
      ‖(z₁ - z₂) / (1 - ((‖z₂‖ ^ (q - 2) : ℝ) : ℂ) * starRingEnd ℂ z₂ * z₁)‖ := by
  rw [pseudoHyperbolicP_eq_of_holderConjugate hpq,
    signedPow_eq_norm_rpow_sub_one_mul_conj hz₂ (q - 1), show q - 1 - 1 = q - 2 by ring]

private lemma signedPow_conj (α : ℂ) (s : ℝ) :
    signedPow (starRingEnd ℂ α) s = starRingEnd ℂ (signedPow α s) := by
  by_cases hα : α = 0; · simp [hα]
  have hcα : starRingEnd ℂ α ≠ 0 := star_ne_zero.mpr hα
  rw [signedPow_def, signedPow_def, ite_eq_right_iff.mpr (absurd · hcα),
    ite_eq_right_iff.mpr (absurd · hα)]; simp

private lemma norm_signedPow_sub_conj {s : ℝ} (hs : 0 < s) (α : ℂ) :
    ‖signedPow α s - starRingEnd ℂ α‖ = |‖α‖ ^ s - ‖α‖| := by
  by_cases hα : α = 0; · simp [hα, Real.zero_rpow hs.ne']
  have hpos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have hfac : signedPow α s - starRingEnd ℂ α =
      (((‖α‖ ^ s - ‖α‖ : ℝ) : ℂ)) * (starRingEnd ℂ α / (‖α‖ : ℂ)) := by
    rw [signedPow_def, ite_eq_right_iff.mpr (absurd · hα), Complex.ofReal_sub, sub_mul,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]
  rw [hfac, norm_mul, norm_div, norm_conj, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_of_nonneg hpos.le, div_self hpos.ne', mul_one]

private lemma one_sub_rpow_le_mul {u s : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hs : 1 ≤ s) :
    1 - u ^ s ≤ s * (1 - u) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  rcases hu0.eq_or_lt with rfl | hu_pos; · simp [Real.zero_rpow hs0.ne']; linarith
  rcases hu1.eq_or_lt with rfl | hu_lt; · simp
  obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ s) (s * · ^ (s - 1))
    hu_lt (Real.continuous_rpow_const hs0.le).continuousOn
    fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hu_pos.trans ht.1).ne')
  have hc_le : c ^ (s - 1) ≤ 1 :=
    Real.rpow_le_one (hu_pos.trans hc.1).le hc.2.le (sub_nonneg.mpr hs)
  rw [Real.one_rpow, eq_div_iff (sub_pos.mpr hu_lt).ne'] at hderiv
  calc 1 - u ^ s = s * c ^ (s - 1) * (1 - u) := hderiv.symm
    _ ≤ s * 1 * (1 - u) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc_le hs0.le) (sub_nonneg.mpr hu_lt.le)
    _ = s * (1 - u) := by ring

private lemma abs_rpow_sub_self_le {r s : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs : 0 < s) :
    |r ^ s - r| ≤ max 1 s * (1 - r) := by
  rcases hr0.eq_or_lt with rfl | hr_pos; · simp [Real.zero_rpow hs.ne']
  rcases le_or_gt s 1 with hs1 | hs1
  · have hrs1 : r ^ s ≤ 1 := Real.rpow_le_one hr_pos.le hr1 hs.le
    have hrrs : r ≤ r ^ s := by simpa using Real.rpow_le_rpow_of_exponent_ge hr_pos hr1 hs1
    rw [abs_of_nonneg (sub_nonneg.mpr hrrs)]
    exact (by linarith : r ^ s - r ≤ 1 * (1 - r)).trans
      (mul_le_mul_of_nonneg_right (le_max_left 1 s) (sub_nonneg.mpr hr1))
  · have hrs_le : r ^ s ≤ r := by simpa using Real.rpow_le_rpow_of_exponent_ge hr_pos hr1 hs1.le
    have hrs_nn : 0 ≤ r ^ s := Real.rpow_nonneg hr_pos.le s
    rw [abs_of_nonpos (sub_nonpos.mpr hrs_le), neg_sub]
    exact (by linarith : r - r ^ s ≤ 1 - r ^ s).trans <|
      (one_sub_rpow_le_mul hr_pos.le hr1 hs1.le).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 s) (sub_nonneg.mpr hr1))

private lemma norm_one_sub_signedPow_mul_pos {s : ℝ} (hs : 0 < s) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) :
    0 < ‖1 - signedPow z₂ s * z₁‖ := by
  have hz₁_lt : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
  have hz₂_lt : ‖z₂‖ ^ s < 1 := Real.rpow_lt_one (norm_nonneg z₂) (mem_ball_zero_iff.mp hz₂) hs
  have hprod_lt : ‖signedPow z₂ s * z₁‖ < 1 := by
    rw [norm_mul, norm_signedPow hs]
    exact (mul_le_mul_of_nonneg_left hz₁_lt.le (Real.rpow_nonneg (norm_nonneg z₂) s)).trans_lt
      (by linarith)
  have hsub := norm_sub_norm_le (1 : ℂ) (signedPow z₂ s * z₁); rw [norm_one] at hsub; linarith

private lemma norm_one_sub_signedPow_mul_le {s : ℝ} (hs : 0 < s) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) :
    ‖1 - signedPow z₂ s * z₁‖ ≤ (1 + max 1 s) * ‖1 - starRingEnd ℂ z₂ * z₁‖ := by
  have hz₁_le : ‖z₁‖ ≤ 1 := (mem_ball_zero_iff.mp hz₁).le
  have hz₂_le : ‖z₂‖ ≤ 1 := (mem_ball_zero_iff.mp hz₂).le
  have htri : ‖1 - signedPow z₂ s * z₁‖ ≤
      ‖1 - starRingEnd ℂ z₂ * z₁‖ + |‖z₂‖ ^ s - ‖z₂‖| * ‖z₁‖ := by
    rw [show 1 - signedPow z₂ s * z₁ =
      (1 - starRingEnd ℂ z₂ * z₁) - (signedPow z₂ s - starRingEnd ℂ z₂) * z₁ by ring]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_signedPow_sub_conj hs])
  have hden_ge : 1 - ‖z₂‖ ≤ ‖1 - starRingEnd ℂ z₂ * z₁‖ := by
    have hsub := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ z₂ * z₁)
    rw [norm_one, norm_mul, norm_conj] at hsub; nlinarith [norm_nonneg z₂]
  have hmul : |‖z₂‖ ^ s - ‖z₂‖| * ‖z₁‖ ≤ max 1 s * ‖1 - starRingEnd ℂ z₂ * z₁‖ := by
    calc |‖z₂‖ ^ s - ‖z₂‖| * ‖z₁‖ ≤ |‖z₂‖ ^ s - ‖z₂‖| * 1 :=
          mul_le_mul_of_nonneg_left hz₁_le (abs_nonneg _)
      _ ≤ max 1 s * (1 - ‖z₂‖) := by
          rw [mul_one]; exact abs_rpow_sub_self_le (norm_nonneg z₂) hz₂_le hs
      _ ≤ max 1 s * ‖1 - starRingEnd ℂ z₂ * z₁‖ :=
          mul_le_mul_of_nonneg_left hden_ge (by positivity)
  linarith

private lemma norm_one_sub_conj_mul_le_signedPow {s : ℝ} (hs : 0 < s) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) :
    ‖1 - starRingEnd ℂ z₂ * z₁‖ ≤ (1 + max 1 s⁻¹) * ‖1 - signedPow z₂ s * z₁‖ := by
  let w₂ : ℂ := starRingEnd ℂ (signedPow z₂ s)
  have hw₂ : w₂ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; dsimp [w₂]; rw [norm_conj, norm_signedPow hs]
    exact Real.rpow_lt_one (norm_nonneg z₂) (mem_ball_zero_iff.mp hz₂) hs
  have hinv := norm_one_sub_signedPow_mul_le (inv_pos.mpr hs) hz₁ hw₂
  have hw_sp : signedPow w₂ s⁻¹ = starRingEnd ℂ z₂ := by
    dsimp [w₂]; rw [signedPow_conj, signedPow_signedPow_of_mul_eq_one hs (inv_pos.mpr hs)
      (mul_inv_cancel₀ hs.ne')]
  rwa [hw_sp, show starRingEnd ℂ w₂ = signedPow z₂ s from conj_conj _] at hinv

/-- Nonvanishing of $1 - z_2^{\langle (p - 1)^{-1} \rangle} z_1$ on $B(0, 1) \times B(0, 1)$ for
$1 < p < \infty$. -/
theorem one_sub_signedPow_mul_ne_zero {p : ℝ} (hp : 1 < p) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) :
    1 - signedPow z₂ (p - 1)⁻¹ * z₁ ≠ 0 :=
  norm_ne_zero_iff.mp (norm_one_sub_signedPow_mul_pos (inv_pos.mpr (sub_pos.mpr hp)) hz₁ hz₂).ne'

/-- Positive-definiteness of $\rho_p$ on $B(0, 1)$ for $1 < p < \infty$. -/
theorem pseudoHyperbolicP_eq_zero_iff {p : ℝ} (hp : 1 < p) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) :
    pseudoHyperbolicP p z₁ z₂ = 0 ↔ z₁ = z₂ := by
  rw [pseudoHyperbolicP_def, norm_eq_zero, div_eq_zero_iff,
    or_iff_left (one_sub_signedPow_mul_ne_zero hp hz₁ hz₂), sub_eq_zero]

/-- Upper comparison $\rho_p(z_1, z_2) \le (1 + \max(1, p - 1)) \rho_2(z_1, z_2)$ on $B(0, 1)$ for
$1 < p < \infty$. -/
theorem pseudoHyperbolicP_le_mul_pseudoHyperbolicExpr {p : ℝ} (hp : 1 < p) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) :
    pseudoHyperbolicP p z₁ z₂ ≤ (1 + max 1 (p - 1)) * TauCeti.pseudoHyperbolicExpr z₁ z₂ := by
  have hs : 0 < (p - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr hp)
  have hden_p := norm_one_sub_signedPow_mul_pos hs hz₁ hz₂
  have hden_2 := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
    (mem_ball_zero_iff.mp hz₁).le (mem_ball_zero_iff.mp hz₂)
  have hle := norm_one_sub_conj_mul_le_signedPow hs hz₁ hz₂; rw [inv_inv] at hle
  rw [pseudoHyperbolicP_def, norm_div, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm,
    mul_div_assoc', div_le_div_iff₀ hden_p hden_2]
  exact (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans_eq (by ring)

/-- Lower comparison $\rho_2(z_1, z_2) \le (1 + \max(1, (p - 1)^{-1})) \rho_p(z_1, z_2)$ on
$B(0, 1)$ for $1 < p < \infty$. -/
theorem pseudoHyperbolicExpr_le_mul_pseudoHyperbolicP {p : ℝ} (hp : 1 < p) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) :
    TauCeti.pseudoHyperbolicExpr z₁ z₂ ≤ (1 + max 1 (p - 1)⁻¹) * pseudoHyperbolicP p z₁ z₂ := by
  have hs : 0 < (p - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr hp)
  have hden_p := norm_one_sub_signedPow_mul_pos hs hz₁ hz₂
  have hden_2 := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
    (mem_ball_zero_iff.mp hz₁).le (mem_ball_zero_iff.mp hz₂)
  have hle := norm_one_sub_signedPow_mul_le hs hz₁ hz₂
  rw [pseudoHyperbolicP_def, norm_div, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm,
    mul_div_assoc', div_le_div_iff₀ hden_2 hden_p]
  exact (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans_eq (by ring)

/-- **Asymmetric quasimetric property of $\rho_p$**: for every $1 < p < \infty$,
`pseudoHyperbolicP p` is an asymmetric quasimetric on the open unit disk $B(0, 1)$. -/
theorem isAsymmetricQuasimetricOn_pseudoHyperbolicP {p : ℝ} (hp : 1 < p) :
    IsAsymmetricQuasimetricOn (pseudoHyperbolicP p) (ball (0 : ℂ) 1) := by
  rw [isAsymmetricQuasimetricOn_iff]
  refine ⟨fun x _ y _ ↦ pseudoHyperbolicP_nonneg p x y,
    fun x hx y hy ↦ pseudoHyperbolicP_eq_zero_iff hp hx hy, ?_⟩
  let C₁ : ℝ := 1 + max 1 (p - 1); let C₂ : ℝ := 1 + max 1 (p - 1)⁻¹
  have hC₁ : 2 ≤ C₁ := by dsimp [C₁]; linarith [le_max_left 1 (p - 1)]
  have hC₂ : 2 ≤ C₂ := by dsimp [C₂]; linarith [le_max_left 1 (p - 1)⁻¹]
  refine ⟨C₁ * C₂, by nlinarith, fun x hx y hy z hz ↦ ?_⟩
  calc pseudoHyperbolicP p x z
      ≤ C₁ * TauCeti.pseudoHyperbolicExpr x z :=
        pseudoHyperbolicP_le_mul_pseudoHyperbolicExpr hp hx hz
    _ ≤ C₁ * (TauCeti.pseudoHyperbolicExpr x y + TauCeti.pseudoHyperbolicExpr y z) :=
        mul_le_mul_of_nonneg_left (TauCeti.pseudoHyperbolicExpr_triangle
          (mem_ball_zero_iff.mp hx) (mem_ball_zero_iff.mp hz) (mem_ball_zero_iff.mp hy))
          (by linarith)
    _ ≤ C₁ * (C₂ * pseudoHyperbolicP p x y + C₂ * pseudoHyperbolicP p y z) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (pseudoHyperbolicExpr_le_mul_pseudoHyperbolicP hp hx hy)
            (pseudoHyperbolicExpr_le_mul_pseudoHyperbolicP hp hy hz)) (by linarith)
    _ = C₁ * C₂ * (pseudoHyperbolicP p x y + pseudoHyperbolicP p y z) := by ring

/-- Asymmetry of $\rho_p$ on $B(0, 1)$ whenever $1 < p < \infty$ and $p \ne 2$: there exist
$z_1, z_2 \in B(0, 1)$ such that $\rho_p(z_1, z_2) \ne \rho_p(z_2, z_1)$. -/
theorem exists_mem_ball_pseudoHyperbolicP_ne_comm {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) :
    ∃ z₁ ∈ ball (0 : ℂ) 1, ∃ z₂ ∈ ball (0 : ℂ) 1,
      pseudoHyperbolicP p z₁ z₂ ≠ pseudoHyperbolicP p z₂ z₁ := by
  have hs : 0 < (p - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr hp)
  refine ⟨1 / 2, by simp; norm_num, 1 / 4, by simp; norm_num, fun heq ↦ ?_⟩
  let s : ℝ := (p - 1)⁻¹
  have hd1_lt : (1 / 4 : ℝ) ^ s * (1 / 2) < 1 := by
    have h4 : (1 / 4 : ℝ) ^ s < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs; nlinarith
  have hd2_lt : (1 / 2 : ℝ) ^ s * (1 / 4) < 1 := by
    have h2 : (1 / 2 : ℝ) ^ s < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs; nlinarith
  have hval1 : pseudoHyperbolicP p (1 / 2) (1 / 4) =
      (1 / 4 : ℝ) / (1 - (1 / 4 : ℝ) ^ s * (1 / 2)) := by
    have hsp : signedPow (1 / 4 : ℂ) s = (((1 / 4 : ℝ) ^ s : ℝ) : ℂ) := by
      simpa using signedPow_ofReal_nonneg (x := 1 / 4) (by norm_num) hs
    rw [pseudoHyperbolicP_def, norm_div, hsp,
      show (1 / 2 : ℂ) - 1 / 4 = ((1 / 4 : ℝ) : ℂ) by push_cast; ring,
      show (1 : ℂ) - (((1 / 4 : ℝ) ^ s : ℝ) : ℂ) * (1 / 2 : ℂ) =
        ((1 - (1 / 4 : ℝ) ^ s * (1 / 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg (by norm_num), Complex.norm_of_nonneg (by linarith)]
  have hval2 : pseudoHyperbolicP p (1 / 4) (1 / 2) =
      (1 / 4 : ℝ) / (1 - (1 / 2 : ℝ) ^ s * (1 / 4)) := by
    have hsp : signedPow (1 / 2 : ℂ) s = (((1 / 2 : ℝ) ^ s : ℝ) : ℂ) := by
      simpa using signedPow_ofReal_nonneg (x := 1 / 2) (by norm_num) hs
    rw [pseudoHyperbolicP_def, norm_div, hsp,
      show (1 / 4 : ℂ) - 1 / 2 = -((1 / 4 : ℝ) : ℂ) by push_cast; ring,
      show (1 : ℂ) - (((1 / 2 : ℝ) ^ s : ℝ) : ℂ) * (1 / 4 : ℂ) =
        ((1 - (1 / 2 : ℝ) ^ s * (1 / 4) : ℝ) : ℂ) by push_cast; ring,
      norm_neg, Complex.norm_of_nonneg (by norm_num), Complex.norm_of_nonneg (by linarith)]
  rw [hval1, hval2, div_eq_div_iff (by linarith) (by linarith)] at heq
  have hpow_eq : (1 / 2 : ℝ) ^ (2 * s + 1) = (1 / 2 : ℝ) ^ (s + 2) := by
    have hlhs : (1 / 4 : ℝ) ^ s * (1 / 2) = (1 / 2 : ℝ) ^ (2 * s + 1) := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one]
    have hrhs : (1 / 2 : ℝ) ^ s * (1 / 4) = (1 / 2 : ℝ) ^ (s + 2) := by
      rw [Real.rpow_add (by norm_num), show (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 by norm_num]
    linarith
  have hexp := (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).mp hpow_eq
  exact hp2 (by linarith [inv_eq_one.mp (by dsimp [s] at hexp; linarith : (p - 1)⁻¹ = 1)])

end PseudoHyperbolicQuasimetric

/-! ### Section 6C: $p$-Schwarz--Pick Lemma on $\mathscr{M}_p$ -/

namespace LpAnalytic

section SchwarzPick

/-- Boundary dichotomy for contractive multipliers: if $f \in \mathscr{M}_p$ ($p \ge 1$) satisfies
$\|f\|_{\mathscr{M}_p} \le 1$, then either $f$ maps $B(0, 1)$ strictly into $B(0, 1)$ or $f$ is a
unimodular constant on $B(0, 1)$. -/
theorem mapsTo_ball_or_eqOn_const_of_multiplierNorm_le_one {p : ℝ} [Fact (1 ≤ p)]
    {f : LpAnalytic p} (hf : IsMultiplier p f) (hnorm : multiplierNorm f ≤ 1) :
    MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∨
      ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn f (Function.const ℂ c) (ball (0 : ℂ) 1) := by
  have hle : ∀ ζ ∈ ball (0 : ℂ) 1, ‖f ζ‖ ≤ 1 := fun ζ _ ↦
    (norm_apply_le_multiplierNorm hf ζ).trans hnorm
  by_cases hex : ∃ ζ₀ ∈ ball (0 : ℂ) 1, ‖f ζ₀‖ = 1
  · obtain ⟨ζ₀, hζ₀, hnorm₀⟩ := hex
    have hmax : IsMaxOn (norm ∘ f) (ball (0 : ℂ) 1) ζ₀ := fun ζ hζ ↦ by
      change ‖f ζ‖ ≤ ‖f ζ₀‖; rw [hnorm₀]; exact hle ζ hζ
    exact Or.inr ⟨f ζ₀, hnorm₀, Complex.eq_const_of_exists_max f.differentiableOn hζ₀ hmax⟩
  · push Not at hex
    exact Or.inl fun ζ hζ ↦ mem_ball_zero_iff.mpr (lt_of_le_of_ne (hle ζ hζ) (hex ζ hζ))

/-- **Uniform $p$-Schwarz--Pick inequality**: for $1 < p < \infty$, every $f \in \mathscr{M}_p$
with $\|f\|_{\mathscr{M}_p} \le 1$, and all $z, w \in B(0, 1)$,
$\rho_p(f(z), f(w)) \le (1 + \max(1, p - 1)) (1 + \max(1, (p - 1)^{-1})) \rho_p(z, w)$. -/
theorem pseudoHyperbolicP_map_le_of_multiplierNorm_le_one {p : ℝ} (hp : 1 < p) {f : LpAnalytic p}
    (hf : IsMultiplier p f) (hnorm : multiplierNorm f ≤ 1) {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) :
    pseudoHyperbolicP p (f z) (f w) ≤
      (1 + max 1 (p - 1)) * (1 + max 1 (p - 1)⁻¹) * pseudoHyperbolicP p z w := by
  have hfact : Fact (1 ≤ p) := ⟨hp.le⟩
  rcases mapsTo_ball_or_eqOn_const_of_multiplierNorm_le_one hf hnorm with hmaps | ⟨c, -, hconst⟩
  · calc pseudoHyperbolicP p (f z) (f w)
        ≤ (1 + max 1 (p - 1)) * TauCeti.pseudoHyperbolicExpr (f z) (f w) :=
          pseudoHyperbolicP_le_mul_pseudoHyperbolicExpr hp (hmaps hz) (hmaps hw)
      _ ≤ (1 + max 1 (p - 1)) * TauCeti.pseudoHyperbolicExpr z w :=
          mul_le_mul_of_nonneg_left
            (TauCeti.pseudoHyperbolicExpr_map_le f.differentiableOn hmaps hz hw) (by positivity)
      _ ≤ (1 + max 1 (p - 1)) * ((1 + max 1 (p - 1)⁻¹) * pseudoHyperbolicP p z w) :=
          mul_le_mul_of_nonneg_left (pseudoHyperbolicExpr_le_mul_pseudoHyperbolicP hp hz hw)
            (by positivity)
      _ = (1 + max 1 (p - 1)) * (1 + max 1 (p - 1)⁻¹) * pseudoHyperbolicP p z w := by ring
  · rw [hconst hz, hconst hw, Function.const_apply, Function.const_apply, pseudoHyperbolicP_self]
    exact mul_nonneg (by positivity) (pseudoHyperbolicP_nonneg p z w)

/-- **$p$-Schwarz--Pick bound**: for $1 < p < \infty$, $f \in \mathscr{M}_p$ with
$\|f\|_{\mathscr{M}_p} \le 1$, and $w \in B(0, 1)$, there exists $M \ge 0$ such that
$\rho_p(f(z), f(w)) \le M \rho_p(z, w)$ for all $z \in B(0, 1)$. -/
theorem exists_const_pseudoHyperbolicP_map_le {p : ℝ} (hp : 1 < p) {f : LpAnalytic p}
    (hf : IsMultiplier p f) (hnorm : multiplierNorm f ≤ 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ ball (0 : ℂ) 1,
      pseudoHyperbolicP p (f z) (f w) ≤ M * pseudoHyperbolicP p z w :=
  ⟨(1 + max 1 (p - 1)) * (1 + max 1 (p - 1)⁻¹), by positivity,
    fun _ hz ↦ pseudoHyperbolicP_map_le_of_multiplierNorm_le_one hp hf hnorm hz hw⟩

end SchwarzPick

/-! ### Section 6D: Single-Zero Multiplier $\psi_{p,\alpha}$ and Weak Separation Characterization -/

section WeakSeparation

/-- For $1 < p < \infty$ and $\alpha \in B(0, 1)$, $\alpha^{\langle (p - 1)^{-1} \rangle} \in
B(0, 1)$. -/
theorem signedPow_mem_ball {p : ℝ} (hp : 1 < p) {α : ℂ} (hα : α ∈ ball (0 : ℂ) 1) :
    signedPow α (p - 1)⁻¹ ∈ ball (0 : ℂ) 1 := by
  have hs : 0 < (p - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr hp)
  rw [mem_ball_zero_iff, norm_signedPow hs]
  exact Real.rpow_lt_one (norm_nonneg α) (mem_ball_zero_iff.mp hα) hs

/-- Single-zero multiplier $\psi_{p,\alpha}(z) := \frac{z - \alpha}{1 - \alpha^{\langle (p - 1)^{-1}
\rangle} z} \in \ell^1_A$ for $1 < p < \infty$ and $\alpha \in B(0, 1)$. -/
noncomputable def pDiskFactor (p : ℝ) (hp : 1 < p) (α : ℂ) (hα : α ∈ ball (0 : ℂ) 1) :
    LpAnalytic 1 :=
  shiftPow 1 (evalKernel 1 (signedPow α (p - 1)⁻¹) (signedPow_mem_ball hp hα)) -
    α • evalKernel 1 (signedPow α (p - 1)⁻¹) (signedPow_mem_ball hp hα)

theorem pDiskFactor_def (p : ℝ) (hp : 1 < p) (α : ℂ) (hα : α ∈ ball (0 : ℂ) 1) :
    pDiskFactor p hp α hα =
      shiftPow 1 (evalKernel 1 (signedPow α (p - 1)⁻¹) (signedPow_mem_ball hp hα)) -
        α • evalKernel 1 (signedPow α (p - 1)⁻¹) (signedPow_mem_ball hp hα) := by rfl

@[simp, grind =] theorem pDiskFactor_apply_of_mem {p : ℝ} (hp : 1 < p) (α : ℂ)
    (hα : α ∈ ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    pDiskFactor p hp α hα z = (z - α) / (1 - signedPow α (p - 1)⁻¹ * z) := by
  rw [pDiskFactor_def, sub_apply, shiftPow_apply, smul_apply,
    evalKernel_apply 1 _ (signedPow_mem_ball hp hα) hz, div_eq_mul_inv]; ring

/-- The factor $\psi_{p,\alpha}$ vanishes at $\alpha$. -/
theorem pDiskFactor_apply_self {p : ℝ} (hp : 1 < p) (α : ℂ) (hα : α ∈ ball (0 : ℂ) 1) :
    pDiskFactor p hp α hα α = 0 := by
  rw [pDiskFactor_apply_of_mem hp α hα hα, sub_self, zero_div]

/-- Pointwise modulus identity $\|\psi_{p,\alpha}(z)\| = \rho_p(z, \alpha)$ on $B(0, 1)$. -/
theorem norm_pDiskFactor_apply_of_mem {p : ℝ} (hp : 1 < p) (α : ℂ) (hα : α ∈ ball (0 : ℂ) 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖pDiskFactor p hp α hα z‖ = pseudoHyperbolicP p z α := by
  rw [pDiskFactor_apply_of_mem hp α hα hz, pseudoHyperbolicP_def]

/-- Zeroth Maclaurin coefficient $a_0(\psi_{p,\alpha}) = -\alpha$. -/
@[grind =] theorem pDiskFactor_coeff_zero {p : ℝ} (hp : 1 < p) (α : ℂ)
    (hα : α ∈ ball (0 : ℂ) 1) : (pDiskFactor p hp α hα).coeff 0 = -α := by simp [pDiskFactor_def]

@[simp, grind =] theorem pDiskFactor_coeff_succ {p : ℝ} (hp : 1 < p) (α : ℂ)
    (hα : α ∈ ball (0 : ℂ) 1) (n : ℕ) :
    (pDiskFactor p hp α hα).coeff (n + 1) =
      (((1 - ‖α‖ ^ ((p - 1)⁻¹ + 1) : ℝ) : ℂ)) * (signedPow α (p - 1)⁻¹) ^ n := by
  have hs : 0 < (p - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr hp)
  rw [pDiskFactor_def, coeff_sub, shiftPow_coeff, coeff_smul, evalKernel_coeff, evalKernel_coeff]
  simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel, pow_succ']
  calc (signedPow α (p - 1)⁻¹) ^ n - α * (signedPow α (p - 1)⁻¹ * (signedPow α (p - 1)⁻¹) ^ n)
      = (1 - α * signedPow α (p - 1)⁻¹) * (signedPow α (p - 1)⁻¹) ^ n := by ring
    _ = (((1 - ‖α‖ ^ ((p - 1)⁻¹ + 1) : ℝ) : ℂ)) * (signedPow α (p - 1)⁻¹) ^ n := by
        rw [mul_signedPow_self hs, Complex.ofReal_sub, Complex.ofReal_one]

/-- Exact $\ell^1_A$-norm formula
$\|\psi_{p,\alpha}\|_1 = \|\alpha\| + \frac{1 - \|\alpha\|^{(p - 1)^{-1} + 1}}{1 -
\|\alpha\|^{(p - 1)^{-1}}}$ for $1 < p < \infty$ and $\alpha \in B(0, 1)$. -/
theorem norm_pDiskFactor {p : ℝ} (hp : 1 < p) (α : ℂ) (hα : α ∈ ball (0 : ℂ) 1) :
    ‖pDiskFactor p hp α hα‖ =
      ‖α‖ + (1 - ‖α‖ ^ ((p - 1)⁻¹ + 1)) / (1 - ‖α‖ ^ (p - 1)⁻¹) := by
  let ψ := pDiskFactor p hp α hα
  have hs : 0 < (p - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr hp)
  have hu_lt : ‖α‖ ^ (p - 1)⁻¹ < 1 := Real.rpow_lt_one (norm_nonneg α) (mem_ball_zero_iff.mp hα) hs
  have hq_lt : ‖α‖ ^ ((p - 1)⁻¹ + 1) < 1 :=
    Real.rpow_lt_one (norm_nonneg α) (mem_ball_zero_iff.mp hα) (by positivity)
  have hsum : Summable (fun n : ℕ ↦ ‖ψ.coeff n‖) := by simpa using ψ.summable_norm_coeff_rpow
  have hnorm : ‖ψ‖ = ∑' n : ℕ, ‖ψ.coeff n‖ := by simpa using ψ.norm_rpow_eq_tsum
  rw [hnorm, hsum.tsum_eq_zero_add, pDiskFactor_coeff_zero, norm_neg]; congr 1
  have hterm : ∀ n : ℕ, ‖ψ.coeff (n + 1)‖ =
      (1 - ‖α‖ ^ ((p - 1)⁻¹ + 1)) * (‖α‖ ^ (p - 1)⁻¹) ^ n := fun n ↦ by
    rw [pDiskFactor_coeff_succ, norm_mul, norm_pow, norm_signedPow hs,
      Complex.norm_of_nonneg (sub_pos.mpr hq_lt).le]
  rw [tsum_congr hterm, tsum_mul_left,
    tsum_geometric_of_lt_one (Real.rpow_nonneg (norm_nonneg α) _) hu_lt, div_eq_mul_inv]

/-- Exact $\ell^1_A$-norm formula $\|\psi_{p,\alpha}\|_1 = \|\alpha\| +
\frac{1 - \|\alpha\|^q}{1 - \|\alpha\|^{q - 1}}$ in terms of the Hölder-conjugate exponent $q$. -/
theorem norm_pDiskFactor_of_holderConjugate {p q : ℝ} (hpq : p.HolderConjugate q) (α : ℂ)
    (hα : α ∈ ball (0 : ℂ) 1) :
    ‖pDiskFactor p hpq.lt α hα‖ = ‖α‖ + (1 - ‖α‖ ^ q) / (1 - ‖α‖ ^ (q - 1)) := by
  have hsub : (p - 1)⁻¹ = q - 1 :=
    (eq_inv_of_mul_eq_one_left (by linear_combination hpq.sub_one_mul_conj)).symm
  rw [norm_pDiskFactor, hsub, sub_add_cancel]

/-- Lower bound $1 \le \|\psi_{p,\alpha}\|_1$ for all $1 < p < \infty$ and $\alpha \in B(0, 1)$. -/
theorem one_le_norm_pDiskFactor {p : ℝ} (hp : 1 < p) (α : ℂ) (hα : α ∈ ball (0 : ℂ) 1) :
    1 ≤ ‖pDiskFactor p hp α hα‖ := by
  have hs : 0 < (p - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr hp)
  have hu_lt : ‖α‖ ^ (p - 1)⁻¹ < 1 := Real.rpow_lt_one (norm_nonneg α) (mem_ball_zero_iff.mp hα) hs
  have hle : ‖α‖ ^ ((p - 1)⁻¹ + 1) ≤ ‖α‖ ^ (p - 1)⁻¹ := by
    rcases (norm_nonneg α).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by positivity), Real.zero_rpow hs.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge hpos (mem_ball_zero_iff.mp hα).le (by linarith)
  have hdiv : 1 ≤ (1 - ‖α‖ ^ ((p - 1)⁻¹ + 1)) / (1 - ‖α‖ ^ (p - 1)⁻¹) :=
    (one_le_div (sub_pos.mpr hu_lt)).mpr (by linarith)
  rw [norm_pDiskFactor]; linarith [norm_nonneg α]

/-- Uniform $\ell^1_A$-norm bound $\|\psi_{p,\alpha}\|_1 \le 1 + p$ for every $1 < p < \infty$ and
$\alpha \in B(0, 1)$. -/
theorem norm_pDiskFactor_le {p : ℝ} (hp : 1 < p) (α : ℂ) (hα : α ∈ ball (0 : ℂ) 1) :
    ‖pDiskFactor p hp α hα‖ ≤ 1 + p := by
  have hs : 0 < (p - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr hp)
  let u : ℝ := ‖α‖ ^ (p - 1)⁻¹
  have hu_nn : 0 ≤ u := Real.rpow_nonneg (norm_nonneg α) _
  have hu_lt : u < 1 := Real.rpow_lt_one (norm_nonneg α) (mem_ball_zero_iff.mp hα) hs
  have hup_eq : ‖α‖ ^ ((p - 1)⁻¹ + 1) = u ^ p := by
    dsimp [u]; rw [← Real.rpow_mul (norm_nonneg α)]; congr 1
    have hne : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'; field_simp; ring
  have hdiv : (1 - u ^ p) / (1 - u) ≤ p :=
    (div_le_iff₀ (sub_pos.mpr hu_lt)).mpr (one_sub_rpow_le_mul hu_nn hu_lt.le hp.le)
  rw [norm_pDiskFactor, hup_eq]
  change ‖α‖ + (1 - u ^ p) / (1 - u) ≤ 1 + p; linarith [(mem_ball_zero_iff.mp hα).le]

private lemma pDiskFactor_holderConjugate_aux {p q : ℝ} [Fact (1 ≤ p)] (hpq : p.HolderConjugate q)
    (α : ℂ) (hα : α ∈ ball (0 : ℂ) 1) :
    ‖α‖ ^ q < 1 ∧ 0 < 1 - ‖α‖ ^ q ∧
      ∀ n : ℕ, (ofL1 p (pDiskFactor p hpq.lt α hα)).coeff (n + 1) =
        (((1 - ‖α‖ ^ q : ℝ) : ℂ)) * (signedPow α (q - 1)) ^ n := by
  have hsub : (p - 1)⁻¹ = q - 1 :=
    (eq_inv_of_mul_eq_one_left (by linear_combination hpq.sub_one_mul_conj)).symm
  have hrq_lt : ‖α‖ ^ q < 1 :=
    Real.rpow_lt_one (norm_nonneg α) (mem_ball_zero_iff.mp hα) hpq.symm.pos
  exact ⟨hrq_lt, sub_pos.mpr hrq_lt, fun n ↦ by
    simp only [ofL1_coeff, pDiskFactor_coeff_succ, hsub, sub_add_cancel]⟩

/-- Exact $\ell^p_A$-norm identity $\|i_p(\psi_{p,\alpha})\|_p^p = \|\alpha\|^p +
(1 - \|\alpha\|^q)^{p - 1}$ for Hölder-conjugate exponents $p, q \in (1, \infty)$ and
$\alpha \in B(0, 1)$. -/
theorem norm_ofL1_pDiskFactor_rpow {p q : ℝ} [Fact (1 ≤ p)] (hpq : p.HolderConjugate q) (α : ℂ)
    (hα : α ∈ ball (0 : ℂ) 1) :
    ‖ofL1 p (pDiskFactor p hpq.lt α hα)‖ ^ p = ‖α‖ ^ p + (1 - ‖α‖ ^ q) ^ (p - 1) := by
  let ψ := ofL1 p (pDiskFactor p hpq.lt α hα)
  obtain ⟨hrq_lt, hrq_pos, hψ_succ⟩ := pDiskFactor_holderConjugate_aux hpq α hα
  rw [ψ.norm_rpow_eq_tsum, ψ.summable_norm_coeff_rpow.tsum_eq_zero_add]
  have h0 : ‖ψ.coeff 0‖ ^ p = ‖α‖ ^ p := by simp [ψ]
  rw [h0]; congr 1
  have hterm : ∀ n : ℕ, ‖ψ.coeff (n + 1)‖ ^ p = (1 - ‖α‖ ^ q) ^ p * (‖α‖ ^ q) ^ n := fun n ↦ by
    rw [hψ_succ n, norm_mul, Complex.norm_of_nonneg hrq_pos.le, norm_pow,
      norm_signedPow (sub_pos.mpr hpq.symm.lt),
      Real.mul_rpow hrq_pos.le (pow_nonneg (Real.rpow_nonneg (norm_nonneg α) _) n),
      ← Real.rpow_natCast _ n, ← Real.rpow_mul (Real.rpow_nonneg (norm_nonneg α) _),
      ← Real.rpow_mul (norm_nonneg α),
      show (q - 1) * (↑n * p) = q * ↑n by linear_combination (n : ℝ) * hpq.symm.sub_one_mul_conj,
      Real.rpow_mul (norm_nonneg α), Real.rpow_natCast]
  have hp_pow : (1 - ‖α‖ ^ q) ^ p = (1 - ‖α‖ ^ q) ^ (p - 1) * (1 - ‖α‖ ^ q) := by
    rw [← Real.rpow_add_one hrq_pos.ne', sub_add_cancel]
  rw [tsum_congr hterm, tsum_mul_left,
    tsum_geometric_of_lt_one (Real.rpow_nonneg (norm_nonneg α) q) hrq_lt, hp_pow, mul_assoc,
    mul_inv_cancel₀ hrq_pos.ne', mul_one]

/-- **$p$-innerness of $\psi_{p,\alpha}$**: for every $1 < p < \infty$ and $\alpha \in B(0, 1)$,
the function $z \mapsto \frac{z - \alpha}{1 - \alpha^{\langle q - 1 \rangle} z}$ in $\ell^p_A$ is
$p$-inner. -/
theorem isPInner_ofL1_pDiskFactor {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) (α : ℂ)
    (hα : α ∈ ball (0 : ℂ) 1) : IsPInner (ofL1 p (pDiskFactor p hp α hα)) := by
  let q : ℝ := p.conjExponent; have hpq : p.HolderConjugate q := .conjExponent hp
  let f : LpAnalytic p := ofL1 p (pDiskFactor p hp α hα)
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨hrq_lt, hrq_pos, hf_succ⟩ := pDiskFactor_holderConjugate_aux hpq α hα
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have hc1 := congrArg (fun g : LpAnalytic p ↦ g.coeff 1) h0
    rw [hf_succ 0, pow_zero, mul_one, coeff_zero_fn] at hc1
    exact (Complex.ofReal_ne_zero.mpr hrq_pos.ne') hc1
  rw [isPInner_iff]; refine ⟨hf_ne, fun k hk ↦ ?_⟩
  rw [isBirkhoffOrthogonal_iff_tsum_eq_zero hp]
  have hsum : Summable (fun m : ℕ ↦ birkhoffTerm p (f.coeff m) ((shiftPow k f).coeff m)) := by
    simpa [toLp_apply] using summable_birkhoffTerm hp f.toLp (shiftPow k f).toLp
  rw [← hsum.sum_add_tsum_nat_add (k + 1), Finset.sum_range_succ]
  have hlt_zero : ∑ m ∈ Finset.range k, birkhoffTerm p (f.coeff m) ((shiftPow k f).coeff m) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by simp [Nat.not_le.mpr (Finset.mem_range.mp hm)]
  have hsp_coeff : ∀ n : ℕ, signedPow (f.coeff (n + 1)) (p - 1) =
      (((1 - ‖α‖ ^ q) ^ (p - 1) : ℝ) : ℂ) * α ^ n := fun n ↦ by
    rw [hf_succ, signedPow_mul hp1, signedPow_ofReal_nonneg hrq_pos.le hp1,
      ← signedPow_pow hp1, signedPow_signedPow hpq.symm]
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have hmk : birkhoffTerm p (f.coeff k) ((shiftPow k f).coeff k) =
      -((((1 - ‖α‖ ^ q) ^ (p - 1) : ℝ) : ℂ) * α ^ k) := by
    have hf0 : f.coeff 0 = -α := by simp [f]
    rw [shiftPow_coeff, ite_eq_left_iff.mpr (absurd · (not_not.mpr le_rfl)), Nat.sub_self, hf0,
      birkhoffTerm_eq_signedPow_mul hp]
    conv_lhs => rw [hk_eq, hsp_coeff (k - 1)]
    rw [mul_neg, mul_assoc, ← pow_succ, ← hk_eq]
  have htail_term : ∀ n : ℕ, birkhoffTerm p (f.coeff (n + (k + 1)))
      ((shiftPow k f).coeff (n + (k + 1))) =
      ((((1 - ‖α‖ ^ q) ^ p : ℝ) : ℂ) * α ^ k) * (((‖α‖ ^ q : ℝ) : ℂ)) ^ n := fun n ↦ by
    rw [shiftPow_coeff, ite_eq_left_iff.mpr (absurd · (not_not.mpr (by omega))),
      show n + (k + 1) - k = n + 1 by omega, show n + (k + 1) = (n + k) + 1 by omega,
      birkhoffTerm_eq_signedPow_mul hp, hsp_coeff (n + k), hf_succ n]
    have hpow : α ^ (n + k) * (signedPow α (q - 1)) ^ n = α ^ k * (((‖α‖ ^ q : ℝ) : ℂ)) ^ n := by
      rw [pow_add, mul_comm (α ^ n) (α ^ k), mul_assoc, ← mul_pow,
        mul_signedPow_self (sub_pos.mpr hpq.symm.lt), sub_add_cancel]
    have hrpow : (((1 - ‖α‖ ^ q) ^ (p - 1) : ℝ) : ℂ) * (((1 - ‖α‖ ^ q : ℝ) : ℂ)) =
        (((1 - ‖α‖ ^ q) ^ p : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add_one hrq_pos.ne', sub_add_cancel]
    linear_combination α ^ (n + k) * (signedPow α (q - 1)) ^ n * hrpow +
      (((1 - ‖α‖ ^ q) ^ p : ℝ) : ℂ) * hpow
  have hgeom_lt : ‖((‖α‖ ^ q : ℝ) : ℂ)‖ < 1 := by
    rwa [Complex.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg α) q)]
  rw [hlt_zero, zero_add, hmk, tsum_congr htail_term, tsum_mul_left,
    tsum_geometric_of_norm_lt_one hgeom_lt, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_inv]
  have hp_pow : (1 - ‖α‖ ^ q) ^ p = (1 - ‖α‖ ^ q) ^ (p - 1) * (1 - ‖α‖ ^ q) := by
    rw [← Real.rpow_add_one hrq_pos.ne', sub_add_cancel]
  have hcancel : (((1 - ‖α‖ ^ q) ^ p : ℝ) : ℂ) * (((1 - ‖α‖ ^ q)⁻¹ : ℝ) : ℂ) =
      (((1 - ‖α‖ ^ q) ^ (p - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hp_pow, mul_assoc, mul_inv_cancel₀ hrq_pos.ne', mul_one]
  linear_combination α ^ k * hcancel

/-- **Origin-modulus extremality of $\psi_{p,\alpha}$**: for $1 < p < \infty$, $\alpha \in B(0, 1)$,
and every $f \in \ell^p_A$ with $\|f\|_p \le 1$ and $f(\alpha) = 0$, one has
$\|f(0)\| \le \|\alpha\| / \|i_p(\psi_{p,\alpha})\|_p =
\|(\|i_p(\psi_{p,\alpha})\|_p^{-1} \bullet i_p(\psi_{p,\alpha}))(0)\|$. -/
theorem norm_apply_zero_le_of_apply_eq_zero {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) (α : ℂ)
    (hα : α ∈ ball (0 : ℂ) 1) {f : LpAnalytic p} (hf_norm : ‖f‖ ≤ 1) (hfα : f α = 0) :
    ‖f 0‖ ≤ ‖((‖ofL1 p (pDiskFactor p hp α hα)‖ : ℂ)⁻¹ •
      ofL1 p (pDiskFactor p hp α hα)) 0‖ := by
  let q : ℝ := p.conjExponent; have hpq : p.HolderConjugate q := .conjExponent hp
  have hfact_q : Fact (1 ≤ q) := ⟨hpq.symm.lt.le⟩
  let ψ : LpAnalytic p := ofL1 p (pDiskFactor p hp α hα)
  have hψ_pos : 0 < ‖ψ‖ :=
    norm_pos_iff.mpr (isPInner_iff.mp (isPInner_ofL1_pDiskFactor hp α hα)).1
  have hrhs : ‖((‖ψ‖ : ℂ)⁻¹ • ψ) 0‖ = ‖α‖ / ‖ψ‖ := by
    rw [smul_apply, ofL1_apply, pDiskFactor_apply_of_mem hp α hα (mem_ball_self zero_lt_one),
      mul_zero, sub_zero, div_one, zero_sub, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hψ_pos.le, norm_neg, inv_mul_eq_div]
  rw [hrhs]; by_cases hα0 : α = 0; · subst hα0; simp [hfα]
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨_, hrq_pos, hψ_succ⟩ := pDiskFactor_holderConjugate_aux hpq α hα
  have htail_ev : (∑' n : ℕ, f.coeff (n + 1) * α ^ (n + 1)) = -f 0 := by
    have hev := pairing_evalKernel q f α hα
    rw [hfα, pairing_def, (summable_coeff_mul hpq f (evalKernel q α hα)).tsum_eq_zero_add,
      evalKernel_coeff, pow_zero, mul_one, coeff_zero] at hev
    simp_rw [evalKernel_coeff] at hev; linear_combination hev
  have hpair_eq : α * pairing f (ψ.dualSignedPow hpq) = -(((‖ψ‖ ^ p : ℝ) : ℂ)) * f 0 := by
    have ht0 : α * (f.coeff 0 * (ψ.dualSignedPow hpq).coeff 0) = -(((‖α‖ ^ p : ℝ) : ℂ)) * f 0 := by
      have hneg : signedPow (-α) (p - 1) = -signedPow α (p - 1) := by
        rw [neg_eq_neg_one_mul, signedPow_mul hp1,
          show signedPow (-1 : ℂ) (p - 1) = -1 by rw [signedPow_def]; simp, neg_one_mul]
      rw [coeff_zero, dualSignedPow_coeff, show ψ.coeff 0 = -α by simp [ψ], hneg,
        show α * (f 0 * -signedPow α (p - 1)) = -(α * signedPow α (p - 1)) * f 0 by ring,
        mul_signedPow_self hp1, sub_add_cancel]
    have hts : ∀ n : ℕ, α * (f.coeff (n + 1) * (ψ.dualSignedPow hpq).coeff (n + 1)) =
        (((1 - ‖α‖ ^ q) ^ (p - 1) : ℝ) : ℂ) * (f.coeff (n + 1) * α ^ (n + 1)) := fun n ↦ by
      rw [dualSignedPow_coeff, hψ_succ n, signedPow_mul hp1,
        signedPow_ofReal_nonneg hrq_pos.le hp1, ← signedPow_pow hp1, signedPow_signedPow hpq.symm,
        pow_succ]; ring
    rw [pairing_def, (summable_coeff_mul hpq f (ψ.dualSignedPow hpq)).tsum_eq_zero_add, mul_add,
      ht0, ← tsum_mul_left, tsum_congr hts, tsum_mul_left, htail_ev,
      norm_ofL1_pDiskFactor_rpow hpq α hα, Complex.ofReal_add]; ring
  have hnorm_id : ‖ψ‖ ^ p * ‖f 0‖ ≤ ‖α‖ * ‖ψ‖ ^ (p - 1) := by
    have h1 : ‖α * pairing f (ψ.dualSignedPow hpq)‖ = ‖ψ‖ ^ p * ‖f 0‖ := by
      rw [hpair_eq, norm_mul, norm_neg, Complex.norm_of_nonneg (Real.rpow_nonneg hψ_pos.le p)]
    rw [← h1, norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg α)
    exact (norm_pairing_le hpq f (ψ.dualSignedPow hpq)).trans <| by
      rw [norm_dualSignedPow]
      exact (mul_le_mul_of_nonneg_right hf_norm (Real.rpow_nonneg hψ_pos.le _)).trans_eq (one_mul _)
  rw [le_div_iff₀ hψ_pos]
  have hsplit_p : ‖ψ‖ ^ p = ‖ψ‖ ^ (p - 1) * ‖ψ‖ := by
    rw [← Real.rpow_add_one hψ_pos.ne', sub_add_cancel]
  rw [hsplit_p] at hnorm_id
  have hle : ‖ψ‖ ^ (p - 1) * (‖f 0‖ * ‖ψ‖) ≤ ‖ψ‖ ^ (p - 1) * ‖α‖ := by linarith
  exact le_of_mul_le_mul_left hle (Real.rpow_pos_of_pos hψ_pos (p - 1))

/-- Explicit lower-bound characterization of weak separation by $\mathscr{M}_p$: for $1 < p <
\infty$ and a sequence $z : \mathbb{N} \to B(0, 1)$, $z$ is weakly separated by $\mathscr{M}_p$ if
and only if there exists $\delta > 0$ such that $\rho_p(z_j, z_k) \ge \delta$ whenever $j \ne k$. -/
theorem isWeaklySeparatedByMultipliers_iff_exists_le {p : ℝ} (hp : 1 < p) {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) :
    IsWeaklySeparatedByMultipliers p z ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ j k : ℕ, j ≠ k → δ ≤ pseudoHyperbolicP p (z j) (z k) := by
  have hfact : Fact (1 ≤ p) := ⟨hp.le⟩
  rw [isWeaklySeparatedByMultipliers_iff]; constructor
  · rintro ⟨_, ε, hε, hsep⟩
    let M : ℝ := (1 + max 1 (p - 1)) * (1 + max 1 (p - 1)⁻¹); have hM_pos : 0 < M := by positivity
    refine ⟨ε / M, div_pos hε hM_pos, fun i j hij ↦ ?_⟩
    obtain ⟨ψ, hψ_mult, hψ_norm, hψ_i, hψ_j⟩ := hsep i j hij
    have hspl := pseudoHyperbolicP_map_le_of_multiplierNorm_le_one hp hψ_mult hψ_norm (hz i) (hz j)
    rw [hψ_i, hψ_j, pseudoHyperbolicP_zero_right, Complex.norm_of_nonneg hε.le] at hspl
    exact (div_le_iff₀' hM_pos).mpr hspl
  · rintro ⟨δ, hδ, hbound⟩; refine ⟨hz, ?_⟩
    let ψ : ℕ → LpAnalytic 1 := fun k ↦ pDiskFactor p hp (z k) (hz k)
    have hψ_ge : ∀ k : ℕ, 1 ≤ ‖ψ k‖ := fun k ↦ one_le_norm_pDiskFactor hp (z k) (hz k)
    have hS_bdd : BddAbove (range fun k : ℕ ↦ ‖ψ k‖) :=
      ⟨1 + p, by rintro _ ⟨k, rfl⟩; exact norm_pDiskFactor_le hp (z k) (hz k)⟩
    let S : ℝ := ⨆ k : ℕ, ‖ψ k‖
    have hS_pos : 0 < S := zero_lt_one.trans_le ((hψ_ge 0).trans (le_ciSup hS_bdd 0))
    let ε : ℝ := δ / S; have hε_pos : 0 < ε := div_pos hδ hS_pos
    refine ⟨ε, hε_pos, fun j k hjk ↦ ?_⟩
    have hψk_pos : 0 < ‖ψ k‖ := zero_lt_one.trans_le (hψ_ge k)
    let ψHat : LpAnalytic 1 := ((‖ψ k‖ : ℂ)⁻¹) • ψ k
    have hψHat_norm : ‖ψHat‖ = 1 := by
      dsimp [ψHat]; rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hψk_pos.le,
        inv_mul_cancel₀ hψk_pos.ne']
    let εjk : ℂ := ψHat (z j)
    have hεjk_norm : ε ≤ ‖εjk‖ := by
      have hnorm_eq : ‖εjk‖ = pseudoHyperbolicP p (z j) (z k) / ‖ψ k‖ := by
        change ‖(((‖ψ k‖ : ℂ)⁻¹) • ψ k) (z j)‖ = _
        rw [smul_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hψk_pos.le,
          norm_pDiskFactor_apply_of_mem hp (z k) (hz k) (hz j), inv_mul_eq_div]
      rw [hnorm_eq]
      exact div_le_div₀ (pseudoHyperbolicP_nonneg p (z j) (z k)) (hbound j k hjk) hψk_pos
        (le_ciSup hS_bdd k)
    have hεjk_ne : εjk ≠ 0 := norm_ne_zero_iff.mp (hε_pos.trans_le hεjk_norm).ne'
    let φ1 : LpAnalytic 1 := ((ε : ℂ) / εjk) • ψHat
    have hφ1_norm : ‖φ1‖ ≤ 1 := by
      dsimp [φ1]; rw [norm_smul, norm_div, Complex.norm_of_nonneg hε_pos.le, hψHat_norm, mul_one]
      exact (div_le_one (hε_pos.trans_le hεjk_norm)).mpr hεjk_norm
    refine ⟨ofL1 p φ1, isMultiplier_ofL1 p φ1, (multiplierNorm_ofL1_le p φ1).trans hφ1_norm,
      ?_, ?_⟩
    · rw [ofL1_apply]; change (((ε : ℂ) / εjk) • ψHat) (z j) = _
      rw [smul_apply]; exact div_mul_cancel₀ (ε : ℂ) hεjk_ne
    · rw [ofL1_apply]; change (((ε : ℂ) / εjk) • (((‖ψ k‖ : ℂ)⁻¹) • ψ k)) (z k) = 0
      rw [smul_apply, smul_apply, pDiskFactor_apply_self, mul_zero, mul_zero]

/-- **Weak separation theorem for $\ell^p_A$**: for $1 < p < \infty$ and a sequence
$z : \mathbb{N} \to B(0, 1)$, $z$ is weakly separated by $\mathscr{M}_p$ if and only if
$\inf_{j \ne k} \rho_p(z_j, z_k) > 0$. -/
theorem isWeaklySeparatedByMultipliers_iff_pos_iInf {p : ℝ} (hp : 1 < p) {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) :
    IsWeaklySeparatedByMultipliers p z ↔
      0 < ⨅ ij : {ij : ℕ × ℕ // ij.1 ≠ ij.2}, pseudoHyperbolicP p (z ij.1.1) (z ij.1.2) := by
  let T := {ij : ℕ × ℕ // ij.1 ≠ ij.2}
  have hne : Nonempty T := ⟨⟨(0, 1), Nat.zero_ne_one⟩⟩
  have hbdd : BddBelow (range fun ij : T ↦ pseudoHyperbolicP p (z ij.1.1) (z ij.1.2)) :=
    ⟨0, by rintro _ ⟨ij, rfl⟩; exact pseudoHyperbolicP_nonneg p _ _⟩
  rw [isWeaklySeparatedByMultipliers_iff_exists_le hp hz]
  exact ⟨fun ⟨δ, hδ, hle⟩ ↦ hδ.trans_le (le_ciInf fun ij ↦ hle ij.1.1 ij.1.2 ij.2),
    fun hpos ↦ ⟨_, hpos, fun j k hjk ↦ ciInf_le hbdd (⟨(j, k), hjk⟩ : T)⟩⟩

/-- Equivalence of weak separation by $\mathscr{M}_p$ ($1 < p < \infty$) with classical
pseudohyperbolic weak separation $\inf_{j \ne k} \rho_2(z_j, z_k) > 0$. -/
theorem isWeaklySeparatedByMultipliers_iff_pseudoHyperbolicExpr {p : ℝ} (hp : 1 < p)
    {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) :
    IsWeaklySeparatedByMultipliers p z ↔
      0 < ⨅ ij : {ij : ℕ × ℕ // ij.1 ≠ ij.2},
        TauCeti.pseudoHyperbolicExpr (z ij.1.1) (z ij.1.2) := by
  let T := {ij : ℕ × ℕ // ij.1 ≠ ij.2}
  have hne : Nonempty T := ⟨⟨(0, 1), Nat.zero_ne_one⟩⟩
  have hbdd2 : BddBelow (range fun ij : T ↦ TauCeti.pseudoHyperbolicExpr (z ij.1.1) (z ij.1.2)) :=
    ⟨0, by rintro _ ⟨ij, rfl⟩; exact TauCeti.pseudoHyperbolicExpr_nonneg _ _⟩
  rw [isWeaklySeparatedByMultipliers_iff_exists_le hp hz]; constructor
  · rintro ⟨δ, hδ, hle⟩
    let C : ℝ := 1 + max 1 (p - 1); have hC_pos : 0 < C := by positivity
    refine (div_pos hδ hC_pos).trans_le (le_ciInf fun ij ↦ (div_le_iff₀' hC_pos).mpr ?_)
    exact (hle ij.1.1 ij.1.2 ij.2).trans
      (pseudoHyperbolicP_le_mul_pseudoHyperbolicExpr hp (hz ij.1.1) (hz ij.1.2))
  · intro hpos
    let δ₂ : ℝ := ⨅ ij : T, TauCeti.pseudoHyperbolicExpr (z ij.1.1) (z ij.1.2)
    let C : ℝ := 1 + max 1 (p - 1)⁻¹; have hC_pos : 0 < C := by positivity
    refine ⟨δ₂ / C, div_pos hpos hC_pos, fun j k hjk ↦ (div_le_iff₀' hC_pos).mpr ?_⟩
    exact (ciInf_le hbdd2 (⟨(j, k), hjk⟩ : T)).trans
      (pseudoHyperbolicExpr_le_mul_pseudoHyperbolicP hp (hz j) (hz k))

/-- Concrete boundary-approaching witness: for every $1 < p < \infty$, the sequence
$z_k = 1 - 2^{-(k + 1)} \in B(0, 1)$ is weakly separated by $\mathscr{M}_p$. -/
theorem isWeaklySeparatedByMultipliers_one_sub_two_pow_inv {p : ℝ} (hp : 1 < p) :
    IsWeaklySeparatedByMultipliers p (fun k : ℕ ↦ (1 : ℂ) - ((2 : ℂ) ^ (k + 1))⁻¹) := by
  let r : ℕ → ℝ := fun k ↦ 1 - ((2 : ℝ) ^ (k + 1))⁻¹
  let z : ℕ → ℂ := fun k ↦ (1 : ℂ) - ((2 : ℂ) ^ (k + 1))⁻¹
  have hz_eq : ∀ k : ℕ, z k = (r k : ℂ) := fun k ↦ by dsimp [z, r]; push_cast; rfl
  have hinv_pos : ∀ k : ℕ, 0 < ((2 : ℝ) ^ (k + 1))⁻¹ := fun k ↦ by positivity
  have hinv_le_half : ∀ k : ℕ, ((2 : ℝ) ^ (k + 1))⁻¹ ≤ 1 / 2 := fun k ↦ by
    rw [one_div]; refine inv_anti₀ (by norm_num) ?_
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_succ (Nat.zero_le k))
  have hr_mem : ∀ k : ℕ, 0 ≤ r k ∧ r k < 1 := fun k ↦
    ⟨by dsimp [r]; linarith [hinv_le_half k], by dsimp [r]; linarith [hinv_pos k]⟩
  have hz_ball : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1 := fun k ↦ by
    rw [mem_ball_zero_iff, hz_eq k, Complex.norm_of_nonneg (hr_mem k).1]; exact (hr_mem k).2
  have hstep : ∀ {k j : ℕ}, k < j → 1 / 3 ≤ TauCeti.pseudoHyperbolicExpr (z j) (z k) := by
    intro k j hkj
    let δk : ℝ := ((2 : ℝ) ^ (k + 1))⁻¹; let δj : ℝ := ((2 : ℝ) ^ (j + 1))⁻¹
    have hδj_le : δj ≤ δk / 2 := by
      dsimp [δj, δk]; rw [div_eq_mul_inv, ← mul_inv]; refine inv_anti₀ (by positivity) ?_
      rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hkj)
    have hnum : ‖z j - z k‖ = δk - δj := by
      rw [hz_eq j, hz_eq k, ← Complex.ofReal_sub,
        show r j - r k = δk - δj by dsimp [r, δk, δj]; ring,
        Complex.norm_of_nonneg (by linarith [hinv_pos j])]
    have hden_pos : 0 < 1 - r k * r j := by
      nlinarith [(hr_mem k).1, (hr_mem k).2, (hr_mem j).1, (hr_mem j).2]
    have hden_eq : ‖1 - starRingEnd ℂ (z k) * z j‖ = 1 - r k * r j := by
      rw [hz_eq k, hz_eq j, conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, Complex.norm_of_nonneg hden_pos.le]
    have hid : 1 - r k * r j = δk + δj - δk * δj := by dsimp [r, δk, δj]; ring
    rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, hnum, hden_eq, le_div_iff₀ hden_pos]
    nlinarith [hinv_pos k, hinv_pos j]
  rw [isWeaklySeparatedByMultipliers_iff_pseudoHyperbolicExpr hp hz_ball]
  have hne : Nonempty {ij : ℕ × ℕ // ij.1 ≠ ij.2} := ⟨⟨(0, 1), Nat.zero_ne_one⟩⟩
  refine (by norm_num : (0 : ℝ) < 1 / 3).trans_le (le_ciInf fun ij ↦ ?_)
  rcases lt_or_gt_of_ne ij.2 with hlt | hgt
  · rw [TauCeti.pseudoHyperbolicExpr_comm]; exact hstep hlt
  · exact hstep hgt

end WeakSeparation

end LpAnalytic

end Papers.arxiv_2210_05823

end
