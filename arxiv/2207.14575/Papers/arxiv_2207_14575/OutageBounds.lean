module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Bai, Hui-Ming Wang, Peng Liu, "Robust
   IRS-aided Secrecy Transmission with Location Optimization", arXiv:2207.14575 (v1),
   https://arxiv.org/abs/2207.14575. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2207_14575.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Complex.Euclidean.Matrix
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Outage Probability Decoupling, Cascaded Rician Distributions, and Universal Upper Bounds

This module formalizes the outage probability decoupling and universal location-only upper
bounds in Section II.B and Section III.A (Propositions 1–5, eqs. (8)–(14), Appendices A–E) of
Jiale Bai, Hui-Ming Wang, and Peng Liu, *Robust IRS-aided Secrecy Transmission with Location
Optimization* (`arXiv:2207.14575v1`):

* Outage probability decoupling `{R_s ≤ R_B - R_E} ⊆ {C_E ≥ R_E} ∪ {C_B ≤ R_B}` and the
  corresponding probability union bound (eqs. (8)–(9)).
* Entrywise cyclic symmetric complex Gaussian (CSCG) distributions of the first-order random
  cascaded channel $\widetilde{\mathbf{G}}_{AJ}$ before IRS deployment (Proposition 1, eq. (3))
  and after IRS deployment (eq. (4)).
* Exact distribution of the scalar projection $\boldsymbol{\phi}^H \widetilde{\mathbf{G}}_{AJ}
  \mathbf{f}$ under both the i.i.d. entry model (Proposition 2, requiring $|\phi_m| = 1$) and the
  actual rank-one LoS Rician model (where the exact variance is
  $\frac{\kappa L_{AI} L_{IJ} M}{(\kappa + 1)^2}(\|\mathbf{f}\|_2^2 +
  |\boldsymbol{\alpha}_A^H(\varphi_{AI}) \mathbf{f}|^2)$, reducing to
  $\frac{2\kappa L_{AI} L_{IJ} M P}{(\kappa + 1)^2}$ for $N_t = 1$ and
  $\frac{(N_t + 1)\kappa L_{AI} L_{IJ} M P}{(\kappa + 1)^2}$ at the LoS beamformer).
* Universal upper bound on Eve's interception probability $\mathbb{P}\{C_E \ge R_E\}$ for all
  $(\mathbf{f}, \boldsymbol{\phi})$ (Proposition 3, eq. (12)), sharp upper bound on Bob's outage
  probability $\mathbb{P}\{C_B \le R_B\}$ at the LoS-aligned pair
  $(\mathbf{f}^*, \boldsymbol{\phi}^*)$ (Proposition 4, eq. (13)), and equivalence of the
  rate-difference program to the SNR-ratio location program (Proposition 5, eq. (14)).

## Main declarations

* `Papers.arxiv_2207_14575.secrecyOutage_le_subset_union`,
  `Papers.arxiv_2207_14575.measureReal_secrecyOutage_le_add`,
  `Papers.arxiv_2207_14575.measureReal_secrecyOutage_le_of_bounds`.
* `Papers.arxiv_2207_14575.hasLaw_smallRandCascaded_apply`,
  `Papers.arxiv_2207_14575.hasLaw_randCascaded_apply`,
  `Papers.arxiv_2207_14575.hasLaw_stageTwo_randCascaded_apply`.
* `Papers.arxiv_2207_14575.hasLaw_proj_iid_cscg`,
  `Papers.arxiv_2207_14575.hasLaw_proj_randCascaded_exact`,
  `Papers.arxiv_2207_14575.hasLaw_proj_randCascaded_single_antenna`.
* `Papers.arxiv_2207_14575.losAlignedBeamformer`,
  `Papers.arxiv_2207_14575.losAlignedPhase`,
  `Papers.arxiv_2207_14575.norm_proj_detCascaded_le`,
  `Papers.arxiv_2207_14575.norm_proj_detCascaded_losAligned`,
  `Papers.arxiv_2207_14575.measureReal_eve_outage_le`,
  `Papers.arxiv_2207_14575.measureReal_bob_outage_losAligned_le`,
  `Papers.arxiv_2207_14575.rate_constraints_iff_logb`.

## Source correspondence

* `FINAL_VERSION.tex` (`arXiv:2207.14575v1`):
  * Section II.B (`FINAL_VERSION.tex`, lines 225–256, eqs. (3)–(4), Proposition 1, Appendix A):
    `hasLaw_smallRandCascaded_apply`, `hasLaw_randCascaded_apply`,
    `hasLaw_stageTwo_randCascaded_apply`.
  * Section III.A (`FINAL_VERSION.tex`, lines 307–340, eqs. (8)–(9), Proposition 2, Appendix B):
    `secrecyOutage_le_subset_union`, `measureReal_secrecyOutage_le_add`,
    `measureReal_secrecyOutage_le_of_bounds`, `hasLaw_proj_iid_cscg`,
    `hasLaw_proj_randCascaded_exact`, `hasLaw_proj_randCascaded_single_antenna`.
  * Section III.A (`FINAL_VERSION.tex`, lines 343–394, Propositions 3–5, eqs. (12)–(14),
    Appendices C–E): `losAlignedBeamformer`, `losAlignedPhase`, `norm_proj_detCascaded_le`,
    `norm_proj_detCascaded_losAligned`, `measureReal_eve_outage_le`,
    `measureReal_bob_outage_losAligned_le`, `rate_constraints_iff_logb`.

## Formalization Notes

* Equation (9) (`FINAL_VERSION.tex`, Section III-A, lines 311–314) asserts that
  $\Pr\{C_E \ge R_E\} \le p_{\mathrm{out}}$ and $\Pr\{C_B \le R_B\} \le p_{\mathrm{out}}$ imply
  $\Pr\{R_s \le R_B - R_E\} \le p_{\mathrm{out}}$;
  because the two failure events can be disjoint, their union probability can reach
  $\min(1, 2 p_{\mathrm{out}}) > p_{\mathrm{out}}$ for every $p_{\mathrm{out}} \in (0, 1)$
  (`erratum_decoupled_outage_union_bound`), whereas choosing $p_E + p_B \le p_{\mathrm{out}}$
  (such as $p_E = p_B = p_{\mathrm{out}} / 2$ in `measureReal_secrecyOutage_le_of_half_bounds`)
  rigorously guarantees $\Pr\{R_s \le R_B - R_E\} \le p_{\mathrm{out}}$.
* Equation (4) (`FINAL_VERSION.tex`, Section II-B, line 251) asserts that the
  entries of the Stage-2 random cascaded matrix $\widetilde{\mathbf{G}}_{AE} =
  \mathrm{diag}(\widetilde{\mathbf{h}}_{IE}^*) \mathbf{H}_{AI}$ are i.i.d.
  $\mathcal{CN}\!\left(0, \frac{\kappa L_{AI} L_{IE}}{(\kappa + 1)^2}\right)$; because all columns
  in row $m$ share the single Gaussian factor $\widetilde{h}_{IE, m}^*$, the exact scalar projection
  law is $\mathcal{CN}\!\left(0, \frac{L_{IE}}{\kappa + 1}\sum_{m=1}^M |\phi_m|^2
  |(\mathbf{H}_{AI}\mathbf{f})_m|^2\right)$ (`hasLaw_proj_stageTwo_randCascaded_exact`), whose
  variance at $\mathbf{H}_{AI} = \overline{\mathbf{H}}_{AI}$ and the LoS-aligned beamformer is
  $N_t$ times larger than under an i.i.d. $M \times N_t$ model
  (`hasLaw_proj_stageTwo_detAI_losAligned`).
* Proposition 2 (`FINAL_VERSION.tex`, Section III-A, lines 334–336; Appendix B, lines 808–812)
  assumes $\overline{\mathbf{H}}_{AI}^H \overline{\mathbf{H}}_{AI} =
  \frac{\kappa L_{AI} M}{\kappa + 1} \mathbf{I}_{N_t}$ and omits the unit-modulus condition
  $|\phi_m| = 1$; because $\overline{\mathbf{H}}_{AI}$ has rank one, the exact variance of
  $\boldsymbol{\phi}^H \widetilde{\mathbf{G}}_{AJ} \mathbf{f}$ under the Rician model is
  $\frac{\kappa L_{AI} L_{IJ} M}{(\kappa + 1)^2}(\|\mathbf{f}\|_2^2 +
  |\boldsymbol{\alpha}_A^H(\varphi_{AI}) \mathbf{f}|^2)$ (`hasLaw_proj_randCascaded_exact`),
  which equals $\frac{2\kappa L_{AI} L_{IJ} M P}{(\kappa + 1)^2}$ when $N_t = 1$
  (`hasLaw_proj_randCascaded_single_antenna`) or under an i.i.d. CSCG entry model
  (`hasLaw_proj_iid_cscg`).
* Proposition 4 (`FINAL_VERSION.tex`, Section III-A, eq. (13), lines 362–375;
  Appendix D, lines 833–868) omits the LoS-alignment restriction on
  $(\mathbf{f}, \boldsymbol{\phi})$ in eq. (13); when $\mathbf{f} \perp \boldsymbol{\alpha}_A
  (\varphi_{AI})$ ($N_t \ge 2$), the deterministic LoS signal vanishes, whereas
  `norm_proj_detCascaded_le` is attained at `losAlignedBeamformer` and `losAlignedPhase` in
  `norm_proj_detCascaded_losAligned` and `measureReal_bob_outage_losAligned_le`.
* Propositions 3 and 4 (`FINAL_VERSION.tex`, lines 351 and 370) misprint the entrywise variance of
  $\widetilde{\mathbf{G}}_{AJ}^{\mathrm{small}}$ with a spurious factor $M$; the exact entrywise
  law is $\mathcal{CN}\!\left(0, \frac{2\kappa}{(\kappa + 1)^2}\right)$
  (`hasLaw_smallRandCascaded_apply`).
-/

public section

open Complex MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal Matrix NNReal

namespace Papers.arxiv_2207_14575

/-! ### 1. Outage Probability Decoupling (Section III.A, Eqs. (8)–(9)) -/

section OutageDecoupling

/-- Set inclusion underlying eq. (9): if `C_B - C_E ≤ R_B - R_E`, then
either `C_E ≥ R_E` or `C_B ≤ R_B`. -/
theorem secrecyOutage_le_subset_union {Ω : Type*} {M N_t : ℕ} (σ_sq R_B R_E : ℝ)
    (G_AB G_AE : Ω → Matrix (Fin M) (Fin N_t) ℂ) (ϕ : Fin M → ℂ) (f : Fin N_t → ℂ) :
    {ω | secrecyRate σ_sq (G_AB ω) (G_AE ω) ϕ f ≤ R_B - R_E} ⊆
      {ω | R_E ≤ achievableRate σ_sq (G_AE ω) ϕ f} ∪
        {ω | achievableRate σ_sq (G_AB ω) ϕ f ≤ R_B} := by
  intro ω hω
  change secrecyRate σ_sq (G_AB ω) (G_AE ω) ϕ f ≤ R_B - R_E at hω
  rw [secrecyRate_def] at hω
  rw [mem_union]
  by_contra! hnot
  change ¬ R_E ≤ achievableRate σ_sq (G_AE ω) ϕ f ∧
    ¬ achievableRate σ_sq (G_AB ω) ϕ f ≤ R_B at hnot
  linarith [not_le.mp hnot.1, not_le.mp hnot.2]

/-- Probability union bound for the decoupled secrecy outage event:
`P{R_s ≤ R_B - R_E} ≤ P{C_E ≥ R_E} + P{C_B ≤ R_B}`. -/
theorem measureReal_secrecyOutage_le_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M N_t : ℕ} (σ_sq R_B R_E : ℝ)
    (G_AB G_AE : Ω → Matrix (Fin M) (Fin N_t) ℂ) (ϕ : Fin M → ℂ) (f : Fin N_t → ℂ) :
    P.real {ω | secrecyRate σ_sq (G_AB ω) (G_AE ω) ϕ f ≤ R_B - R_E} ≤
      P.real {ω | R_E ≤ achievableRate σ_sq (G_AE ω) ϕ f} +
        P.real {ω | achievableRate σ_sq (G_AB ω) ϕ f ≤ R_B} := by
  refine (measureReal_mono (secrecyOutage_le_subset_union σ_sq R_B R_E G_AB G_AE ϕ f)
    (measure_ne_top P _)).trans ?_
  exact measureReal_union_le _ _

/-- Outage guarantee under individual tail bounds `P{C_E ≥ R_E} ≤ p_E` and `P{C_B ≤ R_B} ≤ p_B`.
In particular, eq. (9) (`p_E = p_B = p_out`) yields `P{R_s ≤ R_B - R_E} ≤ 2 * p_out`, and
choosing `p_E + p_B ≤ p_out` guarantees `P{R_s ≤ R_B - R_E} ≤ p_out`. -/
theorem measureReal_secrecyOutage_le_of_bounds {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M N_t : ℕ} {σ_sq R_B R_E p_E p_B : ℝ}
    (G_AB G_AE : Ω → Matrix (Fin M) (Fin N_t) ℂ) (ϕ : Fin M → ℂ) (f : Fin N_t → ℂ)
    (hE : P.real {ω | R_E ≤ achievableRate σ_sq (G_AE ω) ϕ f} ≤ p_E)
    (hB : P.real {ω | achievableRate σ_sq (G_AB ω) ϕ f ≤ R_B} ≤ p_B) :
    P.real {ω | secrecyRate σ_sq (G_AB ω) (G_AE ω) ϕ f ≤ R_B - R_E} ≤ p_E + p_B :=
  (measureReal_secrecyOutage_le_add σ_sq R_B R_E G_AB G_AE ϕ f).trans (add_le_add hE hB)

/-- Repaired equal-split decoupled outage bound for eq. (9): bounding both
`P{C_E ≥ R_E} ≤ p_out / 2` and `P{C_B ≤ R_B} ≤ p_out / 2` guarantees
`P{R_s ≤ R_B - R_E} ≤ p_out`. -/
theorem measureReal_secrecyOutage_le_of_half_bounds {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M N_t : ℕ} {σ_sq R_B R_E p_out : ℝ}
    (G_AB G_AE : Ω → Matrix (Fin M) (Fin N_t) ℂ) (ϕ : Fin M → ℂ) (f : Fin N_t → ℂ)
    (hE : P.real {ω | R_E ≤ achievableRate σ_sq (G_AE ω) ϕ f} ≤ p_out / 2)
    (hB : P.real {ω | achievableRate σ_sq (G_AB ω) ϕ f ≤ R_B} ≤ p_out / 2) :
    P.real {ω | secrecyRate σ_sq (G_AB ω) (G_AE ω) ϕ f ≤ R_B - R_E} ≤ p_out := by
  linarith [measureReal_secrecyOutage_le_of_bounds G_AB G_AE ϕ f hE hB]

/-- Counterexample refuting `FINAL_VERSION.tex:311-314`'s claim that `Pr{C_E ≥ R_E} ≤ p_out` and
`Pr{C_B ≤ R_B} ≤ p_out` imply `Pr{R_s ≤ R_B - R_E} ≤ p_out`: for every `p_out ∈ (0, 1)`, there
exists a probability space `(Fin 3, P_meas)` and single-antenna channels `G_AB, G_AE` where both
individual outage constraints hold (`≤ p_out`), yet `Pr{R_s ≤ R_B - R_E} = min 1 (2 * p_out) >
p_out`. -/
theorem erratum_decoupled_outage_union_bound {p_out : ℝ} (hp0 : 0 < p_out) (hp1 : p_out < 1) :
    ∃ (P_meas : Measure (Fin 3)) (_ : IsProbabilityMeasure P_meas)
      (σ_sq R_B R_E : ℝ) (G_AB G_AE : Fin 3 → Matrix (Fin 1) (Fin 1) ℂ)
      (ϕ f : Fin 1 → ℂ),
      0 < σ_sq ∧ (∀ m, ‖ϕ m‖ = 1) ∧ ‖f 0‖ ^ 2 = 1 ∧
      P_meas.real {ω | R_E ≤ achievableRate σ_sq (G_AE ω) ϕ f} ≤ p_out ∧
      P_meas.real {ω | achievableRate σ_sq (G_AB ω) ϕ f ≤ R_B} ≤ p_out ∧
      ¬ (P_meas.real {ω | secrecyRate σ_sq (G_AB ω) (G_AE ω) ϕ f ≤ R_B - R_E} ≤ p_out) := by
  let q₁ : ℝ := p_out
  let q₂ : ℝ := min p_out (1 - p_out)
  let q₃ : ℝ := 1 - q₁ - q₂
  have hq₁ : 0 ≤ q₁ := hp0.le
  have hq₂_pos : 0 < q₂ := lt_min hp0 (sub_pos.mpr hp1)
  have hq₂ : 0 ≤ q₂ := hq₂_pos.le
  have hq₃ : 0 ≤ q₃ := by dsimp [q₃, q₁, q₂]; linarith [min_le_right p_out (1 - p_out)]
  let μ : Measure (Fin 3) :=
    ENNReal.ofReal q₁ • Measure.dirac 0 + ENNReal.ofReal q₂ • Measure.dirac 1 +
      ENNReal.ofReal q₃ • Measure.dirac 2
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hq₁ hq₂, ← ENNReal.ofReal_add (add_nonneg hq₁ hq₂) hq₃]
    rw [show q₁ + q₂ + q₃ = 1 by dsimp [q₃]; ring, ENNReal.ofReal_one]
  let G_hi : Matrix (Fin 1) (Fin 1) ℂ := (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let G_AB : Fin 3 → Matrix (Fin 1) (Fin 1) ℂ := ![G_hi, 0, G_hi]
  let G_AE : Fin 3 → Matrix (Fin 1) (Fin 1) ℂ := ![G_hi, 0, 0]
  let ϕ : Fin 1 → ℂ := ![1]
  let f : Fin 1 → ℂ := ![1]
  have hrate_zero : achievableRate 1 (0 : Matrix (Fin 1) (Fin 1) ℂ) ϕ f = 0 := by
    simp [achievableRate_def]
  have hrate_hi : 1 < achievableRate 1 G_hi ϕ f := by
    rw [achievableRate_def, show ‖star ϕ ⬝ᵥ (G_hi *ᵥ f)‖ ^ 2 / 1 = 4 by
      simp [G_hi, ϕ, f, dotProduct, Matrix.mulVec]; norm_num]
    exact (Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hsE : {ω : Fin 3 | 1 ≤ achievableRate 1 (G_AE ω) ϕ f} = {0} := by
    ext ω; fin_cases ω
    · change (1 : ℝ) ≤ achievableRate 1 G_hi ϕ f ↔ (0 : Fin 3) = 0
      exact ⟨fun _ ↦ rfl, fun _ ↦ hrate_hi.le⟩
    · change (1 : ℝ) ≤ achievableRate 1 0 ϕ f ↔ (1 : Fin 3) = 0; simp [hrate_zero]
    · change (1 : ℝ) ≤ achievableRate 1 0 ϕ f ↔ (2 : Fin 3) = 0; simp [hrate_zero]
  have hsB : {ω : Fin 3 | achievableRate 1 (G_AB ω) ϕ f ≤ 1} = {1} := by
    ext ω; fin_cases ω
    · change achievableRate 1 G_hi ϕ f ≤ 1 ↔ (0 : Fin 3) = 1
      exact ⟨fun h ↦ absurd h (not_le.mpr hrate_hi), fun h ↦ absurd h (by decide)⟩
    · change achievableRate 1 0 ϕ f ≤ 1 ↔ (1 : Fin 3) = 1; simp [hrate_zero]
    · change achievableRate 1 G_hi ϕ f ≤ 1 ↔ (2 : Fin 3) = 1
      exact ⟨fun h ↦ absurd h (not_le.mpr hrate_hi), fun h ↦ absurd h (by decide)⟩
  have hsOut : ({0, 1} : Set (Fin 3)) ⊆
      {ω : Fin 3 | secrecyRate 1 (G_AB ω) (G_AE ω) ϕ f ≤ (1 : ℝ) - 1} := by
    intro ω hω; rcases mem_insert_iff.mp hω with rfl | h1
    · simp [secrecyRate_def, G_AB, G_AE]
    · rw [mem_singleton_iff.mp h1]; simp [secrecyRate_def, G_AB, G_AE]
  have hμE : μ.real {ω : Fin 3 | 1 ≤ achievableRate 1 (G_AE ω) ϕ f} ≤ p_out := by
    rw [hsE, Measure.real, show μ {0} = ENNReal.ofReal q₁ by simp [μ], ENNReal.toReal_ofReal hq₁]
  have hμB : μ.real {ω : Fin 3 | achievableRate 1 (G_AB ω) ϕ f ≤ 1} ≤ p_out := by
    rw [hsB, Measure.real, show μ {1} = ENNReal.ofReal q₂ by simp [μ], ENNReal.toReal_ofReal hq₂]
    exact min_le_left _ _
  have hμOut : p_out < μ.real {ω : Fin 3 | secrecyRate 1 (G_AB ω) (G_AE ω) ϕ f ≤ (1 : ℝ) - 1} := by
    have hge := measureReal_mono hsOut (measure_ne_top μ _)
    have hpair : μ.real ({0, 1} : Set (Fin 3)) = q₁ + q₂ := by
      rw [Measure.real, show μ ({0, 1} : Set (Fin 3)) = ENNReal.ofReal (q₁ + q₂) by
        rw [ENNReal.ofReal_add hq₁ hq₂]; simp [μ], ENNReal.toReal_ofReal (add_nonneg hq₁ hq₂)]
    linarith
  refine ⟨μ, hprob, 1, 1, 1, G_AB, G_AE, ϕ, f, zero_lt_one, ?_, ?_, hμE, hμB, not_le.mpr hμOut⟩
  · intro m; fin_cases m; simp [ϕ]
  · simp [f]

end OutageDecoupling

/-! ### 2. Independent Complex Gaussian Sums and Cascaded Channel Laws (Propositions 1–2) -/

section CascadedGaussianLaws

/-- Entrywise `1 × 1` proper complex Gaussian covariance matrix `v • 1` on `Fin 1`. -/
@[expose] def scalarCscgCov (v : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  (v : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)

private lemma posSemidef_scalarCscgCov {v : ℝ} (hv : 0 ≤ v) :
    (scalarCscgCov v).PosSemidef := by
  simpa [scalarCscgCov] using
    (Matrix.PosSemidef.one (n := Fin 1) (R := ℂ)).smul hv

/-- Complex conjugation preserves a centered proper complex Gaussian law with real scalar
covariance `v • 1`. -/
private lemma hasLaw_star_properComplexGaussianMeasure {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {X : Ω → ι → ℂ} {v : ℝ} (hv : 0 ≤ v)
    (hX : HasLaw X (properComplexGaussianMeasure 0 (v • (1 : Matrix ι ι ℂ))) P) :
    HasLaw (fun ω ↦ star (X ω)) (properComplexGaussianMeasure 0 (v • (1 : Matrix ι ι ℂ))) P := by
  have hcov_psd : (v • (1 : Matrix ι ι ℂ)).PosSemidef := Matrix.PosSemidef.one.smul hv
  have hreal_X := hX.complexToRealEuclidean_properComplexGaussianMeasure
  let R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks 1 0 0 (-1)
  have hR_apply : ∀ (z : ι → ℂ),
      complexToRealEuclidean ι (star z) = R.toEuclideanLin (complexToRealEuclidean ι z) := by
    intro z
    ext s
    have hmul : (R.toEuclideanLin (complexToRealEuclidean ι z)).ofLp s =
        (R *ᵥ (complexToRealEuclidean ι z).ofLp) s := rfl
    rw [hmul]
    cases s with
    | inl i =>
      simp [R, Matrix.mulVec, dotProduct, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.one_apply]
    | inr i =>
      simp [R, Matrix.mulVec, dotProduct, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
  have hcov_eq : complexGaussianRealCovariance (v • (1 : Matrix ι ι ℂ)) =
      (v / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
    ext a b
    cases a <;> cases b <;>
      simp only [complexGaussianRealCovariance_inl_inl, complexGaussianRealCovariance_inl_inr,
        complexGaussianRealCovariance_inr_inl, complexGaussianRealCovariance_inr_inr,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, ↓reduceIte] <;>
      split_ifs with h1 <;> simp_all
  have hR_conj : R * ((v / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) * Rᵀ =
      (v / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
    ext a b
    cases a <;> cases b <;>
      simp [R, Matrix.mul_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, mul_comm, eq_comm]
  have hmap := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι))
    (Matrix.PosSemidef.one.smul (by positivity : (0 : ℝ) ≤ v / 2)) R 0
  rw [hR_conj, map_zero, add_zero] at hmap
  have hstar_real : HasLaw (fun ω ↦ complexToRealEuclidean ι (star (X ω)))
      (multivariateGaussian 0 (complexGaussianRealCovariance (v • (1 : Matrix ι ι ℂ)))) P := by
    rw [hcov_eq]
    have hcomp : HasLaw (fun y : EuclideanSpace ℝ (ι ⊕ ι) ↦ R.toEuclideanLin y + 0)
        (multivariateGaussian 0 ((v / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)))
        (multivariateGaussian 0 ((v / 2) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))) :=
      ⟨by fun_prop, hmap⟩
    have hm0 : complexToRealEuclidean ι (0 : ι → ℂ) = 0 := by
      ext k; cases k <;> simp
    rw [hm0, hcov_eq] at hreal_X
    refine (hcomp.comp hreal_X).congr (.of_forall fun ω ↦ ?_)
    simp [hR_apply]
  have hm0_0 : complexToRealEuclidean ι (0 : ι → ℂ) = 0 := by
    ext k; cases k <;> simp
  have hstar_meas : Measurable (star : (ι → ℂ) → (ι → ℂ)) := continuous_star.measurable
  have heuc_meas : Measurable (complexToRealEuclidean ι) :=
    (complexToRealEuclidean ι).continuous.measurable
  let f_star : Ω → ι → ℂ := fun ω ↦ star (X ω)
  let g_euc : (ι → ℂ) → EuclideanSpace ℝ (ι ⊕ ι) := complexToRealEuclidean ι
  have hfg : AEMeasurable f_star P :=
    hstar_meas.aemeasurable.comp_aemeasurable hX.aemeasurable
  refine ⟨hfg, ?_⟩
  rw [properComplexGaussianMeasure_def, hm0_0, ← hstar_real.map_eq]
  change Measure.map f_star P =
    Measure.map (⇑(complexToRealEuclidean ι).symm) (Measure.map (g_euc ∘ f_star) P)
  rw [Measure.map_congr (hfg.ae_eq_mk.fun_comp g_euc),
    Measure.map_map (complexToRealEuclidean ι).symm.continuous.measurable
      (heuc_meas.comp hfg.measurable_mk),
    Measure.map_congr hfg.ae_eq_mk]
  congr 1
  funext ω
  simp

/-- Stacking two independent centered proper complex Gaussian vectors `X` and `Y` into `Sum.elim`
produces a block-diagonal proper complex Gaussian vector. -/
private lemma hasLaw_sumElim_properComplexGaussianMeasure
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ι₁ → ℂ} {Y : Ω → ι₂ → ℂ} {C₁ : Matrix ι₁ ι₁ ℂ} {C₂ : Matrix ι₂ ι₂ ℂ}
    (hC₁ : C₁.PosSemidef) (hC₂ : C₂.PosSemidef)
    (hX : HasLaw X (properComplexGaussianMeasure 0 C₁) P)
    (hY : HasLaw Y (properComplexGaussianMeasure 0 C₂) P)
    (hind : IndepFun X Y P) :
    HasLaw (fun ω ↦ Sum.elim (X ω) (Y ω))
      (properComplexGaussianMeasure 0 (Matrix.fromBlocks C₁ 0 0 C₂)) P := by
  let C : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ := Matrix.fromBlocks C₁ 0 0 C₂
  have hC : C.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext a b
      cases a <;> cases b <;>
        simp [C, Matrix.conjTranspose_apply, hC₁.isHermitian.apply, hC₂.isHermitian.apply]
    · intro z
      have hsplit : star z ⬝ᵥ (C *ᵥ z) =
          star (z ∘ Sum.inl) ⬝ᵥ (C₁ *ᵥ (z ∘ Sum.inl)) +
            star (z ∘ Sum.inr) ⬝ᵥ (C₂ *ᵥ (z ∘ Sum.inr)) := by
        simp only [C, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Pi.star_apply,
          Function.comp_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, add_zero, zero_add, Finset.mul_sum]
      rw [hsplit]
      exact add_nonneg (hC₁.dotProduct_mulVec_nonneg _) (hC₂.dotProduct_mulVec_nonneg _)
  let μ := properComplexGaussianMeasure (0 : ι₁ ⊕ ι₂ → ℂ) C
  have hμ_inl : HasLaw (fun z : ι₁ ⊕ ι₂ → ℂ ↦ z ∘ Sum.inl)
      (properComplexGaussianMeasure 0 C₁) μ := by
    have hcomp := map_comp_properComplexGaussianMeasure (0 : ι₁ ⊕ ι₂ → ℂ) hC Sum.inl
    have hsub : C.submatrix Sum.inl Sum.inl = C₁ := by ext i j; simp [C]
    have hm : ((0 : ι₁ ⊕ ι₂ → ℂ) ∘ Sum.inl) = 0 := rfl
    rw [hsub, hm] at hcomp
    exact ⟨(Measurable.of_eval fun i ↦ measurable_pi_apply (Sum.inl i)).aemeasurable, hcomp⟩
  have hμ_inr : HasLaw (fun z : ι₁ ⊕ ι₂ → ℂ ↦ z ∘ Sum.inr)
      (properComplexGaussianMeasure 0 C₂) μ := by
    have hcomp := map_comp_properComplexGaussianMeasure (0 : ι₁ ⊕ ι₂ → ℂ) hC Sum.inr
    have hsub : C.submatrix Sum.inr Sum.inr = C₂ := by ext i j; simp [C]
    have hm : ((0 : ι₁ ⊕ ι₂ → ℂ) ∘ Sum.inr) = 0 := rfl
    rw [hsub, hm] at hcomp
    exact ⟨(Measurable.of_eval fun j ↦ measurable_pi_apply (Sum.inr j)).aemeasurable, hcomp⟩
  have hμ_ind : IndepFun (fun z : ι₁ ⊕ ι₂ → ℂ ↦ z ∘ Sum.inl)
      (fun z : ι₁ ⊕ ι₂ → ℂ ↦ z ∘ Sum.inr) μ := by
    let e : (ι₁ ⊕ ι₂) ⊕ (ι₁ ⊕ ι₂) ≃ (ι₁ ⊕ ι₁) ⊕ (ι₂ ⊕ ι₂) :=
      Equiv.sumSumSumComm ι₁ ι₂ ι₁ ι₂
    let S' : Matrix ((ι₁ ⊕ ι₁) ⊕ (ι₂ ⊕ ι₂)) ((ι₁ ⊕ ι₁) ⊕ (ι₂ ⊕ ι₂)) ℝ :=
      (complexGaussianRealCovariance C).submatrix e.symm e.symm
    have hS'_psd : S'.PosSemidef :=
      ((posSemidef_complexGaussianRealCovariance_iff C).2 hC).submatrix e.symm
    have hS'_zero : S'.submatrix Sum.inl Sum.inr = 0 := by
      ext a b
      cases a <;> cases b <;> simp [S', e, C]
    have hind_real := (indepFun_sumEquivProd_multivariateGaussian_iff
      (0 : EuclideanSpace ℝ ((ι₁ ⊕ ι₁) ⊕ (ι₂ ⊕ ι₂))) hS'_psd).2 hS'_zero
    have hmap_e : μ.map (fun z : ι₁ ⊕ ι₂ → ℂ ↦
          WithLp.toLp 2 (fun k : (ι₁ ⊕ ι₁) ⊕ (ι₂ ⊕ ι₂) ↦
            complexToRealEuclidean (ι₁ ⊕ ι₂) z (e.symm k))) =
        multivariateGaussian 0 S' := by
      have h1 := map_comp_multivariateGaussian
        (complexToRealEuclidean (ι₁ ⊕ ι₂) (0 : ι₁ ⊕ ι₂ → ℂ))
        ((posSemidef_complexGaussianRealCovariance_iff C).2 hC) e.symm
      have hm0 : (WithLp.toLp 2 fun k : (ι₁ ⊕ ι₁) ⊕ (ι₂ ⊕ ι₂) ↦
          complexToRealEuclidean (ι₁ ⊕ ι₂) (0 : ι₁ ⊕ ι₂ → ℂ) (e.symm k)) = 0 := by
        ext k; rcases k with (i | i) | (j | j) <;> simp [e]
      rw [hm0] at h1
      rw [← map_complexToRealEuclidean_properComplexGaussianMeasure,
        Measure.map_map (by fun_prop) (by fun_prop)] at h1
      exact h1
    have hcomp_blocks := hind_real.comp
      (by fun_prop : Measurable (fun x : EuclideanSpace ℝ (ι₁ ⊕ ι₁) ↦
        (complexToRealEuclidean ι₁).symm x))
      (by fun_prop : Measurable (fun y : EuclideanSpace ℝ (ι₂ ⊕ ι₂) ↦
        (complexToRealEuclidean ι₂).symm y))
    let proj : (ι₁ ⊕ ι₂ → ℂ) → EuclideanSpace ℝ ((ι₁ ⊕ ι₁) ⊕ (ι₂ ⊕ ι₂)) :=
      fun z ↦ WithLp.toLp 2 fun k ↦ complexToRealEuclidean (ι₁ ⊕ ι₂) z (e.symm k)
    have hproj_meas : Measurable proj := by fun_prop
    have hf1_meas : Measurable ((fun x : EuclideanSpace ℝ (ι₁ ⊕ ι₁) ↦
        (complexToRealEuclidean ι₁).symm x) ∘
        fun x : EuclideanSpace ℝ ((ι₁ ⊕ ι₁) ⊕ (ι₂ ⊕ ι₂)) ↦
          (EuclideanSpace.sumEquivProd x).1) := by fun_prop
    have hf2_meas : Measurable ((fun y : EuclideanSpace ℝ (ι₂ ⊕ ι₂) ↦
        (complexToRealEuclidean ι₂).symm y) ∘
        fun x : EuclideanSpace ℝ ((ι₁ ⊕ ι₁) ⊕ (ι₂ ⊕ ι₂)) ↦
          (EuclideanSpace.sumEquivProd x).2) := by fun_prop
    have hpull : IndepFun
        (((fun x : EuclideanSpace ℝ (ι₁ ⊕ ι₁) ↦ (complexToRealEuclidean ι₁).symm x) ∘
          fun x ↦ (EuclideanSpace.sumEquivProd x).1) ∘ proj)
        (((fun y : EuclideanSpace ℝ (ι₂ ⊕ ι₂) ↦ (complexToRealEuclidean ι₂).symm y) ∘
          fun x ↦ (EuclideanSpace.sumEquivProd x).2) ∘ proj)
        μ := by
      rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
      intro s t hs ht
      have h1 := ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp
        hcomp_blocks s t hs ht
      rw [← hmap_e, Measure.map_apply hproj_meas (hs.preimage hf1_meas),
        Measure.map_apply hproj_meas (ht.preimage hf2_meas),
        Measure.map_apply hproj_meas
          ((hs.preimage hf1_meas).inter (ht.preimage hf2_meas))] at h1
      simpa only [Set.preimage_inter, Set.preimage_comp] using h1
    refine hpull.congr (.of_forall fun z ↦ ?_) (.of_forall fun z ↦ ?_)
    · ext i
      apply Complex.ext <;> simp [proj, e]
    · ext j
      apply Complex.ext <;> simp [proj, e]
  have hprod_P := hind.hasLaw_prod hX hY
  have hprod_μ := hμ_ind.hasLaw_prod hμ_inl hμ_inr
  have hjoint : P.map (fun ω ↦ (X ω, Y ω)) =
      μ.map (fun z : ι₁ ⊕ ι₂ → ℂ ↦ (z ∘ Sum.inl, z ∘ Sum.inr)) :=
    hprod_P.map_eq.trans hprod_μ.map_eq.symm
  have helim_meas : Measurable (fun p : (ι₁ → ℂ) × (ι₂ → ℂ) ↦ Sum.elim p.1 p.2) := by
    refine Measurable.of_eval fun s ↦ ?_
    cases s with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr j => exact (measurable_pi_apply j).comp measurable_snd
  have hz_meas : Measurable (fun z : ι₁ ⊕ ι₂ → ℂ ↦ (z ∘ Sum.inl, z ∘ Sum.inr)) :=
    Measurable.prodMk
      (Measurable.of_eval fun i ↦ measurable_pi_apply (Sum.inl i))
      (Measurable.of_eval fun j ↦ measurable_pi_apply (Sum.inr j))
  have helim_id : (fun p : (ι₁ → ℂ) × (ι₂ → ℂ) ↦ Sum.elim p.1 p.2) ∘
      (fun z : ι₁ ⊕ ι₂ → ℂ ↦ (z ∘ Sum.inl, z ∘ Sum.inr)) = id := by
    funext z; ext s; cases s <;> rfl
  let f_xy : Ω → (ι₁ → ℂ) × (ι₂ → ℂ) := fun ω ↦ (X ω, Y ω)
  let g_elim : (ι₁ → ℂ) × (ι₂ → ℂ) → (ι₁ ⊕ ι₂ → ℂ) := fun p ↦ p.1 ⊕ᵥ p.2
  have hxy : AEMeasurable f_xy P := hX.aemeasurable.prodMk hY.aemeasurable
  refine ⟨helim_meas.aemeasurable.comp_aemeasurable hxy, ?_⟩
  change Measure.map (g_elim ∘ f_xy) P = _
  rw [Measure.map_congr (hxy.ae_eq_mk.fun_comp g_elim),
    ← Measure.map_map helim_meas hxy.measurable_mk,
    ← Measure.map_congr hxy.ae_eq_mk, hjoint, Measure.map_map helim_meas hz_meas,
    helim_id, Measure.map_id]

/-- Scalar complex linear combination of two independent isotropic proper complex Gaussian vectors
`X : Ω → ι₁ → ℂ` (variance `v₁`) and `Y : Ω → ι₂ → ℂ` (variance `v₂`) has `1 × 1` proper complex
Gaussian law with variance `v₁ * ∑ i, ‖a i‖ ^ 2 + v₂ * ∑ j, ‖b j‖ ^ 2`. -/
private lemma hasLaw_dotProduct_add_dotProduct_cscg
    {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ι₁ → ℂ} {Y : Ω → ι₂ → ℂ} {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (hX : HasLaw X (properComplexGaussianMeasure 0 (v₁ • (1 : Matrix ι₁ ι₁ ℂ))) P)
    (hY : HasLaw Y (properComplexGaussianMeasure 0 (v₂ • (1 : Matrix ι₂ ι₂ ℂ))) P)
    (hind : IndepFun X Y P) (a : ι₁ → ℂ) (b : ι₂ → ℂ) :
    HasLaw (fun ω (_ : Fin 1) ↦ a ⬝ᵥ X ω + b ⬝ᵥ Y ω)
      (properComplexGaussianMeasure 0
        (scalarCscgCov (v₁ * (∑ i : ι₁, ‖a i‖ ^ 2) + v₂ * (∑ j : ι₂, ‖b j‖ ^ 2)))) P := by
  have hC₁ : (v₁ • (1 : Matrix ι₁ ι₁ ℂ)).PosSemidef := Matrix.PosSemidef.one.smul hv₁
  have hC₂ : (v₂ • (1 : Matrix ι₂ ι₂ ℂ)).PosSemidef := Matrix.PosSemidef.one.smul hv₂
  have hZ := hasLaw_sumElim_properComplexGaussianMeasure hC₁ hC₂ hX hY hind
  let C : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ :=
    Matrix.fromBlocks (v₁ • (1 : Matrix ι₁ ι₁ ℂ)) 0 0 (v₂ • (1 : Matrix ι₂ ι₂ ℂ))
  have hC : C.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext x y
      cases x <;> cases y <;>
        simp [C, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, eq_comm,
          apply_ite (starRingEnd ℂ)]
    · intro z
      have hsplit : star z ⬝ᵥ (C *ᵥ z) =
          star (z ∘ Sum.inl) ⬝ᵥ ((v₁ • 1) *ᵥ (z ∘ Sum.inl)) +
            star (z ∘ Sum.inr) ⬝ᵥ ((v₂ • 1) *ᵥ (z ∘ Sum.inr)) := by
        simp only [C, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Pi.star_apply,
          Function.comp_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, add_zero, zero_add, Finset.mul_sum]
      rw [hsplit]
      exact add_nonneg (hC₁.dotProduct_mulVec_nonneg _) (hC₂.dotProduct_mulVec_nonneg _)
  let L : Matrix (Fin 1) (ι₁ ⊕ ι₂) ℂ := Matrix.of fun _ s ↦ Sum.elim a b s
  have haff := hZ.affine_properComplexGaussianMeasure hC L 0
  rw [Matrix.mulVec_zero, add_zero] at haff
  have hL_apply : ∀ ω, (fun _ : Fin 1 ↦ a ⬝ᵥ X ω + b ⬝ᵥ Y ω) =
      L *ᵥ Sum.elim (X ω) (Y ω) + 0 := by
    intro ω
    ext _
    simp [L, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hcov_eq : L * C * Lᴴ =
      scalarCscgCov (v₁ * (∑ i : ι₁, ‖a i‖ ^ 2) + v₂ * (∑ j : ι₂, ‖b j‖ ^ 2)) := by
    ext r c
    fin_cases r; fin_cases c
    simp only [L, C, scalarCscgCov, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add, RCLike.star_def]
    have hnorm1 : (∑ x : ι₁, (∑ x_1 : ι₁, a x_1 * (v₁ • if x_1 = x then (1 : ℂ) else 0)) *
        starRingEnd ℂ (a x)) = ((v₁ * ∑ i : ι₁, ‖a i‖ ^ 2 : ℝ) : ℂ) := by
      have hterm : ∀ x : ι₁,
          (∑ x_1 : ι₁, a x_1 * (v₁ • if x_1 = x then (1 : ℂ) else 0)) * starRingEnd ℂ (a x) =
            (v₁ : ℂ) * ((‖a x‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
        rw [Finset.sum_eq_single x]
        · simp only [↓reduceIte, mul_one, Complex.real_smul]
          have h1 : a x * starRingEnd ℂ (a x) = ((‖a x‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj']; norm_cast
          calc a x * (v₁ : ℂ) * starRingEnd ℂ (a x)
              = (v₁ : ℂ) * (a x * starRingEnd ℂ (a x)) := by ring
            _ = (v₁ : ℂ) * ((‖a x‖ ^ 2 : ℝ) : ℂ) := by rw [h1]
        · intro y _ hyx; simp [hyx]
        · intro hx; exact False.elim (hx (Finset.mem_univ x))
      simp_rw [hterm, ← Finset.mul_sum]
      push_cast
      rfl
    have hnorm2 : (∑ x : ι₂, (∑ x_1 : ι₂, b x_1 * (v₂ • if x_1 = x then (1 : ℂ) else 0)) *
        starRingEnd ℂ (b x)) = ((v₂ * ∑ j : ι₂, ‖b j‖ ^ 2 : ℝ) : ℂ) := by
      have hterm : ∀ x : ι₂,
          (∑ x_1 : ι₂, b x_1 * (v₂ • if x_1 = x then (1 : ℂ) else 0)) * starRingEnd ℂ (b x) =
            (v₂ : ℂ) * ((‖b x‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
        rw [Finset.sum_eq_single x]
        · simp only [↓reduceIte, mul_one, Complex.real_smul]
          have h1 : b x * starRingEnd ℂ (b x) = ((‖b x‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj']; norm_cast
          calc b x * (v₂ : ℂ) * starRingEnd ℂ (b x)
              = (v₂ : ℂ) * (b x * starRingEnd ℂ (b x)) := by ring
            _ = (v₂ : ℂ) * ((‖b x‖ ^ 2 : ℝ) : ℂ) := by rw [h1]
        · intro y _ hyx; simp [hyx]
        · intro hx; exact False.elim (hx (Finset.mem_univ x))
      simp_rw [hterm, ← Finset.mul_sum]
      push_cast
      rfl
    rw [hnorm1, hnorm2]
    push_cast
    ring
  rw [hcov_eq] at haff
  exact haff.congr (.of_forall hL_apply)

/-- **Proposition 1 (Small-Scale Normalized Cascaded Entry Law)**: if `h_nlos ~ 𝒞𝒩(0, I_M)` and
`H_nlos ~ 𝒞𝒩(0, I_{M × N_t})` are independent, then each entry `(m, n)` of
`smallRandCascaded κ h_nlos H_nlos ω_I ω_J` has law `𝒞𝒩(0, 2 κ / (κ + 1)^2)` for `κ ≥ 0`. -/
theorem hasLaw_smallRandCascaded_apply {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M N_t : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    {h_nlos : Ω → Fin M → ℂ} {H_nlos : Ω → (Fin M × Fin N_t) → ℂ}
    (hh : HasLaw h_nlos (properComplexGaussianMeasure 0 1) P)
    (hH : HasLaw H_nlos (properComplexGaussianMeasure 0 1) P)
    (hind : IndepFun h_nlos H_nlos P)
    (ω_I ω_J : EuclideanSpace ℝ (Fin 2)) (m : Fin M) (n : Fin N_t) :
    HasLaw (fun ω (_ : Fin 1) ↦
        smallRandCascaded κ (h_nlos ω)
          (Matrix.of fun i j ↦ H_nlos ω (i, j)) ω_I ω_J m n)
      (properComplexGaussianMeasure 0 (scalarCscgCov (2 * κ / (κ + 1) ^ 2))) P := by
  have hh1 : HasLaw h_nlos
      (properComplexGaussianMeasure 0 ((1 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ))) P := by
    simpa using hh
  have hH1 : HasLaw H_nlos
      (properComplexGaussianMeasure 0
        ((1 : ℝ) • (1 : Matrix (Fin M × Fin N_t) (Fin M × Fin N_t) ℂ))) P := by
    simpa using hH
  have hh_star := hasLaw_star_properComplexGaussianMeasure zero_le_one hh1
  have hind_star : IndepFun (fun ω ↦ star (h_nlos ω)) H_nlos P :=
    hind.comp continuous_star.measurable measurable_id
  let c_scale : ℂ := ((√κ / (κ + 1) : ℝ) : ℂ)
  let a : Fin M → ℂ := Pi.single m (c_scale * losChannelAI M N_t ω_I m n)
  let b : Fin M × Fin N_t → ℂ := Pi.single (m, n) (c_scale * star (losChannelIJ M ω_I ω_J m))
  have hcomb :=
    hasLaw_dotProduct_add_dotProduct_cscg zero_le_one zero_le_one hh_star hH1 hind_star a b
  have hvar : 1 * (∑ i : Fin M, ‖a i‖ ^ 2) + 1 * (∑ p : Fin M × Fin N_t, ‖b p‖ ^ 2) =
      2 * κ / (κ + 1) ^ 2 := by
    have hκ1 : (0 : ℝ) < κ + 1 := by linarith
    have hc_sq : ‖c_scale‖ ^ 2 = κ / (κ + 1) ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hκ1.le),
        div_pow, Real.sq_sqrt hκ]
    have ha_sum : (∑ i : Fin M, ‖a i‖ ^ 2) = κ / (κ + 1) ^ 2 := by
      rw [Finset.sum_eq_single m]
      · simp [a, hc_sq]
      · intro i _ him
        simp [a, Pi.single_eq_of_ne him]
      · intro hm
        exact False.elim (hm (Finset.mem_univ m))
    have hb_sum : (∑ p : Fin M × Fin N_t, ‖b p‖ ^ 2) = κ / (κ + 1) ^ 2 := by
      rw [Finset.sum_eq_single (m, n)]
      · simp [b, hc_sq]
      · intro p _ hpmn
        simp [b, Pi.single_eq_of_ne hpmn]
      · intro hmn
        exact False.elim (hmn (Finset.mem_univ (m, n)))
    rw [ha_sum, hb_sum]
    ring
  rw [hvar] at hcomb
  refine hcomb.congr (.of_forall fun ω ↦ ?_)
  ext _
  simp only [smallRandCascaded_def, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, Pi.star_apply, Matrix.of_apply, smul_eq_mul, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, dotProduct, a, b, c_scale]
  rw [Finset.sum_eq_single m, Finset.sum_eq_single (m, n)]
  · simp only [Pi.single_eq_same, RCLike.star_def]
    push_cast
    ring
  · intro p _ hpmn
    simp [Pi.single_eq_of_ne hpmn]
  · intro hmn
    exact False.elim (hmn (Finset.mem_univ (m, n)))
  · intro i _ him
    simp [Pi.single_eq_of_ne him]
  · intro hm
    exact False.elim (hm (Finset.mem_univ m))

/-- **Proposition 1 (Full Stage-1 Random Cascaded Entry Law, Eq. (3))**: each entry `(m, n)` of
`randCascaded L_AI L_IJ κ h_nlos H_nlos ω_I ω_J` has law `𝒞𝒩(0, 2 κ L_{AI} L_{IJ} / (κ + 1)^2)`
for `L_{AI}, L_{IJ}, κ ≥ 0`. -/
theorem hasLaw_randCascaded_apply {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M N_t : ℕ} {L_AI L_IJ κ : ℝ}
    (hL_AI : 0 ≤ L_AI) (hL_IJ : 0 ≤ L_IJ) (hκ : 0 ≤ κ)
    {h_nlos : Ω → Fin M → ℂ} {H_nlos : Ω → (Fin M × Fin N_t) → ℂ}
    (hh : HasLaw h_nlos (properComplexGaussianMeasure 0 1) P)
    (hH : HasLaw H_nlos (properComplexGaussianMeasure 0 1) P)
    (hind : IndepFun h_nlos H_nlos P)
    (ω_I ω_J : EuclideanSpace ℝ (Fin 2)) (m : Fin M) (n : Fin N_t) :
    HasLaw (fun ω (_ : Fin 1) ↦
        randCascaded L_AI L_IJ κ (h_nlos ω) (Matrix.of fun i j ↦ H_nlos ω (i, j)) ω_I ω_J m n)
      (properComplexGaussianMeasure 0
        (scalarCscgCov (2 * κ * L_AI * L_IJ / (κ + 1) ^ 2))) P := by
  have hsmall := hasLaw_smallRandCascaded_apply hκ hh hH hind ω_I ω_J m n
  let s : ℂ := (√(L_AI * L_IJ) : ℂ)
  let L : Matrix (Fin 1) (Fin 1) ℂ := s • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have haff := hsmall.affine_properComplexGaussianMeasure
    (posSemidef_scalarCscgCov (by positivity)) L 0
  rw [Matrix.mulVec_zero, add_zero] at haff
  have hcov : L * scalarCscgCov (2 * κ / (κ + 1) ^ 2) * Lᴴ =
      scalarCscgCov (2 * κ * L_AI * L_IJ / (κ + 1) ^ 2) := by
    ext r c
    fin_cases r; fin_cases c
    simp only [L, s, scalarCscgCov, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, smul_eq_mul, Finset.univ_unique, Finset.sum_singleton,
      ↓reduceIte, mul_one, RCLike.star_def]
    have h1 : (if (⟨0, Nat.zero_lt_one⟩ : Fin 1) = default then (1 : ℂ) else 0) = 1 := rfl
    rw [h1, mul_one, Complex.conj_ofReal]
    have hsq : (√(L_AI * L_IJ) : ℂ) * (√(L_AI * L_IJ) : ℂ) = ((L_AI * L_IJ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    calc (√(L_AI * L_IJ) : ℂ) * ((2 * κ / (κ + 1) ^ 2 : ℝ) : ℂ) * (√(L_AI * L_IJ) : ℂ)
        = ((2 * κ / (κ + 1) ^ 2 : ℝ) : ℂ) * ((√(L_AI * L_IJ) : ℂ) * (√(L_AI * L_IJ) : ℂ)) := by ring
      _ = ((2 * κ / (κ + 1) ^ 2 : ℝ) : ℂ) * ((L_AI * L_IJ : ℝ) : ℂ) := by rw [hsq]
      _ = ((2 * κ * L_AI * L_IJ / (κ + 1) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hcov] at haff
  refine haff.congr (.of_forall fun ω ↦ ?_)
  ext x
  fin_cases x
  dsimp only
  rw [randCascaded_eq_sqrt_mul_smallRandCascaded hL_AI hL_IJ hκ]
  simp [L, s, Matrix.mulVec, dotProduct]

/-- **Stage-2 Random Cascaded Entry Law (Section II.B, Eq. (4))**: after IRS deployment when
`H_AI` is known and `h_nlos ~ 𝒞𝒩(0, I_M)`, entry `(m, n)` of `diag(randChannelIJ^*) H_AI` has law
`𝒞𝒩(0, L_{IE} ‖H_AI m n‖^2 / (κ + 1))` (which equals `κ L_{AI} L_{IE} / (κ + 1)^2` when
`‖H_AI m n‖^2 = κ L_{AI} / (κ + 1)`). -/
theorem hasLaw_stageTwo_randCascaded_apply {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M N_t : ℕ} {L_IE κ : ℝ}
    (hL_IE : 0 ≤ L_IE) (hκ : 0 ≤ κ)
    {h_nlos : Ω → Fin M → ℂ} (hh : HasLaw h_nlos (properComplexGaussianMeasure 0 1) P)
    (H_AI : Matrix (Fin M) (Fin N_t) ℂ) (m : Fin M) (n : Fin N_t) :
    HasLaw (fun ω (_ : Fin 1) ↦
        (Matrix.diagonal (star (randChannelIJ L_IE κ (h_nlos ω))) * H_AI) m n)
      (properComplexGaussianMeasure 0
        (scalarCscgCov (L_IE * ‖H_AI m n‖ ^ 2 / (κ + 1)))) P := by
  have hh1 : HasLaw h_nlos
      (properComplexGaussianMeasure 0 ((1 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ))) P := by
    simpa using hh
  have hh_star := hasLaw_star_properComplexGaussianMeasure zero_le_one hh1
  let c_scale : ℂ := (√(L_IE / (κ + 1)) : ℂ)
  let L : Matrix (Fin 1) (Fin M) ℂ :=
    Matrix.of fun _ i ↦ (Pi.single m (c_scale * H_AI m n) : Fin M → ℂ) i
  have haff :=
    hh_star.affine_properComplexGaussianMeasure (Matrix.PosSemidef.one.smul zero_le_one) L 0
  rw [Matrix.mulVec_zero, add_zero] at haff
  have hκ1 : (0 : ℝ) < κ + 1 := by linarith
  have hcov : L * ((1 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ)) * Lᴴ =
      scalarCscgCov (L_IE * ‖H_AI m n‖ ^ 2 / (κ + 1)) := by
    ext r c
    fin_cases r; fin_cases c
    rw [one_smul, Matrix.mul_one]
    simp only [L, scalarCscgCov, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte, mul_one, RCLike.star_def]
    rw [Finset.sum_eq_single m]
    · simp only [Pi.single_eq_same, c_scale, map_mul, Complex.conj_ofReal]
      have hsq : (√(L_IE / (κ + 1)) : ℂ) * (√(L_IE / (κ + 1)) : ℂ) =
          ((L_IE / (κ + 1) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      have hnorm : H_AI m n * starRingEnd ℂ (H_AI m n) = ((‖H_AI m n‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj']
        norm_cast
      calc (√(L_IE / (κ + 1)) : ℂ) * H_AI m n *
            ((√(L_IE / (κ + 1)) : ℂ) * starRingEnd ℂ (H_AI m n))
          = ((√(L_IE / (κ + 1)) : ℂ) * (√(L_IE / (κ + 1)) : ℂ)) *
              (H_AI m n * starRingEnd ℂ (H_AI m n)) := by ring
        _ = ((L_IE / (κ + 1) : ℝ) : ℂ) * ((‖H_AI m n‖ ^ 2 : ℝ) : ℂ) := by rw [hsq, hnorm]
        _ = ((L_IE * ‖H_AI m n‖ ^ 2 / (κ + 1) : ℝ) : ℂ) := by push_cast; ring
    · intro i _ him
      simp [Pi.single_eq_of_ne him]
    · intro hm
      exact False.elim (hm (Finset.mem_univ m))
  rw [hcov] at haff
  refine haff.congr (.of_forall fun ω ↦ ?_)
  ext _
  dsimp only
  simp only [randChannelIJ_def, Matrix.mul_apply, Matrix.diagonal_apply, Pi.star_apply,
    Pi.smul_apply, Pi.add_apply, Pi.zero_apply, add_zero, Matrix.of_apply, smul_eq_mul, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, star_mul', RCLike.star_def,
    Complex.conj_ofReal, Matrix.mulVec, dotProduct, L, c_scale]
  rw [Finset.sum_eq_single m]
  · simp only [Pi.single_eq_same]; ring
  · intro i _ him
    simp [Pi.single_eq_of_ne him]
  · intro hm
    exact False.elim (hm (Finset.mem_univ m))

/-- **Exact Stage-2 Scalar Projection Law (Section II.B, Eq. (4))**: when `H_AI` is deterministic
and `h_nlos ~ 𝒞𝒩(0, I_M)`, for any `ϕ : Fin M → ℂ` and `f : Fin N_t → ℂ`, the Stage-2 random
projection `ϕ^H (diag(\widetilde{h}_{IE}^*) H_AI) f` has exact law
`𝒞𝒩(0, (L_{IE} / (κ + 1)) * ∑ m, ‖ϕ m‖^2 * ‖(H_AI *ᵥ f) m‖^2)`. -/
theorem hasLaw_proj_stageTwo_randCascaded_exact {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} {M N_t : ℕ} {L_IE κ : ℝ}
    (hL_IE : 0 ≤ L_IE) (hκ : 0 ≤ κ)
    {h_nlos : Ω → Fin M → ℂ} (hh : HasLaw h_nlos (properComplexGaussianMeasure 0 1) P_meas)
    (H_AI : Matrix (Fin M) (Fin N_t) ℂ) (ϕ : Fin M → ℂ) (f : Fin N_t → ℂ) :
    HasLaw (fun ω (_ : Fin 1) ↦
        star ϕ ⬝ᵥ ((Matrix.diagonal (star (randChannelIJ L_IE κ (h_nlos ω))) * H_AI) *ᵥ f))
      (properComplexGaussianMeasure 0
        (scalarCscgCov ((L_IE / (κ + 1)) * ∑ m : Fin M, ‖ϕ m‖ ^ 2 * ‖(H_AI *ᵥ f) m‖ ^ 2)))
      P_meas := by
  have hh1 : HasLaw h_nlos
      (properComplexGaussianMeasure 0 ((1 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ))) P_meas := by
    simpa using hh
  have hh_star := hasLaw_star_properComplexGaussianMeasure zero_le_one hh1
  let c_scale : ℂ := (√(L_IE / (κ + 1)) : ℂ)
  let L : Matrix (Fin 1) (Fin M) ℂ :=
    Matrix.of fun _ m ↦ c_scale * star (ϕ m) * (H_AI *ᵥ f) m
  have haff :=
    hh_star.affine_properComplexGaussianMeasure (Matrix.PosSemidef.one.smul zero_le_one) L 0
  rw [Matrix.mulVec_zero, add_zero] at haff
  have hκ1 : (0 : ℝ) < κ + 1 := by linarith
  have hcov : L * ((1 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ)) * Lᴴ =
      scalarCscgCov ((L_IE / (κ + 1)) * ∑ m : Fin M, ‖ϕ m‖ ^ 2 * ‖(H_AI *ᵥ f) m‖ ^ 2) := by
    ext r c
    fin_cases r; fin_cases c
    rw [one_smul, Matrix.mul_one]
    simp only [L, scalarCscgCov, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte, mul_one, RCLike.star_def,
      map_mul, starRingEnd_self_apply]
    have hterm : ∀ m : Fin M,
        c_scale * starRingEnd ℂ (ϕ m) * (H_AI *ᵥ f) m *
          (starRingEnd ℂ c_scale * ϕ m * starRingEnd ℂ ((H_AI *ᵥ f) m)) =
        ((L_IE / (κ + 1) : ℝ) : ℂ) * ((‖ϕ m‖ ^ 2 * ‖(H_AI *ᵥ f) m‖ ^ 2 : ℝ) : ℂ) := fun m ↦ by
      have hsq : c_scale * starRingEnd ℂ c_scale = ((L_IE / (κ + 1) : ℝ) : ℂ) := by
        dsimp [c_scale]
        rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      have h1 : ϕ m * starRingEnd ℂ (ϕ m) = ((‖ϕ m‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj']; norm_cast
      have h2 : (H_AI *ᵥ f) m * starRingEnd ℂ ((H_AI *ᵥ f) m) =
          ((‖(H_AI *ᵥ f) m‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj']; norm_cast
      calc c_scale * starRingEnd ℂ (ϕ m) * (H_AI *ᵥ f) m *
            (starRingEnd ℂ c_scale * ϕ m * starRingEnd ℂ ((H_AI *ᵥ f) m))
          = (c_scale * starRingEnd ℂ c_scale) * (ϕ m * starRingEnd ℂ (ϕ m)) *
              ((H_AI *ᵥ f) m * starRingEnd ℂ ((H_AI *ᵥ f) m)) := by ring
        _ = ((L_IE / (κ + 1) : ℝ) : ℂ) *
              ((‖ϕ m‖ ^ 2 * ‖(H_AI *ᵥ f) m‖ ^ 2 : ℝ) : ℂ) := by
              rw [hsq, h1, h2]; push_cast; ring
    simp_rw [hterm, ← Finset.mul_sum]
    push_cast
    rfl
  rw [hcov] at haff
  refine haff.congr (.of_forall fun ω ↦ ?_)
  ext _
  dsimp only
  rw [← Matrix.mulVec_mulVec]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  simp only [randChannelIJ_def, Matrix.mulVec, dotProduct, L, Matrix.of_apply, Pi.star_apply,
    Pi.smul_apply, Pi.add_apply, Pi.zero_apply, add_zero, smul_eq_mul, star_mul',
    RCLike.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [c_scale]
  ring

/-- **Proposition 2 (I.i.D. Entry Model Version)**: if the entries of
`G : Ω → Fin M × Fin N_t → ℂ` are i.i.d. `𝒞𝒩(0, v)` (`0 ≤ v`), `∀ m, ‖ϕ m‖ = 1`, and
`∑ n, ‖f n‖ ^ 2 = P`, then `ϕ^H G f` follows `𝒞𝒩(0, v * M * P)`. -/
theorem hasLaw_proj_iid_cscg {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {M N_t : ℕ} {v P : ℝ} (hv : 0 ≤ v)
    {G : Ω → (Fin M × Fin N_t) → ℂ}
    (hG : HasLaw G
      (properComplexGaussianMeasure 0 (v • (1 : Matrix (Fin M × Fin N_t) (Fin M × Fin N_t) ℂ)))
      P_meas)
    {ϕ : Fin M → ℂ} (hϕ : ∀ m, ‖ϕ m‖ = 1)
    {f : Fin N_t → ℂ} (hf : ∑ n : Fin N_t, ‖f n‖ ^ 2 = P) :
    HasLaw (fun ω (_ : Fin 1) ↦ star ϕ ⬝ᵥ (Matrix.of (fun m n ↦ G ω (m, n)) *ᵥ f))
      (properComplexGaussianMeasure 0 (scalarCscgCov (v * M * P))) P_meas := by
  let L : Matrix (Fin 1) (Fin M × Fin N_t) ℂ := Matrix.of fun _ p ↦ star (ϕ p.1) * f p.2
  have haff := hG.affine_properComplexGaussianMeasure (Matrix.PosSemidef.one.smul hv) L 0
  rw [Matrix.mulVec_zero, add_zero] at haff
  have hcov : L * (v • (1 : Matrix (Fin M × Fin N_t) (Fin M × Fin N_t) ℂ)) * Lᴴ =
      scalarCscgCov (v * M * P) := by
    ext r c
    fin_cases r; fin_cases c
    simp only [L, scalarCscgCov, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_one, ↓reduceIte, RCLike.star_def,
      map_mul, starRingEnd_self_apply]
    have hdiag : ∀ x : Fin M × Fin N_t,
        (∑ j : Fin M × Fin N_t, starRingEnd ℂ (ϕ j.1) * f j.2 *
          (v • if j = x then (1 : ℂ) else 0)) * (ϕ x.1 * starRingEnd ℂ (f x.2)) =
          (v : ℂ) * ((‖ϕ x.1‖ ^ 2 : ℝ) : ℂ) * ((‖f x.2‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte, mul_one, Complex.real_smul]
        have h1 : ϕ x.1 * starRingEnd ℂ (ϕ x.1) = ((‖ϕ x.1‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj']; norm_cast
        have h2 : f x.2 * starRingEnd ℂ (f x.2) = ((‖f x.2‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj']; norm_cast
        calc starRingEnd ℂ (ϕ x.1) * f x.2 * (v : ℂ) * (ϕ x.1 * starRingEnd ℂ (f x.2))
            = (v : ℂ) * (ϕ x.1 * starRingEnd ℂ (ϕ x.1)) * (f x.2 * starRingEnd ℂ (f x.2)) := by ring
          _ = (v : ℂ) * ((‖ϕ x.1‖ ^ 2 : ℝ) : ℂ) * ((‖f x.2‖ ^ 2 : ℝ) : ℂ) := by rw [h1, h2]
      · intro y _ hyx; simp [hyx]
      · intro hx; exact False.elim (hx (Finset.mem_univ x))
    simp only [hdiag, hϕ, one_pow, Complex.ofReal_one, mul_one]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hfC : (∑ n : Fin N_t, ((‖f n‖ ^ 2 : ℝ) : ℂ)) = (P : ℂ) := by
      rw [← Complex.ofReal_sum, hf]
    rw [hfC]
    push_cast
    ring
  rw [hcov] at haff
  refine haff.congr (.of_forall fun ω ↦ ?_)
  ext _
  simp only [L, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.star_apply, add_zero,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- **Proposition 2 (Exact Rician Rank-One LoS Distribution)**: under the physical Rician
cascaded model `randCascaded L_AI L_IJ κ h_nlos H_nlos ω_I ω_J` with independent
`h_nlos ~ 𝒞𝒩(0, I_M)` and `H_nlos ~ 𝒞𝒩(0, I_{M × N_t})` and unit-modulus IRS phases
`∀ m, ‖ϕ m‖ = 1`, `ϕ^H \widetilde{G}_{AJ} f` follows
`𝒞𝒩(0, (κ L_{AI} L_{IJ} M / (κ + 1)^2) * (∑ n, ‖f n‖^2 + ‖α_A(φ_{AI})^H f‖^2))`. -/
theorem hasLaw_proj_randCascaded_exact {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] {M N_t : ℕ} {L_AI L_IJ κ : ℝ}
    (hL_AI : 0 ≤ L_AI) (hL_IJ : 0 ≤ L_IJ) (hκ : 0 ≤ κ)
    {h_nlos : Ω → Fin M → ℂ} {H_nlos : Ω → (Fin M × Fin N_t) → ℂ}
    (hh : HasLaw h_nlos (properComplexGaussianMeasure 0 1) P_meas)
    (hH : HasLaw H_nlos (properComplexGaussianMeasure 0 1) P_meas)
    (hind : IndepFun h_nlos H_nlos P_meas)
    (ω_I ω_J : EuclideanSpace ℝ (Fin 2))
    {ϕ : Fin M → ℂ} (hϕ : ∀ m, ‖ϕ m‖ = 1) (f : Fin N_t → ℂ) :
    HasLaw (fun ω (_ : Fin 1) ↦
        star ϕ ⬝ᵥ (randCascaded L_AI L_IJ κ (h_nlos ω)
          (Matrix.of fun m n ↦ H_nlos ω (m, n)) ω_I ω_J *ᵥ f))
      (properComplexGaussianMeasure 0
        (scalarCscgCov (κ * L_AI * L_IJ * M / (κ + 1) ^ 2 *
          ((∑ n : Fin N_t, ‖f n‖ ^ 2) +
            ‖star (ulaResponse N_t (cosAod 0 ω_I)) ⬝ᵥ f‖ ^ 2)))) P_meas := by
  have hh1 : HasLaw h_nlos
      (properComplexGaussianMeasure 0 ((1 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ))) P_meas := by
    simpa using hh
  have hH1 : HasLaw H_nlos
      (properComplexGaussianMeasure 0
        ((1 : ℝ) • (1 : Matrix (Fin M × Fin N_t) (Fin M × Fin N_t) ℂ))) P_meas := by
    simpa using hH
  have hh_star := hasLaw_star_properComplexGaussianMeasure zero_le_one hh1
  have hind_star : IndepFun (fun ω ↦ star (h_nlos ω)) H_nlos P_meas :=
    hind.comp continuous_star.measurable measurable_id
  let c1 : ℂ := (√(L_IJ / (κ + 1)) * √(κ * L_AI / (κ + 1)) : ℂ)
  let c2 : ℂ := (√(κ * L_IJ / (κ + 1)) * √(L_AI / (κ + 1)) : ℂ)
  let s_los : ℂ := star (ulaResponse N_t (cosAod 0 ω_I)) ⬝ᵥ f
  let a : Fin M → ℂ := fun m ↦ c1 * star (ϕ m) * ulaResponse M (-cosAod 0 ω_I) m * s_los
  let b : Fin M × Fin N_t → ℂ :=
    fun p ↦ c2 * star (ϕ p.1) * star (losChannelIJ M ω_I ω_J p.1) * f p.2
  have hcomb :=
    hasLaw_dotProduct_add_dotProduct_cscg zero_le_one zero_le_one hh_star hH1 hind_star a b
  have hκ1 : (0 : ℝ) < κ + 1 := by linarith
  have hc_norm : ‖c1‖ ^ 2 = κ * L_AI * L_IJ / (κ + 1) ^ 2 := by
    simp only [c1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (div_nonneg hL_IJ hκ1.le),
      Real.sq_sqrt (div_nonneg (mul_nonneg hκ hL_AI) hκ1.le)]
    field_simp [hκ1.ne']
  have hc2_norm : ‖c2‖ ^ 2 = κ * L_AI * L_IJ / (κ + 1) ^ 2 := by
    simp only [c2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (div_nonneg (mul_nonneg hκ hL_IJ) hκ1.le),
      Real.sq_sqrt (div_nonneg hL_AI hκ1.le)]
    field_simp [hκ1.ne']
  have hvar : 1 * (∑ m : Fin M, ‖a m‖ ^ 2) + 1 * (∑ p : Fin M × Fin N_t, ‖b p‖ ^ 2) =
      κ * L_AI * L_IJ * M / (κ + 1) ^ 2 *
        ((∑ n : Fin N_t, ‖f n‖ ^ 2) + ‖star (ulaResponse N_t (cosAod 0 ω_I)) ⬝ᵥ f‖ ^ 2) := by
    have ha_sum : (∑ m : Fin M, ‖a m‖ ^ 2) =
        κ * L_AI * L_IJ * M / (κ + 1) ^ 2 * ‖s_los‖ ^ 2 := by
      have hterm : ∀ m : Fin M, ‖a m‖ ^ 2 = (κ * L_AI * L_IJ / (κ + 1) ^ 2) * ‖s_los‖ ^ 2 := by
        intro m
        simp only [a, norm_mul, norm_star, hϕ m, norm_ulaResponse_apply, mul_one, mul_pow, hc_norm]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hb_sum : (∑ p : Fin M × Fin N_t, ‖b p‖ ^ 2) =
        κ * L_AI * L_IJ * M / (κ + 1) ^ 2 * (∑ n : Fin N_t, ‖f n‖ ^ 2) := by
      rw [Fintype.sum_prod_type]
      have hterm : ∀ (m : Fin M) (n : Fin N_t),
          ‖b (m, n)‖ ^ 2 = (κ * L_AI * L_IJ / (κ + 1) ^ 2) * ‖f n‖ ^ 2 := by
        intro m n
        simp only [b, norm_mul, norm_star, hϕ m, norm_losChannelIJ_apply, mul_one, mul_pow,
          hc2_norm]
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    rw [ha_sum, hb_sum]
    dsimp [s_los]
    ring
  rw [hvar] at hcomb
  refine hcomb.congr (.of_forall fun ω ↦ ?_)
  ext _
  simp only [randCascaded_def, detChannelIJ_def, randChannelIJ_def, detChannelAI_def,
    randChannelAI_def, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, Matrix.of_apply, Pi.star_apply, Pi.smul_apply,
    smul_eq_mul, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    star_mul', RCLike.star_def, Complex.conj_ofReal, Fintype.sum_prod_type, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [a, b, c1, c2, s_los, losChannelAI_def, dotProduct, Pi.star_apply,
    RCLike.star_def, Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- **Single-Antenna Alice Specialization (`N_t = 1`)**: when `N_t = 1` and `‖f 0‖ ^ 2 = P`,
`‖α_A(φ_{AI})^H f‖ ^ 2 = P`, so `hasLaw_proj_randCascaded_exact` recovers the exact variance
`2 * κ * L_{AI} * L_{IJ} * M * P / (κ + 1)^2` of Proposition 2. -/
theorem hasLaw_proj_randCascaded_single_antenna {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] {M : ℕ} {L_AI L_IJ κ P : ℝ}
    (hL_AI : 0 ≤ L_AI) (hL_IJ : 0 ≤ L_IJ) (hκ : 0 ≤ κ)
    {h_nlos : Ω → Fin M → ℂ} {H_nlos : Ω → (Fin M × Fin 1) → ℂ}
    (hh : HasLaw h_nlos (properComplexGaussianMeasure 0 1) P_meas)
    (hH : HasLaw H_nlos (properComplexGaussianMeasure 0 1) P_meas)
    (hind : IndepFun h_nlos H_nlos P_meas)
    (ω_I ω_J : EuclideanSpace ℝ (Fin 2))
    {ϕ : Fin M → ℂ} (hϕ : ∀ m, ‖ϕ m‖ = 1)
    {f : Fin 1 → ℂ} (hf : ‖f 0‖ ^ 2 = P) :
    HasLaw (fun ω (_ : Fin 1) ↦
        star ϕ ⬝ᵥ (randCascaded L_AI L_IJ κ (h_nlos ω)
          (Matrix.of fun m n ↦ H_nlos ω (m, n)) ω_I ω_J *ᵥ f))
      (properComplexGaussianMeasure 0
        (scalarCscgCov (2 * κ * L_AI * L_IJ * M * P / (κ + 1) ^ 2))) P_meas := by
  have hexact := hasLaw_proj_randCascaded_exact hL_AI hL_IJ hκ hh hH hind ω_I ω_J hϕ f
  have hvar : κ * L_AI * L_IJ * M / (κ + 1) ^ 2 *
      ((∑ n : Fin 1, ‖f n‖ ^ 2) + ‖star (ulaResponse 1 (cosAod 0 ω_I)) ⬝ᵥ f‖ ^ 2) =
      2 * κ * L_AI * L_IJ * M * P / (κ + 1) ^ 2 := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, dotProduct,
      Pi.star_apply, norm_mul, norm_star, norm_ulaResponse_apply, one_mul, hf]
    ring
  rwa [hvar] at hexact

end CascadedGaussianLaws

/-! ### 3. Deterministic LoS Bounds, LoS Alignment, and Propositions 3–5 -/

section PropositionsThreeToFive

/-- LoS-aligned transmit beamformer `f^* = √(P / N_t) α_A(φ_{AI})` (Appendix D, line 857). -/
noncomputable def losAlignedBeamformer (N_t : ℕ) (P : ℝ)
    (ω_I : EuclideanSpace ℝ (Fin 2)) : Fin N_t → ℂ :=
  (√(P / N_t) : ℂ) • ulaResponse N_t (cosAod 0 ω_I)

/-- Definitional unfolding of `losAlignedBeamformer`. -/
theorem losAlignedBeamformer_def (N_t : ℕ) (P : ℝ) (ω_I : EuclideanSpace ℝ (Fin 2)) :
    losAlignedBeamformer N_t P ω_I = (√(P / N_t) : ℂ) • ulaResponse N_t (cosAod 0 ω_I) := by
  rfl

/-- LoS-aligned IRS phase shift vector `ϕ^* = diag(α_I(φ_{IJ})^*) α_I(θ_{AI})` (Appendix D,
lines 857–858, with conjugation matching `cascadedChannel = diag(h_{IJ}^*) H_{AI}`). -/
noncomputable def losAlignedPhase (M : ℕ)
    (ω_I ω_J : EuclideanSpace ℝ (Fin 2)) : Fin M → ℂ :=
  fun m ↦ star (losChannelIJ M ω_I ω_J m) * ulaResponse M (-cosAod 0 ω_I) m

/-- Definitional unfolding of `losAlignedPhase`. -/
theorem losAlignedPhase_def (M : ℕ) (ω_I ω_J : EuclideanSpace ℝ (Fin 2)) (m : Fin M) :
    losAlignedPhase M ω_I ω_J m =
      star (losChannelIJ M ω_I ω_J m) * ulaResponse M (-cosAod 0 ω_I) m := by rfl

/-- Every entry of `losAlignedPhase` has unit modulus. -/
@[simp]
theorem norm_losAlignedPhase_apply (M : ℕ) (ω_I ω_J : EuclideanSpace ℝ (Fin 2)) (m : Fin M) :
    ‖losAlignedPhase M ω_I ω_J m‖ = 1 := by
  simp [losAlignedPhase]

/-- Squared Euclidean norm of `losAlignedBeamformer N_t P ω_I` equals `P` for `N_t ≥ 1` and `P ≥ 0`.
-/
theorem sum_norm_sq_losAlignedBeamformer {N_t : ℕ} (hNt : 0 < N_t) {P : ℝ} (hP : 0 ≤ P)
    (ω_I : EuclideanSpace ℝ (Fin 2)) :
    (∑ n : Fin N_t, ‖losAlignedBeamformer N_t P ω_I n‖ ^ 2) = P := by
  have hNt_pos : (0 : ℝ) < N_t := Nat.cast_pos.mpr hNt
  simp only [losAlignedBeamformer, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_ulaResponse_apply, mul_one,
    Real.sq_sqrt (div_nonneg hP hNt_pos.le), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hNt_pos.ne']

/-- **Stage-2 Variance Amplification at LoS-Aligned Beamforming (`N_t`-Fold Factor vs. Eq. (4))**:
when `H_AI = detChannelAI M N_t L_AI κ ω_I` (so every entry `(m, n)` of
`diag(\widetilde{h}_{IE}^*) H_AI` individually has law `𝒞𝒩(0, κ L_{AI} L_{IE} / (κ + 1)^2)`),
for any unit-modulus `ϕ` and `f = losAlignedBeamformer N_t P ω_I` (`N_t ≥ 1`), the Stage-2
random projection `ϕ^H (diag(\widetilde{h}_{IE}^*) H_AI) f` has exact variance
`N_t * (κ L_{AI} L_{IE} M P / (κ + 1)^2)` — `N_t` times larger than the variance
`κ L_{AI} L_{IE} M P / (κ + 1)^2` predicted by the i.i.d. `M × N_t` model of eqs. (4) and (25). -/
theorem hasLaw_proj_stageTwo_detAI_losAligned {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} {M N_t : ℕ} (hNt : 0 < N_t) {L_AI L_IE κ P : ℝ}
    (hL_AI : 0 ≤ L_AI) (hL_IE : 0 ≤ L_IE) (hκ : 0 ≤ κ) (hP : 0 ≤ P)
    {h_nlos : Ω → Fin M → ℂ} (hh : HasLaw h_nlos (properComplexGaussianMeasure 0 1) P_meas)
    (ω_I : EuclideanSpace ℝ (Fin 2))
    {ϕ : Fin M → ℂ} (hϕ : ∀ m, ‖ϕ m‖ = 1) :
    HasLaw (fun ω (_ : Fin 1) ↦
        star ϕ ⬝ᵥ ((Matrix.diagonal (star (randChannelIJ L_IE κ (h_nlos ω))) *
          detChannelAI M N_t L_AI κ ω_I) *ᵥ losAlignedBeamformer N_t P ω_I))
      (properComplexGaussianMeasure 0
        (scalarCscgCov ((N_t : ℝ) * (κ * L_AI * L_IE * (M : ℝ) * P / (κ + 1) ^ 2))))
      P_meas := by
  have hexact := hasLaw_proj_stageTwo_randCascaded_exact hL_IE hκ hh
    (detChannelAI M N_t L_AI κ ω_I) ϕ (losAlignedBeamformer N_t P ω_I)
  have hNt_pos : (0 : ℝ) < N_t := Nat.cast_pos.mpr hNt
  have hκ1 : (0 : ℝ) < κ + 1 := by linarith
  have hrow : ∀ m : Fin M,
      ‖(detChannelAI M N_t L_AI κ ω_I *ᵥ losAlignedBeamformer N_t P ω_I) m‖ ^ 2 =
        (N_t : ℝ) * (κ * L_AI / (κ + 1)) * P := fun m ↦ by
    have hmul : (detChannelAI M N_t L_AI κ ω_I *ᵥ losAlignedBeamformer N_t P ω_I) m =
        (√(κ * L_AI / (κ + 1)) : ℂ) * ulaResponse M (-cosAod 0 ω_I) m *
          ((√(P / N_t) : ℂ) * (N_t : ℂ)) := by
      simp only [detChannelAI_def, losChannelAI_def, losAlignedBeamformer, Matrix.mulVec,
        dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
      have hsum : (∑ n : Fin N_t, star (ulaResponse N_t (cosAod 0 ω_I) n) *
          ulaResponse N_t (cosAod 0 ω_I) n) = (N_t : ℂ) :=
        star_dotProduct_ulaResponse_self N_t (cosAod 0 ω_I)
      have hrew : (∑ x : Fin N_t, (√(κ * L_AI / (κ + 1)) : ℂ) *
              (ulaResponse M (-cosAod 0 ω_I) m * star (ulaResponse N_t (cosAod 0 ω_I) x)) *
              ((√(P / (N_t : ℝ)) : ℂ) * ulaResponse N_t (cosAod 0 ω_I) x)) =
          ((√(κ * L_AI / (κ + 1)) : ℂ) * ulaResponse M (-cosAod 0 ω_I) m *
              (√(P / (N_t : ℝ)) : ℂ)) *
            (∑ x : Fin N_t, star (ulaResponse N_t (cosAod 0 ω_I) x) *
              ulaResponse N_t (cosAod 0 ω_I) x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        ring
      rw [hrew, hsum]
      ring
    rw [hmul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_natCast, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_ulaResponse_apply, mul_one]
    calc (√(κ * L_AI / (κ + 1)) * (√(P / (N_t : ℝ)) * (N_t : ℝ))) ^ 2
        = √(κ * L_AI / (κ + 1)) ^ 2 * (√(P / (N_t : ℝ)) ^ 2 * (N_t : ℝ) ^ 2) := by ring
      _ = (κ * L_AI / (κ + 1)) * ((P / (N_t : ℝ)) * (N_t : ℝ) ^ 2) := by
            rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (div_nonneg hP hNt_pos.le)]
      _ = (N_t : ℝ) * (κ * L_AI / (κ + 1)) * P := by field_simp [hNt_pos.ne']
  have hvar : (L_IE / (κ + 1)) *
        (∑ m : Fin M, ‖ϕ m‖ ^ 2 *
          ‖(detChannelAI M N_t L_AI κ ω_I *ᵥ losAlignedBeamformer N_t P ω_I) m‖ ^ 2) =
      (N_t : ℝ) * (κ * L_AI * L_IE * (M : ℝ) * P / (κ + 1) ^ 2) := by
    simp_rw [hϕ, one_pow, one_mul, hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hκ1.ne']
  rwa [hvar] at hexact

/-- **Universal Deterministic LoS Upper Bound (Appendix C, step (d))**: for all `L_{AI}, L_{IJ},
κ, P ≥ 0`, any unit-modulus `ϕ`, and any `f` with `∑ n, ‖f n‖ ^ 2 ≤ P`,
`‖ϕ^H \overline{G}_{AJ} f‖ ≤ κ M √(L_{AI} L_{IJ} N_t P) / (κ + 1)`. -/
theorem norm_proj_detCascaded_le {M N_t : ℕ} {L_AI L_IJ κ P : ℝ}
    (hL_AI : 0 ≤ L_AI) (hL_IJ : 0 ≤ L_IJ) (hκ : 0 ≤ κ)
    (ω_I ω_J : EuclideanSpace ℝ (Fin 2))
    {ϕ : Fin M → ℂ} (hϕ : ∀ m, ‖ϕ m‖ = 1)
    {f : Fin N_t → ℂ} (hf : ∑ n : Fin N_t, ‖f n‖ ^ 2 ≤ P) :
    ‖star ϕ ⬝ᵥ (detCascaded M N_t L_AI L_IJ κ ω_I ω_J *ᵥ f)‖ ≤
      κ * (M : ℝ) * √(L_AI * L_IJ * (N_t : ℝ) * P) / (κ + 1) := by
  have hκ1 : (0 : ℝ) < κ + 1 := by linarith
  have hfact : star ϕ ⬝ᵥ (detCascaded M N_t L_AI L_IJ κ ω_I ω_J *ᵥ f) =
      ((√(κ * L_IJ / (κ + 1)) * √(κ * L_AI / (κ + 1)) : ℝ) : ℂ) *
        (∑ m : Fin M, star (ϕ m) * star (losChannelIJ M ω_I ω_J m) *
          ulaResponse M (-cosAod 0 ω_I) m) *
        (star (ulaResponse N_t (cosAod 0 ω_I)) ⬝ᵥ f) := by
    simp only [detCascaded_def, detChannelIJ_def, detChannelAI_def, losChannelAI_def,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      Pi.star_apply, Pi.smul_apply, smul_eq_mul, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, star_mul', RCLike.star_def, Complex.conj_ofReal,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun (n : Fin N_t) _ ↦ Finset.sum_congr rfl fun (m : Fin M) _ ↦ ?_
    rw [Complex.ofReal_mul]
    ring
  rw [hfact, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hscale : √(κ * L_IJ / (κ + 1)) * √(κ * L_AI / (κ + 1)) =
      κ * √(L_AI * L_IJ) / (κ + 1) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), div_mul_div_comm,
      Real.mul_self_sqrt hκ1.le, ← Real.sqrt_mul (by positivity),
      show κ * L_IJ * (κ * L_AI) = κ ^ 2 * (L_AI * L_IJ) by ring,
      Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ]
  have hsum_M : ‖∑ m : Fin M, star (ϕ m) * star (losChannelIJ M ω_I ω_J m) *
      ulaResponse M (-cosAod 0 ω_I) m‖ ≤ (M : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ m : Fin M, ‖star (ϕ m) * star (losChannelIJ M ω_I ω_J m) *
        ulaResponse M (-cosAod 0 ω_I) m‖ = 1 := fun m ↦ by
      simp [hϕ m]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact le_rfl
  have hcs_N : ‖star (ulaResponse N_t (cosAod 0 ω_I)) ⬝ᵥ f‖ ≤ √((N_t : ℝ) * P) := by
    have hsq : ‖star (ulaResponse N_t (cosAod 0 ω_I)) ⬝ᵥ f‖ ^ 2 ≤ (N_t : ℝ) * P := by
      have h1 : ‖∑ n : Fin N_t, star (ulaResponse N_t (cosAod 0 ω_I) n) * f n‖ ≤
          ∑ n : Fin N_t, ‖ulaResponse N_t (cosAod 0 ω_I) n‖ * ‖f n‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
        rw [norm_mul, norm_star]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N_t))
        (fun n ↦ ‖ulaResponse N_t (cosAod 0 ω_I) n‖) (fun n ↦ ‖f n‖)
      rw [sum_norm_sq_ulaResponse] at h2
      have h3 : (∑ n : Fin N_t, ‖ulaResponse N_t (cosAod 0 ω_I) n‖ * ‖f n‖) ^ 2 ≤
          (N_t : ℝ) * P :=
        h2.trans (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg N_t))
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h3
    calc ‖star (ulaResponse N_t (cosAod 0 ω_I)) ⬝ᵥ f‖
        = √(‖star (ulaResponse N_t (cosAod 0 ω_I)) ⬝ᵥ f‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √((N_t : ℝ) * P) := Real.sqrt_le_sqrt hsq
  calc √(κ * L_IJ / (κ + 1)) * √(κ * L_AI / (κ + 1)) *
        ‖∑ m : Fin M, star (ϕ m) * star (losChannelIJ M ω_I ω_J m) *
          ulaResponse M (-cosAod 0 ω_I) m‖ *
        ‖star (ulaResponse N_t (cosAod 0 ω_I)) ⬝ᵥ f‖
      ≤ (κ * √(L_AI * L_IJ) / (κ + 1)) * (M : ℝ) * √((N_t : ℝ) * P) := by
        rw [hscale]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsum_M (by positivity)) hcs_N
          (norm_nonneg _) (by positivity)
    _ = κ * (M : ℝ) * √(L_AI * L_IJ * (N_t : ℝ) * P) / (κ + 1) := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
        congr 1
        rw [mul_assoc κ, mul_comm (√(L_AI * L_IJ)), ← mul_assoc κ, mul_assoc (κ * M),
          ← Real.sqrt_mul (by positivity)]
        ring_nf

/-- **Attainment of LoS Bound**: at `(losAlignedBeamformer N_t P ω_I, losAlignedPhase M ω_I ω_J)`
with `N_t ≥ 1` and `P ≥ 0`, the deterministic LoS projection achieves the upper bound of
`norm_proj_detCascaded_le` with exact equality. -/
theorem norm_proj_detCascaded_losAligned {M N_t : ℕ} (hNt : 0 < N_t) {L_AI L_IJ κ P : ℝ}
    (hL_AI : 0 ≤ L_AI) (hL_IJ : 0 ≤ L_IJ) (hκ : 0 ≤ κ) (hP : 0 ≤ P)
    (ω_I ω_J : EuclideanSpace ℝ (Fin 2)) :
    ‖star (losAlignedPhase M ω_I ω_J) ⬝ᵥ
        (detCascaded M N_t L_AI L_IJ κ ω_I ω_J *ᵥ losAlignedBeamformer N_t P ω_I)‖ =
      κ * (M : ℝ) * √(L_AI * L_IJ * (N_t : ℝ) * P) / (κ + 1) := by
  have hκ1 : (0 : ℝ) < κ + 1 := by linarith
  have hNt_pos : (0 : ℝ) < N_t := Nat.cast_pos.mpr hNt
  have hfact : star (losAlignedPhase M ω_I ω_J) ⬝ᵥ
        (detCascaded M N_t L_AI L_IJ κ ω_I ω_J *ᵥ losAlignedBeamformer N_t P ω_I) =
      ((√(κ * L_IJ / (κ + 1)) * √(κ * L_AI / (κ + 1)) : ℝ) : ℂ) *
        (∑ m : Fin M, star (losAlignedPhase M ω_I ω_J m) * star (losChannelIJ M ω_I ω_J m) *
          ulaResponse M (-cosAod 0 ω_I) m) *
        (star (ulaResponse N_t (cosAod 0 ω_I)) ⬝ᵥ losAlignedBeamformer N_t P ω_I) := by
    simp only [detCascaded_def, detChannelIJ_def, detChannelAI_def, losChannelAI_def,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      Pi.star_apply, Pi.smul_apply, smul_eq_mul, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, star_mul', RCLike.star_def, Complex.conj_ofReal,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun (n : Fin N_t) _ ↦ Finset.sum_congr rfl fun (m : Fin M) _ ↦ ?_
    rw [Complex.ofReal_mul]
    ring
  have hsum_M : (∑ m : Fin M, star (losAlignedPhase M ω_I ω_J m) *
      star (losChannelIJ M ω_I ω_J m) * ulaResponse M (-cosAod 0 ω_I) m) = (M : ℂ) := by
    have hterm : ∀ m : Fin M, star (losAlignedPhase M ω_I ω_J m) *
        star (losChannelIJ M ω_I ω_J m) * ulaResponse M (-cosAod 0 ω_I) m = 1 := fun m ↦ by
      simp only [losAlignedPhase, star_mul', RCLike.star_def, starRingEnd_self_apply]
      have h1 : losChannelIJ M ω_I ω_J m * starRingEnd ℂ (losChannelIJ M ω_I ω_J m) = 1 := by
        rw [Complex.mul_conj', norm_losChannelIJ_apply]; norm_num
      have h2 : starRingEnd ℂ (ulaResponse M (-cosAod 0 ω_I) m) *
          ulaResponse M (-cosAod 0 ω_I) m = 1 := by
        rw [Complex.conj_mul', norm_ulaResponse_apply]; norm_num
      calc losChannelIJ M ω_I ω_J m * starRingEnd ℂ (ulaResponse M (-cosAod 0 ω_I) m) *
            starRingEnd ℂ (losChannelIJ M ω_I ω_J m) * ulaResponse M (-cosAod 0 ω_I) m
          = (losChannelIJ M ω_I ω_J m * starRingEnd ℂ (losChannelIJ M ω_I ω_J m)) *
              (starRingEnd ℂ (ulaResponse M (-cosAod 0 ω_I) m) *
                ulaResponse M (-cosAod 0 ω_I) m) := by ring
        _ = 1 := by rw [h1, h2, mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hdot_N : star (ulaResponse N_t (cosAod 0 ω_I)) ⬝ᵥ losAlignedBeamformer N_t P ω_I =
      ((√(P / N_t) * (N_t : ℝ) : ℝ) : ℂ) := by
    simp only [losAlignedBeamformer, dotProduct_smul, star_dotProduct_ulaResponse_self, smul_eq_mul]
    push_cast
    ring
  rw [hfact, hsum_M, hdot_N, norm_mul, norm_mul, Complex.norm_real, Complex.norm_natCast,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), div_mul_div_comm,
    Real.mul_self_sqrt hκ1.le, ← Real.sqrt_mul (by positivity),
    show κ * L_IJ * (κ * L_AI) = κ ^ 2 * (L_AI * L_IJ) by ring,
    Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ,
    Real.sqrt_div hP, div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr 1
  have hsqrt_ne : √(N_t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNt_pos).ne'
  have hdiv_sqrt : √P / √(N_t : ℝ) * (N_t : ℝ) = √((N_t : ℝ) * P) := by
    have hcancel : √P / √(N_t : ℝ) * (√(N_t : ℝ) * √(N_t : ℝ)) = √(N_t : ℝ) * √P := by
      field_simp [hsqrt_ne]
    calc √P / √(N_t : ℝ) * (N_t : ℝ)
        = √P / √(N_t : ℝ) * (√(N_t : ℝ) * √(N_t : ℝ)) := by
            rw [Real.mul_self_sqrt hNt_pos.le]
      _ = √(N_t : ℝ) * √P := hcancel
      _ = √((N_t : ℝ) * P) := (Real.sqrt_mul hNt_pos.le P).symm
  calc κ * √(L_AI * L_IJ) * (M : ℝ) * (√P / √(N_t : ℝ) * (N_t : ℝ))
      = κ * (M : ℝ) * (√(L_AI * L_IJ) * √((N_t : ℝ) * P)) := by rw [hdiv_sqrt]; ring
    _ = κ * (M : ℝ) * √(L_AI * L_IJ * (N_t : ℝ) * P) := by
        rw [← Real.sqrt_mul (by positivity)]
        ring_nf

/-- **Proposition 3 (Universal Upper Bound on Eve's Interception Probability, Eq. (12))**:
under the linearized cascaded channel `G_AE = \overline{G}_{AE} + \widetilde{G}_{AE}` with
`L_{AI}, L_{IE}, κ, P, σ^2 > 0`, for ALL unit-modulus `ϕ` and ALL `f` with `∑ n, ‖f n‖ ^ 2 ≤ P`,
`P{C_E ≥ R_E}` is upper-bounded by the location-only quantile event probability. -/
theorem measureReal_eve_outage_le {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] {M N_t : ℕ}
    {L_AI L_IE κ P σ_sq R_E : ℝ}
    (hL_AI : 0 < L_AI) (hL_IE : 0 < L_IE) (hκ : 0 ≤ κ) (hσ : 0 < σ_sq)
    (h_nlos : Ω → Fin M → ℂ) (H_nlos : Ω → Matrix (Fin M) (Fin N_t) ℂ)
    (ω_I ω_E : EuclideanSpace ℝ (Fin 2))
    {ϕ : Fin M → ℂ} (hϕ : ∀ m, ‖ϕ m‖ = 1)
    {f : Fin N_t → ℂ} (hf : ∑ n : Fin N_t, ‖f n‖ ^ 2 ≤ P) :
    P_meas.real {ω | R_E ≤ achievableRate σ_sq
        (detCascaded M N_t L_AI L_IE κ ω_I ω_E +
          randCascaded L_AI L_IE κ (h_nlos ω) (H_nlos ω) ω_I ω_E) ϕ f} ≤
      P_meas.real {ω | (κ * (M : ℝ) * √((N_t : ℝ) * P) / (κ + 1) +
          ‖star ϕ ⬝ᵥ (smallRandCascaded κ (h_nlos ω) (H_nlos ω) ω_I ω_E *ᵥ f)‖) ^ 2 ≥
        ((2 : ℝ) ^ R_E - 1) * σ_sq / (L_AI * L_IE)} := by
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P_meas _)
  change R_E ≤ achievableRate σ_sq
    (detCascaded M N_t L_AI L_IE κ ω_I ω_E +
      randCascaded L_AI L_IE κ (h_nlos ω) (H_nlos ω) ω_I ω_E) ϕ f at hω
  change ((2 : ℝ) ^ R_E - 1) * σ_sq / (L_AI * L_IE) ≤
    (κ * (M : ℝ) * √((N_t : ℝ) * P) / (κ + 1) +
      ‖star ϕ ⬝ᵥ (smallRandCascaded κ (h_nlos ω) (H_nlos ω) ω_I ω_E *ᵥ f)‖) ^ 2
  rw [achievableRate_def] at hω
  have hpos : 0 < 1 + ‖star ϕ ⬝ᵥ ((detCascaded M N_t L_AI L_IE κ ω_I ω_E +
      randCascaded L_AI L_IE κ (h_nlos ω) (H_nlos ω) ω_I ω_E) *ᵥ f)‖ ^ 2 / σ_sq := by positivity
  rw [Real.le_logb_iff_rpow_le (by norm_num) hpos] at hω
  have hsnr : ((2 : ℝ) ^ R_E - 1) * σ_sq ≤
      ‖star ϕ ⬝ᵥ ((detCascaded M N_t L_AI L_IE κ ω_I ω_E +
        randCascaded L_AI L_IE κ (h_nlos ω) (H_nlos ω) ω_I ω_E) *ᵥ f)‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hω hσ.le
    have heq : (1 + ‖star ϕ ⬝ᵥ ((detCascaded M N_t L_AI L_IE κ ω_I ω_E +
        randCascaded L_AI L_IE κ (h_nlos ω) (H_nlos ω) ω_I ω_E) *ᵥ f)‖ ^ 2 / σ_sq) * σ_sq =
        σ_sq + ‖star ϕ ⬝ᵥ ((detCascaded M N_t L_AI L_IE κ ω_I ω_E +
          randCascaded L_AI L_IE κ (h_nlos ω) (H_nlos ω) ω_I ω_E) *ᵥ f)‖ ^ 2 := by
      field_simp [hσ.ne']
    linarith
  have htri : ‖star ϕ ⬝ᵥ ((detCascaded M N_t L_AI L_IE κ ω_I ω_E +
        randCascaded L_AI L_IE κ (h_nlos ω) (H_nlos ω) ω_I ω_E) *ᵥ f)‖ ≤
      √(L_AI * L_IE) * (κ * (M : ℝ) * √((N_t : ℝ) * P) / (κ + 1) +
        ‖star ϕ ⬝ᵥ (smallRandCascaded κ (h_nlos ω) (H_nlos ω) ω_I ω_E *ᵥ f)‖) := by
    rw [Matrix.add_mulVec, dotProduct_add]
    have h1 := norm_proj_detCascaded_le hL_AI.le hL_IE.le hκ ω_I ω_E hϕ hf
    have h1_rew : κ * (M : ℝ) * √(L_AI * L_IE * (N_t : ℝ) * P) / (κ + 1) =
        √(L_AI * L_IE) * (κ * (M : ℝ) * √((N_t : ℝ) * P) / (κ + 1)) := by
      have hmul_eq : L_AI * L_IE * (N_t : ℝ) * P = (L_AI * L_IE) * ((N_t : ℝ) * P) := by ring
      rw [hmul_eq, Real.sqrt_mul (by positivity)]
      ring
    have h2 : ‖star ϕ ⬝ᵥ (randCascaded L_AI L_IE κ (h_nlos ω) (H_nlos ω) ω_I ω_E *ᵥ f)‖ =
        √(L_AI * L_IE) *
          ‖star ϕ ⬝ᵥ (smallRandCascaded κ (h_nlos ω) (H_nlos ω) ω_I ω_E *ᵥ f)‖ := by
      rw [randCascaded_eq_sqrt_mul_smallRandCascaded hL_AI.le hL_IE.le hκ, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc ‖star ϕ ⬝ᵥ (detCascaded M N_t L_AI L_IE κ ω_I ω_E *ᵥ f) +
            star ϕ ⬝ᵥ (randCascaded L_AI L_IE κ (h_nlos ω) (H_nlos ω) ω_I ω_E *ᵥ f)‖
        ≤ ‖star ϕ ⬝ᵥ (detCascaded M N_t L_AI L_IE κ ω_I ω_E *ᵥ f)‖ +
            ‖star ϕ ⬝ᵥ (randCascaded L_AI L_IE κ (h_nlos ω) (H_nlos ω) ω_I ω_E *ᵥ f)‖ :=
          norm_add_le _ _
      _ ≤ √(L_AI * L_IE) * (κ * (M : ℝ) * √((N_t : ℝ) * P) / (κ + 1)) +
            √(L_AI * L_IE) *
              ‖star ϕ ⬝ᵥ (smallRandCascaded κ (h_nlos ω) (H_nlos ω) ω_I ω_E *ᵥ f)‖ := by
          rw [← h1_rew, ← h2]
          exact add_le_add_left h1 _
      _ = √(L_AI * L_IE) * (κ * (M : ℝ) * √((N_t : ℝ) * P) / (κ + 1) +
            ‖star ϕ ⬝ᵥ (smallRandCascaded κ (h_nlos ω) (H_nlos ω) ω_I ω_E *ᵥ f)‖) := by ring
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Proposition 4 (LoS-Aligned Bob Outage Upper Bound, Eq. (13) & Appendix D)**:
for `N_t ≥ 1` and `L_{AI}, L_{IB}, κ, P, σ^2 > 0`, at the LoS-aligned beamformer
`f^* = losAlignedBeamformer N_t P ω_I` and phase shift `ϕ^* = losAlignedPhase M ω_I ω_B`,
`P{C_B(ω_I, f^*, ϕ^*) ≤ R_B}` is upper-bounded by the location-only quantile event probability. -/
theorem measureReal_bob_outage_losAligned_le {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] {M N_t : ℕ} (hNt : 0 < N_t)
    {L_AI L_IB κ P σ_sq R_B : ℝ}
    (hL_AI : 0 < L_AI) (hL_IB : 0 < L_IB) (hκ : 0 ≤ κ) (hP : 0 ≤ P) (hσ : 0 < σ_sq)
    (h_nlos : Ω → Fin M → ℂ) (H_nlos : Ω → Matrix (Fin M) (Fin N_t) ℂ)
    (ω_I ω_B : EuclideanSpace ℝ (Fin 2)) :
    let f_star := losAlignedBeamformer N_t P ω_I
    let ϕ_star := losAlignedPhase M ω_I ω_B
    P_meas.real {ω | achievableRate σ_sq
        (detCascaded M N_t L_AI L_IB κ ω_I ω_B +
          randCascaded L_AI L_IB κ (h_nlos ω) (H_nlos ω) ω_I ω_B) ϕ_star f_star ≤ R_B} ≤
      P_meas.real {ω | (κ * (M : ℝ) * √((N_t : ℝ) * P) / (κ + 1) -
          ‖star ϕ_star ⬝ᵥ (smallRandCascaded κ (h_nlos ω) (H_nlos ω) ω_I ω_B *ᵥ f_star)‖) ^ 2 ≤
        ((2 : ℝ) ^ R_B - 1) * σ_sq / (L_AI * L_IB)} := by
  intro f_star ϕ_star
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P_meas _)
  change achievableRate σ_sq
    (detCascaded M N_t L_AI L_IB κ ω_I ω_B +
      randCascaded L_AI L_IB κ (h_nlos ω) (H_nlos ω) ω_I ω_B) ϕ_star f_star ≤ R_B at hω
  change (κ * (M : ℝ) * √((N_t : ℝ) * P) / (κ + 1) -
      ‖star ϕ_star ⬝ᵥ (smallRandCascaded κ (h_nlos ω) (H_nlos ω) ω_I ω_B *ᵥ f_star)‖) ^ 2 ≤
    ((2 : ℝ) ^ R_B - 1) * σ_sq / (L_AI * L_IB)
  rw [achievableRate_def] at hω
  have hpos : 0 < 1 + ‖star ϕ_star ⬝ᵥ ((detCascaded M N_t L_AI L_IB κ ω_I ω_B +
      randCascaded L_AI L_IB κ (h_nlos ω) (H_nlos ω) ω_I ω_B) *ᵥ f_star)‖ ^ 2 / σ_sq := by
    positivity
  rw [Real.logb_le_iff_le_rpow (by norm_num) hpos] at hω
  have hsnr : ‖star ϕ_star ⬝ᵥ ((detCascaded M N_t L_AI L_IB κ ω_I ω_B +
      randCascaded L_AI L_IB κ (h_nlos ω) (H_nlos ω) ω_I ω_B) *ᵥ f_star)‖ ^ 2 ≤
      ((2 : ℝ) ^ R_B - 1) * σ_sq := by
    have hmul := mul_le_mul_of_nonneg_right hω hσ.le
    have heq : (1 + ‖star ϕ_star ⬝ᵥ ((detCascaded M N_t L_AI L_IB κ ω_I ω_B +
        randCascaded L_AI L_IB κ (h_nlos ω) (H_nlos ω) ω_I ω_B) *ᵥ f_star)‖ ^ 2 / σ_sq) * σ_sq =
        σ_sq + ‖star ϕ_star ⬝ᵥ ((detCascaded M N_t L_AI L_IB κ ω_I ω_B +
          randCascaded L_AI L_IB κ (h_nlos ω) (H_nlos ω) ω_I ω_B) *ᵥ f_star)‖ ^ 2 := by
      field_simp [hσ.ne']
    linarith
  have h1 := norm_proj_detCascaded_losAligned (M := M) hNt hL_AI.le hL_IB.le hκ hP ω_I ω_B
  have h1_rew : κ * (M : ℝ) * √(L_AI * L_IB * (N_t : ℝ) * P) / (κ + 1) =
      √(L_AI * L_IB) * (κ * (M : ℝ) * √((N_t : ℝ) * P) / (κ + 1)) := by
    have hmul_eq : L_AI * L_IB * (N_t : ℝ) * P = (L_AI * L_IB) * ((N_t : ℝ) * P) := by ring
    rw [hmul_eq, Real.sqrt_mul (by positivity)]
    ring
  have h2 : ‖star ϕ_star ⬝ᵥ (randCascaded L_AI L_IB κ (h_nlos ω) (H_nlos ω) ω_I ω_B *ᵥ f_star)‖ =
      √(L_AI * L_IB) *
        ‖star ϕ_star ⬝ᵥ (smallRandCascaded κ (h_nlos ω) (H_nlos ω) ω_I ω_B *ᵥ f_star)‖ := by
    rw [randCascaded_eq_sqrt_mul_smallRandCascaded hL_AI.le hL_IB.le hκ, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hrev : √(L_AI * L_IB) * |κ * (M : ℝ) * √((N_t : ℝ) * P) / (κ + 1) -
      ‖star ϕ_star ⬝ᵥ (smallRandCascaded κ (h_nlos ω) (H_nlos ω) ω_I ω_B *ᵥ f_star)‖| ≤
      ‖star ϕ_star ⬝ᵥ ((detCascaded M N_t L_AI L_IB κ ω_I ω_B +
        randCascaded L_AI L_IB κ (h_nlos ω) (H_nlos ω) ω_I ω_B) *ᵥ f_star)‖ := by
    rw [Matrix.add_mulVec, dotProduct_add]
    have hsub := abs_norm_sub_norm_le
      (star ϕ_star ⬝ᵥ (detCascaded M N_t L_AI L_IB κ ω_I ω_B *ᵥ f_star))
      (-(star ϕ_star ⬝ᵥ (randCascaded L_AI L_IB κ (h_nlos ω) (H_nlos ω) ω_I ω_B *ᵥ f_star)))
    rw [norm_neg, sub_neg_eq_add, h1, h1_rew, h2, ← mul_sub, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)] at hsub
    exact hsub
  have hsq := pow_le_pow_left₀ (by positivity) hrev 2
  rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs] at hsq
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Proposition 5 (Rate-Difference to SNR-Ratio Equivalence, Eq. (14) & Appendix E)**:
for `α_E, α_B ≥ 0`, positive path losses `L_{AI}, L_{IB}, L_{IE} > 0`, and `σ^2 > 0`, the
quantile-transformed outage constraints `α_E ≤ (2^{R_E} - 1) σ^2 / (L_{AI} L_{IE})` and
`α_B ≥ (2^{R_B} - 1) σ^2 / (L_{AI} L_{IB})` are equivalent to
`R_E ≥ log₂(1 + α_E L_{AI} L_{IE} / σ^2)` and `R_B ≤ log₂(1 + α_B L_{AI} L_{IB} / σ^2)`. -/
theorem rate_constraints_iff_logb {α_E α_B L_AI L_IB L_IE σ_sq R_E R_B : ℝ}
    (hαE : 0 ≤ α_E) (hαB : 0 ≤ α_B) (hL_AI : 0 < L_AI) (hL_IB : 0 < L_IB) (hL_IE : 0 < L_IE)
    (hσ : 0 < σ_sq) :
    (α_E ≤ ((2 : ℝ) ^ R_E - 1) * σ_sq / (L_AI * L_IE) ∧
      ((2 : ℝ) ^ R_B - 1) * σ_sq / (L_AI * L_IB) ≤ α_B) ↔
      (Real.logb 2 (1 + α_E * L_AI * L_IE / σ_sq) ≤ R_E ∧
        R_B ≤ Real.logb 2 (1 + α_B * L_AI * L_IB / σ_sq)) := by
  have he_pos : 0 < 1 + α_E * L_AI * L_IE / σ_sq := by positivity
  have hb_pos : 0 < 1 + α_B * L_AI * L_IB / σ_sq := by positivity
  have hE_prod : 0 < L_AI * L_IE := mul_pos hL_AI hL_IE
  have hB_prod : 0 < L_AI * L_IB := mul_pos hL_AI hL_IB
  rw [Real.logb_le_iff_le_rpow (by norm_num) he_pos,
    Real.le_logb_iff_rpow_le (by norm_num) hb_pos,
    le_div_iff₀ hE_prod, div_le_iff₀ hB_prod]
  refine and_congr ?_ ?_
  · constructor
    · intro h
      have hdiv : α_E * (L_AI * L_IE) / σ_sq ≤ (2 : ℝ) ^ R_E - 1 :=
        (div_le_iff₀ hσ).mpr h
      linarith [show α_E * L_AI * L_IE / σ_sq = α_E * (L_AI * L_IE) / σ_sq by ring]
    · intro h
      have hdiv : α_E * (L_AI * L_IE) / σ_sq ≤ (2 : ℝ) ^ R_E - 1 := by
        linarith [show α_E * L_AI * L_IE / σ_sq = α_E * (L_AI * L_IE) / σ_sq by ring]
      exact (div_le_iff₀ hσ).mp hdiv
  · constructor
    · intro h
      have hdiv : (2 : ℝ) ^ R_B - 1 ≤ α_B * (L_AI * L_IB) / σ_sq :=
        (le_div_iff₀ hσ).mpr h
      linarith [show α_B * L_AI * L_IB / σ_sq = α_B * (L_AI * L_IB) / σ_sq by ring]
    · intro h
      have hdiv : (2 : ℝ) ^ R_B - 1 ≤ α_B * (L_AI * L_IB) / σ_sq := by
        linarith [show α_B * L_AI * L_IB / σ_sq = α_B * (L_AI * L_IB) / σ_sq by ring]
      exact (le_div_iff₀ hσ).mp hdiv

/-- **Proposition 5 (Rate-Difference Upper Bound, Eq. (14) & Appendix E)**:
under the quantile constraints of Proposition 5,
`R_B - R_E ≤ log₂((σ^2 + α_B L_{AI} L_{IB}) / (σ^2 + α_E L_{AI} L_{IE}))`. -/
theorem rate_diff_le_logb_ratio {α_E α_B L_AI L_IB L_IE σ_sq R_E R_B : ℝ}
    (hαE : 0 ≤ α_E) (hαB : 0 ≤ α_B) (hL_AI : 0 < L_AI) (hL_IB : 0 < L_IB) (hL_IE : 0 < L_IE)
    (hσ : 0 < σ_sq)
    (hE : α_E ≤ ((2 : ℝ) ^ R_E - 1) * σ_sq / (L_AI * L_IE))
    (hB : ((2 : ℝ) ^ R_B - 1) * σ_sq / (L_AI * L_IB) ≤ α_B) :
    R_B - R_E ≤ Real.logb 2 ((σ_sq + α_B * L_AI * L_IB) / (σ_sq + α_E * L_AI * L_IE)) := by
  have ⟨hRE, hRB⟩ := (rate_constraints_iff_logb hαE hαB hL_AI hL_IB hL_IE hσ).mp ⟨hE, hB⟩
  have hb_num : 0 < σ_sq + α_B * L_AI * L_IB := by positivity
  have he_num : 0 < σ_sq + α_E * L_AI * L_IE := by positivity
  have hb_eq : 1 + α_B * L_AI * L_IB / σ_sq = (σ_sq + α_B * L_AI * L_IB) / σ_sq := by
    field_simp [hσ.ne']
  have he_eq : 1 + α_E * L_AI * L_IE / σ_sq = (σ_sq + α_E * L_AI * L_IE) / σ_sq := by
    field_simp [hσ.ne']
  have hlog : Real.logb 2 (1 + α_B * L_AI * L_IB / σ_sq) -
      Real.logb 2 (1 + α_E * L_AI * L_IE / σ_sq) =
      Real.logb 2 ((σ_sq + α_B * L_AI * L_IB) / (σ_sq + α_E * L_AI * L_IE)) := by
    rw [hb_eq, he_eq, Real.logb_div hb_num.ne' hσ.ne', Real.logb_div he_num.ne' hσ.ne',
      Real.logb_div hb_num.ne' he_num.ne']
    ring
  linarith

/-- Counterexample to Proposition 2's universal factor `2 P` for `N_t ≥ 2`: for `N_t = 2`,
`ω_I = (0, 1)`, and the unit-norm beamformer `f = (1/√2, -1/√2)` orthogonal to
`a_A(φ_{AI}) = (1, 1)`, the exact variance factor `‖f‖₂² + |a_A(φ_{AI})^H f|²` equals `1`
rather than `2`. -/
theorem erratum_prop2_multi_antenna_variance_factor :
    ∃ (ω_I : EuclideanSpace ℝ (Fin 2)) (f : Fin 2 → ℂ),
      (∑ n : Fin 2, ‖f n‖ ^ 2) = 1 ∧
      (∑ n : Fin 2, ‖f n‖ ^ 2) +
        ‖star (ulaResponse 2 (cosAod 0 ω_I)) ⬝ᵥ f‖ ^ 2 ≠ 2 := by
  let ω_I : EuclideanSpace ℝ (Fin 2) := planarPoint 0 1
  let f : Fin 2 → ℂ := ![(1 / √2 : ℂ), -(1 / √2 : ℂ)]
  have hcos : cosAod 0 ω_I = 0 := by
    simp [cosAod_def, ω_I, planarPoint_def]
  have hula : ∀ n : Fin 2, ulaResponse 2 (cosAod 0 ω_I) n = 1 := by
    intro n; simp [ulaResponse_def, hcos]
  have hnorm : (∑ n : Fin 2, ‖f n‖ ^ 2) = 1 := by
    simp only [Fin.sum_univ_two, f, Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, one_div]
    norm_num
  have horth : star (ulaResponse 2 (cosAod 0 ω_I)) ⬝ᵥ f = 0 := by
    simp [dotProduct, Fin.sum_univ_two, hula, f]
  refine ⟨ω_I, f, hnorm, ?_⟩
  rw [hnorm, horth, norm_zero]
  norm_num

/-- Counterexample to Proposition 4's equality `|ϕ^H \overline{G}_{AE} f|² =
κ² L_{AI} L_{IE} M² N_t P / (κ + 1)²` for arbitrary feasible `(ϕ, f)`: for `M = N_t = 2`,
`ω_I = (0, 1)`, `ω_E = (1, 1)`, `ϕ = (1, 1)`, and `f = (1/√2, -1/√2)` (`‖f‖₂² = 1`),
`ϕ^H \overline{G}_{AE} f = 0` while the right-hand side is `4 κ² / (κ + 1)² > 0`. -/
theorem erratum_prop4_det_cascaded_cancellation :
    ∃ (ω_I ω_E : EuclideanSpace ℝ (Fin 2)) (ϕ f : Fin 2 → ℂ),
      (∀ m, ‖ϕ m‖ = 1) ∧ (∑ n, ‖f n‖ ^ 2) = 1 ∧
      star ϕ ⬝ᵥ (detCascaded 2 2 1 1 1 ω_I ω_E *ᵥ f) = 0 := by
  let ω_I : EuclideanSpace ℝ (Fin 2) := planarPoint 0 1
  let ω_E : EuclideanSpace ℝ (Fin 2) := planarPoint 1 1
  let ϕ : Fin 2 → ℂ := ![1, 1]
  let f : Fin 2 → ℂ := ![(1 / √2 : ℂ), -(1 / √2 : ℂ)]
  have hcos : cosAod 0 ω_I = 0 := by
    simp [cosAod_def, ω_I, planarPoint_def]
  have hula : ∀ n : Fin 2, ulaResponse 2 (cosAod 0 ω_I) n = 1 := by
    intro n; simp [ulaResponse_def, hcos]
  have hnorm : (∑ n : Fin 2, ‖f n‖ ^ 2) = 1 := by
    simp only [Fin.sum_univ_two, f, Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, one_div]
    norm_num
  refine ⟨ω_I, ω_E, ϕ, f, fun m ↦ by fin_cases m <;> simp [ϕ], hnorm, ?_⟩
  simp only [detCascaded_def, detChannelIJ_def, detChannelAI_def, losChannelAI_def,
    Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.smul_apply,
    Pi.star_apply, Pi.smul_apply, smul_eq_mul, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Fin.sum_univ_two, hula, f, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

end PropositionsThreeToFive

end Papers.arxiv_2207_14575
