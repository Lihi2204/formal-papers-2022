module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinan Hu, Quanyan Zhu, "Finitely Repeated
   Adversarial Quantum Hypothesis Testing", arXiv:2212.02314 (v1),
   https://arxiv.org/abs/2212.02314. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02314.Errata
public import Papers.arxiv_2212_02314.ErrorBounds
public import Papers.arxiv_2212_02314.QuantumRadar

import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Adversarial Sanov–DRO Analysis on the Quantum Radar Benchmark

Connects the commuting distributionally robust Sanov bounds of `ErrorBounds` and the acceptance-set
diagnostics of `Errata` directly to the concrete photonic quantum radar states, threshold schedule,
and amplitude-damping spoofing channels of `QuantumRadar` (`arXiv:2212.02314v1`), proved under
standard Lean axioms.

## Main declarations

- `radarThreshold_pos`, `radarThreshold_ne_one`, `paperRadar_literalTheoremOneRegion_eq_empty`:
  on the benchmark radar schedule `radarThreshold n = (7/10 * n + 3/2) / (n + 1)`, the literal
  acceptance-boundary set `literalTheoremOneRegion` is empty for every pulse count `n : ℕ`.
- `paperRadar_adversarialSanovExponent_zero_eq`, `paperRadar_adversarialSanovExponent_zero_pos`:
  the untainted single-letter Sanov exponent on `(paperRadarAlt, paperRadarNull)` evaluates in
  closed form to `Real.log 5 > 0`, matching the exact untainted miss rate `(1 / 5) ^ n`.
- `paperRadar_eventually_missRate_le_exp_adversarialSanov`,
  `paperRadar_spoofing_eventually_inv_mul_log_missRate_le`: joint intended-domain instantiation of
  the repaired commuting Sanov–DRO theorems on the benchmark quantum radar system and physical
  locally robust amplitude-damping spoofing channels.

## Source correspondence

- Section 3 (`MAIN_IFAC_draft.tex`, lines 448–493) specialized to the Section 4 quantum radar
  case study (`MAIN_IFAC_draft.tex`, lines 503–537).

## Formalization Notes

- `paperRadar_literalTheoremOneRegion_eq_empty` confirms that the literal acceptance-boundary
  region in `\label{sec:error_bound}` (`MAIN_IFAC_draft.tex`, line 451) is empty for every `n : ℕ`
  under the Section 4 radar schedule `radarThreshold n`, whereas `sanovMissRegion` is nonempty and
  recovers the exact rate `Real.log 5` (`paperRadar_adversarialSanovExponent_zero_eq`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2212_02314

section RadarSanovSynthesis

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma cfc_diagonal_real_fin3 (f : ℝ → ℝ) (d : Fin 3 → ℝ) :
    cfc f (Matrix.diagonal fun i : Fin 3 ↦ (d i : 𝕜)) =
      Matrix.diagonal fun i : Fin 3 ↦ (f (d i) : 𝕜) := by
  let D : Matrix (Fin 3) (Fin 3) 𝕜 := Matrix.diagonal fun i ↦ (d i : 𝕜)
  have hD : D.IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij]
  ext i j
  let Ej : Matrix (Fin 3) (Fin 3) 𝕜 := Matrix.single j j 1
  have hEj : Ej.IsHermitian := by
    ext a b; simp only [Ej, Matrix.conjTranspose_apply, Matrix.single_apply]
    by_cases ha : j = a <;> by_cases hb : j = b <;> simp [ha, hb]
  have hinter : D * Ej = Ej * ((d j : ℝ) • (1 : Matrix (Fin 3) (Fin 3) 𝕜)) := by
    ext a b; simp only [D, Ej, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
      Matrix.single_apply, Matrix.smul_apply, Matrix.one_apply, RCLike.real_smul_eq_coe_mul]
    fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [mul_comm]
  have hscalar_sa : ((d j : ℝ) • (1 : Matrix (Fin 3) (Fin 3) 𝕜)).IsHermitian :=
    Matrix.isHermitian_one.smul (IsSelfAdjoint.all (d j))
  have hcfc_one : cfc f ((d j : ℝ) • (1 : Matrix (Fin 3) (Fin 3) 𝕜)) =
      (f (d j) : ℝ) • (1 : Matrix (Fin 3) (Fin 3) 𝕜) := by
    have hconst : (d j : ℝ) • (1 : Matrix (Fin 3) (Fin 3) 𝕜) =
        cfc (fun _ : ℝ ↦ d j) (1 : Matrix (Fin 3) (Fin 3) 𝕜) := by
      rw [cfc_const (d j) (1 : Matrix (Fin 3) (Fin 3) 𝕜) Matrix.isHermitian_one.isSelfAdjoint,
        Algebra.algebraMap_eq_smul_one]
    have hcont : ContinuousOn f ((fun _ : ℝ ↦ d j) ''
        spectrum ℝ (1 : Matrix (Fin 3) (Fin 3) 𝕜)) := by
      refine Set.Subsingleton.continuousOn (fun x hx y hy ↦ ?_) f
      rcases hx with ⟨_, _, rfl⟩
      rcases hy with ⟨_, _, rfl⟩
      rfl
    rw [hconst, ← cfc_comp f (fun _ : ℝ ↦ d j) (1 : Matrix (Fin 3) (Fin 3) 𝕜)
      (hg := hcont) (hf := continuousOn_const)]
    change cfc (fun _ : ℝ ↦ f (d j)) (1 : Matrix (Fin 3) (Fin 3) 𝕜) = _
    rw [cfc_const (f (d j)) (1 : Matrix (Fin 3) (Fin 3) 𝕜) Matrix.isHermitian_one.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
  have hmul := congrFun (congrArg (· i) (hD.cfc_mul_eq_mul_cfc hscalar_sa hinter f)) j
  rw [hcfc_one] at hmul
  have hlhs : (cfc f D * Ej) i j = cfc f D i j := by
    simp only [Ej, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]
    simp
  have hrhs : (Ej * ((f (d j) : ℝ) • (1 : Matrix (Fin 3) (Fin 3) 𝕜))) i j =
      Matrix.diagonal (fun k ↦ (f (d k) : 𝕜)) i j := by
    simp only [Ej, Matrix.mul_apply, Matrix.single_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.diagonal_apply, RCLike.real_smul_eq_coe_mul]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]
      simp
    · simp [Ne.symm hij, hij]
  exact hlhs.symm.trans (hmul.trans hrhs)

/-- Strict positivity of `radarThreshold n` for every pulse count `n : ℕ`. -/
theorem radarThreshold_pos (n : ℕ) : 0 < radarThreshold n := by
  rw [radarThreshold_def]
  exact thresholdSchedule_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) n

/-- For every pulse count `n : ℕ`, `radarThreshold n ≠ 1` (since `0.7 * n + 1.5 = n + 1` has no
integer solution `0.3 * n = 0.5`). -/
theorem radarThreshold_ne_one (n : ℕ) : radarThreshold n ≠ 1 := by
  rw [radarThreshold_def, thresholdSchedule_def]
  have hden : (1 * (n : ℝ) + 1) ≠ 0 := by positivity
  intro heq
  have hlin := (div_eq_iff hden).mp heq
  by_cases hn : n ≤ 1
  · have hn_real : (n : ℝ) ≤ 1 := by exact_mod_cast hn
    linarith
  · have hn2 : 2 ≤ n := by omega
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith

/-- On the benchmark radar parameters (`paperRadarAlt`, `paperRadarNull`, `radarThreshold n`),
`literalTheoremOneRegion` is empty for every sample size `n : ℕ`. -/
theorem paperRadar_literalTheoremOneRegion_eq_empty (n : ℕ) :
    literalTheoremOneRegion n (radarThreshold n)
      (paperRadarAlt (𝕜 := 𝕜)) (paperRadarNull (𝕜 := 𝕜)) = ∅ :=
  literalTheoremOneRegion_empty_of_ne_one n (radarThreshold_pos n) (radarThreshold_ne_one n)
    isDensityMatrix_paperRadarAlt isDensityMatrix_paperRadarNull

/-- Exact untainted Sanov error exponent on the benchmark quantum radar states:
`adversarialSanovExponent 0 paperRadarAlt paperRadarNull = Real.log 5`, matching the closed-form
untainted Helstrom miss rate `(1 / 5) ^ n = Real.exp (-n * Real.log 5)`. -/
theorem paperRadar_adversarialSanovExponent_zero_eq :
    adversarialSanovExponent 0 (paperRadarAlt (𝕜 := 𝕜)) (paperRadarNull (𝕜 := 𝕜)) =
      Real.log 5 := by
  set ρ₁ : Matrix (Fin 3) (Fin 3) 𝕜 := paperRadarAlt
  set ρ₀ : Matrix (Fin 3) (Fin 3) 𝕜 := paperRadarNull
  have hlog_ρ₁ : cfc Real.log ρ₁ =
      Matrix.diagonal (fun i : Fin 3 ↦ (Real.log (![3 / 25, 2 / 25, 4 / 5] i) : 𝕜)) := by
    dsimp only [ρ₁]; rw [paperRadarAlt_eq_diagonal, cfc_diagonal_real_fin3]
  have hlog_ρ₀ : cfc Real.log ρ₀ =
      Matrix.diagonal (fun i : Fin 3 ↦ (Real.log (![3 / 5, 2 / 5, 0] i) : 𝕜)) := by
    dsimp only [ρ₀]; rw [paperRadarNull_eq_diagonal, cfc_diagonal_real_fin3]
  have hrel_upper : Matrix.relativeEntropy ρ₀ ρ₁ = ((Real.log 5 : ℝ) : EReal) := by
    rw [Matrix.relativeEntropy_of_posDef posDef_paperRadarAlt]
    congr 1
    have hρ₀_diag : ρ₀ = Matrix.diagonal (fun i : Fin 3 ↦ ((![3 / 5, 2 / 5, 0] i : ℝ) : 𝕜)) :=
      paperRadarNull_eq_diagonal
    rw [hlog_ρ₀, hlog_ρ₁, hρ₀_diag]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.sub_apply, Matrix.diagonal_apply]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.reduceEq, zero_mul, add_zero, zero_add,
      ← RCLike.ofReal_sub, ← RCLike.ofReal_mul, ← RCLike.ofReal_add, RCLike.ofReal_re]
    have h1 : Real.log (3 / 5) - Real.log (3 / 25) = Real.log 5 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have h2 : Real.log (2 / 5) - Real.log (2 / 25) = Real.log 5 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    rw [h1, h2]; ring
  rw [adversarialSanovExponent_zero_eq isDensityMatrix_paperRadarAlt posDef_paperRadarAlt
    isDensityMatrix_paperRadarNull]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, by
      rintro r ⟨ν, hν, rfl⟩
      exact EReal.toReal_nonneg (hν.1.posSemidef.relativeEntropy_nonneg
        isDensityMatrix_paperRadarAlt.posSemidef
        (hν.1.trace.trans isDensityMatrix_paperRadarAlt.trace.symm))⟩
      ⟨ρ₀, self_mem_sanovMissRegion isDensityMatrix_paperRadarAlt isDensityMatrix_paperRadarNull,
        by rw [hrel_upper, EReal.toReal_coe]⟩
  · refine le_csInf ⟨_, ρ₀,
      self_mem_sanovMissRegion isDensityMatrix_paperRadarAlt isDensityMatrix_paperRadarNull, rfl⟩ ?_
    rintro r ⟨ν, hν, rfl⟩
    rw [mem_sanovMissRegion_iff] at hν
    rcases hν with ⟨hν_dens, hle_ent⟩
    have hne_top₁ : Matrix.relativeEntropy ν ρ₁ ≠ ⊤ := by
      rw [Matrix.relativeEntropy_of_posDef posDef_paperRadarAlt]; exact EReal.coe_ne_top _
    have hne_top₀ : Matrix.relativeEntropy ν ρ₀ ≠ ⊤ := fun htop ↦
      hne_top₁ (top_unique (htop ▸ hle_ent))
    have hker₀ : LinearMap.ker ρ₀.mulVecLin ≤ LinearMap.ker ν.mulVecLin :=
      not_not.mp (Matrix.relativeEntropy_eq_top_iff.not.mp hne_top₀)
    have he₂_ker₀ : Pi.single (2 : Fin 3) (1 : 𝕜) ∈ LinearMap.ker ρ₀.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext i
      have hρ₀_diag : ρ₀ = Matrix.diagonal (fun a : Fin 3 ↦ ((![3 / 5, 2 / 5, 0] a : ℝ) : 𝕜)) :=
        paperRadarNull_eq_diagonal
      rw [hρ₀_diag]
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hν22 : ν 2 2 = 0 := by
      have hv := hker₀ he₂_ker₀
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      have h2 := congrFun hv 2
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h2
    have hker₁ : LinearMap.ker ρ₁.mulVecLin ≤ LinearMap.ker ν.mulVecLin := by
      rw [LinearMap.ker_eq_bot.mpr posDef_paperRadarAlt.mulVec_injective]; exact bot_le
    have hent₀ := hν_dens.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker₀
    have hent₁ := hν_dens.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker₁
    have hnonneg₀ : 0 ≤ Matrix.relativeEntropy ν ρ₀ :=
      hν_dens.posSemidef.relativeEntropy_nonneg isDensityMatrix_paperRadarNull.posSemidef
        (hν_dens.trace.trans isDensityMatrix_paperRadarNull.trace.symm)
    rw [hent₀, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hnonneg₀
    rw [hent₁, EReal.toReal_coe]
    have htr_re : RCLike.re (ν 0 0) + RCLike.re (ν 1 1) = 1 := by
      have htr := hν_dens.re_trace
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, hν22, add_zero,
        map_add] at htr
      exact htr
    have hre_mul_ofReal (z : 𝕜) (c : ℝ) : RCLike.re (z * (c : 𝕜)) = RCLike.re z * c := by
      rw [mul_comm, RCLike.re_ofReal_mul, mul_comm]
    have hdiff_log : RCLike.re (ν * cfc Real.log ρ₀).trace -
        RCLike.re (ν * cfc Real.log ρ₁).trace = Real.log 5 := by
      rw [hlog_ρ₀, hlog_ρ₁]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Fin.sum_univ_three,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        hν22, zero_mul, add_zero, map_add, hre_mul_ofReal]
      have h1 : Real.log (3 / 5) - Real.log (3 / 25) = Real.log 5 := by
        rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
      have h2 : Real.log (2 / 5) - Real.log (2 / 25) = Real.log 5 := by
        rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
      calc RCLike.re (ν 0 0) * Real.log (3 / 5) + RCLike.re (ν 1 1) * Real.log (2 / 5) -
            (RCLike.re (ν 0 0) * Real.log (3 / 25) + RCLike.re (ν 1 1) * Real.log (2 / 25))
          = RCLike.re (ν 0 0) * (Real.log (3 / 5) - Real.log (3 / 25)) +
              RCLike.re (ν 1 1) * (Real.log (2 / 5) - Real.log (2 / 25)) := by ring
        _ = (RCLike.re (ν 0 0) + RCLike.re (ν 1 1)) * Real.log 5 := by rw [h1, h2]; ring
        _ = Real.log 5 := by rw [htr_re, one_mul]
    linarith

/-- Strict positivity of the untainted benchmark radar Sanov exponent (`0 < Real.log 5`). -/
theorem paperRadar_adversarialSanovExponent_zero_pos :
    0 < adversarialSanovExponent 0 (paperRadarAlt (𝕜 := 𝕜)) (paperRadarNull (𝕜 := 𝕜)) := by
  rw [paperRadar_adversarialSanovExponent_zero_eq]
  exact Real.log_pos (by norm_num)

/-- Specialization of the repaired commuting distributionally robust Sanov bound to the benchmark
quantum radar system (`paperRadarAlt`, `paperRadarNull`, `radarThreshold`). -/
theorem paperRadar_eventually_missRate_le_exp_adversarialSanov
    {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ E : Fin n → Matrix (Fin 3) (Fin 3) 𝕜 →ₗ[𝕜] Matrix (Fin 3) (Fin 3) 𝕜,
      (∀ i, IsLocallyRobust ε (E i)) →
      (∀ i, (E i (paperRadarAlt (𝕜 := 𝕜))).IsDensityMatrix) →
      1 - detectionRate
        (helstromProj (radarThreshold n)
          (tensorState n (paperRadarAlt (𝕜 := 𝕜)))
          (tensorState n (paperRadarNull (𝕜 := 𝕜))))
        (Matrix.piKronecker fun i ↦ E i (paperRadarAlt (𝕜 := 𝕜))) ≤
        Real.exp ((n : ℝ) *
          (-adversarialSanovExponent ε (paperRadarAlt (𝕜 := 𝕜)) (paperRadarNull (𝕜 := 𝕜)) +
            δ)) := by
  have hcomm : Commute (paperRadarAlt (𝕜 := 𝕜)) (paperRadarNull (𝕜 := 𝕜)) := by
    rw [paperRadarAlt_def, paperRadarNull_def]
    exact commute_radarAltState_radarNullState 2 1 2 (2 / 5) (4 / 5)
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (radarThreshold n)) atTop (𝓝 0) := by
    simpa only [radarThreshold_def] using
      tendsto_inv_mul_log_thresholdSchedule (c₀bar := 7 / 10) (d₀bar := 3 / 2)
        (c₁bar := 1) (d₁bar := 1) (by norm_num) (by norm_num)
  exact eventually_missRate_le_exp_adversarialSanov hcomm
    isDensityMatrix_paperRadarAlt posDef_paperRadarAlt isDensityMatrix_paperRadarNull
    hε radarThreshold_pos hlim hδ

/-- Concrete non-vacuous specialization of `eventually_inv_mul_log_missRate_le` to the physical
amplitude-damping spoofing channel `radarSpoofingKraus γ` on `Fin 3`, discharging the positive
miss-rate guard `(1 / 5 + 4 / 5 * γ) ^ n > 0` unconditionally for all `γ ∈ [0, 1]`. -/
theorem paperRadar_spoofing_eventually_inv_mul_log_missRate_le
    {γ ε : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hε_bound : 2 * (1 - Real.sqrt (1 - γ)) + γ ≤ ε) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * Real.log
        (1 - detectionRate
          (helstromProj (radarThreshold n)
            (tensorState n (paperRadarAlt (𝕜 := ℂ)))
            (tensorState n (paperRadarNull (𝕜 := ℂ))))
          (tensorState n (krausAction (radarSpoofingKraus γ) (paperRadarAlt (𝕜 := ℂ))))) ≤
        -adversarialSanovExponent ε (paperRadarAlt (𝕜 := ℂ)) (paperRadarNull (𝕜 := ℂ)) + δ := by
  have hε_nonneg : 0 ≤ ε := by
    have hsqrt_le : Real.sqrt (1 - γ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hγ.1])
    linarith [hγ.1]
  have hcomm : Commute (paperRadarAlt (𝕜 := ℂ)) (paperRadarNull (𝕜 := ℂ)) := by
    rw [paperRadarAlt_def, paperRadarNull_def]
    exact commute_radarAltState_radarNullState 2 1 2 (2 / 5) (4 / 5)
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (radarThreshold n)) atTop (𝓝 0) := by
    simpa only [radarThreshold_def] using
      tendsto_inv_mul_log_thresholdSchedule (c₀bar := 7 / 10) (d₀bar := 3 / 2)
        (c₁bar := 1) (d₁bar := 1) (by norm_num) (by norm_num)
  have hrob : IsLocallyRobust ε (krausChannelLM (radarSpoofingKraus γ)) :=
    isLocallyRobust_radarSpoofingKraus hγ hε_bound
  have hK := isTracePreservingKraus_radarSpoofingKraus hγ
  have hE_dens : (krausChannelLM (radarSpoofingKraus γ) paperRadarAlt).IsDensityMatrix :=
    IsDensityMatrix.krausAction hK isDensityMatrix_paperRadarAlt
  filter_upwards [eventually_inv_mul_log_missRate_le hcomm
    isDensityMatrix_paperRadarAlt posDef_paperRadarAlt isDensityMatrix_paperRadarNull
    hε_nonneg radarThreshold_pos hlim hδ] with n hn
  have hpos : 0 < 1 - detectionRate
      (helstromProj (radarThreshold n)
        (tensorState n (paperRadarAlt (𝕜 := ℂ)))
        (tensorState n (paperRadarNull (𝕜 := ℂ))))
      (tensorState n (krausAction (radarSpoofingKraus γ) (paperRadarAlt (𝕜 := ℂ)))) := by
    have hmiss := paperRadar_spoofing_missRate_eq n hγ
    dsimp only at hmiss
    rw [hmiss]
    have hbase : 0 < (1 / 5 : ℝ) + 4 / 5 * γ := by linarith [hγ.1]
    exact pow_pos hbase n
  have hspec := hn (fun _ : Fin n ↦ krausChannelLM (radarSpoofingKraus γ))
    (fun _ ↦ hrob) (fun _ ↦ hE_dens)
  rw [tensorState_def n (krausAction (radarSpoofingKraus γ) (paperRadarAlt (𝕜 := ℂ)))] at hpos ⊢
  simpa only [krausChannelLM_apply] using hspec (by simpa only [krausChannelLM_apply] using hpos)

end RadarSanovSynthesis

end Papers.arxiv_2212_02314
