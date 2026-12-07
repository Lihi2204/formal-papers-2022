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
public import Papers.arxiv_2212_02314.CoherentQuantumRadar

import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Adversarial Sanov–DRO and Quantum Chernoff Analysis on the Quantum Radar Benchmark

Connects the commuting distributionally robust Sanov bounds and noncommuting Audenaert quantum
Chernoff bounds of `ErrorBounds`, together with the acceptance-set diagnostics of `Errata`, to
both the Fock-basis quantum radar benchmark of `QuantumRadar` and the coherent-state quantum radar
benchmark of `CoherentQuantumRadar` (`arXiv:2212.02314v1`), proved under standard Lean axioms.

## Main declarations

- `radarThreshold_pos`, `radarThreshold_ne_one`, `paperRadar_literalTheoremOneRegion_eq_empty`:
  on the benchmark radar schedule `radarThreshold n = (7/10 * n + 3/2) / (n + 1)`, the literal
  acceptance-boundary set `literalTheoremOneRegion` is empty for every pulse count `n : ℕ`.
- `paperRadar_adversarialSanovExponent_zero_eq`, `paperRadar_adversarialSanovExponent_zero_pos`:
  the untainted single-letter Sanov exponent on `(paperRadarAlt, paperRadarNull)` evaluates in
  closed form to `Real.log 5 > 0`, matching the exact untainted miss rate `(1 / 5) ^ n`.
- `paperRadar_eventually_missRate_le_exp_adversarialSanov`,
  `paperRadar_spoofing_eventually_inv_mul_log_missRate_le`: joint intended-domain instantiation of
  the repaired commuting Sanov–DRO theorems on the Fock-basis quantum radar system and physical
  locally robust amplitude-damping spoofing channels.
- `coherentPaperRadar_literalTheoremOneRegion_eq_empty`, `coherentPaperRadarBhattacharyya`,
  `coherentPaperRadarBhattacharyya_pos`, `coherentPaperRadarBhattacharyya_lt_one`,
  `coherentPaperRadar_falseAlarmRate_le_rpow`, `tendsto_coherentPaperRadar_falseAlarmRate_zero`,
  `coherentPaperRadar_untainted_missRate_le_rpow`,
  `tendsto_coherentPaperRadar_untainted_missRate_zero`,
  `coherentPaperRadar_spoofing_missRate_le_rpow`,
  `coherentPaperRadar_spoofing_eventually_inv_mul_log_missRate_le`: noncommuting Audenaert quantum
  Chernoff exponential decay for the false-alarm rate, untainted miss rate, and locally robust
  spoofing miss rate on the coherent-state radar benchmark (`K = 4`, `ζ₀ = 1`, `ζ₁ = 2`).

## Source correspondence

- Section 3, Theorem 1 (`MAIN_IFAC_draft.tex`, lines 448–493) specialized to the Section 4 quantum
  radar case study (`MAIN_IFAC_draft.tex`, lines 503–537).

## Formalization Notes

- `paperRadar_literalTheoremOneRegion_eq_empty` and
  `coherentPaperRadar_literalTheoremOneRegion_eq_empty` confirm that the literal acceptance-boundary
  region in Section 3 (`MAIN_IFAC_draft.tex`, line 451) is empty for every `n : ℕ` under the
  Section 4 radar schedule `radarThreshold n`, whereas `sanovMissRegion` is nonempty and recovers
  the exact rate `Real.log 5` (`paperRadar_adversarialSanovExponent_zero_eq`).
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexOrder Matrix MatrixOrder Kronecker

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
      have hνd := (mem_sanovMissRegion_iff.mp hν).1
      exact EReal.toReal_nonneg (hνd.posSemidef.relativeEntropy_nonneg
        isDensityMatrix_paperRadarAlt.posSemidef
        (hνd.trace.trans isDensityMatrix_paperRadarAlt.trace.symm))⟩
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
  have hE_dens : (krausChannelLM (radarSpoofingKraus γ) paperRadarAlt).IsDensityMatrix := by
    rw [krausChannelLM_apply]
    exact IsDensityMatrix.krausAction hK isDensityMatrix_paperRadarAlt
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

section CoherentPaperRadarChernoff

/-- On the coherent-state benchmark radar parameters (`coherentPaperRadarAlt`,
`coherentPaperRadarNull`, `radarThreshold n`), `literalTheoremOneRegion` is empty for every sample
size `n : ℕ`. -/
theorem coherentPaperRadar_literalTheoremOneRegion_eq_empty (n : ℕ) :
    literalTheoremOneRegion n (radarThreshold n)
      coherentPaperRadarAlt coherentPaperRadarNull = ∅ :=
  literalTheoremOneRegion_empty_of_ne_one n (radarThreshold_pos n) (radarThreshold_ne_one n)
    isDensityMatrix_coherentPaperRadarAlt isDensityMatrix_coherentPaperRadarNull

/-- Quantum Bhattacharyya overlap `Re Tr(coherentPaperRadarAlt^{1/2} *
coherentPaperRadarNull^{1/2})` governing
the symmetric Chernoff upper bound on the coherent-state radar benchmark. -/
def coherentPaperRadarBhattacharyya : ℝ :=
  RCLike.re (cfc (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) coherentPaperRadarAlt *
    cfc (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) coherentPaperRadarNull).trace

/-- Definitional unfolding of `coherentPaperRadarBhattacharyya`. -/
theorem coherentPaperRadarBhattacharyya_def :
    coherentPaperRadarBhattacharyya =
      RCLike.re (cfc (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) coherentPaperRadarAlt *
        cfc (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) coherentPaperRadarNull).trace := by rfl

private lemma cfc_rpow_half_posSemidef {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.PosSemidef) :
    (cfc (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) A).PosSemidef := by
  have hnonneg : (0 : Matrix m m ℂ) ≤ cfc (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) A :=
    cfc_nonneg fun t ht ↦ Real.rpow_nonneg
      ((StarOrderedRing.nonneg_iff_spectrum_nonneg _ hA.isHermitian.isSelfAdjoint).mp
        hA.nonneg t ht) _
  exact Matrix.nonneg_iff_posSemidef.mp hnonneg

private lemma cfc_rpow_half_sq {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.PosSemidef) :
    cfc (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) A * cfc (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) A = A := by
  have hfin := A.finite_real_spectrum
  rw [← cfc_mul _ _ A (hfin.continuousOn _) (hfin.continuousOn _)]
  have hcongr : cfc (fun t : ℝ ↦ t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) A =
      cfc (fun t : ℝ ↦ t) A := by
    refine cfc_congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t :=
      (StarOrderedRing.nonneg_iff_spectrum_nonneg _ hA.isHermitian.isSelfAdjoint).mp
        hA.nonneg t ht
    rw [← Real.rpow_add' ht0 (by norm_num)]
    norm_num
  exact hcongr.trans (cfc_id' ℝ A hA.isHermitian.isSelfAdjoint)

/-- Nonnegativity of `coherentPaperRadarBhattacharyya`. -/
theorem coherentPaperRadarBhattacharyya_nonneg : 0 ≤ coherentPaperRadarBhattacharyya := by
  let A := cfc (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) coherentPaperRadarAlt
  let B := cfc (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) coherentPaperRadarNull
  have hA := cfc_rpow_half_posSemidef isDensityMatrix_coherentPaperRadarAlt.posSemidef
  have hB := cfc_rpow_half_posSemidef isDensityMatrix_coherentPaperRadarNull.posSemidef
  exact Matrix.PosSemidef.re_trace_mul_nonneg hA hB

/-- Strict upper bound `coherentPaperRadarBhattacharyya < 1`, proved via
`‖√coherentPaperRadarAlt - √coherentPaperRadarNull‖_HS² =
  2 - 2 * coherentPaperRadarBhattacharyya > 0`. -/
theorem coherentPaperRadarBhattacharyya_lt_one : coherentPaperRadarBhattacharyya < 1 := by
  let A := cfc (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) coherentPaperRadarAlt
  let B := cfc (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) coherentPaperRadarNull
  have hA_psd := cfc_rpow_half_posSemidef isDensityMatrix_coherentPaperRadarAlt.posSemidef
  have hB_psd := cfc_rpow_half_posSemidef isDensityMatrix_coherentPaperRadarNull.posSemidef
  have hA_sq := cfc_rpow_half_sq isDensityMatrix_coherentPaperRadarAlt.posSemidef
  have hB_sq := cfc_rpow_half_sq isDensityMatrix_coherentPaperRadarNull.posSemidef
  have hAB_ne : A ≠ B := fun h ↦ by
    dsimp only [A, B] at h
    exact coherentPaperRadarAlt_ne_coherentPaperRadarNull (by rw [← hA_sq, ← hB_sq, h])
  have hdiff_ne : A - B ≠ 0 := sub_ne_zero.mpr hAB_ne
  have hprod_psd : ((A - B)ᴴ * (A - B)).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
  have hne_zero : (A - B)ᴴ * (A - B) ≠ 0 := by
    intro h0
    have htr0 : RCLike.re ((A - B)ᴴ * (A - B)).trace = 0 := by rw [h0, Matrix.trace_zero, map_zero]
    have hsum : (∑ i : Fin 5, ∑ j : Fin 5, ‖(A - B) i j‖ ^ 2) = 0 := by
      have hre : RCLike.re ((A - B)ᴴ * (A - B)).trace =
          ∑ i : Fin 5, ∑ j : Fin 5, ‖(A - B) i j‖ ^ 2 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          map_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, RCLike.re_to_complex,
          Complex.ofReal_re]
      rwa [← hre]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)] at hsum
    have hij (i j : Fin 5) : (A - B) i j = 0 := by
      have hi := hsum i (Finset.mem_univ i)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)] at hi
      have hij' := hi j (Finset.mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij')
    exact hdiff_ne (Matrix.ext hij)
  have hpos_tr : 0 < RCLike.re ((A - B)ᴴ * (A - B)).trace :=
    hprod_psd.re_trace_pos_of_ne_zero hne_zero
  have hexpand : ((A - B)ᴴ * (A - B)) =
      coherentPaperRadarAlt + coherentPaperRadarNull - A * B - B * A := by
    rw [Matrix.conjTranspose_sub, hA_psd.isHermitian.eq, hB_psd.isHermitian.eq]
    rw [sub_mul, mul_sub, mul_sub, hA_sq, hB_sq]
    abel
  have htr_eq : RCLike.re ((A - B)ᴴ * (A - B)).trace = 2 - 2 * coherentPaperRadarBhattacharyya := by
    rw [hexpand, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, map_sub, map_sub, map_add,
      isDensityMatrix_coherentPaperRadarAlt.re_trace,
        isDensityMatrix_coherentPaperRadarNull.re_trace,
      Matrix.trace_mul_comm B A]
    change 1 + 1 - coherentPaperRadarBhattacharyya - coherentPaperRadarBhattacharyya = _
    ring
  linarith

/-- Noncommuting Audenaert quantum Chernoff upper bound on the benchmark false-alarm rate `P_F^n`:
`falseAlarmRate P_n (coherentPaperRadarNull^{⊗ n}) ≤
  (10 / 7) ^ (1 / 2) * coherentPaperRadarBhattacharyya ^ n`. -/
theorem coherentPaperRadar_falseAlarmRate_le_rpow (n : ℕ) :
    falseAlarmRate
        (helstromProj (radarThreshold n)
          (tensorState n coherentPaperRadarAlt) (tensorState n coherentPaperRadarNull))
        (tensorState n coherentPaperRadarNull) ≤
      (10 / 7 : ℝ) ^ (1 / 2 : ℝ) * coherentPaperRadarBhattacharyya ^ n := by
  have hbound := falseAlarmRate_helstromProj_le_rpow n (radarThreshold_pos n)
    isDensityMatrix_coherentPaperRadarAlt isDensityMatrix_coherentPaperRadarNull (s := 1 / 2)
    (by constructor <;> norm_num)
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← coherentPaperRadarBhattacharyya_def] at hbound
  have hτ_le : (radarThreshold n) ^ ((1 / 2 : ℝ) - 1) ≤ (10 / 7 : ℝ) ^ (1 / 2 : ℝ) := by
    have hpow : (radarThreshold n) ^ ((1 / 2 : ℝ) - 1) = (radarThreshold n)⁻¹ ^ (1 / 2 : ℝ) := by
      have hneg : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
      rw [hneg, Real.rpow_neg (radarThreshold_pos n).le, Real.inv_rpow (radarThreshold_pos n).le]
    rw [hpow]
    have hinv : (radarThreshold n)⁻¹ ≤ 10 / 7 := by
      have hgt := radarThreshold_gt_seven_tenths n
      exact (inv_le_comm₀ (radarThreshold_pos n) (by norm_num)).mpr (by norm_num; exact hgt.le)
    exact Real.rpow_le_rpow (inv_nonneg.mpr (radarThreshold_pos n).le) hinv (by norm_num)
  have hbh_nn : 0 ≤ coherentPaperRadarBhattacharyya ^ n :=
    pow_nonneg coherentPaperRadarBhattacharyya_nonneg n
  have hmul := mul_le_mul_of_nonneg_right hτ_le hbh_nn
  exact hbound.trans hmul

/-- Strict positivity `0 < coherentPaperRadarBhattacharyya`, deduced from
`coherentPaperRadar_falseAlarmRate_one_pos`. -/
theorem coherentPaperRadarBhattacharyya_pos : 0 < coherentPaperRadarBhattacharyya := by
  have hw := weighted_helstrom_error_le_rpow (radarThreshold_pos 1)
    isDensityMatrix_coherentPaperRadarAlt.posSemidef
    isDensityMatrix_coherentPaperRadarNull.posSemidef
    (s := 1 / 2) (by constructor <;> norm_num)
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← coherentPaperRadarBhattacharyya_def] at hw
  have h1_nn : 0 ≤ falseAlarmRate
      (1 - helstromProj (radarThreshold 1) coherentPaperRadarAlt coherentPaperRadarNull)
        coherentPaperRadarAlt := by
    rw [falseAlarmRate_def]
    exact Matrix.PosSemidef.re_trace_mul_nonneg
      (Matrix.isEffect_iff.mp (isEffect_helstromProj _ _ _)).2
      isDensityMatrix_coherentPaperRadarAlt.posSemidef
  have hfa : 0 < radarThreshold 1 *
      falseAlarmRate (helstromProj (radarThreshold 1) coherentPaperRadarAlt coherentPaperRadarNull)
        coherentPaperRadarNull :=
    mul_pos (radarThreshold_pos 1) coherentPaperRadar_falseAlarmRate_one_pos
  rw [← falseAlarmRate_def, ← falseAlarmRate_def] at hw
  have hrpow : 0 < (radarThreshold 1) ^ (1 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (radarThreshold_pos 1) _
  nlinarith

/-- Exponential convergence of the coherent-state benchmark false-alarm rate `P_F^n → 0` as
`n → ∞`, matching Figure 3 (`Sequential_hypo_passive.png`). -/
theorem tendsto_coherentPaperRadar_falseAlarmRate_zero :
    Tendsto (fun n : ℕ ↦
      falseAlarmRate
        (helstromProj (radarThreshold n)
          (tensorState n coherentPaperRadarAlt) (tensorState n coherentPaperRadarNull))
        (tensorState n coherentPaperRadarNull))
      atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ (10 / 7 : ℝ) ^ (1 / 2 : ℝ) * coherentPaperRadarBhattacharyya ^ n)
      atTop (𝓝 ((10 / 7 : ℝ) ^ (1 / 2 : ℝ) * 0)) :=
    tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one coherentPaperRadarBhattacharyya_nonneg
        coherentPaperRadarBhattacharyya_lt_one)
  rw [mul_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun n ↦ (falseAlarmRate_mem_Icc (isEffect_helstromProj _ _ _)
      (IsDensityMatrix.tensorState n isDensityMatrix_coherentPaperRadarNull)).1)
    coherentPaperRadar_falseAlarmRate_le_rpow

/-- Noncommuting Audenaert quantum Chernoff upper bound on the untainted benchmark miss rate
`1 - P_D^n`:
`1 - detectionRate P_n (coherentPaperRadarAlt^{⊗ n}) ≤
  (3 / 2) ^ (1 / 2) * coherentPaperRadarBhattacharyya ^ n`. -/
theorem coherentPaperRadar_untainted_missRate_le_rpow (n : ℕ) :
    1 - detectionRate
        (helstromProj (radarThreshold n)
          (tensorState n coherentPaperRadarAlt) (tensorState n coherentPaperRadarNull))
        (tensorState n coherentPaperRadarAlt) ≤
      (3 / 2 : ℝ) ^ (1 / 2 : ℝ) * coherentPaperRadarBhattacharyya ^ n := by
  have hbound := untainted_missRate_helstromProj_le_rpow n (radarThreshold_pos n)
    isDensityMatrix_coherentPaperRadarAlt isDensityMatrix_coherentPaperRadarNull (s := 1 / 2)
    (by constructor <;> norm_num)
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← coherentPaperRadarBhattacharyya_def] at hbound
  have hτ_le : (radarThreshold n) ^ (1 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (radarThreshold_pos n).le (radarThreshold_le_three_halves n) (by norm_num)
  have hbh_nn : 0 ≤ coherentPaperRadarBhattacharyya ^ n :=
    pow_nonneg coherentPaperRadarBhattacharyya_nonneg n
  exact hbound.trans (mul_le_mul_of_nonneg_right hτ_le hbh_nn)

/-- Exponential convergence of the untainted coherent-state benchmark miss rate `1 - P_D^n → 0` as
`n → ∞`, matching Figure 3 (`Sequential_hypo_passive.png`). -/
theorem tendsto_coherentPaperRadar_untainted_missRate_zero :
    Tendsto (fun n : ℕ ↦
      1 - detectionRate
        (helstromProj (radarThreshold n)
          (tensorState n coherentPaperRadarAlt) (tensorState n coherentPaperRadarNull))
        (tensorState n coherentPaperRadarAlt))
      atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ (3 / 2 : ℝ) ^ (1 / 2 : ℝ) * coherentPaperRadarBhattacharyya ^ n)
      atTop (𝓝 ((3 / 2 : ℝ) ^ (1 / 2 : ℝ) * 0)) :=
    tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one coherentPaperRadarBhattacharyya_nonneg
        coherentPaperRadarBhattacharyya_lt_one)
  rw [mul_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 ?_
    coherentPaperRadar_untainted_missRate_le_rpow
  intro n
  have hmem := (detectionRate_mem_Icc (isEffect_helstromProj (radarThreshold n)
    (tensorState n coherentPaperRadarAlt) (tensorState n coherentPaperRadarNull))
    (IsDensityMatrix.tensorState n isDensityMatrix_coherentPaperRadarAlt)).2
  linarith

/-- Noncommuting multi-pulse spoofing miss-rate upper bound under `coherentRadarSpoofingKraus γ`:
`1 - P_D^n(E_γ(ρ₁)^{⊗ n}) ≤ (1 + 4 * γ)^n * (3/2)^(1/2) * coherentPaperRadarBhattacharyya^n`. -/
theorem coherentPaperRadar_spoofing_missRate_le_rpow {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    1 - detectionRate
        (helstromProj (radarThreshold n)
          (tensorState n coherentPaperRadarAlt) (tensorState n coherentPaperRadarNull))
        (tensorState n (krausAction (coherentRadarSpoofingKraus γ) coherentPaperRadarAlt)) ≤
      (1 + 4 * γ) ^ n * (3 / 2 : ℝ) ^ (1 / 2 : ℝ) * coherentPaperRadarBhattacharyya ^ n := by
  have hK := isTracePreservingKraus_coherentRadarSpoofingKraus hγ
  have hE_dens : (krausAction (coherentRadarSpoofingKraus γ)
    coherentPaperRadarAlt).IsDensityMatrix :=
    IsDensityMatrix.krausAction hK isDensityMatrix_coherentPaperRadarAlt
  have hdom : ∀ _ : Fin n,
      krausAction (coherentRadarSpoofingKraus γ) coherentPaperRadarAlt ≤
        (1 + 4 * γ) • coherentPaperRadarAlt :=
    fun _ ↦ krausAction_coherentRadarSpoofingKraus_coherentPaperRadarAlt_le hγ
  have hbound := missRate_piKronecker_le_of_smul_le (n := n) (radarThreshold_pos n)
    (by linarith [hγ.1]) isDensityMatrix_coherentPaperRadarAlt
    isDensityMatrix_coherentPaperRadarNull
    (fun _ ↦ hE_dens) hdom (s := 1 / 2) (by constructor <;> norm_num)
  rw [← tensorState_def, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    ← coherentPaperRadarBhattacharyya_def] at hbound
  have hτ_le : (radarThreshold n) ^ (1 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (radarThreshold_pos n).le (radarThreshold_le_three_halves n) (by norm_num)
  have hmul : (1 + 4 * γ) ^ n * (radarThreshold n) ^ (1 / 2 : ℝ) * coherentPaperRadarBhattacharyya
    ^ n ≤
      (1 + 4 * γ) ^ n * (3 / 2 : ℝ) ^ (1 / 2 : ℝ) * coherentPaperRadarBhattacharyya ^ n := by
    have h1 : 0 ≤ (1 + 4 * γ) ^ n := pow_nonneg (by linarith [hγ.1]) n
    have h2 : 0 ≤ coherentPaperRadarBhattacharyya ^ n :=
      pow_nonneg coherentPaperRadarBhattacharyya_nonneg n
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_le h1) h2
  exact hbound.trans hmul

private lemma piKronecker_le_piKronecker_radar {m : Type*} [Finite m]
    {ι : Type*} [Fintype ι] {M N : ι → Matrix m m ℂ}
    (hM : ∀ i, (M i).PosSemidef) (hMN : ∀ i, M i ≤ N i) :
    Matrix.piKronecker M ≤ Matrix.piKronecker N := by
  cases nonempty_fintype m
  classical
  have hN : ∀ i, (N i).PosSemidef := fun i ↦ by
    simpa only [add_sub_cancel] using (hM i).add (Matrix.le_iff.mp (hMN i))
  rw [Matrix.le_iff]
  induction hk : Fintype.card ι generalizing ι with
  | zero =>
      have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hk
      rw [show Matrix.piKronecker N = Matrix.piKronecker M by
        ext σ τ; simp [Matrix.piKronecker_apply], sub_self]
      exact Matrix.PosSemidef.zero
  | succ k ih =>
      obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
      rw [← Matrix.posSemidef_sitePerm_iff i₀, Matrix.sitePerm_sub,
        Matrix.sitePerm_piKronecker, Matrix.sitePerm_piKronecker]
      set M' := Matrix.piKronecker fun j : {j : ι // j ≠ i₀} ↦ M j.1
      set N' := Matrix.piKronecker fun j : {j : ι // j ≠ i₀} ↦ N j.1
      rw [show N' ⊗ₖ N i₀ - M' ⊗ₖ M i₀ = (N' - M') ⊗ₖ N i₀ + M' ⊗ₖ (N i₀ - M i₀) by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Matrix.kroneckerMap_apply]; ring]
      have hih : (N' - M').PosSemidef := ih (fun j ↦ hM j.1) (fun j ↦ hMN j.1)
        (fun j ↦ hN j.1) (by rw [Fintype.card_subtype_compl, hk]; simp)
      exact (hih.kronecker (hN i₀)).add
        ((Matrix.PosSemidef.piKronecker fun j : {j : ι // j ≠ i₀} ↦ hM j.1).kronecker
          (Matrix.le_iff.mp (hMN i₀)))

private lemma piKronecker_const_smul {m : Type*} (n : ℕ) (c : ℝ)
    (A : Matrix m m ℂ) :
    Matrix.piKronecker (fun _ : Fin n ↦ c • A) = (c ^ n) • tensorState n A := by
  ext σ τ
  simp only [Matrix.piKronecker_apply, tensorState_def, Matrix.smul_apply, Complex.real_smul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  rfl

/-- Asymptotic normalized log-miss-rate bound on the coherent-state quantum radar under the
spoofing channel `coherentRadarSpoofingKraus γ`, discharging the strictly positive miss-rate guard
`0 < 1 - P_D^n` unconditionally for all `γ ∈ [0, 1]`. -/
theorem coherentPaperRadar_spoofing_eventually_inv_mul_log_missRate_le
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * Real.log
        (1 - detectionRate
          (helstromProj (radarThreshold n)
            (tensorState n coherentPaperRadarAlt) (tensorState n coherentPaperRadarNull))
          (tensorState n (krausAction (coherentRadarSpoofingKraus γ) coherentPaperRadarAlt))) ≤
        Real.log ((1 + 4 * γ) * coherentPaperRadarBhattacharyya) + δ := by
  have hK := isTracePreservingKraus_coherentRadarSpoofingKraus hγ
  have hE_dens : (krausAction (coherentRadarSpoofingKraus γ)
    coherentPaperRadarAlt).IsDensityMatrix :=
    IsDensityMatrix.krausAction hK isDensityMatrix_coherentPaperRadarAlt
  have hfa_lt : ∀ᶠ n : ℕ in atTop,
      falseAlarmRate
        (helstromProj (radarThreshold n)
          (tensorState n coherentPaperRadarAlt) (tensorState n coherentPaperRadarNull))
        (tensorState n coherentPaperRadarNull) < 1 :=
    tendsto_coherentPaperRadar_falseAlarmRate_zero.eventually (gt_mem_nhds one_pos)
  have hconst_tendsto :
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ((3 / 2 : ℝ) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) * Real.log ((3 / 2 : ℝ) ^ (1 / 2 : ℝ)))
        atTop (𝓝 (0 * Real.log ((3 / 2 : ℝ) ^ (1 / 2 : ℝ)))) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul tendsto_const_nhds
    simpa using h0
  have hconst_lt : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * Real.log ((3 / 2 : ℝ) ^ (1 / 2 : ℝ)) < δ :=
    hconst_tendsto.eventually (gt_mem_nhds hδ)
  filter_upwards [eventually_ge_atTop 1, hfa_lt, hconst_lt] with n hn hfa hcd
  set P_n := helstromProj (radarThreshold n)
    (tensorState n coherentPaperRadarAlt) (tensorState n coherentPaperRadarNull)
  have hP_compl : (1 - P_n).PosSemidef :=
    (Matrix.isEffect_iff.mp (isEffect_helstromProj _ _ _)).2
  have hlo : ((1 + 4 * γ) / 5 : ℝ) ^ n • tensorState n coherentPaperRadarNull ≤
      tensorState n (krausAction (coherentRadarSpoofingKraus γ) coherentPaperRadarAlt) := by
    rw [← piKronecker_const_smul n ((1 + 4 * γ) / 5) coherentPaperRadarNull, tensorState_def]
    exact piKronecker_le_piKronecker_radar
      (fun _ ↦ isDensityMatrix_coherentPaperRadarNull.posSemidef.smul
        (div_nonneg (by linarith [hγ.1]) (by norm_num)))
      (fun _ ↦ coherentPaperRadarNull_le_spoofing_coherentPaperRadarAlt hγ)
  have hmiss_pos : 0 < 1 - detectionRate P_n
      (tensorState n (krausAction (coherentRadarSpoofingKraus γ) coherentPaperRadarAlt)) := by
    have hsub_tr : 0 ≤ RCLike.re ((1 - P_n) *
        (tensorState n (krausAction (coherentRadarSpoofingKraus γ) coherentPaperRadarAlt) -
          ((1 + 4 * γ) / 5 : ℝ) ^ n • tensorState n coherentPaperRadarNull)).trace := by
      have hdiff_psd := Matrix.le_iff.mp hlo
      exact Matrix.PosSemidef.re_trace_mul_nonneg hP_compl hdiff_psd
    have h1 : RCLike.re ((1 - P_n) *
        tensorState n (krausAction (coherentRadarSpoofingKraus γ) coherentPaperRadarAlt)).trace =
        1 - detectionRate P_n
          (tensorState n (krausAction (coherentRadarSpoofingKraus γ) coherentPaperRadarAlt)) :=
      (one_sub_detectionRate_eq (IsDensityMatrix.tensorState n hE_dens)).symm
    have h2 : RCLike.re ((1 - P_n) *
        (((1 + 4 * γ) / 5 : ℝ) ^ n • tensorState n coherentPaperRadarNull)).trace =
        ((1 + 4 * γ) / 5 : ℝ) ^ n * (1 - falseAlarmRate P_n (tensorState n
          coherentPaperRadarNull)) := by
      rw [mul_smul_comm, Matrix.trace_smul, RCLike.smul_re, falseAlarmRate_def, sub_mul,
        one_mul, Matrix.trace_sub, map_sub,
        (IsDensityMatrix.tensorState n isDensityMatrix_coherentPaperRadarNull).re_trace]
    rw [mul_sub, Matrix.trace_sub, map_sub, h1, h2] at hsub_tr
    have hc_pos : 0 < ((1 + 4 * γ) / 5 : ℝ) ^ n := pow_pos (by linarith [hγ.1]) n
    have hfa_pos : 0 < 1 - falseAlarmRate P_n (tensorState n coherentPaperRadarNull) :=
      sub_pos.mpr hfa
    linarith [mul_pos hc_pos hfa_pos]
  have hup := coherentPaperRadar_spoofing_missRate_le_rpow hγ n
  have hlog_le : Real.log (1 - detectionRate P_n
        (tensorState n (krausAction (coherentRadarSpoofingKraus γ) coherentPaperRadarAlt))) ≤
      Real.log ((1 + 4 * γ) ^ n * (3 / 2 : ℝ) ^ (1 / 2 : ℝ) * coherentPaperRadarBhattacharyya ^ n)
        :=
    Real.log_le_log hmiss_pos hup
  have h1γ_pos : 0 < 1 + 4 * γ := by linarith [hγ.1]
  have h32_pos : (0 : ℝ) < (3 / 2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hrhs_eq :
      Real.log ((1 + 4 * γ) ^ n * (3 / 2 : ℝ) ^ (1 / 2 : ℝ) * coherentPaperRadarBhattacharyya ^ n) =
        (n : ℝ) * Real.log ((1 + 4 * γ) * coherentPaperRadarBhattacharyya) +
          Real.log ((3 / 2 : ℝ) ^ (1 / 2 : ℝ)) := by
    have hmul_eq : (1 + 4 * γ) ^ n * (3 / 2 : ℝ) ^ (1 / 2 : ℝ) * coherentPaperRadarBhattacharyya ^
      n =
        ((1 + 4 * γ) * coherentPaperRadarBhattacharyya) ^ n * (3 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [mul_pow]; ring
    rw [hmul_eq, Real.log_mul (pow_pos (mul_pos h1γ_pos coherentPaperRadarBhattacharyya_pos) n).ne'
        h32_pos.ne', Real.log_pow]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hscaled := mul_le_mul_of_nonneg_left (hlog_le.trans_eq hrhs_eq) (inv_nonneg.mpr hn_pos.le)
  have hinv_eq : (n : ℝ)⁻¹ * ((n : ℝ) * Real.log ((1 + 4 * γ) * coherentPaperRadarBhattacharyya) +
      Real.log ((3 / 2 : ℝ) ^ (1 / 2 : ℝ))) =
      Real.log ((1 + 4 * γ) * coherentPaperRadarBhattacharyya) +
        (n : ℝ)⁻¹ * Real.log ((3 / 2 : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  rw [hinv_eq] at hscaled
  linarith

end CoherentPaperRadarChernoff

end Papers.arxiv_2212_02314
