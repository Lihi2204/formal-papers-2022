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

public import Papers.arxiv_2212_02314.LocalRobustness

import PaperLib.Analysis.Matrix.SchattenDuhamel
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.PosDef

/-!
# Case Study: Adversarial Spoofing in Quantum Radars

Formalization of the photonic quantum radar case study in Section 4 of Yinan Hu and Quanyan Zhu,
*Finitely Repeated Adversarial Quantum Hypothesis Testing* (`arXiv:2212.02314v1`), proved under
standard Lean axioms.

## Main declarations

- `truncatedCoherentNormFactor`, `truncatedCoherentState`, `norm_truncatedCoherentState`,
  `truncatedCoherentDensity`, `isDensityMatrix_truncatedCoherentDensity`,
  `pureDecisionRule_truncatedCoherentState_eq_detectionRate`: truncated coherent
  photon-number states in `ℂ^{K+1}` and their rank-one density matrices.
- `radarNullState`, `radarAltState`, `isDensityMatrix_radarNullState`,
  `isDensityMatrix_radarAltState`, `commute_radarAltState_radarNullState`,
  `posDef_radarAltState_fin_three`, `not_posDef_radarNullState_fin_three`: parameterized quantum
  illumination null and target-present density matrices on photon-number space.
- `paperRadarNull`, `paperRadarAlt`, `radarThreshold`, `paperRadar_helstromProj_eq`,
  `paperRadar_falseAlarmRate_eq_zero`, `paperRadar_untainted_missRate_eq`,
  `paperRadar_optimalAttackerAlt_eq_diagonal`, `paperRadar_gibbs_missRate_eq`: exact closed-form
  multi-pulse Helstrom projector, false-alarm rate, untainted miss rate, and Gibbs-distorted
  equilibrium state and miss rate for the benchmark parameters.
- `paperRadar_singlePulse_photon_shift`, `paperRadar_detectionRate_gibbs_lt_untainted`,
  `paperRadar_detectionRate_gibbs_strictMono`, `paperRadar_gibbs_missRate_le_of_one_le_lam`,
  `tendsto_paperRadar_gibbs_missRate_zero_of_one_le_lam`,
  `tendsto_paperRadar_gibbs_missRate_one_of_lam_lt_one`: single-pulse photon redistribution,
  strict degradation and monotonicity of detection rates under Gibbs attacks, exponential decay of
  miss rate for `1 ≤ λ`, and asymptotic collapse to unit miss rate when `0 < λ < 1` without local
  robustness constraints.
- `paperRadarStackelbergGame`, `radarSpoofingKraus`, `isTracePreservingKraus_radarSpoofingKraus`,
  `diamondNorm_radarSpoofingKraus_sub_id_le`, `isLocallyRobust_radarSpoofingKraus`,
  `paperRadar_spoofing_missRate_eq`, `exists_locallyRobust_spoofing_strict_degradation`:
  Stackelberg game instantiation and explicit amplitude-damping physical spoofing Kraus channel
  witnessing local diamond-norm robustness and strict multi-pulse detection degradation.

## Source correspondence

- Section 4, Eq. (25) (`MAIN_IFAC_draft.tex`, lines 507–512):
  `truncatedCoherentNormFactor`, `truncatedCoherentState`, `norm_truncatedCoherentState`,
  and `truncatedCoherentDensity`.
- Section 4, Eq. (26) (`MAIN_IFAC_draft.tex`, lines 513–522):
  `radarNullState`, `radarAltState`, `isDensityMatrix_radarNullState`,
  `isDensityMatrix_radarAltState`, and `posDef_radarAltState_fin_three`.
- Section 4, Figures 2–3 (`MAIN_IFAC_draft.tex`, lines 524–537): `paperRadarNull`,
  `paperRadarAlt`, `radarThreshold`, `paperRadar_helstromProj_eq`,
  `paperRadar_falseAlarmRate_eq_zero`, `paperRadar_untainted_missRate_eq`,
  `paperRadar_gibbs_missRate_eq`, `paperRadar_singlePulse_photon_shift`,
  `paperRadar_detectionRate_gibbs_lt_untainted`, `paperRadarStackelbergGame`,
  and `radarSpoofingKraus`.

## Formalization Notes

- In the prose discussion of Figure 2 (`MAIN_IFAC_draft.tex`, line 527), low-photon and
  high-photon labels are transposed relative to Eq. (26) (`l = 2`,
  `k = 1`) and the bar plot `Attacker_strategies_1.png`: under `H_1`, the high-photon reflective
  component `|2⟩⟨2|` triggers detection `Π_1^{1*} = |2⟩⟨2|`, so the optimal Gibbs attacker
  attenuates `|2⟩⟨2|` below `4 / 5` while enhancing the lower-photon states `|0⟩⟨0|` above
  `3 / 25` and `|1⟩⟨1|` above `2 / 25` (`paperRadar_singlePulse_photon_shift`).
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexOrder Matrix MatrixOrder Kronecker InnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2212_02314

/-! ### Truncated Coherent Photon-Number States -/

section TruncatedCoherentStates

/-- Normalization constant `Z_K = exp(-‖ζ‖²) * √(∑_{i=0}^K ‖ζ‖^{2i} / i!)` for a truncated
coherent state with photon cutoff `K` and complex amplitude `ζ`. -/
def truncatedCoherentNormFactor (K : ℕ) (ζ : ℂ) : ℝ :=
  Real.exp (-‖ζ‖ ^ 2) *
    Real.sqrt (∑ i : Fin (K + 1), ‖ζ‖ ^ (2 * i.val) / (i.val.factorial : ℝ))

/-- Definitional unfolding of `truncatedCoherentNormFactor`. -/
theorem truncatedCoherentNormFactor_def (K : ℕ) (ζ : ℂ) :
    truncatedCoherentNormFactor K ζ =
      Real.exp (-‖ζ‖ ^ 2) *
        Real.sqrt (∑ i : Fin (K + 1), ‖ζ‖ ^ (2 * i.val) / (i.val.factorial : ℝ)) := by rfl

private lemma one_le_sum_truncatedCoherentSeries (K : ℕ) (ζ : ℂ) :
    1 ≤ ∑ i : Fin (K + 1), ‖ζ‖ ^ (2 * i.val) / (i.val.factorial : ℝ) := by
  have hle := Finset.single_le_sum
    (f := fun i : Fin (K + 1) ↦ ‖ζ‖ ^ (2 * i.val) / (i.val.factorial : ℝ))
    (fun _ _ ↦ by positivity) (Finset.mem_univ (0 : Fin (K + 1)))
  simpa using hle

/-- Strict positivity of the truncated coherent-state normalization constant `Z_K > 0`. -/
theorem truncatedCoherentNormFactor_pos (K : ℕ) (ζ : ℂ) :
    0 < truncatedCoherentNormFactor K ζ := by
  rw [truncatedCoherentNormFactor_def]
  have hsum : 0 < ∑ i : Fin (K + 1), ‖ζ‖ ^ (2 * i.val) / (i.val.factorial : ℝ) :=
    lt_of_lt_of_le zero_lt_one (one_le_sum_truncatedCoherentSeries K ζ)
  exact mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hsum)

/-- Finite-dimensional truncated coherent photon-number state
`|ζ⟩ = (exp(-‖ζ‖²) / Z_K) ∑_{i=0}^K (ζ^i / √(i!)) |i⟩` in `EuclideanSpace ℂ (Fin (K + 1))`. -/
def truncatedCoherentState (K : ℕ) (ζ : ℂ) : EuclideanSpace ℂ (Fin (K + 1)) :=
  (WithLp.equiv 2 (Fin (K + 1) → ℂ)).symm fun i ↦
    ((Real.exp (-‖ζ‖ ^ 2) / truncatedCoherentNormFactor K ζ : ℝ) : ℂ) *
      (ζ ^ i.val / ((Real.sqrt (i.val.factorial : ℝ) : ℝ) : ℂ))

/-- Definitional unfolding of `truncatedCoherentState`. -/
theorem truncatedCoherentState_def (K : ℕ) (ζ : ℂ) :
    truncatedCoherentState K ζ =
      (WithLp.equiv 2 (Fin (K + 1) → ℂ)).symm fun i ↦
        ((Real.exp (-‖ζ‖ ^ 2) / truncatedCoherentNormFactor K ζ : ℝ) : ℂ) *
          (ζ ^ i.val / ((Real.sqrt (i.val.factorial : ℝ) : ℝ) : ℂ)) := by rfl

/-- Photon-number coordinate formula for `truncatedCoherentState K ζ`. -/
@[simp]
theorem truncatedCoherentState_apply (K : ℕ) (ζ : ℂ) (i : Fin (K + 1)) :
    truncatedCoherentState K ζ i =
      ((Real.exp (-‖ζ‖ ^ 2) / truncatedCoherentNormFactor K ζ : ℝ) : ℂ) *
        (ζ ^ i.val / ((Real.sqrt (i.val.factorial : ℝ) : ℝ) : ℂ)) := by rfl

/-- The truncated coherent state `truncatedCoherentState K ζ` is a unit vector in `ℂ^{K+1}`. -/
theorem norm_truncatedCoherentState (K : ℕ) (ζ : ℂ) :
    ‖truncatedCoherentState K ζ‖ = 1 := by
  set S : ℝ := ∑ i : Fin (K + 1), ‖ζ‖ ^ (2 * i.val) / (i.val.factorial : ℝ)
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one (one_le_sum_truncatedCoherentSeries K ζ)
  have hratio : Real.exp (-‖ζ‖ ^ 2) / truncatedCoherentNormFactor K ζ = (Real.sqrt S)⁻¹ := by
    rw [truncatedCoherentNormFactor_def]
    change Real.exp (-‖ζ‖ ^ 2) / (Real.exp (-‖ζ‖ ^ 2) * Real.sqrt S) = (Real.sqrt S)⁻¹
    rw [div_mul_eq_div_div, div_self (Real.exp_ne_zero _), one_div]
  have hterm (i : Fin (K + 1)) :
      ‖truncatedCoherentState K ζ i‖ ^ 2 =
        S⁻¹ * (‖ζ‖ ^ (2 * i.val) / (i.val.factorial : ℝ)) := by
    have hfac_pos : (0 : ℝ) < (i.val.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hinv_nn : 0 ≤ (Real.sqrt S)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg S)
    rw [truncatedCoherentState_apply, hratio, norm_mul, norm_div, norm_pow,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hinv_nn,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, div_pow,
      Real.sq_sqrt hS_pos.le, Real.sq_sqrt hfac_pos.le, ← pow_mul, mul_comm i.val 2]
  rw [EuclideanSpace.norm_eq]
  simp_rw [hterm]
  rw [← Finset.mul_sum, inv_mul_cancel₀ hS_pos.ne', Real.sqrt_one]

/-- Pure-state density matrix `|ζ⟩⟨ζ|` associated with `truncatedCoherentState K ζ`. -/
def truncatedCoherentDensity (K : ℕ) (ζ : ℂ) : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ :=
  Matrix.vecMulVec (truncatedCoherentState K ζ).ofLp (star (truncatedCoherentState K ζ).ofLp)

/-- Definitional unfolding of `truncatedCoherentDensity`. -/
theorem truncatedCoherentDensity_def (K : ℕ) (ζ : ℂ) :
    truncatedCoherentDensity K ζ =
      Matrix.vecMulVec (truncatedCoherentState K ζ).ofLp
        (star (truncatedCoherentState K ζ).ofLp) := by rfl

/-- Entrywise formula for `truncatedCoherentDensity K ζ`. -/
@[simp]
theorem truncatedCoherentDensity_apply (K : ℕ) (ζ : ℂ) (i j : Fin (K + 1)) :
    truncatedCoherentDensity K ζ i j =
      truncatedCoherentState K ζ i * star (truncatedCoherentState K ζ j) := by rfl

/-- The pure-state projection `truncatedCoherentDensity K ζ` is a valid density matrix. -/
theorem isDensityMatrix_truncatedCoherentDensity (K : ℕ) (ζ : ℂ) :
    (truncatedCoherentDensity K ζ).IsDensityMatrix := by
  let M : Matrix Unit (Fin (K + 1)) ℂ := Matrix.of fun _ j ↦ star (truncatedCoherentState K ζ j)
  have hMM : Mᴴ * M = truncatedCoherentDensity K ζ := by
    ext i j
    simp [M, Matrix.mul_apply, mul_comm]
  refine Matrix.isDensityMatrix_iff.mpr ⟨hMM ▸ Matrix.posSemidef_conjTranspose_mul_self M, ?_⟩
  have hnorm := norm_truncatedCoherentState K ζ
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hnorm
  have hterm (i : Fin (K + 1)) :
      truncatedCoherentState K ζ i * star (truncatedCoherentState K ζ i) =
        ((‖truncatedCoherentState K ζ i‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  change ∑ i : Fin (K + 1),
      truncatedCoherentState K ζ i * star (truncatedCoherentState K ζ i) = 1
  simp_rw [hterm]
  rw [← Complex.ofReal_sum, hnorm, Complex.ofReal_one]

/-- Equivalence between the pure-state Born rule `pureDecisionRule` on
`truncatedCoherentState K ζ` and `detectionRate` on `truncatedCoherentDensity K ζ`. -/
theorem pureDecisionRule_truncatedCoherentState_eq_detectionRate (K : ℕ) (ζ : ℂ)
    (P : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ) :
    pureDecisionRule P (truncatedCoherentState K ζ) =
      detectionRate P (truncatedCoherentDensity K ζ) := by
  let v : Fin (K + 1) → ℂ := (truncatedCoherentState K ζ).ofLp
  have hinner :
      inner ℂ (truncatedCoherentState K ζ) (P.toEuclideanLin (truncatedCoherentState K ζ)) =
        ∑ i : Fin (K + 1), (∑ j : Fin (K + 1), P i j * v j) * star (v i) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  have htr : (P * truncatedCoherentDensity K ζ).trace =
      ∑ i : Fin (K + 1), ∑ j : Fin (K + 1), P i j * (v j * star (v i)) := by rfl
  rw [pureDecisionRule_def, detectionRate_def, hinner, htr]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _

end TruncatedCoherentStates

/-! ### Diagonal Functional Calculus and Tensor Helpers -/

section DiagonalHelpers

private lemma cfc_diagonal_real {𝕜 α : Type*} [RCLike 𝕜] [Fintype α] [DecidableEq α]
    (f : ℝ → ℝ) (d : α → ℝ) :
    cfc f (Matrix.diagonal fun i ↦ (d i : 𝕜)) = Matrix.diagonal fun i ↦ (f (d i) : 𝕜) := by
  set A : Matrix α α 𝕜 := Matrix.diagonal fun i ↦ (d i : 𝕜)
  have hA : A.IsHermitian := by
    ext i j
    by_cases h : i = j <;> simp [A, h, Ne.symm]
  ext i j
  let ej : EuclideanSpace 𝕜 α :=
    (WithLp.equiv 2 (α → 𝕜)).symm fun k ↦ if k = j then 1 else 0
  have heig : Matrix.toEuclideanLin A ej = (d j : 𝕜) • ej := by
    ext k
    change (∑ m : α, A k m * if m = j then 1 else 0) = (d j : 𝕜) * if k = j then 1 else 0
    rw [Finset.sum_eq_single j (fun m _ hm ↦ by simp [hm])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
    by_cases hkj : k = j <;> simp [A, hkj]
  have hcfc := congrArg (fun v : EuclideanSpace 𝕜 α ↦ v i)
    (hA.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig)
  have hlhs : (Matrix.toEuclideanLin (cfc f A) ej) i = cfc f A i j := by
    change (∑ m : α, cfc f A i m * if m = j then 1 else 0) = cfc f A i j
    rw [Finset.sum_eq_single j (fun m _ hm ↦ by simp [hm])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp
  rw [← hlhs, hcfc]
  change (f (d j) : 𝕜) * (if i = j then 1 else 0) = Matrix.diagonal (fun k ↦ (f (d k) : 𝕜)) i j
  by_cases hij : i = j <;> simp [hij]

private lemma tensorState_diagonal_real {𝕜 α : Type*} [RCLike 𝕜] [DecidableEq α]
    (n : ℕ) (d : α → ℝ) :
    tensorState n (Matrix.diagonal fun a ↦ (d a : 𝕜)) =
      Matrix.diagonal fun ω : Fin n → α ↦ ((∏ i : Fin n, d (ω i) : ℝ) : 𝕜) := by
  rw [tensorState_def]
  ext σ τ
  simp only [Matrix.piKronecker_apply, Matrix.diagonal_apply]
  by_cases hστ : σ = τ
  · subst hστ
    simp
  · have hex : ∃ i : Fin n, σ i ≠ τ i := by
      by_contra hall
      push Not at hall
      exact hστ (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    simp only [hστ, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

private lemma sum_prod_fin_three (n : ℕ) (w : Fin 3 → ℝ) :
    (∑ ω : Fin n → Fin 3, ∏ i : Fin n, w (ω i)) = (w 0 + w 1 + w 2) ^ n := by
  have h := (Fintype.prod_sum (fun (_ : Fin n) (a : Fin 3) ↦ w a)).symm
  have hsum : (∑ a : Fin 3, w a) = w 0 + w 1 + w 2 := Fin.sum_univ_three w
  simpa [hsum] using h

private lemma sum_ite_not_exists_two_prod (n : ℕ) (w : Fin 3 → ℝ) :
    (∑ ω : Fin n → Fin 3, if ∃ i, ω i = 2 then (0 : ℝ) else ∏ i : Fin n, w (ω i)) =
      (w 0 + w 1) ^ n := by
  let w' : Fin 3 → ℝ := fun a ↦ if a = 2 then 0 else w a
  have hterm (ω : Fin n → Fin 3) :
      (if ∃ i, ω i = 2 then (0 : ℝ) else ∏ i : Fin n, w (ω i)) =
        ∏ i : Fin n, w' (ω i) := by
    split_ifs with hex
    · obtain ⟨i₀, hi₀⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [w', hi₀])).symm
    · push Not at hex
      exact Finset.prod_congr rfl fun i _ ↦ by simp [w', hex i]
  simp_rw [hterm]
  rw [sum_prod_fin_three]
  simp [w']

end DiagonalHelpers

/-! ### Quantum Radar Null and Alternative Photonic States -/

section RadarStates

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Environmental background-noise null state
`ρ₀ = (1 - N_B) |0⟩⟨0| + N_B |k⟩⟨k|` on `(K + 1)`-level photon-number space. -/
def radarNullState (K : ℕ) (k : Fin (K + 1)) (N_B : ℝ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) 𝕜 :=
  (1 - N_B) • Matrix.single 0 0 1 + N_B • Matrix.single k k 1

/-- Target-present reflective state
`ρ₁ = (1 - x) ρ₀ + x |l⟩⟨l|` with target reflectivity `x` and signal photon state `l`. -/
def radarAltState (K : ℕ) (k l : Fin (K + 1)) (N_B x : ℝ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) 𝕜 :=
  (1 - x) • radarNullState K k N_B + x • Matrix.single l l 1

/-- Definitional unfolding of `radarNullState`. -/
theorem radarNullState_def (K : ℕ) (k : Fin (K + 1)) (N_B : ℝ) :
    radarNullState (𝕜 := 𝕜) K k N_B =
      (1 - N_B) • Matrix.single 0 0 1 + N_B • Matrix.single k k 1 := by rfl

/-- Definitional unfolding of `radarAltState`. -/
theorem radarAltState_def (K : ℕ) (k l : Fin (K + 1)) (N_B x : ℝ) :
    radarAltState (𝕜 := 𝕜) K k l N_B x =
      (1 - x) • radarNullState K k N_B + x • Matrix.single l l 1 := by rfl

/-- Diagonal weight profile of `radarNullState K k N_B`. -/
def radarNullDiag (K : ℕ) (k : Fin (K + 1)) (N_B : ℝ) (i : Fin (K + 1)) : ℝ :=
  (if i = 0 then 1 - N_B else 0) + (if i = k then N_B else 0)

/-- Diagonal weight profile of `radarAltState K k l N_B x`. -/
def radarAltDiag (K : ℕ) (k l : Fin (K + 1)) (N_B x : ℝ) (i : Fin (K + 1)) : ℝ :=
  (1 - x) * radarNullDiag K k N_B i + (if i = l then x else 0)

/-- Definitional unfolding of `radarNullDiag`. -/
theorem radarNullDiag_def (K : ℕ) (k : Fin (K + 1)) (N_B : ℝ) (i : Fin (K + 1)) :
    radarNullDiag K k N_B i =
      (if i = 0 then 1 - N_B else 0) + (if i = k then N_B else 0) := by rfl

/-- Definitional unfolding of `radarAltDiag`. -/
theorem radarAltDiag_def (K : ℕ) (k l : Fin (K + 1)) (N_B x : ℝ) (i : Fin (K + 1)) :
    radarAltDiag K k l N_B x i =
      (1 - x) * radarNullDiag K k N_B i + (if i = l then x else 0) := by rfl

private lemma single_self_eq_diagonal {α : Type*} [DecidableEq α] (a : α) :
    Matrix.single a a (1 : 𝕜) = Matrix.diagonal fun i ↦ ((if i = a then (1 : ℝ) else 0) : 𝕜) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hia : i = a
    · subst hia; simp
    · simp [hia, Ne.symm hia]
  · have hnot : ¬ (a = i ∧ a = j) := fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)
    simp [hij, hnot]

/-- Diagonal representation of `radarNullState`. -/
theorem radarNullState_eq_diagonal (K : ℕ) (k : Fin (K + 1)) (N_B : ℝ) :
    radarNullState (𝕜 := 𝕜) K k N_B =
      Matrix.diagonal fun i ↦ (radarNullDiag K k N_B i : 𝕜) := by
  rw [radarNullState_def, single_self_eq_diagonal, single_self_eq_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [radarNullDiag, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
      RCLike.real_smul_eq_coe_mul, RCLike.ofReal_add]
    split_ifs <;> simp
  · simp [hij]

/-- Diagonal representation of `radarAltState`. -/
theorem radarAltState_eq_diagonal (K : ℕ) (k l : Fin (K + 1)) (N_B x : ℝ) :
    radarAltState (𝕜 := 𝕜) K k l N_B x =
      Matrix.diagonal fun i ↦ (radarAltDiag K k l N_B x i : 𝕜) := by
  rw [radarAltState_def, radarNullState_eq_diagonal, single_self_eq_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [radarAltDiag, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
      RCLike.real_smul_eq_coe_mul, RCLike.ofReal_add, RCLike.ofReal_mul]
    by_cases hl : i = l <;> simp [hl]
  · simp [hij]

/-- For `N_B ∈ [0, 1]`, `radarNullState K k N_B` is a valid density matrix. -/
theorem isDensityMatrix_radarNullState (K : ℕ) (k : Fin (K + 1)) {N_B : ℝ}
    (hNB : N_B ∈ Set.Icc (0 : ℝ) 1) :
    (radarNullState (𝕜 := 𝕜) K k N_B).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
  · rw [radarNullState_eq_diagonal, Matrix.posSemidef_diagonal_iff]
    intro i
    rw [RCLike.ofReal_nonneg]
    have h1 : 0 ≤ if i = 0 then 1 - N_B else 0 := by split_ifs <;> linarith [hNB.2]
    have h2 : 0 ≤ if i = k then N_B else 0 := by split_ifs <;> linarith [hNB.1]
    dsimp only [radarNullDiag]; linarith
  · rw [radarNullState_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul]
    simp [RCLike.real_smul_eq_coe_mul]

/-- For `N_B ∈ [0, 1]` and reflectivity `x ∈ [0, 1]`, `radarAltState K k l N_B x` is a valid
density matrix. -/
theorem isDensityMatrix_radarAltState (K : ℕ) (k l : Fin (K + 1)) {N_B x : ℝ}
    (hNB : N_B ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (radarAltState (𝕜 := 𝕜) K k l N_B x).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
  · rw [radarAltState_eq_diagonal, Matrix.posSemidef_diagonal_iff]
    intro i
    rw [RCLike.ofReal_nonneg]
    have h0 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have h1 : 0 ≤ if i = 0 then 1 - N_B else 0 := by split_ifs <;> linarith [hNB.2]
    have h2 : 0 ≤ if i = k then N_B else 0 := by split_ifs <;> linarith [hNB.1]
    have h3 : 0 ≤ if i = l then x else 0 := by split_ifs <;> linarith [hx.1]
    dsimp only [radarAltDiag, radarNullDiag]; nlinarith
  · have hnull := (isDensityMatrix_radarNullState (𝕜 := 𝕜) K k hNB).trace
    rw [radarAltState_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hnull]
    simp [RCLike.real_smul_eq_coe_mul]

/-- `radarAltState` and `radarNullState` commute for all photon indices and parameters. -/
theorem commute_radarAltState_radarNullState (K : ℕ) (k l : Fin (K + 1)) (N_B x : ℝ) :
    Commute (radarAltState (𝕜 := 𝕜) K k l N_B x) (radarNullState (𝕜 := 𝕜) K k N_B) := by
  rw [Commute, SemiconjBy, radarAltState_eq_diagonal, radarNullState_eq_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun _ ↦ mul_comm _ _)

/-- On `Fin 3` (`K = 2`) with noise photon `k = 1`, signal photon `l = 2`, `N_B ∈ (0, 1)`, and
`x ∈ (0, 1)`, `radarAltState 2 1 2 N_B x` is strictly positive definite. -/
theorem posDef_radarAltState_fin_three {N_B x : ℝ}
    (hNB : N_B ∈ Set.Ioo (0 : ℝ) 1) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (radarAltState (𝕜 := 𝕜) 2 1 2 N_B x).PosDef := by
  rw [radarAltState_eq_diagonal, Matrix.posDef_diagonal_iff]
  intro i
  rw [RCLike.ofReal_pos]
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hNB1 : 0 < 1 - N_B := sub_pos.mpr hNB.2
  fin_cases i
  · simpa [radarAltDiag, radarNullDiag] using mul_pos hx1 hNB1
  · simpa [radarAltDiag, radarNullDiag] using mul_pos hx1 hNB.1
  · simpa [radarAltDiag, radarNullDiag] using hx.1

/-- On `Fin 3` (`K = 2`) with `k = 1`, `radarNullState 2 1 N_B` has a zero `|2⟩⟨2|` entry and is
therefore never positive definite. -/
theorem not_posDef_radarNullState_fin_three (N_B : ℝ) :
    ¬ (radarNullState (𝕜 := 𝕜) 2 1 N_B).PosDef := by
  rw [radarNullState_eq_diagonal, Matrix.posDef_diagonal_iff]
  intro hall
  have h2 := hall 2
  have hval : radarNullDiag 2 1 N_B 2 = 0 := by simp [radarNullDiag]
  rw [hval, RCLike.ofReal_zero] at h2
  exact lt_irrefl (0 : 𝕜) h2

end RadarStates

/-! ### Benchmark Parameters and Closed-Form Multi-Pulse Helstrom & Gibbs Analysis -/

section BenchmarkAnalysis

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Benchmark null state `diag(3/5, 2/5, 0)` (`K = 2`, `k = 1`, `N_B = 2/5`). -/
def paperRadarNull : Matrix (Fin 3) (Fin 3) 𝕜 :=
  radarNullState 2 1 (2 / 5)

/-- Benchmark alternative state `diag(3/25, 2/25, 4/5)` (`K = 2`, `k = 1`, `l = 2`, `N_B = 2/5`,
`x = 4/5`). -/
def paperRadarAlt : Matrix (Fin 3) (Fin 3) 𝕜 :=
  radarAltState 2 1 2 (2 / 5) (4 / 5)

/-- Benchmark multi-pulse Bayesian decision threshold `(7/10 * n + 3/2) / (n + 1)`. -/
def radarThreshold (n : ℕ) : ℝ :=
  thresholdSchedule (7 / 10) (3 / 2) 1 1 n

/-- Definitional unfolding of `paperRadarNull`. -/
theorem paperRadarNull_def :
    paperRadarNull (𝕜 := 𝕜) = radarNullState 2 1 (2 / 5) := by rfl

/-- Definitional unfolding of `paperRadarAlt`. -/
theorem paperRadarAlt_def :
    paperRadarAlt (𝕜 := 𝕜) = radarAltState 2 1 2 (2 / 5) (4 / 5) := by rfl

/-- Definitional unfolding of `radarThreshold`. -/
theorem radarThreshold_def (n : ℕ) :
    radarThreshold n = thresholdSchedule (7 / 10) (3 / 2) 1 1 n := by rfl

/-- Explicit diagonal form of `paperRadarNull`. -/
theorem paperRadarNull_eq_diagonal :
    paperRadarNull (𝕜 := 𝕜) =
      Matrix.diagonal fun i : Fin 3 ↦ ((![3 / 5, 2 / 5, 0] i : ℝ) : 𝕜) := by
  rw [paperRadarNull_def, radarNullState_eq_diagonal]
  refine congrArg Matrix.diagonal (funext fun i ↦ congrArg RCLike.ofReal ?_)
  fin_cases i <;> norm_num [radarNullDiag]

/-- Explicit diagonal form of `paperRadarAlt`. -/
theorem paperRadarAlt_eq_diagonal :
    paperRadarAlt (𝕜 := 𝕜) =
      Matrix.diagonal fun i : Fin 3 ↦ ((![3 / 25, 2 / 25, 4 / 5] i : ℝ) : 𝕜) := by
  rw [paperRadarAlt_def, radarAltState_eq_diagonal]
  refine congrArg Matrix.diagonal (funext fun i ↦ congrArg RCLike.ofReal ?_)
  fin_cases i <;> norm_num [radarAltDiag, radarNullDiag]

/-- `paperRadarNull` is a valid density matrix. -/
theorem isDensityMatrix_paperRadarNull : (paperRadarNull (𝕜 := 𝕜)).IsDensityMatrix :=
  isDensityMatrix_radarNullState 2 1 (by constructor <;> norm_num)

/-- `paperRadarAlt` is a valid density matrix. -/
theorem isDensityMatrix_paperRadarAlt : (paperRadarAlt (𝕜 := 𝕜)).IsDensityMatrix :=
  isDensityMatrix_radarAltState 2 1 2 (by constructor <;> norm_num) (by constructor <;> norm_num)

/-- `paperRadarAlt` is strictly positive definite. -/
theorem posDef_paperRadarAlt : (paperRadarAlt (𝕜 := 𝕜)).PosDef :=
  posDef_radarAltState_fin_three (by constructor <;> norm_num) (by constructor <;> norm_num)

/-- `paperRadarNull` is singular (`¬ PosDef`). -/
theorem not_posDef_paperRadarNull : ¬ (paperRadarNull (𝕜 := 𝕜)).PosDef :=
  not_posDef_radarNullState_fin_three (2 / 5)

/-- Lower bound `7 / 10 < radarThreshold n` for all pulse counts `n : ℕ`. -/
theorem radarThreshold_gt_seven_tenths (n : ℕ) : (7 / 10 : ℝ) < radarThreshold n := by
  rw [radarThreshold_def, thresholdSchedule_def]
  have hden : (0 : ℝ) < 1 * (n : ℝ) + 1 := by positivity
  rw [lt_div_iff₀ hden]
  linarith

/-- Strict separation `1 / 5 < radarThreshold n` above the single-pulse likelihood ratio
`1 - x`. -/
theorem radarThreshold_gt_one_fifth (n : ℕ) : (1 / 5 : ℝ) < radarThreshold n :=
  lt_trans (by norm_num) (radarThreshold_gt_seven_tenths n)

/-- Strict separation `(1 / 5) ^ n < radarThreshold n` for every `n : ℕ` (including `n = 0`). -/
theorem one_fifth_pow_lt_radarThreshold (n : ℕ) : (1 / 5 : ℝ) ^ n < radarThreshold n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, radarThreshold_def, thresholdSchedule_def]
    norm_num
  · have hpow : (1 / 5 : ℝ) ^ n ≤ 1 / 5 := by
      simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num) hn
    exact lt_of_le_of_lt hpow (radarThreshold_gt_one_fifth n)

/-- Exact closed-form $n$-pulse Helstrom projector: for every pulse count `n : ℕ`, the optimal
Bayesian detector projects onto the subspace of photon sequences containing at least one
two-photon signal state `|2⟩`. -/
theorem paperRadar_helstromProj_eq (n : ℕ) :
    helstromProj (radarThreshold n)
        (tensorState n (paperRadarAlt (𝕜 := 𝕜)))
        (tensorState n (paperRadarNull (𝕜 := 𝕜))) =
      Matrix.diagonal (fun ω : Fin n → Fin 3 ↦ if ∃ i, ω i = 2 then (1 : 𝕜) else 0) := by
  let r₀ : Fin 3 → ℝ := ![3 / 5, 2 / 5, 0]
  let r₁ : Fin 3 → ℝ := ![3 / 25, 2 / 25, 4 / 5]
  have hdiff : tensorState n (paperRadarAlt (𝕜 := 𝕜)) -
        radarThreshold n • tensorState n (paperRadarNull (𝕜 := 𝕜)) =
      Matrix.diagonal (fun ω : Fin n → Fin 3 ↦
        (((∏ i : Fin n, r₁ (ω i)) - radarThreshold n * ∏ i : Fin n, r₀ (ω i) : ℝ) : 𝕜)) := by
    rw [paperRadarAlt_eq_diagonal, paperRadarNull_eq_diagonal,
      tensorState_diagonal_real, tensorState_diagonal_real]
    ext σ τ
    by_cases h : σ = τ <;> simp [r₀, r₁, h, RCLike.real_smul_eq_coe_mul]
  rw [helstromProj_def, hdiff, cfc_diagonal_real]
  refine congrArg Matrix.diagonal (funext fun ω ↦ ?_)
  have hr₁_pos (a : Fin 3) : 0 < r₁ a := by fin_cases a <;> norm_num [r₁]
  by_cases hex : ∃ i : Fin n, ω i = 2
  · have ⟨i₀, hi₀⟩ := hex
    have hprod₀ : (∏ i : Fin n, r₀ (ω i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [r₀, hi₀])
    have hpos : 0 < (∏ i : Fin n, r₁ (ω i)) - radarThreshold n * ∏ i : Fin n, r₀ (ω i) := by
      rw [hprod₀, mul_zero, sub_zero]
      exact Finset.prod_pos fun i _ ↦ hr₁_pos (ω i)
    simp [Set.indicator_of_mem, hex, hpos]
  · have hall : ∀ i : Fin n, ω i ≠ 2 := by simpa using hex
    have hsite (i : Fin n) : r₁ (ω i) = (1 / 5 : ℝ) * r₀ (ω i) ∧ 0 < r₀ (ω i) := by
      have hne := hall i
      match hω : ω i with
      | 0 => norm_num [r₀, r₁]
      | 1 => norm_num [r₀, r₁]
      | 2 => exact False.elim (hne hω)
    have hprod_eq : (∏ i : Fin n, r₁ (ω i)) = (1 / 5 : ℝ) ^ n * ∏ i : Fin n, r₀ (ω i) := by
      simp_rw [fun i ↦ (hsite i).1]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hneg :
        (∏ i : Fin n, r₁ (ω i)) - radarThreshold n * ∏ i : Fin n, r₀ (ω i) < 0 := by
      rw [hprod_eq, ← sub_mul]
      exact mul_neg_of_neg_of_pos
        (sub_neg.mpr (one_fifth_pow_lt_radarThreshold n))
        (Finset.prod_pos fun i _ ↦ (hsite i).2)
    have hnot_mem :
        (∏ i : Fin n, r₁ (ω i)) - radarThreshold n * ∏ i : Fin n, r₀ (ω i) ∉
          Set.Ioi (0 : ℝ) := by
      simp [not_lt.mpr hneg.le]
    simp [Set.indicator_of_notMem hnot_mem, hex]

/-- Under the equilibrium null strategy `optimalAttackerNull n paperRadarNull`, the multi-pulse
false-alarm rate is identically zero for every `n : ℕ` (independent of `λ` and `β_n`). -/
theorem paperRadar_falseAlarmRate_eq_zero (n : ℕ) :
    falseAlarmRate
        (helstromProj (radarThreshold n)
          (tensorState n (paperRadarAlt (𝕜 := 𝕜)))
          (tensorState n (paperRadarNull (𝕜 := 𝕜))))
        (optimalAttackerNull n (paperRadarNull (𝕜 := 𝕜))) = 0 := by
  let r₀ : Fin 3 → ℝ := ![3 / 5, 2 / 5, 0]
  rw [falseAlarmRate_def, optimalAttackerNull_def, paperRadar_helstromProj_eq,
    paperRadarNull_eq_diagonal, tensorState_diagonal_real]
  have hzero : Matrix.diagonal (fun ω : Fin n → Fin 3 ↦ if ∃ i, ω i = 2 then (1 : 𝕜) else 0) *
      Matrix.diagonal (fun ω : Fin n → Fin 3 ↦ ((∏ i : Fin n, r₀ (ω i) : ℝ) : 𝕜)) = 0 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext σ τ
    by_cases hστ : σ = τ
    · subst hστ
      simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply]
      split_ifs with hex
      · obtain ⟨i₀, hi₀⟩ := hex
        have hp : (∏ i : Fin n, r₀ (σ i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [r₀, hi₀])
        simp [hp]
      · simp
    · simp [hστ]
  rw [hzero, Matrix.trace_zero, map_zero]

private lemma one_sub_paperRadar_helstromProj_eq (n : ℕ) :
    (1 : Matrix (Fin n → Fin 3) (Fin n → Fin 3) 𝕜) -
      helstromProj (radarThreshold n)
        (tensorState n (paperRadarAlt (𝕜 := 𝕜)))
        (tensorState n (paperRadarNull (𝕜 := 𝕜))) =
      Matrix.diagonal (fun ω : Fin n → Fin 3 ↦ if ∃ i, ω i = 2 then (0 : 𝕜) else 1) := by
  rw [paperRadar_helstromProj_eq]
  ext σ τ
  by_cases h : σ = τ
  · subst h; by_cases hex : ∃ i, σ i = 2 <;> simp [hex]
  · simp [h]

private lemma re_trace_one_sub_helstromProj_mul_diagonal (n : ℕ) (d : (Fin n → Fin 3) → ℝ) :
    RCLike.re (((1 : Matrix (Fin n → Fin 3) (Fin n → Fin 3) 𝕜) -
        helstromProj (radarThreshold n)
          (tensorState n (paperRadarAlt (𝕜 := 𝕜)))
          (tensorState n (paperRadarNull (𝕜 := 𝕜)))) *
      Matrix.diagonal (fun ω ↦ (d ω : 𝕜))).trace =
      ∑ ω : Fin n → Fin 3, if ∃ i, ω i = 2 then 0 else d ω := by
  rw [one_sub_paperRadar_helstromProj_eq, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, map_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hex : ∃ i, ω i = 2
  · simp [hex]
  · simp only [hex, ↓reduceIte, one_mul, RCLike.ofReal_re]

/-- In the distortion-free baseline, the multi-pulse miss rate equals
`(1 / 5) ^ n = (1 - x) ^ n`. -/
theorem paperRadar_untainted_missRate_eq (n : ℕ) :
    1 - detectionRate
        (helstromProj (radarThreshold n)
          (tensorState n (paperRadarAlt (𝕜 := 𝕜)))
          (tensorState n (paperRadarNull (𝕜 := 𝕜))))
        (tensorState n (paperRadarAlt (𝕜 := 𝕜))) = (1 / 5 : ℝ) ^ n := by
  have hdens : (tensorState n (paperRadarAlt (𝕜 := 𝕜))).IsDensityMatrix :=
    IsDensityMatrix.tensorState n isDensityMatrix_paperRadarAlt
  have halt : tensorState n (paperRadarAlt (𝕜 := 𝕜)) =
      Matrix.diagonal fun ω : Fin n → Fin 3 ↦
        ((∏ i : Fin n, (![3 / 25, 2 / 25, 4 / 5] : Fin 3 → ℝ) (ω i) : ℝ) : 𝕜) := by
    rw [paperRadarAlt_eq_diagonal, tensorState_diagonal_real]
  rw [one_sub_detectionRate_eq hdens]
  nth_rw 2 [halt]
  rw [re_trace_one_sub_helstromProj_mul_diagonal, sum_ite_not_exists_two_prod]
  norm_num

/-- Partition function `Z_n(β) = (1 / 5)^n + (1 - (1 / 5)^n) * exp(-β⁻¹)` of the Gibbs-distorted
benchmark state under `H_1`. -/
def paperRadarGibbsPartition (n : ℕ) (β : ℝ) : ℝ :=
  (1 / 5 : ℝ) ^ n + (1 - (1 / 5 : ℝ) ^ n) * Real.exp (-β⁻¹)

/-- Definitional unfolding of `paperRadarGibbsPartition`. -/
theorem paperRadarGibbsPartition_def (n : ℕ) (β : ℝ) :
    paperRadarGibbsPartition n β =
      (1 / 5 : ℝ) ^ n + (1 - (1 / 5 : ℝ) ^ n) * Real.exp (-β⁻¹) := by rfl

/-- Strict positivity of `paperRadarGibbsPartition n β` for all `n : ℕ` and `β : ℝ`. -/
theorem paperRadarGibbsPartition_pos (n : ℕ) (β : ℝ) :
    0 < paperRadarGibbsPartition n β := by
  rw [paperRadarGibbsPartition_def]
  have hpow_pos : (0 : ℝ) < (1 / 5 : ℝ) ^ n := by positivity
  have hnonneg : 0 ≤ (1 - (1 / 5 : ℝ) ^ n) * Real.exp (-β⁻¹) :=
    mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))) (Real.exp_pos _).le
  linarith

/-- Closed-form diagonal representation of the optimal Gibbs-distorted alternative state
`optimalAttackerAlt n β paperRadarAlt P_n` for all `n : ℕ` and `β : ℝ`. -/
theorem paperRadar_optimalAttackerAlt_eq_diagonal (n : ℕ) (β : ℝ) :
    let P_n := helstromProj (radarThreshold n)
      (tensorState n (paperRadarAlt (𝕜 := 𝕜)))
      (tensorState n (paperRadarNull (𝕜 := 𝕜)))
    optimalAttackerAlt n β (paperRadarAlt (𝕜 := 𝕜)) P_n =
      Matrix.diagonal (fun ω : Fin n → Fin 3 ↦
        (((if ∃ i, ω i = 2 then
            (∏ i : Fin n, (![3 / 25, 2 / 25, 4 / 5] : Fin 3 → ℝ) (ω i)) * Real.exp (-β⁻¹)
          else
            ∏ i : Fin n, (![3 / 25, 2 / 25, 4 / 5] : Fin 3 → ℝ) (ω i)) /
          paperRadarGibbsPartition n β : ℝ) : 𝕜)) := by
  intro P_n
  let r₁ : Fin 3 → ℝ := ![3 / 25, 2 / 25, 4 / 5]
  have hr₁_pos (a : Fin 3) : 0 < r₁ a := by fin_cases a <;> norm_num [r₁]
  have hP : P_n = Matrix.diagonal (fun ω : Fin n → Fin 3 ↦
      (((if ∃ i, ω i = 2 then (1 : ℝ) else 0) : ℝ) : 𝕜)) := by
    dsimp only [P_n]
    rw [paperRadar_helstromProj_eq]
    exact congrArg Matrix.diagonal (funext fun ω ↦ by split_ifs <;> simp)
  have hsub : cfc Real.log (tensorState n (paperRadarAlt (𝕜 := 𝕜))) - β⁻¹ • P_n =
      Matrix.diagonal (fun ω : Fin n → Fin 3 ↦
        ((Real.log (∏ i : Fin n, r₁ (ω i)) -
            β⁻¹ * (if ∃ i, ω i = 2 then 1 else 0) : ℝ) : 𝕜)) := by
    rw [paperRadarAlt_eq_diagonal, tensorState_diagonal_real, cfc_diagonal_real, hP]
    ext σ τ
    by_cases h : σ = τ
    · subst h; by_cases hex : ∃ i, σ i = 2 <;> simp [r₁, hex, RCLike.real_smul_eq_coe_mul]
    · simp [h]
  let wExp : (Fin n → Fin 3) → ℝ := fun ω ↦
    if ∃ i, ω i = 2 then (∏ i : Fin n, r₁ (ω i)) * Real.exp (-β⁻¹)
    else ∏ i : Fin n, r₁ (ω i)
  have hexp : NormedSpace.exp
        (cfc Real.log (tensorState n (paperRadarAlt (𝕜 := 𝕜))) - β⁻¹ • P_n) =
      Matrix.diagonal (fun ω : Fin n → Fin 3 ↦ ((wExp ω : ℝ) : 𝕜)) := by
    rw [hsub, Matrix.exp_diagonal]
    refine congrArg Matrix.diagonal (funext fun ω ↦ ?_)
    rw [Pi.exp_def]; dsimp only; rw [RCLike.exp_ofReal]
    congr 1
    have hp_pos : 0 < ∏ i : Fin n, r₁ (ω i) := Finset.prod_pos fun i _ ↦ hr₁_pos (ω i)
    dsimp only [wExp]
    split_ifs
    · rw [mul_one, sub_eq_add_neg, Real.exp_add, Real.exp_log hp_pos]
    · rw [mul_zero, sub_zero, Real.exp_log hp_pos]
  have hZ : RCLike.re (NormedSpace.exp
        (cfc Real.log (tensorState n (paperRadarAlt (𝕜 := 𝕜))) - β⁻¹ • P_n)).trace =
      paperRadarGibbsPartition n β := by
    rw [hexp, Matrix.trace_diagonal, map_sum]
    simp only [RCLike.ofReal_re]
    have hsplit (ω : Fin n → Fin 3) :
        wExp ω = (∏ i : Fin n, r₁ (ω i)) * Real.exp (-β⁻¹) +
          (1 - Real.exp (-β⁻¹)) * (if ∃ i, ω i = 2 then 0 else ∏ i : Fin n, r₁ (ω i)) := by
      dsimp only [wExp]; split_ifs <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      sum_prod_fin_three, sum_ite_not_exists_two_prod, paperRadarGibbsPartition_def]
    norm_num [r₁]; ring
  rw [optimalAttackerAlt_eq_exp_div, hZ, hexp]
  ext σ τ
  by_cases h : σ = τ
  · subst h
    by_cases hex : ∃ i, σ i = 2 <;>
      simp [wExp, r₁, hex, RCLike.real_smul_eq_coe_mul, div_eq_inv_mul]
  · simp [h]

/-- Exact closed-form multi-pulse miss rate under the attacker's optimal Gibbs strategy:
`(1 / 5)^n / ((1 / 5)^n + (1 - (1 / 5)^n) * exp(-β⁻¹))`. -/
theorem paperRadar_gibbs_missRate_eq (n : ℕ) (β : ℝ) :
    let P_n := helstromProj (radarThreshold n)
      (tensorState n (paperRadarAlt (𝕜 := 𝕜)))
      (tensorState n (paperRadarNull (𝕜 := 𝕜)))
    1 - detectionRate P_n (optimalAttackerAlt n β (paperRadarAlt (𝕜 := 𝕜)) P_n) =
      (1 / 5 : ℝ) ^ n / paperRadarGibbsPartition n β := by
  intro P_n
  have hdens : (optimalAttackerAlt n β (paperRadarAlt (𝕜 := 𝕜)) P_n).IsDensityMatrix :=
    IsDensityMatrix.optimalAttackerAlt n β (paperRadarAlt (𝕜 := 𝕜))
      (isHermitian_helstromProj _ _ _)
  have hdiag := paperRadar_optimalAttackerAlt_eq_diagonal (𝕜 := 𝕜) n β
  dsimp only at hdiag
  rw [one_sub_detectionRate_eq hdens, show P_n = _ from rfl, hdiag,
    re_trace_one_sub_helstromProj_mul_diagonal]
  have hsum_eq : (∑ ω : Fin n → Fin 3,
      if ∃ i, ω i = 2 then (0 : ℝ)
      else ((if ∃ i, ω i = 2 then
          (∏ i : Fin n, (![3 / 25, 2 / 25, 4 / 5] : Fin 3 → ℝ) (ω i)) * Real.exp (-β⁻¹)
        else ∏ i : Fin n, (![3 / 25, 2 / 25, 4 / 5] : Fin 3 → ℝ) (ω i)) /
          paperRadarGibbsPartition n β)) =
      (∑ ω : Fin n → Fin 3,
        if ∃ i, ω i = 2 then (0 : ℝ)
        else ∏ i : Fin n, (![3 / 25, 2 / 25, 4 / 5] : Fin 3 → ℝ) (ω i)) /
        paperRadarGibbsPartition n β := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    split_ifs <;> simp
  rw [hsum_eq, sum_ite_not_exists_two_prod]
  norm_num

/-- Exact closed-form multi-pulse detection rate under the attacker's optimal Gibbs strategy. -/
theorem paperRadar_gibbs_detectionRate_eq (n : ℕ) (β : ℝ) :
    let P_n := helstromProj (radarThreshold n)
      (tensorState n (paperRadarAlt (𝕜 := 𝕜)))
      (tensorState n (paperRadarNull (𝕜 := 𝕜)))
    detectionRate P_n (optimalAttackerAlt n β (paperRadarAlt (𝕜 := 𝕜)) P_n) =
      (1 - (1 / 5 : ℝ) ^ n) * Real.exp (-β⁻¹) / paperRadarGibbsPartition n β := by
  intro P_n
  have hmiss := paperRadar_gibbs_missRate_eq (𝕜 := 𝕜) n β
  dsimp only at hmiss
  have hsum : (1 / 5 : ℝ) ^ n / paperRadarGibbsPartition n β +
      (1 - (1 / 5 : ℝ) ^ n) * Real.exp (-β⁻¹) / paperRadarGibbsPartition n β = 1 := by
    rw [← add_div, ← paperRadarGibbsPartition_def,
      div_self (paperRadarGibbsPartition_pos n β).ne']
  linarith

/-- At `n = 1` and `0 < β`, the optimal Gibbs attacker strictly enhances the low-photon vacuum
state `|0⟩⟨0|` above `3 / 25` and background-noise state `|1⟩⟨1|` above `2 / 25`, while strictly
attenuating the reflective two-photon signal state `|2⟩⟨2|` below `4 / 5`. -/
theorem paperRadar_singlePulse_photon_shift {β : ℝ} (hβ : 0 < β) :
    let P₁ := helstromProj (radarThreshold 1)
      (tensorState 1 (paperRadarAlt (𝕜 := 𝕜)))
      (tensorState 1 (paperRadarNull (𝕜 := 𝕜)))
    let σ₁ := optimalAttackerAlt 1 β (paperRadarAlt (𝕜 := 𝕜)) P₁
    3 / 25 < RCLike.re (σ₁ (fun _ ↦ 0) (fun _ ↦ 0)) ∧
      2 / 25 < RCLike.re (σ₁ (fun _ ↦ 1) (fun _ ↦ 1)) ∧
      RCLike.re (σ₁ (fun _ ↦ 2) (fun _ ↦ 2)) < 4 / 5 := by
  intro P₁ σ₁
  have hdiag := paperRadar_optimalAttackerAlt_eq_diagonal (𝕜 := 𝕜) 1 β
  dsimp only at hdiag
  change 3 / 25 < RCLike.re ((optimalAttackerAlt 1 β (paperRadarAlt (𝕜 := 𝕜)) P₁)
        (fun _ ↦ 0) (fun _ ↦ 0)) ∧
      2 / 25 < RCLike.re ((optimalAttackerAlt 1 β (paperRadarAlt (𝕜 := 𝕜)) P₁)
        (fun _ ↦ 1) (fun _ ↦ 1)) ∧
      RCLike.re ((optimalAttackerAlt 1 β (paperRadarAlt (𝕜 := 𝕜)) P₁)
        (fun _ ↦ 2) (fun _ ↦ 2)) < 4 / 5
  rw [hdiag]
  have hexp_lt : Real.exp (-β⁻¹) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr hβ))
  have hZ_pos : 0 < paperRadarGibbsPartition 1 β := paperRadarGibbsPartition_pos 1 β
  have hZ_lt : paperRadarGibbsPartition 1 β < 1 := by
    rw [paperRadarGibbsPartition_def, pow_one]; linarith
  have h0_ne : ¬ ∃ i : Fin 1, (fun _ : Fin 1 ↦ (0 : Fin 3)) i = 2 := by decide
  have h1_ne : ¬ ∃ i : Fin 1, (fun _ : Fin 1 ↦ (1 : Fin 3)) i = 2 := by decide
  simp only [Matrix.diagonal_apply_eq, RCLike.ofReal_re, h0_ne, h1_ne, exists_const,
    ↓reduceIte, Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨by rw [lt_div_iff₀ hZ_pos]; nlinarith, by rw [lt_div_iff₀ hZ_pos]; nlinarith, ?_⟩
  rw [div_lt_iff₀ hZ_pos, paperRadarGibbsPartition_def, pow_one]
  linarith

/-- Strict monotonicity of the multi-pulse Gibbs detection rate in the KL regularization
weight `β`: for `0 < n` and `0 < β₁ < β₂`, stronger regularization yields strictly higher
detection rate. -/
theorem paperRadar_detectionRate_gibbs_strictMono {n : ℕ} (hn : 0 < n)
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) :
    let P_n := helstromProj (radarThreshold n)
      (tensorState n (paperRadarAlt (𝕜 := 𝕜)))
      (tensorState n (paperRadarNull (𝕜 := 𝕜)))
    detectionRate P_n (optimalAttackerAlt n β₁ (paperRadarAlt (𝕜 := 𝕜)) P_n) <
      detectionRate P_n (optimalAttackerAlt n β₂ (paperRadarAlt (𝕜 := 𝕜)) P_n) := by
  intro P_n
  have hm₁ := paperRadar_gibbs_missRate_eq (𝕜 := 𝕜) n β₁
  have hm₂ := paperRadar_gibbs_missRate_eq (𝕜 := 𝕜) n β₂
  dsimp only at hm₁ hm₂
  have hexp : Real.exp (-β₁⁻¹) < Real.exp (-β₂⁻¹) :=
    Real.exp_lt_exp.mpr (neg_lt_neg (inv_strictAnti₀ hβ₁ hβ₁₂))
  have hpow_pos : 0 < (1 / 5 : ℝ) ^ n := by positivity
  have hpow_lt : (1 / 5 : ℝ) ^ n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hn.ne'
  have hZ₁_pos : 0 < paperRadarGibbsPartition n β₁ := paperRadarGibbsPartition_pos n β₁
  have hZ_lt : paperRadarGibbsPartition n β₁ < paperRadarGibbsPartition n β₂ := by
    rw [paperRadarGibbsPartition_def, paperRadarGibbsPartition_def]; nlinarith
  have hdiv := div_lt_div_of_pos_left hpow_pos hZ₁_pos hZ_lt
  linarith

/-- For every pulse count `0 < n` and regularization weight `0 < β`, the optimal Gibbs attack
strictly degrades the detection rate relative to the untainted baseline. -/
theorem paperRadar_detectionRate_gibbs_lt_untainted {n : ℕ} (hn : 0 < n)
    {β : ℝ} (hβ : 0 < β) :
    let P_n := helstromProj (radarThreshold n)
      (tensorState n (paperRadarAlt (𝕜 := 𝕜)))
      (tensorState n (paperRadarNull (𝕜 := 𝕜)))
    detectionRate P_n (optimalAttackerAlt n β (paperRadarAlt (𝕜 := 𝕜)) P_n) <
      detectionRate P_n (tensorState n (paperRadarAlt (𝕜 := 𝕜))) := by
  intro P_n
  have hm_gibbs := paperRadar_gibbs_missRate_eq (𝕜 := 𝕜) n β
  have hm_unt := paperRadar_untainted_missRate_eq (𝕜 := 𝕜) n
  dsimp only at hm_gibbs
  have hexp_lt : Real.exp (-β⁻¹) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr hβ))
  have hpow_pos : 0 < (1 / 5 : ℝ) ^ n := by positivity
  have hpow_lt : (1 / 5 : ℝ) ^ n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hn.ne'
  have hZ_pos : 0 < paperRadarGibbsPartition n β := paperRadarGibbsPartition_pos n β
  have hZ_lt : paperRadarGibbsPartition n β < 1 := by
    rw [paperRadarGibbsPartition_def]; nlinarith
  have hdiv : (1 / 5 : ℝ) ^ n < (1 / 5 : ℝ) ^ n / paperRadarGibbsPartition n β := by
    rw [lt_div_iff₀ hZ_pos]; nlinarith
  linarith

/-- Multi-pulse Werner product separability: for all `n : ℕ` and `β : ℝ`, the benchmark optimal
Gibbs state `optimalAttackerAlt n β paperRadarAlt P_n` is a convex mixture of product density
matrices (`IsConvexProductSeparable`). -/
theorem paperRadar_isConvexProductSeparable_optimalAttackerAlt (n : ℕ) (β : ℝ) :
    let P_n := helstromProj (radarThreshold n)
      (tensorState n (paperRadarAlt (𝕜 := 𝕜)))
      (tensorState n (paperRadarNull (𝕜 := 𝕜)))
    IsConvexProductSeparable n (optimalAttackerAlt n β (paperRadarAlt (𝕜 := 𝕜)) P_n) := by
  intro P_n
  let r₁ : Fin 3 → ℝ := ![3 / 25, 2 / 25, 4 / 5]
  let d : (Fin n → Fin 3) → ℝ := fun ω ↦
    β⁻¹ * (if ∃ i, ω i = 2 then 1 else 0) - Real.log (∏ i : Fin n, r₁ (ω i))
  have hH_eq : β⁻¹ • P_n - cfc Real.log (tensorState n (paperRadarAlt (𝕜 := 𝕜))) =
      Matrix.diagonal (fun ω ↦ (d ω : 𝕜)) := by
    dsimp only [P_n]
    rw [paperRadar_helstromProj_eq, paperRadarAlt_eq_diagonal,
      tensorState_diagonal_real, cfc_diagonal_real]
    ext σ τ
    by_cases h : σ = τ
    · subst h; by_cases hex : ∃ i, σ i = 2 <;> simp [d, r₁, hex, RCLike.real_smul_eq_coe_mul]
    · simp [h]
  rw [optimalAttackerAlt_def, hH_eq]
  exact isConvexProductSeparable_gibbsDensity_diagonal n d

/-- When `1 ≤ lam`, the Gibbs miss rate under `β_n = regParam lam n = lam ^ n` is bounded above by
`Real.exp 1 * (1 / 5) ^ n` for every `n : ℕ`. -/
theorem paperRadar_gibbs_missRate_le_of_one_le_lam {lam : ℝ} (hlam : 1 ≤ lam) (n : ℕ) :
    let P_n := helstromProj (radarThreshold n)
      (tensorState n (paperRadarAlt (𝕜 := 𝕜)))
      (tensorState n (paperRadarNull (𝕜 := 𝕜)))
    1 - detectionRate P_n
        (optimalAttackerAlt n (regParam lam n) (paperRadarAlt (𝕜 := 𝕜)) P_n) ≤
      Real.exp 1 * (1 / 5 : ℝ) ^ n := by
  intro P_n
  have hm := paperRadar_gibbs_missRate_eq (𝕜 := 𝕜) n (regParam lam n)
  dsimp only at hm; rw [hm]
  have hβ_ge : 1 ≤ regParam lam n := by rw [regParam_def]; exact one_le_pow₀ hlam
  have hexp_ge : Real.exp (-1) ≤ Real.exp (-(regParam lam n)⁻¹) :=
    Real.exp_le_exp.mpr (neg_le_neg (inv_le_one_of_one_le₀ hβ_ge))
  have hexp_le_one : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hpow_nonneg : 0 ≤ (1 / 5 : ℝ) ^ n := by positivity
  have hpow_le_one : (1 / 5 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hZ_ge : Real.exp (-1) ≤ paperRadarGibbsPartition n (regParam lam n) := by
    rw [paperRadarGibbsPartition_def]; nlinarith
  rw [div_le_iff₀ (paperRadarGibbsPartition_pos n (regParam lam n))]
  calc (1 / 5 : ℝ) ^ n
      = (Real.exp 1 * (1 / 5 : ℝ) ^ n) * Real.exp (-1) := by
          rw [mul_right_comm, ← Real.exp_add]; norm_num
    _ ≤ (Real.exp 1 * (1 / 5 : ℝ) ^ n) * paperRadarGibbsPartition n (regParam lam n) :=
        mul_le_mul_of_nonneg_left hZ_ge (by positivity)

/-- When `1 ≤ lam`, the multi-pulse Gibbs miss rate under `regParam lam n` converges exponentially
to `0` as `n → ∞`. -/
theorem tendsto_paperRadar_gibbs_missRate_zero_of_one_le_lam {lam : ℝ} (hlam : 1 ≤ lam) :
    Tendsto (fun n : ℕ ↦
      let P_n := helstromProj (radarThreshold n)
        (tensorState n (paperRadarAlt (𝕜 := 𝕜)))
        (tensorState n (paperRadarNull (𝕜 := 𝕜)))
      1 - detectionRate P_n
        (optimalAttackerAlt n (regParam lam n) (paperRadarAlt (𝕜 := 𝕜)) P_n))
      atTop (𝓝 0) := by
  have hupper : Tendsto (fun n : ℕ ↦ Real.exp 1 * (1 / 5 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := Real.exp 1)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 5 : ℝ)) (by norm_num) (by norm_num))
  refine squeeze_zero (fun n ↦ ?_) (paperRadar_gibbs_missRate_le_of_one_le_lam hlam) hupper
  dsimp only
  have hm := paperRadar_gibbs_missRate_eq (𝕜 := 𝕜) n (regParam lam n)
  dsimp only at hm; rw [hm]
  exact div_nonneg (by positivity) (paperRadarGibbsPartition_pos n _).le

private lemma one_add_quad_le_pow {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    1 + (n : ℝ) * δ + (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [pow_succ (1 + δ) k, Nat.cast_add, Nat.cast_one]
      have hk : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 3 := by
        have hk1 : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
          rcases Nat.eq_zero_or_pos k with rfl | hpos
          · simp
          · have hge : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hpos
            nlinarith
        exact mul_nonneg (div_nonneg hk1 (by norm_num)) (pow_nonneg hδ 3)
      have hmul : (1 + (k : ℝ) * δ + (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2) * (1 + δ) ≤
          (1 + δ) ^ k * (1 + δ) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have hid : (1 + (k : ℝ) * δ + (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2) * (1 + δ) =
          (1 + ((k : ℝ) + 1) * δ + ((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) / 2 * δ ^ 2) +
            (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 3 := by ring
      linarith

/-- When `0 < lam < 1` (`β_n = lam ^ n → 0`) without local diamond-norm robustness constraints,
the unconstrained Gibbs miss rate converges to `1` as `n → ∞`, motivating local norm constraints
on the attacker's quantum operations. -/
theorem tendsto_paperRadar_gibbs_missRate_one_of_lam_lt_one
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_lt : lam < 1) :
    Tendsto (fun n : ℕ ↦
      let P_n := helstromProj (radarThreshold n)
        (tensorState n (paperRadarAlt (𝕜 := 𝕜)))
        (tensorState n (paperRadarNull (𝕜 := 𝕜)))
      1 - detectionRate P_n
        (optimalAttackerAlt n (regParam lam n) (paperRadarAlt (𝕜 := 𝕜)) P_n))
      atTop (𝓝 1) := by
  set μ : ℝ := lam⁻¹
  have hμ_gt : 1 < μ := (one_lt_inv₀ hlam_pos).mpr hlam_lt
  set δ : ℝ := μ - 1
  have hδ_pos : 0 < δ := sub_pos.mpr hμ_gt
  have hquad_atTop : Tendsto (fun n : ℕ ↦ μ ^ n - (n : ℝ) * Real.log 5) atTop atTop := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * (Real.log 5 + 1) / δ ^ 2 + 1)
    refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn_real : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hcoeff : Real.log 5 + 1 ≤ ((n : ℝ) - 1) / 2 * δ ^ 2 := by
      have hdiv : 2 * (Real.log 5 + 1) / δ ^ 2 ≤ (n : ℝ) - 1 := by
        linarith [lt_of_lt_of_le hN hn_real]
      rw [div_le_iff₀ (pow_pos hδ_pos 2)] at hdiv
      linarith
    have hpow : 1 + (n : ℝ) * δ + (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2 ≤ μ ^ n := by
      simpa [δ] using one_add_quad_le_pow hδ_pos.le n
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hexp_zero : Tendsto (fun n : ℕ ↦ (5 : ℝ) ^ n * Real.exp (-(μ ^ n))) atTop (𝓝 0) := by
    have hrew : (fun n : ℕ ↦ (5 : ℝ) ^ n * Real.exp (-(μ ^ n))) =
        fun n : ℕ ↦ Real.exp (-((μ ^ n) - (n : ℝ) * Real.log 5)) := by
      funext n
      have h5 : (5 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 5) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5), mul_comm]
      rw [h5, ← Real.exp_add]; congr 1; ring
    rw [hrew]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hquad_atTop)
  have hratio_zero :
      Tendsto (fun n : ℕ ↦ ((5 : ℝ) ^ n - 1) * Real.exp (-(μ ^ n))) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ ?_)
      (fun n ↦ mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) hexp_zero
    exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (Real.exp_pos _).le
  have hlim : Tendsto (fun n : ℕ ↦ (1 + ((5 : ℝ) ^ n - 1) * Real.exp (-(μ ^ n)))⁻¹)
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + ((5 : ℝ) ^ n - 1) * Real.exp (-(μ ^ n))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hratio_zero
    simpa using h1.inv₀ one_ne_zero
  refine hlim.congr fun n ↦ ?_
  dsimp only
  have hm := paperRadar_gibbs_missRate_eq (𝕜 := 𝕜) n (regParam lam n)
  dsimp only at hm
  rw [hm, paperRadarGibbsPartition_def]
  have hβ_inv : (regParam lam n)⁻¹ = μ ^ n := by rw [regParam_def, ← inv_pow]
  have h5_ne : (5 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have h15 : (1 / 5 : ℝ) ^ n = ((5 : ℝ) ^ n)⁻¹ := by rw [one_div, inv_pow]
  rw [hβ_inv, h15]
  field_simp [h5_ne]

end BenchmarkAnalysis

/-! ### Benchmark Stackelberg Game and Locally Robust Amplitude-Damping Spoofing Channel -/

section SpoofingChannel

/-- Instantiation of `StackelbergGame` on the benchmark three-level photonic radar (`Fin 3`)
with pulse count `n` and KL regularization parameter `lam > 0`. -/
@[expose] def paperRadarStackelbergGame (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    StackelbergGame ℂ (Fin 3) where
  sampleCount := n
  nullState := paperRadarNull
  altState := paperRadarAlt
  nullState_isDensity := isDensityMatrix_paperRadarNull
  altState_isDensity := isDensityMatrix_paperRadarAlt
  costNull := 7 / 10 * n + 3 / 2
  costAlt := n + 1
  costNull_pos := by positivity
  costAlt_pos := by positivity
  regWeight := regParam lam n
  regWeight_pos := regParam_pos hlam n

/-- The leader strategy of `paperRadarStackelbergGame` coincides with the Helstrom projector at
threshold `radarThreshold n`. -/
@[simp]
theorem paperRadarStackelbergGame_detectorStrategy_eq (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (paperRadarStackelbergGame n hlam).detectorStrategy =
      helstromProj (radarThreshold n)
        (tensorState n (paperRadarAlt (𝕜 := ℂ)))
        (tensorState n (paperRadarNull (𝕜 := ℂ))) := by
  have hratio : (7 / 10 * (n : ℝ) + 3 / 2) / ((n : ℝ) + 1) = radarThreshold n := by
    rw [radarThreshold_def, thresholdSchedule_def]
    ring
  rw [StackelbergGame.detectorStrategy_def]
  dsimp only [paperRadarStackelbergGame]
  rw [hratio]
  rfl

/-- Counterfactual Bayesian optimality of the passive radar detector in
`paperRadarStackelbergGame`. -/
theorem paperRadarStackelbergGame_detector_optimal (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    {P : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ} (hP : IsEffect P) :
    IsEffect (paperRadarStackelbergGame n hlam).detectorStrategy ∧
      bayesianRisk (7 / 10 * n + 3 / 2) (n + 1)
        (paperRadarStackelbergGame n hlam).detectorStrategy
        (tensorState n paperRadarAlt) (tensorState n paperRadarNull) ≤
      bayesianRisk (7 / 10 * n + 3 / 2) (n + 1) P
        (tensorState n paperRadarAlt) (tensorState n paperRadarNull) :=
  (paperRadarStackelbergGame n hlam).detectorStrategy_optimal hP

/-- Equilibrium optimality and strict uniqueness of the follower's distorted states in
`paperRadarStackelbergGame` (established without positive definiteness of `paperRadarNull`). -/
theorem paperRadarStackelbergGame_attacker_optimal (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    {σ₁ σ₀ : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ}
    (hσ₁ : σ₁.IsDensityMatrix) (hσ₀ : σ₀.IsDensityMatrix) :
    let G := paperRadarStackelbergGame n hlam
    G.attackerAltStrategy.IsDensityMatrix ∧
      G.attackerNullStrategy.IsDensityMatrix ∧
      attackerUtility n (regParam lam n) paperRadarNull paperRadarAlt G.detectorStrategy
        G.attackerAltStrategy G.attackerNullStrategy ≤
      attackerUtility n (regParam lam n) paperRadarNull paperRadarAlt G.detectorStrategy
        σ₁ σ₀ ∧
      (attackerUtility n (regParam lam n) paperRadarNull paperRadarAlt G.detectorStrategy
          σ₁ σ₀ =
        attackerUtility n (regParam lam n) paperRadarNull paperRadarAlt G.detectorStrategy
          G.attackerAltStrategy G.attackerNullStrategy ↔
        σ₁ = G.attackerAltStrategy ∧ σ₀ = G.attackerNullStrategy) :=
  (paperRadarStackelbergGame n hlam).attackerStrategies_optimal posDef_paperRadarAlt hσ₁ hσ₀

/-- Amplitude-damping physical spoofing Kraus family on `Fin 3` that damps the two-photon signal
state `|2⟩` into the vacuum state `|0⟩` with probability `γ ∈ [0, 1]` while preserving `|0⟩`
and `|1⟩`. -/
def radarSpoofingKraus (γ : ℝ) : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![Matrix.single 0 0 1 + Matrix.single 1 1 1 +
      ((Real.sqrt (1 - γ) : ℝ) : ℂ) • Matrix.single 2 2 1,
    ((Real.sqrt γ : ℝ) : ℂ) • Matrix.single 2 0 1]

/-- Definitional unfolding of `radarSpoofingKraus`. -/
theorem radarSpoofingKraus_def (γ : ℝ) :
    radarSpoofingKraus γ =
      ![Matrix.single 0 0 1 + Matrix.single 1 1 1 +
          ((Real.sqrt (1 - γ) : ℝ) : ℂ) • Matrix.single 2 2 1,
        ((Real.sqrt γ : ℝ) : ℂ) • Matrix.single 2 0 1] := by rfl

/-- First Kraus operator `K₀ = diag(1, 1, √(1 - γ))` of `radarSpoofingKraus`. -/
@[simp]
theorem radarSpoofingKraus_zero (γ : ℝ) :
    radarSpoofingKraus γ 0 =
      Matrix.single 0 0 1 + Matrix.single 1 1 1 +
        ((Real.sqrt (1 - γ) : ℝ) : ℂ) • Matrix.single 2 2 1 := by rfl

/-- Second Kraus operator `K₁ = √γ |2⟩⟨0|` of `radarSpoofingKraus`. -/
@[simp]
theorem radarSpoofingKraus_one (γ : ℝ) :
    radarSpoofingKraus γ 1 = ((Real.sqrt γ : ℝ) : ℂ) • Matrix.single 2 0 1 := by rfl

private lemma radarSpoofingKraus_zero_eq_diagonal (γ : ℝ) :
    radarSpoofingKraus γ 0 =
      Matrix.diagonal ![(1 : ℂ), (1 : ℂ), ((Real.sqrt (1 - γ) : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- For `γ ∈ [0, 1]`, `radarSpoofingKraus γ` is trace-preserving (`∑ K_k K_kᴴ = 1`). -/
theorem isTracePreservingKraus_radarSpoofingKraus {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    isTracePreservingKraus (radarSpoofingKraus γ) := by
  rw [isTracePreservingKraus_def, Fin.sum_univ_two]
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ.2
  have h0 : radarSpoofingKraus γ 0 * (radarSpoofingKraus γ 0)ᴴ =
      Matrix.diagonal ![(1 : ℂ), (1 : ℂ), ((1 - γ : ℝ) : ℂ)] := by
    have hself : (radarSpoofingKraus γ 0)ᴴ = radarSpoofingKraus γ 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.conj_ofReal]
    rw [hself, radarSpoofingKraus_zero_eq_diagonal, Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
    match i with
    | 0 => simp
    | 1 => simp
    | 2 =>
      dsimp only [Matrix.cons_val]
      rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt h1γ]
  have h1 : radarSpoofingKraus γ 1 * (radarSpoofingKraus γ 1)ᴴ =
      Matrix.diagonal ![(0 : ℂ), (0 : ℂ), (γ : ℂ)] := by
    have hsq : ((Real.sqrt γ : ℝ) : ℂ) * ((Real.sqrt γ : ℝ) : ℂ) = (γ : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt hγ.1]
    ext i j
    simp only [radarSpoofingKraus_one, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.single_apply, Matrix.diagonal_apply, smul_eq_mul,
      Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [hsq]
  rw [h0, h1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Bundled `QuantumInformation.QuantumChannel` induced by `radarSpoofingKraus γ`. -/
def radarSpoofingQuantumChannel {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    QuantumInformation.QuantumChannel (Fin 3) (Fin 3) :=
  toQuantumChannel (radarSpoofingKraus γ) (isTracePreservingKraus_radarSpoofingKraus hγ)

/-- Definitional unfolding of `radarSpoofingQuantumChannel`. -/
theorem radarSpoofingQuantumChannel_def {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    radarSpoofingQuantumChannel hγ =
      toQuantumChannel (radarSpoofingKraus γ)
        (isTracePreservingKraus_radarSpoofingKraus hγ) := by rfl

/-- `radarSpoofingKraus γ` leaves the benchmark null state `paperRadarNull` invariant. -/
theorem krausAction_radarSpoofingKraus_paperRadarNull (γ : ℝ) :
    krausAction (radarSpoofingKraus γ) (paperRadarNull (𝕜 := ℂ)) = paperRadarNull := by
  rw [krausAction_def, Fin.sum_univ_two, paperRadarNull_eq_diagonal]
  ext i j
  simp only [radarSpoofingKraus_zero, radarSpoofingKraus_one, Matrix.add_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.single_apply,
    Matrix.diagonal_apply, smul_eq_mul, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp

/-- Action of `radarSpoofingKraus γ` on `paperRadarAlt`: photon damping transfers weight
`(4 / 5) * γ` from `|2⟩⟨2|` to `|0⟩⟨0|`. -/
theorem krausAction_radarSpoofingKraus_paperRadarAlt {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    krausAction (radarSpoofingKraus γ) (paperRadarAlt (𝕜 := ℂ)) =
      Matrix.diagonal ![(3 / 25 + 4 / 5 * γ : ℂ), (2 / 25 : ℂ), (4 / 5 * (1 - γ) : ℂ)] := by
  rw [krausAction_def, Fin.sum_univ_two]
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ.2
  have hself : (radarSpoofingKraus γ 0)ᴴ = radarSpoofingKraus γ 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.conj_ofReal]
  have hterm0 : (radarSpoofingKraus γ 0)ᴴ * paperRadarAlt (𝕜 := ℂ) * radarSpoofingKraus γ 0 =
      Matrix.diagonal ![(3 / 25 : ℂ), (2 / 25 : ℂ), (4 / 5 * (1 - γ) : ℂ)] := by
    rw [hself, radarSpoofingKraus_zero_eq_diagonal, paperRadarAlt_eq_diagonal,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
    match i with
    | 0 => norm_num
    | 1 => norm_num
    | 2 =>
      dsimp only [Matrix.cons_val]
      rw [RCLike.ofReal_eq_complex_ofReal]
      have hsq : ((Real.sqrt (1 - γ) : ℝ) : ℂ) * ((Real.sqrt (1 - γ) : ℝ) : ℂ) =
          ((1 - γ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt h1γ]
      calc ((Real.sqrt (1 - γ) : ℝ) : ℂ) * ((4 / 5 : ℝ) : ℂ) * ((Real.sqrt (1 - γ) : ℝ) : ℂ)
          = (((Real.sqrt (1 - γ) : ℝ) : ℂ) * ((Real.sqrt (1 - γ) : ℝ) : ℂ)) *
              ((4 / 5 : ℝ) : ℂ) := by ring
        _ = ((1 - γ : ℝ) : ℂ) * ((4 / 5 : ℝ) : ℂ) := by rw [hsq]
        _ = 4 / 5 * (1 - (γ : ℂ)) := by push_cast; ring
  have hterm1 : (radarSpoofingKraus γ 1)ᴴ * paperRadarAlt (𝕜 := ℂ) * radarSpoofingKraus γ 1 =
      Matrix.diagonal ![(4 / 5 * γ : ℂ), (0 : ℂ), (0 : ℂ)] := by
    have hsq : ((Real.sqrt γ : ℝ) : ℂ) * ((Real.sqrt γ : ℝ) : ℂ) = (γ : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt hγ.1]
    have hsq45 : ((Real.sqrt γ : ℝ) : ℂ) * (4 / 5 : ℂ) * ((Real.sqrt γ : ℝ) : ℂ) =
        4 / 5 * (γ : ℂ) := by
      calc ((Real.sqrt γ : ℝ) : ℂ) * (4 / 5 : ℂ) * ((Real.sqrt γ : ℝ) : ℂ)
          = (((Real.sqrt γ : ℝ) : ℂ) * ((Real.sqrt γ : ℝ) : ℂ)) * (4 / 5 : ℂ) := by ring
        _ = (γ : ℂ) * (4 / 5 : ℂ) := by rw [hsq]
        _ = 4 / 5 * (γ : ℂ) := by ring
    rw [paperRadarAlt_eq_diagonal]
    ext i j
    simp only [radarSpoofingKraus_one, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.single_apply, Matrix.diagonal_apply, smul_eq_mul,
      Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [hsq45]
  rw [hterm0, hterm1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma idTensorMap_krausChannelLM_eq {m ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype ι] (K : ι → Matrix m m ℂ) (X : Matrix (m × m) (m × m) ℂ) :
    Matrix.idTensorMap m (krausChannelLM K) X =
      ∑ k : ι, ((1 : Matrix m m ℂ) ⊗ₖ (K k)ᴴ) * X * ((1 : Matrix m m ℂ) ⊗ₖ K k) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rw [Matrix.idTensorMap_apply, krausChannelLM_apply, krausAction_def]
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hL : ∀ p r, ((1 : Matrix m m ℂ) ⊗ₖ (K k)ᴴ) (i₁, i₂) (p, r) =
      if i₁ = p then (K k)ᴴ i₂ r else 0 := fun p r ↦ by
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hR : ∀ q s, ((1 : Matrix m m ℂ) ⊗ₖ K k) (q, s) (j₁, j₂) =
      if q = j₁ then K k s j₂ else 0 := fun q s ↦ by
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hlhs : ((K k)ᴴ * X.submatrix (i₁, ·) (j₁, ·) * K k) i₂ j₂ =
      ∑ s : m, (∑ r : m, (K k)ᴴ i₂ r * X (i₁, r) (j₁, s)) * K k s j₂ := by
    simp [Matrix.mul_apply]
  have hrhs : (((1 : Matrix m m ℂ) ⊗ₖ (K k)ᴴ) * X * ((1 : Matrix m m ℂ) ⊗ₖ K k)) (i₁, i₂)
        (j₁, j₂) =
      ∑ s : m, (∑ r : m, (K k)ᴴ i₂ r * X (i₁, r) (j₁, s)) * K k s j₂ := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Fintype.sum_prod_type, hL, hR]
    rw [Finset.sum_eq_single j₁ (fun q _ hq ↦ by simp [hq])
      (fun h ↦ absurd (Finset.mem_univ j₁) h)]
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun s _ ↦ congrArg (· * K k s j₂) ?_
    rw [Finset.sum_eq_single i₁ (fun p _ hp ↦ by simp [hp.symm])
      (fun h ↦ absurd (Finset.mem_univ i₁) h)]
    simp
  exact hlhs.trans hrhs.symm

/-- Explicit diamond-norm perturbation bound for `radarSpoofingKraus γ`:
`diamondNorm (krausChannelLM (radarSpoofingKraus γ) - id) ≤ 2 * (1 - √(1 - γ)) + γ`. -/
theorem diamondNorm_radarSpoofingKraus_sub_id_le {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    diamondNorm (krausChannelLM (radarSpoofingKraus γ) - LinearMap.id) ≤
      2 * (1 - Real.sqrt (1 - γ)) + γ := by
  have hsqrt_le : Real.sqrt (1 - γ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hγ.1])
  rw [diamondNorm_def]
  refine csSup_le ⟨0, 0, by simp [Matrix.schattenNorm_zero zero_lt_one], ?_⟩ ?_
  · rw [map_zero, Matrix.schattenNorm_zero zero_lt_one]
  · rintro r ⟨X, hX, rfl⟩
    let I₃ : Matrix (Fin 3) (Fin 3) ℂ := 1
    let L₀ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ := I₃ ⊗ₖ radarSpoofingKraus γ 0
    let L₁ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ := I₃ ⊗ₖ radarSpoofingKraus γ 1
    have hK0_herm : (radarSpoofingKraus γ 0)ᴴ = radarSpoofingKraus γ 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.conj_ofReal]
    have hact : Matrix.idTensorMap (Fin 3)
        (krausChannelLM (radarSpoofingKraus γ) - LinearMap.id) X =
        ((L₀ - 1) * (X * L₀) + X * (L₀ - 1)) + L₁ᴴ * (X * L₁) := by
      have hsub : Matrix.idTensorMap (Fin 3)
          (krausChannelLM (radarSpoofingKraus γ) - LinearMap.id) X =
          Matrix.idTensorMap (Fin 3) (krausChannelLM (radarSpoofingKraus γ)) X - X := by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        simp [Matrix.idTensorMap_apply]
      rw [hsub, idTensorMap_krausChannelLM_eq, Fin.sum_univ_two]
      have hL0_adj : (I₃ ⊗ₖ (radarSpoofingKraus γ 0)ᴴ) = L₀ := by rw [hK0_herm]
      have hL1_adj : (I₃ ⊗ₖ (radarSpoofingKraus γ 1)ᴴ) = L₁ᴴ := by
        dsimp only [L₁, I₃]
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      change (I₃ ⊗ₖ (radarSpoofingKraus γ 0)ᴴ) * X * L₀ +
          (I₃ ⊗ₖ (radarSpoofingKraus γ 1)ᴴ) * X * L₁ - X = _
      rw [hL0_adj, hL1_adj]
      noncomm_ring
    have hL0_diag : L₀ = Matrix.diagonal (fun p : Fin 3 × Fin 3 ↦
        if p.2 = 2 then ((Real.sqrt (1 - γ) : ℝ) : ℂ) else 1) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [L₀, I₃, radarSpoofingKraus_zero, Matrix.kroneckerMap_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.single_apply, Matrix.one_apply, Matrix.diagonal_apply,
        Prod.mk.injEq, smul_eq_mul]
      fin_cases i₂ <;> fin_cases j₂ <;> by_cases h1 : i₁ = j₁ <;> simp [h1]
    have hL0_sub_diag : L₀ - 1 = Matrix.diagonal (fun p : Fin 3 × Fin 3 ↦
        if p.2 = 2 then (((Real.sqrt (1 - γ) - 1 : ℝ) : ℂ)) else 0) := by
      rw [hL0_diag]
      ext p q
      by_cases hpq : p = q
      · subst hpq; by_cases hp2 : p.2 = 2 <;> simp [hp2]
      · simp [hpq]
    have hnorm_L0 : ‖L₀‖ ≤ 1 := by
      rw [hL0_diag, Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun p ↦ ?_
      split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact hsqrt_le
      · simp
    have hnorm_L0_sub : ‖L₀ - 1‖ ≤ 1 - Real.sqrt (1 - γ) := by
      rw [hL0_sub_diag, Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr hsqrt_le)).mpr fun p ↦ ?_
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hsqrt_le)]
        linarith
      · simp [hsqrt_le]
    have hL1_sq_diag : L₁ᴴ * L₁ = Matrix.diagonal (fun p : Fin 3 × Fin 3 ↦
        if p.2 = 0 then (γ : ℂ) else 0) := by
      have hK1_sq : (radarSpoofingKraus γ 1)ᴴ * radarSpoofingKraus γ 1 =
          (γ : ℂ) • Matrix.single 0 0 1 := by
        have hsq : ((Real.sqrt γ : ℝ) : ℂ) * ((Real.sqrt γ : ℝ) : ℂ) = (γ : ℂ) := by
          rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt hγ.1]
        ext i j
        simp only [radarSpoofingKraus_one, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, Fin.sum_univ_three]
        fin_cases i <;> fin_cases j <;> simp [hsq]
      dsimp only [L₁, I₃]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        one_mul, hK1_sq]
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.single_apply,
        Matrix.one_apply, Matrix.diagonal_apply, Prod.mk.injEq, smul_eq_mul]
      fin_cases i₂ <;> fin_cases j₂ <;> by_cases h1 : i₁ = j₁ <;> simp [h1]
    have hnorm_L1 : ‖L₁‖ ≤ Real.sqrt γ := by
      refine Real.le_sqrt_of_sq_le ?_
      have hcstar : ‖L₁ᴴ * L₁‖ = ‖L₁‖ ^ 2 := by
        rw [← Matrix.star_eq_conjTranspose, CStarRing.norm_star_mul_self, sq]
      rw [← hcstar, hL1_sq_diag, Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg hγ.1).mpr fun p ↦ ?_
      split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg hγ.1]
      · simp [hγ.1]
    have hnorm_L1_adj : ‖L₁ᴴ‖ ≤ Real.sqrt γ := by
      rw [← Matrix.star_eq_conjTranspose, norm_star]; exact hnorm_L1
    have hterm1 : Matrix.schattenNorm 1 ((L₀ - 1) * (X * L₀)) ≤ 1 - Real.sqrt (1 - γ) := by
      calc Matrix.schattenNorm 1 ((L₀ - 1) * (X * L₀))
          ≤ ‖L₀ - 1‖ * (Matrix.schattenNorm 1 X * ‖L₀‖) :=
            (Matrix.schattenNorm_mul_le_l2_opNorm_mul zero_lt_one _ _).trans
              (mul_le_mul_of_nonneg_left
                (Matrix.schattenNorm_mul_le_mul_l2_opNorm zero_lt_one X L₀) (norm_nonneg _))
        _ ≤ (1 - Real.sqrt (1 - γ)) * (1 * 1) :=
            mul_le_mul hnorm_L0_sub (mul_le_mul hX hnorm_L0 (norm_nonneg L₀) zero_le_one)
              (mul_nonneg (Matrix.schattenNorm_nonneg 1 X) (norm_nonneg L₀))
              (sub_nonneg.mpr hsqrt_le)
        _ = 1 - Real.sqrt (1 - γ) := by ring
    have hterm2 : Matrix.schattenNorm 1 (X * (L₀ - 1)) ≤ 1 - Real.sqrt (1 - γ) := by
      calc Matrix.schattenNorm 1 (X * (L₀ - 1))
          ≤ Matrix.schattenNorm 1 X * ‖L₀ - 1‖ :=
            Matrix.schattenNorm_mul_le_mul_l2_opNorm zero_lt_one _ _
        _ ≤ 1 * (1 - Real.sqrt (1 - γ)) :=
            mul_le_mul hX hnorm_L0_sub (norm_nonneg _) zero_le_one
        _ = 1 - Real.sqrt (1 - γ) := one_mul _
    have hterm3 : Matrix.schattenNorm 1 (L₁ᴴ * (X * L₁)) ≤ γ := by
      calc Matrix.schattenNorm 1 (L₁ᴴ * (X * L₁))
          ≤ ‖L₁ᴴ‖ * (Matrix.schattenNorm 1 X * ‖L₁‖) :=
            (Matrix.schattenNorm_mul_le_l2_opNorm_mul zero_lt_one _ _).trans
              (mul_le_mul_of_nonneg_left
                (Matrix.schattenNorm_mul_le_mul_l2_opNorm zero_lt_one X L₁) (norm_nonneg _))
        _ ≤ Real.sqrt γ * (1 * Real.sqrt γ) :=
            mul_le_mul hnorm_L1_adj (mul_le_mul hX hnorm_L1 (norm_nonneg L₁) zero_le_one)
              (mul_nonneg (Matrix.schattenNorm_nonneg 1 X) (norm_nonneg L₁))
              (Real.sqrt_nonneg γ)
        _ = γ := by rw [one_mul, ← sq, Real.sq_sqrt hγ.1]
    rw [hact]
    calc Matrix.schattenNorm 1 (((L₀ - 1) * (X * L₀) + X * (L₀ - 1)) + L₁ᴴ * (X * L₁))
        ≤ (Matrix.schattenNorm 1 ((L₀ - 1) * (X * L₀)) +
            Matrix.schattenNorm 1 (X * (L₀ - 1))) +
            Matrix.schattenNorm 1 (L₁ᴴ * (X * L₁)) :=
          (Matrix.schattenNorm_add_le le_rfl _ _).trans
            (add_le_add (Matrix.schattenNorm_add_le le_rfl _ _) le_rfl)
      _ ≤ (1 - Real.sqrt (1 - γ) + (1 - Real.sqrt (1 - γ))) + γ :=
          add_le_add (add_le_add hterm1 hterm2) hterm3
      _ = 2 * (1 - Real.sqrt (1 - γ)) + γ := by ring

/-- Local diamond-norm robustness `IsLocallyRobust ε (krausChannelLM (radarSpoofingKraus γ))`
whenever `2 * (1 - √(1 - γ)) + γ ≤ ε`. -/
theorem isLocallyRobust_radarSpoofingKraus {γ ε : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hε : 2 * (1 - Real.sqrt (1 - γ)) + γ ≤ ε) :
    IsLocallyRobust ε (krausChannelLM (radarSpoofingKraus γ)) := by
  rw [isLocallyRobust_def]
  exact (diamondNorm_radarSpoofingKraus_sub_id_le hγ).trans hε

/-- Exact multi-pulse miss rate `(1 / 5 + 4 / 5 * γ) ^ n` when the attacker applies
`radarSpoofingKraus γ` independently to each radar pulse. -/
theorem paperRadar_spoofing_missRate_eq (n : ℕ) {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    let P_n := helstromProj (radarThreshold n)
      (tensorState n (paperRadarAlt (𝕜 := ℂ)))
      (tensorState n (paperRadarNull (𝕜 := ℂ)))
    1 - detectionRate P_n
        (tensorState n (krausAction (radarSpoofingKraus γ) (paperRadarAlt (𝕜 := ℂ)))) =
      (1 / 5 + 4 / 5 * γ) ^ n := by
  intro P_n
  let s₁ : Fin 3 → ℝ := ![3 / 25 + 4 / 5 * γ, 2 / 25, 4 / 5 * (1 - γ)]
  have hK := isTracePreservingKraus_radarSpoofingKraus hγ
  have hdens :
      (tensorState n
        (krausAction (radarSpoofingKraus γ) (paperRadarAlt (𝕜 := ℂ)))).IsDensityMatrix :=
    IsDensityMatrix.tensorState n (IsDensityMatrix.krausAction hK isDensityMatrix_paperRadarAlt)
  have hspoof_diag : krausAction (radarSpoofingKraus γ) (paperRadarAlt (𝕜 := ℂ)) =
      Matrix.diagonal (fun a : Fin 3 ↦ (RCLike.ofReal (s₁ a) : ℂ)) := by
    rw [krausAction_radarSpoofingKraus_paperRadarAlt hγ]
    exact congrArg Matrix.diagonal (funext fun a ↦ by fin_cases a <;> simp [s₁])
  rw [one_sub_detectionRate_eq hdens, show P_n = _ from rfl, hspoof_diag,
    tensorState_diagonal_real (𝕜 := ℂ) n s₁, re_trace_one_sub_helstromProj_mul_diagonal,
    sum_ite_not_exists_two_prod]
  have hsum : s₁ 0 + s₁ 1 = 1 / 5 + 4 / 5 * γ := by simp [s₁]; ring
  rw [hsum]

/-- Joint non-vacuity witness on `Fin 3`: for every local diamond-norm tolerance `ε > 0` and pulse
count `0 < n`, there exists `γ ∈ (0, 1)` such that `radarSpoofingKraus γ` is trace-preserving,
`krausChannelLM (radarSpoofingKraus γ)` satisfies `IsLocallyRobust ε`, the $n$-copy quantum
Wasserstein distance from `tensorState n paperRadarAlt` is bounded by `n * (ε / 2)`, the
false-alarm rate remains `0`, and the multi-pulse detection rate is strictly degraded below the
untainted baseline. -/
theorem exists_locallyRobust_spoofing_strict_degradation {ε : ℝ} (hε : 0 < ε)
    {n : ℕ} (hn : 0 < n) :
    let P_n := helstromProj (radarThreshold n)
      (tensorState n (paperRadarAlt (𝕜 := ℂ)))
      (tensorState n (paperRadarNull (𝕜 := ℂ)))
    ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      let E := krausChannelLM (radarSpoofingKraus γ)
      isTracePreservingKraus (radarSpoofingKraus γ) ∧
        IsLocallyRobust ε E ∧
        quantumWassersteinOne (tensorState n (E paperRadarAlt))
          (tensorState n (paperRadarAlt (𝕜 := ℂ))) ≤ (n : ℝ) * (ε / 2) ∧
        falseAlarmRate P_n (tensorState n (E paperRadarNull)) = 0 ∧
        detectionRate P_n (tensorState n (E paperRadarAlt)) <
          detectionRate P_n (tensorState n (paperRadarAlt (𝕜 := ℂ))) := by
  intro P_n
  let γ : ℝ := min (1 / 2) (ε / 3)
  have hγ_pos : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγ_lt : γ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hγ_Icc : γ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ_pos.le, hγ_lt.le⟩
  have hγ_le_third : 3 * γ ≤ ε := by
    have hle : γ ≤ ε / 3 := min_le_right _ _
    linarith
  have h1_sub_sqrt : 1 - Real.sqrt (1 - γ) ≤ γ := by
    have h1γ_le : 1 - γ ≤ Real.sqrt (1 - γ) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  have hrob : IsLocallyRobust ε (krausChannelLM (radarSpoofingKraus γ)) :=
    isLocallyRobust_radarSpoofingKraus hγ_Icc (by linarith)
  have hK := isTracePreservingKraus_radarSpoofingKraus hγ_Icc
  refine ⟨γ, ⟨hγ_pos, hγ_lt⟩, hK, hrob, ?_, ?_, ?_⟩
  · have hE_dens : (krausChannelLM (radarSpoofingKraus γ) paperRadarAlt).IsDensityMatrix := by
      rw [krausChannelLM_apply]
      exact IsDensityMatrix.krausAction hK isDensityMatrix_paperRadarAlt
    have hW := quantumWassersteinOne_piKronecker_le_of_isLocallyRobust
      (E := fun _ : Fin n ↦ krausChannelLM (radarSpoofingKraus γ))
      (fun _ ↦ hrob) isDensityMatrix_paperRadarAlt (fun _ ↦ hE_dens)
    rwa [← tensorState_def] at hW
  · rw [krausChannelLM_apply, krausAction_radarSpoofingKraus_paperRadarNull,
      ← optimalAttackerNull_def]
    exact paperRadar_falseAlarmRate_eq_zero n
  · have hm_spoof := paperRadar_spoofing_missRate_eq n hγ_Icc
    have hm_unt := paperRadar_untainted_missRate_eq (𝕜 := ℂ) n
    dsimp only at hm_spoof
    rw [krausChannelLM_apply]
    have hbase_lt : (1 / 5 : ℝ) < 1 / 5 + 4 / 5 * γ := by linarith
    have hpow_lt : (1 / 5 : ℝ) ^ n < (1 / 5 + 4 / 5 * γ) ^ n :=
      pow_lt_pow_left₀ hbase_lt (by norm_num) hn.ne'
    linarith

end SpoofingChannel

end Papers.arxiv_2212_02314
