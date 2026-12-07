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

public import Papers.arxiv_2212_02314.QuantumRadar

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Coherent-State Quantum Radar Case Study (Noncommuting Eq. (26))

Complements `QuantumRadar` with the noncommuting truncated-coherent-state interpretation of the
photonic quantum radar benchmark in Section 4 of Yinan Hu and Quanyan Zhu, *Finitely Repeated
Adversarial Quantum Hypothesis Testing* (`arXiv:2212.02314v1`), proved under standard Lean axioms.

## Main declarations

- `coherentRadarNullState`, `coherentRadarAltState`,
  `isDensityMatrix_coherentRadarNullState`, `isDensityMatrix_coherentRadarAltState`,
  `not_commute_coherentRadarAltState_coherentRadarNullState`,
  `posDef_coherentRadarAltState_fin_three`, `not_posDef_coherentRadarNullState`:
  quantum illumination null and target-present density matrices built from truncated coherent
  states (Eq. (26)).
- `coherentPaperRadarNull`, `coherentPaperRadarAlt`, `radarThreshold_le_three_halves`,
  `not_commute_coherentPaperRadarAlt_coherentPaperRadarNull`,
  `coherentPaperRadar_falseAlarmRate_one_pos`,
  `coherentPaperRadar_detectionRate_one_gt_falseAlarmRate_one`:
  benchmark quantum radar states on five photon-number levels (`K = 4`, `N_B = 2/5`, `x = 4/5`,
  `ζ₀ = 1`, `ζ₁ = 2`) with rational threshold schedule `τ(n) = (0.7 n + 1.5) / (n + 1)`, proving
  noncommutativity and strictly positive false-alarm rate matching Figures 2–3.
- `coherentPaperRadarStackelbergGame`, `coherentPaperRadarStackelbergGame_detector_optimal`,
  `coherentPaperRadarFin3StackelbergGame`, `coherentPaperRadarFin3StackelbergGame_attacker_optimal`:
  Stackelberg game instantiations for the benchmark coherent-state radar (`K = 4`) and its
  full-support three-level truncation (`K = 2`).
- `coherentRadarSpoofingKraus`, `isTracePreservingKraus_coherentRadarSpoofingKraus`,
  `diamondNorm_coherentRadarSpoofingKraus_sub_id_le`,
  `isLocallyRobust_coherentRadarSpoofingKraus`,
  `exists_locallyRobust_coherent_spoofing_strict_degradation`: explicit trace-preserving spoofing
  Kraus channel leaving `coherentPaperRadarNull` invariant while strictly degrading single-pulse
  detection and satisfying local diamond-norm robustness and multi-copy Wasserstein bounds.
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexOrder Matrix MatrixOrder Kronecker InnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2212_02314

section CoherentStateHelpers

/-- At `ζ = 0`, the normalization factor `truncatedCoherentNormFactor K 0` equals `1`. -/
@[simp]
theorem truncatedCoherentNormFactor_zero (K : ℕ) :
    truncatedCoherentNormFactor K 0 = 1 := by
  rw [truncatedCoherentNormFactor_def]
  have hsum : (∑ i : Fin (K + 1), ‖(0 : ℂ)‖ ^ (2 * i.val) / (i.val.factorial : ℝ)) = 1 := by
    rw [Finset.sum_eq_single (0 : Fin (K + 1))]
    · simp
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ (0 : Fin (K + 1))) h
  rw [hsum]; simp

/-- Coordinate formula for the vacuum state `truncatedCoherentState K 0`. -/
theorem truncatedCoherentState_zero_apply (K : ℕ) (i : Fin (K + 1)) :
    truncatedCoherentState K 0 i = if i = 0 then 1 else 0 := by
  rw [truncatedCoherentState_apply, truncatedCoherentNormFactor_zero]
  by_cases hi : i = 0
  · subst hi; simp
  · have hne : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [hi, hne]

/-- Real coordinate formula for `truncatedCoherentState K (z : ℂ)` when `z : ℝ`. -/
theorem truncatedCoherentState_real_apply (K : ℕ) (z : ℝ) (i : Fin (K + 1)) :
    truncatedCoherentState K (z : ℂ) i =
      (((Real.sqrt (∑ j : Fin (K + 1), z ^ (2 * j.val) / (j.val.factorial : ℝ)))⁻¹ *
        (z ^ i.val / Real.sqrt (i.val.factorial : ℝ)) : ℝ) : ℂ) := by
  let S : ℝ := ∑ j : Fin (K + 1), z ^ (2 * j.val) / (j.val.factorial : ℝ)
  have hS_eq : (∑ j : Fin (K + 1), ‖(z : ℂ)‖ ^ (2 * j.val) / (j.val.factorial : ℝ)) = S := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]
  have hnorm_sq : ‖(z : ℂ)‖ ^ 2 = z ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hratio : Real.exp (-‖(z : ℂ)‖ ^ 2) / truncatedCoherentNormFactor K (z : ℂ) =
      (Real.sqrt S)⁻¹ := by
    rw [truncatedCoherentNormFactor_def, hS_eq, hnorm_sq, div_mul_eq_div_div,
      div_self (Real.exp_ne_zero _), one_div]
  rw [truncatedCoherentState_apply, hratio]
  push_cast
  rfl

/-- At `ζ = 0`, `truncatedCoherentDensity K 0` is the vacuum Fock projector `|0⟩⟨0|`. -/
@[simp]
theorem truncatedCoherentDensity_zero_eq_single (K : ℕ) :
    truncatedCoherentDensity K 0 = Matrix.single 0 0 1 := by
  ext i j
  rw [truncatedCoherentDensity_apply, truncatedCoherentState_zero_apply,
    truncatedCoherentState_zero_apply, Matrix.single_apply]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, eq_comm]

private lemma sum_star_mul_truncatedCoherentState (K : ℕ) (ζ : ℂ) :
    (∑ m : Fin (K + 1),
      star (truncatedCoherentState K ζ m) * truncatedCoherentState K ζ m) = 1 := by
  have hnorm := norm_truncatedCoherentState K ζ
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hnorm
  have hterm (m : Fin (K + 1)) :
      star (truncatedCoherentState K ζ m) * truncatedCoherentState K ζ m =
        ((‖truncatedCoherentState K ζ m‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  simp_rw [hterm]
  rw [← Complex.ofReal_sum, hnorm, Complex.ofReal_one]

private lemma truncatedCoherentDensity_mul_self (K : ℕ) (ζ : ℂ) :
    truncatedCoherentDensity K ζ * truncatedCoherentDensity K ζ =
      truncatedCoherentDensity K ζ := by
  ext i j
  simp only [truncatedCoherentDensity_apply, Matrix.mul_apply]
  calc (∑ m : Fin (K + 1),
          truncatedCoherentState K ζ i * star (truncatedCoherentState K ζ m) *
            (truncatedCoherentState K ζ m * star (truncatedCoherentState K ζ j)))
      = truncatedCoherentState K ζ i *
          (∑ m : Fin (K + 1),
            star (truncatedCoherentState K ζ m) * truncatedCoherentState K ζ m) *
          star (truncatedCoherentState K ζ j) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
    _ = truncatedCoherentState K ζ i * star (truncatedCoherentState K ζ j) := by
        rw [sum_star_mul_truncatedCoherentState, mul_one]

/-- `truncatedCoherentDensity K ζ` is a valid POVM effect (`0 ≤ |ζ⟩⟨ζ| ≤ 1`). -/
theorem isEffect_truncatedCoherentDensity (K : ℕ) (ζ : ℂ) :
    IsEffect (truncatedCoherentDensity K ζ) := by
  have hdens := isDensityMatrix_truncatedCoherentDensity K ζ
  have hcompl : (1 - truncatedCoherentDensity K ζ).PosSemidef := by
    have hid : (1 - truncatedCoherentDensity K ζ)ᴴ * (1 - truncatedCoherentDensity K ζ) =
        1 - truncatedCoherentDensity K ζ := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hdens.isHermitian.eq]
      rw [sub_mul, one_mul, mul_sub, mul_one, truncatedCoherentDensity_mul_self]
      abel
    rw [← hid]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  exact Matrix.isEffect_iff.mpr ⟨hdens.posSemidef, hcompl⟩

end CoherentStateHelpers

/-! ### Quantum Radar Null and Alternative Photonic States -/

section RadarStates

/-- Environmental background-noise null state
`ρ₀ = (1 - N_B) |0⟩⟨0| + N_B |ζ₀⟩⟨ζ₀|` on `(K + 1)`-level truncated coherent-state space
(Eq. (26)). -/
def coherentRadarNullState (K : ℕ) (ζ₀ : ℂ) (N_B : ℝ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ :=
  (1 - N_B) • truncatedCoherentDensity K 0 + N_B • truncatedCoherentDensity K ζ₀

/-- Target-present reflective state
`ρ₁ = (1 - x) ρ₀ + x |ζ₁⟩⟨ζ₁|` with target reflectivity `x` and truncated coherent signal state
`ζ₁` (Eq. (26)). -/
def coherentRadarAltState (K : ℕ) (ζ₀ ζ₁ : ℂ) (N_B x : ℝ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ :=
  (1 - x) • coherentRadarNullState K ζ₀ N_B + x • truncatedCoherentDensity K ζ₁

/-- Definitional unfolding of `coherentRadarNullState`. -/
theorem coherentRadarNullState_def (K : ℕ) (ζ₀ : ℂ) (N_B : ℝ) :
    coherentRadarNullState K ζ₀ N_B =
      (1 - N_B) • truncatedCoherentDensity K 0 + N_B • truncatedCoherentDensity K ζ₀ := by rfl

/-- Definitional unfolding of `coherentRadarAltState`. -/
theorem coherentRadarAltState_def (K : ℕ) (ζ₀ ζ₁ : ℂ) (N_B x : ℝ) :
    coherentRadarAltState K ζ₀ ζ₁ N_B x =
      (1 - x) • coherentRadarNullState K ζ₀ N_B + x • truncatedCoherentDensity K ζ₁ := by rfl

private lemma isDensityMatrix_convex_combo {m : Type*} [Fintype m]
    {A B : Matrix m m ℂ} (hA : A.IsDensityMatrix) (hB : B.IsDensityMatrix)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - t) • A + t • B).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
  · exact (hA.posSemidef.smul (sub_nonneg.mpr ht.2)).add (hB.posSemidef.smul ht.1)
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hA.trace, hB.trace]
    simp [Complex.real_smul]

/-- For `N_B ∈ [0, 1]`, `coherentRadarNullState K ζ₀ N_B` is a valid density matrix. -/
theorem isDensityMatrix_coherentRadarNullState (K : ℕ) (ζ₀ : ℂ) {N_B : ℝ}
    (hNB : N_B ∈ Set.Icc (0 : ℝ) 1) :
    (coherentRadarNullState K ζ₀ N_B).IsDensityMatrix := by
  rw [coherentRadarNullState_def]
  exact isDensityMatrix_convex_combo (isDensityMatrix_truncatedCoherentDensity K 0)
    (isDensityMatrix_truncatedCoherentDensity K ζ₀) hNB

/-- For `N_B ∈ [0, 1]` and reflectivity `x ∈ [0, 1]`, `coherentRadarAltState K ζ₀ ζ₁ N_B x` is a
valid
density matrix. -/
theorem isDensityMatrix_coherentRadarAltState (K : ℕ) (ζ₀ ζ₁ : ℂ) {N_B x : ℝ}
    (hNB : N_B ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (coherentRadarAltState K ζ₀ ζ₁ N_B x).IsDensityMatrix := by
  rw [coherentRadarAltState_def]
  exact isDensityMatrix_convex_combo (isDensityMatrix_coherentRadarNullState K ζ₀ hNB)
    (isDensityMatrix_truncatedCoherentDensity K ζ₁) hx

private lemma truncatedCoherentDensity_mul_eq {K : ℕ} (ζ₁ ζ₂ : ℂ) :
    truncatedCoherentDensity K ζ₁ * truncatedCoherentDensity K ζ₂ =
      (∑ m : Fin (K + 1),
        star (truncatedCoherentState K ζ₁ m) * truncatedCoherentState K ζ₂ m) •
        Matrix.vecMulVec (truncatedCoherentState K ζ₁).ofLp
          (star (truncatedCoherentState K ζ₂).ofLp) := by
  ext i j
  simp only [truncatedCoherentDensity_apply, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, Pi.star_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

private lemma truncatedCoherentState_real_coord (K : ℕ) (z : ℝ) (i : Fin (K + 1)) :
    RCLike.re (truncatedCoherentState K (z : ℂ) i) =
      (Real.sqrt (∑ j : Fin (K + 1), z ^ (2 * j.val) / (j.val.factorial : ℝ)))⁻¹ *
        (z ^ i.val / Real.sqrt (i.val.factorial : ℝ)) ∧
      (truncatedCoherentState K (z : ℂ) i : ℂ) =
        ((RCLike.re (truncatedCoherentState K (z : ℂ) i) : ℝ) : ℂ) := by
  rw [truncatedCoherentState_real_apply]
  exact ⟨rfl, rfl⟩

/-- Noncommutativity of the coherent-state quantum radar states: for `1 ≤ K`, distinct positive
coherent amplitudes `0 < z₀ < z₁`, `N_B ∈ (0, 1)`, and `x ∈ (0, 1)`, `coherentRadarAltState` and
`coherentRadarNullState` do not commute. -/
theorem not_commute_coherentRadarAltState_coherentRadarNullState {K : ℕ} (hK : 1 ≤ K)
    {z₀ z₁ : ℝ} (hz₀ : 0 < z₀) (hz₀₁ : z₀ < z₁)
    {N_B x : ℝ} (hNB : N_B ∈ Set.Ioo (0 : ℝ) 1) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ Commute (coherentRadarAltState K (z₀ : ℂ) (z₁ : ℂ) N_B x) (coherentRadarNullState K (z₀ : ℂ)
      N_B) := by
  intro hcomm
  let ρ₀ := coherentRadarNullState K (z₀ : ℂ) N_B
  let P₀ := truncatedCoherentDensity K 0
  let P₁ := truncatedCoherentDensity K (z₀ : ℂ)
  let P₂ := truncatedCoherentDensity K (z₁ : ℂ)
  have hdiff_zero : coherentRadarAltState K (z₀ : ℂ) (z₁ : ℂ) N_B x * ρ₀ -
      ρ₀ * coherentRadarAltState K (z₀ : ℂ) (z₁ : ℂ) N_B x = 0 := sub_eq_zero.mpr hcomm.eq
  have hsplit : coherentRadarAltState K (z₀ : ℂ) (z₁ : ℂ) N_B x * ρ₀ -
      ρ₀ * coherentRadarAltState K (z₀ : ℂ) (z₁ : ℂ) N_B x =
      (x * (1 - N_B)) • (P₂ * P₀ - P₀ * P₂) + (x * N_B) • (P₂ * P₁ - P₁ * P₂) := by
    have h1 : coherentRadarAltState K (z₀ : ℂ) (z₁ : ℂ) N_B x * ρ₀ -
        ρ₀ * coherentRadarAltState K (z₀ : ℂ) (z₁ : ℂ) N_B x = x • (P₂ * ρ₀ - ρ₀ * P₂) := by
      dsimp only [coherentRadarAltState, ρ₀]
      rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
        add_sub_add_left_eq_sub, ← smul_sub]
    rw [h1]
    dsimp only [ρ₀, coherentRadarNullState]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_add,
      Matrix.add_mul, mul_smul_comm, smul_mul_assoc, Complex.real_smul]
    push_cast; ring
  let i1 : Fin (K + 1) := ⟨1, by omega⟩
  have hi1_val : i1.val = 1 := rfl
  have hi1_ne : i1 ≠ 0 := Fin.ne_of_val_ne (by simp [i1])
  let c₂ : Fin (K + 1) → ℝ := fun m ↦ RCLike.re (truncatedCoherentState K (z₁ : ℂ) m)
  let c₁ : Fin (K + 1) → ℝ := fun m ↦ RCLike.re (truncatedCoherentState K (z₀ : ℂ) m)
  have hc₂_eq (m : Fin (K + 1)) :
      truncatedCoherentState K (z₁ : ℂ) m = (c₂ m : ℂ) :=
    (truncatedCoherentState_real_coord K z₁ m).2
  have hc₁_eq (m : Fin (K + 1)) :
      truncatedCoherentState K (z₀ : ℂ) m = (c₁ m : ℂ) :=
    (truncatedCoherentState_real_coord K z₀ m).2
  have hc_pos {z : ℝ} (hz : 0 < z) (m : Fin (K + 1)) :
      0 < RCLike.re (truncatedCoherentState K (z : ℂ) m) := by
    rw [(truncatedCoherentState_real_coord K z m).1]
    have hS : 0 < ∑ j : Fin (K + 1), z ^ (2 * j.val) / (j.val.factorial : ℝ) :=
      Finset.sum_pos' (fun j _ ↦ by positivity) ⟨0, Finset.mem_univ _, by norm_num⟩
    have hfac : (0 : ℝ) < (m.val.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hS))
      (div_pos (pow_pos hz _) (Real.sqrt_pos.mpr hfac))
  have hc₂_pos (m : Fin (K + 1)) : 0 < c₂ m := hc_pos (lt_trans hz₀ hz₀₁) m
  have hc₁_pos (m : Fin (K + 1)) : 0 < c₁ m := hc_pos hz₀ m
  have hP₂₀ : RCLike.re ((P₂ * P₀ - P₀ * P₂) 0 i1) = -(c₂ 0 * c₂ i1) := by
    have hm1 : (P₂ * P₀) 0 i1 = 0 := by
      rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun m _ ↦ ?_
      dsimp only [P₀]; rw [truncatedCoherentDensity_zero_eq_single, Matrix.single_apply]
      by_cases hm0 : m = 0 <;> simp [hm0, hi1_ne.symm]
    have hm2 : (P₀ * P₂) 0 i1 = ((c₂ 0 * c₂ i1 : ℝ) : ℂ) := by
      have h00 : (Matrix.single 0 0 (1 : ℂ) : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ) 0 0 = 1 := by
        simp
      rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (K + 1))]
      · dsimp only [P₀, P₂]
        rw [truncatedCoherentDensity_zero_eq_single, h00, one_mul,
          truncatedCoherentDensity_apply, hc₂_eq, hc₂_eq, Complex.star_def,
          Complex.conj_ofReal, ← Complex.ofReal_mul]
      · intro m _ hm
        dsimp only [P₀]; rw [truncatedCoherentDensity_zero_eq_single, Matrix.single_apply]
        simp [hm.symm]
      · intro h; exact absurd (Finset.mem_univ (0 : Fin (K + 1))) h
    rw [Matrix.sub_apply, hm1, hm2, zero_sub, map_neg, RCLike.re_to_complex, Complex.ofReal_re]
  have hP₂₁ : RCLike.re ((P₂ * P₁ - P₁ * P₂) 0 i1) =
      (∑ m : Fin (K + 1), c₂ m * c₁ m) * (c₂ 0 * c₁ i1 - c₁ 0 * c₂ i1) := by
    have hm1 : RCLike.re ((P₂ * P₁) 0 i1) =
        (∑ m : Fin (K + 1), c₂ m * c₁ m) * (c₂ 0 * c₁ i1) := by
      dsimp only [P₂, P₁]; rw [truncatedCoherentDensity_mul_eq]
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Pi.star_apply, hc₂_eq,
        hc₁_eq, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
        RCLike.re_to_complex, Complex.ofReal_re]
    have hm2 : RCLike.re ((P₁ * P₂) 0 i1) =
        (∑ m : Fin (K + 1), c₁ m * c₂ m) * (c₁ 0 * c₂ i1) := by
      dsimp only [P₁, P₂]; rw [truncatedCoherentDensity_mul_eq]
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Pi.star_apply, hc₂_eq,
        hc₁_eq, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
        RCLike.re_to_complex, Complex.ofReal_re]
    have hsum_comm : (∑ m : Fin (K + 1), c₁ m * c₂ m) = ∑ m : Fin (K + 1), c₂ m * c₁ m :=
      Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    rw [Matrix.sub_apply, map_sub, hm1, hm2, hsum_comm, ← mul_sub]
  have hcross_neg : c₂ 0 * c₁ i1 - c₁ 0 * c₂ i1 < 0 := by
    set S₀ : ℝ := ∑ j : Fin (K + 1), z₀ ^ (2 * j.val) / (j.val.factorial : ℝ)
    set S₁ : ℝ := ∑ j : Fin (K + 1), z₁ ^ (2 * j.val) / (j.val.factorial : ℝ)
    have hz₁ : 0 < z₁ := lt_trans hz₀ hz₀₁
    have hS₀ : 0 < Real.sqrt S₀ := Real.sqrt_pos.mpr
      (Finset.sum_pos' (fun j _ ↦ by positivity) ⟨0, Finset.mem_univ _, by norm_num⟩)
    have hS₁ : 0 < Real.sqrt S₁ := Real.sqrt_pos.mpr
      (Finset.sum_pos' (fun j _ ↦ by positivity) ⟨0, Finset.mem_univ _, by norm_num⟩)
    have h0₂ : c₂ 0 = (Real.sqrt S₁)⁻¹ := by
      rw [show c₂ 0 = _ from (truncatedCoherentState_real_coord K z₁ 0).1]; simp [S₁]
    have h0₁ : c₁ 0 = (Real.sqrt S₀)⁻¹ := by
      rw [show c₁ 0 = _ from (truncatedCoherentState_real_coord K z₀ 0).1]; simp [S₀]
    have hi₂ : c₂ i1 = (Real.sqrt S₁)⁻¹ * z₁ := by
      rw [show c₂ i1 = _ from (truncatedCoherentState_real_coord K z₁ i1).1, hi1_val]; simp [S₁]
    have hi₁ : c₁ i1 = (Real.sqrt S₀)⁻¹ * z₀ := by
      rw [show c₁ i1 = _ from (truncatedCoherentState_real_coord K z₀ i1).1, hi1_val]; simp [S₀]
    rw [h0₂, h0₁, hi₂, hi₁, show (Real.sqrt S₁)⁻¹ * ((Real.sqrt S₀)⁻¹ * z₀) -
        (Real.sqrt S₀)⁻¹ * ((Real.sqrt S₁)⁻¹ * z₁) =
        ((Real.sqrt S₁)⁻¹ * (Real.sqrt S₀)⁻¹) * (z₀ - z₁) by ring]
    exact mul_neg_of_pos_of_neg (mul_pos (inv_pos.mpr hS₁) (inv_pos.mpr hS₀)) (sub_neg.mpr hz₀₁)
  have hinner_pos : 0 < ∑ m : Fin (K + 1), c₂ m * c₁ m :=
    Finset.sum_pos (fun m _ ↦ mul_pos (hc₂_pos m) (hc₁_pos m)) Finset.univ_nonempty
  have h1_neg : x * (1 - N_B) * RCLike.re ((P₂ * P₀ - P₀ * P₂) 0 i1) < 0 := by
    rw [hP₂₀]
    exact mul_neg_of_pos_of_neg (mul_pos hx.1 (sub_pos.mpr hNB.2))
      (neg_neg_of_pos (mul_pos (hc₂_pos 0) (hc₂_pos i1)))
  have h2_neg : x * N_B * RCLike.re ((P₂ * P₁ - P₁ * P₂) 0 i1) < 0 := by
    rw [hP₂₁]
    exact mul_neg_of_pos_of_neg (mul_pos hx.1 hNB.1) (mul_neg_of_pos_of_neg hinner_pos hcross_neg)
  have hentry1 := congrArg (fun M : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ ↦ RCLike.re (M 0 i1))
    (hsplit.symm.trans hdiff_zero)
  simp only [Matrix.zero_apply, map_zero, Matrix.add_apply, map_add, Matrix.smul_apply,
    RCLike.smul_re] at hentry1
  linarith

/-- On `Fin 3` (`K = 2`) with distinct nonzero real coherent amplitudes `z₀ ≠ z₁`, `N_B ∈ (0, 1)`,
and `x ∈ (0, 1)`,
  `coherentRadarAltState 2 z₀ z₁ N_B x` is strictly positive definite because `|0⟩`, `|z₀⟩`,
and `|z₁⟩` span `ℂ³`. -/
theorem posDef_coherentRadarAltState_fin_three {z₀ z₁ : ℝ} (hz₀ : z₀ ≠ 0) (hz₁ : z₁ ≠ 0)
    (hz₀₁ : z₀ ≠ z₁) {N_B x : ℝ} (hNB : N_B ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (coherentRadarAltState 2 (z₀ : ℂ) (z₁ : ℂ) N_B x).PosDef := by
  have hdens := isDensityMatrix_coherentRadarAltState 2 (z₀ : ℂ) (z₁ : ℂ)
    ⟨hNB.1.le, hNB.2.le⟩ ⟨hx.1.le, hx.2.le⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hdens.isHermitian, fun v hv ↦ ?_⟩
  have hnn : 0 ≤ RCLike.re (star v ⬝ᵥ (coherentRadarAltState 2 (z₀ : ℂ) (z₁ : ℂ) N_B x *ᵥ v)) :=
    (RCLike.le_iff_re_im.mp (hdens.posSemidef.dotProduct_mulVec_nonneg v)).1
  have hne : RCLike.re (star v ⬝ᵥ (coherentRadarAltState 2 (z₀ : ℂ) (z₁ : ℂ) N_B x *ᵥ v)) ≠ 0 := by
    intro hzero
    have hdot_zero : star v ⬝ᵥ (coherentRadarAltState 2 (z₀ : ℂ) (z₁ : ℂ) N_B x *ᵥ v) = 0 :=
      Complex.ext hzero
        (RCLike.le_iff_re_im.mp (hdens.posSemidef.dotProduct_mulVec_nonneg v)).2.symm
    have hquad_coh (ζ : ℂ) :
        star v ⬝ᵥ (truncatedCoherentDensity 2 ζ *ᵥ v) =
          (star (truncatedCoherentState 2 ζ).ofLp ⬝ᵥ v) *
            star (star (truncatedCoherentState 2 ζ).ofLp ⬝ᵥ v) := by
      have hvec : truncatedCoherentDensity 2 ζ *ᵥ v =
          (star (truncatedCoherentState 2 ζ).ofLp ⬝ᵥ v) •
            (truncatedCoherentState 2 ζ).ofLp := by
        ext i; simp only [Matrix.mulVec, dotProduct, truncatedCoherentDensity_apply]
        change (∑ j, (truncatedCoherentState 2 ζ).ofLp i *
          star ((truncatedCoherentState 2 ζ).ofLp j) * v j) =
          (∑ j, star ((truncatedCoherentState 2 ζ).ofLp j) * v j) *
            (truncatedCoherentState 2 ζ).ofLp i
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hvec, dotProduct_smul, smul_eq_mul]
      have hconj : star v ⬝ᵥ (truncatedCoherentState 2 ζ).ofLp =
          star (star (truncatedCoherentState 2 ζ).ofLp ⬝ᵥ v) := by simp [dotProduct, mul_comm]
      rw [hconj]
    have hre_coh (ζ : ℂ) :
        RCLike.re (star v ⬝ᵥ (truncatedCoherentDensity 2 ζ *ᵥ v)) =
          ‖star (truncatedCoherentState 2 ζ).ofLp ⬝ᵥ v‖ ^ 2 := by
      rw [hquad_coh, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        RCLike.re_to_complex, Complex.ofReal_re]
    have hexp :
        RCLike.re (star v ⬝ᵥ (coherentRadarAltState 2 (z₀ : ℂ) (z₁ : ℂ) N_B x *ᵥ v)) =
          (1 - x) * (1 - N_B) * ‖star (truncatedCoherentState 2 0).ofLp ⬝ᵥ v‖ ^ 2 +
            (1 - x) * N_B * ‖star (truncatedCoherentState 2 (z₀ : ℂ)).ofLp ⬝ᵥ v‖ ^ 2 +
            x * ‖star (truncatedCoherentState 2 (z₁ : ℂ)).ofLp ⬝ᵥ v‖ ^ 2 := by
      simp only [coherentRadarAltState, coherentRadarNullState, Matrix.add_mulVec,
        Matrix.smul_mulVec,
        dotProduct_add, dotProduct_smul, map_add, RCLike.smul_re, hre_coh]
      ring
    rw [hdot_zero, map_zero] at hexp
    have hc0_pos : 0 < (1 - x) * (1 - N_B) := mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hNB.2)
    have hc1_pos : 0 < (1 - x) * N_B := mul_pos (sub_pos.mpr hx.2) hNB.1
    have hc2_pos : 0 < x := hx.1
    have ht0 : 0 ≤ (1 - x) * (1 - N_B) *
        ‖star (truncatedCoherentState 2 0).ofLp ⬝ᵥ v‖ ^ 2 := by positivity
    have ht1 : 0 ≤ (1 - x) * N_B *
        ‖star (truncatedCoherentState 2 (z₀ : ℂ)).ofLp ⬝ᵥ v‖ ^ 2 := by positivity
    have ht2 : 0 ≤ x * ‖star (truncatedCoherentState 2 (z₁ : ℂ)).ofLp ⬝ᵥ v‖ ^ 2 := by positivity
    have hd0 : star (truncatedCoherentState 2 0).ofLp ⬝ᵥ v = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))
    have hd1 : star (truncatedCoherentState 2 (z₀ : ℂ)).ofLp ⬝ᵥ v = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))
    have hd2 : star (truncatedCoherentState 2 (z₁ : ℂ)).ofLp ⬝ᵥ v = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))
    have hv0 : v 0 = 0 := by simpa [dotProduct, Fin.sum_univ_three] using hd0
    have hpoly (z : ℝ) (hdz : star (truncatedCoherentState 2 (z : ℂ)).ofLp ⬝ᵥ v = 0) :
        (z : ℂ) * v 1 + ((z ^ 2 / Real.sqrt 2 : ℝ) : ℂ) * v 2 = 0 := by
      let S : ℝ := ∑ j : Fin 3, z ^ (2 * j.val) / (j.val.factorial : ℝ)
      have hS_pos : 0 < S := Finset.sum_pos'
        (fun j _ ↦ by rw [pow_mul]; positivity) ⟨0, Finset.mem_univ _, by norm_num⟩
      have hinv_ne : ((Real.sqrt S : ℂ)⁻¹) ≠ 0 :=
        inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hS_pos))
      have hsum : (∑ i : Fin 3,
          star (truncatedCoherentState 2 (z : ℂ) i) * v i) =
          ((Real.sqrt S : ℂ)⁻¹) *
            ((z : ℂ) * v 1 + ((z ^ 2 / Real.sqrt 2 : ℝ) : ℂ) * v 2) := by
        rw [Fin.sum_univ_three, hv0, mul_zero, zero_add]
        have h1 : (truncatedCoherentState 2 (z : ℂ) 1 : ℂ) =
            ((Real.sqrt S : ℂ)⁻¹) * (z : ℂ) := by
          rw [truncatedCoherentState_real_apply]; push_cast; simp [S, Nat.factorial]
        have h2 : (truncatedCoherentState 2 (z : ℂ) 2 : ℂ) =
            ((Real.sqrt S : ℂ)⁻¹) * ((z ^ 2 / Real.sqrt 2 : ℝ) : ℂ) := by
          rw [truncatedCoherentState_real_apply]; push_cast; simp [S, Nat.factorial]
        rw [h1, h2]; simp only [star_mul', Complex.star_def, Complex.conj_ofReal, star_inv₀]; ring
      change (∑ i : Fin 3, star (truncatedCoherentState 2 (z : ℂ) i) * v i) = 0 at hdz
      rw [hsum, mul_eq_zero] at hdz
      exact hdz.resolve_left hinv_ne
    have hlin0 := hpoly z₀ hd1
    have hlin1 := hpoly z₁ hd2
    have hv12_diff : ((z₀ * z₁ * (z₁ - z₀) / Real.sqrt 2 : ℝ) : ℂ) * v 2 = 0 := by
      have h := congrArg (fun w ↦ (z₁ : ℂ) * w) hlin0
      have h' := congrArg (fun w ↦ (z₀ : ℂ) * w) hlin1
      have hsub := congrArg₂ (· - ·) h' h
      simp only [sub_zero, mul_zero] at hsub
      convert hsub using 1; push_cast; ring
    have hcoef_ne : ((z₀ * z₁ * (z₁ - z₀) / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      refine Complex.ofReal_ne_zero.mpr (div_ne_zero ?_ (by positivity))
      exact mul_ne_zero (mul_ne_zero hz₀ hz₁) (sub_ne_zero.mpr hz₀₁.symm)
    have hv2 : v 2 = 0 := (mul_eq_zero.mp hv12_diff).resolve_left hcoef_ne
    rw [hv2, mul_zero, add_zero, mul_eq_zero] at hlin0
    have hv1 : v 1 = 0 := hlin0.resolve_left (Complex.ofReal_ne_zero.mpr hz₀)
    exact hv (funext fun i ↦ by fin_cases i <;> assumption)
  have hlt : 0 < RCLike.re (star v ⬝ᵥ (coherentRadarAltState 2 (z₀ : ℂ) (z₁ : ℂ) N_B x *ᵥ v)) :=
    lt_of_le_of_ne hnn hne.symm
  rw [Complex.lt_def]
  exact ⟨by simpa using hlt, by
    simpa [RCLike.im_to_complex, map_zero] using
      (RCLike.le_iff_re_im.mp (hdens.posSemidef.dotProduct_mulVec_nonneg v)).2⟩

/-- For `2 ≤ K`, `coherentRadarNullState K ζ₀ N_B` has rank at most `2` in dimension `K + 1 ≥ 3` and
is
therefore never positive definite. -/
theorem not_posDef_coherentRadarNullState {K : ℕ} (hK : 2 ≤ K) (ζ₀ : ℂ) (N_B : ℝ) :
    ¬ (coherentRadarNullState K ζ₀ N_B).PosDef := by
  intro hpd
  let u := truncatedCoherentState K ζ₀
  let i1 : Fin (K + 1) := ⟨1, by omega⟩
  let i2 : Fin (K + 1) := ⟨2, by omega⟩
  have hi10 : i1 ≠ 0 := Fin.ne_of_val_ne (by simp [i1])
  have hi20 : i2 ≠ 0 := Fin.ne_of_val_ne (by simp [i2])
  have hi12 : i1 ≠ i2 := Fin.ne_of_val_ne (by simp [i1, i2])
  have hkill (w : Fin (K + 1) → ℂ) (hw0 : w 0 = 0)
      (hwu : (∑ j : Fin (K + 1), star (u j) * w j) = 0) (hw : w ≠ 0) : False := by
    have h0 : (Matrix.single 0 0 (1 : ℂ) : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ) *ᵥ w = 0 := by
      ext a
      by_cases ha : a = 0
      · subst ha; simp [Matrix.mulVec, dotProduct, Matrix.single_apply, hw0]
      · simp [Matrix.mulVec, dotProduct, Ne.symm ha]
    have h1 : truncatedCoherentDensity K ζ₀ *ᵥ w = 0 := by
      ext a
      calc (truncatedCoherentDensity K ζ₀ *ᵥ w) a
          = u a * ∑ j : Fin (K + 1), star (u j) * w j := by
            simp only [Matrix.mulVec, dotProduct, truncatedCoherentDensity_apply]
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := by rw [hwu, mul_zero]
    have hdot : star w ⬝ᵥ (coherentRadarNullState K ζ₀ N_B *ᵥ w) = 0 := by
      rw [coherentRadarNullState_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        truncatedCoherentDensity_zero_eq_single, h0, h1, smul_zero, smul_zero, add_zero,
        dotProduct_zero]
    exact lt_irrefl (0 : ℂ) (hdot ▸ hpd.dotProduct_mulVec_pos hw)
  by_cases hu1 : u i1 = 0
  · let w : Fin (K + 1) → ℂ := Pi.single i1 1
    have hwu : (∑ j : Fin (K + 1), star (u j) * w j) = 0 := by
      rw [Finset.sum_eq_single i1]
      · simp [w, show u i1 = 0 from hu1]
      · intro j _ hj; simp [w, hj]
      · intro h; exact absurd (Finset.mem_univ i1) h
    exact hkill w (by simp [w, hi10.symm]) hwu (fun h ↦ by simpa [w] using congrFun h i1)
  · let w : Fin (K + 1) → ℂ := fun j ↦
      if j = i1 then -star (u i2) else if j = i2 then star (u i1) else 0
    have hwu : (∑ j : Fin (K + 1), star (u j) * w j) = 0 := by
      have hterm (j : Fin (K + 1)) :
          star (u j) * w j = (if j = i1 then -(star (u i1) * star (u i2)) else 0) +
            (if j = i2 then star (u i2) * star (u i1) else 0) := by
        by_cases hj1 : j = i1
        · subst hj1; simp [w, hi12]
        · by_cases hj2 : j = i2 <;> simp [w, hj1, hj2, hi12.symm]
      simp_rw [hterm]; simp [Finset.sum_add_distrib]; ring
    exact hkill w (by simp [w, hi10.symm, hi20.symm]) hwu
      (fun h ↦ hu1 <| by simpa [w, hi12.symm] using congrFun h i2)

end RadarStates

/-! ### Benchmark Parameters and Noncommuting Radar Error Analysis -/

section BenchmarkAnalysis

/-- Benchmark coherent-state null density matrix (`K = 4`, `ζ₀ = 1`, `N_B = 0.4`, Figure 2). -/
def coherentPaperRadarNull : Matrix (Fin 5) (Fin 5) ℂ :=
  coherentRadarNullState 4 1 (2 / 5)

/-- Benchmark coherent-state alternative density matrix (`K = 4`, `ζ₀ = 1`, `ζ₁ = 2`, `N_B = 0.4`,
`x = 0.8`, Figure 2). -/
def coherentPaperRadarAlt : Matrix (Fin 5) (Fin 5) ℂ :=
  coherentRadarAltState 4 1 2 (2 / 5) (4 / 5)

/-- Definitional unfolding of `coherentPaperRadarNull`. -/
theorem coherentPaperRadarNull_def :
    coherentPaperRadarNull = coherentRadarNullState 4 1 (2 / 5) := by rfl

/-- Definitional unfolding of `coherentPaperRadarAlt`. -/
theorem coherentPaperRadarAlt_def :
    coherentPaperRadarAlt = coherentRadarAltState 4 1 2 (2 / 5) (4 / 5) := by rfl

/-- `coherentPaperRadarNull` is a valid density matrix. -/
theorem isDensityMatrix_coherentPaperRadarNull : coherentPaperRadarNull.IsDensityMatrix := by
  rw [coherentPaperRadarNull_def]
  exact isDensityMatrix_coherentRadarNullState 4 1 (by constructor <;> norm_num)

/-- `coherentPaperRadarAlt` is a valid density matrix. -/
theorem isDensityMatrix_coherentPaperRadarAlt : coherentPaperRadarAlt.IsDensityMatrix := by
  rw [coherentPaperRadarAlt_def]
  exact isDensityMatrix_coherentRadarAltState 4 1 2 (by constructor <;> norm_num)
    (by constructor <;> norm_num)

/-- The benchmark coherent-state radar hypothesis states do not commute. -/
theorem not_commute_coherentPaperRadarAlt_coherentPaperRadarNull :
    ¬ Commute coherentPaperRadarAlt coherentPaperRadarNull := by
  rw [coherentPaperRadarAlt_def, coherentPaperRadarNull_def]
  exact not_commute_coherentRadarAltState_coherentRadarNullState (K := 4) (by norm_num) (z₀ :=
    1) (z₁ := 2)
    (by norm_num) (by norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)

/-- In particular, `coherentPaperRadarAlt ≠ coherentPaperRadarNull`. -/
theorem coherentPaperRadarAlt_ne_coherentPaperRadarNull : coherentPaperRadarAlt ≠
  coherentPaperRadarNull := by
  intro h; exact not_commute_coherentPaperRadarAlt_coherentPaperRadarNull (h ▸ Commute.refl _)

/-- `coherentPaperRadarNull` is singular (`¬ PosDef`). -/
theorem not_posDef_coherentPaperRadarNull : ¬ coherentPaperRadarNull.PosDef := by
  rw [coherentPaperRadarNull_def]; exact not_posDef_coherentRadarNullState (by norm_num) 1 (2 / 5)

/-- Upper bound `radarThreshold n ≤ 3 / 2` for all pulse counts `n : ℕ`. -/
theorem radarThreshold_le_three_halves (n : ℕ) : radarThreshold n ≤ (3 / 2 : ℝ) := by
  rw [radarThreshold_def, thresholdSchedule_def]
  have hden : (0 : ℝ) < 1 * (n : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hden]; linarith

/-- Loewner bound `coherentPaperRadarNull ≤ 5 • coherentPaperRadarAlt` reflecting
`coherentPaperRadarAlt = (1/5) • coherentPaperRadarNull + (4/5) • truncatedCoherentDensity 4 2`. -/
theorem coherentPaperRadarNull_le_five_smul_coherentPaperRadarAlt :
    coherentPaperRadarNull ≤ (5 : ℝ) • coherentPaperRadarAlt := by
  rw [Matrix.le_iff]
  have hdiff : (5 : ℝ) • coherentPaperRadarAlt - coherentPaperRadarNull =
      (4 : ℝ) • truncatedCoherentDensity 4 2 := by
    ext i j
    simp [coherentPaperRadarAlt, coherentPaperRadarNull, coherentRadarAltState, Complex.real_smul]
    ring
  rw [hdiff]
  exact (isDensityMatrix_truncatedCoherentDensity 4 2).posSemidef.smul (by norm_num)

private lemma trace_mul_vecMulVec_eq_inner {m : Type*} [Fintype m] [DecidableEq m]
    (P : Matrix m m ℂ) (v : EuclideanSpace ℂ m) :
    (P * Matrix.vecMulVec v.ofLp (star v.ofLp)).trace = inner ℂ v (P.toEuclideanLin v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Matrix.mulVec,
    Pi.star_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]
  simp_rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma re_trace_mul_density_pos_of_posSemidef {m : Type*} [Fintype m] [DecidableEq m]
    {P : Matrix m m ℂ} (hP : P.IsHermitian) (hP_sq : P * P = P)
    (v : EuclideanSpace ℂ m) :
    RCLike.re (P * Matrix.vecMulVec v.ofLp (star v.ofLp)).trace =
      ‖P.toEuclideanLin v‖ ^ 2 := by
  have h2 : inner ℂ v (P.toEuclideanLin v) =
      inner ℂ (P.toEuclideanLin v) (P.toEuclideanLin v) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    have hPsqv : (P *ᵥ (P *ᵥ v.ofLp)) = P *ᵥ v.ofLp := by rw [Matrix.mulVec_mulVec, hP_sq]
    have hlhs : (P.toEuclideanLin v).ofLp = P *ᵥ v.ofLp := rfl
    calc (P.toEuclideanLin v).ofLp ⬝ᵥ star v.ofLp
        = (P *ᵥ (P *ᵥ v.ofLp)) ⬝ᵥ star v.ofLp := by rw [hlhs, hPsqv]
      _ = ∑ i, (∑ j, P i j * (P *ᵥ v.ofLp) j) * star (v.ofLp i) := rfl
      _ = ∑ j, (P *ᵥ v.ofLp) j * ∑ i, P i j * star (v.ofLp i) := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ j, (P *ᵥ v.ofLp) j * star ((P *ᵥ v.ofLp) j) := by
          refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
          simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hji : P i j = star (P j i) := by
            simpa using (congrFun (congrFun hP.eq i) j).symm
          rw [← hji, mul_comm]
      _ = (P.toEuclideanLin v).ofLp ⬝ᵥ star (P.toEuclideanLin v).ofLp := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct]
  rw [trace_mul_vecMulVec_eq_inner, h2, inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- Nonvanishing single-pulse false-alarm rate on the coherent-state radar benchmark:
`0 < P_F^1(Π_1^{1*})`, matching Figure 3 (`Sequential_hypo_passive.png`). -/
theorem coherentPaperRadar_falseAlarmRate_one_pos :
    0 < falseAlarmRate (helstromProj (radarThreshold 1) coherentPaperRadarAlt
    coherentPaperRadarNull)
      coherentPaperRadarNull := by
  let ρ₁ := coherentPaperRadarAlt
  let ρ₀ := coherentPaperRadarNull
  let τ := radarThreshold 1
  let P₁ := helstromProj τ ρ₁ ρ₀
  let u₀ := truncatedCoherentState 4 0
  let u₁ := truncatedCoherentState 4 1
  let u₂ := truncatedCoherentState 4 2
  let D₀ := truncatedCoherentDensity 4 0
  let D₁ := truncatedCoherentDensity 4 1
  let D₂ := truncatedCoherentDensity 4 2
  have hP₁_eff : IsEffect P₁ := isEffect_helstromProj τ ρ₁ ρ₀
  have hnn : 0 ≤ falseAlarmRate P₁ ρ₀ :=
    (falseAlarmRate_mem_Icc hP₁_eff isDensityMatrix_coherentPaperRadarNull).1
  refine lt_of_le_of_ne hnn ?_
  intro hzero_eq
  have hzero : falseAlarmRate P₁ ρ₀ = 0 := hzero_eq.symm
  have hP₁_herm : P₁.IsHermitian := hP₁_eff.isHermitian
  have hP₁_sq : P₁ * P₁ = P₁ :=
    helstromProj_mul_self τ isDensityMatrix_coherentPaperRadarAlt.isHermitian
      isDensityMatrix_coherentPaperRadarNull.isHermitian
  have hρ₀_eq : ρ₀ = (3 / 5 : ℝ) • D₀ + (2 / 5 : ℝ) • D₁ := by
    have h35 : (1 - (2 / 5 : ℝ)) = 3 / 5 := by norm_num
    rw [show ρ₀ =
      coherentPaperRadarNull from rfl, coherentPaperRadarNull_def, coherentRadarNullState_def, h35]
  have hfa_decomp : falseAlarmRate P₁ ρ₀ =
      (3 / 5 : ℝ) * ‖P₁.toEuclideanLin u₀‖ ^ 2 +
        (2 / 5 : ℝ) * ‖P₁.toEuclideanLin u₁‖ ^ 2 := by
    rw [falseAlarmRate_def]
    dsimp only [D₀, D₁] at hρ₀_eq ⊢
    rw [hρ₀_eq, mul_add, mul_smul_comm, mul_smul_comm, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, map_add, RCLike.smul_re, RCLike.smul_re,
      truncatedCoherentDensity_def, truncatedCoherentDensity_def,
      re_trace_mul_density_pos_of_posSemidef hP₁_herm hP₁_sq u₀,
      re_trace_mul_density_pos_of_posSemidef hP₁_herm hP₁_sq u₁]
  have hu₀_norm : ‖P₁.toEuclideanLin u₀‖ = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [hzero, hfa_decomp, sq_nonneg ‖P₁.toEuclideanLin u₁‖])
  have hu₁_norm : ‖P₁.toEuclideanLin u₁‖ = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [hzero, hfa_decomp, sq_nonneg ‖P₁.toEuclideanLin u₀‖])
  have hP₁u₀ : P₁.toEuclideanLin u₀ = 0 := norm_eq_zero.mp hu₀_norm
  have hP₁u₁ : P₁.toEuclideanLin u₁ = 0 := norm_eq_zero.mp hu₁_norm
  have mul_coh_zero (ζ : ℂ) (hlin : P₁.toEuclideanLin (truncatedCoherentState 4 ζ) = 0) :
      P₁ * truncatedCoherentDensity 4 ζ = 0 := by
    ext i j
    have hi : (P₁.toEuclideanLin (truncatedCoherentState 4 ζ)) i = 0 := congrArg (fun v ↦ v i) hlin
    change (∑ m : Fin 5, P₁ i m * truncatedCoherentState 4 ζ m) = 0 at hi
    calc (P₁ * truncatedCoherentDensity 4 ζ) i j
        = (∑ m : Fin 5, P₁ i m * truncatedCoherentState 4 ζ m) *
            star (truncatedCoherentState 4 ζ j) := by
          simp only [Matrix.mul_apply, truncatedCoherentDensity_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ = 0 := by rw [hi, zero_mul]
  have hP₁D₀ : P₁ * D₀ = 0 := mul_coh_zero 0 hP₁u₀
  have hP₁D₁ : P₁ * D₁ = 0 := mul_coh_zero 1 hP₁u₁
  have hP₁ρ₀ : P₁ * ρ₀ = 0 := by
    rw [hρ₀_eq, mul_add, mul_smul_comm, mul_smul_comm, hP₁D₀, hP₁D₁, smul_zero, smul_zero, add_zero]
  have hρ₀P₁ : ρ₀ * P₁ = 0 := by
    have := congrArg Matrix.conjTranspose hP₁ρ₀
    rw [Matrix.conjTranspose_mul, isDensityMatrix_coherentPaperRadarNull.isHermitian.eq,
      hP₁_herm.eq,
      Matrix.conjTranspose_zero] at this
    exact this
  have hρ₁_sub : ρ₁ - τ • ρ₀ = (1 / 5 - τ) • ρ₀ + (4 / 5 : ℝ) • D₂ := by
    rw [show ρ₁ =
      coherentPaperRadarAlt from rfl, coherentPaperRadarAlt_def, coherentRadarAltState_def,
      ← coherentPaperRadarNull_def]
    ext i j; simp [ρ₀, D₂, Complex.real_smul]; ring
  have hcomm_D₂ : P₁ * D₂ = D₂ * P₁ := by
    have hΔ_herm : (ρ₁ - τ • ρ₀).IsHermitian :=
      isDensityMatrix_coherentPaperRadarAlt.isHermitian.sub
        (isDensityMatrix_coherentPaperRadarNull.isHermitian.smul (IsSelfAdjoint.all τ))
    have hcomm_Δ : P₁ * (ρ₁ - τ • ρ₀) = (ρ₁ - τ • ρ₀) * P₁ := by
      dsimp only [P₁]; rw [helstromProj_def, hΔ_herm.cfc_mul, hΔ_herm.mul_cfc]
      exact cfc_congr fun t _ ↦ mul_comm _ _
    have h1 : P₁ * (ρ₁ - τ • ρ₀) = (4 / 5 : ℝ) • (P₁ * D₂) := by
      rw [hρ₁_sub, mul_add, mul_smul_comm, mul_smul_comm, hP₁ρ₀, smul_zero, zero_add]
    have h2 : (ρ₁ - τ • ρ₀) * P₁ = (4 / 5 : ℝ) • (D₂ * P₁) := by
      rw [hρ₁_sub, add_mul, smul_mul_assoc, smul_mul_assoc, hρ₀P₁, smul_zero, zero_add]
    rw [h1, h2] at hcomm_Δ
    have hdiv := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℂ ↦ (5 / 4 : ℝ) • M) hcomm_Δ
    simpa only [smul_smul, show (5 / 4 : ℝ) * (4 / 5 : ℝ) = 1 by norm_num, one_smul] using hdiv
  have hP₁u₂_ne : P₁.toEuclideanLin u₂ ≠ 0 := by
    intro hP₁u₂
    have hP₁D₂ : P₁ * D₂ = 0 := mul_coh_zero 2 hP₁u₂
    have hP₁Δ_tr : RCLike.re (P₁ * (ρ₁ - τ • ρ₀)).trace = 0 := by
      rw [hρ₁_sub, mul_add, mul_smul_comm, mul_smul_comm, hP₁ρ₀, hP₁D₂, smul_zero, smul_zero,
        add_zero, Matrix.trace_zero, map_zero]
    have hopt : RCLike.re (D₂ * (ρ₁ - τ • ρ₀)).trace ≤ RCLike.re (P₁ * (ρ₁ - τ • ρ₀)).trace := by
      have hrisk := bayesianRisk_helstromProj_le (c₀ := τ) (c₁ := 1) one_pos
        (isEffect_truncatedCoherentDensity 4 2) isDensityMatrix_coherentPaperRadarAlt.isHermitian
        isDensityMatrix_coherentPaperRadarNull.isHermitian
      have hsub := bayesianRisk_sub_eq (c₀ := τ) (c₁ := 1) one_ne_zero P₁ D₂ ρ₁ ρ₀
      simp only [div_one, one_mul] at hrisk hsub
      rw [Matrix.sub_mul, Matrix.trace_sub, map_sub] at hsub
      have hdiff : bayesianRisk τ 1 P₁ ρ₁ ρ₀ - bayesianRisk τ 1 D₂ ρ₁ ρ₀ ≤ 0 :=
        sub_nonpos.mpr hrisk
      linarith
    have hD₂_pos : 0 < RCLike.re (D₂ * (ρ₁ - τ • ρ₀)).trace := by
      have hτ_val : τ = 11 / 10 := by
        rw [show τ = radarThreshold 1 from rfl, radarThreshold_def, thresholdSchedule_def]
        norm_num
      have hρ₁ : ρ₁ - τ • ρ₀ = (-9 / 10 : ℝ) • ρ₀ + (4 / 5 : ℝ) • D₂ := by
        rw [hρ₁_sub, hτ_val]; norm_num
      have hD₂D₂ : RCLike.re (D₂ * D₂).trace = 1 := by
        rw [show D₂ * D₂ = D₂ from truncatedCoherentDensity_mul_self 4 2]
        exact (isDensityMatrix_truncatedCoherentDensity 4 2).re_trace
      have hD₂D₀ : RCLike.re (D₂ * D₀).trace ≤ 1 / 10 := by
        have hS₂ : (∑ j : Fin 5, (2 : ℝ) ^ (2 * j.val) / (j.val.factorial : ℝ)) = 103 / 3 := by
          rw [Fin.sum_univ_five]; norm_num [Nat.factorial]
        have hu₂_0 : RCLike.re (u₂ 0) ^ 2 = 3 / 103 := by
          have h := (truncatedCoherentState_real_coord 4 2 0).1
          change RCLike.re (u₂ 0) = _ at h
          rw [hS₂] at h
          simp only [Fin.val_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
            Real.sqrt_one, div_one, mul_one] at h
          rw [h, inv_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        have htr : RCLike.re (D₂ * D₀).trace = RCLike.re (u₂ 0) ^ 2 := by
          have hc : u₂ 0 = ((RCLike.re (u₂ 0) : ℝ) : ℂ) := by
            simpa [u₂] using (truncatedCoherentState_real_coord 4 2 0).2
          have htr_eq : (D₂ * D₀).trace = u₂ 0 * star (u₂ 0) := by
            dsimp only [D₂, D₀, u₂]
            simp only [Matrix.trace, Matrix.diag_apply]
            rw [Finset.sum_eq_single (0 : Fin 5)]
            · rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin 5)]
              · simp [truncatedCoherentDensity_apply]
              · intro m _ hm; simp [truncatedCoherentDensity_apply, hm]
              · intro h; exact absurd (Finset.mem_univ (0 : Fin 5)) h
            · intro i _ hi
              rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun m _ ↦ ?_
              simp [truncatedCoherentDensity_apply, hi]
            · intro h; exact absurd (Finset.mem_univ (0 : Fin 5)) h
          rw [htr_eq]
          conv_lhs =>
            rw [hc, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq]
          rw [RCLike.re_to_complex, Complex.ofReal_re]
        rw [htr, hu₂_0]; norm_num
      have hD₂D₁ : RCLike.re (D₂ * D₁).trace ≤ 1 := by
        have h1 : Matrix.schattenNorm 1 D₁ = 1 := by
          rw [schattenNorm_one_of_posSemidef
              (isDensityMatrix_truncatedCoherentDensity 4 1).posSemidef,
            (isDensityMatrix_truncatedCoherentDensity 4 1).re_trace]
        have hle := abs_re_trace_mul_le_schattenNorm_one_of_effect
          (isEffect_truncatedCoherentDensity 4 2) (X := D₁)
        exact (le_abs_self _).trans (hle.trans h1.le)
      have hD₂ρ₀ : RCLike.re (D₂ * ρ₀).trace ≤ 23 / 50 := by
        rw [hρ₀_eq, mul_add, mul_smul_comm, mul_smul_comm, Matrix.trace_add, Matrix.trace_smul,
          Matrix.trace_smul, map_add, RCLike.smul_re, RCLike.smul_re]
        linarith
      rw [hρ₁, mul_add, mul_smul_comm, mul_smul_comm, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_smul, map_add, RCLike.smul_re, RCLike.smul_re, hD₂D₂]
      linarith
    linarith
  have heig : D₂.toEuclideanLin (P₁.toEuclideanLin u₂) = P₁.toEuclideanLin u₂ := by
    have h1 : (P₁ * D₂).toEuclideanLin u₂ = P₁.toEuclideanLin (D₂.toEuclideanLin u₂) := by
      ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have h2 : (D₂ * P₁).toEuclideanLin u₂ = D₂.toEuclideanLin (P₁.toEuclideanLin u₂) := by
      ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have hD₂u₂ : D₂.toEuclideanLin u₂ = u₂ := by
      ext i
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, D₂,
        truncatedCoherentDensity_apply]
      calc (∑ m : Fin 5, u₂ i * star (u₂ m) * u₂ m)
          = u₂ i * ∑ m : Fin 5, star (u₂ m) * u₂ m := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
        _ = u₂ i := by rw [sum_star_mul_truncatedCoherentState 4 2, mul_one]
    rw [← h2, ← hcomm_D₂, h1, hD₂u₂]
  have hD₂_apply : D₂.toEuclideanLin (P₁.toEuclideanLin u₂) =
      inner ℂ u₂ (P₁.toEuclideanLin u₂) • u₂ := by
    ext i
    rw [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Matrix.mulVec,
      Pi.star_apply, D₂, truncatedCoherentDensity_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have h0_lhs : inner ℂ u₀ (P₁.toEuclideanLin u₂) = 0 := by
    have hadj : inner ℂ u₀ (P₁.toEuclideanLin u₂) = inner ℂ (P₁.toEuclideanLin u₀) u₂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Matrix.mulVec,
        Pi.star_apply, star_sum, star_mul']
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hji : star (P₁ i j) = P₁ j i := by
        simpa using congrFun (congrFun hP₁_herm.eq j) i
      rw [← hji]; ring
    rw [hadj, hP₁u₀, inner_zero_left]
  have h0_rhs : inner ℂ u₀ (inner ℂ u₂ (P₁.toEuclideanLin u₂) • u₂) =
      inner ℂ u₂ (P₁.toEuclideanLin u₂) * inner ℂ u₀ u₂ :=
    inner_smul_right _ _ _
  have heq_zero : inner ℂ u₂ (P₁.toEuclideanLin u₂) * inner ℂ u₀ u₂ = 0 := by
    rw [← h0_rhs, ← hD₂_apply, heig, h0_lhs]
  have hcoeff_ne : inner ℂ u₂ (P₁.toEuclideanLin u₂) ≠ 0 := by
    intro hc
    have hre := congrArg RCLike.re hc
    have hnorm_sq : RCLike.re (inner ℂ u₂ (P₁.toEuclideanLin u₂)) = ‖P₁.toEuclideanLin u₂‖ ^ 2 := by
      rw [← trace_mul_vecMulVec_eq_inner]
      exact re_trace_mul_density_pos_of_posSemidef hP₁_herm hP₁_sq u₂
    rw [hnorm_sq, map_zero, sq_eq_zero_iff, norm_eq_zero] at hre
    exact hP₁u₂_ne hre
  have hu₀u₂_ne : inner ℂ u₀ u₂ ≠ 0 := by
    have hu₀u₂ : inner ℂ u₀ u₂ = u₂ 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply]
      rw [Finset.sum_eq_single (0 : Fin 5)]
      · simp [u₀]
      · intro m _ hm; simp [u₀, hm]
      · intro h; exact absurd (Finset.mem_univ (0 : Fin 5)) h
    rw [hu₀u₂]
    have hS₂ : (∑ j : Fin 5, (2 : ℝ) ^ (2 * j.val) / (j.val.factorial : ℝ)) = 103 / 3 := by
      rw [Fin.sum_univ_five]; norm_num [Nat.factorial]
    have h := (truncatedCoherentState_real_coord 4 2 0).1
    change RCLike.re (u₂ 0) = _ at h
    rw [hS₂] at h
    simp only [Fin.val_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      Real.sqrt_one, div_one, mul_one] at h
    intro hu₂0
    have := congrArg RCLike.re hu₂0
    rw [h, map_zero, inv_eq_zero] at this
    exact (Real.sqrt_ne_zero'.mpr (by norm_num)) this
  rcases mul_eq_zero.mp heq_zero with h1 | h2
  · exact hcoeff_ne h1
  · exact hu₀u₂_ne h2

/-- At `n = 1`, the Helstrom detector's true-positive rate strictly exceeds its false-alarm rate:
`P_F^1(Π_1^{1*}) < P_D^1(Π_1^{1*})`. -/
theorem coherentPaperRadar_detectionRate_one_gt_falseAlarmRate_one :
    falseAlarmRate (helstromProj (radarThreshold 1) coherentPaperRadarAlt coherentPaperRadarNull)
        coherentPaperRadarNull <
      detectionRate (helstromProj (radarThreshold 1) coherentPaperRadarAlt coherentPaperRadarNull)
        coherentPaperRadarAlt := by
  let P₁ := helstromProj (radarThreshold 1) coherentPaperRadarAlt coherentPaperRadarNull
  have hP₁ : IsEffect P₁ := isEffect_helstromProj _ _ _
  have hrisk := bayesianRisk_helstromProj_le (c₀ := radarThreshold 1) (c₁ := 1) one_pos
    Matrix.isEffect_zero isDensityMatrix_coherentPaperRadarAlt.isHermitian
    isDensityMatrix_coherentPaperRadarNull.isHermitian
  have hsub := bayesianRisk_sub_eq (c₀ := radarThreshold 1) (c₁ := 1) one_ne_zero
    P₁ 0 coherentPaperRadarAlt coherentPaperRadarNull
  simp only [div_one, one_mul, zero_sub] at hrisk hsub
  have hge :
      0 ≤ detectionRate P₁ coherentPaperRadarAlt - radarThreshold 1 * falseAlarmRate P₁
        coherentPaperRadarNull := by
    have hr : bayesianRisk (radarThreshold 1) 1 P₁ coherentPaperRadarAlt coherentPaperRadarNull -
        bayesianRisk (radarThreshold 1) 1 0 coherentPaperRadarAlt coherentPaperRadarNull ≤ 0 :=
          sub_nonpos.mpr hrisk
    rw [hsub, Matrix.neg_mul, Matrix.trace_neg, map_neg, neg_nonpos, Matrix.mul_sub,
      mul_smul_comm, Matrix.trace_sub, Matrix.trace_smul, map_sub, RCLike.smul_re] at hr
    rw [detectionRate_def, falseAlarmRate_def]
    exact hr
  have hτ : radarThreshold 1 = 11 / 10 := by
    rw [radarThreshold_def, thresholdSchedule_def]; norm_num
  have hfa : 0 < falseAlarmRate P₁ coherentPaperRadarNull :=
    coherentPaperRadar_falseAlarmRate_one_pos
  rw [hτ] at hge
  linarith

end BenchmarkAnalysis

/-! ### Benchmark Stackelberg Games and Locally Robust Spoofing Channel -/

section SpoofingChannel

/-- Instantiation of `StackelbergGame` on the five-level coherent-state quantum radar (`Fin 5`)
with pulse count `n` and KL regularization parameter `lam > 0`. -/
@[expose] def coherentPaperRadarStackelbergGame (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    StackelbergGame ℂ (Fin 5) where
  sampleCount := n
  nullState := coherentPaperRadarNull
  altState := coherentPaperRadarAlt
  nullState_isDensity := isDensityMatrix_coherentPaperRadarNull
  altState_isDensity := isDensityMatrix_coherentPaperRadarAlt
  costNull := 7 / 10 * n + 3 / 2
  costAlt := n + 1
  costNull_pos := by positivity
  costAlt_pos := by positivity
  regWeight := regParam lam n
  regWeight_pos := regParam_pos hlam n

/-- Definitional unfolding of `coherentPaperRadarStackelbergGame`. -/
theorem coherentPaperRadarStackelbergGame_def (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    coherentPaperRadarStackelbergGame n hlam =
      { sampleCount := n, nullState := coherentPaperRadarNull, altState := coherentPaperRadarAlt,
        nullState_isDensity := isDensityMatrix_coherentPaperRadarNull,
        altState_isDensity := isDensityMatrix_coherentPaperRadarAlt,
        costNull := 7 / 10 * n + 3 / 2, costAlt := n + 1,
        costNull_pos := by positivity, costAlt_pos := by positivity,
        regWeight := regParam lam n, regWeight_pos := regParam_pos hlam n } := by rfl

/-- The leader strategy of `coherentPaperRadarStackelbergGame` coincides with the Helstrom projector
at
threshold `radarThreshold n`. -/
@[simp]
theorem coherentPaperRadarStackelbergGame_detectorStrategy_eq (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (coherentPaperRadarStackelbergGame n hlam).detectorStrategy =
      helstromProj (radarThreshold n)
        (tensorState n coherentPaperRadarAlt)
        (tensorState n coherentPaperRadarNull) := by
  have hratio : (7 / 10 * (n : ℝ) + 3 / 2) / ((n : ℝ) + 1) = radarThreshold n := by
    rw [radarThreshold_def, thresholdSchedule_def]
    ring
  rw [StackelbergGame.detectorStrategy_def]
  dsimp only [coherentPaperRadarStackelbergGame]
  rw [hratio]
  rfl

/-- Counterfactual Bayesian optimality of the passive radar detector in
`coherentPaperRadarStackelbergGame`. -/
theorem coherentPaperRadarStackelbergGame_detector_optimal (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    {P : Matrix (Fin n → Fin 5) (Fin n → Fin 5) ℂ} (hP : IsEffect P) :
    IsEffect (coherentPaperRadarStackelbergGame n hlam).detectorStrategy ∧
      bayesianRisk (7 / 10 * n + 3 / 2) (n + 1)
        (coherentPaperRadarStackelbergGame n hlam).detectorStrategy
        (tensorState n coherentPaperRadarAlt) (tensorState n coherentPaperRadarNull) ≤
      bayesianRisk (7 / 10 * n + 3 / 2) (n + 1) P
        (tensorState n coherentPaperRadarAlt) (tensorState n coherentPaperRadarNull) := by
  exact (coherentPaperRadarStackelbergGame n hlam).detectorStrategy_optimal hP

/-- Full-support three-level coherent-state truncation (`K = 2`, `Fin 3`) of the quantum radar
Stackelberg game,
  where `coherentRadarAltState 2 1 2 (2 / 5) (4 / 5)` is strictly positive definite while
`coherentRadarNullState 2 1 (2 / 5)` remains singular. -/
@[expose] def coherentPaperRadarFin3StackelbergGame (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    StackelbergGame ℂ (Fin 3) where
  sampleCount := n
  nullState := coherentRadarNullState 2 1 (2 / 5)
  altState := coherentRadarAltState 2 1 2 (2 / 5) (4 / 5)
  nullState_isDensity := isDensityMatrix_coherentRadarNullState 2 1 (by constructor <;> norm_num)
  altState_isDensity := isDensityMatrix_coherentRadarAltState 2 1 2 (by constructor <;> norm_num)
    (by constructor <;> norm_num)
  costNull := 7 / 10 * n + 3 / 2
  costAlt := n + 1
  costNull_pos := by positivity
  costAlt_pos := by positivity
  regWeight := regParam lam n
  regWeight_pos := regParam_pos hlam n

/-- Definitional unfolding of `coherentPaperRadarFin3StackelbergGame`. -/
theorem coherentPaperRadarFin3StackelbergGame_def (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    coherentPaperRadarFin3StackelbergGame n hlam =
      { sampleCount := n, nullState := coherentRadarNullState 2 1 (2 / 5),
        altState := coherentRadarAltState 2 1 2 (2 / 5) (4 / 5),
        nullState_isDensity :=
          isDensityMatrix_coherentRadarNullState 2 1 (by constructor <;> norm_num),
        altState_isDensity :=
          isDensityMatrix_coherentRadarAltState 2 1 2 (by constructor <;> norm_num)
          (by constructor <;> norm_num),
        costNull := 7 / 10 * n + 3 / 2, costAlt := n + 1,
        costNull_pos := by positivity, costAlt_pos := by positivity,
        regWeight := regParam lam n, regWeight_pos := regParam_pos hlam n } := by rfl

/-- Equilibrium optimality and uniqueness of the attacker's Gibbs strategies on the full-support
coherent-state truncation `coherentPaperRadarFin3StackelbergGame` (without positive definiteness of
the null
state). -/
theorem coherentPaperRadarFin3StackelbergGame_attacker_optimal (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    {σ₁ σ₀ : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ}
    (hσ₁ : σ₁.IsDensityMatrix) (hσ₀ : σ₀.IsDensityMatrix) :
    let G := coherentPaperRadarFin3StackelbergGame n hlam
    G.attackerAltStrategy.IsDensityMatrix ∧
      G.attackerNullStrategy.IsDensityMatrix ∧
      attackerUtility n (regParam lam n) (coherentRadarNullState 2 1 (2 / 5))
          (coherentRadarAltState 2 1 2 (2 / 5) (4 / 5)) G.detectorStrategy
          G.attackerAltStrategy G.attackerNullStrategy ≤
        attackerUtility n (regParam lam n) (coherentRadarNullState 2 1 (2 / 5))
          (coherentRadarAltState 2 1 2 (2 / 5) (4 / 5)) G.detectorStrategy σ₁ σ₀ ∧
      (attackerUtility n (regParam lam n) (coherentRadarNullState 2 1 (2 / 5))
          (coherentRadarAltState 2 1 2 (2 / 5) (4 / 5)) G.detectorStrategy σ₁ σ₀ =
        attackerUtility n (regParam lam n) (coherentRadarNullState 2 1 (2 / 5))
          (coherentRadarAltState 2 1 2 (2 / 5) (4 / 5)) G.detectorStrategy
          G.attackerAltStrategy G.attackerNullStrategy ↔
        σ₁ = G.attackerAltStrategy ∧ σ₀ = G.attackerNullStrategy) := by
  exact (coherentPaperRadarFin3StackelbergGame n hlam).attackerStrategies_optimal
    (posDef_coherentRadarAltState_fin_three (by norm_num) (by norm_num) (by norm_num)
      (by constructor <;> norm_num) (by constructor <;> norm_num)) hσ₁ hσ₀

/-- Physical spoofing Kraus family on `Fin 5` that replaces the reflected photonic pulse by the
background-noise state `coherentPaperRadarNull` with probability `γ ∈ [0,
  1]` and leaves it intact with
probability `1 - γ`. -/
def coherentRadarSpoofingKraus (γ : ℝ) : (Unit ⊕ (Fin 5 × Fin 5)) → Matrix (Fin 5) (Fin 5) ℂ
  | Sum.inl () => ((Real.sqrt (1 - γ) : ℝ) : ℂ) • (1 : Matrix (Fin 5) (Fin 5) ℂ)
  | Sum.inr p => ((Real.sqrt γ : ℝ) : ℂ) • replacementKraus coherentPaperRadarNull p

/-- Definitional unfolding of `coherentRadarSpoofingKraus`. -/
theorem coherentRadarSpoofingKraus_def (γ : ℝ) :
    coherentRadarSpoofingKraus γ = fun k ↦ match k with
      | Sum.inl () => ((Real.sqrt (1 - γ) : ℝ) : ℂ) • (1 : Matrix (Fin 5) (Fin 5) ℂ)
      | Sum.inr p => ((Real.sqrt γ : ℝ) : ℂ) • replacementKraus coherentPaperRadarNull p := by rfl

/-- For `γ ∈ [0, 1]`, `coherentRadarSpoofingKraus γ` is trace-preserving (`∑ K_k K_kᴴ = 1`). -/
theorem isTracePreservingKraus_coherentRadarSpoofingKraus {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    isTracePreservingKraus (coherentRadarSpoofingKraus γ) := by
  rw [isTracePreservingKraus_def, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ.2
  have hinl : coherentRadarSpoofingKraus γ (Sum.inl ()) * (coherentRadarSpoofingKraus γ (Sum.inl
    ()))ᴴ =
      (1 - γ) • (1 : Matrix (Fin 5) (Fin 5) ℂ) := by
    dsimp only [coherentRadarSpoofingKraus]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_mul_smul_comm, mul_one,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt h1γ]
    ext i j; simp [Complex.real_smul]
  have hinr : (∑ p : Fin 5 × Fin 5,
      coherentRadarSpoofingKraus γ (Sum.inr p) * (coherentRadarSpoofingKraus γ (Sum.inr p))ᴴ) =
      γ • (1 : Matrix (Fin 5) (Fin 5) ℂ) := by
    have hterm (p : Fin 5 × Fin 5) :
        coherentRadarSpoofingKraus γ (Sum.inr p) * (coherentRadarSpoofingKraus γ (Sum.inr p))ᴴ =
          γ • (replacementKraus coherentPaperRadarNull p * (replacementKraus
            coherentPaperRadarNull p)ᴴ) := by
      dsimp only [coherentRadarSpoofingKraus]
      rw [Matrix.conjTranspose_smul, smul_mul_smul_comm, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Real.mul_self_sqrt hγ.1]
      ext i j; simp [Complex.real_smul]
    simp_rw [hterm, ← Finset.smul_sum]
    have hrep := isTracePreservingKraus_replacementKraus isDensityMatrix_coherentPaperRadarNull
    rw [isTracePreservingKraus_def] at hrep
    rw [hrep]
  rw [hinl, hinr, ← add_smul, sub_add_cancel, one_smul]

/-- Bundled `QuantumInformation.QuantumChannel` induced by `coherentRadarSpoofingKraus γ`. -/
def coherentRadarSpoofingQuantumChannel {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    QuantumInformation.QuantumChannel (Fin 5) (Fin 5) :=
  toQuantumChannel (coherentRadarSpoofingKraus γ) (isTracePreservingKraus_coherentRadarSpoofingKraus
  hγ)

/-- Definitional unfolding of `coherentRadarSpoofingQuantumChannel`. -/
theorem coherentRadarSpoofingQuantumChannel_def {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    coherentRadarSpoofingQuantumChannel hγ =
      toQuantumChannel (coherentRadarSpoofingKraus γ)
        (isTracePreservingKraus_coherentRadarSpoofingKraus hγ) := by rfl

/-- Explicit action of `coherentRadarSpoofingKraus γ` on any matrix `X : Matrix (Fin 5) (Fin 5) ℂ`:
`krausAction (coherentRadarSpoofingKraus γ) X =
  (1 - γ) • X + γ • (X.trace • coherentPaperRadarNull)`. -/
theorem krausAction_coherentRadarSpoofingKraus_eq {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (X : Matrix (Fin 5) (Fin 5) ℂ) :
    krausAction (coherentRadarSpoofingKraus γ) X =
      (1 - γ) • X + γ • (X.trace • coherentPaperRadarNull) := by
  rw [krausAction_def, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ.2
  have hinl : (coherentRadarSpoofingKraus γ (Sum.inl ()))ᴴ * X * coherentRadarSpoofingKraus γ
    (Sum.inl ()) =
      (1 - γ) • X := by
    dsimp only [coherentRadarSpoofingKraus]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_mul_assoc, one_mul,
      mul_smul_comm, mul_one, smul_smul, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Real.mul_self_sqrt h1γ]
    ext i j; simp [Complex.real_smul]
  have hinr : (∑ p : Fin 5 × Fin 5,
      (coherentRadarSpoofingKraus γ (Sum.inr p))ᴴ * X * coherentRadarSpoofingKraus γ (Sum.inr p)) =
      γ • (X.trace • coherentPaperRadarNull) := by
    have hterm (p : Fin 5 × Fin 5) :
        (coherentRadarSpoofingKraus γ (Sum.inr p))ᴴ * X * coherentRadarSpoofingKraus γ (Sum.inr p) =
          γ • ((replacementKraus coherentPaperRadarNull p)ᴴ * X * replacementKraus
            coherentPaperRadarNull p) := by
      dsimp only [coherentRadarSpoofingKraus]
      rw [Matrix.conjTranspose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hγ.1]
      ext i j; simp [Complex.real_smul]
    simp_rw [hterm, ← Finset.smul_sum]
    have hact := krausAction_replacementKraus isDensityMatrix_coherentPaperRadarNull.posSemidef X
    rw [krausAction_def] at hact
    rw [hact]
  rw [hinl, hinr]

/-- `coherentRadarSpoofingKraus γ` leaves the benchmark null state `coherentPaperRadarNull`
invariant. -/
theorem krausAction_coherentRadarSpoofingKraus_coherentPaperRadarNull {γ : ℝ} (hγ : γ ∈ Set.Icc (0 :
ℝ) 1) :
    krausAction (coherentRadarSpoofingKraus γ) coherentPaperRadarNull = coherentPaperRadarNull := by
  rw [krausAction_coherentRadarSpoofingKraus_eq hγ, isDensityMatrix_coherentPaperRadarNull.trace,
    one_smul,
    ← add_smul, sub_add_cancel, one_smul]

/-- Action of `coherentRadarSpoofingKraus γ` on `coherentPaperRadarAlt`. -/
theorem krausAction_coherentRadarSpoofingKraus_coherentPaperRadarAlt {γ : ℝ} (hγ : γ ∈ Set.Icc (0 :
ℝ) 1) :
    krausAction (coherentRadarSpoofingKraus γ) coherentPaperRadarAlt =
      (1 - γ) • coherentPaperRadarAlt + γ • coherentPaperRadarNull := by
  rw [krausAction_coherentRadarSpoofingKraus_eq hγ, isDensityMatrix_coherentPaperRadarAlt.trace,
    one_smul]

/-- Loewner domination of `krausAction (coherentRadarSpoofingKraus γ) coherentPaperRadarAlt` by
`(1 + 4 * γ) • coherentPaperRadarAlt`. -/
theorem krausAction_coherentRadarSpoofingKraus_coherentPaperRadarAlt_le {γ : ℝ} (hγ : γ ∈ Set.Icc (0
: ℝ) 1) :
    krausAction (coherentRadarSpoofingKraus γ) coherentPaperRadarAlt ≤
      (1 + 4 * γ) • coherentPaperRadarAlt := by
  rw [krausAction_coherentRadarSpoofingKraus_coherentPaperRadarAlt hγ, Matrix.le_iff]
  have h5 := Matrix.le_iff.mp coherentPaperRadarNull_le_five_smul_coherentPaperRadarAlt
  have hdiff : (1 + 4 * γ) • coherentPaperRadarAlt - ((1 - γ) • coherentPaperRadarAlt + γ •
    coherentPaperRadarNull) =
      γ • ((5 : ℝ) • coherentPaperRadarAlt - coherentPaperRadarNull) := by
    ext i j; simp [Complex.real_smul]; ring
  rw [hdiff]
  exact h5.smul hγ.1

/-- Lower Loewner domination `((1 + 4 * γ) / 5) • coherentPaperRadarNull ≤
krausAction (coherentRadarSpoofingKraus γ) coherentPaperRadarAlt`. -/
theorem coherentPaperRadarNull_le_spoofing_coherentPaperRadarAlt {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ)
1) :
    ((1 + 4 * γ) / 5 : ℝ) • coherentPaperRadarNull ≤
      krausAction (coherentRadarSpoofingKraus γ) coherentPaperRadarAlt := by
  rw [krausAction_coherentRadarSpoofingKraus_coherentPaperRadarAlt hγ, Matrix.le_iff]
  have h5 := Matrix.le_iff.mp coherentPaperRadarNull_le_five_smul_coherentPaperRadarAlt
  have hdiff : (1 - γ) • coherentPaperRadarAlt + γ • coherentPaperRadarNull -
      ((1 + 4 * γ) / 5 : ℝ) • coherentPaperRadarNull =
      ((1 - γ) / 5 : ℝ) • ((5 : ℝ) • coherentPaperRadarAlt - coherentPaperRadarNull) := by
    ext i j; simp [Complex.real_smul]; ring
  rw [hdiff]
  exact h5.smul (div_nonneg (sub_nonneg.mpr hγ.2) (by norm_num))

private lemma schattenNorm_one_kronecker_of_isDensityMatrix' {m₁ m₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    (A : Matrix m₁ m₁ ℂ) {σ : Matrix m₂ m₂ ℂ} (hσ : σ.IsDensityMatrix) :
    Matrix.schattenNorm 1 (A ⊗ₖ σ) = Matrix.schattenNorm 1 A := by
  have hS : (A ⊗ₖ σ)ᴴ * (A ⊗ₖ σ) = (Aᴴ * A) ⊗ₖ (σ * σ) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hσ.isHermitian.eq]
  have hsq : (CFC.abs A ⊗ₖ σ) * (CFC.abs A ⊗ₖ σ) = star (A ⊗ₖ σ) * (A ⊗ₖ σ) := by
    rw [Matrix.star_eq_conjTranspose, hS, ← Matrix.mul_kronecker_mul,
      ← Matrix.star_eq_conjTranspose, CFC.abs_mul_abs]
  have hnonneg : 0 ≤ CFC.abs A ⊗ₖ σ :=
    Matrix.nonneg_iff_posSemidef.mpr ((Matrix.posSemidef_abs A).kronecker hσ.posSemidef)
  have habs : CFC.abs (A ⊗ₖ σ) = CFC.abs A ⊗ₖ σ := by
    rw [CFC.abs]
    exact (CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg _) hnonneg).mpr hsq
  rw [Matrix.schattenNorm_eq_re_trace_rpow 1 (A ⊗ₖ σ),
    Matrix.schattenNorm_eq_re_trace_rpow 1 A, habs,
    CFC.rpow_one _ ((Matrix.posSemidef_abs A).kronecker hσ.posSemidef).nonneg,
    CFC.rpow_one _ (Matrix.posSemidef_abs A).nonneg, Matrix.trace_kronecker,
    hσ.trace, mul_one]

private lemma schattenNorm_one_partialTraceRight_le {n : ℕ}
    (X : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :
    Matrix.schattenNorm 1 (Matrix.partialTraceRight X) ≤ Matrix.schattenNorm 1 X := by
  let Y : Matrix (Fin n) (Fin n) ℂ := Matrix.partialTraceRight X
  obtain ⟨U, V, hSVD⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary Y
  let W : Matrix (Fin n) (Fin n) ℂ := V.1ᴴ * U.1ᴴ
  let D : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal fun i : Fin n ↦ ((Y.toEuclideanLin.singularValues i : ℝ) : ℂ)
  have hWY : W * Y = V.1ᴴ * D * V.1 := by
    dsimp only [W]
    rw [hSVD]
    have hU : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    calc (V.1ᴴ * U.1ᴴ) * (U.1 * D * V.1)
        = V.1ᴴ * ((U.1ᴴ * U.1) * D) * V.1 := by simp only [mul_assoc]
      _ = V.1ᴴ * D * V.1 := by rw [hU, one_mul]
  have htr_WY : (W * Y).trace = ((Matrix.schattenNorm 1 Y : ℝ) : ℂ) := by
    have hV : V.1 * V.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp V.2
    rw [hWY, Matrix.trace_mul_cycle, hV, one_mul, Matrix.trace_diagonal,
      Matrix.schattenNorm_one]
    simp only [Complex.ofReal_sum]
    exact Fintype.sum_equiv (finCongr (Fintype.card_fin n)).symm _ _ fun i ↦ by simp
  have htr_kron : ((W ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * X).trace = (W * Y).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
    calc (∑ i : Fin n, ∑ a : Fin n, ∑ j : Fin n, ∑ b : Fin n,
            (W i j * (if a = b then (1 : ℂ) else 0)) * X (j, b) (i, a))
        = ∑ i : Fin n, ∑ a : Fin n, ∑ j : Fin n, W i j * X (j, a) (i, a) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦
            Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [Ne.symm hb])
            (fun h ↦ absurd (Finset.mem_univ a) h)]
          simp
      _ = ∑ i : Fin n, ∑ j : Fin n, W i j * ∑ a : Fin n, X (j, a) (i, a) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ i : Fin n, ∑ j : Fin n, W i j * Y j i := by
          simp [Y, Matrix.partialTraceRight_apply]
  have hKW_unit : (W ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ *
      (W ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) = 1 := by
    have hW : Wᴴ * W = 1 := by
      have hU : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
      have hV : V.1 * V.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp V.2
      dsimp only [W]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_conjTranspose, mul_assoc, ← mul_assoc V.1, hV, one_mul, hU]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      one_mul, hW, Matrix.one_kronecker_one]
  have hnorm_KW : ‖W ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := by
    let Q := W ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have hsq_norm : ‖Q.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
      have hid : inner ℂ (Q.toEuclideanLin v) (Q.toEuclideanLin v) = inner ℂ v v := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        have hvec : (Q.toEuclideanLin v).ofLp ⬝ᵥ star (Q.toEuclideanLin v).ofLp =
            ((Qᴴ * Q) *ᵥ v.ofLp) ⬝ᵥ star v.ofLp := by
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Matrix.mulVec,
            Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul']
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hvec, hKW_unit, Matrix.one_mulVec]
      have hre := congrArg RCLike.re hid
      simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] at hre
      exact hre
    rw [one_mul]
    simpa only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap'] using
      le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg v) hsq_norm.le
  calc Matrix.schattenNorm 1 Y
      = ‖((Matrix.schattenNorm 1 Y : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Matrix.schattenNorm_nonneg 1 Y)]
    _ = ‖((W ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * X).trace‖ := by rw [htr_kron, htr_WY]
    _ ≤ ‖W ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)‖ * Matrix.schattenNorm 1 X :=
        norm_trace_mul_le_l2OpNorm_mul_schattenNorm_one _ _
    _ ≤ 1 * Matrix.schattenNorm 1 X :=
        mul_le_mul_of_nonneg_right hnorm_KW (Matrix.schattenNorm_nonneg 1 X)
    _ = Matrix.schattenNorm 1 X := one_mul _

/-- Explicit diamond-norm perturbation bound for `coherentRadarSpoofingKraus γ`:
`diamondNorm (krausChannelLM (coherentRadarSpoofingKraus γ) - LinearMap.id) ≤ 2 * γ`. -/
theorem diamondNorm_coherentRadarSpoofingKraus_sub_id_le {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    diamondNorm (krausChannelLM (coherentRadarSpoofingKraus γ) - LinearMap.id) ≤ 2 * γ := by
  rw [diamondNorm_def]
  refine csSup_le ⟨0, 0, by simp [Matrix.schattenNorm_zero zero_lt_one], ?_⟩ ?_
  · rw [map_zero, Matrix.schattenNorm_zero zero_lt_one]
  · rintro r ⟨X, hX, rfl⟩
    have hact : Matrix.idTensorMap (Fin 5)
        (krausChannelLM (coherentRadarSpoofingKraus γ) - LinearMap.id) X =
        (γ : ℂ) • (Matrix.partialTraceRight X ⊗ₖ coherentPaperRadarNull - X) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [Matrix.idTensorMap_apply, LinearMap.sub_apply, Matrix.sub_apply,
        LinearMap.id_apply, krausChannelLM_apply, krausAction_coherentRadarSpoofingKraus_eq hγ,
        Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
        Matrix.partialTraceRight_apply, Complex.real_smul, smul_eq_mul,
        Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
      push_cast; ring
    have hnorm_kron : Matrix.schattenNorm 1 (Matrix.partialTraceRight X ⊗ₖ coherentPaperRadarNull)
      ≤ 1 := by
      rw [schattenNorm_one_kronecker_of_isDensityMatrix' _ isDensityMatrix_coherentPaperRadarNull]
      exact (schattenNorm_one_partialTraceRight_le X).trans hX
    have hnorm_diff :
        Matrix.schattenNorm 1 (Matrix.partialTraceRight X ⊗ₖ coherentPaperRadarNull - X) ≤ 2 := by
      have hsub := Matrix.schattenNorm_add_le le_rfl
        (Matrix.partialTraceRight X ⊗ₖ coherentPaperRadarNull) (-X)
      have hneg : Matrix.schattenNorm 1 (-X) = Matrix.schattenNorm 1 X := by
        rw [← neg_one_smul ℂ X, Matrix.schattenNorm_smul zero_lt_one]; simp
      rw [← sub_eq_add_neg] at hsub
      linarith
    rw [hact, Matrix.schattenNorm_smul zero_lt_one, Complex.norm_real, Real.norm_of_nonneg hγ.1]
    nlinarith [hγ.1]

/-- Local diamond-norm robustness `IsLocallyRobust ε (krausChannelLM (coherentRadarSpoofingKraus
γ))`
whenever `2 * γ ≤ ε`. -/
theorem isLocallyRobust_coherentRadarSpoofingKraus {γ ε : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hε : 2 * γ ≤ ε) :
    IsLocallyRobust ε (krausChannelLM (coherentRadarSpoofingKraus γ)) := by
  rw [isLocallyRobust_def]
  exact (diamondNorm_coherentRadarSpoofingKraus_sub_id_le hγ).trans hε

/-- For every positive spoofing probability `γ ∈ (0, 1]`, `coherentRadarSpoofingKraus γ` strictly
degrades
the single-pulse detection rate `P_D^1` below the untainted baseline. -/
theorem coherentPaperRadar_spoofing_detectionRate_one_lt {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) :
    let P₁ := helstromProj (radarThreshold 1) coherentPaperRadarAlt coherentPaperRadarNull
    detectionRate P₁ (krausAction (coherentRadarSpoofingKraus γ) coherentPaperRadarAlt) <
      detectionRate P₁ coherentPaperRadarAlt := by
  intro P₁
  rw [krausAction_coherentRadarSpoofingKraus_coherentPaperRadarAlt ⟨hγ.1.le, hγ.2⟩,
    detectionRate_def,
    mul_add, mul_smul_comm, mul_smul_comm, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, map_add, RCLike.smul_re, RCLike.smul_re,
    ← detectionRate_def, ← falseAlarmRate_def]
  have hlt := coherentPaperRadar_detectionRate_one_gt_falseAlarmRate_one
  nlinarith [hγ.1]

/-- Joint non-vacuity witness on `Fin 5`: for every local diamond-norm tolerance `ε > 0` and pulse
count `n : ℕ`, there exists `γ ∈ (0, 1)` such that `coherentRadarSpoofingKraus γ` is
trace-preserving, `krausChannelLM (coherentRadarSpoofingKraus γ)` satisfies `IsLocallyRobust ε`,
the $n$-copy quantum Wasserstein distance from `tensorState n coherentPaperRadarAlt` is bounded by
`n * (ε / 2)`, the $n$-pulse false-alarm rate is unchanged, and the single-pulse detection rate is
strictly degraded below the untainted baseline. -/
theorem exists_locallyRobust_coherent_spoofing_strict_degradation {ε : ℝ} (hε : 0 < ε)
    {n : ℕ} :
    let P_n := helstromProj (radarThreshold n)
      (tensorState n coherentPaperRadarAlt) (tensorState n coherentPaperRadarNull)
    let P₁ := helstromProj (radarThreshold 1) coherentPaperRadarAlt coherentPaperRadarNull
    ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      let E := krausChannelLM (coherentRadarSpoofingKraus γ)
      isTracePreservingKraus (coherentRadarSpoofingKraus γ) ∧
        IsLocallyRobust ε E ∧
        quantumWassersteinOne (tensorState n (E coherentPaperRadarAlt))
          (tensorState n coherentPaperRadarAlt) ≤ (n : ℝ) * (ε / 2) ∧
        falseAlarmRate P_n (tensorState n (E coherentPaperRadarNull)) =
          falseAlarmRate P_n (tensorState n coherentPaperRadarNull) ∧
        detectionRate P₁ (E coherentPaperRadarAlt) < detectionRate P₁ coherentPaperRadarAlt := by
  intro P_n P₁
  let γ : ℝ := min (1 / 2) (ε / 2)
  have hγ_pos : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγ_lt : γ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hγ_Icc : γ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ_pos.le, hγ_lt.le⟩
  have hrob : IsLocallyRobust ε (krausChannelLM (coherentRadarSpoofingKraus γ)) :=
    isLocallyRobust_coherentRadarSpoofingKraus hγ_Icc (by linarith [min_le_right (1 / 2 : ℝ) (ε /
    2)])
  have hK := isTracePreservingKraus_coherentRadarSpoofingKraus hγ_Icc
  refine ⟨γ, ⟨hγ_pos, hγ_lt⟩, hK, hrob, ?_, ?_, ?_⟩
  · have hE_dens : (krausChannelLM (coherentRadarSpoofingKraus γ)
    coherentPaperRadarAlt).IsDensityMatrix := by
      rw [krausChannelLM_apply]
      exact IsDensityMatrix.krausAction hK isDensityMatrix_coherentPaperRadarAlt
    have hW := quantumWassersteinOne_piKronecker_le_of_isLocallyRobust
      (E := fun _ : Fin n ↦ krausChannelLM (coherentRadarSpoofingKraus γ))
      (fun _ ↦ hrob) isDensityMatrix_coherentPaperRadarAlt (fun _ ↦ hE_dens)
    rwa [← tensorState_def] at hW
  · rw [krausChannelLM_apply, krausAction_coherentRadarSpoofingKraus_coherentPaperRadarNull hγ_Icc]
  · rw [krausChannelLM_apply]
    exact coherentPaperRadar_spoofing_detectionRate_one_lt ⟨hγ_pos, hγ_lt.le⟩

end SpoofingChannel

end Papers.arxiv_2212_02314
