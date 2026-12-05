module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiao Wu, Seungnyun Kim, Byonghyo Shim,
   "Energy-Efficient Power Control and Beamforming for Reconfigurable Intelligent Surface-Aided
   Uplink IoT Networks", arXiv:2203.09090 (v1), https://arxiv.org/abs/2203.09090. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09090.GradientAndSmoothness

import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Source Discrepancy Counterexamples and Non-Degenerate RIS Network Witnesses

Formalizes concrete non-vacuity witnesses on non-degenerate RIS networks together with
refutations for all three source discrepancies documented in `README.md#formalization-notes` for
Wu–Kim–Shim
(`arXiv:2203.09090v1`):

1. **Joint non-vacuity witnesses**:
   - `nonvacuous_ris_network_witness`: concrete `K = 2, M = 2, N = 2` RIS network with strictly
     positive parameters and nonzero/non-diagonal channels jointly satisfying `IsP1Feasible`,
     `IsP2Feasible`, `IsP4Feasible`, and membership in `ComplexCircleManifold 2 ×ˢ
     ComplexObliqueManifold 2 2`.
   - `nonvacuous_sdp_completion_witness`: concrete rank-1 `2 × 2` channel matrix and partial
     sampling mask satisfying `isSDPOptimum_iff_isNuclearCompletionMinimizer` and
     `matrixNuclearNorm_eq_sInf_half_re_trace_sdp`.
   - `nonvacuous_rcg_trajectory_witness`: concrete non-degenerate `K = 1, M = 2, N = 1` RIS
     network admitting a strictly non-repeating `IsRCGTrajectory` with `c₁ = 1 / 10000`,
     `c₂ = 1 / 10`, and `∀ i, riemannianGradL ... (xSeq i) ≠ 0`.
2. **Erratum 1 — Lemma 4 Eq. (27b) (`bare_jrnl.tex:520`)**:
   - `lemma4_eq27b_counterexample_at_zero` (all `M ≥ 1, K ≥ 2`) and
     `lemma4_eq27b_counterexample_rank1` (`M = 2, K = 1, V ≠ 0`) prove that the scalar-normalized
     expression `paperObliqueRetractExpr` fails to land in `ComplexObliqueManifold`, whereas
     columnwise `obliqueRetract` stays in `ComplexObliqueManifold` and solves Eq. (16).
3. **Erratum 2 — Lemma 5 Eqs. (33), (41) & Appendix A Eqs. (60)–(62), L975**:
   - `lemma5_eq33_missing_factor_two` and `lemma5_eq41_missing_factor_two` exhibit concrete
     non-degenerate instances where the directional derivative equals `2` times the real inner
     product with `paperWirtingerGradTheta` / `paperWirtingerGradW` (and is nonzero).
   - `appendixA_eq62_projection_defect` shows `paperEq62Expr` and `circleProj θ` both fail to
     land in `circleTangentSet (circleRetract θ dVec)` in general.
   - `appendixA_L975_Ktheta_counterexample` gives a `K = 2, M = 1, N = 1` instance where
     `appendixAQuadraticB = 0` identically on `ComplexObliqueManifold 1 2` (so `8 sup ‖B‖ = 0`)
     while `0 < prodNorm (riemannianGradL ... (prodRetract θ W (dVec, 0)) - riemannianGradL ... 0)`.
4. **Erratum 3 — Remark 1 (`bare_jrnl.tex:709-711`)**:
   - `remark1_not_local_minimizer_counterexample` constructs an explicit `IsRCGTrajectory` with
     `c₁ = 1 / 10000`, `c₂ = 1 / 10` converging to a stationary point `x_star` with
     `prodNorm (riemannianGradL ... (xSeq i)) → 0` that is a strict saddle (not a local
     minimizer) on `ComplexCircleManifold 1 ×ˢ ComplexObliqueManifold 2 1`.

## Source correspondence

- `bare_jrnl.tex`: Section II (Eqs. (7)–(8), (11)–(12)), Section III-A–B (Def. 2 Eq. (16),
  Lemma 4 Eq. (27b), Lemma 5 Eqs. (33), (41)), Section IV-A (Remark 1 `L709–711`),
  Appendix A (`L943–945`, `L975`).
-/

public section

namespace Papers.arxiv_2203_09090

open Complex Finset Matrix Filter Topology
open scoped ComplexConjugate

noncomputable section

/-! ### 1. Non-Degenerate RIS Network and SDP Completion Witnesses -/

section NetworkAndSDPWitnesses

open scoped ComplexOrder Matrix.Norms.L2Operator

private lemma swapMatrix_l2_opNorm_le_one :
    ‖(Matrix.of ![![(0 : ℂ), 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  change ‖U.toEuclideanLin x‖ ≤ ‖x‖
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  have h0 : U.toEuclideanLin x 0 = x 1 := by
    simp [U, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  have h1 : U.toEuclideanLin x 1 = x 0 := by
    simp [U, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  rw [h0, h1, add_comm]

private lemma two_le_matrixNuclearNorm_of_mask
    {Ω : Set (Fin 2 × Fin 2)} [DecidablePred (· ∈ Ω)]
    (h01 : (0, 1) ∈ Ω) (h10 : (1, 0) ∈ Ω)
    {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : samplingMaskProj Ω A =
      samplingMaskProj Ω (Matrix.of ![![(1 : ℂ), 1], ![1, 1]])) :
    2 ≤ Matrix.matrixNuclearNorm A := by
  let G_m : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![1, 1]]
  let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
  have hA_mask : Matrix.AgreesOnMask Ω A G_m :=
    (samplingMaskProj_eq_iff_agreesOnMask Ω A G_m).mp hA
  have h01_eq : A 0 1 = 1 := by simpa [G_m] using hA_mask 0 1 h01
  have h10_eq : A 1 0 = 1 := by simpa [G_m] using hA_mask 1 0 h10
  have htr : (Uᴴ * A).trace = 2 := by
    simp [U, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, h01_eq, h10_eq]
    norm_num
  have hdual := Matrix.norm_trace_conjTranspose_mul_le_l2_opNorm_mul_matrixNuclearNorm U A
  rw [htr, show ‖(2 : ℂ)‖ = 2 by norm_num] at hdual
  have hmul : ‖U‖ * Matrix.matrixNuclearNorm A ≤ 1 * Matrix.matrixNuclearNorm A :=
    mul_le_mul_of_nonneg_right swapMatrix_l2_opNorm_le_one (Matrix.matrixNuclearNorm_nonneg A)
  linarith

/-- Non-vacuity witness on a non-degenerate `K = 2, M = 2, N = 2` RIS network:
all scalar parameters `σSq, rMin, pMax, p, lmbd` are strictly positive, every entry of `G`, `d`,
and `u` is nonzero, `(θ, W) ∈ M_θ × M_W`, and `P₁`, `P₂`, and `P₄` hold jointly. -/
theorem nonvacuous_ris_network_witness :
    ∃ (d : Fin 2 → Fin 2 → ℂ) (G : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → Fin 2 → ℂ)
      (σSq rMin pMax p lmbd : Fin 2 → ℝ) (θ : Fin 2 → ℂ) (W : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ k : Fin 2, 0 < σSq k ∧ 0 < rMin k ∧ 0 < pMax k ∧ 0 < p k ∧ 0 < lmbd k) ∧
      (∀ m n : Fin 2, G m n ≠ 0) ∧
      (∀ k m : Fin 2, d k m ≠ 0) ∧
      (∀ k n : Fin 2, u k n ≠ 0) ∧
      IsP1Feasible d G u σSq rMin pMax θ (beamCols W) p ∧
      IsP2Feasible d G u σSq rMin p θ (beamCols W) ∧
      IsP4Feasible d G u σSq rMin pMax θ (beamCols W) p ∧
      (θ, W) ∈ ComplexCircleManifold 2 ×ˢ ComplexObliqueManifold 2 2 := by
  let d : Fin 2 → Fin 2 → ℂ := ![![1, 4], ![-4, 1]]
  let G : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![1, -1]]
  let u : Fin 2 → Fin 2 → ℂ := ![![1, -Complex.I], ![1, Complex.I]]
  let σSq : Fin 2 → ℝ := ![1, 1]
  let rMin : Fin 2 → ℝ := ![1, 1]
  let pMax : Fin 2 → ℝ := ![2, 2]
  let p : Fin 2 → ℝ := ![1, 1]
  let lmbd : Fin 2 → ℝ := ![1, 1]
  let θ : Fin 2 → ℂ := ![1, Complex.I]
  let W : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![((3 / 5 : ℝ) : ℂ), ((-4 / 5 : ℝ) : ℂ)],
      ![((4 / 5 : ℝ) : ℂ), ((3 / 5 : ℝ) : ℂ)]]
  have hθ : θ ∈ ComplexCircleManifold 2 := by
    rw [mem_complexCircleManifold_iff]
    intro n; fin_cases n <;> simp [θ]
  have hW : W ∈ ComplexObliqueManifold 2 2 := by
    rw [mem_complexObliqueManifold_iff]
    intro k; fin_cases k <;>
      · simp [W, Fin.sum_univ_two]; norm_num
  have hW_beam : IsUnitNormBeamformer (beamCols W) := by
    rw [isUnitNormBeamformer_iff]
    intro k
    have hsq : ‖WithLp.toLp 2 (beamCols W k)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hk := (mem_complexObliqueManifold_iff W).mp hW k
      simpa [beamCols_apply, Complex.normSq_eq_norm_sq] using hk
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (WithLp.toLp 2
      (beamCols W k))])
  have hp_val : IsValidPower pMax p := by
    rw [isValidPower_iff]
    intro k; fin_cases k <;> norm_num [p, pMax]
  have hgain00 : channelGain (d 0) G (u 0) θ (beamCols W 0) = 25 := by
    rw [channelGain_def]
    simp [d, G, u, θ, W, beamCols_apply, effectiveChannel_apply, Fin.sum_univ_two,
      Complex.conj_ofNat, Complex.normSq_apply]
    norm_num
  have hgain10 : channelGain (d 1) G (u 1) θ (beamCols W 0) = 0 := by
    rw [channelGain_def]
    simp [d, G, u, θ, W, beamCols_apply, effectiveChannel_apply, Fin.sum_univ_two,
      Complex.conj_ofNat]
    norm_num
  have hgain01 : channelGain (d 0) G (u 0) θ (beamCols W 1) = 0 := by
    rw [channelGain_def]
    simp [d, G, u, θ, W, beamCols_apply, effectiveChannel_apply, Fin.sum_univ_two,
      Complex.conj_ofNat]
    norm_num
  have hgain11 : channelGain (d 1) G (u 1) θ (beamCols W 1) = 25 := by
    rw [channelGain_def]
    simp [d, G, u, θ, W, beamCols_apply, effectiveChannel_apply, Fin.sum_univ_two,
      Complex.conj_ofNat, Complex.normSq_apply]
    norm_num
  have hP2 : IsP2Feasible d G u σSq rMin p θ (beamCols W) := by
    rw [isP2Feasible_def]
    refine ⟨fun k ↦ ?_, hθ, hW_beam⟩
    fin_cases k
    · simp [Fin.univ_succ, σSq, p, rMin, hgain00, hgain10]; norm_num
    · simp [Fin.univ_succ, σSq, p, rMin, hgain01, hgain11]; norm_num
  have hP1 : IsP1Feasible d G u σSq rMin pMax θ (beamCols W) p := by
    refine (isP1Feasible_iff d G u σSq rMin pMax θ (beamCols W) p ?_ ?_).mpr ⟨hP2, hp_val⟩
    · intro k; fin_cases k <;> norm_num [rMin]
    · intro k; fin_cases k <;> norm_num [σSq]
  have hP4 : IsP4Feasible d G u σSq rMin pMax θ (beamCols W) p :=
    ⟨((isP2Feasible_def ..).mp hP2).1, hp_val⟩
  exact ⟨d, G, u, σSq, rMin, pMax, p, lmbd, θ, W,
    fun k ↦ by fin_cases k <;> norm_num [σSq, rMin, pMax, p, lmbd],
    fun m n ↦ by fin_cases m <;> fin_cases n <;> simp [G],
    fun k m ↦ by fin_cases k <;> fin_cases m <;> simp [d],
    fun k n ↦ by fin_cases k <;> fin_cases n <;> simp [u, Complex.I_ne_zero],
    hP1, hP2, hP4, ⟨hθ, hW⟩⟩

/-- Non-vacuity witness for the complex nuclear-norm matrix completion SDP equivalence:
for the rank-1 matrix `G_m = !![1, 1; 1, 1]` and partial mask `Ω = {p | p ≠ (1, 1)}`,
`(G_m, G_m, G_m)` jointly satisfies `isSDPOptimum_iff_isNuclearCompletionMinimizer` and
`matrixNuclearNorm_eq_sInf_half_re_trace_sdp`. -/
theorem nonvacuous_sdp_completion_witness :
    ∃ (Ω : Set (Fin 2 × Fin 2)) (_ : DecidablePred (· ∈ Ω))
      (G_m Z₁ Z₂ : Matrix (Fin 2) (Fin 2) ℂ),
      Ω.Nonempty ∧ Ω ≠ Set.univ ∧ G_m.rank = 1 ∧
      (∀ x y, (x, y) ∈ Ω →
        ((samplingMatrix x y)ᴴ * Matrix.fromBlocks Z₁ G_m G_mᴴ Z₂).trace = G_m x y) ∧
      (Matrix.fromBlocks Z₁ G_m G_mᴴ Z₂).PosSemidef ∧
      ((∀ Z₁' X' Z₂',
          (∀ x y, (x, y) ∈ Ω →
            ((samplingMatrix x y)ᴴ * Matrix.fromBlocks Z₁' X' X'ᴴ Z₂').trace = G_m x y) →
          (Matrix.fromBlocks Z₁' X' X'ᴴ Z₂').PosSemidef →
          (Z₁.trace + Z₂.trace).re ≤ (Z₁'.trace + Z₂'.trace).re) ∧
        (samplingMaskProj Ω G_m = samplingMaskProj Ω G_m ∧
          (∀ A : Matrix (Fin 2) (Fin 2) ℂ,
            samplingMaskProj Ω A = samplingMaskProj Ω G_m →
            Matrix.matrixNuclearNorm G_m ≤ Matrix.matrixNuclearNorm A) ∧
          (Z₁.trace + Z₂.trace).re / 2 = Matrix.matrixNuclearNorm G_m)) ∧
      Matrix.matrixNuclearNorm G_m =
        sInf {t : ℝ | ∃ (Z₁' Z₂' : Matrix (Fin 2) (Fin 2) ℂ),
          (Matrix.fromBlocks Z₁' G_m G_mᴴ Z₂').PosSemidef ∧
            t = (Z₁'.trace + Z₂'.trace).re / 2} := by
  let Ω : Set (Fin 2 × Fin 2) := {p | p ≠ (1, 1)}
  let inst : DecidablePred (· ∈ Ω) := inferInstance
  let G_m : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![1, 1]]
  have hΩ_ne : Ω.Nonempty := ⟨(0, 0), by decide⟩
  have hΩ_strict : Ω ≠ Set.univ := fun h ↦ by
    have : ((1 : Fin 2), (1 : Fin 2)) ∈ Ω := h ▸ Set.mem_univ _
    exact this rfl
  have hGm_rank : G_m.rank = 1 := by
    let B : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
    have hfac : G_m = B * Bᴴ := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [G_m, B, Matrix.mul_apply]
    have hle : G_m.rank ≤ 1 := by
      rw [hfac]
      exact (Matrix.rank_mul_le_left B Bᴴ).trans (by simpa using B.rank_le_width)
    have hge : 1 ≤ G_m.rank := by
      have hsub : (1 : Matrix (Fin 1) (Fin 1) ℂ) = G_m.submatrix (fun _ ↦ 0) (fun _ ↦ 0) := by
        ext i j; obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j; simp [G_m]
      have h1 : (1 : Matrix (Fin 1) (Fin 1) ℂ).rank = 1 := by rw [Matrix.rank_one, Fintype.card_fin]
      exact h1 ▸ hsub ▸ G_m.rank_submatrix_le (fun _ ↦ 0) (fun _ ↦ 0)
    omega
  have hobs : ∀ x y : Fin 2, (x, y) ∈ Ω →
      ((samplingMatrix x y)ᴴ * Matrix.fromBlocks G_m G_m G_mᴴ G_m).trace = G_m x y := by
    intro x y _
    exact trace_conjTranspose_samplingMatrix_mul_fromBlocks G_m G_m G_mᴴ G_m x y
  have hpsd : (Matrix.fromBlocks G_m G_m G_mᴴ G_m).PosSemidef := by
    let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
    have hmul : M * Mᴴ = Matrix.fromBlocks G_m G_m G_mᴴ G_m := by
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [M, G_m, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [← hmul]
    exact Matrix.posSemidef_self_mul_conjTranspose M
  have htr : (G_m.trace + G_m.trace).re / 2 = 2 := by
    simp [G_m, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    norm_num
  have hlow_Gm : 2 ≤ Matrix.matrixNuclearNorm G_m :=
    two_le_matrixNuclearNorm_of_mask (Ω := Ω) (by decide) (by decide) rfl
  have hup_Gm : Matrix.matrixNuclearNorm G_m ≤ 2 :=
    htr ▸ matrixNuclearNorm_le_half_re_trace_of_posSemidef_fromBlocks hpsd
  have hmin_side : samplingMaskProj Ω G_m = samplingMaskProj Ω G_m ∧
      (∀ A : Matrix (Fin 2) (Fin 2) ℂ,
        samplingMaskProj Ω A = samplingMaskProj Ω G_m →
        Matrix.matrixNuclearNorm G_m ≤ Matrix.matrixNuclearNorm A) ∧
      (G_m.trace + G_m.trace).re / 2 = Matrix.matrixNuclearNorm G_m := by
    refine ⟨rfl, fun A hA ↦ ?_, by linarith⟩
    have hA_low : 2 ≤ Matrix.matrixNuclearNorm A :=
      two_le_matrixNuclearNorm_of_mask (Ω := Ω) (by decide) (by decide) hA
    linarith
  have hsdp_side := (isSDPOptimum_iff_isNuclearCompletionMinimizer Ω G_m hobs hpsd).mpr hmin_side
  refine ⟨Ω, inst, G_m, G_m, G_m, hΩ_ne, hΩ_strict, hGm_rank, hobs, hpsd,
    ⟨hsdp_side, hmin_side⟩, matrixNuclearNorm_eq_sInf_half_re_trace_sdp G_m⟩

end NetworkAndSDPWitnesses

/-! ### 2. Erratum 1: Lemma 4 Eq. (27b) Scalar-Normalized Oblique Retraction -/

section Erratum1ObliqueRetraction

open scoped Matrix.Norms.Frobenius

/-- Erratum 1 (`bare_jrnl.tex:520`, Lemma 4 Eq. (27b)): for every `M ≥ 1` and `K ≥ 2`, there
exists `W ∈ ComplexObliqueManifold M K` with `0 ∈ obliqueTangentSet W` such that
`‖ddiag (Wᴴ * W)‖ = √K` and `paperObliqueRetractExpr W 0 ∉ ComplexObliqueManifold M K`
(every column has squared norm `1 / K ≠ 1`), whereas
`obliqueRetract W 0 ∈ ComplexObliqueManifold`. -/
theorem lemma4_eq27b_counterexample_at_zero {M K : ℕ} (hM : 1 ≤ M) (hK : 2 ≤ K) :
    ∃ W ∈ ComplexObliqueManifold M K,
      (0 : Matrix (Fin M) (Fin K) ℂ) ∈ obliqueTangentSet W ∧
      ‖ddiag (Wᴴ * W)‖ = Real.sqrt K ∧
      (∀ k : Fin K,
        ∑ m : Fin M, Complex.normSq (paperObliqueRetractExpr W 0 m k) = (K : ℝ)⁻¹) ∧
      paperObliqueRetractExpr W 0 ∉ ComplexObliqueManifold M K ∧
      obliqueRetract W 0 ∈ ComplexObliqueManifold M K := by
  let m₀ : Fin M := ⟨0, hM⟩
  let k₀ : Fin K := ⟨0, by omega⟩
  let W : Matrix (Fin M) (Fin K) ℂ := Matrix.of fun m _ ↦ if m = m₀ then 1 else 0
  have hW : W ∈ ComplexObliqueManifold M K := by
    rw [mem_complexObliqueManifold_iff]
    intro k
    rw [Finset.sum_eq_single m₀]
    · simp [W]
    · intro m _ hm; simp [W, hm]
    · simp
  have h0 : (0 : Matrix (Fin M) (Fin K) ℂ) ∈ obliqueTangentSet W := by
    rw [mem_obliqueTangentSet_iff]; intro k; simp
  have hdiag : ddiag (Wᴴ * W) = (1 : Matrix (Fin K) (Fin K) ℂ) := by
    ext j k
    by_cases hjk : j = k
    · subst hjk
      rw [ddiag_apply_eq, Matrix.one_apply_eq, Matrix.mul_apply, Finset.sum_eq_single m₀]
      · simp [W]
      · intro m _ hm; simp [W, hm]
      · simp
    · rw [ddiag_apply_ne _ hjk, Matrix.one_apply_ne hjk]
  have hnorm_sq : ‖ddiag (Wᴴ * W)‖ ^ 2 = (K : ℝ) := by
    rw [hdiag, Matrix.frobenius_norm_sq_eq_sum_normSq]
    have hrow (j : Fin K) :
        ∑ k : Fin K, Complex.normSq ((1 : Matrix (Fin K) (Fin K) ℂ) j k) = 1 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [Matrix.one_apply_ne hk.symm]
      · simp
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hnorm : ‖ddiag (Wᴴ * W)‖ = Real.sqrt K := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
  have hcol : ∀ k : Fin K,
      ∑ m : Fin M, Complex.normSq (paperObliqueRetractExpr W 0 m k) = (K : ℝ)⁻¹ := by
    intro k
    rw [paperObliqueRetractExpr_def, add_zero, hdiag]
    have hnorm' : ‖(1 : Matrix (Fin K) (Fin K) ℂ)‖ = Real.sqrt K := by
      simpa [hdiag] using hnorm
    rw [Finset.sum_eq_single m₀]
    · simp only [Matrix.smul_apply, smul_eq_mul, hnorm', Complex.normSq_mul, Complex.normSq_inv,
        Complex.normSq_ofReal]
      have hm₀ : W m₀ k = 1 := by simp [W]
      rw [hm₀, Complex.normSq_one, mul_one, ← sq, Real.sq_sqrt (Nat.cast_nonneg K)]
    · intro m _ hm
      have hmm : W m k = 0 := by simp [W, hm]
      simp [hmm]
    · simp
  have hnot : paperObliqueRetractExpr W 0 ∉ ComplexObliqueManifold M K := by
    rw [mem_complexObliqueManifold_iff]
    intro hmem
    have hk := hmem k₀
    rw [hcol k₀] at hk
    have hK_ge : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have hK_inv : (K : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  exact ⟨W, hW, h0, hnorm, hcol, hnot, obliqueRetract_mem hW h0⟩

/-- Erratum 1 (`bare_jrnl.tex:520`, Lemma 4 Eq. (27b)): for `M = 2, K = 1`, explicit
`W = !![1; 0]` and nonzero `V = !![0; 1] ∈ obliqueTangentSet W` satisfy
`‖ddiag ((W + V)ᴴ * (W + V))‖ = 2`, giving column squared norm `1 / 2 ≠ 1` for
`paperObliqueRetractExpr W V`, whereas `obliqueRetract W V ∈ ComplexObliqueManifold 2 1` solves
Definition 2 Eq. (16). -/
theorem lemma4_eq27b_counterexample_rank1 :
    let W : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
    let V : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![0], ![1]]
    W ∈ ComplexObliqueManifold 2 1 ∧
      V ∈ obliqueTangentSet W ∧
      V ≠ 0 ∧
      ‖ddiag ((W + V)ᴴ * (W + V))‖ = 2 ∧
      (∑ m : Fin 2, Complex.normSq (paperObliqueRetractExpr W V m 0) = 1 / 2) ∧
      paperObliqueRetractExpr W V ∉ ComplexObliqueManifold 2 1 ∧
      obliqueRetract W V ∈ ComplexObliqueManifold 2 1 ∧
      (∀ Z ∈ ComplexObliqueManifold 2 1, ‖W + V - obliqueRetract W V‖ ≤ ‖W + V - Z‖) := by
  intro W V
  have hW : W ∈ ComplexObliqueManifold 2 1 := by
    rw [mem_complexObliqueManifold_iff]
    intro k; fin_cases k; simp [W, Fin.sum_univ_two]
  have hV : V ∈ obliqueTangentSet W := by
    rw [mem_obliqueTangentSet_iff]
    intro k; fin_cases k; simp [W, V, Fin.sum_univ_two]
  have hV_ne : V ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 1) 0
    simp [V] at this
  have hdiag : ddiag ((W + V)ᴴ * (W + V)) = Matrix.of ![![(2 : ℂ)]] := by
    ext i j; fin_cases i; fin_cases j
    simp [ddiag_apply_eq, Matrix.mul_apply, W, V, Fin.sum_univ_two]
    norm_num
  have hnorm_sq : ‖ddiag ((W + V)ᴴ * (W + V))‖ ^ 2 = 4 := by
    rw [hdiag, Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp; norm_num
  have hnorm : ‖ddiag ((W + V)ᴴ * (W + V))‖ = 2 := by
    nlinarith [norm_nonneg (ddiag ((W + V)ᴴ * (W + V)))]
  have hcol : ∑ m : Fin 2, Complex.normSq (paperObliqueRetractExpr W V m 0) = 1 / 2 := by
    rw [paperObliqueRetractExpr_def, hnorm, Fin.sum_univ_two]
    simp [W, V]; norm_num
  have hnot : paperObliqueRetractExpr W V ∉ ComplexObliqueManifold 2 1 := by
    rw [mem_complexObliqueManifold_iff]
    intro hmem
    have h0 := hmem 0
    rw [hcol] at h0
    norm_num at h0
  exact ⟨hW, hV, hV_ne, hnorm, hcol, hnot, obliqueRetract_mem hW hV,
    fun Z hZ ↦ obliqueRetract_minimizes_dist hW hV hZ⟩

end Erratum1ObliqueRetraction

/-! ### 3. Erratum 2: Lemma 5 Missing Factor of 2 & Appendix A Defects -/

section Erratum2GradientsAndAppendixA

open scoped Matrix.Norms.Frobenius

/-- Source-literal Appendix A Eq. (62) projection expression (`bare_jrnl.tex:945`):
`g - Re(θ ⊙ g) ⊙ θ`, which projects at `θ` instead of `circleRetract θ dVec` and omits the
complex conjugate on `θ`. -/
def paperEq62Expr {N : ℕ} (θ g : Fin N → ℂ) : Fin N → ℂ :=
  fun n ↦ g n - (((θ n * g n).re : ℝ) : ℂ) * θ n

/-- Definition of `paperEq62Expr`. -/
theorem paperEq62Expr_def {N : ℕ} (θ g : Fin N → ℂ) :
    paperEq62Expr θ g = fun n ↦ g n - (((θ n * g n).re : ℝ) : ℂ) * θ n := by
  ext n; rw [paperEq62Expr]

/-- Evaluation of `paperEq62Expr`. -/
@[simp]
theorem paperEq62Expr_apply {N : ℕ} (θ g : Fin N → ℂ) (n : Fin N) :
    paperEq62Expr θ g n = g n - (((θ n * g n).re : ℝ) : ℂ) * θ n := by
  rw [paperEq62Expr]

/-- Erratum 2 (`bare_jrnl.tex:555`, Lemma 5 Eq. (33)): concrete non-degenerate RIS instance
and `v ∈ circleTangentSet θ` where the true directional derivative of `risLagrangianProd` along
`t ↦ prodRetract θ W (t • (v, 0))` at `t = 0` equals `2 * phaseInner
(paperWirtingerGradTheta ...) v` and `phaseInner (paperWirtingerGradTheta ...) v ≠ 0`. -/
theorem lemma5_eq33_missing_factor_two :
    ∃ (d : Fin 1 → Fin 2 → ℂ) (G : Matrix (Fin 2) (Fin 1) ℂ) (u : Fin 1 → Fin 1 → ℂ)
      (σSq rMin p lmbd : Fin 1 → ℝ) (θ : Fin 1 → ℂ) (W : Matrix (Fin 2) (Fin 1) ℂ)
      (v : Fin 1 → ℂ),
      (∀ k : Fin 1, 0 < σSq k ∧ 0 < rMin k ∧ 0 < p k ∧ 0 < lmbd k) ∧
      (∀ k m, d k m ≠ 0) ∧ (∀ m n, G m n ≠ 0) ∧ (∀ k n, u k n ≠ 0) ∧
      (θ, W) ∈ ComplexCircleManifold 1 ×ˢ ComplexObliqueManifold 2 1 ∧
      v ∈ circleTangentSet θ ∧
      deriv (fun t : ℝ ↦ risLagrangianProd d G u σSq rMin p lmbd
        (prodRetract θ W (t • (v, (0 : Matrix (Fin 2) (Fin 1) ℂ))))) 0 =
        2 * phaseInner (paperWirtingerGradTheta d G u rMin p lmbd θ W) v ∧
      phaseInner (paperWirtingerGradTheta d G u rMin p lmbd θ W) v ≠ 0 ∧
      deriv (fun t : ℝ ↦ risLagrangianProd d G u σSq rMin p lmbd
        (prodRetract θ W (t • (v, (0 : Matrix (Fin 2) (Fin 1) ℂ))))) 0 ≠
        phaseInner (paperWirtingerGradTheta d G u rMin p lmbd θ W) v := by
  let d : Fin 1 → Fin 2 → ℂ := ![![1, 1]]
  let G : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![1]]
  let u : Fin 1 → Fin 1 → ℂ := ![![1]]
  let r : Fin 1 → ℝ := ![1]
  let θ : Fin 1 → ℂ := ![Complex.I]
  let W : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
  let v : Fin 1 → ℂ := ![1]
  have hθ : θ ∈ ComplexCircleManifold 1 := by
    rw [mem_complexCircleManifold_iff]; intro n; fin_cases n; simp [θ]
  have hW : W ∈ ComplexObliqueManifold 2 1 := by
    rw [mem_complexObliqueManifold_iff]; intro k; fin_cases k; simp [W, Fin.sum_univ_two]
  have hv : v ∈ circleTangentSet θ := by
    rw [circleTangentSet_iff]; intro n; fin_cases n; simp [θ, v]
  have hD : (v, (0 : Matrix (Fin 2) (Fin 1) ℂ)) ∈ prodTangentSet θ W := by
    rw [mem_prodTangentSet_iff]
    exact ⟨hv, (mem_obliqueTangentSet_iff W 0).mpr fun k ↦ by simp⟩
  have hderiv : deriv (fun t : ℝ ↦ risLagrangianProd d G u r r r r
      (prodRetract θ W (t • (v, (0 : Matrix (Fin 2) (Fin 1) ℂ))))) 0 =
      2 * phaseInner (paperWirtingerGradTheta d G u r r r θ W) v := by
    have hd0 := hasDerivAt_risLagrangianProd_prodRetract_zero d G u r r r r
      (x := (θ, W)) (D := (v, (0 : Matrix (Fin 2) (Fin 1) ℂ))) ⟨hθ, hW⟩ hD
    rw [hd0.deriv, prodInner_riemannianGradL_eq d G u r r r
      (x := (θ, W)) (D := (v, (0 : Matrix (Fin 2) (Fin 1) ℂ))) ⟨hθ, hW⟩ hD]
    rw [prodInner_def, lagrangianGrad_fst, lagrangianGrad_snd,
      lagrangianGradTheta_eq_two_smul_paper]
    have hzero : beamInner (lagrangianGradW d G u r r r θ W)
        (0 : Matrix (Fin 2) (Fin 1) ℂ) = 0 := by
      rw [beamInner_def]; simp
    have hsmul : phaseInner ((2 : ℝ) • paperWirtingerGradTheta d G u r r r θ W) v =
        2 * phaseInner (paperWirtingerGradTheta d G u r r r θ W) v := by
      have h := prodInner_smul_left (2 : ℝ)
        (paperWirtingerGradTheta d G u r r r θ W, (0 : Matrix (Fin 2) (Fin 1) ℂ)) (v, 0)
      simpa [prodInner_def, beamInner_def] using h
    rw [hzero, add_zero, hsmul]
  have hne : phaseInner (paperWirtingerGradTheta d G u r r r θ W) v ≠ 0 := by
    rw [phaseInner_def, paperWirtingerGradTheta_def]
    simp [d, G, u, r, θ, W, v, beamCols_apply, effectiveChannel_apply, Fin.sum_univ_two,
      Complex.conj_ofNat, Matrix.mul_apply, Matrix.diagonal_apply_eq, Matrix.conjTranspose_apply,
      Matrix.mulVec, dotProduct]
    norm_num
  refine ⟨d, G, u, r, r, r, r, θ, W, v,
    fun k ↦ by fin_cases k; norm_num [r],
    fun k m ↦ by fin_cases k; fin_cases m <;> simp [d],
    fun m n ↦ by fin_cases m <;> fin_cases n <;> simp [G],
    fun k n ↦ by fin_cases k; fin_cases n; simp [u],
    ⟨hθ, hW⟩, hv, hderiv, hne, ?_⟩
  rw [hderiv]; intro heq; exact hne (by linarith)

/-- Erratum 2 (`bare_jrnl.tex:568`, Lemma 5 Eq. (41)): concrete non-degenerate RIS instance
and `V ∈ obliqueTangentSet W` where the true directional derivative of `risLagrangianProd` along
`t ↦ prodRetract θ W (t • (0, V))` at `t = 0` equals `2 * beamInner (paperWirtingerGradW ...) V`
and `beamInner (paperWirtingerGradW ...) V ≠ 0`. -/
theorem lemma5_eq41_missing_factor_two :
    ∃ (d : Fin 1 → Fin 2 → ℂ) (G : Matrix (Fin 2) (Fin 1) ℂ) (u : Fin 1 → Fin 1 → ℂ)
      (σSq rMin p lmbd : Fin 1 → ℝ) (θ : Fin 1 → ℂ) (W : Matrix (Fin 2) (Fin 1) ℂ)
      (V : Matrix (Fin 2) (Fin 1) ℂ),
      (∀ k : Fin 1, 0 < σSq k ∧ 0 < rMin k ∧ 0 < p k ∧ 0 < lmbd k) ∧
      (∀ k m, d k m ≠ 0) ∧ (∀ m n, G m n ≠ 0) ∧ (∀ k n, u k n ≠ 0) ∧
      (θ, W) ∈ ComplexCircleManifold 1 ×ˢ ComplexObliqueManifold 2 1 ∧
      V ∈ obliqueTangentSet W ∧
      deriv (fun t : ℝ ↦ risLagrangianProd d G u σSq rMin p lmbd
        (prodRetract θ W (t • ((0 : Fin 1 → ℂ), V)))) 0 =
        2 * beamInner (paperWirtingerGradW d G u rMin p lmbd θ W) V ∧
      beamInner (paperWirtingerGradW d G u rMin p lmbd θ W) V ≠ 0 ∧
      deriv (fun t : ℝ ↦ risLagrangianProd d G u σSq rMin p lmbd
        (prodRetract θ W (t • ((0 : Fin 1 → ℂ), V)))) 0 ≠
        beamInner (paperWirtingerGradW d G u rMin p lmbd θ W) V := by
  let d : Fin 1 → Fin 2 → ℂ := ![![1, 1]]
  let G : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![1]]
  let u : Fin 1 → Fin 1 → ℂ := ![![1]]
  let r : Fin 1 → ℝ := ![1]
  let θ : Fin 1 → ℂ := ![Complex.I]
  let W : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
  let V : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![0], ![1]]
  have hθ : θ ∈ ComplexCircleManifold 1 := by
    rw [mem_complexCircleManifold_iff]; intro n; fin_cases n; simp [θ]
  have hW : W ∈ ComplexObliqueManifold 2 1 := by
    rw [mem_complexObliqueManifold_iff]; intro k; fin_cases k; simp [W, Fin.sum_univ_two]
  have hV : V ∈ obliqueTangentSet W := by
    rw [mem_obliqueTangentSet_iff]; intro k; fin_cases k; simp [W, V, Fin.sum_univ_two]
  have hD : ((0 : Fin 1 → ℂ), V) ∈ prodTangentSet θ W := by
    rw [mem_prodTangentSet_iff]
    exact ⟨(circleTangentSet_iff θ 0).mpr fun n ↦ by simp, hV⟩
  have hderiv : deriv (fun t : ℝ ↦ risLagrangianProd d G u r r r r
      (prodRetract θ W (t • ((0 : Fin 1 → ℂ), V)))) 0 =
      2 * beamInner (paperWirtingerGradW d G u r r r θ W) V := by
    have hd0 := hasDerivAt_risLagrangianProd_prodRetract_zero d G u r r r r
      (x := (θ, W)) (D := ((0 : Fin 1 → ℂ), V)) ⟨hθ, hW⟩ hD
    rw [hd0.deriv, prodInner_riemannianGradL_eq d G u r r r
      (x := (θ, W)) (D := ((0 : Fin 1 → ℂ), V)) ⟨hθ, hW⟩ hD]
    rw [prodInner_def, lagrangianGrad_fst, lagrangianGrad_snd, lagrangianGradW_eq_two_smul_paper]
    have hzero : phaseInner (lagrangianGradTheta d G u r r r θ W) (0 : Fin 1 → ℂ) = 0 := by
      rw [phaseInner_def]; simp
    have hsmul : beamInner ((2 : ℝ) • paperWirtingerGradW d G u r r r θ W) V =
        2 * beamInner (paperWirtingerGradW d G u r r r θ W) V := by
      have h := prodInner_smul_left (2 : ℝ)
        ((0 : Fin 1 → ℂ), paperWirtingerGradW d G u r r r θ W) (0, V)
      simpa [prodInner_def, phaseInner_def] using h
    rw [hzero, zero_add, hsmul]
  have hne : beamInner (paperWirtingerGradW d G u r r r θ W) V ≠ 0 := by
    rw [beamInner_eq_sum, paperWirtingerGradW_def]
    simp [d, G, u, r, θ, W, V, beamCols_apply, beamMatrix_apply,
      effectiveChannel_apply, Fin.sum_univ_two, Complex.conj_ofNat]
    norm_num
  refine ⟨d, G, u, r, r, r, r, θ, W, V,
    fun k ↦ by fin_cases k; norm_num [r],
    fun k m ↦ by fin_cases k; fin_cases m <;> simp [d],
    fun m n ↦ by fin_cases m <;> fin_cases n <;> simp [G],
    fun k n ↦ by fin_cases k; fin_cases n; simp [u],
    ⟨hθ, hW⟩, hV, hderiv, hne, ?_⟩
  rw [hderiv]; intro heq; exact hne (by linarith)

/-- Erratum 2 (`bare_jrnl.tex:943-945`, Appendix A Eqs. (60)–(62)): for
`g = B *ᵥ circleRetract θ dVec + b`, neither the source-literal Eq. (62) formula `paperEq62Expr θ g`
nor `circleProj θ g` (projecting at `θ` instead of `circleRetract θ dVec`) lies in
`circleTangentSet (circleRetract θ dVec)` in general. -/
theorem appendixA_eq62_projection_defect :
    ∃ (d : Fin 1 → Fin 1 → ℂ) (G : Matrix (Fin 1) (Fin 1) ℂ) (u : Fin 1 → Fin 1 → ℂ)
      (rMin p lmbd : Fin 1 → ℝ) (θ : Fin 1 → ℂ) (W : Matrix (Fin 1) (Fin 1) ℂ)
      (dVec : Fin 1 → ℂ),
      (∀ k : Fin 1, 0 < rMin k ∧ 0 < p k ∧ 0 < lmbd k) ∧
      (∀ k m, d k m ≠ 0) ∧ (∀ m n, G m n ≠ 0) ∧ (∀ k n, u k n ≠ 0) ∧
      (θ, W) ∈ ComplexCircleManifold 1 ×ˢ ComplexObliqueManifold 1 1 ∧
      dVec ∈ circleTangentSet θ ∧
      let g := appendixAQuadraticB G u rMin p lmbd W *ᵥ circleRetract θ dVec +
        appendixAQuadraticb d G u rMin p lmbd W
      paperEq62Expr θ g ∉ circleTangentSet (circleRetract θ dVec) ∧
        paperEq62Expr θ g ∉ circleTangentSet θ ∧
        circleProj θ g ∉ circleTangentSet (circleRetract θ dVec) ∧
        riemannianGradTheta d G u rMin p lmbd (circleRetract θ dVec) W ∈
          circleTangentSet (circleRetract θ dVec) := by
  let d : Fin 1 → Fin 1 → ℂ := ![![1]]
  let G : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![1]]
  let u : Fin 1 → Fin 1 → ℂ := ![![1]]
  let r : Fin 1 → ℝ := ![1]
  let θ : Fin 1 → ℂ := ![Complex.I]
  let W : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![1]]
  let dVec : Fin 1 → ℂ := ![1]
  have hθ : θ ∈ ComplexCircleManifold 1 := by
    rw [mem_complexCircleManifold_iff]; intro n; fin_cases n; simp [θ]
  have hW : W ∈ ComplexObliqueManifold 1 1 := by
    rw [mem_complexObliqueManifold_iff]; intro k; fin_cases k; simp [W]
  have hd : dVec ∈ circleTangentSet θ := by
    rw [circleTangentSet_iff]; intro n; fin_cases n; simp [θ, dVec]
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2_inv : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 := mul_inv_cancel₀ hs2_pos.ne'
  have hret_val : circleRetract θ dVec 0 = (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
    rw [circleRetract_apply]
    have hnorm : ‖Complex.I + 1‖ = Real.sqrt 2 := by
      have hsq : ‖Complex.I + 1‖ ^ 2 = 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; norm_num
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    simp only [θ, dVec, Matrix.cons_val_zero, add_comm 1 Complex.I, hnorm]
  have hr : (2 : ℝ) ^ r 0 - 1 = 1 := by norm_num [r]
  have hg_val : (appendixAQuadraticB G u r r r W *ᵥ circleRetract θ dVec +
      appendixAQuadraticb d G u r r r W) 0 = -((1 + Complex.I) / (Real.sqrt 2 : ℂ)) - 1 := by
    rw [appendixAQuadraticB_def, appendixAQuadraticb_def, Fin.sum_univ_one, Fin.sum_univ_one,
      Finset.univ_unique, Fin.default_eq_zero, Finset.erase_singleton, Finset.sum_empty, hr]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Finset.sum_singleton,
      Finset.sum_empty, Matrix.smul_apply, Pi.smul_apply, beamCols_apply,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_apply_eq, Matrix.conjTranspose_apply,
      Matrix.vecMulVec_apply, Matrix.of_apply, Matrix.cons_val_zero, Pi.star_apply,
      Complex.star_def, map_one, d, G, u, r, W, hret_val, div_one, add_zero, smul_eq_mul,
      mul_one, one_mul]
    push_cast; ring
  have hre_z : (appendixAQuadraticB G u r r r W *ᵥ circleRetract θ dVec +
      appendixAQuadraticb d G u r r r W) 0 =
      (((-1 - 1 / Real.sqrt 2 : ℝ) : ℂ)) + (((-(1 / Real.sqrt 2) : ℝ) : ℂ) * Complex.I) := by
    rw [hg_val]
    apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im] <;>
      field_simp [hs2_pos.ne'] <;> linarith [hs2_sq]
  have hre_ret : (starRingEnd ℂ (circleRetract θ dVec 0)) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) + (((-(1 / Real.sqrt 2) : ℝ) : ℂ) * Complex.I) := by
    rw [hret_val]
    apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im] <;>
      field_simp [hs2_pos.ne'] <;> linarith [hs2_sq]
  have hre_Iz : (θ 0 * (appendixAQuadraticB G u r r r W *ᵥ circleRetract θ dVec +
      appendixAQuadraticb d G u r r r W) 0).re = 1 / Real.sqrt 2 := by
    rw [hre_z, show θ 0 = Complex.I from rfl]
    simp; field_simp [hs2_pos.ne']; linarith [hs2_sq]
  have hnot_ret : paperEq62Expr θ (appendixAQuadraticB G u r r r W *ᵥ circleRetract θ dVec +
      appendixAQuadraticb d G u r r r W) ∉ circleTangentSet (circleRetract θ dVec) := by
    rw [circleTangentSet_iff]
    intro hmem
    have h0 := hmem 0
    rw [paperEq62Expr_apply, hre_Iz, hre_z, hre_ret, show θ 0 = Complex.I from rfl] at h0
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im, mul_zero,
      sub_zero, add_zero, mul_one] at h0
    have hpos : 0 < 1 / Real.sqrt 2 := by positivity
    nlinarith [hpos]
  have hnot_theta : paperEq62Expr θ (appendixAQuadraticB G u r r r W *ᵥ circleRetract θ dVec +
      appendixAQuadraticb d G u r r r W) ∉ circleTangentSet θ := by
    rw [circleTangentSet_iff]
    intro hmem
    have h0 := hmem 0
    rw [paperEq62Expr_apply, hre_Iz, hre_z, show θ 0 = Complex.I from rfl] at h0
    simp only [Complex.conj_I, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.I_re,
      Complex.neg_im, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, add_zero,
      mul_one] at h0
    linarith [show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]
  have hnot_proj : circleProj θ (appendixAQuadraticB G u r r r W *ᵥ circleRetract θ dVec +
      appendixAQuadraticb d G u r r r W) ∉ circleTangentSet (circleRetract θ dVec) := by
    rw [circleTangentSet_iff]
    intro hmem
    have h0 := hmem 0
    have hre_starIz : (starRingEnd ℂ (θ 0) * (appendixAQuadraticB G u r r r W *ᵥ
        circleRetract θ dVec + appendixAQuadraticb d G u r r r W) 0).re =
        -(1 / Real.sqrt 2) := by
      rw [hre_z, show θ 0 = Complex.I from rfl]
      simp; field_simp [hs2_pos.ne']; linarith [hs2_sq]
    rw [circleProj_apply, hre_starIz, hre_z, hre_ret, show θ 0 = Complex.I from rfl] at h0
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im, mul_zero,
      sub_zero, add_zero, mul_one] at h0
    have hneg : (-1 - 1 / Real.sqrt 2) / Real.sqrt 2 < 0 :=
      div_neg_of_neg_of_pos (by linarith [show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]) hs2_pos
    nlinarith [show 1 / Real.sqrt 2 * (-1 - 1 / Real.sqrt 2) =
      (-1 - 1 / Real.sqrt 2) / Real.sqrt 2 by ring, hs2_inv, hs2_sq]
  have hmem_true : riemannianGradTheta d G u r r r (circleRetract θ dVec) W ∈
      circleTangentSet (circleRetract θ dVec) := by
    rw [← riemannianGradL_fst (x := (circleRetract θ dVec, W))]
    exact (riemannianGradL_mem d G u r r r (x := (circleRetract θ dVec, W))
      ⟨circleRetract_mem hθ hd, hW⟩).1
  exact ⟨d, G, u, r, r, r, θ, W, dVec,
    fun k ↦ by fin_cases k; norm_num [r],
    fun k m ↦ by fin_cases k; fin_cases m; simp [d],
    fun m n ↦ by fin_cases m; fin_cases n; simp [G],
    fun k n ↦ by fin_cases k; fin_cases n; simp [u],
    ⟨hθ, hW⟩, hd, hnot_ret, hnot_theta, hnot_proj, hmem_true⟩

/-- Erratum 2 (`bare_jrnl.tex:975`, Appendix A): concrete non-degenerate `K = 2, M = 1, N = 1`
instance where `appendixAQuadraticB G u rMin p lmbd W = 0` for every
`W ∈ ComplexObliqueManifold 1 2` (so Appendix A's constant `K_θ = 8 * sup_{W ∈ M_W} ‖B‖ = 0`),
yet `riemannianGradL` varies strictly along `circleRetract` in `dVec`. -/
theorem appendixA_L975_Ktheta_counterexample :
    let d : Fin 2 → Fin 1 → ℂ := ![ ![1], ![0] ]
    let G : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![1]]
    let u : Fin 2 → Fin 1 → ℂ := fun _ _ ↦ 1
    let rMin : Fin 2 → ℝ := ![1, 1]
    let p : Fin 2 → ℝ := ![1, 1]
    let lmbd : Fin 2 → ℝ := ![2, 1]
    (∀ W ∈ ComplexObliqueManifold 1 2, appendixAQuadraticB G u rMin p lmbd W = 0) ∧
      8 * sSup {‖appendixAQuadraticB G u rMin p lmbd W‖ |
          W ∈ ComplexObliqueManifold 1 2} = 0 ∧
      ∃ (θ : Fin 1 → ℂ) (W : Matrix (Fin 1) (Fin 2) ℂ) (dVec : Fin 1 → ℂ),
        θ ∈ ComplexCircleManifold 1 ∧
        W ∈ ComplexObliqueManifold 1 2 ∧
        dVec ∈ circleTangentSet θ ∧
        0 < prodNorm (riemannianGradL d G u rMin p lmbd (prodRetract θ W (dVec, 0)) -
          riemannianGradL d G u rMin p lmbd (prodRetract θ W 0)) := by
  intro d G u rMin p lmbd
  have hB_zero : ∀ W ∈ ComplexObliqueManifold 1 2, appendixAQuadraticB G u rMin p lmbd W = 0 := by
    intro W hW
    have hk0 : Complex.normSq (W 0 0) = 1 := by
      simpa using (mem_complexObliqueManifold_iff W).mp hW 0
    have hk1 : Complex.normSq (W 0 1) = 1 := by
      simpa using (mem_complexObliqueManifold_iff W).mp hW 1
    have hc0 : W 0 0 * starRingEnd ℂ (W 0 0) = 1 := by
      rw [mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, hk0,
        Complex.ofReal_one]
    have hc1 : W 0 1 * starRingEnd ℂ (W 0 1) = 1 := by
      rw [mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, hk1,
        Complex.ofReal_one]
    ext i j; fin_cases i; fin_cases j
    rw [appendixAQuadraticB_def]
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Complex.star_def, beamCols_apply, smul_eq_mul, Fin.univ_succ, Matrix.mulVec,
      dotProduct, Matrix.diagonal_conjTranspose, Matrix.conjTranspose_apply, Matrix.zero_apply,
      G, u, rMin, p, lmbd]
    norm_num [hc0, hc1]
  have hW_ne : ∃ W : Matrix (Fin 1) (Fin 2) ℂ, W ∈ ComplexObliqueManifold 1 2 := by
    refine ⟨Matrix.of ![![1, 1]], (mem_complexObliqueManifold_iff _).mpr fun k ↦ by
      fin_cases k <;> simp⟩
  have hset : {‖appendixAQuadraticB G u rMin p lmbd W‖ |
      W ∈ ComplexObliqueManifold 1 2} = {0} := by
    ext t
    constructor
    · rintro ⟨W, hW, rfl⟩; simp [hB_zero W hW]
    · rintro rfl; obtain ⟨W, hW⟩ := hW_ne; exact ⟨W, hW, by simp [hB_zero W hW]⟩
  have hsup : 8 * sSup {‖appendixAQuadraticB G u rMin p lmbd W‖ |
      W ∈ ComplexObliqueManifold 1 2} = 0 := by
    rw [hset, csSup_singleton, mul_zero]
  let θ : Fin 1 → ℂ := ![1]
  let W : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1, 1]]
  let dVec : Fin 1 → ℂ := ![Complex.I]
  have hθ : θ ∈ ComplexCircleManifold 1 := by
    rw [mem_complexCircleManifold_iff]; intro n; fin_cases n; simp [θ]
  have hW : W ∈ ComplexObliqueManifold 1 2 := by
    rw [mem_complexObliqueManifold_iff]; intro k; fin_cases k <;> simp [W]
  have hd : dVec ∈ circleTangentSet θ := by
    rw [circleTangentSet_iff]; intro n; fin_cases n; simp [θ, dVec]
  have hgrad_at : ∀ z : Fin 1 → ℂ,
      lagrangianGradTheta d G u rMin p lmbd z W = ![-2] := by
    intro z
    ext n; fin_cases n
    rw [lagrangianGradTheta_eq_two_mul_quadratic, hB_zero W hW, Matrix.zero_mulVec, zero_add]
    rw [appendixAQuadraticb_def]
    simp [d, G, u, rMin, p, lmbd, W, beamCols_apply, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_two]
    norm_num
  have h0 : riemannianGradTheta d G u rMin p lmbd (circleRetract θ 0) W 0 = 0 := by
    rw [circleRetract_zero hθ, riemannianGradTheta_def, circleProj_apply, hgrad_at]
    simp [θ]
  have hret_val : circleRetract θ dVec 0 = (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
    rw [circleRetract_apply]
    have hnorm : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
      have hsq : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; norm_num
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    simp only [θ, dVec, Matrix.cons_val_zero, hnorm]
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : riemannianGradTheta d G u rMin p lmbd (circleRetract θ dVec) W 0 = -1 + Complex.I := by
    rw [riemannianGradTheta_def, circleProj_apply, hgrad_at, hret_val]
    have hconj : (starRingEnd ℂ ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) * (-2 : ℂ)).re =
        -(Real.sqrt 2) := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hsimp : starRingEnd ℂ ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) * (-2 : ℂ) =
          ((-Real.sqrt 2 : ℝ) : ℂ) + ((Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im] <;>
          field_simp [hs2_pos.ne'] <;> linarith [hsq]
      rw [hsimp]; simp
    simp only [Matrix.cons_val_zero]
    rw [hconj]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im]
    field_simp [hs2_pos.ne']; linarith
  have hdiff_pos : 0 < prodNorm (riemannianGradL d G u rMin p lmbd (prodRetract θ W (dVec, 0)) -
      riemannianGradL d G u rMin p lmbd (prodRetract θ W 0)) := by
    rw [prodNorm_def, Real.sqrt_pos, prodNormSq_eq_sum]
    have hns : Complex.normSq ((riemannianGradL d G u rMin p lmbd (prodRetract θ W (dVec, 0)) -
        riemannianGradL d G u rMin p lmbd (prodRetract θ W 0)).1 0) = 2 := by
      simp only [Prod.fst_sub, Pi.sub_apply, riemannianGradL_fst, prodRetract_fst, prodRetract_snd,
        obliqueRetract_zero hW, Prod.fst_zero, Prod.snd_zero]
      rw [h1, h0, sub_zero, Complex.normSq_apply]
      simp; norm_num
    have hsum1 : Complex.normSq ((riemannianGradL d G u rMin p lmbd (prodRetract θ W (dVec, 0)) -
        riemannianGradL d G u rMin p lmbd (prodRetract θ W 0)).1 0) ≤
        ∑ n : Fin 1, Complex.normSq ((riemannianGradL d G u rMin p lmbd
          (prodRetract θ W (dVec, 0)) - riemannianGradL d G u rMin p lmbd
          (prodRetract θ W 0)).1 n) := by simp
    have hsum2 : 0 ≤ ∑ m : Fin 1, ∑ k : Fin 2, Complex.normSq
        ((riemannianGradL d G u rMin p lmbd (prodRetract θ W (dVec, 0)) -
          riemannianGradL d G u rMin p lmbd (prodRetract θ W 0)).2 m k) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
    linarith
  exact ⟨hB_zero, hsup, θ, W, dVec, hθ, hW, hd, hdiff_pos⟩

end Erratum2GradientsAndAppendixA

/-! ### 4. Erratum 3: Remark 1 Saddle RCG Trajectory & Non-Vacuity Witness -/

section Erratum3Remark1Saddle

open scoped Matrix.Norms.Frobenius

private def rkAngle (i : ℕ) : ℝ := (Real.pi / 8) / (25 : ℝ) ^ i

private lemma rkAngle_pos (i : ℕ) : 0 < rkAngle i := by
  rw [rkAngle]; positivity [Real.pi_pos]

private lemma rkAngle_le (i : ℕ) : rkAngle i ≤ Real.pi / 8 := by
  rw [rkAngle]
  exact div_le_self (by positivity [Real.pi_pos]) (one_le_pow₀ (by norm_num))

private lemma rkAngle_succ (i : ℕ) : rkAngle (i + 1) = rkAngle i / 25 := by
  simp only [rkAngle, pow_succ]; ring

private lemma rkAngle_strictAnti {i j : ℕ} (hij : i < j) : rkAngle j < rkAngle i := by
  rw [rkAngle, rkAngle]
  exact div_lt_div_of_pos_left (by positivity [Real.pi_pos]) (by positivity)
    (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 25) hij)

private lemma rkAngle_tendsto_zero : Tendsto rkAngle atTop (𝓝 0) := by
  have h1 : Tendsto (fun i : ℕ ↦ (Real.pi / 8) * (1 / 25 : ℝ) ^ i) atTop (𝓝 ((Real.pi / 8) * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  rw [mul_zero] at h1
  refine h1.congr fun i ↦ ?_
  simp [rkAngle, div_eq_mul_inv]

private def rkW (φ : ℝ) : Matrix (Fin 2) (Fin 1) ℂ :=
  Matrix.of ![![(Real.cos φ : ℂ)], ![(Real.sin φ : ℂ)]]

private def rkEPerp (φ : ℝ) : Matrix (Fin 2) (Fin 1) ℂ :=
  Matrix.of ![![(-(Real.sin φ) : ℂ)], ![(Real.cos φ : ℂ)]]

private lemma rkW_mem (φ : ℝ) : rkW φ ∈ ComplexObliqueManifold 2 1 := by
  rw [mem_complexObliqueManifold_iff]
  intro k; obtain rfl := Fin.eq_zero k
  simp only [rkW, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.normSq_ofReal]
  rw [← sq, ← sq, Real.cos_sq_add_sin_sq]

private lemma rkEPerp_mem (φ : ℝ) : rkEPerp φ ∈ obliqueTangentSet (rkW φ) := by
  rw [mem_obliqueTangentSet_iff]
  intro k; obtain rfl := Fin.eq_zero k
  simp [rkW, rkEPerp, Fin.sum_univ_two]; ring

private lemma beamInner_rkEPerp (φ ψ : ℝ) :
    beamInner (rkEPerp φ) (rkEPerp ψ) = Real.cos (φ - ψ) := by
  rw [beamInner_eq_sum, Fin.sum_univ_two]
  simp only [rkEPerp, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.sum_univ_one]
  have h0 : (starRingEnd ℂ (-(Real.sin φ : ℂ)) * -(Real.sin ψ : ℂ)).re =
      Real.sin φ * Real.sin ψ := by
    rw [map_neg, Complex.conj_ofReal, neg_mul_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h1 : (starRingEnd ℂ ((Real.cos φ : ℝ) : ℂ) * ((Real.cos ψ : ℝ) : ℂ)).re =
      Real.cos φ * Real.cos ψ := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [h0, h1, Real.cos_sub]; ring

private lemma beamInner_rkEPerp_self (φ : ℝ) :
    beamInner (rkEPerp φ) (rkEPerp φ) = 1 := by
  rw [beamInner_rkEPerp, sub_self, Real.cos_zero]

private lemma obliqueProj_rkEPerp (ψ φ : ℝ) :
    obliqueProj (rkW ψ) (rkEPerp φ) = Real.cos (φ - ψ) • rkEPerp ψ := by
  ext m k
  obtain rfl := Fin.eq_zero k
  have hc : ∑ m' : Fin 2, (starRingEnd ℂ (rkW ψ m' 0) * rkEPerp φ m' 0).re =
      Real.sin (ψ - φ) := by
    rw [Fin.sum_univ_two]
    simp only [rkW, rkEPerp, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have h0 : (starRingEnd ℂ (Real.cos ψ : ℂ) * -(Real.sin φ : ℂ)).re =
        -(Real.cos ψ * Real.sin φ) := by
      rw [Complex.conj_ofReal, mul_neg, ← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re]
    have h1 : (starRingEnd ℂ ((Real.sin ψ : ℝ) : ℂ) * ((Real.cos φ : ℝ) : ℂ)).re =
        Real.sin ψ * Real.cos φ := by
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h0, h1, Real.sin_sub]; ring
  rw [obliqueProj_apply, hc, Matrix.smul_apply, Complex.real_smul]
  have hcsC : (Real.cos ψ : ℂ) ^ 2 + (Real.sin ψ : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  revert m; rw [Fin.forall_fin_two]; constructor
  · change -(Real.sin φ : ℂ) - (Real.cos ψ : ℂ) * (Real.sin (ψ - φ) : ℂ) =
        (Real.cos (φ - ψ) : ℂ) * -(Real.sin ψ : ℂ)
    rw [Real.sin_sub, Real.cos_sub]
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
    linear_combination (Real.sin φ : ℂ) * hcsC
  · change (Real.cos φ : ℂ) - (Real.sin ψ : ℂ) * (Real.sin (ψ - φ) : ℂ) =
        (Real.cos (φ - ψ) : ℂ) * (Real.cos ψ : ℂ)
    rw [Real.sin_sub, Real.cos_sub]
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
    linear_combination -(Real.cos φ : ℂ) * hcsC

private lemma obliqueRetract_rkW_tan (φ δ : ℝ) (hδpi : δ < Real.pi / 2)
    (hδlo : -(Real.pi / 2) < δ) :
    obliqueRetract (rkW φ) (-(Real.tan δ) • rkEPerp φ) = rkW (φ - δ) := by
  have hcos_pos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨hδlo, hδpi⟩
  have hsum_sq : ∑ m' : Fin 2, Complex.normSq
      (rkW φ m' 0 + (-(Real.tan δ) • rkEPerp φ) m' 0) = (Real.cos δ)⁻¹ ^ 2 := by
    rw [Fin.sum_univ_two]
    simp only [rkW, rkEPerp, Matrix.smul_apply, Complex.real_smul, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : ((Real.cos φ : ℂ) + ((-(Real.tan δ) : ℝ) : ℂ) * -(Real.sin φ : ℂ)) =
        ((Real.cos φ + Real.tan δ * Real.sin φ : ℝ) : ℂ) := by push_cast; ring
    have h1 : ((Real.sin φ : ℂ) + ((-(Real.tan δ) : ℝ) : ℂ) * (Real.cos φ : ℂ)) =
        ((Real.sin φ - Real.tan δ * Real.cos φ : ℝ) : ℂ) := by push_cast; ring
    rw [h0, h1, Complex.normSq_ofReal, Complex.normSq_ofReal, Real.tan_eq_sin_div_cos]
    have hcs1 := Real.cos_sq_add_sin_sq φ
    have hcs2 := Real.cos_sq_add_sin_sq δ
    field_simp [hcos_pos.ne']
    linear_combination (Real.cos δ ^ 2 + Real.sin δ ^ 2) * hcs1 + hcs2
  have hsqrt : Real.sqrt (∑ m' : Fin 2, Complex.normSq
      (rkW φ m' 0 + (-(Real.tan δ) • rkEPerp φ) m' 0)) = (Real.cos δ)⁻¹ := by
    rw [hsum_sq, Real.sqrt_sq (inv_nonneg.mpr hcos_pos.le)]
  ext m k; obtain rfl := Fin.eq_zero k
  rw [obliqueRetract_apply, hsqrt]
  fin_cases m
  · have hre : (Real.cos φ + -Real.tan δ * -Real.sin φ) / (Real.cos δ)⁻¹ = Real.cos (φ - δ) := by
      rw [Real.tan_eq_sin_div_cos, Real.cos_sub]; field_simp [hcos_pos.ne']
    have hc := congrArg Complex.ofReal hre
    simp only [rkW, rkEPerp, Matrix.smul_apply, Complex.real_smul, Matrix.of_apply, Fin.isValue]
    rwa [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_neg (Real.sin φ)] at hc
  · have hre : (Real.sin φ + -Real.tan δ * Real.cos φ) / (Real.cos δ)⁻¹ = Real.sin (φ - δ) := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_sub]; field_simp [hcos_pos.ne']; ring
    have hc := congrArg Complex.ofReal hre
    simp only [rkW, rkEPerp, Matrix.smul_apply, Complex.real_smul, Matrix.of_apply, Fin.isValue]
    rwa [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul] at hc

private noncomputable def rkSSeq : ℕ → ℝ
  | 0 => Real.sin (2 * rkAngle 0)
  | i + 1 => Real.sin (2 * rkAngle (i + 1)) +
      (Real.sin (2 * rkAngle (i + 1)) ^ 2 / Real.sin (2 * rkAngle i) ^ 2) *
        Real.cos (rkAngle i - rkAngle (i + 1)) * rkSSeq i

private lemma rkSSeq_pos (i : ℕ) : 0 < rkSSeq i := by
  induction i with
  | zero =>
    rw [rkSSeq]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [rkAngle_pos 0])
      (by linarith [rkAngle_le 0, Real.pi_pos])
  | succ i ih =>
    rw [rkSSeq]
    have hsin1 : 0 < Real.sin (2 * rkAngle (i + 1)) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [rkAngle_pos (i + 1)])
        (by linarith [rkAngle_le (i + 1), Real.pi_pos])
    have hdiff_lt : rkAngle i - rkAngle (i + 1) < Real.pi / 2 := by
      linarith [rkAngle_pos (i + 1), rkAngle_le i, Real.pi_pos]
    have hcos_pos : 0 < Real.cos (rkAngle i - rkAngle (i + 1)) :=
      Real.cos_pos_of_mem_Ioo
        ⟨by linarith [rkAngle_pos i, rkAngle_le (i + 1), Real.pi_pos], hdiff_lt⟩
    have hprod : 0 ≤ (Real.sin (2 * rkAngle (i + 1)) ^ 2 / Real.sin (2 * rkAngle i) ^ 2) *
        Real.cos (rkAngle i - rkAngle (i + 1)) * rkSSeq i := by positivity
    linarith

private lemma rk_riemannianGradL_eq (φ : ℝ) :
    riemannianGradL (![![(2 : ℂ), 0]] : Fin 1 → Fin 2 → ℂ)
      (Matrix.of ![![1], ![0]]) ![![1]] ![1] ![1] ![1] (![-1], rkW φ) =
      (0, Real.sin (2 * φ) • rkEPerp φ) := by
  let d : Fin 1 → Fin 2 → ℂ := ![![2, 0]]
  let G : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
  let u : Fin 1 → Fin 1 → ℂ := ![![1]]
  let rMin : Fin 1 → ℝ := ![1]
  let p : Fin 1 → ℝ := ![1]
  let lmbd : Fin 1 → ℝ := ![1]
  let θ : Fin 1 → ℂ := ![-1]
  have hr : (2 : ℝ) ^ rMin 0 - 1 = 1 := by norm_num [rMin]
  have hθ : lagrangianGradTheta d G u rMin p lmbd θ (rkW φ) = ![-2 * (Real.cos φ : ℂ) ^ 2] := by
    ext n; obtain rfl := Fin.eq_zero n
    rw [lagrangianGradTheta_def, Fin.sum_univ_one, Finset.univ_unique, Fin.default_eq_zero,
      Finset.erase_singleton, Finset.sum_empty, add_zero, hr]
    simp only [d, G, u, p, lmbd, θ, rkW, div_one, one_smul, neg_smul, Pi.neg_apply,
      channelGainGradTheta_apply, beamCols_apply, effectiveChannel_apply, Fin.sum_univ_two,
      Fin.sum_univ_one, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_zero]
    ring
  have hrθ : riemannianGradTheta d G u rMin p lmbd θ (rkW φ) = 0 := by
    ext n; obtain rfl := Fin.eq_zero n
    rw [riemannianGradTheta_def, circleProj_apply, hθ]
    simp only [θ, Matrix.cons_val_zero, Pi.zero_apply, map_neg, map_one]
    have hre : ((-1 : ℂ) * (-2 * (Real.cos φ : ℂ) ^ 2)).re = 2 * Real.cos φ ^ 2 := by
      have hmul : (-1 : ℂ) * (-2 * (Real.cos φ : ℂ) ^ 2) = ((2 * Real.cos φ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hmul, Complex.ofReal_re]
    rw [hre]; push_cast; ring
  have hW : lagrangianGradW d G u rMin p lmbd θ (rkW φ) =
      Matrix.of ![![-2 * (Real.cos φ : ℂ)], ![0]] := by
    ext m k; obtain rfl := Fin.eq_zero k
    rw [lagrangianGradW_def, beamMatrix_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.erase_singleton, Finset.sum_empty, add_zero, hr]
    revert m; rw [Fin.forall_fin_two]; constructor <;>
    · simp only [d, G, u, p, lmbd, θ, rkW, div_one, one_smul, neg_smul, Pi.neg_apply,
        channelGainGradW_apply, beamCols_apply, effectiveChannel_apply, Fin.sum_univ_two,
        Fin.sum_univ_one, dotProduct, Pi.star_apply, Complex.star_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_one, map_zero, map_neg,
        Complex.conj_ofNat]
      ring
  have hrW : riemannianGradW d G u rMin p lmbd θ (rkW φ) = Real.sin (2 * φ) • rkEPerp φ := by
    ext m k; obtain rfl := Fin.eq_zero k
    rw [riemannianGradW_def, obliqueProj_apply, hW]
    have hre : ∑ m' : Fin 2, (starRingEnd ℂ (rkW φ m' 0) *
        (Matrix.of ![![-2 * (Real.cos φ : ℂ)], ![0]] : Matrix (Fin 2) (Fin 1) ℂ) m' 0).re =
        -2 * Real.cos φ ^ 2 := by
      rw [Fin.sum_univ_two]
      simp only [rkW, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.conj_ofReal, mul_zero, Complex.zero_re, add_zero]
      have hmul : ((Real.cos φ : ℂ) * (-2 * (Real.cos φ : ℂ))) =
          ((-2 * Real.cos φ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hmul, Complex.ofReal_re]
    rw [hre, Matrix.smul_apply, Complex.real_smul, Real.sin_two_mul]
    have hcsC : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
        Real.cos_sq_add_sin_sq, Complex.ofReal_one]
    revert m; rw [Fin.forall_fin_two]; constructor
    · change -2 * (Real.cos φ : ℂ) - (Real.cos φ : ℂ) * ((-2 * Real.cos φ ^ 2 : ℝ) : ℂ) =
          ((2 * Real.sin φ * Real.cos φ : ℝ) : ℂ) * -(Real.sin φ : ℂ)
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_ofNat]
      linear_combination (2 * (Real.cos φ : ℂ)) * hcsC
    · change (0 : ℂ) - (Real.sin φ : ℂ) * ((-2 * Real.cos φ ^ 2 : ℝ) : ℂ) =
          ((2 * Real.sin φ * Real.cos φ : ℝ) : ℂ) * (Real.cos φ : ℂ)
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_ofNat]
      ring
  ext1
  · rw [riemannianGradL_fst]; exact hrθ
  · rw [riemannianGradL_snd]; exact hrW

private lemma rk_lagrangian_theta_eq (θ₀ : ℂ) (φ : ℝ) :
    risLagrangianProd (![![(2 : ℂ), 0]] : Fin 1 → Fin 2 → ℂ)
      (Matrix.of ![![1], ![0]]) ![![1]] ![1] ![1] ![1] ![1] (![θ₀], rkW φ) =
      1 - Real.cos φ ^ 2 * Complex.normSq (2 + θ₀) := by
  have hr : (2 : ℝ) ^ (1 : ℝ) - 1 = 1 := by norm_num
  rw [risLagrangianProd_apply, risLagrangian_apply, Fin.sum_univ_one, Finset.univ_unique,
    Fin.default_eq_zero, Finset.erase_singleton, Finset.sum_empty]
  simp only [div_one, one_mul, zero_mul, mul_zero, add_zero, channelGain_def, beamCols_apply,
    effectiveChannel_apply, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.conj_ofReal, rkW, hr]
  rw [Complex.normSq_mul, Complex.normSq_ofReal]
  ring

private lemma rk_lagrangian_eq (φ : ℝ) :
    risLagrangianProd (![![(2 : ℂ), 0]] : Fin 1 → Fin 2 → ℂ)
      (Matrix.of ![![1], ![0]]) ![![1]] ![1] ![1] ![1] ![1] (![-1], rkW φ) =
      Real.sin φ ^ 2 := by
  rw [rk_lagrangian_theta_eq (-1) φ]
  have h1 : Complex.normSq (2 + (-1 : ℂ)) = 1 := by norm_num
  have hcs := Real.cos_sq_add_sin_sq φ
  rw [h1]; linarith [hcs]

private lemma rk_trajectory_props :
    let d : Fin 1 → Fin 2 → ℂ := ![![2, 0]]
    let G : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
    let u : Fin 1 → Fin 1 → ℂ := ![![1]]
    let σSq : Fin 1 → ℝ := ![1]
    let rMin : Fin 1 → ℝ := ![1]
    let p : Fin 1 → ℝ := ![1]
    let lmbd : Fin 1 → ℝ := ![1]
    let xSeq : ℕ → (Fin 1 → ℂ) × Matrix (Fin 2) (Fin 1) ℂ := fun i ↦ (![-1], rkW (rkAngle i))
    let DSeq : ℕ → (Fin 1 → ℂ) × Matrix (Fin 2) (Fin 1) ℂ :=
      fun i ↦ (0, -(rkSSeq i) • rkEPerp (rkAngle i))
    let αSeq : ℕ → ℝ := fun i ↦ Real.tan (rkAngle i - rkAngle (i + 1)) / rkSSeq i
    IsRCGTrajectory d G u σSq rMin p lmbd (1 / 10000) (1 / 10) xSeq DSeq αSeq ∧
      (∀ i j : ℕ, i ≠ j → xSeq i ≠ xSeq j) ∧
      (∀ i : ℕ, riemannianGradL d G u rMin p lmbd (xSeq i) ≠ 0) ∧
      Filter.Tendsto xSeq Filter.atTop (𝓝 (![-1], Matrix.of ![![1], ![0]])) ∧
      Filter.Tendsto (fun i ↦ prodNorm (riemannianGradL d G u rMin p lmbd (xSeq i)))
        Filter.atTop (𝓝 0) := by
  intro d G u σSq rMin p lmbd xSeq DSeq αSeq
  have hθ_mem : (![-1] : Fin 1 → ℂ) ∈ ComplexCircleManifold 1 := by
    rw [mem_complexCircleManifold_iff]; intro n; fin_cases n; simp
  have hx_mem : ∀ i, xSeq i ∈ ComplexCircleManifold 1 ×ˢ ComplexObliqueManifold 2 1 :=
    fun i ↦ ⟨hθ_mem, rkW_mem (rkAngle i)⟩
  have hgrad_nz : ∀ i, riemannianGradL d G u rMin p lmbd (xSeq i) ≠ 0 := by
    intro i h0
    have h2 := congrArg (fun M : (Fin 1 → ℂ) × Matrix (Fin 2) (Fin 1) ℂ ↦ (M.2 1 0).re) h0
    rw [rk_riemannianGradL_eq (rkAngle i)] at h2
    simp only [Matrix.smul_apply, Complex.real_smul, rkEPerp, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_one, Matrix.cons_val_zero, Prod.snd_zero, Matrix.zero_apply,
      Complex.zero_re] at h2
    rw [← Complex.ofReal_mul, Complex.ofReal_re] at h2
    have hsin_pos : 0 < Real.sin (2 * rkAngle i) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [rkAngle_pos i])
        (by linarith [rkAngle_le i, Real.pi_pos])
    have hcos_pos : 0 < Real.cos (rkAngle i) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [rkAngle_pos i, Real.pi_pos],
        by linarith [rkAngle_le i, Real.pi_pos]⟩
    nlinarith
  have hnormSq_grad (i : ℕ) :
      prodNormSq (riemannianGradL d G u rMin p lmbd (xSeq i)) = Real.sin (2 * rkAngle i) ^ 2 := by
    rw [rk_riemannianGradL_eq (rkAngle i), prodNormSq_def, prodInner_def]
    have h0 : phaseInner (0 : Fin 1 → ℂ) 0 = 0 := by rw [phaseInner_def]; simp
    have hs := prodInner_smul_left (Real.sin (2 * rkAngle i))
      ((0 : Fin 1 → ℂ), rkEPerp (rkAngle i)) (0, Real.sin (2 * rkAngle i) • rkEPerp (rkAngle i))
    have hs2 := prodInner_smul_right (Real.sin (2 * rkAngle i))
      ((0 : Fin 1 → ℂ), rkEPerp (rkAngle i)) (0, rkEPerp (rkAngle i))
    simp only [prodInner_def, h0, zero_add, Prod.smul_mk, smul_zero] at hs hs2
    rw [h0, zero_add, hs, hs2, beamInner_rkEPerp_self, mul_one, ← sq]
  have hrcg : IsRCGTrajectory d G u σSq rMin p lmbd (1 / 10000) (1 / 10) xSeq DSeq αSeq := by
    rw [isRCGTrajectory_iff]
    refine ⟨hx_mem 0, ?_, ?_, ?_, ?_⟩
    · rw [rk_riemannianGradL_eq (rkAngle 0)]
      ext1 <;> simp [DSeq, rkSSeq]
    · intro i
      have hdiff_lo : -(Real.pi / 2) < rkAngle i - rkAngle (i + 1) := by
        linarith [rkAngle_pos i, rkAngle_le (i + 1), Real.pi_pos]
      have hdiff_lt : rkAngle i - rkAngle (i + 1) < Real.pi / 2 := by
        linarith [rkAngle_pos (i + 1), rkAngle_le i, Real.pi_pos]
      have hs_ne : rkSSeq i ≠ 0 := (rkSSeq_pos i).ne'
      have hsub : rkAngle i - (rkAngle i - rkAngle (i + 1)) = rkAngle (i + 1) := by ring
      ext1
      · simp [prodRetract_fst, DSeq, circleRetract_zero hθ_mem, xSeq]
      · simp only [prodRetract_snd, Prod.smul_snd, DSeq, xSeq]
        rw [smul_smul, show αSeq i * -(rkSSeq i) = -Real.tan (rkAngle i - rkAngle (i + 1)) by
          simp only [αSeq]; field_simp [hs_ne]]
        rw [obliqueRetract_rkW_tan (rkAngle i) (rkAngle i - rkAngle (i + 1)) hdiff_lt hdiff_lo,
          hsub]
    · intro i
      have hbeta : rcgBeta (riemannianGradL d G u rMin p lmbd (xSeq i))
          (riemannianGradL d G u rMin p lmbd (xSeq (i + 1))) =
          Real.sin (2 * rkAngle (i + 1)) ^ 2 / Real.sin (2 * rkAngle i) ^ 2 := by
        rw [rcgBeta_def, hnormSq_grad i, hnormSq_grad (i + 1)]
      rw [rcgNextDir_def, hbeta, rk_riemannianGradL_eq (rkAngle (i + 1))]
      ext1
      · ext n; simp [DSeq, prodProj_fst, circleProj_apply]
      · simp only [Prod.snd_add, Prod.snd_neg, Prod.smul_snd, prodProj_snd, DSeq]
        dsimp only [xSeq]
        rw [obliqueProj_smul, obliqueProj_rkEPerp, smul_smul, smul_smul, ← neg_smul, ← add_smul]
        congr 1
        rw [rkSSeq]; ring
    · intro i
      have hD_mem : DSeq i ∈ prodTangentSet (xSeq i).1 (xSeq i).2 := by
        rw [mem_prodTangentSet_iff]
        refine ⟨(circleTangentSet_iff _ 0).mpr fun n ↦ by simp, ?_⟩
        rw [mem_obliqueTangentSet_iff]
        intro k
        have hk := (mem_obliqueTangentSet_iff (rkW (rkAngle i)) (rkEPerp (rkAngle i))).mp
          (rkEPerp_mem (rkAngle i)) k
        simp only [DSeq, xSeq, Matrix.smul_apply, Complex.real_smul,
          show ∀ a b : ℂ, a * (((-rkSSeq i : ℝ) : ℂ) * b) =
            ((-rkSSeq i : ℝ) : ℂ) * (a * b) from fun a b ↦ by ring,
          Complex.re_ofReal_mul, ← Finset.mul_sum, hk, mul_zero]
      rw [satisfiesRiemannianStrongWolfe_iff_eq42 d G u σSq rMin p lmbd (hx_mem i) hD_mem]
      have hdiff_pos : 0 < rkAngle i - rkAngle (i + 1) :=
        sub_pos.mpr (rkAngle_strictAnti (Nat.lt_succ_self i))
      have hdiff_lo : -(Real.pi / 2) < rkAngle i - rkAngle (i + 1) := by
        linarith [hdiff_pos, Real.pi_pos]
      have hdiff_lt : rkAngle i - rkAngle (i + 1) < Real.pi / 2 := by
        linarith [rkAngle_pos (i + 1), rkAngle_le i, Real.pi_pos]
      have hcos_pos : 0 < Real.cos (rkAngle i - rkAngle (i + 1)) :=
        Real.cos_pos_of_mem_Ioo ⟨hdiff_lo, hdiff_lt⟩
      have hsin_diff_pos : 0 < Real.sin (rkAngle i - rkAngle (i + 1)) :=
        Real.sin_pos_of_pos_of_lt_pi hdiff_pos (by linarith [hdiff_lt, Real.pi_pos])
      have htan_pos : 0 < Real.tan (rkAngle i - rkAngle (i + 1)) := by
        rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin_diff_pos hcos_pos
      have hα_pos : 0 < αSeq i := div_pos htan_pos (rkSSeq_pos i)
      have hret_eq : prodRetract (xSeq i).1 (xSeq i).2 (αSeq i • DSeq i) = xSeq (i + 1) := by
        have hs_ne : rkSSeq i ≠ 0 := (rkSSeq_pos i).ne'
        have hsub : rkAngle i - (rkAngle i - rkAngle (i + 1)) = rkAngle (i + 1) := by ring
        ext1
        · simp [prodRetract_fst, DSeq, circleRetract_zero hθ_mem, xSeq]
        · simp only [prodRetract_snd, Prod.smul_snd, DSeq, xSeq]
          rw [smul_smul, show αSeq i * -(rkSSeq i) = -Real.tan (rkAngle i - rkAngle (i + 1)) by
            simp only [αSeq]; field_simp [hs_ne]]
          rw [obliqueRetract_rkW_tan (rkAngle i) (rkAngle i - rkAngle (i + 1)) hdiff_lt hdiff_lo,
            hsub]
      have hinner_i : prodInner (riemannianGradL d G u rMin p lmbd (xSeq i)) (DSeq i) =
          -(Real.sin (2 * rkAngle i) * rkSSeq i) := by
        rw [rk_riemannianGradL_eq (rkAngle i)]
        have h0 : phaseInner (0 : Fin 1 → ℂ) 0 = 0 := by rw [phaseInner_def]; simp
        have h1 := prodInner_smul_left (Real.sin (2 * rkAngle i))
          ((0 : Fin 1 → ℂ), rkEPerp (rkAngle i)) (0, -(rkSSeq i) • rkEPerp (rkAngle i))
        have h2 := prodInner_smul_right (-rkSSeq i)
          ((0 : Fin 1 → ℂ), rkEPerp (rkAngle i)) (0, rkEPerp (rkAngle i))
        simp only [prodInner_def, h0, zero_add, Prod.smul_mk, smul_zero, DSeq] at h1 h2 ⊢
        rw [h1, h2, beamInner_rkEPerp_self, mul_one]; ring
      have hinner_succ : prodInner (riemannianGradL d G u rMin p lmbd (xSeq (i + 1))) (DSeq i) =
          -(Real.sin (2 * rkAngle (i + 1)) * rkSSeq i *
            Real.cos (rkAngle i - rkAngle (i + 1))) := by
        rw [rk_riemannianGradL_eq (rkAngle (i + 1))]
        have h0 : phaseInner (0 : Fin 1 → ℂ) 0 = 0 := by rw [phaseInner_def]; simp
        have h1 := prodInner_smul_left (Real.sin (2 * rkAngle (i + 1)))
          ((0 : Fin 1 → ℂ), rkEPerp (rkAngle (i + 1))) (0, -(rkSSeq i) • rkEPerp (rkAngle i))
        have h2 := prodInner_smul_right (-rkSSeq i)
          ((0 : Fin 1 → ℂ), rkEPerp (rkAngle (i + 1))) (0, rkEPerp (rkAngle i))
        simp only [prodInner_def, h0, zero_add, Prod.smul_mk, smul_zero, DSeq] at h1 h2 ⊢
        have hcos_comm : Real.cos (rkAngle (i + 1) - rkAngle i) =
            Real.cos (rkAngle i - rkAngle (i + 1)) := by
          rw [← Real.cos_neg]; ring_nf
        rw [h1, h2, beamInner_rkEPerp, hcos_comm]; ring
      refine ⟨hα_pos, ?_, ?_⟩
      · rw [hret_eq, rk_lagrangian_eq (rkAngle (i + 1)), rk_lagrangian_eq (rkAngle i), hinner_i]
        have hs_ne : rkSSeq i ≠ 0 := (rkSSeq_pos i).ne'
        have hterm : 1 / 10000 * αSeq i * -(Real.sin (2 * rkAngle i) * rkSSeq i) =
            -(1 / 10000 * Real.tan (rkAngle i - rkAngle (i + 1)) * Real.sin (2 * rkAngle i)) := by
          simp only [αSeq]; field_simp [hs_ne]
        rw [hterm]
        have hφ_pos := rkAngle_pos i
        have hφ_le := rkAngle_le i
        have hsin_succ : Real.sin (rkAngle (i + 1)) ^ 2 ≤ (rkAngle i / 25) ^ 2 := by
          rw [rkAngle_succ]
          exact pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
            (by linarith [Real.pi_pos])) (Real.sin_le (by positivity)) 2
        have hsin_i : 1 / 4 * rkAngle i ^ 2 ≤ Real.sin (rkAngle i) ^ 2 := by
          have hj := Real.mul_le_sin hφ_pos.le (by linarith [Real.pi_pos])
          have hpi4 : 1 / 2 * rkAngle i ≤ 2 / Real.pi * rkAngle i := by
            refine mul_le_mul_of_nonneg_right ?_ hφ_pos.le
            rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
            linarith [Real.pi_le_four]
          have hlow : 1 / 2 * rkAngle i ≤ Real.sin (rkAngle i) := hpi4.trans hj
          nlinarith [pow_le_pow_left₀ (by positivity) hlow 2]
        have hcos_lb : 1 / 2 ≤ Real.cos (rkAngle i - rkAngle (i + 1)) := by
          rw [← Real.cos_pi_div_three]
          exact Real.cos_le_cos_of_nonneg_of_le_pi hdiff_pos.le
            (by linarith [hφ_le, rkAngle_pos (i + 1), Real.pi_pos])
            (by linarith [hφ_le, rkAngle_pos (i + 1), Real.pi_pos])
        have htan_ub : Real.tan (rkAngle i - rkAngle (i + 1)) ≤ 2 * rkAngle i := by
          rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcos_pos]
          have hsin_ub : Real.sin (rkAngle i - rkAngle (i + 1)) ≤ rkAngle i :=
            (Real.sin_le hdiff_pos.le).trans (by linarith [rkAngle_pos (i + 1)])
          nlinarith [hcos_lb]
        have hsin2_ub : Real.sin (2 * rkAngle i) ≤ 2 * rkAngle i :=
          Real.sin_le (by positivity)
        have hprod_ub : 1 / 10000 * Real.tan (rkAngle i - rkAngle (i + 1)) *
            Real.sin (2 * rkAngle i) ≤ 4 / 10000 * rkAngle i ^ 2 := by
          have h1 : Real.tan (rkAngle i - rkAngle (i + 1)) * Real.sin (2 * rkAngle i) ≤
              (2 * rkAngle i) * (2 * rkAngle i) :=
            mul_le_mul htan_ub hsin2_ub
              (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]))
              (by positivity)
          linarith
        linarith [hsin_succ, hsin_i, hprod_ub, sq_nonneg (rkAngle i)]
      · rw [hret_eq, hinner_succ, hinner_i]
        have hs_pos := rkSSeq_pos i
        have hsin_succ_pos : 0 < Real.sin (2 * rkAngle (i + 1)) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [rkAngle_pos (i + 1)])
            (by linarith [rkAngle_le (i + 1), Real.pi_pos])
        rw [abs_neg, abs_of_pos (mul_pos (mul_pos hsin_succ_pos hs_pos) hcos_pos)]
        have hφ_pos := rkAngle_pos i
        have hφ_le := rkAngle_le i
        have hleft1 : Real.sin (2 * rkAngle (i + 1)) * rkSSeq i *
            Real.cos (rkAngle i - rkAngle (i + 1)) ≤
            Real.sin (2 * rkAngle (i + 1)) * rkSSeq i * 1 :=
          mul_le_mul_of_nonneg_left (Real.cos_le_one _) (by positivity)
        have hleft2 : Real.sin (2 * rkAngle (i + 1)) ≤ 2 * rkAngle i / 25 := by
          rw [rkAngle_succ]
          exact (Real.sin_le (by positivity)).trans (by linarith)
        have hleft3 : Real.sin (2 * rkAngle (i + 1)) * rkSSeq i *
            Real.cos (rkAngle i - rkAngle (i + 1)) ≤ (2 * rkAngle i / 25) * rkSSeq i := by
          nlinarith [hs_pos]
        have hj := Real.mul_le_sin (by positivity) (by linarith [hφ_le, Real.pi_pos] :
          2 * rkAngle i ≤ Real.pi / 2)
        have hpi4 : 1 / 2 * (2 * rkAngle i) ≤ 2 / Real.pi * (2 * rkAngle i) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
          linarith [Real.pi_le_four]
        have hright : (2 * rkAngle i / 20) * rkSSeq i ≤
            -(1 / 10) * -(Real.sin (2 * rkAngle i) * rkSSeq i) := by
          have hsin2 : rkAngle i ≤ Real.sin (2 * rkAngle i) := by linarith [hpi4.trans hj]
          nlinarith [hs_pos]
        nlinarith [hs_pos, hφ_pos]
  have hinj : ∀ i j : ℕ, i ≠ j → xSeq i ≠ xSeq j := by
    have hlt : ∀ {a b : ℕ}, a < b → xSeq a ≠ xSeq b := by
      intro a b hab heq
      have h10 := congrArg (fun x ↦ (x.2 1 0).re) heq
      simp only [xSeq, rkW, Matrix.of_apply, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_zero, Complex.ofReal_re] at h10
      have hmono := Real.strictMonoOn_sin
        ⟨by linarith [rkAngle_pos b, Real.pi_pos], by linarith [rkAngle_le b, Real.pi_pos]⟩
        ⟨by linarith [rkAngle_pos a, Real.pi_pos], by linarith [rkAngle_le a, Real.pi_pos]⟩
        (rkAngle_strictAnti hab)
      linarith
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt h
    · exact (hlt h).symm
  have hx_tend : Tendsto xSeq atTop (𝓝 (![-1], Matrix.of ![![1], ![0]])) := by
    refine Tendsto.prodMk_nhds tendsto_const_nhds ?_
    change Tendsto (fun i (m : Fin 2) (k : Fin 1) ↦ rkW (rkAngle i) m k) atTop
      (𝓝 (fun (m : Fin 2) (k : Fin 1) ↦ (Matrix.of ![![(1 : ℂ)], ![0]] :
        Matrix (Fin 2) (Fin 1) ℂ) m k))
    rw [tendsto_pi_nhds]; intro m
    rw [tendsto_pi_nhds]; intro k
    obtain rfl := Fin.eq_zero k
    revert m; rw [Fin.forall_fin_two]; constructor
    · rw [show (fun i ↦ rkW (rkAngle i) 0 0) = fun i ↦ (Real.cos (rkAngle i) : ℂ) from rfl,
        show (Matrix.of ![![(1 : ℂ)], ![0]] : Matrix (Fin 2) (Fin 1) ℂ) 0 0 =
          ((Real.cos 0 : ℝ) : ℂ) by simp [Real.cos_zero]]
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp
        (Real.continuous_cos.continuousAt.tendsto.comp rkAngle_tendsto_zero)
    · rw [show (fun i ↦ rkW (rkAngle i) 1 0) = fun i ↦ (Real.sin (rkAngle i) : ℂ) from rfl,
        show (Matrix.of ![![(1 : ℂ)], ![0]] : Matrix (Fin 2) (Fin 1) ℂ) 1 0 =
          ((Real.sin 0 : ℝ) : ℂ) by simp [Real.sin_zero]]
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp
        (Real.continuous_sin.continuousAt.tendsto.comp rkAngle_tendsto_zero)
  have hg_tend : Tendsto (fun i ↦ prodNorm (riemannianGradL d G u rMin p lmbd (xSeq i)))
      atTop (𝓝 0) := by
    have hnorm : ∀ i, prodNorm (riemannianGradL d G u rMin p lmbd (xSeq i)) =
        Real.sin (2 * rkAngle i) := by
      intro i
      rw [prodNorm_def, hnormSq_grad i, Real.sqrt_sq]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [rkAngle_pos i])
        (by linarith [rkAngle_le i, Real.pi_pos])
    simp_rw [hnorm]
    have h0 : (0 : ℝ) = Real.sin (2 * 0) := by rw [mul_zero, Real.sin_zero]
    rw [h0]
    exact Real.continuous_sin.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul rkAngle_tendsto_zero)
  exact ⟨hrcg, hinj, hgrad_nz, hx_tend, hg_tend⟩

/-- Non-vacuity witness for Algorithm 2's RCG trajectory: concrete non-degenerate
`K = 1, M = 2, N = 1` RIS system admitting a strictly non-repeating `IsRCGTrajectory` with
`c₁ = 1 / 10000`, `c₂ = 1 / 10`, and `∀ i, riemannianGradL ... (xSeq i) ≠ 0`. -/
theorem nonvacuous_rcg_trajectory_witness :
    ∃ (d : Fin 1 → Fin 2 → ℂ) (G : Matrix (Fin 2) (Fin 1) ℂ) (u : Fin 1 → Fin 1 → ℂ)
      (σSq rMin p lmbd : Fin 1 → ℝ)
      (xSeq DSeq : ℕ → (Fin 1 → ℂ) × Matrix (Fin 2) (Fin 1) ℂ) (αSeq : ℕ → ℝ),
      (∀ k : Fin 1, 0 < σSq k ∧ 0 < rMin k ∧ 0 < p k ∧ 0 < lmbd k) ∧
      (∀ k : Fin 1, d k ≠ 0) ∧ G ≠ 0 ∧ (∀ k : Fin 1, u k ≠ 0) ∧
      IsRCGTrajectory d G u σSq rMin p lmbd (1 / 10000) (1 / 10) xSeq DSeq αSeq ∧
      (∀ i j : ℕ, i ≠ j → xSeq i ≠ xSeq j) ∧
      (∀ i : ℕ, riemannianGradL d G u rMin p lmbd (xSeq i) ≠ 0) := by
  let r : Fin 1 → ℝ := ![1]
  obtain ⟨hrcg, hinj, hgrad, -, -⟩ := rk_trajectory_props
  refine ⟨![![2, 0]], Matrix.of ![![1], ![0]], ![![1]], r, r, r, r,
    fun i ↦ (![-1], rkW (rkAngle i)), fun i ↦ (0, -(rkSSeq i) • rkEPerp (rkAngle i)),
    fun i ↦ Real.tan (rkAngle i - rkAngle (i + 1)) / rkSSeq i,
    fun k ↦ by fin_cases k; norm_num [r],
    fun k h ↦ by fin_cases k; have := congrFun h 0; simp at this,
    fun h ↦ by have := congrFun (congrFun h 0) 0; simp at this,
    fun k h ↦ by fin_cases k; have := congrFun h 0; simp at this,
    hrcg, hinj, hgrad⟩

/-- Erratum 3 (`bare_jrnl.tex:709-711`, Remark 1): explicit non-repeating `IsRCGTrajectory` with
`c₁ = 1 / 10000` and `c₂ = 1 / 10` converging to `x_star = (![-1], !![1; 0]) ∈ M_θ × M_W` with
`prodNorm (riemannianGradL ... (xSeq i)) → 0` (hence `liminf = 0`), yet every neighborhood of
`x_star` on `M_θ × M_W` contains a point with strictly smaller Lagrangian value (so `x_star` is a
strict saddle, not a local minimizer). -/
theorem remark1_not_local_minimizer_counterexample :
    ∃ (d : Fin 1 → Fin 2 → ℂ) (G : Matrix (Fin 2) (Fin 1) ℂ) (u : Fin 1 → Fin 1 → ℂ)
      (σSq rMin p lmbd : Fin 1 → ℝ)
      (xSeq DSeq : ℕ → (Fin 1 → ℂ) × Matrix (Fin 2) (Fin 1) ℂ) (αSeq : ℕ → ℝ)
      (x_star : (Fin 1 → ℂ) × Matrix (Fin 2) (Fin 1) ℂ),
      (∀ k : Fin 1, 0 < σSq k ∧ 0 < rMin k ∧ 0 < p k ∧ 0 < lmbd k) ∧
      (∀ k : Fin 1, d k ≠ 0) ∧ G ≠ 0 ∧ (∀ k : Fin 1, u k ≠ 0) ∧
      IsRCGTrajectory d G u σSq rMin p lmbd (1 / 10000) (1 / 10) xSeq DSeq αSeq ∧
      (∀ i j : ℕ, i ≠ j → xSeq i ≠ xSeq j) ∧
      (∀ i : ℕ, riemannianGradL d G u rMin p lmbd (xSeq i) ≠ 0) ∧
      Filter.Tendsto xSeq Filter.atTop (𝓝 x_star) ∧
      Filter.Tendsto (fun i ↦ prodNorm (riemannianGradL d G u rMin p lmbd (xSeq i)))
        Filter.atTop (𝓝 0) ∧
      x_star ∈ ComplexCircleManifold 1 ×ˢ ComplexObliqueManifold 2 1 ∧
      ∀ ε > 0, ∃ y ∈ ComplexCircleManifold 1 ×ˢ ComplexObliqueManifold 2 1,
        dist y x_star < ε ∧
          risLagrangianProd d G u σSq rMin p lmbd y <
            risLagrangianProd d G u σSq rMin p lmbd x_star := by
  let d : Fin 1 → Fin 2 → ℂ := ![![2, 0]]
  let G : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
  let u : Fin 1 → Fin 1 → ℂ := ![![1]]
  let r : Fin 1 → ℝ := ![1]
  let x_star : (Fin 1 → ℂ) × Matrix (Fin 2) (Fin 1) ℂ := (![-1], Matrix.of ![![1], ![0]])
  obtain ⟨hrcg, hinj, hgrad, hx_tend, hg_tend⟩ := rk_trajectory_props
  have hx_star_mem : x_star ∈ ComplexCircleManifold 1 ×ˢ ComplexObliqueManifold 2 1 := by
    refine ⟨(mem_complexCircleManifold_iff _).mpr fun n ↦ by fin_cases n; simp [x_star],
      (mem_complexObliqueManifold_iff _).mpr fun k ↦
        by fin_cases k; simp [x_star, Fin.sum_univ_two]⟩
  have hnot_min : ∀ ε > 0, ∃ y ∈ ComplexCircleManifold 1 ×ˢ ComplexObliqueManifold 2 1,
      dist y x_star < ε ∧
        risLagrangianProd d G u r r r r y <
          risLagrangianProd d G u r r r r x_star := by
    intro ε hε
    let δ : ℝ := min (ε / 2) 1
    have hδ_pos : 0 < δ := lt_min (by linarith) zero_lt_one
    have hδ_le1 : δ ≤ 1 := min_le_right _ _
    have hδ_lt : δ < ε := (min_le_left _ _).trans_lt (by linarith)
    let θδ : Fin 1 → ℂ := ![Complex.exp (Complex.I * ((Real.pi + δ : ℝ) : ℂ))]
    let y : (Fin 1 → ℂ) × Matrix (Fin 2) (Fin 1) ℂ := (θδ, Matrix.of ![![1], ![0]])
    have hθδ_eq : θδ 0 = -Complex.exp ((δ : ℂ) * Complex.I) := by
      simp only [θδ, Matrix.cons_val_zero, Complex.ofReal_add, mul_add, Complex.exp_add,
        mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I, mul_comm Complex.I (δ : ℂ)]
      ring
    have hy_mem : y ∈ ComplexCircleManifold 1 ×ˢ ComplexObliqueManifold 2 1 := by
      refine ⟨(mem_complexCircleManifold_iff _).mpr fun n ↦ ?_, hx_star_mem.2⟩
      obtain rfl := Fin.eq_zero n
      change ‖θδ 0‖ = 1
      rw [hθδ_eq, norm_neg, Complex.norm_exp_ofReal_mul_I]
    have hy_dist : dist y x_star < ε := by
      have hfst : dist θδ (![-1] : Fin 1 → ℂ) ≤ δ := by
        have hnorm_sq : ‖θδ 0 - (-1 : ℂ)‖ ^ 2 ≤ δ ^ 2 := by
          rw [hθδ_eq, sub_neg_eq_add, ← Complex.normSq_eq_norm_sq]
          have h1 : Complex.normSq (-Complex.exp ((δ : ℂ) * Complex.I) + 1) =
              (1 - Real.cos δ) ^ 2 + (-Real.sin δ) ^ 2 := by
            rw [Complex.normSq_apply]
            simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring
          have hcos := Real.one_sub_sq_div_two_le_cos (x := δ)
          have hcs := Real.cos_sq_add_sin_sq δ
          have h2 : (1 - Real.cos δ) ^ 2 + (-Real.sin δ) ^ 2 = 2 - 2 * Real.cos δ := by
            linear_combination hcs
          linarith [h1, h2, hcos]
        have hnorm_le : ‖θδ 0 - (-1 : ℂ)‖ ≤ δ := le_of_sq_le_sq hnorm_sq hδ_pos.le
        exact (dist_pi_le_iff hδ_pos.le).mpr fun n ↦ by
          obtain rfl := Fin.eq_zero n
          rw [dist_eq_norm]
          exact hnorm_le
      have hsnd : dist (Matrix.of ![![(1 : ℂ)], ![0]]) (Matrix.of ![![(1 : ℂ)], ![0]]) = 0 :=
        dist_self _
      change max (dist θδ (![-1] : Fin 1 → ℂ))
        (dist (Matrix.of ![![(1 : ℂ)], ![0]]) (Matrix.of ![![(1 : ℂ)], ![0]])) < ε
      rw [hsnd, max_eq_left dist_nonneg]
      exact hfst.trans_lt hδ_lt
    have hy_w : Matrix.of ![![(1 : ℂ)], ![0]] = rkW 0 := by
      ext m k; obtain rfl := Fin.eq_zero k; fin_cases m <;> simp [rkW]
    have hy_val : risLagrangianProd d G u r r r r y = 4 * Real.cos δ - 4 := by
      have hy_eq : y = (![θδ 0], rkW 0) := by
        ext1
        · ext n; obtain rfl := Fin.eq_zero n; rfl
        · exact hy_w
      rw [hy_eq, rk_lagrangian_theta_eq (θδ 0) 0, Real.cos_zero, one_pow, one_mul, hθδ_eq]
      have hns : Complex.normSq (2 + -Complex.exp ((δ : ℂ) * Complex.I)) = 5 - 4 * Real.cos δ := by
        rw [Complex.normSq_apply]
        simp only [Complex.add_re, Complex.neg_re, Complex.exp_ofReal_mul_I_re, Complex.add_im,
          Complex.neg_im, Complex.exp_ofReal_mul_I_im]
        have hcs := Real.cos_sq_add_sin_sq δ
        norm_num; nlinarith [hcs]
      linarith [hns]
    have hx_val : risLagrangianProd d G u r r r r x_star = 0 := by
      have hx0 : x_star = (![-1], rkW 0) := by
        ext1
        · rfl
        · exact hy_w
      rw [hx0, rk_lagrangian_eq 0, Real.sin_zero, zero_pow (by norm_num)]
    have hcos_lt : Real.cos δ < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hδ_pos.le, by linarith [hδ_le1, Real.two_le_pi]⟩ hδ_pos
    exact ⟨y, hy_mem, hy_dist, by linarith [hy_val, hx_val, hcos_lt]⟩
  exact ⟨d, G, u, r, r, r, r, fun i ↦ (![-1], rkW (rkAngle i)),
    fun i ↦ (0, -(rkSSeq i) • rkEPerp (rkAngle i)),
    fun i ↦ Real.tan (rkAngle i - rkAngle (i + 1)) / rkSSeq i, x_star,
    fun k ↦ by fin_cases k; norm_num [r],
    fun k h ↦ by fin_cases k; have := congrFun h 0; simp [d] at this,
    fun h ↦ by have := congrFun (congrFun h 0) 0; simp [G] at this,
    fun k h ↦ by fin_cases k; have := congrFun h 0; simp [u] at this,
    hrcg, hinj, hgrad, hx_tend, hg_tend, hx_star_mem, hnot_min⟩

end Erratum3Remark1Saddle

end

end Papers.arxiv_2203_09090

