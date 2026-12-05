module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Ma, Yuguang Fang, Haixia Zhang,
   Shuaishuai Guo, Dongfeng Yuan, "Cooperative Beamforming Design for Multiple RIS-Assisted
   Communication Systems", arXiv:2209.15156 (v1), https://arxiv.org/abs/2209.15156. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15156.ChannelModel
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Counterexamples to Three Formulas in Section III of `arXiv:2209.15156v1`

Constructs explicit counterexamples on valid `MultiRISSystem` instances (satisfying every standing
assumption `0 < numRIS`, `0 ≤ maxPower`, and `0 < noisePower`) demonstrating three mathematical
discrepancies in `arXiv:2209.15156v1`:

1. `erratum_prop2_lamm_set_empty` (Section III.2, Proposition 2): When the transmit power budget
   `P_T` is strictly larger than the squared norm of the unconstrained maximizer `w_k(0)`, the
   equality-case set `{λ ≥ 0 : ∑_k ‖w_k(λ)‖² = P_T}` is empty, whereas `λ = 0` is power-feasible
   and achieves the global maximum of `f_{2.1b}(·, ξ)`.
2. `erratum_channelReformulation_conjugate_transpose` (Section III.3, channel reformulation):
   Defining `φ̄_l = [φ_l^H, ..., φ_l^H]` using conjugate transpose instead of plain transpose
   `φ_l^T` conjugates the phase shifts and disagrees with the equivalent channel `h_k^H` of
   Section II.B.
3. `erratum_prop3_uncontracted_update_decreases` (Section III.3, Proposition 3): Updating `φ_{l,n}`
   via the un-contracted coordinate formula `η_n = d_{l,n} - ∑_{j ≠ n} p_{n,j} φ̄_{l,j}^*` treats
   repeated occurrences of `φ_{l,n}` across the `L - l + 1` blocks of `φ̄_l` as independent
   variables and can strictly decrease the quadratic transform objective `f_{3.2b}`.

## Main declarations

- `prop2BeamformerCandidate`, `quadraticTransformBeamformingObj`, `erratum_prop2_lamm_set_empty`
- `erratum_channelReformulation_conjugate_transpose`
- `prop3QuadraticPhaseObj`, `prop3UncontractedElemUpdate`,
  `erratum_prop3_uncontracted_update_decreases`

## Source correspondence

- `arXiv:2209.15156v1`, Section III.2 (Proposition 2 and subproblem `(P2.1b)`) and Section III.3
  (equivalent channel reformulation, subproblem `(P3.2b)`, and Proposition 3).
-/

public section

namespace Papers.arxiv_2209_15156

open scoped BigOperators Matrix

/-- Candidate active beamformer `w_k(λ)` from Proposition 2 as a function of the
nonnegative power multiplier `λ`. -/
noncomputable def prop2BeamformerCandidate (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (ξ : Fin sys.numUsers → ℂ)
    (φ : PhaseConfig sys) (lam : ℝ) : BeamformingConfig sys :=
  fun k ↦
    let gramMat : Matrix (Fin sys.numAntennas) (Fin sys.numAntennas) ℂ :=
      (∑ i : Fin sys.numUsers,
        ((‖ξ i‖ ^ 2 : ℝ) : ℂ) •
          Matrix.of fun r c ↦ equivChannelVec sys φ i r * star (equivChannelVec sys φ i c)) +
      (lam : ℂ) • (1 : Matrix (Fin sys.numAntennas) (Fin sys.numAntennas) ℂ)
    WithLp.toLp 2
      ((((Real.sqrt (1 + α k) : ℝ) : ℂ) * ξ k) • gramMat⁻¹.mulVec (equivChannelVec sys φ k))

/-- Quadratic transform beamforming objective `f_{2.1b}(W, ξ)` from Section III.2. -/
noncomputable def quadraticTransformBeamformingObj (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (ξ : Fin sys.numUsers → ℂ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) : ℝ :=
  ∑ k : Fin sys.numUsers,
    Real.sqrt (1 + α k) *
      (star (ξ k) * (∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W k m) +
       star (∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W k m) * ξ k).re -
  ∑ k : Fin sys.numUsers,
    ‖ξ k‖ ^ 2 * totalReceivedPowerPlusNoise sys φ W k

/-- **Discrepancy 1 (Proposition 2, dual multiplier definition)**: When the power budget `P_T = 2`
exceeds the unconstrained optimal transmit power `‖w_0(0)‖² = 1`, the equality set
`{λ ≥ 0 : ∑_k ‖w_k(λ)‖² = P_T}` is empty, while `λ = 0` is power-feasible and achieves the
global unconstrained maximum of `f_{2.1b}(·, ξ)`. -/
theorem erratum_prop2_lamm_set_empty :
    ∃ (sys : MultiRISSystem) (φ : PhaseConfig sys)
      (α : Fin sys.numUsers → ℝ) (ξ : Fin sys.numUsers → ℂ),
      IsUnitModulusPhase sys φ ∧
      (∀ k, 0 ≤ α k) ∧
      {lam : ℝ | 0 ≤ lam ∧
        ∑ k : Fin sys.numUsers, ‖prop2BeamformerCandidate sys α ξ φ lam k‖ ^ 2 =
          sys.maxPower} = ∅ ∧
      IsPowerFeasible sys (prop2BeamformerCandidate sys α ξ φ 0) ∧
      ∀ W : BeamformingConfig sys,
        quadraticTransformBeamformingObj sys α ξ φ W ≤
          quadraticTransformBeamformingObj sys α ξ φ (prop2BeamformerCandidate sys α ξ φ 0) := by
  let sys : MultiRISSystem := {
    numRIS := 1, hRIS := by decide, numAntennas := 1, numUsers := 1,
    numElements := fun _ ↦ 1, bsToFirstRIS := 1,
    interRIS := fun _ hl ↦ absurd hl (by omega), risToUser := fun _ _ _ ↦ 1,
    maxPower := 2, maxPower_nonneg := by norm_num,
    noisePower := 1, noisePower_pos := by norm_num
  }
  let φ : PhaseConfig sys := fun _ _ ↦ 1
  let α : Fin sys.numUsers → ℝ := fun _ ↦ 0
  let ξ : Fin sys.numUsers → ℂ := fun _ ↦ 1
  have hch : equivChannelRow sys φ 0 0 = 1 := by
    simp [equivChannelRow_def, Matrix.vecMul, dotProduct, Matrix.mul_apply, sys, φ]
  have hcand : ∀ lam : ℝ, 0 ≤ lam →
      prop2BeamformerCandidate sys α ξ φ lam 0 0 = ((1 + (lam : ℂ))⁻¹) := by
    intro lam _
    have hmat :
        ((∑ i : Fin sys.numUsers,
          ((‖ξ i‖ ^ 2 : ℝ) : ℂ) •
            Matrix.of fun r c ↦ equivChannelVec sys φ i r * star (equivChannelVec sys φ i c)) +
        (lam : ℂ) • (1 : Matrix (Fin sys.numAntennas) (Fin sys.numAntennas) ℂ)) =
          (1 + (lam : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext r c
      fin_cases r; fin_cases c
      simp [sys, ξ, hch]
    dsimp only [prop2BeamformerCandidate]
    rw [hmat, Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one]
    simp [sys, α, ξ, hch, Matrix.mulVec, dotProduct]
  have hnorm_cand : ∀ lam : ℝ, 0 ≤ lam →
      ‖prop2BeamformerCandidate sys α ξ φ lam 0‖ ^ 2 = (1 / (1 + lam)) ^ 2 := by
    intro lam hlam
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    dsimp only [sys]
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hcand lam hlam]
    have hcast : (1 + (lam : ℂ)) = ((1 + lam : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith), one_div]
  refine ⟨sys, φ, α, ξ, (isUnitModulusPhase_def sys φ).mpr fun _ _ ↦ by simp [φ],
    fun _ ↦ le_rfl, ?_, ?_, ?_⟩
  · ext lam
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hlam heq
    dsimp only [sys] at heq
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hnorm_cand lam hlam] at heq
    have h1 : 1 / (1 + lam) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h0 : 0 ≤ 1 / (1 + lam) := div_nonneg zero_le_one (by linarith)
    nlinarith
  · rw [isPowerFeasible_def]
    dsimp only [sys]
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hnorm_cand 0 le_rfl]
    norm_num
  · intro W
    have hobj : ∀ W' : BeamformingConfig sys,
        quadraticTransformBeamformingObj sys α ξ φ W' =
          -((W' 0 0).re - 1) ^ 2 - (W' 0 0).im ^ 2 := by
      intro W'
      simp only [quadraticTransformBeamformingObj, totalReceivedPowerPlusNoise_def,
        signalPower_def, α, ξ, add_zero, Real.sqrt_one, one_mul, star_one, norm_one, one_pow,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      rw [hch]
      simp only [one_mul, Complex.add_re, Complex.star_def,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Fin.isValue, mul_one, Complex.conj_re]
      dsimp only [sys]
      ring
    rw [hobj W, hobj (prop2BeamformerCandidate sys α ξ φ 0), hcand 0 le_rfl]
    norm_num
    nlinarith [sq_nonneg ((W 0 0).re - 1), sq_nonneg (W 0 0).im]

/-- **Discrepancy 2 (Section III.3 channel reformulation)**: Writing `φ̄_l = [φ_l^H, ..., φ_l^H]`
with conjugate transpose instead of plain transpose `φ_l^T` conjugates the phase shifts, yielding
`-I` instead of the true equivalent channel `I` when `φ_{0,0} = I`. -/
theorem erratum_channelReformulation_conjugate_transpose :
    ∃ (sys : MultiRISSystem) (φ : PhaseConfig sys)
      (hUsers : 0 < sys.numUsers) (hAnt : 0 < sys.numAntennas)
      (hElem : 0 < sys.numElements ⟨0, sys.hRIS⟩),
      IsUnitModulusPhase sys φ ∧
      equivChannelRow sys φ ⟨0, hUsers⟩ ⟨0, hAnt⟩ = Complex.I ∧
      star (φ ⟨0, sys.hRIS⟩ ⟨0, hElem⟩) *
        (sys.risToUser ⟨0, sys.hRIS⟩ ⟨0, hUsers⟩ ⟨0, hElem⟩ *
          sys.bsToFirstRIS ⟨0, hElem⟩ ⟨0, hAnt⟩) + 0 = -Complex.I ∧
      star (φ ⟨0, sys.hRIS⟩ ⟨0, hElem⟩) *
        (sys.risToUser ⟨0, sys.hRIS⟩ ⟨0, hUsers⟩ ⟨0, hElem⟩ *
          sys.bsToFirstRIS ⟨0, hElem⟩ ⟨0, hAnt⟩) + 0 ≠
        equivChannelRow sys φ ⟨0, hUsers⟩ ⟨0, hAnt⟩ := by
  let sys : MultiRISSystem := {
    numRIS := 1, hRIS := by decide, numAntennas := 1, numUsers := 1,
    numElements := fun _ ↦ 1, bsToFirstRIS := 1,
    interRIS := fun _ hl ↦ absurd hl (by omega), risToUser := fun _ _ _ ↦ 1,
    maxPower := 1, maxPower_nonneg := by norm_num,
    noisePower := 1, noisePower_pos := by norm_num
  }
  let φ : PhaseConfig sys := fun _ _ ↦ Complex.I
  have heq : equivChannelRow sys φ ⟨0, by decide⟩ ⟨0, by decide⟩ = Complex.I := by
    simp [equivChannelRow_def, Matrix.vecMul, dotProduct, Matrix.mul_apply, sys, φ]
  refine ⟨sys, φ, by decide, by decide, by decide,
    (isUnitModulusPhase_def sys φ).mpr fun _ _ ↦ by simp [φ], heq, by simp [sys, φ], ?_⟩
  rw [heq]
  simp only [sys, φ, Complex.star_def, Complex.conj_I, one_mul, add_zero, ne_eq]
  intro h
  have him := congrArg Complex.im h
  simp at him
  norm_num at him

/-- Quadratic transform phase objective `f_{3.2b}(φ, ε)` from Section III.3. -/
noncomputable def prop3QuadraticPhaseObj (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (ε : Fin sys.numUsers → ℂ)
    (φ : PhaseConfig sys) (W : BeamformingConfig sys) : ℝ :=
  ∑ k : Fin sys.numUsers,
    Real.sqrt (1 + α k) *
      (star (ε k) * (∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W k m) +
       star (∑ m : Fin sys.numAntennas, equivChannelRow sys φ k m * W k m) * ε k).re -
  ∑ k : Fin sys.numUsers,
    ‖ε k‖ ^ 2 * totalReceivedPowerPlusNoise sys φ W k

private def prop3PrefixMatrix (sys : MultiRISSystem) (φ : PhaseConfig sys) :
    ∀ (l : ℕ) (hl : l < sys.numRIS),
      Matrix (Fin (sys.numElements ⟨l, hl⟩)) (Fin sys.numAntennas) ℂ
  | 0, _ => sys.bsToFirstRIS
  | l + 1, hl => sys.interRIS l hl * hopChainMatrix sys φ l (Nat.lt_of_succ_lt hl)

private def prop3BlockRow (sys : MultiRISSystem) (φ : PhaseConfig sys)
    (l : Fin sys.numRIS) :
    ∀ (r : ℕ) (_ : l.1 + r < sys.numRIS) (_ : Fin sys.numUsers),
      Fin (sys.numElements l) → ℂ
  | 0, _, k => sys.risToUser l k
  | r + 1, hlr, k => fun m ↦
      let l' : Fin sys.numRIS := ⟨l.1 + 1, by omega⟩
      let hlr' : l'.1 + r < sys.numRIS := by dsimp [l']; omega
      ∑ q : Fin (sys.numElements l'),
        prop3BlockRow sys φ l' r hlr' k q * (φ l' q * sys.interRIS l.1 l'.2 q m)

/-- Un-contracted element-wise update `φ_{l,n}^{op} = exp(-j ∠ η_n)` from Proposition 3,
where `η_n = d_{l,n} - ∑_{j ≠ n} p_{n,j} φ̄_{l,j}^*` sums over all other entries of the
replicated vector `φ̄_l ∈ ℂ^{(L - l) × N_l}` without contracting repeated copies of
`φ_{l,n}`. -/
noncomputable def prop3UncontractedElemUpdate (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (ε : Fin sys.numUsers → ℂ)
    (W : BeamformingConfig sys) (φ : PhaseConfig sys)
    (l : Fin sys.numRIS) (n : Fin (sys.numElements l)) : ℂ :=
  let J := Fin (sys.numRIS - l.1) × Fin (sys.numElements l)
  let blockA (k : Fin sys.numUsers) (idx : J) (a : Fin sys.numAntennas) : ℂ :=
    have hlr : l.1 + idx.1.1 < sys.numRIS := by omega
    prop3BlockRow sys φ l idx.1.1 hlr k idx.2 *
      prop3PrefixMatrix sys φ l.1 l.2 idx.2 a
  let bRow (k : Fin sys.numUsers) (a : Fin sys.numAntennas) : ℂ :=
    ∑ j ∈ Finset.univ.filter (fun j : Fin sys.numRIS ↦ j.1 < l.1),
      Matrix.vecMul (sys.risToUser j k) (hopChainMatrix sys φ j.1 j.2) a
  let zVec (k : Fin sys.numUsers) (idx : J) : ℂ :=
    ∑ a : Fin sys.numAntennas, blockA k idx a * W k a
  let cVal (k : Fin sys.numUsers) : ℂ :=
    ∑ a : Fin sys.numAntennas, bRow k a * W k a
  let pMat (idx₁ idx₂ : J) : ℂ :=
    ∑ k : Fin sys.numUsers, ((‖ε k‖ ^ 2 : ℝ) : ℂ) *
      ∑ i : Fin sys.numUsers, zVec i idx₁ * star (zVec i idx₂)
  let dVec (idx : J) : ℂ :=
    ∑ k : Fin sys.numUsers, ((Real.sqrt (1 + α k) : ℝ) : ℂ) * star (ε k) * zVec k idx -
      ∑ k : Fin sys.numUsers, ((‖ε k‖ ^ 2 : ℝ) : ℂ) *
        ∑ i : Fin sys.numUsers, zVec i idx * star (cVal i)
  let idx₀ : J := (⟨0, Nat.sub_pos_of_lt l.2⟩, n)
  let eta : ℂ :=
    dVec idx₀ - ∑ j ∈ Finset.univ.erase idx₀, pMat idx₀ j * star (φ l j.2)
  Complex.exp (-Complex.I * (Complex.arg eta : ℂ))

private lemma norm_exp_neg_I_mul_arg (z : ℂ) :
    ‖Complex.exp (-Complex.I * (Complex.arg z : ℂ))‖ = 1 := by
  have h : -Complex.I * (Complex.arg z : ℂ) = ((-Complex.arg z : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma exp_neg_I_mul_arg_eq_star_div_norm {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (-Complex.I * (Complex.arg z : ℂ)) = star z / (‖z‖ : ℂ) := by
  have hpolar := congrArg star (Complex.norm_mul_exp_arg_mul_I z)
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
    map_mul, Complex.conj_I] at hpolar
  have hexp : Complex.exp ((Complex.arg z : ℂ) * -Complex.I) =
      Complex.exp (-Complex.I * (Complex.arg z : ℂ)) := by ring_nf
  rw [hexp] at hpolar
  have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  apply mul_left_cancel₀ hnorm
  rw [mul_comm, hpolar, mul_div_cancel₀ _ hnorm, Complex.star_def]

/-- **Discrepancy 3 (Proposition 3, un-contracted phase update)**: On a 2-RIS single-antenna
single-user system with `g_{0,0} = [1]`, `g_{1,0} = [-2]`, `W 0 = [1]`, `α 0 = 0`, `ε 0 = 1`,
starting from the unit-modulus phase `φ_{0,0} = I, φ_{1,0} = 1` (objective `-2`), the
un-contracted update of Proposition 3 produces `φ_{0,0}^{op} = (1 + 2I) / √5`, strictly decreasing
`f_{3.2b}` to `-2 - 2 / √5 < -2`. -/
theorem erratum_prop3_uncontracted_update_decreases :
    ∃ (sys : MultiRISSystem) (W : BeamformingConfig sys)
      (α : Fin sys.numUsers → ℝ) (ε : Fin sys.numUsers → ℂ)
      (φInit φUpdated : PhaseConfig sys)
      (hElem : 0 < sys.numElements ⟨0, sys.hRIS⟩),
      IsPowerFeasible sys W ∧
      IsUnitModulusPhase sys φInit ∧
      IsUnitModulusPhase sys φUpdated ∧
      φUpdated ⟨0, sys.hRIS⟩ ⟨0, hElem⟩ =
        prop3UncontractedElemUpdate sys α ε W φInit ⟨0, sys.hRIS⟩ ⟨0, hElem⟩ ∧
      (∀ (l : Fin sys.numRIS) (n : Fin (sys.numElements l)),
        l ≠ ⟨0, sys.hRIS⟩ → φUpdated l n = φInit l n) ∧
      prop3QuadraticPhaseObj sys α ε φUpdated W < prop3QuadraticPhaseObj sys α ε φInit W := by
  let sys : MultiRISSystem := {
    numRIS := 2, hRIS := by decide, numAntennas := 1, numUsers := 1,
    numElements := fun _ ↦ 1, bsToFirstRIS := 1, interRIS := fun _ _ ↦ 1,
    risToUser := fun l _ _ ↦ if l.1 = 0 then (1 : ℂ) else (-2 : ℂ),
    maxPower := 1, maxPower_nonneg := by norm_num,
    noisePower := 1, noisePower_pos := by norm_num
  }
  let W : BeamformingConfig sys := fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℂ))
  let α : Fin sys.numUsers → ℝ := fun _ ↦ 0
  let ε : Fin sys.numUsers → ℂ := fun _ ↦ 1
  let φInit : PhaseConfig sys := fun l _ ↦ if l.1 = 0 then Complex.I else 1
  let ψNew : ℂ := prop3UncontractedElemUpdate sys α ε W φInit ⟨0, sys.hRIS⟩ ⟨0, by decide⟩
  let φUpdated : PhaseConfig sys := fun l _ ↦ if l.1 = 0 then ψNew else 1
  have hpsi : ψNew = (1 + 2 * Complex.I) / (Real.sqrt 5 : ℂ) := by
    have hpsi_eq : ψNew = Complex.exp (-Complex.I * (Complex.arg (1 - 2 * Complex.I) : ℂ)) := by
      dsimp only [ψNew, prop3UncontractedElemUpdate, sys]
      have herase :
          (Finset.univ.erase ((⟨0, by decide⟩, ⟨0, by decide⟩) :
            Fin (2 - 0) × Fin 1)) =
          {((⟨1, by decide⟩, ⟨0, by decide⟩) : Fin (2 - 0) × Fin 1)} := by
        ext p
        rcases p with ⟨a, b⟩
        fin_cases a <;> fin_cases b <;> simp
      rw [herase, Finset.sum_singleton]
      congr 2
      simp [α, ε, φInit, W, prop3BlockRow, prop3PrefixMatrix, Matrix.one_apply]
    have hne : (1 - 2 * Complex.I : ℂ) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp at him
    have hnorm5 : ‖(1 - 2 * Complex.I : ℂ)‖ = Real.sqrt 5 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      norm_num
    rw [hpsi_eq, exp_neg_I_mul_arg_eq_star_div_norm hne, hnorm5]
    simp
  have hch_eval : ∀ ψ : ℂ,
      equivChannelRow sys (fun l _ ↦ if l.1 = 0 then ψ else 1) 0 0 = -ψ := by
    intro ψ
    simp only [equivChannelRow_def, Finset.sum_apply, sys]
    rw [Fin.sum_univ_two]
    simp [Matrix.vecMul, dotProduct, Matrix.mul_apply]
    ring
  have hobj_eval : ∀ ψ : ℂ,
      prop3QuadraticPhaseObj sys α ε (fun l _ ↦ if l.1 = 0 then ψ else 1) W =
        -2 * ψ.re - ‖ψ‖ ^ 2 - 1 := by
    intro ψ
    simp only [prop3QuadraticPhaseObj, totalReceivedPowerPlusNoise_def, signalPower_def,
      α, ε, W, add_zero, Real.sqrt_one, one_mul, star_one, mul_one, norm_one, one_pow,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [hch_eval ψ]
    simp only [norm_neg, Complex.add_re, Complex.neg_re, Complex.star_def, Complex.conj_re]
    dsimp only [sys]
    ring
  refine ⟨sys, W, α, ε, φInit, φUpdated, by decide, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · rw [isPowerFeasible_def]
    dsimp only [sys]
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    dsimp only [sys]
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    simp [W]
  · rw [isUnitModulusPhase_def]
    intro l n; fin_cases l <;> simp [φInit]
  · rw [isUnitModulusPhase_def]
    intro l n
    fin_cases l
    · simp only [φUpdated, ↓reduceIte]
      exact norm_exp_neg_I_mul_arg _
    · simp [φUpdated]
  · intro l n hne
    fin_cases l
    · exact absurd rfl hne
    · simp [φUpdated, φInit]
  · have hinit : prop3QuadraticPhaseObj sys α ε φInit W = -2 := by
      rw [hobj_eval Complex.I]
      simp
      norm_num
    have hre_psi : ψNew.re = 1 / Real.sqrt 5 := by
      rw [hpsi, Complex.div_ofReal_re]
      simp
    have hupd : prop3QuadraticPhaseObj sys α ε φUpdated W = -2 - 2 / Real.sqrt 5 := by
      rw [hobj_eval ψNew, show ‖ψNew‖ = 1 from norm_exp_neg_I_mul_arg _, hre_psi]
      ring
    rw [hinit, hupd]
    have hpos : 0 < 2 / Real.sqrt 5 := div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
    linarith

end Papers.arxiv_2209_15156
