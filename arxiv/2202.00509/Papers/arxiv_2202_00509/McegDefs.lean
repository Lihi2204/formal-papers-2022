module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luo Luo, Haishan Ye, "Decentralized
   Stochastic Variance Reduced Extragradient Method", arXiv:2202.00509v1,
   https://arxiv.org/abs/2202.00509v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00509.Defs

/-!
# Multi-Consensus Extragradient (`MC-EG`) Iterates and Consensus Lemmas

Formalization of Algorithm 3 (`MC-EG`, `\label{alg:deg}`) parameterized by a generic local step
map `P`, mean conservation laws, constrained mean feasibility, and the Appendix D consensus error
lemmas (`lem:diff-z12b`, `lem:errs12b`, `lem:diff-z11b`, `lem:err-sb`) for Luo and Ye,
"Decentralized Stochastic Variance Reduced Extragradient Method" (`arXiv:2202.00509`).

## Main declarations

* **Algorithm 3 (`MC-EG`) iterates and complexity metrics**:
  `mcegPair`, `mcegZ`, `mcegS`, `mcegZHalf`, `mcegSHalf`, `mcegMeanZ`, `mcegMeanS`,
  `mcegMeanZHalf`, `mcegMeanSHalf`, `mcegErrVecSq`, `mcegDeltaHat`, `mcegSfoCallsPerAgent`,
  `mcegCommRounds`.
* **Mean conservation, constrained feasibility, and Appendix D consensus lemmas**:
  `mcegMeanS_eq_agentMean_aggSaddleGrad`, `mcegMeanSHalf_eq_agentMean_aggSaddleGrad`,
  `norm_agentMean_aggSaddleGrad_sub_globalSaddleGrad_sq_le`, `mcegMeanZHalf_id`, `mcegMeanZ_id`,
  `mcegMeanZ_mem_projZ`, `mcegMeanZHalf_mem_projZ`, `norm_fastMix_tracker_sub_replicateLp_le`,
  `norm_sub_le_consensus_add_mean`, `lem_diff_z12b`, `lem_errs12b`, `lem_diff_z11b`,
  `lem_err_sb`.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2202_00509

/-! ### 1. Multi-Consensus Extragradient (`MC-EG`) Iterates and Complexity Quantities -/

section AlgorithmDefs

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {m n : ℕ}

/-- Pair-state recurrence `(vz_t, vs_t)` for Algorithm 3 (`MC-EG`) parameterized by a generic
local step map `P : ZPoint E₁ E₂ → ZPoint E₁ E₂`. -/
noncomputable def mcegPair (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) :
    ℕ → (PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂) × (PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂)
  | 0 =>
    let vz₀ : PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂ := replicateLp z₀
    (vz₀, fastMix W K₀ (aggSaddleGrad gx gy vz₀))
  | t + 1 =>
    let p := mcegPair P gx gy W η K₀ K z₀ t
    let vz := p.1
    let vs := p.2
    let vz_half := fastMix W K (WithLp.toLp 2 fun i ↦ P (vz i - η • vs i))
    let vs_half := fastMix W K (vs + aggSaddleGrad gx gy vz_half - aggSaddleGrad gx gy vz)
    let vz_next := fastMix W K (WithLp.toLp 2 fun i ↦ P (vz i - η • vs_half i))
    let vs_next := fastMix W K (vs + aggSaddleGrad gx gy vz_next - aggSaddleGrad gx gy vz)
    (vz_next, vs_next)

@[simp]
theorem mcegPair_zero (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) :
    mcegPair P gx gy W η K₀ K z₀ 0 =
      (replicateLp z₀, fastMix W K₀ (aggSaddleGrad gx gy (replicateLp z₀))) := by rfl

@[simp]
theorem mcegPair_succ (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    mcegPair P gx gy W η K₀ K z₀ (t + 1) =
      (let vz := (mcegPair P gx gy W η K₀ K z₀ t).1
       let vs := (mcegPair P gx gy W η K₀ K z₀ t).2
       let vz_half := fastMix W K (WithLp.toLp 2 fun i ↦ P (vz i - η • vs i))
       let vs_half := fastMix W K (vs + aggSaddleGrad gx gy vz_half - aggSaddleGrad gx gy vz)
       let vz_next := fastMix W K (WithLp.toLp 2 fun i ↦ P (vz i - η • vs_half i))
       let vs_next := fastMix W K (vs + aggSaddleGrad gx gy vz_next - aggSaddleGrad gx gy vz)
       (vz_next, vs_next)) := by rfl

/-- Aggregate primal-dual iterate `vz_t` of Algorithm 3 (`MC-EG`). -/
noncomputable def mcegZ (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂ := (mcegPair P gx gy W η K₀ K z₀ t).1

theorem mcegZ_def (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    mcegZ P gx gy W η K₀ K z₀ t = (mcegPair P gx gy W η K₀ K z₀ t).1 := by rfl

/-- Aggregate gradient-tracking iterate `vs_t` of Algorithm 3 (`MC-EG`). -/
noncomputable def mcegS (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂ := (mcegPair P gx gy W η K₀ K z₀ t).2

theorem mcegS_def (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    mcegS P gx gy W η K₀ K z₀ t = (mcegPair P gx gy W η K₀ K z₀ t).2 := by rfl

/-- Extragradient midpoint iterate `vz_{t+1/2}` of Algorithm 3 (`MC-EG`). -/
noncomputable def mcegZHalf (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂ :=
  fastMix W K
    (WithLp.toLp 2 fun i ↦
      P (mcegZ P gx gy W η K₀ K z₀ t i - η • mcegS P gx gy W η K₀ K z₀ t i))

theorem mcegZHalf_def (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    mcegZHalf P gx gy W η K₀ K z₀ t =
      fastMix W K
        (WithLp.toLp 2 fun i ↦
          P (mcegZ P gx gy W η K₀ K z₀ t i - η • mcegS P gx gy W η K₀ K z₀ t i)) := by rfl

/-- Extragradient midpoint tracker `vs_{t+1/2}` of Algorithm 3 (`MC-EG`). -/
noncomputable def mcegSHalf (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂ :=
  fastMix W K
    (mcegS P gx gy W η K₀ K z₀ t +
      aggSaddleGrad gx gy (mcegZHalf P gx gy W η K₀ K z₀ t) -
      aggSaddleGrad gx gy (mcegZ P gx gy W η K₀ K z₀ t))

theorem mcegSHalf_def (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    mcegSHalf P gx gy W η K₀ K z₀ t =
      fastMix W K
        (mcegS P gx gy W η K₀ K z₀ t +
          aggSaddleGrad gx gy (mcegZHalf P gx gy W η K₀ K z₀ t) -
          aggSaddleGrad gx gy (mcegZ P gx gy W η K₀ K z₀ t)) := by rfl

@[simp]
theorem mcegZ_zero (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) :
    mcegZ P gx gy W η K₀ K z₀ 0 = replicateLp z₀ := by rfl

@[simp]
theorem mcegZ_succ (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    mcegZ P gx gy W η K₀ K z₀ (t + 1) =
      fastMix W K
        (WithLp.toLp 2 fun i ↦
          P (mcegZ P gx gy W η K₀ K z₀ t i - η • mcegSHalf P gx gy W η K₀ K z₀ t i)) := by rfl

@[simp]
theorem mcegS_zero (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) :
    mcegS P gx gy W η K₀ K z₀ 0 = fastMix W K₀ (aggSaddleGrad gx gy (replicateLp z₀)) := by rfl

@[simp]
theorem mcegS_succ (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    mcegS P gx gy W η K₀ K z₀ (t + 1) =
      fastMix W K
        (mcegS P gx gy W η K₀ K z₀ t +
          aggSaddleGrad gx gy (mcegZ P gx gy W η K₀ K z₀ (t + 1)) -
          aggSaddleGrad gx gy (mcegZ P gx gy W η K₀ K z₀ t)) := by rfl

/-- Agent mean `bz_t = m⁻¹ ∑ i, vz_t(i)` of `mcegZ`. -/
noncomputable def mcegMeanZ (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    ZPoint E₁ E₂ := Matrix.agentMean (mcegZ P gx gy W η K₀ K z₀ t)

theorem mcegMeanZ_def (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    mcegMeanZ P gx gy W η K₀ K z₀ t = Matrix.agentMean (mcegZ P gx gy W η K₀ K z₀ t) := by rfl

@[simp]
theorem mcegMeanZ_zero (hm : 0 < m) (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) :
    mcegMeanZ P gx gy W η K₀ K z₀ 0 = z₀ := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [mcegMeanZ_def, mcegZ_zero, agentMean_replicateLp]

/-- Agent mean `bs_t = m⁻¹ ∑ i, vs_t(i)` of `mcegS`. -/
noncomputable def mcegMeanS (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    ZPoint E₁ E₂ := Matrix.agentMean (mcegS P gx gy W η K₀ K z₀ t)

theorem mcegMeanS_def (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    mcegMeanS P gx gy W η K₀ K z₀ t = Matrix.agentMean (mcegS P gx gy W η K₀ K z₀ t) := by rfl

/-- Agent mean `bz_{t+1/2} = m⁻¹ ∑ i, vz_{t+1/2}(i)` of `mcegZHalf`. -/
noncomputable def mcegMeanZHalf (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    ZPoint E₁ E₂ := Matrix.agentMean (mcegZHalf P gx gy W η K₀ K z₀ t)

theorem mcegMeanZHalf_def (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    mcegMeanZHalf P gx gy W η K₀ K z₀ t =
      Matrix.agentMean (mcegZHalf P gx gy W η K₀ K z₀ t) := by rfl

/-- Agent mean `bs_{t+1/2} = m⁻¹ ∑ i, vs_{t+1/2}(i)` of `mcegSHalf`. -/
noncomputable def mcegMeanSHalf (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    ZPoint E₁ E₂ := Matrix.agentMean (mcegSHalf P gx gy W η K₀ K z₀ t)

theorem mcegMeanSHalf_def (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    mcegMeanSHalf P gx gy W η K₀ K z₀ t =
      Matrix.agentMean (mcegSHalf P gx gy W η K₀ K z₀ t) := by rfl

/-- Total squared consensus error `vone^T hr_t^2 = ‖vz_t - v1 bz_t‖^2 + η^2 ‖vs_t - v1 bs_t‖^2`. -/
noncomputable def mcegErrVecSq (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) : ℝ :=
  ‖mcegZ P gx gy W η K₀ K z₀ t - replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ t)‖ ^ 2 +
    η ^ 2 * ‖mcegS P gx gy W η K₀ K z₀ t - replicateLp (mcegMeanS P gx gy W η K₀ K z₀ t)‖ ^ 2

theorem mcegErrVecSq_def (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    mcegErrVecSq P gx gy W η K₀ K z₀ t =
      ‖mcegZ P gx gy W η K₀ K z₀ t - replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ t)‖ ^ 2 +
        η ^ 2 *
          ‖mcegS P gx gy W η K₀ K z₀ t -
            replicateLp (mcegMeanS P gx gy W η K₀ K z₀ t)‖ ^ 2 := by rfl

/-- Squared mean-step increment `hdelta_t = ‖bz_{t+1} - bz_{t+1/2}‖^2 + ‖bz_{t+1/2} - bz_t‖^2`. -/
noncomputable def mcegDeltaHat (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) : ℝ :=
  ‖mcegMeanZ P gx gy W η K₀ K z₀ (t + 1) - mcegMeanZHalf P gx gy W η K₀ K z₀ t‖ ^ 2 +
    ‖mcegMeanZHalf P gx gy W η K₀ K z₀ t - mcegMeanZ P gx gy W η K₀ K z₀ t‖ ^ 2

theorem mcegDeltaHat_def (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    mcegDeltaHat P gx gy W η K₀ K z₀ t =
      ‖mcegMeanZ P gx gy W η K₀ K z₀ (t + 1) - mcegMeanZHalf P gx gy W η K₀ K z₀ t‖ ^ 2 +
        ‖mcegMeanZHalf P gx gy W η K₀ K z₀ t - mcegMeanZ P gx gy W η K₀ K z₀ t‖ ^ 2 := by rfl

/-- Number of SFO calls per agent after `T` iterations of `MC-EG`: `n * (1 + 2 * T)`. -/
def mcegSfoCallsPerAgent (n T : ℕ) : ℕ := n * (1 + 2 * T)

theorem mcegSfoCallsPerAgent_def (n T : ℕ) : mcegSfoCallsPerAgent n T = n * (1 + 2 * T) := by rfl

/-- Total number of gossip communication rounds after `T` iterations of `MC-EG`:
`K₀ + 4 * K * T`. -/
def mcegCommRounds (K₀ K T : ℕ) : ℕ := K₀ + 4 * K * T

theorem mcegCommRounds_def (K₀ K T : ℕ) : mcegCommRounds K₀ K T = K₀ + 4 * K * T := by rfl

end AlgorithmDefs

/-! ### 2. Mean Conservation, Feasibility, and Appendix D Consensus Error Lemmas -/

section ConsensusAndMeanLemmas

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {m n : ℕ}

/-- Exact mean conservation of gradient tracking: for every `t : ℕ` and any map `P`,
`mcegMeanS ... t = Matrix.agentMean (aggSaddleGrad gx gy (mcegZ ... t))`. -/
theorem mcegMeanS_eq_agentMean_aggSaddleGrad (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W] (η : ℝ) (K₀ K : ℕ)
    (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    mcegMeanS P gx gy W η K₀ K z₀ t =
      Matrix.agentMean (aggSaddleGrad gx gy (mcegZ P gx gy W η K₀ K z₀ t)) := by
  induction t with
  | zero => rw [mcegMeanS_def, mcegS_zero, mcegZ_zero, agentMean_fastMix]
  | succ t ih =>
    rw [mcegMeanS_def, mcegS_succ, agentMean_fastMix, agentMean_sub, agentMean_add,
      ← mcegMeanS_def, ih]
    abel

/-- Exact mean conservation at the midpoint step: for every `t : ℕ` and any map `P`,
`mcegMeanSHalf ... t = Matrix.agentMean (aggSaddleGrad gx gy (mcegZHalf ... t))`. -/
theorem mcegMeanSHalf_eq_agentMean_aggSaddleGrad (P : ZPoint E₁ E₂ → ZPoint E₁ E₂)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W] (η : ℝ) (K₀ K : ℕ)
    (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    mcegMeanSHalf P gx gy W η K₀ K z₀ t =
      Matrix.agentMean (aggSaddleGrad gx gy (mcegZHalf P gx gy W η K₀ K z₀ t)) := by
  rw [mcegMeanSHalf_def, mcegSHalf_def, agentMean_fastMix, agentMean_sub, agentMean_add,
    ← mcegMeanS_def, mcegMeanS_eq_agentMean_aggSaddleGrad P gx gy W η K₀ K z₀ t]
  abel

/-- Gradient-averaging discrepancy bound (`lem:grad-avg` generalized to arbitrary aggregate `vz`):
`‖agentMean (aggSaddleGrad gx gy vz) - globalSaddleGrad gx gy (agentMean vz)‖ ^ 2 ≤
(L ^ 2 / m) * ‖vz - replicateLp (agentMean vz)‖ ^ 2`. -/
theorem norm_agentMean_aggSaddleGrad_sub_globalSaddleGrad_sq_le (hm : 0 < m) {L : ℝ}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ} {gx : Fin m → Fin n → E₁ → E₂ → E₁}
    {gy : Fin m → Fin n → E₁ → E₂ → E₂} (hsmooth : IsComponentSmooth L f gx gy)
    (vz : PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂) :
    ‖Matrix.agentMean (aggSaddleGrad gx gy vz) -
        globalSaddleGrad gx gy (Matrix.agentMean vz)‖ ^ 2 ≤
      L ^ 2 / (m : ℝ) * ‖vz - replicateLp (Matrix.agentMean vz)‖ ^ 2 := by
  have hdiff : Matrix.agentMean (aggSaddleGrad gx gy vz) -
        globalSaddleGrad gx gy (Matrix.agentMean vz) =
      (m : ℝ)⁻¹ • ∑ i : Fin m,
        (localSaddleGrad gx gy i (vz i) - localSaddleGrad gx gy i (Matrix.agentMean vz)) := by
    rw [Matrix.agentMean_def, globalSaddleGrad_eq_avg_localSaddleGrad, Fintype.card_fin,
      ← smul_sub, ← Finset.sum_sub_distrib]
    simp only [aggSaddleGrad_apply]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [hdiff]
  calc ‖(m : ℝ)⁻¹ • ∑ i : Fin m,
          (localSaddleGrad gx gy i (vz i) - localSaddleGrad gx gy i (Matrix.agentMean vz))‖ ^ 2
      ≤ (m : ℝ)⁻¹ * ∑ i : Fin m,
          ‖localSaddleGrad gx gy i (vz i) - localSaddleGrad gx gy i (Matrix.agentMean vz)‖ ^ 2 :=
        lem_norm _
    _ ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, (L * ‖vz i - Matrix.agentMean vz‖) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hm_pos.le)
        exact pow_le_pow_left₀ (norm_nonneg _)
          (hsmooth.localSaddleGrad_lipschitz i (vz i) (Matrix.agentMean vz)) 2
    _ = L ^ 2 / (m : ℝ) * ‖vz - replicateLp (Matrix.agentMean vz)‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp_rw [mul_pow, ← Finset.mul_sum, PiLp.sub_apply, replicateLp_apply]
        ring

/-- Unconstrained (`P = id`) midpoint mean update: `bz_{t+1/2} = bz_t - η • bs_t`. -/
theorem mcegMeanZHalf_id (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (W : Matrix (Fin m) (Fin m) ℝ)
    [Matrix.IsGossipMixing W] (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    mcegMeanZHalf id gx gy W η K₀ K z₀ t =
      mcegMeanZ id gx gy W η K₀ K z₀ t - η • mcegMeanS id gx gy W η K₀ K z₀ t := by
  have hid : (WithLp.toLp 2 fun i ↦
        id (mcegZ id gx gy W η K₀ K z₀ t i - η • mcegS id gx gy W η K₀ K z₀ t i)) =
      mcegZ id gx gy W η K₀ K z₀ t - η • mcegS id gx gy W η K₀ K z₀ t := by
    ext i; rfl
  rw [mcegMeanZHalf_def, mcegZHalf_def, hid, agentMean_fastMix, agentMean_sub, agentMean_smul,
    mcegMeanZ_def, mcegMeanS_def]

/-- Unconstrained (`P = id`) full-step mean update: `bz_{t+1} = bz_t - η • bs_{t+1/2}`. -/
theorem mcegMeanZ_id (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (W : Matrix (Fin m) (Fin m) ℝ)
    [Matrix.IsGossipMixing W] (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    mcegMeanZ id gx gy W η K₀ K z₀ (t + 1) =
      mcegMeanZ id gx gy W η K₀ K z₀ t - η • mcegMeanSHalf id gx gy W η K₀ K z₀ t := by
  have hid : (WithLp.toLp 2 fun i ↦
        id (mcegZ id gx gy W η K₀ K z₀ t i - η • mcegSHalf id gx gy W η K₀ K z₀ t i)) =
      mcegZ id gx gy W η K₀ K z₀ t - η • mcegSHalf id gx gy W η K₀ K z₀ t := by
    ext i; rfl
  rw [mcegMeanZ_def, mcegZ_succ, hid, agentMean_fastMix, agentMean_sub, agentMean_smul,
    mcegMeanZ_def, mcegMeanSHalf_def]

/-- Constrained midpoint state expressed via `projAgg`:
`mcegZHalf (projZ Z ...) ... = fastMix W K (projAgg Z ... (mcegZ ... - η • mcegS ...))`. -/
theorem mcegZHalf_projZ_eq (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (W : Matrix (Fin m) (Fin m) ℝ)
    {Z : Set (ZPoint E₁ E₂)} (hZne : Z.Nonempty) (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z)
    (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    mcegZHalf (projZ Z hZne hZcomp hZconv) gx gy W η K₀ K z₀ t =
      fastMix W K (projAgg Z hZne hZcomp hZconv
        (mcegZ (projZ Z hZne hZcomp hZconv) gx gy W η K₀ K z₀ t -
          η • mcegS (projZ Z hZne hZcomp hZconv) gx gy W η K₀ K z₀ t)) := by
  rw [mcegZHalf_def, projAgg_def]; rfl

/-- Constrained full-step state expressed via `projAgg`:
`mcegZ (projZ Z ...) ... (t + 1) = fastMix W K (projAgg Z ... (mcegZ ... - η • mcegSHalf ...))`. -/
theorem mcegZ_succ_projZ_eq (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (W : Matrix (Fin m) (Fin m) ℝ)
    {Z : Set (ZPoint E₁ E₂)} (hZne : Z.Nonempty) (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z)
    (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    mcegZ (projZ Z hZne hZcomp hZconv) gx gy W η K₀ K z₀ (t + 1) =
      fastMix W K (projAgg Z hZne hZcomp hZconv
        (mcegZ (projZ Z hZne hZcomp hZconv) gx gy W η K₀ K z₀ t -
          η • mcegSHalf (projZ Z hZne hZcomp hZconv) gx gy W η K₀ K z₀ t)) := by
  rw [mcegZ_succ, projAgg_def]; rfl

/-- Constrained midpoint mean feasibility: for `P = projZ Z ...`, `bz_{t+1/2} ∈ Z`. -/
theorem mcegMeanZHalf_mem_projZ (hm : 0 < m)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W]
    {Z : Set (ZPoint E₁ E₂)} (hZne : Z.Nonempty) (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z)
    (η : ℝ) (K₀ K : ℕ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    mcegMeanZHalf (projZ Z hZne hZcomp hZconv) gx gy W η K₀ K z₀ t ∈ Z := by
  let P := projZ Z hZne hZcomp hZconv
  rw [mcegMeanZHalf_def, mcegZHalf_projZ_eq, agentMean_fastMix]
  exact agentMean_projAgg_mem hm Z hZne hZcomp hZconv
    (mcegZ P gx gy W η K₀ K z₀ t - η • mcegS P gx gy W η K₀ K z₀ t)

/-- Constrained full-step mean feasibility: for `P = projZ Z ...` and `z₀ ∈ Z`, `bz_t ∈ Z` for
all `t : ℕ`. -/
theorem mcegMeanZ_mem_projZ (hm : 0 < m)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W]
    {Z : Set (ZPoint E₁ E₂)} (hZne : Z.Nonempty) (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z)
    (η : ℝ) (K₀ K : ℕ) {z₀ : ZPoint E₁ E₂} (hz₀ : z₀ ∈ Z) (t : ℕ) :
    mcegMeanZ (projZ Z hZne hZcomp hZconv) gx gy W η K₀ K z₀ t ∈ Z := by
  let P := projZ Z hZne hZcomp hZconv
  cases t with
  | zero => rwa [mcegMeanZ_zero hm]
  | succ t =>
    rw [mcegMeanZ_def, mcegZ_succ_projZ_eq, agentMean_fastMix]
    exact agentMean_projAgg_mem hm Z hZne hZcomp hZconv
      (mcegZ P gx gy W η K₀ K z₀ t - η • mcegSHalf P gx gy W η K₀ K z₀ t)

/-- Unconstrained midpoint consensus error bound (`lem:diff-z12b`):
`‖vz_{t+1/2} - replicateLp bz_{t+1/2}‖ ≤
ρ * (‖vz_t - replicateLp bz_t‖ + η * ‖vs_t - replicateLp bs_t‖)`. -/
theorem lem_diff_z12b (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (W : Matrix (Fin m) (Fin m) ℝ)
    [Matrix.IsGossipMixing W] {η : ℝ} (hη : 0 ≤ η) (K₀ K : ℕ) {ρ : ℝ}
    (hρ : fastMixBound W K ≤ ρ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    ‖mcegZHalf id gx gy W η K₀ K z₀ t - replicateLp (mcegMeanZHalf id gx gy W η K₀ K z₀ t)‖ ≤
      ρ * (‖mcegZ id gx gy W η K₀ K z₀ t - replicateLp (mcegMeanZ id gx gy W η K₀ K z₀ t)‖ +
        η * ‖mcegS id gx gy W η K₀ K z₀ t - replicateLp (mcegMeanS id gx gy W η K₀ K z₀ t)‖) := by
  let u := mcegZ id gx gy W η K₀ K z₀ t - η • mcegS id gx gy W η K₀ K z₀ t
  have hu : (WithLp.toLp 2 fun i ↦
      id (mcegZ id gx gy W η K₀ K z₀ t i - η • mcegS id gx gy W η K₀ K z₀ t i)) = u := by
    ext i; rfl
  have hmean : mcegMeanZHalf id gx gy W η K₀ K z₀ t = Matrix.agentMean u := by
    rw [mcegMeanZHalf_def, mcegZHalf_def, hu, agentMean_fastMix]
  rw [mcegZHalf_def, hu, hmean]
  refine (norm_fastMix_sub_replicateLp_le W K hρ u).trans ?_
  have hsplit : u - replicateLp (Matrix.agentMean u) =
      (mcegZ id gx gy W η K₀ K z₀ t - replicateLp (mcegMeanZ id gx gy W η K₀ K z₀ t)) -
        η • (mcegS id gx gy W η K₀ K z₀ t - replicateLp (mcegMeanS id gx gy W η K₀ K z₀ t)) := by
    simp only [u, agentMean_sub, agentMean_smul, replicateLp_sub, replicateLp_smul, mcegMeanZ_def,
      mcegMeanS_def]
    module
  have hρ0 : 0 ≤ ρ := (fastMixBound_nonneg W K).trans hρ
  rw [hsplit]
  refine mul_le_mul_of_nonneg_left ?_ hρ0
  calc ‖(mcegZ id gx gy W η K₀ K z₀ t - replicateLp (mcegMeanZ id gx gy W η K₀ K z₀ t)) -
          η • (mcegS id gx gy W η K₀ K z₀ t - replicateLp (mcegMeanS id gx gy W η K₀ K z₀ t))‖
      ≤ ‖mcegZ id gx gy W η K₀ K z₀ t - replicateLp (mcegMeanZ id gx gy W η K₀ K z₀ t)‖ +
          ‖η • (mcegS id gx gy W η K₀ K z₀ t -
            replicateLp (mcegMeanS id gx gy W η K₀ K z₀ t))‖ := norm_sub_le _ _
    _ = ‖mcegZ id gx gy W η K₀ K z₀ t - replicateLp (mcegMeanZ id gx gy W η K₀ K z₀ t)‖ +
          η * ‖mcegS id gx gy W η K₀ K z₀ t -
            replicateLp (mcegMeanS id gx gy W η K₀ K z₀ t)‖ := by
        rw [norm_smul, Real.norm_of_nonneg hη]

end ConsensusAndMeanLemmas

section TrackerConsensusAux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

/-- `FastMix` gradient-tracker consensus contraction for `vs + g_new - g_old`. -/
theorem norm_fastMix_tracker_sub_replicateLp_le (W : Matrix (Fin m) (Fin m) ℝ)
    [Matrix.IsGossipMixing W] (K : ℕ) {ρ : ℝ} (hρ : fastMixBound W K ≤ ρ)
    (vs g_new g_old : PiLp 2 fun _ : Fin m ↦ E) :
    let u := vs + g_new - g_old
    ‖fastMix W K u - replicateLp (Matrix.agentMean (fastMix W K u))‖ ≤
      ρ * (‖vs - replicateLp (Matrix.agentMean vs)‖ + ‖g_new - g_old‖) := by
  intro u
  rw [agentMean_fastMix]
  refine (norm_fastMix_sub_replicateLp_le W K hρ u).trans ?_
  have hρ0 : 0 ≤ ρ := (fastMixBound_nonneg W K).trans hρ
  refine mul_le_mul_of_nonneg_left ?_ hρ0
  let dg := g_new - g_old
  have hsplit : u - replicateLp (Matrix.agentMean u) =
      (vs - replicateLp (Matrix.agentMean vs)) +
        (dg - replicateLp (Matrix.agentMean dg)) := by
    have hu : u = vs + dg := by simp only [u, dg]; abel
    rw [hu, agentMean_add, replicateLp_add]; abel
  rw [hsplit]
  calc ‖(vs - replicateLp (Matrix.agentMean vs)) + (dg - replicateLp (Matrix.agentMean dg))‖
      ≤ ‖vs - replicateLp (Matrix.agentMean vs)‖ +
          ‖dg - replicateLp (Matrix.agentMean dg)‖ := norm_add_le _ _
    _ ≤ ‖vs - replicateLp (Matrix.agentMean vs)‖ + ‖dg‖ := by
        gcongr; exact lem_avg_norm dg

/-- Triangle splitting of `‖u - v‖` into consensus deviations and mean difference. -/
theorem norm_sub_le_consensus_add_mean (u v : PiLp 2 fun _ : Fin m ↦ E) :
    ‖u - v‖ ≤ ‖u - replicateLp (Matrix.agentMean u)‖ +
      Real.sqrt m * ‖Matrix.agentMean u - Matrix.agentMean v‖ +
      ‖v - replicateLp (Matrix.agentMean v)‖ := by
  have hsplit : u - v =
      (u - replicateLp (Matrix.agentMean u)) +
        replicateLp (Matrix.agentMean u - Matrix.agentMean v) -
        (v - replicateLp (Matrix.agentMean v)) := by
    rw [replicateLp_sub]; abel
  have hrep : ‖replicateLp (ι := Fin m) (Matrix.agentMean u - Matrix.agentMean v)‖ =
      Real.sqrt m * ‖Matrix.agentMean u - Matrix.agentMean v‖ := by
    rw [norm_replicateLp, Fintype.card_fin]
  rw [hsplit, ← hrep]
  calc ‖(u - replicateLp (Matrix.agentMean u)) +
          replicateLp (Matrix.agentMean u - Matrix.agentMean v) -
          (v - replicateLp (Matrix.agentMean v))‖
      ≤ ‖(u - replicateLp (Matrix.agentMean u)) +
          replicateLp (Matrix.agentMean u - Matrix.agentMean v)‖ +
          ‖v - replicateLp (Matrix.agentMean v)‖ := norm_sub_le _ _
    _ ≤ _ := by gcongr; exact norm_add_le _ _

private lemma lem_errs12b_aux {L : ℝ} (hL0 : 0 ≤ L)
    {G : (PiLp 2 fun _ : Fin m ↦ E) → (PiLp 2 fun _ : Fin m ↦ E)}
    (hGlip : ∀ u v, ‖G u - G v‖ ≤ L * ‖u - v‖)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W] (K : ℕ) {ρ : ℝ}
    (hρ : fastMixBound W K ≤ ρ) (vz vz_half vs : PiLp 2 fun _ : Fin m ↦ E) :
    let u := vs + G vz_half - G vz
    ‖fastMix W K u - replicateLp (Matrix.agentMean (fastMix W K u))‖ ≤
      ρ * (L * ‖vz - replicateLp (Matrix.agentMean vz)‖ +
        L * ‖vz_half - replicateLp (Matrix.agentMean vz_half)‖ +
        ‖vs - replicateLp (Matrix.agentMean vs)‖ +
        L * Real.sqrt m * ‖Matrix.agentMean vz_half - Matrix.agentMean vz‖) := by
  intro u
  have htr := norm_fastMix_tracker_sub_replicateLp_le W K hρ vs (G vz_half) (G vz)
  have hlip := (hGlip vz_half vz).trans
    (mul_le_mul_of_nonneg_left (norm_sub_le_consensus_add_mean vz_half vz) hL0)
  have hρ0 : 0 ≤ ρ := (fastMixBound_nonneg W K).trans hρ
  refine htr.trans ?_
  calc ρ * (‖vs - replicateLp (Matrix.agentMean vs)‖ + ‖G vz_half - G vz‖)
      ≤ ρ * (‖vs - replicateLp (Matrix.agentMean vs)‖ +
          L * (‖vz_half - replicateLp (Matrix.agentMean vz_half)‖ +
            Real.sqrt m * ‖Matrix.agentMean vz_half - Matrix.agentMean vz‖ +
            ‖vz - replicateLp (Matrix.agentMean vz)‖)) := by gcongr
    _ = _ := by ring

private lemma lem_err_sb_aux {L : ℝ} (hL0 : 0 ≤ L)
    {G : (PiLp 2 fun _ : Fin m ↦ E) → (PiLp 2 fun _ : Fin m ↦ E)}
    (hGlip : ∀ u v, ‖G u - G v‖ ≤ L * ‖u - v‖)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W] (K : ℕ) {ρ : ℝ}
    (hρ : fastMixBound W K ≤ ρ) (vz vz_half vz_next vs : PiLp 2 fun _ : Fin m ↦ E) :
    let u := vs + G vz_next - G vz
    ‖fastMix W K u - replicateLp (Matrix.agentMean (fastMix W K u))‖ ≤
      ρ * ‖vs - replicateLp (Matrix.agentMean vs)‖ +
        ρ * L * (‖vz_next - replicateLp (Matrix.agentMean vz_next)‖ +
          2 * ‖vz_half - replicateLp (Matrix.agentMean vz_half)‖ +
          ‖vz - replicateLp (Matrix.agentMean vz)‖) +
        ρ * L * (Real.sqrt m * ‖Matrix.agentMean vz_next - Matrix.agentMean vz_half‖ +
          Real.sqrt m * ‖Matrix.agentMean vz_half - Matrix.agentMean vz‖) := by
  intro u
  have htr := norm_fastMix_tracker_sub_replicateLp_le W K hρ vs (G vz_next) (G vz)
  have htri : ‖vz_next - vz‖ ≤ ‖vz_next - vz_half‖ + ‖vz_half - vz‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (vz_next - vz_half) (vz_half - vz)
  have hzn := htri.trans (add_le_add (norm_sub_le_consensus_add_mean vz_next vz_half)
    (norm_sub_le_consensus_add_mean vz_half vz))
  have hlip := (hGlip vz_next vz).trans (mul_le_mul_of_nonneg_left hzn hL0)
  have hρ0 : 0 ≤ ρ := (fastMixBound_nonneg W K).trans hρ
  refine htr.trans ?_
  calc ρ * (‖vs - replicateLp (Matrix.agentMean vs)‖ + ‖G vz_next - G vz‖)
      ≤ ρ * (‖vs - replicateLp (Matrix.agentMean vs)‖ +
          L * ((‖vz_next - replicateLp (Matrix.agentMean vz_next)‖ +
              Real.sqrt m * ‖Matrix.agentMean vz_next - Matrix.agentMean vz_half‖ +
              ‖vz_half - replicateLp (Matrix.agentMean vz_half)‖) +
            (‖vz_half - replicateLp (Matrix.agentMean vz_half)‖ +
              Real.sqrt m * ‖Matrix.agentMean vz_half - Matrix.agentMean vz‖ +
              ‖vz - replicateLp (Matrix.agentMean vz)‖))) := by gcongr
    _ = _ := by ring

end TrackerConsensusAux

section TrackerConsensusLemmas

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {m n : ℕ}

/-- Midpoint gradient-tracker consensus error bound (`lem:errs12b`, valid for any `P`). -/
theorem lem_errs12b (P : ZPoint E₁ E₂ → ZPoint E₁ E₂) {L : ℝ}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ} {gx : Fin m → Fin n → E₁ → E₂ → E₁}
    {gy : Fin m → Fin n → E₁ → E₂ → E₂} (hsmooth : IsComponentSmooth L f gx gy)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W] (η : ℝ) (K₀ K : ℕ) {ρ : ℝ}
    (hρ : fastMixBound W K ≤ ρ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    ‖mcegSHalf P gx gy W η K₀ K z₀ t - replicateLp (mcegMeanSHalf P gx gy W η K₀ K z₀ t)‖ ≤
      ρ * (L * ‖mcegZ P gx gy W η K₀ K z₀ t - replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ t)‖ +
          L * ‖mcegZHalf P gx gy W η K₀ K z₀ t -
            replicateLp (mcegMeanZHalf P gx gy W η K₀ K z₀ t)‖ +
          ‖mcegS P gx gy W η K₀ K z₀ t - replicateLp (mcegMeanS P gx gy W η K₀ K z₀ t)‖ +
          L * Real.sqrt m *
            ‖mcegMeanZHalf P gx gy W η K₀ K z₀ t - mcegMeanZ P gx gy W η K₀ K z₀ t‖) :=
  lem_errs12b_aux hsmooth.nonneg hsmooth.aggSaddleGrad_lipschitz W K hρ
    (mcegZ P gx gy W η K₀ K z₀ t) (mcegZHalf P gx gy W η K₀ K z₀ t)
    (mcegS P gx gy W η K₀ K z₀ t)

/-- Unconstrained full-step consensus error bound (`lem:diff-z11b`):
`‖vz_{t+1} - replicateLp bz_{t+1}‖ ≤
ρ * (‖vz_t - replicateLp bz_t‖ + η * ‖vs_{t+1/2} - replicateLp bs_{t+1/2}‖)`. -/
theorem lem_diff_z11b (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (W : Matrix (Fin m) (Fin m) ℝ)
    [Matrix.IsGossipMixing W] {η : ℝ} (hη : 0 ≤ η) (K₀ K : ℕ) {ρ : ℝ}
    (hρ : fastMixBound W K ≤ ρ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    ‖mcegZ id gx gy W η K₀ K z₀ (t + 1) -
        replicateLp (mcegMeanZ id gx gy W η K₀ K z₀ (t + 1))‖ ≤
      ρ * (‖mcegZ id gx gy W η K₀ K z₀ t - replicateLp (mcegMeanZ id gx gy W η K₀ K z₀ t)‖ +
        η * ‖mcegSHalf id gx gy W η K₀ K z₀ t -
          replicateLp (mcegMeanSHalf id gx gy W η K₀ K z₀ t)‖) := by
  let u := mcegZ id gx gy W η K₀ K z₀ t - η • mcegSHalf id gx gy W η K₀ K z₀ t
  have hu : (WithLp.toLp 2 fun i ↦
      id (mcegZ id gx gy W η K₀ K z₀ t i - η • mcegSHalf id gx gy W η K₀ K z₀ t i)) = u := by
    ext i; rfl
  have hmean : mcegMeanZ id gx gy W η K₀ K z₀ (t + 1) = Matrix.agentMean u := by
    rw [mcegMeanZ_def, mcegZ_succ, hu, agentMean_fastMix]
  rw [mcegZ_succ, hu, hmean]
  refine (norm_fastMix_sub_replicateLp_le W K hρ u).trans ?_
  have hsplit : u - replicateLp (Matrix.agentMean u) =
      (mcegZ id gx gy W η K₀ K z₀ t - replicateLp (mcegMeanZ id gx gy W η K₀ K z₀ t)) -
        η • (mcegSHalf id gx gy W η K₀ K z₀ t -
          replicateLp (mcegMeanSHalf id gx gy W η K₀ K z₀ t)) := by
    simp only [u, agentMean_sub, agentMean_smul, replicateLp_sub, replicateLp_smul, mcegMeanZ_def,
      mcegMeanSHalf_def]
    module
  have hρ0 : 0 ≤ ρ := (fastMixBound_nonneg W K).trans hρ
  rw [hsplit]
  refine mul_le_mul_of_nonneg_left ?_ hρ0
  calc ‖(mcegZ id gx gy W η K₀ K z₀ t - replicateLp (mcegMeanZ id gx gy W η K₀ K z₀ t)) -
          η • (mcegSHalf id gx gy W η K₀ K z₀ t -
            replicateLp (mcegMeanSHalf id gx gy W η K₀ K z₀ t))‖
      ≤ ‖mcegZ id gx gy W η K₀ K z₀ t - replicateLp (mcegMeanZ id gx gy W η K₀ K z₀ t)‖ +
          ‖η • (mcegSHalf id gx gy W η K₀ K z₀ t -
            replicateLp (mcegMeanSHalf id gx gy W η K₀ K z₀ t))‖ := norm_sub_le _ _
    _ = ‖mcegZ id gx gy W η K₀ K z₀ t - replicateLp (mcegMeanZ id gx gy W η K₀ K z₀ t)‖ +
          η * ‖mcegSHalf id gx gy W η K₀ K z₀ t -
            replicateLp (mcegMeanSHalf id gx gy W η K₀ K z₀ t)‖ := by
        rw [norm_smul, Real.norm_of_nonneg hη]

/-- Full-step gradient-tracker consensus error bound (`lem:err-sb`, valid for any `P`). -/
theorem lem_err_sb (P : ZPoint E₁ E₂ → ZPoint E₁ E₂) {L : ℝ}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ} {gx : Fin m → Fin n → E₁ → E₂ → E₁}
    {gy : Fin m → Fin n → E₁ → E₂ → E₂} (hsmooth : IsComponentSmooth L f gx gy)
    (W : Matrix (Fin m) (Fin m) ℝ) [Matrix.IsGossipMixing W] (η : ℝ) (K₀ K : ℕ) {ρ : ℝ}
    (hρ : fastMixBound W K ≤ ρ) (z₀ : ZPoint E₁ E₂) (t : ℕ) :
    ‖mcegS P gx gy W η K₀ K z₀ (t + 1) -
        replicateLp (mcegMeanS P gx gy W η K₀ K z₀ (t + 1))‖ ≤
      ρ * ‖mcegS P gx gy W η K₀ K z₀ t - replicateLp (mcegMeanS P gx gy W η K₀ K z₀ t)‖ +
        ρ * L * (‖mcegZ P gx gy W η K₀ K z₀ (t + 1) -
            replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ (t + 1))‖ +
          2 * ‖mcegZHalf P gx gy W η K₀ K z₀ t -
            replicateLp (mcegMeanZHalf P gx gy W η K₀ K z₀ t)‖ +
          ‖mcegZ P gx gy W η K₀ K z₀ t - replicateLp (mcegMeanZ P gx gy W η K₀ K z₀ t)‖) +
        ρ * L * (Real.sqrt m *
            ‖mcegMeanZ P gx gy W η K₀ K z₀ (t + 1) - mcegMeanZHalf P gx gy W η K₀ K z₀ t‖ +
          Real.sqrt m *
            ‖mcegMeanZHalf P gx gy W η K₀ K z₀ t - mcegMeanZ P gx gy W η K₀ K z₀ t‖) :=
  lem_err_sb_aux hsmooth.nonneg hsmooth.aggSaddleGrad_lipschitz W K hρ
    (mcegZ P gx gy W η K₀ K z₀ t) (mcegZHalf P gx gy W η K₀ K z₀ t)
    (mcegZ P gx gy W η K₀ K z₀ (t + 1)) (mcegS P gx gy W η K₀ K z₀ t)

end TrackerConsensusLemmas

end Papers.arxiv_2202_00509
