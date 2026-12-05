module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Shanpu Shen, and Bruno Clerckx,
"Closed-Form Global Optimization of Beyond Diagonal Reconfigurable Intelligent Surfaces",
arXiv:2211.06117 (v1), https://arxiv.org/abs/2211.06117. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2211_06117.AlgorithmOne

/-!
# Group-Connected SISO Optimization and Transmissive-Mode BD-RIS Design

This module formalizes the closed-form global optimization of group-connected BD-RIS architectures
in single-user SISO reflective mode and the extension to cell-wise group-connected BD-RIS working
in transmissive mode, from Matteo Nerini, Shanpu Shen, and Bruno Clerckx, *"Closed-Form Global
Optimization of Beyond Diagonal Reconfigurable Intelligent Surfaces"* (`arXiv:2211.06117v1`),
Subsection III-B, Section IV, and the analytical upper bounds in Section VII-A.

## Main declarations

* `Papers.arxiv_2211_06117.groupConnectedNoDirectScattering`: block-diagonal scattering matrix
  applying `alg1Scattering` independently on each RIS group `g`.
* `Papers.arxiv_2211_06117.groupConnectedOptimalScattering`: phase-aligned group-connected
  scattering matrix `exp (I * arg hRT) • groupConnectedNoDirectScattering hRI hIT`.
* `Papers.arxiv_2211_06117.sisoReceivedPower_le_groupConnectedBound`,
  `Papers.arxiv_2211_06117.sisoReceivedPower_groupConnectedOptimalScattering`: global upper
  bound `PT * (‖hRT‖ + ∑ k, ‖hRI_k‖₂ * ‖hIT_k‖₂) ^ 2` and exact achievement for arbitrary
  channel realizations.
* `Papers.arxiv_2211_06117.singleConnectedBound_le_groupConnectedBound`,
  `Papers.arxiv_2211_06117.groupConnectedBound_le_fullyConnectedBound`: architecture
  hierarchy inequalities `barP_R^Single ≤ barP_R^Group ≤ barP_R^Fully`.
* `Papers.arxiv_2211_06117.IsTransmissiveChannelRI`,
  `Papers.arxiv_2211_06117.IsTransmissiveChannelIT`: sector-sparsity predicates on
  `(m × Fin 2) × g` modeling cell-wise transmissive BD-RIS channels where transmitter sits in
  sector 1 (index `0`) and receiver sits in sector 2 (index `1`).
* `Papers.arxiv_2211_06117.transmissiveSingleConnected_quadForm_eq_zero`: in transmissive mode,
  a conventional single-connected RIS yields zero reflected signal.
* `Papers.arxiv_2211_06117.transmissiveOptimalScattering`,
  `Papers.arxiv_2211_06117.sisoReceivedPower_le_transmissiveBound`,
  `Papers.arxiv_2211_06117.sisoReceivedPower_transmissiveOptimalScattering`: global upper bound
  and exact achievement for cell-wise group-connected BD-RIS in transmissive mode.

## Source correspondence

* `\label{eq:group}`, `\label{subsec:group-connected}`:
  `dotProduct_blockDiagonal_mulVec`, `norm_dotProduct_mulVec_le_of_isGroupConnectedScattering`,
  `groupConnectedNoDirectScattering`, `groupConnectedOptimalScattering`.
* `\label{eq:PR-UB}`, `\label{eq:PR-UB-SC}`, `\label{eq:PR-UB-FC}`:
  `sisoReceivedPower_le_groupConnectedBound`,
  `sisoReceivedPower_groupConnectedOptimalScattering`,
  `singleConnectedBound_le_groupConnectedBound`, `groupConnectedBound_le_fullyConnectedBound`.
* `\label{sec:design-transmissive}`, `\label{eq:PR-CW}`, `\label{eq:PR-CW-c2}`:
  `IsTransmissiveChannelRI`, `IsTransmissiveChannelIT`, `IsCellWiseGroupConnectedScattering`,
  `transmissiveSingleConnected_quadForm_eq_zero`, `transmissiveOptimalScattering`,
  `isCellWiseGroupConnectedScattering_transmissiveOptimalScattering`,
  `sisoReceivedPower_le_transmissiveBound`, `sisoReceivedPower_transmissiveOptimalScattering`.
-/

public section

namespace Papers.arxiv_2211_06117

open Complex Matrix

/-! ### Group-Connected Closed-Form SISO Optimization -/

section GroupConnectedOptimization

variable {g m : Type*}

/-- Block-diagonal closed-form optimal group-connected scattering matrix without a direct link,
constructed by applying `alg1Scattering` independently to each group's channel slices
`(fun i ↦ hRI (i, k))` and `(fun i ↦ hIT (i, k))` via `Matrix.blockDiagonal`. -/
noncomputable def groupConnectedNoDirectScattering [DecidableEq g] [Fintype m]
    (hRI hIT : m × g → ℂ) : Matrix (m × g) (m × g) ℂ :=
  blockDiagonal fun k ↦ alg1Scattering (fun i ↦ hRI (i, k)) (fun i ↦ hIT (i, k))

theorem groupConnectedNoDirectScattering_def [DecidableEq g] [Fintype m]
    (hRI hIT : m × g → ℂ) :
    groupConnectedNoDirectScattering hRI hIT =
      blockDiagonal fun k ↦ alg1Scattering (fun i ↦ hRI (i, k)) (fun i ↦ hIT (i, k)) := by
  rfl

/-- Full phase-aligned closed-form optimal group-connected scattering matrix
`exp (I * arg hRT) • groupConnectedNoDirectScattering hRI hIT`. -/
noncomputable def groupConnectedOptimalScattering [DecidableEq g] [Fintype m] (hRT : ℂ)
    (hRI hIT : m × g → ℂ) : Matrix (m × g) (m × g) ℂ :=
  Complex.exp (Complex.I * (Complex.arg hRT : ℂ)) • groupConnectedNoDirectScattering hRI hIT

theorem groupConnectedOptimalScattering_def [DecidableEq g] [Fintype m] (hRT : ℂ)
    (hRI hIT : m × g → ℂ) :
    groupConnectedOptimalScattering hRT hRI hIT =
      Complex.exp (Complex.I * (Complex.arg hRT : ℂ)) •
        groupConnectedNoDirectScattering hRI hIT := by
  rfl

/-- `groupConnectedNoDirectScattering hRI hIT` satisfies `IsGroupConnectedScattering`. -/
theorem isGroupConnectedScattering_groupConnectedNoDirectScattering [DecidableEq g] [Fintype m]
    [DecidableEq m] (hRI hIT : m × g → ℂ) :
    IsGroupConnectedScattering (groupConnectedNoDirectScattering hRI hIT) := by
  rw [groupConnectedNoDirectScattering_def, isGroupConnectedScattering_blockDiagonal_iff]
  exact fun k ↦ isFullyConnectedScattering_alg1Scattering _ _

/-- `groupConnectedOptimalScattering hRT hRI hIT` satisfies `IsGroupConnectedScattering`. -/
theorem isGroupConnectedScattering_groupConnectedOptimalScattering [DecidableEq g] [Fintype m]
    [DecidableEq m] (hRT : ℂ) (hRI hIT : m × g → ℂ) :
    IsGroupConnectedScattering (groupConnectedOptimalScattering hRT hRI hIT) := by
  rw [groupConnectedOptimalScattering_def]
  exact (isGroupConnectedScattering_groupConnectedNoDirectScattering hRI hIT).smul_exp_I
    (Complex.arg hRT)

/-- Sum of products of groupwise `L²` channel norms `∑ k, ‖hRI_k‖₂ * ‖hIT_k‖₂`. -/
noncomputable def groupConnectedChannelGain [Fintype g] [Fintype m]
    (hRI hIT : m × g → ℂ) : ℝ :=
  ∑ k : g, ‖WithLp.toLp 2 (fun i ↦ hRI (i, k))‖ * ‖WithLp.toLp 2 (fun i ↦ hIT (i, k))‖

theorem groupConnectedChannelGain_def [Fintype g] [Fintype m] (hRI hIT : m × g → ℂ) :
    groupConnectedChannelGain hRI hIT =
      ∑ k : g, ‖WithLp.toLp 2 (fun i ↦ hRI (i, k))‖ * ‖WithLp.toLp 2 (fun i ↦ hIT (i, k))‖ := by
  rfl

theorem groupConnectedChannelGain_nonneg [Fintype g] [Fintype m] (hRI hIT : m × g → ℂ) :
    0 ≤ groupConnectedChannelGain hRI hIT :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- For any group-connected scattering matrix `Θ`, the reflected channel magnitude
`‖hRI ⬝ᵥ (Θ *ᵥ hIT)‖` is bounded above by `groupConnectedChannelGain hRI hIT`. -/
theorem norm_dotProduct_mulVec_le_of_isGroupConnectedScattering [Fintype g] [DecidableEq g]
    [Fintype m] [DecidableEq m] (hRI hIT : m × g → ℂ) {Θ : Matrix (m × g) (m × g) ℂ}
    (hΘ : IsGroupConnectedScattering Θ) :
    ‖hRI ⬝ᵥ (Θ *ᵥ hIT)‖ ≤ groupConnectedChannelGain hRI hIT := by
  rw [isGroupConnectedScattering_iff] at hΘ
  rcases hΘ with ⟨B, rfl, hB⟩
  rw [dotProduct_blockDiagonal_mulVec, groupConnectedChannelGain_def]
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  exact norm_dotProduct_mulVec_le_of_mem_unitaryGroup _ _
    ((isFullyConnectedScattering_iff _).mp (hB k)).2

/-- The direct-free group-connected quadratic form evaluates to the nonnegative real sum
`groupConnectedChannelGain hRI hIT`, since all group blocks produce nonnegative real gains and are
automatically co-phased. -/
@[simp, grind =]
theorem dotProduct_groupConnectedNoDirectScattering_mulVec [Fintype g] [DecidableEq g]
    [Fintype m] (hRI hIT : m × g → ℂ) :
    hRI ⬝ᵥ (groupConnectedNoDirectScattering hRI hIT *ᵥ hIT) =
      ((groupConnectedChannelGain hRI hIT : ℝ) : ℂ) := by
  rw [groupConnectedNoDirectScattering_def, dotProduct_blockDiagonal_mulVec,
    groupConnectedChannelGain_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dotProduct_alg1Scattering_mulVec]

/-- For any group-connected scattering matrix `Θ`, the normalized direct-free received signal power
is bounded above by `(groupConnectedChannelGain hRI hIT) ^ 2`. -/
theorem normalizedReceivedPower_le_groupConnectedBound [Fintype g] [DecidableEq g]
    [Fintype m] [DecidableEq m] (hRI hIT : m × g → ℂ) {Θ : Matrix (m × g) (m × g) ℂ}
    (hΘ : IsGroupConnectedScattering Θ) :
    normalizedReceivedPower hRI hIT Θ ≤ (groupConnectedChannelGain hRI hIT) ^ 2 := by
  rw [normalizedReceivedPower_def]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_dotProduct_mulVec_le_of_isGroupConnectedScattering hRI hIT hΘ) 2

/-- `groupConnectedNoDirectScattering hRI hIT` achieves the normalized group-connected received
power upper bound `(groupConnectedChannelGain hRI hIT) ^ 2`. -/
@[simp, grind =]
theorem normalizedReceivedPower_groupConnectedNoDirectScattering [Fintype g] [DecidableEq g]
    [Fintype m] (hRI hIT : m × g → ℂ) :
    normalizedReceivedPower hRI hIT (groupConnectedNoDirectScattering hRI hIT) =
      (groupConnectedChannelGain hRI hIT) ^ 2 := by
  rw [normalizedReceivedPower_def, dotProduct_groupConnectedNoDirectScattering_mulVec,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- For any group-connected scattering matrix `Θ` and nonnegative transmit power `0 ≤ PT`, the
SISO received signal power is bounded above by
`PT * (‖hRT‖ + groupConnectedChannelGain hRI hIT) ^ 2`. -/
theorem sisoReceivedPower_le_groupConnectedBound [Fintype g] [DecidableEq g] [Fintype m]
    [DecidableEq m] {PT : ℝ} (hPT : 0 ≤ PT) (hRT : ℂ) (hRI hIT : m × g → ℂ)
    {Θ : Matrix (m × g) (m × g) ℂ} (hΘ : IsGroupConnectedScattering Θ) :
    sisoReceivedPower PT hRT hRI hIT Θ ≤
      PT * (‖hRT‖ + groupConnectedChannelGain hRI hIT) ^ 2 := by
  rw [sisoReceivedPower_def, sisoChannel_def]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) hPT
  exact (norm_add_le hRT _).trans
    (add_le_add_right (norm_dotProduct_mulVec_le_of_isGroupConnectedScattering hRI hIT hΘ) _)

/-- The closed-form scattering matrix `groupConnectedOptimalScattering hRT hRI hIT` achieves the
group-connected SISO received power upper bound
`PT * (‖hRT‖ + groupConnectedChannelGain hRI hIT) ^ 2` for arbitrary channel realizations. -/
@[simp, grind =]
theorem sisoReceivedPower_groupConnectedOptimalScattering [Fintype g] [DecidableEq g] [Fintype m]
    (PT : ℝ) (hRT : ℂ) (hRI hIT : m × g → ℂ) :
    sisoReceivedPower PT hRT hRI hIT (groupConnectedOptimalScattering hRT hRI hIT) =
      PT * (‖hRT‖ + groupConnectedChannelGain hRI hIT) ^ 2 := by
  rw [sisoReceivedPower_def, sisoChannel_def, groupConnectedOptimalScattering_def, smul_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_groupConnectedNoDirectScattering_mulVec]
  have hRT_polar : hRT = Complex.exp (Complex.I * (Complex.arg hRT : ℂ)) * (‖hRT‖ : ℂ) := by
    calc
      hRT = (‖hRT‖ : ℂ) * Complex.exp ((Complex.arg hRT : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I hRT).symm
      _ = Complex.exp (Complex.I * (Complex.arg hRT : ℂ)) * (‖hRT‖ : ℂ) := by
        rw [mul_comm, mul_comm Complex.I]
  have hchan :
      hRT + Complex.exp (Complex.I * (Complex.arg hRT : ℂ)) *
          ((groupConnectedChannelGain hRI hIT : ℝ) : ℂ) =
        Complex.exp (Complex.I * (Complex.arg hRT : ℂ)) *
          ((‖hRT‖ + groupConnectedChannelGain hRI hIT : ℝ) : ℂ) := by
    nth_rw 1 [hRT_polar]; rw [Complex.ofReal_add, mul_add]
  rw [hchan, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Comparison between the single-connected and group-connected received power upper bounds:
`PT * (‖hRT‖ + ∑ p, ‖hRI p * hIT p‖) ^ 2 ≤ PT * (‖hRT‖ + groupConnectedChannelGain hRI hIT) ^ 2`. -/
theorem singleConnectedBound_le_groupConnectedBound [Fintype g] [Fintype m]
    {PT : ℝ} (hPT : 0 ≤ PT) (hRT : ℂ) (hRI hIT : m × g → ℂ) :
    PT * (‖hRT‖ + ∑ p : m × g, ‖hRI p * hIT p‖) ^ 2 ≤
      PT * (‖hRT‖ + groupConnectedChannelGain hRI hIT) ^ 2 := by
  classical
  have hsum_le : ∑ p : m × g, ‖hRI p * hIT p‖ ≤ groupConnectedChannelGain hRI hIT := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, groupConnectedChannelGain_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hfc :=
      (isSingleConnectedScattering_singleConnectedNoDirectScattering
        (fun i ↦ hRI (i, k)) (fun i ↦ hIT (i, k))).isFullyConnectedScattering
    rw [isFullyConnectedScattering_iff] at hfc
    calc
      ∑ i : m, ‖hRI (i, k) * hIT (i, k)‖
        = ‖(fun i ↦ hRI (i, k)) ⬝ᵥ
            (singleConnectedNoDirectScattering (fun i ↦ hRI (i, k)) (fun i ↦ hIT (i, k)) *ᵥ
              fun i ↦ hIT (i, k))‖ := by
          rw [singleConnectedNoDirectScattering_quadForm, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      _ ≤ ‖WithLp.toLp 2 (fun i ↦ hRI (i, k))‖ * ‖WithLp.toLp 2 (fun i ↦ hIT (i, k))‖ :=
          norm_dotProduct_mulVec_le_of_mem_unitaryGroup _ _ hfc.2
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
      (add_le_add_right hsum_le _) 2) hPT

/-- Comparison between the group-connected and fully-connected received power upper bounds:
`PT * (‖hRT‖ + groupConnectedChannelGain hRI hIT) ^ 2 ≤ PT * (‖hRT‖ + ‖hRI‖₂ * ‖hIT‖₂) ^ 2`. -/
theorem groupConnectedBound_le_fullyConnectedBound [Fintype g] [Fintype m]
    {PT : ℝ} (hPT : 0 ≤ PT) (hRT : ℂ) (hRI hIT : m × g → ℂ) :
    PT * (‖hRT‖ + groupConnectedChannelGain hRI hIT) ^ 2 ≤
      PT * (‖hRT‖ + ‖WithLp.toLp 2 hRI‖ * ‖WithLp.toLp 2 hIT‖) ^ 2 := by
  classical
  have hgain_le :
      groupConnectedChannelGain hRI hIT ≤ ‖WithLp.toLp 2 hRI‖ * ‖WithLp.toLp 2 hIT‖ := by
    let Θ := groupConnectedNoDirectScattering hRI hIT
    have hΘ_fc : IsFullyConnectedScattering Θ :=
      (isGroupConnectedScattering_groupConnectedNoDirectScattering
        hRI hIT).isFullyConnectedScattering
    rw [isFullyConnectedScattering_iff] at hΘ_fc
    have h1 :
        groupConnectedChannelGain hRI hIT = ‖hRI ⬝ᵥ (Θ *ᵥ hIT)‖ := by
      rw [dotProduct_groupConnectedNoDirectScattering_mulVec, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (groupConnectedChannelGain_nonneg hRI hIT)]
    rw [h1]
    exact norm_dotProduct_mulVec_le_of_mem_unitaryGroup hRI hIT hΘ_fc.2
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (groupConnectedChannelGain_nonneg hRI hIT))
      (add_le_add_right hgain_le _) 2) hPT

end GroupConnectedOptimization

/-! ### Transmissive Mode BD-RIS Design -/

section TransmissiveMode

variable {g m : Type*}

/-- RIS-to-receiver channel sparsity predicate for a cell-wise two-sector transmissive BD-RIS
where the receiver lies in sector 2 (index `1 : Fin 2`) and all odd-indexed sector-1 elements
(`((i, 0), k)`) have zero channel gain. -/
def IsTransmissiveChannelRI (hRI : (m × Fin 2) × g → ℂ) : Prop :=
  ∀ k i, hRI ((i, 0), k) = 0

theorem isTransmissiveChannelRI_def (hRI : (m × Fin 2) × g → ℂ) :
    IsTransmissiveChannelRI hRI = ∀ k i, hRI ((i, 0), k) = 0 := by
  rfl

theorem isTransmissiveChannelRI_iff (hRI : (m × Fin 2) × g → ℂ) :
    IsTransmissiveChannelRI hRI ↔ ∀ k i, hRI ((i, 0), k) = 0 := by
  rfl

/-- Transmitter-to-RIS channel sparsity predicate for a cell-wise two-sector transmissive BD-RIS
where the transmitter lies in sector 1 (index `0 : Fin 2`) and all even-indexed sector-2 elements
(`((i, 1), k)`) have zero channel gain. -/
def IsTransmissiveChannelIT (hIT : (m × Fin 2) × g → ℂ) : Prop :=
  ∀ k i, hIT ((i, 1), k) = 0

theorem isTransmissiveChannelIT_def (hIT : (m × Fin 2) × g → ℂ) :
    IsTransmissiveChannelIT hIT = ∀ k i, hIT ((i, 1), k) = 0 := by
  rfl

theorem isTransmissiveChannelIT_iff (hIT : (m × Fin 2) × g → ℂ) :
    IsTransmissiveChannelIT hIT ↔ ∀ k i, hIT ((i, 1), k) = 0 := by
  rfl

/-- Cell-wise group-connected BD-RIS architecture constraint with `g` groups of `m` two-element
cells (`(m × Fin 2) × (m × Fin 2)` complex symmetric unitary blocks via `Matrix.blockDiagonal`).
Note `m = Unit` specializes to cell-wise single-connected (`2 × 2` blocks) and `g = Unit`
specializes to cell-wise fully-connected. -/
abbrev IsCellWiseGroupConnectedScattering [Fintype m] [DecidableEq g] [DecidableEq m]
    (Θ : Matrix ((m × Fin 2) × g) ((m × Fin 2) × g) ℂ) : Prop :=
  IsGroupConnectedScattering Θ

/-- In transmissive mode, a conventional single-connected (diagonal) RIS has zero reflected channel
response `hRI ⬝ᵥ (Θ *ᵥ hIT) = 0`, because every RIS element has either `hRI` or `hIT` equal to
zero. -/
theorem transmissiveSingleConnected_quadForm_eq_zero [Fintype g] [Fintype m]
    [DecidableEq g] [DecidableEq m] {hRI hIT : (m × Fin 2) × g → ℂ}
    (hRI_t : IsTransmissiveChannelRI hRI) (hIT_t : IsTransmissiveChannelIT hIT)
    {Θ : Matrix ((m × Fin 2) × g) ((m × Fin 2) × g) ℂ}
    (hΘ : IsSingleConnectedScattering Θ) :
    hRI ⬝ᵥ (Θ *ᵥ hIT) = 0 := by
  rw [isSingleConnectedScattering_iff] at hΘ
  rcases hΘ with ⟨d, rfl, _⟩
  simp only [dotProduct, mulVec_diagonal, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  fin_cases s <;> simp [hRI_t k i, hIT_t k i]

/-- Consequently, a conventional single-connected RIS in transmissive mode cannot improve received
power beyond the direct link `PT * ‖hRT‖ ^ 2`. -/
theorem sisoReceivedPower_transmissiveSingleConnected [Fintype g] [Fintype m]
    [DecidableEq g] [DecidableEq m] (PT : ℝ) (hRT : ℂ) {hRI hIT : (m × Fin 2) × g → ℂ}
    (hRI_t : IsTransmissiveChannelRI hRI) (hIT_t : IsTransmissiveChannelIT hIT)
    {Θ : Matrix ((m × Fin 2) × g) ((m × Fin 2) × g) ℂ}
    (hΘ : IsSingleConnectedScattering Θ) :
    sisoReceivedPower PT hRT hRI hIT Θ = PT * ‖hRT‖ ^ 2 := by
  rw [sisoReceivedPower_def, sisoChannel_def,
    transmissiveSingleConnected_quadForm_eq_zero hRI_t hIT_t hΘ, add_zero]

/-- Compressed receiver-side effective channel in transmissive mode keeping only sector-2 entries
`(i, k) ↦ hRI ((i, 1), k)`, whose groupwise `L²` norms match those of the full `2M_G`-element
channel. -/
def transmissiveEffectiveRI (hRI : (m × Fin 2) × g → ℂ) : m × g → ℂ :=
  fun p ↦ hRI ((p.1, 1), p.2)

@[simp]
theorem transmissiveEffectiveRI_apply (hRI : (m × Fin 2) × g → ℂ) (p : m × g) :
    transmissiveEffectiveRI hRI p = hRI ((p.1, 1), p.2) := by
  rfl

/-- Compressed transmitter-side effective channel in transmissive mode keeping only sector-1
entries `(i, k) ↦ hIT ((i, 0), k)`. -/
def transmissiveEffectiveIT (hIT : (m × Fin 2) × g → ℂ) : m × g → ℂ :=
  fun p ↦ hIT ((p.1, 0), p.2)

@[simp]
theorem transmissiveEffectiveIT_apply (hIT : (m × Fin 2) × g → ℂ) (p : m × g) :
    transmissiveEffectiveIT hIT p = hIT ((p.1, 0), p.2) := by
  rfl

theorem norm_toLp_transmissiveEffectiveRI [Fintype m] (hRI : (m × Fin 2) × g → ℂ)
    (hRI_t : IsTransmissiveChannelRI hRI) (k : g) :
    ‖WithLp.toLp 2 (fun i : m ↦ transmissiveEffectiveRI hRI (i, k))‖ =
      ‖WithLp.toLp 2 (fun p : m × Fin 2 ↦ hRI (p, k))‖ := by
  have hsq :
      ‖WithLp.toLp 2 (fun i : m ↦ transmissiveEffectiveRI hRI (i, k))‖ ^ 2 =
        ‖WithLp.toLp 2 (fun p : m × Fin 2 ↦ hRI (p, k))‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.sum_univ_two, transmissiveEffectiveRI, hRI_t k i]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem norm_toLp_transmissiveEffectiveIT [Fintype m] (hIT : (m × Fin 2) × g → ℂ)
    (hIT_t : IsTransmissiveChannelIT hIT) (k : g) :
    ‖WithLp.toLp 2 (fun i : m ↦ transmissiveEffectiveIT hIT (i, k))‖ =
      ‖WithLp.toLp 2 (fun p : m × Fin 2 ↦ hIT (p, k))‖ := by
  have hsq :
      ‖WithLp.toLp 2 (fun i : m ↦ transmissiveEffectiveIT hIT (i, k))‖ ^ 2 =
        ‖WithLp.toLp 2 (fun p : m × Fin 2 ↦ hIT (p, k))‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.sum_univ_two, transmissiveEffectiveIT, hIT_t k i]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem groupConnectedChannelGain_transmissive [Fintype g] [Fintype m]
    (hRI hIT : (m × Fin 2) × g → ℂ) (hRI_t : IsTransmissiveChannelRI hRI)
    (hIT_t : IsTransmissiveChannelIT hIT) :
    groupConnectedChannelGain hRI hIT =
      groupConnectedChannelGain (transmissiveEffectiveRI hRI) (transmissiveEffectiveIT hIT) := by
  rw [groupConnectedChannelGain_def, groupConnectedChannelGain_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [norm_toLp_transmissiveEffectiveRI hRI hRI_t k,
    norm_toLp_transmissiveEffectiveIT hIT hIT_t k]

/-- Closed-form optimal scattering matrix for cell-wise group-connected BD-RIS working in
transmissive mode, obtained by applying `groupConnectedOptimalScattering` to the `2M_G`-dimensional
sector-sparse channel vectors. -/
noncomputable def transmissiveOptimalScattering [DecidableEq g] [Fintype m] (hRT : ℂ)
    (hRI hIT : (m × Fin 2) × g → ℂ) : Matrix ((m × Fin 2) × g) ((m × Fin 2) × g) ℂ :=
  groupConnectedOptimalScattering hRT hRI hIT

theorem transmissiveOptimalScattering_def [DecidableEq g] [Fintype m] (hRT : ℂ)
    (hRI hIT : (m × Fin 2) × g → ℂ) :
    transmissiveOptimalScattering hRT hRI hIT =
      groupConnectedOptimalScattering hRT hRI hIT := by
  rfl

/-- `transmissiveOptimalScattering hRT hRI hIT` satisfies `IsCellWiseGroupConnectedScattering`. -/
theorem isCellWiseGroupConnectedScattering_transmissiveOptimalScattering [DecidableEq g]
    [Fintype m] [DecidableEq m] (hRT : ℂ) (hRI hIT : (m × Fin 2) × g → ℂ) :
    IsCellWiseGroupConnectedScattering (transmissiveOptimalScattering hRT hRI hIT) :=
  isGroupConnectedScattering_groupConnectedOptimalScattering hRT hRI hIT

/-- For any cell-wise group-connected scattering matrix `Θ` in transmissive mode and `0 ≤ PT`,
the SISO received signal power is bounded above by the exact compressed sector-norm bound
`PT * (‖hRT‖ + groupConnectedChannelGain (transmissiveEffectiveRI hRI) ...) ^ 2`. -/
theorem sisoReceivedPower_le_transmissiveBound [Fintype g] [DecidableEq g] [Fintype m]
    [DecidableEq m] {PT : ℝ} (hPT : 0 ≤ PT) (hRT : ℂ) {hRI hIT : (m × Fin 2) × g → ℂ}
    (hRI_t : IsTransmissiveChannelRI hRI) (hIT_t : IsTransmissiveChannelIT hIT)
    {Θ : Matrix ((m × Fin 2) × g) ((m × Fin 2) × g) ℂ}
    (hΘ : IsCellWiseGroupConnectedScattering Θ) :
    sisoReceivedPower PT hRT hRI hIT Θ ≤
      PT * (‖hRT‖ + groupConnectedChannelGain (transmissiveEffectiveRI hRI)
        (transmissiveEffectiveIT hIT)) ^ 2 := by
  rw [← groupConnectedChannelGain_transmissive hRI hIT hRI_t hIT_t]
  exact sisoReceivedPower_le_groupConnectedBound hPT hRT hRI hIT hΘ

/-- `transmissiveOptimalScattering hRT hRI hIT` exactly achieves the cell-wise group-connected
transmissive received power upper bound for arbitrary channel realizations. -/
@[simp, grind =]
theorem sisoReceivedPower_transmissiveOptimalScattering [Fintype g] [DecidableEq g] [Fintype m]
    (PT : ℝ) (hRT : ℂ) {hRI hIT : (m × Fin 2) × g → ℂ}
    (hRI_t : IsTransmissiveChannelRI hRI) (hIT_t : IsTransmissiveChannelIT hIT) :
    sisoReceivedPower PT hRT hRI hIT (transmissiveOptimalScattering hRT hRI hIT) =
      PT * (‖hRT‖ + groupConnectedChannelGain (transmissiveEffectiveRI hRI)
        (transmissiveEffectiveIT hIT)) ^ 2 := by
  rw [transmissiveOptimalScattering_def, sisoReceivedPower_groupConnectedOptimalScattering,
    groupConnectedChannelGain_transmissive hRI hIT hRI_t hIT_t]

/-- In cell-wise single-connected transmissive mode (`m = Unit`, `2 × 2` cells), the closed-form
solution explicitly attains `PT * (‖hRT‖ + ∑ k, ‖hRI (((), 1), k) * hIT (((), 0), k)‖) ^ 2`. -/
theorem sisoReceivedPower_transmissiveSingleCellOptimalScattering [Fintype g] [DecidableEq g]
    (PT : ℝ) (hRT : ℂ) {hRI hIT : (Unit × Fin 2) × g → ℂ}
    (hRI_t : IsTransmissiveChannelRI hRI) (hIT_t : IsTransmissiveChannelIT hIT) :
    sisoReceivedPower PT hRT hRI hIT (transmissiveOptimalScattering hRT hRI hIT) =
      PT * (‖hRT‖ + ∑ k : g, ‖hRI (((), 1), k) * hIT (((), 0), k)‖) ^ 2 := by
  rw [sisoReceivedPower_transmissiveOptimalScattering PT hRT hRI_t hIT_t,
    groupConnectedChannelGain_def]
  congr 2
  refine congrArg (‖hRT‖ + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  have h1 : ‖WithLp.toLp 2 (fun i : Unit ↦ transmissiveEffectiveRI hRI (i, k))‖ =
      ‖hRI (((), 1), k)‖ := by
    have hsq :
        ‖WithLp.toLp 2 (fun i : Unit ↦ transmissiveEffectiveRI hRI (i, k))‖ ^ 2 =
          ‖hRI (((), 1), k)‖ ^ 2 := by
      simp [PiLp.norm_sq_eq_of_L2, transmissiveEffectiveRI]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have h2 : ‖WithLp.toLp 2 (fun i : Unit ↦ transmissiveEffectiveIT hIT (i, k))‖ =
      ‖hIT (((), 0), k)‖ := by
    have hsq :
        ‖WithLp.toLp 2 (fun i : Unit ↦ transmissiveEffectiveIT hIT (i, k))‖ ^ 2 =
          ‖hIT (((), 0), k)‖ ^ 2 := by
      simp [PiLp.norm_sq_eq_of_L2, transmissiveEffectiveIT]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [h1, h2, norm_mul]

end TransmissiveMode

end Papers.arxiv_2211_06117
