module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Shanpu Shen, and Bruno Clerckx,
"Closed-Form Global Optimization of Beyond Diagonal Reconfigurable Intelligent Surfaces",
arXiv:2211.06117 (v1), https://arxiv.org/abs/2211.06117. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2211_06117.Architectures

import PaperLib.Analysis.Matrix.TakagiFactorization.RealOrthogonal

/-!
# Single-Connected Closed-Form Optimization and Orthogonal Unitary Decomposition

This module formalizes the closed-form optimal scattering matrix for single-connected RIS
architectures, the orthogonal phase-congruence parameterization `V * D * Vᵀ` of fully connected
BD-RIS scattering matrices, the unitary Cauchy-Schwarz power upper bound, and the exact
necessary and sufficient rotated-magnitude matching condition for achieving the unitary power
bound, following Matteo Nerini, Shanpu Shen, and Bruno Clerckx, *"Closed-Form Global Optimization
of Beyond Diagonal Reconfigurable Intelligent Surfaces"* (`arXiv:2211.06117v1`), Section III
and Subsection III-A.

## Main declarations

* `Papers.arxiv_2211_06117.orthogonalPhaseScattering`: orthogonal congruence
  `V * diagonal (exp (I * d)) * Vᵀ`.
* `Papers.arxiv_2211_06117.isFullyConnectedScattering_orthogonalPhaseScattering`:
  `orthogonalPhaseScattering V d` is complex symmetric and unitary for any orthogonal `V`.
* `Papers.arxiv_2211_06117.singleConnectedOptimalPhase`,
  `Papers.arxiv_2211_06117.singleConnectedNoDirectScattering`,
  `Papers.arxiv_2211_06117.singleConnectedOptimalScattering`: closed-form global optimal phases
  and scattering matrices for single-connected RIS architectures.
* `Papers.arxiv_2211_06117.sisoReceivedPower_le_singleConnectedBound`,
  `Papers.arxiv_2211_06117.sisoReceivedPower_singleConnectedOptimalScattering`: global upper
  bound and tightness for single-connected RIS received signal power.
* `Papers.arxiv_2211_06117.norm_dotProduct_mulVec_le_of_mem_unitaryGroup`: unitary
  Cauchy-Schwarz upper bound on the reflected channel gain.
* `Papers.arxiv_2211_06117.rotatedChannelRI`, `Papers.arxiv_2211_06117.rotatedChannelIT`,
  `Papers.arxiv_2211_06117.orthogonalAlignedScattering`: orthogonally rotated channel vectors
  and phase-aligned scattering matrix.
* `Papers.arxiv_2211_06117.exists_normalizedReceivedPower_orthogonalPhaseScattering_eq_one_iff`:
  necessary and sufficient magnitude-matching condition for an orthogonal basis `V` to achieve the
  normalized unitary power upper bound `1`.
* `Papers.arxiv_2211_06117.normalizedReceivedPower_orthogonalAligned_one_of_dep`:
  global optimality of `V = 1` for `ℂ`-linearly dependent channels.

## Source correspondence

* `\label{eq:T-dec}`: `orthogonalPhaseScattering`, `orthogonalPhaseScattering_def`,
  `isFullyConnectedScattering_orthogonalPhaseScattering`,
  `reactanceScattering_orthogonal_conj_diagonal_eq_orthogonalPhaseScattering`.
* `\label{eq:theta}`: `singleConnectedOptimalPhase`, `singleConnectedNoDirectScattering`,
  `singleConnectedOptimalScattering`, `singleConnectedNoDirectScattering_quadForm`,
  `normalizedReceivedPower_le_singleConnectedBound`,
  `normalizedReceivedPower_singleConnectedNoDirectScattering`,
  `sisoReceivedPower_le_singleConnectedBound`,
  `sisoReceivedPower_singleConnectedOptimalScattering`.
* `\label{eq:PR-hat-decomposition}`: `rotatedChannelRI`, `rotatedChannelIT`,
  `dotProduct_orthogonalPhaseScattering_mulVec`,
  `normalizedReceivedPower_orthogonalPhaseScattering`.
* `\label{eq:opt-single}` and Subsection III-A (L356–358):
  `norm_dotProduct_mulVec_le_of_mem_unitaryGroup`, `orthogonalAlignedScattering`,
  `dotProduct_orthogonalAlignedScattering_mulVec_of_norm_eq`,
  `exists_normalizedReceivedPower_orthogonalPhaseScattering_eq_one_iff`,
  `orthogonalAlignedScattering_one`,
  `normalizedReceivedPower_orthogonalAligned_one_of_dep`.
-/

public section

namespace Papers.arxiv_2211_06117

open Complex Matrix

/-! ### Orthogonal Phase-Congruence Parameterization -/

section OrthogonalPhaseCongruence

variable {n : Type*}

private theorem map_ofReal_transpose (M : Matrix n n ℝ) :
    (Mᵀ).map Complex.ofReal = (M.map Complex.ofReal)ᵀ := by ext i j; rfl

private theorem map_ofReal_one [DecidableEq n] :
    (1 : Matrix n n ℝ).map Complex.ofReal = (1 : Matrix n n ℂ) := by
  ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]

private theorem map_ofReal_mul [Fintype n] (A B : Matrix n n ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private theorem conjTranspose_map_ofReal (M : Matrix n n ℝ) :
    (M.map Complex.ofReal)ᴴ = (M.map Complex.ofReal)ᵀ := by ext i j; simp

private theorem mem_orthogonalGroup_mul' [Fintype n] [DecidableEq n] {V : Matrix n n ℝ}
    (hV : V ∈ orthogonalGroup n ℝ) : Vᵀ * V = 1 := mem_unitaryGroup_iff'.mp hV

/-- Orthogonal congruence `V * diagonal (exp (I * d)) * Vᵀ` of a diagonal unit-modulus phase shift
matrix by a real matrix `V`. -/
noncomputable def orthogonalPhaseScattering [Fintype n] [DecidableEq n] (V : Matrix n n ℝ)
    (d : n → ℝ) : Matrix n n ℂ :=
  V.map Complex.ofReal *
    diagonal (fun i ↦ Complex.exp (Complex.I * (d i : ℂ))) *
    (V.map Complex.ofReal)ᵀ

theorem orthogonalPhaseScattering_def [Fintype n] [DecidableEq n] (V : Matrix n n ℝ)
    (d : n → ℝ) :
    orthogonalPhaseScattering V d =
      V.map Complex.ofReal *
        diagonal (fun i ↦ Complex.exp (Complex.I * (d i : ℂ))) *
        (V.map Complex.ofReal)ᵀ := by rfl

@[simp, grind =]
theorem orthogonalPhaseScattering_one [Fintype n] [DecidableEq n] (d : n → ℝ) :
    orthogonalPhaseScattering (1 : Matrix n n ℝ) d =
      diagonal (fun i ↦ Complex.exp (Complex.I * (d i : ℂ))) := by
  simp [orthogonalPhaseScattering]

/-- For any real orthogonal matrix `V ∈ orthogonalGroup n ℝ` and phase vector `d : n → ℝ`,
`orthogonalPhaseScattering V d` is complex symmetric and unitary. -/
theorem isFullyConnectedScattering_orthogonalPhaseScattering [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} (hV : V ∈ orthogonalGroup n ℝ) (d : n → ℝ) :
    IsFullyConnectedScattering (orthogonalPhaseScattering V d) :=
  Matrix.orthogonal_diagonal_exp_mem_complexSymmetricUnitarySet hV d

/-- The Cayley scattering matrix `reactanceScattering Z0 (V * diagonal lam * Vᵀ)` agrees with
`orthogonalPhaseScattering V d` whenever `d i = arg ((I * lam i - Z0) / (I * lam i + Z0))`. -/
theorem reactanceScattering_orthogonal_conj_diagonal_eq_orthogonalPhaseScattering
    [Fintype n] [DecidableEq n] {Z0 : ℝ} (hZ0 : Z0 ≠ 0) {V : Matrix n n ℝ}
    (hV : V ∈ orthogonalGroup n ℝ) (lam : n → ℝ) :
    reactanceScattering Z0 (V * diagonal lam * Vᵀ) =
      orthogonalPhaseScattering V fun i ↦
        Complex.arg
          ((Complex.I * (lam i : ℂ) - (Z0 : ℂ)) / (Complex.I * (lam i : ℂ) + (Z0 : ℂ))) := by
  rw [reactanceScattering_orthogonal_conj_diagonal hZ0 hV lam, orthogonalPhaseScattering_def]
  have hdiag : (diagonal fun i ↦
        (Complex.I * (lam i : ℂ) - (Z0 : ℂ)) / (Complex.I * (lam i : ℂ) + (Z0 : ℂ))) =
      diagonal fun i ↦ Complex.exp (Complex.I * ((Complex.arg
        ((Complex.I * (lam i : ℂ) - (Z0 : ℂ)) / (Complex.I * (lam i : ℂ) + (Z0 : ℂ)))) : ℂ)) := by
    refine congrArg diagonal (funext fun i ↦ ?_)
    set z := (Complex.I * (lam i : ℂ) - (Z0 : ℂ)) / (Complex.I * (lam i : ℂ) + (Z0 : ℂ))
    have hz : ‖z‖ = 1 := norm_reactanceReflectionCoeff hZ0 (lam i)
    have hpolar := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul, mul_comm (Complex.arg z : ℂ) Complex.I] at hpolar
    exact hpolar.symm
  rw [hdiag]

end OrthogonalPhaseCongruence

/-! ### Single-Connected RIS Closed-Form Optimization -/

section SingleConnectedOptimization

variable {n : Type*}

/-- Closed-form optimal phase shift `-arg (hRI i) - arg (hIT i)` for the `i`-th element of a
single-connected RIS without a direct link. -/
noncomputable def singleConnectedOptimalPhase (hRI hIT : n → ℂ) (i : n) : ℝ :=
  -Complex.arg (hRI i) - Complex.arg (hIT i)

theorem singleConnectedOptimalPhase_def (hRI hIT : n → ℂ) (i : n) :
    singleConnectedOptimalPhase hRI hIT i = -Complex.arg (hRI i) - Complex.arg (hIT i) := by rfl

/-- Closed-form optimal single-connected scattering matrix
`diagonal (fun i ↦ exp (I * singleConnectedOptimalPhase hRI hIT i))` when omitting the direct link
`hRT`. -/
noncomputable def singleConnectedNoDirectScattering [DecidableEq n] (hRI hIT : n → ℂ) :
    Matrix n n ℂ :=
  diagonal fun i ↦ Complex.exp (Complex.I * (singleConnectedOptimalPhase hRI hIT i : ℂ))

theorem singleConnectedNoDirectScattering_def [DecidableEq n] (hRI hIT : n → ℂ) :
    singleConnectedNoDirectScattering hRI hIT =
      diagonal fun i ↦
        Complex.exp (Complex.I * (singleConnectedOptimalPhase hRI hIT i : ℂ)) := by rfl

/-- Closed-form optimal single-connected scattering matrix aligning the reflected cascade with
the direct link `hRT` via `exp (I * arg hRT) • singleConnectedNoDirectScattering hRI hIT`. -/
noncomputable def singleConnectedOptimalScattering [DecidableEq n] (hRT : ℂ)
    (hRI hIT : n → ℂ) : Matrix n n ℂ :=
  Complex.exp (Complex.I * (Complex.arg hRT : ℂ)) • singleConnectedNoDirectScattering hRI hIT

theorem singleConnectedOptimalScattering_def [DecidableEq n] (hRT : ℂ) (hRI hIT : n → ℂ) :
    singleConnectedOptimalScattering hRT hRI hIT =
      Complex.exp (Complex.I * (Complex.arg hRT : ℂ)) •
        singleConnectedNoDirectScattering hRI hIT := by rfl

/-- The direct-free optimal single-connected matrix satisfies `IsSingleConnectedScattering`. -/
theorem isSingleConnectedScattering_singleConnectedNoDirectScattering [DecidableEq n]
    (hRI hIT : n → ℂ) :
    IsSingleConnectedScattering (singleConnectedNoDirectScattering hRI hIT) := by
  rw [singleConnectedNoDirectScattering_def, isSingleConnectedScattering_diagonal_iff]
  intro i; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

/-- The full optimal single-connected scattering matrix satisfies `IsSingleConnectedScattering`. -/
theorem isSingleConnectedScattering_singleConnectedOptimalScattering [DecidableEq n]
    (hRT : ℂ) (hRI hIT : n → ℂ) :
    IsSingleConnectedScattering (singleConnectedOptimalScattering hRT hRI hIT) := by
  rw [singleConnectedOptimalScattering_def]
  exact (isSingleConnectedScattering_singleConnectedNoDirectScattering hRI hIT).smul_exp_I
    (Complex.arg hRT)

private theorem mul_exp_neg_I_arg (z : ℂ) :
    z * Complex.exp (Complex.I * (-Complex.arg z : ℂ)) = (‖z‖ : ℂ) := by
  calc
    z * Complex.exp (Complex.I * (-Complex.arg z : ℂ))
      = ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) *
          Complex.exp (-((Complex.arg z : ℂ) * Complex.I)) := by
        rw [Complex.norm_mul_exp_arg_mul_I]; congr 2; ring
    _ = (‖z‖ : ℂ) * (Complex.exp ((Complex.arg z : ℂ) * Complex.I) *
          Complex.exp (-((Complex.arg z : ℂ) * Complex.I))) := by ring
    _ = (‖z‖ : ℂ) := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

/-- The quadratic form `hRI ⬝ᵥ (singleConnectedNoDirectScattering hRI hIT *ᵥ hIT)` evaluates to
the nonnegative real sum `∑ i, ‖hRI i * hIT i‖`. -/
@[simp, grind =]
theorem singleConnectedNoDirectScattering_quadForm [Fintype n] [DecidableEq n]
    (hRI hIT : n → ℂ) :
    hRI ⬝ᵥ (singleConnectedNoDirectScattering hRI hIT *ᵥ hIT) =
      ((∑ i : n, ‖hRI i * hIT i‖ : ℝ) : ℂ) := by
  rw [singleConnectedNoDirectScattering_def, Complex.ofReal_sum]
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [singleConnectedOptimalPhase_def, Complex.ofReal_sub, Complex.ofReal_neg]
  have hexp :
      Complex.exp (Complex.I * (-(Complex.arg (hRI i) : ℂ) - (Complex.arg (hIT i) : ℂ))) =
        Complex.exp (Complex.I * (-Complex.arg (hRI i) : ℂ)) *
          Complex.exp (Complex.I * (-Complex.arg (hIT i) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp]
  calc
    hRI i * (Complex.exp (Complex.I * (-Complex.arg (hRI i) : ℂ)) *
        Complex.exp (Complex.I * (-Complex.arg (hIT i) : ℂ)) * hIT i)
      = (hRI i * Complex.exp (Complex.I * (-Complex.arg (hRI i) : ℂ))) *
          (hIT i * Complex.exp (Complex.I * (-Complex.arg (hIT i) : ℂ))) := by ring
    _ = (‖hRI i‖ : ℂ) * (‖hIT i‖ : ℂ) := by rw [mul_exp_neg_I_arg, mul_exp_neg_I_arg]
    _ = ((‖hRI i * hIT i‖ : ℝ) : ℂ) := by rw [norm_mul, Complex.ofReal_mul]

/-- For any single-connected scattering matrix `Θ`, the reflected channel magnitude
`‖hRI ⬝ᵥ (Θ *ᵥ hIT)‖` is bounded above by `∑ i, ‖hRI i * hIT i‖`. -/
theorem norm_dotProduct_mulVec_le_of_isSingleConnectedScattering [Fintype n] [DecidableEq n]
    (hRI hIT : n → ℂ) {Θ : Matrix n n ℂ} (hΘ : IsSingleConnectedScattering Θ) :
    ‖hRI ⬝ᵥ (Θ *ᵥ hIT)‖ ≤ ∑ i : n, ‖hRI i * hIT i‖ := by
  rw [isSingleConnectedScattering_iff] at hΘ
  rcases hΘ with ⟨d, rfl, hd⟩
  simp only [dotProduct, mulVec_diagonal]
  refine (norm_sum_le Finset.univ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
  rw [norm_mul, norm_mul, hd i, one_mul, ← norm_mul]

/-- For any single-connected scattering matrix `Θ`, the normalized received signal power is bounded
above by `(∑ i, ‖hRI i * hIT i‖) ^ 2`. -/
theorem normalizedReceivedPower_le_singleConnectedBound [Fintype n] [DecidableEq n]
    (hRI hIT : n → ℂ) {Θ : Matrix n n ℂ} (hΘ : IsSingleConnectedScattering Θ) :
    normalizedReceivedPower hRI hIT Θ ≤ (∑ i : n, ‖hRI i * hIT i‖) ^ 2 := by
  rw [normalizedReceivedPower_def]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_dotProduct_mulVec_le_of_isSingleConnectedScattering hRI hIT hΘ) 2

/-- The closed-form matrix `singleConnectedNoDirectScattering hRI hIT` achieves the single-connected
normalized received power upper bound `(∑ i, ‖hRI i * hIT i‖) ^ 2`. -/
@[simp, grind =]
theorem normalizedReceivedPower_singleConnectedNoDirectScattering [Fintype n] [DecidableEq n]
    (hRI hIT : n → ℂ) :
    normalizedReceivedPower hRI hIT (singleConnectedNoDirectScattering hRI hIT) =
      (∑ i : n, ‖hRI i * hIT i‖) ^ 2 := by
  rw [normalizedReceivedPower_def, singleConnectedNoDirectScattering_quadForm, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- For any single-connected scattering matrix `Θ` and nonnegative transmit power `0 ≤ PT`, the
SISO received signal power is bounded above by `PT * (‖hRT‖ + ∑ i, ‖hRI i * hIT i‖) ^ 2`. -/
theorem sisoReceivedPower_le_singleConnectedBound [Fintype n] [DecidableEq n] {PT : ℝ}
    (hPT : 0 ≤ PT) (hRT : ℂ) (hRI hIT : n → ℂ) {Θ : Matrix n n ℂ}
    (hΘ : IsSingleConnectedScattering Θ) :
    sisoReceivedPower PT hRT hRI hIT Θ ≤ PT * (‖hRT‖ + ∑ i : n, ‖hRI i * hIT i‖) ^ 2 := by
  rw [sisoReceivedPower_def, sisoChannel_def]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) hPT
  exact (norm_add_le hRT _).trans
    (add_le_add_right (norm_dotProduct_mulVec_le_of_isSingleConnectedScattering hRI hIT hΘ) _)

/-- The closed-form scattering matrix `singleConnectedOptimalScattering hRT hRI hIT` achieves the
single-connected SISO received power upper bound `PT * (‖hRT‖ + ∑ i, ‖hRI i * hIT i‖) ^ 2`. -/
@[simp, grind =]
theorem sisoReceivedPower_singleConnectedOptimalScattering [Fintype n] [DecidableEq n]
    (PT : ℝ) (hRT : ℂ) (hRI hIT : n → ℂ) :
    sisoReceivedPower PT hRT hRI hIT (singleConnectedOptimalScattering hRT hRI hIT) =
      PT * (‖hRT‖ + ∑ i : n, ‖hRI i * hIT i‖) ^ 2 := by
  rw [sisoReceivedPower_def, sisoChannel_def, singleConnectedOptimalScattering_def, smul_mulVec,
    dotProduct_smul, smul_eq_mul, singleConnectedNoDirectScattering_quadForm]
  have hRT_polar : hRT = Complex.exp (Complex.I * (Complex.arg hRT : ℂ)) * (‖hRT‖ : ℂ) := by
    calc
      hRT = (‖hRT‖ : ℂ) * Complex.exp ((Complex.arg hRT : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I hRT).symm
      _ = Complex.exp (Complex.I * (Complex.arg hRT : ℂ)) * (‖hRT‖ : ℂ) := by
        rw [mul_comm, mul_comm Complex.I]
  have hchan : hRT + Complex.exp (Complex.I * (Complex.arg hRT : ℂ)) *
        ((∑ i : n, ‖hRI i * hIT i‖ : ℝ) : ℂ) =
      Complex.exp (Complex.I * (Complex.arg hRT : ℂ)) *
        ((‖hRT‖ + ∑ i : n, ‖hRI i * hIT i‖ : ℝ) : ℂ) := by
    nth_rw 1 [hRT_polar]; rw [Complex.ofReal_add, mul_add]
  rw [hchan, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

end SingleConnectedOptimization

/-! ### Unitary Cauchy-Schwarz Bound and Orthogonal Spectral Optimality Condition -/

section UnitaryDecomposition

variable {n : Type*} [Fintype n]

/-- Multiplying a complex vector `v` by a unitary matrix `Θ ∈ unitaryGroup n ℂ` preserves its
Euclidean `L²` norm. -/
theorem norm_toLp_mulVec_of_mem_unitaryGroup [DecidableEq n] {Θ : Matrix n n ℂ}
    (hΘ : Θ ∈ unitaryGroup n ℂ) (v : n → ℂ) :
    ‖WithLp.toLp 2 (Θ *ᵥ v)‖ = ‖WithLp.toLp 2 v‖ := by
  have hunit : Θᴴ * Θ = 1 := mem_unitaryGroup_iff'.mp hΘ
  have hdot : star (Θ *ᵥ v) ⬝ᵥ (Θ *ᵥ v) = star v ⬝ᵥ v := by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hunit, vecMul_one]
  have hnorm_sq : ∀ w : n → ℂ, ((‖WithLp.toLp 2 w‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := fun w ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((‖w i‖ ^ 2 : ℝ) : ℂ) = star (w i) * w i
    rw [mul_comm (star _), RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hsq : ‖WithLp.toLp 2 (Θ *ᵥ v)‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 :=
    Complex.ofReal_injective (by rw [hnorm_sq, hnorm_sq, hdot])
  nlinarith [norm_nonneg (WithLp.toLp 2 (Θ *ᵥ v)), norm_nonneg (WithLp.toLp 2 v)]

theorem norm_toLp_star (v : n → ℂ) :
    ‖WithLp.toLp 2 (star v)‖ = ‖WithLp.toLp 2 v‖ := by
  have hsq : ‖WithLp.toLp 2 (star v)‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2]
  nlinarith [norm_nonneg (WithLp.toLp 2 (star v)), norm_nonneg (WithLp.toLp 2 v)]

/-- For any unitary matrix `Θ ∈ unitaryGroup n ℂ`, the reflected channel magnitude
`‖hRI ⬝ᵥ (Θ *ᵥ hIT)‖` is bounded above by `‖hRI‖₂ * ‖hIT‖₂`. -/
theorem norm_dotProduct_mulVec_le_of_mem_unitaryGroup [DecidableEq n] (hRI hIT : n → ℂ)
    {Θ : Matrix n n ℂ} (hΘ : Θ ∈ unitaryGroup n ℂ) :
    ‖hRI ⬝ᵥ (Θ *ᵥ hIT)‖ ≤ ‖WithLp.toLp 2 hRI‖ * ‖WithLp.toLp 2 hIT‖ := by
  have hinner : hRI ⬝ᵥ (Θ *ᵥ hIT) =
      @inner ℂ _ _ (WithLp.toLp 2 (star hRI)) (WithLp.toLp 2 (Θ *ᵥ hIT)) := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [hinner]
  refine (norm_inner_le_norm (WithLp.toLp 2 (star hRI)) (WithLp.toLp 2 (Θ *ᵥ hIT))).trans ?_
  rw [norm_toLp_star, norm_toLp_mulVec_of_mem_unitaryGroup hΘ]

/-- For any unitary matrix `Θ ∈ unitaryGroup n ℂ`, the normalized received signal power is bounded
above by `‖hRI‖₂ ^ 2 * ‖hIT‖₂ ^ 2`. -/
theorem normalizedReceivedPower_le_of_mem_unitaryGroup [DecidableEq n] (hRI hIT : n → ℂ)
    {Θ : Matrix n n ℂ} (hΘ : Θ ∈ unitaryGroup n ℂ) :
    normalizedReceivedPower hRI hIT Θ ≤
      ‖WithLp.toLp 2 hRI‖ ^ 2 * ‖WithLp.toLp 2 hIT‖ ^ 2 := by
  rw [normalizedReceivedPower_def, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_dotProduct_mulVec_le_of_mem_unitaryGroup hRI hIT hΘ) 2

/-- Orthogonally rotated RIS-to-receiver channel vector `hRI ᵥ* V.map Complex.ofReal`. -/
def rotatedChannelRI (hRI : n → ℂ) (V : Matrix n n ℝ) : n → ℂ :=
  hRI ᵥ* V.map Complex.ofReal

theorem rotatedChannelRI_def (hRI : n → ℂ) (V : Matrix n n ℝ) :
    rotatedChannelRI hRI V = hRI ᵥ* V.map Complex.ofReal := by rfl

/-- Orthogonally rotated transmitter-to-RIS channel vector `(V.map Complex.ofReal)ᵀ *ᵥ hIT`. -/
def rotatedChannelIT (hIT : n → ℂ) (V : Matrix n n ℝ) : n → ℂ :=
  (V.map Complex.ofReal)ᵀ *ᵥ hIT

theorem rotatedChannelIT_def (hIT : n → ℂ) (V : Matrix n n ℝ) :
    rotatedChannelIT hIT V = (V.map Complex.ofReal)ᵀ *ᵥ hIT := by rfl

@[simp, grind =]
theorem rotatedChannelRI_one [DecidableEq n] (hRI : n → ℂ) :
    rotatedChannelRI hRI (1 : Matrix n n ℝ) = hRI := by
  simp [rotatedChannelRI_def]

@[simp, grind =]
theorem rotatedChannelIT_one [DecidableEq n] (hIT : n → ℂ) :
    rotatedChannelIT hIT (1 : Matrix n n ℝ) = hIT := by
  simp [rotatedChannelIT_def]

private theorem map_ofReal_mem_unitaryGroup [DecidableEq n] {V : Matrix n n ℝ}
    (hV : V ∈ orthogonalGroup n ℝ) :
    V.map Complex.ofReal ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff']
  change (V.map Complex.ofReal)ᴴ * V.map Complex.ofReal = 1
  rw [conjTranspose_map_ofReal, ← map_ofReal_transpose, ← map_ofReal_mul,
    mem_orthogonalGroup_mul' hV, map_ofReal_one]

private theorem transpose_map_ofReal_mem_unitaryGroup [DecidableEq n] {V : Matrix n n ℝ}
    (hV : V ∈ orthogonalGroup n ℝ) :
    (V.map Complex.ofReal)ᵀ ∈ unitaryGroup n ℂ := by
  rw [← map_ofReal_transpose]
  refine map_ofReal_mem_unitaryGroup ?_
  rw [mem_unitaryGroup_iff]
  exact mem_orthogonalGroup_mul' hV

/-- Rotating `hRI` by an orthogonal matrix `V ∈ orthogonalGroup n ℝ` preserves its `L²` norm. -/
@[simp, grind =]
theorem norm_toLp_rotatedChannelRI [DecidableEq n] (hRI : n → ℂ) {V : Matrix n n ℝ}
    (hV : V ∈ orthogonalGroup n ℝ) :
    ‖WithLp.toLp 2 (rotatedChannelRI hRI V)‖ = ‖WithLp.toLp 2 hRI‖ := by
  rw [rotatedChannelRI_def, ← mulVec_transpose]
  exact norm_toLp_mulVec_of_mem_unitaryGroup (transpose_map_ofReal_mem_unitaryGroup hV) hRI

/-- Rotating `hIT` by an orthogonal matrix `V ∈ orthogonalGroup n ℝ` preserves its `L²` norm. -/
@[simp, grind =]
theorem norm_toLp_rotatedChannelIT [DecidableEq n] (hIT : n → ℂ) {V : Matrix n n ℝ}
    (hV : V ∈ orthogonalGroup n ℝ) :
    ‖WithLp.toLp 2 (rotatedChannelIT hIT V)‖ = ‖WithLp.toLp 2 hIT‖ := by
  rw [rotatedChannelIT_def]
  exact norm_toLp_mulVec_of_mem_unitaryGroup (transpose_map_ofReal_mem_unitaryGroup hV) hIT

/-- Under an orthogonal congruence `orthogonalPhaseScattering V d`, the quadratic form
`hRI ⬝ᵥ (orthogonalPhaseScattering V d *ᵥ hIT)` reduces to a diagonal phase-shift quadratic form
on the rotated channels `rotatedChannelRI hRI V` and `rotatedChannelIT hIT V`. -/
theorem dotProduct_orthogonalPhaseScattering_mulVec [DecidableEq n] (hRI hIT : n → ℂ)
    (V : Matrix n n ℝ) (d : n → ℝ) :
    hRI ⬝ᵥ (orthogonalPhaseScattering V d *ᵥ hIT) =
      rotatedChannelRI hRI V ⬝ᵥ
        (diagonal (fun i ↦ Complex.exp (Complex.I * (d i : ℂ))) *ᵥ
          rotatedChannelIT hIT V) := by
  rw [orthogonalPhaseScattering_def, rotatedChannelRI_def, rotatedChannelIT_def,
    Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_mulVec]

/-- Under `orthogonalPhaseScattering V d`, the normalized received signal power reduces to the
single-connected normalized received power on the rotated channels. -/
theorem normalizedReceivedPower_orthogonalPhaseScattering [DecidableEq n] (hRI hIT : n → ℂ)
    (V : Matrix n n ℝ) (d : n → ℝ) :
    normalizedReceivedPower hRI hIT (orthogonalPhaseScattering V d) =
      normalizedReceivedPower (rotatedChannelRI hRI V) (rotatedChannelIT hIT V)
        (diagonal fun i ↦ Complex.exp (Complex.I * (d i : ℂ))) := by
  simp [normalizedReceivedPower_def, dotProduct_orthogonalPhaseScattering_mulVec]

/-- Phase-aligned orthogonal scattering matrix `V * D * Vᵀ` obtained by applying the closed-form
single-connected optimal phase shifts to the rotated channels `rotatedChannelRI hRI V` and
`rotatedChannelIT hIT V`. -/
noncomputable def orthogonalAlignedScattering [DecidableEq n] (hRI hIT : n → ℂ)
    (V : Matrix n n ℝ) : Matrix n n ℂ :=
  orthogonalPhaseScattering V
    (singleConnectedOptimalPhase (rotatedChannelRI hRI V) (rotatedChannelIT hIT V))

theorem orthogonalAlignedScattering_def [DecidableEq n] (hRI hIT : n → ℂ) (V : Matrix n n ℝ) :
    orthogonalAlignedScattering hRI hIT V =
      orthogonalPhaseScattering V
        (singleConnectedOptimalPhase (rotatedChannelRI hRI V) (rotatedChannelIT hIT V)) := by rfl

/-- For any `V ∈ orthogonalGroup n ℝ`, `orthogonalAlignedScattering hRI hIT V` is a valid
fully-connected scattering matrix. -/
theorem isFullyConnectedScattering_orthogonalAlignedScattering [DecidableEq n]
    (hRI hIT : n → ℂ) {V : Matrix n n ℝ} (hV : V ∈ orthogonalGroup n ℝ) :
    IsFullyConnectedScattering (orthogonalAlignedScattering hRI hIT V) := by
  rw [orthogonalAlignedScattering_def]
  exact isFullyConnectedScattering_orthogonalPhaseScattering hV _

/-- The quadratic form of `orthogonalAlignedScattering hRI hIT V` evaluates to the sum of entrywise
product norms of the rotated channels. -/
@[simp, grind =]
theorem dotProduct_orthogonalAlignedScattering_mulVec [DecidableEq n] (hRI hIT : n → ℂ)
    (V : Matrix n n ℝ) :
    hRI ⬝ᵥ (orthogonalAlignedScattering hRI hIT V *ᵥ hIT) =
      ((∑ i : n, ‖rotatedChannelRI hRI V i * rotatedChannelIT hIT V i‖ : ℝ) : ℂ) := by
  rw [orthogonalAlignedScattering_def, dotProduct_orthogonalPhaseScattering_mulVec]
  exact singleConnectedNoDirectScattering_quadForm (rotatedChannelRI hRI V) (rotatedChannelIT hIT V)

/-- If an orthogonal matrix `V ∈ orthogonalGroup n ℝ` equalizes the entrywise magnitudes of the
rotated channels (`∀ i, ‖rotatedChannelRI hRI V i‖ = ‖rotatedChannelIT hIT V i‖`), then
`orthogonalAlignedScattering hRI hIT V` achieves a real positive reflected channel response equal
to `‖hRI‖₂ ^ 2`. -/
theorem dotProduct_orthogonalAlignedScattering_mulVec_of_norm_eq [DecidableEq n]
    (hRI hIT : n → ℂ) {V : Matrix n n ℝ} (hV : V ∈ orthogonalGroup n ℝ)
    (heq : ∀ i, ‖rotatedChannelRI hRI V i‖ = ‖rotatedChannelIT hIT V i‖) :
    hRI ⬝ᵥ (orthogonalAlignedScattering hRI hIT V *ᵥ hIT) =
      ((‖WithLp.toLp 2 hRI‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct_orthogonalAlignedScattering_mulVec]
  congr 1
  calc
    ∑ i : n, ‖rotatedChannelRI hRI V i * rotatedChannelIT hIT V i‖
      = ∑ i : n, ‖rotatedChannelRI hRI V i‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, ← heq i, sq]
    _ = ‖WithLp.toLp 2 (rotatedChannelRI hRI V)‖ ^ 2 :=
        (PiLp.norm_sq_eq_of_L2 (fun _ : n ↦ ℂ) (WithLp.toLp 2 (rotatedChannelRI hRI V))).symm
    _ = ‖WithLp.toLp 2 hRI‖ ^ 2 := by rw [norm_toLp_rotatedChannelRI hRI hV]

/-- For unit-norm channels `‖hRI‖₂ = 1` and `‖hIT‖₂ = 1` and `V ∈ orthogonalGroup n ℝ`, there exists
a phase vector `d : n → ℝ` such that `orthogonalPhaseScattering V d` achieves the normalized
received signal power upper bound `1` if and only if the rotated channels have matching entrywise
magnitudes `‖rotatedChannelRI hRI V i‖ = ‖rotatedChannelIT hIT V i‖` for every `i`. -/
theorem exists_normalizedReceivedPower_orthogonalPhaseScattering_eq_one_iff [DecidableEq n]
    {hRI hIT : n → ℂ} (hRI_norm : ‖WithLp.toLp 2 hRI‖ = 1)
    (hIT_norm : ‖WithLp.toLp 2 hIT‖ = 1) {V : Matrix n n ℝ}
    (hV : V ∈ orthogonalGroup n ℝ) :
    (∃ d : n → ℝ, normalizedReceivedPower hRI hIT (orthogonalPhaseScattering V d) = 1) ↔
      ∀ i, ‖rotatedChannelRI hRI V i‖ = ‖rotatedChannelIT hIT V i‖ := by
  constructor
  · rintro ⟨d, hd⟩
    set a : n → ℝ := fun i ↦ ‖rotatedChannelRI hRI V i‖
    set b : n → ℝ := fun i ↦ ‖rotatedChannelIT hIT V i‖
    have ha_sum : ∑ i : n, a i ^ 2 = 1 := by
      have h := PiLp.norm_sq_eq_of_L2 (fun _ : n ↦ ℂ) (WithLp.toLp 2 (rotatedChannelRI hRI V))
      rw [norm_toLp_rotatedChannelRI hRI hV, hRI_norm, one_pow] at h
      exact h.symm
    have hb_sum : ∑ i : n, b i ^ 2 = 1 := by
      have h := PiLp.norm_sq_eq_of_L2 (fun _ : n ↦ ℂ) (WithLp.toLp 2 (rotatedChannelIT hIT V))
      rw [norm_toLp_rotatedChannelIT hIT hV, hIT_norm, one_pow] at h
      exact h.symm
    have hD : IsSingleConnectedScattering
        (diagonal fun i ↦ Complex.exp (Complex.I * (d i : ℂ))) := by
      rw [isSingleConnectedScattering_diagonal_iff]
      intro i; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have hle : normalizedReceivedPower hRI hIT (orthogonalPhaseScattering V d) ≤
        (∑ i : n, a i * b i) ^ 2 := by
      rw [normalizedReceivedPower_orthogonalPhaseScattering]
      refine (normalizedReceivedPower_le_singleConnectedBound _ _ hD).trans (le_of_eq ?_)
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ norm_mul (rotatedChannelRI hRI V i) _
    rw [hd] at hle
    have hab_nonneg : 0 ≤ ∑ i : n, a i * b i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hab_ge_one : 1 ≤ ∑ i : n, a i * b i := by nlinarith
    have hdiff_sum : ∑ i : n, (a i - b i) ^ 2 ≤ 0 := by
      have hid : ∑ i : n, (a i - b i) ^ 2 =
          ∑ i : n, a i ^ 2 + ∑ i : n, b i ^ 2 - 2 * ∑ i : n, a i * b i := by
        calc
          ∑ i : n, (a i - b i) ^ 2
            = ∑ i : n, ((a i ^ 2 + b i ^ 2) - 2 * (a i * b i)) :=
              Finset.sum_congr rfl fun i _ ↦ by ring
          _ = ∑ i : n, a i ^ 2 + ∑ i : n, b i ^ 2 - 2 * ∑ i : n, a i * b i := by
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    have hdiff_zero : ∑ i : n, (a i - b i) ^ 2 = 0 :=
      le_antisymm hdiff_sum (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    intro i
    have hi : (a i - b i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (a j - b j)).mp hdiff_zero i
        (Finset.mem_univ i)
    linarith [sq_eq_zero_iff.mp hi]
  · intro heq
    refine ⟨singleConnectedOptimalPhase (rotatedChannelRI hRI V) (rotatedChannelIT hIT V), ?_⟩
    change normalizedReceivedPower hRI hIT (orthogonalAlignedScattering hRI hIT V) = 1
    rw [normalizedReceivedPower_def, dotProduct_orthogonalAlignedScattering_mulVec_of_norm_eq hRI
      hIT hV heq, hRI_norm]
    simp

/-- For the identity matrix `V = 1`, `orthogonalAlignedScattering hRI hIT 1` reduces directly to
the single-connected closed-form scattering matrix `singleConnectedNoDirectScattering hRI hIT`. -/
@[simp, grind =]
theorem orthogonalAlignedScattering_one [DecidableEq n] (hRI hIT : n → ℂ) :
    orthogonalAlignedScattering hRI hIT (1 : Matrix n n ℝ) =
      singleConnectedNoDirectScattering hRI hIT := by
  rw [orthogonalAlignedScattering_def, orthogonalPhaseScattering_one, rotatedChannelRI_one,
    rotatedChannelIT_one, singleConnectedNoDirectScattering_def]

/-- Linearly dependent channels (`main.tex`, Subsection III-A, L356–358): whenever `hRI` and `hIT`
are `ℂ`-linearly dependent, choosing `V = 1` in `orthogonalAlignedScattering` reduces to
`singleConnectedNoDirectScattering hRI hIT` and attains the normalized unitary power upper bound
`‖hRI‖₂ ^ 2 * ‖hIT‖₂ ^ 2` (and `1` when both channels have unit norm). -/
theorem normalizedReceivedPower_orthogonalAligned_one_of_dep
    [DecidableEq n] {hRI hIT : n → ℂ} (hdep : ¬LinearIndependent ℂ ![hRI, hIT]) :
    normalizedReceivedPower hRI hIT (orthogonalAlignedScattering hRI hIT 1) =
      ‖WithLp.toLp 2 hRI‖ ^ 2 * ‖WithLp.toLp 2 hIT‖ ^ 2 := by
  rw [orthogonalAlignedScattering_one, normalizedReceivedPower_singleConnectedNoDirectScattering]
  rw [Fintype.not_linearIndependent_iff] at hdep
  rcases hdep with ⟨c, hsum, i₀, hi₀⟩
  have hlin : c 0 • hRI + c 1 • hIT = 0 := by
    simpa [Fin.sum_univ_two] using hsum
  by_cases hc1 : c 1 = 0
  · have hc0 : c 0 ≠ 0 := by
      fin_cases i₀
      · exact hi₀
      · exact absurd hc1 hi₀
    have hRI0 : hRI = 0 := by
      have h : c 0 • hRI = 0 := by simpa [hc1] using hlin
      exact (smul_eq_zero.mp h).resolve_left hc0
    subst hRI0
    simp
  · let a : ℂ := -(c 0) / c 1
    have hIT_eq : hIT = a • hRI := by
      have h1 : c 1 • hIT = -(c 0) • hRI := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_right hlin
      calc
        hIT = (c 1)⁻¹ • (c 1 • hIT) := (inv_smul_smul₀ hc1 hIT).symm
        _ = (c 1)⁻¹ • (-(c 0) • hRI) := by rw [h1]
        _ = a • hRI := by
            rw [smul_smul]
            congr 1
            dsimp only [a]
            ring
    subst hIT_eq
    have hsum_eq : ∑ i : n, ‖hRI i * (a • hRI) i‖ = ‖a‖ * ‖WithLp.toLp 2 hRI‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
      ring
    have hnorm_a : ‖WithLp.toLp 2 (a • hRI)‖ ^ 2 = ‖a‖ ^ 2 * ‖WithLp.toLp 2 hRI‖ ^ 2 := by
      have hsmul : WithLp.toLp 2 (a • hRI) = a • WithLp.toLp 2 hRI := rfl
      rw [hsmul, norm_smul, mul_pow]
    rw [hsum_eq, hnorm_a]
    ring

end UnitaryDecomposition

end Papers.arxiv_2211_06117
