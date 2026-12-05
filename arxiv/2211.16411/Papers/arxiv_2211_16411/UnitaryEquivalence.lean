module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. B. Watson, Z. E. Musielak, "On The
   Physical Non-Equivalence of Chiral Bases", arXiv:2211.16411 (v1),
   https://arxiv.org/abs/2211.16411. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16411.CDEParityTriviality

/-!
# Unitary Equivalences Between Parity-Eigenstate CDE Solutions and Dirac Solutions

This module proves that at odd multiples `α = (2 k + 1) π`, every rest-frame positive-energy
CDE solution is already an intrinsic parity eigenspinor with eigenvalue `-λ`, and establishes
three explicit unitary equivalences:

1. `unitary_equivalence_at_pi` / `unitary_equivalence_at_pi_symm`: at `α = π ≠ 0`, the nontrivial
   unitary transformations `U(∓π) = ∓i γ⁵ ≠ 1` give a bijection between
   `restPosCDEParitySet d m π lam` and `restPosDiracSet d m`.
2. `unitary_equivalence_at_zero_by_parity`: at `α = 0`, for any valid parity phase `lam`, the
   nontrivial unitary parity operator `P̂ = λ γ⁰ ≠ 1` maps `restPosCDEParitySet d m 0 lam`
   bijectively onto `restPosDiracSet d m`.
3. `covariant_parity_unitary_equivalence`: for every chiral angle `α : ℝ`, `U(α)` maps the
   positive-energy parity-eigenstate Dirac solutions bijectively onto the positive-energy CDE
   solutions that are eigenstates of the covariant parity operator
   `covariantParitySpinorOp lam d α = U(α) P̂ U(-α)`.

All results are proved under standard Lean axioms.

## Main declarations

* `rest_positiveEnergy_cde_at_odd_pi_is_parityEigen`
* `chiralRotation_pi_ne_one`, `chiralRotation_neg_pi_ne_one`
* `unitary_equivalence_at_pi`, `unitary_equivalence_at_pi_symm`
* `unitary_equivalence_at_zero_by_parity`
* `covariantParitySpinorOp`, `covariant_parity_unitary_equivalence`

## Source correspondence

* Section 3 (`main.tex:119-128, 165-167`, `arXiv:2211.16411v1`): rest-frame parity eigenstates at
  odd multiples of `π`, unitary equivalences at `α = π` and `α = 0`, and covariant-parity
  unitary equivalence for every `α : ℝ`.

## Formalization Notes

Supplies the constructive unitary bijections used to refute `main.tex:165-167` and Footnote 2.
-/

public section

namespace Papers.arxiv_2211_16411

open Matrix

/-! ## Unitary equivalence at `α = π`, `α = 0`, and under covariant parity -/

/-- At odd multiples `α = (2 k + 1) π`, every rest-frame `+E` CDE solution is automatically a
parity eigenspinor with eigenvalue `-λ`. -/
theorem rest_positiveEnergy_cde_at_odd_pi_is_parityEigen {d : DiracMatrices} {m : ℝ} (hm : m ≠ 0)
    (k : ℤ) (lam : ℂ) {w : Fin 4 → ℂ}
    (hcde : SolvesCDE d m (((2 * k + 1 : ℤ) : ℝ) * Real.pi) (restWavePlus m w)) :
    paritySpinorOp lam d *ᵥ w = (-lam) • w := by
  have hα : (((2 * k + 1 : ℤ) : ℝ) * Real.pi) = Real.pi + (k : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  have hcos : Real.cos (((2 * k + 1 : ℤ) : ℝ) * Real.pi) = -1 := by
    rw [hα, Real.cos_add_int_mul_two_pi, Real.cos_pi]
  have hsin : Real.sin (((2 * k + 1 : ℤ) : ℝ) * Real.pi) = 0 := by
    rw [hα, Real.sin_add_int_mul_two_pi, Real.sin_pi]
  have hcf : chiralFactor d (((2 * k + 1 : ℤ) : ℝ) * Real.pi) = -1 := by
    rw [chiralFactor_eq, hcos, hsin]; simp
  rw [restWavePlus_def, solvesCDE_planeWavePlus_iff, slash_rest, Matrix.smul_mulVec, hcf,
    Matrix.neg_mulVec, Matrix.one_mulVec] at hcde
  have hγ : d.γ 0 *ᵥ w = -w :=
    smul_right_injective (Fin 4 → ℂ) (Complex.ofReal_ne_zero.mpr hm) hcde
  rw [paritySpinorOp_apply, Matrix.smul_mulVec, hγ, smul_neg, neg_smul]

/-- For any Dirac representation `d`, `U(π) = i γ⁵ ≠ 1`. -/
theorem chiralRotation_pi_ne_one (d : DiracMatrices) : chiralRotation d Real.pi ≠ 1 := by
  intro h
  have hsq : chiralRotation d Real.pi * chiralRotation d Real.pi = 1 := by
    rw [h, Matrix.one_mul]
  rw [chiralRotation_pi, Matrix.smul_mul, Matrix.mul_smul, smul_smul, γ5_sq,
    Complex.I_mul_I, neg_one_smul] at hsq
  have h00 := congrFun (congrFun hsq 0) 0
  norm_num at h00

/-- For any Dirac representation `d`, `U(-π) = -i γ⁵ ≠ 1`. -/
theorem chiralRotation_neg_pi_ne_one (d : DiracMatrices) :
    chiralRotation d (-Real.pi) ≠ 1 := by
  intro h
  have hinv : chiralRotation d Real.pi = 1 := by
    calc
      chiralRotation d Real.pi = chiralRotation d Real.pi * 1 := (Matrix.mul_one _).symm
      _ = chiralRotation d Real.pi * chiralRotation d (-Real.pi) := by rw [h]
      _ = 1 := chiralRotation_mul_neg d Real.pi
  exact chiralRotation_pi_ne_one d hinv

/-- At `α = π`, the nontrivial unitary matrix `U(-π) = -i γ⁵` maps `restPosCDEParitySet d m π λ`
bijectively onto `restPosDiracSet d m`. -/
theorem unitary_equivalence_at_pi (d : DiracMatrices) {m : ℝ} (hm : 0 < m) (lam : ℂ) :
    Set.BijOn (fun w ↦ (chiralRotation_unitary d (-Real.pi) : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ w)
      (restPosCDEParitySet d m Real.pi lam) (restPosDiracSet d m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    rw [mem_restPosCDEParitySet_iff] at hw
    rw [mem_restPosDiracSet_iff, coe_chiralRotation_unitary]
    have hwave : restWavePlus m (chiralRotation d (-Real.pi) *ᵥ w) =
        fun x ↦ chiralRotation d (-Real.pi) *ᵥ restWavePlus m w x := by
      ext x i; simp [restWavePlus_apply, Matrix.mulVec_smul]
    rw [hwave, solvesDirac_chiralRotation_neg_iff]
    exact hw.1
  · intro w1 _ w2 _ h
    simp only [coe_chiralRotation_unitary] at h
    calc
      w1 = chiralRotation d Real.pi *ᵥ (chiralRotation d (-Real.pi) *ᵥ w1) :=
          (chiralRotation_mulVec_neg_cancel d Real.pi w1).symm
      _ = chiralRotation d Real.pi *ᵥ (chiralRotation d (-Real.pi) *ᵥ w2) := by rw [h]
      _ = w2 := chiralRotation_mulVec_neg_cancel d Real.pi w2
  · intro w hw
    rw [mem_restPosDiracSet_iff] at hw
    refine ⟨chiralRotation d Real.pi *ᵥ w, ?_, ?_⟩
    · have hcde : SolvesCDE d m Real.pi (restWavePlus m (chiralRotation d Real.pi *ᵥ w)) := by
        have hwave : restWavePlus m (chiralRotation d Real.pi *ᵥ w) =
            fun x ↦ chiralRotation d Real.pi *ᵥ restWavePlus m w x := by
          ext x i; simp [restWavePlus_apply, Matrix.mulVec_smul]
        rw [hwave, solvesCDE_chiralRotation_iff]
        exact hw
      rw [mem_restPosCDEParitySet_iff]
      exact ⟨hcde, -lam,
        rest_positiveEnergy_cde_at_odd_pi_is_parityEigen hm.ne' 0 lam (by simpa using hcde)⟩
    · simp [coe_chiralRotation_unitary]

/-- Inverse direction at `α = π`: `U(π) = i γ⁵` maps `restPosDiracSet d m` bijectively onto
`restPosCDEParitySet d m π λ`. -/
theorem unitary_equivalence_at_pi_symm (d : DiracMatrices) {m : ℝ} (hm : 0 < m) (lam : ℂ) :
    Set.BijOn (fun w ↦ (chiralRotation_unitary d Real.pi : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ w)
      (restPosDiracSet d m) (restPosCDEParitySet d m Real.pi lam) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    rw [mem_restPosDiracSet_iff] at hw
    rw [mem_restPosCDEParitySet_iff, coe_chiralRotation_unitary]
    have hcde : SolvesCDE d m Real.pi (restWavePlus m (chiralRotation d Real.pi *ᵥ w)) := by
      have hwave : restWavePlus m (chiralRotation d Real.pi *ᵥ w) =
          fun x ↦ chiralRotation d Real.pi *ᵥ restWavePlus m w x := by
        ext x i; simp [restWavePlus_apply, Matrix.mulVec_smul]
      rw [hwave, solvesCDE_chiralRotation_iff]
      exact hw
    exact ⟨hcde, -lam,
      rest_positiveEnergy_cde_at_odd_pi_is_parityEigen hm.ne' 0 lam (by simpa using hcde)⟩
  · intro w1 _ w2 _ h
    simp only [coe_chiralRotation_unitary] at h
    calc
      w1 = chiralRotation d (-Real.pi) *ᵥ (chiralRotation d Real.pi *ᵥ w1) :=
          (chiralRotation_neg_mulVec_cancel d Real.pi w1).symm
      _ = chiralRotation d (-Real.pi) *ᵥ (chiralRotation d Real.pi *ᵥ w2) := by rw [h]
      _ = w2 := chiralRotation_neg_mulVec_cancel d Real.pi w2
  · intro w hw
    rw [mem_restPosCDEParitySet_iff] at hw
    refine ⟨chiralRotation d (-Real.pi) *ᵥ w, ?_, ?_⟩
    · rw [mem_restPosDiracSet_iff]
      have hwave : restWavePlus m (chiralRotation d (-Real.pi) *ᵥ w) =
          fun x ↦ chiralRotation d (-Real.pi) *ᵥ restWavePlus m w x := by
        ext x i; simp [restWavePlus_apply, Matrix.mulVec_smul]
      rw [hwave, solvesDirac_chiralRotation_neg_iff]
      exact hw.1
    · simp [coe_chiralRotation_unitary]

/-- At `α = 0`, for any valid parity phase `lam`, the nontrivial unitary parity operator
`P̂ = λ γ⁰` maps `restPosCDEParitySet d m 0 lam` bijectively onto `restPosDiracSet d m`. -/
theorem unitary_equivalence_at_zero_by_parity {lam : ℂ} (hlam : IsParityPhase lam)
    (d : DiracMatrices) {m : ℝ} (hm : 0 < m) :
    Set.BijOn (fun w ↦ (paritySpinorOp_unitary hlam d : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ w)
      (restPosCDEParitySet d m 0 lam) (restPosDiracSet d m) := by
  have hstar : star lam * lam = 1 := isParityPhase_star_mul_self hlam
  have hmul : lam * star lam = 1 := by simpa [mul_comm] using hstar
  have hzero_set : restPosCDEParitySet d m 0 lam = restPosDiracSet d m := by
    ext w
    rw [mem_restPosCDEParitySet_iff, mem_restPosDiracSet_iff, solvesCDE_zero_iff]
    constructor
    · exact fun h ↦ h.1
    · intro hD
      refine ⟨hD, lam, ?_⟩
      have hD' := hD
      rw [restWavePlus_def, solvesDirac_planeWavePlus_iff, slash_rest, Matrix.smul_mulVec] at hD'
      have hγ : d.γ 0 *ᵥ w = w :=
        smul_right_injective (Fin 4 → ℂ) (Complex.ofReal_ne_zero.mpr hm.ne') hD'
      rw [paritySpinorOp_apply, Matrix.smul_mulVec, hγ]
  rw [hzero_set]
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    dsimp only
    rw [mem_restPosDiracSet_iff] at hw ⊢
    rw [coe_paritySpinorOp_unitary]
    rw [restWavePlus_def, solvesDirac_planeWavePlus_iff, slash_rest, Matrix.smul_mulVec] at hw ⊢
    have hγ : d.γ 0 *ᵥ w = w :=
      smul_right_injective (Fin 4 → ℂ) (Complex.ofReal_ne_zero.mpr hm.ne') hw
    rw [paritySpinorOp_apply, Matrix.smul_mulVec, hγ, Matrix.mulVec_smul, hγ]
  · intro w1 _ w2 _ h
    simp only [coe_paritySpinorOp_unitary, paritySpinorOp_apply, Matrix.smul_mulVec] at h
    have h1 := congrArg (fun v ↦ star lam • (d.γ 0 *ᵥ v)) h
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      d.γ_sq_zero, Matrix.one_mulVec, Matrix.one_mulVec, smul_smul, smul_smul, hstar, one_smul,
      one_smul] at h1
    exact h1
  · intro w hw
    refine ⟨star lam • (d.γ 0 *ᵥ w), ?_, ?_⟩
    · rw [mem_restPosDiracSet_iff, restWavePlus_def, solvesDirac_planeWavePlus_iff,
        slash_rest, Matrix.smul_mulVec] at hw ⊢
      have hγ : d.γ 0 *ᵥ w = w :=
        smul_right_injective (Fin 4 → ℂ) (Complex.ofReal_ne_zero.mpr hm.ne') hw
      rw [hγ, Matrix.mulVec_smul, hγ]
    · dsimp only
      simp only [coe_paritySpinorOp_unitary, paritySpinorOp_apply]
      rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, d.γ_sq_zero,
        Matrix.one_mulVec, smul_smul, hmul, one_smul]

/-- The basis-covariant parity operator `U(α) P̂ U(-α)` in the chiral basis `α`. -/
noncomputable def covariantParitySpinorOp (lam : ℂ) (d : DiracMatrices) (α : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  chiralRotation d α * paritySpinorOp lam d * chiralRotation d (-α)

/-- Unapplied defining equation for `covariantParitySpinorOp`. -/
theorem covariantParitySpinorOp_def :
    covariantParitySpinorOp =
      fun lam d α ↦ chiralRotation d α * paritySpinorOp lam d * chiralRotation d (-α) := by rfl

/-- Evaluation of `covariantParitySpinorOp`. -/
@[simp]
theorem covariantParitySpinorOp_apply (lam : ℂ) (d : DiracMatrices) (α : ℝ) :
    covariantParitySpinorOp lam d α =
      chiralRotation d α * paritySpinorOp lam d * chiralRotation d (-α) := by rfl

/-- For ALL chiral angles `α : ℝ`, `U(α)` maps positive-energy parity-eigenstate Dirac
solutions bijectively onto positive-energy CDE solutions that are eigenstates of the
covariant parity operator `covariantParitySpinorOp lam d α`. -/
theorem covariant_parity_unitary_equivalence (d : DiracMatrices) (m α : ℝ) (lam : ℂ) :
    Set.BijOn (fun w ↦ chiralRotation d α *ᵥ w)
      { w ∈ restPosDiracSet d m | ∃ μ : ℂ, paritySpinorOp lam d *ᵥ w = μ • w }
      { w | SolvesCDE d m α (restWavePlus m w) ∧
        ∃ μ : ℂ, covariantParitySpinorOp lam d α *ᵥ w = μ • w } := by
  refine ⟨?_, ?_, ?_⟩
  · rintro w ⟨hwD, μ, heig⟩
    rw [mem_restPosDiracSet_iff] at hwD
    refine ⟨?_, μ, ?_⟩
    · have hwave : restWavePlus m (chiralRotation d α *ᵥ w) =
          fun x ↦ chiralRotation d α *ᵥ restWavePlus m w x := by
        ext x i; simp [restWavePlus_apply, Matrix.mulVec_smul]
      rw [hwave, solvesCDE_chiralRotation_iff]
      exact hwD
    · dsimp only
      calc
        covariantParitySpinorOp lam d α *ᵥ (chiralRotation d α *ᵥ w)
            = (chiralRotation d α * paritySpinorOp lam d * chiralRotation d (-α) *
                chiralRotation d α) *ᵥ w := by
              rw [covariantParitySpinorOp_apply, Matrix.mulVec_mulVec]
        _ = (chiralRotation d α * paritySpinorOp lam d *
              (chiralRotation d (-α) * chiralRotation d α)) *ᵥ w := by
              simp only [Matrix.mul_assoc]
        _ = (chiralRotation d α * paritySpinorOp lam d) *ᵥ w := by
              rw [chiralRotation_neg_mul, Matrix.mul_one]
        _ = chiralRotation d α *ᵥ (paritySpinorOp lam d *ᵥ w) :=
              (Matrix.mulVec_mulVec _ _ _).symm
        _ = μ • (chiralRotation d α *ᵥ w) := by
              rw [heig, Matrix.mulVec_smul]
  · intro w1 _ w2 _ h
    dsimp only at h
    calc
      w1 = chiralRotation d (-α) *ᵥ (chiralRotation d α *ᵥ w1) :=
          (chiralRotation_neg_mulVec_cancel d α w1).symm
      _ = chiralRotation d (-α) *ᵥ (chiralRotation d α *ᵥ w2) := by rw [h]
      _ = w2 := chiralRotation_neg_mulVec_cancel d α w2
  · rintro w ⟨hcde, μ, heig⟩
    refine ⟨chiralRotation d (-α) *ᵥ w, ⟨?_, μ, ?_⟩, chiralRotation_mulVec_neg_cancel d α w⟩
    · rw [mem_restPosDiracSet_iff]
      have hwave : restWavePlus m (chiralRotation d (-α) *ᵥ w) =
          fun x ↦ chiralRotation d (-α) *ᵥ restWavePlus m w x := by
        ext x i; simp [restWavePlus_apply, Matrix.mulVec_smul]
      rw [hwave, solvesDirac_chiralRotation_neg_iff]
      exact hcde
    · have hconj := congrArg (chiralRotation d (-α) *ᵥ ·) heig
      rw [Matrix.mulVec_smul] at hconj
      calc
        paritySpinorOp lam d *ᵥ (chiralRotation d (-α) *ᵥ w)
            = (paritySpinorOp lam d * chiralRotation d (-α)) *ᵥ w :=
              Matrix.mulVec_mulVec _ _ _
        _ = ((chiralRotation d (-α) * chiralRotation d α) *
              paritySpinorOp lam d * chiralRotation d (-α)) *ᵥ w := by
              rw [chiralRotation_neg_mul, Matrix.one_mul]
        _ = (chiralRotation d (-α) *
              (chiralRotation d α * paritySpinorOp lam d * chiralRotation d (-α))) *ᵥ w := by
              simp only [Matrix.mul_assoc]
        _ = chiralRotation d (-α) *ᵥ (covariantParitySpinorOp lam d α *ᵥ w) := by
              rw [← Matrix.mulVec_mulVec, covariantParitySpinorOp_apply]
        _ = μ • (chiralRotation d (-α) *ᵥ w) := hconj

end Papers.arxiv_2211_16411
