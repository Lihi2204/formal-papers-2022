module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Nadeem, Sebastian A. Nugroho,
   Ahmad F. Taha, "Dynamic State Estimation of Nonlinear Differential Algebraic Equation Models
   of Power Networks", arXiv:2206.07623 (v1), https://arxiv.org/abs/2206.07623. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2206_07623.PIObserver

/-!
# Nonlinear NDAE and PI Observer Witnesses and Theorem 1 / Definition 1 Counterexamples

Concrete intended-domain witnesses for the nonlinear NDAE $H_\infty$ observer and Proportional-
Integral (PI) unknown-input observer frameworks, together with compiling counterexamples for the
`Theorem 1` singular-`P` condition and `Definition 1(b)` zero-disturbance strict inequality.

## Main declarations

- `sampleNDAE_isP2Feasible`, `sampleNDAE_isHInftyStable`: non-degenerate index-1 nonlinear NDAE
  witness (`n_d = Fin 1`, `n_a = Fin 1`, `F ≠ 0`, `L ≠ 0`, `B_w ≠ 0`, `D_w ≠ 0`) satisfying
  `IsP2Feasible` and `IsHInftyStable`.
- `samplePI_isP2Feasible`, `samplePI_isHInftyStable`, `samplePI_exp_decay`: non-degenerate
  Proportional-Integral augmented NDAE witness (`n_d = Fin 1`, `n_a = Fin 1`, `n_u = Fin 1`,
  `B_u ≠ 0`, `F ≠ 0`, `B_w ≠ 0`, `D_w ≠ 0`) instantiating `theorem_pi_observer_isHInftyStable`
  and `theorem_pi_observer_zero_disturbance_exp_decay`.
- `singularP_counterexample_theorem1`, `singularP_no_gain_recovery`,
  `singularP_theorem1_not_isHInftyStable`, `def_HInf_zero_disturbance_strict_lt_false`: compiling
  counterexamples documented in `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2206_07623

open Matrix MeasureTheory Set

section SampleNonlinearNDAEWitness

/-- Sample differential-algebraic state index (`n_d = Fin 1`, `n_a = Fin 1`). -/
abbrev SampleStateIdx := Fin 1 ⊕ Fin 1

private abbrev i0 : SampleStateIdx := Sum.inl 0
private abbrev i1 : SampleStateIdx := Sum.inr 0

/-- Canonical descriptor decomposition for `SampleStateIdx`. -/
noncomputable def sampleDesc : DescriptorDecomposition (Fin 1) (Fin 1) :=
  canonicalDescriptorDecomposition (Fin 1) (Fin 1)

/-- Sample stable index-1 linear state matrix `A = diag(-2, -2)`. -/
def sampleA : Matrix SampleStateIdx SampleStateIdx ℝ :=
  fromBlocks (-2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (-2 : Matrix (Fin 1) (Fin 1) ℝ)

/-- Sample non-zero nonlinearity gain matrix `F = [1/2; 0]`. -/
noncomputable def sampleF : Matrix SampleStateIdx (Fin 1) ℝ :=
  fromRows ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0

/-- Sample PMU measurement matrix `C = [1, 1]`. -/
def sampleC : Matrix (Fin 1) SampleStateIdx ℝ :=
  fromCols (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)

/-- Sample disturbance input matrix `B_w = [1; 0]`. -/
def sampleBw : Matrix SampleStateIdx (Fin 1) ℝ :=
  fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) 0

/-- Sample measurement noise feedthrough matrix `D_w = [1]`. -/
def sampleDw : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Sample Lipschitz matrix `G = [1, 0]`. -/
def sampleG : Matrix (Fin 1) SampleStateIdx ℝ :=
  fromCols (1 : Matrix (Fin 1) (Fin 1) ℝ) 0

/-- Sample performance matrix `Γ = [1, 0]`. -/
def sampleGamma : Matrix (Fin 1) SampleStateIdx ℝ :=
  fromCols (1 : Matrix (Fin 1) (Fin 1) ℝ) 0

/-- Sample Lyapunov variable `X = I₂ ≻ 0`. -/
def sampleX : Matrix SampleStateIdx SampleStateIdx ℝ := 1

/-- Sample observer gain variable `R = [1, 1]`. -/
def sampleR : Matrix (Fin 1) SampleStateIdx ℝ :=
  fromCols (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)

/-- Sample algebraic multiplier `Y = [0, 1]`. -/
def sampleY : Matrix (Fin 1) SampleStateIdx ℝ :=
  fromCols 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)

/-- For the sample witness, `P = X * Z + Z_perpT * Y = I₂`. -/
theorem sampleP_eq_one : sampleX * sampleDesc.Z + sampleDesc.perpT * sampleY = 1 := by
  rw [DescriptorDecomposition.perpT_def, sampleDesc, canonicalDescriptorDecomposition_Z,
    canonicalDescriptorDecomposition_M]
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
    simp [sampleX, sampleY, fromBlocks, fromCols, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr]

/-- `sampleX` is symmetric positive definite (`X = I₂ ≻ 0`). -/
theorem sampleX_posDef : sampleX.PosDef := by
  rw [sampleX]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos isSymm_one ?_
  intro v hv
  simp only [star_trivial, one_mulVec]
  rw [← euclideanNorm_sq_eq_dotProduct]
  exact sq_pos_of_pos (euclideanNorm_pos_of_ne_zero hv)

/-- `sampleP` is invertible (`IsUnit P`). -/
theorem sampleP_isUnit : IsUnit (sampleX * sampleDesc.Z + sampleDesc.perpT * sampleY) := by
  rw [sampleP_eq_one]
  exact isUnit_one

/-- `κ * I - Zᵀ * X * Z ≻ 0` at `κ = 2`. -/
theorem sampleKappa_posDef :
    ((2 : ℝ) • (1 : Matrix SampleStateIdx SampleStateIdx ℝ) -
      sampleDesc.Zᵀ * sampleX * sampleDesc.Z).PosDef := by
  rw [sampleDesc, canonicalDescriptorDecomposition_Z, fromBlocks_transpose, transpose_one,
    transpose_zero, sampleX, Matrix.mul_one, fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [fromBlocks]
  · intro v hv
    simp only [star_trivial]
    have hv' : v i0 ≠ 0 ∨ v i1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv
      ext (a | a) <;> fin_cases a <;> simp [h.1, h.2]
    have hq : v ⬝ᵥ
        ((2 : ℝ) • (1 : Matrix SampleStateIdx SampleStateIdx ℝ) -
          fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 0) *ᵥ v =
        v i0 ^ 2 + 2 * v i1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, fromBlocks, i0, i1]
      ring
    rw [hq]
    rcases hv' with h0 | h1
    · have : 0 < v i0 ^ 2 := sq_pos_of_ne_zero h0
      linarith [sq_nonneg (v i1)]
    · have : 0 < v i1 ^ 2 := sq_pos_of_ne_zero h1
      linarith [sq_nonneg (v i0)]

/-- The `(4 × 4)` observer LMI `observerLMI` at `(sampleX, sampleR, sampleY, ε = 1, γ = 2)` is
negative definite (`observerLMI ≺ 0`). -/
theorem sampleObserverLMI_negDef :
    (-(observerLMI sampleA sampleF sampleC sampleBw sampleDw sampleG sampleGamma
      (sampleX * sampleDesc.Z + sampleDesc.perpT * sampleY) sampleR 1 2)).PosDef := by
  have hsymm := observerLMI_isSymm sampleA sampleF sampleC sampleBw sampleDw
    sampleG sampleGamma (sampleX * sampleDesc.Z + sampleDesc.perpT * sampleY) sampleR 1 2
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm.neg ?_
  intro z hz
  simp only [star_trivial]
  rw [Matrix.neg_mulVec, dotProduct_neg, neg_pos]
  let v : SampleStateIdx → ℝ := fun idx ↦ z (Sum.inl (Sum.inl idx))
  let f : Fin 1 → ℝ := fun idx ↦ z (Sum.inl (Sum.inr idx))
  let w : Fin 1 → ℝ := fun idx ↦ z (Sum.inr idx)
  have hz_elim : z = Sum.elim (Sum.elim v f) w := by
    ext ((a | a) | a) <;> rfl
  have hquad := observerNLMI_quadratic_identity sampleA sampleF sampleC sampleBw sampleDw
    sampleG sampleGamma (sampleX * sampleDesc.Z + sampleDesc.perpT * sampleY)
    (((sampleX * sampleDesc.Z + sampleDesc.perpT * sampleY)ᵀ)⁻¹ * sampleRᵀ) 1 2 v f w
  rw [← observerLMI_eq_observerNLMI sampleA sampleF sampleC sampleBw sampleDw
    sampleG sampleGamma sampleP_isUnit sampleR 1 2] at hquad
  have hquad_eval :
      (Sum.elim (Sum.elim v f) w) ⬝ᵥ
        observerLMI sampleA sampleF sampleC sampleBw sampleDw sampleG sampleGamma
          (sampleX * sampleDesc.Z + sampleDesc.perpT * sampleY) sampleR 1 2 *ᵥ
        (Sum.elim (Sum.elim v f) w) =
      2 *
          (((-2 - 1) * v (Sum.inl 0) + -v (Sum.inr 0) + 2⁻¹ * f 0) * v (Sum.inl 0) +
            (-v (Sum.inl 0) + (-2 - 1) * v (Sum.inr 0) + -w 0) * v (Sum.inr 0)) +
        v (Sum.inl 0) * v (Sum.inl 0) - 2 * (w 0 * w 0) +
        (v (Sum.inl 0) * v (Sum.inl 0) - f 0 * f 0) := by
    rw [hquad, sampleP_eq_one, sampleR, transpose_fromCols, transpose_one,
      euclideanNorm_sq_eq_dotProduct, euclideanNorm_sq_eq_dotProduct,
      euclideanNorm_sq_eq_dotProduct, euclideanNorm_sq_eq_dotProduct]
    simp [dotProduct, Fintype.sum_sum_type, Matrix.mulVec,
      sampleA, sampleF, sampleC, sampleBw, sampleDw, sampleG, sampleGamma,
      fromBlocks, fromCols, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.ofNat_apply]
  rw [hz_elim, hquad_eval]
  have hv_ne : v (Sum.inl 0) ≠ 0 ∨ v (Sum.inr 0) ≠ 0 ∨ f 0 ≠ 0 ∨ w 0 ≠ 0 := by
    by_contra h
    push Not at h
    apply hz
    ext ((a | a) | a) <;> fin_cases a <;> simp [v, f, w, h.1, h.2.1, h.2.2.1, h.2.2.2]
  have hrew :
      2 *
          (((-2 - 1) * v (Sum.inl 0) + -v (Sum.inr 0) + 2⁻¹ * f 0) * v (Sum.inl 0) +
            (-v (Sum.inl 0) + (-2 - 1) * v (Sum.inr 0) + -w 0) * v (Sum.inr 0)) +
        v (Sum.inl 0) * v (Sum.inl 0) - 2 * (w 0 * w 0) +
        (v (Sum.inl 0) * v (Sum.inl 0) - f 0 * f 0) =
      -((v (Sum.inl 0) + 2 * v (Sum.inr 0)) ^ 2 +
        (1 / 2 * v (Sum.inl 0) - f 0) ^ 2 +
        (v (Sum.inr 0) + w 0) ^ 2 +
        (11 / 4) * v (Sum.inl 0) ^ 2 + v (Sum.inr 0) ^ 2 + w 0 ^ 2) := by
    ring
  rw [hrew]
  have hs1 : 0 ≤ (v (Sum.inl 0) + 2 * v (Sum.inr 0)) ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ (1 / 2 * v (Sum.inl 0) - f 0) ^ 2 := sq_nonneg _
  have hs3 : 0 ≤ (v (Sum.inr 0) + w 0) ^ 2 := sq_nonneg _
  have hs4 : 0 ≤ v (Sum.inl 0) ^ 2 := sq_nonneg _
  have hs5 : 0 ≤ v (Sum.inr 0) ^ 2 := sq_nonneg _
  have hs6 : 0 ≤ w 0 ^ 2 := sq_nonneg _
  rcases hv_ne with h0 | h1 | hf | hw
  · have : 0 < v (Sum.inl 0) ^ 2 := sq_pos_of_ne_zero h0
    linarith
  · have : 0 < v (Sum.inr 0) ^ 2 := sq_pos_of_ne_zero h1
    linarith
  · by_cases hv0 : v (Sum.inl 0) = 0
    · have : 0 < (1 / 2 * v (Sum.inl 0) - f 0) ^ 2 := by
        rw [hv0]
        simpa only [mul_zero, zero_sub, even_two, Even.neg_pow] using sq_pos_of_ne_zero hf
      linarith
    · have : 0 < v (Sum.inl 0) ^ 2 := sq_pos_of_ne_zero hv0
      linarith
  · have : 0 < w 0 ^ 2 := sq_pos_of_ne_zero hw
    linarith

/-- Joint `IsP2Feasible` certificate on the non-degenerate nonlinear NDAE witness. -/
theorem sampleNDAE_isP2Feasible :
    IsP2Feasible sampleDesc sampleA sampleF sampleC sampleBw sampleDw sampleG sampleGamma
      sampleX sampleR sampleY 1 2 2 := by
  rw [isP2Feasible_def, isP1Feasible_def]
  exact ⟨⟨sampleX_posDef, zero_lt_one, by norm_num, sampleP_isUnit, sampleObserverLMI_negDef⟩,
    by norm_num, sampleKappa_posDef⟩

/-- Joint `IsHInftyStable` witness on the non-degenerate nonlinear NDAE. -/
theorem sampleNDAE_isHInftyStable :
    IsHInftyStable sampleDesc.Z sampleA sampleF sampleC sampleBw sampleDw sampleG sampleGamma
      (((sampleX * sampleDesc.Z + sampleDesc.perpT * sampleY)ᵀ)⁻¹ * sampleRᵀ) 2 := by
  have hP2 := sampleNDAE_isP2Feasible
  rw [isP2Feasible_def] at hP2
  exact theorem_HInfty_observer_isHInftyStable sampleDesc hP2.1

end SampleNonlinearNDAEWitness

section SamplePIObserverWitness

/-- Reordered state index `(n_d ⊕ n_u) ⊕ n_a` for the sample PI observer witness. -/
abbrev SamplePIReordIdx := (Fin 1 ⊕ Fin 1) ⊕ Fin 1

private abbrev piId : SamplePIReordIdx := Sum.inl (Sum.inl 0)
private abbrev piIu : SamplePIReordIdx := Sum.inl (Sum.inr 0)
private abbrev piIa : SamplePIReordIdx := Sum.inr 0

/-- Nonzero control input matrix `B_u = [1; 0]` for the PI observer witness. -/
def samplePIBu : Matrix SampleStateIdx (Fin 1) ℝ :=
  fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) 0

/-- Differential-state output matrix `C = [1, 0]` for the PI observer witness. -/
def samplePIC : Matrix (Fin 1) SampleStateIdx ℝ :=
  fromCols (1 : Matrix (Fin 1) (Fin 1) ℝ) 0

/-- Nonlinearity gain `F = [1/4; 0]` for the PI observer witness. -/
noncomputable def samplePIF : Matrix SampleStateIdx (Fin 1) ℝ :=
  fromRows ((1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0

/-- Disturbance input `B_w = [1/4; 0]` for the PI observer witness. -/
noncomputable def samplePIBw : Matrix SampleStateIdx (Fin 1) ℝ :=
  fromRows ((1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0

/-- Disturbance feedthrough `D_w = [1/4]` for the PI observer witness. -/
noncomputable def samplePIDw : Matrix (Fin 1) (Fin 1) ℝ :=
  (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

/-- Lipschitz matrix `G = [1/2, 0]` for the PI observer witness. -/
noncomputable def samplePIG : Matrix (Fin 1) SampleStateIdx ℝ :=
  fromCols ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0

/-- Augmented performance matrix `Γ_ϱ = [[1/2, 0], 0]` for the PI observer witness. -/
noncomputable def samplePIGamma : Matrix (Fin 1) (SampleStateIdx ⊕ Fin 1) ℝ :=
  fromCols (fromCols ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0) 0

/-- Positive-definite Lyapunov matrix `X = [[2, -1, 0], [-1, 2, 0], [0, 0, 1]]` coupling the
differential state `n_d` and unknown-input integral state `n_u`. -/
def samplePIX : Matrix SamplePIReordIdx SamplePIReordIdx ℝ :=
  fromBlocks
    (fromBlocks (2 : Matrix (Fin 1) (Fin 1) ℝ) (-1 : Matrix (Fin 1) (Fin 1) ℝ)
      (-1 : Matrix (Fin 1) (Fin 1) ℝ) (2 : Matrix (Fin 1) (Fin 1) ℝ))
    0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)

/-- Algebraic multiplier `Y = [0, 0, 1]` for the PI observer witness. -/
def samplePIY : Matrix (Fin 1) SamplePIReordIdx ℝ :=
  fromCols 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)

/-- Observer gain LMI variable `R = [2, 4, 0]` canceling off-diagonal `(n_d, n_u)` coupling. -/
def samplePIR : Matrix (Fin 1) SamplePIReordIdx ℝ :=
  fromCols (fromCols (2 : Matrix (Fin 1) (Fin 1) ℝ) (4 : Matrix (Fin 1) (Fin 1) ℝ)) 0

/-- Explicit inverse `[[2/3, 1/3, 0], [1/3, 2/3, 0], [0, 0, 1]]` of `samplePIX`. -/
noncomputable def samplePIXInv : Matrix SamplePIReordIdx SamplePIReordIdx ℝ :=
  fromBlocks
    (fromBlocks ((2 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      ((1 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      ((1 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      ((2 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
    0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)

/-- For the PI witness, `P = X * Z_pi + Z_pi_perpT * Y` equals `samplePIX`. -/
theorem samplePIP_eq_X :
    let D_pi := piDescriptorDecomposition (Fin 1) (Fin 1) (Fin 1)
    samplePIX * D_pi.Z + D_pi.perpT * samplePIY = samplePIX := by
  intro D_pi
  rw [DescriptorDecomposition.perpT_def]
  dsimp only [D_pi]
  rw [piDescriptorDecomposition_Z, piDescriptorDecomposition_M]
  ext ((a | a) | a) ((b | b) | b) <;> fin_cases a <;> fin_cases b <;>
    simp [samplePIX, samplePIY, fromBlocks, fromCols, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr, Matrix.mul_apply, Fintype.sum_sum_type]

/-- `samplePIX` is symmetric positive definite (`X ≻ 0`). -/
theorem samplePIX_posDef : samplePIX.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext ((a | a) | a) ((b | b) | b) <;> fin_cases a <;> fin_cases b <;>
      simp [samplePIX, fromBlocks]
  · intro v hv
    simp only [star_trivial]
    have hv' : v piId ≠ 0 ∨ v piIu ≠ 0 ∨ v piIa ≠ 0 := by
      by_contra h
      push Not at h
      apply hv
      ext ((a | a) | a) <;> fin_cases a <;> simp [h.1, h.2.1, h.2.2]
    have hq : v ⬝ᵥ samplePIX *ᵥ v =
        (v piId - v piIu) ^ 2 + v piId ^ 2 + v piIu ^ 2 + v piIa ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, samplePIX, fromBlocks,
        piId, piIu, piIa, Matrix.ofNat_apply]
      ring
    rw [hq]
    have hs0 : 0 ≤ (v piId - v piIu) ^ 2 := sq_nonneg _
    rcases hv' with hd | hu | ha
    · have : 0 < v piId ^ 2 := sq_pos_of_ne_zero hd
      linarith [sq_nonneg (v piIu), sq_nonneg (v piIa)]
    · have : 0 < v piIu ^ 2 := sq_pos_of_ne_zero hu
      linarith [sq_nonneg (v piId), sq_nonneg (v piIa)]
    · have : 0 < v piIa ^ 2 := sq_pos_of_ne_zero ha
      linarith [sq_nonneg (v piId), sq_nonneg (v piIu)]

/-- `samplePIP` is invertible (`IsUnit P`). -/
theorem samplePIP_isUnit :
    let D_pi := piDescriptorDecomposition (Fin 1) (Fin 1) (Fin 1)
    IsUnit (samplePIX * D_pi.Z + D_pi.perpT * samplePIY) := by
  dsimp only
  rw [samplePIP_eq_X]
  refine isUnit_iff_exists.mpr ⟨samplePIXInv, ?_, ?_⟩
  · ext ((a | a) | a) ((b | b) | b) <;> fin_cases a <;> fin_cases b <;>
      simp [samplePIX, samplePIXInv, fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.ofNat_apply] <;> norm_num
  · ext ((a | a) | a) ((b | b) | b) <;> fin_cases a <;> fin_cases b <;>
      simp [samplePIX, samplePIXInv, fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.ofNat_apply] <;> norm_num

/-- `κ * I - Z_piᵀ * X * Z_pi ≻ 0` at `κ = 4` for the PI observer witness. -/
theorem samplePIKappa_posDef :
    let D_pi := piDescriptorDecomposition (Fin 1) (Fin 1) (Fin 1)
    ((4 : ℝ) • (1 : Matrix SamplePIReordIdx SamplePIReordIdx ℝ) -
      D_pi.Zᵀ * samplePIX * D_pi.Z).PosDef := by
  dsimp only
  rw [piDescriptorDecomposition_Z, fromBlocks_transpose, transpose_one, transpose_zero,
    samplePIX, fromBlocks_multiply, fromBlocks_multiply]
  simp only [transpose_zero, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
    add_zero]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext ((a | a) | a) ((b | b) | b) <;> fin_cases a <;> fin_cases b <;>
      simp [fromBlocks, Matrix.ofNat_apply]
  · intro v hv
    simp only [star_trivial]
    have hv' : v piId ≠ 0 ∨ v piIu ≠ 0 ∨ v piIa ≠ 0 := by
      by_contra h
      push Not at h
      apply hv
      ext ((a | a) | a) <;> fin_cases a <;> simp [h.1, h.2.1, h.2.2]
    have hq : v ⬝ᵥ
        ((4 : ℝ) • (1 : Matrix SamplePIReordIdx SamplePIReordIdx ℝ) -
          fromBlocks
            (fromBlocks (2 : Matrix (Fin 1) (Fin 1) ℝ) (-1 : Matrix (Fin 1) (Fin 1) ℝ)
              (-1 : Matrix (Fin 1) (Fin 1) ℝ) (2 : Matrix (Fin 1) (Fin 1) ℝ))
            0 0 0) *ᵥ v =
        (v piId + v piIu) ^ 2 + v piId ^ 2 + v piIu ^ 2 + 4 * v piIa ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
        fromBlocks, piId, piIu, piIa, Matrix.ofNat_apply]
      ring
    rw [hq]
    have hs0 : 0 ≤ (v piId + v piIu) ^ 2 := sq_nonneg _
    rcases hv' with hd | hu | ha
    · have : 0 < v piId ^ 2 := sq_pos_of_ne_zero hd
      linarith [sq_nonneg (v piIu), sq_nonneg (v piIa)]
    · have : 0 < v piIu ^ 2 := sq_pos_of_ne_zero hu
      linarith [sq_nonneg (v piId), sq_nonneg (v piIa)]
    · have : 0 < v piIa ^ 2 := sq_pos_of_ne_zero ha
      linarith [sq_nonneg (v piId), sq_nonneg (v piIu)]

private lemma observerLMI_quadratic_eval {n n_f p q n_g n_m : Type*}
    [Fintype n] [Fintype n_f] [Fintype p] [Fintype q] [Fintype n_g] [Fintype n_m]
    [DecidableEq n_f] [DecidableEq q]
    (A : Matrix n n ℝ) (F : Matrix n n_f ℝ) (C : Matrix p n ℝ)
    (B_w : Matrix n q ℝ) (D_w : Matrix p q ℝ)
    (G : Matrix n_g n ℝ) (Γ : Matrix n_m n ℝ)
    (P : Matrix n n ℝ) (R : Matrix p n ℝ) (ε γ : ℝ)
    (v : n → ℝ) (f : n_f → ℝ) (w : q → ℝ) :
    (Sum.elim (Sum.elim v f) w) ⬝ᵥ observerLMI A F C B_w D_w G Γ P R ε γ *ᵥ
        (Sum.elim (Sum.elim v f) w) =
      2 * ((A *ᵥ v) ⬝ᵥ (P *ᵥ v)) - 2 * ((C *ᵥ v) ⬝ᵥ (R *ᵥ v)) +
        2 * ((F *ᵥ f) ⬝ᵥ (P *ᵥ v)) + 2 * ((B_w *ᵥ w) ⬝ᵥ (P *ᵥ v)) -
        2 * ((D_w *ᵥ w) ⬝ᵥ (R *ᵥ v)) +
        ε * ((G *ᵥ v) ⬝ᵥ (G *ᵥ v)) + (Γ *ᵥ v) ⬝ᵥ (Γ *ᵥ v) -
        ε * (f ⬝ᵥ f) - γ * (w ⬝ᵥ w) := by
  have h1 : ∀ (X : Matrix n n ℝ) (Y : Matrix n n ℝ),
      v ⬝ᵥ (Xᵀ * Y) *ᵥ v = (X *ᵥ v) ⬝ᵥ (Y *ᵥ v) := fun X Y ↦ by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hCR : v ⬝ᵥ (Cᵀ * R) *ᵥ v = (C *ᵥ v) ⬝ᵥ (R *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hRC : v ⬝ᵥ (Rᵀ * C) *ᵥ v = (C *ᵥ v) ⬝ᵥ (R *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hGG : v ⬝ᵥ (Gᵀ * G) *ᵥ v = (G *ᵥ v) ⬝ᵥ (G *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hΓΓ : v ⬝ᵥ (Γᵀ * Γ) *ᵥ v = (Γ *ᵥ v) ⬝ᵥ (Γ *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have h3 : v ⬝ᵥ (Pᵀ * F) *ᵥ f = (F *ᵥ f) ⬝ᵥ (P *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have h4 : f ⬝ᵥ (Fᵀ * P) *ᵥ v = (F *ᵥ f) ⬝ᵥ (P *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have h5a : v ⬝ᵥ (Pᵀ * B_w) *ᵥ w = (B_w *ᵥ w) ⬝ᵥ (P *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have h5b : v ⬝ᵥ (Rᵀ * D_w) *ᵥ w = (D_w *ᵥ w) ⬝ᵥ (R *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have h6a : w ⬝ᵥ (B_wᵀ * P) *ᵥ v = (B_w *ᵥ w) ⬝ᵥ (P *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have h6b : w ⬝ᵥ (D_wᵀ * R) *ᵥ v = (D_w *ᵥ w) ⬝ᵥ (R *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [observerLMI_def, observerLMITopBlock_def, observerLMIOmega_def]
  simp only [fromBlocks_mulVec, fromRows_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    zero_mulVec]
  have hfc : fromCols (B_wᵀ * P - D_wᵀ * R) (0 : Matrix q n_f ℝ) *ᵥ Sum.elim v f =
      (B_wᵀ * P - D_wᵀ * R) *ᵥ v := by
    ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [hfc, dotProduct_block]
  simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_def, dotProduct_block]
  change (v ⬝ᵥ ((Aᵀ * P + Pᵀ * A - Cᵀ * R - Rᵀ * C + ε • (Gᵀ * G) + Γᵀ * Γ) *ᵥ v +
      (Pᵀ * F) *ᵥ f + (Pᵀ * B_w - Rᵀ * D_w) *ᵥ w) +
    f ⬝ᵥ ((Fᵀ * P) *ᵥ v + -(ε • (1 : Matrix n_f n_f ℝ)) *ᵥ f + 0)) +
    w ⬝ᵥ ((B_wᵀ * P - D_wᵀ * R) *ᵥ v + -(γ • (1 : Matrix q q ℝ)) *ᵥ w) = _
  simp only [add_zero, dotProduct_add, dotProduct_sub, dotProduct_neg, dotProduct_smul,
    add_mulVec, sub_mulVec, neg_mulVec, smul_mulVec, one_mulVec, smul_eq_mul,
    h1, hCR, hRC, hGG, hΓΓ, h3, h4, h5a, h5b, h6a, h6b]
  rw [dotProduct_comm (P *ᵥ v) (A *ᵥ v)]
  ring

/-- The `(5 × 5)` PI-augmented `observerLMI` is negative definite at `(ε = 1, γ = 4)`. -/
theorem samplePIObserverLMI_negDef :
    let σ := piStatePerm (Fin 1) (Fin 1) (Fin 1)
    let D_pi := piDescriptorDecomposition (Fin 1) (Fin 1) (Fin 1)
    (-(observerLMI
      ((piA sampleA samplePIBu).submatrix σ.symm σ.symm)
      ((piF samplePIF (Fin 1)).submatrix σ.symm (Equiv.refl _))
      ((piC samplePIC (Fin 1)).submatrix (Equiv.refl _) σ.symm)
      ((piBw samplePIBw (Fin 1)).submatrix σ.symm (Equiv.refl _))
      samplePIDw
      ((piLipschitzMatrix samplePIG (Fin 1)).submatrix (Equiv.refl _) σ.symm)
      (samplePIGamma.submatrix (Equiv.refl _) σ.symm)
      (samplePIX * D_pi.Z + D_pi.perpT * samplePIY)
      samplePIR 1 4)).PosDef := by
  intro σ D_pi
  have hP : samplePIX * D_pi.Z + D_pi.perpT * samplePIY = samplePIX := samplePIP_eq_X
  rw [hP]
  have hsymm := observerLMI_isSymm
    ((piA sampleA samplePIBu).submatrix σ.symm σ.symm)
    ((piF samplePIF (Fin 1)).submatrix σ.symm (Equiv.refl _))
    ((piC samplePIC (Fin 1)).submatrix (Equiv.refl _) σ.symm)
    ((piBw samplePIBw (Fin 1)).submatrix σ.symm (Equiv.refl _))
    samplePIDw
    ((piLipschitzMatrix samplePIG (Fin 1)).submatrix (Equiv.refl _) σ.symm)
    (samplePIGamma.submatrix (Equiv.refl _) σ.symm)
    samplePIX samplePIR 1 4
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm.neg ?_
  intro z hz
  simp only [star_trivial]
  rw [Matrix.neg_mulVec, dotProduct_neg, neg_pos]
  let v : SamplePIReordIdx → ℝ := fun idx ↦ z (Sum.inl (Sum.inl idx))
  let f : Fin 1 → ℝ := fun idx ↦ z (Sum.inl (Sum.inr idx))
  let w : Fin 1 → ℝ := fun idx ↦ z (Sum.inr idx)
  have hz_elim : z = Sum.elim (Sum.elim v f) w := by ext ((a | a) | a) <;> rfl
  have hquad_eval :
      (Sum.elim (Sum.elim v f) w) ⬝ᵥ
        observerLMI
          ((piA sampleA samplePIBu).submatrix σ.symm σ.symm)
          ((piF samplePIF (Fin 1)).submatrix σ.symm (Equiv.refl _))
          ((piC samplePIC (Fin 1)).submatrix (Equiv.refl _) σ.symm)
          ((piBw samplePIBw (Fin 1)).submatrix σ.symm (Equiv.refl _))
          samplePIDw
          ((piLipschitzMatrix samplePIG (Fin 1)).submatrix (Equiv.refl _) σ.symm)
          (samplePIGamma.submatrix (Equiv.refl _) σ.symm)
          samplePIX samplePIR 1 4 *ᵥ
        (Sum.elim (Sum.elim v f) w) =
      -((v piId - (1 / 2) * f 0) ^ 2 +
        (v piIu + (1 / 4) * f 0) ^ 2 +
        (v piIu + (5 / 4) * w 0) ^ 2 +
        (21 / 2) * v piId ^ 2 + 4 * v piIa ^ 2 +
        (11 / 16) * f 0 ^ 2 + (39 / 16) * w 0 ^ 2) := by
    rw [observerLMI_quadratic_eval, piA_def, piF_def, piC_def, piBw_def, piLipschitzMatrix_def]
    simp [dotProduct, Fintype.sum_sum_type, Matrix.mulVec,
      sampleA, samplePIBu, samplePIF, samplePIC, samplePIBw, samplePIDw,
      samplePIG, samplePIGamma, samplePIX, samplePIR, σ,
      fromBlocks, fromCols, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.ofNat_apply, piId, piIu, piIa]
    ring
  rw [hz_elim, hquad_eval]
  have hv_ne : v piId ≠ 0 ∨ v piIu ≠ 0 ∨ v piIa ≠ 0 ∨ f 0 ≠ 0 ∨ w 0 ≠ 0 := by
    by_contra h
    push Not at h
    apply hz
    ext ((a | a) | a) <;> fin_cases a <;>
      simp [v, f, w, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]
  have hs1 : 0 ≤ (v piId - (1 / 2) * f 0) ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ (v piIu + (1 / 4) * f 0) ^ 2 := sq_nonneg _
  have hs3 : 0 ≤ (v piIu + (5 / 4) * w 0) ^ 2 := sq_nonneg _
  have hs4 : 0 ≤ v piId ^ 2 := sq_nonneg _
  have hs5 : 0 ≤ v piIa ^ 2 := sq_nonneg _
  have hs6 : 0 ≤ f 0 ^ 2 := sq_nonneg _
  have hs7 : 0 ≤ w 0 ^ 2 := sq_nonneg _
  rcases hv_ne with hd | hu | ha | hf | hw
  · have : 0 < v piId ^ 2 := sq_pos_of_ne_zero hd
    linarith
  · by_cases hw0 : w 0 = 0
    · have : 0 < (v piIu + (5 / 4) * w 0) ^ 2 := by
        rw [hw0, mul_zero, add_zero]
        exact sq_pos_of_ne_zero hu
      linarith
    · have : 0 < w 0 ^ 2 := sq_pos_of_ne_zero hw0
      linarith
  · have : 0 < v piIa ^ 2 := sq_pos_of_ne_zero ha
    linarith
  · have : 0 < f 0 ^ 2 := sq_pos_of_ne_zero hf
    linarith
  · have : 0 < w 0 ^ 2 := sq_pos_of_ne_zero hw
    linarith

/-- Non-degenerate `IsP2Feasible` witness for the PI unknown-input observer (`n_u = Fin 1`,
`samplePIBu ≠ 0`). -/
theorem samplePI_isP2Feasible :
    let σ := piStatePerm (Fin 1) (Fin 1) (Fin 1)
    IsP2Feasible
      (piDescriptorDecomposition (Fin 1) (Fin 1) (Fin 1))
      ((piA sampleA samplePIBu).submatrix σ.symm σ.symm)
      ((piF samplePIF (Fin 1)).submatrix σ.symm (Equiv.refl _))
      ((piC samplePIC (Fin 1)).submatrix (Equiv.refl _) σ.symm)
      ((piBw samplePIBw (Fin 1)).submatrix σ.symm (Equiv.refl _))
      samplePIDw
      ((piLipschitzMatrix samplePIG (Fin 1)).submatrix (Equiv.refl _) σ.symm)
      (samplePIGamma.submatrix (Equiv.refl _) σ.symm)
      samplePIX samplePIR samplePIY 1 4 4 := by
  dsimp only
  rw [isP2Feasible_def, isP1Feasible_def]
  exact ⟨⟨samplePIX_posDef, zero_lt_one, by norm_num, samplePIP_isUnit,
    samplePIObserverLMI_negDef⟩, by norm_num, samplePIKappa_posDef⟩

/-- Instantiation of `theorem_pi_observer_isHInftyStable` on the non-degenerate PI witness. -/
theorem samplePI_isHInftyStable :
    let σ := piStatePerm (Fin 1) (Fin 1) (Fin 1)
    let D_pi := piDescriptorDecomposition (Fin 1) (Fin 1) (Fin 1)
    let P := samplePIX * D_pi.Z + D_pi.perpT * samplePIY
    let L_ϱ := ((Pᵀ)⁻¹ * samplePIRᵀ).submatrix σ (Equiv.refl _)
    let L_P := L_ϱ.submatrix Sum.inl id
    let L_I := L_ϱ.submatrix Sum.inr id
    IsHInftyStable (piZ (canonicalDescriptorDecomposition (Fin 1) (Fin 1)).Z (Fin 1))
      (piA sampleA samplePIBu) (piF samplePIF (Fin 1)) (piC samplePIC (Fin 1))
      (piBw samplePIBw (Fin 1)) samplePIDw (piLipschitzMatrix samplePIG (Fin 1))
      samplePIGamma (piObserverGain L_P L_I) 4 := by
  have hP2 := samplePI_isP2Feasible
  dsimp only at hP2
  rw [isP2Feasible_def] at hP2
  exact theorem_pi_observer_isHInftyStable hP2.1

/-- Instantiation of `theorem_pi_observer_zero_disturbance_exp_decay` on the PI witness. -/
theorem samplePI_exp_decay :
    let σ := piStatePerm (Fin 1) (Fin 1) (Fin 1)
    let D_pi := piDescriptorDecomposition (Fin 1) (Fin 1) (Fin 1)
    let P := samplePIX * D_pi.Z + D_pi.perpT * samplePIY
    let L_ϱ := ((Pᵀ)⁻¹ * samplePIRᵀ).submatrix σ (Equiv.refl _)
    let L_P := L_ϱ.submatrix Sum.inl id
    let L_I := L_ϱ.submatrix Sum.inr id
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (e_ϱ : ℝ → SampleStateIdx ⊕ Fin 1 → ℝ) (Δf : ℝ → Fin 1 → ℝ),
        IsNDAEErrorTrajectory (piZ (canonicalDescriptorDecomposition (Fin 1) (Fin 1)).Z (Fin 1))
          (piA sampleA samplePIBu) (piF samplePIF (Fin 1)) (piC samplePIC (Fin 1))
          (piBw samplePIBw (Fin 1)) samplePIDw (piLipschitzMatrix samplePIG (Fin 1))
          (piObserverGain L_P L_I) e_ϱ Δf 0 →
        ∀ t : ℝ, 0 ≤ t →
          D_pi.lyapunovEnergy samplePIX (e_ϱ t ∘ σ.symm) ≤
            Real.exp (-(δ / 4) * t) * D_pi.lyapunovEnergy samplePIX (e_ϱ 0 ∘ σ.symm) :=
  theorem_pi_observer_zero_disturbance_exp_decay samplePI_isP2Feasible

end SamplePIObserverWitness

section Counterexamples

private lemma singularP_lmi_negDef (a22 : ℝ) :
    let A : Matrix SampleStateIdx SampleStateIdx ℝ :=
      fromBlocks (-2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (a22 • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (-(observerLMI A sampleF (1 : Matrix SampleStateIdx SampleStateIdx ℝ)
      sampleBw (fromRows sampleDw 0) sampleG sampleGamma
      sampleDesc.Z ((2 : ℝ) • (1 : Matrix SampleStateIdx SampleStateIdx ℝ)) 1 6)).PosDef := by
  intro A
  have hsymm := observerLMI_isSymm A sampleF (1 : Matrix SampleStateIdx SampleStateIdx ℝ)
    sampleBw (fromRows sampleDw 0) sampleG sampleGamma
    sampleDesc.Z ((2 : ℝ) • (1 : Matrix SampleStateIdx SampleStateIdx ℝ)) 1 6
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm.neg ?_
  intro z hz
  simp only [star_trivial]
  rw [Matrix.neg_mulVec, dotProduct_neg, neg_pos]
  let v : SampleStateIdx → ℝ := fun idx ↦ z (Sum.inl (Sum.inl idx))
  let f : Fin 1 → ℝ := fun idx ↦ z (Sum.inl (Sum.inr idx))
  let w : Fin 1 → ℝ := fun idx ↦ z (Sum.inr idx)
  have hz_elim : z = Sum.elim (Sum.elim v f) w := by ext ((a | a) | a) <;> rfl
  have hquad_eval :
      (Sum.elim (Sum.elim v f) w) ⬝ᵥ
        observerLMI A sampleF (1 : Matrix SampleStateIdx SampleStateIdx ℝ)
          sampleBw (fromRows sampleDw 0) sampleG sampleGamma
          sampleDesc.Z ((2 : ℝ) • (1 : Matrix SampleStateIdx SampleStateIdx ℝ)) 1 6 *ᵥ
        (Sum.elim (Sum.elim v f) w) =
      -((v (Sum.inl 0) - (1 / 2) * f 0) ^ 2 +
        (v (Sum.inl 0) + w 0) ^ 2 +
        4 * v (Sum.inl 0) ^ 2 + 4 * v (Sum.inr 0) ^ 2 +
        (3 / 4) * f 0 ^ 2 + 5 * w 0 ^ 2) := by
    rw [observerLMI_quadratic_eval, sampleDesc, canonicalDescriptorDecomposition_Z]
    simp [dotProduct, Fintype.sum_sum_type, Matrix.mulVec, A,
      sampleF, sampleBw, sampleDw, sampleG, sampleGamma,
      fromBlocks, fromCols, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.ofNat_apply]
    ring
  rw [hz_elim, hquad_eval]
  have hv_ne : v (Sum.inl 0) ≠ 0 ∨ v (Sum.inr 0) ≠ 0 ∨ f 0 ≠ 0 ∨ w 0 ≠ 0 := by
    by_contra h
    push Not at h
    apply hz
    ext ((a | a) | a) <;> fin_cases a <;> simp [v, f, w, h.1, h.2.1, h.2.2.1, h.2.2.2]
  have hs1 : 0 ≤ (v (Sum.inl 0) - (1 / 2) * f 0) ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ (v (Sum.inl 0) + w 0) ^ 2 := sq_nonneg _
  have hs3 : 0 ≤ v (Sum.inl 0) ^ 2 := sq_nonneg _
  have hs4 : 0 ≤ v (Sum.inr 0) ^ 2 := sq_nonneg _
  have hs5 : 0 ≤ f 0 ^ 2 := sq_nonneg _
  have hs6 : 0 ≤ w 0 ^ 2 := sq_nonneg _
  rcases hv_ne with h0 | h1 | hf | hw
  · have : 0 < v (Sum.inl 0) ^ 2 := sq_pos_of_ne_zero h0
    linarith
  · have : 0 < v (Sum.inr 0) ^ 2 := sq_pos_of_ne_zero h1
    linarith
  · have : 0 < f 0 ^ 2 := sq_pos_of_ne_zero hf
    linarith
  · have : 0 < w 0 ^ 2 := sq_pos_of_ne_zero hw
    linarith

private lemma singularP_not_isUnit :
    ¬ IsUnit (sampleX * sampleDesc.Z +
      sampleDesc.perpT * (0 : Matrix (Fin 1) SampleStateIdx ℝ)) := by
  have hP0 : sampleX * sampleDesc.Z +
      sampleDesc.perpT * (0 : Matrix (Fin 1) SampleStateIdx ℝ) = sampleDesc.Z := by
    rw [Matrix.mul_zero, add_zero, sampleX, Matrix.one_mul]
  rw [hP0, sampleDesc, canonicalDescriptorDecomposition_Z]
  intro hunit
  rcases hunit.exists_right_inv with ⟨Q, hQ⟩
  have hrow := congrFun (congrFun hQ i1) i1
  simp [fromBlocks, i1, Matrix.mul_apply, Fintype.sum_sum_type] at hrow

/-- Counterexample for `Theorem 1` without `IsUnit P`: with full-rank observable `C = I₂`,
`X = I₂ ≻ 0`, `Y = 0`, `R = 2 • I₂`, and nonzero `sampleF`, `sampleBw`, `sampleDw`, `sampleG`,
`sampleGamma`, the strict LMI `observerLMI ≺ 0` holds at `(ε = 1, γ = 6)`, yet
`P = X * Z + Z_perpT * 0 = diag(1, 0)` is singular (`¬ IsUnit P`). -/
theorem singularP_counterexample_theorem1 :
    sampleX.PosDef ∧
    (-(observerLMI sampleA sampleF (1 : Matrix SampleStateIdx SampleStateIdx ℝ)
      sampleBw (fromRows sampleDw 0) sampleG sampleGamma
      (sampleX * sampleDesc.Z + sampleDesc.perpT * (0 : Matrix (Fin 1) SampleStateIdx ℝ))
      ((2 : ℝ) • (1 : Matrix SampleStateIdx SampleStateIdx ℝ)) 1 6)).PosDef ∧
    ¬ IsUnit (sampleX * sampleDesc.Z +
      sampleDesc.perpT * (0 : Matrix (Fin 1) SampleStateIdx ℝ)) := by
  have hP0 : sampleX * sampleDesc.Z +
      sampleDesc.perpT * (0 : Matrix (Fin 1) SampleStateIdx ℝ) = sampleDesc.Z := by
    rw [Matrix.mul_zero, add_zero, sampleX, Matrix.one_mul]
  refine ⟨sampleX_posDef, ?_, singularP_not_isUnit⟩
  rw [hP0]
  have hA : sampleA = fromBlocks (-2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
      ((-2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
      simp [sampleA, fromBlocks, Matrix.ofNat_apply]
  rw [hA]
  exact singularP_lmi_negDef (-2)

/-- Even without invoking the matrix-inverse totalization `(Pᵀ)⁻¹`, no gain matrix `L` solves the
congruence equation `Lᵀ * P = R` at the singular `P` of `singularP_counterexample_theorem1`. -/
theorem singularP_no_gain_recovery :
    let P := sampleX * sampleDesc.Z + sampleDesc.perpT * (0 : Matrix (Fin 1) SampleStateIdx ℝ)
    let R := (2 : ℝ) • (1 : Matrix SampleStateIdx SampleStateIdx ℝ)
    ∀ L : Matrix SampleStateIdx SampleStateIdx ℝ, Lᵀ * P ≠ R := by
  intro P R L hL
  have hP0 : P = sampleDesc.Z := by simp [P, sampleX]
  have h22 : (Lᵀ * P) i1 i1 = R i1 i1 := congrFun (congrFun hL i1) i1
  have hLHS : (Lᵀ * P) i1 i1 = 0 := by
    rw [hP0]
    simp [sampleDesc, canonicalDescriptorDecomposition_Z, i1, Matrix.mul_apply,
      Fintype.sum_sum_type]
  have hRHS : R i1 i1 = 2 := by simp [R, i1]
  linarith

/-- Without `IsUnit P`, the literal stability conclusion of `Theorem 1` with `L = (Pᵀ)⁻¹ * Rᵀ`
fails even when `X ≻ 0` and `observerLMI ≺ 0`: taking `A = diag(-2, 0)`, `C = I₂`, `X = I₂`,
`Y = 0`, and `R = 2 • I₂`, the LMI is strictly negative definite while `P = diag(1, 0)` gives
`(Pᵀ)⁻¹ = 0`, `L = 0`, and a constant nonzero error trajectory `e(t) = (0, 1)` at `w = 0`. -/
theorem singularP_theorem1_not_isHInftyStable :
    let A : Matrix SampleStateIdx SampleStateIdx ℝ :=
      fromBlocks (-2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (0 : Matrix (Fin 1) (Fin 1) ℝ)
    let P := sampleX * sampleDesc.Z + sampleDesc.perpT * (0 : Matrix (Fin 1) SampleStateIdx ℝ)
    let R := (2 : ℝ) • (1 : Matrix SampleStateIdx SampleStateIdx ℝ)
    sampleX.PosDef ∧
    (-(observerLMI A sampleF (1 : Matrix SampleStateIdx SampleStateIdx ℝ)
      sampleBw (fromRows sampleDw 0) sampleG sampleGamma P R 1 6)).PosDef ∧
    ¬ IsUnit P ∧
    ¬ IsHInftyStable sampleDesc.Z A sampleF (1 : Matrix SampleStateIdx SampleStateIdx ℝ)
      sampleBw (fromRows sampleDw 0) sampleG sampleGamma ((Pᵀ)⁻¹ * Rᵀ) 6 := by
  intro A P R
  have hP0 : P = sampleDesc.Z := by
    simp [P, sampleX]
  have hLMI : (-(observerLMI A sampleF (1 : Matrix SampleStateIdx SampleStateIdx ℝ)
      sampleBw (fromRows sampleDw 0) sampleG sampleGamma P R 1 6)).PosDef := by
    rw [hP0]
    have hA : A = fromBlocks (-2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
        ((0 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      simp [A]
    rw [hA]
    exact singularP_lmi_negDef 0
  refine ⟨sampleX_posDef, hLMI, singularP_not_isUnit, ?_⟩
  have hdet : Pᵀ.det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero i1
    intro j
    rcases j with j | j <;> simp [hP0, sampleDesc, canonicalDescriptorDecomposition_Z, i1]
  have hPinv : (Pᵀ)⁻¹ = 0 := by
    rw [Matrix.inv_def, hdet, Ring.inverse_zero, zero_smul]
  have hL0 : (Pᵀ)⁻¹ * Rᵀ = 0 := by rw [hPinv, Matrix.zero_mul]
  rw [hL0]
  intro hstab
  rw [isHInftyStable_def] at hstab
  let e : ℝ → SampleStateIdx → ℝ := fun _ ↦ Sum.elim 0 (fun _ ↦ 1)
  have herr : IsNDAEErrorTrajectory sampleDesc.Z A sampleF
      (1 : Matrix SampleStateIdx SampleStateIdx ℝ) sampleBw (fromRows sampleDw 0)
      sampleG 0 e 0 0 := by
    rw [isNDAEErrorTrajectory_def]
    intro t _
    refine ⟨?_, by simp [euclideanNorm_nonneg]⟩
    have hZ : (fun s ↦ sampleDesc.Z *ᵥ e s) = 0 := by
      ext s (a | a) <;>
        simp [e, sampleDesc, canonicalDescriptorDecomposition_Z, fromBlocks,
          Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hRHS : (A - (0 : Matrix SampleStateIdx SampleStateIdx ℝ) *
          (1 : Matrix SampleStateIdx SampleStateIdx ℝ)) *ᵥ e t +
        sampleF *ᵥ (0 : Fin 1 → ℝ) +
        (sampleBw - (0 : Matrix SampleStateIdx SampleStateIdx ℝ) *
          fromRows sampleDw 0) *ᵥ (0 : Fin 1 → ℝ) = 0 := by
      ext (a | a) <;> simp [A, e, fromBlocks, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [Pi.zero_apply]
    rw [hZ, hRHS]
    exact hasDerivAt_const t (0 : SampleStateIdx → ℝ)
  have htend := hstab.2.1 e 0 herr
  have hzero : Sum.elim (0 : Fin 1 → ℝ) (fun _ : Fin 1 ↦ (1 : ℝ)) = 0 :=
    tendsto_const_nhds_iff.mp htend
  have h1 := congrFun hzero i1
  simp [i1] at h1

/-- Counterexample for strict `<` in `Definition 1(b)` at zero disturbance: the zero error
trajectory `(e = 0, Δf = 0, w = 0)` satisfies `IsNDAEErrorTrajectory` with `e 0 = 0`, yet the
strict $L_2$-gain inequality `∫ ‖Γ *ᵥ e t‖² < γ * ∫ ‖w t‖²` fails (`0 < 0` is false). -/
theorem def_HInf_zero_disturbance_strict_lt_false (γ : ℝ) :
    let L := (((sampleX * sampleDesc.Z + sampleDesc.perpT * sampleY)ᵀ)⁻¹ * sampleRᵀ)
    IsNDAEErrorTrajectory sampleDesc.Z sampleA sampleF sampleC sampleBw sampleDw sampleG L
      0 0 0 ∧
    (0 : ℝ → SampleStateIdx → ℝ) 0 = 0 ∧
    ¬ ((∫ t in Ici (0 : ℝ), euclideanNorm (sampleGamma *ᵥ (0 : ℝ → SampleStateIdx → ℝ) t) ^ 2) <
      γ * ∫ t in Ici (0 : ℝ), euclideanNorm ((0 : ℝ → Fin 1 → ℝ) t) ^ 2) := by
  intro L
  refine ⟨?_, rfl, by simp⟩
  rw [isNDAEErrorTrajectory_def]
  intro t _
  refine ⟨?_, by simp⟩
  simpa using (hasDerivAt_const t (0 : SampleStateIdx → ℝ))

end Counterexamples

end Papers.arxiv_2206_07623
