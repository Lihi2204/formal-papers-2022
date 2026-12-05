module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gereon Koßmann, Lennart Binkowski, Lauritz
   van Luijk, Timo Ziegler, René Schwonnek, "Deep-Circuit QAOA", arXiv:2210.12406 (v3),
   https://arxiv.org/abs/2210.12406, DOI: https://doi.org/10.22331/q-2025-10-13-1882. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpecialUnitaryExp
public import Papers.arxiv_2210_12406.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Compactness.Compact

/-!
# QAOA Gates, Finite-Depth Circuits, and Asymptotic Group

Basic QAOA gates $U_B(\beta)$ and $U_C(\gamma)$, the state-space conjugation action
$\pi_\omega(U) = U \omega U^*$, finite-depth circuit sets $G_p$, the finite-depth subgroup
$\bigcup_p G_p$, the compact asymptotic group $G(B, C) = \overline{\bigcup_p G_p}$, and the
generated and asymptotic Lie algebras $\mathrm{Lie}(\{i B, i C\}) \subseteq \mathfrak{g}(B, C)
\subseteq \mathfrak{su}(2^N)$ for *Deep-Circuit QAOA* (`arXiv:2210.12406v3`, `main.tex`,
Sections II–III).

## Main declarations

- **QAOA gates & state action**: `mixerGate`, `phaseSepGate`, `stateAction`, `stateAction_mul`,
  `stateAction_isDensityMatrix`, `stateAction_isPureState`,
  `phaseSepGate_conj_eq_objectiveHam_exp_conj`, `objectiveFun_phaseSepGate_conj`,
  `stateAction_mixerGate_add_pi`.
- **Circuits**: `qaoaCircuit`, `fixedDepthCircuit`, `fixedDepthCircuits`,
  `one_mem_fixedDepthCircuits`, `fixedDepthCircuits_mono`, `fixedDepthCircuits_mul_mem`,
  `fixedDepthCircuits_inv_mem`, `qaoaCircuit_mem_fixedDepthCircuits_succ`,
  `exists_qaoaCircuit_of_mem_fixedDepthCircuits`.
- **Groups & Lie algebras**: `qaoaGeneratorSet`, `finiteDepthGroup`,
  `coe_finiteDepthGroup_eq_iUnion_fixedDepthCircuits`,
  `mem_finiteDepthGroup_iff_exists_qaoaCircuit`, `asymptoticGroup`, `asymptoticGroup_isClosed`,
  `coe_asymptoticGroup_eq_closure_iUnion`, `generatedLieAlgebra`, `asymptoticLieAlgebra`,
  `asymptoticLieAlgebra_le_su`, `generatedLieAlgebra_le_asymptoticLieAlgebra`.

## Source correspondence

`arXiv:2210.12406v3` (`main.tex`): Section II.1 (Eqs. (6a)–(7), basic gates and QAOA circuits,
with `phaseSepGate` using `phaseSep f` so that $U_C(\gamma) \in \mathrm{SU}(2^N)$ while generating
identical density-matrix evolution) and Section III.1 (Eqs. (9)–(14), $G_p$, $G$, $\pi_\omega$,
and $\mathfrak{g}$).
-/

public section

noncomputable section

namespace Papers.arxiv_2210_12406

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Basic QAOA Gates, State Action, and Finite-Depth Circuits -/

section GatesAndCircuits

variable {N : ℕ}

/-- The QAOA mixer gate $U_B(\beta) = \exp(-i \beta B) \in \mathrm{SU}(2^N)$. -/
def mixerGate (N : ℕ) (β : ℝ) : Matrix.specialUnitaryGroup (BitString N) ℂ :=
  Matrix.expSU (β • (⟨(-Complex.I) • mixerHam N, neg_I_smul_mixerHam_mem_su N⟩ :
    LieAlgebra.Unitary.su (BitString N)))

theorem mixerGate_def (N : ℕ) (β : ℝ) :
    mixerGate N β = Matrix.expSU (β • (⟨(-Complex.I) • mixerHam N, neg_I_smul_mixerHam_mem_su N⟩ :
      LieAlgebra.Unitary.su (BitString N))) := by rfl

@[simp]
theorem coe_mixerGate (N : ℕ) (β : ℝ) :
    (mixerGate N β : Matrix (BitString N) (BitString N) ℂ) =
      NormedSpace.exp (β • ((-Complex.I) • mixerHam N)) := by
  rw [mixerGate_def, Matrix.coe_expSU]; rfl

@[simp]
theorem mixerGate_zero (N : ℕ) : mixerGate N 0 = 1 := by
  rw [mixerGate_def, zero_smul, Matrix.expSU_zero]

/-- Group homomorphism law $U_B(\beta_1 + \beta_2) = U_B(\beta_1) U_B(\beta_2)$. -/
theorem mixerGate_add (N : ℕ) (β₁ β₂ : ℝ) :
    mixerGate N (β₁ + β₂) = mixerGate N β₁ * mixerGate N β₂ :=
  Matrix.expSU_add_smul ⟨(-Complex.I) • mixerHam N, neg_I_smul_mixerHam_mem_su N⟩ β₁ β₂

/-- Inversion law $U_B(-\beta) = U_B(\beta)^{-1}$. -/
@[simp]
theorem mixerGate_neg (N : ℕ) (β : ℝ) : mixerGate N (-β) = (mixerGate N β)⁻¹ := by
  rw [mixerGate_def, mixerGate_def, neg_smul, Matrix.expSU_neg]

/-- The QAOA phase-separator gate $U_C(\gamma) = \exp(-i \gamma C) \in \mathrm{SU}(2^N)$. -/
def phaseSepGate (f : BitString N → ℝ) (γ : ℝ) : Matrix.specialUnitaryGroup (BitString N) ℂ :=
  Matrix.expSU (γ • (⟨(-Complex.I) • phaseSep f, neg_I_smul_phaseSep_mem_su f⟩ :
    LieAlgebra.Unitary.su (BitString N)))

theorem phaseSepGate_def (f : BitString N → ℝ) (γ : ℝ) :
    phaseSepGate f γ = Matrix.expSU (γ • (⟨(-Complex.I) • phaseSep f,
      neg_I_smul_phaseSep_mem_su f⟩ : LieAlgebra.Unitary.su (BitString N))) := by rfl

@[simp]
theorem coe_phaseSepGate (f : BitString N → ℝ) (γ : ℝ) :
    (phaseSepGate f γ : Matrix (BitString N) (BitString N) ℂ) =
      NormedSpace.exp (γ • ((-Complex.I) • phaseSep f)) := by
  rw [phaseSepGate_def, Matrix.coe_expSU]; rfl

@[simp]
theorem phaseSepGate_zero (f : BitString N → ℝ) : phaseSepGate f 0 = 1 := by
  rw [phaseSepGate_def, zero_smul, Matrix.expSU_zero]

/-- Group homomorphism law $U_C(\gamma_1 + \gamma_2) = U_C(\gamma_1) U_C(\gamma_2)$. -/
theorem phaseSepGate_add (f : BitString N → ℝ) (γ₁ γ₂ : ℝ) :
    phaseSepGate f (γ₁ + γ₂) = phaseSepGate f γ₁ * phaseSepGate f γ₂ :=
  Matrix.expSU_add_smul ⟨(-Complex.I) • phaseSep f, neg_I_smul_phaseSep_mem_su f⟩ γ₁ γ₂

/-- Inversion law $U_C(-\gamma) = U_C(\gamma)^{-1}$. -/
@[simp]
theorem phaseSepGate_neg (f : BitString N → ℝ) (γ : ℝ) :
    phaseSepGate f (-γ) = (phaseSepGate f γ)⁻¹ := by
  rw [phaseSepGate_def, phaseSepGate_def, neg_smul, Matrix.expSU_neg]

/-- The state-space conjugation action $\pi_\omega(U) = U \omega U^*$. -/
def stateAction (U : Matrix.specialUnitaryGroup (BitString N) ℂ)
    (ω : Matrix (BitString N) (BitString N) ℂ) : Matrix (BitString N) (BitString N) ℂ :=
  (U : Matrix (BitString N) (BitString N) ℂ) * ω * (U : Matrix (BitString N) (BitString N) ℂ)ᴴ

theorem stateAction_def (U : Matrix.specialUnitaryGroup (BitString N) ℂ)
    (ω : Matrix (BitString N) (BitString N) ℂ) :
    stateAction U ω =
      (U : Matrix (BitString N) (BitString N) ℂ) * ω *
        (U : Matrix (BitString N) (BitString N) ℂ)ᴴ := by rfl

@[simp]
theorem stateAction_one (ω : Matrix (BitString N) (BitString N) ℂ) :
    stateAction (1 : Matrix.specialUnitaryGroup (BitString N) ℂ) ω = ω := by
  simp [stateAction_def]

/-- Action composition law $\pi_{\pi_\omega(V)}(U) = \pi_\omega(UV)$. -/
theorem stateAction_mul (U V : Matrix.specialUnitaryGroup (BitString N) ℂ)
    (ω : Matrix (BitString N) (BitString N) ℂ) :
    stateAction U (stateAction V ω) = stateAction (U * V) ω := by
  simp only [stateAction_def, Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Left inverse cancellation for `stateAction`. -/
@[simp]
theorem stateAction_inv_mul (U : Matrix.specialUnitaryGroup (BitString N) ℂ)
    (ω : Matrix (BitString N) (BitString N) ℂ) : stateAction U⁻¹ (stateAction U ω) = ω := by
  rw [stateAction_mul, inv_mul_cancel, stateAction_one]

/-- Right inverse cancellation for `stateAction`. -/
@[simp]
theorem stateAction_mul_inv (U : Matrix.specialUnitaryGroup (BitString N) ℂ)
    (ω : Matrix (BitString N) (BitString N) ℂ) : stateAction U (stateAction U⁻¹ ω) = ω := by
  rw [stateAction_mul, mul_inv_cancel, stateAction_one]

/-- Continuity of `(U, ω) ↦ stateAction U ω`. -/
theorem continuous_stateAction :
    Continuous (fun p : Matrix.specialUnitaryGroup (BitString N) ℂ ×
      Matrix (BitString N) (BitString N) ℂ ↦ stateAction p.1 p.2) :=
  ((continuous_subtype_val.comp continuous_fst).mul continuous_snd).mul
    (continuous_subtype_val.comp continuous_fst).star

/-- Conjugation by `U ∈ SU(2^N)` preserves density matrices. -/
theorem stateAction_isDensityMatrix (U : Matrix.specialUnitaryGroup (BitString N) ℂ)
    {ω : Matrix (BitString N) (BitString N) ℂ} (hω : ω.IsDensityMatrix) :
    (stateAction U ω).IsDensityMatrix := by
  have hU : (U : Matrix (BitString N) (BitString N) ℂ)ᴴ *
      (U : Matrix (BitString N) (BitString N) ℂ) = 1 :=
    (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1.1
  exact hω.conj_of_conjTranspose_mul_self hU

/-- Conjugation by `U ∈ SU(2^N)` preserves pure states. -/
theorem stateAction_isPureState (U : Matrix.specialUnitaryGroup (BitString N) ℂ)
    {ω : Matrix (BitString N) (BitString N) ℂ} (hω : IsPureState ω) :
    IsPureState (stateAction U ω) :=
  hω.conj_unitary (Matrix.specialUnitaryGroup_le_unitaryGroup U.2)

/-- Action by `expSU A` agrees with matrix exponential conjugation `exp A * ω * exp (-A)`. -/
theorem stateAction_expSU_eq_exp_conj (A : LieAlgebra.Unitary.su (BitString N))
    (ω : Matrix (BitString N) (BitString N) ℂ) :
    stateAction (Matrix.expSU A) ω =
      NormedSpace.exp (A : Matrix (BitString N) (BitString N) ℂ) * ω *
        NormedSpace.exp (-(A : Matrix (BitString N) (BitString N) ℂ)) := by
  rw [stateAction_def, Matrix.coe_expSU, ← Matrix.exp_conjTranspose,
    LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su A.2]

/-- If $[\omega, A] = 0$, the one-parameter orbit $t \mapsto \pi_\omega(\exp(t A))$ is constant. -/
theorem stateAction_expSU_eq_self_of_commute (A : LieAlgebra.Unitary.su (BitString N))
    {ω : Matrix (BitString N) (BitString N) ℂ}
    (hcomm : ω * (A : Matrix (BitString N) (BitString N) ℂ) =
      (A : Matrix (BitString N) (BitString N) ℂ) * ω) (t : ℝ) :
    stateAction (Matrix.expSU (t • A)) ω = ω := by
  rw [stateAction_expSU_eq_exp_conj]
  change NormedSpace.exp (t • (A : Matrix (BitString N) (BitString N) ℂ)) * ω *
    NormedSpace.exp (-(t • (A : Matrix (BitString N) (BitString N) ℂ))) = ω
  rw [← neg_smul]
  exact Matrix.exp_conj_eq_self_of_commute hcomm t

/-- Taking the phase separator $C = \mathrm{tracelessProj}(H)$ leaves density-matrix evolution
identical to that generated by $H$. -/
theorem phaseSepGate_conj_eq_objectiveHam_exp_conj (f : BitString N → ℝ) (γ : ℝ)
    (ρ : Matrix (BitString N) (BitString N) ℂ) :
    stateAction (phaseSepGate f γ) ρ =
      NormedSpace.exp (γ • ((-Complex.I) • objectiveHam f)) * ρ *
        NormedSpace.exp ((-γ) • ((-Complex.I) • objectiveHam f)) := by
  rw [phaseSepGate_def, stateAction_expSU_eq_exp_conj]
  change NormedSpace.exp (γ • ((-Complex.I) • phaseSep f)) * ρ *
    NormedSpace.exp (-(γ • ((-Complex.I) • phaseSep f))) = _
  set c : ℂ := (((∑ z : BitString N, f z) / (2 ^ N : ℝ) : ℝ) : ℂ)
  have hC : phaseSep f = objectiveHam f - c • (1 : Matrix (BitString N) (BitString N) ℂ) :=
    phaseSep_eq_sub_mean f
  set A : Matrix (BitString N) (BitString N) ℂ := γ • ((-Complex.I) • objectiveHam f)
  set α : ℂ := ((γ : ℂ) * Complex.I) * c
  have h1 : γ • ((-Complex.I) • phaseSep f) =
      A + α • (1 : Matrix (BitString N) (BitString N) ℂ) := by
    rw [hC, smul_sub, smul_sub, sub_eq_add_neg]; congr 1
    ext x y; simp [α, Complex.real_smul]; ring
  have h2 : -(γ • ((-Complex.I) • phaseSep f)) =
      (-γ) • ((-Complex.I) • objectiveHam f) +
        (-α) • (1 : Matrix (BitString N) (BitString N) ℂ) := by
    rw [h1, neg_add]; congr 1
    · dsimp only [A]; rw [← neg_smul]
    · rw [← neg_smul]
  have hcomm1 : Commute A (α • (1 : Matrix (BitString N) (BitString N) ℂ)) :=
    (Commute.one_right A).smul_right α
  have hcomm2 : Commute ((-γ) • ((-Complex.I) • objectiveHam f))
      ((-α) • (1 : Matrix (BitString N) (BitString N) ℂ)) :=
    (Commute.one_right _).smul_right (-α)
  let : NormedAlgebra ℝ (Matrix (BitString N) (BitString N) ℂ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix (BitString N) (BitString N) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Matrix (BitString N) (BitString N) ℂ)
  have hcomm_rho :
      Commute (NormedSpace.exp (α • (1 : Matrix (BitString N) (BitString N) ℂ))) ρ :=
    ((Commute.one_left ρ).smul_left α).exp_left
  have hcomm_exp2 :
      Commute (NormedSpace.exp (α • (1 : Matrix (BitString N) (BitString N) ℂ)))
        (NormedSpace.exp ((-γ) • ((-Complex.I) • objectiveHam f))) :=
    ((Commute.one_left _).smul_left α).exp_left
  nth_rw 1 [h1]
  rw [h2, NormedSpace.exp_add_of_commute hcomm1, NormedSpace.exp_add_of_commute hcomm2,
    Matrix.mul_assoc (NormedSpace.exp A), hcomm_rho.eq, ← Matrix.mul_assoc (NormedSpace.exp A),
    Matrix.mul_assoc (NormedSpace.exp A * ρ), ← Matrix.mul_assoc (NormedSpace.exp (α • 1)),
    hcomm_exp2.eq, Matrix.mul_assoc (NormedSpace.exp ((-γ) • ((-Complex.I) • objectiveHam f))),
    ← NormedSpace.exp_add_of_commute
      (((Commute.refl (1 : Matrix (BitString N) (BitString N) ℂ)).smul_left α).smul_right (-α)),
    ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, Matrix.mul_one]

/-- The objective functional $F(\rho)$ is invariant under phase-separator gates $U_C(\gamma)$. -/
theorem objectiveFun_phaseSepGate_conj (f : BitString N → ℝ) (γ : ℝ)
    (ρ : Matrix (BitString N) (BitString N) ℂ) :
    objectiveFun f (stateAction (phaseSepGate f γ) ρ) = objectiveFun f ρ := by
  let : NormedAlgebra ℝ (Matrix (BitString N) (BitString N) ℂ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix (BitString N) (BitString N) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Matrix (BitString N) (BitString N) ℂ)
  rw [objectiveFun_def, objectiveFun_def, phaseSepGate_def, stateAction_expSU_eq_exp_conj]
  change ((NormedSpace.exp (γ • ((-Complex.I) • phaseSep f)) * ρ *
      NormedSpace.exp (-(γ • ((-Complex.I) • phaseSep f))) * objectiveHam f).trace).re = _
  have hcomm : Commute (NormedSpace.exp (-(γ • ((-Complex.I) • phaseSep f)))) (objectiveHam f) :=
    ((((commute_objectiveHam_phaseSep f).symm.smul_left (-Complex.I)).smul_left γ).neg_left)
      |>.exp_left
  rw [Matrix.mul_assoc _ _ (objectiveHam f), hcomm.eq, ← Matrix.mul_assoc,
    Matrix.trace_mul_cycle, ← Matrix.mul_assoc (NormedSpace.exp _),
    ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel,
    NormedSpace.exp_zero, Matrix.one_mul]

private lemma mixerGate_pi_eq_neg_one_pow (N : ℕ) :
    (mixerGate N Real.pi : Matrix (BitString N) (BitString N) ℂ) =
      ((-1 : ℂ) ^ N) • (1 : Matrix (BitString N) (BitString N) ℂ) := by
  let : NormedAlgebra ℝ (Matrix (BitString N) (BitString N) ℂ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix (BitString N) (BitString N) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Matrix (BitString N) (BitString N) ℂ)
  have hcomm (n m : Fin N) : Commute (pauliXMatrix n) (pauliXMatrix m) := by
    rw [Commute, SemiconjBy]; ext z z'
    simp only [Matrix.mul_apply, pauliXMatrix_apply]
    rw [Finset.sum_eq_single (QuantumInformation.bitFlip n z) (fun _ _ h ↦ by simp [h])
        (fun h ↦ (h (Finset.mem_univ _)).elim),
      Finset.sum_eq_single (QuantumInformation.bitFlip m z) (fun _ _ h ↦ by simp [h])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
    have hflip : QuantumInformation.bitFlip m (QuantumInformation.bitFlip n z) =
        QuantumInformation.bitFlip n (QuantumInformation.bitFlip m z) := by
      funext k
      by_cases hk1 : k = n <;> by_cases hk2 : k = m
      · subst hk1; subst hk2; simp [QuantumInformation.bitFlip_same]
      · subst hk1; simp [QuantumInformation.bitFlip_same, QuantumInformation.bitFlip_ne _ hk2]
      · subst hk2; simp [QuantumInformation.bitFlip_same, QuantumInformation.bitFlip_ne _ hk1]
      · simp [QuantumInformation.bitFlip_ne _ hk1, QuantumInformation.bitFlip_ne _ hk2]
    simp [hflip]
  have hexp_pauli (n : Fin N) :
      NormedSpace.exp (((Real.pi : ℂ) * Complex.I) • pauliXMatrix n) =
        (-1 : ℂ) • (1 : Matrix (BitString N) (BitString N) ℂ) := by
    have hsq : pauliXMatrix n * pauliXMatrix n = 1 := pauliXMatrix_mul_self n
    have h1 : ∀ t : ℝ, NormedSpace.exp (((t : ℂ) * Complex.I) • pauliXMatrix n) =
        (Complex.cos t) • (1 : Matrix (BitString N) (BitString N) ℂ) +
          (Complex.I * Complex.sin t) • pauliXMatrix n := by
      intro t
      let g : ℝ → Matrix (BitString N) (BitString N) ℂ := fun s ↦
        NormedSpace.exp (((-s : ℂ) * Complex.I) • pauliXMatrix n) *
          ((Complex.cos s) • (1 : Matrix (BitString N) (BitString N) ℂ) +
            (Complex.I * Complex.sin s) • pauliXMatrix n)
      have hreal_neg (s : ℝ) : (((-s : ℂ) * Complex.I) • pauliXMatrix n) =
          s • ((-Complex.I) • pauliXMatrix n) := by
        ext x y; simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, pauliXMatrix_apply]
        split_ifs <;> ring
      have hd_exp (s : ℝ) :
          HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (((-r : ℂ) * Complex.I) • pauliXMatrix n))
            (NormedSpace.exp (((-s : ℂ) * Complex.I) • pauliXMatrix n) *
              ((-Complex.I) • pauliXMatrix n)) s := by
        simpa only [hreal_neg] using hasDerivAt_exp_smul_const ((-Complex.I) • pauliXMatrix n) s
      have hd_c (s : ℝ) :
          HasDerivAt (fun r : ℝ ↦ Complex.cos (r : ℂ)) (-Complex.sin (s : ℂ)) s := by
        simpa using (Complex.hasDerivAt_cos (s : ℂ)).comp_ofReal
      have hd_s (s : ℝ) :
          HasDerivAt (fun r : ℝ ↦ Complex.sin (r : ℂ)) (Complex.cos (s : ℂ)) s := by
        simpa using (Complex.hasDerivAt_sin (s : ℂ)).comp_ofReal
      have hd_trig (s : ℝ) :
          HasDerivAt (fun r : ℝ ↦
              (Complex.cos (r : ℂ)) • (1 : Matrix (BitString N) (BitString N) ℂ) +
                (Complex.I * Complex.sin (r : ℂ)) • pauliXMatrix n)
            ((-Complex.sin (s : ℂ)) • (1 : Matrix (BitString N) (BitString N) ℂ) +
              (Complex.I * Complex.cos (s : ℂ)) • pauliXMatrix n) s :=
        ((hd_c s).smul_const _).add (((hd_s s).const_mul Complex.I).smul_const _)
      have hd_g (s : ℝ) : HasDerivAt g 0 s := by
        refine ((ContinuousLinearMap.mul ℝ
            (Matrix (BitString N) (BitString N) ℂ)).hasDerivAt_of_bilinear
          (fun _ ↦ hd_exp s) (fun _ ↦ hd_trig s)).congr_deriv ?_
        simp only [ContinuousLinearMap.mul_apply', Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, smul_smul]
        rw [Matrix.mul_assoc _ (pauliXMatrix n) (pauliXMatrix n), hsq, Matrix.mul_one]
        ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
        ring_nf; rw [Complex.I_sq]; ring
      have hg_const : g t = 1 := by
        simpa [g, NormedSpace.exp_zero] using is_const_of_deriv_eq_zero
          (fun s ↦ (hd_g s).differentiableAt) (fun s ↦ (hd_g s).deriv) t 0
      calc NormedSpace.exp (((t : ℂ) * Complex.I) • pauliXMatrix n)
          = NormedSpace.exp (((t : ℂ) * Complex.I) • pauliXMatrix n) * g t := by
            rw [hg_const, Matrix.mul_one]
        _ = (Complex.cos t) • (1 : Matrix (BitString N) (BitString N) ℂ) +
              (Complex.I * Complex.sin t) • pauliXMatrix n := by
            dsimp only [g]
            rw [← Matrix.mul_assoc,
              show ((-t : ℂ) * Complex.I) • pauliXMatrix n =
                -(((t : ℂ) * Complex.I) • pauliXMatrix n) by rw [neg_mul, neg_smul],
              ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
              NormedSpace.exp_zero, Matrix.one_mul]
    simpa [Complex.cos_pi, Complex.sin_pi] using h1 Real.pi
  rw [coe_mixerGate, mixerHam_def, neg_smul, smul_neg, smul_neg, smul_neg, neg_neg,
    Finset.smul_sum, Finset.smul_sum]
  have hsum_eq : ∑ x : Fin N, Real.pi • (Complex.I • pauliXMatrix x) =
      ∑ x : Fin N, ((Real.pi : ℂ) * Complex.I) • pauliXMatrix x :=
    Finset.sum_congr rfl fun n _ ↦ by ext x y; simp [Complex.real_smul]
  rw [hsum_eq]
  have hprod : ∀ s : Finset (Fin N),
      NormedSpace.exp (∑ x ∈ s, ((Real.pi : ℂ) * Complex.I) • pauliXMatrix x) =
        ((-1 : ℂ) ^ s.card) • (1 : Matrix (BitString N) (BitString N) ℂ) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [NormedSpace.exp_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, pow_succ',
        NormedSpace.exp_add_of_commute (Commute.sum_right _ _ _ fun b _ ↦
          ((hcomm a b).smul_left _).smul_right _), hexp_pauli a, ih,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  simpa using hprod Finset.univ

/-- Shifting the mixer angle by $\pi$ leaves density-matrix evolution invariant:
$\pi_\omega(U_B(\beta + \pi)) = \pi_\omega(U_B(\beta))$. -/
theorem stateAction_mixerGate_add_pi (N : ℕ) (β : ℝ)
    (ω : Matrix (BitString N) (BitString N) ℂ) :
    stateAction (mixerGate N (β + Real.pi)) ω = stateAction (mixerGate N β) ω := by
  rw [mixerGate_add, ← stateAction_mul]
  congr 1
  rw [stateAction_def, mixerGate_pi_eq_neg_one_pow]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_smul, star_pow, star_neg, star_one, ← mul_pow]
  norm_num

/-- A depth-$p$ QAOA circuit
$V(\vec{\beta},\vec{\gamma})=\prod_{q=1}^p U_B(\beta_q)U_C(\gamma_q)$. -/
def qaoaCircuit (f : BitString N → ℝ) {p : ℕ} (β γ : Fin p → ℝ) :
    Matrix.specialUnitaryGroup (BitString N) ℂ :=
  ((List.finRange p).map fun q ↦ mixerGate N (β q) * phaseSepGate f (γ q)).prod

theorem qaoaCircuit_def (f : BitString N → ℝ) {p : ℕ} (β γ : Fin p → ℝ) :
    qaoaCircuit f β γ =
      ((List.finRange p).map fun q ↦ mixerGate N (β q) * phaseSepGate f (γ q)).prod := by rfl

/-- A depth-$p$ phase-separator-first circuit $\prod_{i=1}^p U_C(\gamma_i) U_B(\beta_i)$. -/
def fixedDepthCircuit (f : BitString N → ℝ) {p : ℕ} (γ β : Fin p → ℝ) :
    Matrix.specialUnitaryGroup (BitString N) ℂ :=
  ((List.finRange p).map fun i ↦ phaseSepGate f (γ i) * mixerGate N (β i)).prod

theorem fixedDepthCircuit_def (f : BitString N → ℝ) {p : ℕ} (γ β : Fin p → ℝ) :
    fixedDepthCircuit f γ β =
      ((List.finRange p).map fun i ↦ phaseSepGate f (γ i) * mixerGate N (β i)).prod := by rfl

/-- The set $G_p \subseteq \mathrm{SU}(2^N)$ of circuits of depth $p$. -/
def fixedDepthCircuits (f : BitString N → ℝ) (p : ℕ) :
    Set (Matrix.specialUnitaryGroup (BitString N) ℂ) :=
  {U | ∃ γ β : Fin p → ℝ, U = fixedDepthCircuit f γ β}

theorem fixedDepthCircuits_def (f : BitString N → ℝ) (p : ℕ) :
    fixedDepthCircuits f p = {U | ∃ γ β : Fin p → ℝ, U = fixedDepthCircuit f γ β} := by rfl

@[simp]
theorem mem_fixedDepthCircuits_iff {f : BitString N → ℝ} {p : ℕ}
    {U : Matrix.specialUnitaryGroup (BitString N) ℂ} :
    U ∈ fixedDepthCircuits f p ↔ ∃ γ β : Fin p → ℝ, U = fixedDepthCircuit f γ β := by rfl

private lemma list_map_finRange_succ_last {α : Type*} [Monoid α] {p : ℕ} (g : Fin (p + 1) → α) :
    ((List.finRange (p + 1)).map g).prod =
      ((List.finRange p).map (g ∘ Fin.castSucc)).prod * g (Fin.last p) := by
  rw [List.finRange_succ_last, List.map_append, List.map_map, List.prod_append, List.map_singleton,
    List.prod_singleton]

private lemma list_map_finRange_succ {α : Type*} [Monoid α] {p : ℕ} (g : Fin (p + 1) → α) :
    ((List.finRange (p + 1)).map g).prod =
      g 0 * ((List.finRange p).map (g ∘ Fin.succ)).prod := by
  rw [List.finRange_succ, List.map_cons, List.map_map, List.prod_cons]

/-- The identity unitary belongs to $G_p$ for every depth $p$. -/
theorem one_mem_fixedDepthCircuits (f : BitString N → ℝ) (p : ℕ) :
    (1 : Matrix.specialUnitaryGroup (BitString N) ℂ) ∈ fixedDepthCircuits f p := by
  refine ⟨0, 0, ?_⟩; rw [fixedDepthCircuit_def]
  symm
  exact List.prod_eq_one fun x hx ↦ by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    simp

/-- Depth monotonicity: $G_p \subseteq G_{p + 1}$. -/
theorem fixedDepthCircuits_subset_succ (f : BitString N → ℝ) (p : ℕ) :
    fixedDepthCircuits f p ⊆ fixedDepthCircuits f (p + 1) := by
  rintro U ⟨γ, β, rfl⟩
  refine ⟨Fin.snoc γ 0, Fin.snoc β 0, ?_⟩
  rw [fixedDepthCircuit_def, fixedDepthCircuit_def, list_map_finRange_succ_last]
  simp [Function.comp_def]

/-- Monotonicity of fixed-depth circuit sets: $p \le q \implies G_p \subseteq G_q$. -/
theorem fixedDepthCircuits_mono (f : BitString N → ℝ) {p q : ℕ} (hpq : p ≤ q) :
    fixedDepthCircuits f p ⊆ fixedDepthCircuits f q := by
  induction hpq with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (fixedDepthCircuits_subset_succ f _)

/-- Product of a depth-$p$ circuit and a depth-$q$ circuit has depth $p + q$. -/
theorem fixedDepthCircuits_mul_mem {f : BitString N → ℝ} {p q : ℕ}
    {U V : Matrix.specialUnitaryGroup (BitString N) ℂ}
    (hU : U ∈ fixedDepthCircuits f p) (hV : V ∈ fixedDepthCircuits f q) :
    U * V ∈ fixedDepthCircuits f (p + q) := by
  rcases hU with ⟨γ₁, β₁, rfl⟩; rcases hV with ⟨γ₂, β₂, rfl⟩
  refine ⟨Fin.append γ₁ γ₂, Fin.append β₁ β₂, ?_⟩
  rw [fixedDepthCircuit_def, fixedDepthCircuit_def, fixedDepthCircuit_def]
  have hrange : List.finRange (p + q) =
      (List.finRange p).map (Fin.castAdd q) ++ (List.finRange q).map (Fin.natAdd p) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    by_cases hip : i < p
    · rw [List.getElem_append_left (by simpa using hip)]; simp
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hip)]
      ext; simp; omega
  rw [hrange, List.map_append, List.prod_append, List.map_map, List.map_map]
  simp [Function.comp_def]

private lemma phaseSepGate_mul_qaoaCircuit (f : BitString N → ℝ) {p : ℕ} (a : ℝ)
    (β γ : Fin p → ℝ) :
    phaseSepGate f a * qaoaCircuit f β γ =
      fixedDepthCircuit f (Fin.cons a γ) (Fin.snoc β 0) := by
  induction p generalizing a with
  | zero =>
    have h0 : Fin.snoc (α := fun _ ↦ ℝ) β 0 (0 : Fin 1) = 0 :=
      Fin.snoc_last (α := fun _ ↦ ℝ) 0 β
    simp [qaoaCircuit_def, fixedDepthCircuit_def, List.finRange_succ, h0]
  | succ p ih =>
    rw [qaoaCircuit_def, list_map_finRange_succ, fixedDepthCircuit_def, list_map_finRange_succ]
    simp only [Function.comp_def, Fin.cons_zero, Fin.cons_succ]
    have hsnoc0 : Fin.snoc (α := fun _ ↦ ℝ) β 0 0 = β 0 := by simp
    have hsnoc_succ :
        (fun i : Fin (p + 1) ↦ Fin.snoc (α := fun _ ↦ ℝ) β 0 i.succ) =
          Fin.snoc (α := fun _ ↦ ℝ) (β ∘ Fin.succ) 0 := by
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [Fin.succ_last]
      · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
    rw [hsnoc0, mul_assoc (mixerGate N (β 0)), ← mul_assoc (phaseSepGate f a) (mixerGate N (β 0)),
      ← qaoaCircuit_def, ih (γ 0) (fun x ↦ β x.succ) (fun x ↦ γ x.succ), fixedDepthCircuit_def]
    congr 2
    refine List.map_congr_left fun i _ ↦ ?_
    rw [show Fin.snoc (α := fun _ ↦ ℝ) β 0 i.succ =
        Fin.snoc (α := fun _ ↦ ℝ) (fun x ↦ β x.succ) 0 i from congrFun hsnoc_succ i]
    have hcons : Fin.cons (α := fun _ ↦ ℝ) (γ 0) (fun x ↦ γ x.succ) i = γ i :=
      Fin.cases rfl (fun _ ↦ rfl) i
    rw [hcons]

private lemma mixerGate_mul_fixedDepthCircuit (f : BitString N → ℝ) {p : ℕ} (a : ℝ)
    (γ β : Fin p → ℝ) :
    mixerGate N a * fixedDepthCircuit f γ β =
      qaoaCircuit f (Fin.cons a β) (Fin.snoc γ 0) := by
  induction p generalizing a with
  | zero =>
    have h0 : Fin.snoc (α := fun _ ↦ ℝ) γ 0 (0 : Fin 1) = 0 :=
      Fin.snoc_last (α := fun _ ↦ ℝ) 0 γ
    simp [qaoaCircuit_def, fixedDepthCircuit_def, List.finRange_succ, h0]
  | succ p ih =>
    rw [fixedDepthCircuit_def, list_map_finRange_succ, qaoaCircuit_def, list_map_finRange_succ]
    simp only [Function.comp_def, Fin.cons_zero, Fin.cons_succ]
    have hsnoc0 : Fin.snoc (α := fun _ ↦ ℝ) γ 0 0 = γ 0 := by simp
    have hsnoc_succ :
        (fun i : Fin (p + 1) ↦ Fin.snoc (α := fun _ ↦ ℝ) γ 0 i.succ) =
          Fin.snoc (α := fun _ ↦ ℝ) (γ ∘ Fin.succ) 0 := by
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [Fin.succ_last]
      · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
    rw [hsnoc0, mul_assoc (phaseSepGate f (γ 0)),
      ← mul_assoc (mixerGate N a) (phaseSepGate f (γ 0)),
      ← fixedDepthCircuit_def, ih (β 0) (fun x ↦ γ x.succ) (fun x ↦ β x.succ), qaoaCircuit_def]
    congr 2
    refine List.map_congr_left fun i _ ↦ ?_
    rw [show Fin.snoc (α := fun _ ↦ ℝ) γ 0 i.succ =
        Fin.snoc (α := fun _ ↦ ℝ) (fun x ↦ γ x.succ) 0 i from congrFun hsnoc_succ i]
    have hcons : Fin.cons (α := fun _ ↦ ℝ) (β 0) (fun x ↦ β x.succ) i = β i :=
      Fin.cases rfl (fun _ ↦ rfl) i
    rw [hcons]

/-- Every mixer-first circuit `qaoaCircuit f β γ` of depth $p$ lies in $G_{p + 1}$. -/
theorem qaoaCircuit_mem_fixedDepthCircuits_succ (f : BitString N → ℝ) {p : ℕ}
    (β γ : Fin p → ℝ) : qaoaCircuit f β γ ∈ fixedDepthCircuits f (p + 1) :=
  ⟨Fin.cons 0 γ, Fin.snoc β 0, by
    simpa only [phaseSepGate_zero, one_mul] using (phaseSepGate_mul_qaoaCircuit f 0 β γ)⟩

/-- Every depth-$p$ circuit in $G_p$ is realizable as a mixer-first `qaoaCircuit` of depth
$p + 1$. -/
theorem exists_qaoaCircuit_of_mem_fixedDepthCircuits {f : BitString N → ℝ} {p : ℕ}
    {U : Matrix.specialUnitaryGroup (BitString N) ℂ} (hU : U ∈ fixedDepthCircuits f p) :
    ∃ β γ : Fin (p + 1) → ℝ, U = qaoaCircuit f β γ := by
  rcases hU with ⟨γ, β, rfl⟩
  exact ⟨Fin.cons 0 β, Fin.snoc γ 0, by
    simpa only [mixerGate_zero, one_mul] using (mixerGate_mul_fixedDepthCircuit f 0 γ β)⟩

private lemma fixedDepthCircuit_inv (f : BitString N → ℝ) {p : ℕ} (γ β : Fin p → ℝ) :
    (fixedDepthCircuit f γ β)⁻¹ =
      qaoaCircuit f (fun i ↦ -β i.rev) (fun i ↦ -γ i.rev) := by
  induction p with
  | zero => simp [fixedDepthCircuit_def, qaoaCircuit_def]
  | succ p ih =>
    rw [fixedDepthCircuit_def, list_map_finRange_succ_last, mul_inv_rev, mul_inv_rev,
      ← mixerGate_neg, ← phaseSepGate_neg,
      show (List.map ((fun i ↦ phaseSepGate f (γ i) * mixerGate N (β i)) ∘ Fin.castSucc)
          (List.finRange p)).prod = fixedDepthCircuit f (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) from
        rfl, ih]
    conv_rhs => rw [qaoaCircuit_def, list_map_finRange_succ]
    rw [qaoaCircuit_def]
    simp only [Function.comp_def, Fin.rev_zero, Fin.rev_succ]

/-- The inverse of a depth-$p$ circuit lies in $G_{p + 1}$. -/
theorem fixedDepthCircuits_inv_mem {f : BitString N → ℝ} {p : ℕ}
    {U : Matrix.specialUnitaryGroup (BitString N) ℂ} (hU : U ∈ fixedDepthCircuits f p) :
    U⁻¹ ∈ fixedDepthCircuits f (p + 1) := by
  rcases hU with ⟨γ, β, rfl⟩
  rw [fixedDepthCircuit_inv]
  exact qaoaCircuit_mem_fixedDepthCircuits_succ f _ _

end GatesAndCircuits

/-! ### Finite-Depth Group, Asymptotic Group, and Lie Algebras -/

section GroupsAndLieAlgebras

variable {N : ℕ}

/-- The two skew-Hermitian QAOA Lie algebra generators $\{i B, i C\}$. -/
def qaoaGeneratorSet (f : BitString N → ℝ) : Set (Matrix (BitString N) (BitString N) ℂ) :=
  {Complex.I • mixerHam N, Complex.I • phaseSep f}

theorem qaoaGeneratorSet_def (f : BitString N → ℝ) :
    qaoaGeneratorSet f = {Complex.I • mixerHam N, Complex.I • phaseSep f} := by rfl

/-- Both QAOA generators $i B$ and $i C$ lie in $\mathfrak{su}(2^N)$. -/
theorem qaoaGeneratorSet_subset_su (f : BitString N → ℝ) :
    qaoaGeneratorSet f ⊆ LieAlgebra.Unitary.su (BitString N) := by
  rintro M (rfl | rfl)
  · exact I_smul_mixerHam_mem_su N
  · exact I_smul_phaseSep_mem_su f

/-- Subgroup of $\mathrm{SU}(2^N)$ generated by all finite-depth QAOA circuits. -/
def finiteDepthGroup (f : BitString N → ℝ) :
    Subgroup (Matrix.specialUnitaryGroup (BitString N) ℂ) :=
  Matrix.oneParamSubgroupClosure (qaoaGeneratorSet f) (qaoaGeneratorSet_subset_su f)

theorem finiteDepthGroup_def (f : BitString N → ℝ) :
    finiteDepthGroup f =
      Matrix.oneParamSubgroupClosure (qaoaGeneratorSet f) (qaoaGeneratorSet_subset_su f) := by rfl

/-- Every mixer gate $U_B(\beta)$ lies in `finiteDepthGroup f`. -/
theorem mixerGate_mem_finiteDepthGroup (f : BitString N → ℝ) (β : ℝ) :
    mixerGate N β ∈ finiteDepthGroup f := by
  rw [finiteDepthGroup_def, mixerGate_def]
  have hmem := Matrix.expSU_mem_oneParamSubgroupClosure (qaoaGeneratorSet_subset_su f)
    (Set.mem_insert (Complex.I • mixerHam N) _) (-β)
  have heq : (β • (⟨(-Complex.I) • mixerHam N, neg_I_smul_mixerHam_mem_su N⟩ :
      LieAlgebra.Unitary.su (BitString N))) =
      ⟨(-β) • (Complex.I • mixerHam N),
        (LieAlgebra.Unitary.su (BitString N)).smul_mem (-β)
          (qaoaGeneratorSet_subset_su f (Set.mem_insert _ _))⟩ :=
    Subtype.ext (by change β • ((-Complex.I) • mixerHam N) = (-β) • (Complex.I • mixerHam N)
                    rw [neg_smul, neg_smul, smul_neg])
  rw [heq]; exact hmem

/-- Every phase-separator gate $U_C(\gamma)$ lies in `finiteDepthGroup f`. -/
theorem phaseSepGate_mem_finiteDepthGroup (f : BitString N → ℝ) (γ : ℝ) :
    phaseSepGate f γ ∈ finiteDepthGroup f := by
  rw [finiteDepthGroup_def, phaseSepGate_def]
  have hmem := Matrix.expSU_mem_oneParamSubgroupClosure (qaoaGeneratorSet_subset_su f)
    (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (-γ)
  have heq : (γ • (⟨(-Complex.I) • phaseSep f, neg_I_smul_phaseSep_mem_su f⟩ :
      LieAlgebra.Unitary.su (BitString N))) =
      ⟨(-γ) • (Complex.I • phaseSep f),
        (LieAlgebra.Unitary.su (BitString N)).smul_mem (-γ)
          (qaoaGeneratorSet_subset_su f (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩ :=
    Subtype.ext (by change γ • ((-Complex.I) • phaseSep f) = (-γ) • (Complex.I • phaseSep f)
                    rw [neg_smul, neg_smul, smul_neg])
  rw [heq]; exact hmem

/-- The carrier of `finiteDepthGroup f` equals the ascending union
$\bigcup_{p \in \mathbb{N}} G_p$. -/
theorem coe_finiteDepthGroup_eq_iUnion_fixedDepthCircuits (f : BitString N → ℝ) :
    (finiteDepthGroup f : Set (Matrix.specialUnitaryGroup (BitString N) ℂ)) =
      ⋃ p : ℕ, fixedDepthCircuits f p := by
  let H : Subgroup (Matrix.specialUnitaryGroup (BitString N) ℂ) :=
    { carrier := ⋃ p : ℕ, fixedDepthCircuits f p
      one_mem' := Set.mem_iUnion.mpr ⟨0, one_mem_fixedDepthCircuits f 0⟩
      mul_mem' := fun {U V} hU hV ↦ by
        obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hU; obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hV
        exact Set.mem_iUnion.mpr ⟨p + q, fixedDepthCircuits_mul_mem hp hq⟩
      inv_mem' := fun {U} hU ↦ by
        obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hU
        exact Set.mem_iUnion.mpr ⟨p + 1, fixedDepthCircuits_inv_mem hp⟩ }
  have hEq : finiteDepthGroup f = H := le_antisymm ?_ ?_
  · exact congrArg SetLike.coe hEq
  · rw [finiteDepthGroup_def, Matrix.oneParamSubgroupClosure_def, Subgroup.closure_le]
    rintro _ ⟨A, hA, t, rfl⟩
    rcases hA with rfl | rfl
    · refine Set.mem_iUnion.mpr ⟨1, fun _ ↦ 0, fun _ ↦ -t, ?_⟩
      rw [fixedDepthCircuit_def, list_map_finRange_succ]
      simp only [List.finRange_zero, List.map_nil, List.prod_nil, mul_one, phaseSepGate_zero,
        one_mul, mixerGate_def]
      congr 1
      exact Subtype.ext (by
        change t • (Complex.I • mixerHam N) = (-t) • ((-Complex.I) • mixerHam N)
        rw [neg_smul, neg_smul, smul_neg, neg_neg])
    · refine Set.mem_iUnion.mpr ⟨1, fun _ ↦ -t, fun _ ↦ 0, ?_⟩
      rw [fixedDepthCircuit_def, list_map_finRange_succ]
      simp only [List.finRange_zero, List.map_nil, List.prod_nil, mul_one, mixerGate_zero,
        mul_one, phaseSepGate_def]
      congr 1
      exact Subtype.ext (by
        change t • (Complex.I • phaseSep f) = (-t) • ((-Complex.I) • phaseSep f)
        rw [neg_smul, neg_smul, smul_neg, neg_neg])
  · intro U hU
    obtain ⟨p, γ, β, rfl⟩ := Set.mem_iUnion.mp hU
    rw [fixedDepthCircuit_def]
    refine (finiteDepthGroup f).list_prod_mem fun g hg ↦ ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    exact (finiteDepthGroup f).mul_mem (phaseSepGate_mem_finiteDepthGroup f (γ i))
      (mixerGate_mem_finiteDepthGroup f (β i))

/-- Every element of `finiteDepthGroup f` is realized by a finite mixer-first `qaoaCircuit`. -/
theorem mem_finiteDepthGroup_iff_exists_qaoaCircuit (f : BitString N → ℝ)
    {U : Matrix.specialUnitaryGroup (BitString N) ℂ} :
    U ∈ finiteDepthGroup f ↔ ∃ (p : ℕ) (β γ : Fin p → ℝ), U = qaoaCircuit f β γ := by
  constructor
  · intro hU
    have hmem : U ∈ ⋃ p : ℕ, fixedDepthCircuits f p :=
      coe_finiteDepthGroup_eq_iUnion_fixedDepthCircuits f ▸ hU
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨β, γ, rfl⟩ := exists_qaoaCircuit_of_mem_fixedDepthCircuits hp
    exact ⟨p + 1, β, γ, rfl⟩
  · rintro ⟨p, β, γ, rfl⟩
    rw [← SetLike.mem_coe, coe_finiteDepthGroup_eq_iUnion_fixedDepthCircuits]
    exact Set.mem_iUnion.mpr ⟨p + 1, qaoaCircuit_mem_fixedDepthCircuits_succ f β γ⟩

/-- The asymptotic QAOA circuit group $G(B, C) = \overline{\bigcup_p G_p} \le \mathrm{SU}(2^N)$. -/
def asymptoticGroup (f : BitString N → ℝ) :
    Subgroup (Matrix.specialUnitaryGroup (BitString N) ℂ) :=
  (finiteDepthGroup f).topologicalClosure

theorem asymptoticGroup_def (f : BitString N → ℝ) :
    asymptoticGroup f = (finiteDepthGroup f).topologicalClosure := by rfl

/-- The asymptotic group $G(B, C)$ is closed in $\mathrm{SU}(2^N)$. -/
theorem asymptoticGroup_isClosed (f : BitString N → ℝ) :
    IsClosed (asymptoticGroup f : Set (Matrix.specialUnitaryGroup (BitString N) ℂ)) :=
  (finiteDepthGroup f).isClosed_topologicalClosure

/-- The asymptotic group $G(B, C)$ is compact. -/
theorem asymptoticGroup_isCompact (f : BitString N → ℝ) :
    IsCompact (asymptoticGroup f : Set (Matrix.specialUnitaryGroup (BitString N) ℂ)) :=
  (asymptoticGroup_isClosed f).isCompact

/-- Topological closure formula $G = \overline{\bigcup_{p \in \mathbb{N}} G_p}$. -/
theorem coe_asymptoticGroup_eq_closure_iUnion (f : BitString N → ℝ) :
    (asymptoticGroup f : Set (Matrix.specialUnitaryGroup (BitString N) ℂ)) =
      closure (⋃ p : ℕ, fixedDepthCircuits f p) := by
  rw [asymptoticGroup_def, Subgroup.topologicalClosure_coe,
    coe_finiteDepthGroup_eq_iUnion_fixedDepthCircuits]

/-- Every fixed-depth circuit set $G_p$ is contained in $G(B, C)$. -/
theorem fixedDepthCircuits_subset_asymptoticGroup (f : BitString N → ℝ) (p : ℕ) :
    fixedDepthCircuits f p ⊆ (asymptoticGroup f : Set _) := by
  rw [coe_asymptoticGroup_eq_closure_iUnion]
  exact (Set.subset_iUnion (fixedDepthCircuits f) p).trans subset_closure

/-- The Lie subalgebra generated by $\{i B, i C\}$ inside $M_{2^N}(\mathbb{C})$. -/
def generatedLieAlgebra (f : BitString N → ℝ) :
    LieSubalgebra ℝ (Matrix (BitString N) (BitString N) ℂ) :=
  LieSubalgebra.lieSpan ℝ (Matrix (BitString N) (BitString N) ℂ) (qaoaGeneratorSet f)

theorem generatedLieAlgebra_def (f : BitString N → ℝ) :
    generatedLieAlgebra f =
      LieSubalgebra.lieSpan ℝ (Matrix (BitString N) (BitString N) ℂ) (qaoaGeneratorSet f) := by
  rfl

/-- The Lie algebra $\mathfrak{g}(B, C) = \mathrm{Lie}(G(B, C))$ of the closed subgroup
$G(B, C)$. -/
def asymptoticLieAlgebra (f : BitString N → ℝ) :
    LieSubalgebra ℝ (Matrix (BitString N) (BitString N) ℂ) :=
  Matrix.specialUnitaryLieAlgebra (asymptoticGroup f) (asymptoticGroup_isClosed f)

theorem asymptoticLieAlgebra_def (f : BitString N → ℝ) :
    asymptoticLieAlgebra f =
      Matrix.specialUnitaryLieAlgebra (asymptoticGroup f) (asymptoticGroup_isClosed f) := by rfl

/-- Inclusion $\mathfrak{g}(B, C) \subseteq \mathfrak{su}(2^N)$. -/
theorem asymptoticLieAlgebra_le_su (f : BitString N → ℝ) :
    asymptoticLieAlgebra f ≤ LieAlgebra.Unitary.su (BitString N) :=
  Matrix.specialUnitaryLieAlgebra_le_su (asymptoticGroup f) (asymptoticGroup_isClosed f)

/-- Inclusion $\mathrm{Lie}(\{i B, i C\}) \subseteq \mathfrak{g}(B, C)$. -/
theorem generatedLieAlgebra_le_asymptoticLieAlgebra (f : BitString N → ℝ) :
    generatedLieAlgebra f ≤ asymptoticLieAlgebra f := by
  rw [generatedLieAlgebra_def, LieSubalgebra.lieSpan_le]
  intro A hA
  rw [SetLike.mem_coe, asymptoticLieAlgebra_def, Matrix.mem_specialUnitaryLieAlgebra_iff]
  refine ⟨qaoaGeneratorSet_subset_su f hA, fun t ↦ ?_⟩
  exact Subgroup.le_topologicalClosure _
    (Matrix.expSU_mem_oneParamSubgroupClosure (qaoaGeneratorSet_subset_su f) hA t)

end GroupsAndLieAlgebras

end Papers.arxiv_2210_12406

end
