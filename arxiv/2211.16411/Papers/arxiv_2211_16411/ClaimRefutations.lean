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

public import Papers.arxiv_2211_16411.UnitaryEquivalence

/-!
# Refutations of Section 3 False Claims and Standing-Hypothesis Non-Vacuity

This module proves formal refutations of the false mathematical claims in Section 3 of
Watson & Musielak (`arXiv:2211.16411v1`) under all standing and local hypotheses, together with
a standing-hypothesis non-vacuity witness, all under standard Lean axioms:

1. `psiA_not_cde_solution`, `psiB_not_cde_solution`: the states `ψ^A` and `ψ^B` constructed at
   `main.tex:130-135` equal the `α = 0` rest-frame Dirac solutions `u_s(0;0) e^{-imt}` and
   `v_s(0;0) e^{+imt}` and fail to solve the Chiral Dirac Equation whenever `cos α ≠ 1`.
2. `psiA0_trig_mismatch`, `psiA0_exponent_mismatch`, `psiB0_trig_mismatch`,
   `psiB0_exponent_mismatch`, and `psiA0*_not_de_solution` / `psiB0*_not_de_solution`: the
   chained identities in `main.tex:153-160` fail due to both an exponent error
   (`-i α γ⁵ / 2` vs `-i α γ⁵`) and a half-angle trigonometric error (`α` vs `α / 2`), and none
   of the expressions solve the free Dirac equation when `sin α ≠ 0` or `sin (α / 2) ≠ 0`.
3. `cde_parity_unitary_counterexample_pi`, `refute_no_unitary_at_nonzero_alpha`, and
   `refute_no_unitary_except_identity_at_zero`: refutations of the main claim and Footnote 2 at
   `main.tex:165-167` (and `main.tex:35-37`), using `U(-π) = -i γ⁵ ≠ 1` at `α = π ≠ 0` and the
   unitary parity operator `P̂ = λ γ⁰ ≠ 1` at `α = 0`.
4. `standing_hypotheses_nonvacuous`: simultaneous witness on `diracGamma`.

## Main declarations

* `psiA`, `psiB`, `psiA_eq_rest_diracU`, `psiB_eq_rest_diracV`
* `psiA_not_cde_solution`, `psiB_not_cde_solution`
* `psiA0Claimed`, `psiA0Mid`, `psiA0Expanded`, `psiB0Claimed`, `psiB0Mid`, `psiB0Expanded`
* `psiA0_trig_mismatch`, `psiA0_exponent_mismatch`, `psiB0_trig_mismatch`,
  `psiB0_exponent_mismatch`
* `psiA0Expanded_not_de_solution`, `psiA0Claimed_not_de_solution`, `psiA0Mid_not_de_solution`,
  `psiB0Expanded_not_de_solution`, `psiB0Claimed_not_de_solution`, `psiB0Mid_not_de_solution`
* `cde_parity_unitary_counterexample_pi`, `refute_no_unitary_at_nonzero_alpha`,
  `refute_no_unitary_except_identity_at_zero`, `standing_hypotheses_nonvacuous`

## Source correspondence

* Section 1 (`main.tex:35-37`) and Section 3 (`main.tex:130-135`, `153-160`, `165-167`) of
  `arXiv:2211.16411v1`.

## Formalization Notes

Refutes `main.tex:130-135` (`psiA_not_cde_solution`, `psiB_not_cde_solution`), `main.tex:153-160`
(`psiA0_trig_mismatch`, `psiA0_exponent_mismatch`, `psiB0_trig_mismatch`,
`psiB0_exponent_mismatch`, and `*_not_de_solution`), and `main.tex:165-167` / `35-37`
(`cde_parity_unitary_counterexample_pi`, `refute_no_unitary_at_nonzero_alpha`,
`refute_no_unitary_except_identity_at_zero`). Downstream claims at `main.tex:169-171` are
omitted.
-/

public section

namespace Papers.arxiv_2211_16411

open Matrix

/-! ## Refutation Theorems and Non-Vacuity -/

/-- The state `ψ^A(x; α) = e^{-i α γ⁵ / 2} u_s(0; α) e^{-i m t}` from Section 3. -/
noncomputable def psiA (m α : ℝ) (s : Fin 2) : SpinorField :=
  fun x ↦ chiralRotation diracGamma (-α) *ᵥ psiPlusAlpha m 0 α s x

/-- Unapplied defining equation for `psiA`. -/
theorem psiA_def :
    psiA = fun m α s x ↦ chiralRotation diracGamma (-α) *ᵥ psiPlusAlpha m 0 α s x := by rfl

/-- Evaluation of `psiA`. -/
@[simp]
theorem psiA_apply (m α : ℝ) (s : Fin 2) (x : Fin 4 → ℝ) :
    psiA m α s x = chiralRotation diracGamma (-α) *ᵥ psiPlusAlpha m 0 α s x := by rfl

/-- The state `ψ^B(x; α) = e^{-i α γ⁵ / 2} v_s(0; α) e^{+i m t}` from Section 3. -/
noncomputable def psiB (m α : ℝ) (s : Fin 2) : SpinorField :=
  fun x ↦ chiralRotation diracGamma (-α) *ᵥ psiMinusAlpha m 0 α s x

/-- Unapplied defining equation for `psiB`. -/
theorem psiB_def :
    psiB = fun m α s x ↦ chiralRotation diracGamma (-α) *ᵥ psiMinusAlpha m 0 α s x := by rfl

/-- Evaluation of `psiB`. -/
@[simp]
theorem psiB_apply (m α : ℝ) (s : Fin 2) (x : Fin 4 → ℝ) :
    psiB m α s x = chiralRotation diracGamma (-α) *ᵥ psiMinusAlpha m 0 α s x := by rfl

/-- For `0 < m`, `ψ^A(x; α) = u_s(0; 0) e^{-i m t}`. -/
theorem psiA_eq_rest_diracU {m : ℝ} (hm : 0 < m) (α : ℝ) (s : Fin 2) :
    psiA m α s = restWavePlus m (diracSpinorU m 0 s) := by
  ext x i
  rw [psiA_apply, psiPlusAlpha_apply, onShellMomentum_zero_of_pos hm, Matrix.mulVec_smul,
    chiralSpinorU_eq_chiralRotation, chiralRotation_neg_mulVec_cancel, restWavePlus_apply]

/-- For `0 < m`, `ψ^B(x; α) = v_s(0; 0) e^{+i m t}`. -/
theorem psiB_eq_rest_diracV {m : ℝ} (hm : 0 < m) (α : ℝ) (s : Fin 2) :
    psiB m α s = restWaveMinus m (diracSpinorV m 0 s) := by
  ext x i
  rw [psiB_apply, psiMinusAlpha_apply, onShellMomentum_zero_of_pos hm, Matrix.mulVec_smul,
    chiralSpinorV_eq_chiralRotation, chiralRotation_neg_mulVec_cancel, restWaveMinus_apply]

/-- Refutation of `main.tex:130-135`: `ψ^A` fails to solve the CDE whenever `cos α ≠ 1`. -/
theorem psiA_not_cde_solution :
    ∀ (m α : ℝ), 0 < m → Real.cos α ≠ 1 → ∀ s : Fin 2, ¬ SolvesCDE diracGamma m α (psiA m α s) := by
  intro m α hm hcos s hcde
  rw [psiA_eq_rest_diracU hm α s, restWavePlus_def, solvesCDE_planeWavePlus_iff, slash_rest,
    Matrix.smul_mulVec] at hcde
  have hcde' : diracGamma.γ 0 *ᵥ diracSpinorU m 0 s =
      chiralFactor diracGamma α *ᵥ diracSpinorU m 0 s :=
    smul_right_injective (Fin 4 → ℂ) (Complex.ofReal_ne_zero.mpr hm.ne') hcde
  have hpos := congrArg (posParityProj diracGamma *ᵥ ·) hcde'
  have hlhs : posParityProj diracGamma *ᵥ (diracGamma.γ 0 *ᵥ diracSpinorU m 0 s) =
      diracSpinorU m 0 s := by
    rw [diracGamma_zero_mulVec_diracSpinorU hm s, posParityProj_diracU hm s]
  have hrhs : posParityProj diracGamma *ᵥ (chiralFactor diracGamma α *ᵥ diracSpinorU m 0 s) =
      (Real.cos α : ℂ) • diracSpinorU m 0 s := by
    rw [chiralFactor_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, γ5_mulVec_diracSpinorU, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_smul, posParityProj_diracU hm s, posParityProj_diracV hm (1 - s),
      smul_zero, sub_zero]
  rw [hlhs, hrhs] at hpos
  have hsub : ((1 : ℂ) - (Real.cos α : ℂ)) • diracSpinorU m 0 s = 0 := by
    rw [sub_smul, one_smul, ← hpos, sub_self]
  rcases smul_eq_zero.mp hsub with hc | hu
  · exact hcos (Complex.ofReal_eq_one.mp (sub_eq_zero.mp hc).symm)
  · exact diracSpinorU_ne_zero 0 s hm hu

/-- Refutation of `main.tex:130-135`: `ψ^B` fails to solve the CDE whenever `cos α ≠ 1`. -/
theorem psiB_not_cde_solution :
    ∀ (m α : ℝ), 0 < m → Real.cos α ≠ 1 → ∀ s : Fin 2, ¬ SolvesCDE diracGamma m α (psiB m α s) := by
  intro m α hm hcos s hcde
  rw [psiB_eq_rest_diracV hm α s, restWaveMinus_def, solvesCDE_planeWaveMinus_iff, slash_rest,
    Matrix.smul_mulVec] at hcde
  have hcde' : diracGamma.γ 0 *ᵥ diracSpinorV m 0 s =
      -(chiralFactor diracGamma α *ᵥ diracSpinorV m 0 s) := by
    apply smul_right_injective (Fin 4 → ℂ) (Complex.ofReal_ne_zero.mpr hm.ne')
    simpa only [neg_smul, ← smul_neg] using hcde
  rw [diracGamma_zero_mulVec_diracSpinorV hm s, neg_inj] at hcde'
  have hneg := congrArg (negParityProj diracGamma *ᵥ ·) hcde'
  have hrhs : negParityProj diracGamma *ᵥ (chiralFactor diracGamma α *ᵥ diracSpinorV m 0 s) =
      (Real.cos α : ℂ) • diracSpinorV m 0 s := by
    rw [chiralFactor_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, γ5_mulVec_diracSpinorV, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_smul, negParityProj_diracV hm s, negParityProj_diracU hm (1 - s),
      smul_zero, sub_zero]
  rw [negParityProj_diracV hm s, hrhs] at hneg
  have hsub : ((1 : ℂ) - (Real.cos α : ℂ)) • diracSpinorV m 0 s = 0 := by
    rw [sub_smul, one_smul, ← hneg, sub_self]
  rcases smul_eq_zero.mp hsub with hc | hv
  · exact hcos (Complex.ofReal_eq_one.mp (sub_eq_zero.mp hc).symm)
  · exact diracSpinorV_ne_zero 0 s hm hv

/-- Leftmost expression `e^{-i α γ⁵ / 2} ψ^A(x; α)` from `main.tex:154-156`. -/
noncomputable def psiA0Claimed (m α : ℝ) (s : Fin 2) : SpinorField :=
  fun x ↦ chiralRotation diracGamma (-α) *ᵥ psiA m α s x

/-- Unapplied defining equation for `psiA0Claimed`. -/
theorem psiA0Claimed_def :
    psiA0Claimed = fun m α s x ↦ chiralRotation diracGamma (-α) *ᵥ psiA m α s x := by rfl

/-- Evaluation of `psiA0Claimed`. -/
@[simp]
theorem psiA0Claimed_apply (m α : ℝ) (s : Fin 2) (x : Fin 4 → ℝ) :
    psiA0Claimed m α s x = chiralRotation diracGamma (-α) *ᵥ psiA m α s x := by rfl

/-- Middle expression `e^{-i α γ⁵} u_s(0; 0) e^{-i m t}` from `main.tex:155`. -/
noncomputable def psiA0Mid (m α : ℝ) (s : Fin 2) : SpinorField :=
  fun x ↦ planeWavePlus ![m, 0, 0, 0] x • (chiralFactor diracGamma α *ᵥ diracSpinorU m 0 s)

/-- Unapplied defining equation for `psiA0Mid`. -/
theorem psiA0Mid_def :
    psiA0Mid = fun m α s x ↦
      planeWavePlus ![m, 0, 0, 0] x • (chiralFactor diracGamma α *ᵥ diracSpinorU m 0 s) := by rfl

/-- Evaluation of `psiA0Mid`. -/
@[simp]
theorem psiA0Mid_apply (m α : ℝ) (s : Fin 2) (x : Fin 4 → ℝ) :
    psiA0Mid m α s x =
      planeWavePlus ![m, 0, 0, 0] x • (chiralFactor diracGamma α *ᵥ diracSpinorU m 0 s) := by rfl

/-- Rightmost expanded expression `(cos(α/2) u_s - i sin(α/2) v_{1-s}) e^{-i m t}` from
`main.tex:155-156`. -/
noncomputable def psiA0Expanded (m α : ℝ) (s : Fin 2) : SpinorField :=
  fun x ↦
    planeWavePlus ![m, 0, 0, 0] x •
      ((Real.cos (α / 2) : ℂ) • diracSpinorU m 0 s -
        (Complex.I * (Real.sin (α / 2) : ℂ)) • diracSpinorV m 0 (1 - s))

/-- Unapplied defining equation for `psiA0Expanded`. -/
theorem psiA0Expanded_def :
    psiA0Expanded = fun m α s x ↦
      planeWavePlus ![m, 0, 0, 0] x •
        ((Real.cos (α / 2) : ℂ) • diracSpinorU m 0 s -
          (Complex.I * (Real.sin (α / 2) : ℂ)) • diracSpinorV m 0 (1 - s)) := by rfl

/-- Evaluation of `psiA0Expanded`. -/
@[simp]
theorem psiA0Expanded_apply (m α : ℝ) (s : Fin 2) (x : Fin 4 → ℝ) :
    psiA0Expanded m α s x =
      planeWavePlus ![m, 0, 0, 0] x •
        ((Real.cos (α / 2) : ℂ) • diracSpinorU m 0 s -
          (Complex.I * (Real.sin (α / 2) : ℂ)) • diracSpinorV m 0 (1 - s)) := by rfl

/-- Leftmost expression `e^{-i α γ⁵ / 2} ψ^B(x; α)` from `main.tex:157-159`. -/
noncomputable def psiB0Claimed (m α : ℝ) (s : Fin 2) : SpinorField :=
  fun x ↦ chiralRotation diracGamma (-α) *ᵥ psiB m α s x

/-- Unapplied defining equation for `psiB0Claimed`. -/
theorem psiB0Claimed_def :
    psiB0Claimed = fun m α s x ↦ chiralRotation diracGamma (-α) *ᵥ psiB m α s x := by rfl

/-- Evaluation of `psiB0Claimed`. -/
@[simp]
theorem psiB0Claimed_apply (m α : ℝ) (s : Fin 2) (x : Fin 4 → ℝ) :
    psiB0Claimed m α s x = chiralRotation diracGamma (-α) *ᵥ psiB m α s x := by rfl

/-- Middle expression `e^{-i α γ⁵} v_s(0; 0) e^{+i m t}` from `main.tex:158`. -/
noncomputable def psiB0Mid (m α : ℝ) (s : Fin 2) : SpinorField :=
  fun x ↦ planeWaveMinus ![m, 0, 0, 0] x • (chiralFactor diracGamma α *ᵥ diracSpinorV m 0 s)

/-- Unapplied defining equation for `psiB0Mid`. -/
theorem psiB0Mid_def :
    psiB0Mid = fun m α s x ↦
      planeWaveMinus ![m, 0, 0, 0] x • (chiralFactor diracGamma α *ᵥ diracSpinorV m 0 s) := by rfl

/-- Evaluation of `psiB0Mid`. -/
@[simp]
theorem psiB0Mid_apply (m α : ℝ) (s : Fin 2) (x : Fin 4 → ℝ) :
    psiB0Mid m α s x =
      planeWaveMinus ![m, 0, 0, 0] x • (chiralFactor diracGamma α *ᵥ diracSpinorV m 0 s) := by rfl

/-- Rightmost expanded expression `(cos(α/2) v_s - i sin(α/2) u_{1-s}) e^{+i m t}` from
`main.tex:158-159`. -/
noncomputable def psiB0Expanded (m α : ℝ) (s : Fin 2) : SpinorField :=
  fun x ↦
    planeWaveMinus ![m, 0, 0, 0] x •
      ((Real.cos (α / 2) : ℂ) • diracSpinorV m 0 s -
        (Complex.I * (Real.sin (α / 2) : ℂ)) • diracSpinorU m 0 (1 - s))

/-- Unapplied defining equation for `psiB0Expanded`. -/
theorem psiB0Expanded_def :
    psiB0Expanded = fun m α s x ↦
      planeWaveMinus ![m, 0, 0, 0] x •
        ((Real.cos (α / 2) : ℂ) • diracSpinorV m 0 s -
          (Complex.I * (Real.sin (α / 2) : ℂ)) • diracSpinorU m 0 (1 - s)) := by rfl

/-- Evaluation of `psiB0Expanded`. -/
@[simp]
theorem psiB0Expanded_apply (m α : ℝ) (s : Fin 2) (x : Fin 4 → ℝ) :
    psiB0Expanded m α s x =
      planeWaveMinus ![m, 0, 0, 0] x •
        ((Real.cos (α / 2) : ℂ) • diracSpinorV m 0 s -
          (Complex.I * (Real.sin (α / 2) : ℂ)) • diracSpinorU m 0 (1 - s)) := by rfl

private theorem psiA0Claimed_eq_psiA0Expanded {m : ℝ} (hm : 0 < m) (α : ℝ) (s : Fin 2) :
    psiA0Claimed m α s = psiA0Expanded m α s := by
  ext x i
  rw [psiA0Claimed_apply, psiA_eq_rest_diracU hm α s, restWavePlus_apply, Matrix.mulVec_smul,
    chiralRotation_neg, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, γ5_mulVec_diracSpinorU, psiA0Expanded_apply]

private theorem psiB0Claimed_eq_psiB0Expanded {m : ℝ} (hm : 0 < m) (α : ℝ) (s : Fin 2) :
    psiB0Claimed m α s = psiB0Expanded m α s := by
  ext x i
  rw [psiB0Claimed_apply, psiB_eq_rest_diracV hm α s, restWaveMinus_apply, Matrix.mulVec_smul,
    chiralRotation_neg, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, γ5_mulVec_diracSpinorV, psiB0Expanded_apply]

private theorem cos_half_eq_one_of_trig_eq {α : ℝ}
    (hc : Real.cos α = Real.cos (α / 2)) (hs : Real.sin α = Real.sin (α / 2)) :
    Real.cos (α / 2) = 1 := by
  have h1 : Real.cos (α - α / 2) =
      Real.cos α * Real.cos (α / 2) + Real.sin α * Real.sin (α / 2) := Real.cos_sub α (α / 2)
  have h2 : α - α / 2 = α / 2 := by ring
  rw [h2, hc, hs, ← sq, ← sq, Real.cos_sq_add_sin_sq] at h1
  exact h1

/-- Trigonometric mismatch `psiA0Mid ≠ psiA0Expanded` for `0 < m` and `cos (α / 2) ≠ 1`. -/
theorem psiA0_trig_mismatch {m α : ℝ} (hm : 0 < m) (hcos : Real.cos (α / 2) ≠ 1) (s : Fin 2) :
    psiA0Mid m α s ≠ psiA0Expanded m α s := by
  intro heq
  have h0 := congrFun heq 0
  have hpw : planeWavePlus ![m, 0, 0, 0] 0 = 1 := by simp [planeWavePlus_apply]
  rw [psiA0Mid_apply, psiA0Expanded_apply, hpw, one_smul, one_smul, chiralFactor_eq,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    γ5_mulVec_diracSpinorU] at h0
  have hpos := congrArg (posParityProj diracGamma *ᵥ ·) h0
  have hneg := congrArg (negParityProj diracGamma *ᵥ ·) h0
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, posParityProj_diracU hm s,
    posParityProj_diracV hm (1 - s), negParityProj_diracU hm s, negParityProj_diracV hm (1 - s),
    smul_zero, sub_zero, zero_sub, neg_inj] at hpos hneg
  have hcos_eq : Real.cos α = Real.cos (α / 2) := by
    have hsub : ((Real.cos α : ℂ) - (Real.cos (α / 2) : ℂ)) • diracSpinorU m 0 s = 0 := by
      rw [sub_smul, hpos, sub_self]
    exact Complex.ofReal_injective
      (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (diracSpinorU_ne_zero 0 s hm)))
  have hsin_eq : Real.sin α = Real.sin (α / 2) := by
    have hsub : (Complex.I * ((Real.sin α : ℂ) - (Real.sin (α / 2) : ℂ))) •
        diracSpinorV m 0 (1 - s) = 0 := by
      rw [mul_sub, sub_smul, hneg, sub_self]
    have hc := (smul_eq_zero.mp hsub).resolve_right (diracSpinorV_ne_zero 0 (1 - s) hm)
    exact Complex.ofReal_injective
      (sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left Complex.I_ne_zero))
  exact hcos (cos_half_eq_one_of_trig_eq hcos_eq hsin_eq)

/-- Exponent mismatch `psiA0Claimed ≠ psiA0Mid` for `0 < m` and `cos (α / 2) ≠ 1`. -/
theorem psiA0_exponent_mismatch {m α : ℝ} (hm : 0 < m) (hcos : Real.cos (α / 2) ≠ 1) (s : Fin 2) :
    psiA0Claimed m α s ≠ psiA0Mid m α s := by
  rw [psiA0Claimed_eq_psiA0Expanded hm α s]
  exact (psiA0_trig_mismatch hm hcos s).symm

/-- Trigonometric mismatch `psiB0Mid ≠ psiB0Expanded` for `0 < m` and `cos (α / 2) ≠ 1`. -/
theorem psiB0_trig_mismatch {m α : ℝ} (hm : 0 < m) (hcos : Real.cos (α / 2) ≠ 1) (s : Fin 2) :
    psiB0Mid m α s ≠ psiB0Expanded m α s := by
  intro heq
  have h0 := congrFun heq 0
  have hpw : planeWaveMinus ![m, 0, 0, 0] 0 = 1 := by simp [planeWaveMinus_apply]
  rw [psiB0Mid_apply, psiB0Expanded_apply, hpw, one_smul, one_smul, chiralFactor_eq,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    γ5_mulVec_diracSpinorV] at h0
  have hpos := congrArg (posParityProj diracGamma *ᵥ ·) h0
  have hneg := congrArg (negParityProj diracGamma *ᵥ ·) h0
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, posParityProj_diracV hm s,
    posParityProj_diracU hm (1 - s), negParityProj_diracV hm s, negParityProj_diracU hm (1 - s),
    smul_zero, sub_zero, zero_sub, neg_inj] at hpos hneg
  have hcos_eq : Real.cos α = Real.cos (α / 2) := by
    have hsub : ((Real.cos α : ℂ) - (Real.cos (α / 2) : ℂ)) • diracSpinorV m 0 s = 0 := by
      rw [sub_smul, hneg, sub_self]
    exact Complex.ofReal_injective
      (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (diracSpinorV_ne_zero 0 s hm)))
  have hsin_eq : Real.sin α = Real.sin (α / 2) := by
    have hsub : (Complex.I * ((Real.sin α : ℂ) - (Real.sin (α / 2) : ℂ))) •
        diracSpinorU m 0 (1 - s) = 0 := by
      rw [mul_sub, sub_smul, hpos, sub_self]
    have hc := (smul_eq_zero.mp hsub).resolve_right (diracSpinorU_ne_zero 0 (1 - s) hm)
    exact Complex.ofReal_injective
      (sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left Complex.I_ne_zero))
  exact hcos (cos_half_eq_one_of_trig_eq hcos_eq hsin_eq)

/-- Exponent mismatch `psiB0Claimed ≠ psiB0Mid` for `0 < m` and `cos (α / 2) ≠ 1`. -/
theorem psiB0_exponent_mismatch {m α : ℝ} (hm : 0 < m) (hcos : Real.cos (α / 2) ≠ 1) (s : Fin 2) :
    psiB0Claimed m α s ≠ psiB0Mid m α s := by
  rw [psiB0Claimed_eq_psiB0Expanded hm α s]
  exact (psiB0_trig_mismatch hm hcos s).symm

private theorem rest_diracU_mix_not_solvesDirac {m : ℝ} (hm : 0 < m) (a : ℂ) {b : ℝ}
    (hb : b ≠ 0) (s : Fin 2) :
    ¬ SolvesDirac diracGamma m (restWavePlus m
      (a • diracSpinorU m 0 s - (Complex.I * (b : ℂ)) • diracSpinorV m 0 (1 - s))) := by
  intro hde
  rw [restWavePlus_def, solvesDirac_planeWavePlus_iff, slash_rest, Matrix.smul_mulVec] at hde
  have hγ := smul_right_injective (Fin 4 → ℂ) (Complex.ofReal_ne_zero.mpr hm.ne') hde
  have hneg := congrArg (negParityProj diracGamma *ᵥ ·) hγ
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, diracGamma_zero_mulVec_diracSpinorU hm s,
    diracGamma_zero_mulVec_diracSpinorV hm (1 - s), smul_neg, sub_neg_eq_add, Matrix.mulVec_add,
    negParityProj_diracU hm s, negParityProj_diracV hm (1 - s), smul_zero, zero_add,
    zero_sub] at hneg
  have h2 : (2 * Complex.I * (b : ℂ)) • diracSpinorV m 0 (1 - s) = 0 := by
    have hsub := sub_eq_zero.mpr hneg
    have heq' :
        (Complex.I * (b : ℂ)) • diracSpinorV m 0 (1 - s) -
          -((Complex.I * (b : ℂ)) • diracSpinorV m 0 (1 - s)) =
        (2 * Complex.I * (b : ℂ)) • diracSpinorV m 0 (1 - s) := by module
    rwa [heq'] at hsub
  have hc := (smul_eq_zero.mp h2).resolve_right (diracSpinorV_ne_zero 0 (1 - s) hm)
  have hc' : (2 * Complex.I) * (b : ℂ) = 0 := by simpa [mul_assoc] using hc
  exact hb (Complex.ofReal_eq_zero.mp
    ((mul_eq_zero.mp hc').resolve_left (by simp [Complex.I_ne_zero])))

private theorem rest_diracV_mix_not_solvesDirac {m : ℝ} (hm : 0 < m) (a : ℂ) {b : ℝ}
    (hb : b ≠ 0) (s : Fin 2) :
    ¬ SolvesDirac diracGamma m
      (restWaveMinus m
        (a • diracSpinorV m 0 s - (Complex.I * (b : ℂ)) • diracSpinorU m 0 (1 - s))) := by
  intro hde
  rw [restWaveMinus_def, solvesDirac_planeWaveMinus_iff, slash_rest, Matrix.smul_mulVec] at hde
  have hγ :
      diracGamma.γ 0 *ᵥ
        (a • diracSpinorV m 0 s - (Complex.I * (b : ℂ)) • diracSpinorU m 0 (1 - s)) =
      -(a • diracSpinorV m 0 s - (Complex.I * (b : ℂ)) • diracSpinorU m 0 (1 - s)) := by
    apply smul_right_injective (Fin 4 → ℂ) (Complex.ofReal_ne_zero.mpr hm.ne')
    simpa only [neg_smul, ← smul_neg] using hde
  have hpos := congrArg (posParityProj diracGamma *ᵥ ·) hγ
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, diracGamma_zero_mulVec_diracSpinorV hm s,
    diracGamma_zero_mulVec_diracSpinorU hm (1 - s), smul_neg, Matrix.mulVec_neg,
    posParityProj_diracV hm s, posParityProj_diracU hm (1 - s), smul_zero, neg_zero,
    zero_sub, neg_neg] at hpos
  have h2 : (2 * Complex.I * (b : ℂ)) • diracSpinorU m 0 (1 - s) = 0 := by
    have hsub := sub_eq_zero.mpr hpos.symm
    have heq' :
        (Complex.I * (b : ℂ)) • diracSpinorU m 0 (1 - s) -
          -((Complex.I * (b : ℂ)) • diracSpinorU m 0 (1 - s)) =
        (2 * Complex.I * (b : ℂ)) • diracSpinorU m 0 (1 - s) := by module
    rwa [heq'] at hsub
  have hc := (smul_eq_zero.mp h2).resolve_right (diracSpinorU_ne_zero 0 (1 - s) hm)
  have hc' : (2 * Complex.I) * (b : ℂ) = 0 := by simpa [mul_assoc] using hc
  exact hb (Complex.ofReal_eq_zero.mp
    ((mul_eq_zero.mp hc').resolve_left (by simp [Complex.I_ne_zero])))

/-- `psiA0Expanded` does not solve the free Dirac equation whenever `sin (α / 2) ≠ 0`. -/
theorem psiA0Expanded_not_de_solution {m α : ℝ} (hm : 0 < m) (hsin : Real.sin (α / 2) ≠ 0)
    (s : Fin 2) : ¬ SolvesDirac diracGamma m (psiA0Expanded m α s) := by
  simpa [psiA0Expanded_def, restWavePlus_def] using
    rest_diracU_mix_not_solvesDirac hm (Real.cos (α / 2) : ℂ) hsin s

/-- `psiA0Claimed` does not solve the free Dirac equation whenever `sin (α / 2) ≠ 0`. -/
theorem psiA0Claimed_not_de_solution {m α : ℝ} (hm : 0 < m) (hsin : Real.sin (α / 2) ≠ 0)
    (s : Fin 2) : ¬ SolvesDirac diracGamma m (psiA0Claimed m α s) := by
  rw [psiA0Claimed_eq_psiA0Expanded hm α s]
  exact psiA0Expanded_not_de_solution hm hsin s

/-- `psiA0Mid` does not solve the free Dirac equation whenever `sin α ≠ 0`. -/
theorem psiA0Mid_not_de_solution {m α : ℝ} (hm : 0 < m) (hsin : Real.sin α ≠ 0) (s : Fin 2) :
    ¬ SolvesDirac diracGamma m (psiA0Mid m α s) := by
  have heq : psiA0Mid m α s =
      restWavePlus m ((Real.cos α : ℂ) • diracSpinorU m 0 s -
        (Complex.I * (Real.sin α : ℂ)) • diracSpinorV m 0 (1 - s)) := by
    ext x i
    rw [psiA0Mid_apply, restWavePlus_apply, chiralFactor_eq, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, γ5_mulVec_diracSpinorU]
  rw [heq]
  exact rest_diracU_mix_not_solvesDirac hm (Real.cos α : ℂ) hsin s

/-- `psiB0Expanded` does not solve the free Dirac equation whenever `sin (α / 2) ≠ 0`. -/
theorem psiB0Expanded_not_de_solution {m α : ℝ} (hm : 0 < m) (hsin : Real.sin (α / 2) ≠ 0)
    (s : Fin 2) : ¬ SolvesDirac diracGamma m (psiB0Expanded m α s) := by
  simpa [psiB0Expanded_def, restWaveMinus_def] using
    rest_diracV_mix_not_solvesDirac hm (Real.cos (α / 2) : ℂ) hsin s

/-- `psiB0Claimed` does not solve the free Dirac equation whenever `sin (α / 2) ≠ 0`. -/
theorem psiB0Claimed_not_de_solution {m α : ℝ} (hm : 0 < m) (hsin : Real.sin (α / 2) ≠ 0)
    (s : Fin 2) : ¬ SolvesDirac diracGamma m (psiB0Claimed m α s) := by
  rw [psiB0Claimed_eq_psiB0Expanded hm α s]
  exact psiB0Expanded_not_de_solution hm hsin s

/-- `psiB0Mid` does not solve the free Dirac equation whenever `sin α ≠ 0`. -/
theorem psiB0Mid_not_de_solution {m α : ℝ} (hm : 0 < m) (hsin : Real.sin α ≠ 0) (s : Fin 2) :
    ¬ SolvesDirac diracGamma m (psiB0Mid m α s) := by
  have heq : psiB0Mid m α s =
      restWaveMinus m ((Real.cos α : ℂ) • diracSpinorV m 0 s -
        (Complex.I * (Real.sin α : ℂ)) • diracSpinorU m 0 (1 - s)) := by
    ext x i
    rw [psiB0Mid_apply, restWaveMinus_apply, chiralFactor_eq, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, γ5_mulVec_diracSpinorV]
  rw [heq]
  exact rest_diracV_mix_not_solvesDirac hm (Real.cos α : ℂ) hsin s

/-- Explicit nonzero-angle unitary equivalence counterexample to `main.tex:165-167` (and
`main.tex:35-37`): for any `0 < m` and `lam : ℂ`, `α = π ≠ 0` admits the nontrivial unitary
bijection `U(-π) = -i γ⁵ ≠ 1` on the nonempty set `restPosCDEParitySet diracGamma m π lam`. -/
theorem cde_parity_unitary_counterexample_pi {m : ℝ} (hm : 0 < m) (lam : ℂ) :
    ∃ (α : ℝ) (U : Matrix.unitaryGroup (Fin 4) ℂ),
      α ≠ 0 ∧ (U : Matrix (Fin 4) (Fin 4) ℂ) ≠ 1 ∧
      (restPosCDEParitySet diracGamma m α lam).Nonempty ∧
      Set.BijOn (fun w ↦ (U : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ w)
        (restPosCDEParitySet diracGamma m α lam) (restPosDiracSet diracGamma m) := by
  refine ⟨Real.pi, chiralRotation_unitary diracGamma (-Real.pi), Real.pi_ne_zero, ?_, ?_,
    unitary_equivalence_at_pi diracGamma hm lam⟩
  · rw [coe_chiralRotation_unitary]
    exact chiralRotation_neg_pi_ne_one diracGamma
  · refine ⟨chiralSpinorU m 0 Real.pi 0, ?_⟩
    rw [mem_restPosCDEParitySet_iff]
    have hwave : restWavePlus m (chiralSpinorU m 0 Real.pi 0) = psiPlusAlpha m 0 Real.pi 0 := by
      ext x i
      simp [restWavePlus_apply, psiPlusAlpha_apply, onShellMomentum_zero_of_pos hm]
    refine ⟨by rw [hwave]; exact solvesCDE_psiPlusAlpha 0 Real.pi 0 hm, -lam, ?_⟩
    exact rest_positiveEnergy_cde_at_odd_pi_is_parityEigen hm.ne' 0 lam
      (by simpa [hwave] using solvesCDE_psiPlusAlpha 0 Real.pi 0 hm)

/-- Refutation of the main italic claim (`main.tex:165-167`, `main.tex:35-37`): the no-unitary
claim fails even if `α = 0` were allowed to have exceptions, because `α = π ≠ 0` already admits a
non-identity unitary bijection on a nonempty set of positive-energy parity-eigenstate CDE
solutions. -/
theorem refute_no_unitary_at_nonzero_alpha {m : ℝ} (hm : 0 < m) (lam : ℂ) :
    ¬ (∀ (α : ℝ) (U : Matrix.unitaryGroup (Fin 4) ℂ),
      (restPosCDEParitySet diracGamma m α lam).Nonempty →
      Set.BijOn (fun w ↦ (U : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ w)
        (restPosCDEParitySet diracGamma m α lam) (restPosDiracSet diracGamma m) →
      α = 0) := by
  intro hclaim
  rcases cde_parity_unitary_counterexample_pi hm lam with ⟨α, U, hα0, _, hne, hbij⟩
  exact hα0 (hclaim α U hne hbij)

/-- Refutation of `main.tex:165-167` Footnote 2 (and `main.tex:35-37`): under all standing
hypotheses (`0 < m`, `IsParityPhase lam`), even at `α = 0` the identity matrix is not the only
unitary bijection from `restPosCDEParitySet` onto `restPosDiracSet`, since `P̂ = λ γ⁰ ≠ 1` is
unitary and maps the nonempty parity-eigenstate set bijectively onto `restPosDiracSet`. -/
theorem refute_no_unitary_except_identity_at_zero :
    ∀ (m : ℝ) (lam : ℂ), 0 < m → IsParityPhase lam →
      ¬ (∀ (α : ℝ) (U : Matrix.unitaryGroup (Fin 4) ℂ),
        (restPosCDEParitySet diracGamma m α lam).Nonempty →
        Set.BijOn (fun w ↦ (U : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ w)
          (restPosCDEParitySet diracGamma m α lam) (restPosDiracSet diracGamma m) →
        α = 0 ∧ (U : Matrix (Fin 4) (Fin 4) ℂ) = 1) := by
  intro m lam hm hlam hclaim
  have hne : diracSpinorU m 0 0 ∈ restPosCDEParitySet diracGamma m 0 lam := by
    rw [mem_restPosCDEParitySet_iff, solvesCDE_zero_iff]
    have hwave : restWavePlus m (diracSpinorU m 0 0) = psiPlus0 m 0 0 := by
      ext x i
      simp [restWavePlus_apply, psiPlus0_apply, onShellMomentum_zero_of_pos hm]
    exact ⟨by rw [hwave]; exact solvesDirac_psiPlus0 0 0 hm,
      ⟨lam, paritySpinorOp_rest_diracU hm lam 0⟩⟩
  have hbij := unitary_equivalence_at_zero_by_parity hlam diracGamma hm
  have hid := (hclaim 0 (paritySpinorOp_unitary hlam diracGamma) ⟨_, hne⟩ hbij).2
  rw [coe_paritySpinorOp_unitary] at hid
  exact paritySpinorOp_diracGamma_ne_one lam hid

/-- Concrete non-vacuity witness showing all standing hypotheses (`0 < m`, `sin α ≠ 0`,
`cos α ≠ 1`, `IsParityPhase lam`), nonzero Dirac and chiral spinors, solutions of the DE and
CDE, a rest-frame parity eigenspinor at `α = 0`, and a non-eigenspinor at `α = π / 2` are
simultaneously satisfied. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (d : DiracMatrices) (m α : ℝ) (lam : ℂ) (s : Fin 2),
      0 < m ∧ Real.sin α ≠ 0 ∧ Real.cos α ≠ 1 ∧ Real.sin (α / 2) ≠ 0 ∧ Real.cos (α / 2) ≠ 1 ∧
      IsParityPhase lam ∧ diracSpinorU m 0 s ≠ 0 ∧ diracSpinorV m 0 s ≠ 0 ∧
      SolvesDirac d m (psiPlus0 m 0 s) ∧ SolvesDirac d m (psiMinus0 m 0 s) ∧
      SolvesCDE d m α (psiPlusAlpha m 0 α s) ∧ SolvesCDE d m α (psiMinusAlpha m 0 α s) ∧
      IsParityEigenspinor lam d (diracSpinorU m 0 s) ∧
      IsParityEigenspinor lam d (diracSpinorV m 0 s) ∧
      ¬ IsParityEigenspinor lam d (chiralSpinorU m 0 α s) ∧
      ¬ IsParityEigenspinor lam d (chiralSpinorV m 0 α s) := by
  refine ⟨diracGamma, 1, Real.pi / 2, 1, 0, one_pos, ?_, ?_, ?_, ?_, isParityPhase_one,
    diracSpinorU_ne_zero 0 0 one_pos, diracSpinorV_ne_zero 0 0 one_pos,
    solvesDirac_psiPlus0 0 0 one_pos, solvesDirac_psiMinus0 0 0 one_pos,
    solvesCDE_psiPlusAlpha 0 (Real.pi / 2) 0 one_pos,
    solvesCDE_psiMinusAlpha 0 (Real.pi / 2) 0 one_pos, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · have hsin : Real.sin (Real.pi / 2) ≠ 0 := by simp
    have h2 :
        Real.sin (Real.pi / 2) =
          2 * Real.sin ((Real.pi / 2) / 2) * Real.cos ((Real.pi / 2) / 2) := by
      simpa [two_mul] using Real.sin_two_mul ((Real.pi / 2) / 2)
    intro h0
    apply hsin
    rw [h2, h0, mul_zero, zero_mul]
  · exact cos_half_ne_one_of_sin_ne_zero (by simp)
  · exact (isParityEigenspinor_iff _ _ _).mpr
      ⟨diracSpinorU_ne_zero 0 0 one_pos, 1, paritySpinorOp_rest_diracU one_pos 1 0⟩
  · exact (isParityEigenspinor_iff _ _ _).mpr
      ⟨diracSpinorV_ne_zero 0 0 one_pos, -1, paritySpinorOp_rest_diracV one_pos 1 0⟩
  · exact chiralSpinorU_rest_not_parityEigen one_pos (by simp) isParityPhase_one 0
  · exact chiralSpinorV_rest_not_parityEigen one_pos (by simp) isParityPhase_one 0

end Papers.arxiv_2211_16411
