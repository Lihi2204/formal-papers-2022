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

public import Papers.arxiv_2211_16411.ParityProperties
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Triviality of Unrotated Parity-Eigenstate Solutions of the CDE

This module defines the rest-frame solution sets `restPosDiracSet` and `restPosCDEParitySet` and
proves that whenever `m ≠ 0`, `sin α ≠ 0`, and `lam ≠ 0`, the unrotated intrinsic parity
operator `P̂ = λ γ⁰` admits no nontrivial positive-energy CDE eigenstates—both for rest-frame
plane waves (`rest_positiveEnergy_parityEigen_cde_eq_zero`) and for arbitrary stationary
separable spacetime fields (`field_positiveEnergy_parityEigen_cde_eq_zero`), all under standard
Lean axioms.

## Main declarations

* `restWavePlus`, `restWaveMinus`, `restPosDiracSet`, `restPosCDEParitySet`
* `rest_positiveEnergy_parityEigen_cde_eq_zero`
* `field_positiveEnergy_parityEigen_cde_eq_zero`

## Source correspondence

* Section 3 (`main.tex:126-147`, `arXiv:2211.16411v1`): rest-frame solution sets `restPosDiracSet`
  and `restPosCDEParitySet`, and triviality of unrotated fixed-parity positive-energy CDE
  solutions when `sin α ≠ 0` (`rest_positiveEnergy_parityEigen_cde_eq_zero`,
  `field_positiveEnergy_parityEigen_cde_eq_zero`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_16411

open Matrix

/-! ## Rest-frame solution sets and triviality for `sin α ≠ 0` -/

/-- Rest-frame positive-energy plane wave `w e^{-i m t}`. -/
noncomputable def restWavePlus (m : ℝ) (w : Fin 4 → ℂ) : SpinorField :=
  fun x ↦ planeWavePlus ![m, 0, 0, 0] x • w

/-- Unapplied defining equation for `restWavePlus`. -/
theorem restWavePlus_def :
    restWavePlus = fun m w x ↦ planeWavePlus ![m, 0, 0, 0] x • w := by rfl

/-- Evaluation of `restWavePlus`. -/
@[simp]
theorem restWavePlus_apply (m : ℝ) (w : Fin 4 → ℂ) (x : Fin 4 → ℝ) :
    restWavePlus m w x = planeWavePlus ![m, 0, 0, 0] x • w := by rfl

/-- Rest-frame negative-energy plane wave `w e^{+i m t}`. -/
noncomputable def restWaveMinus (m : ℝ) (w : Fin 4 → ℂ) : SpinorField :=
  fun x ↦ planeWaveMinus ![m, 0, 0, 0] x • w

/-- Unapplied defining equation for `restWaveMinus`. -/
theorem restWaveMinus_def :
    restWaveMinus = fun m w x ↦ planeWaveMinus ![m, 0, 0, 0] x • w := by rfl

/-- Evaluation of `restWaveMinus`. -/
@[simp]
theorem restWaveMinus_apply (m : ℝ) (w : Fin 4 → ℂ) (x : Fin 4 → ℝ) :
    restWaveMinus m w x = planeWaveMinus ![m, 0, 0, 0] x • w := by rfl

/-- Set of constant 4-spinors whose rest-frame `+E` wave solves the free Dirac equation. -/
def restPosDiracSet (d : DiracMatrices) (m : ℝ) : Set (Fin 4 → ℂ) :=
  { w | SolvesDirac d m (restWavePlus m w) }

/-- Unapplied defining equation for `restPosDiracSet`. -/
theorem restPosDiracSet_def :
    restPosDiracSet = fun d m ↦ { w | SolvesDirac d m (restWavePlus m w) } := by rfl

/-- Membership characterization of `restPosDiracSet`. -/
theorem mem_restPosDiracSet_iff (d : DiracMatrices) (m : ℝ) (w : Fin 4 → ℂ) :
    w ∈ restPosDiracSet d m ↔ SolvesDirac d m (restWavePlus m w) := Iff.rfl

/-- Set of constant 4-spinors whose rest-frame `+E` wave solves the CDE and satisfies the
intrinsic parity eigenvalue condition. -/
def restPosCDEParitySet (d : DiracMatrices) (m α : ℝ) (lam : ℂ) : Set (Fin 4 → ℂ) :=
  { w | SolvesCDE d m α (restWavePlus m w) ∧ ∃ μ : ℂ, paritySpinorOp lam d *ᵥ w = μ • w }

/-- Unapplied defining equation for `restPosCDEParitySet`. -/
theorem restPosCDEParitySet_def :
    restPosCDEParitySet = fun d m α lam ↦
      { w | SolvesCDE d m α (restWavePlus m w) ∧ ∃ μ : ℂ, paritySpinorOp lam d *ᵥ w = μ • w } :=
  by rfl

/-- Membership characterization of `restPosCDEParitySet`. -/
theorem mem_restPosCDEParitySet_iff (d : DiracMatrices) (m α : ℝ) (lam : ℂ) (w : Fin 4 → ℂ) :
    w ∈ restPosCDEParitySet d m α lam ↔
      SolvesCDE d m α (restWavePlus m w) ∧ ∃ μ : ℂ, paritySpinorOp lam d *ᵥ w = μ • w :=
  Iff.rfl

/-- If `sin α ≠ 0`, `m ≠ 0`, and `lam ≠ 0`, the only spinor in `restPosCDEParitySet d m α lam`
is `0` (for any Dirac representation `d`). -/
theorem rest_positiveEnergy_parityEigen_cde_eq_zero {d : DiracMatrices} {m α : ℝ} {lam : ℂ}
    (hm : m ≠ 0) (hsin : Real.sin α ≠ 0) (hlam : lam ≠ 0) {w : Fin 4 → ℂ}
    (hw : w ∈ restPosCDEParitySet d m α lam) : w = 0 := by
  by_contra hw0
  rw [mem_restPosCDEParitySet_iff] at hw
  rcases hw with ⟨hcde, heig⟩
  rw [restWavePlus_def, solvesCDE_planeWavePlus_iff, slash_rest, Matrix.smul_mulVec] at hcde
  have hcde' : d.γ 0 *ᵥ w = chiralFactor d α *ᵥ w :=
    smul_right_injective (Fin 4 → ℂ) (Complex.ofReal_ne_zero.mpr hm) hcde
  have hγ : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ d.γ 0 *ᵥ w = ε • w := by
    rcases gamma_zero_eigen_of_parityEigen hlam hw0 heig with h1 | h2
    · exact ⟨1, Or.inl rfl, by simpa using h1⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h2⟩
  rcases hγ with ⟨ε, hε, hγw⟩
  have hlin : ((Real.cos α : ℂ) - ε) • w = (Complex.I * (Real.sin α : ℂ)) • (γ5 d *ᵥ w) := by
    have hcf : chiralFactor d α *ᵥ w =
        (Real.cos α : ℂ) • w - (Complex.I * (Real.sin α : ℂ)) • (γ5 d *ᵥ w) := by
      rw [chiralFactor_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec]
    rw [← hcde', hγw] at hcf
    rw [sub_smul]
    exact sub_eq_of_eq_add' (by rw [hcf]; abel)
  have hlhs : d.γ 0 *ᵥ (((Real.cos α : ℂ) - ε) • w) = (ε * ((Real.cos α : ℂ) - ε)) • w := by
    rw [Matrix.mulVec_smul, hγw, smul_smul, mul_comm ε]
  have hrhs : d.γ 0 *ᵥ ((Complex.I * (Real.sin α : ℂ)) • (γ5 d *ᵥ w)) =
      (-ε * ((Real.cos α : ℂ) - ε)) • w := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, γ_mul_γ5 d 0, Matrix.neg_mulVec,
      ← Matrix.mulVec_mulVec, hγw, Matrix.mulVec_smul, smul_neg,
      smul_comm (Complex.I * (Real.sin α : ℂ)) ε, ← hlin, smul_smul, ← neg_smul, neg_mul]
  have heq : (2 * ε * ((Real.cos α : ℂ) - ε)) • w = 0 := by
    have h1 : (ε * ((Real.cos α : ℂ) - ε)) • w - (-ε * ((Real.cos α : ℂ) - ε)) • w = 0 :=
      sub_eq_zero.mpr (by rw [← hlhs, ← hrhs, hlin])
    rw [← sub_smul] at h1
    have hcoef : ε * ((Real.cos α : ℂ) - ε) - -ε * ((Real.cos α : ℂ) - ε) =
        2 * ε * ((Real.cos α : ℂ) - ε) := by ring
    rwa [hcoef] at h1
  rcases smul_eq_zero.mp heq with hzero | hwz
  · have hε0 : (2 : ℂ) * ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    have hcos : (Real.cos α : ℂ) = ε := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hε0)
    have hsq : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
    rcases hε with rfl | rfl
    · rw [Complex.ofReal_eq_one.mp hcos] at hsq
      exact hsin (sq_eq_zero_iff.mp (by linarith))
    · have hc : Real.cos α = -1 := by exact_mod_cast hcos
      rw [hc] at hsq
      exact hsin (sq_eq_zero_iff.mp (by linarith))
  · exact hw0 hwz

private noncomputable def spatialProjCLM : (Fin 4 → ℝ) →L[ℝ] (Fin 3 → ℝ) where
  toFun x := fun i ↦ x i.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun i ↦ continuous_apply i.succ

private noncomputable def phaseTimeCLM (E : ℝ) : (Fin 4 → ℝ) →L[ℝ] ℂ where
  toFun x := -Complex.I * ((E * x 0 : ℝ) : ℂ)
  map_add' x y := by simp only [Pi.add_apply, mul_add, Complex.ofReal_add, mul_add]
  map_smul' c x := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]
    ring
  cont :=
    continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_apply 0)))

private noncomputable def mulVecRCLM (A : Matrix (Fin 4) (Fin 4) ℂ) :
    (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) where
  toFun v := A *ᵥ v
  map_add' := Matrix.mulVec_add A
  map_smul' r x := by
    ext i
    simp only [RingHom.id_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.real_smul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  cont := by
    refine continuous_pi fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)

private noncomputable def smulRCLM (c : ℂ) : (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) where
  toFun v := c • v
  map_add' := smul_add c
  map_smul' r v := by simp only [RingHom.id_apply]; exact smul_comm c r v
  cont := continuous_const_smul c

private theorem fderiv_exp_spatial_at_zero (E : ℝ) {φ : (Fin 3 → ℝ) → (Fin 4 → ℂ)}
    (hφ : Differentiable ℝ φ) (z : Fin 3 → ℝ) :
    fderiv ℝ (fun x ↦ Complex.exp (-Complex.I * ((E * x 0 : ℝ) : ℂ)) • φ (fun i ↦ x i.succ))
      (Fin.cons 0 z) =
      (1 : ℂ) • (fderiv ℝ φ z).comp spatialProjCLM + (phaseTimeCLM E).smulRight (φ z) := by
  have hexp :
      HasFDerivAt (fun x : Fin 4 → ℝ ↦ Complex.exp (phaseTimeCLM E x))
        ((1 : ℂ) • phaseTimeCLM E) (Fin.cons 0 z) := by
    have h0 : phaseTimeCLM E (Fin.cons 0 z) = 0 := by simp [phaseTimeCLM]
    simpa [h0] using (phaseTimeCLM E).hasFDerivAt (x := Fin.cons 0 z) |>.cexp
  have hcomp :
      HasFDerivAt (fun x : Fin 4 → ℝ ↦ φ (spatialProjCLM x))
        ((fderiv ℝ φ z).comp spatialProjCLM) (Fin.cons 0 z) := by
    have hsp : spatialProjCLM (Fin.cons 0 z) = z := by ext i; simp [spatialProjCLM]
    have h1 := (hφ z).hasFDerivAt
    rw [← hsp] at h1
    exact h1.comp (Fin.cons 0 z) spatialProjCLM.hasFDerivAt
  have hsmul := hexp.smul hcomp
  have h0 : Complex.exp (phaseTimeCLM E (Fin.cons 0 z)) = 1 := by simp [phaseTimeCLM]
  have hz : spatialProjCLM (Fin.cons 0 z) = z := by ext i; simp [spatialProjCLM]
  have hf :
      HasFDerivAt
        (fun x ↦ Complex.exp (-Complex.I * ((E * x 0 : ℝ) : ℂ)) • φ (fun i ↦ x i.succ))
        ((1 : ℂ) • (fderiv ℝ φ z).comp spatialProjCLM + (phaseTimeCLM E).smulRight (φ z))
        (Fin.cons 0 z) := by
    simpa [h0, hz, phaseTimeCLM, spatialProjCLM] using hsmul
  exact hf.fderiv

private theorem spatial_cde_equation {d : DiracMatrices} {m α E : ℝ}
    {φ : (Fin 3 → ℝ) → (Fin 4 → ℂ)} (hφ : Differentiable ℝ φ)
    (hcde : ∀ x, chiralDiracOp d m α
      (fun x ↦ Complex.exp (-Complex.I * ((E * x 0 : ℝ) : ℂ)) • φ (fun i ↦ x i.succ)) x = 0)
    (z : Fin 3 → ℝ) :
    (E : ℂ) • (d.γ 0 *ᵥ φ z) +
      Complex.I • (∑ j : Fin 3, d.γ j.succ *ᵥ fderiv ℝ φ z (Pi.single j 1)) =
      (m : ℂ) • (chiralFactor d α *ᵥ φ z) := by
  have hx := hcde (Fin.cons 0 z)
  have hf := fderiv_exp_spatial_at_zero E hφ z
  have hp0 :
      partialDeriv 0
        (fun x ↦ Complex.exp (-Complex.I * ((E * x 0 : ℝ) : ℂ)) • φ (fun i ↦ x i.succ))
        (Fin.cons 0 z) = (-Complex.I * (E : ℂ)) • φ z := by
    rw [partialDeriv_apply, hf]
    have hs0 : spatialProjCLM (Pi.single 0 (1 : ℝ)) = 0 := by ext i; simp [spatialProjCLM]
    have hpt0 : phaseTimeCLM E (Pi.single 0 (1 : ℝ)) = -Complex.I * (E : ℂ) := by
      simp [phaseTimeCLM]
    simp [hs0, hpt0]
  have hps : ∀ j : Fin 3,
      partialDeriv j.succ
        (fun x ↦ Complex.exp (-Complex.I * ((E * x 0 : ℝ) : ℂ)) • φ (fun i ↦ x i.succ))
        (Fin.cons 0 z) = fderiv ℝ φ z (Pi.single j 1) := by
    intro j
    rw [partialDeriv_apply, hf]
    have hsj : spatialProjCLM (Pi.single j.succ (1 : ℝ)) = Pi.single j 1 := by
      ext i; simp [spatialProjCLM, Pi.single_apply, Fin.succ_inj]
    have hptj : phaseTimeCLM E (Pi.single j.succ (1 : ℝ)) = 0 := by simp [phaseTimeCLM]
    simp [hsj, hptj]
  rw [chiralDiracOp_apply, Fin.sum_univ_succ, hp0] at hx
  have hsp :
      (∑ j : Fin 3, d.γ j.succ *ᵥ partialDeriv j.succ
        (fun x ↦ Complex.exp (-Complex.I * ((E * x 0 : ℝ) : ℂ)) • φ (fun i ↦ x i.succ))
        (Fin.cons 0 z)) =
      ∑ j : Fin 3, d.γ j.succ *ᵥ fderiv ℝ φ z (Pi.single j 1) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hps j]
  have h0 : Complex.exp (-Complex.I * ((E * (Fin.cons 0 z : Fin 4 → ℝ) 0 : ℝ) : ℂ)) = 1 := by
    simp
  have hz : (fun i : Fin 3 ↦ (Fin.cons 0 z : Fin 4 → ℝ) i.succ) = z := by ext i; simp
  rw [hsp, h0, hz, one_smul, Matrix.mulVec_smul, smul_add, smul_smul,
    show Complex.I * (-Complex.I * (E : ℂ)) = (E : ℂ) by
      calc
        Complex.I * (-Complex.I * (E : ℂ)) = -(Complex.I * Complex.I) * (E : ℂ) := by ring
        _ = (E : ℂ) := by rw [Complex.I_mul_I]; ring] at hx
  exact sub_eq_zero.mp hx

/-- Spacetime separation-of-variables characterization: if a stationary state
`ψ(t, y) = e^{-i E t} φ(y)` with differentiable `φ` solves the CDE (with `m ≠ 0`, `sin α ≠ 0`)
and is an eigenstate of `parityFieldOp lam d` (`lam ≠ 0`), then `φ = 0` identically. -/
theorem field_positiveEnergy_parityEigen_cde_eq_zero {d : DiracMatrices} {m α E : ℝ} {lam : ℂ}
    (hm : m ≠ 0) (hsin : Real.sin α ≠ 0) (hlam : lam ≠ 0)
    {φ : (Fin 3 → ℝ) → (Fin 4 → ℂ)} (hφ : Differentiable ℝ φ)
    (hcde : SolvesCDE d m α
      (fun x ↦ Complex.exp (-Complex.I * ((E * x 0 : ℝ) : ℂ)) • φ (fun i ↦ x i.succ)))
    (hpar : ∃ μ : ℂ, ∀ x,
      parityFieldOp lam d
        (fun x ↦ Complex.exp (-Complex.I * ((E * x 0 : ℝ) : ℂ)) • φ (fun i ↦ x i.succ)) x =
        μ • (Complex.exp (-Complex.I * ((E * x 0 : ℝ) : ℂ)) • φ (fun i ↦ x i.succ))) :
    ∀ y, φ y = 0 := by
  intro y
  by_contra hy0
  rw [solvesCDE_iff] at hcde
  rcases hcde with ⟨_, hcde_pt⟩
  rcases hpar with ⟨μ, hpar_pt⟩
  have hrel : ∀ z : Fin 3 → ℝ, paritySpinorOp lam d *ᵥ φ (-z) = μ • φ z := by
    intro z
    have hpx := hpar_pt (Fin.cons 0 z)
    have hsr0 : spatialReflect (Fin.cons 0 z) 0 = 0 := by simp
    have hsri : (fun i : Fin 3 ↦ spatialReflect (Fin.cons 0 z) i.succ) = -z := by ext i; simp
    have hzi : (fun i : Fin 3 ↦ (Fin.cons 0 z : Fin 4 → ℝ) i.succ) = z := by ext i; simp
    simp only [parityFieldOp_apply, hsr0, hsri, hzi, Fin.cons_zero, mul_zero,
      Complex.ofReal_zero, Complex.exp_zero, one_smul] at hpx
    rw [paritySpinorOp_apply, Matrix.smul_mulVec]
    exact hpx
  have hsq : lam ^ 2 = μ ^ 2 := by
    have h1 := hrel (-y)
    rw [neg_neg] at h1
    have h2 : paritySpinorOp lam d *ᵥ (paritySpinorOp lam d *ᵥ φ y) =
        paritySpinorOp lam d *ᵥ (μ • φ (-y)) := congrArg (paritySpinorOp lam d *ᵥ ·) h1
    rw [Matrix.mulVec_smul, hrel y] at h2
    rw [Matrix.mulVec_mulVec, paritySpinorOp_apply, Matrix.smul_mul, Matrix.mul_smul, d.γ_sq_zero,
      smul_smul, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, ← sq, ← sq] at h2
    have hsub : (lam ^ 2 - μ ^ 2) • φ y = 0 := by rw [sub_smul, h2, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hy0)
  have hmu : μ = lam ∨ μ = -lam := by
    have hfac : (μ - lam) * (μ + lam) = 0 := by linear_combination -hsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have hε : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ z : Fin 3 → ℝ, d.γ 0 *ᵥ φ (-z) = ε • φ z := by
    rcases hmu with rfl | rfl
    · refine ⟨1, Or.inl rfl, fun z ↦ ?_⟩
      have hz := hrel z
      rw [paritySpinorOp_apply, Matrix.smul_mulVec] at hz
      simpa using smul_right_injective (Fin 4 → ℂ) hlam hz
    · refine ⟨-1, Or.inr rfl, fun z ↦ ?_⟩
      have hz := hrel z
      rw [paritySpinorOp_apply, Matrix.smul_mulVec,
        show (-lam) • φ z = lam • (-φ z) by rw [neg_smul, smul_neg]] at hz
      simpa [neg_smul] using smul_right_injective (Fin 4 → ℂ) hlam hz
  rcases hε with ⟨ε, hε1, hγ_rel⟩
  have hderiv_rel : ∀ j : Fin 3,
      -(d.γ 0 *ᵥ fderiv ℝ φ (-y) (Pi.single j 1)) = ε • fderiv ℝ φ y (Pi.single j 1) := by
    intro j
    have hL :
        HasFDerivAt (fun z : Fin 3 → ℝ ↦ d.γ 0 *ᵥ φ (-z))
          ((mulVecRCLM (d.γ 0)).comp
            ((fderiv ℝ φ (-y)).comp (-ContinuousLinearMap.id ℝ (Fin 3 → ℝ)))) y :=
      (mulVecRCLM (d.γ 0)).hasFDerivAt.comp y
        ((hφ (-y)).hasFDerivAt.comp y (hasFDerivAt_id y).neg)
    have hR :
        HasFDerivAt (fun z : Fin 3 → ℝ ↦ ε • φ z)
          ((smulRCLM ε).comp (fderiv ℝ φ y)) y :=
      (smulRCLM ε).hasFDerivAt.comp y (hφ y).hasFDerivAt
    have hfun : (fun z : Fin 3 → ℝ ↦ d.γ 0 *ᵥ φ (-z)) = (fun z : Fin 3 → ℝ ↦ ε • φ z) :=
      funext hγ_rel
    rw [hfun] at hL
    have heq := congrArg (fun f : (Fin 3 → ℝ) →L[ℝ] (Fin 4 → ℂ) ↦ f (Pi.single j 1))
      (hL.unique hR)
    simpa [mulVecRCLM, smulRCLM] using heq
  have hspatial_rel :
      d.γ 0 *ᵥ (∑ j : Fin 3, d.γ j.succ *ᵥ fderiv ℝ φ (-y) (Pi.single j 1)) =
        ε • (∑ j : Fin 3, d.γ j.succ *ᵥ fderiv ℝ φ y (Pi.single j 1)) := by
    rw [Matrix.mulVec_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      d.γ 0 *ᵥ (d.γ j.succ *ᵥ fderiv ℝ φ (-y) (Pi.single j 1))
          = (d.γ 0 * d.γ j.succ) *ᵥ fderiv ℝ φ (-y) (Pi.single j 1) := Matrix.mulVec_mulVec _ _ _
      _ = -(d.γ j.succ * d.γ 0) *ᵥ fderiv ℝ φ (-y) (Pi.single j 1) := by
          rw [d.γ_anticomm_ne (Fin.succ_ne_zero j).symm]
      _ = d.γ j.succ *ᵥ (-(d.γ 0 *ᵥ fderiv ℝ φ (-y) (Pi.single j 1))) := by
          rw [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
      _ = d.γ j.succ *ᵥ (ε • fderiv ℝ φ y (Pi.single j 1)) := by rw [hderiv_rel j]
      _ = ε • (d.γ j.succ *ᵥ fderiv ℝ φ y (Pi.single j 1)) := Matrix.mulVec_smul _ _ _
  have hcde_y := spatial_cde_equation hφ hcde_pt y
  have hcde_ny := spatial_cde_equation hφ hcde_pt (-y)
  have hact := congrArg (d.γ 0 *ᵥ ·) hcde_ny
  have hlhs_ny :
      d.γ 0 *ᵥ ((E : ℂ) • (d.γ 0 *ᵥ φ (-y)) +
        Complex.I • (∑ j : Fin 3, d.γ j.succ *ᵥ fderiv ℝ φ (-y) (Pi.single j 1))) =
      ε • ((E : ℂ) • (d.γ 0 *ᵥ φ y) +
        Complex.I • (∑ j : Fin 3, d.γ j.succ *ᵥ fderiv ℝ φ y (Pi.single j 1))) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, d.γ_sq_zero,
      Matrix.one_mulVec, Matrix.mulVec_smul, hspatial_rel, smul_add]
    have h0' : d.γ 0 *ᵥ φ y = ε • φ (-y) := by simpa using hγ_rel (-y)
    have hεsq : ε * ε = 1 := by rcases hε1 with rfl | rfl <;> ring
    rw [h0']
    simp only [smul_smul]
    rw [mul_comm Complex.I ε, mul_left_comm ε (E : ℂ) ε, hεsq, mul_one]
  have hrhs_ny :
      d.γ 0 *ᵥ ((m : ℂ) • (chiralFactor d α *ᵥ φ (-y))) =
        ε • ((m : ℂ) • (chiralFactor d (-α) *ᵥ φ y)) := by
    have hcf : d.γ 0 * chiralFactor d α = chiralFactor d (-α) * d.γ 0 := by
      rw [chiralFactor_eq, chiralFactor_neg, mul_sub, add_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
        γ_mul_γ5 d 0, smul_neg, sub_neg_eq_add]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hcf, ← Matrix.mulVec_mulVec, hγ_rel y,
      Matrix.mulVec_smul, smul_comm (m : ℂ) ε]
  rw [hlhs_ny, hrhs_ny, hcde_y] at hact
  have hε0 : ε ≠ 0 := by rcases hε1 with rfl | rfl <;> norm_num
  have hcf_eq : chiralFactor d α *ᵥ φ y = chiralFactor d (-α) *ᵥ φ y :=
    smul_right_injective (Fin 4 → ℂ) (Complex.ofReal_ne_zero.mpr hm)
      (smul_right_injective (Fin 4 → ℂ) hε0 hact)
  rw [chiralFactor_eq, chiralFactor_neg, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hcf_eq
  have hsin_zero : (-2 * Complex.I * (Real.sin α : ℂ)) • (γ5 d *ᵥ φ y) = 0 := by
    have hsub := sub_eq_zero.mpr hcf_eq
    have heq' :
        ((Real.cos α : ℂ) • φ y - (Complex.I * (Real.sin α : ℂ)) • (γ5 d *ᵥ φ y)) -
          ((Real.cos α : ℂ) • φ y + (Complex.I * (Real.sin α : ℂ)) • (γ5 d *ᵥ φ y)) =
        (-2 * Complex.I * (Real.sin α : ℂ)) • (γ5 d *ᵥ φ y) := by module
    rwa [heq'] at hsub
  rcases smul_eq_zero.mp hsin_zero with hcoef | hγ5y
  · have h1 : (-2 * Complex.I) * (Real.sin α : ℂ) = 0 := by simpa [mul_assoc] using hcoef
    exact hsin (Complex.ofReal_eq_zero.mp
      ((mul_eq_zero.mp h1).resolve_left (by simp [Complex.I_ne_zero])))
  · have hyz : φ y = 0 := by
      calc
        φ y = (γ5 d * γ5 d) *ᵥ φ y := by rw [γ5_sq, Matrix.one_mulVec]
        _ = γ5 d *ᵥ (γ5 d *ᵥ φ y) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hγ5y, Matrix.mulVec_zero]
    exact hy0 hyz

end Papers.arxiv_2211_16411
