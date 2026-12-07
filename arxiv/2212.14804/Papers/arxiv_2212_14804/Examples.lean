module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Šindelka, Pavel Stránský, Pavel
   Cejnar, "Equations of motion governing the dynamics of the exceptional points of
   parameterically dependent nonhermitian Hamiltonians", arXiv:2212.14804 (v2),
   https://arxiv.org/abs/2212.14804, DOI: https://doi.org/10.1088/1751-8121/acc0ea. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14804.Defs
public import Papers.arxiv_2212_14804.EquationsOfMotion
public import Papers.arxiv_2212_14804.InitialConditions

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Non-Degenerate Witnesses and Toy-Model Crossings

Formalization of concrete non-vacuity witnesses for Section 2 (`DifferentiableEPFamily` and all
seven coupled equations of motion) and exact analytical crossing locations for the coupled
two-spin toy model at $\delta = 0$ in Section 3.2 ($N = 3$ and $N = 19$, Figs. 3, 4, 6, 7, 8, 9)
of Šindelka, Stránský, and Cejnar (2022), `arXiv:2212.14804v2`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_14804.witnessHamiltonian5`: explicit $5 \times 5$ complex symmetric
  Hamiltonian family supporting $M = 2$ non-trivial binary EPs and $N - 2M = 1$ ordinary eigenstate.
* `Papers.arxiv_2212_14804.exists_differentiableEPFamily_nondegenerate`: unconditional proof that
  `witnessHamiltonian5` inhabits `DifferentiableEPFamily` at $\delta = 1$ with non-vanishing
  velocities, non-zero denominators, gauge-fixing orthogonality, and all seven coupled EOMs.
* `Papers.arxiv_2212_14804.toySpinHalfInteriorEnergy`,
  `Papers.arxiv_2212_14804.toySpinHalfExtremeEnergy`: exact linear-in-$\lambda$ energy levels of
  the $J_T = 1/2$ toy model at $\delta = 0$.
* `Papers.arxiv_2212_14804.toy_N3_crossing`: exact crossings and `InitialCrossingData`
  inhabitants for $N = 3, \omega = 1$.
* `Papers.arxiv_2212_14804.toy_N19_odd_zero_crossings`,
  `Papers.arxiv_2212_14804.toy_N19_odd_twofold_crossings`: exact $E = 0$ onefold crossings
  ($\lambda = 1/\sqrt{99}, 3/\sqrt{91}, 1/\sqrt{3}, 7/\sqrt{51}$) and twofold crossing pairs in odd
  parity for $N = 19, \omega = 1$ (Fig. 3).
* `Papers.arxiv_2212_14804.toy_N19_even_fourfold_crossing_at_one_third`,
  `Papers.arxiv_2212_14804.toy_N19_even_zero_crossings`: exact fourfold crossing at
  $\lambda = 1/3$ ($E = \pm 10, \pm 10/3$) and three $E = 0$ onefold crossings
  ($\lambda = 1/\sqrt{24}, 2/\sqrt{21}, 3/4$) in even parity for $N = 19, \omega = 1$ (Fig. 7).

## Source correspondence

* `jpa-paper.tex:258-534` (Section 2.2 EOM non-vacuity)
* `jpa-paper.tex:660-835` (Section 3.2 toy-model crossings at $\delta = 0$, Figs. 3–9)
-/

public section

namespace Papers.arxiv_2212_14804

open scoped Matrix

/-! ### 5×5 Non-Degenerate Witness for Section 2 (`DifferentiableEPFamily`) -/

section Witness5x5

private def blockDiag5 (A B : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![A 0 0, A 0 1, 0,     0,     0;
     A 1 0, A 1 1, 0,     0,     0;
     0,     0,     B 0 0, B 0 1, 0;
     0,     0,     B 1 0, B 1 1, 0;
     0,     0,     0,     0,     c]

private def embed01 (v : Fin 2 → ℂ) : Fin 5 → ℂ :=
  fun i ↦ if i.1 = 0 then v 0 else if i.1 = 1 then v 1 else 0

private def embed23 (v : Fin 2 → ℂ) : Fin 5 → ℂ :=
  fun i ↦ if i.1 = 2 then v 0 else if i.1 = 3 then v 1 else 0

private def embed4 (x : ℂ) : Fin 5 → ℂ :=
  fun i ↦ if i.1 = 4 then x else 0

private def jordanC2 : Fin 2 → ℂ := ![1, Complex.I]

private noncomputable def jordanB2 : Fin 2 → ℂ := ![1 / 2, -(Complex.I / 2)]

private lemma isSymm_blockDiag5 {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsSymm) (hB : B.IsSymm) (c : ℂ) : (blockDiag5 A B c).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [blockDiag5, hA.apply, hB.apply]

private lemma blockDiag5_mulVec_embed01 (A B : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ)
    (v : Fin 2 → ℂ) : blockDiag5 A B c *ᵥ embed01 v = embed01 (A *ᵥ v) := by
  ext i; fin_cases i <;>
    simp [blockDiag5, embed01, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_two]

private lemma blockDiag5_mulVec_embed23 (A B : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ)
    (v : Fin 2 → ℂ) : blockDiag5 A B c *ᵥ embed23 v = embed23 (B *ᵥ v) := by
  ext i; fin_cases i <;>
    simp [blockDiag5, embed23, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_two]

private lemma blockDiag5_mulVec_embed4 (A B : Matrix (Fin 2) (Fin 2) ℂ) (c x : ℂ) :
    blockDiag5 A B c *ᵥ embed4 x = embed4 (c * x) := by
  ext i; fin_cases i <;>
    simp [blockDiag5, embed4, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

private lemma embed01_dot_embed01 (u v : Fin 2 → ℂ) : embed01 u ⬝ᵥ embed01 v = u ⬝ᵥ v := by
  simp [embed01, dotProduct, Fin.sum_univ_five, Fin.sum_univ_two]

private lemma embed23_dot_embed23 (u v : Fin 2 → ℂ) : embed23 u ⬝ᵥ embed23 v = u ⬝ᵥ v := by
  simp [embed23, dotProduct, Fin.sum_univ_five, Fin.sum_univ_two]

private lemma embed4_dot_embed4 (x y : ℂ) : embed4 x ⬝ᵥ embed4 y = x * y := by
  simp [embed4, dotProduct, Fin.sum_univ_five]

private lemma embed01_dot_embed23 (u v : Fin 2 → ℂ) : embed01 u ⬝ᵥ embed23 v = 0 := by
  simp [embed01, embed23, dotProduct, Fin.sum_univ_five]

private lemma embed01_dot_embed4 (u : Fin 2 → ℂ) (x : ℂ) : embed01 u ⬝ᵥ embed4 x = 0 := by
  simp [embed01, embed4, dotProduct, Fin.sum_univ_five]

private lemma embed23_dot_embed4 (u : Fin 2 → ℂ) (x : ℂ) : embed23 u ⬝ᵥ embed4 x = 0 := by
  simp [embed23, embed4, dotProduct, Fin.sum_univ_five]

private lemma jordanC2_dot_jordanC2 : jordanC2 ⬝ᵥ jordanC2 = 0 := by
  simp only [jordanC2, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination Complex.I_sq

private lemma jordanB2_dot_jordanB2 : jordanB2 ⬝ᵥ jordanB2 = 0 := by
  simp only [jordanB2, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (1 / 4 : ℂ) * Complex.I_sq

private lemma jordanC2_dot_jordanB2 : jordanC2 ⬝ᵥ jordanB2 = 1 := by
  simp only [jordanC2, jordanB2, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  linear_combination -(1 / 2 : ℂ) * Complex.I_sq

private lemma jordan_closure_fin2 :
    Matrix.vecMulVec jordanC2 jordanB2 + Matrix.vecMulVec jordanB2 jordanC2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.one_apply, jordanC2, jordanB2,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, zero_ne_one, one_ne_zero]
  · ring
  · ring
  · ring
  · linear_combination -Complex.I_sq

private lemma jordanBlock_mulVec_c (μ f : ℂ) :
    symm2x2 (μ + f) (Complex.I * f) (μ - f) *ᵥ jordanC2 = μ • jordanC2 := by
  rw [symm2x2_mulVec]
  ext i; fin_cases i <;>
    simp only [jordanC2, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul]
  · linear_combination f * Complex.I_sq
  · ring

private lemma jordanBlock_mulVec_b (μ f : ℂ) :
    symm2x2 (μ + f) (Complex.I * f) (μ - f) *ᵥ jordanB2 = μ • jordanB2 + f • jordanC2 := by
  rw [symm2x2_mulVec]
  ext i; fin_cases i <;>
    simp only [jordanB2, jordanC2, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · linear_combination -(1 / 2 : ℂ) * f * Complex.I_sq
  · ring

private lemma jordanBlock_sub_mulVec_b (μ f : ℂ) :
    (symm2x2 (μ + f) (Complex.I * f) (μ - f) - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ jordanB2 =
      f • jordanC2 := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, jordanBlock_mulVec_b,
    add_sub_cancel_left]

/-- Trajectory $\lambda(\delta) = 2 + i\delta$ for the $5 \times 5$ non-degenerate witness. -/
noncomputable def witnessLam (t : ℝ) : ℂ := 2 + Complex.I * (t : ℂ)

theorem witnessLam_def (t : ℝ) : witnessLam t = 2 + Complex.I * (t : ℂ) := by rw [witnessLam]

/-- Explicit $5 \times 5$ complex symmetric Hamiltonian family $\hat{H}(\lambda, \delta)$
supporting $M = 2$ non-trivial binary exceptional points along $\lambda(\delta) = 2 + i\delta$ and
$N - 2M = 1$ ordinary eigenstate. -/
noncomputable def witnessHamiltonian5 (z : ℂ) (t : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  let f₁ : ℂ := 1 + (t : ℂ) ^ 2
  let f₂ : ℂ := 2 + (t : ℂ) ^ 2
  blockDiag5
    (symm2x2 (2 * z + (t : ℂ) - witnessLam t + f₁) (Complex.I * f₁) (z + (t : ℂ) - f₁))
    (symm2x2 (-2 * z - (t : ℂ) + witnessLam t + f₂) (Complex.I * f₂) (-z - (t : ℂ) - f₂))
    (z - (t : ℂ) - 1)

private noncomputable def witnessDH_lam5 : Matrix (Fin 5) (Fin 5) ℂ :=
  blockDiag5 (symm2x2 2 0 1) (symm2x2 (-2) 0 (-1)) 1

private noncomputable def witnessDH_delta5 (t : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  blockDiag5
    (symm2x2 (1 + 2 * (t : ℂ) - Complex.I) (2 * Complex.I * (t : ℂ)) (1 - 2 * (t : ℂ)))
    (symm2x2 (-1 + 2 * (t : ℂ) + Complex.I) (2 * Complex.I * (t : ℂ)) (-1 - 2 * (t : ℂ)))
    (-1)

private lemma hasDerivAt_ofReal_complex (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
  convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t) using 1
  · ext; rfl
  · simp

private lemma hasDerivAt_witnessLam (t : ℝ) : HasDerivAt witnessLam Complex.I t := by
  have h1 := (hasDerivAt_ofReal_complex t).const_mul Complex.I
  convert h1.const_add (2 : ℂ) using 1
  · ext x; rfl
  · ring

private lemma hasPartialsAt_affine_quad {N : ℕ} (A₀ A₁ A₂ B₀ : Matrix (Fin N) (Fin N) ℂ)
    (z : ℂ) (t : ℝ) :
    HasPartialsAt
      (fun (w : ℂ) (s : ℝ) ↦ A₀ + (s : ℂ) • A₁ + ((s : ℂ) ^ 2) • A₂ + w • B₀)
      B₀ (A₁ + (2 * (t : ℂ)) • A₂) z t := by
  rw [hasPartialsAt_iff]
  let L' : (ℂ × ℝ) →L[ℝ] (Fin N → Fin N → ℂ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
      (B₀ i j) • ContinuousLinearMap.fst ℝ ℂ ℝ +
        ((A₁ + (2 * (t : ℂ)) • A₂) i j) •
          (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℝ))
  let L : (ℂ × ℝ) →L[ℝ] Matrix (Fin N) (Fin N) ℂ := ⟨L'.toLinearMap, L'.continuous⟩
  refine ⟨L, fun u s ↦ ?_, ?_⟩
  · ext i j
    change L' (u, s) i j = (u • B₀ + s • (A₁ + (2 * (t : ℂ)) • A₂)) i j
    simp only [L', ContinuousLinearMap.pi_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      Complex.ofRealCLM_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    ring
  · change HasFDerivAt
      (fun p : ℂ × ℝ ↦ fun i j ↦ (A₀ + (p.2 : ℂ) • A₁ + ((p.2 : ℂ) ^ 2) • A₂ + p.1 • B₀) i j)
      L' (z, t)
    rw [hasFDerivAt_pi']; intro i; rw [hasFDerivAt_pi']; intro j
    have hLij : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) j).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Fin N → ℂ) i).comp L') =
        (B₀ i j) • ContinuousLinearMap.fst ℝ ℂ ℝ +
          ((A₁ + (2 * (t : ℂ)) • A₂) i j) •
            (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℝ)) :=
      ContinuousLinearMap.ext fun p ↦ by simp [L']
    rw [hLij]
    have hg₁ : HasFDerivAt (fun p : ℂ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℂ ℝ) (z, t) :=
      (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt
    have hg₂ : HasFDerivAt (fun p : ℂ × ℝ ↦ (p.2 : ℂ))
        (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℝ)) (z, t) :=
      Complex.ofRealCLM.hasFDerivAt.comp (z, t) (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt
    have hsq : HasFDerivAt (fun p : ℂ × ℝ ↦ (p.2 : ℂ) ^ 2)
        ((2 * (t : ℂ)) • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℝ))) (z, t) := by
      convert hg₂.pow 2 using 1
      congr 1; simp
    have h0 := hasFDerivAt_const (𝕜 := ℝ) (A₀ i j) (z, t)
    have h1 := hg₂.mul_const (A₁ i j)
    have h2 := hsq.mul_const (A₂ i j)
    have h3 := hg₁.mul_const (B₀ i j)
    convert ((h0.add h1).add h2).add h3 using 1
    · ext p
      simp only [Pi.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    · refine ContinuousLinearMap.ext fun p ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Complex.ofRealCLM_apply,
        zero_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply]
      ring

private lemma hasPartialsAt_witnessHamiltonian5 (z : ℂ) (t : ℝ) :
    HasPartialsAt witnessHamiltonian5 witnessDH_lam5 (witnessDH_delta5 t) z t := by
  let A₀ : Matrix (Fin 5) (Fin 5) ℂ :=
    blockDiag5 (symm2x2 (-1) Complex.I (-1)) (symm2x2 4 (2 * Complex.I) (-2)) (-1)
  let A₁ : Matrix (Fin 5) (Fin 5) ℂ :=
    blockDiag5 (symm2x2 (1 - Complex.I) 0 1) (symm2x2 (-1 + Complex.I) 0 (-1)) (-1)
  let A₂ : Matrix (Fin 5) (Fin 5) ℂ :=
    blockDiag5 (symm2x2 1 Complex.I (-1)) (symm2x2 1 Complex.I (-1)) 0
  have hfun : witnessHamiltonian5 =
      fun (w : ℂ) (s : ℝ) ↦ A₀ + (s : ℂ) • A₁ + ((s : ℂ) ^ 2) • A₂ + w • witnessDH_lam5 := by
    ext w s i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessHamiltonian5, witnessLam, witnessDH_lam5, A₀, A₁, A₂, blockDiag5,
        symm2x2_zero_zero, symm2x2_zero_one, symm2x2_one_zero, symm2x2_one_one] <;> ring
  have hdelta : witnessDH_delta5 t = A₁ + (2 * (t : ℂ)) • A₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessDH_delta5, A₁, A₂, blockDiag5, symm2x2_zero_zero, symm2x2_zero_one,
        symm2x2_one_zero, symm2x2_one_one] <;> ring
  rw [hfun, hdelta]
  exact hasPartialsAt_affine_quad A₀ A₁ A₂ witnessDH_lam5 z t

private noncomputable def witnessBasis5 (t : ℝ) :
    BinaryEPBasis (N := 5) (M := 2) (witnessHamiltonian5 (witnessLam t) t) where
  hM := by omega
  eigsEP m := if m.1 = 0 then witnessLam t + (t : ℂ) else -witnessLam t - (t : ℂ)
  cEP m := if m.1 = 0 then embed01 jordanC2 else embed23 jordanC2
  bEP m := if m.1 = 0 then embed01 jordanB2 else embed23 jordanB2
  fEP m := if m.1 = 0 then 1 + (t : ℂ) ^ 2 else 2 + (t : ℂ) ^ 2
  eigsOrd _ := witnessLam t - (t : ℂ) - 1
  cOrd _ := embed4 1
  mulVec_cEP m := by
    fin_cases m <;> simp only [↓reduceIte, one_ne_zero, witnessHamiltonian5]
    · rw [blockDiag5_mulVec_embed01]
      have ha : 2 * witnessLam t + (t : ℂ) - witnessLam t + (1 + (t : ℂ) ^ 2) =
          (witnessLam t + (t : ℂ)) + (1 + (t : ℂ) ^ 2) := by ring
      rw [ha, jordanBlock_mulVec_c]
      ext i; fin_cases i <;> simp [embed01]
    · rw [blockDiag5_mulVec_embed23]
      have ha : -2 * witnessLam t - (t : ℂ) + witnessLam t + (2 + (t : ℂ) ^ 2) =
          (-witnessLam t - (t : ℂ)) + (2 + (t : ℂ) ^ 2) := by ring
      rw [ha, jordanBlock_mulVec_c]
      ext i; fin_cases i <;> simp [embed23]
  mulVec_cOrd j := by
    fin_cases j
    simp only [witnessHamiltonian5]
    rw [blockDiag5_mulVec_embed4]
    ext i; fin_cases i <;> simp [embed4]
  sub_smul_mulVec_bEP m := by
    fin_cases m <;> simp only [↓reduceIte, one_ne_zero, witnessHamiltonian5]
    · have ha : 2 * witnessLam t + (t : ℂ) - witnessLam t + (1 + (t : ℂ) ^ 2) =
          (witnessLam t + (t : ℂ)) + (1 + (t : ℂ) ^ 2) := by ring
      have hsub :
          blockDiag5
              (symm2x2 (2 * witnessLam t + (t : ℂ) - witnessLam t + (1 + (t : ℂ) ^ 2))
                (Complex.I * (1 + (t : ℂ) ^ 2))
                (witnessLam t + (t : ℂ) - (1 + (t : ℂ) ^ 2)))
              (symm2x2 (-2 * witnessLam t - (t : ℂ) + witnessLam t + (2 + (t : ℂ) ^ 2))
                (Complex.I * (2 + (t : ℂ) ^ 2))
                (-witnessLam t - (t : ℂ) - (2 + (t : ℂ) ^ 2)))
              (witnessLam t - (t : ℂ) - 1) -
            (witnessLam t + (t : ℂ)) • (1 : Matrix (Fin 5) (Fin 5) ℂ) =
          blockDiag5
            (symm2x2 ((witnessLam t + (t : ℂ)) + (1 + (t : ℂ) ^ 2))
              (Complex.I * (1 + (t : ℂ) ^ 2))
              ((witnessLam t + (t : ℂ)) - (1 + (t : ℂ) ^ 2)) -
              (witnessLam t + (t : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
            (symm2x2 (-2 * witnessLam t - (t : ℂ) + witnessLam t + (2 + (t : ℂ) ^ 2))
              (Complex.I * (2 + (t : ℂ) ^ 2))
              (-witnessLam t - (t : ℂ) - (2 + (t : ℂ) ^ 2)) -
              (witnessLam t + (t : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
            ((witnessLam t - (t : ℂ) - 1) - (witnessLam t + (t : ℂ))) := by
        rw [ha]; ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag5]
      rw [hsub, blockDiag5_mulVec_embed01, jordanBlock_sub_mulVec_b]
      ext i; fin_cases i <;> simp [embed01]
    · have ha : -2 * witnessLam t - (t : ℂ) + witnessLam t + (2 + (t : ℂ) ^ 2) =
          (-witnessLam t - (t : ℂ)) + (2 + (t : ℂ) ^ 2) := by ring
      have hsub :
          blockDiag5
              (symm2x2 (2 * witnessLam t + (t : ℂ) - witnessLam t + (1 + (t : ℂ) ^ 2))
                (Complex.I * (1 + (t : ℂ) ^ 2))
                (witnessLam t + (t : ℂ) - (1 + (t : ℂ) ^ 2)))
              (symm2x2 (-2 * witnessLam t - (t : ℂ) + witnessLam t + (2 + (t : ℂ) ^ 2))
                (Complex.I * (2 + (t : ℂ) ^ 2))
                (-witnessLam t - (t : ℂ) - (2 + (t : ℂ) ^ 2)))
              (witnessLam t - (t : ℂ) - 1) -
            (-witnessLam t - (t : ℂ)) • (1 : Matrix (Fin 5) (Fin 5) ℂ) =
          blockDiag5
            (symm2x2 (2 * witnessLam t + (t : ℂ) - witnessLam t + (1 + (t : ℂ) ^ 2))
              (Complex.I * (1 + (t : ℂ) ^ 2))
              (witnessLam t + (t : ℂ) - (1 + (t : ℂ) ^ 2)) -
              (-witnessLam t - (t : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
            (symm2x2 ((-witnessLam t - (t : ℂ)) + (2 + (t : ℂ) ^ 2))
              (Complex.I * (2 + (t : ℂ) ^ 2))
              ((-witnessLam t - (t : ℂ)) - (2 + (t : ℂ) ^ 2)) -
              (-witnessLam t - (t : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
            ((witnessLam t - (t : ℂ) - 1) - (-witnessLam t - (t : ℂ))) := by
        rw [ha]; ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag5]
      rw [hsub, blockDiag5_mulVec_embed23, jordanBlock_sub_mulVec_b]
      ext i; fin_cases i <;> simp [embed23]
  dot_cOrd_cOrd j j' := by
    fin_cases j; fin_cases j'; simp [embed4_dot_embed4]
  dot_cOrd_cEP j m := by
    fin_cases j; fin_cases m <;>
      simp [dotProduct_comm, embed01_dot_embed4, embed23_dot_embed4]
  dot_cOrd_bEP j m := by
    fin_cases j; fin_cases m <;>
      simp [dotProduct_comm, embed01_dot_embed4, embed23_dot_embed4]
  dot_cEP_cEP m m' := by
    fin_cases m <;> fin_cases m' <;>
      simp only [↓reduceIte, one_ne_zero, embed01_dot_embed01, embed23_dot_embed23,
        embed01_dot_embed23, dotProduct_comm, jordanC2_dot_jordanC2]
  dot_cEP_bEP m m' := by
    fin_cases m <;> fin_cases m'
    · simp only [Fin.zero_eta, ↓reduceIte, embed01_dot_embed01, jordanC2_dot_jordanB2]
    · simp [embed01_dot_embed23]
    · simp [dotProduct_comm, embed01_dot_embed23]
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, embed23_dot_embed23,
        jordanC2_dot_jordanB2]
  dot_bEP_bEP m m' := by
    fin_cases m <;> fin_cases m' <;>
      simp only [↓reduceIte, one_ne_zero, embed01_dot_embed01, embed23_dot_embed23,
        embed01_dot_embed23, dotProduct_comm, jordanB2_dot_jordanB2]
  closure := by
    rw [Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    have hcl := jordan_closure_fin2
    have h00 : jordanC2 0 * jordanB2 0 + jordanB2 0 * jordanC2 0 = 1 := by
      simpa [Matrix.add_apply, Matrix.vecMulVec_apply] using congrFun (congrFun hcl 0) 0
    have h01 : jordanC2 0 * jordanB2 1 + jordanB2 0 * jordanC2 1 = 0 := by
      simpa [Matrix.add_apply, Matrix.vecMulVec_apply] using congrFun (congrFun hcl 0) 1
    have h10 : jordanC2 1 * jordanB2 0 + jordanB2 1 * jordanC2 0 = 0 := by
      simpa [Matrix.add_apply, Matrix.vecMulVec_apply] using congrFun (congrFun hcl 1) 0
    have h11 : jordanC2 1 * jordanB2 1 + jordanB2 1 * jordanC2 1 = 1 := by
      simpa [Matrix.add_apply, Matrix.vecMulVec_apply] using congrFun (congrFun hcl 1) 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.one_apply, embed01, embed23,
        embed4, Nat.reduceEqDiff, Fin.ext_iff, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add,
        one_mul]
    all_goals first | exact h00 | exact h01 | exact h10 | exact h11

/-- Unconditional non-degenerate witness inhabiting `DifferentiableEPFamily` and all seven
coupled equations of motion (`ep_equations_of_motion`) with $N = 5$, $M = 2$, $N - 2M = 1$,
non-vanishing derivatives, distinct eigenvalues, non-zero denominators, and satisfied gauge
condition at $\delta = 1$. -/
theorem exists_differentiableEPFamily_nondegenerate :
    ∃ (B : ∀ t : ℝ, BinaryEPBasis (N := 5) (M := 2) (witnessHamiltonian5 (witnessLam t) t))
      (F : DifferentiableEPFamily witnessHamiltonian5 witnessLam B 1),
      F.dH_lam ≠ 0 ∧ F.dH_delta ≠ 0 ∧ F.lamDot ≠ 0 ∧
      Function.Injective (B 1).eigsEP ∧
      Function.Injective (B 1).eigsOrd ∧
      (∀ m j, (B 1).eigsEP m ≠ (B 1).eigsOrd j) ∧
      (∀ m, (B 1).cEP m ⬝ᵥ (F.dH_lam *ᵥ (B 1).cEP m) ≠ 0) ∧
      (∀ m, (B 1).bEP m ⬝ᵥ F.cEPDot m = 0) ∧
      (∀ m, F.lamDot =
        -((B 1).cEP m ⬝ᵥ (F.dH_delta *ᵥ (B 1).cEP m)) /
          ((B 1).cEP m ⬝ᵥ (F.dH_lam *ᵥ (B 1).cEP m))) := by
  let F : DifferentiableEPFamily witnessHamiltonian5 witnessLam witnessBasis5 1 :=
    { hSymm := fun t ↦ isSymm_blockDiag5 (isSymm_symm2x2 _ _ _) (isSymm_symm2x2 _ _ _) _
      dH_lam := witnessDH_lam5
      dH_delta := witnessDH_delta5 1
      hPartials := hasPartialsAt_witnessHamiltonian5 (witnessLam 1) 1
      lamDot := Complex.I
      hLam := hasDerivAt_witnessLam 1
      eigsEPDot := fun m ↦ if m.1 = 0 then Complex.I + 1 else -Complex.I - 1
      hEigsEP := fun m ↦ by
        fin_cases m <;> simp only [witnessBasis5, Fin.zero_eta, Fin.mk_one, Fin.val_zero,
          Fin.val_one, ↓reduceIte, one_ne_zero]
        · exact (hasDerivAt_witnessLam 1).add (hasDerivAt_ofReal_complex 1)
        · exact (hasDerivAt_witnessLam 1).neg.sub (hasDerivAt_ofReal_complex 1)
      cEPDot := fun _ ↦ 0
      hCEP := fun m ↦ hasDerivAt_const 1 _
      bEPDot := fun _ ↦ 0
      hBEP := fun m ↦ hasDerivAt_const 1 _
      fEPDot := fun _ ↦ 2
      hFEP := fun m ↦ by
        fin_cases m <;> simp only [witnessBasis5, Fin.zero_eta, Fin.mk_one, Fin.val_zero,
          Fin.val_one, ↓reduceIte, one_ne_zero]
        · convert ((hasDerivAt_ofReal_complex 1).pow 2).const_add (1 : ℂ) using 1; norm_num
        · convert ((hasDerivAt_ofReal_complex 1).pow 2).const_add (2 : ℂ) using 1; norm_num
      eigsOrdDot := fun _ ↦ Complex.I - 1
      hEigsOrd := fun j ↦ by
        fin_cases j
        convert ((hasDerivAt_witnessLam 1).sub (hasDerivAt_ofReal_complex 1)).sub
          (hasDerivAt_const 1 (1 : ℂ)) using 1
        · ext t; rfl
        · ring
      cOrdDot := fun _ ↦ 0
      hCOrd := fun j ↦ hasDerivAt_const 1 _ }
  have hden : ∀ m : Fin 2, (witnessBasis5 1).cEP m ⬝ᵥ (F.dH_lam *ᵥ (witnessBasis5 1).cEP m) ≠
    0 := by
    intro m; fin_cases m
    · have hval : (witnessBasis5 1).cEP 0 ⬝ᵥ (F.dH_lam *ᵥ (witnessBasis5 1).cEP 0) = 1 := by
        simp only [F, witnessBasis5, witnessDH_lam5, Fin.val_zero, ↓reduceIte]
        rw [blockDiag5_mulVec_embed01, embed01_dot_embed01, symm2x2_mulVec]
        simp only [jordanC2, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        linear_combination Complex.I_sq
      simpa using hval.trans_ne one_ne_zero
    · have hval : (witnessBasis5 1).cEP 1 ⬝ᵥ (F.dH_lam *ᵥ (witnessBasis5 1).cEP 1) = -1 := by
        simp only [F, witnessBasis5, witnessDH_lam5, Fin.val_one, one_ne_zero, ↓reduceIte]
        rw [blockDiag5_mulVec_embed23, embed23_dot_embed23, symm2x2_mulVec]
        simp only [jordanC2, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        linear_combination -Complex.I_sq
      simpa using hval.trans_ne (neg_ne_zero.mpr one_ne_zero)
  refine ⟨witnessBasis5, F, ?_, ?_, ?_, ?_, ?_, ?_, hden, ?_, ?_⟩
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [F, witnessDH_lam5, blockDiag5, symm2x2_zero_zero] at h00
  · intro h
    have h44 := congrFun (congrFun h 4) 4
    simp [F, witnessDH_delta5, blockDiag5] at h44
  · exact Complex.I_ne_zero
  · intro m₁ m₂ heq
    fin_cases m₁ <;> fin_cases m₂
    · rfl
    · dsimp [witnessBasis5, witnessLam] at heq
      have hre := congrArg Complex.re heq
      norm_num at hre
    · dsimp [witnessBasis5, witnessLam] at heq
      have hre := congrArg Complex.re heq
      norm_num at hre
    · rfl
  · intro j₁ j₂ _; fin_cases j₁; fin_cases j₂; rfl
  · intro m j; fin_cases j; fin_cases m <;>
      dsimp [witnessBasis5, witnessLam] <;> intro h <;> have hre := congrArg Complex.re h <;>
      norm_num at hre
  · intro m; simp [F]
  · intro m; exact F.dot_lambda_eom m (hden m)

end Witness5x5

/-! ### Coupled Two-Spin Toy Model Exact Crossings at $\delta = 0$ (Section 3.2) -/

section ToyModelCrossings

/-- Exact linear-in-$\lambda$ energy level $E_{k, s}(\lambda) = \omega(k + 1/2 - N/2) +
s \lambda \sqrt{(k + 1)(N - k)}$ in interior sector $k \in \{0, \dots, N - 1\}$
($K = k + 1/2 - N/2$) of the $J_T = 1/2$ toy model at $\delta = 0$
(Eq. `hat-H-lambda-0`, Figs. 1–3, 7). -/
noncomputable def toySpinHalfInteriorEnergy (N : ℕ) (ω : ℝ) (k : ℕ) (s : ℝ) (lam : ℝ) : ℝ :=
  ω * ((k : ℝ) + 1 / 2 - (N : ℝ) / 2) + s * lam * Real.sqrt (((k + 1) * (N - k) : ℕ) : ℝ)

theorem toySpinHalfInteriorEnergy_def (N : ℕ) (ω : ℝ) (k : ℕ) (s : ℝ) (lam : ℝ) :
    toySpinHalfInteriorEnergy N ω k s lam =
      ω * ((k : ℝ) + 1 / 2 - (N : ℝ) / 2) + s * lam * Real.sqrt (((k + 1) * (N - k) : ℕ) : ℝ) := by
  rw [toySpinHalfInteriorEnergy]

/-- Exact $\lambda$-independent energy $E_{\mathrm{ext}, s} = s \omega (N + 1) / 2$ of the two
extreme states $K = \pm (N + 1)/2$ at $J_T = 1/2$, $\delta = 0$. -/
noncomputable def toySpinHalfExtremeEnergy (N : ℕ) (ω : ℝ) (s : ℝ) : ℝ :=
  s * (ω * ((N : ℝ) + 1) / 2)

theorem toySpinHalfExtremeEnergy_def (N : ℕ) (ω : ℝ) (s : ℝ) :
    toySpinHalfExtremeEnergy N ω s = s * (ω * ((N : ℝ) + 1) / 2) := by
  rw [toySpinHalfExtremeEnergy]

/-- Exact $N = 3, \omega = 1$ crossings at $\delta = 0$:
1. Odd parity ($K = \pm 1$, $k \in \{0, 2\}$): onefold crossing at $\lambda = 1/\sqrt{3}, E = 0$
   with opposite slopes $\pm \sqrt{3}$, plus an `InitialCrossingData` inhabitant
   ($M = M_{\mathrm{in}} = 1$).
2. Even parity ($K \in \{-2, 0, +2\}$, $k = 1$ and extreme levels): simultaneous twofold crossing
   at $\lambda = 1, E = \pm 2$ with distinct slopes $(2, 0)$ and $(-2, 0)$, plus an
   `InitialCrossingData` inhabitant ($M = M_{\mathrm{in}} = 2$). -/
theorem toy_N3_crossing :
    (toySpinHalfInteriorEnergy 3 1 0 1 (1 / Real.sqrt 3) = 0 ∧
      toySpinHalfInteriorEnergy 3 1 2 (-1) (1 / Real.sqrt 3) = 0 ∧
      Real.sqrt 3 ≠ -Real.sqrt 3 ∧
      ∃ D_odd : InitialCrossingData (N := 4) (M := 1) (M_in := 1)
        (Matrix.diagonal fun r : Fin 4 ↦
          (![toySpinHalfInteriorEnergy 3 1 0 1 (1 / Real.sqrt 3),
             toySpinHalfInteriorEnergy 3 1 2 (-1) (1 / Real.sqrt 3),
             toySpinHalfInteriorEnergy 3 1 0 (-1) (1 / Real.sqrt 3),
             toySpinHalfInteriorEnergy 3 1 2 1 (1 / Real.sqrt 3)] r : ℂ)),
        D_odd.eigs 0 = 0 ∧ D_odd.eigs 1 = 0) ∧
    (toySpinHalfInteriorEnergy 3 1 1 1 1 = toySpinHalfExtremeEnergy 3 1 1 ∧
      toySpinHalfExtremeEnergy 3 1 1 = 2 ∧
      toySpinHalfInteriorEnergy 3 1 1 (-1) 1 = toySpinHalfExtremeEnergy 3 1 (-1) ∧
      toySpinHalfExtremeEnergy 3 1 (-1) = -2 ∧
      ∃ D_even : InitialCrossingData (N := 4) (M := 2) (M_in := 2)
        (Matrix.diagonal fun r : Fin 4 ↦
          (![toySpinHalfInteriorEnergy 3 1 1 1 1,
             toySpinHalfExtremeEnergy 3 1 1,
             toySpinHalfInteriorEnergy 3 1 1 (-1) 1,
             toySpinHalfExtremeEnergy 3 1 (-1)] r : ℂ)),
        D_even.eigs 0 = 2 ∧ D_even.eigs 2 = -2) := by
  have hrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h0_odd : toySpinHalfInteriorEnergy 3 1 0 1 (1 / Real.sqrt 3) = 0 := by
    simp only [toySpinHalfInteriorEnergy]; norm_num
  have h2_odd : toySpinHalfInteriorEnergy 3 1 2 (-1) (1 / Real.sqrt 3) = 0 := by
    simp only [toySpinHalfInteriorEnergy]; norm_num
  have hrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1_hi : toySpinHalfInteriorEnergy 3 1 1 1 1 = 2 := by
    simp only [toySpinHalfInteriorEnergy]; norm_num; rw [hrt4]
  have h1_lo : toySpinHalfInteriorEnergy 3 1 1 (-1) 1 = -2 := by
    simp only [toySpinHalfInteriorEnergy]; norm_num; rw [hrt4]
  have hext_hi : toySpinHalfExtremeEnergy 3 1 1 = 2 := by
    simp only [toySpinHalfExtremeEnergy]; norm_num
  have hext_lo : toySpinHalfExtremeEnergy 3 1 (-1) = -2 := by
    simp only [toySpinHalfExtremeEnergy]; norm_num
  refine ⟨⟨h0_odd, h2_odd, by linarith, ?_⟩, ⟨h1_hi.trans hext_hi.symm, hext_hi,
    h1_lo.trans hext_lo.symm, hext_lo, ?_⟩⟩
  · let eigs : Fin 4 → ℝ := ![toySpinHalfInteriorEnergy 3 1 0 1 (1 / Real.sqrt 3),
      toySpinHalfInteriorEnergy 3 1 2 (-1) (1 / Real.sqrt 3),
      toySpinHalfInteriorEnergy 3 1 0 (-1) (1 / Real.sqrt 3),
      toySpinHalfInteriorEnergy 3 1 2 1 (1 / Real.sqrt 3)]
    let D_odd : InitialCrossingData (N := 4) (M := 1) (M_in := 1)
        (Matrix.diagonal fun r : Fin 4 ↦ (eigs r : ℂ)) :=
      { hM := by omega, hM_le := by omega, hM_in := by omega, eigs := eigs,
        vecs := fun r i ↦ if r = i then 1 else 0,
        mulVec_vecs := fun r ↦ by
          ext i; fin_cases r <;> fin_cases i <;>
            simp [eigs, Matrix.mulVec, dotProduct, Fin.sum_univ_four],
        dot_vecs := fun r s ↦ by fin_cases r <;> fin_cases s <;> simp [dotProduct],
        closure_vecs := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.vecMulVec_apply],
        deg_pairs := fun κ ↦ by
          fin_cases κ
          simp only [eigs, mul_zero, zero_add, h0_odd, h2_odd]
          rfl }
    exact ⟨D_odd, h0_odd, h2_odd⟩
  · let eigs : Fin 4 → ℝ := ![toySpinHalfInteriorEnergy 3 1 1 1 1,
      toySpinHalfExtremeEnergy 3 1 1,
      toySpinHalfInteriorEnergy 3 1 1 (-1) 1,
      toySpinHalfExtremeEnergy 3 1 (-1)]
    let D_even : InitialCrossingData (N := 4) (M := 2) (M_in := 2)
        (Matrix.diagonal fun r : Fin 4 ↦ (eigs r : ℂ)) :=
      { hM := by omega, hM_le := by omega, hM_in := by omega, eigs := eigs,
        vecs := fun r i ↦ if r = i then 1 else 0,
        mulVec_vecs := fun r ↦ by
          ext i; fin_cases r <;> fin_cases i <;>
            simp [eigs, Matrix.mulVec, dotProduct, Fin.sum_univ_four],
        dot_vecs := fun r s ↦ by fin_cases r <;> fin_cases s <;> simp [dotProduct],
        closure_vecs := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.vecMulVec_apply],
        deg_pairs := fun κ ↦ by
          fin_cases κ <;> simp [eigs, h1_hi, hext_hi, h1_lo, hext_lo] }
    exact ⟨D_even, h1_hi, h1_lo⟩

/-- Exact $E = 0$ onefold crossings in the odd-parity sector ($K = k - 9$ odd, i.e. even $k$) for
$N = 19, \omega = 1$ at $\delta = 0$ (Fig. 3, four red bullets along $E = 0$):
$\lambda = 1/\sqrt{99}, 3/\sqrt{91}, 1/\sqrt{3}, 7/\sqrt{51}$. -/
theorem toy_N19_odd_zero_crossings :
    (toySpinHalfInteriorEnergy 19 1 8 1 (1 / Real.sqrt 99) = 0 ∧
      toySpinHalfInteriorEnergy 19 1 10 (-1) (1 / Real.sqrt 99) = 0) ∧
    (toySpinHalfInteriorEnergy 19 1 6 1 (3 / Real.sqrt 91) = 0 ∧
      toySpinHalfInteriorEnergy 19 1 12 (-1) (3 / Real.sqrt 91) = 0) ∧
    (toySpinHalfInteriorEnergy 19 1 4 1 (1 / Real.sqrt 3) = 0 ∧
      toySpinHalfInteriorEnergy 19 1 14 (-1) (1 / Real.sqrt 3) = 0) ∧
    (toySpinHalfInteriorEnergy 19 1 2 1 (7 / Real.sqrt 51) = 0 ∧
      toySpinHalfInteriorEnergy 19 1 16 (-1) (7 / Real.sqrt 51) = 0) := by
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h75 : Real.sqrt 75 = 5 * Real.sqrt 3 := by
    rw [show (75 : ℝ) = 5 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [toySpinHalfInteriorEnergy]; norm_num
  · simp only [toySpinHalfInteriorEnergy]; norm_num
  · simp only [toySpinHalfInteriorEnergy]; norm_num
  · simp only [toySpinHalfInteriorEnergy]; norm_num
  · simp only [toySpinHalfInteriorEnergy]; norm_num; rw [h75]; field_simp [h3]; ring
  · simp only [toySpinHalfInteriorEnergy]; norm_num; rw [h75]; field_simp [h3]; ring
  · simp only [toySpinHalfInteriorEnergy]; norm_num
  · simp only [toySpinHalfInteriorEnergy]; norm_num

/-- Spectral reflection symmetry of odd-parity crossings for $N = 19, \omega = 1$ at $\delta = 0$
(Fig. 3 vertical dashed lines): any crossing $E_{k_1,+}(\lambda) = E_{k_2,-}(\lambda) = E$ in the
odd-parity sector ($k_1, k_2 \in \{0, 2, \dots, 18\}$) is accompanied at the exact same $\lambda$ by
the reflected crossing $E_{18 - k_2, +}(\lambda) = E_{18 - k_1, -}(\lambda) = -E$. -/
theorem toy_N19_odd_twofold_crossings {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ 18) (hk₂ : k₂ ≤ 18)
    {lam E : ℝ}
    (hcross : toySpinHalfInteriorEnergy 19 1 k₁ 1 lam = E ∧
      toySpinHalfInteriorEnergy 19 1 k₂ (-1) lam = E) :
    toySpinHalfInteriorEnergy 19 1 (18 - k₂) 1 lam = -E ∧
      toySpinHalfInteriorEnergy 19 1 (18 - k₁) (-1) lam = -E := by
  have hcast1 : ((18 - k₁ : ℕ) : ℝ) = 18 - (k₁ : ℝ) := Nat.cast_sub hk₁
  have hcast2 : ((18 - k₂ : ℕ) : ℝ) = 18 - (k₂ : ℝ) := Nat.cast_sub hk₂
  have hrad1 :
      (((18 - k₁ + 1) * (19 - (18 - k₁)) : ℕ) : ℝ) = (((k₁ + 1) * (19 - k₁) : ℕ) : ℝ) := by
    have hnat : (18 - k₁ + 1) * (19 - (18 - k₁)) = (k₁ + 1) * (19 - k₁) := by
      have : 18 - k₁ + 1 = 19 - k₁ := by omega
      have : 19 - (18 - k₁) = k₁ + 1 := by omega
      rw [‹18 - k₁ + 1 = 19 - k₁›, ‹19 - (18 - k₁) = k₁ + 1›, Nat.mul_comm]
    exact_mod_cast hnat
  have hrad2 :
      (((18 - k₂ + 1) * (19 - (18 - k₂)) : ℕ) : ℝ) = (((k₂ + 1) * (19 - k₂) : ℕ) : ℝ) := by
    have hnat : (18 - k₂ + 1) * (19 - (18 - k₂)) = (k₂ + 1) * (19 - k₂) := by
      have : 18 - k₂ + 1 = 19 - k₂ := by omega
      have : 19 - (18 - k₂) = k₂ + 1 := by omega
      rw [‹18 - k₂ + 1 = 19 - k₂›, ‹19 - (18 - k₂) = k₂ + 1›, Nat.mul_comm]
    exact_mod_cast hnat
  rcases hcross with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · simp only [toySpinHalfInteriorEnergy] at h2 ⊢
    rw [hcast2, hrad2]
    linarith
  · simp only [toySpinHalfInteriorEnergy] at h1 ⊢
    rw [hcast1, hrad1]
    linarith

/-- Exact fourfold crossing at $\lambda = 1/3$ in the even-parity sector for $N = 19, \omega = 1$ at
$\delta = 0$ (Fig. 7 vertical dashed line at $\lambda = 1/3$): four simultaneous crossings occur at
energies $E = 10$, $E = 10/3$, $E = -10/3$, and $E = -10$. -/
theorem toy_N19_even_fourfold_crossing_at_one_third :
    (toySpinHalfExtremeEnergy 19 1 1 = 10 ∧
      toySpinHalfInteriorEnergy 19 1 17 1 (1 / 3) = 10) ∧
    (toySpinHalfInteriorEnergy 19 1 9 1 (1 / 3) = 10 / 3 ∧
      toySpinHalfInteriorEnergy 19 1 15 (-1) (1 / 3) = 10 / 3) ∧
    (toySpinHalfInteriorEnergy 19 1 9 (-1) (1 / 3) = -(10 / 3) ∧
      toySpinHalfInteriorEnergy 19 1 3 1 (1 / 3) = -(10 / 3)) ∧
    (toySpinHalfExtremeEnergy 19 1 (-1) = -10 ∧
      toySpinHalfInteriorEnergy 19 1 1 (-1) (1 / 3) = -10) := by
  have h36 : Real.sqrt 36 = 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h64 : Real.sqrt 64 = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h100 : Real.sqrt 100 = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [toySpinHalfExtremeEnergy]; norm_num
  · simp only [toySpinHalfInteriorEnergy]; norm_num; rw [h36]; norm_num
  · simp only [toySpinHalfInteriorEnergy]; norm_num; rw [h100]; norm_num
  · simp only [toySpinHalfInteriorEnergy]; norm_num; rw [h64]; norm_num
  · simp only [toySpinHalfInteriorEnergy]; norm_num; rw [h100]; norm_num
  · simp only [toySpinHalfInteriorEnergy]; norm_num; rw [h64]; norm_num
  · simp only [toySpinHalfExtremeEnergy]; norm_num
  · simp only [toySpinHalfInteriorEnergy]; norm_num; rw [h36]; norm_num

/-- Exact $E = 0$ onefold crossings in the even-parity sector ($K = k - 9$ even, i.e. odd $k$) for
$N = 19, \omega = 1$ at $\delta = 0$ (Fig. 7, three red bullets along $E = 0$ in $[0, 1]$):
$\lambda = 1/\sqrt{24}, 2/\sqrt{21}, 3/4$. -/
theorem toy_N19_even_zero_crossings :
    (toySpinHalfInteriorEnergy 19 1 7 1 (1 / Real.sqrt 24) = 0 ∧
      toySpinHalfInteriorEnergy 19 1 11 (-1) (1 / Real.sqrt 24) = 0) ∧
    (toySpinHalfInteriorEnergy 19 1 5 1 (2 / Real.sqrt 21) = 0 ∧
      toySpinHalfInteriorEnergy 19 1 13 (-1) (2 / Real.sqrt 21) = 0) ∧
    (toySpinHalfInteriorEnergy 19 1 3 1 (3 / 4) = 0 ∧
      toySpinHalfInteriorEnergy 19 1 15 (-1) (3 / 4) = 0) := by
  have h24 : Real.sqrt 24 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h21 : Real.sqrt 21 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h96 : Real.sqrt 96 = 2 * Real.sqrt 24 := by
    rw [show (96 : ℝ) = 2 ^ 2 * 24 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h84 : Real.sqrt 84 = 2 * Real.sqrt 21 := by
    rw [show (84 : ℝ) = 2 ^ 2 * 21 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h64 : Real.sqrt 64 = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [toySpinHalfInteriorEnergy]; norm_num; rw [h96]; field_simp [h24]; ring
  · simp only [toySpinHalfInteriorEnergy]; norm_num; rw [h96]; field_simp [h24]; ring
  · simp only [toySpinHalfInteriorEnergy]; norm_num; rw [h84]; field_simp [h21]; ring
  · simp only [toySpinHalfInteriorEnergy]; norm_num; rw [h84]; field_simp [h21]; ring
  · simp only [toySpinHalfInteriorEnergy]; norm_num; rw [h64]; norm_num
  · simp only [toySpinHalfInteriorEnergy]; norm_num; rw [h64]; norm_num

end ToyModelCrossings

end Papers.arxiv_2212_14804
