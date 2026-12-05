/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Gao, Nengkun Yu, "Sample optimal
   tomography of quantum Markov chains", arXiv:2209.02240, https://arxiv.org/abs/2209.02240,
   DOI: https://doi.org/10.1109/TIT.2025.3584694. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_02240.KeylTomography
public import Papers.arxiv_2209_02240.KeylVariance

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# O'Donnell–Wright Tomography Upper Bound (Lemma 2.3)

This module proves **Lemma 2.3 (O'Donnell–Wright 2016)** unconditionally under standard Lean
axioms: an `ε`-independent discretized unbiased Keyl measurement followed by Hilbert–Schmidt
projection onto the compact convex set of density matrices achieves `‖ρ̂ - ρ‖₁ < ε` with
probability at least `1 - 8 d² / (n ε²)` (hence `≥ 2/3` for `n ≥ 24 d² / ε²`), valid for all
`1 ≤ d`, `0 < ε`.

## Main definitions

* `Papers.arxiv_2209_02240.projectToDensityMatrix`: Hilbert–Schmidt projection of a `d × d`
  complex matrix onto the compact convex set of density matrices.

## Main results

* `Papers.arxiv_2209_02240.ow16_upper_markov`: Markov tail bound `1 - 8 d² / (n ε²)` for
  `d² ≤ n`.
* `Papers.arxiv_2209_02240.lemma_2_3_ow16_upper`: `ε`-independent protocol achieving trace
  error `< ε` with probability `≥ 2/3` whenever `24 d² / ε² ≤ n`.
-/

namespace Papers.arxiv_2209_02240

open Matrix ComplexOrder Cslib.Quantum TauCeti MeasureTheory
open scoped MatrixOrder BigOperators Kronecker ComplexConjugate InnerProductSpace

public section

/-! ### Hilbert–Schmidt projection onto density matrices and Lemma 2.3 (OW16) -/

section OW16Upper

/-- Linear isometric equivalence identifying `Matrix (Fin d) (Fin d) ℂ` with
`EuclideanSpace ℂ (Fin d × Fin d)`. -/
private def matToEuc {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    EuclideanSpace ℂ (Fin d × Fin d) :=
  WithLp.toLp 2 fun p : Fin d × Fin d => M p.1 p.2

/-- Inverse identification `EuclideanSpace ℂ (Fin d × Fin d) → Matrix (Fin d) (Fin d) ℂ`. -/
private def eucToMat {d : ℕ} (v : EuclideanSpace ℂ (Fin d × Fin d)) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => v (i, j)

private theorem norm_matToEuc {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    ‖matToEuc M‖ = hilbertSchmidtNorm M := by
  have hsq : ‖matToEuc M‖ ^ 2 = hilbertSchmidtNorm M ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, hilbertSchmidtNorm_sq_eq_sum]
    rfl
  nlinarith [norm_nonneg (matToEuc M), hilbertSchmidtNorm_nonneg M]

private theorem densityMatrix_set_convex {d : ℕ} :
    Convex ℝ {v : EuclideanSpace ℂ (Fin d × Fin d) | IsDensityMatrix (eucToMat v)} := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  have heq : eucToMat (a • v₁ + b • v₂) = a • eucToMat v₁ + b • eucToMat v₂ := by
    ext i j; simp [eucToMat, Complex.real_smul]
  rw [Set.mem_ofPred_eq, heq]
  refine ⟨(hv₁.posSemidef.smul ha).add (hv₂.posSemidef.smul hb), ?_⟩
  simp only [trace_add, trace_smul, hv₁.trace_eq_one, hv₂.trace_eq_one, Complex.real_smul, mul_one]
  exact_mod_cast hab

private theorem densityMatrix_set_isClosed {d : ℕ} :
    IsClosed {v : EuclideanSpace ℂ (Fin d × Fin d) | IsDensityMatrix (eucToMat v)} := by
  have hEq : {v : EuclideanSpace ℂ (Fin d × Fin d) | IsDensityMatrix (eucToMat v)} =
      ((⋂ i : Fin d, ⋂ j : Fin d,
          {v : EuclideanSpace ℂ (Fin d × Fin d) | star (v (j, i)) = v (i, j)}) ∩
        (⋂ x : Fin d → ℂ,
          {v : EuclideanSpace ℂ (Fin d × Fin d) |
            0 ≤ (star x ⬝ᵥ eucToMat v *ᵥ x).re ∧ 0 = (star x ⬝ᵥ eucToMat v *ᵥ x).im})) ∩
      {v : EuclideanSpace ℂ (Fin d × Fin d) | (eucToMat v).trace = 1} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro hv
      refine ⟨⟨fun i j => congrFun (congrFun hv.posSemidef.isHermitian.eq i) j,
        fun x => Complex.nonneg_iff.mp
          ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hv.posSemidef).2 x)⟩, hv.trace_eq_one⟩
    · rintro ⟨⟨hH, hpos⟩, htr⟩
      refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x =>
        Complex.nonneg_iff.mpr (hpos x)⟩, htr⟩
      ext i j; exact hH i j
  rw [hEq]
  have hc_coord : ∀ p : Fin d × Fin d,
      Continuous fun v : EuclideanSpace ℂ (Fin d × Fin d) => v p := fun p =>
    (EuclideanSpace.proj p).continuous
  refine ((isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq (continuous_star.comp (hc_coord (j, i))) (hc_coord (i, j))).inter
      (isClosed_iInter fun x => ?_)).inter ?_
  · have hc_dot : Continuous fun v : EuclideanSpace ℂ (Fin d × Fin d) =>
        star x ⬝ᵥ eucToMat v *ᵥ x := by
      have heq : (fun v : EuclideanSpace ℂ (Fin d × Fin d) => star x ⬝ᵥ eucToMat v *ᵥ x) =
          fun v => ∑ i : Fin d, ∑ j : Fin d, star (x i) * (v (i, j) * x j) := by
        funext v; simp [dotProduct, Matrix.mulVec, eucToMat, Finset.mul_sum]
      rw [heq]
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((hc_coord (i, j)).mul continuous_const)
    exact (isClosed_le continuous_const (Complex.continuous_re.comp hc_dot)).inter
      (isClosed_eq continuous_const (Complex.continuous_im.comp hc_dot))
  · have hc_tr : Continuous fun v : EuclideanSpace ℂ (Fin d × Fin d) => (eucToMat v).trace := by
      have heq : (fun v : EuclideanSpace ℂ (Fin d × Fin d) => (eucToMat v).trace) =
          fun v => ∑ i : Fin d, v (i, i) := by
        funext v; simp [Matrix.trace, Matrix.diag_apply, eucToMat]
      rw [heq]
      exact continuous_finsetSum _ fun i _ => hc_coord (i, i)
    exact isClosed_eq hc_tr continuous_const

/-- Existence of a Hilbert–Schmidt projection onto the density matrices on `Fin d`. -/
private theorem exists_densityMatrix_projection {d : ℕ} (hd : 1 ≤ d)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    ∃ ρ₀ : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix ρ₀ ∧
      ∀ {ρ : Matrix (Fin d) (Fin d) ℂ}, IsDensityMatrix ρ →
        hilbertSchmidtNorm (ρ₀ - ρ) ≤ hilbertSchmidtNorm (M - ρ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let K : Set (EuclideanSpace ℂ (Fin d × Fin d)) := {v | IsDensityMatrix (eucToMat v)}
  have hK_ne : K.Nonempty := ⟨matToEuc (maximallyMixed (Fin d)), by
    change IsDensityMatrix (eucToMat (matToEuc (maximallyMixed (Fin d))))
    have heq : eucToMat (matToEuc (maximallyMixed (Fin d))) = maximallyMixed (Fin d) := by
      ext i j; rfl
    rw [heq]; exact isDensityMatrix_maximallyMixed (Fin d)⟩
  have hK_comp : IsComplete K := densityMatrix_set_isClosed.isComplete
  have hK_conv : Convex ℝ K := densityMatrix_set_convex
  obtain ⟨v, hvK, hv_min⟩ := exists_norm_eq_iInf_of_complete_convex hK_ne hK_comp hK_conv
    (matToEuc M)
  refine ⟨eucToMat v, hvK, fun {ρ} hρ => ?_⟩
  have hinner := (norm_eq_iInf_iff_real_inner_le_zero hK_conv hvK).mp hv_min (matToEuc ρ) (by
    change IsDensityMatrix (eucToMat (matToEuc ρ))
    have : eucToMat (matToEuc ρ) = ρ := by ext i j; rfl
    rwa [this])
  have hsub_sq : ‖v - matToEuc ρ‖ ^ 2 ≤ ‖matToEuc M - matToEuc ρ‖ ^ 2 := by
    have hexp : matToEuc M - matToEuc ρ = (matToEuc M - v) - (matToEuc ρ - v) := by abel
    rw [hexp, norm_sub_sq_real (matToEuc M - v) (matToEuc ρ - v), norm_sub_rev v (matToEuc ρ)]
    nlinarith [sq_nonneg ‖matToEuc M - v‖]
  have hle : ‖v - matToEuc ρ‖ ≤ ‖matToEuc M - matToEuc ρ‖ :=
    by nlinarith [norm_nonneg (v - matToEuc ρ), norm_nonneg (matToEuc M - matToEuc ρ)]
  have hL : matToEuc (eucToMat v - ρ) = v - matToEuc ρ := by ext ⟨i, j⟩; rfl
  have hR : matToEuc (M - ρ) = matToEuc M - matToEuc ρ := by ext ⟨i, j⟩; rfl
  rw [← norm_matToEuc, ← norm_matToEuc, hL, hR]
  exact hle

/-- Hilbert–Schmidt projection of a matrix `M` onto the set of `d × d` density matrices. -/
noncomputable def projectToDensityMatrix {d : ℕ} (hd : 1 ≤ d)
    (M : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Classical.choose (exists_densityMatrix_projection hd M)

/-- `projectToDensityMatrix hd M` is always a density matrix. -/
theorem isDensityMatrix_projectToDensityMatrix {d : ℕ} (hd : 1 ≤ d)
    (M : Matrix (Fin d) (Fin d) ℂ) : IsDensityMatrix (projectToDensityMatrix hd M) :=
  (Classical.choose_spec (exists_densityMatrix_projection hd M)).1

/-- Hilbert–Schmidt contraction property of `projectToDensityMatrix`:
`‖projectToDensityMatrix hd M - ρ‖₂ ≤ ‖M - ρ‖₂` for every density matrix `ρ`. -/
theorem hilbertSchmidtNorm_projectToDensityMatrix_sub_le {d : ℕ} (hd : 1 ≤ d)
    (M : Matrix (Fin d) (Fin d) ℂ) {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    hilbertSchmidtNorm (projectToDensityMatrix hd M - ρ) ≤ hilbertSchmidtNorm (M - ρ) :=
  (Classical.choose_spec (exists_densityMatrix_projection hd M)).2 hρ

/-- **O'Donnell–Wright Markov tail bound (ε-independent protocol)**:
for every `1 ≤ d` and `n ≥ d²`, there exists a single tomography protocol `P` on `n` copies
(independent of `ε`) such that for every density matrix `ρ` on `Fin d` and every `ε > 0`,
`Pr[‖ρ̂ - ρ‖₁ < ε] ≥ 1 - 8 d² / (n ε²)`. -/
theorem ow16_upper_markov (n d : ℕ) (hd : 1 ≤ d) (hn : d ^ 2 ≤ n) :
    ∃ P : TomographyProtocol (Fin d) n,
      ∀ {ρ : Matrix (Fin d) (Fin d) ℂ}, IsDensityMatrix ρ →
      ∀ {ε : ℝ}, 0 < ε →
        1 - 8 * (d : ℝ) ^ 2 / ((n : ℝ) * ε ^ 2) ≤
          P.successProb ρ (fun σ => (σ - ρ).traceNorm < ε) := by
  have hn1 : 1 ≤ n := by nlinarith
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
  have : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := ⟨rfl⟩
  have hmeas_eq := unitaryHaarProb_eq d
  let η : ℝ := 1 / (4 * (n : ℝ))
  have hη_pos : 0 < η := by positivity
  obtain ⟨m, centers, cells, hmeas, hdisj, hcover, hrad⟩ :=
    exists_unitary_borel_partition d hη_pos
  let M := keylPartitionPOVM n d m cells hmeas hdisj hcover
  let P : TomographyProtocol (Fin d) n :=
    { Outcome := {μ : n.Partition // μ.parts.card ≤ d} × Fin m
      fintypeOutcome := inferInstance
      povm := M
      estimate := fun p => projectToDensityMatrix hd (keylUnbiasedEst n d p.1.1 (centers p.2))
      estimate_isDensity := fun p => isDensityMatrix_projectToDensityMatrix hd _ }
  refine ⟨P, ?_⟩
  intro ρ hρ ε hε
  -- Bound ‖M̂(μ, U_k) - M̂(μ, V)‖₂ ≤ √d / n for V ∈ cells k
  have hcell_lip : ∀ (μ : {μ : n.Partition // μ.parts.card ≤ d}) (k : Fin m),
      ∀ V ∈ cells k,
        hilbertSchmidtNorm (keylUnbiasedEst n d μ.1 (centers k) -
          keylUnbiasedEst n d μ.1 V) ^ 2 ≤ (d : ℝ) / (n : ℝ) ^ 2 := by
    intro μ k V hVk
    set D : Matrix (Fin d) (Fin d) ℂ := ((n : ℂ)⁻¹) • keylUnbiasedDiag d μ.1
    have hD_hs : hilbertSchmidtNorm D ≤ 2 * Real.sqrt (d : ℝ) := by
      have hsq : hilbertSchmidtNorm D ^ 2 ≤ 4 * (d : ℝ) := by
        rw [hilbertSchmidtNorm_sq_eq_sum]
        have hdiag : ∀ i : Fin d, ∑ j : Fin d, ‖D i j‖ ^ 2 =
            (((partRowLen μ.1 i : ℝ) + (d : ℝ) - 1 - 2 * (i.1 : ℝ)) / (n : ℝ)) ^ 2 := fun i => by
          rw [Finset.sum_eq_single i]
          · simp only [D, Matrix.smul_apply, keylUnbiasedDiag_eq, Matrix.diagonal_apply_eq,
              smul_eq_mul]
            have hreal : (n : ℂ)⁻¹ * ((partRowLen μ.1 i : ℂ) + (d : ℂ) - 1 - 2 * (i.1 : ℂ)) =
                ((((partRowLen μ.1 i : ℝ) + (d : ℝ) - 1 - 2 * (i.1 : ℝ)) / (n : ℝ) : ℝ) : ℂ) := by
              push_cast; ring
            rw [hreal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          · intro j _ hji; simp [D, keylUnbiasedDiag_eq, Ne.symm hji]
          · simp
        simp_rw [hdiag]
        have hterm_le : ∀ i : Fin d,
            (((partRowLen μ.1 i : ℝ) + (d : ℝ) - 1 - 2 * (i.1 : ℝ)) / (n : ℝ)) ^ 2 ≤ 4 :=
              fun i => by
          have hμi : (partRowLen μ.1 i : ℝ) ≤ (n : ℝ) := by
            have h1 := Finset.single_le_sum (f := fun r : Fin d => partRowLen μ.1 r)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            rw [sum_partRowLen_eq μ.1 μ.2] at h1; exact_mod_cast h1
          have hi_lt : (i.1 : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast i.2
          have hd_le_n : (d : ℝ) ≤ (n : ℝ) := by
            have : d ≤ n := by nlinarith
            exact_mod_cast this
          have habs :
              |((partRowLen μ.1 i : ℝ) + (d : ℝ) - 1 - 2 * (i.1 : ℝ)) / (n : ℝ)| ≤ 2 := by
            rw [abs_div, abs_of_pos (show (0 : ℝ) < (n : ℝ) by positivity),
              div_le_iff₀ (show (0 : ℝ) < (n : ℝ) by positivity), abs_le]
            constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (partRowLen μ.1 i),
              Nat.cast_nonneg (α := ℝ) i.1]
          nlinarith [sq_abs (((partRowLen μ.1 i : ℝ) + (d : ℝ) - 1 - 2 * (i.1 : ℝ)) / (n : ℝ)),
            abs_nonneg (((partRowLen μ.1 i : ℝ) + (d : ℝ) - 1 - 2 * (i.1 : ℝ)) / (n : ℝ))]
        calc ∑ i : Fin d, (((partRowLen μ.1 i : ℝ) + (d : ℝ) - 1 - 2 * (i.1 : ℝ)) / (n : ℝ)) ^ 2
            ≤ ∑ _i : Fin d, (4 : ℝ) := Finset.sum_le_sum fun i _ => hterm_le i
          _ = 4 * (d : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have h2sq : (2 * Real.sqrt (d : ℝ)) ^ 2 = 4 * (d : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; norm_num
      nlinarith [hilbertSchmidtNorm_nonneg D, Real.sqrt_nonneg (d : ℝ)]
    have hdiff_eq : keylUnbiasedEst n d μ.1 (centers k) - keylUnbiasedEst n d μ.1 V =
        (centers k : Matrix (Fin d) (Fin d) ℂ) * D * (centers k : Matrix (Fin d) (Fin d) ℂ)ᴴ -
        (V : Matrix (Fin d) (Fin d) ℂ) * D * (V : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
      simp only [keylUnbiasedEst_eq, D, Matrix.mul_smul, Matrix.smul_mul]
    have h1 := hilbertSchmidtNorm_unitary_conj_sub_le D (centers k) V
    rw [← hdiff_eq] at h1
    have hrad' : hilbertSchmidtNorm ((centers k : Matrix (Fin d) (Fin d) ℂ) -
        (V : Matrix (Fin d) (Fin d) ℂ)) < η := by
      have hneg : (centers k : Matrix (Fin d) (Fin d) ℂ) - (V : Matrix (Fin d) (Fin d) ℂ) =
          -((V : Matrix (Fin d) (Fin d) ℂ) - (centers k : Matrix (Fin d) (Fin d) ℂ)) := by abel
      rw [hneg, hilbertSchmidtNorm_neg]
      exact hrad k V hVk
    have hlin : hilbertSchmidtNorm (keylUnbiasedEst n d μ.1 (centers k) -
        keylUnbiasedEst n d μ.1 V) ≤ Real.sqrt (d : ℝ) / (n : ℝ) := by
      have hprod : 2 * (2 * Real.sqrt (d : ℝ)) * η = Real.sqrt (d : ℝ) / (n : ℝ) := by
        dsimp only [η]; field_simp [(show (n : ℝ) ≠ 0 by positivity)]; ring
      calc hilbertSchmidtNorm (keylUnbiasedEst n d μ.1 (centers k) - keylUnbiasedEst n d μ.1 V)
          ≤ 2 * hilbertSchmidtNorm D *
              hilbertSchmidtNorm ((centers k : Matrix (Fin d) (Fin d) ℂ) -
                (V : Matrix (Fin d) (Fin d) ℂ)) := h1
        _ ≤ 2 * (2 * Real.sqrt (d : ℝ)) * η := by
            have h2 := mul_le_mul hD_hs hrad'.le (hilbertSchmidtNorm_nonneg _)
              (by positivity)
            linarith
        _ = Real.sqrt (d : ℝ) / (n : ℝ) := hprod
    have hsq := pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) hlin 2
    rwa [div_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at hsq
  -- Expected squared Hilbert–Schmidt error ≤ 8 d / n
  have hexp_hs : ∑ p : {μ : n.Partition // μ.parts.card ≤ d} × Fin m,
        hilbertSchmidtNorm (P.estimate p - ρ) ^ 2 * M.densityProb (tensorPowerState n ρ) p ≤
      8 * (d : ℝ) / (n : ℝ) := by
    have hterm_le : ∀ (μ : {μ : n.Partition // μ.parts.card ≤ d}) (k : Fin m),
        hilbertSchmidtNorm (P.estimate (μ, k) -
          ρ) ^ 2 * M.densityProb (tensorPowerState n ρ) (μ, k) ≤
        ∫ V in cells k,
          (2 * hilbertSchmidtNorm (keylUnbiasedEst n d μ.1 V - ρ) ^ 2 +
            2 * ((d : ℝ) / (n : ℝ) ^ 2)) *
          (keylDensity n d μ.1 μ.2 V * tensorPowerState n ρ).trace.re ∂(unitaryHaarProb d) := by
      intro μ k
      rw [keylPartitionPOVM_densityProb, ← MeasureTheory.integral_const_mul]
      have hprob_nn : ∀ V, 0 ≤ (keylDensity n d μ.1 μ.2 V * tensorPowerState n ρ).trace.re :=
        fun V => (Complex.nonneg_iff.mp ((posSemidef_keylDensity n d μ.1 μ.2 V).trace_mul_nonneg
          (isDensityMatrix_tensorPowerState n hρ).posSemidef)).1
      have hc_prob : Continuous fun V =>
          (keylDensity n d μ.1 μ.2 V * tensorPowerState n ρ).trace.re :=
        Complex.continuous_re.comp (continuous_finsetSum _ fun x _ =>
          continuous_finsetSum _ fun y _ =>
            ((continuous_apply y).comp ((continuous_apply x).comp
              (continuous_keylDensity n d μ.1 μ.2))).mul continuous_const)
      have hc_hs : Continuous fun V => hilbertSchmidtNorm (keylUnbiasedEst n d μ.1 V - ρ) ^ 2 := by
        have heq : (fun V => hilbertSchmidtNorm (keylUnbiasedEst n d μ.1 V - ρ) ^ 2) =
            fun V => ∑ i : Fin d, ∑ j : Fin d, ‖keylUnbiasedEst n d μ.1 V i j - ρ i j‖ ^ 2 := by
          funext V; rw [hilbertSchmidtNorm_sq_eq_sum]; rfl
        rw [heq]
        exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          ((((continuous_apply j).comp ((continuous_apply i).comp
            (continuous_keylUnbiasedEst n d μ.1))).sub continuous_const).norm).pow 2
      have hint_L : IntegrableOn (fun V => hilbertSchmidtNorm (P.estimate (μ, k) - ρ) ^ 2 *
          (keylDensity n d μ.1 μ.2 V * tensorPowerState n ρ).trace.re)
          (cells k) (unitaryHaarProb d) := by
        rw [hmeas_eq]
        exact ((continuous_const.mul hc_prob).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integrableOn
      have hint_R : IntegrableOn (fun V =>
          (2 * hilbertSchmidtNorm (keylUnbiasedEst n d μ.1 V - ρ) ^ 2 +
            2 * ((d : ℝ) / (n : ℝ) ^ 2)) *
          (keylDensity n d μ.1 μ.2 V * tensorPowerState n ρ).trace.re)
          (cells k) (unitaryHaarProb d) := by
        rw [hmeas_eq]
        exact ((((continuous_const.mul hc_hs).add continuous_const).mul
          hc_prob).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integrableOn
      refine MeasureTheory.setIntegral_mono_on hint_L hint_R (hmeas k) fun V hVk => ?_
      refine mul_le_mul_of_nonneg_right ?_ (hprob_nn V)
      have hproj := hilbertSchmidtNorm_projectToDensityMatrix_sub_le hd
        (keylUnbiasedEst n d μ.1 (centers k)) hρ
      have htri : hilbertSchmidtNorm (keylUnbiasedEst n d μ.1 (centers k) - ρ) ≤
          hilbertSchmidtNorm (keylUnbiasedEst n d μ.1 V - ρ) +
          hilbertSchmidtNorm (keylUnbiasedEst n d μ.1 (centers k) - keylUnbiasedEst n d μ.1 V) := by
        have hsp : keylUnbiasedEst n d μ.1 (centers k) - ρ =
            (keylUnbiasedEst n d μ.1 V - ρ) +
            (keylUnbiasedEst n d μ.1 (centers k) - keylUnbiasedEst n d μ.1 V) := by abel
        rw [hsp]; exact hilbertSchmidtNorm_add_le _ _
      have hsq1 : hilbertSchmidtNorm (P.estimate (μ, k) - ρ) ^ 2 ≤
          (hilbertSchmidtNorm (keylUnbiasedEst n d μ.1 V - ρ) +
            hilbertSchmidtNorm (keylUnbiasedEst n d μ.1 (centers k) -
              keylUnbiasedEst n d μ.1 V)) ^ 2 :=
        pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) (hproj.trans htri) 2
      have hlip := hcell_lip μ k V hVk
      nlinarith [sq_nonneg (hilbertSchmidtNorm (keylUnbiasedEst n d μ.1 V - ρ) -
        hilbertSchmidtNorm (keylUnbiasedEst n d μ.1 (centers k) - keylUnbiasedEst n d μ.1 V))]
    have hsum_cells : ∀ μ : {μ : n.Partition // μ.parts.card ≤ d},
        (∑ k : Fin m, ∫ V in cells k,
          (2 * hilbertSchmidtNorm (keylUnbiasedEst n d μ.1 V - ρ) ^ 2 +
            2 * ((d : ℝ) / (n : ℝ) ^ 2)) *
          (keylDensity n d μ.1 μ.2 V * tensorPowerState n ρ).trace.re ∂(unitaryHaarProb d)) =
        2 * (∫ V : Matrix.unitaryGroup (Fin d) ℂ,
          hilbertSchmidtNorm (keylUnbiasedEst n d μ.1 V - ρ) ^ 2 *
          (keylDensity n d μ.1 μ.2 V * tensorPowerState n ρ).trace.re ∂(unitaryHaarProb d)) +
        (2 * ((d : ℝ) / (n : ℝ) ^ 2)) *
          (youngProj n d μ.1 * tensorPowerState n ρ).trace.re := by
      intro μ
      have hc_prob : Continuous fun V =>
          (keylDensity n d μ.1 μ.2 V * tensorPowerState n ρ).trace.re :=
        Complex.continuous_re.comp (continuous_finsetSum _ fun x _ =>
          continuous_finsetSum _ fun y _ =>
            ((continuous_apply y).comp ((continuous_apply x).comp
              (continuous_keylDensity n d μ.1 μ.2))).mul continuous_const)
      have hc_hs : Continuous fun V => hilbertSchmidtNorm (keylUnbiasedEst n d μ.1 V - ρ) ^ 2 := by
        have heq : (fun V => hilbertSchmidtNorm (keylUnbiasedEst n d μ.1 V - ρ) ^ 2) =
            fun V => ∑ i : Fin d, ∑ j : Fin d, ‖keylUnbiasedEst n d μ.1 V i j - ρ i j‖ ^ 2 := by
          funext V; rw [hilbertSchmidtNorm_sq_eq_sum]; rfl
        rw [heq]
        exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          ((((continuous_apply j).comp ((continuous_apply i).comp
            (continuous_keylUnbiasedEst n d μ.1))).sub continuous_const).norm).pow 2
      have hint1 : Integrable (fun V => hilbertSchmidtNorm (keylUnbiasedEst n d μ.1 V - ρ) ^ 2 *
          (keylDensity n d μ.1 μ.2 V * tensorPowerState n ρ).trace.re) (unitaryHaarProb d) := by
        rw [hmeas_eq]
        exact (hc_hs.mul hc_prob).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun V =>
          (keylDensity n d μ.1 μ.2 V * tensorPowerState n ρ).trace.re) (unitaryHaarProb d) := by
        rw [hmeas_eq]
        exact hc_prob.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_all : ∀ k ∈ (Finset.univ : Finset (Fin m)), IntegrableOn (fun V =>
          (2 * hilbertSchmidtNorm (keylUnbiasedEst n d μ.1 V - ρ) ^ 2 +
            2 * ((d : ℝ) / (n : ℝ) ^ 2)) *
          (keylDensity n d μ.1 μ.2 V * tensorPowerState n ρ).trace.re)
          (cells k) (unitaryHaarProb d) := fun k _ => by
        rw [hmeas_eq]
        exact ((((continuous_const.mul hc_hs).add continuous_const).mul
          hc_prob).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integrableOn
      rw [← MeasureTheory.integral_biUnion_finset Finset.univ (fun k _ => hmeas k) hdisj hint_all,
        hcover, MeasureTheory.setIntegral_univ]
      have hpt : ∀ V : Matrix.unitaryGroup (Fin d) ℂ,
          (2 * hilbertSchmidtNorm (keylUnbiasedEst n d μ.1 V - ρ) ^ 2 +
            2 * ((d : ℝ) / (n : ℝ) ^ 2)) *
            (keylDensity n d μ.1 μ.2 V * tensorPowerState n ρ).trace.re =
          2 * (hilbertSchmidtNorm (keylUnbiasedEst n d μ.1 V - ρ) ^ 2 *
            (keylDensity n d μ.1 μ.2 V * tensorPowerState n ρ).trace.re) +
          (2 * ((d : ℝ) / (n : ℝ) ^ 2)) *
            (keylDensity n d μ.1 μ.2 V * tensorPowerState n ρ).trace.re := fun V => by ring
      simp_rw [hpt]
      have hadd := MeasureTheory.integral_add (hint1.const_mul 2)
        (hint2.const_mul (2 * ((d : ℝ) / (n : ℝ) ^ 2)))
      have hprob_eq : (∫ V : Matrix.unitaryGroup (Fin d) ℂ,
            (keylDensity n d μ.1 μ.2 V * tensorPowerState n ρ).trace.re ∂(unitaryHaarProb d)) =
          (youngProj n d μ.1 * tensorPowerState n ρ).trace.re := by
        have hint_kd : ∀ x y, Integrable (fun V => keylDensity n d μ.1 μ.2 V x y)
            (unitaryHaarProb d) := fun x y => by
          rw [hmeas_eq]
          exact ((continuous_apply y).comp ((continuous_apply x).comp
            (continuous_keylDensity n d μ.1 μ.2))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hint_tr : Integrable (fun V =>
            (keylDensity n d μ.1 μ.2 V * tensorPowerState n ρ).trace) (unitaryHaarProb d) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
          exact MeasureTheory.integrable_finsetSum _ fun x _ =>
            MeasureTheory.integrable_finsetSum _ fun y _ => (hint_kd x y).mul_const _
        have hre : (∫ V, (keylDensity n d μ.1 μ.2 V * tensorPowerState n ρ).trace.re
              ∂(unitaryHaarProb d)) =
            (∫ V, (keylDensity n d μ.1 μ.2 V * tensorPowerState n ρ).trace
              ∂(unitaryHaarProb d)).re := by
          simpa [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hint_tr
        rw [hre]
        congr 1
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        rw [MeasureTheory.integral_finsetSum _ fun x _ =>
          MeasureTheory.integrable_finsetSum _ fun y _ => (hint_kd x y).mul_const _]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [MeasureTheory.integral_finsetSum _ fun y _ => (hint_kd x y).mul_const _]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [MeasureTheory.integral_mul_const, ← keylOp_eq_youngProj n d μ.1 μ.2, keylOp_apply]
      rw [hadd, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hprob_eq]
    have hsum_prob : ∑ μ : {μ : n.Partition // μ.parts.card ≤ d},
        (youngProj n d μ.1 * tensorPowerState n ρ).trace.re = 1 := by
      rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, sum_youngProj_subtype_eq_one,
        Matrix.one_mul, (isDensityMatrix_tensorPowerState n hρ).trace_eq_one, Complex.one_re]
    have hvar := keyl_unbiased_variance_le_three_mul hd hn hρ
    calc ∑ p : {μ : n.Partition // μ.parts.card ≤ d} × Fin m,
            hilbertSchmidtNorm (P.estimate p - ρ) ^ 2 * M.densityProb (tensorPowerState n ρ) p
        = ∑ μ, ∑ k, hilbertSchmidtNorm (P.estimate (μ, k) - ρ) ^ 2 *
            M.densityProb (tensorPowerState n ρ) (μ, k) := Fintype.sum_prod_type _
      _ ≤ ∑ μ, ∑ k, ∫ V in cells k,
            (2 * hilbertSchmidtNorm (keylUnbiasedEst n d μ.1 V - ρ) ^ 2 +
              2 * ((d : ℝ) / (n : ℝ) ^ 2)) *
            (keylDensity n d μ.1 μ.2 V * tensorPowerState n ρ).trace.re ∂(unitaryHaarProb d) :=
          Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun k _ => hterm_le μ k
      _ = 2 * (∑ μ : {μ : n.Partition // μ.parts.card ≤ d},
            ∫ V : Matrix.unitaryGroup (Fin d) ℂ,
              hilbertSchmidtNorm (keylUnbiasedEst n d μ.1 V - ρ) ^ 2 *
              (keylDensity n d μ.1 μ.2 V * tensorPowerState n ρ).trace.re ∂(unitaryHaarProb d)) +
          (2 * ((d : ℝ) / (n : ℝ) ^ 2)) * 1 := by
          simp_rw [hsum_cells, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_prob]
      _ ≤ 2 * (3 * (d : ℝ) / (n : ℝ)) + 2 * ((d : ℝ) / (n : ℝ) ^ 2) := by linarith
      _ ≤ 8 * (d : ℝ) / (n : ℝ) := by
          have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          have h2 : (d : ℝ) / (n : ℝ) ^ 2 ≤ (d : ℝ) / (n : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [show (0 : ℝ) ≤ (d : ℝ) * (n : ℝ) by positivity]
          have h8 : 2 * (3 * (d : ℝ) / (n : ℝ)) + 2 * ((d : ℝ) / (n : ℝ)) =
              8 * (d : ℝ) / (n : ℝ) := by ring
          linarith
  -- Apply ‖σ - ρ‖₁² ≤ d ‖σ - ρ‖₂² and Markov's inequality
  have hsum_all : ∑ p : {μ : n.Partition // μ.parts.card ≤ d} × Fin m,
      M.densityProb (tensorPowerState n ρ) p = 1 := by
    rw [M.sum_densityProb (tensorPowerState n ρ),
      (isDensityMatrix_tensorPowerState n hρ).trace_eq_one, Complex.one_re]
  have hsucc_eq : P.successProb ρ (fun σ => (σ - ρ).traceNorm < ε) =
      1 - ∑ p : {μ : n.Partition // μ.parts.card ≤ d} × Fin m,
        if ε ≤ (P.estimate p - ρ).traceNorm then
          M.densityProb (tensorPowerState n ρ) p
        else 0 := by
    classical
    rw [TomographyProtocol.successProb_eq]
    dsimp only [P]
    have hpart : ∀ p : {μ : n.Partition // μ.parts.card ≤ d} × Fin m,
        (if (P.estimate p - ρ).traceNorm < ε then M.densityProb (tensorPowerState n ρ) p else 0) +
        (if ε ≤ (P.estimate p - ρ).traceNorm then M.densityProb (tensorPowerState n ρ) p else 0) =
        M.densityProb (tensorPowerState n ρ) p := fun p => by
      by_cases h : (P.estimate p - ρ).traceNorm < ε
      · simp [h, not_le.mpr h]
      · simp [h, le_of_not_gt h]
    have htot : (∑ p, if (P.estimate p - ρ).traceNorm < ε then
            M.densityProb (tensorPowerState n ρ) p else 0) +
          (∑ p, if ε ≤ (P.estimate p - ρ).traceNorm then
            M.densityProb (tensorPowerState n ρ) p else 0) = 1 := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun p _ => hpart p, hsum_all]
    linarith
  rw [hsucc_eq]
  have hmarkov : ε ^ 2 * ∑ p : {μ : n.Partition // μ.parts.card ≤ d} × Fin m,
        (if ε ≤ (P.estimate p - ρ).traceNorm then M.densityProb (tensorPowerState n ρ) p else 0) ≤
      8 * (d : ℝ) ^ 2 / (n : ℝ) := by
    rw [Finset.mul_sum]
    calc ∑ p, ε ^ 2 * (if ε ≤ (P.estimate p - ρ).traceNorm then
            M.densityProb (tensorPowerState n ρ) p else 0)
        ≤ ∑ p, (d : ℝ) * hilbertSchmidtNorm (P.estimate p - ρ) ^ 2 *
            M.densityProb (tensorPowerState n ρ) p := by
          refine Finset.sum_le_sum fun p _ => ?_
          have hp_nn : 0 ≤ M.densityProb (tensorPowerState n ρ) p :=
            POVM.densityProb_nonneg M (isDensityMatrix_tensorPowerState n hρ).posSemidef p
          split_ifs with hge
          · have h1 := traceNorm_le_sqrt_card_mul_hilbertSchmidtNorm (P.estimate p - ρ)
            simp only [Fintype.card_fin] at h1
            have hsq : ε ^ 2 ≤ (d : ℝ) * hilbertSchmidtNorm (P.estimate p - ρ) ^ 2 := by
              have h2 := pow_le_pow_left₀ hε.le (hge.trans h1) 2
              rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at h2
            exact mul_le_mul_of_nonneg_right hsq hp_nn
          · rw [mul_zero]; positivity
      _ = (d : ℝ) * ∑ p, hilbertSchmidtNorm (P.estimate p - ρ) ^ 2 *
            M.densityProb (tensorPowerState n ρ) p := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ (d : ℝ) * (8 * (d : ℝ) / (n : ℝ)) := by gcongr
      _ = 8 * (d : ℝ) ^ 2 / (n : ℝ) := by ring
  have hfail_le : (∑ p : {μ : n.Partition // μ.parts.card ≤ d} × Fin m,
        if ε ≤ (P.estimate p - ρ).traceNorm then M.densityProb (tensorPowerState n ρ) p else 0) ≤
      8 * (d : ℝ) ^ 2 / ((n : ℝ) * ε ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have : (∑ p : {μ : n.Partition // μ.parts.card ≤ d} × Fin m,
          if ε ≤ (P.estimate p - ρ).traceNorm then M.densityProb (tensorPowerState n ρ) p else 0) *
        ((n : ℝ) * ε ^ 2) =
        (n : ℝ) * (ε ^ 2 * ∑ p : {μ : n.Partition // μ.parts.card ≤ d} × Fin m,
          if ε ≤ (P.estimate p - ρ).traceNorm then M.densityProb (tensorPowerState n ρ) p else 0) :=
      by ring
    rw [this]
    have hmul := mul_le_mul_of_nonneg_left hmarkov (Nat.cast_nonneg n)
    rwa [mul_div_cancel₀ _ (show (n : ℝ) ≠ 0 by positivity)] at hmul
  linarith

/-- **Lemma 2.3 (O'Donnell–Wright 2016)** (`main.tex` L487–490):
for every `1 ≤ d` and `n : ℕ`, there exists an `ε`-independent tomography protocol `P` on `n`
copies such that for every `ε > 0` with `24 d² / ε² ≤ n` and every density matrix `ρ` on `Fin d`,
`Pr[‖ρ̂ - ρ‖₁ < ε] ≥ 2 / 3`. -/
theorem lemma_2_3_ow16_upper (n d : ℕ) (hd : 1 ≤ d) :
    ∃ P : TomographyProtocol (Fin d) n,
      ∀ {ε : ℝ}, 0 < ε → 24 * (d : ℝ) ^ 2 / ε ^ 2 ≤ (n : ℝ) →
      ∀ {ρ : Matrix (Fin d) (Fin d) ℂ}, IsDensityMatrix ρ →
        (2 : ℝ) / 3 ≤ P.successProb ρ (fun σ => (σ - ρ).traceNorm < ε) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  by_cases hn : d ^ 2 ≤ n
  · obtain ⟨P, hP⟩ := ow16_upper_markov n d hd hn
    refine ⟨P, fun {ε} hε hne {ρ} hρ => ?_⟩
    have h1 := hP hρ hε
    have h2 : 8 * (d : ℝ) ^ 2 / ((n : ℝ) * ε ^ 2) ≤ 1 / 3 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : 1 ≤ n := by nlinarith
        exact_mod_cast this
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      rw [div_le_iff₀ (sq_pos_of_pos hε)] at hne
      linarith
    linarith
  · -- Regime n < d²: constant maximallyMixed protocol succeeds with prob 1 whenever 24 d² / ε² ≤ n
    refine ⟨{
      Outcome := Unit
      fintypeOutcome := inferInstance
      povm := {
        effect := fun _ => (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
        posSemidef := fun _ => Matrix.PosSemidef.one
        sum_effect := by simp }
      estimate := fun _ => maximallyMixed (Fin d)
      estimate_isDensity := fun _ => isDensityMatrix_maximallyMixed (Fin d) }, ?_⟩
    intro ε hε hne ρ hρ
    have hε_gt2 : 2 < ε := by
      have hn_lt : (n : ℝ) < (d : ℝ) ^ 2 := by
        have : n < d ^ 2 := Nat.lt_of_not_ge hn
        exact_mod_cast this
      rw [div_le_iff₀ (sq_pos_of_pos hε)] at hne
      have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
      have hε2 : 4 < ε ^ 2 := by nlinarith
      nlinarith
    have htn_le2 : (maximallyMixed (Fin d) - ρ).traceNorm ≤ 2 := by
      have htri : (maximallyMixed (Fin d) - ρ).traceNorm ≤
          (maximallyMixed (Fin d)).traceNorm + ρ.traceNorm := by
        rw [sub_eq_add_neg]
        exact (Matrix.traceNorm_add_le _ _).trans_eq (by rw [Matrix.traceNorm_neg])
      have h1 : (maximallyMixed (Fin d)).traceNorm = 1 := by
        have hmm := isDensityMatrix_maximallyMixed (Fin d)
        unfold Matrix.traceNorm
        rw [hmm.posSemidef.isHermitian.eq, CFC.sqrt_mul_self _ hmm.posSemidef.nonneg,
          hmm.trace_eq_one, Complex.one_re]
      have h2 : ρ.traceNorm = 1 := by
        unfold Matrix.traceNorm
        rw [hρ.posSemidef.isHermitian.eq, CFC.sqrt_mul_self _ hρ.posSemidef.nonneg,
          hρ.trace_eq_one, Complex.one_re]
      linarith
    have hlt : (maximallyMixed (Fin d) - ρ).traceNorm < ε := lt_of_le_of_lt htn_le2 hε_gt2
    classical
    rw [TomographyProtocol.successProb_eq]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hlt, ↓reduceIte]
    change ((1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) * tensorPowerState n ρ).trace.re ≥ _
    rw [Matrix.one_mul, (isDensityMatrix_tensorPowerState n hρ).trace_eq_one, Complex.one_re]
    norm_num

end OW16Upper

end

end Papers.arxiv_2209_02240
