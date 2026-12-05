module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. R. Horsley, "Tutorial: Topology,
   waves, and the refractive index", arXiv:2202.08643 (v1), https://arxiv.org/abs/2202.08643,
   DOI: https://doi.org/10.1007/s10773-023-05368-y. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2202_08643.Defs
public import Papers.arxiv_2202_08643.VolovikSpectralAsymmetry
public import Papers.arxiv_2202_08643.VolovikBandIntegrals
public import Papers.arxiv_2202_08643.VolovikChernSimons
public import Papers.arxiv_2202_08643.VolovikBoxCalculus
public import Papers.arxiv_2202_08643.VolovikResolventAlgebra
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2202_08643.CoordCalculus

/-!
# Volovik Box Face Limits, Spectral Asymmetry Slab, and Operator Band Chern Numbers

Formalization of the integrated spectral asymmetry slab, the operator band first Chern number,
the pointwise Chern-Simons current identifications (`resolventChernSimonsCurrent_three_eq`,
`resolventChernSimonsCurrent_one_eq`), and the $\Lambda \to \infty$ $k$-face and $X$-face
integral convergence bridges from Section VI of S. A. R. Horsley,
*Tutorial: Topology, waves, and the refractive index* (`arXiv:2202.08643v1`), under standard Lean
axioms.

## Main declarations

* `spectralAsymmetrySlab`, `spectralAsymmetrySlab_def`, `operatorBandChern`,
  `operatorBandChern_def`.
* `resolventChernSimonsCurrent_three_eq`, `resolventChernSimonsCurrent_one_eq`,
  `tendsto_boxFace3_resolventChernSimonsCurrent`, `tendsto_boxFace1_resolventChernSimonsCurrent`.

## Source correspondence

Corresponds to `topology-book.tex` (`arXiv:2202.08643v1`),
Section VI (, lines 542–603):
* , , :
  `resolventChernSimonsCurrent_three_eq`, `spectralAsymmetrySlab`,
  `tendsto_boxFace3_resolventChernSimonsCurrent`.
* , ,
  , :
  `resolventChernSimonsCurrent_one_eq`, `operatorBandChern`,
  `tendsto_boxFace1_resolventChernSimonsCurrent`.
-/

public section

namespace Papers.arxiv_2202_08643

open Complex Matrix MeasureTheory Filter Electromagnetism
open scoped Matrix Topology

/-! ### Slab Spectral Asymmetry, Operator Band Chern Numbers, and Current Bridges -/

/-- Integrated first-order spectral asymmetry $\nu(k)$ over the spatial slab
$[X_-, X_+] \times [k_{x0}, k_{x1}]$. -/
noncomputable def spectralAsymmetrySlab {N : ℕ}
    (L : Vec3R → Matrix (Fin N) (Fin N) ℂ) (X_minus X_plus kx₀ kx₁ k : ℝ) : ℝ :=
  (4 * Real.pi ^ 2)⁻¹ * ∫ lam : ℝ, ∫ X in X_minus..X_plus, ∫ kx in kx₀..kx₁,
    let q : Vec3R := ![X, kx, k]
    let G₀ := (operatorResolventInv L ![lam, X, kx, k])⁻¹
    let dX_L := matCoordDeriv 0 L q
    let dkx_L := matCoordDeriv 1 L q
    (firstOrderGreen G₀ dX_L dkx_L (-(G₀ * dX_L * G₀)) (-(G₀ * dkx_L * G₀))).trace.re

lemma spectralAsymmetrySlab_def {N : ℕ}
    (L : Vec3R → Matrix (Fin N) (Fin N) ℂ) (X_minus X_plus kx₀ kx₁ k : ℝ) :
    spectralAsymmetrySlab L X_minus X_plus kx₀ kx₁ k =
      (4 * Real.pi ^ 2)⁻¹ * ∫ lam : ℝ, ∫ X in X_minus..X_plus, ∫ kx in kx₀..kx₁,
        let q : Vec3R := ![X, kx, k]
        let G₀ := (operatorResolventInv L ![lam, X, kx, k])⁻¹
        let dX_L := matCoordDeriv 0 L q
        let dkx_L := matCoordDeriv 1 L q
        (firstOrderGreen G₀ dX_L dkx_L (-(G₀ * dX_L * G₀)) (-(G₀ * dkx_L * G₀))).trace.re := by
  rfl

/-- Asymptotic band first Chern number $\mathrm{Ch}_{1,n}(X)$ over $[k_{x0}, k_{x1}] \times
[k_0, k_1]$. -/
noncomputable def operatorBandChern {N : ℕ}
    (L : Vec3R → Matrix (Fin N) (Fin N) ℂ)
    (eig : ℝ → ℝ → Fin N → ℝ) (v : ℝ → ℝ → Fin N → Fin N → ℂ)
    (X kx₀ kx₁ k₀ k₁ : ℝ) (n : Fin N) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ kx in kx₀..kx₁, ∫ k in k₀..k₁,
    (bandOperatorCurvature (eig kx k) (v kx k)
      (matCoordDeriv 1 L ![X, kx, k]) (matCoordDeriv 2 L ![X, kx, k]) n).re

lemma operatorBandChern_def {N : ℕ}
    (L : Vec3R → Matrix (Fin N) (Fin N) ℂ)
    (eig : ℝ → ℝ → Fin N → ℝ) (v : ℝ → ℝ → Fin N → Fin N → ℂ)
    (X kx₀ kx₁ k₀ k₁ : ℝ) (n : Fin N) :
    operatorBandChern L eig v X kx₀ kx₁ k₀ k₁ n =
      (2 * Real.pi)⁻¹ * ∫ kx in kx₀..kx₁, ∫ k in k₀..k₁,
        (bandOperatorCurvature (eig kx k) (v kx k)
          (matCoordDeriv 1 L ![X, kx, k]) (matCoordDeriv 2 L ![X, kx, k]) n).re := by
  rfl

/-- Pointwise identification of the $k$-component `resolventChernSimonsCurrent ... 3` with
$-(4\pi^2)^{-1}\,\mathrm{Re}\,\mathrm{tr}[G_1]$. -/
lemma resolventChernSimonsCurrent_three_eq {N : ℕ}
    (L : Vec3R → Matrix (Fin N) (Fin N) ℂ) (lam X kx k : ℝ)
    (hL : ∀ a b, DifferentiableAt ℝ (fun q ↦ L q a b) ![X, kx, k]) :
    resolventChernSimonsCurrent (operatorResolventInv L)
      (fun y ↦ (operatorResolventInv L y)⁻¹) 3 ![lam, X, kx, k] =
      -(4 * Real.pi ^ 2)⁻¹ *
        (firstOrderGreen ((operatorResolventInv L ![lam, X, kx, k])⁻¹)
          (matCoordDeriv 0 L ![X, kx, k]) (matCoordDeriv 1 L ![X, kx, k])
          (-((operatorResolventInv L ![lam, X, kx, k])⁻¹ * matCoordDeriv 0 L ![X, kx, k] *
            (operatorResolventInv L ![lam, X, kx, k])⁻¹))
          (-((operatorResolventInv L ![lam, X, kx, k])⁻¹ * matCoordDeriv 1 L ![X, kx, k] *
            (operatorResolventInv L ![lam, X, kx, k])⁻¹))).trace.re := by
  let x : Vec4R := ![lam, X, kx, k]
  have hqx : ![x 1, x 2, x 3] = ![X, kx, k] := by ext m; fin_cases m <;> rfl
  have hdM := matCoordDeriv_operatorResolventInv (x := x) (hqx ▸ hL)
  rw [hqx] at hdM
  let G₀ := (operatorResolventInv L x)⁻¹
  let dX_L := matCoordDeriv 0 L ![X, kx, k]
  let dkx_L := matCoordDeriv 1 L ![X, kx, k]
  let dk_L := matCoordDeriv 2 L ![X, kx, k]
  let A : Fin 4 → Matrix (Fin N) (Fin N) ℂ :=
    ![resolventConnection G₀ (-Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)),
      resolventConnection G₀ dX_L, resolventConnection G₀ dkx_L, resolventConnection G₀ dk_L]
  have hAeq : ∀ m : Fin 4,
      resolventConnection G₀ (matCoordDeriv m (operatorResolventInv L) x) = A m := fun m ↦ by
    match m with
    | 0 => exact congrArg (resolventConnection G₀) hdM.1
    | 1 => exact congrArg (resolventConnection G₀) hdM.2.1
    | 2 => exact congrArg (resolventConnection G₀) hdM.2.2.1
    | 3 => exact congrArg (resolventConnection G₀) hdM.2.2.2
  have hcubic := firstOrderGreen_trace_im_eq_cubic_connection G₀ dX_L dkx_L dk_L
  dsimp only at hcubic
  have hsum_neg :
      (∑ j : Fin 4, ∑ m : Fin 4, ∑ l : Fin 4,
        (leviCivita4 3 j m l : ℂ) * (A j * A m * A l).trace) =
        -(∑ j : Fin 4, ∑ m : Fin 4, ∑ l : Fin 4,
          (leviCivita4 j m l 3 : ℂ) * (A j * A m * A l).trace) := by
    rw [sum_leviCivita4_first3 (fun j m l ↦ (A j * A m * A l).trace),
      sum_leviCivita4_last3 (fun j m l ↦ (A j * A m * A l).trace)]
  rw [resolventChernSimonsCurrent_apply]
  change ((24 * Real.pi ^ 2 : ℝ)⁻¹) *
    (∑ j : Fin 4, ∑ m : Fin 4, ∑ l : Fin 4, (leviCivita4 3 j m l : ℂ) *
      (resolventConnection G₀ (matCoordDeriv j (operatorResolventInv L) x) *
       resolventConnection G₀ (matCoordDeriv m (operatorResolventInv L) x) *
       resolventConnection G₀ (matCoordDeriv l (operatorResolventInv L) x)).trace).im = _
  simp_rw [hAeq]
  rw [hsum_neg, Complex.neg_im,
    firstOrderGreen_trace_re G₀ dX_L dkx_L (-(G₀ * dX_L * G₀)) (-(G₀ * dkx_L * G₀)), hcubic]
  ring

/-- Pointwise identification of the $X$-component `resolventChernSimonsCurrent ... 1` with
$(8\pi^2)^{-1}\,\mathrm{Im}\,\mathrm{tr}[G_0^2 D_1 G_0 D_2 - G_0^2 D_2 G_0 D_1]$. -/
lemma resolventChernSimonsCurrent_one_eq {N : ℕ}
    (L : Vec3R → Matrix (Fin N) (Fin N) ℂ) (lam X kx k : ℝ)
    (hL : ∀ a b, DifferentiableAt ℝ (fun q ↦ L q a b) ![X, kx, k]) :
    let G₀ := (operatorResolventInv L ![lam, X, kx, k])⁻¹
    let D₁ := matCoordDeriv 1 L ![X, kx, k]
    let D₂ := matCoordDeriv 2 L ![X, kx, k]
    resolventChernSimonsCurrent (operatorResolventInv L)
      (fun y ↦ (operatorResolventInv L y)⁻¹) 1 ![lam, X, kx, k] =
      (8 * Real.pi ^ 2)⁻¹ * ((G₀ ^ 2 * D₁ * G₀ * D₂).trace - (G₀ ^ 2 * D₂ * G₀ * D₁).trace).im := by
  dsimp only
  let x : Vec4R := ![lam, X, kx, k]
  have hqx : ![x 1, x 2, x 3] = ![X, kx, k] := by ext m; fin_cases m <;> rfl
  have hdM := matCoordDeriv_operatorResolventInv (x := x) (hqx ▸ hL)
  rw [hqx] at hdM
  let G₀ := (operatorResolventInv L x)⁻¹
  let D₁ := matCoordDeriv 1 L ![X, kx, k]
  let D₂ := matCoordDeriv 2 L ![X, kx, k]
  let A : Fin 4 → Matrix (Fin N) (Fin N) ℂ :=
    ![resolventConnection G₀ (-Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)),
      resolventConnection G₀ (matCoordDeriv 0 L ![X, kx, k]),
      resolventConnection G₀ D₁, resolventConnection G₀ D₂]
  have hAeq : ∀ m : Fin 4,
      resolventConnection G₀ (matCoordDeriv m (operatorResolventInv L) x) = A m := fun m ↦ by
    match m with
    | 0 => exact congrArg (resolventConnection G₀) hdM.1
    | 1 => exact congrArg (resolventConnection G₀) hdM.2.1
    | 2 => exact congrArg (resolventConnection G₀) hdM.2.2.1
    | 3 => exact congrArg (resolventConnection G₀) hdM.2.2.2
  have hA0 : A 0 = G₀ := by
    dsimp only [A]
    rw [Matrix.cons_val_zero, resolventConnection_apply]
    simp [smul_smul]
  have hp1 : A 0 * A 2 * A 3 = -(G₀ ^ 2 * D₁ * G₀ * D₂) := by
    rw [hA0]
    dsimp only [A]
    rw [show ![resolventConnection G₀ (-Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)),
        resolventConnection G₀ (matCoordDeriv 0 L ![X, kx, k]),
        resolventConnection G₀ D₁, resolventConnection G₀ D₂] 2 = resolventConnection G₀ D₁ by rfl,
      show ![resolventConnection G₀ (-Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)),
        resolventConnection G₀ (matCoordDeriv 0 L ![X, kx, k]),
        resolventConnection G₀ D₁, resolventConnection G₀ D₂] 3 = resolventConnection G₀ D₂ by rfl,
      resolventConnection_apply, resolventConnection_apply]
    simp [smul_smul, Complex.I_mul_I, sq, Matrix.mul_assoc]
  have hp2 : A 0 * A 3 * A 2 = -(G₀ ^ 2 * D₂ * G₀ * D₁) := by
    rw [hA0]
    dsimp only [A]
    rw [show ![resolventConnection G₀ (-Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)),
        resolventConnection G₀ (matCoordDeriv 0 L ![X, kx, k]),
        resolventConnection G₀ D₁, resolventConnection G₀ D₂] 2 = resolventConnection G₀ D₁ by rfl,
      show ![resolventConnection G₀ (-Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)),
        resolventConnection G₀ (matCoordDeriv 0 L ![X, kx, k]),
        resolventConnection G₀ D₁, resolventConnection G₀ D₂] 3 = resolventConnection G₀ D₂ by rfl,
      resolventConnection_apply, resolventConnection_apply]
    simp [smul_smul, Complex.I_mul_I, sq, Matrix.mul_assoc]
  have hsum :
      (∑ j : Fin 4, ∑ m : Fin 4, ∑ l : Fin 4,
        (leviCivita4 1 j m l : ℂ) * (A j * A m * A l).trace) =
        3 * ((G₀ ^ 2 * D₁ * G₀ * D₂).trace - (G₀ ^ 2 * D₂ * G₀ * D₁).trace) := by
    rw [sum_leviCivita4_first1 (fun j m l ↦ (A j * A m * A l).trace)]
    have hc1 : (A 3 * A 2 * A 0).trace = (A 0 * A 3 * A 2).trace := by rw [Matrix.trace_mul_cycle]
    have hc2 : (A 2 * A 0 * A 3).trace = (A 0 * A 3 * A 2).trace := by
      rw [Matrix.mul_assoc (A 2), Matrix.trace_mul_comm, Matrix.mul_assoc]
    have hc3 : (A 2 * A 3 * A 0).trace = (A 0 * A 2 * A 3).trace := by rw [Matrix.trace_mul_cycle]
    have hc4 : (A 3 * A 0 * A 2).trace = (A 0 * A 2 * A 3).trace := by
      rw [Matrix.mul_assoc (A 3), Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [hc1, hc2, hc3, hc4, hp1, hp2, Matrix.trace_neg, Matrix.trace_neg]; ring
  rw [resolventChernSimonsCurrent_apply]
  change ((24 * Real.pi ^ 2 : ℝ)⁻¹) *
    (∑ j : Fin 4, ∑ m : Fin 4, ∑ l : Fin 4, (leviCivita4 1 j m l : ℂ) *
      (resolventConnection G₀ (matCoordDeriv j (operatorResolventInv L) x) *
       resolventConnection G₀ (matCoordDeriv m (operatorResolventInv L) x) *
       resolventConnection G₀ (matCoordDeriv l (operatorResolventInv L) x)).trace).im = _
  simp_rw [hAeq]
  rw [hsum]; simp only [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul]; ring

private lemma continuousOn_resolventCurrent_slice3 {N : ℕ}
    (L : Vec3R → Matrix (Fin N) (Fin N) ℂ) (a₀ b₀ a₁ b₁ a₂ b₂ c : ℝ)
    (hL : ∀ p ∈ Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂,
      ∀ a b, ContDiffAt ℝ 1 (fun q ↦ L q a b) ![p.1, p.2, c])
    (hH : ∀ p ∈ Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂, (L ![p.1, p.2, c]).IsHermitian)
    (hdet : ∀ p ∈ Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂, (L ![p.1, p.2, c]).det ≠ 0) :
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦
      resolventChernSimonsCurrent (operatorResolventInv L)
        (fun y ↦ (operatorResolventInv L y)⁻¹) 3 ![p.1.1, p.1.2, p.2, c])
      ((Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₁ b₁) ×ˢ Set.uIcc a₂ b₂) := by
  intro p hp
  have hm : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ ![q.1.1, q.1.2, q.2, c]) :=
    continuous_pi fun m ↦ by
      fin_cases m <;> [exact continuous_fst.fst; exact continuous_fst.snd;
        exact continuous_snd; exact continuous_const]
  have hqx : ![(![p.1.1, p.1.2, p.2, c] 1), (![p.1.1, p.1.2, p.2, c] 2),
      (![p.1.1, p.1.2, p.2, c] 3)] = ![p.1.2, p.2, c] := by ext m; fin_cases m <;> rfl
  have hLp : ∀ a b, ContDiffAt ℝ 1 (fun q ↦ L q a b)
      ![(![p.1.1, p.1.2, p.2, c] 1), (![p.1.1, p.1.2, p.2, c] 2),
        (![p.1.1, p.1.2, p.2, c] 3)] := hqx.symm ▸ hL (p.1.2, p.2) ⟨hp.1.2, hp.2⟩
  have hdet_p : (operatorResolventInv L ![p.1.1, p.1.2, p.2, c]).det ≠ 0 := by
    by_cases h0 : p.1.1 = 0
    · have hM0 : operatorResolventInv L ![p.1.1, p.1.2, p.2, c] = L ![p.1.2, p.2, c] := by
        simp [operatorResolventInv_apply, h0]
      rw [hM0]; exact hdet (p.1.2, p.2) ⟨hp.1.2, hp.2⟩
    · exact hermitian_operatorResolventInv_det_ne_zero (hH (p.1.2, p.2) ⟨hp.1.2, hp.2⟩) h0
  exact ((continuousAt_resolventChernSimonsCurrent_inv hLp hdet_p 3).comp
    (f := fun q : (ℝ × ℝ) × ℝ ↦ ![q.1.1, q.1.2, q.2, c])
    (hm.continuousAt (x := p))).continuousWithinAt

/-- Limit of `boxFace3` as $\Lambda \to \infty$ equals $-(\nu(K) - \nu(-K))$. -/
theorem tendsto_boxFace3_resolventChernSimonsCurrent {N : ℕ}
    (L : Vec3R → Matrix (Fin N) (Fin N) ℂ) (X_minus X_plus kx₀ kx₁ K : ℝ)
    (hL : ∀ c ∈ ({-K, K} : Set ℝ), ∀ p ∈ Set.uIcc X_minus X_plus ×ˢ Set.uIcc kx₀ kx₁,
      ∀ a b, ContDiffAt ℝ 1 (fun q ↦ L q a b) ![p.1, p.2, c])
    (hH : ∀ c ∈ ({-K, K} : Set ℝ), ∀ p ∈ Set.uIcc X_minus X_plus ×ˢ Set.uIcc kx₀ kx₁,
      (L ![p.1, p.2, c]).IsHermitian)
    (hdet : ∀ c ∈ ({-K, K} : Set ℝ), ∀ p ∈ Set.uIcc X_minus X_plus ×ˢ Set.uIcc kx₀ kx₁,
      (L ![p.1, p.2, c]).det ≠ 0) :
    Tendsto (fun Λ : ℝ ↦ boxFace3
      (resolventChernSimonsCurrent (operatorResolventInv L)
        (fun y ↦ (operatorResolventInv L y)⁻¹)) (-Λ) Λ X_minus X_plus kx₀ kx₁ (-K) K)
      atTop (𝓝 (-(spectralAsymmetrySlab L X_minus X_plus kx₀ kx₁ K -
        spectralAsymmetrySlab L X_minus X_plus kx₀ kx₁ (-K)))) := by
  let J := resolventChernSimonsCurrent (operatorResolventInv L)
    (fun y ↦ (operatorResolventInv L y)⁻¹)
  have hside : ∀ c ∈ ({-K, K} : Set ℝ),
      Tendsto (fun Λ : ℝ ↦ ∫ x₀ in (-Λ)..Λ, ∫ X in X_minus..X_plus, ∫ kx in kx₀..kx₁,
        J 3 ![x₀, X, kx, c])
        atTop (𝓝 (-spectralAsymmetrySlab L X_minus X_plus kx₀ kx₁ c)) := fun c hc ↦ by
    have hLc : ∀ p ∈ (Set.uIcc X_minus X_plus ×ˢ Set.uIcc kx₀ kx₁) ×ˢ Set.uIcc c c,
        ∀ a b, ContDiffAt ℝ 1 (fun q ↦ L q a b) ![p.1.1, p.1.2, p.2] := fun p hp ↦ by
      have hp2 : p.2 = c := by simpa [Set.uIcc_self] using hp.2
      rw [hp2]; exact hL c hc p.1 hp.1
    have hHc : ∀ p ∈ (Set.uIcc X_minus X_plus ×ˢ Set.uIcc kx₀ kx₁) ×ˢ Set.uIcc c c,
        (L ![p.1.1, p.1.2, p.2]).IsHermitian := fun p hp ↦ by
      have hp2 : p.2 = c := by simpa [Set.uIcc_self] using hp.2
      rw [hp2]; exact hH c hc p.1 hp.1
    have hdetc : ∀ p ∈ (Set.uIcc X_minus X_plus ×ˢ Set.uIcc kx₀ kx₁) ×ˢ Set.uIcc c c,
        (L ![p.1.1, p.1.2, p.2]).det ≠ 0 := fun p hp ↦ by
      have hp2 : p.2 = c := by simpa [Set.uIcc_self] using hp.2
      rw [hp2]; exact hdet c hc p.1 hp.1
    obtain ⟨C, _, hsq⟩ :=
      resolventChernSimonsCurrent_inv_bound_sq L X_minus X_plus kx₀ kx₁ c c hLc hHc hdetc 3
    let g : ℝ → ℝ := fun lam ↦ ∫ X in X_minus..X_plus, ∫ kx in kx₀..kx₁, J 3 ![lam, X, kx, c]
    have hg_cont : Continuous g := by
      rw [continuous_iff_continuousAt]; intro lam₀
      have hon := continuousOn_intervalIntegral_box
        (f := fun (lam X : ℝ) ↦ ∫ kx in kx₀..kx₁, J 3 ![lam, X, kx, c])
        isCompact_uIcc
        (continuousOn_intervalIntegral_box
          (f := fun (q : ℝ × ℝ) (kx : ℝ) ↦ J 3 ![q.1, q.2, kx, c])
          (isCompact_uIcc.prod isCompact_uIcc)
          (continuousOn_resolventCurrent_slice3 L (lam₀ - 1) (lam₀ + 1) X_minus X_plus
            kx₀ kx₁ c (hL c hc) (hH c hc) (hdet c hc)))
      rw [Set.uIcc_of_le (by linarith)] at hon
      exact hon.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    have hg_bound : ∀ lam : ℝ, ‖g lam‖ ≤ |X_plus - X_minus| * |kx₁ - kx₀| * C * (1 + lam ^ 2)⁻¹ :=
      fun lam ↦ by
        have h1 : ∀ X ∈ Set.uIcc X_minus X_plus,
            ‖∫ kx in kx₀..kx₁, J 3 ![lam, X, kx, c]‖ ≤ (C / (1 + lam ^ 2)) * |kx₁ - kx₀| :=
          fun X hX ↦ intervalIntegral.norm_integral_le_of_norm_le_const fun kx hkx ↦ by
            rw [Real.norm_eq_abs]
            exact hsq lam ((X, kx), c) ⟨⟨hX, Set.uIoc_subset_uIcc hkx⟩, Set.left_mem_uIcc⟩
        have h2 := intervalIntegral.norm_integral_le_of_norm_le_const fun X hX ↦
          h1 X (Set.uIoc_subset_uIcc hX)
        exact h2.trans_eq (by rw [div_eq_mul_inv]; ring)
    have hg_int : Integrable g :=
      (integrable_inv_one_add_sq.const_mul (|X_plus - X_minus| * |kx₁ - kx₀| * C)).mono'
        hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall hg_bound)
    have hlim := intervalIntegral_tendsto_integral hg_int tendsto_neg_atTop_atBot tendsto_id
    have heq : (∫ lam : ℝ, g lam) = -spectralAsymmetrySlab L X_minus X_plus kx₀ kx₁ c := by
      have hpt : ∀ lam X kx : ℝ, X ∈ Set.uIcc X_minus X_plus → kx ∈ Set.uIcc kx₀ kx₁ →
          J 3 ![lam, X, kx, c] = -(4 * Real.pi ^ 2)⁻¹ *
            (firstOrderGreen ((operatorResolventInv L ![lam, X, kx, c])⁻¹)
              (matCoordDeriv 0 L ![X, kx, c]) (matCoordDeriv 1 L ![X, kx, c])
              (-((operatorResolventInv L ![lam, X, kx, c])⁻¹ * matCoordDeriv 0 L ![X, kx, c] *
                (operatorResolventInv L ![lam, X, kx, c])⁻¹))
              (-((operatorResolventInv L ![lam, X, kx, c])⁻¹ * matCoordDeriv 1 L ![X, kx, c] *
                (operatorResolventInv L ![lam, X, kx, c])⁻¹))).trace.re :=
        fun lam X kx hX hkx ↦ resolventChernSimonsCurrent_three_eq L lam X kx c fun a b ↦
          (hL c hc (X, kx) ⟨hX, hkx⟩ a b).differentiableAt one_ne_zero
      have hg_eq : ∀ lam : ℝ, g lam = -(4 * Real.pi ^ 2)⁻¹ *
          ∫ X in X_minus..X_plus, ∫ kx in kx₀..kx₁,
            (firstOrderGreen ((operatorResolventInv L ![lam, X, kx, c])⁻¹)
              (matCoordDeriv 0 L ![X, kx, c]) (matCoordDeriv 1 L ![X, kx, c])
              (-((operatorResolventInv L ![lam, X, kx, c])⁻¹ * matCoordDeriv 0 L ![X, kx, c] *
                (operatorResolventInv L ![lam, X, kx, c])⁻¹))
              (-((operatorResolventInv L ![lam, X, kx, c])⁻¹ * matCoordDeriv 1 L ![X, kx, c] *
                (operatorResolventInv L ![lam, X, kx, c])⁻¹))).trace.re := fun lam ↦ by
        dsimp only [g]
        rw [intervalIntegral.integral_congr fun X hX ↦ intervalIntegral.integral_congr fun kx hkx ↦
          hpt lam X kx hX hkx]
        simp_rw [intervalIntegral.integral_const_mul]
      simp_rw [hg_eq]
      rw [integral_const_mul, spectralAsymmetrySlab_def]; ring
    rwa [heq] at hlim
  have hbox := (hside K (Set.mem_insert_of_mem _ rfl)).sub (hside (-K) (Set.mem_insert _ _))
  simpa only [boxFace3_apply, neg_sub_neg, neg_sub] using hbox

private lemma integrable_resolvent_product_trace {N : ℕ} {H D₁ D₂ : Matrix (Fin N) (Fin N) ℂ}
    {eig : Fin N → ℝ} {v : Fin N → Fin N → ℂ}
    (hortho : ∀ m n : Fin N, hermitianInner (v m) (v n) = if m = n then 1 else 0)
    (heig : ∀ n : Fin N, H *ᵥ v n = (eig n : ℂ) • v n)
    (hnz : ∀ n : Fin N, eig n ≠ 0) :
    Integrable (fun lam : ℝ ↦
      (((H - (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) ^ 2 * D₁ *
        (H - (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ * D₂).trace) := by
  have htr : ∀ lam : ℝ,
      (((H - (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) ^ 2 * D₁ *
        (H - (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ * D₂).trace =
        ∑ n : Fin N, ∑ m : Fin N,
          (hermitianInner (v n) (D₁ *ᵥ v m) * hermitianInner (v m) (D₂ *ᵥ v n)) *
            ((((eig n : ℂ) - Complex.I * (lam : ℂ)) ^ 2 *
              ((eig m : ℂ) - Complex.I * (lam : ℂ)))⁻¹) := fun lam ↦ by
    set U := eigenbasisMatrix v
    set Δ := Matrix.diagonal (fun n : Fin N ↦ ((eig n : ℂ) - Complex.I * (lam : ℂ))⁻¹)
    have hR := resolvent_eq_eigenbasis_diagonal hortho heig (fun n ↦ sub_I_mul_ne_zero (hnz n) lam)
    have hUU := eigenbasisMatrix_conjTranspose_mul hortho
    have hR2 : (U * Δ * Uᴴ) ^ 2 = U * (Δ * Δ) * Uᴴ := by
      rw [sq]
      calc U * Δ * Uᴴ * (U * Δ * Uᴴ) = U * Δ * (Uᴴ * U) * Δ * Uᴴ := by simp [Matrix.mul_assoc]
        _ = U * (Δ * Δ) * Uᴴ := by rw [hUU, Matrix.mul_one]; simp [Matrix.mul_assoc]
    rw [hR, hR2]
    set B₁ := Uᴴ * D₁ * U
    set B₂ := Uᴴ * D₂ * U
    have hcyc : (U * (Δ * Δ) * Uᴴ * D₁ * (U * Δ * Uᴴ) * D₂).trace =
        ((Δ * Δ) * B₁ * Δ * B₂).trace := by
      have h1 : U * (Δ * Δ) * Uᴴ * D₁ * (U * Δ * Uᴴ) * D₂ =
          U * ((Δ * Δ) * B₁ * Δ * (Uᴴ * D₂)) := by simp [B₁, Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm]
      have h2 : (Δ * Δ) * B₁ * Δ * (Uᴴ * D₂) * U = (Δ * Δ) * B₁ * Δ * B₂ := by
        simp [B₂, Matrix.mul_assoc]
      rw [h2]
    have hB : ∀ (M : Matrix (Fin N) (Fin N) ℂ) (n m : Fin N),
        (Uᴴ * M * U) n m = hermitianInner (v n) (M *ᵥ v m) := fun M n m ↦ by
      simp only [U, eigenbasisMatrix_apply, hermitianInner_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct]
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [star_def]
    rw [hcyc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Δ, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [B₁, B₂]
    rw [hB D₁ n m, hB D₂ m n]
    have hinv : ((((eig n : ℂ) - Complex.I * (lam : ℂ)) ^ 2 *
        ((eig m : ℂ) - Complex.I * (lam : ℂ)))⁻¹) =
        ((eig n : ℂ) - Complex.I * (lam : ℂ))⁻¹ ^ 2 *
          ((eig m : ℂ) - Complex.I * (lam : ℂ))⁻¹ := by rw [mul_inv, inv_pow]
    rw [hinv]; ring
  simp_rw [htr]
  exact MeasureTheory.integrable_finsetSum _ fun n _ ↦
    MeasureTheory.integrable_finsetSum _ fun m _ ↦
      (integrable_cubic_resolvent_scalar (hnz n) (hnz m)).const_mul _

private lemma eig_ne_zero_of_det_ne_zero {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    {eig : Fin N → ℝ} {v : Fin N → Fin N → ℂ}
    (hortho : ∀ m n : Fin N, hermitianInner (v m) (v n) = if m = n then 1 else 0)
    (heig : ∀ n : Fin N, H *ᵥ v n = (eig n : ℂ) • v n)
    (hdet : H.det ≠ 0) (n : Fin N) : eig n ≠ 0 := by
  intro h0
  have hv0 : v n = 0 := by
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
      (Matrix.isUnit_iff_isUnit_det H |>.mpr (Ne.isUnit hdet))
    apply hinj
    rw [heig n, h0, Complex.ofReal_zero, zero_smul, Matrix.mulVec_zero]
  have h1 := hortho n n
  simp [hv0, hermitianInner_apply] at h1

private lemma continuousOn_resolventCurrent_slice1 {N : ℕ}
    (L : Vec3R → Matrix (Fin N) (Fin N) ℂ) (a₀ b₀ c a₂ b₂ a₃ b₃ : ℝ)
    (hL : ∀ p ∈ Set.uIcc a₂ b₂ ×ˢ Set.uIcc a₃ b₃,
      ∀ a b, ContDiffAt ℝ 1 (fun q ↦ L q a b) ![c, p.1, p.2])
    (hH : ∀ p ∈ Set.uIcc a₂ b₂ ×ˢ Set.uIcc a₃ b₃, (L ![c, p.1, p.2]).IsHermitian)
    (hdet : ∀ p ∈ Set.uIcc a₂ b₂ ×ˢ Set.uIcc a₃ b₃, (L ![c, p.1, p.2]).det ≠ 0) :
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦
      resolventChernSimonsCurrent (operatorResolventInv L)
        (fun y ↦ (operatorResolventInv L y)⁻¹) 1 ![p.1.1, c, p.1.2, p.2])
      ((Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₂ b₂) ×ˢ Set.uIcc a₃ b₃) := by
  intro p hp
  have hm : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ ![q.1.1, c, q.1.2, q.2]) :=
    continuous_pi fun m ↦ by
      fin_cases m <;> [exact continuous_fst.fst; exact continuous_const;
        exact continuous_fst.snd; exact continuous_snd]
  have hqx : ![(![p.1.1, c, p.1.2, p.2] 1), (![p.1.1, c, p.1.2, p.2] 2),
      (![p.1.1, c, p.1.2, p.2] 3)] = ![c, p.1.2, p.2] := by ext m; fin_cases m <;> rfl
  have hLp : ∀ a b, ContDiffAt ℝ 1 (fun q ↦ L q a b)
      ![(![p.1.1, c, p.1.2, p.2] 1), (![p.1.1, c, p.1.2, p.2] 2),
        (![p.1.1, c, p.1.2, p.2] 3)] := hqx.symm ▸ hL (p.1.2, p.2) ⟨hp.1.2, hp.2⟩
  have hdet_p : (operatorResolventInv L ![p.1.1, c, p.1.2, p.2]).det ≠ 0 := by
    by_cases h0 : p.1.1 = 0
    · have hM0 : operatorResolventInv L ![p.1.1, c, p.1.2, p.2] = L ![c, p.1.2, p.2] := by
        simp [operatorResolventInv_apply, h0]
      rw [hM0]; exact hdet (p.1.2, p.2) ⟨hp.1.2, hp.2⟩
    · exact hermitian_operatorResolventInv_det_ne_zero (hH (p.1.2, p.2) ⟨hp.1.2, hp.2⟩) h0
  exact ((continuousAt_resolventChernSimonsCurrent_inv hLp hdet_p 1).comp
    (f := fun q : (ℝ × ℝ) × ℝ ↦ ![q.1.1, c, q.1.2, q.2])
    (hm.continuousAt (x := p))).continuousWithinAt

private lemma tendsto_face1_oneSide {N : ℕ}
    (L : Vec3R → Matrix (Fin N) (Fin N) ℂ) (c kx₀ kx₁ k₀ k₁ : ℝ)
    (eig : ℝ → ℝ → Fin N → ℝ) (v : ℝ → ℝ → Fin N → Fin N → ℂ)
    (hL : ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁,
      ∀ a b, ContDiffAt ℝ 1 (fun q ↦ L q a b) ![c, p.1, p.2])
    (hH : ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁, (L ![c, p.1, p.2]).IsHermitian)
    (hdet : ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁, (L ![c, p.1, p.2]).det ≠ 0)
    (hortho : ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁,
      ∀ m n : Fin N, hermitianInner (v p.1 p.2 m) (v p.1 p.2 n) = if m = n then 1 else 0)
    (heig : ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁,
      ∀ n : Fin N, L ![c, p.1, p.2] *ᵥ v p.1 p.2 n = (eig p.1 p.2 n : ℂ) • v p.1 p.2 n)
    (hdist : ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁,
      ∀ m n : Fin N, m ≠ n → eig p.1 p.2 m ≠ eig p.1 p.2 n)
    (heig_cont : ∀ n : Fin N,
      ContinuousOn (fun p : ℝ × ℝ ↦ eig p.1 p.2 n) (Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁))
    (hcurv_cont : ∀ n : Fin N,
      ContinuousOn (fun p : ℝ × ℝ ↦ (bandOperatorCurvature (eig p.1 p.2) (v p.1 p.2)
        (matCoordDeriv 1 L ![c, p.1, p.2]) (matCoordDeriv 2 L ![c, p.1, p.2]) n).re)
        (Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁)) :
    Tendsto (fun Λ : ℝ ↦ ∫ x₀ in (-Λ)..Λ, ∫ kx in kx₀..kx₁, ∫ k in k₀..k₁,
      resolventChernSimonsCurrent (operatorResolventInv L)
        (fun y ↦ (operatorResolventInv L y)⁻¹) 1 ![x₀, c, kx, k])
      atTop (𝓝 (∑ n : Fin N,
        if eig kx₀ k₀ n < 0 then operatorBandChern L eig v c kx₀ kx₁ k₀ k₁ n else 0)) := by
  let J := resolventChernSimonsCurrent (operatorResolventInv L)
    (fun y ↦ (operatorResolventInv L y)⁻¹)
  let S : Set (ℝ × ℝ) := Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁
  have hLc : ∀ p ∈ (Set.uIcc c c ×ˢ Set.uIcc kx₀ kx₁) ×ˢ Set.uIcc k₀ k₁,
      ∀ a b, ContDiffAt ℝ 1 (fun q ↦ L q a b) ![p.1.1, p.1.2, p.2] := fun p hp ↦ by
    have hp1 : p.1.1 = c := by simpa [Set.uIcc_self] using hp.1.1
    rw [hp1]; exact hL (p.1.2, p.2) ⟨hp.1.2, hp.2⟩
  have hHc : ∀ p ∈ (Set.uIcc c c ×ˢ Set.uIcc kx₀ kx₁) ×ˢ Set.uIcc k₀ k₁,
      (L ![p.1.1, p.1.2, p.2]).IsHermitian := fun p hp ↦ by
    have hp1 : p.1.1 = c := by simpa [Set.uIcc_self] using hp.1.1
    rw [hp1]; exact hH (p.1.2, p.2) ⟨hp.1.2, hp.2⟩
  have hdetc : ∀ p ∈ (Set.uIcc c c ×ˢ Set.uIcc kx₀ kx₁) ×ˢ Set.uIcc k₀ k₁,
      (L ![p.1.1, p.1.2, p.2]).det ≠ 0 := fun p hp ↦ by
    have hp1 : p.1.1 = c := by simpa [Set.uIcc_self] using hp.1.1
    rw [hp1]; exact hdet (p.1.2, p.2) ⟨hp.1.2, hp.2⟩
  obtain ⟨C, hC_nn, hsq⟩ :=
    resolventChernSimonsCurrent_inv_bound_sq L c c kx₀ kx₁ k₀ k₁ hLc hHc hdetc 1
  have hswap : ∀ Λ : ℝ,
      (∫ x₀ in (-Λ)..Λ, ∫ kx in kx₀..kx₁, ∫ k in k₀..k₁, J 1 ![x₀, c, kx, k]) =
        ∫ kx in kx₀..kx₁, ∫ k in k₀..k₁, ∫ x₀ in (-Λ)..Λ, J 1 ![x₀, c, kx, k] := fun Λ ↦ by
    have hcJ := continuousOn_resolventCurrent_slice1 L (-Λ) Λ c kx₀ kx₁ k₀ k₁ hL hH hdet
    have hI_k := continuousOn_intervalIntegral_box
      (f := fun (q : ℝ × ℝ) (k : ℝ) ↦ J 1 ![q.1, c, q.2, k])
      (isCompact_uIcc.prod isCompact_uIcc) hcJ
    rw [MeasureTheory.intervalIntegral_intervalIntegral_swap (integrableOn_uIoc_prod
      (f := fun x₀ kx ↦ ∫ k in k₀..k₁, J 1 ![x₀, c, kx, k]) hI_k)]
    refine intervalIntegral.integral_congr fun kx hkx ↦ ?_
    rw [MeasureTheory.intervalIntegral_intervalIntegral_swap]
    have hmap : ContinuousOn (fun q : ℝ × ℝ ↦ ((q.1, kx), q.2))
        (Set.uIcc (-Λ) Λ ×ˢ Set.uIcc k₀ k₁) :=
      ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn
    exact integrableOn_uIoc_prod (f := fun x₀ k ↦ J 1 ![x₀, c, kx, k])
      (hcJ.comp hmap fun q hq ↦ ⟨⟨hq.1, hkx⟩, hq.2⟩)
  change Tendsto (fun Λ : ℝ ↦ ∫ x₀ in (-Λ)..Λ, ∫ kx in kx₀..kx₁, ∫ k in k₀..k₁,
      J 1 ![x₀, c, kx, k]) atTop _
  simp_rw [hswap]
  have hpt_lim : ∀ p ∈ S,
      Tendsto (fun Λ : ℝ ↦ ∫ x₀ in (-Λ)..Λ, J 1 ![x₀, c, p.1, p.2])
        atTop (𝓝 (∫ x₀ : ℝ, J 1 ![x₀, c, p.1, p.2])) := fun p hp ↦ by
    have hcont_x₀ : Continuous (fun x₀ : ℝ ↦ J 1 ![x₀, c, p.1, p.2]) := by
      rw [continuous_iff_continuousAt]; intro lam₀
      have hcJ := continuousOn_resolventCurrent_slice1 L (lam₀ - 1) (lam₀ + 1)
        c kx₀ kx₁ k₀ k₁ hL hH hdet
      have hmap : ContinuousOn (fun x₀ : ℝ ↦ ((x₀, p.1), p.2))
          (Set.uIcc (lam₀ - 1) (lam₀ + 1)) :=
        ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousOn
      have hon := hcJ.comp hmap fun x₀ hx₀ ↦ ⟨⟨hx₀, hp.1⟩, hp.2⟩
      rw [Set.uIcc_of_le (by linarith)] at hon
      exact hon.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    have hint_x₀ : Integrable (fun x₀ : ℝ ↦ J 1 ![x₀, c, p.1, p.2]) :=
      (integrable_inv_one_add_sq.const_mul C).mono' hcont_x₀.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x₀ ↦ by
          rw [Real.norm_eq_abs, ← div_eq_mul_inv]
          exact hsq x₀ ((c, p.1), p.2) ⟨⟨Set.left_mem_uIcc, hp.1⟩, hp.2⟩)
    exact intervalIntegral_tendsto_integral hint_x₀ tendsto_neg_atTop_atBot tendsto_id
  have hpt_bd : ∀ Λ : ℝ, 0 ≤ Λ → ∀ p ∈ S,
      ‖∫ x₀ in (-Λ)..Λ, J 1 ![x₀, c, p.1, p.2]‖ ≤ C * Real.pi := fun Λ hΛ p hp ↦ by
    have hle : (-Λ) ≤ Λ := by linarith
    have hint_1 : IntervalIntegrable (fun x₀ : ℝ ↦ J 1 ![x₀, c, p.1, p.2]) volume (-Λ) Λ :=
      ((continuousOn_resolventCurrent_slice1 L (-Λ) Λ c kx₀ kx₁ k₀ k₁ hL hH hdet).comp
        ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousOn
        fun x₀ hx₀ ↦ ⟨⟨hx₀, hp.1⟩, hp.2⟩).intervalIntegrable
    have hint_2 : IntervalIntegrable (fun x₀ : ℝ ↦ C * (1 + x₀ ^ 2)⁻¹) volume (-Λ) Λ :=
      ((integrable_inv_one_add_sq.const_mul C).integrableOn).intervalIntegrable
    calc ‖∫ x₀ in (-Λ)..Λ, J 1 ![x₀, c, p.1, p.2]‖
        ≤ ∫ x₀ in (-Λ)..Λ, ‖J 1 ![x₀, c, p.1, p.2]‖ :=
          intervalIntegral.norm_integral_le_integral_norm hle
      _ ≤ ∫ x₀ in (-Λ)..Λ, C * (1 + x₀ ^ 2)⁻¹ :=
          intervalIntegral.integral_mono_on hle hint_1.norm hint_2 fun x₀ _ ↦ by
            rw [Real.norm_eq_abs, ← div_eq_mul_inv]
            exact hsq x₀ ((c, p.1), p.2) ⟨⟨Set.left_mem_uIcc, hp.1⟩, hp.2⟩
      _ ≤ ∫ x₀ : ℝ, C * (1 + x₀ ^ 2)⁻¹ := by
          rw [intervalIntegral.integral_of_le hle]
          exact setIntegral_le_integral (integrable_inv_one_add_sq.const_mul C)
            (Filter.Eventually.of_forall fun _ ↦ by positivity)
      _ = C * Real.pi := by
          rw [integral_const_mul, integral_univ_inv_one_add_sq]
  have hinner : ∀ kx ∈ Set.uIcc kx₀ kx₁,
      Tendsto (fun Λ : ℝ ↦ ∫ k in k₀..k₁, ∫ x₀ in (-Λ)..Λ, J 1 ![x₀, c, kx, k])
        atTop (𝓝 (∫ k in k₀..k₁, ∫ x₀ : ℝ, J 1 ![x₀, c, kx, k])) := fun kx hkx ↦ by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C * Real.pi)
      (Filter.Eventually.of_forall fun Λ ↦ ?_) ?_ intervalIntegrable_const ?_
    · have hcJ := continuousOn_resolventCurrent_slice1 L (-Λ) Λ c kx₀ kx₁ k₀ k₁ hL hH hdet
      have hmap : ContinuousOn (fun q : ℝ × ℝ ↦ ((q.2, kx), q.1))
          (Set.uIcc k₀ k₁ ×ˢ Set.uIcc (-Λ) Λ) :=
        ((continuous_snd.prodMk continuous_const).prodMk continuous_fst).continuousOn
      exact ((continuousOn_intervalIntegral_box
        (f := fun (k x₀ : ℝ) ↦ J 1 ![x₀, c, kx, k])
        isCompact_uIcc (hcJ.comp hmap
        fun q hq ↦ ⟨⟨hq.2, hkx⟩, hq.1⟩)).mono Set.uIoc_subset_uIcc).aestronglyMeasurable
          measurableSet_uIoc
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with Λ hΛ
      exact Filter.Eventually.of_forall fun k hk ↦
        hpt_bd Λ hΛ (kx, k) ⟨hkx, Set.uIoc_subset_uIcc hk⟩
    · exact Filter.Eventually.of_forall fun k hk ↦ hpt_lim (kx, k) ⟨hkx, Set.uIoc_subset_uIcc hk⟩
  have houter :
      Tendsto (fun Λ : ℝ ↦ ∫ kx in kx₀..kx₁, ∫ k in k₀..k₁, ∫ x₀ in (-Λ)..Λ, J 1 ![x₀, c, kx, k])
        atTop (𝓝 (∫ kx in kx₀..kx₁, ∫ k in k₀..k₁, ∫ x₀ : ℝ, J 1 ![x₀, c, kx, k])) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ C * Real.pi * |k₁ - k₀|) (Filter.Eventually.of_forall fun Λ ↦ ?_) ?_
      intervalIntegrable_const ?_
    · have hcJ := continuousOn_resolventCurrent_slice1 L (-Λ) Λ c kx₀ kx₁ k₀ k₁ hL hH hdet
      have hmap : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ ((q.2, q.1.1), q.1.2))
          ((Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁) ×ˢ Set.uIcc (-Λ) Λ) :=
        ((continuous_snd.prodMk continuous_fst.fst).prodMk continuous_fst.snd).continuousOn
      have hcont_k := continuousOn_intervalIntegral_box
        (f := fun (q : ℝ × ℝ) (x₀ : ℝ) ↦ J 1 ![x₀, c, q.1, q.2])
        (isCompact_uIcc.prod isCompact_uIcc)
        (hcJ.comp hmap fun q hq ↦ ⟨⟨hq.2, hq.1.1⟩, hq.1.2⟩)
      exact ((continuousOn_intervalIntegral_box
        (f := fun (kx k : ℝ) ↦ ∫ x₀ in (-Λ)..Λ, J 1 ![x₀, c, kx, k])
        isCompact_uIcc hcont_k).mono Set.uIoc_subset_uIcc).aestronglyMeasurable
          measurableSet_uIoc
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with Λ hΛ
      exact Filter.Eventually.of_forall fun kx hkx ↦
        intervalIntegral.norm_integral_le_of_norm_le_const fun k hk ↦
          hpt_bd Λ hΛ (kx, k) ⟨Set.uIoc_subset_uIcc hkx, Set.uIoc_subset_uIcc hk⟩
    · exact Filter.Eventually.of_forall fun kx hkx ↦ hinner kx (Set.uIoc_subset_uIcc hkx)
  have heval_pt : ∀ p ∈ S,
      (∫ x₀ : ℝ, J 1 ![x₀, c, p.1, p.2]) = ∑ n : Fin N,
        if eig kx₀ k₀ n < 0 then (2 * Real.pi)⁻¹ * (bandOperatorCurvature (eig p.1 p.2)
          (v p.1 p.2) (matCoordDeriv 1 L ![c, p.1, p.2])
          (matCoordDeriv 2 L ![c, p.1, p.2]) n).re else 0 := fun p hp ↦ by
    have hnz_p : ∀ n : Fin N, eig p.1 p.2 n ≠ 0 :=
      eig_ne_zero_of_det_ne_zero (hortho p hp) (heig p hp) (hdet p hp)
    let D₁ := matCoordDeriv 1 L ![c, p.1, p.2]
    let D₂ := matCoordDeriv 2 L ![c, p.1, p.2]
    let tr₁ : ℝ → ℂ := fun x₀ ↦
      (((L ![c, p.1, p.2] - (Complex.I * (x₀ : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) ^ 2 *
        D₁ * (L ![c, p.1, p.2] - (Complex.I * (x₀ : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ *
        D₂).trace
    let tr₂ : ℝ → ℂ := fun x₀ ↦
      (((L ![c, p.1, p.2] - (Complex.I * (x₀ : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) ^ 2 *
        D₂ * (L ![c, p.1, p.2] - (Complex.I * (x₀ : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ *
        D₁).trace
    have hInt₁ : Integrable tr₁ :=
      integrable_resolvent_product_trace (hortho p hp) (heig p hp) hnz_p
    have hInt₂ : Integrable tr₂ :=
      integrable_resolvent_product_trace (hortho p hp) (heig p hp) hnz_p
    have hpt_J : ∀ x₀ : ℝ, J 1 ![x₀, c, p.1, p.2] = (8 * Real.pi ^ 2)⁻¹ * (tr₁ x₀ - tr₂ x₀).im :=
      fun x₀ ↦ by
        have h1 := resolventChernSimonsCurrent_one_eq L x₀ c p.1 p.2 fun a b ↦
          (hL p hp a b).differentiableAt one_ne_zero
        dsimp only at h1
        have hM : operatorResolventInv L ![x₀, c, p.1, p.2] =
            L ![c, p.1, p.2] - (Complex.I * (x₀ : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
          rw [operatorResolventInv_apply]; congr 2
        simpa only [J, tr₁, tr₂, hM] using h1
    have hI₂ : (∫ x₀ : ℝ, tr₂ x₀) = -(∫ x₀ : ℝ, tr₁ x₀) := by
      rw [integral_resolvent_product_trace (hortho p hp) (heig p hp) hnz_p (hdist p hp),
        integral_resolvent_product_trace (hortho p hp) (heig p hp) hnz_p (hdist p hp),
        ← mul_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> ring
    have hres_re :
        (∫ x₀ : ℝ, J 1 ![x₀, c, p.1, p.2]) =
          (((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * (-Complex.I) * (∫ x₀ : ℝ, tr₁ x₀)).re := by
      simp_rw [hpt_J]
      rw [integral_const_mul]
      have him_int : (∫ x₀ : ℝ, (tr₁ x₀ - tr₂ x₀).im) = (∫ x₀ : ℝ, tr₁ x₀ - tr₂ x₀).im := by
        simpa only [Pi.sub_apply, Complex.imCLM_apply] using
          Complex.imCLM.integral_comp_comm (hInt₁.sub hInt₂)
      rw [him_int, integral_sub hInt₁ hInt₂, hI₂, sub_neg_eq_add, ← two_mul]
      change (8 * Real.pi ^ 2)⁻¹ * (2 * (∫ x₀ : ℝ, tr₁ x₀)).im = _
      have him2 : (8 * Real.pi ^ 2)⁻¹ * (2 * (∫ x₀ : ℝ, tr₁ x₀)).im =
          (4 * Real.pi ^ 2)⁻¹ * (∫ x₀ : ℝ, tr₁ x₀).im := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul]; ring
      rw [him2, ← Complex.ofReal_inv, mul_assoc, Complex.re_ofReal_mul]
      simp [Complex.mul_re]
    rw [hres_re,
      integral_resolvent_product_trace_eq_negativeBandChernSum (hortho p hp) (heig p hp) hnz_p
        (hdist p hp),
      negativeBandChernSum_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hsign : eig p.1 p.2 n < 0 ↔ eig kx₀ k₀ n < 0 := by
      have hS : IsPreconnected S := isPreconnected_uIcc.prod isPreconnected_uIcc
      have hp₀ : (kx₀, k₀) ∈ S := ⟨Set.left_mem_uIcc, Set.left_mem_uIcc⟩
      have hnz_all : ∀ q ∈ S, eig q.1 q.2 n ≠ 0 := fun q hq ↦
        eig_ne_zero_of_det_ne_zero (hortho q hq) (heig q hq) (hdet q hq) n
      constructor
      · intro hp_neg; by_contra hge
        have hpos : 0 < eig kx₀ k₀ n :=
          lt_of_le_of_ne (not_lt.mp hge) (Ne.symm (hnz_all (kx₀, k₀) hp₀))
        obtain ⟨q, hq, hq0⟩ := hS.intermediate_value hp hp₀ (heig_cont n) ⟨hp_neg.le, hpos.le⟩
        exact hnz_all q hq hq0
      · intro h0_neg; by_contra hge
        have hpos : 0 < eig p.1 p.2 n := lt_of_le_of_ne (not_lt.mp hge) (Ne.symm (hnz_all p hp))
        obtain ⟨q, hq, hq0⟩ := hS.intermediate_value hp₀ hp (heig_cont n) ⟨h0_neg.le, hpos.le⟩
        exact hnz_all q hq hq0
    by_cases hn : eig kx₀ k₀ n < 0
    · have hnp : eig p.1 p.2 n < 0 := hsign.mpr hn
      simp only [hn, hnp, ↓reduceIte, Complex.mul_re]
      rw [← Complex.ofReal_inv]
      simp; rfl
    · have hnp : ¬eig p.1 p.2 n < 0 := fun h ↦ hn (hsign.mp h)
      simp [hn, hnp]
  have hsum_eq :
      (∫ kx in kx₀..kx₁, ∫ k in k₀..k₁, ∫ x₀ : ℝ, J 1 ![x₀, c, kx, k]) =
        ∑ n : Fin N,
          if eig kx₀ k₀ n < 0 then operatorBandChern L eig v c kx₀ kx₁ k₀ k₁ n else 0 := by
    rw [intervalIntegral.integral_congr fun kx hkx ↦ intervalIntegral.integral_congr fun k hk ↦
      heval_pt (kx, k) ⟨hkx, hk⟩]
    have hterm_k : ∀ n : Fin N, ∀ kx ∈ Set.uIcc kx₀ kx₁, IntervalIntegrable (fun k ↦
        if eig kx₀ k₀ n < 0 then (2 * Real.pi)⁻¹ * (bandOperatorCurvature (eig kx k) (v kx k)
          (matCoordDeriv 1 L ![c, kx, k]) (matCoordDeriv 2 L ![c, kx, k]) n).re else 0)
        volume k₀ k₁ := fun n kx hkx ↦ by
      by_cases hn : eig kx₀ k₀ n < 0
      · simp only [hn, ↓reduceIte]
        have hck := (hcurv_cont n).comp
          ((continuous_const (y := kx)).prodMk continuous_id).continuousOn
          fun k hk ↦ ⟨hkx, hk⟩
        exact (hck.const_mul _).intervalIntegrable
      · simp only [hn, ↓reduceIte]; exact intervalIntegrable_const
    rw [intervalIntegral.integral_congr fun kx hkx ↦
      intervalIntegral.integral_finsetSum fun n _ ↦ hterm_k n kx hkx]
    have hterm_kx : ∀ n : Fin N, IntervalIntegrable (fun kx ↦ ∫ k in k₀..k₁,
        if eig kx₀ k₀ n < 0 then (2 * Real.pi)⁻¹ * (bandOperatorCurvature (eig kx k) (v kx k)
          (matCoordDeriv 1 L ![c, kx, k]) (matCoordDeriv 2 L ![c, kx, k]) n).re else 0)
        volume kx₀ kx₁ := fun n ↦ by
      by_cases hn : eig kx₀ k₀ n < 0
      · simp only [hn, ↓reduceIte]
        exact (continuousOn_intervalIntegral_box
          (f := fun kx k ↦ (2 * Real.pi)⁻¹ * (bandOperatorCurvature (eig kx k) (v kx k)
            (matCoordDeriv 1 L ![c, kx, k]) (matCoordDeriv 2 L ![c, kx, k]) n).re)
          isCompact_uIcc ((hcurv_cont n).const_mul _)).intervalIntegrable
      · simp only [hn, ↓reduceIte, intervalIntegral.integral_zero]; exact intervalIntegrable_const
    rw [intervalIntegral.integral_finsetSum fun n _ ↦ hterm_kx n]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hn : eig kx₀ k₀ n < 0
    · simp only [hn, ↓reduceIte, operatorBandChern_def, intervalIntegral.integral_const_mul]
    · simp [hn]
  rwa [hsum_eq] at houter

/-- Limit of `boxFace1` as $\Lambda \to \infty$ equals the difference of occupied-band asymptotic
first Chern numbers at $X_A$ and $X_{A'}$. -/
theorem tendsto_boxFace1_resolventChernSimonsCurrent {N : ℕ}
    (L : Vec3R → Matrix (Fin N) (Fin N) ℂ) (X_A' X_A kx₀ kx₁ k₀ k₁ : ℝ)
    (eigA' eigA : ℝ → ℝ → Fin N → ℝ) (vA' vA : ℝ → ℝ → Fin N → Fin N → ℂ)
    (hL' : ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁,
      ∀ a b, ContDiffAt ℝ 1 (fun q ↦ L q a b) ![X_A', p.1, p.2])
    (hH' : ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁, (L ![X_A', p.1, p.2]).IsHermitian)
    (hdet' : ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁, (L ![X_A', p.1, p.2]).det ≠ 0)
    (hortho' : ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁,
      ∀ m n : Fin N, hermitianInner (vA' p.1 p.2 m) (vA' p.1 p.2 n) = if m = n then 1 else 0)
    (heig' : ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁,
      ∀ n : Fin N, L ![X_A', p.1, p.2] *ᵥ vA' p.1 p.2 n = (eigA' p.1 p.2 n : ℂ) • vA' p.1 p.2 n)
    (hdist' : ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁,
      ∀ m n : Fin N, m ≠ n → eigA' p.1 p.2 m ≠ eigA' p.1 p.2 n)
    (heig_cont' : ∀ n : Fin N,
      ContinuousOn (fun p : ℝ × ℝ ↦ eigA' p.1 p.2 n) (Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁))
    (hcurv_cont' : ∀ n : Fin N,
      ContinuousOn (fun p : ℝ × ℝ ↦ (bandOperatorCurvature (eigA' p.1 p.2) (vA' p.1 p.2)
        (matCoordDeriv 1 L ![X_A', p.1, p.2]) (matCoordDeriv 2 L ![X_A', p.1, p.2]) n).re)
        (Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁))
    (hL : ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁,
      ∀ a b, ContDiffAt ℝ 1 (fun q ↦ L q a b) ![X_A, p.1, p.2])
    (hH : ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁, (L ![X_A, p.1, p.2]).IsHermitian)
    (hdet : ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁, (L ![X_A, p.1, p.2]).det ≠ 0)
    (hortho : ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁,
      ∀ m n : Fin N, hermitianInner (vA p.1 p.2 m) (vA p.1 p.2 n) = if m = n then 1 else 0)
    (heig : ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁,
      ∀ n : Fin N, L ![X_A, p.1, p.2] *ᵥ vA p.1 p.2 n = (eigA p.1 p.2 n : ℂ) • vA p.1 p.2 n)
    (hdist : ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁,
      ∀ m n : Fin N, m ≠ n → eigA p.1 p.2 m ≠ eigA p.1 p.2 n)
    (heig_cont : ∀ n : Fin N,
      ContinuousOn (fun p : ℝ × ℝ ↦ eigA p.1 p.2 n) (Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁))
    (hcurv_cont : ∀ n : Fin N,
      ContinuousOn (fun p : ℝ × ℝ ↦ (bandOperatorCurvature (eigA p.1 p.2) (vA p.1 p.2)
        (matCoordDeriv 1 L ![X_A, p.1, p.2]) (matCoordDeriv 2 L ![X_A, p.1, p.2]) n).re)
        (Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁)) :
    Tendsto (fun Λ : ℝ ↦ boxFace1
      (resolventChernSimonsCurrent (operatorResolventInv L)
        (fun y ↦ (operatorResolventInv L y)⁻¹)) (-Λ) Λ X_A' X_A kx₀ kx₁ k₀ k₁)
      atTop (𝓝 ((∑ n : Fin N,
          if eigA kx₀ k₀ n < 0 then operatorBandChern L eigA vA X_A kx₀ kx₁ k₀ k₁ n else 0) -
        (∑ n : Fin N,
          if eigA' kx₀ k₀ n < 0 then
            operatorBandChern L eigA' vA' X_A' kx₀ kx₁ k₀ k₁ n else 0))) := by
  have hA := tendsto_face1_oneSide L X_A kx₀ kx₁ k₀ k₁ eigA vA
    hL hH hdet hortho heig hdist heig_cont hcurv_cont
  have hA' := tendsto_face1_oneSide L X_A' kx₀ kx₁ k₀ k₁ eigA' vA'
    hL' hH' hdet' hortho' heig' hdist' heig_cont' hcurv_cont'
  simpa only [boxFace1_apply] using hA.sub hA'


end Papers.arxiv_2202_08643
