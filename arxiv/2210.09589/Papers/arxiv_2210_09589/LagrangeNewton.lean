module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Kanzow, Alexandra Schwarz, Felix Weiß, "The Sparse(st) Optimization Problem:
Reformulations, Optimality, Stationarity, and Numerical Results", arXiv:2210.09589 (v1,
preprint dated October 6, 2022; arXiv submission 2022-10-18), https://arxiv.org/abs/2210.09589.
Original paper copyright (c) 2022 Christian Kanzow, Alexandra Schwarz, Felix Weiß, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2210_09589.NCPFunctions
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Lagrange-Newton-Type KKT Operators and Full-System BD-Regularity

Nonsmooth KKT operators and BD-regularity for the full Lagrange-Newton system from
`arXiv:2210.09589v1` (Section 6, lines 1267–1335 and 1435–1445):

1. **Full, reduced, and complementarity-augmented KKT operators (`kktOperatorT`,
   `reducedKKTOperator`, `complKKTOperator`)**:
   definition of the three nonsmooth KKT systems $T$, $T_{red}$, and $T_C$, and exact
   identifications of their zero sets with KKT points of `(SPOsq)`.
2. **Smooth-block Fréchet derivatives and Bouligand subdifferential structure**:
   Fréchet derivatives of `hadamard`, `∇ₓ L^{SP}`, and `kktOperatorT`, bilinear expansion of
   `(spoSqNLP f g h ρ).lagrangianSecondDeriv`, and characterization of
   `VariationalAnalysis.bouligandJacobian (kktOperatorT φ f g h ρ)`.
3. **Theorem 6.1 (`TKKT`)**:
   every solution $z^* = (x^*, y^*, \lambda^*, \mu^*, \gamma^*)$ of $T(z) = 0$ with $\rho > 0$
   and $f, g, h \in C^2$ satisfying `SP-LICQ` and `strong SP-SOSC` is a BD-regular point of $T$
   for $\phi \in \{\phi_m, \phi_{FB}\}$.

## Main declarations

- `kktOperatorT`, `kktOperatorT_apply`, `kktOperatorT_eq_zero_iff`.
- `reducedKKTOperator`, `reducedKKTOperator_apply`, `reducedKKTOperator_eq_zero_iff`.
- `complKKTOperator`, `complKKTOperator_apply`, `complKKTOperator_eq_zero_iff`,
  `kktOperatorT_eq_zero_of_complKKTOperator_eq_zero`.
- `isBDRegular_kktOperatorT`.

## Source correspondence

Corresponds to `PaperUmformulierung.tex` Section 6:
- Lines 1268–1284: `kktOperatorT`, `kktOperatorT_eq_zero_iff`.
- Theorem 6.1 (`TKKT`, lines 1295–1315): `isBDRegular_kktOperatorT`.
- Lines 1320–1335: `reducedKKTOperator`, `reducedKKTOperator_eq_zero_iff`.
- Lines 1435–1445: `complKKTOperator`, `complKKTOperator_eq_zero_iff`,
  `kktOperatorT_eq_zero_of_complKKTOperator_eq_zero`.
-/

public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2210_09589

/-! ### 1. Full, Reduced, and Complementarity-Augmented KKT Operators -/

section KKTOperators

/-- Full nonsmooth KKT operator `T(x, y, λ, μ, γ)` for `(SPOsq)` using NCP-function `φ`. -/
noncomputable def kktOperatorT {n m p : ℕ} (φ : ℝ → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) :=
  let (x, y, lam, mu, gam) := z
  (∇ (fun u ↦ lagrangianSP f g h u lam mu) x + hadamard gam y,
   ρ • (y - allOnes n) + hadamard gam x,
   ncpMap φ (-g x) lam,
   h x,
   hadamard x y)

/-- Component evaluation formula for `kktOperatorT`. -/
@[grind =] theorem kktOperatorT_apply {n m p : ℕ} (φ : ℝ → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) (gam : EuclideanSpace ℝ (Fin n)) :
    kktOperatorT φ f g h ρ (x, y, lam, mu, gam) =
      (∇ (fun u ↦ lagrangianSP f g h u lam mu) x + hadamard gam y,
       ρ • (y - allOnes n) + hadamard gam x,
       ncpMap φ (-g x) lam,
       h x,
       hadamard x y) := by rfl

/-- When `φ` is an NCP-function, `T(x, y, λ, μ, γ) = 0` iff `(x, y, λ, μ, γ)` is a KKT point
of `(SPOsq)`. -/
theorem kktOperatorT_eq_zero_iff {n m p : ℕ} {φ : ℝ → ℝ → ℝ} (hφ : IsNCPFunction φ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    {mu : EuclideanSpace ℝ (Fin p)} {gam : EuclideanSpace ℝ (Fin n)} :
    kktOperatorT φ f g h ρ (x, y, lam, mu, gam) = 0 ↔
      IsKKTSPOSq f g h ρ x y lam mu gam := by
  simp only [kktOperatorT_apply, Prod.mk_eq_zero, ncpMap_eq_zero_iff hφ, isKKTSPOSq_iff,
    hadamard_eq_zero_iff, PiLp.neg_apply, Left.nonneg_neg_iff]
  constructor
  · rintro ⟨h1, h2, ⟨hg, hlam, hcomp⟩, h4, h5⟩
    exact ⟨h1, h2, hlam, hg, fun j ↦ by linarith [hcomp j], h4, h5⟩
  · rintro ⟨h1, h2, hlam, hg, hcomp, h4, h5⟩
    exact ⟨h1, h2, ⟨hg, hlam, fun j ↦ by linarith [hcomp j]⟩, h4, h5⟩

/-- Reduced KKT operator `T_{red}(x, λ, μ, γ)` obtained by eliminating `y = e - (γ ∘ x)/ρ`. -/
noncomputable def reducedKKTOperator {n m p : ℕ} (φ : ℝ → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ)
    (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) :=
  let (x, lam, mu, gam) := w
  let yRed := allOnes n - ρ⁻¹ • hadamard gam x
  (∇ (fun u ↦ lagrangianSP f g h u lam mu) x + hadamard gam yRed,
   ncpMap φ (-g x) lam,
   h x,
   hadamard x yRed)

/-- Component evaluation formula for `reducedKKTOperator`. -/
@[grind =] theorem reducedKKTOperator_apply {n m p : ℕ} (φ : ℝ → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) (gam : EuclideanSpace ℝ (Fin n)) :
    reducedKKTOperator φ f g h ρ (x, lam, mu, gam) =
      (∇ (fun u ↦ lagrangianSP f g h u lam mu) x +
         hadamard gam (allOnes n - ρ⁻¹ • hadamard gam x),
       ncpMap φ (-g x) lam,
       h x,
       hadamard x (allOnes n - ρ⁻¹ • hadamard gam x)) := by rfl

/-- For `ρ ≠ 0` and an NCP-function `φ`, `T_{red}(x, λ, μ, γ) = 0` iff
`(x, e - (γ ∘ x)/ρ, λ, μ, γ)` is a KKT point of `(SPOsq)`. -/
theorem reducedKKTOperator_eq_zero_iff {n m p : ℕ} {φ : ℝ → ℝ → ℝ} (hφ : IsNCPFunction φ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ} (hρ : ρ ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    {mu : EuclideanSpace ℝ (Fin p)} {gam : EuclideanSpace ℝ (Fin n)} :
    reducedKKTOperator φ f g h ρ (x, lam, mu, gam) = 0 ↔
      IsKKTSPOSq f g h ρ x (allOnes n - ρ⁻¹ • hadamard gam x) lam mu gam := by
  rw [← kktOperatorT_eq_zero_iff hφ]
  have hy_eq : ρ • ((allOnes n - ρ⁻¹ • hadamard gam x) - allOnes n) + hadamard gam x = 0 := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, allOnes_apply, hadamard_apply,
      PiLp.zero_apply, smul_eq_mul]
    field_simp [hρ]
    ring
  simp only [reducedKKTOperator_apply, kktOperatorT_apply, hy_eq, Prod.mk_eq_zero, true_and]

/-- Complementarity-augmented KKT operator `T_C(x, y, λ, μ, γ)` replacing `x ∘ y = 0` with
`Φ(x, y) = 0` for nonnegativity-constrained problems `x ≥ 0`. -/
noncomputable def complKKTOperator {n m p : ℕ} (φg φxy : ℝ → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) :=
  let (x, y, lam, mu, gam) := z
  (∇ (fun u ↦ lagrangianSP f g h u lam mu) x + hadamard gam y,
   ρ • (y - allOnes n) + hadamard gam x,
   ncpMap φg (-g x) lam,
   h x,
   ncpMap φxy x y)

/-- Component evaluation formula for `complKKTOperator`. -/
@[grind =] theorem complKKTOperator_apply {n m p : ℕ} (φg φxy : ℝ → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) (gam : EuclideanSpace ℝ (Fin n)) :
    complKKTOperator φg φxy f g h ρ (x, y, lam, mu, gam) =
      (∇ (fun u ↦ lagrangianSP f g h u lam mu) x + hadamard gam y,
       ρ • (y - allOnes n) + hadamard gam x,
       ncpMap φg (-g x) lam,
       h x,
       ncpMap φxy x y) := by rfl

/-- When `φg` and `φxy` are NCP-functions, `T_C(x, y, λ, μ, γ) = 0` iff `(x, y, λ, μ, γ)` is a
KKT point of `(SPOsq)` with `x ≥ 0` and `y ≥ 0`. -/
theorem complKKTOperator_eq_zero_iff {n m p : ℕ} {φg φxy : ℝ → ℝ → ℝ}
    (hφg : IsNCPFunction φg) (hφxy : IsNCPFunction φxy)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    {mu : EuclideanSpace ℝ (Fin p)} {gam : EuclideanSpace ℝ (Fin n)} :
    complKKTOperator φg φxy f g h ρ (x, y, lam, mu, gam) = 0 ↔
      IsKKTSPOSq f g h ρ x y lam mu gam ∧ (∀ i : Fin n, 0 ≤ x i) ∧ (∀ i : Fin n, 0 ≤ y i) := by
  rw [← kktOperatorT_eq_zero_iff hφg]
  simp only [complKKTOperator_apply, kktOperatorT_apply, Prod.mk_eq_zero, ncpMap_eq_zero_iff hφxy]
  constructor
  · rintro ⟨h1, h2, h3, h4, hx, hy, hxy⟩
    exact ⟨⟨h1, h2, h3, h4, hxy⟩, hx, hy⟩
  · rintro ⟨⟨h1, h2, h3, h4, hxy⟩, hx, hy⟩
    exact ⟨h1, h2, h3, h4, hx, hy, hxy⟩

/-- Every zero of `T_C` is a zero of `T`. -/
theorem kktOperatorT_eq_zero_of_complKKTOperator_eq_zero {n m p : ℕ} {φg φxy : ℝ → ℝ → ℝ}
    (hφxy : IsNCPFunction φxy)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)}
    (hz : complKKTOperator φg φxy f g h ρ z = 0) :
    kktOperatorT φg f g h ρ z = 0 := by
  rcases z with ⟨x, y, lam, mu, gam⟩
  simp only [complKKTOperator_apply, kktOperatorT_apply, Prod.mk_eq_zero,
    ncpMap_eq_zero_iff hφxy] at hz ⊢
  exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.2.2⟩

end KKTOperators

/-! ### 2. Smooth-Block Derivatives and Bouligand Subdifferential Characterization -/

section SmoothBlocks

private noncomputable def dualToEucl {n : ℕ} :
    StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv

private lemma dualToEucl_apply {n : ℕ} (L : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) :
    dualToEucl L = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L := rfl

private lemma tendsto_euclidean {k : ℕ} {u : ℕ → EuclideanSpace ℝ (Fin k)}
    {x : EuclideanSpace ℝ (Fin k)} :
    Tendsto u atTop (𝓝 x) ↔ ∀ i : Fin k, Tendsto (fun m ↦ u m i) atTop (𝓝 (x i)) := by
  let e := WithLp.linearEquiv 2 ℝ (Fin k → ℝ)
  refine ⟨fun h i ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto x).comp h, fun h ↦ ?_⟩
  have hpi : Tendsto (fun m i ↦ u m i) atTop (𝓝 fun i ↦ x i) := tendsto_pi_nhds.2 h
  exact ((e.symm.toContinuousLinearMap.continuous.tendsto (fun i ↦ x i)).comp hpi :
    Tendsto (fun m ↦ e.symm.toContinuousLinearMap (fun i ↦ u m i)) atTop
      (𝓝 (e.symm.toContinuousLinearMap (fun i ↦ x i))))

/-- Componentwise characterization of `HasFDerivAt` into `EuclideanSpace ℝ (Fin k)`. -/
theorem hasFDerivAt_to_euclidean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {f : E → EuclideanSpace ℝ (Fin k)} {f' : E →L[ℝ] EuclideanSpace ℝ (Fin k)} {x : E} :
    HasFDerivAt f f' x ↔
      ∀ i : Fin k, HasFDerivAt (fun z ↦ f z i) ((EuclideanSpace.proj (𝕜 := ℝ) i).comp f') x := by
  let e := WithLp.linearEquiv 2 ℝ (Fin k → ℝ)
  refine ⟨fun h i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x h, fun h ↦ ?_⟩
  have hcomp := e.symm.toContinuousLinearMap.hasFDerivAt.comp x (hasFDerivAt_pi.2 h)
  refine hcomp.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v; ext i; rfl

/-- Componentwise characterization of `ContDiffAt` into `EuclideanSpace ℝ (Fin k)`. -/
theorem contDiffAt_to_euclidean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {r : WithTop ℕ∞} {f : E → EuclideanSpace ℝ (Fin k)} {x : E} :
    ContDiffAt ℝ r f x ↔ ∀ i : Fin k, ContDiffAt ℝ r (fun z ↦ f z i) x := by
  let e := WithLp.linearEquiv 2 ℝ (Fin k → ℝ)
  refine ⟨fun h i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x h, fun h ↦ ?_⟩
  exact e.symm.toContinuousLinearMap.contDiff.contDiffAt.comp x (contDiffAt_pi.2 h)

/-- Componentwise characterization of `ContDiff` into `EuclideanSpace ℝ (Fin k)`. -/
theorem contDiff_to_euclidean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {r : WithTop ℕ∞} {f : E → EuclideanSpace ℝ (Fin k)} :
    ContDiff ℝ r f ↔ ∀ i : Fin k, ContDiff ℝ r (fun z ↦ f z i) := by
  let e := WithLp.linearEquiv 2 ℝ (Fin k → ℝ)
  refine ⟨fun h i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp h, fun h ↦ ?_⟩
  exact e.symm.toContinuousLinearMap.contDiff.comp (contDiff_pi.2 h)

private lemma spoSqNLP_contDiffAt_components {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (ρ : ℝ)
    {xStar yStar : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f xStar)
    (hg : ContDiffAt ℝ 2 g xStar) (hh : ContDiffAt ℝ 2 h xStar) :
    ContDiffAt ℝ 2 (spoSqNLP f g h ρ).obj (xStar, yStar) ∧
    (∀ k, ContDiffAt ℝ 2 ((spoSqNLP f g h ρ).eqCon k) (xStar, yStar)) ∧
    (∀ j, ContDiffAt ℝ 2 ((spoSqNLP f g h ρ).ineqCon j) (xStar, yStar)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [spoSqNLP_obj]
    simp_rw [spoSqObj_apply]
    exact (hf.comp (xStar, yStar) contDiffAt_fst).add
      (contDiffAt_const.mul (ContDiffAt.sum fun i _ ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (xStar, yStar)
          contDiffAt_snd).mul
          (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (xStar, yStar)
            contDiffAt_snd).sub contDiffAt_const)))
  · rintro (k | i)
    · rw [spoSqNLP_eqCon_inl]
      exact (contDiffAt_euclidean_iff.1 hh k).comp (xStar, yStar) contDiffAt_fst
    · rw [spoSqNLP_eqCon_inr]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (xStar, yStar)
        contDiffAt_fst).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (xStar, yStar) contDiffAt_snd)
  · intro j
    rw [spoSqNLP_ineqCon]
    exact ((contDiffAt_euclidean_iff.1 hg j).comp (xStar, yStar) contDiffAt_fst).neg

/-- Fréchet derivative `(u, v) ↦ b ∘ u + a ∘ v` of the Hadamard product at `(a, b)`. -/
noncomputable def hadamardDerivCLM {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ({ toFun := fun d ↦ hadamard b d.1 + hadamard a d.2
     map_add' := fun d₁ d₂ ↦ by
       dsimp only [Prod.fst_add, Prod.snd_add]
       rw [hadamard_add_right, hadamard_add_right]
       abel
     map_smul' := fun c d ↦ by
       dsimp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
       rw [hadamard_smul_right, hadamard_smul_right, smul_add] } :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)).toContinuousLinearMap

/-- Evaluation of `hadamardDerivCLM`. -/
@[simp, grind =] theorem hadamardDerivCLM_apply {n : ℕ}
    (a b u v : EuclideanSpace ℝ (Fin n)) :
    hadamardDerivCLM a b (u, v) = hadamard b u + hadamard a v := by rfl

private lemma hasFDerivAt_hadamard {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ hadamard p.1 p.2)
      (hadamardDerivCLM a b) (a, b) := by
  rw [hasFDerivAt_to_euclidean]
  intro i
  simp_rw [hadamard_apply]
  let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  let sndL := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (a, b) fstL.hasFDerivAt).fun_mul
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (a, b) sndL.hasFDerivAt)
  refine h1.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply, hadamardDerivCLM_apply,
    PiLp.add_apply, hadamard_apply, add_apply, smul_apply, fstL, sndL, Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- Chain rule for the Hadamard product of two Fréchet-differentiable maps. -/
theorem hasFDerivAt_hadamard_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f₁ f₂ : E → EuclideanSpace ℝ (Fin n)}
    {f₁' f₂' : E →L[ℝ] EuclideanSpace ℝ (Fin n)} {x : E}
    (hf₁ : HasFDerivAt f₁ f₁' x) (hf₂ : HasFDerivAt f₂ f₂' x) :
    HasFDerivAt (fun z ↦ hadamard (f₁ z) (f₂ z))
      ((hadamardDerivCLM (f₁ x) (f₂ x)).comp (f₁'.prod f₂')) x :=
  HasFDerivAt.comp (f := fun z ↦ (f₁ z, f₂ z)) (g := fun p ↦ hadamard p.1 p.2) x
    (hasFDerivAt_hadamard (f₁ x) (f₂ x)) (hf₁.prodMk hf₂)

/-- Derivative linear map of `(x, λ, μ) ↦ ∇ₓ L^{SP}(x, λ, μ)`. -/
noncomputable def gradLagrangianSPDerivCLM {n m p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p)) →L[ℝ]
      EuclideanSpace ℝ (Fin n) :=
  ((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ({ toFun := fun d ↦
          fderiv ℝ (fderiv ℝ f) x d.1 +
            (∑ j : Fin m, lam j • fderiv ℝ (fderiv ℝ (fun u ↦ g u j)) x d.1) +
            (∑ k : Fin p, mu k • fderiv ℝ (fderiv ℝ (fun u ↦ h u k)) x d.1) +
            (∑ j : Fin m, d.2.1 j • fderiv ℝ (fun u ↦ g u j) x) +
            (∑ k : Fin p, d.2.2 k • fderiv ℝ (fun u ↦ h u k) x)
       map_add' := fun d₁ d₂ ↦ by
         rcases d₁ with ⟨dx₁, dlam₁, dmu₁⟩; rcases d₂ with ⟨dx₂, dlam₂, dmu₂⟩
         simp only [Prod.mk_add_mk, PiLp.add_apply, map_add, smul_add, add_smul,
           Finset.sum_add_distrib]
         abel
       map_smul' := fun c d ↦ by
         rcases d with ⟨dx, dlam, dmu⟩
         simp only [Prod.smul_mk, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, map_smul,
           smul_add, Finset.smul_sum, smul_smul, mul_comm (lam _) c, mul_comm (mu _) c] } :
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p)) →ₗ[ℝ]
        StrongDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap

/-- Fréchet differentiability of `(x, λ, μ) ↦ ∇ₓ L^{SP}(x, λ, μ)` for $C^2$ data. -/
theorem hasFDerivAt_grad_lagrangianSP {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p))
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) :
    HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) ↦
        ∇ (fun u ↦ lagrangianSP f g h u q.2.1 q.2.2) q.1)
      (gradLagrangianSPDerivCLM f g h x lam mu) (x, lam, mu) := by
  let Q := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p)
  let Lsp (q : Q) : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    fderiv ℝ f q.1 +
      (∑ j : Fin m, q.2.1 j • fderiv ℝ (fun u ↦ g u j) q.1) +
      (∑ k : Fin p, q.2.2 k • fderiv ℝ (fun u ↦ h u k) q.1)
  have hev : (fun q : Q ↦ ∇ (fun u ↦ lagrangianSP f g h u q.2.1 q.2.2) q.1) =ᶠ[𝓝 (x, lam, mu)]
      fun q ↦ dualToEucl (Lsp q) := by
    have hnear : ∀ᶠ u in 𝓝 x,
        DifferentiableAt ℝ f u ∧ DifferentiableAt ℝ g u ∧ DifferentiableAt ℝ h u := by
      filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num),
        hh.eventually (by norm_num)] with u hfu hgu hhu
      exact ⟨hfu.differentiableAt (by norm_num), hgu.differentiableAt (by norm_num),
        hhu.differentiableAt (by norm_num)⟩
    filter_upwards [(continuous_fst.tendsto (x, lam, mu)).eventually hnear] with q ⟨hfq, hgq, hhq⟩
    rw [gradient, ← dualToEucl_apply]
    congr 1
    let Lf : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun u ↦ f u + (∑ j : Fin m, q.2.1 j * g u j) + (∑ k : Fin p, q.2.2 k * h u k)
    have hLf : HasFDerivAt Lf (Lsp q) q.1 :=
      (hfq.hasFDerivAt.fun_add
        (HasFDerivAt.fun_sum fun j _ ↦
          ((differentiableAt_euclidean_iff.1 hgq j).hasFDerivAt).const_mul (q.2.1 j))).fun_add
        (HasFDerivAt.fun_sum fun k _ ↦
          ((differentiableAt_euclidean_iff.1 hhq k).hasFDerivAt).const_mul (q.2.2 k))
    exact (hLf.congr_of_eventuallyEq
      (.of_forall fun u ↦ lagrangianSP_apply f g h u q.2.1 q.2.2)).fderiv
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
  let fst1 : Q →L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearMap.fst ℝ _ _
  let snd1 : Q →L[ℝ] EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) :=
    ContinuousLinearMap.snd ℝ _ _
  let fst2 : Q →L[ℝ] EuclideanSpace ℝ (Fin m) := (ContinuousLinearMap.fst ℝ _ _).comp snd1
  let snd2 : Q →L[ℝ] EuclideanSpace ℝ (Fin p) := (ContinuousLinearMap.snd ℝ _ _).comp snd1
  have hf2 : HasFDerivAt (fun q : Q ↦ fderiv ℝ f q.1)
      ((fderiv ℝ (fderiv ℝ f) x).comp fst1) (x, lam, mu) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp
      (x, lam, mu) fst1.hasFDerivAt
  have hg2 (j : Fin m) : HasFDerivAt (fun q : Q ↦ q.2.1 j • fderiv ℝ (fun u ↦ g u j) q.1)
      (((EuclideanSpace.proj (𝕜 := ℝ) j).comp fst2).smulRight (fderiv ℝ (fun u ↦ g u j) x) +
        lam j • ((fderiv ℝ (fderiv ℝ (fun u ↦ g u j)) x).comp fst1)) (x, lam, mu) := by
    have hgj : ContDiffAt ℝ 2 (fun u ↦ g u j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp x hg
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp (x, lam, mu)
      fst2.hasFDerivAt).smul
      (((hgj.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp
        (x, lam, mu) fst1.hasFDerivAt)
    rw [add_comm] at h1
    exact h1
  have hh2 (k : Fin p) : HasFDerivAt (fun q : Q ↦ q.2.2 k • fderiv ℝ (fun u ↦ h u k) q.1)
      (((EuclideanSpace.proj (𝕜 := ℝ) k).comp snd2).smulRight (fderiv ℝ (fun u ↦ h u k) x) +
        mu k • ((fderiv ℝ (fderiv ℝ (fun u ↦ h u k)) x).comp fst1)) (x, lam, mu) := by
    have hhk : ContDiffAt ℝ 2 (fun u ↦ h u k) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp x hh
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp (x, lam, mu)
      snd2.hasFDerivAt).smul
      (((hhk.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp
        (x, lam, mu) fst1.hasFDerivAt)
    rw [add_comm] at h1
    exact h1
  have hsum_g : HasFDerivAt
      (fun q : Q ↦ ∑ j : Fin m, q.2.1 j • fderiv ℝ (fun u ↦ g u j) q.1)
      (∑ j : Fin m,
        (((EuclideanSpace.proj (𝕜 := ℝ) j).comp fst2).smulRight (fderiv ℝ (fun u ↦ g u j) x) +
          lam j • ((fderiv ℝ (fderiv ℝ (fun u ↦ g u j)) x).comp fst1))) (x, lam, mu) :=
    HasFDerivAt.fun_sum fun j _ ↦ hg2 j
  have hsum_h : HasFDerivAt
      (fun q : Q ↦ ∑ k : Fin p, q.2.2 k • fderiv ℝ (fun u ↦ h u k) q.1)
      (∑ k : Fin p,
        (((EuclideanSpace.proj (𝕜 := ℝ) k).comp snd2).smulRight (fderiv ℝ (fun u ↦ h u k) x) +
          mu k • ((fderiv ℝ (fderiv ℝ (fun u ↦ h u k)) x).comp fst1))) (x, lam, mu) :=
    HasFDerivAt.fun_sum fun k _ ↦ hh2 k
  have htot := (hf2.fun_add hsum_g).fun_add hsum_h
  have hLsp : HasFDerivAt Lsp
      ({ toFun := fun d ↦
            fderiv ℝ (fderiv ℝ f) x d.1 +
              (∑ j : Fin m, lam j • fderiv ℝ (fderiv ℝ (fun u ↦ g u j)) x d.1) +
              (∑ k : Fin p, mu k • fderiv ℝ (fderiv ℝ (fun u ↦ h u k)) x d.1) +
              (∑ j : Fin m, d.2.1 j • fderiv ℝ (fun u ↦ g u j) x) +
              (∑ k : Fin p, d.2.2 k • fderiv ℝ (fun u ↦ h u k) x)
         map_add' := fun d₁ d₂ ↦ by
           rcases d₁ with ⟨dx₁, dlam₁, dmu₁⟩; rcases d₂ with ⟨dx₂, dlam₂, dmu₂⟩
           simp only [Prod.mk_add_mk, PiLp.add_apply, map_add, smul_add, add_smul,
             Finset.sum_add_distrib]
           abel
         map_smul' := fun c d ↦ by
           rcases d with ⟨dx, dlam, dmu⟩
           simp only [Prod.smul_mk, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul,
             map_smul, smul_add, Finset.smul_sum, smul_smul, mul_comm (lam _) c,
             mul_comm (mu _) c] } :
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p)) →ₗ[ℝ]
          StrongDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap
      (x, lam, mu) := by
    refine htot.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨dx, dlam, dmu⟩
    apply ContinuousLinearMap.ext; intro v
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, smul_eq_mul,
      fst1, fst2, snd2, snd1, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Finset.sum_add_distrib]
    change fderiv ℝ (fderiv ℝ f) x dx v +
        ((∑ j, dlam j * fderiv ℝ (fun u ↦ g u j) x v) +
          ∑ j, lam j * fderiv ℝ (fderiv ℝ (fun u ↦ g u j)) x dx v) +
        ((∑ k, dmu k * fderiv ℝ (fun u ↦ h u k) x v) +
          ∑ k, mu k * fderiv ℝ (fderiv ℝ (fun u ↦ h u k)) x dx v) = _
    abel
  exact (dualToEucl.toContinuousLinearMap.hasFDerivAt.comp (x, lam, mu) hLsp).congr_fderiv
    (ContinuousLinearMap.ext fun d ↦ by
      simp only [gradLagrangianSPDerivCLM, dualToEucl, ContinuousLinearMap.comp_apply,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk])

private lemma spoSqNLP_lagrangianSecondDeriv_bilinear {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) (gam : EuclideanSpace ℝ (Fin n))
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x)
    (dx dy v w : EuclideanSpace ℝ (Fin n)) :
    (spoSqNLP f g h ρ).lagrangianSecondDeriv (x, y)
        (Sum.elim (-mu.ofLp) (-gam.ofLp)) lam.ofLp (dx, dy) (v, w) =
      fderiv ℝ (fderiv ℝ f) x dx v +
        (∑ j : Fin m, lam j * fderiv ℝ (fderiv ℝ (fun u ↦ g u j)) x dx v) +
        (∑ k : Fin p, mu k * fderiv ℝ (fderiv ℝ (fun u ↦ h u k)) x dx v) +
        ⟪hadamard gam dy, v⟫_ℝ + ⟪hadamard gam dx, w⟫_ℝ + ρ * ⟪dy, w⟫_ℝ := by
  let P := spoSqNLP f g h ρ
  let μP := Sum.elim (-mu.ofLp) (-gam.ofLp)
  let lamP := lam.ofLp
  obtain ⟨ho_cd, heq_cd, hineq_cd⟩ := spoSqNLP_contDiffAt_components ρ hf hg hh
  have hsymm : P.lagrangianSecondDeriv (x, y) μP lamP (dx, dy) (v, w) =
      P.lagrangianSecondDeriv (x, y) μP lamP (v, w) (dx, dy) :=
    P.lagrangianSecondDeriv_symm μP lamP ho_cd heq_cd hineq_cd (dx, dy) (v, w)
  have hpol : 2 * P.lagrangianSecondDeriv (x, y) μP lamP (dx, dy) (v, w) =
      P.lagrangianSecondDeriv (x, y) μP lamP (dx + v, dy + w) (dx + v, dy + w) -
      P.lagrangianSecondDeriv (x, y) μP lamP (dx, dy) (dx, dy) -
      P.lagrangianSecondDeriv (x, y) μP lamP (v, w) (v, w) := by
    have h1 := map_add (P.lagrangianSecondDeriv (x, y) μP lamP) (dx, dy) (v, w)
    have h2 : P.lagrangianSecondDeriv (x, y) μP lamP (dx + v, dy + w) (dx + v, dy + w) =
        P.lagrangianSecondDeriv (x, y) μP lamP (dx, dy) (dx, dy) +
        P.lagrangianSecondDeriv (x, y) μP lamP (dx, dy) (v, w) +
        P.lagrangianSecondDeriv (x, y) μP lamP (v, w) (dx, dy) +
        P.lagrangianSecondDeriv (x, y) μP lamP (v, w) (v, w) := by
      rw [show (dx + v, dy + w) = (dx, dy) + (v, w) from rfl, h1]
      simp only [add_apply, map_add]; ring
    linarith
  have hdiag (a b : EuclideanSpace ℝ (Fin n)) :
      P.lagrangianSecondDeriv (x, y) μP lamP (a, b) (a, b) =
        fderiv ℝ (fderiv ℝ f) x a a +
          (∑ j : Fin m, lam j * fderiv ℝ (fderiv ℝ (fun u ↦ g u j)) x a a) +
          (∑ k : Fin p, mu k * fderiv ℝ (fderiv ℝ (fun u ↦ h u k)) x a a) +
          2 * ⟪gam, hadamard a b⟫_ℝ + ρ * ‖b‖ ^ 2 := by
    rw [spoSqNLP_lagrangianSecondDeriv_eq ρ lam mu gam hf hg hh a b]
    have hLsp_eq : Optimization.hessianMatrix (fun u ↦ lagrangianSP f g h u lam mu) x =
        Optimization.hessianMatrix f x +
          (∑ j : Fin m, lam j • Optimization.hessianMatrix (fun u ↦ g u j) x) +
          (∑ k : Fin p, mu k • Optimization.hessianMatrix (fun u ↦ h u k) x) := by
      ext r s
      simp only [Optimization.hessianMatrix_apply, Matrix.add_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
      have hf2 : HasFDerivAt (fun u ↦ fderiv ℝ f u) (fderiv ℝ (fderiv ℝ f) x) x :=
        ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      have hg2 (j : Fin m) : HasFDerivAt (fun u ↦ fderiv ℝ (fun z ↦ g z j) u)
          (fderiv ℝ (fderiv ℝ (fun z ↦ g z j)) x) x :=
        (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp x hg).fderiv_right
          (m := 1) (by norm_num)).differentiableAt one_ne_zero |>.hasFDerivAt
      have hh2 (k : Fin p) : HasFDerivAt (fun u ↦ fderiv ℝ (fun z ↦ h z k) u)
          (fderiv ℝ (fderiv ℝ (fun z ↦ h z k)) x) x :=
        (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp x hh).fderiv_right
          (m := 1) (by norm_num)).differentiableAt one_ne_zero |>.hasFDerivAt
      have hev_fderiv : fderiv ℝ (fun u ↦ lagrangianSP f g h u lam mu) =ᶠ[𝓝 x]
          fun u ↦ fderiv ℝ f u +
            (∑ j : Fin m, lam j • fderiv ℝ (fun z ↦ g z j) u) +
            (∑ k : Fin p, mu k • fderiv ℝ (fun z ↦ h z k) u) := by
        filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num),
          hh.eventually (by norm_num)] with u hfu hgu hhu
        let Lf : EuclideanSpace ℝ (Fin n) → ℝ :=
          fun z ↦ f z + (∑ j : Fin m, lam j * g z j) + (∑ k : Fin p, mu k * h z k)
        have hLf : HasFDerivAt Lf (fderiv ℝ f u +
            (∑ j : Fin m, lam j • fderiv ℝ (fun z ↦ g z j) u) +
            (∑ k : Fin p, mu k • fderiv ℝ (fun z ↦ h z k) u)) u :=
          (((hfu.differentiableAt (by norm_num)).hasFDerivAt).fun_add
            (HasFDerivAt.fun_sum fun j _ ↦
              ((differentiableAt_euclidean_iff.1
                (hgu.differentiableAt (by norm_num)) j).hasFDerivAt).const_mul (lam j))).fun_add
            (HasFDerivAt.fun_sum fun k _ ↦
              ((differentiableAt_euclidean_iff.1
                (hhu.differentiableAt (by norm_num)) k).hasFDerivAt).const_mul (mu k))
        exact (hLf.congr_of_eventuallyEq
          (.of_forall fun z ↦ lagrangianSP_apply f g h z lam mu)).fderiv
      rw [hev_fderiv.fderiv_eq]
      have htot : HasFDerivAt
          (fun u ↦ fderiv ℝ f u +
            (∑ j : Fin m, lam j • fderiv ℝ (fun z ↦ g z j) u) +
            (∑ k : Fin p, mu k • fderiv ℝ (fun z ↦ h z k) u))
          (fderiv ℝ (fderiv ℝ f) x +
            (∑ j : Fin m, lam j • fderiv ℝ (fderiv ℝ (fun z ↦ g z j)) x) +
            (∑ k : Fin p, mu k • fderiv ℝ (fderiv ℝ (fun z ↦ h z k)) x)) x :=
        (hf2.fun_add (HasFDerivAt.fun_sum fun j _ ↦ (hg2 j).const_smul (lam j))).fun_add
          (HasFDerivAt.fun_sum fun k _ ↦ (hh2 k).const_smul (mu k))
      rw [htot.fderiv]
      simp [add_apply, sum_apply, smul_apply, smul_eq_mul]
    rw [hLsp_eq, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec,
      dotProduct_add, dotProduct_add, dotProduct_sum, dotProduct_sum]
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      ← Optimization.fderiv_fderiv_eq_dotProduct_mulVec]
  have hf_symm : fderiv ℝ (fderiv ℝ f) x v dx = fderiv ℝ (fderiv ℝ f) x dx v :=
    hf.isSymmSndFDerivAt (by norm_num) v dx
  have hg_symm (j : Fin m) : fderiv ℝ (fderiv ℝ (fun u ↦ g u j)) x v dx =
      fderiv ℝ (fderiv ℝ (fun u ↦ g u j)) x dx v :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp x hg).isSymmSndFDerivAt
      (by norm_num) v dx
  have hh_symm (k : Fin p) : fderiv ℝ (fderiv ℝ (fun u ↦ h u k)) x v dx =
      fderiv ℝ (fderiv ℝ (fun u ↦ h u k)) x dx v :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp x hh).isSymmSndFDerivAt
      (by norm_num) v dx
  have h1 : fderiv ℝ (fderiv ℝ f) x (dx + v) (dx + v) =
      fderiv ℝ (fderiv ℝ f) x dx dx + 2 * fderiv ℝ (fderiv ℝ f) x dx v +
      fderiv ℝ (fderiv ℝ f) x v v := by
    simp only [map_add, add_apply, hf_symm]; ring
  have h2 : (∑ j : Fin m, lam j * fderiv ℝ (fderiv ℝ (fun u ↦ g u j)) x (dx + v) (dx + v)) =
      (∑ j : Fin m, lam j * fderiv ℝ (fderiv ℝ (fun u ↦ g u j)) x dx dx) +
      2 * (∑ j : Fin m, lam j * fderiv ℝ (fderiv ℝ (fun u ↦ g u j)) x dx v) +
      (∑ j : Fin m, lam j * fderiv ℝ (fderiv ℝ (fun u ↦ g u j)) x v v) := by
    simp only [map_add, add_apply, hg_symm, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h3 : (∑ k : Fin p, mu k * fderiv ℝ (fderiv ℝ (fun u ↦ h u k)) x (dx + v) (dx + v)) =
      (∑ k : Fin p, mu k * fderiv ℝ (fderiv ℝ (fun u ↦ h u k)) x dx dx) +
      2 * (∑ k : Fin p, mu k * fderiv ℝ (fderiv ℝ (fun u ↦ h u k)) x dx v) +
      (∑ k : Fin p, mu k * fderiv ℝ (fderiv ℝ (fun u ↦ h u k)) x v v) := by
    simp only [map_add, add_apply, hh_symm, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h4 : 2 * ⟪gam, hadamard (dx + v) (dy + w)⟫_ℝ =
      2 * ⟪gam, hadamard dx dy⟫_ℝ + 2 * ⟪gam, hadamard v w⟫_ℝ +
      2 * ⟪hadamard gam dy, v⟫_ℝ + 2 * ⟪hadamard gam dx, w⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hadamard_apply,
      PiLp.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h5 : ρ * ‖dy + w‖ ^ 2 = ρ * ‖dy‖ ^ 2 + ρ * ‖w‖ ^ 2 + 2 * (ρ * ⟪dy, w⟫_ℝ) := by
    rw [norm_add_sq_real]; ring
  have hdv := hdiag (dx + v) (dy + w)
  have hd0 := hdiag dx dy
  have hv0 := hdiag v w
  linarith

/-- Block-matrix continuous linear operator representing an element of `∂_B T(x, y, λ, μ, γ)`
parameterized by `M ∈ ∂_B Φ_g(x, λ)`. -/
noncomputable def kktFullBlockCLM {n m p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) (gam : EuclideanSpace ℝ (Fin n))
    (M : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)) :=
  ({ toFun := fun d ↦
        let (dx, dy, dlam, dmu, dgam) := d
        (gradLagrangianSPDerivCLM f g h x lam mu (dx, dlam, dmu) +
            hadamard gam dy + hadamard y dgam,
         ρ • dy + hadamard gam dx + hadamard x dgam,
         M (dx, dlam),
         fderiv ℝ h x dx,
         hadamard y dx + hadamard x dy)
     map_add' := fun d₁ d₂ ↦ by
       rcases d₁ with ⟨dx₁, dy₁, dlam₁, dmu₁, dgam₁⟩
       rcases d₂ with ⟨dx₂, dy₂, dlam₂, dmu₂, dgam₂⟩
       simp only [Prod.mk_add_mk]
       have hA : (dx₁ + dx₂, dlam₁ + dlam₂, dmu₁ + dmu₂) =
           (dx₁, dlam₁, dmu₁) + (dx₂, dlam₂, dmu₂) := rfl
       have hB : (dx₁ + dx₂, dlam₁ + dlam₂) = (dx₁, dlam₁) + (dx₂, dlam₂) := rfl
       refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
       · simp only [hA, map_add, hadamard_add_right]; abel
       · simp only [smul_add, hadamard_add_right]; abel
       · simp only [hB, map_add]
       · simp only [map_add]
       · simp only [hadamard_add_right]; abel
     map_smul' := fun c d ↦ by
       rcases d with ⟨dx, dy, dlam, dmu, dgam⟩
       simp only [Prod.smul_mk]
       have hA : (c • dx, c • dlam, c • dmu) = c • (dx, dlam, dmu) := rfl
       have hB : (c • dx, c • dlam) = c • (dx, dlam) := rfl
       refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
       · simp only [hA, map_smul, hadamard_smul_right, RingHom.id_apply, smul_add]
       · simp only [smul_comm ρ c dy, hadamard_smul_right, RingHom.id_apply, smul_add]
       · simp only [hB, map_smul, RingHom.id_apply]
       · simp only [map_smul, RingHom.id_apply]
       · simp only [hadamard_smul_right, RingHom.id_apply, smul_add] } :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ]
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) ×
      EuclideanSpace ℝ (Fin n))).toContinuousLinearMap

/-- Evaluation of `kktFullBlockCLM`. -/
@[simp, grind =] theorem kktFullBlockCLM_apply {n m p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (ρ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin p)) (gam : EuclideanSpace ℝ (Fin n))
    (M : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (dx dy : EuclideanSpace ℝ (Fin n)) (dlam : EuclideanSpace ℝ (Fin m))
    (dmu : EuclideanSpace ℝ (Fin p)) (dgam : EuclideanSpace ℝ (Fin n)) :
    kktFullBlockCLM f g h ρ x y lam mu gam M (dx, dy, dlam, dmu, dgam) =
      (gradLagrangianSPDerivCLM f g h x lam mu (dx, dlam, dmu) +
          hadamard gam dy + hadamard y dgam,
       ρ • dy + hadamard gam dx + hadamard x dgam,
       M (dx, dlam),
       fderiv ℝ h x dx,
       hadamard y dx + hadamard x dy) := by rfl

private lemma tendsto_finset_sum {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℕ → E} {a : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Continuity of `gradLagrangianSPDerivCLM` along convergent sequences `(xₖ, λₖ, μₖ)`. -/
theorem tendsto_gradLagrangianSPDerivCLM_apply {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    {mu : EuclideanSpace ℝ (Fin p)}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x)
    {xk : ℕ → EuclideanSpace ℝ (Fin n)} {lamk : ℕ → EuclideanSpace ℝ (Fin m)}
    {muk : ℕ → EuclideanSpace ℝ (Fin p)}
    (hxk : Tendsto xk atTop (𝓝 x)) (hlamk : Tendsto lamk atTop (𝓝 lam))
    (hmuk : Tendsto muk atTop (𝓝 mu))
    (dx : EuclideanSpace ℝ (Fin n)) (dlam : EuclideanSpace ℝ (Fin m))
    (dmu : EuclideanSpace ℝ (Fin p)) :
    Tendsto (fun k ↦ gradLagrangianSPDerivCLM f g h (xk k) (lamk k) (muk k) (dx, dlam, dmu))
      atTop (𝓝 (gradLagrangianSPDerivCLM f g h x lam mu (dx, dlam, dmu))) := by
  have hf2 : Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ f) (xk k) dx) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ f) x dx)) :=
    ((ContinuousLinearMap.apply ℝ _ dx).continuous.tendsto _).comp
      (((hf.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero).tendsto.comp
        hxk)
  have hg1 (j : Fin m) : Tendsto (fun k ↦ fderiv ℝ (fun u ↦ g u j) (xk k)) atTop
      (𝓝 (fderiv ℝ (fun u ↦ g u j) x)) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp x hg).continuousAt_fderiv
      (by norm_num)).tendsto.comp hxk
  have hh1 (k : Fin p) : Tendsto (fun i ↦ fderiv ℝ (fun u ↦ h u k) (xk i)) atTop
      (𝓝 (fderiv ℝ (fun u ↦ h u k) x)) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp x hh).continuousAt_fderiv
      (by norm_num)).tendsto.comp hxk
  have hg2 (j : Fin m) : Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ (fun u ↦ g u j)) (xk k) dx) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ (fun u ↦ g u j)) x dx)) :=
    ((ContinuousLinearMap.apply ℝ _ dx).continuous.tendsto _).comp
      ((((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp x hg).fderiv_right
        (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero |>.tendsto.comp hxk)
  have hh2 (k : Fin p) : Tendsto (fun i ↦ fderiv ℝ (fderiv ℝ (fun u ↦ h u k)) (xk i) dx) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ (fun u ↦ h u k)) x dx)) :=
    ((ContinuousLinearMap.apply ℝ _ dx).continuous.tendsto _).comp
      ((((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp x hh).fderiv_right
        (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero |>.tendsto.comp hxk)
  have hsum_g2 : Tendsto
      (fun k ↦ ∑ j : Fin m, lamk k j • fderiv ℝ (fderiv ℝ (fun u ↦ g u j)) (xk k) dx) atTop
      (𝓝 (∑ j : Fin m, lam j • fderiv ℝ (fderiv ℝ (fun u ↦ g u j)) x dx)) :=
    tendsto_finset_sum Finset.univ fun j _ ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.tendsto lam).comp hlamk).smul (hg2 j)
  have hsum_h2 : Tendsto
      (fun k ↦ ∑ r : Fin p, muk k r • fderiv ℝ (fderiv ℝ (fun u ↦ h u r)) (xk k) dx) atTop
      (𝓝 (∑ r : Fin p, mu r • fderiv ℝ (fderiv ℝ (fun u ↦ h u r)) x dx)) :=
    tendsto_finset_sum Finset.univ fun r _ ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.tendsto mu).comp hmuk).smul (hh2 r)
  have hsum_g1 : Tendsto (fun k ↦ ∑ j : Fin m, dlam j • fderiv ℝ (fun u ↦ g u j) (xk k)) atTop
      (𝓝 (∑ j : Fin m, dlam j • fderiv ℝ (fun u ↦ g u j) x)) :=
    tendsto_finset_sum Finset.univ fun j _ ↦ tendsto_const_nhds.smul (hg1 j)
  have hsum_h1 : Tendsto (fun k ↦ ∑ r : Fin p, dmu r • fderiv ℝ (fun u ↦ h u r) (xk k)) atTop
      (𝓝 (∑ r : Fin p, dmu r • fderiv ℝ (fun u ↦ h u r) x)) :=
    tendsto_finset_sum Finset.univ fun r _ ↦ tendsto_const_nhds.smul (hh1 r)
  have hLsp : Tendsto
      (fun k ↦ fderiv ℝ (fderiv ℝ f) (xk k) dx +
        (∑ j : Fin m, lamk k j • fderiv ℝ (fderiv ℝ (fun u ↦ g u j)) (xk k) dx) +
        (∑ r : Fin p, muk k r • fderiv ℝ (fderiv ℝ (fun u ↦ h u r)) (xk k) dx) +
        (∑ j : Fin m, dlam j • fderiv ℝ (fun u ↦ g u j) (xk k)) +
        (∑ r : Fin p, dmu r • fderiv ℝ (fun u ↦ h u r) (xk k))) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ f) x dx +
        (∑ j : Fin m, lam j • fderiv ℝ (fderiv ℝ (fun u ↦ g u j)) x dx) +
        (∑ r : Fin p, mu r • fderiv ℝ (fderiv ℝ (fun u ↦ h u r)) x dx) +
        (∑ j : Fin m, dlam j • fderiv ℝ (fun u ↦ g u j) x) +
        (∑ r : Fin p, dmu r • fderiv ℝ (fun u ↦ h u r) x))) :=
    (((hf2.add hsum_g2).add hsum_h2).add hsum_g1).add hsum_h1
  dsimp only [gradLagrangianSPDerivCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]
  exact (dualToEucl.continuous.tendsto _).comp hLsp

/-- Continuity of the Hadamard product along convergent sequences. -/
theorem tendsto_hadamard {n : ℕ} {a b : EuclideanSpace ℝ (Fin n)}
    {ak bk : ℕ → EuclideanSpace ℝ (Fin n)} (hak : Tendsto ak atTop (𝓝 a))
    (hbk : Tendsto bk atTop (𝓝 b)) :
    Tendsto (fun k ↦ hadamard (ak k) (bk k)) atTop (𝓝 (hadamard a b)) := by
  rw [tendsto_euclidean]
  intro i
  simp_rw [hadamard_apply]
  exact (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto a).comp hak).mul
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto b).comp hbk)

/-- Linear embedding `(dx, dλ) ↦ (dx, 0, dλ, 0, 0)` into the full KKT space. -/
noncomputable def embedXLam {n m p : ℕ} :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) :=
  ({ toFun := fun q ↦ (q.1, 0, q.2, 0, 0)
     map_add' := fun _ _ ↦ Prod.ext rfl (Prod.ext (add_zero _).symm
       (Prod.ext rfl (Prod.ext (add_zero _).symm (add_zero _).symm)))
     map_smul' := fun _ _ ↦ Prod.ext rfl (Prod.ext (smul_zero _).symm
       (Prod.ext rfl (Prod.ext (smul_zero _).symm (smul_zero _).symm))) } :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) ×
      EuclideanSpace ℝ (Fin n)).toContinuousLinearMap

private lemma ncp_hasFDerivAt_of_embed {n m p : ℕ} {φ : ℝ → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {T : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n))}
    (hproj : ∀ w, (T w).2.2.1 = ncpMap φ (-g w.1) w.2.2.1)
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)}
    (hT : DifferentiableAt ℝ T z) :
    HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ncpMap φ (-g q.1) q.2)
      (((ContinuousLinearMap.fst ℝ _ _).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).comp
          ((fderiv ℝ T z).comp embedXLam))
      (z.1, z.2.2.1) := by
  let Z := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)
  let proj3 : Z →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (ContinuousLinearMap.fst ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let tail : Z := (0, z.2.1, 0, z.2.2.2.1, z.2.2.2.2)
  have hpt : embedXLam (z.1, z.2.2.1) + tail = z := by
    rcases z with ⟨x, y, lam, mu, gam⟩
    exact Prod.ext (add_zero _) (Prod.ext (zero_add _) (Prod.ext (add_zero _)
      (Prod.ext (zero_add _) (zero_add _))))
  have hT' : HasFDerivAt T (fderiv ℝ T z) (embedXLam (z.1, z.2.2.1) + tail) := by
    rw [hpt]
    exact hT.hasFDerivAt
  have hcomp := (proj3.hasFDerivAt.comp _ hT').comp (z.1, z.2.2.1)
    (embedXLam.hasFDerivAt.add_const tail)
  refine hcomp.congr_of_eventuallyEq (.of_forall fun q ↦ ?_)
  have h1 : (embedXLam q + tail).1 = q.1 := add_zero q.1
  have h2 : (embedXLam q + tail).2.2.1 = q.2 := add_zero q.2
  change ncpMap φ (-g q.1) q.2 = (T (embedXLam q + tail)).2.2.1
  rw [hproj, h1, h2]

/-- Differentiability of `(x, λ) ↦ Φ_g(x, λ)` extracted from a full-space operator `T`. -/
theorem ncp_differentiableAt_of_embed {n m p : ℕ} {φ : ℝ → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {T : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n))}
    (hproj : ∀ w, (T w).2.2.1 = ncpMap φ (-g w.1) w.2.2.1)
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)}
    (hT : DifferentiableAt ℝ T z) :
    DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ncpMap φ (-g q.1) q.2)
      (z.1, z.2.2.1) :=
  (ncp_hasFDerivAt_of_embed hproj hT).differentiableAt

/-- Fréchet derivative of `(x, λ) ↦ Φ_g(x, λ)` extracted from a full-space operator `T`. -/
theorem ncp_fderiv_of_embed {n m p : ℕ} {φ : ℝ → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {T : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n))}
    (hproj : ∀ w, (T w).2.2.1 = ncpMap φ (-g w.1) w.2.2.1)
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)}
    (hT : DifferentiableAt ℝ T z) :
    fderiv ℝ
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ncpMap φ (-g q.1) q.2)
        (z.1, z.2.2.1) =
      ((ContinuousLinearMap.fst ℝ _ _).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).comp
          ((fderiv ℝ T z).comp embedXLam) :=
  (ncp_hasFDerivAt_of_embed hproj hT).fderiv

private lemma kktOperatorT_hasFDerivAt_iff {n m p : ℕ} {φ : ℝ → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    {mu : EuclideanSpace ℝ (Fin p)} {gam : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) :
    (DifferentiableAt ℝ (kktOperatorT φ f g h ρ) (x, y, lam, mu, gam) ↔
      DifferentiableAt ℝ
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ncpMap φ (-g q.1) q.2)
        (x, lam)) ∧
    (∀ M : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m),
      HasFDerivAt
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ncpMap φ (-g q.1) q.2)
        M (x, lam) →
      HasFDerivAt (kktOperatorT φ f g h ρ)
        (kktFullBlockCLM f g h ρ x y lam mu gam M) (x, y, lam, mu, gam)) := by
  let Z := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)
  let px : Z →L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearMap.fst ℝ _ _
  let rest1 : Z →L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
    EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) := ContinuousLinearMap.snd ℝ _ _
  let py : Z →L[ℝ] EuclideanSpace ℝ (Fin n) := (ContinuousLinearMap.fst ℝ _ _).comp rest1
  let rest2 : Z →L[ℝ] EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) ×
    EuclideanSpace ℝ (Fin n) := (ContinuousLinearMap.snd ℝ _ _).comp rest1
  let plam : Z →L[ℝ] EuclideanSpace ℝ (Fin m) := (ContinuousLinearMap.fst ℝ _ _).comp rest2
  let rest3 : Z →L[ℝ] EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.snd ℝ _ _).comp rest2
  let pmu : Z →L[ℝ] EuclideanSpace ℝ (Fin p) := (ContinuousLinearMap.fst ℝ _ _).comp rest3
  let pgam : Z →L[ℝ] EuclideanSpace ℝ (Fin n) := (ContinuousLinearMap.snd ℝ _ _).comp rest3
  let z0 : Z := (x, y, lam, mu, gam)
  have h1a := (hasFDerivAt_grad_lagrangianSP x lam mu hf hg hh).comp z0
    (px.prod (plam.prod pmu)).hasFDerivAt
  have h1b := hasFDerivAt_hadamard_comp (x := z0) pgam.hasFDerivAt py.hasFDerivAt
  have h1 := h1a.fun_add h1b
  have h2a := (py.hasFDerivAt (x := z0)).sub_const (allOnes n) |>.const_smul ρ
  have h2b := hasFDerivAt_hadamard_comp (x := z0) pgam.hasFDerivAt px.hasFDerivAt
  have h2 := h2a.fun_add h2b
  have h4 := (hh.differentiableAt (by norm_num)).hasFDerivAt.comp z0 (px.hasFDerivAt (x := z0))
  have h5 := hasFDerivAt_hadamard_comp (x := z0) px.hasFDerivAt py.hasFDerivAt
  have hM_to_T (M : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m))
      (hM : HasFDerivAt
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ncpMap φ (-g q.1) q.2)
        M (x, lam)) :
      HasFDerivAt (kktOperatorT φ f g h ρ)
        (kktFullBlockCLM f g h ρ x y lam mu gam M) z0 := by
    have h3 := hM.comp z0 ((px.prod plam).hasFDerivAt (x := z0))
    have htot := h1.prodMk (h2.prodMk (h3.prodMk (h4.prodMk h5)))
    refine (htot.congr_of_eventuallyEq (.of_forall fun z ↦ ?_)).congr_fderiv ?_
    · rcases z with ⟨a, b, c, d, e⟩
      rw [kktOperatorT_apply]
      rfl
    · apply ContinuousLinearMap.ext; rintro ⟨dx, dy, dlam, dmu, dgam⟩
      rw [kktFullBlockCLM_apply]
      simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, hadamardDerivCLM_apply]
      have hpx : px (dx, dy, dlam, dmu, dgam) = dx := rfl
      have hpy : py (dx, dy, dlam, dmu, dgam) = dy := rfl
      have hplam : plam (dx, dy, dlam, dmu, dgam) = dlam := rfl
      have hpmu : pmu (dx, dy, dlam, dmu, dgam) = dmu := rfl
      have hpgam : pgam (dx, dy, dlam, dmu, dgam) = dgam := rfl
      have hpx0 : px z0 = x := rfl
      have hpy0 : py z0 = y := rfl
      have hpgam0 : pgam z0 = gam := rfl
      rw [hpx, hpy, hplam, hpmu, hpgam, hpx0, hpy0, hpgam0]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl rfl)))
      · abel_nf
      · abel_nf
  refine ⟨⟨fun hT ↦ ?_, fun hM ↦ (hM_to_T _ hM.hasFDerivAt).differentiableAt⟩, hM_to_T⟩
  exact ncp_differentiableAt_of_embed (fun _ ↦ rfl) hT

/-- Pointwise convergence implies operator-norm convergence for sequences of continuous linear
maps between finite-dimensional real normed spaces. -/
theorem tendsto_clm_of_pointwise {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {L : ℕ → E →L[ℝ] F} {L₀ : E →L[ℝ] F}
    (hpt : ∀ d : E, Tendsto (fun k ↦ L k d) atTop (𝓝 (L₀ d))) :
    Tendsto L atTop (𝓝 L₀) := by
  let b := Module.finBasis ℝ E
  let Φ : (Fin (Module.finrank ℝ E) → F) →L[ℝ] (E →L[ℝ] F) :=
    ({ toFun := fun f ↦ (b.constr ℝ f).toContinuousLinearMap
       map_add' := fun f g ↦ ContinuousLinearMap.ext fun x ↦ by simp [map_add]
       map_smul' := fun c f ↦ ContinuousLinearMap.ext fun x ↦ by simp [map_smul] } :
      (Fin (Module.finrank ℝ E) → F) →ₗ[ℝ] (E →L[ℝ] F)).toContinuousLinearMap
  have hΦ_eq (M : E →L[ℝ] F) : Φ (fun i ↦ M (b i)) = M := by
    apply ContinuousLinearMap.ext
    intro x
    exact congr_arg (fun L : E →ₗ[ℝ] F ↦ L x) (b.constr_self ℝ M.toLinearMap)
  have hcoords : Tendsto (fun k i ↦ L k (b i)) atTop (𝓝 fun i ↦ L₀ (b i)) :=
    tendsto_pi_nhds.2 fun i ↦ hpt (b i)
  have hres := (Φ.continuous.tendsto _).comp hcoords
  simpa only [Function.comp_def, hΦ_eq] using hres

/-- Exact characterization of `VariationalAnalysis.bouligandJacobian (kktOperatorT φ f g h ρ)`
in terms of `VariationalAnalysis.bouligandJacobian` of `(x, λ) ↦ Φ_g(x, λ)`. -/
theorem bouligandJacobian_kktOperatorT_iff {n m p : ℕ} {φ : ℝ → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (ρ : ℝ)
    {x y : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    {mu : EuclideanSpace ℝ (Fin p)} {gam : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x)
    (H : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n))) :
    H ∈ VariationalAnalysis.bouligandJacobian (kktOperatorT φ f g h ρ) (x, y, lam, mu, gam) ↔
      ∃ M ∈ VariationalAnalysis.bouligandJacobian
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ncpMap φ (-g q.1) q.2)
        (x, lam),
      H = kktFullBlockCLM f g h ρ x y lam mu gam M := by
  let Z := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)
  let z0 : Z := (x, y, lam, mu, gam)
  constructor
  · rintro ⟨u, hu_tend, hu_diff, hf_tend⟩
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
      ((continuous_fst.tendsto z0 |>.comp hu_tend).eventually
        ((hf.eventually (by norm_num)).and ((hg.eventually (by norm_num)).and
          (hh.eventually (by norm_num)))))
    have hdiff_ncp (k : ℕ) : DifferentiableAt ℝ
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ncpMap φ (-g q.1) q.2)
        ((u (k + N₀)).1, (u (k + N₀)).2.2.1) :=
      ncp_differentiableAt_of_embed (fun _ ↦ rfl) (hu_diff (k + N₀))
    let proj3 : Z →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      (ContinuousLinearMap.fst ℝ _ _).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
    let embed : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →L[ℝ] Z := embedXLam
    let M : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      proj3.comp (H.comp embed)
    have hxk : Tendsto (fun k ↦ (u (k + N₀)).1) atTop (𝓝 x) :=
      (continuous_fst.tendsto z0 |>.comp hu_tend).comp (tendsto_add_atTop_nat N₀)
    have hyk : Tendsto (fun k ↦ (u (k + N₀)).2.1) atTop (𝓝 y) :=
      ((continuous_fst.comp continuous_snd).tendsto z0 |>.comp hu_tend).comp
        (tendsto_add_atTop_nat N₀)
    have hlamk : Tendsto (fun k ↦ (u (k + N₀)).2.2.1) atTop (𝓝 lam) :=
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto z0 |>.comp
        hu_tend).comp (tendsto_add_atTop_nat N₀)
    have hmuk : Tendsto (fun k ↦ (u (k + N₀)).2.2.2.1) atTop (𝓝 mu) :=
      ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).tendsto
        z0 |>.comp hu_tend).comp (tendsto_add_atTop_nat N₀)
    have hgamk : Tendsto (fun k ↦ (u (k + N₀)).2.2.2.2) atTop (𝓝 gam) :=
      ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).tendsto
        z0 |>.comp hu_tend).comp (tendsto_add_atTop_nat N₀)
    have hMk_tend : Tendsto (fun k ↦ fderiv ℝ (fun q ↦ ncpMap φ (-g q.1) q.2)
        ((u (k + N₀)).1, (u (k + N₀)).2.2.1)) atTop (𝓝 M) := by
      have h_eq (k : ℕ) : fderiv ℝ (fun q ↦ ncpMap φ (-g q.1) q.2)
            ((u (k + N₀)).1, (u (k + N₀)).2.2.1) =
            proj3.comp ((fderiv ℝ (kktOperatorT φ f g h ρ) (u (k + N₀))).comp embed) :=
        ncp_fderiv_of_embed (fun _ ↦ rfl) (hu_diff (k + N₀))
      refine tendsto_clm_of_pointwise fun q ↦ ?_
      have hpt : Tendsto
          (fun k ↦ proj3 ((fderiv ℝ (kktOperatorT φ f g h ρ) (u (k + N₀))) (embed q)))
          atTop (𝓝 (proj3 (H (embed q)))) :=
        (proj3.continuous.tendsto _).comp
          (((ContinuousLinearMap.apply ℝ _ (embed q)).continuous.tendsto H).comp
            (hf_tend.comp (tendsto_add_atTop_nat N₀)))
      exact hpt.congr fun k ↦ by rw [h_eq k]; rfl
    refine ⟨M, ⟨fun k ↦ ((u (k + N₀)).1, (u (k + N₀)).2.2.1), hxk.prodMk_nhds hlamk,
      hdiff_ncp, hMk_tend⟩, ?_⟩
    apply ContinuousLinearMap.ext; rintro ⟨dx, dy, dlam, dmu, dgam⟩
    have hlhs : Tendsto
        (fun k ↦ fderiv ℝ (kktOperatorT φ f g h ρ) (u (k + N₀)) (dx, dy, dlam, dmu, dgam))
        atTop (𝓝 (H (dx, dy, dlam, dmu, dgam))) :=
      ((ContinuousLinearMap.apply ℝ _ (dx, dy, dlam, dmu, dgam)).continuous.tendsto H).comp
        (hf_tend.comp (tendsto_add_atTop_nat N₀))
    have h_eq (k : ℕ) :
        fderiv ℝ (kktOperatorT φ f g h ρ) (u (k + N₀)) (dx, dy, dlam, dmu, dgam) =
          kktFullBlockCLM f g h ρ (u (k + N₀)).1 (u (k + N₀)).2.1 (u (k + N₀)).2.2.1
            (u (k + N₀)).2.2.2.1 (u (k + N₀)).2.2.2.2
            (fderiv ℝ (fun q ↦ ncpMap φ (-g q.1) q.2)
              ((u (k + N₀)).1, (u (k + N₀)).2.2.1)) (dx, dy, dlam, dmu, dgam) := by
      obtain ⟨hfk, hgk, hhk⟩ := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
      have hTk : fderiv ℝ (kktOperatorT φ f g h ρ) (u (k + N₀)) =
          kktFullBlockCLM f g h ρ (u (k + N₀)).1 (u (k + N₀)).2.1 (u (k + N₀)).2.2.1
            (u (k + N₀)).2.2.2.1 (u (k + N₀)).2.2.2.2
            (fderiv ℝ (fun q ↦ ncpMap φ (-g q.1) q.2)
              ((u (k + N₀)).1, (u (k + N₀)).2.2.1)) :=
        ((kktOperatorT_hasFDerivAt_iff hfk hgk hhk).2 _ (hdiff_ncp k).hasFDerivAt).fderiv
      rw [hTk]
    have hrhs : Tendsto
        (fun k ↦ kktFullBlockCLM f g h ρ (u (k + N₀)).1 (u (k + N₀)).2.1 (u (k + N₀)).2.2.1
          (u (k + N₀)).2.2.2.1 (u (k + N₀)).2.2.2.2
          (fderiv ℝ (fun q ↦ ncpMap φ (-g q.1) q.2)
            ((u (k + N₀)).1, (u (k + N₀)).2.2.1)) (dx, dy, dlam, dmu, dgam))
        atTop (𝓝 (kktFullBlockCLM f g h ρ x y lam mu gam M (dx, dy, dlam, dmu, dgam))) := by
      dsimp only [kktFullBlockCLM]
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      refine (((tendsto_gradLagrangianSPDerivCLM_apply hf hg hh hxk hlamk hmuk dx dlam dmu).add
        (tendsto_hadamard hgamk (tendsto_const_nhds (x := dy)))).add
        (tendsto_hadamard hyk (tendsto_const_nhds (x := dgam)))).prodMk_nhds
        (((((tendsto_const_nhds (x := ρ • dy)).add
            (tendsto_hadamard hgamk (tendsto_const_nhds (x := dx)))).add
          (tendsto_hadamard hxk (tendsto_const_nhds (x := dgam))))).prodMk_nhds
          ((((ContinuousLinearMap.apply ℝ _ (dx, dlam)).continuous.tendsto M).comp
            hMk_tend).prodMk_nhds
            ((((ContinuousLinearMap.apply ℝ _ dx).continuous.tendsto (fderiv ℝ h x)).comp
              ((hh.continuousAt_fderiv (by norm_num)).tendsto.comp hxk)).prodMk_nhds
              ((tendsto_hadamard hyk (tendsto_const_nhds (x := dx))).add
                (tendsto_hadamard hxk (tendsto_const_nhds (x := dy)))))))
    exact tendsto_nhds_unique hlhs (hrhs.congr fun k ↦ (h_eq k).symm)
  · rintro ⟨M, ⟨q, hq_tend, hq_diff, hMq_tend⟩, rfl⟩
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
      ((continuous_fst.tendsto (x, lam) |>.comp hq_tend).eventually
        ((hf.eventually (by norm_num)).and ((hg.eventually (by norm_num)).and
          (hh.eventually (by norm_num)))))
    let u (k : ℕ) := ((q (k + N₀)).1, y, (q (k + N₀)).2, mu, gam)
    have hu_diff (k : ℕ) : DifferentiableAt ℝ (kktOperatorT φ f g h ρ) (u k) := by
      obtain ⟨hfk, hgk, hhk⟩ := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
      exact ((kktOperatorT_hasFDerivAt_iff hfk hgk hhk).1).2 (hq_diff (k + N₀))
    have h_eq (k : ℕ) : fderiv ℝ (kktOperatorT φ f g h ρ) (u k) =
        kktFullBlockCLM f g h ρ (q (k + N₀)).1 y (q (k + N₀)).2 mu gam
          (fderiv ℝ (fun p ↦ ncpMap φ (-g p.1) p.2) (q (k + N₀))) := by
      obtain ⟨hfk, hgk, hhk⟩ := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
      exact ((kktOperatorT_hasFDerivAt_iff hfk hgk hhk).2 _ (hq_diff (k + N₀)).hasFDerivAt).fderiv
    have hlim_pt (d) : Tendsto (fun k ↦ fderiv ℝ (kktOperatorT φ f g h ρ) (u k) d) atTop
        (𝓝 (kktFullBlockCLM f g h ρ x y lam mu gam M d)) := by
      rcases d with ⟨dx, dy, dlam, dmu, dgam⟩
      have hxk := (continuous_fst.tendsto (x, lam) |>.comp hq_tend).comp (tendsto_add_atTop_nat N₀)
      have hlamk :=
        (continuous_snd.tendsto (x, lam) |>.comp hq_tend).comp (tendsto_add_atTop_nat N₀)
      have hMk := hMq_tend.comp (tendsto_add_atTop_nat N₀)
      have hrhs : Tendsto
          (fun k ↦ kktFullBlockCLM f g h ρ (q (k + N₀)).1 y (q (k + N₀)).2 mu gam
            (fderiv ℝ (fun p ↦ ncpMap φ (-g p.1) p.2) (q (k + N₀)))
            (dx, dy, dlam, dmu, dgam))
          atTop (𝓝 (kktFullBlockCLM f g h ρ x y lam mu gam M (dx, dy, dlam, dmu, dgam))) := by
        dsimp only [kktFullBlockCLM]
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
        refine (((tendsto_gradLagrangianSPDerivCLM_apply hf hg hh hxk hlamk
          (tendsto_const_nhds (x := mu)) dx dlam dmu).add
          (tendsto_const_nhds (x := hadamard gam dy))).add
          (tendsto_const_nhds (x := hadamard y dgam))).prodMk_nhds
          ((((tendsto_const_nhds (x := ρ • dy)).add
            (tendsto_const_nhds (x := hadamard gam dx))).add
            (tendsto_hadamard hxk (tendsto_const_nhds (x := dgam)))).prodMk_nhds
            ((((ContinuousLinearMap.apply ℝ _ (dx, dlam)).continuous.tendsto M).comp
              hMk).prodMk_nhds
              ((((ContinuousLinearMap.apply ℝ _ dx).continuous.tendsto (fderiv ℝ h x)).comp
                ((hh.continuousAt_fderiv (by norm_num)).tendsto.comp hxk)).prodMk_nhds
                ((tendsto_const_nhds (x := hadamard y dx)).add
                  (tendsto_hadamard hxk (tendsto_const_nhds (x := dy)))))))
      exact hrhs.congr fun k ↦ congr_arg (fun L ↦ L (dx, dy, dlam, dmu, dgam)) (h_eq k).symm
    have hlim_op : Tendsto (fun k ↦ fderiv ℝ (kktOperatorT φ f g h ρ) (u k)) atTop
        (𝓝 (kktFullBlockCLM f g h ρ x y lam mu gam M)) :=
      tendsto_clm_of_pointwise hlim_pt
    refine ⟨u, ?_, hu_diff, hlim_op⟩
    exact ((continuous_fst.tendsto (x, lam) |>.comp hq_tend).comp
      (tendsto_add_atTop_nat N₀)).prodMk_nhds
      ((tendsto_const_nhds (x := y)).prodMk_nhds
        (((continuous_snd.tendsto (x, lam) |>.comp hq_tend).comp
          (tendsto_add_atTop_nat N₀)).prodMk_nhds
          ((tendsto_const_nhds (x := mu)).prodMk_nhds (tendsto_const_nhds (x := gam)))))

end SmoothBlocks

/-! ### 3. Theorem 6.1 (`TKKT`): BD-Regularity of the Full KKT Operator `T` -/

/-- **Theorem 6.1**: Let $z^* = (x^*, y^*, \lambda^*, \mu^*, \gamma^*)$ be a
solution of $T(z) = 0$ with $\rho > 0$ and $f, g, h \in C^2$ such that `SP-LICQ` holds at $x^*$
and `strong SP-SOSC` holds at $(x^*, \lambda^*, \mu^*)$. Then $z^*$ is a BD-regular point of
$T$ for $\phi \in \{\phi_m, \phi_{FB}\}$. -/
theorem isBDRegular_kktOperatorT {n m p : ℕ} {φ : ℝ → ℝ → ℝ} (hφ : IsStandardNCPFunction φ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {ρ : ℝ} (hρ : 0 < ρ)
    {xStar yStar : EuclideanSpace ℝ (Fin n)} {lamStar : EuclideanSpace ℝ (Fin m)}
    {muStar : EuclideanSpace ℝ (Fin p)} {gamStar : EuclideanSpace ℝ (Fin n)}
    (hz : kktOperatorT φ f g h ρ (xStar, yStar, lamStar, muStar, gamStar) = 0)
    (hf : ContDiffAt ℝ 2 f xStar) (hg : ContDiffAt ℝ 2 g xStar) (hh : ContDiffAt ℝ 2 h xStar)
    (hlicq : HasSPLICQ g h xStar) (hssosc : HasStrongSPSOSC f g h xStar lamStar muStar) :
    IsBDRegular (kktOperatorT φ f g h ρ) (xStar, yStar, lamStar, muStar, gamStar) := by
  have hkkt_sq : IsKKTSPOSq f g h ρ xStar yStar lamStar muStar gamStar :=
    (kktOperatorT_eq_zero_iff hφ.isNCPFunction).1 hz
  obtain ⟨hy_opt, hgam_opt⟩ := eq_opt_of_isKKTSPOSq hρ hkkt_sq
  subst hy_opt
  have hkkt_parts :=
    (isKKTSPOSq_iff f g h ρ xStar (optY xStar) lamStar muStar gamStar).1 hkkt_sq
  have hbi : ∀ i : Fin n, ¬(xStar i = 0 ∧ optY xStar i = 0) := by
    rintro i ⟨hxi, hyi⟩; simp [optY_apply, hxi] at hyi
  have hfeas_sq : spoSqFeasible (constrainedSet g h) xStar (optY xStar) := by
    rw [spoSqFeasible_iff, mem_constrainedSet_iff]
    exact ⟨⟨hkkt_parts.2.2.2.1, fun k ↦ congr_arg (fun z : EuclideanSpace ℝ (Fin p) ↦ z k)
      hkkt_parts.2.2.2.2.2.1⟩, hkkt_parts.2.2.2.2.2.2⟩
  have hlicq_P : (spoSqNLP f g h ρ).HasLICQ (xStar, optY xStar) :=
    (hasSPLICQ_iff_spoSqNLP f ρ hfeas_sq
      hbi (hg.differentiableAt (by norm_num)) (hh.differentiableAt (by norm_num))).1 hlicq
  have hkkt_P : (spoSqNLP f g h ρ).IsKKTPoint (xStar, optY xStar)
      (Sum.elim (-muStar.ofLp) (-gamStar.ofLp)) lamStar.ofLp :=
    (isKKTSPOSq_iff_nonlinearProgram ρ (hf.differentiableAt (by norm_num))
      (hg.differentiableAt (by norm_num)) (hh.differentiableAt (by norm_num))).1 hkkt_sq
  have hssosc_P : HasStrongSOSC (spoSqNLP f g h ρ) (xStar, optY xStar)
      (Sum.elim (-muStar.ofLp) (-gamStar.ofLp)) lamStar.ofLp := by
    rw [hgam_opt]
    exact spoSqNLP_hasStrongSOSC_of_hasStrongSPSOSC hρ hssosc hf hg hh
  rw [isBDRegular_iff_injective]
  intro H hH d hd0
  rcases (bouligandJacobian_kktOperatorT_iff ρ hf hg hh H).1 hH with ⟨M, hM, rfl⟩
  obtain ⟨s, α, β, hs_cases, hαβ, hrow, hinact, hact⟩ :=
    bouligandJacobian_ncpMap_neg_row_structure hφ (hg.of_le one_le_two) hM
  have hs_ne : s ≠ 0 := by rcases hs_cases with rfl | rfl <;> norm_num
  let P := spoSqNLP f g h ρ
  let μP := Sum.elim (-muStar.ofLp) (-gamStar.ofLp)
  let lamP := lamStar.ofLp
  let HP : ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (Fin p ⊕ Fin n → ℝ) × (Fin m → ℝ)) →L[ℝ]
      StrongDual ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (Fin p ⊕ Fin n → ℝ) × (Fin m → ℝ) :=
    ({ toFun := fun q ↦
          let (dz, dmuP, dlamP) := q
          (P.lagrangianSecondDeriv (xStar, optY xStar) μP lamP dz -
              (∑ r : Fin p ⊕ Fin n, dmuP r • fderiv ℝ (P.eqCon r) (xStar, optY xStar)) -
              (∑ j : Fin m, dlamP j • fderiv ℝ (P.ineqCon j) (xStar, optY xStar)),
            fun r ↦ fderiv ℝ (P.eqCon r) (xStar, optY xStar) dz,
            fun j ↦ s * (α j * fderiv ℝ (P.ineqCon j) (xStar, optY xStar) dz + β j * dlamP j))
       map_add' := fun q₁ q₂ ↦ by
         rcases q₁ with ⟨dz₁, dmu₁, dlam₁⟩; rcases q₂ with ⟨dz₂, dmu₂, dlam₂⟩
         simp only [Prod.mk_add_mk]
         refine Prod.ext ?_ (Prod.ext ?_ ?_)
         · apply ContinuousLinearMap.ext; intro v
           simp only [map_add, add_apply, sub_apply, sum_apply,
             smul_apply, Pi.add_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
           ring
         · funext r; simp only [map_add, Pi.add_apply]
         · funext j; simp only [Pi.add_apply, map_add]; ring
       map_smul' := fun c q ↦ by
         rcases q with ⟨dz, dmu, dlam⟩
         simp only [Prod.smul_mk]
         refine Prod.ext ?_ (Prod.ext ?_ ?_)
         · apply ContinuousLinearMap.ext; intro v
           simp only [map_smul, smul_apply, sub_apply, sum_apply,
             Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
           ring
         · funext r; simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
         · funext j; simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
           ring } :
      ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (Fin p ⊕ Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ]
      StrongDual ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (Fin p ⊕ Fin n → ℝ) × (Fin m → ℝ)).toContinuousLinearMap
  have hHP_bij : Function.Bijective HP := by
    refine nlp_kkt_bouligand_bijective P hlicq_P hkkt_P hssosc_P hs_ne
      (fun j ↦ ⟨(hαβ j).1, (hαβ j).2.1, by linarith [(hαβ j).2.2]⟩)
      (fun j hj hlam0 ↦ ?_) (fun j hj hpos ↦ ?_) HP
      (fun _ _ _ ↦ by dsimp only [HP]; rfl)
      (fun _ _ _ _ ↦ by dsimp only [HP]; rfl)
      (fun _ _ _ _ ↦ by dsimp only [HP]; rfl)
    · have hj_not : ¬ (g xStar j = 0) := by
        dsimp only [P] at hj
        rw [Optimization.NonlinearProgram.mem_activeSet_iff, spoSqNLP_ineqCon] at hj
        exact fun h0 ↦ hj (neg_eq_zero.2 h0)
      have hj_lt : g xStar j < 0 :=
        lt_of_le_of_ne (hkkt_parts.2.2.2.1 j) hj_not
      obtain ⟨ha0, hb1⟩ := hinact j hj_lt hlam0
      exact ⟨ha0, by norm_num [hb1]⟩
    · have hj_eq : g xStar j = 0 := by
        dsimp only [P] at hj
        rw [Optimization.NonlinearProgram.mem_activeSet_iff, spoSqNLP_ineqCon] at hj
        exact neg_eq_zero.1 hj
      obtain ⟨ha1, hb0⟩ := hact j hj_eq hpos
      exact ⟨by norm_num [ha1], hb0⟩
  rcases d with ⟨dx, dy, dlam, dmu, dgam⟩
  have hq0 : HP ((dx, dy), Sum.elim (-dmu.ofLp) (-dgam.ofLp), dlam.ofLp) = 0 := by
    have h1 : gradLagrangianSPDerivCLM f g h xStar lamStar muStar (dx, dlam, dmu) +
        hadamard gamStar dy + hadamard (optY xStar) dgam = 0 := congr_arg Prod.fst hd0
    have h2 : ρ • dy + hadamard gamStar dx + hadamard xStar dgam = 0 :=
      congr_arg (fun z ↦ z.2.1) hd0
    have h3 : M (dx, dlam) = 0 := congr_arg (fun z ↦ z.2.2.1) hd0
    have h4 : fderiv ℝ h xStar dx = 0 := congr_arg (fun z ↦ z.2.2.2.1) hd0
    have h5 : hadamard (optY xStar) dx + hadamard xStar dy = 0 :=
      congr_arg (fun z ↦ z.2.2.2.2) hd0
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply ContinuousLinearMap.ext; rintro ⟨v, w⟩
      simp only [HP, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        sub_apply, sum_apply, smul_apply, smul_eq_mul, Prod.fst_zero, zero_apply]
      rw [spoSqNLP_lagrangianSecondDeriv_bilinear ρ xStar (optY xStar) lamStar muStar gamStar
        hf hg hh dx dy v w]
      have h1v := congr_arg (fun u ↦ ⟪u, v⟫_ℝ) h1
      have h2w := congr_arg (fun u ↦ ⟪u, w⟫_ℝ) h2
      rw [inner_zero_left] at h1v h2w
      change ⟪gradLagrangianSPDerivCLM f g h xStar lamStar muStar (dx, dlam, dmu) +
          hadamard gamStar dy + hadamard (optY xStar) dgam, v⟫_ℝ = 0 at h1v
      change ⟪ρ • dy + hadamard gamStar dx + hadamard xStar dgam, w⟫_ℝ = 0 at h2w
      have hgrad_eval : ⟪gradLagrangianSPDerivCLM f g h xStar lamStar muStar (dx, dlam, dmu), v⟫_ℝ =
          fderiv ℝ (fderiv ℝ f) xStar dx v +
            (∑ j : Fin m, lamStar j * fderiv ℝ (fderiv ℝ (fun u ↦ g u j)) xStar dx v) +
            (∑ k : Fin p, muStar k * fderiv ℝ (fderiv ℝ (fun u ↦ h u k)) xStar dx v) +
            (∑ j : Fin m, dlam j * fderiv ℝ (fun u ↦ g u j) xStar v) +
            (∑ k : Fin p, dmu k * fderiv ℝ (fun u ↦ h u k) xStar v) := by
        dsimp only [gradLagrangianSPDerivCLM, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk]
        rw [LinearIsometryEquiv.coe_toContinuousLinearEquiv, InnerProductSpace.toDual_symm_apply]
        simp only [add_apply, sum_apply, smul_apply, smul_eq_mul]
      have heq_sum : (∑ r : Fin p ⊕ Fin n, (Sum.elim (-dmu.ofLp) (-dgam.ofLp)) r *
            fderiv ℝ (P.eqCon r) (xStar, optY xStar) (v, w)) =
          -((∑ k : Fin p, dmu k * fderiv ℝ (fun u ↦ h u k) xStar v) +
            ⟪hadamard (optY xStar) dgam, v⟫_ℝ + ⟪hadamard xStar dgam, w⟫_ℝ) := by
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr]
        have h_inl (k : Fin p) : fderiv ℝ (P.eqCon (Sum.inl k)) (xStar, optY xStar) (v, w) =
            fderiv ℝ (fun u ↦ h u k) xStar v := by
          have hhk := (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp xStar hh
          let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
            (EuclideanSpace ℝ (Fin n))
          have h1' := ((hhk.differentiableAt (by norm_num)).hasFDerivAt.comp (xStar, optY xStar)
            fstL.hasFDerivAt).fderiv
          have heq_f : P.eqCon (Sum.inl k) = (⇑(EuclideanSpace.proj (𝕜 := ℝ) k) ∘ h) ∘ fstL :=
            spoSqNLP_eqCon_inl f g h ρ k
          rw [heq_f, h1', ContinuousLinearMap.comp_apply]
          rfl
        have h_inr (i : Fin n) : fderiv ℝ (P.eqCon (Sum.inr i)) (xStar, optY xStar) (v, w) =
            optY xStar i * v i + xStar i * w i := by
          let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
            (EuclideanSpace ℝ (Fin n))
          let sndL := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
            (EuclideanSpace ℝ (Fin n))
          have h1' := (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (xStar, optY xStar)
            fstL.hasFDerivAt).fun_mul
            ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (xStar, optY xStar)
              sndL.hasFDerivAt)).fderiv
          have heq_f : P.eqCon (Sum.inr i) =
              fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
                ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ fstL) z *
                  ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ sndL) z :=
            spoSqNLP_eqCon_inr f g h ρ i
          rw [heq_f, h1']
          dsimp only [fstL, sndL]
          simp only [add_apply, smul_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.coe_snd', PiLp.proj_apply, smul_eq_mul, Function.comp_apply]
          ring
        simp only [h_inl, h_inr, PiLp.inner_apply, hadamard_apply, RCLike.inner_apply,
          conj_trivial, Pi.neg_apply, neg_mul, mul_add, neg_add, Finset.sum_neg_distrib,
          Finset.sum_add_distrib, add_assoc]
        congr 3 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hineq_sum : (∑ j : Fin m, dlam j * fderiv ℝ (P.ineqCon j) (xStar, optY xStar) (v, w)) =
          -(∑ j : Fin m, dlam j * fderiv ℝ (fun u ↦ g u j) xStar v) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hgj := (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp xStar hg
        let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n))
        have h1' := (((hgj.differentiableAt (by norm_num)).hasFDerivAt.comp (xStar, optY xStar)
          fstL.hasFDerivAt).neg).fderiv
        have heq_f : P.ineqCon j = -(⇑(EuclideanSpace.proj (𝕜 := ℝ) j) ∘ g) ∘ fstL :=
          spoSqNLP_ineqCon f g h ρ j
        rw [heq_f, h1', neg_apply, ContinuousLinearMap.comp_apply]
        change dlam j * (-fderiv ℝ (fun u ↦ g u j) xStar v) = _
        ring
      simp only [inner_add_left, hgrad_eval] at h1v
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real] at h2w
      rw [heq_sum, hineq_sum]
      calc _ =
          (fderiv ℝ (fderiv ℝ f) xStar dx v +
            (∑ j : Fin m, lamStar j * fderiv ℝ (fderiv ℝ (fun u ↦ g u j)) xStar dx v) +
            (∑ k : Fin p, muStar k * fderiv ℝ (fderiv ℝ (fun u ↦ h u k)) xStar dx v) +
            (∑ j : Fin m, dlam j * fderiv ℝ (fun u ↦ g u j) xStar v) +
            (∑ k : Fin p, dmu k * fderiv ℝ (fun u ↦ h u k) xStar v) +
            ⟪hadamard gamStar dy, v⟫_ℝ + ⟪hadamard (optY xStar) dgam, v⟫_ℝ) +
          (ρ * ⟪dy, w⟫_ℝ + ⟪hadamard gamStar dx, w⟫_ℝ + ⟪hadamard xStar dgam, w⟫_ℝ) := by ring
        _ = 0 + 0 := by rw [h1v, h2w]
        _ = 0 := add_zero 0
    · funext r
      dsimp only [HP, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      rcases r with k | i
      · have hhk := (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp xStar hh
        let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n))
        have h1' := ((hhk.differentiableAt (by norm_num)).hasFDerivAt.comp (xStar, optY xStar)
          fstL.hasFDerivAt).fderiv
        have heq_f : P.eqCon (Sum.inl k) = (⇑(EuclideanSpace.proj (𝕜 := ℝ) k) ∘ h) ∘ fstL :=
          spoSqNLP_eqCon_inl f g h ρ k
        rw [heq_f, h1', ContinuousLinearMap.comp_apply]
        have h4k : (EuclideanSpace.proj (𝕜 := ℝ) k) (fderiv ℝ h xStar dx) = 0 :=
          congr_arg (EuclideanSpace.proj (𝕜 := ℝ) k) h4
        have hproj := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp xStar
          (hh.differentiableAt (by norm_num)).hasFDerivAt).fderiv
        have hproj_dx := congr_arg (fun L ↦ L dx) hproj
        exact hproj_dx.trans h4k
      · let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n))
        let sndL := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n))
        have h1' := (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (xStar, optY xStar)
          fstL.hasFDerivAt).fun_mul
          ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (xStar, optY xStar)
            sndL.hasFDerivAt)).fderiv
        have heq_f : P.eqCon (Sum.inr i) =
            fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
              ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ fstL) z *
                ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ sndL) z :=
          spoSqNLP_eqCon_inr f g h ρ i
        rw [heq_f, h1']
        dsimp only [fstL, sndL]
        simp only [add_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', PiLp.proj_apply, smul_eq_mul, Function.comp_apply]
        have h5i := congr_arg (fun u : EuclideanSpace ℝ (Fin n) ↦ u i) h5
        simp only [PiLp.add_apply, hadamard_apply, PiLp.zero_apply] at h5i
        change _ = (0 : Fin p ⊕ Fin n → ℝ) (Sum.inr i)
        rw [Pi.zero_apply]
        linarith
    · funext j
      have h3j := congr_arg (fun u : EuclideanSpace ℝ (Fin m) ↦ u j) h3
      rw [hrow dx dlam j, PiLp.zero_apply] at h3j
      have hgj := (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp xStar hg
      let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))
      have h1' := (((hgj.differentiableAt (by norm_num)).hasFDerivAt.comp (xStar, optY xStar)
        fstL.hasFDerivAt).neg).fderiv
      have heq_f : P.ineqCon j = -(⇑(EuclideanSpace.proj (𝕜 := ℝ) j) ∘ g) ∘ fstL :=
        spoSqNLP_ineqCon f g h ρ j
      have hgrad_j : fderiv ℝ (P.ineqCon j) (xStar, optY xStar) (dx, dy) =
          -⟪∇ (fun u ↦ g u j) xStar, dx⟫_ℝ := by
        rw [heq_f, h1', neg_apply, ContinuousLinearMap.comp_apply]
        change -fderiv ℝ (fun u ↦ g u j) xStar dx = _
        have hd : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
            (∇ (fun u ↦ g u j) xStar) dx = fderiv ℝ (fun u ↦ g u j) xStar dx := by
          simp [gradient]
        rw [← hd]
        rfl
      dsimp only [HP]
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      rw [hgrad_j]
      simpa using h3j
  have hker := hHP_bij.1 (hq0.trans (map_zero HP).symm)
  have hdx0 : dx = 0 := congr_arg (fun q ↦ q.1.1) hker
  have hdy0 : dy = 0 := congr_arg (fun q ↦ q.1.2) hker
  have hdmu0 : dmu = 0 := by
    ext k; exact neg_eq_zero.1 (congr_fun (congr_arg (fun q ↦ q.2.1) hker) (Sum.inl k))
  have hdgam0 : dgam = 0 := by
    ext i; exact neg_eq_zero.1 (congr_fun (congr_arg (fun q ↦ q.2.1) hker) (Sum.inr i))
  have hdlam0 : dlam = 0 := by
    ext j; exact congr_fun (congr_arg (fun q ↦ q.2.2) hker) j
  exact Prod.ext hdx0 (Prod.ext hdy0 (Prod.ext hdlam0 (Prod.ext hdmu0 hdgam0)))

end Papers.arxiv_2210_09589
