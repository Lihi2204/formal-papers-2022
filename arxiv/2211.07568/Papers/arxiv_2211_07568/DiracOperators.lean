module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael D. Benguria, Edgardo Stockmeyer,
   Cristóbal Vallejos, Hanne Van Den Bosch, "A Block-diagonal form for four-component operators
   describing Graphene Quantum Dots", arXiv:2211.07568 (v1), https://arxiv.org/abs/2211.07568.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07568.BoundaryMatrices
public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graphene Dirac Operators, Unitary Block-Diagonalization, Domain, and Spectral Gap

Formalization under standard Lean axioms of the unbounded two- and four-component graphene Dirac
operators `T_η` and `H_Γ` on planar open domains `Ω ⊆ ℝ²`, their
unitary equivalence `U_{vec(ν)} H_Γ U_{vec(ν)}^* = T_{η₊} ⊕ T_{η₋}` (`Theorem 1.1` /
`Proposition 2.1`), essential
self-adjointness transfer, closure domain Sobolev inclusion (`Corollary 2.2`),
and spectral gap lower bound (`Corollary 2.3`) from `arXiv:2211.07568v1`.

## Main declarations

* `Papers.arxiv_2211_07568.Plane2`, `Spinor2`, `Spinor4`, `SpinorL2_2`, `SpinorL2_4`:
  canonical Euclidean and `L²(Ω)` Hilbert spaces for two- and four-component spinors.
* `Papers.arxiv_2211_07568.diracExpr2`, `diracExpr4`: differential expressions
  `-i (σ₁ ∂₁ + σ₂ ∂₂)` and `-i ((σ₀ ⊗ σ₁) ∂₁ + (σ₀ ⊗ σ₂) ∂₂)` with block splitting and
  spinor-unitary commutation.
* `Papers.arxiv_2211_07568.Dom2`, `Dom4Polar`, `Dom4Lat`, `diracOp2`, `diracOp4Polar`,
  `diracOp4Lat`, `diracOp2DirectSum`: `C¹(closure Ω)` boundary-condition domains and unbounded
  operators (`LinearPMap`).
* `Papers.arxiv_2211_07568.unitaryDiracEquivPolar`, `unitaryDiracEquivLat`,
  `unitaryConj_diracOp4Polar`, `unitaryConj_diracOp4Lat`,
  `isEssentiallySelfAdjoint_diracOp4Polar_iff`, `isEssentiallySelfAdjoint_diracOp4Lat_iff`:
  Theorem 1.1 and Proposition 2.1.
* `Papers.arxiv_2211_07568.unitaryConj_closure_diracOp4Lat`, `MemSobolevH1_2`,
  `MemSobolevH1_4`, `cor_domain_sobolev`: Corollary 2.2 on `H¹(Ω)` closure domains.
* `Papers.arxiv_2211_07568.bEta`, `diracOp4Lat_norm_sq_ge`, `cor_gap`:
  Corollary 2.3 on quadratic-form and eigenvalue lower bounds.
-/

@[expose] public section

open Matrix Complex MeasureTheory TopologicalSpace
open scoped Kronecker Real InnerProductSpace

namespace Papers.arxiv_2211_07568

/-! ### Spinor Hilbert spaces and matrix action -/

/-- Physical plane `ℝ²` equipped with the Euclidean inner product. -/
abbrev Plane2 := EuclideanSpace ℝ (Fin 2)

/-- Two-component complex spinor space `ℂ²` (`paper.tex:83`). -/
abbrev Spinor2 := EuclideanSpace ℂ (Fin 2)

/-- Four-component valley-pseudospin complex spinor space `ℂ² ⊗ ℂ²` (`paper.tex:79`, `294`). -/
abbrev Spinor4 := EuclideanSpace ℂ (Fin 2 × Fin 2)

/-- Hilbert space `L²(Ω; ℂ²)` of square-integrable two-component spinors (`paper.tex:132`). -/
noncomputable abbrev SpinorL2_2 (Ω : Opens Plane2) :=
  Lp Spinor2 2 (volume.restrict (Ω : Set Plane2))

/-- Hilbert space `L²(Ω; ℂ⁴)` of square-integrable four-component spinors (`paper.tex:159`). -/
noncomputable abbrev SpinorL2_4 (Ω : Opens Plane2) :=
  Lp Spinor4 2 (volume.restrict (Ω : Set Plane2))

/-- Left multiplication by a `2 × 2` complex matrix on `Spinor2`. -/
noncomputable def mulMat2 (A : Mat2) (φ : Spinor2) : Spinor2 := WithLp.toLp 2 (A.mulVec φ.ofLp)

/-- Left multiplication by a `4 × 4` complex matrix on `Spinor4`. -/
noncomputable def mulMat4 (M : Mat4) (Ψ : Spinor4) : Spinor4 := WithLp.toLp 2 (M.mulVec Ψ.ofLp)

@[simp] theorem mulMat4_one (Ψ : Spinor4) : mulMat4 1 Ψ = Ψ := by ext p; simp [mulMat4]
theorem mulMat4_mul (M N : Mat4) (Ψ : Spinor4) :
    mulMat4 (M * N) Ψ = mulMat4 M (mulMat4 N Ψ) := by ext p; simp [mulMat4, mulVec_mulVec]
theorem mulMat2_smul (A : Mat2) (c : ℂ) (φ : Spinor2) :
    mulMat2 A (c • φ) = c • mulMat2 A φ := by ext i; simp [mulMat2, mulVec_smul]
theorem mulMat4_add (M : Mat4) (Ψ Φ : Spinor4) :
    mulMat4 M (Ψ + Φ) = mulMat4 M Ψ + mulMat4 M Φ := by ext p; simp [mulMat4, mulVec_add]
theorem mulMat4_smul (M : Mat4) (c : ℂ) (Ψ : Spinor4) :
    mulMat4 M (c • Ψ) = c • mulMat4 M Ψ := by ext p; simp [mulMat4, mulVec_smul]

/-- Continuous `ℂ`-linear operator given by left multiplication by `A : Mat2` on `Spinor2`. -/
noncomputable def mulMat2CLM (A : Mat2) : Spinor2 →L[ℂ] Spinor2 :=
  LinearMap.toContinuousLinearMap
    { toFun := mulMat2 A, map_add' := fun _ _ ↦ by ext i; simp [mulMat2, mulVec_add],
      map_smul' := mulMat2_smul A }

/-- Continuous `ℂ`-linear operator given by left multiplication by `M : Mat4` on `Spinor4`. -/
noncomputable def mulMat4CLM (M : Mat4) : Spinor4 →L[ℂ] Spinor4 :=
  LinearMap.toContinuousLinearMap
    { toFun := mulMat4 M, map_add' := mulMat4_add M, map_smul' := mulMat4_smul M }

@[simp] theorem mulMat2CLM_apply (A : Mat2) (φ : Spinor2) : mulMat2CLM A φ = mulMat2 A φ := rfl
@[simp] theorem mulMat4CLM_apply (M : Mat4) (Ψ : Spinor4) : mulMat4CLM M Ψ = mulMat4 M Ψ := rfl

private lemma inner_mulMat4_eq_of_conjTranspose_mul {U : Mat4} (hU : Uᴴ * U = 1)
    (Ψ Φ : Spinor4) : ⟪mulMat4 U Ψ, mulMat4 U Φ⟫_ℂ = ⟪Ψ, Φ⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, mulMat4, mulVec, dotProduct,
    map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_comm]
  have hq : (∑ r : Fin 2 × Fin 2, ∑ p : Fin 2 × Fin 2,
      U p r * Φ.ofLp r * (starRingEnd ℂ (U p q) * starRingEnd ℂ (Ψ.ofLp q))) =
      ∑ r : Fin 2 × Fin 2, ((Uᴴ * U) q r * (Φ.ofLp r * starRingEnd ℂ (Ψ.ofLp q))) :=
    Finset.sum_congr rfl fun r _ ↦ by
      simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change U p r * Φ.ofLp r * (starRingEnd ℂ (U p q) * starRingEnd ℂ (Ψ.ofLp q)) =
        starRingEnd ℂ (U p q) * U p r * (Φ.ofLp r * starRingEnd ℂ (Ψ.ofLp q))
      ring
  rw [hq]; simp [hU, Matrix.one_apply]

/-- Extract the `k`-th two-component valley spinor (`k : Fin 2`) from a `Spinor4`. -/
noncomputable def spinor4Block (Ψ : Spinor4) (k : Fin 2) : Spinor2 :=
  WithLp.toLp 2 fun j ↦ Ψ.ofLp (k, j)

/-- Assemble two two-component spinors into a four-component spinor on `Fin 2 × Fin 2`. -/
noncomputable def spinor4Pair (φ₁ φ₂ : Spinor2) : Spinor4 :=
  WithLp.toLp 2 fun p ↦ if p.1 = 0 then φ₁.ofLp p.2 else φ₂.ofLp p.2

@[simp]
theorem spinor4Block_spinor4Pair_zero (φ₁ φ₂ : Spinor2) :
    spinor4Block (spinor4Pair φ₁ φ₂) 0 = φ₁ := by
  ext j; simp [spinor4Block, spinor4Pair]

@[simp]
theorem spinor4Block_spinor4Pair_one (φ₁ φ₂ : Spinor2) :
    spinor4Block (spinor4Pair φ₁ φ₂) 1 = φ₂ := by
  ext j; simp [spinor4Block, spinor4Pair]

@[simp]
theorem spinor4Pair_spinor4Block (Ψ : Spinor4) :
    spinor4Pair (spinor4Block Ψ 0) (spinor4Block Ψ 1) = Ψ := by
  ext ⟨k, j⟩; fin_cases k <;> simp [spinor4Block, spinor4Pair]

/-- Continuous `ℂ`-linear projection onto the `k`-th `2`-spinor block of `Spinor4`. -/
noncomputable def spinor4BlockCLM (k : Fin 2) : Spinor4 →L[ℂ] Spinor2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Ψ ↦ spinor4Block Ψ k
      map_add' := fun _ _ ↦ by ext j; simp [spinor4Block]
      map_smul' := fun _ _ ↦ by ext j; simp [spinor4Block] }

/-- Continuous `ℂ`-linear embedding `φ ↦ (φ, 0)` into `Spinor4`. -/
noncomputable def spinor4PairZeroCLM : Spinor2 →L[ℂ] Spinor4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun φ ↦ spinor4Pair φ 0
      map_add' := fun _ _ ↦ by ext ⟨k, j⟩; fin_cases k <;> simp [spinor4Pair]
      map_smul' := fun _ _ ↦ by ext ⟨k, j⟩; fin_cases k <;> simp [spinor4Pair] }

/-- Continuous `ℂ`-linear embedding `φ ↦ (0, φ)` into `Spinor4`. -/
noncomputable def spinor4PairOneCLM : Spinor2 →L[ℂ] Spinor4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun φ ↦ spinor4Pair 0 φ
      map_add' := fun _ _ ↦ by ext ⟨k, j⟩; fin_cases k <;> simp [spinor4Pair]
      map_smul' := fun _ _ ↦ by ext ⟨k, j⟩; fin_cases k <;> simp [spinor4Pair] }

@[simp] theorem spinor4BlockCLM_apply (k : Fin 2) (Ψ : Spinor4) :
    spinor4BlockCLM k Ψ = spinor4Block Ψ k := rfl
@[simp] theorem spinor4PairZeroCLM_apply (φ : Spinor2) :
    spinor4PairZeroCLM φ = spinor4Pair φ 0 := rfl
@[simp] theorem spinor4PairOneCLM_apply (φ : Spinor2) :
    spinor4PairOneCLM φ = spinor4Pair 0 φ := rfl

private lemma spinor4Pair_eq_add (φ₁ φ₂ : Spinor2) :
    spinor4Pair φ₁ φ₂ = spinor4Pair φ₁ 0 + spinor4Pair 0 φ₂ := by
  ext ⟨k, j⟩; fin_cases k <;> simp [spinor4Pair]

private lemma norm_sq_spinor4_eq (Ψ : Spinor4) :
    ‖Ψ‖ ^ 2 = ‖spinor4Block Ψ 0‖ ^ 2 + ‖spinor4Block Ψ 1‖ ^ 2 := by
  have h : ⟪Ψ, Ψ⟫_ℂ = ⟪spinor4Block Ψ 0, spinor4Block Ψ 0⟫_ℂ +
      ⟪spinor4Block Ψ 1, spinor4Block Ψ 1⟫_ℂ := by
    simp only [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two, spinor4Block]
  simp only [inner_self_eq_norm_sq_to_K, coe_algebraMap] at h
  exact_mod_cast h

private lemma spinor4Block_mulMat4_kron2_sigma0 (A : Mat2) (Ψ : Spinor4) (k : Fin 2) :
    spinor4Block (mulMat4 (kron2 sigma0 A) Ψ) k = mulMat2 A (spinor4Block Ψ k) := by
  ext j
  fin_cases k <;> simp [spinor4Block, mulMat4, mulMat2, mulVec, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma spinor4Block_mulMat4_blockDiag2_zero (B₁ B₂ : Mat2) (Ψ : Spinor4) :
    spinor4Block (mulMat4 (blockDiag2 B₁ B₂) Ψ) 0 = mulMat2 B₁ (spinor4Block Ψ 0) := by
  ext j; simp [spinor4Block, mulMat4, mulMat2, mulVec, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma spinor4Block_mulMat4_blockDiag2_one (B₁ B₂ : Mat2) (Ψ : Spinor4) :
    spinor4Block (mulMat4 (blockDiag2 B₁ B₂) Ψ) 1 = mulMat2 B₂ (spinor4Block Ψ 1) := by
  ext j; simp [spinor4Block, mulMat4, mulMat2, mulVec, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma mulMat4_blockDiag2_spinor4Pair (B₁ B₂ : Mat2) (φ₁ φ₂ : Spinor2) :
    mulMat4 (blockDiag2 B₁ B₂) (spinor4Pair φ₁ φ₂) =
      spinor4Pair (mulMat2 B₁ φ₁) (mulMat2 B₂ φ₂) := by
  rw [← spinor4Pair_spinor4Block (mulMat4 (blockDiag2 B₁ B₂) (spinor4Pair φ₁ φ₂)),
    spinor4Block_mulMat4_blockDiag2_zero, spinor4Block_mulMat4_blockDiag2_one,
    spinor4Block_spinor4Pair_zero, spinor4Block_spinor4Pair_one]

/-! ### Two- and four-component Dirac differential expressions -/

/-- Two-component massless Dirac differential expression
`T φ = -i (σ₁ ∂₁φ + σ₂ ∂₂φ)` (`\label{DiracHamiltonian}`, `paper.tex:83`). -/
noncomputable def diracExpr2 (φ : Plane2 → Spinor2) (x : Plane2) : Spinor2 :=
  (-I) • (mulMat2 sigma1 (fderiv ℝ φ x (EuclideanSpace.single 0 1)) +
    mulMat2 sigma2 (fderiv ℝ φ x (EuclideanSpace.single 1 1)))

/-- Four-component valley-isotropic graphene Dirac differential expression
`H Ψ = -i ((σ₀ ⊗ σ₁) ∂₁Ψ + (σ₀ ⊗ σ₂) ∂₂Ψ)` (`\label{DiracHamiltonian}`, `paper.tex:83`, `149`). -/
noncomputable def diracExpr4 (Ψ : Plane2 → Spinor4) (x : Plane2) : Spinor4 :=
  (-I) • (mulMat4 (kron2 sigma0 sigma1) (fderiv ℝ Ψ x (EuclideanSpace.single 0 1)) +
    mulMat4 (kron2 sigma0 sigma2) (fderiv ℝ Ψ x (EuclideanSpace.single 1 1)))

private lemma fderiv_clm_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) {f : Plane2 → F} {x : Plane2}
    (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (fun y ↦ L (f y)) x = L.comp (fderiv ℝ f x) :=
  (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

theorem diracExpr2_add {φ ψ : Plane2 → Spinor2} {x : Plane2}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    diracExpr2 (φ + ψ) x = diracExpr2 φ x + diracExpr2 ψ x := by
  have hadd : ∀ (A : Mat2) (u v : Spinor2), mulMat2 A (u + v) = mulMat2 A u + mulMat2 A v :=
    fun A u v ↦ by ext i; simp [mulMat2, mulVec_add]
  simp only [diracExpr2, fderiv_add hφ hψ, add_apply, hadd, smul_add]
  abel

theorem diracExpr2_smul (c : ℂ) {φ : Plane2 → Spinor2} {x : Plane2}
    (hφ : DifferentiableAt ℝ φ x) :
    diracExpr2 (fun y ↦ c • φ y) x = c • diracExpr2 φ x := by
  let L : Spinor2 →L[ℝ] Spinor2 := (c • ContinuousLinearMap.id ℂ Spinor2).restrictScalars ℝ
  have hf : fderiv ℝ (fun y ↦ c • φ y) x = L.comp (fderiv ℝ φ x) := fderiv_clm_comp L hφ
  have hL : ∀ v : Spinor2, L v = c • v := fun _ ↦ rfl
  simp only [diracExpr2, hf, ContinuousLinearMap.comp_apply, hL, mulMat2_smul, ← smul_add,
    smul_smul, mul_comm (-I) c]

theorem diracExpr4_add {Ψ Φ : Plane2 → Spinor4} {x : Plane2}
    (hΨ : DifferentiableAt ℝ Ψ x) (hΦ : DifferentiableAt ℝ Φ x) :
    diracExpr4 (Ψ + Φ) x = diracExpr4 Ψ x + diracExpr4 Φ x := by
  simp only [diracExpr4, fderiv_add hΨ hΦ, add_apply, mulMat4_add, smul_add]; abel

theorem diracExpr4_smul (c : ℂ) {Ψ : Plane2 → Spinor4} {x : Plane2}
    (hΨ : DifferentiableAt ℝ Ψ x) :
    diracExpr4 (fun y ↦ c • Ψ y) x = c • diracExpr4 Ψ x := by
  let L : Spinor4 →L[ℝ] Spinor4 := (c • ContinuousLinearMap.id ℂ Spinor4).restrictScalars ℝ
  have hf : fderiv ℝ (fun y ↦ c • Ψ y) x = L.comp (fderiv ℝ Ψ x) := fderiv_clm_comp L hΨ
  have hL : ∀ v : Spinor4, L v = c • v := fun _ ↦ rfl
  simp only [diracExpr4, hf, ContinuousLinearMap.comp_apply, hL, mulMat4_smul, ← smul_add,
    smul_smul, mul_comm (-I) c]

/-- Block decomposition `H = T ⊕ T` (`(1.1)`, `paper.tex:83`, `149`): the `k`-th valley block of
`diracExpr4 Ψ` equals `diracExpr2` applied to the `k`-th valley block of `Ψ`. -/
theorem spinor4Block_diracExpr4 {Ψ : Plane2 → Spinor4} {x : Plane2}
    (hΨ : DifferentiableAt ℝ Ψ x) (k : Fin 2) :
    spinor4Block (diracExpr4 Ψ x) k = diracExpr2 (fun y ↦ spinor4Block (Ψ y) k) x := by
  let L : Spinor4 →L[ℝ] Spinor2 := (spinor4BlockCLM k).restrictScalars ℝ
  have hf : fderiv ℝ (fun y ↦ spinor4Block (Ψ y) k) x = L.comp (fderiv ℝ Ψ x) :=
    fderiv_clm_comp L hΨ
  have hL : ∀ v : Spinor4, L v = spinor4Block v k := fun _ ↦ rfl
  have h1 : ∀ u w : Spinor4,
      spinor4Block ((-I) • (u + w)) k = (-I) • (spinor4Block u k + spinor4Block w k) := by
    intro u w
    rw [← spinor4BlockCLM_apply, map_smul, map_add]
    rfl
  rw [diracExpr4, h1, spinor4Block_mulMat4_kron2_sigma0, spinor4Block_mulMat4_kron2_sigma0,
    diracExpr2, hf]
  simp only [ContinuousLinearMap.comp_apply, hL]

/-- Componentwise block splitting of `diracExpr4` on differentiable `4`-spinor fields. -/
theorem diracExpr4_eq_spinor4Pair {Ψ : Plane2 → Spinor4} {x : Plane2}
    (hΨ : DifferentiableAt ℝ Ψ x) :
    diracExpr4 Ψ x =
      spinor4Pair (diracExpr2 (fun y ↦ spinor4Block (Ψ y) 0) x)
        (diracExpr2 (fun y ↦ spinor4Block (Ψ y) 1) x) := by
  rw [← spinor4Pair_spinor4Block (diracExpr4 Ψ x),
    spinor4Block_diracExpr4 hΨ 0, spinor4Block_diracExpr4 hΨ 1]

/-- Any spinor-space matrix `V ⊗ₖ σ₀` commutes with the Dirac differential expression `diracExpr4`
on differentiable functions (`paper.tex:230`). -/
theorem diracExpr4_mulMat4_kron2_sigma0 (V : Mat2) {Ψ : Plane2 → Spinor4} {x : Plane2}
    (hΨ : DifferentiableAt ℝ Ψ x) :
    diracExpr4 (fun y ↦ mulMat4 (kron2 V sigma0) (Ψ y)) x =
      mulMat4 (kron2 V sigma0) (diracExpr4 Ψ x) := by
  let L : Spinor4 →L[ℝ] Spinor4 := (mulMat4CLM (kron2 V sigma0)).restrictScalars ℝ
  have hf : fderiv ℝ (fun y ↦ mulMat4 (kron2 V sigma0) (Ψ y)) x = L.comp (fderiv ℝ Ψ x) :=
    fderiv_clm_comp L hΨ
  have hL : ∀ v : Spinor4, L v = mulMat4 (kron2 V sigma0) v := fun _ ↦ rfl
  have hc1 : kron2 sigma0 sigma1 * kron2 V sigma0 = kron2 V sigma0 * kron2 sigma0 sigma1 := by
    simp only [kron2_mul_kron2, sigma0_def, one_mul, mul_one]
  have hc2 : kron2 sigma0 sigma2 * kron2 V sigma0 = kron2 V sigma0 * kron2 sigma0 sigma2 := by
    simp only [kron2_mul_kron2, sigma0_def, one_mul, mul_one]
  simp only [diracExpr4, hf, ContinuousLinearMap.comp_apply, hL]
  rw [← mulMat4_mul, ← mulMat4_mul, hc1, hc2, mulMat4_mul, mulMat4_mul,
    ← mulMat4_add, ← mulMat4_smul]

/-! ### `C¹(closure Ω)` boundary-condition domains and unbounded operators -/

/-- Classical `C¹(closure Ω)` regularity, `L²(Ω)` integrability of value and first partial
derivatives, and linear boundary condition `B(s) f(s) = f(s)` on `∂Ω`. -/
def IsClassicalDom {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω : Opens Plane2) (B : Plane2 → F →L[ℝ] F) (f : Plane2 → F) : Prop :=
  ContDiffOn ℝ 1 f (closure (Ω : Set Plane2)) ∧
    MemLp f 2 (volume.restrict (Ω : Set Plane2)) ∧
    MemLp (fun x ↦ fderiv ℝ f x (EuclideanSpace.single 0 1)) 2
      (volume.restrict (Ω : Set Plane2)) ∧
    MemLp (fun x ↦ fderiv ℝ f x (EuclideanSpace.single 1 1)) 2
      (volume.restrict (Ω : Set Plane2)) ∧
    ∀ s ∈ frontier (Ω : Set Plane2), B s (f s) = f s

/-- Classical `C¹(closure Ω; ℂ²)` domain condition for `T_η` (`paper.tex:134`). -/
abbrev IsClassicalDom2 (Ω : Opens Plane2) (t : Plane2 → Fin 2 → ℝ) (η : ℝ)
    (φ : Plane2 → Spinor2) : Prop :=
  IsClassicalDom Ω (fun s ↦ (mulMat2CLM (boundaryMat2 η (t s))).restrictScalars ℝ) φ

/-- Classical `C¹(closure Ω; ℂ⁴)` domain condition for `H_Γ` in polar `vec(ν)` coordinates
(`paper.tex:161`). -/
abbrev IsClassicalDom4Polar (Ω : Opens Plane2) (t : Plane2 → Fin 2 → ℝ)
    (Λ Θ θν φν : ℝ) (Ψ : Plane2 → Spinor4) : Prop :=
  IsClassicalDom Ω
    (fun s ↦ (mulMat4CLM (boundaryMat4Polar Λ Θ θν φν (t s))).restrictScalars ℝ) Ψ

/-- Classical `C¹(closure Ω; ℂ⁴)` domain condition for `H_Γ` in latitude `vec(ν)` coordinates
(`paper.tex:161`). -/
abbrev IsClassicalDom4Lat (Ω : Opens Plane2) (t : Plane2 → Fin 2 → ℝ)
    (Λ Θ θν φν : ℝ) (Ψ : Plane2 → Spinor4) : Prop :=
  IsClassicalDom Ω
    (fun s ↦ (mulMat4CLM (boundaryMat4Lat Λ Θ θν φν (t s))).restrictScalars ℝ) Ψ

private lemma differentiableAt_of_contDiffOn_closure {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Ω : Opens Plane2} {f : Plane2 → F}
    (hf : ContDiffOn ℝ 1 f (closure (Ω : Set Plane2))) {x : Plane2} (hx : x ∈ (Ω : Set Plane2)) :
    DifferentiableAt ℝ f x :=
  (hf.differentiableOn one_ne_zero x (subset_closure hx)).differentiableAt
    (Filter.mem_of_superset (Ω.isOpen.mem_nhds hx) subset_closure)

private lemma eqOn_open_of_ae_eq {F : Type*} [NormedAddCommGroup F] {Ω : Opens Plane2}
    {f g : Plane2 → F} (hf : ContinuousOn f (Ω : Set Plane2))
    (hg : ContinuousOn g (Ω : Set Plane2))
    (hae : f =ᵐ[volume.restrict (Ω : Set Plane2)] g) : Set.EqOn f g (Ω : Set Plane2) := by
  intro x hx
  by_contra hne
  have hopen : IsOpen ((Ω : Set Plane2) ∩ {y | f y ≠ g y}) := by
    have hcont : ContinuousOn (fun y ↦ f y - g y) (Ω : Set Plane2) := hf.sub hg
    simpa [Set.inter_def, sub_ne_zero] using
      hcont.isOpen_inter_preimage Ω.isOpen (isOpen_ne (x := (0 : F)))
  have hpos : 0 < volume ((Ω : Set Plane2) ∩ {y | f y ≠ g y}) :=
    hopen.measure_pos volume ⟨x, hx, hne⟩
  have hzero : volume ((Ω : Set Plane2) ∩ {y | f y ≠ g y}) = 0 := by
    rw [Set.inter_comm, ← Measure.restrict_apply' Ω.isOpen.measurableSet]
    exact hae
  exact hpos.ne' hzero

private lemma memLp_fderiv_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Opens Plane2} {f g : Plane2 → F}
    (hf : ContDiffOn ℝ 1 f (closure (Ω : Set Plane2)))
    (hg : ContDiffOn ℝ 1 g (closure (Ω : Set Plane2)))
    {v : Plane2}
    (hdf : MemLp (fun x ↦ fderiv ℝ f x v) 2 (volume.restrict (Ω : Set Plane2)))
    (hdg : MemLp (fun x ↦ fderiv ℝ g x v) 2 (volume.restrict (Ω : Set Plane2))) :
    MemLp (fun x ↦ fderiv ℝ (f + g) x v) 2 (volume.restrict (Ω : Set Plane2)) := by
  refine (hdf.add hdg).ae_eq ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
  exact Filter.Eventually.of_forall fun x hx ↦ by
    simp [fderiv_add (differentiableAt_of_contDiffOn_closure hf hx)
      (differentiableAt_of_contDiffOn_closure hg hx)]

private lemma memLp_fderiv_comp_clm {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Ω : Opens Plane2} (L : F →L[ℝ] G) {f : Plane2 → F}
    (hf : ContDiffOn ℝ 1 f (closure (Ω : Set Plane2)))
    {v : Plane2}
    (hdf : MemLp (fun x ↦ fderiv ℝ f x v) 2 (volume.restrict (Ω : Set Plane2))) :
    MemLp (fun x ↦ fderiv ℝ (fun y ↦ L (f y)) x v) 2 (volume.restrict (Ω : Set Plane2)) := by
  refine (L.comp_memLp' hdf).ae_eq ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
  exact Filter.Eventually.of_forall fun x hx ↦ by
    simp [fderiv_clm_comp L (differentiableAt_of_contDiffOn_closure hf hx)]

lemma isClassicalDom_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω : Opens Plane2) (B : Plane2 → F →L[ℝ] F) : IsClassicalDom Ω B 0 :=
  ⟨contDiffOn_const, MemLp.zero, by simp, by simp, fun s _ ↦ map_zero (B s)⟩

lemma isClassicalDom_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Opens Plane2} {B : Plane2 → F →L[ℝ] F} {f g : Plane2 → F}
    (hf : IsClassicalDom Ω B f) (hg : IsClassicalDom Ω B g) :
    IsClassicalDom Ω B (f + g) :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
    memLp_fderiv_add hf.1 hg.1 hf.2.2.1 hg.2.2.1,
    memLp_fderiv_add hf.1 hg.1 hf.2.2.2.1 hg.2.2.2.1,
    fun s hs ↦ by simp only [Pi.add_apply, map_add, hf.2.2.2.2 s hs, hg.2.2.2.2 s hs]⟩

lemma isClassicalDom_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Ω : Opens Plane2} {B₁ : Plane2 → F →L[ℝ] F} {B₂ : Plane2 → G →L[ℝ] G}
    (L : F →L[ℝ] G) (hint : ∀ s ∈ frontier (Ω : Set Plane2), ∀ v : F, L (B₁ s v) = B₂ s (L v))
    {f : Plane2 → F} (hf : IsClassicalDom Ω B₁ f) :
    IsClassicalDom Ω B₂ (fun x ↦ L (f x)) :=
  ⟨L.contDiff.comp_contDiffOn hf.1, L.comp_memLp' hf.2.1,
    memLp_fderiv_comp_clm L hf.1 hf.2.2.1,
    memLp_fderiv_comp_clm L hf.1 hf.2.2.2.1,
    fun s hs ↦ by rw [← hint s hs (f s), hf.2.2.2.2 s hs]⟩

lemma isClassicalDom_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Ω : Opens Plane2} {B : Plane2 → F →L[ℝ] F}
    (hB : ∀ (c : ℂ) s (v : F), c • B s v = B s (c • v))
    (c : ℂ) {f : Plane2 → F} (hf : IsClassicalDom Ω B f) :
    IsClassicalDom Ω B (fun x ↦ c • f x) :=
  isClassicalDom_comp ((c • ContinuousLinearMap.id ℂ F).restrictScalars ℝ)
    (fun s _ v ↦ hB c s v) hf

lemma memLp_diracExpr2 {Ω : Opens Plane2} {t : Plane2 → Fin 2 → ℝ} {η : ℝ}
    {φ : Plane2 → Spinor2} (hφ : IsClassicalDom2 Ω t η φ) :
    MemLp (diracExpr2 φ) 2 (volume.restrict (Ω : Set Plane2)) :=
  (((mulMat2CLM sigma1).comp_memLp' hφ.2.2.1).add
    ((mulMat2CLM sigma2).comp_memLp' hφ.2.2.2.1)).const_smul (-I)

lemma memLp_diracExpr4_polar {Ω : Opens Plane2} {t : Plane2 → Fin 2 → ℝ}
    {Λ Θ θν φν : ℝ} {Ψ : Plane2 → Spinor4} (hΨ : IsClassicalDom4Polar Ω t Λ Θ θν φν Ψ) :
    MemLp (diracExpr4 Ψ) 2 (volume.restrict (Ω : Set Plane2)) :=
  (((mulMat4CLM (kron2 sigma0 sigma1)).comp_memLp' hΨ.2.2.1).add
    ((mulMat4CLM (kron2 sigma0 sigma2)).comp_memLp' hΨ.2.2.2.1)).const_smul (-I)

/-- `L²(Ω; F)` submodule of functions admitting a `C¹(closure Ω)` representative satisfying the
boundary condition `B(s) f(s) = f(s)` on `∂Ω`. -/
noncomputable def classicalDomSubmodule {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Ω : Opens Plane2) (B : Plane2 → F →L[ℝ] F)
    (hB : ∀ (c : ℂ) s (v : F), c • B s v = B s (c • v)) :
    Submodule ℂ (Lp F 2 (volume.restrict (Ω : Set Plane2))) where
  carrier := {u | ∃ f : Plane2 → F, IsClassicalDom Ω B f ∧
    (u : Plane2 → F) =ᵐ[volume.restrict (Ω : Set Plane2)] f}
  zero_mem' := ⟨0, (isClassicalDom_zero Ω B : IsClassicalDom Ω B 0), Lp.coeFn_zero _ _ _⟩
  add_mem' := fun ⟨f, hf, hu⟩ ⟨g, hg, hv⟩ ↦
    ⟨f + g, isClassicalDom_add hf hg, (Lp.coeFn_add _ _).trans (hu.add hv)⟩
  smul_mem' := fun c _ ⟨f, hf, hu⟩ ↦
    ⟨fun x ↦ c • f x, isClassicalDom_smul hB c hf,
      (Lp.coeFn_smul c _).trans (hu.mono fun _ hx ↦ congrArg (c • ·) hx)⟩

/-- Chosen classical representative evaluation for `classicalDiffOp`. -/
noncomputable def classicalDiffOpRaw {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Ω : Opens Plane2) (B : Plane2 → F →L[ℝ] F)
    (hB : ∀ (c : ℂ) s (v : F), c • B s v = B s (c • v))
    (D : (Plane2 → F) → Plane2 → F)
    (hD_memLp : ∀ f, IsClassicalDom Ω B f → MemLp (D f) 2 (volume.restrict (Ω : Set Plane2)))
    (u : classicalDomSubmodule Ω B hB) : Lp F 2 (volume.restrict (Ω : Set Plane2)) :=
  (hD_memLp _ (Classical.choose_spec u.2).1).toLp (D (Classical.choose u.2))

private lemma classicalDiffOpRaw_eq_toLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Ω : Opens Plane2} {B : Plane2 → F →L[ℝ] F}
    {hB : ∀ (c : ℂ) s (v : F), c • B s v = B s (c • v)}
    {D : (Plane2 → F) → Plane2 → F}
    (hD_fderiv : ∀ f g x, fderiv ℝ f x = fderiv ℝ g x → D f x = D g x)
    (hD_memLp : ∀ f, IsClassicalDom Ω B f → MemLp (D f) 2 (volume.restrict (Ω : Set Plane2)))
    (u : classicalDomSubmodule Ω B hB) {f : Plane2 → F} (hf : IsClassicalDom Ω B f)
    (hu : (u : Plane2 → F) =ᵐ[volume.restrict (Ω : Set Plane2)] f) :
    classicalDiffOpRaw Ω B hB D hD_memLp u = (hD_memLp f hf).toLp (D f) := by
  let g := Classical.choose u.2
  have hg : IsClassicalDom Ω B g := (Classical.choose_spec u.2).1
  have heqOn : Set.EqOn g f (Ω : Set Plane2) :=
    eqOn_open_of_ae_eq (hg.1.continuousOn.mono subset_closure)
      (hf.1.continuousOn.mono subset_closure) ((Classical.choose_spec u.2).2.symm.trans hu)
  apply Lp.ext
  refine (hD_memLp g hg).coeFn_toLp.trans ?_
  refine Filter.EventuallyEq.trans ?_ (hD_memLp f hf).coeFn_toLp.symm
  rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
  exact Filter.Eventually.of_forall fun x hx ↦ hD_fderiv g f x
    (Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx) heqOn))

/-- Partial linear operator on `L²(Ω; F)` induced by a first-order differential expression `D`
on `classicalDomSubmodule Ω B hB`. -/
noncomputable def classicalDiffOp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Ω : Opens Plane2) (B : Plane2 → F →L[ℝ] F)
    (hB : ∀ (c : ℂ) s (v : F), c • B s v = B s (c • v))
    (D : (Plane2 → F) → Plane2 → F)
    (hD_fderiv : ∀ f g x, fderiv ℝ f x = fderiv ℝ g x → D f x = D g x)
    (hD_memLp : ∀ f, IsClassicalDom Ω B f → MemLp (D f) 2 (volume.restrict (Ω : Set Plane2)))
    (hD_add : ∀ f g x, DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      D (f + g) x = D f x + D g x)
    (hD_smul : ∀ (c : ℂ) f x, DifferentiableAt ℝ f x → D (fun y ↦ c • f y) x = c • D f x) :
    Lp F 2 (volume.restrict (Ω : Set Plane2)) →ₗ.[ℂ] Lp F 2 (volume.restrict (Ω : Set Plane2)) where
  domain := classicalDomSubmodule Ω B hB
  toFun :=
    { toFun := classicalDiffOpRaw Ω B hB D hD_memLp
      map_add' := fun u v ↦ by
        obtain ⟨f, hf, hu⟩ := u.2; obtain ⟨g, hg, hv⟩ := v.2
        have hsum := isClassicalDom_add hf hg
        have huv : ((u + v : classicalDomSubmodule Ω B hB) : Plane2 → F) =ᵐ[
            volume.restrict (Ω : Set Plane2)] f + g := (Lp.coeFn_add _ _).trans (hu.add hv)
        rw [classicalDiffOpRaw_eq_toLp hD_fderiv hD_memLp (u + v) hsum huv,
          classicalDiffOpRaw_eq_toLp hD_fderiv hD_memLp u hf hu,
          classicalDiffOpRaw_eq_toLp hD_fderiv hD_memLp v hg hv]
        apply Lp.ext
        refine (hD_memLp _ hsum).coeFn_toLp.trans ?_
        refine Filter.EventuallyEq.trans ?_ ((Lp.coeFn_add _ _).trans
          ((hD_memLp f hf).coeFn_toLp.add (hD_memLp g hg).coeFn_toLp)).symm
        rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
        exact Filter.Eventually.of_forall fun x hx ↦
          hD_add f g x (differentiableAt_of_contDiffOn_closure hf.1 hx)
            (differentiableAt_of_contDiffOn_closure hg.1 hx)
      map_smul' := fun c u ↦ by
        obtain ⟨f, hf, hu⟩ := u.2
        have hc := isClassicalDom_smul hB c hf
        have hcu : ((c • u : classicalDomSubmodule Ω B hB) : Plane2 → F) =ᵐ[
            volume.restrict (Ω : Set Plane2)] fun x ↦ c • f x :=
          (Lp.coeFn_smul c _).trans (hu.mono fun _ hx ↦ congrArg (c • ·) hx)
        rw [classicalDiffOpRaw_eq_toLp hD_fderiv hD_memLp (c • u) hc hcu,
          classicalDiffOpRaw_eq_toLp hD_fderiv hD_memLp u hf hu, RingHom.id_apply]
        apply Lp.ext
        refine (hD_memLp _ hc).coeFn_toLp.trans ?_
        refine Filter.EventuallyEq.trans ?_
          ((Lp.coeFn_smul c _).trans
            ((hD_memLp f hf).coeFn_toLp.mono fun _ hx ↦ congrArg (c • ·) hx)).symm
        rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
        exact Filter.Eventually.of_forall fun x hx ↦
          hD_smul c f x (differentiableAt_of_contDiffOn_closure hf.1 hx) }

lemma boundaryMat2_smul (t : Plane2 → Fin 2 → ℝ) (η : ℝ) (c : ℂ) (s : Plane2) (v : Spinor2) :
    c • ((mulMat2CLM (boundaryMat2 η (t s))).restrictScalars ℝ v) =
      ((mulMat2CLM (boundaryMat2 η (t s))).restrictScalars ℝ) (c • v) :=
  (mulMat2_smul (boundaryMat2 η (t s)) c v).symm

lemma boundaryMat4Polar_smul (t : Plane2 → Fin 2 → ℝ) (Λ Θ θν φν : ℝ) (c : ℂ) (s : Plane2)
    (v : Spinor4) :
    c • ((mulMat4CLM (boundaryMat4Polar Λ Θ θν φν (t s))).restrictScalars ℝ v) =
      ((mulMat4CLM (boundaryMat4Polar Λ Θ θν φν (t s))).restrictScalars ℝ) (c • v) :=
  (mulMat4_smul (boundaryMat4Polar Λ Θ θν φν (t s)) c v).symm

/-- Domain `Dom(T_η)` of the two-component Dirac operator (`paper.tex:134`). -/
noncomputable def Dom2 (Ω : Opens Plane2) (t : Plane2 → Fin 2 → ℝ) (η : ℝ) :
    Submodule ℂ (SpinorL2_2 Ω) :=
  classicalDomSubmodule Ω (fun s ↦ (mulMat2CLM (boundaryMat2 η (t s))).restrictScalars ℝ)
    (boundaryMat2_smul t η)

/-- Domain `Dom(H_Γ)` of the four-component Dirac operator in the polar `vec(ν)` parameterization
(`paper.tex:161`). -/
noncomputable def Dom4Polar (Ω : Opens Plane2) (t : Plane2 → Fin 2 → ℝ) (Λ Θ θν φν : ℝ) :
    Submodule ℂ (SpinorL2_4 Ω) :=
  classicalDomSubmodule Ω
    (fun s ↦ (mulMat4CLM (boundaryMat4Polar Λ Θ θν φν (t s))).restrictScalars ℝ)
    (boundaryMat4Polar_smul t Λ Θ θν φν)

/-- Domain `Dom(H_Γ)` of the four-component Dirac operator in the latitude `vec(ν)`
parameterization (`paper.tex:161`). -/
noncomputable def Dom4Lat (Ω : Opens Plane2) (t : Plane2 → Fin 2 → ℝ) (Λ Θ θν φν : ℝ) :
    Submodule ℂ (SpinorL2_4 Ω) :=
  Dom4Polar Ω t Λ Θ (Real.pi / 2 - θν) φν

theorem dom4Lat_eq_polar (Ω : Opens Plane2) (t : Plane2 → Fin 2 → ℝ) (Λ Θ θν φν : ℝ) :
    Dom4Lat Ω t Λ Θ θν φν = Dom4Polar Ω t Λ Θ (Real.pi / 2 - θν) φν := rfl

theorem mem_dom4Lat_iff (Ω : Opens Plane2) (t : Plane2 → Fin 2 → ℝ) (Λ Θ θν φν : ℝ)
    (u : SpinorL2_4 Ω) :
    u ∈ Dom4Lat Ω t Λ Θ θν φν ↔ ∃ Ψ : Plane2 → Spinor4, IsClassicalDom4Lat Ω t Λ Θ θν φν Ψ ∧
      (u : Plane2 → Spinor4) =ᵐ[volume.restrict (Ω : Set Plane2)] Ψ := by
  simp only [Dom4Lat, Dom4Polar, classicalDomSubmodule, IsClassicalDom4Lat,
    boundaryMat4Lat_eq_polar, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq]

/-- Two-component unbounded Dirac operator `T_η` on `L²(Ω; ℂ²)` (`paper.tex:132-135`). -/
noncomputable def diracOp2 (Ω : Opens Plane2) (t : Plane2 → Fin 2 → ℝ) (η : ℝ) :
    SpinorL2_2 Ω →ₗ.[ℂ] SpinorL2_2 Ω :=
  classicalDiffOp Ω (fun s ↦ (mulMat2CLM (boundaryMat2 η (t s))).restrictScalars ℝ)
    (boundaryMat2_smul t η) diracExpr2 (fun _ _ _ hf ↦ by simp [diracExpr2, hf])
    (fun _ hφ ↦ memLp_diracExpr2 hφ) (fun _ _ _ hφ hψ ↦ diracExpr2_add hφ hψ)
    (fun c _ _ hφ ↦ diracExpr2_smul c hφ)

theorem diracOp2_apply_of_memLp {Ω : Opens Plane2} {t : Plane2 → Fin 2 → ℝ} {η : ℝ}
    (u : (diracOp2 Ω t η).domain) {φ : Plane2 → Spinor2} (hφ : IsClassicalDom2 Ω t η φ)
    (hu : ((u : SpinorL2_2 Ω) : Plane2 → Spinor2) =ᵐ[volume.restrict (Ω : Set Plane2)] φ) :
    diracOp2 Ω t η u = (memLp_diracExpr2 hφ).toLp (diracExpr2 φ) :=
  classicalDiffOpRaw_eq_toLp (fun _ _ _ hf ↦ by simp [diracExpr2, hf]) _ u hφ hu

/-- Four-component unbounded Dirac operator `H_Γ` on `L²(Ω; ℂ⁴)` in the polar `vec(ν)`
parameterization (`paper.tex:159-162`). -/
noncomputable def diracOp4Polar (Ω : Opens Plane2) (t : Plane2 → Fin 2 → ℝ) (Λ Θ θν φν : ℝ) :
    SpinorL2_4 Ω →ₗ.[ℂ] SpinorL2_4 Ω :=
  classicalDiffOp Ω
    (fun s ↦ (mulMat4CLM (boundaryMat4Polar Λ Θ θν φν (t s))).restrictScalars ℝ)
    (boundaryMat4Polar_smul t Λ Θ θν φν) diracExpr4 (fun _ _ _ hf ↦ by simp [diracExpr4, hf])
    (fun _ hΨ ↦ memLp_diracExpr4_polar hΨ) (fun _ _ _ hΨ hΦ ↦ diracExpr4_add hΨ hΦ)
    (fun c _ _ hΨ ↦ diracExpr4_smul c hΨ)

theorem diracOp4Polar_apply_of_memLp {Ω : Opens Plane2} {t : Plane2 → Fin 2 → ℝ}
    {Λ Θ θν φν : ℝ} (u : (diracOp4Polar Ω t Λ Θ θν φν).domain) {Ψ : Plane2 → Spinor4}
    (hΨ : IsClassicalDom4Polar Ω t Λ Θ θν φν Ψ)
    (hu : ((u : SpinorL2_4 Ω) : Plane2 → Spinor4) =ᵐ[volume.restrict (Ω : Set Plane2)] Ψ) :
    diracOp4Polar Ω t Λ Θ θν φν u = (memLp_diracExpr4_polar hΨ).toLp (diracExpr4 Ψ) :=
  classicalDiffOpRaw_eq_toLp (fun _ _ _ hf ↦ by simp [diracExpr4, hf]) _ u hΨ hu

/-- Four-component unbounded Dirac operator `H_Γ` on `L²(Ω; ℂ⁴)` in the latitude `vec(ν)`
parameterization (`paper.tex:159-162`). -/
noncomputable def diracOp4Lat (Ω : Opens Plane2) (t : Plane2 → Fin 2 → ℝ) (Λ Θ θν φν : ℝ) :
    SpinorL2_4 Ω →ₗ.[ℂ] SpinorL2_4 Ω :=
  diracOp4Polar Ω t Λ Θ (Real.pi / 2 - θν) φν

theorem diracOp4Lat_eq_polar (Ω : Opens Plane2) (t : Plane2 → Fin 2 → ℝ) (Λ Θ θν φν : ℝ) :
    diracOp4Lat Ω t Λ Θ θν φν = diracOp4Polar Ω t Λ Θ (Real.pi / 2 - θν) φν := rfl

/-- Orthogonal direct sum `T₁ ⊕ T₂` of two partial linear maps on `WithLp 2 (H₁ × H₂)`. -/
noncomputable def directSumLinearPMap {𝕜 H₁ H₂ : Type*} [Ring 𝕜]
    [AddCommGroup H₁] [Module 𝕜 H₁] [AddCommGroup H₂] [Module 𝕜 H₂]
    (T₁ : H₁ →ₗ.[𝕜] H₁) (T₂ : H₂ →ₗ.[𝕜] H₂) :
    WithLp 2 (H₁ × H₂) →ₗ.[𝕜] WithLp 2 (H₁ × H₂) where
  domain := (T₁.domain.prod T₂.domain).comap (WithLp.linearEquiv 2 𝕜 (H₁ × H₂)).toLinearMap
  toFun :=
    { toFun := fun p ↦ WithLp.toLp 2
        (T₁ ⟨(WithLp.ofLp (p : WithLp 2 (H₁ × H₂))).1, p.2.1⟩,
         T₂ ⟨(WithLp.ofLp (p : WithLp 2 (H₁ × H₂))).2, p.2.2⟩)
      map_add' := fun u v ↦ by
        apply WithLp.ofLp_injective; ext1
        · exact T₁.map_add ⟨(WithLp.ofLp (u : WithLp 2 (H₁ × H₂))).1, u.2.1⟩
            ⟨(WithLp.ofLp (v : WithLp 2 (H₁ × H₂))).1, v.2.1⟩
        · exact T₂.map_add ⟨(WithLp.ofLp (u : WithLp 2 (H₁ × H₂))).2, u.2.2⟩
            ⟨(WithLp.ofLp (v : WithLp 2 (H₁ × H₂))).2, v.2.2⟩
      map_smul' := fun c u ↦ by
        apply WithLp.ofLp_injective; ext1
        · exact T₁.map_smul c ⟨(WithLp.ofLp (u : WithLp 2 (H₁ × H₂))).1, u.2.1⟩
        · exact T₂.map_smul c ⟨(WithLp.ofLp (u : WithLp 2 (H₁ × H₂))).2, u.2.2⟩ }

@[simp] theorem mem_directSumLinearPMap_domain_iff {𝕜 H₁ H₂ : Type*} [Ring 𝕜]
    [AddCommGroup H₁] [Module 𝕜 H₁] [AddCommGroup H₂] [Module 𝕜 H₂]
    (T₁ : H₁ →ₗ.[𝕜] H₁) (T₂ : H₂ →ₗ.[𝕜] H₂) (p : WithLp 2 (H₁ × H₂)) :
    p ∈ (directSumLinearPMap T₁ T₂).domain ↔
      (WithLp.ofLp p).1 ∈ T₁.domain ∧ (WithLp.ofLp p).2 ∈ T₂.domain := Iff.rfl

@[simp] theorem directSumLinearPMap_apply {𝕜 H₁ H₂ : Type*} [Ring 𝕜]
    [AddCommGroup H₁] [Module 𝕜 H₁] [AddCommGroup H₂] [Module 𝕜 H₂]
    (T₁ : H₁ →ₗ.[𝕜] H₁) (T₂ : H₂ →ₗ.[𝕜] H₂) (p : (directSumLinearPMap T₁ T₂).domain) :
    directSumLinearPMap T₁ T₂ p = WithLp.toLp 2
      (T₁ ⟨(WithLp.ofLp (p : WithLp 2 (H₁ × H₂))).1, p.2.1⟩,
       T₂ ⟨(WithLp.ofLp (p : WithLp 2 (H₁ × H₂))).2, p.2.2⟩) := rfl

/-- Orthogonal direct sum `T_{η₁} ⊕ T_{η₂}` on `L²(Ω; ℂ²) ⊕ L²(Ω; ℂ²)`. -/
noncomputable def diracOp2DirectSum (Ω : Opens Plane2) (t : Plane2 → Fin 2 → ℝ) (η₁ η₂ : ℝ) :
    WithLp 2 (SpinorL2_2 Ω × SpinorL2_2 Ω) →ₗ.[ℂ] WithLp 2 (SpinorL2_2 Ω × SpinorL2_2 Ω) :=
  directSumLinearPMap (diracOp2 Ω t η₁) (diracOp2 Ω t η₂)

@[simp] theorem diracOp2DirectSum_apply (Ω : Opens Plane2) (t : Plane2 → Fin 2 → ℝ) (η₁ η₂ : ℝ)
    (p : (diracOp2DirectSum Ω t η₁ η₂).domain) :
    diracOp2DirectSum Ω t η₁ η₂ p = WithLp.toLp 2
      (diracOp2 Ω t η₁ ⟨(WithLp.ofLp (p : WithLp 2 (SpinorL2_2 Ω × SpinorL2_2 Ω))).1, p.2.1⟩,
       diracOp2 Ω t η₂ ⟨(WithLp.ofLp (p : WithLp 2 (SpinorL2_2 Ω × SpinorL2_2 Ω))).2, p.2.2⟩) :=
  rfl

/-! ### Theorem 1.1 & Proposition 2.1: Unitary block-diagonalization -/

/-- Hilbert-space unitary equivalence `U : L²(Ω; ℂ⁴) ≃ₗᵢ[ℂ] L²(Ω; ℂ²) ⊕ L²(Ω; ℂ²)` induced by
a unitary `4 × 4` spinor matrix `U`. -/
noncomputable def unitaryDiracEquivOfMat (Ω : Opens Plane2) (U : Mat4)
    (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) :
    SpinorL2_4 Ω ≃ₗᵢ[ℂ] WithLp 2 (SpinorL2_2 Ω × SpinorL2_2 Ω) where
  toFun u :=
    WithLp.toLp 2
      (((spinor4BlockCLM 0).comp (mulMat4CLM U)).compLp u,
       ((spinor4BlockCLM 1).comp (mulMat4CLM U)).compLp u)
  invFun p :=
    ((mulMat4CLM Uᴴ).comp spinor4PairZeroCLM).compLp (WithLp.ofLp p).1 +
      ((mulMat4CLM Uᴴ).comp spinor4PairOneCLM).compLp (WithLp.ofLp p).2
  left_inv u := by
    let L0 := (spinor4BlockCLM 0).comp (mulMat4CLM U)
    let L1 := (spinor4BlockCLM 1).comp (mulMat4CLM U)
    let R0 := (mulMat4CLM Uᴴ).comp spinor4PairZeroCLM
    let R1 := (mulMat4CLM Uᴴ).comp spinor4PairOneCLM
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (R0.compLp (L0.compLp u)) (R1.compLp (L1.compLp u)),
      R0.coeFn_compLp (L0.compLp u), R1.coeFn_compLp (L1.compLp u),
      L0.coeFn_compLp u, L1.coeFn_compLp u] with x hadd hr0 hr1 hl0 hl1
    rw [hadd, Pi.add_apply, hr0, hr1, hl0, hl1]
    simp only [L0, L1, R0, R1, ContinuousLinearMap.coe_comp, Function.comp_apply,
      mulMat4CLM_apply, spinor4BlockCLM_apply, spinor4PairZeroCLM_apply, spinor4PairOneCLM_apply,
      ← mulMat4_add, ← spinor4Pair_eq_add, spinor4Pair_spinor4Block, ← mulMat4_mul, hU2,
      mulMat4_one]
  right_inv p := by
    let R0 := (mulMat4CLM Uᴴ).comp spinor4PairZeroCLM
    let R1 := (mulMat4CLM Uᴴ).comp spinor4PairOneCLM
    have hcomp : ∀ k : Fin 2, (((spinor4BlockCLM k).comp (mulMat4CLM U)).compLp
        (R0.compLp (WithLp.ofLp p).1 + R1.compLp (WithLp.ofLp p).2)) =
        if k = 0 then (WithLp.ofLp p).1 else (WithLp.ofLp p).2 := by
      intro k
      apply Lp.ext
      filter_upwards [((spinor4BlockCLM k).comp (mulMat4CLM U)).coeFn_compLp
          (R0.compLp (WithLp.ofLp p).1 + R1.compLp (WithLp.ofLp p).2),
        Lp.coeFn_add (R0.compLp (WithLp.ofLp p).1) (R1.compLp (WithLp.ofLp p).2),
        R0.coeFn_compLp (WithLp.ofLp p).1, R1.coeFn_compLp (WithLp.ofLp p).2]
        with x hl hadd hr0 hr1
      rw [hl, hadd, Pi.add_apply, hr0, hr1]
      simp only [R0, R1, ContinuousLinearMap.coe_comp, Function.comp_apply,
        mulMat4CLM_apply, spinor4BlockCLM_apply, spinor4PairZeroCLM_apply, spinor4PairOneCLM_apply,
        ← mulMat4_add, ← spinor4Pair_eq_add, ← mulMat4_mul, hU1, mulMat4_one]
      fin_cases k <;> simp
    apply WithLp.ofLp_injective
    ext1
    · exact hcomp 0
    · exact hcomp 1
  map_add' u v := by
    have hadd : ∀ k : Fin 2, ((spinor4BlockCLM k).comp (mulMat4CLM U)).compLp (u + v) =
        ((spinor4BlockCLM k).comp (mulMat4CLM U)).compLp u +
          ((spinor4BlockCLM k).comp (mulMat4CLM U)).compLp v := by
      intro k; let Lk := (spinor4BlockCLM k).comp (mulMat4CLM U); apply Lp.ext
      filter_upwards [Lk.coeFn_compLp (u + v), Lp.coeFn_add u v,
        Lp.coeFn_add (Lk.compLp u) (Lk.compLp v), Lk.coeFn_compLp u, Lk.coeFn_compLp v]
        with x h1 h2 h3 h4 h5
      change (Lk.compLp (u + v) : SpinorL2_2 Ω) x = (Lk.compLp u + Lk.compLp v : SpinorL2_2 Ω) x
      rw [h1, h2, Pi.add_apply, map_add, h3, Pi.add_apply, h4, h5]
    apply WithLp.ofLp_injective; ext1; exacts [hadd 0, hadd 1]
  map_smul' c u := by
    have hsmul : ∀ k : Fin 2, ((spinor4BlockCLM k).comp (mulMat4CLM U)).compLp (c • u) =
        c • ((spinor4BlockCLM k).comp (mulMat4CLM U)).compLp u := by
      intro k; let Lk := (spinor4BlockCLM k).comp (mulMat4CLM U); apply Lp.ext
      filter_upwards [Lk.coeFn_compLp (c • u), Lp.coeFn_smul c u,
        Lp.coeFn_smul c (Lk.compLp u), Lk.coeFn_compLp u] with x h1 h2 h3 h4
      change (Lk.compLp (c • u) : SpinorL2_2 Ω) x = (c • Lk.compLp u : SpinorL2_2 Ω) x
      rw [h1, h2, Pi.smul_apply, map_smul, h3, Pi.smul_apply, h4]
    apply WithLp.ofLp_injective; ext1; exacts [hsmul 0, hsmul 1]
  norm_map' u := by
    let L0 := (spinor4BlockCLM 0).comp (mulMat4CLM U)
    let L1 := (spinor4BlockCLM 1).comp (mulMat4CLM U)
    have hinner : ⟪WithLp.toLp 2 (L0.compLp u, L1.compLp u),
        WithLp.toLp 2 (L0.compLp u, L1.compLp u)⟫_ℂ = ⟪u, u⟫_ℂ := by
      rw [WithLp.prod_inner_apply, L2.inner_def, L2.inner_def, L2.inner_def,
        ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
      refine integral_congr_ae ?_
      filter_upwards [L0.coeFn_compLp u, L1.coeFn_compLp u] with x h0 h1
      rw [h0, h1, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K]
      have hnorm : ‖L0 (u x)‖ ^ 2 + ‖L1 (u x)‖ ^ 2 = ‖u x‖ ^ 2 := by
        have hin := inner_mulMat4_eq_of_conjTranspose_mul hU2 (u x) (u x)
        simp only [inner_self_eq_norm_sq_to_K, coe_algebraMap] at hin
        have hre : ‖mulMat4 U (u x)‖ ^ 2 = ‖u x‖ ^ 2 := by exact_mod_cast hin
        exact (norm_sq_spinor4_eq (mulMat4 U (u x))).symm.trans hre
      exact_mod_cast hnorm
    simp only [inner_self_eq_norm_sq_to_K, coe_algebraMap] at hinner
    have hsq : ‖WithLp.toLp 2 (L0.compLp u, L1.compLp u)‖ ^ 2 = ‖u‖ ^ 2 := by exact_mod_cast hinner
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Hilbert-space unitary equivalence `U_{vec(ν)} : L²(Ω; ℂ⁴) ≃ₗᵢ[ℂ] L²(Ω; ℂ²) ⊕ L²(Ω; ℂ²)`
in the polar `vec(ν)` parameterization (`Proposition 2.1`). -/
noncomputable def unitaryDiracEquivPolar (Ω : Opens Plane2) (θν φν : ℝ) :
    SpinorL2_4 Ω ≃ₗᵢ[ℂ] WithLp 2 (SpinorL2_2 Ω × SpinorL2_2 Ω) :=
  unitaryDiracEquivOfMat Ω (unitaryNuPolar θν φν)
    (unitaryNuPolar_mul_conjTranspose θν φν) (conjTranspose_mul_unitaryNuPolar θν φν)

/-- Hilbert-space unitary equivalence `U_{vec(ν)} : L²(Ω; ℂ⁴) ≃ₗᵢ[ℂ] L²(Ω; ℂ²) ⊕ L²(Ω; ℂ²)`
in the latitude `vec(ν)` parameterization (`Proposition 2.1`).
-/
noncomputable def unitaryDiracEquivLat (Ω : Opens Plane2) (θν φν : ℝ) :
    SpinorL2_4 Ω ≃ₗᵢ[ℂ] WithLp 2 (SpinorL2_2 Ω × SpinorL2_2 Ω) :=
  unitaryDiracEquivPolar Ω (Real.pi / 2 - θν) φν

theorem unitaryDiracEquivLat_eq_polar (Ω : Opens Plane2) (θν φν : ℝ) :
    unitaryDiracEquivLat Ω θν φν = unitaryDiracEquivPolar Ω (Real.pi / 2 - θν) φν := rfl

private lemma isClassicalDom4Polar_of_pair {Ω : Opens Plane2} {t : Plane2 → Fin 2 → ℝ}
    {Λ Θ θν φν : ℝ} {U : Mat4} (hU2 : Uᴴ * U = 1)
    (hbc : ∀ s, U * boundaryMat4Polar Λ Θ θν φν (t s) * Uᴴ =
      blockDiag2 (boundaryMat2 (etaPlus Λ Θ) (t s)) (boundaryMat2 (etaMinus Λ Θ) (t s)))
    {φ₁ φ₂ : Plane2 → Spinor2}
    (hφ₁ : IsClassicalDom2 Ω t (etaPlus Λ Θ) φ₁)
    (hφ₂ : IsClassicalDom2 Ω t (etaMinus Λ Θ) φ₂) :
    IsClassicalDom4Polar Ω t Λ Θ θν φν
      (fun x ↦ (((mulMat4CLM Uᴴ).comp spinor4PairZeroCLM).restrictScalars ℝ) (φ₁ x) +
        (((mulMat4CLM Uᴴ).comp spinor4PairOneCLM).restrictScalars ℝ) (φ₂ x)) := by
  have hM : ∀ s, boundaryMat4Polar Λ Θ θν φν (t s) * Uᴴ =
      Uᴴ * blockDiag2 (boundaryMat2 (etaPlus Λ Θ) (t s))
        (boundaryMat2 (etaMinus Λ Θ) (t s)) := by
    intro s; rw [← hbc s, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
  have hz : ∀ A : Mat2, mulMat2 A 0 = 0 := fun A ↦ by ext i; simp [mulMat2]
  refine isClassicalDom_add
    (isClassicalDom_comp (((mulMat4CLM Uᴴ).comp spinor4PairZeroCLM).restrictScalars ℝ)
      (fun s _ v ↦ ?_) hφ₁)
    (isClassicalDom_comp (((mulMat4CLM Uᴴ).comp spinor4PairOneCLM).restrictScalars ℝ)
      (fun s _ v ↦ ?_) hφ₂)
  · change mulMat4 Uᴴ (spinor4Pair (mulMat2 (boundaryMat2 (etaPlus Λ Θ) (t s)) v) 0) =
      mulMat4 (boundaryMat4Polar Λ Θ θν φν (t s)) (mulMat4 Uᴴ (spinor4Pair v 0))
    rw [← mulMat4_mul, hM s, mulMat4_mul, mulMat4_blockDiag2_spinor4Pair, hz]
  · change mulMat4 Uᴴ (spinor4Pair 0 (mulMat2 (boundaryMat2 (etaMinus Λ Θ) (t s)) v)) =
      mulMat4 (boundaryMat4Polar Λ Θ θν φν (t s)) (mulMat4 Uᴴ (spinor4Pair 0 v))
    rw [← mulMat4_mul, hM s, mulMat4_mul, mulMat4_blockDiag2_spinor4Pair, hz]

private lemma unitaryConj_diracOp4OfMat_domain (Ω : Opens Plane2) (t : Plane2 → Fin 2 → ℝ)
    (Λ Θ θν φν : ℝ) (U : Mat4) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (hbc : ∀ s, U * boundaryMat4Polar Λ Θ θν φν (t s) * Uᴴ =
      blockDiag2 (boundaryMat2 (etaPlus Λ Θ) (t s)) (boundaryMat2 (etaMinus Λ Θ) (t s))) :
    (LinearPMap.unitaryConj (unitaryDiracEquivOfMat Ω U hU1 hU2)
        (diracOp4Polar Ω t Λ Θ θν φν)).domain =
      (diracOp2DirectSum Ω t (etaPlus Λ Θ) (etaMinus Λ Θ)).domain := by
  let e := unitaryDiracEquivOfMat Ω U hU1 hU2
  let L0 := (spinor4BlockCLM 0).comp (mulMat4CLM U)
  let L1 := (spinor4BlockCLM 1).comp (mulMat4CLM U)
  let R0 := (mulMat4CLM Uᴴ).comp spinor4PairZeroCLM
  let R1 := (mulMat4CLM Uᴴ).comp spinor4PairOneCLM
  have hM_left : ∀ s, U * boundaryMat4Polar Λ Θ θν φν (t s) =
      blockDiag2 (boundaryMat2 (etaPlus Λ Θ) (t s))
        (boundaryMat2 (etaMinus Λ Θ) (t s)) * U := by
    intro s; rw [← hbc s, Matrix.mul_assoc, Matrix.mul_assoc, hU2, Matrix.mul_one]
  ext p
  rw [LinearPMap.mem_unitaryConj_domain_iff]
  constructor
  · rintro ⟨Ψ, hΨ, hsymm⟩
    refine ⟨⟨fun x ↦ L0 (Ψ x),
        isClassicalDom_comp (L0.restrictScalars ℝ) (fun s _ v ↦ ?_) hΨ, ?_⟩,
      ⟨fun x ↦ L1 (Ψ x),
        isClassicalDom_comp (L1.restrictScalars ℝ) (fun s _ v ↦ ?_) hΨ, ?_⟩⟩
    · change spinor4Block (mulMat4 U (mulMat4 (boundaryMat4Polar Λ Θ θν φν (t s)) v)) 0 =
        mulMat2 (boundaryMat2 (etaPlus Λ Θ) (t s)) (spinor4Block (mulMat4 U v) 0)
      rw [← mulMat4_mul, hM_left s, mulMat4_mul, spinor4Block_mulMat4_blockDiag2_zero]
    · have hp1 : (WithLp.ofLp p).1 = L0.compLp (e.symm p) :=
        (congrArg (fun q : WithLp 2 (SpinorL2_2 Ω × SpinorL2_2 Ω) ↦ (WithLp.ofLp q).1)
          (e.apply_symm_apply p)).symm
      exact Filter.EventuallyEq.trans
        (Filter.EventuallyEq.of_eq (congrArg (fun u : SpinorL2_2 Ω ↦ (u : Plane2 → Spinor2)) hp1))
        (Filter.EventuallyEq.trans (L0.coeFn_compLp (e.symm p))
          (hsymm.mono fun _ hx ↦ congrArg L0 hx))
    · change spinor4Block (mulMat4 U (mulMat4 (boundaryMat4Polar Λ Θ θν φν (t s)) v)) 1 =
        mulMat2 (boundaryMat2 (etaMinus Λ Θ) (t s)) (spinor4Block (mulMat4 U v) 1)
      rw [← mulMat4_mul, hM_left s, mulMat4_mul, spinor4Block_mulMat4_blockDiag2_one]
    · have hp2 : (WithLp.ofLp p).2 = L1.compLp (e.symm p) :=
        (congrArg (fun q : WithLp 2 (SpinorL2_2 Ω × SpinorL2_2 Ω) ↦ (WithLp.ofLp q).2)
          (e.apply_symm_apply p)).symm
      exact Filter.EventuallyEq.trans
        (Filter.EventuallyEq.of_eq (congrArg (fun u : SpinorL2_2 Ω ↦ (u : Plane2 → Spinor2)) hp2))
        (Filter.EventuallyEq.trans (L1.coeFn_compLp (e.symm p))
          (hsymm.mono fun _ hx ↦ congrArg L1 hx))
  · rintro ⟨⟨φ₁, hφ₁, hp1⟩, ⟨φ₂, hφ₂, hp2⟩⟩
    let Ψ : Plane2 → Spinor4 :=
      fun x ↦ (R0.restrictScalars ℝ) (φ₁ x) + (R1.restrictScalars ℝ) (φ₂ x)
    refine ⟨Ψ, isClassicalDom4Polar_of_pair hU2 hbc hφ₁ hφ₂, ?_⟩
    have hsymm : e.symm p = R0.compLp (WithLp.ofLp p).1 + R1.compLp (WithLp.ofLp p).2 := rfl
    rw [hsymm]
    refine (Lp.coeFn_add _ _).trans ?_
    filter_upwards [R0.coeFn_compLp (WithLp.ofLp p).1, R1.coeFn_compLp (WithLp.ofLp p).2,
      hp1, hp2] with x hr0 hr1 h1 h2
    rw [Pi.add_apply, hr0, hr1]
    exact congrArg₂ (fun a b ↦ R0 a + R1 b) h1 h2

private lemma mulMat4_diracExpr4_pair {Ω : Opens Plane2} (U : Mat4) (V : Mat2)
    (hUV : U = kron2 V sigma0) (hU1 : U * Uᴴ = 1)
    {φ₁ φ₂ : Plane2 → Spinor2}
    (hφ₁ : ContDiffOn ℝ 1 φ₁ (closure (Ω : Set Plane2)))
    (hφ₂ : ContDiffOn ℝ 1 φ₂ (closure (Ω : Set Plane2)))
    {x : Plane2} (hx : x ∈ (Ω : Set Plane2)) :
    mulMat4 U (diracExpr4
      (fun y ↦ (((mulMat4CLM Uᴴ).comp spinor4PairZeroCLM).restrictScalars ℝ) (φ₁ y) +
        (((mulMat4CLM Uᴴ).comp spinor4PairOneCLM).restrictScalars ℝ) (φ₂ y)) x) =
      spinor4Pair (diracExpr2 φ₁ x) (diracExpr2 φ₂ x) := by
  have hUconj : Uᴴ = kron2 Vᴴ sigma0 := by
    rw [hUV, kron2_conjTranspose, isHermitian_sigma0.eq]
  have h1 := differentiableAt_of_contDiffOn_closure hφ₁ hx
  have h2 := differentiableAt_of_contDiffOn_closure hφ₂ hx
  have hΨeq : (fun y ↦ (((mulMat4CLM Uᴴ).comp spinor4PairZeroCLM).restrictScalars ℝ) (φ₁ y) +
      (((mulMat4CLM Uᴴ).comp spinor4PairOneCLM).restrictScalars ℝ) (φ₂ y)) =
      fun y ↦ mulMat4 (kron2 Vᴴ sigma0) (spinor4Pair (φ₁ y) (φ₂ y)) := by
    funext y
    change mulMat4 Uᴴ (spinor4Pair (φ₁ y) 0) + mulMat4 Uᴴ (spinor4Pair 0 (φ₂ y)) = _
    rw [← mulMat4_add, ← spinor4Pair_eq_add, hUconj]
  have hpairDiff : DifferentiableAt ℝ (fun y ↦ spinor4Pair (φ₁ y) (φ₂ y)) x := by
    have heq : (fun y ↦ spinor4Pair (φ₁ y) (φ₂ y)) =
        fun y ↦ spinor4PairZeroCLM.restrictScalars ℝ (φ₁ y) +
          spinor4PairOneCLM.restrictScalars ℝ (φ₂ y) := by
      funext y; exact spinor4Pair_eq_add (φ₁ y) (φ₂ y)
    rw [heq]
    exact ((spinor4PairZeroCLM.restrictScalars ℝ).differentiableAt.comp x h1).add
      ((spinor4PairOneCLM.restrictScalars ℝ).differentiableAt.comp x h2)
  rw [hΨeq, diracExpr4_mulMat4_kron2_sigma0 Vᴴ hpairDiff, ← hUconj, ← mulMat4_mul, hU1,
    mulMat4_one, diracExpr4_eq_spinor4Pair hpairDiff]
  simp only [spinor4Block_spinor4Pair_zero, spinor4Block_spinor4Pair_one]

private lemma unitaryConj_diracOp4OfMat (Ω : Opens Plane2) (t : Plane2 → Fin 2 → ℝ)
    (Λ Θ θν φν : ℝ) (U : Mat4) (V : Mat2) (hUV : U = kron2 V sigma0)
    (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (hbc : ∀ s, U * boundaryMat4Polar Λ Θ θν φν (t s) * Uᴴ =
      blockDiag2 (boundaryMat2 (etaPlus Λ Θ) (t s)) (boundaryMat2 (etaMinus Λ Θ) (t s))) :
    LinearPMap.unitaryConj (unitaryDiracEquivOfMat Ω U hU1 hU2)
        (diracOp4Polar Ω t Λ Θ θν φν) =
      diracOp2DirectSum Ω t (etaPlus Λ Θ) (etaMinus Λ Θ) := by
  let e := unitaryDiracEquivOfMat Ω U hU1 hU2
  let R0 := (mulMat4CLM Uᴴ).comp spinor4PairZeroCLM
  let R1 := (mulMat4CLM Uᴴ).comp spinor4PairOneCLM
  refine LinearPMap.ext (unitaryConj_diracOp4OfMat_domain Ω t Λ Θ θν φν U hU1 hU2 hbc)
    fun p hp1 hp2 ↦ ?_
  obtain ⟨φ₁, hφ₁, hLp1⟩ := hp2.1
  obtain ⟨φ₂, hφ₂, hLp2⟩ := hp2.2
  let Ψ : Plane2 → Spinor4 :=
    fun x ↦ (R0.restrictScalars ℝ) (φ₁ x) + (R1.restrictScalars ℝ) (φ₂ x)
  have hΨ := isClassicalDom4Polar_of_pair hU2 hbc hφ₁ hφ₂
  have hsymm : (e.symm p : Plane2 → Spinor4) =ᵐ[volume.restrict (Ω : Set Plane2)] Ψ := by
    have hsymm0 : e.symm p = R0.compLp (WithLp.ofLp p).1 + R1.compLp (WithLp.ofLp p).2 := rfl
    rw [hsymm0]
    refine (Lp.coeFn_add _ _).trans ?_
    filter_upwards [R0.coeFn_compLp (WithLp.ofLp p).1, R1.coeFn_compLp (WithLp.ofLp p).2,
      hLp1, hLp2] with x hr0 hr1 h1 h2
    rw [Pi.add_apply, hr0, hr1]
    exact congrArg₂ (fun a b ↦ R0 a + R1 b) h1 h2
  have hp1' : e.symm p ∈ (diracOp4Polar Ω t Λ Θ θν φν).domain :=
    LinearPMap.mem_unitaryConj_domain_iff.mp hp1
  have hT := diracOp4Polar_apply_of_memLp ⟨e.symm p, hp1'⟩ hΨ hsymm
  have hT1 := diracOp2_apply_of_memLp ⟨(WithLp.ofLp p).1, hp2.1⟩ hφ₁ hLp1
  have hT2 := diracOp2_apply_of_memLp ⟨(WithLp.ofLp p).2, hp2.2⟩ hφ₂ hLp2
  have hds : diracOp2DirectSum Ω t (etaPlus Λ Θ) (etaMinus Λ Θ) ⟨p, hp2⟩ =
      WithLp.toLp 2 (diracOp2 Ω t (etaPlus Λ Θ) ⟨(WithLp.ofLp p).1, hp2.1⟩,
        diracOp2 Ω t (etaMinus Λ Θ) ⟨(WithLp.ofLp p).2, hp2.2⟩) :=
    directSumLinearPMap_apply (diracOp2 Ω t (etaPlus Λ Θ)) (diracOp2 Ω t (etaMinus Λ Θ)) ⟨p, hp2⟩
  rw [LinearPMap.unitaryConj_apply, hT, hds, hT1, hT2]
  have hblk : ∀ (k : Fin 2) {η : ℝ} {φ : Plane2 → Spinor2} (hφ : IsClassicalDom2 Ω t η φ)
      (hbk : ∀ x ∈ (Ω : Set Plane2), spinor4Block (mulMat4 U (diracExpr4 Ψ x)) k = diracExpr2 φ x),
      (((spinor4BlockCLM k).comp (mulMat4CLM U)).compLp
        ((memLp_diracExpr4_polar hΨ).toLp (diracExpr4 Ψ))) =
        (memLp_diracExpr2 hφ).toLp (diracExpr2 φ) := by
    intro k η φ hφ hbk; apply Lp.ext
    filter_upwards [((spinor4BlockCLM k).comp (mulMat4CLM U)).coeFn_compLp
        ((memLp_diracExpr4_polar hΨ).toLp (diracExpr4 Ψ)),
      (memLp_diracExpr4_polar hΨ).coeFn_toLp, (memLp_diracExpr2 hφ).coeFn_toLp,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hlk hΨx hφx hxΩ
    rw [hlk, hΨx, hφx]; exact hbk x hxΩ
  exact congrArg (WithLp.toLp 2) (Prod.ext
    (hblk 0 hφ₁ fun x hxΩ ↦ by
      rw [mulMat4_diracExpr4_pair U V hUV hU1 hφ₁.1 hφ₂.1 hxΩ, spinor4Block_spinor4Pair_zero])
    (hblk 1 hφ₂ fun x hxΩ ↦ by
      rw [mulMat4_diracExpr4_pair U V hUV hU1 hφ₁.1 hφ₂.1 hxΩ, spinor4Block_spinor4Pair_one]))

/-- **Theorem 1.1 & Proposition 2.1,
polar parameterization**: `U_{vec(ν)} H_Γ U_{vec(ν)}^* = T_{η₊} ⊕ T_{η₋}`. -/
theorem unitaryConj_diracOp4Polar (Ω : Opens Plane2) (t : Plane2 → Fin 2 → ℝ) (Λ Θ θν φν : ℝ) :
    LinearPMap.unitaryConj (unitaryDiracEquivPolar Ω θν φν) (diracOp4Polar Ω t Λ Θ θν φν) =
      diracOp2DirectSum Ω t (etaPlus Λ Θ) (etaMinus Λ Θ) :=
  unitaryConj_diracOp4OfMat Ω t Λ Θ θν φν
    (unitaryNuPolar θν φν) (spinorRotY θν * spinorRotZ φν) rfl
    (unitaryNuPolar_mul_conjTranspose θν φν) (conjTranspose_mul_unitaryNuPolar θν φν)
    (fun s ↦ unitaryNuPolar_conj_boundaryMat4Polar Λ Θ θν φν (t s))

/-- **Theorem 1.1 & Proposition 2.1,
latitude parameterization**: `U_{vec(ν)} H_Γ U_{vec(ν)}^* = T_{η₊} ⊕ T_{η₋}`. -/
theorem unitaryConj_diracOp4Lat (Ω : Opens Plane2) (t : Plane2 → Fin 2 → ℝ) (Λ Θ θν φν : ℝ) :
    LinearPMap.unitaryConj (unitaryDiracEquivLat Ω θν φν) (diracOp4Lat Ω t Λ Θ θν φν) =
      diracOp2DirectSum Ω t (etaPlus Λ Θ) (etaMinus Λ Θ) :=
  unitaryConj_diracOp4Polar Ω t Λ Θ (Real.pi / 2 - θν) φν

private def graphDirectSumEquiv (𝕜 H₁ H₂ : Type*) [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] :
    WithLp 2 (H₁ × H₂) × WithLp 2 (H₁ × H₂) ≃ₜ (H₁ × H₁) × (H₂ × H₂) where
  toFun p :=
    (((WithLp.ofLp p.1).1, (WithLp.ofLp p.2).1), ((WithLp.ofLp p.1).2, (WithLp.ofLp p.2).2))
  invFun q := (WithLp.toLp 2 (q.1.1, q.2.1), WithLp.toLp 2 (q.1.2, q.2.2))
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl
  continuous_toFun := by
    let e := WithLp.prodContinuousLinearEquiv 2 𝕜 H₁ H₂
    exact (((continuous_fst.comp e.continuous).comp continuous_fst).prodMk
      ((continuous_fst.comp e.continuous).comp continuous_snd)).prodMk
      (((continuous_snd.comp e.continuous).comp continuous_fst).prodMk
        ((continuous_snd.comp e.continuous).comp continuous_snd))
  continuous_invFun := by
    let e := (WithLp.prodContinuousLinearEquiv 2 𝕜 H₁ H₂).symm
    exact (e.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))).prodMk
      (e.continuous.comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_snd)))

private lemma graph_directSumLinearPMap_eq {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    (T₁ : H₁ →ₗ.[𝕜] H₁) (T₂ : H₂ →ₗ.[𝕜] H₂) :
    ((directSumLinearPMap T₁ T₂).graph : Set (WithLp 2 (H₁ × H₂) × WithLp 2 (H₁ × H₂))) =
      graphDirectSumEquiv 𝕜 H₁ H₂ ⁻¹'
        ((T₁.graph : Set (H₁ × H₁)) ×ˢ (T₂.graph : Set (H₂ × H₂))) := by
  ext ⟨p, q⟩
  simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_preimage, Set.mem_prod]
  constructor
  · rintro ⟨a, ha, hq⟩
    have ha' := a.2
    have h1 : (WithLp.ofLp (a : WithLp 2 (H₁ × H₂))).1 = (WithLp.ofLp p).1 :=
      congrArg (fun z : WithLp 2 (H₁ × H₂) ↦ (WithLp.ofLp z).1) ha
    have h2 : (WithLp.ofLp (a : WithLp 2 (H₁ × H₂))).2 = (WithLp.ofLp p).2 :=
      congrArg (fun z : WithLp 2 (H₁ × H₂) ↦ (WithLp.ofLp z).2) ha
    exact ⟨⟨⟨_, ha'.1⟩, h1, congrArg (fun z : WithLp 2 (H₁ × H₂) ↦ (WithLp.ofLp z).1) hq⟩,
      ⟨⟨_, ha'.2⟩, h2, congrArg (fun z : WithLp 2 (H₁ × H₂) ↦ (WithLp.ofLp z).2) hq⟩⟩
  · rintro ⟨⟨a₁, h1, hq1⟩, ⟨a₂, h2, hq2⟩⟩
    have ha1 : (WithLp.ofLp p).1 ∈ T₁.domain := by simpa [graphDirectSumEquiv, h1] using a₁.2
    have ha2 : (WithLp.ofLp p).2 ∈ T₂.domain := by simpa [graphDirectSumEquiv, h2] using a₂.2
    refine ⟨⟨p, ha1, ha2⟩, rfl, ?_⟩
    apply WithLp.ofLp_injective; ext1
    · exact (congrArg T₁ (Subtype.ext h1.symm)).trans hq1
    · exact (congrArg T₂ (Subtype.ext h2.symm)).trans hq2

private lemma closure_graph_directSumLinearPMap_eq {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    (T₁ : H₁ →ₗ.[𝕜] H₁) (T₂ : H₂ →ₗ.[𝕜] H₂) :
    _root_.closure ((directSumLinearPMap T₁ T₂).graph :
      Set (WithLp 2 (H₁ × H₂) × WithLp 2 (H₁ × H₂))) =
    graphDirectSumEquiv 𝕜 H₁ H₂ ⁻¹'
      (_root_.closure (T₁.graph : Set (H₁ × H₁)) ×ˢ
        _root_.closure (T₂.graph : Set (H₂ × H₂))) := by
  rw [graph_directSumLinearPMap_eq, ← (graphDirectSumEquiv 𝕜 H₁ H₂).preimage_closure,
    closure_prod_eq]

private lemma dense_directSumLinearPMap_domain_iff {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    (T₁ : H₁ →ₗ.[𝕜] H₁) (T₂ : H₂ →ₗ.[𝕜] H₂) :
    Dense ((directSumLinearPMap T₁ T₂).domain : Set (WithLp 2 (H₁ × H₂))) ↔
      Dense (T₁.domain : Set H₁) ∧ Dense (T₂.domain : Set H₂) := by
  let e := (WithLp.prodContinuousLinearEquiv 2 𝕜 H₁ H₂).toHomeomorph
  have hset : ((directSumLinearPMap T₁ T₂).domain : Set (WithLp 2 (H₁ × H₂))) =
      e ⁻¹' ((T₁.domain : Set H₁) ×ˢ (T₂.domain : Set H₂)) := by
    ext p; simp [e, mem_directSumLinearPMap_domain_iff]
  rw [hset, dense_iff_closure_eq, dense_iff_closure_eq, dense_iff_closure_eq,
    ← e.preimage_closure, closure_prod_eq]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext x₁; simp only [Set.mem_univ, iff_true]
      have hx : e.symm (x₁, 0) ∈ e ⁻¹'
          (_root_.closure (T₁.domain : Set H₁) ×ˢ _root_.closure (T₂.domain : Set H₂)) := by
        rw [h]; trivial
      simpa using hx.1
    · ext x₂; simp only [Set.mem_univ, iff_true]
      have hx : e.symm (0, x₂) ∈ e ⁻¹'
          (_root_.closure (T₁.domain : Set H₁) ×ˢ _root_.closure (T₂.domain : Set H₂)) := by
        rw [h]; trivial
      simpa using hx.2
  · rintro ⟨h1, h2⟩; rw [h1, h2, Set.univ_prod_univ, Set.preimage_univ]

private lemma isClosable_directSumLinearPMap_iff {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    (T₁ : H₁ →ₗ.[𝕜] H₁) (T₂ : H₂ →ₗ.[𝕜] H₂) :
    (directSumLinearPMap T₁ T₂).IsClosable ↔ T₁.IsClosable ∧ T₂.IsClosable := by
  constructor
  · rintro ⟨G, hG⟩
    have hG' : _root_.closure ((directSumLinearPMap T₁ T₂).graph :
        Set (WithLp 2 (H₁ × H₂) × WithLp 2 (H₁ × H₂))) =
        (G.graph : Set (WithLp 2 (H₁ × H₂) × WithLp 2 (H₁ × H₂))) := by
      have hG'' := congrArg (fun S : Submodule 𝕜 (WithLp 2 (H₁ × H₂) × WithLp 2 (H₁ × H₂)) ↦
        (S : Set (WithLp 2 (H₁ × H₂) × WithLp 2 (H₁ × H₂)))) hG
      rwa [Submodule.topologicalClosure_coe] at hG''
    refine ⟨⟨T₁.graph.topologicalClosure.toLinearPMap, ?_⟩,
      ⟨T₂.graph.topologicalClosure.toLinearPMap, ?_⟩⟩
    · rw [Submodule.toLinearPMap_graph_eq]; intro y hy hy1
      have hp0 : WithLp.toLp 2 (y.1, (0 : H₂)) = 0 := by
        apply WithLp.ofLp_injective; ext1 <;> simp [hy1]
      have hmem : (WithLp.toLp 2 (y.1, (0 : H₂)), WithLp.toLp 2 (y.2, (0 : H₂))) ∈
          (G.graph : Set (WithLp 2 (H₁ × H₂) × WithLp 2 (H₁ × H₂))) := by
        rw [← hG', closure_graph_directSumLinearPMap_eq]
        exact ⟨hy, subset_closure T₂.graph.zero_mem⟩
      exact congrArg (fun p : WithLp 2 (H₁ × H₂) ↦ (WithLp.ofLp p).1)
        (G.graph_fst_eq_zero_snd hmem hp0)
    · rw [Submodule.toLinearPMap_graph_eq]; intro y hy hy1
      have hp0 : WithLp.toLp 2 ((0 : H₁), y.1) = 0 := by
        apply WithLp.ofLp_injective; ext1 <;> simp [hy1]
      have hmem : (WithLp.toLp 2 ((0 : H₁), y.1), WithLp.toLp 2 ((0 : H₁), y.2)) ∈
          (G.graph : Set (WithLp 2 (H₁ × H₂) × WithLp 2 (H₁ × H₂))) := by
        rw [← hG', closure_graph_directSumLinearPMap_eq]
        exact ⟨subset_closure T₁.graph.zero_mem, hy⟩
      exact congrArg (fun p : WithLp 2 (H₁ × H₂) ↦ (WithLp.ofLp p).2)
        (G.graph_fst_eq_zero_snd hmem hp0)
  · rintro ⟨h1, h2⟩
    refine LinearPMap.isClosable_iff_exists_closed_extension.mpr
      ⟨directSumLinearPMap T₁.closure T₂.closure, ?_,
       ⟨fun p hp ↦ ⟨T₁.le_closure.1 hp.1, T₂.le_closure.1 hp.2⟩, fun p q hpq ↦ ?_⟩⟩
    · rw [LinearPMap.IsClosed, graph_directSumLinearPMap_eq]
      exact (h1.closure_isClosed.prod h2.closure_isClosed).preimage
        (graphDirectSumEquiv 𝕜 H₁ H₂).continuous
    · apply WithLp.ofLp_injective; ext1
      · exact T₁.le_closure.2 (congrArg (fun z : WithLp 2 (H₁ × H₂) ↦ (WithLp.ofLp z).1) hpq)
      · exact T₂.le_closure.2 (congrArg (fun z : WithLp 2 (H₁ × H₂) ↦ (WithLp.ofLp z).2) hpq)

private lemma closure_directSumLinearPMap_of_isClosable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    {T₁ : H₁ →ₗ.[𝕜] H₁} {T₂ : H₂ →ₗ.[𝕜] H₂}
    (h1 : T₁.IsClosable) (h2 : T₂.IsClosable) :
    (directSumLinearPMap T₁ T₂).closure = directSumLinearPMap T₁.closure T₂.closure := by
  have h12 := (isClosable_directSumLinearPMap_iff T₁ T₂).mpr ⟨h1, h2⟩
  apply LinearPMap.eq_of_eq_graph; ext ⟨p, q⟩
  change (p, q) ∈ ((directSumLinearPMap T₁ T₂).closure.graph : Set _) ↔
    (p, q) ∈ ((directSumLinearPMap T₁.closure T₂.closure).graph : Set _)
  rw [← h12.graph_closure_eq_closure_graph, Submodule.topologicalClosure_coe,
    closure_graph_directSumLinearPMap_eq, graph_directSumLinearPMap_eq]
  simp only [Set.mem_preimage, Set.mem_prod, ← h1.graph_closure_eq_closure_graph,
    ← h2.graph_closure_eq_closure_graph, Submodule.topologicalClosure_coe]

private lemma closure_directSumLinearPMap_le {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    (T₁ : H₁ →ₗ.[𝕜] H₁) (T₂ : H₂ →ₗ.[𝕜] H₂) :
    (directSumLinearPMap T₁ T₂).closure ≤ directSumLinearPMap T₁.closure T₂.closure := by
  by_cases h12 : T₁.IsClosable ∧ T₂.IsClosable
  · rw [closure_directSumLinearPMap_of_isClosable h12.1 h12.2]
  · have hnot : ¬ (directSumLinearPMap T₁ T₂).IsClosable :=
      fun h ↦ h12 ((isClosable_directSumLinearPMap_iff T₁ T₂).mp h)
    rw [LinearPMap.closure_def' hnot]
    refine ⟨fun p hp ↦ ⟨T₁.le_closure.1 hp.1, T₂.le_closure.1 hp.2⟩, fun p q hpq ↦ ?_⟩
    apply WithLp.ofLp_injective; ext1
    · exact T₁.le_closure.2 (congrArg (fun z : WithLp 2 (H₁ × H₂) ↦ (WithLp.ofLp z).1) hpq)
    · exact T₂.le_closure.2 (congrArg (fun z : WithLp 2 (H₁ × H₂) ↦ (WithLp.ofLp z).2) hpq)

private lemma adjoint_directSumLinearPMap {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    {A₁ : H₁ →ₗ.[𝕜] H₁} {A₂ : H₂ →ₗ.[𝕜] H₂}
    (h1 : Dense (A₁.domain : Set H₁)) (h2 : Dense (A₂.domain : Set H₂)) :
    (directSumLinearPMap A₁ A₂).adjoint = directSumLinearPMap A₁.adjoint A₂.adjoint := by
  have h12 := (dense_directSumLinearPMap_domain_iff A₁ A₂).mpr ⟨h1, h2⟩
  apply LinearPMap.eq_of_eq_graph; ext ⟨p, q⟩
  change (p, q) ∈ ((directSumLinearPMap A₁ A₂).adjoint.graph : Set _) ↔
    (p, q) ∈ ((directSumLinearPMap A₁.adjoint A₂.adjoint).graph : Set _)
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint h12, graph_directSumLinearPMap_eq]
  simp only [Set.mem_preimage, Set.mem_prod, SetLike.mem_coe,
    LinearPMap.adjoint_graph_eq_graph_adjoint h1, LinearPMap.adjoint_graph_eq_graph_adjoint h2,
    Submodule.mem_adjoint_iff, LinearPMap.mem_graph_iff, forall_exists_index]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro a₁ b₁ x₁ ⟨hx₁, hb₁⟩; subst hx₁ hb₁
      let z₁ : (directSumLinearPMap A₁ A₂).domain :=
        ⟨WithLp.toLp 2 ((x₁ : H₁), (0 : H₂)), x₁.2, A₂.domain.zero_mem⟩
      have hz₁ : directSumLinearPMap A₁ A₂ z₁ = WithLp.toLp 2 (A₁ x₁, (0 : H₂)) := by
        apply WithLp.ofLp_injective
        ext1
        · simp [z₁]
        · dsimp [z₁]; exact A₂.map_zero
      change ⟪A₁ x₁, (WithLp.ofLp p).1⟫_𝕜 - ⟪(x₁ : H₁), (WithLp.ofLp q).1⟫_𝕜 = 0
      simpa only [WithLp.prod_inner_apply, inner_zero_left, add_zero] using
        h (WithLp.toLp 2 ((x₁ : H₁), (0 : H₂))) (WithLp.toLp 2 (A₁ x₁, (0 : H₂))) z₁ ⟨rfl, hz₁⟩
    · rintro a₂ b₂ x₂ ⟨hx₂, hb₂⟩; subst hx₂ hb₂
      let z₂ : (directSumLinearPMap A₁ A₂).domain :=
        ⟨WithLp.toLp 2 ((0 : H₁), (x₂ : H₂)), A₁.domain.zero_mem, x₂.2⟩
      have hz₂ : directSumLinearPMap A₁ A₂ z₂ = WithLp.toLp 2 ((0 : H₁), A₂ x₂) := by
        apply WithLp.ofLp_injective
        ext1
        · dsimp [z₂]; exact A₁.map_zero
        · simp [z₂]
      change ⟪A₂ x₂, (WithLp.ofLp p).2⟫_𝕜 - ⟪(x₂ : H₂), (WithLp.ofLp q).2⟫_𝕜 = 0
      simpa only [WithLp.prod_inner_apply, inner_zero_left, zero_add] using
        h (WithLp.toLp 2 ((0 : H₁), (x₂ : H₂))) (WithLp.toLp 2 ((0 : H₁), A₂ x₂)) z₂ ⟨rfl, hz₂⟩
  · rintro ⟨ha1, ha2⟩ a b x ⟨hx, hq⟩; subst hx hq
    have h1x := ha1 _ _ ⟨(WithLp.ofLp (x : WithLp 2 (H₁ × H₂))).1, x.2.1⟩ ⟨rfl, rfl⟩
    have h2x := ha2 _ _ ⟨(WithLp.ofLp (x : WithLp 2 (H₁ × H₂))).2, x.2.2⟩ ⟨rfl, rfl⟩
    dsimp only [graphDirectSumEquiv] at h1x h2x
    simp only [directSumLinearPMap_apply, WithLp.prod_inner_apply]; linear_combination h1x + h2x

private lemma isSelfAdjoint_directSumLinearPMap_iff {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    {A₁ : H₁ →ₗ.[𝕜] H₁} {A₂ : H₂ →ₗ.[𝕜] H₂}
    (h1 : Dense (A₁.domain : Set H₁)) (h2 : Dense (A₂.domain : Set H₂)) :
    IsSelfAdjoint (directSumLinearPMap A₁ A₂) ↔ IsSelfAdjoint A₁ ∧ IsSelfAdjoint A₂ := by
  simp only [_root_.LinearPMap.isSelfAdjoint_def, adjoint_directSumLinearPMap h1 h2]
  constructor
  · intro h
    have hgr := congrArg (fun T : WithLp 2 (H₁ × H₂) →ₗ.[𝕜] WithLp 2 (H₁ × H₂) ↦
      (T.graph : Set (WithLp 2 (H₁ × H₂) × WithLp 2 (H₁ × H₂)))) h
    refine ⟨LinearPMap.eq_of_eq_graph ?_, LinearPMap.eq_of_eq_graph ?_⟩
    · ext ⟨x₁, y₁⟩
      have hg := Set.ext_iff.mp hgr (WithLp.toLp 2 (x₁, 0), WithLp.toLp 2 (y₁, 0))
      simp only [SetLike.mem_coe, graph_directSumLinearPMap_eq, Set.mem_preimage, Set.mem_prod,
        graphDirectSumEquiv] at hg
      exact ⟨fun hx ↦ (hg.mp ⟨hx, A₂.adjoint.graph.zero_mem⟩).1,
        fun hx ↦ (hg.mpr ⟨hx, A₂.graph.zero_mem⟩).1⟩
    · ext ⟨x₂, y₂⟩
      have hg := Set.ext_iff.mp hgr (WithLp.toLp 2 (0, x₂), WithLp.toLp 2 (0, y₂))
      simp only [SetLike.mem_coe, graph_directSumLinearPMap_eq, Set.mem_preimage, Set.mem_prod,
        graphDirectSumEquiv] at hg
      exact ⟨fun hx ↦ (hg.mp ⟨A₁.adjoint.graph.zero_mem, hx⟩).2,
        fun hx ↦ (hg.mpr ⟨A₁.graph.zero_mem, hx⟩).2⟩
  · rintro ⟨hsa1, hsa2⟩; rw [hsa1, hsa2]

private lemma isEssentiallySelfAdjoint_directSumLinearPMap_iff {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    (T₁ : H₁ →ₗ.[𝕜] H₁) (T₂ : H₂ →ₗ.[𝕜] H₂) :
    (directSumLinearPMap T₁ T₂).IsEssentiallySelfAdjoint ↔
      T₁.IsEssentiallySelfAdjoint ∧ T₂.IsEssentiallySelfAdjoint := by
  simp only [LinearPMap.isEssentiallySelfAdjoint_def,
    dense_directSumLinearPMap_domain_iff, isClosable_directSumLinearPMap_iff]
  constructor
  · rintro ⟨⟨hd1, hd2⟩, ⟨hc1, hc2⟩, hsa⟩
    rw [closure_directSumLinearPMap_of_isClosable hc1 hc2,
      isSelfAdjoint_directSumLinearPMap_iff (LinearPMap.dense_closure_domain hd1)
        (LinearPMap.dense_closure_domain hd2)] at hsa
    exact ⟨⟨hd1, hc1, hsa.1⟩, ⟨hd2, hc2, hsa.2⟩⟩
  · rintro ⟨⟨hd1, hc1, hsa1⟩, ⟨hd2, hc2, hsa2⟩⟩
    refine ⟨⟨hd1, hd2⟩, ⟨hc1, hc2⟩, ?_⟩
    rw [closure_directSumLinearPMap_of_isClosable hc1 hc2,
      isSelfAdjoint_directSumLinearPMap_iff (LinearPMap.dense_closure_domain hd1)
        (LinearPMap.dense_closure_domain hd2)]
    exact ⟨hsa1, hsa2⟩

/-- Essential self-adjointness of `H_Γ` reduces to essential self-adjointness of `T_{η₊}` and
`T_{η₋}` (`Theorem 1.1`), polar parameterization. -/
theorem isEssentiallySelfAdjoint_diracOp4Polar_iff (Ω : Opens Plane2) (t : Plane2 → Fin 2 → ℝ)
    (Λ Θ θν φν : ℝ) :
    (diracOp4Polar Ω t Λ Θ θν φν).IsEssentiallySelfAdjoint ↔
      (diracOp2 Ω t (etaPlus Λ Θ)).IsEssentiallySelfAdjoint ∧
        (diracOp2 Ω t (etaMinus Λ Θ)).IsEssentiallySelfAdjoint := by
  rw [← LinearPMap.isEssentiallySelfAdjoint_unitaryConj_iff (unitaryDiracEquivPolar Ω θν φν),
    unitaryConj_diracOp4Polar]
  exact isEssentiallySelfAdjoint_directSumLinearPMap_iff _ _

/-- Essential self-adjointness of `H_Γ` reduces to essential self-adjointness of `T_{η₊}` and
`T_{η₋}` (`Theorem 1.1`), latitude parameterization. -/
theorem isEssentiallySelfAdjoint_diracOp4Lat_iff (Ω : Opens Plane2) (t : Plane2 → Fin 2 → ℝ)
    (Λ Θ θν φν : ℝ) :
    (diracOp4Lat Ω t Λ Θ θν φν).IsEssentiallySelfAdjoint ↔
      (diracOp2 Ω t (etaPlus Λ Θ)).IsEssentiallySelfAdjoint ∧
        (diracOp2 Ω t (etaMinus Λ Θ)).IsEssentiallySelfAdjoint :=
  isEssentiallySelfAdjoint_diracOp4Polar_iff Ω t Λ Θ (Real.pi / 2 - θν) φν

/-! ### Corollary 2.2: Closure domain and Sobolev `H¹(Ω)` inclusion -/

/-- Unitary equivalence of operator closures (`Corollary 2.2`):
`U_{vec(ν)} \overline{H_Γ} U_{vec(ν)}^* = \overline{T_{η₊} ⊕ T_{η₋}}`. -/
theorem unitaryConj_closure_diracOp4Lat (Ω : Opens Plane2) (t : Plane2 → Fin 2 → ℝ)
    (Λ Θ θν φν : ℝ) :
    LinearPMap.unitaryConj (unitaryDiracEquivLat Ω θν φν)
        (diracOp4Lat Ω t Λ Θ θν φν).closure =
      (diracOp2DirectSum Ω t (etaPlus Λ Θ) (etaMinus Λ Θ)).closure := by
  rw [← LinearPMap.closure_unitaryConj, unitaryConj_diracOp4Lat]

/-- Real part of the `j`-th component of a `2`-spinor. -/
noncomputable def coordRe2 (j : Fin 2) : Spinor2 →L[ℝ] ℝ :=
  Complex.reCLM.comp ((EuclideanSpace.proj j).restrictScalars ℝ)

/-- Imaginary part of the `j`-th component of a `2`-spinor. -/
noncomputable def coordIm2 (j : Fin 2) : Spinor2 →L[ℝ] ℝ :=
  Complex.imCLM.comp ((EuclideanSpace.proj j).restrictScalars ℝ)

/-- Real part of the `p`-th component of a `4`-spinor. -/
noncomputable def coordRe4 (p : Fin 2 × Fin 2) : Spinor4 →L[ℝ] ℝ :=
  Complex.reCLM.comp ((EuclideanSpace.proj p).restrictScalars ℝ)

/-- Imaginary part of the `p`-th component of a `4`-spinor. -/
noncomputable def coordIm4 (p : Fin 2 × Fin 2) : Spinor4 →L[ℝ] ℝ :=
  Complex.imCLM.comp ((EuclideanSpace.proj p).restrictScalars ℝ)

/-- Componentwise `H¹(Ω) = W^{1,2}(Ω)` Sobolev regularity for `L²(Ω; ℂ²)` spinors
(`paper.tex:138`, `238`). -/
def MemSobolevH1_2 (Ω : Opens Plane2) (u : SpinorL2_2 Ω) : Prop :=
  ∀ j : Fin 2,
    (∃ w : TauCeti.W1p volume Ω 2, TauCeti.W1p.value w = (coordRe2 j).compLp u) ∧
    (∃ w : TauCeti.W1p volume Ω 2, TauCeti.W1p.value w = (coordIm2 j).compLp u)

/-- Componentwise `H¹(Ω) = W^{1,2}(Ω)` Sobolev regularity for `L²(Ω; ℂ⁴)` spinors
(`paper.tex:170`, `238`). -/
def MemSobolevH1_4 (Ω : Opens Plane2) (u : SpinorL2_4 Ω) : Prop :=
  ∀ p : Fin 2 × Fin 2,
    (∃ w : TauCeti.W1p volume Ω 2, TauCeti.W1p.value w = (coordRe4 p).compLp u) ∧
    (∃ w : TauCeti.W1p volume Ω 2, TauCeti.W1p.value w = (coordIm4 p).compLp u)

/-- Constant `4 × 4` complex matrix multiplication preserves `H¹(Ω; ℂ⁴)` membership. -/
theorem memSobolevH1_4_compLp_mulMat4 {Ω : Opens Plane2} (A : Mat4) {u : SpinorL2_4 Ω}
    (hu : MemSobolevH1_4 Ω u) :
    MemSobolevH1_4 Ω (((mulMat4CLM A).restrictScalars ℝ).compLp u) := by
  let L := (mulMat4CLM A).restrictScalars ℝ
  let W := LinearMap.range (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).toLinearMap
  have hmemW : ∀ f, (∃ w : TauCeti.W1p volume Ω 2, TauCeti.W1p.value w = f) ↔ f ∈ W := fun f ↦ by
    simp only [W, LinearMap.mem_range, ContinuousLinearMap.coe_coe, TauCeti.W1p.valueL_apply]
  have haeLin : ∀ (a b : Fin 2 × Fin 2 → ℝ)
      (f g : Fin 2 × Fin 2 → Lp ℝ 2 (volume.restrict (Ω : Set Plane2)))
      (f₀ g₀ : Plane2 → Fin 2 × Fin 2 → ℝ),
      (∀ q, (f q : Plane2 → ℝ) =ᵐ[volume.restrict (Ω : Set Plane2)] fun x ↦ f₀ x q) →
      (∀ q, (g q : Plane2 → ℝ) =ᵐ[volume.restrict (Ω : Set Plane2)] fun x ↦ g₀ x q) →
      ∀ᵐ x ∂volume.restrict (Ω : Set Plane2),
        (∑ q : Fin 2 × Fin 2, (a q • f q + b q • g q)) x =
          ∑ q : Fin 2 × Fin 2, (a q * f₀ x q + b q * g₀ x q) := by
    intro a b f g f₀ g₀ hf hg
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun q ↦ a q • f q + b q • g q),
      ae_all_iff.mpr fun q ↦ Lp.coeFn_add (a q • f q) (b q • g q),
      ae_all_iff.mpr fun q ↦ Lp.coeFn_smul (a q) (f q),
      ae_all_iff.mpr fun q ↦ Lp.coeFn_smul (b q) (g q),
      ae_all_iff.mpr hf, ae_all_iff.mpr hg] with x hs ha hs1 hs2 hfx hgx
    rw [hs]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [ha q, Pi.add_apply, hs1 q, hs2 q, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      hfx q, hgx q]
  intro p
  have hre_eq : (coordRe4 p).compLp (L.compLp u) =
      ∑ q : Fin 2 × Fin 2, ((A p q).re • (coordRe4 q).compLp u +
        (-(A p q).im) • (coordIm4 q).compLp u) := by
    apply Lp.ext
    filter_upwards [(coordRe4 p).coeFn_compLp (L.compLp u), L.coeFn_compLp u,
      haeLin (fun q ↦ (A p q).re) (fun q ↦ -(A p q).im)
        (fun q ↦ (coordRe4 q).compLp u) (fun q ↦ (coordIm4 q).compLp u)
        (fun x q ↦ ((u x).ofLp q).re) (fun x q ↦ ((u x).ofLp q).im)
        (fun q ↦ (coordRe4 q).coeFn_compLp u) (fun q ↦ (coordIm4 q).coeFn_compLp u)]
      with x h1 h2 h3
    rw [h1, h2, h3]; simp [coordRe4, L, mulMat4, mulVec, dotProduct, mul_re, sub_eq_add_neg]
  have him_eq : (coordIm4 p).compLp (L.compLp u) =
      ∑ q : Fin 2 × Fin 2, ((A p q).re • (coordIm4 q).compLp u +
        (A p q).im • (coordRe4 q).compLp u) := by
    apply Lp.ext
    filter_upwards [(coordIm4 p).coeFn_compLp (L.compLp u), L.coeFn_compLp u,
      haeLin (fun q ↦ (A p q).re) (fun q ↦ (A p q).im)
        (fun q ↦ (coordIm4 q).compLp u) (fun q ↦ (coordRe4 q).compLp u)
        (fun x q ↦ ((u x).ofLp q).im) (fun x q ↦ ((u x).ofLp q).re)
        (fun q ↦ (coordIm4 q).coeFn_compLp u) (fun q ↦ (coordRe4 q).coeFn_compLp u)]
      with x h1 h2 h3
    rw [h1, h2, h3]; simp [coordIm4, L, mulMat4, mulVec, dotProduct, mul_im]
  rw [hre_eq, him_eq]
  exact ⟨(hmemW _).mpr (W.sum_mem fun q _ ↦ W.add_mem (W.smul_mem _ ((hmemW _).mp (hu q).1))
      (W.smul_mem _ ((hmemW _).mp (hu q).2))),
    (hmemW _).mpr (W.sum_mem fun q _ ↦ W.add_mem (W.smul_mem _ ((hmemW _).mp (hu q).2))
      (W.smul_mem _ ((hmemW _).mp (hu q).1)))⟩

private lemma memSobolevH1_4_of_pair {Ω : Opens Plane2} {φ₁ φ₂ : SpinorL2_2 Ω}
    (h1 : MemSobolevH1_2 Ω φ₁) (h2 : MemSobolevH1_2 Ω φ₂) :
    MemSobolevH1_4 Ω (spinor4PairZeroCLM.compLp φ₁ + spinor4PairOneCLM.compLp φ₂) := by
  have hcomp : ∀ (f2 : Fin 2 → Spinor2 →L[ℝ] ℝ) (f4 : Fin 2 × Fin 2 → Spinor4 →L[ℝ] ℝ),
      (∀ k j (v₁ v₂ : Spinor2), f4 (k, j) (spinor4Pair v₁ 0 + spinor4Pair 0 v₂) =
        if k = 0 then f2 j v₁ else f2 j v₂) →
      ∀ k j, (f4 (k, j)).compLp (spinor4PairZeroCLM.compLp φ₁ + spinor4PairOneCLM.compLp φ₂) =
        if k = 0 then (f2 j).compLp φ₁ else (f2 j).compLp φ₂ := by
    intro f2 f4 hf k j; apply Lp.ext
    filter_upwards [(f4 (k, j)).coeFn_compLp
        (spinor4PairZeroCLM.compLp φ₁ + spinor4PairOneCLM.compLp φ₂),
      Lp.coeFn_add (spinor4PairZeroCLM.compLp φ₁) (spinor4PairOneCLM.compLp φ₂),
      spinor4PairZeroCLM.coeFn_compLp φ₁, spinor4PairOneCLM.coeFn_compLp φ₂,
      (f2 j).coeFn_compLp φ₁, (f2 j).coeFn_compLp φ₂] with x h0 ha hz ho hr1 hr2
    rw [h0, ha, Pi.add_apply, hz, ho]
    change f4 (k, j) (spinor4Pair (φ₁ x) 0 + spinor4Pair 0 (φ₂ x)) = _
    rw [hf]; fin_cases k <;> simp [hr1, hr2]
  intro ⟨k, j⟩
  rw [hcomp coordRe2 coordRe4
      (fun k j v₁ v₂ ↦ by fin_cases k <;> simp [coordRe4, coordRe2, spinor4Pair]),
    hcomp coordIm2 coordIm4
      (fun k j v₁ v₂ ↦ by fin_cases k <;> simp [coordIm4, coordIm2, spinor4Pair])]
  fin_cases k; exacts [h1 j, h2 j]

private lemma eq_mulMat4_conjTranspose_pair {Ω : Opens Plane2} (U : Mat4)
    {u : SpinorL2_4 Ω} {w₁ w₂ : SpinorL2_2 Ω}
    (hu_symm : u = ((mulMat4CLM Uᴴ).comp spinor4PairZeroCLM).compLp w₁ +
      ((mulMat4CLM Uᴴ).comp spinor4PairOneCLM).compLp w₂) :
    u = ((mulMat4CLM Uᴴ).restrictScalars ℝ).compLp
      (spinor4PairZeroCLM.compLp w₁ + spinor4PairOneCLM.compLp w₂) := by
  let R0 := (mulMat4CLM Uᴴ).comp spinor4PairZeroCLM
  let R1 := (mulMat4CLM Uᴴ).comp spinor4PairOneCLM
  let L := (mulMat4CLM Uᴴ).restrictScalars ℝ
  have hlhs : ((R0.compLp w₁ + R1.compLp w₂ : SpinorL2_4 Ω) : Plane2 → Spinor4) =ᵐ[
      volume.restrict (Ω : Set Plane2)]
      fun x ↦ mulMat4 Uᴴ (spinor4Pair (w₁ x) 0) + mulMat4 Uᴴ (spinor4Pair 0 (w₂ x)) :=
    Filter.EventuallyEq.trans (Lp.coeFn_add (R0.compLp w₁) (R1.compLp w₂))
      (Filter.EventuallyEq.add (R0.coeFn_compLp w₁) (R1.coeFn_compLp w₂))
  have hrhs : ((L.compLp (spinor4PairZeroCLM.compLp w₁ + spinor4PairOneCLM.compLp w₂) :
      SpinorL2_4 Ω) : Plane2 → Spinor4) =ᵐ[volume.restrict (Ω : Set Plane2)]
      fun x ↦ mulMat4 Uᴴ (spinor4Pair (w₁ x) 0 + spinor4Pair 0 (w₂ x)) :=
    Filter.EventuallyEq.trans
      (L.coeFn_compLp (spinor4PairZeroCLM.compLp w₁ + spinor4PairOneCLM.compLp w₂))
      ((Filter.EventuallyEq.trans
          (Lp.coeFn_add (spinor4PairZeroCLM.compLp w₁) (spinor4PairOneCLM.compLp w₂))
          (Filter.EventuallyEq.add (spinor4PairZeroCLM.coeFn_compLp w₁)
            (spinor4PairOneCLM.coeFn_compLp w₂))).mono fun x hx ↦ by
        change mulMat4 Uᴴ ((spinor4PairZeroCLM.compLp w₁ + spinor4PairOneCLM.compLp w₂) x) = _
        rw [hx]; rfl)
  rw [hu_symm]; apply Lp.ext
  filter_upwards [hlhs, hrhs] with x h1 h2
  rw [h1, h2]; exact (mulMat4_add Uᴴ (spinor4Pair (w₁ x) 0) (spinor4Pair 0 (w₂ x))).symm

/-- **Corollary 2.2 (`\label{cor:domain}`, `paper.tex:236-240`)**: if `\cos \eta_+ \neq 0` and
`\cos \eta_- \neq 0`, then `H¹(Ω)` inclusion of `\mathrm{Dom}(\overline{T_{\eta_\pm}})` implies
`H¹(Ω)` inclusion of `\mathrm{Dom}(\overline{H_\Gamma})`. -/
theorem cor_domain_sobolev (Ω : Opens Plane2) (t : Plane2 → Fin 2 → ℝ) (Λ Θ θν φν : ℝ)
    (hcosPlus : Real.cos (etaPlus Λ Θ) ≠ 0) (hcosMinus : Real.cos (etaMinus Λ Θ) ≠ 0)
    (hdomPlus : Real.cos (etaPlus Λ Θ) ≠ 0 →
      ∀ φ ∈ (diracOp2 Ω t (etaPlus Λ Θ)).closure.domain, MemSobolevH1_2 Ω φ)
    (hdomMinus : Real.cos (etaMinus Λ Θ) ≠ 0 →
      ∀ φ ∈ (diracOp2 Ω t (etaMinus Λ Θ)).closure.domain, MemSobolevH1_2 Ω φ) :
    ∀ u ∈ (diracOp4Lat Ω t Λ Θ θν φν).closure.domain, MemSobolevH1_4 Ω u := by
  intro u hu
  let e := unitaryDiracEquivLat Ω θν φν
  have heu : e u ∈ (diracOp2DirectSum Ω t (etaPlus Λ Θ) (etaMinus Λ Θ)).closure.domain := by
    rw [← unitaryConj_closure_diracOp4Lat]
    exact LinearPMap.map_mem_unitaryConj_domain e (diracOp4Lat Ω t Λ Θ θν φν).closure ⟨u, hu⟩
  have hmem := (closure_directSumLinearPMap_le
    (diracOp2 Ω t (etaPlus Λ Θ)) (diracOp2 Ω t (etaMinus Λ Θ))).1 heu
  have hrot := memSobolevH1_4_compLp_mulMat4 (unitaryNuLat θν φν)ᴴ
    (memSobolevH1_4_of_pair (hdomPlus hcosPlus _ hmem.1) (hdomMinus hcosMinus _ hmem.2))
  have hu_eq := eq_mulMat4_conjTranspose_pair (unitaryNuLat θν φν) (e.symm_apply_apply u).symm
  exact hu_eq.symm ▸ hrot

/-! ### Corollary 2.3: Quadratic-form and spectral gap lower bounds -/

/-- Spectral gap constant `B_η = \min(|\cos η / (1 - \sin η)|, |(1 - \sin η) / \cos η|)`
(`(2.1)`, `paper.tex:244`). -/
noncomputable def bEta (η : ℝ) : ℝ :=
  min |Real.cos η / (1 - Real.sin η)| |(1 - Real.sin η) / Real.cos η|

theorem bEta_nonneg (η : ℝ) : 0 ≤ bEta η := le_min (abs_nonneg _) (abs_nonneg _)

theorem bEta_pos {η : ℝ} (hcos : Real.cos η ≠ 0) : 0 < bEta η := by
  have h1 : 1 - Real.sin η ≠ 0 := by
    intro h0
    have hs : Real.sin η = 1 := (sub_eq_zero.mp h0).symm
    have hsc := Real.cos_sq_add_sin_sq η
    rw [hs] at hsc
    exact hcos (sq_eq_zero_iff.mp (by linarith))
  exact lt_min (abs_pos.mpr (div_ne_zero hcos h1)) (abs_pos.mpr (div_ne_zero h1 hcos))

private lemma linearPMap_coe_apply_of_eq {𝕜 H : Type*} [Ring 𝕜] [AddCommGroup H] [Module 𝕜 H]
    {T₁ T₂ : H →ₗ.[𝕜] H} (h : T₁ = T₂) (x : T₁.domain) (y : T₂.domain) (hxy : (x : H) = y) :
    T₁ x = T₂ y := by
  subst h; cases Subtype.ext hxy; rfl

/-- Quadratic-form lower bound for `H_Γ` inherited from the two-component Dirac blocks
(`paper.tex:268-270`). -/
theorem diracOp4Lat_norm_sq_ge (Ω : Opens Plane2) (t : Plane2 → Fin 2 → ℝ) (Λ Θ θν φν : ℝ)
    {area : ℝ} (harea : 0 < area)
    (hplus : ∀ φ : (diracOp2 Ω t (etaPlus Λ Θ)).domain,
      (2 * Real.pi / area) * bEta (etaPlus Λ Θ) ^ 2 * ‖(φ : SpinorL2_2 Ω)‖ ^ 2 ≤
        ‖diracOp2 Ω t (etaPlus Λ Θ) φ‖ ^ 2)
    (hminus : ∀ φ : (diracOp2 Ω t (etaMinus Λ Θ)).domain,
      (2 * Real.pi / area) * bEta (etaMinus Λ Θ) ^ 2 * ‖(φ : SpinorL2_2 Ω)‖ ^ 2 ≤
        ‖diracOp2 Ω t (etaMinus Λ Θ) φ‖ ^ 2)
    (Ψ : (diracOp4Lat Ω t Λ Θ θν φν).domain) :
    (2 * Real.pi / area) * min (bEta (etaPlus Λ Θ) ^ 2) (bEta (etaMinus Λ Θ) ^ 2) *
        ‖(Ψ : SpinorL2_4 Ω)‖ ^ 2 ≤
      ‖diracOp4Lat Ω t Λ Θ θν φν Ψ‖ ^ 2 := by
  let U := unitaryDiracEquivLat Ω θν φν
  have hOp := unitaryConj_diracOp4Lat Ω t Λ Θ θν φν
  have hmem : U (Ψ : SpinorL2_4 Ω) ∈
      (diracOp2DirectSum Ω t (etaPlus Λ Θ) (etaMinus Λ Θ)).domain := by
    rw [← hOp]; exact LinearPMap.map_mem_unitaryConj_domain U (diracOp4Lat Ω t Λ Θ θν φν) Ψ
  have heval : U (diracOp4Lat Ω t Λ Θ θν φν Ψ) =
      diracOp2DirectSum Ω t (etaPlus Λ Θ) (etaMinus Λ Θ) ⟨U (Ψ : SpinorL2_4 Ω), hmem⟩ :=
    (LinearPMap.unitaryConj_apply_map U (diracOp4Lat Ω t Λ Θ θν φν) Ψ).symm.trans
      (linearPMap_coe_apply_of_eq hOp _ _ rfl)
  let φ₁ : (diracOp2 Ω t (etaPlus Λ Θ)).domain := ⟨(WithLp.ofLp (U (Ψ : SpinorL2_4 Ω))).1, hmem.1⟩
  let φ₂ : (diracOp2 Ω t (etaMinus Λ Θ)).domain := ⟨(WithLp.ofLp (U (Ψ : SpinorL2_4 Ω))).2, hmem.2⟩
  have hnorm_dom : ‖(Ψ : SpinorL2_4 Ω)‖ ^ 2 =
      ‖(φ₁ : SpinorL2_2 Ω)‖ ^ 2 + ‖(φ₂ : SpinorL2_2 Ω)‖ ^ 2 := by
    rw [← U.norm_map (Ψ : SpinorL2_4 Ω), WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hnorm_val : ‖diracOp4Lat Ω t Λ Θ θν φν Ψ‖ ^ 2 =
      ‖diracOp2 Ω t (etaPlus Λ Θ) φ₁‖ ^ 2 + ‖diracOp2 Ω t (etaMinus Λ Θ) φ₂‖ ^ 2 := by
    rw [← U.norm_map (diracOp4Lat Ω t Λ Θ θν φν Ψ), heval]
    simp only [diracOp2DirectSum_apply, WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hc_nonneg : 0 ≤ 2 * Real.pi / area := div_nonneg (by positivity) harea.le
  have hmin1 := min_le_left (bEta (etaPlus Λ Θ) ^ 2) (bEta (etaMinus Λ Θ) ^ 2)
  have hmin2 := min_le_right (bEta (etaPlus Λ Θ) ^ 2) (bEta (etaMinus Λ Θ) ^ 2)
  calc
    (2 * Real.pi / area) * min (bEta (etaPlus Λ Θ) ^ 2) (bEta (etaMinus Λ Θ) ^ 2) *
        ‖(Ψ : SpinorL2_4 Ω)‖ ^ 2
      = (2 * Real.pi / area) * min (bEta (etaPlus Λ Θ) ^ 2) (bEta (etaMinus Λ Θ) ^ 2) *
          ‖(φ₁ : SpinorL2_2 Ω)‖ ^ 2 +
        (2 * Real.pi / area) * min (bEta (etaPlus Λ Θ) ^ 2) (bEta (etaMinus Λ Θ) ^ 2) *
          ‖(φ₂ : SpinorL2_2 Ω)‖ ^ 2 := by rw [hnorm_dom]; ring
    _ ≤ (2 * Real.pi / area) * bEta (etaPlus Λ Θ) ^ 2 * ‖(φ₁ : SpinorL2_2 Ω)‖ ^ 2 +
          (2 * Real.pi / area) * bEta (etaMinus Λ Θ) ^ 2 * ‖(φ₂ : SpinorL2_2 Ω)‖ ^ 2 := by gcongr
    _ ≤ ‖diracOp2 Ω t (etaPlus Λ Θ) φ₁‖ ^ 2 + ‖diracOp2 Ω t (etaMinus Λ Θ) φ₂‖ ^ 2 :=
        add_le_add (hplus φ₁) (hminus φ₂)
    _ = ‖diracOp4Lat Ω t Λ Θ θν φν Ψ‖ ^ 2 := hnorm_val.symm

/-- **Corollary 2.3 (`\label{cor:gap}`, `paper.tex:248-271`)**: when `\cos \eta_+ \neq 0` and
`\cos \eta_- \neq 0`, every eigenvalue `\lambda` of `H_\Gamma` satisfies
`|\lambda|^2 \ge \frac{2\pi}{|\Omega|} \min(B_{\eta_+}^2, B_{\eta_-}^2)`. -/
theorem cor_gap (Ω : Opens Plane2) (t : Plane2 → Fin 2 → ℝ) (Λ Θ θν φν : ℝ)
    (hcosPlus : Real.cos (etaPlus Λ Θ) ≠ 0) (hcosMinus : Real.cos (etaMinus Λ Θ) ≠ 0)
    {area : ℝ} (harea : 0 < area)
    (hplus : Real.cos (etaPlus Λ Θ) ≠ 0 → ∀ φ : (diracOp2 Ω t (etaPlus Λ Θ)).domain,
      (2 * Real.pi / area) * bEta (etaPlus Λ Θ) ^ 2 * ‖(φ : SpinorL2_2 Ω)‖ ^ 2 ≤
        ‖diracOp2 Ω t (etaPlus Λ Θ) φ‖ ^ 2)
    (hminus : Real.cos (etaMinus Λ Θ) ≠ 0 → ∀ φ : (diracOp2 Ω t (etaMinus Λ Θ)).domain,
      (2 * Real.pi / area) * bEta (etaMinus Λ Θ) ^ 2 * ‖(φ : SpinorL2_2 Ω)‖ ^ 2 ≤
        ‖diracOp2 Ω t (etaMinus Λ Θ) φ‖ ^ 2)
    {lam : ℂ} {Ψ : (diracOp4Lat Ω t Λ Θ θν φν).domain} (hΨ : (Ψ : SpinorL2_4 Ω) ≠ 0)
    (heig : diracOp4Lat Ω t Λ Θ θν φν Ψ = lam • (Ψ : SpinorL2_4 Ω)) :
    (2 * Real.pi / area) * min (bEta (etaPlus Λ Θ) ^ 2) (bEta (etaMinus Λ Θ) ^ 2) ≤
      lam.re ^ 2 + lam.im ^ 2 := by
  have hbound :=
    diracOp4Lat_norm_sq_ge Ω t Λ Θ θν φν harea (hplus hcosPlus) (hminus hcosMinus) Ψ
  rw [heig, norm_smul, mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
    at hbound
  have hpos : 0 < ‖(Ψ : SpinorL2_4 Ω)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hΨ)
  exact le_of_mul_le_mul_right hbound hpos

end Papers.arxiv_2211_07568
