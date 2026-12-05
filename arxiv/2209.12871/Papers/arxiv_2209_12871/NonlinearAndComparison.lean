module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Patel, Deep Ray, Michael R. A.
   Abdelmalik, Thomas J. R. Hughes, Assad A. Oberai, "Variationally Mimetic Operator Networks",
   arXiv:2209.12871, https://arxiv.org/abs/2209.12871. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12871.Architecture

/-!
# Nonlinear VarMiON, VarMiON-c, MIONet Comparison, and RBF Layers

Formalization of Sections 5, 6.1.3, 6.2, and Appendix A of Patel, Ray, Abdelmalik, Hughes, and
Oberai, *Variationally Mimetic Operator Networks* (`arXiv:2209.12871`): nonlinear discrete weak
formulations with weak Dirichlet boundary conditions, the nonlinear `VarMiON` and homogeneous
constrained `VarMiON-c` architectures, structural zero-input comparison between `MIONet` and
`VarMiON`, and the radial basis function (`RBF`) trunk layer.

## Main declarations

* `nonlinearDiscreteResidual`, `dirichletBoundaryMatrix`,
  `nonlinearDiscreteResidual_eq_iff_discreteSpace`, `nonlinearDiscreteSolFromMap`,
  `nonlinearDiscreteSolFromMap_zero`, and `nonlinearDiscreteSolFromMap_zero_bdry`.
* `hadamardProd`, `NonlinearVarMiON`, `NonlinearVarMiON.latentInput`,
  `NonlinearVarMiON.trunkSpace`, `NonlinearVarMiON.beta`, `NonlinearVarMiON.eval`,
  `NonlinearVarMiON.betaConstrained`, `NonlinearVarMiON.evalConstrained`,
  `NonlinearVarMiON.evalConstrained_zero`, `NonlinearVarMiON.evalConstrained_zero_forcing_only`,
  and `exists_nonlinearVarMiON_eval_zero_ne_zero`.
* `MIONet`, `MIONet.trunkSpace`, `MIONet.eval`, `MIONet.eval_zero_forcing_of_map_zero`,
  `MIONet.eval_zero_bdry_of_map_zero`, `exists_varmion_eval_zero_forcing_ne_zero`,
  `exists_varmion_eval_zero_bdry_ne_zero`, and `exists_varmion_avoids_zero_input_inconsistency`.
* `rbfLayer`, `rbfLayer_pos`, `rbfLayer_le_one`, `rbfLayer_at_center`,
  `continuous_rbfLayer_coord`, and `continuous_rbfLayer`.

## Source correspondence

* Section 5 (Eqs. (5.4)–(5.12)): `nonlinearDiscreteResidual`, `dirichletBoundaryMatrix`,
  `nonlinearDiscreteResidual_eq_iff_discreteSpace`, `nonlinearDiscreteSolFromMap`,
  `nonlinearDiscreteSolFromMap_zero`, `hadamardProd`, `NonlinearVarMiON`,
  `NonlinearVarMiON.latentInput`, `NonlinearVarMiON.beta`, `NonlinearVarMiON.eval`,
  `NonlinearVarMiON.betaConstrained`, `NonlinearVarMiON.evalConstrained`,
  `NonlinearVarMiON.evalConstrained_zero`, `exists_nonlinearVarMiON_eval_zero_ne_zero`.
* Section 6.1.3 (MIONet comparison): `MIONet`,
  `MIONet.eval`, `MIONet.eval_zero_forcing_of_map_zero`, `MIONet.eval_zero_bdry_of_map_zero`,
  `exists_varmion_eval_zero_forcing_ne_zero`, `exists_varmion_eval_zero_bdry_ne_zero`,
  `exists_varmion_avoids_zero_input_inconsistency`.
* Section 6.2 (regularized Eikonal equation):
  `nonlinearDiscreteSolFromMap_zero_bdry`, `NonlinearVarMiON.eval_forcing_only`,
  `NonlinearVarMiON.evalConstrained_forcing_only`,
  `NonlinearVarMiON.evalConstrained_zero_forcing_only`.
* Appendix A (`RBF(n, m)`): `rbfLayer`, `rbfLayer_pos`, `rbfLayer_le_one`,
  `rbfLayer_at_center`, `continuous_rbfLayer_coord`, `continuous_rbfLayer`.
-/

public section
noncomputable section
namespace Papers.arxiv_2209_12871

open MeasureTheory Matrix
open scoped BigOperators

local notation "Euc " n:max => EuclideanSpace ℝ (Fin n)

/-! ### Nonlinear discrete weak formulation and weak Dirichlet boundary matrix -/

section NonlinearDiscretizationDefs
variable {d q : ℕ} (Γg : Set (Euc d)) (μg : Measure (Euc d))
  (a : (Euc d → ℝ) → (Euc d → ℝ) → ℝ) (θ : Euc d → ℝ) (β : ℝ)
  (Φ normalGradΦ : Fin q → Euc d → ℝ) (U : Fin q → ℝ) (i j : Fin q)

/-- Nonlinear discrete residual vector `r_i(U) = a(Φ_i, ∑_j U_j Φ_j)`. -/
def nonlinearDiscreteResidual (U : Fin q → ℝ) : Fin q → ℝ :=
  fun i ↦ a (Φ i) (basisComb Φ U)
/-- Defining formula for `nonlinearDiscreteResidual`. -/
theorem nonlinearDiscreteResidual_def :
    nonlinearDiscreteResidual a Φ U = fun i ↦ a (Φ i) (basisComb Φ U) := by rfl
/-- Componentwise evaluation of `nonlinearDiscreteResidual`. -/
@[simp, grind =] theorem nonlinearDiscreteResidual_apply :
    nonlinearDiscreteResidual a Φ U i = a (Φ i) (basisComb Φ U) := by rfl

/-- Weak-Dirichlet boundary matrix `M̆_{ij} = (-θ (∇Φ_i · n) + β Φ_i, Φ_j)_{Γ_g}`. -/
def dirichletBoundaryMatrix : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j ↦
    bdryInner Γg μg (fun x ↦ -(θ x) * normalGradΦ i x + β * Φ i x) (Φ j)
/-- Defining formula for `dirichletBoundaryMatrix`. -/
theorem dirichletBoundaryMatrix_def :
    dirichletBoundaryMatrix Γg μg θ β Φ normalGradΦ =
      Matrix.of fun i j ↦
        bdryInner Γg μg (fun x ↦ -(θ x) * normalGradΦ i x + β * Φ i x) (Φ j) := by rfl
/-- Entrywise evaluation of `dirichletBoundaryMatrix`. -/
@[simp, grind =] theorem dirichletBoundaryMatrix_apply :
    dirichletBoundaryMatrix Γg μg θ β Φ normalGradΦ i j =
      bdryInner Γg μg (fun x ↦ -(θ x) * normalGradΦ i x + β * Φ i x) (Φ j) := by rfl
end NonlinearDiscretizationDefs

section NonlinearSolFromMap
variable {d q : ℕ} (Rinv : (Fin q → ℝ) → (Fin q → ℝ))
  (M Mt Mb : Matrix (Fin q) (Fin q) ℝ) (Φ : Fin q → Euc d → ℝ)
  (F N G : Fin q → ℝ) (x : Euc d)

/-- Nonlinear discrete solution `u^h = (R⁻¹(M F + M̃ N + M̆ G))ᵀ Φ` from a residual inverse. -/
def nonlinearDiscreteSolFromMap (F N G : Fin q → ℝ) : Euc d → ℝ :=
  basisComb Φ (Rinv (M *ᵥ F + Mt *ᵥ N + Mb *ᵥ G))
/-- Defining formula for `nonlinearDiscreteSolFromMap`. -/
theorem nonlinearDiscreteSolFromMap_def :
    nonlinearDiscreteSolFromMap Rinv M Mt Mb Φ F N G =
      basisComb Φ (Rinv (M *ᵥ F + Mt *ᵥ N + Mb *ᵥ G)) := by rfl
/-- Pointwise evaluation of `nonlinearDiscreteSolFromMap`. -/
@[simp, grind =] theorem nonlinearDiscreteSolFromMap_apply :
    nonlinearDiscreteSolFromMap Rinv M Mt Mb Φ F N G x =
      basisComb Φ (Rinv (M *ᵥ F + Mt *ᵥ N + Mb *ᵥ G)) x := by rfl
/-- Every output of `nonlinearDiscreteSolFromMap` lies in `discreteSpace Φ`. -/
theorem nonlinearDiscreteSolFromMap_mem_discreteSpace :
    nonlinearDiscreteSolFromMap Rinv M Mt Mb Φ F N G ∈ discreteSpace Φ :=
  basisComb_mem_discreteSpace Φ _
/-- Zero-input homogeneity: when `Rinv 0 = 0`, `nonlinearDiscreteSolFromMap` vanishes at
`(0, 0, 0)`. -/
theorem nonlinearDiscreteSolFromMap_zero (hR : Rinv 0 = 0) :
    nonlinearDiscreteSolFromMap Rinv M Mt Mb Φ 0 0 0 = 0 := by
  simp [nonlinearDiscreteSolFromMap_def, hR]
/-- Single-input specialization of `nonlinearDiscreteSolFromMap` with homogeneous boundary data
`N = 0` and `G = 0`, yielding `u^h = (R⁻¹(M F))ᵀ Φ`. -/
theorem nonlinearDiscreteSolFromMap_zero_bdry :
    nonlinearDiscreteSolFromMap Rinv M Mt Mb Φ F 0 0 = basisComb Φ (Rinv (M *ᵥ F)) := by
  simp [nonlinearDiscreteSolFromMap_def]
end NonlinearSolFromMap

section NonlinearDiscretizationTheorems
variable {d q : ℕ} {Ω Γη Γg : Set (Euc d)} {μη μg : Measure (Euc d)}
  {a : (Euc d → ℝ) → (Euc d → ℝ) → ℝ} {θ : Euc d → ℝ} {β : ℝ}
  {Φ : Fin q → Euc d → ℝ} {normalGrad : (Euc d → ℝ) → (Euc d → ℝ)}

private theorem l2Inner_eq_bdryInner (v w : Euc d → ℝ) :
    l2Inner Ω v w = bdryInner Ω volume v w := by
  rw [l2Inner_def, bdryInner_def]

private theorem basisComb_eq_sum_smul' (Ψ : Fin q → Euc d → ℝ) (W : Fin q → ℝ) :
    basisComb Ψ W = ∑ i, W i • Ψ i := by
  ext x; simp [basisComb_apply]

private theorem map_basisComb_on_span_mod {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (B : (Euc d → ℝ) → M)
    (hadd : ∀ w₁ ∈ discreteSpace Φ, ∀ w₂ ∈ discreteSpace Φ, B (w₁ + w₂) = B w₁ + B w₂)
    (hsmul : ∀ (c : ℝ), ∀ w ∈ discreteSpace Φ, B (c • w) = c • B w) (W : Fin q → ℝ) :
    B (basisComb Φ W) = ∑ i, W i • B (Φ i) := by
  classical rw [basisComb_eq_sum_smul']
  suffices ∀ s : Finset (Fin q), (∑ i ∈ s, W i • Φ i) ∈ discreteSpace Φ ∧
      B (∑ i ∈ s, W i • Φ i) = ∑ i ∈ s, W i • B (Φ i) from (this Finset.univ).2
  intro s; induction s using Finset.induction with
  | empty => exact ⟨zero_mem _, by simpa using hsmul 0 0 (zero_mem _)⟩
  | insert i s hi ih =>
    have hi_mem : W i • Φ i ∈ discreteSpace Φ :=
      Submodule.smul_mem _ (W i) (basis_mem_discreteSpace Φ i)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨add_mem hi_mem ih.1, by
      rw [hadd _ hi_mem _ ih.1, hsmul (W i) (Φ i) (basis_mem_discreteSpace Φ i), ih.2]⟩

private theorem bdryInner_basisComb_left' {S : Set (Euc d)} {μ : Measure (Euc d)}
    {Ψ : Fin q → Euc d → ℝ} {g : Euc d → ℝ}
    (hΨ : ∀ i, MemLp (Ψ i) 2 (μ.restrict S)) (hg : MemLp g 2 (μ.restrict S)) (W : Fin q → ℝ) :
    bdryInner S μ (basisComb Ψ W) g = ∑ i, W i * bdryInner S μ (Ψ i) g := by
  refine map_basisComb_on_span_mod (Φ := Ψ) (fun v ↦ bdryInner S μ v g)
    (fun v₁ hv₁ v₂ hv₂ ↦ ?_) (fun c v _ ↦ bdryInner_smul_left S μ c v g) W
  obtain ⟨V₁, rfl⟩ := (mem_discreteSpace_iff_exists_basisComb Ψ v₁).mp hv₁
  obtain ⟨V₂, rfl⟩ := (mem_discreteSpace_iff_exists_basisComb Ψ v₂).mp hv₂
  exact bdryInner_add_left ((memLp_basisComb hΨ V₁).integrable_mul hg)
    ((memLp_basisComb hΨ V₂).integrable_mul hg)

private theorem bdryInner_basisComb_right' {S : Set (Euc d)} {μ : Measure (Euc d)}
    {Ψ : Fin q → Euc d → ℝ} {w : Euc d → ℝ}
    (hΨ : ∀ j, MemLp (Ψ j) 2 (μ.restrict S)) (hw : MemLp w 2 (μ.restrict S)) (V : Fin q → ℝ) :
    bdryInner S μ w (basisComb Ψ V) = ∑ j, bdryInner S μ w (Ψ j) * V j := by
  rw [bdryInner_comm, bdryInner_basisComb_left' hΨ hw V]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [bdryInner_comm, mul_comm]

/-- Equivalence between the nonlinear discrete residual system `r(U) = M F + M̃ N + M̆ G` and the
discrete weak formulation over all test functions `w ∈ discreteSpace Φ`, assuming `a` and
`normalGrad` are linear in the test-function argument on `discreteSpace Φ`. -/
theorem nonlinearDiscreteResidual_eq_iff_discreteSpace
    (ha_add : ∀ w₁ ∈ discreteSpace Φ, ∀ w₂ ∈ discreteSpace Φ, ∀ u ∈ discreteSpace Φ,
      a (w₁ + w₂) u = a w₁ u + a w₂ u)
    (ha_smul : ∀ (c : ℝ), ∀ w ∈ discreteSpace Φ, ∀ u ∈ discreteSpace Φ,
      a (c • w) u = c * a w u)
    (hng_add : ∀ w₁ ∈ discreteSpace Φ, ∀ w₂ ∈ discreteSpace Φ,
      normalGrad (w₁ + w₂) = normalGrad w₁ + normalGrad w₂)
    (hng_smul : ∀ (c : ℝ), ∀ w ∈ discreteSpace Φ,
      normalGrad (c • w) = c • normalGrad w)
    (hΦ_dom : ∀ i, MemLp (Φ i) 2 (volume.restrict Ω))
    (hΦ_neum : ∀ i, MemLp (Φ i) 2 (μη.restrict Γη))
    (hΦ_dir : ∀ i, MemLp (Φ i) 2 (μg.restrict Γg))
    (hθng_dir : ∀ i, MemLp (fun x ↦ θ x * normalGrad (Φ i) x) 2 (μg.restrict Γg))
    (U F N G : Fin q → ℝ) :
    nonlinearDiscreteResidual a Φ U =
      massMatrix Ω Φ *ᵥ F + bdryMassMatrix Γη μη Φ *ᵥ N +
        dirichletBoundaryMatrix Γg μg θ β Φ (fun i ↦ normalGrad (Φ i)) *ᵥ G ↔
      ∀ w ∈ discreteSpace Φ, a w (basisComb Φ U) =
        l2Inner Ω w (basisComb Φ F) + bdryInner Γη μη w (basisComb Φ N) +
          bdryInner Γg μg (fun x ↦ -(θ x) * normalGrad w x + β * w x) (basisComb Φ G) := by
  let ψ : Fin q → Euc d → ℝ := fun i x ↦ -(θ x) * normalGrad (Φ i) x + β * Φ i x
  have hψ_lp (i : Fin q) : MemLp (ψ i) 2 (μg.restrict Γg) := by
    have hneg : MemLp (fun x ↦ -(θ x) * normalGrad (Φ i) x) 2 (μg.restrict Γg) := by
      convert (hθng_dir i).neg using 1; ext x; simp [neg_mul]
    exact hneg.add ((hΦ_dir i).const_mul β)
  have hrow_M (i : Fin q) : (massMatrix Ω Φ *ᵥ F) i = l2Inner Ω (Φ i) (basisComb Φ F) := by
    simp only [mulVec, dotProduct, massMatrix_apply, l2Inner_eq_bdryInner]
    exact (bdryInner_basisComb_right' hΦ_dom (hΦ_dom i) F).symm
  have hrow_Mt (i : Fin q) : (bdryMassMatrix Γη μη Φ *ᵥ N) i =
      bdryInner Γη μη (Φ i) (basisComb Φ N) := by
    simp only [mulVec, dotProduct, bdryMassMatrix_apply]
    exact (bdryInner_basisComb_right' hΦ_neum (hΦ_neum i) N).symm
  have hrow_Mb (i : Fin q) :
      (dirichletBoundaryMatrix Γg μg θ β Φ (fun i ↦ normalGrad (Φ i)) *ᵥ G) i =
        bdryInner Γg μg (ψ i) (basisComb Φ G) := by
    simp only [mulVec, dotProduct, dirichletBoundaryMatrix_apply]
    exact (bdryInner_basisComb_right' hΦ_dir (hψ_lp i) G).symm
  constructor
  · intro hmat w hw
    obtain ⟨W, rfl⟩ := (mem_discreteSpace_iff_exists_basisComb Φ w).mp hw
    have hU := basisComb_mem_discreteSpace Φ U
    have hng_comb : normalGrad (basisComb Φ W) = basisComb (fun i ↦ normalGrad (Φ i)) W := by
      rw [map_basisComb_on_span_mod normalGrad hng_add hng_smul W, basisComb_eq_sum_smul']
    have hψ_comb : (fun x ↦ -(θ x) * normalGrad (basisComb Φ W) x + β * basisComb Φ W x) =
        basisComb ψ W := by
      ext x; rw [hng_comb]
      simp only [ψ, basisComb_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hl2_left : l2Inner Ω (basisComb Φ W) (basisComb Φ F) =
        ∑ i, W i * l2Inner Ω (Φ i) (basisComb Φ F) := by
      simp_rw [l2Inner_eq_bdryInner]
      exact bdryInner_basisComb_left' hΦ_dom (memLp_basisComb hΦ_dom F) W
    rw [map_basisComb_on_span_mod (fun v ↦ a v (basisComb Φ U))
          (fun w₁ hw₁ w₂ hw₂ ↦ ha_add w₁ hw₁ w₂ hw₂ _ hU)
          (fun c v hv ↦ ha_smul c v hv _ hU) W,
      hl2_left, bdryInner_basisComb_left' hΦ_neum (memLp_basisComb hΦ_neum N) W,
      hψ_comb, bdryInner_basisComb_left' hψ_lp (memLp_basisComb hΦ_dir G) W,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := congr_fun hmat i
    simp only [nonlinearDiscreteResidual_apply, Pi.add_apply, hrow_M, hrow_Mt, hrow_Mb] at hi
    rw [smul_eq_mul, hi]; ring
  · intro hw; ext i
    simp only [nonlinearDiscreteResidual_apply, Pi.add_apply, hrow_M, hrow_Mt, hrow_Mb]
    exact hw (Φ i) (basis_mem_discreteSpace Φ i)
end NonlinearDiscretizationTheorems

/-! ### Componentwise Hadamard product -/

section HadamardProduct
variable {p : ℕ} (u v w : Euc p) (i : Fin p)

/-- Componentwise (Hadamard) product `(u ⊙ v)_i = u_i * v_i` on `EuclideanSpace ℝ (Fin p)`. -/
def hadamardProd (u v : Euc p) : Euc p := WithLp.toLp 2 (fun i ↦ u i * v i)
/-- Defining formula for `hadamardProd`. -/
theorem hadamardProd_def : hadamardProd u v = WithLp.toLp 2 (fun i ↦ u i * v i) := by rfl
/-- Underlying tuple formula for `hadamardProd`. -/
theorem hadamardProd_ofLp : (hadamardProd u v).ofLp = fun i ↦ u i * v i := by rfl
/-- Coordinatewise evaluation of `hadamardProd`. -/
@[simp, grind =] theorem hadamardProd_apply : hadamardProd u v i = u i * v i := by rfl
/-- Left annihilation of `hadamardProd` by `0`. -/
@[simp, grind =] theorem hadamardProd_zero_left : hadamardProd 0 v = 0 := by
  ext j; simp [hadamardProd_apply]
/-- Right annihilation of `hadamardProd` by `0`. -/
@[simp, grind =] theorem hadamardProd_zero_right : hadamardProd u 0 = 0 := by
  ext j; simp [hadamardProd_apply]
/-- Commutativity of `hadamardProd`. -/
theorem hadamardProd_comm : hadamardProd u v = hadamardProd v u := by
  ext j; simp [hadamardProd_apply, mul_comm]
/-- Associativity of `hadamardProd`. -/
theorem hadamardProd_assoc :
    hadamardProd (hadamardProd u v) w = hadamardProd u (hadamardProd v w) := by
  ext j; simp [hadamardProd_apply, mul_assoc]
end HadamardProduct

/-! ### Nonlinear VarMiON and constrained VarMiON-c architectures -/

/-- Variationally Mimetic Operator Network (`VarMiON`) architecture for nonlinear PDEs. -/
@[ext]
structure NonlinearVarMiON (d k k' k'' p : ℕ) where
  /-- Nonlinear latent-space branch network `𝒩 : ℝ^p → ℝ^p`. -/
  branchN : Euc p → Euc p
  /-- Learnable linear forcing-branch matrix `A ∈ ℝ^{p × k}`. -/
  branchA : Matrix (Fin p) (Fin k) ℝ
  /-- Learnable linear Neumann-boundary-branch matrix `Ã ∈ ℝ^{p × k'}`. -/
  branchAtilde : Matrix (Fin p) (Fin k') ℝ
  /-- Learnable linear Dirichlet-boundary-branch matrix `Ă ∈ ℝ^{p × k''}`. -/
  branchAbreve : Matrix (Fin p) (Fin k'') ℝ
  /-- Nonlinear trunk basis functions `τ_1, ..., τ_p : ℝ^d → ℝ`. -/
  trunk : Fin p → Euc d → ℝ

namespace NonlinearVarMiON
section Defs
variable {d k k' k'' p : ℕ} (N : NonlinearVarMiON d k k' k'' p)
  (Fhat : Euc k) (Nhat : Euc k') (Ghat : Euc k'') (x : Euc d) (i : Fin p)

/-- Combined linear latent input `Ẑ(F̂, N̂, Ĝ) = A F̂ + Ã N̂ + Ă Ĝ` in `ℝ^p`. -/
def latentInput (Fhat : Euc k) (Nhat : Euc k') (Ghat : Euc k'') : Euc p :=
  WithLp.toLp 2 (N.branchA *ᵥ Fhat.ofLp + N.branchAtilde *ᵥ Nhat.ofLp +
    N.branchAbreve *ᵥ Ghat.ofLp)
/-- Defining formula for `NonlinearVarMiON.latentInput`. -/
theorem latentInput_def : N.latentInput Fhat Nhat Ghat =
    WithLp.toLp 2 (N.branchA *ᵥ Fhat.ofLp + N.branchAtilde *ᵥ Nhat.ofLp +
      N.branchAbreve *ᵥ Ghat.ofLp) := by rfl
/-- Underlying tuple formula for `NonlinearVarMiON.latentInput`. -/
theorem latentInput_ofLp : (N.latentInput Fhat Nhat Ghat).ofLp =
    N.branchA *ᵥ Fhat.ofLp + N.branchAtilde *ᵥ Nhat.ofLp + N.branchAbreve *ᵥ Ghat.ofLp := by rfl
/-- Coordinatewise evaluation of `NonlinearVarMiON.latentInput`. -/
@[simp, grind =] theorem latentInput_apply : N.latentInput Fhat Nhat Ghat i =
    (N.branchA *ᵥ Fhat.ofLp + N.branchAtilde *ᵥ Nhat.ofLp + N.branchAbreve *ᵥ Ghat.ofLp) i := by
  rfl
/-- Vanishing of `NonlinearVarMiON.latentInput` at zero inputs. -/
@[simp, grind =] theorem latentInput_zero : N.latentInput 0 0 0 = 0 := by
  ext j; simp [latentInput_apply]

/-- Function space `𝒱^τ = span_ℝ {τ_1, ..., τ_p}` spanned by the trunk functions. -/
def trunkSpace : Submodule ℝ (Euc d → ℝ) := discreteSpace N.trunk
/-- Defining formula for `NonlinearVarMiON.trunkSpace`. -/
theorem trunkSpace_def : N.trunkSpace = Submodule.span ℝ (Set.range N.trunk) :=
  discreteSpace_def N.trunk

/-- Unconstrained nonlinear branch latent vector `β(F̂, N̂, Ĝ) = 𝒩(A F̂ + Ã N̂ + Ă Ĝ)`. -/
def beta (Fhat : Euc k) (Nhat : Euc k') (Ghat : Euc k'') : Euc p :=
  N.branchN (N.latentInput Fhat Nhat Ghat)
/-- Defining formula for `NonlinearVarMiON.beta`. -/
theorem beta_def : N.beta Fhat Nhat Ghat = N.branchN (N.latentInput Fhat Nhat Ghat) := by rfl
/-- Coordinatewise evaluation of `NonlinearVarMiON.beta`. -/
@[simp, grind =] theorem beta_apply :
    N.beta Fhat Nhat Ghat i = N.branchN (N.latentInput Fhat Nhat Ghat) i := by rfl
/-- Evaluation of `NonlinearVarMiON.beta` at zero inputs yields `N.branchN 0`. -/
@[simp, grind =] theorem beta_zero : N.beta 0 0 0 = N.branchN 0 := by
  rw [beta_def, latentInput_zero]

/-- Unconstrained nonlinear VarMiON output `𝒮̂^{NL}(F̂, N̂, Ĝ)(x) = β(F̂, N̂, Ĝ)ᵀ τ(x)`. -/
def eval (Fhat : Euc k) (Nhat : Euc k') (Ghat : Euc k'') (x : Euc d) : ℝ :=
  basisComb N.trunk (N.beta Fhat Nhat Ghat).ofLp x
/-- Defining formula for `NonlinearVarMiON.eval`. -/
theorem eval_def :
    N.eval Fhat Nhat Ghat = basisComb N.trunk (N.beta Fhat Nhat Ghat).ofLp := by rfl
/-- Pointwise evaluation of `NonlinearVarMiON.eval`. -/
@[simp, grind =] theorem eval_apply :
    N.eval Fhat Nhat Ghat x = basisComb N.trunk (N.beta Fhat Nhat Ghat).ofLp x := by rfl
/-- Every output function of `NonlinearVarMiON.eval` lies in `N.trunkSpace`. -/
theorem eval_mem_trunkSpace : N.eval Fhat Nhat Ghat ∈ N.trunkSpace :=
  basisComb_mem_discreteSpace N.trunk _
/-- Single-input specialization of `NonlinearVarMiON.eval` with zero boundary inputs. -/
theorem eval_forcing_only : N.eval Fhat 0 0 =
    basisComb N.trunk (N.branchN (WithLp.toLp 2 (N.branchA *ᵥ Fhat.ofLp))).ofLp := by
  have hlat : N.latentInput Fhat 0 0 = WithLp.toLp 2 (N.branchA *ᵥ Fhat.ofLp) := by
    ext j; simp [latentInput_apply]
  rw [eval_def, beta_def, hlat]

/-- Constrained VarMiON-c branch latent vector `β_c(F̂, N̂, Ĝ) = Ẑ ⊙ 𝒩(Ẑ)`. -/
def betaConstrained (Fhat : Euc k) (Nhat : Euc k') (Ghat : Euc k'') : Euc p :=
  hadamardProd (N.latentInput Fhat Nhat Ghat) (N.branchN (N.latentInput Fhat Nhat Ghat))
/-- Defining formula for `NonlinearVarMiON.betaConstrained`. -/
theorem betaConstrained_def : N.betaConstrained Fhat Nhat Ghat =
    hadamardProd (N.latentInput Fhat Nhat Ghat)
      (N.branchN (N.latentInput Fhat Nhat Ghat)) := by rfl
/-- Coordinatewise evaluation of `NonlinearVarMiON.betaConstrained`. -/
@[simp, grind =] theorem betaConstrained_apply : N.betaConstrained Fhat Nhat Ghat i =
    N.latentInput Fhat Nhat Ghat i * N.branchN (N.latentInput Fhat Nhat Ghat) i := by rfl
/-- Vanishing of `NonlinearVarMiON.betaConstrained` at zero inputs regardless of `N.branchN 0`. -/
@[simp, grind =] theorem betaConstrained_zero : N.betaConstrained 0 0 0 = 0 := by
  rw [betaConstrained_def, latentInput_zero, hadamardProd_zero_left]

/-- Constrained VarMiON-c operator evaluation `𝒮̂^{NL}_c(F̂, N̂, Ĝ)(x) = β_c(F̂, N̂, Ĝ)ᵀ τ(x)`. -/
def evalConstrained (Fhat : Euc k) (Nhat : Euc k') (Ghat : Euc k'') (x : Euc d) : ℝ :=
  basisComb N.trunk (N.betaConstrained Fhat Nhat Ghat).ofLp x
/-- Defining formula for `NonlinearVarMiON.evalConstrained`. -/
theorem evalConstrained_def : N.evalConstrained Fhat Nhat Ghat =
    basisComb N.trunk (N.betaConstrained Fhat Nhat Ghat).ofLp := by rfl
/-- Pointwise evaluation of `NonlinearVarMiON.evalConstrained`. -/
@[simp, grind =] theorem evalConstrained_apply : N.evalConstrained Fhat Nhat Ghat x =
    basisComb N.trunk (N.betaConstrained Fhat Nhat Ghat).ofLp x := by rfl
/-- Every output function of `NonlinearVarMiON.evalConstrained` lies in `N.trunkSpace`. -/
theorem evalConstrained_mem_trunkSpace : N.evalConstrained Fhat Nhat Ghat ∈ N.trunkSpace :=
  basisComb_mem_discreteSpace N.trunk _
/-- Homogeneity of VarMiON-c: zero inputs always produce the zero output function regardless of
whether `N.branchN 0 = 0`. -/
@[simp, grind =] theorem evalConstrained_zero : N.evalConstrained 0 0 0 = 0 := by
  rw [evalConstrained_def, betaConstrained_zero, WithLp.ofLp_zero, basisComb_zero]
/-- Single-input specialization of `evalConstrained` with zero boundary inputs. -/
theorem evalConstrained_forcing_only : N.evalConstrained Fhat 0 0 =
    basisComb N.trunk (hadamardProd (WithLp.toLp 2 (N.branchA *ᵥ Fhat.ofLp))
      (N.branchN (WithLp.toLp 2 (N.branchA *ᵥ Fhat.ofLp)))).ofLp := by
  have hlat : N.latentInput Fhat 0 0 = WithLp.toLp 2 (N.branchA *ᵥ Fhat.ofLp) := by
    ext j; simp [latentInput_apply]
  rw [evalConstrained_def, betaConstrained_def, hlat]
end Defs

/-- Single-input specialization of VarMiON-c homogeneity at zero forcing (`k' = k'' = 0`). -/
theorem evalConstrained_zero_forcing_only {d k p : ℕ} (N : NonlinearVarMiON d k 0 0 p) :
    N.evalConstrained 0 0 0 = 0 :=
  N.evalConstrained_zero
end NonlinearVarMiON

/-- For any positive latent dimension `p`, an unconstrained `NonlinearVarMiON` can output a
nonzero function on zero inputs when `branchN 0 ≠ 0`, whereas its constrained `VarMiON-c`
evaluation vanishes identically on zero inputs. -/
theorem exists_nonlinearVarMiON_eval_zero_ne_zero (d k k' k'' p : ℕ) [NeZero p] :
    ∃ N : NonlinearVarMiON d k k' k'' p,
      N.eval 0 0 0 ≠ 0 ∧ N.evalConstrained 0 0 0 = 0 := by
  refine ⟨⟨fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), 0, 0, 0, fun _ _ ↦ (1 : ℝ)⟩, ?_, ?_⟩
  · intro hzero
    have h0 := congr_fun hzero 0
    simp only [NonlinearVarMiON.eval_apply, NonlinearVarMiON.beta_zero, basisComb_apply,
      WithLp.ofLp_toLp, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Pi.zero_apply] at h0
    exact Nat.cast_ne_zero.mpr (NeZero.ne p) h0
  · exact NonlinearVarMiON.evalConstrained_zero _

/-! ### MIONet architecture and zero-input comparison with VarMiON -/

/-- Three-input Multiple-Input Operator Network (`MIONet`) combining branch outputs by
componentwise Hadamard product. -/
@[ext]
structure MIONet (d k k' p : ℕ) where
  /-- Forcing-input branch network `β¹ : ℝ^k → ℝ^p`. -/
  branchF : Euc k → Euc p
  /-- Material-parameter branch network `β² : ℝ^k → ℝ^p`. -/
  branchTheta : Euc k → Euc p
  /-- Boundary-data branch network `β³ : ℝ^{k'} → ℝ^p`. -/
  branchEta : Euc k' → Euc p
  /-- Trunk basis functions `τ_1, ..., τ_p : ℝ^d → ℝ`. -/
  trunk : Fin p → Euc d → ℝ

namespace MIONet
section Defs
variable {d k k' p : ℕ} (M : MIONet d k k' p)
  (Fhat Thhat : Euc k) (Nhat : Euc k') (x : Euc d)

/-- Function space `𝒱^τ = span_ℝ {τ_1, ..., τ_p}` spanned by the `MIONet` trunk functions. -/
def trunkSpace : Submodule ℝ (Euc d → ℝ) := discreteSpace M.trunk
/-- Defining formula for `MIONet.trunkSpace`. -/
theorem trunkSpace_def : M.trunkSpace = Submodule.span ℝ (Set.range M.trunk) :=
  discreteSpace_def M.trunk

/-- Three-input `MIONet` evaluation `(β¹(F̂) ⊙ β²(Θ̂) ⊙ β³(N̂))ᵀ τ(x)`. -/
def eval (Fhat Thhat : Euc k) (Nhat : Euc k') (x : Euc d) : ℝ :=
  basisComb M.trunk
    (hadamardProd (hadamardProd (M.branchF Fhat) (M.branchTheta Thhat)) (M.branchEta Nhat)).ofLp x
/-- Defining formula for `MIONet.eval`. -/
theorem eval_def : M.eval Fhat Thhat Nhat =
    basisComb M.trunk (hadamardProd (hadamardProd (M.branchF Fhat) (M.branchTheta Thhat))
      (M.branchEta Nhat)).ofLp := by rfl
/-- Pointwise evaluation of `MIONet.eval`. -/
@[simp, grind =] theorem eval_apply : M.eval Fhat Thhat Nhat x =
    basisComb M.trunk (hadamardProd (hadamardProd (M.branchF Fhat) (M.branchTheta Thhat))
      (M.branchEta Nhat)).ofLp x := by rfl
/-- Every output function of `MIONet.eval` lies in `M.trunkSpace`. -/
theorem eval_mem_trunkSpace : M.eval Fhat Thhat Nhat ∈ M.trunkSpace :=
  basisComb_mem_discreteSpace M.trunk _
/-- Zero-forcing inconsistency of `MIONet`: whenever the forcing branch maps `0` to `0`, zero
forcing forces the predicted solution to vanish identically even for nonzero boundary data. -/
theorem eval_zero_forcing_of_map_zero (hF : M.branchF 0 = 0) : M.eval 0 Thhat Nhat = 0 := by
  ext y; simp [eval_apply, hF]
/-- Zero-boundary inconsistency of `MIONet`: whenever the boundary branch maps `0` to `0`, zero
boundary data forces the predicted solution to vanish identically even for nonzero forcing. -/
theorem eval_zero_bdry_of_map_zero (hN : M.branchEta 0 = 0) : M.eval Fhat Thhat 0 = 0 := by
  ext y; simp [eval_apply, hN]
/-- Corollary of `eval_zero_forcing_of_map_zero` when the forcing branch is linear. -/
theorem eval_zero_forcing_of_linear {L : Euc k →ₗ[ℝ] Euc p} (hF : M.branchF = L) :
    M.eval 0 Thhat Nhat = 0 :=
  M.eval_zero_forcing_of_map_zero Thhat Nhat (by rw [hF, map_zero])
/-- Corollary of `eval_zero_bdry_of_map_zero` when the boundary branch is linear. -/
theorem eval_zero_bdry_of_linear {L : Euc k' →ₗ[ℝ] Euc p} (hN : M.branchEta = L) :
    M.eval Fhat Thhat 0 = 0 :=
  M.eval_zero_bdry_of_map_zero Fhat Thhat (by rw [hN, map_zero])
end Defs
end MIONet

private def onesVarMiON (d k k' p : ℕ) : VarMiON d k k' p where
  branchD := fun _ ↦ 1
  branchA := Matrix.of fun _ _ ↦ (1 : ℝ)
  branchAtilde := Matrix.of fun _ _ ↦ (1 : ℝ)
  trunk := fun _ _ ↦ (1 : ℝ)

private def onesEuc (n : ℕ) : Euc n := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

private theorem onesEuc_ne_zero {n : ℕ} [NeZero n] : onesEuc n ≠ 0 := by
  intro hzero
  have h0 : onesEuc n ⟨0, NeZero.pos n⟩ = 0 := by rw [hzero]; rfl
  simp [onesEuc] at h0

private theorem onesVarMiON_eval_zero_forcing_ne_zero {d k k' p : ℕ} [NeZero k'] [NeZero p] :
    (onesVarMiON d k k' p).eval 0 0 (onesEuc k') ≠ 0 := by
  intro hzero
  have h0 := congr_fun hzero 0
  simp only [VarMiON.eval_apply, VarMiON.beta_zero_left, zero_add, basisComb_apply,
    WithLp.ofLp_toLp, VarMiON.betaTilde_def, onesVarMiON, onesEuc, Matrix.one_mul, mulVec,
    dotProduct, Matrix.of_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Pi.zero_apply] at h0
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne p))
    (Nat.cast_ne_zero.mpr (NeZero.ne k')) h0

private theorem onesVarMiON_eval_zero_bdry_ne_zero {d k k' p : ℕ} [NeZero k] [NeZero p] :
    (onesVarMiON d k k' p).eval (onesEuc k) 0 0 ≠ 0 := by
  intro hzero
  have h0 := congr_fun hzero 0
  simp only [VarMiON.eval_apply, VarMiON.betaTilde_zero_left, add_zero, basisComb_apply,
    WithLp.ofLp_toLp, VarMiON.beta_def, onesVarMiON, onesEuc, Matrix.one_mul, mulVec,
    dotProduct, Matrix.of_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Pi.zero_apply] at h0
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne p))
    (Nat.cast_ne_zero.mpr (NeZero.ne k)) h0

/-- Non-degeneracy contrast with `MIONet`: for positive `k'` and `p`, there exists a `VarMiON`
whose evaluation at zero forcing and nonzero boundary data is nonzero. -/
theorem exists_varmion_eval_zero_forcing_ne_zero (d k k' p : ℕ) [NeZero k'] [NeZero p] :
    ∃ (M : VarMiON d k k' p) (Thhat : Euc k) (Nhat : Euc k'),
      Nhat ≠ 0 ∧ M.eval 0 Thhat Nhat ≠ 0 :=
  ⟨onesVarMiON d k k' p, 0, onesEuc k', onesEuc_ne_zero, onesVarMiON_eval_zero_forcing_ne_zero⟩

/-- Non-degeneracy contrast with `MIONet`: for positive `k` and `p`, there exists a `VarMiON`
whose evaluation at nonzero forcing and zero boundary data is nonzero. -/
theorem exists_varmion_eval_zero_bdry_ne_zero (d k k' p : ℕ) [NeZero k] [NeZero p] :
    ∃ (M : VarMiON d k k' p) (Fhat Thhat : Euc k),
      Fhat ≠ 0 ∧ M.eval Fhat Thhat 0 ≠ 0 :=
  ⟨onesVarMiON d k k' p, onesEuc k, 0, onesEuc_ne_zero, onesVarMiON_eval_zero_bdry_ne_zero⟩

/-- Combined contrast theorem: a single `VarMiON` avoids both zero-input inconsistencies of
`MIONet` while still vanishing when both forcing and boundary inputs are zero. -/
theorem exists_varmion_avoids_zero_input_inconsistency (d k k' p : ℕ)
    [NeZero k] [NeZero k'] [NeZero p] :
    ∃ (M : VarMiON d k k' p) (Fhat Thhat : Euc k) (Nhat : Euc k'),
      Fhat ≠ 0 ∧ Nhat ≠ 0 ∧
        M.eval 0 Thhat Nhat ≠ 0 ∧ M.eval Fhat Thhat 0 ≠ 0 ∧ M.eval 0 Thhat 0 = 0 :=
  ⟨onesVarMiON d k k' p, onesEuc k, 0, onesEuc k', onesEuc_ne_zero, onesEuc_ne_zero,
    onesVarMiON_eval_zero_forcing_ne_zero, onesVarMiON_eval_zero_bdry_ne_zero,
    (onesVarMiON d k k' p).eval_zero_zero 0⟩

/-! ### Radial basis function (RBF) trunk layer -/

section RBFLayer
variable {n m : ℕ} (centers : Fin m → Euc n) (widths : Fin m → ℝ) (x : Euc n) (i : Fin m)

/-- Radial basis function layer `RBF(n, m)` mapping `x ∈ ℝ^n` to
`i ↦ exp (-(‖x - centers i‖ ^ 2 / (widths i) ^ 2))` in `EuclideanSpace ℝ (Fin m)`. -/
def rbfLayer (x : Euc n) : Euc m :=
  WithLp.toLp 2 (fun i ↦ Real.exp (-(‖x - centers i‖ ^ 2 / (widths i) ^ 2)))
/-- Defining formula for `rbfLayer`. -/
theorem rbfLayer_def : rbfLayer centers widths x =
    WithLp.toLp 2 (fun i ↦ Real.exp (-(‖x - centers i‖ ^ 2 / (widths i) ^ 2))) := by rfl
/-- Underlying tuple formula for `rbfLayer`. -/
theorem rbfLayer_ofLp : (rbfLayer centers widths x).ofLp =
    fun i ↦ Real.exp (-(‖x - centers i‖ ^ 2 / (widths i) ^ 2)) := by rfl
/-- Coordinatewise evaluation of `rbfLayer`. -/
@[simp, grind =] theorem rbfLayer_apply :
    rbfLayer centers widths x i = Real.exp (-(‖x - centers i‖ ^ 2 / (widths i) ^ 2)) := by rfl
/-- Strict positivity of every output coordinate of `rbfLayer`. -/
theorem rbfLayer_pos : 0 < rbfLayer centers widths x i := by
  rw [rbfLayer_apply]
  exact Real.exp_pos _
/-- Upper bound `rbfLayer centers widths x i ≤ 1` for every output coordinate. -/
theorem rbfLayer_le_one : rbfLayer centers widths x i ≤ 1 := by
  rw [rbfLayer_apply, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (sq_nonneg _))
/-- Evaluation of the `i`-th coordinate of `rbfLayer` at its own center `centers i` equals `1`. -/
theorem rbfLayer_at_center : rbfLayer centers widths (centers i) i = 1 := by
  simp [rbfLayer_apply]
/-- Continuity of each output coordinate `x ↦ rbfLayer centers widths x i`. -/
theorem continuous_rbfLayer_coord : Continuous (fun x ↦ rbfLayer centers widths x i) := by
  simp_rw [rbfLayer_apply]
  exact Real.continuous_exp.comp
    ((((continuous_id.sub continuous_const).norm.pow 2).div_const ((widths i) ^ 2)).neg)
/-- Continuity of the full vector-valued radial basis function layer `rbfLayer centers widths`. -/
theorem continuous_rbfLayer : Continuous (rbfLayer centers widths) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ continuous_rbfLayer_coord centers widths j)
end RBFLayer

end Papers.arxiv_2209_12871
end
