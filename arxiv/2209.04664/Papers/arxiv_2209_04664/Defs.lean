module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kramkov, Mihai Sîrbu, "Backward
   martingale transport and Fitzpatrick functions in pseudo-Euclidean spaces", arXiv:2209.04664,
   https://arxiv.org/abs/2209.04664, DOI: https://doi.org/10.1214/23-aap1998. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.ClusterSubdiff
public import PaperLib.Probability.ConvexOrder.Coupling
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Definitions for Backward Martingale Transport in Pseudo-Euclidean Spaces

Core definitions and basic APIs for Kramkov and Sîrbu,
*Backward martingale transport and Fitzpatrick functions in pseudo-Euclidean spaces*
(`arXiv:2209.04664`, Sections 1–2 and Appendix A):

1. **Pseudo-Euclidean spaces (`pseudoInner`, `pseudoSq`, `IsPseudoEuclideanMatrix`)**:
   the symmetric bilinear pairing $S(x, y) = \langle x, S y \rangle$ on
   `EuclideanSpace ℝ (Fin d)`, the scalar square $S(x, x)$, and the class $\mathcal{S}^d_m$
   of invertible symmetric $d \times d$ matrices with positive index of inertia $m$.
2. **Maximal $S$-monotone sets (`IsSMonotone`, `IsMaximalSMonotone`, `maximalSMonotoneSet`)**:
   sets $G \subseteq \mathbb{R}^d$ with $S(x - y, x - y) \ge 0$ for all $x, y \in G$, maximal
   elements $\mathfrak{M}(S)$, Zorn existence, and nonemptiness.
3. **$S$-Fitzpatrick functions (`fitzpatrickS`, `scalarSqInf`)**: the extended-real convex
   functional $\psi_G(y) = \sup_{x \in G} (S(x, y) - \frac{1}{2} S(x, x))$, its relation
   to $\phi_G(y) = \inf_{x \in G} S(x - y, x - y)$, lower semicontinuity, and convexity.
4. **Backward and forward projection multifunctions (`sProj`, `sProjPreimage`,
   `sForwardSetEps`, `sForwardSet`, `sForwardGraph`)**: $P_G(y)$, $P_G^{-1}(x)$,
   $Q_G^\epsilon(x)$, $Q_G(x) = \bigcup_{n \ge 1} Q_G^{1/n}(x)$, and Borel measurability of
   $\mathrm{graph}(Q_G)$.
5. **Backward martingale transport plans (`IsBackwardMartingalePlan`, `primalValue`,
   `dualValue`)**: probability measures $\gamma \in \Gamma(\nu)$ on
   $\mathbb{R}^d \times \mathbb{R}^d$ with finite second moment, $y$-marginal $\nu$, and
   $\gamma(y \mid x) = x$.

## Main declarations

- `Papers.«arxiv-2209.04664».pseudoInner`, `Papers.«arxiv-2209.04664».pseudoSq`
- `Papers.«arxiv-2209.04664».IsPseudoEuclideanMatrix`
- `Papers.«arxiv-2209.04664».IsSMonotone`, `Papers.«arxiv-2209.04664».IsMaximalSMonotone`,
  `Papers.«arxiv-2209.04664».maximalSMonotoneSet`
- `Papers.«arxiv-2209.04664».fitzpatrickS`, `Papers.«arxiv-2209.04664».scalarSqInf`
- `Papers.«arxiv-2209.04664».sProj`, `Papers.«arxiv-2209.04664».sProjPreimage`,
  `Papers.«arxiv-2209.04664».sForwardSetEps`, `Papers.«arxiv-2209.04664».sForwardSet`,
  `Papers.«arxiv-2209.04664».sForwardGraph`
- `Papers.«arxiv-2209.04664».IsBackwardMartingalePlan`, `Papers.«arxiv-2209.04664».primalValue`,
  `Papers.«arxiv-2209.04664».dualValue`

## Source correspondence

Corresponds to `bmt-plan.tex` (`arXiv:2209.04664`), Sections 1–2
(`\label{sec:notations}`, `\label{sec:3}`, equations `\eqref{eq:1}`–`\eqref{eq:7}`) and
Appendix A (`\label{sec:basic-prop-fitzp}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2209_04664

/-! ### 1. Pseudo-Euclidean bilinear pairing and matrix class $\mathcal{S}^d_m$ -/

section PseudoEuclidean

variable {d : ℕ}

/-- The pseudo-Euclidean bilinear form $S(x, y) = \langle x, S y \rangle$ on
`EuclideanSpace ℝ (Fin d)`. -/
def pseudoInner (S : Matrix (Fin d) (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪x, S.toEuclideanLin y⟫_ℝ

/-- The pseudo-Euclidean scalar square $S(x, x) = \langle x, S x \rangle$. -/
def pseudoSq (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  pseudoInner S x x

theorem pseudoInner_def (S : Matrix (Fin d) (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    pseudoInner S x y = ⟪x, S.toEuclideanLin y⟫_ℝ := rfl

theorem pseudoSq_def (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pseudoSq S x = pseudoInner S x x := rfl

@[simp]
theorem pseudoInner_zero_left (S : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    pseudoInner S 0 y = 0 := by
  simp [pseudoInner_def]

@[simp]
theorem pseudoInner_zero_right (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pseudoInner S x 0 = 0 := by
  simp [pseudoInner_def]

@[simp]
theorem pseudoSq_zero (S : Matrix (Fin d) (Fin d) ℝ) : pseudoSq S 0 = 0 := by
  simp [pseudoSq_def]

theorem pseudoInner_add_left (S : Matrix (Fin d) (Fin d) ℝ) (x₁ x₂ y : EuclideanSpace ℝ (Fin d)) :
    pseudoInner S (x₁ + x₂) y = pseudoInner S x₁ y + pseudoInner S x₂ y := by
  simp [pseudoInner_def, inner_add_left]

theorem pseudoInner_add_right (S : Matrix (Fin d) (Fin d) ℝ) (x y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    pseudoInner S x (y₁ + y₂) = pseudoInner S x y₁ + pseudoInner S x y₂ := by
  simp [pseudoInner_def, map_add, inner_add_right]

theorem pseudoInner_sub_left (S : Matrix (Fin d) (Fin d) ℝ) (x₁ x₂ y : EuclideanSpace ℝ (Fin d)) :
    pseudoInner S (x₁ - x₂) y = pseudoInner S x₁ y - pseudoInner S x₂ y := by
  simp [pseudoInner_def, inner_sub_left]

theorem pseudoInner_sub_right (S : Matrix (Fin d) (Fin d) ℝ) (x y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    pseudoInner S x (y₁ - y₂) = pseudoInner S x y₁ - pseudoInner S x y₂ := by
  simp [pseudoInner_def, map_sub, inner_sub_right]

theorem pseudoInner_smul_left (S : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    pseudoInner S (c • x) y = c * pseudoInner S x y := by
  simp [pseudoInner_def, inner_smul_left]

theorem pseudoInner_smul_right (S : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    pseudoInner S x (c • y) = c * pseudoInner S x y := by
  simp [pseudoInner_def, map_smul, inner_smul_right]

theorem pseudoInner_eq_dotProduct (S : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    pseudoInner S x y = x.ofLp ⬝ᵥ (S *ᵥ y.ofLp) := by
  simp only [pseudoInner_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact dotProduct_comm (S *ᵥ y.ofLp) x.ofLp

theorem pseudoInner_symm {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (x y : EuclideanSpace ℝ (Fin d)) :
    pseudoInner S x y = pseudoInner S y x := by
  rw [pseudoInner_eq_dotProduct, pseudoInner_eq_dotProduct, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hS.eq, dotProduct_comm]

theorem pseudoSq_add {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (x y : EuclideanSpace ℝ (Fin d)) :
    pseudoSq S (x + y) = pseudoSq S x + 2 * pseudoInner S x y + pseudoSq S y := by
  simp only [pseudoSq_def, pseudoInner_add_left, pseudoInner_add_right]
  rw [pseudoInner_symm hS y x]
  ring

theorem pseudoSq_sub {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (x y : EuclideanSpace ℝ (Fin d)) :
    pseudoSq S (x - y) = pseudoSq S x - 2 * pseudoInner S x y + pseudoSq S y := by
  simp only [pseudoSq_def, pseudoInner_sub_left, pseudoInner_sub_right]
  rw [pseudoInner_symm hS y x]
  ring

theorem pseudoInner_sub_half_sq_eq {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (x y : EuclideanSpace ℝ (Fin d)) :
    pseudoInner S x y - (1 / 2 : ℝ) * pseudoSq S x =
      (1 / 2 : ℝ) * pseudoSq S y - (1 / 2 : ℝ) * pseudoSq S (x - y) := by
  rw [pseudoSq_sub hS x y]
  ring

theorem pseudoInner_eq_inner_toEuclideanLin (S : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    pseudoInner S x y = ⟪x, S.toEuclideanLin y⟫_ℝ := rfl

theorem pseudoInner_eq_inner_symm {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (x y : EuclideanSpace ℝ (Fin d)) :
    pseudoInner S x y = ⟪S.toEuclideanLin x, y⟫_ℝ := by
  rw [pseudoInner_symm hS, pseudoInner_def, real_inner_comm]

theorem pseudoSq_eq_toQuadraticForm' (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    pseudoSq S x = Matrix.toQuadraticForm' S x.ofLp := by
  rw [pseudoSq_def, pseudoInner_eq_dotProduct, Matrix.toQuadraticForm'_apply]

@[simp]
theorem pseudoSq_neg (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pseudoSq S (-x) = pseudoSq S x := by
  simp [pseudoSq_def, pseudoInner_def]

theorem continuous_pseudoInner (S : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pseudoInner S p.1 p.2) := by
  unfold pseudoInner
  exact continuous_fst.inner
    ((LinearMap.continuous_of_finiteDimensional S.toEuclideanLin).comp continuous_snd)

theorem continuous_pseudoSq (S : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (pseudoSq S) := by
  unfold pseudoSq pseudoInner
  exact continuous_id.inner (LinearMap.continuous_of_finiteDimensional S.toEuclideanLin)

theorem norm_pseudoInner_le (S : Matrix (Fin d) (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    |pseudoInner S x y| ≤ ‖S.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖ * ‖y‖ := by
  rw [pseudoInner_def]
  calc |⟪x, S.toEuclideanLin y⟫_ℝ|
      ≤ ‖x‖ * ‖S.toEuclideanLin y‖ := abs_real_inner_le_norm x _
    _ ≤ ‖x‖ * (‖S.toEuclideanLin.toContinuousLinearMap‖ * ‖y‖) := by
        gcongr
        exact S.toEuclideanLin.toContinuousLinearMap.le_opNorm y
    _ = ‖S.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖ * ‖y‖ := by ring

theorem abs_pseudoSq_le (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |pseudoSq S x| ≤ ‖S.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖ ^ 2 := by
  rw [pseudoSq_def]
  calc |pseudoInner S x x|
      ≤ ‖S.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖ * ‖x‖ := norm_pseudoInner_le S x x
    _ = ‖S.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖ ^ 2 := by ring

/-- The family $\mathcal{S}^d_m$ of symmetric $d \times d$ real matrices of full rank with
positive index of inertia $m$. -/
def IsPseudoEuclideanMatrix (S : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) : Prop :=
  S.IsSymm ∧ IsUnit S.det ∧ sigPos (Matrix.toQuadraticForm' S) = m

theorem isPseudoEuclideanMatrix_def (S : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) :
    IsPseudoEuclideanMatrix S m =
      (S.IsSymm ∧ IsUnit S.det ∧ sigPos (Matrix.toQuadraticForm' S) = m) := rfl

theorem isPseudoEuclideanMatrix_iff {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ} :
    IsPseudoEuclideanMatrix S m ↔
      S.IsSymm ∧ IsUnit S.det ∧ sigPos (Matrix.toQuadraticForm' S) = m := Iff.rfl

theorem IsPseudoEuclideanMatrix.isSymm {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    (hS : IsPseudoEuclideanMatrix S m) : S.IsSymm := hS.1

theorem IsPseudoEuclideanMatrix.isUnit_det {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    (hS : IsPseudoEuclideanMatrix S m) : IsUnit S.det := hS.2.1

theorem IsPseudoEuclideanMatrix.sigPos_eq {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    (hS : IsPseudoEuclideanMatrix S m) : sigPos (Matrix.toQuadraticForm' S) = m := hS.2.2

theorem IsPseudoEuclideanMatrix.le_dim {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    (hS : IsPseudoEuclideanMatrix S m) : m ≤ d := by
  obtain ⟨V, hV, _⟩ := (Matrix.toQuadraticForm' S).exists_submodule_finrank_eq_sigPos_and_posDef
  rw [← hS.sigPos_eq, ← hV]
  simpa using Submodule.finrank_le V

/-- Continuous linear automorphism $x \mapsto S x$ induced by an invertible matrix $S$. -/
def pseudoLinearEquiv (S : Matrix (Fin d) (Fin d) ℝ) (hS : IsUnit S.det) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := S.toEuclideanLin
  map_add' := S.toEuclideanLin.map_add
  map_smul' := S.toEuclideanLin.map_smul
  invFun := S⁻¹.toEuclideanLin
  left_inv x := by
    ext i
    simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hS]
  right_inv x := by
    ext i
    simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hS]
  continuous_toFun := LinearMap.continuous_of_finiteDimensional S.toEuclideanLin
  continuous_invFun := LinearMap.continuous_of_finiteDimensional S⁻¹.toEuclideanLin

@[simp]
theorem pseudoLinearEquiv_apply (S : Matrix (Fin d) (Fin d) ℝ) (hS : IsUnit S.det)
    (x : EuclideanSpace ℝ (Fin d)) :
    pseudoLinearEquiv S hS x = S.toEuclideanLin x := rfl

@[simp]
theorem pseudoLinearEquiv_symm_apply (S : Matrix (Fin d) (Fin d) ℝ) (hS : IsUnit S.det)
    (x : EuclideanSpace ℝ (Fin d)) :
    (pseudoLinearEquiv S hS).symm x = S⁻¹.toEuclideanLin x := rfl

theorem IsPseudoEuclideanMatrix.inv {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    (hS : IsPseudoEuclideanMatrix S m) : IsPseudoEuclideanMatrix S⁻¹ m := by
  refine ⟨hS.isSymm.inv, ?_, ?_⟩
  · rw [Matrix.det_nonsing_inv]
    exact hS.isUnit_det.ringInverse
  · rw [← hS.sigPos_eq]
    let e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
      { toFun := fun v ↦ S⁻¹ *ᵥ v
        map_add' := Matrix.mulVec_add S⁻¹
        map_smul' := fun c v ↦ Matrix.mulVec_smul S⁻¹ c v
        invFun := fun v ↦ S *ᵥ v
        left_inv := fun v ↦ by
          dsimp only
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hS.isUnit_det, Matrix.one_mulVec]
        right_inv := fun v ↦ by
          dsimp only
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hS.isUnit_det, Matrix.one_mulVec] }
    have heq :
        QuadraticMap.Equivalent (Matrix.toQuadraticForm' S⁻¹) (Matrix.toQuadraticForm' S) := by
      refine ⟨⟨e, fun v ↦ ?_⟩⟩
      simp only [e, Matrix.toQuadraticForm'_apply]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hS.isUnit_det, Matrix.one_mulVec,
        dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_nonsing_inv, hS.isSymm.eq]
    exact heq.sigPos_eq

end PseudoEuclidean

/-! ### 2. $S$-monotone and maximal $S$-monotone sets -/

section SMonotone

variable {d : ℕ}

/-- A set $G \subseteq \mathbb{R}^d$ is $S$-monotone ($S$-positive) if $S(x - y, x - y) \ge 0$
for all $x, y \in G$. -/
def IsSMonotone (S : Matrix (Fin d) (Fin d) ℝ) (G : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, 0 ≤ pseudoSq S (x - y)

theorem isSMonotone_def (S : Matrix (Fin d) (Fin d) ℝ) (G : Set (EuclideanSpace ℝ (Fin d))) :
    IsSMonotone S G = (∀ x ∈ G, ∀ y ∈ G, 0 ≤ pseudoSq S (x - y)) := rfl

theorem isSMonotone_iff {S : Matrix (Fin d) (Fin d) ℝ} {G : Set (EuclideanSpace ℝ (Fin d))} :
    IsSMonotone S G ↔ ∀ x ∈ G, ∀ y ∈ G, 0 ≤ pseudoSq S (x - y) := Iff.rfl

theorem isSMonotone_empty (S : Matrix (Fin d) (Fin d) ℝ) :
    IsSMonotone S (∅ : Set (EuclideanSpace ℝ (Fin d))) := by
  intro x hx; exact False.elim hx

theorem isSMonotone_singleton (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsSMonotone S ({x} : Set (EuclideanSpace ℝ (Fin d))) := by
  intro a ha b hb
  rw [mem_singleton_iff] at ha hb
  subst ha hb
  simp

theorem IsSMonotone.mono {S : Matrix (Fin d) (Fin d) ℝ} {G H : Set (EuclideanSpace ℝ (Fin d))}
    (hH : IsSMonotone S H) (hGH : G ⊆ H) : IsSMonotone S G :=
  fun x hx y hy ↦ hH x (hGH hx) y (hGH hy)

theorem IsSMonotone.closure {S : Matrix (Fin d) (Fin d) ℝ} {G : Set (EuclideanSpace ℝ (Fin d))}
    (hG : IsSMonotone S G) : IsSMonotone S (closure G) := by
  intro x hx y hy
  obtain ⟨u, huG, hu⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨v, hvG, hv⟩ := mem_closure_iff_seq_limit.mp hy
  have ht : Tendsto (fun n ↦ pseudoSq S (u n - v n)) atTop (𝓝 (pseudoSq S (x - y))) :=
    ((continuous_pseudoSq S).tendsto (x - y)).comp (hu.sub hv)
  exact ge_of_tendsto' ht fun n ↦ hG (u n) (huG n) (v n) (hvG n)

/-- A set $G \subseteq \mathbb{R}^d$ is maximal $S$-monotone if it is $S$-monotone and not a
proper subset of any $S$-monotone set. -/
def IsMaximalSMonotone (S : Matrix (Fin d) (Fin d) ℝ) (G : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsSMonotone S G ∧ ∀ H : Set (EuclideanSpace ℝ (Fin d)), IsSMonotone S H → G ⊆ H → H = G

/-- The family $\mathfrak{M}(S)$ of all maximal $S$-monotone subsets of $\mathbb{R}^d$. -/
def maximalSMonotoneSet (S : Matrix (Fin d) (Fin d) ℝ) : Set (Set (EuclideanSpace ℝ (Fin d))) :=
  {G | IsMaximalSMonotone S G}

@[simp]
theorem mem_maximalSMonotoneSet_iff {S : Matrix (Fin d) (Fin d) ℝ}
    {G : Set (EuclideanSpace ℝ (Fin d))} :
    G ∈ maximalSMonotoneSet S ↔ IsMaximalSMonotone S G := Iff.rfl

theorem IsMaximalSMonotone.isSMonotone {S : Matrix (Fin d) (Fin d) ℝ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsMaximalSMonotone S G) : IsSMonotone S G := hG.1

theorem IsMaximalSMonotone.eq_of_subset {S : Matrix (Fin d) (Fin d) ℝ}
    {G H : Set (EuclideanSpace ℝ (Fin d))} (hG : IsMaximalSMonotone S G)
    (hH : IsSMonotone S H) (hGH : G ⊆ H) : H = G :=
  hG.2 H hH hGH

theorem IsMaximalSMonotone.isClosed {S : Matrix (Fin d) (Fin d) ℝ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsMaximalSMonotone S G) : IsClosed G := by
  have heq : closure G = G := hG.eq_of_subset hG.isSMonotone.closure subset_closure
  rw [← heq]
  exact isClosed_closure

theorem IsMaximalSMonotone.nonempty {S : Matrix (Fin d) (Fin d) ℝ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsMaximalSMonotone S G) : G.Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  subst hne
  have heq := hG.eq_of_subset (isSMonotone_singleton S 0) (empty_subset _)
  exact singleton_ne_empty 0 heq

theorem IsMaximalSMonotone.notMem_of_forall_pos {S : Matrix (Fin d) (Fin d) ℝ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsMaximalSMonotone S G)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ G) :
    ∃ y ∈ G, pseudoSq S (x - y) < 0 := by
  by_contra hall
  push Not at hall
  have hmono : IsSMonotone S (insert x G) := by
    intro a ha b hb
    rcases mem_insert_iff.mp ha with rfl | haG
    · rcases mem_insert_iff.mp hb with rfl | hbG
      · simp
      · exact hall b hbG
    · rcases mem_insert_iff.mp hb with rfl | hbG
      · have hneg : a - b = -(b - a) := by abel
        rw [hneg, pseudoSq_neg]
        exact hall a haG
      · exact hG.isSMonotone a haG b hbG
  have heq := hG.eq_of_subset hmono (subset_insert x G)
  have hxG : x ∈ G := heq ▸ mem_insert x G
  exact hx hxG

/-- Every $S$-monotone set is contained in a maximal $S$-monotone set (by Zorn's lemma). -/
theorem exists_isMaximalSMonotone_superset {S : Matrix (Fin d) (Fin d) ℝ}
    {G₀ : Set (EuclideanSpace ℝ (Fin d))} (hG₀ : IsSMonotone S G₀) :
    ∃ G ∈ maximalSMonotoneSet S, G₀ ⊆ G := by
  obtain ⟨G, hG₀G, hmax⟩ := zorn_subset_nonempty {H | IsSMonotone S H}
    (fun c hc hchain _ ↦ by
      refine ⟨⋃₀ c, fun x hx y hy ↦ ?_, fun H hHc ↦ subset_sUnion_of_mem hHc⟩
      obtain ⟨H₁, hH₁c, hxH₁⟩ := mem_sUnion.mp hx
      obtain ⟨H₂, hH₂c, hyH₂⟩ := mem_sUnion.mp hy
      rcases hchain.total hH₁c hH₂c with h12 | h21
      · exact hc hH₂c x (h12 hxH₁) y hyH₂
      · exact hc hH₁c x hxH₁ y (h21 hyH₂))
    G₀ hG₀
  exact ⟨G, ⟨hmax.prop, fun H hH hGH ↦ (hmax.eq_of_subset hH hGH).symm⟩, hG₀G⟩

end SMonotone

/-! ### 3. $S$-Fitzpatrick functions and projections -/

section FitzpatrickAndProjection

variable {d : ℕ}

/-- The $S$-Fitzpatrick function $\psi_G(y) = \sup_{x \in G} (S(x, y) - \frac{1}{2} S(x, x))$
valued in `EReal`. -/
def fitzpatrickS (S : Matrix (Fin d) (Fin d) ℝ) (G : Set (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) : EReal :=
  ⨆ (x : EuclideanSpace ℝ (Fin d)) (_ : x ∈ G),
    (((pseudoInner S x y - (1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal))

/-- The infimal scalar square $\phi_G(y) = \inf_{x \in G} S(x - y, x - y)$ valued in `EReal`. -/
def scalarSqInf (S : Matrix (Fin d) (Fin d) ℝ) (G : Set (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) : EReal :=
  ⨅ (x : EuclideanSpace ℝ (Fin d)) (_ : x ∈ G),
    ((pseudoSq S (x - y) : ℝ) : EReal)

theorem fitzpatrickS_def (S : Matrix (Fin d) (Fin d) ℝ) (G : Set (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) :
    fitzpatrickS S G y = ⨆ (x : EuclideanSpace ℝ (Fin d)) (_ : x ∈ G),
      (((pseudoInner S x y - (1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal)) := rfl

theorem le_fitzpatrickS {S : Matrix (Fin d) (Fin d) ℝ} {G : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) (y : EuclideanSpace ℝ (Fin d)) :
    (((pseudoInner S x y - (1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal)) ≤ fitzpatrickS S G y :=
  le_iSup₂ (f := fun x (_ : x ∈ G) ↦
    (((pseudoInner S x y - (1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal))) x hx

theorem fitzpatrickS_le_iff {S : Matrix (Fin d) (Fin d) ℝ} {G : Set (EuclideanSpace ℝ (Fin d))}
    {y : EuclideanSpace ℝ (Fin d)} {a : EReal} :
    fitzpatrickS S G y ≤ a ↔
      ∀ x ∈ G, (((pseudoInner S x y - (1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal)) ≤ a := by
  simp only [fitzpatrickS_def, iSup_le_iff]

theorem fitzpatrickS_ne_bot {S : Matrix (Fin d) (Fin d) ℝ} {G : Set (EuclideanSpace ℝ (Fin d))}
    (hG : G.Nonempty) (y : EuclideanSpace ℝ (Fin d)) :
    fitzpatrickS S G y ≠ ⊥ := by
  obtain ⟨x₀, hx₀⟩ := hG
  intro hbot
  have hle : (((pseudoInner S x₀ y - (1 / 2 : ℝ) * pseudoSq S x₀ : ℝ) : EReal)) ≤
      fitzpatrickS S G y := le_fitzpatrickS hx₀ y
  rw [hbot] at hle
  exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)

theorem half_pseudoSq_le_fitzpatrickS_of_mem {S : Matrix (Fin d) (Fin d) ℝ}
    {G : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) :
    (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal) ≤ fitzpatrickS S G x := by
  have h1 : pseudoInner S x x - (1 / 2 : ℝ) * pseudoSq S x = (1 / 2 : ℝ) * pseudoSq S x := by
    rw [pseudoSq_def]; ring
  rw [← h1]
  exact le_fitzpatrickS hx x

theorem fitzpatrickS_eq_half_pseudoSq_of_isSMonotone {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsSymm) {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsSMonotone S G)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) :
    fitzpatrickS S G x = (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal) := by
  refine le_antisymm ?_ (half_pseudoSq_le_fitzpatrickS_of_mem hx)
  refine fitzpatrickS_le_iff.mpr fun z hz ↦ ?_
  apply EReal.coe_le_coe_iff.mpr
  rw [pseudoInner_sub_half_sq_eq hS z x]
  have hnonneg : 0 ≤ pseudoSq S (z - x) := hG z hz x hx
  linarith

theorem lowerSemicontinuous_fitzpatrickS (S : Matrix (Fin d) (Fin d) ℝ)
    (G : Set (EuclideanSpace ℝ (Fin d))) :
    LowerSemicontinuous (fitzpatrickS S G) := by
  unfold fitzpatrickS
  refine lowerSemicontinuous_iSup fun x ↦ lowerSemicontinuous_iSup fun _ ↦ ?_
  refine (EReal.continuous_coe_iff.mpr ?_).lowerSemicontinuous
  exact ((continuous_pseudoInner S).comp (continuous_const.prodMk continuous_id)).sub
    continuous_const

theorem convex_epigraph_fitzpatrickS (S : Matrix (Fin d) (Fin d) ℝ)
    (G : Set (EuclideanSpace ℝ (Fin d))) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | fitzpatrickS S G p.1 ≤ (p.2 : EReal)} := by
  intro ⟨y₁, r₁⟩ hr₁ ⟨y₂, r₂⟩ hr₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hr₁ hr₂ ⊢
  refine fitzpatrickS_le_iff.mpr fun x hx ↦ ?_
  have h1 := EReal.coe_le_coe_iff.mp (fitzpatrickS_le_iff.mp hr₁ x hx)
  have h2 := EReal.coe_le_coe_iff.mp (fitzpatrickS_le_iff.mp hr₂ x hx)
  apply EReal.coe_le_coe_iff.mpr
  rw [pseudoInner_add_right, pseudoInner_smul_right, pseudoInner_smul_right]
  have hhalf : (1 / 2 : ℝ) * pseudoSq S x = (a + b) * ((1 / 2 : ℝ) * pseudoSq S x) := by
    rw [hab, one_mul]
  nlinarith

/-- The $S$-projection multi-function
$P_G(y) = \{z \in G \mid \psi_G(y) = S(y, z) - \frac{1}{2} S(z, z)\}$. -/
def sProj (S : Matrix (Fin d) (Fin d) ℝ) (G : Set (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {z ∈ G | fitzpatrickS S G y = (((pseudoInner S y z - (1 / 2 : ℝ) * pseudoSq S z : ℝ) : EReal))}

/-- The inverse image $P_G^{-1}(x) = \{y \in \mathbb{R}^d \mid x \in P_G(y)\}$. -/
def sProjPreimage (S : Matrix (Fin d) (Fin d) ℝ) (G : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | x ∈ sProj S G y}

/-- The $\epsilon$-forward set
$Q_G^\epsilon(x) = \{y \in P_G^{-1}(x) \mid x + \epsilon (x - y) \in P_G^{-1}(x)\}$. -/
def sForwardSetEps (S : Matrix (Fin d) (Fin d) ℝ) (G : Set (EuclideanSpace ℝ (Fin d)))
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y ∈ sProjPreimage S G x | x + ε • (x - y) ∈ sProjPreimage S G x}

/-- The forward multi-function $Q_G(x) = \bigcup_{n \ge 1} Q_G^{1/n}(x)$. -/
def sForwardSet (S : Matrix (Fin d) (Fin d) ℝ) (G : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ n : ℕ, sForwardSetEps S G (1 / ((n : ℝ) + 1)) x

/-- The graph $\mathrm{graph}(Q_G) = \{(x, y) \mid x \in G \wedge y \in Q_G(x)\}$. -/
def sForwardGraph (S : Matrix (Fin d) (Fin d) ℝ) (G : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  {p | p.1 ∈ G ∧ p.2 ∈ sForwardSet S G p.1}

theorem sForwardSetEps_def (S : Matrix (Fin d) (Fin d) ℝ) (G : Set (EuclideanSpace ℝ (Fin d)))
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sForwardSetEps S G ε x =
      {y ∈ sProjPreimage S G x | x + ε • (x - y) ∈ sProjPreimage S G x} := rfl

theorem sForwardSet_def (S : Matrix (Fin d) (Fin d) ℝ) (G : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    sForwardSet S G x = ⋃ n : ℕ, sForwardSetEps S G (1 / ((n : ℝ) + 1)) x := rfl

@[simp]
theorem mem_sProj_iff {S : Matrix (Fin d) (Fin d) ℝ} {G : Set (EuclideanSpace ℝ (Fin d))}
    {y z : EuclideanSpace ℝ (Fin d)} :
    z ∈ sProj S G y ↔ z ∈ G ∧
      fitzpatrickS S G y = (((pseudoInner S y z - (1 / 2 : ℝ) * pseudoSq S z : ℝ) : EReal)) :=
  Iff.rfl

@[simp]
theorem mem_sProjPreimage_iff {S : Matrix (Fin d) (Fin d) ℝ} {G : Set (EuclideanSpace ℝ (Fin d))}
    {x y : EuclideanSpace ℝ (Fin d)} :
    y ∈ sProjPreimage S G x ↔ x ∈ sProj S G y := Iff.rfl

private lemma isClosed_le_of_lsc_cont {X : Type*} [TopologicalSpace X]
    {f g : X → EReal} (hf : LowerSemicontinuous f) (hg : Continuous g) :
    IsClosed {x | f x ≤ g x} := by
  rw [← isOpen_compl_iff]
  refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hx
  obtain ⟨r, hgr, hrf⟩ := EReal.exists_between_coe_real hx
  have h1 : IsOpen {z | g z < (r : EReal)} := isOpen_lt hg continuous_const
  have h2 : IsOpen {z | (r : EReal) < f z} := hf.isOpen_preimage (r : EReal)
  refine Filter.mem_of_superset ((h1.inter h2).mem_nhds ⟨hgr, hrf⟩) fun z hz ↦ ?_
  simp only [mem_compl_iff, mem_ofPred_eq, not_le]
  exact hz.1.trans hz.2

theorem isClosed_sProj_graph {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsClosed G) :
    IsClosed {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | p.1 ∈ sProj S G p.2} := by
  have heq : {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | p.1 ∈ sProj S G p.2} =
      {p | p.1 ∈ G} ∩
        {p | fitzpatrickS S G p.2 ≤
          (((pseudoInner S p.2 p.1 - (1 / 2 : ℝ) * pseudoSq S p.1 : ℝ) : EReal))} := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, mem_sProj_iff, mem_inter_iff, and_congr_right_iff]
    intro hx
    constructor
    · intro h; exact le_of_eq h
    · intro hle
      refine le_antisymm hle ?_
      rw [pseudoInner_symm hS y x]
      exact le_fitzpatrickS hx y
  rw [heq]
  refine (hG.preimage continuous_fst).inter ?_
  have hlsc : LowerSemicontinuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      fitzpatrickS S G p.2) :=
    (lowerSemicontinuous_fitzpatrickS S G).comp continuous_snd
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (((pseudoInner S p.2 p.1 - (1 / 2 : ℝ) * pseudoSq S p.1 : ℝ) : EReal))) :=
    EReal.continuous_coe_iff.mpr
      (((continuous_pseudoInner S).comp (continuous_snd.prodMk continuous_fst)).sub
        (continuous_const.mul ((continuous_pseudoSq S).comp continuous_fst)))
  exact isClosed_le_of_lsc_cont hlsc hcont

theorem isClosed_sForwardSetEps_graph {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsClosed G) (ε : ℝ) :
    IsClosed {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      p.1 ∈ G ∧ p.2 ∈ sForwardSetEps S G ε p.1} := by
  have h1 := isClosed_sProj_graph hS hG
  have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (p.1, p.1 + ε • (p.1 - p.2))) :=
    continuous_fst.prodMk
      (continuous_fst.add ((continuous_fst.sub continuous_snd).const_smul ε))
  have heq : {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      p.1 ∈ G ∧ p.2 ∈ sForwardSetEps S G ε p.1} =
      {p | p.1 ∈ sProj S G p.2} ∩
        {p | p.1 ∈ sProj S G (p.1 + ε • (p.1 - p.2))} := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, sForwardSetEps, mem_sProjPreimage_iff, mem_sProj_iff, mem_inter_iff]
    tauto
  rw [heq]
  exact h1.inter (h1.preimage h2)

theorem measurableSet_sForwardGraph {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsClosed G) :
    MeasurableSet (sForwardGraph S G) := by
  have heq : sForwardGraph S G =
      ⋃ n : ℕ, {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        p.1 ∈ G ∧ p.2 ∈ sForwardSetEps S G (1 / ((n : ℝ) + 1)) p.1} := by
    ext ⟨x, y⟩
    simp only [sForwardGraph, sForwardSet, mem_ofPred_eq, mem_iUnion]
    tauto
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦ (isClosed_sForwardSetEps_graph hS hG _).measurableSet

end FitzpatrickAndProjection

/-! ### 4. Backward martingale transport plans $\Gamma(\nu)$ and objective functionals -/

section BackwardMartingalePlans

variable {d : ℕ}

/-- A Borel probability measure $\gamma$ on $\mathbb{R}^d \times \mathbb{R}^d$ belongs to
$\Gamma(\nu)$ if it has finite second moment, $y$-marginal $\nu$, and satisfies the martingale
property $\gamma(y \mid x) = x$. -/
def IsBackwardMartingalePlan (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure γ ∧
  TauCeti.HasFiniteMoment 2 γ ∧
  γ.map Prod.snd = ν ∧
  ProbabilityTheory.IsMartingaleCoupling Prod.fst Prod.snd γ

theorem isBackwardMartingalePlan_def (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    IsBackwardMartingalePlan ν γ =
      (IsProbabilityMeasure γ ∧
       TauCeti.HasFiniteMoment 2 γ ∧
       γ.map Prod.snd = ν ∧
       ProbabilityTheory.IsMartingaleCoupling Prod.fst Prod.snd γ) := rfl

theorem isBackwardMartingalePlan_iff {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} :
    IsBackwardMartingalePlan ν γ ↔
      IsProbabilityMeasure γ ∧
      TauCeti.HasFiniteMoment 2 γ ∧
      γ.map Prod.snd = ν ∧
      ProbabilityTheory.IsMartingaleCoupling Prod.fst Prod.snd γ := Iff.rfl

theorem IsBackwardMartingalePlan.isProbabilityMeasure {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : IsBackwardMartingalePlan ν γ) : IsProbabilityMeasure γ := hγ.1

theorem IsBackwardMartingalePlan.hasFiniteMoment {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : IsBackwardMartingalePlan ν γ) : TauCeti.HasFiniteMoment 2 γ := hγ.2.1

theorem IsBackwardMartingalePlan.map_snd_eq {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : IsBackwardMartingalePlan ν γ) : γ.map Prod.snd = ν := hγ.2.2.1

theorem IsBackwardMartingalePlan.isMartingaleCoupling {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : IsBackwardMartingalePlan ν γ) :
    ProbabilityTheory.IsMartingaleCoupling Prod.fst Prod.snd γ := hγ.2.2.2

/-- The primal objective $\frac{1}{2} \int S(x, y)\,d\gamma$. -/
def primalValue (S : Matrix (Fin d) (Fin d) ℝ)
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : ℝ :=
  (1 / 2 : ℝ) * ∫ p, pseudoInner S p.1 p.2 ∂γ

/-- The dual objective $\int \psi_G(y)\,d\nu$ valued in `EReal`
(since $\psi_G(y) \ge \frac{1}{2} S(y, y)$). -/
def dualValue (S : Matrix (Fin d) (Fin d) ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (G : Set (EuclideanSpace ℝ (Fin d))) : EReal :=
  (∫⁻ y, (fitzpatrickS S G y - (((1 / 2 : ℝ) * pseudoSq S y : ℝ) : EReal)).toENNReal ∂ν : ℝ≥0∞) +
    (((1 / 2 : ℝ) * ∫ y, pseudoSq S y ∂ν : ℝ) : EReal)

theorem primalValue_def (S : Matrix (Fin d) (Fin d) ℝ)
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    primalValue S γ = (1 / 2 : ℝ) * ∫ p, pseudoInner S p.1 p.2 ∂γ := rfl

theorem dualValue_def (S : Matrix (Fin d) (Fin d) ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (G : Set (EuclideanSpace ℝ (Fin d))) :
    dualValue S ν G =
      (∫⁻ y, (fitzpatrickS S G y - (((1 / 2 : ℝ) * pseudoSq S y : ℝ) : EReal)).toENNReal ∂ν :
        ℝ≥0∞) + (((1 / 2 : ℝ) * ∫ y, pseudoSq S y ∂ν : ℝ) : EReal) := rfl

end BackwardMartingalePlans

end Papers.arxiv_2209_04664
