module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura De Carli, Pierluigi Vellucci,
   "Applications of Lax-Milgram theorem to problems in frame theory", arXiv:2212.01102,
   https://arxiv.org/abs/2212.01102. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.Normed.Operator.Coercive

/-!
# Lax–Milgram and Stampacchia Variational Preliminaries

This module formalizes the Hilbert-space variational preliminaries of Section 2.3 of De Carli and
Vellucci, *Applications of Lax-Milgram theorem to problems in frame theory* (`arXiv:2212.01102v1`),
in Lean with standard axioms.

It covers one-sided bounded bilinear forms and Fréchet–Riesz duality, the Lax–Milgram theorem and
its symmetric Dirichlet energy minimization and operator-equivalence formulations, Stampacchia's
variational inequality theorem on nonempty closed convex subsets of arbitrary real Hilbert spaces
together with its symmetric energy minimization and closed-subspace specializations, the subspace
and compressed-operator (`P A P`) variational theory for coercive operators, and radial-sphere
infimum decompositions of global minima along with standing-assumption sharpness witnesses.

## Main declarations

* `Papers.arxiv_2212_01102.existsUnique_continuousBilin_of_le_mul_norm`,
  `Papers.arxiv_2212_01102.riesz_existsUnique_inner_eq`,
  `Papers.arxiv_2212_01102.dirichletEnergy_eq_half_sub`: continuity from one-sided bilinear
  bounds, Fréchet–Riesz representation, and quadratic energy formula.
* `Papers.arxiv_2212_01102.laxMilgram_existsUnique`,
  `Papers.arxiv_2212_01102.laxMilgram_existsUnique_left`,
  `Papers.arxiv_2212_01102.laxMilgram_isLeast_dirichletEnergy`,
  `Papers.arxiv_2212_01102.laxMilgram_eq_iff_forall_dirichletEnergy_le`,
  `Papers.arxiv_2212_01102.existsUnique_equiv_of_isCoercive`,
  `Papers.arxiv_2212_01102.laxMilgram_solution_eq_equiv_symm`,
  `Papers.arxiv_2212_01102.isSelfAdjoint_equiv_iff_symm`: the Lax–Milgram theorem, symmetric
  quadratic minimization characterization, and bijective operator representation.
* `Papers.arxiv_2212_01102.stampacchia_existsUnique`,
  `Papers.arxiv_2212_01102.stampacchia_min_iff_vi`,
  `Papers.arxiv_2212_01102.stampacchia_existsUnique_isLeast`,
  `Papers.arxiv_2212_01102.stampacchia_subspace_iff`: Stampacchia's theorem on closed convex
  subsets, symmetric energy minimization equivalence, and closed-subspace reduction.
* `Papers.arxiv_2212_01102.IsCoerciveOperator`, `Papers.arxiv_2212_01102.operatorEnergy`,
  `Papers.arxiv_2212_01102.existsUnique_subspace_inner_eq`,
  `Papers.arxiv_2212_01102.subspace_min_operatorEnergy_iff`,
  `Papers.arxiv_2212_01102.compressedOperatorEquiv`,
  `Papers.arxiv_2212_01102.compressedOperatorEquiv_symm_eq_subspace_sol`,
  `Papers.arxiv_2212_01102.compressedOperatorEquiv_symm_min_iff`,
  `Papers.arxiv_2212_01102.subspaceCompressedEquiv`,
  `Papers.arxiv_2212_01102.exists_selfAdjoint_equiv_not_subspace_invertible`,
  `Papers.arxiv_2212_01102.exists_coercive_equiv_not_min_operatorEnergy`: coercive-operator
  subspace variational problems, invertibility of the compressed operator `P A P` on
  `LinearMap.range P`, and planar witnesses showing why coercivity and self-adjointness cannot be
  omitted.
* `Papers.arxiv_2212_01102.sphereInf`,
  `Papers.arxiv_2212_01102.min_eq_sInf_pos_sphereInf`,
  `Papers.arxiv_2212_01102.min_eq_sInf_pos_sphereInf_of_continuous`,
  `Papers.arxiv_2212_01102.min_eq_sInf_nonneg_sphereInf`,
  `Papers.arxiv_2212_01102.exists_min_ne_sInf_pos_sphereInf`,
  `Papers.arxiv_2212_01102.exists_frame_quadratic_sphere_no_min`: radial-sphere infimum
  decomposition of global minima and witnesses on `EuclideanSpace ℝ (Fin 2)` and
  `lp (fun _ : ℕ ↦ ℝ) 2`.

## Source correspondence

* `main.tex`, Section 2.3 (lines 404–526):
  * Bounded/coercive bilinear forms, Riesz representation, and `\eqref{def-J}` (lines 408–422):
    `existsUnique_continuousBilin_of_le_mul_norm`, `riesz_existsUnique_inner_eq`,
    `dirichletEnergy_eq_half_sub`, `dirichletEnergy_toDual_eq`.
  * Theorem 2.1 (`\label{lm:lax}`, `\eqref{char}`, lines 425–436 and 461–470):
    `laxMilgram_existsUnique`, `laxMilgram_existsUnique_left`,
    `laxMilgram_isLeast_dirichletEnergy`, `laxMilgram_eq_iff_forall_dirichletEnergy_le`,
    `existsUnique_equiv_of_isCoercive`, `laxMilgram_solution_eq_equiv_symm`,
    `isSelfAdjoint_equiv_iff_symm`.
  * Theorem 2.2 (`\label{Stampacchia}`, `\eqref{st}`, lines 442–456 and 473–474):
    `stampacchia_existsUnique`, `stampacchia_min_iff_vi`, `stampacchia_existsUnique_isLeast`,
    `stampacchia_subspace_iff`.
  * Corollary 2.3 (`\label{lm:lax2}`, `\eqref{equivJ}`, lines 479–508):
    `IsCoerciveOperator`, `operatorEnergy`, `existsUnique_subspace_inner_eq`,
    `subspace_min_operatorEnergy_iff`, `existsUnique_subspace_isLeast_operatorEnergy`,
    `compressedOperatorEquiv`, `compressedOperatorEquiv_symm_eq_subspace_sol`,
    `compressedOperatorEquiv_symm_min_iff`, `subspaceCompressedEquiv`,
    `subspaceCompressedEquiv_symm_eq_sol`, `subspaceCompressedEquiv_symm_min_iff`.
  * Lemma 2.4 (`\label{el}`, lines 514–525):
    `sphereInf`, `min_eq_sInf_pos_sphereInf`, `min_eq_sInf_pos_sphereInf_of_continuous`,
    `min_eq_sInf_nonneg_sphereInf`.

## Formalization Notes

* **Corollary 2.3 (`\label{lm:lax2}`, lines 479–508 of `arXiv:2212.01102v1`)**: The statement
  assumes only that `A : H → H` is linear, bounded, and invertible, without assuming coercivity
  (and without assuming self-adjointness in part (b) for the `\eqref{equivJ}` minimization
  characterization). An indefinite self-adjoint involution on `ℝ²` vanishes identically after
  compression to a one-dimensional coordinate subspace
  (`exists_selfAdjoint_equiv_not_subspace_invertible`),
  and a non-self-adjoint coercive operator on `ℝ²` fails to minimize `J` at `A⁻¹ f`
  (`exists_coercive_equiv_not_min_operatorEnergy`). In downstream applications to frame operators
  `S`, both coercivity and self-adjointness hold automatically.
* **Lemma 2.4 (`\label{el}`, lines 514–525 of `arXiv:2212.01102v1`)**: Restricting the outer
  infimum strictly to `r > 0` omits the sphere `‖y‖ = 0 = {0}`, requiring `ContinuousAt F 0` when
  `x₀ = 0` (`exists_min_ne_sInf_pos_sphereInf`), and in infinite-dimensional Hilbert spaces the
  inner minimization over `{y | ‖y‖ = r}` must be formulated as an infimum (`sphereInf`) because a
  continuous frame-type quadratic functional on `ℓ²(ℕ)` need not attain its infimum on the unit
  sphere (`exists_frame_quadratic_sphere_no_min`).
-/

public section

noncomputable section

open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2212_01102

/-! ### Part 1: Bounded Bilinear Forms, Riesz Representation, and Quadratic Energy -/

section BilinearAndDualPreliminaries

/-- A real bilinear map `a₀ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ` satisfying a one-sided upper bound
`a₀ u v ≤ C * ‖u‖ * ‖v‖` with `C > 0` induces a unique continuous bilinear form
`a : E →L[ℝ] E →L[ℝ] ℝ` agreeing pointwise with `a₀`. -/
theorem existsUnique_continuousBilin_of_le_mul_norm {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (a₀ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hbdd : ∃ C > 0, ∀ u v : E, a₀ u v ≤ C * ‖u‖ * ‖v‖) :
    ∃! a : E →L[ℝ] E →L[ℝ] ℝ, ∀ u v : E, a u v = a₀ u v := by
  obtain ⟨C, _, hC⟩ := hbdd
  have hnorm : ∀ u v : E, ‖a₀ u v‖ ≤ C * ‖u‖ * ‖v‖ := by
    intro u v
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, hC u v⟩
    have hneg : a₀ (-u) v ≤ C * ‖-u‖ * ‖v‖ := hC (-u) v
    rw [LinearMap.map_neg, LinearMap.neg_apply, norm_neg] at hneg
    linarith
  refine ⟨a₀.mkContinuous₂ C hnorm, fun u v ↦ a₀.mkContinuous₂_apply hnorm u v, ?_⟩
  intro a' ha'
  ext u v
  rw [ha' u v, a₀.mkContinuous₂_apply]

/-- Fréchet–Riesz representation for continuous linear functionals on a real Hilbert space: every
`L : StrongDual ℝ H` is uniquely represented as `L u = ⟪f, u⟫_ℝ`. -/
theorem riesz_existsUnique_inner_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (L : StrongDual ℝ H) :
    ∃! f : H, ∀ u : H, L u = ⟪f, u⟫_ℝ := by
  refine ⟨(InnerProductSpace.toDual ℝ H).symm L,
    fun u ↦ (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H)).symm, ?_⟩
  intro g hg
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [real_inner_comm g u, ← hg u, real_inner_comm ((InnerProductSpace.toDual ℝ H).symm L) u,
    InnerProductSpace.toDual_symm_apply]

/-- Explicit quadratic formula `J(u) = (1 / 2) * a u u - L u` for
`ContinuousLinearMap.dirichletEnergy`. -/
theorem dirichletEnergy_eq_half_sub {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (a : E →L[ℝ] E →L[ℝ] ℝ) (L : StrongDual ℝ E) (u : E) :
    a.dirichletEnergy L u = (1 / 2 : ℝ) * a u u - L u :=
  ContinuousLinearMap.dirichletEnergy_def a L u

/-- Explicit quadratic formula `J(u) = (1 / 2) * a u u - ⟪f, u⟫_ℝ` when the linear functional is
given by `InnerProductSpace.toDual ℝ H f`. -/
theorem dirichletEnergy_toDual_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (a : H →L[ℝ] H →L[ℝ] ℝ) (f u : H) :
    a.dirichletEnergy (InnerProductSpace.toDual ℝ H f) u = (1 / 2 : ℝ) * a u u - ⟪f, u⟫_ℝ := by
  simp [ContinuousLinearMap.dirichletEnergy_def]

end BilinearAndDualPreliminaries

/-! ### Part 2: Lax–Milgram Theorem, Variational Principle, and Operator Representation -/

section LaxMilgram

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Lax–Milgram existence and uniqueness in right-argument form: for a coercive continuous bilinear
form `a` on `H` and `L : StrongDual ℝ H`, there exists a unique `v : H` such that `a u v = L u` for
all `u : H`. -/
theorem laxMilgram_existsUnique {a : H →L[ℝ] H →L[ℝ] ℝ} (ha : IsCoercive a)
    (L : StrongDual ℝ H) :
    ∃! v : H, ∀ u : H, a u v = L u := by
  simpa only [ContinuousLinearMap.flip_apply] using ha.flip.existsUnique_forall_eq L

/-- Lax–Milgram existence and uniqueness in left-argument form: for a coercive continuous bilinear
form `a` on `H` and `L : StrongDual ℝ H`, there exists a unique `v : H` such that `a v u = L u` for
all `u : H`. -/
theorem laxMilgram_existsUnique_left {a : H →L[ℝ] H →L[ℝ] ℝ} (ha : IsCoercive a)
    (L : StrongDual ℝ H) :
    ∃! v : H, ∀ u : H, a v u = L u :=
  ha.existsUnique_forall_eq L

/-- When `a` is symmetric, the right-argument and left-argument Lax–Milgram solutions coincide. -/
theorem flip_solutionOfFunctional_eq_of_symm {a : H →L[ℝ] H →L[ℝ] ℝ} (ha : IsCoercive a)
    (hSymm : ∀ u v : H, a u v = a v u) (L : StrongDual ℝ H) :
    ha.flip.solutionOfFunctional L = ha.solutionOfFunctional L := by
  refine ha.eq_solutionOfFunctional fun u ↦ ?_
  rw [hSymm]
  simpa only [ContinuousLinearMap.flip_apply] using ha.flip.apply_solutionOfFunctional_eq L u

/-- Quadratic Dirichlet energy increment above `ha.solutionOfFunctional L` for a symmetric coercive
bilinear form. -/
theorem dirichletEnergy_sub_solutionOfFunctional {a : H →L[ℝ] H →L[ℝ] ℝ} (ha : IsCoercive a)
    (hSymm : ∀ u v : H, a u v = a v u) (L : StrongDual ℝ H) (u : H) :
    a.dirichletEnergy L u - a.dirichletEnergy L (ha.solutionOfFunctional L) =
      (1 / 2 : ℝ) * a (u - ha.solutionOfFunctional L) (u - ha.solutionOfFunctional L) := by
  let v : H := ha.solutionOfFunctional L
  let z : H := u - v
  have hu : u = v + z := (add_sub_cancel v u).symm
  have hvar : a v z = L z := ha.apply_solutionOfFunctional_eq L z
  have hsym : a z v = a v z := hSymm z v
  change a.dirichletEnergy L u - a.dirichletEnergy L v = (1 / 2 : ℝ) * a z z
  rw [ContinuousLinearMap.dirichletEnergy_def, ContinuousLinearMap.dirichletEnergy_def, hu]
  simp only [map_add, add_apply]
  linarith

/-- Symmetric Lax–Milgram variational principle: when `a` is symmetric and coercive, the unique
solution `v = ha.solutionOfFunctional L` attains the global minimum of `a.dirichletEnergy L` on
`H`. -/
theorem laxMilgram_isLeast_dirichletEnergy {a : H →L[ℝ] H →L[ℝ] ℝ} (ha : IsCoercive a)
    (hSymm : ∀ u v : H, a u v = a v u) (L : StrongDual ℝ H) :
    IsLeast (Set.range (a.dirichletEnergy L))
      (a.dirichletEnergy L (ha.solutionOfFunctional L)) := by
  refine ⟨⟨ha.solutionOfFunctional L, rfl⟩, ?_⟩
  rintro _ ⟨u, rfl⟩
  have hinc := dirichletEnergy_sub_solutionOfFunctional ha hSymm L u
  have hnn : 0 ≤ a (u - ha.solutionOfFunctional L) (u - ha.solutionOfFunctional L) :=
    ha.apply_self_nonneg _
  linarith

/-- Strict global minimizer characterization of the Lax–Milgram solution for a symmetric coercive
bilinear form: `w` minimizes `a.dirichletEnergy L` over `H` if and only if
`w = ha.solutionOfFunctional L`. -/
theorem laxMilgram_eq_iff_forall_dirichletEnergy_le {a : H →L[ℝ] H →L[ℝ] ℝ} (ha : IsCoercive a)
    (hSymm : ∀ u v : H, a u v = a v u) (L : StrongDual ℝ H) (w : H) :
    (∀ u : H, a.dirichletEnergy L w ≤ a.dirichletEnergy L u) ↔
      w = ha.solutionOfFunctional L := by
  refine ⟨fun hw ↦ ?_, ?_⟩
  · have hle : a.dirichletEnergy L w ≤ a.dirichletEnergy L (ha.solutionOfFunctional L) :=
      hw (ha.solutionOfFunctional L)
    have hinc := dirichletEnergy_sub_solutionOfFunctional ha hSymm L w
    have hnn : 0 ≤ a (w - ha.solutionOfFunctional L) (w - ha.solutionOfFunctional L) :=
      ha.apply_self_nonneg _
    have hzero : a (w - ha.solutionOfFunctional L) (w - ha.solutionOfFunctional L) = 0 := by
      linarith
    by_contra hne
    have hpos : 0 < a (w - ha.solutionOfFunctional L) (w - ha.solutionOfFunctional L) :=
      ha.apply_self_pos (sub_ne_zero.mpr hne)
    linarith
  · rintro rfl u
    exact (laxMilgram_isLeast_dirichletEnergy ha hSymm L).2 ⟨u, rfl⟩

/-- Operator representation of a coercive bilinear form: there exists a unique continuous linear
equivalence `A : H ≃L[ℝ] H` representing `a` via `a u v = ⟪A u, v⟫_ℝ` for all `u, v : H`. -/
theorem existsUnique_equiv_of_isCoercive {a : H →L[ℝ] H →L[ℝ] ℝ} (ha : IsCoercive a) :
    ∃! A : H ≃L[ℝ] H, ∀ u v : H, a u v = ⟪A u, v⟫_ℝ := by
  refine ⟨ha.continuousLinearEquivOfBilin,
    fun u v ↦ (ha.continuousLinearEquivOfBilin_apply u v).symm, ?_⟩
  intro B hB
  exact DFunLike.ext B ha.continuousLinearEquivOfBilin fun u ↦
    ha.unique_continuousLinearEquivOfBilin fun v ↦ (hB u v).symm

/-- For represented forcing `L = InnerProductSpace.toDual ℝ H f`, the Lax–Milgram solution equals
`A⁻¹ f` where `A = ha.continuousLinearEquivOfBilin`. -/
theorem laxMilgram_solution_eq_equiv_symm {a : H →L[ℝ] H →L[ℝ] ℝ} (ha : IsCoercive a) (f : H) :
    ha.solutionOfFunctional (InnerProductSpace.toDual ℝ H f) =
      ha.continuousLinearEquivOfBilin.symm f := by
  rw [ha.solutionOfFunctional_toDual, ha.solutionOfInner_def]

/-- The Lax–Milgram operator `ha.continuousLinearEquivOfBilin` is self-adjoint if and only if the
bilinear form `a` is symmetric. -/
theorem isSelfAdjoint_equiv_iff_symm {a : H →L[ℝ] H →L[ℝ] ℝ} (ha : IsCoercive a) :
    IsSelfAdjoint (ha.continuousLinearEquivOfBilin : H →L[ℝ] H) ↔
      ∀ u v : H, a u v = a v u := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  refine ⟨fun hSA u v ↦ ?_, fun hSymm u v ↦ ?_⟩
  · have h : ⟪ha.continuousLinearEquivOfBilin u, v⟫_ℝ =
        ⟪u, ha.continuousLinearEquivOfBilin v⟫_ℝ := hSA u v
    rw [ha.continuousLinearEquivOfBilin_apply,
      real_inner_comm (ha.continuousLinearEquivOfBilin v) u,
      ha.continuousLinearEquivOfBilin_apply] at h
    exact h
  · change ⟪ha.continuousLinearEquivOfBilin u, v⟫_ℝ =
      ⟪u, ha.continuousLinearEquivOfBilin v⟫_ℝ
    rw [ha.continuousLinearEquivOfBilin_apply,
      real_inner_comm (ha.continuousLinearEquivOfBilin v) u,
      ha.continuousLinearEquivOfBilin_apply]
    exact hSymm u v

end LaxMilgram

/-! ### Part 3: Stampacchia's Variational Inequality Theorem -/

section Stampacchia

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Stampacchia's theorem on closed convex subsets of a real Hilbert space: for any nonempty closed
convex set `K : Set H`, coercive continuous bilinear form `a`, and `f : H`, there exists a unique
`v ∈ K` such that `⟪f, u - v⟫_ℝ ≤ a v (u - v)` for all `u ∈ K`. -/
theorem stampacchia_existsUnique {K : Set H} (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) {a : H →L[ℝ] H →L[ℝ] ℝ} (ha : IsCoercive a) (f : H) :
    ∃! v : H, v ∈ K ∧ ∀ u ∈ K, ⟪f, u - v⟫_ℝ ≤ a v (u - v) := by
  have ⟨c, hc, hcoer⟩ := ha
  let A : H →L[ℝ] H := (ha.continuousLinearEquivOfBilin : H →L[ℝ] H)
  let G : H → H := fun x ↦ A x - f
  let L : ℝ := max c ‖A‖
  have hL : c ≤ L := le_max_left c ‖A‖
  have hstrong : GameTheory.IsStronglyMonotoneOperatorOn K c G := by
    intro x _ y _
    have hdiff : G x - G y = A (x - y) := by
      dsimp only [G]
      rw [sub_sub_sub_cancel_right, ← map_sub]
    rw [hdiff]
    calc
      c * ‖x - y‖ ^ 2 = c * ‖x - y‖ * ‖x - y‖ := by ring
      _ ≤ a (x - y) (x - y) := hcoer (x - y)
      _ = ⟪A (x - y), x - y⟫_ℝ := (ha.continuousLinearEquivOfBilin_apply (x - y) (x - y)).symm
  have hlip : ∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ L * ‖x - y‖ := by
    intro x _ y _
    have hdiff : G x - G y = A (x - y) := by
      dsimp only [G]
      rw [sub_sub_sub_cancel_right, ← map_sub]
    rw [hdiff]
    exact (A.le_opNorm (x - y)).trans
      (mul_le_mul_of_nonneg_right (le_max_right c ‖A‖) (norm_nonneg (x - y)))
  have hex := GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
    hne hcl.isComplete hconv hc hL hstrong hlip
  have hequiv : ∀ v : H, GameTheory.IsVariationalInequalitySol K G v ↔
      (v ∈ K ∧ ∀ u ∈ K, ⟪f, u - v⟫_ℝ ≤ a v (u - v)) := by
    intro v
    rw [GameTheory.isVariationalInequalitySol_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun u _ ↦ ?_
    dsimp only [G]
    rw [inner_sub_left, show ⟪A v, u - v⟫_ℝ = a v (u - v) from
      ha.continuousLinearEquivOfBilin_apply v (u - v), sub_nonneg]
  simpa only [hequiv] using hex

/-- Symmetric variational characterization of Stampacchia solutions on a convex subset `K`: when `a`
is symmetric and coercive, `w ∈ K` minimizes `a.dirichletEnergy (toDual ℝ H f)` over `K` if and
only if `w ∈ K` solves the variational inequality `⟪f, u - w⟫_ℝ ≤ a w (u - w)` for all `u ∈ K`. -/
theorem stampacchia_min_iff_vi {K : Set H} (hconv : Convex ℝ K) {a : H →L[ℝ] H →L[ℝ] ℝ}
    (ha : IsCoercive a) (hSymm : ∀ u w : H, a u w = a w u) (f w : H) :
    (w ∈ K ∧ ∀ u ∈ K,
      a.dirichletEnergy (InnerProductSpace.toDual ℝ H f) w ≤
        a.dirichletEnergy (InnerProductSpace.toDual ℝ H f) u) ↔
      (w ∈ K ∧ ∀ u ∈ K, ⟪f, u - w⟫_ℝ ≤ a w (u - w)) := by
  let J : H → ℝ := a.dirichletEnergy (InnerProductSpace.toDual ℝ H f)
  have hinc : ∀ u : H, J u - J w =
      (a w (u - w) - ⟪f, u - w⟫_ℝ) + (1 / 2 : ℝ) * a (u - w) (u - w) := by
    intro u
    let z : H := u - w
    have hu : u = w + z := (add_sub_cancel w u).symm
    have hsym : a z w = a w z := hSymm z w
    have h1 : J u = (1 / 2 : ℝ) * a (w + z) (w + z) - ⟪f, w + z⟫_ℝ := by
      rw [← hu]
      exact dirichletEnergy_toDual_eq a f u
    have h2 : J w = (1 / 2 : ℝ) * a w w - ⟪f, w⟫_ℝ := dirichletEnergy_toDual_eq a f w
    have hsub : u - w = z := rfl
    rw [h1, h2, hsub]
    simp only [map_add, add_apply, inner_add_right]
    linarith
  refine and_congr_right fun hwK ↦ ⟨fun hmin u huK ↦ ?_, fun hvi u huK ↦ ?_⟩
  · by_contra hlt
    push Not at hlt
    set δ : ℝ := ⟪f, u - w⟫_ℝ - a w (u - w)
    have hδ : 0 < δ := sub_pos.mpr hlt
    set M : ℝ := (1 / 2 : ℝ) * a (u - w) (u - w)
    have hM : 0 ≤ M := by
      dsimp only [M]
      linarith [ha.apply_self_nonneg (u - w)]
    have hden : 0 < 2 * (M + 1) := by linarith
    set t : ℝ := min (1 / 2) (δ / (2 * (M + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ hden)
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_le_div : t ≤ δ / (2 * (M + 1)) := min_le_right _ _
    let u_t : H := (1 - t) • w + t • u
    have hut_mem : u_t ∈ K := hconv hwK huK (by linarith) ht_pos.le (by ring)
    have hut_sub : u_t - w = t • (u - w) := by
      dsimp only [u_t]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hJ_nonneg : 0 ≤ J u_t - J w := sub_nonneg.mpr (hmin u_t hut_mem)
    rw [hinc u_t, hut_sub, map_smul, map_smul, map_smul, smul_apply,
      inner_smul_right, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hJ_nonneg
    have hquad : t * a w (u - w) - t * ⟪f, u - w⟫_ℝ + (1 / 2 : ℝ) * (t * (t * a (u - w) (u - w))) =
        t * (-δ + M * t) := by
      dsimp only [δ, M]
      ring
    rw [hquad] at hJ_nonneg
    have hnegδ : 0 ≤ -δ + M * t := nonneg_of_mul_nonneg_right hJ_nonneg ht_pos
    have hMt : M * t ≤ δ / 2 := by
      calc
        M * t ≤ (M + 1) * t := by nlinarith [ht_pos.le]
        _ ≤ (M + 1) * (δ / (2 * (M + 1))) :=
          mul_le_mul_of_nonneg_left ht_le_div (by linarith)
        _ = δ / 2 := by
          have hne : M + 1 ≠ 0 := by linarith
          field_simp
    linarith
  · have h1 : 0 ≤ a w (u - w) - ⟪f, u - w⟫_ℝ := sub_nonneg.mpr (hvi u huK)
    have h2 : 0 ≤ a (u - w) (u - w) := ha.apply_self_nonneg (u - w)
    have h3 := hinc u
    dsimp only [J] at h3
    linarith

/-- Symmetric Stampacchia energy minimization: for a nonempty closed convex subset `K : Set H`,
symmetric coercive bilinear form `a`, and `f : H`, there exists a unique `v ∈ K` attaining the
minimum of `a.dirichletEnergy (toDual ℝ H f)` over `K`. -/
theorem stampacchia_existsUnique_isLeast {K : Set H} (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) {a : H →L[ℝ] H →L[ℝ] ℝ} (ha : IsCoercive a)
    (hSymm : ∀ u w : H, a u w = a w u) (f : H) :
    ∃! v : H, v ∈ K ∧
      IsLeast (a.dirichletEnergy (InnerProductSpace.toDual ℝ H f) '' K)
        (a.dirichletEnergy (InnerProductSpace.toDual ℝ H f) v) := by
  let J : H → ℝ := a.dirichletEnergy (InnerProductSpace.toDual ℝ H f)
  have hequiv : ∀ v : H, (v ∈ K ∧ IsLeast (J '' K) (J v)) ↔
      (v ∈ K ∧ ∀ u ∈ K, ⟪f, u - v⟫_ℝ ≤ a v (u - v)) := by
    intro v
    rw [← stampacchia_min_iff_vi hconv ha hSymm f v]
    refine and_congr_right fun hvK ↦ ⟨fun hleast u huK ↦ hleast.2 ⟨u, huK, rfl⟩, fun hmin ↦ ?_⟩
    refine ⟨⟨v, hvK, rfl⟩, ?_⟩
    rintro _ ⟨u, huK, rfl⟩
    exact hmin u huK
  convert stampacchia_existsUnique hne hcl hconv ha f using 2
  exact hequiv _

end Stampacchia

section StampacchiaSubspace

/-- On any linear subspace `W : Submodule ℝ E`, the Stampacchia variational inequality
`⟪f, u - v⟫_ℝ ≤ a v (u - v)` for all `u ∈ W` is equivalent to the linear variational equation
`a v u = ⟪f, u⟫_ℝ` for all `u ∈ W`. -/
theorem stampacchia_subspace_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : Submodule ℝ E) (a : E →L[ℝ] E →L[ℝ] ℝ) (f v : E) :
    (v ∈ (W : Set E) ∧ ∀ u ∈ W, ⟪f, u - v⟫_ℝ ≤ a v (u - v)) ↔
      (v ∈ W ∧ ∀ u ∈ W, a v u = ⟪f, u⟫_ℝ) := by
  refine and_congr_right fun hvW ↦ ⟨fun hvi u huW ↦ ?_, fun heq u huW ↦ ?_⟩
  · have hpos : ⟪f, u⟫_ℝ ≤ a v u := by
      have h := hvi (u + v) (W.add_mem huW hvW)
      rwa [add_sub_cancel_right] at h
    have hneg : a v u ≤ ⟪f, u⟫_ℝ := by
      have h := hvi (-u + v) (W.add_mem (W.neg_mem huW) hvW)
      rw [add_sub_cancel_right, inner_neg_right, map_neg] at h
      linarith
    exact le_antisymm hneg hpos
  · rw [heq (u - v) (W.sub_mem huW hvW)]

end StampacchiaSubspace

/-! ### Part 4: Coercive Operators, Compressed Subspace Inverses, and Sharpness Counterexamples -/

section CoerciveOperators

/-- A bounded linear operator `A : E →L[ℝ] E` on a real inner product space is coercive if there
exists `c > 0` such that `c * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ` for all `u : E`. -/
@[expose] def IsCoerciveOperator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) : Prop :=
  ∃ c > 0, ∀ u : E, c * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ

/-- Definitional unfolding of `IsCoerciveOperator`. -/
theorem isCoerciveOperator_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) :
    IsCoerciveOperator A = (∃ c > 0, ∀ u : E, c * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ) :=
  rfl

/-- Logical equivalence unfolding `IsCoerciveOperator`. -/
@[simp, grind =]
theorem isCoerciveOperator_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : E →L[ℝ] E} :
    IsCoerciveOperator A ↔ ∃ c > 0, ∀ u : E, c * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ :=
  Iff.rfl

/-- The continuous bilinear form `(u, v) ↦ ⟪A u, v⟫_ℝ` associated with a continuous linear operator
`A : E →L[ℝ] E`. -/
@[expose] def innerBilin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (innerSL ℝ).comp A

/-- Definitional unfolding of `innerBilin`. -/
theorem innerBilin_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) :
    innerBilin A = (innerSL ℝ).comp A :=
  rfl

/-- Pointwise evaluation of `innerBilin`: `innerBilin A u v = ⟪A u, v⟫_ℝ`. -/
@[simp, grind =]
theorem innerBilin_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) (u v : E) :
    innerBilin A u v = ⟪A u, v⟫_ℝ :=
  rfl

/-- Every `IsCoerciveOperator` induces a coercive continuous bilinear form `innerBilin A`. -/
theorem IsCoerciveOperator.isCoercive_innerBilin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A : E →L[ℝ] E} (hA : IsCoerciveOperator A) :
    IsCoercive (innerBilin A) := by
  obtain ⟨c, hc, hcoer⟩ := hA
  refine ⟨c, hc, fun u ↦ ?_⟩
  calc
    c * ‖u‖ * ‖u‖ = c * ‖u‖ ^ 2 := by ring
    _ ≤ ⟪A u, u⟫_ℝ := hcoer u
    _ = innerBilin A u u := rfl

/-- The quadratic operator energy functional `J(u) = (1 / 2) * ⟪A u, u⟫_ℝ - ⟪f, u⟫_ℝ` associated
with `A : E →L[ℝ] E` and `f : E`. -/
@[expose] def operatorEnergy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) (f u : E) : ℝ :=
  (1 / 2 : ℝ) * ⟪A u, u⟫_ℝ - ⟪f, u⟫_ℝ

/-- Definitional unfolding of `operatorEnergy`. -/
theorem operatorEnergy_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) (f u : E) :
    operatorEnergy A f u = (1 / 2 : ℝ) * ⟪A u, u⟫_ℝ - ⟪f, u⟫_ℝ :=
  rfl

/-- Pointwise evaluation of `operatorEnergy`. -/
@[simp, grind =]
theorem operatorEnergy_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) (f u : E) :
    operatorEnergy A f u = (1 / 2 : ℝ) * ⟪A u, u⟫_ℝ - ⟪f, u⟫_ℝ :=
  rfl

/-- On a complete real Hilbert space, `operatorEnergy A f` coincides with the Dirichlet energy of
`innerBilin A` and `InnerProductSpace.toDual ℝ H f`. -/
theorem operatorEnergy_eq_dirichletEnergy {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : H →L[ℝ] H) (f u : H) :
    operatorEnergy A f u =
      (innerBilin A).dirichletEnergy (InnerProductSpace.toDual ℝ H f) u := by
  simp [ContinuousLinearMap.dirichletEnergy_def]

end CoerciveOperators

section SubspaceAndCompression

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Subspace variational well-posedness for a coercive operator: for `hA : IsCoerciveOperator A`, a
closed subspace `K : Submodule ℝ H`, and `f : H`, there exists a unique `v ∈ K` such that
`⟪A v, u⟫_ℝ = ⟪f, u⟫_ℝ` for all `u ∈ K`. -/
theorem existsUnique_subspace_inner_eq {A : H →L[ℝ] H} (hA : IsCoerciveOperator A)
    (K : Submodule ℝ H) (hcl : IsClosed (K : Set H)) (f : H) :
    ∃! v : H, v ∈ K ∧ ∀ u ∈ K, ⟪A v, u⟫_ℝ = ⟪f, u⟫_ℝ := by
  have : CompleteSpace K := hcl.completeSpace_coe
  simpa only [innerBilin_apply, InnerProductSpace.toDual_apply_apply] using
    hA.isCoercive_innerBilin.existsUnique_mem_forall_eq K (InnerProductSpace.toDual ℝ H f)

/-- Symmetric subspace energy minimization equivalence: when `A` is coercive and self-adjoint and
`K` is a closed subspace of `H`, `w ∈ K` minimizes `operatorEnergy A f` on `K` if and only if
`⟪A w, u⟫_ℝ = ⟪f, u⟫_ℝ` for all `u ∈ K`. -/
theorem subspace_min_operatorEnergy_iff {A : H →L[ℝ] H} (hA : IsCoerciveOperator A)
    (hSA : IsSelfAdjoint A) (K : Submodule ℝ H) (hcl : IsClosed (K : Set H)) (f w : H) :
    (w ∈ K ∧ ∀ u ∈ K, operatorEnergy A f w ≤ operatorEnergy A f u) ↔
      (w ∈ K ∧ ∀ u ∈ K, ⟪A w, u⟫_ℝ = ⟪f, u⟫_ℝ) := by
  have : CompleteSpace K := hcl.completeSpace_coe
  have hSymm : ∀ x y : H, innerBilin A x y = innerBilin A y x := by
    intro x y
    have h1 : ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hSA x y
    change ⟪A x, y⟫_ℝ = ⟪A y, x⟫_ℝ
    rw [h1, real_inner_comm]
  let ℓ : StrongDual ℝ H := InnerProductSpace.toDual ℝ H f
  let v_K : K := hA.isCoercive_innerBilin.galerkinSolution K ℓ
  simp_rw [operatorEnergy_eq_dirichletEnergy]
  refine and_congr_right fun hwK ↦ ⟨fun hmin ↦ ?_, fun heq u huK ↦ ?_⟩
  · have hle : (innerBilin A).dirichletEnergy ℓ w ≤ (innerBilin A).dirichletEnergy ℓ v_K :=
      hmin v_K v_K.2
    have hge : (innerBilin A).dirichletEnergy ℓ v_K ≤ (innerBilin A).dirichletEnergy ℓ w :=
      hA.isCoercive_innerBilin.dirichletEnergy_galerkinSolution_le K hSymm ℓ hwK
    have hw_eq : w = (v_K : H) :=
      (hA.isCoercive_innerBilin.dirichletEnergy_eq_galerkinSolution_iff K hSymm ℓ hwK).mp
        (le_antisymm hle hge)
    intro u huK
    rw [hw_eq]
    have hgal : innerBilin A (v_K : H) u = InnerProductSpace.toDual ℝ H f u :=
      hA.isCoercive_innerBilin.apply_galerkinSolution_eq K ℓ huK
    simpa only [innerBilin_apply, InnerProductSpace.toDual_apply_apply] using hgal
  · have hw_sub : (⟨w, hwK⟩ : K) = v_K :=
      hA.isCoercive_innerBilin.eq_galerkinSolution K fun u huK ↦ by
        change innerBilin A w u = InnerProductSpace.toDual ℝ H f u
        rw [innerBilin_apply, InnerProductSpace.toDual_apply_apply]
        exact heq u huK
    have hw_eq : w = (v_K : H) := congrArg Subtype.val hw_sub
    rw [hw_eq]
    exact hA.isCoercive_innerBilin.dirichletEnergy_galerkinSolution_le K hSymm ℓ huK

/-- Existence and uniqueness of the subspace minimizer of `operatorEnergy A f` for a self-adjoint
coercive operator `A` on a closed subspace `K`. -/
theorem existsUnique_subspace_isLeast_operatorEnergy {A : H →L[ℝ] H} (hA : IsCoerciveOperator A)
    (hSA : IsSelfAdjoint A) (K : Submodule ℝ H) (hcl : IsClosed (K : Set H)) (f : H) :
    ∃! v : H, v ∈ K ∧ IsLeast (operatorEnergy A f '' (K : Set H)) (operatorEnergy A f v) := by
  have hequiv : ∀ v : H,
      (v ∈ K ∧ IsLeast (operatorEnergy A f '' (K : Set H)) (operatorEnergy A f v)) ↔
        (v ∈ K ∧ ∀ u ∈ K, ⟪A v, u⟫_ℝ = ⟪f, u⟫_ℝ) := by
    intro v
    rw [← subspace_min_operatorEnergy_iff hA hSA K hcl f v]
    refine and_congr_right fun hvK ↦ ⟨fun hleast u huK ↦ hleast.2 ⟨u, huK, rfl⟩, fun hmin ↦ ?_⟩
    refine ⟨⟨v, hvK, rfl⟩, ?_⟩
    rintro _ ⟨u, huK, rfl⟩
    exact hmin u huK
  convert existsUnique_subspace_inner_eq hA K hcl f using 2
  exact hequiv _

private lemma starProjection_apply_eq_self_of_mem_range {P : H →L[ℝ] H} (hP : IsStarProjection P)
    {u : H} (hu : u ∈ LinearMap.range P.toLinearMap) : P u = u := by
  obtain ⟨z, rfl⟩ := hu
  exact ContinuousLinearMap.ext_iff.mp hP.isIdempotentElem z

private lemma starProjection_inner_eq {P : H →L[ℝ] H} (hP : IsStarProjection P) (u v : H) :
    ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ :=
  hP.isSelfAdjoint.isSymmetric u v

private lemma isClosed_range_of_isStarProjection {P : H →L[ℝ] H} (hP : IsStarProjection P) :
    IsClosed (LinearMap.range P.toLinearMap : Set H) := by
  have hset : (LinearMap.range P.toLinearMap : Set H) = {x : H | P x = x} := by
    ext x
    exact ⟨starProjection_apply_eq_self_of_mem_range hP, fun hx ↦ ⟨x, hx⟩⟩
  rw [hset]
  exact isClosed_eq P.continuous continuous_id

/-- For an orthogonal projection `P : H →L[ℝ] H` (`IsStarProjection P`) and a coercive operator
`A : H →L[ℝ] H`, the compressed operator `x ↦ P (A x)` restricts to a continuous linear equivalence
`LinearMap.range P.toLinearMap ≃L[ℝ] LinearMap.range P.toLinearMap`. -/
@[expose] def compressedOperatorEquiv {P A : H →L[ℝ] H} (hP : IsStarProjection P)
    (hA : IsCoerciveOperator A) :
    LinearMap.range P.toLinearMap ≃L[ℝ] LinearMap.range P.toLinearMap :=
  let R : Submodule ℝ H := LinearMap.range P.toLinearMap
  let hMem : ∀ {u : H}, u ∈ R → P u = u := by
    rintro u ⟨z, rfl⟩
    exact ContinuousLinearMap.ext_iff.mp hP.isIdempotentElem z
  let hClosed : IsClosed (R : Set H) := by
    have hset : (R : Set H) = {x : H | P x = x} := by
      ext x
      exact ⟨hMem, fun hx ↦ ⟨x, hx⟩⟩
    rw [hset]
    exact isClosed_eq P.continuous continuous_id
  let _ : CompleteSpace R := hClosed.completeSpace_coe
  let T : R →L[ℝ] R :=
    (P.comp (A.comp R.subtypeL)).codRestrict R
      (fun x ↦ LinearMap.mem_range_self P.toLinearMap (A x.1))
  let hBR : IsCoercive ((innerBilin A).bilinearComp R.subtypeL R.subtypeL) :=
    hA.isCoercive_innerBilin.restrictSubmodule R
  let e : R ≃L[ℝ] R := hBR.continuousLinearEquivOfBilin
  have hTe : ∀ x : R, T x = e x := fun x ↦
    hBR.unique_continuousLinearEquivOfBilin fun y ↦ by
      have hsym : ⟪P (A x.1), y.1⟫_ℝ = ⟪A x.1, P y.1⟫_ℝ :=
        hP.isSelfAdjoint.isSymmetric (A x.1) y.1
      change ⟪P (A x.1), y.1⟫_ℝ = ⟪A x.1, y.1⟫_ℝ
      rw [hsym, hMem y.2]
  { toLinearEquiv :=
      { toLinearMap := T.toLinearMap
        invFun := e.symm
        left_inv := fun x ↦ by
          change e.symm (T x) = x
          rw [hTe x, e.symm_apply_apply]
        right_inv := fun y ↦ by
          change T (e.symm y) = y
          rw [hTe (e.symm y), e.apply_symm_apply] }
    continuous_toFun := T.continuous
    continuous_invFun := e.symm.continuous }

/-- Evaluating `compressedOperatorEquiv hP hA` at `x : LinearMap.range P.toLinearMap` gives
`P (A x.1)` in `H`. -/
@[simp, grind =]
theorem coe_compressedOperatorEquiv_apply {P A : H →L[ℝ] H} (hP : IsStarProjection P)
    (hA : IsCoerciveOperator A) (x : LinearMap.range P.toLinearMap) :
    (compressedOperatorEquiv hP hA x : H) = P (A x.1) :=
  rfl

/-- Applying `P ∘ A` to `v = (compressedOperatorEquiv hP hA).symm ⟨P f, _⟩` recovers `P f`. -/
@[simp, grind =]
theorem apply_compressedOperatorEquiv_symm_eq {P A : H →L[ℝ] H} (hP : IsStarProjection P)
    (hA : IsCoerciveOperator A) (f : H) :
    P (A ((compressedOperatorEquiv hP hA).symm
      ⟨P f, LinearMap.mem_range_self P.toLinearMap f⟩ : H)) = P f := by
  let pf : LinearMap.range P.toLinearMap := ⟨P f, LinearMap.mem_range_self P.toLinearMap f⟩
  have h := (compressedOperatorEquiv hP hA).apply_symm_apply pf
  exact congrArg Subtype.val h

/-- For an orthogonal projection `P` and coercive operator `A`, the compressed-operator inverse
applied to `P f` gives the unique solution `v ∈ LinearMap.range P.toLinearMap` of
`⟪A v, u⟫_ℝ = ⟪f, u⟫_ℝ` for all `u ∈ LinearMap.range P.toLinearMap`. -/
theorem compressedOperatorEquiv_symm_eq_subspace_sol {P A : H →L[ℝ] H} (hP : IsStarProjection P)
    (hA : IsCoerciveOperator A) (f : H) :
    let v : H :=
      ((compressedOperatorEquiv hP hA).symm
        ⟨P f, LinearMap.mem_range_self P.toLinearMap f⟩ : H)
    (v ∈ LinearMap.range P.toLinearMap ∧
      ∀ u ∈ LinearMap.range P.toLinearMap, ⟪A v, u⟫_ℝ = ⟪f, u⟫_ℝ) ∧
      ∀ w : H,
        (w ∈ LinearMap.range P.toLinearMap ∧
          ∀ u ∈ LinearMap.range P.toLinearMap, ⟪A w, u⟫_ℝ = ⟪f, u⟫_ℝ) ↔ w = v := by
  let pf : LinearMap.range P.toLinearMap := ⟨P f, LinearMap.mem_range_self P.toLinearMap f⟩
  let vR : LinearMap.range P.toLinearMap := (compressedOperatorEquiv hP hA).symm pf
  have hv_sol : (vR : H) ∈ LinearMap.range P.toLinearMap ∧
      ∀ u ∈ LinearMap.range P.toLinearMap, ⟪A vR.1, u⟫_ℝ = ⟪f, u⟫_ℝ := by
    refine ⟨vR.2, fun u hu ↦ ?_⟩
    have hPu : P u = u := starProjection_apply_eq_self_of_mem_range hP hu
    calc
      ⟪A vR.1, u⟫_ℝ = ⟪A vR.1, P u⟫_ℝ := by rw [hPu]
      _ = ⟪P (A vR.1), u⟫_ℝ := (starProjection_inner_eq hP (A vR.1) u).symm
      _ = ⟪P f, u⟫_ℝ := by rw [apply_compressedOperatorEquiv_symm_eq hP hA f]
      _ = ⟪f, P u⟫_ℝ := starProjection_inner_eq hP f u
      _ = ⟪f, u⟫_ℝ := by rw [hPu]
  refine ⟨hv_sol, fun w ↦ ⟨fun ⟨hw, hw_eq⟩ ↦ ?_, ?_⟩⟩
  · let wR : LinearMap.range P.toLinearMap := ⟨w, hw⟩
    suffices hweq : wR = vR from congrArg Subtype.val hweq
    rw [show vR = (compressedOperatorEquiv hP hA).symm pf from rfl,
      ContinuousLinearEquiv.eq_symm_apply]
    refine ext_inner_right ℝ fun y ↦ ?_
    change ⟪P (A w), y.1⟫_ℝ = ⟪P f, y.1⟫_ℝ
    have hPy : P y.1 = y.1 := starProjection_apply_eq_self_of_mem_range hP y.2
    rw [starProjection_inner_eq hP (A w) y.1, starProjection_inner_eq hP f y.1, hPy]
    exact hw_eq y.1 y.2
  · rintro rfl
    exact hv_sol

/-- When `A` is coercive and self-adjoint and `P` is an orthogonal projection, an element `w : H`
belongs to `LinearMap.range P.toLinearMap` and minimizes `operatorEnergy A f` over
`LinearMap.range P.toLinearMap` if and only if
`w = (compressedOperatorEquiv hP hA).symm ⟨P f, _⟩`. -/
theorem compressedOperatorEquiv_symm_min_iff {P A : H →L[ℝ] H} (hP : IsStarProjection P)
    (hA : IsCoerciveOperator A) (hSA : IsSelfAdjoint A) (f w : H) :
    (w ∈ LinearMap.range P.toLinearMap ∧
      ∀ u ∈ LinearMap.range P.toLinearMap, operatorEnergy A f w ≤ operatorEnergy A f u) ↔
      w = ((compressedOperatorEquiv hP hA).symm
        ⟨P f, LinearMap.mem_range_self P.toLinearMap f⟩ : H) := by
  rw [subspace_min_operatorEnergy_iff hA hSA (LinearMap.range P.toLinearMap)
    (isClosed_range_of_isStarProjection hP) f w]
  exact (compressedOperatorEquiv_symm_eq_subspace_sol hP hA f).2 w

/-- Orthogonal-projection wrapper on a closed submodule `K : Submodule ℝ H`
`[K.HasOrthogonalProjection]`: the compressed operator `x ↦ K.starProjection (A x)` is a continuous
linear equivalence `K ≃L[ℝ] K`. -/
@[expose] def subspaceCompressedEquiv (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    {A : H →L[ℝ] H} (hA : IsCoerciveOperator A) : K ≃L[ℝ] K :=
  let hP : IsStarProjection K.starProjection := isStarProjection_starProjection
  let heq : LinearMap.range K.starProjection.toLinearMap = K := K.range_starProjection
  let eRange : LinearMap.range K.starProjection.toLinearMap ≃L[ℝ] K :=
    { toLinearEquiv := LinearEquiv.ofEq _ _ heq
      continuous_toFun := continuous_id.subtype_map fun _ hx ↦ heq ▸ hx
      continuous_invFun := continuous_id.subtype_map fun _ hx ↦ heq.symm ▸ hx }
  eRange.symm.trans ((compressedOperatorEquiv hP hA).trans eRange)

/-- Evaluating `subspaceCompressedEquiv K hA` at `x : K` gives `K.starProjection (A x.1)` in
`H`. -/
@[simp, grind =]
theorem coe_subspaceCompressedEquiv_apply (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    {A : H →L[ℝ] H} (hA : IsCoerciveOperator A) (x : K) :
    (subspaceCompressedEquiv K hA x : H) = K.starProjection (A x.1) :=
  rfl

/-- Subspace variational characterization of `(subspaceCompressedEquiv K hA).symm` applied to
`K.starProjection f`. -/
theorem subspaceCompressedEquiv_symm_eq_sol (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    {A : H →L[ℝ] H} (hA : IsCoerciveOperator A) (f : H) :
    let v : H :=
      ((subspaceCompressedEquiv K hA).symm
        ⟨K.starProjection f, K.starProjection_apply_mem f⟩ : H)
    (v ∈ K ∧ ∀ u ∈ K, ⟪A v, u⟫_ℝ = ⟪f, u⟫_ℝ) ∧
      ∀ w : H, (w ∈ K ∧ ∀ u ∈ K, ⟪A w, u⟫_ℝ = ⟪f, u⟫_ℝ) ↔ w = v := by
  have hP : IsStarProjection K.starProjection := isStarProjection_starProjection
  have heq : LinearMap.range K.starProjection.toLinearMap = K := K.range_starProjection
  have hv_eq : ((subspaceCompressedEquiv K hA).symm
      ⟨K.starProjection f, K.starProjection_apply_mem f⟩ : H) =
      ((compressedOperatorEquiv hP hA).symm
        ⟨K.starProjection f, LinearMap.mem_range_self K.starProjection.toLinearMap f⟩ : H) := by
    rfl
  simpa only [hv_eq, heq] using compressedOperatorEquiv_symm_eq_subspace_sol hP hA f

/-- Energy minimization characterization of `(subspaceCompressedEquiv K hA).symm` applied to
`K.starProjection f` when `A` is coercive and self-adjoint. -/
theorem subspaceCompressedEquiv_symm_min_iff (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    {A : H →L[ℝ] H} (hA : IsCoerciveOperator A) (hSA : IsSelfAdjoint A) (f w : H) :
    (w ∈ K ∧ ∀ u ∈ K, operatorEnergy A f w ≤ operatorEnergy A f u) ↔
      w = ((subspaceCompressedEquiv K hA).symm
        ⟨K.starProjection f, K.starProjection_apply_mem f⟩ : H) := by
  have hP : IsStarProjection K.starProjection := isStarProjection_starProjection
  have heq : LinearMap.range K.starProjection.toLinearMap = K := K.range_starProjection
  have hv_eq : ((subspaceCompressedEquiv K hA).symm
      ⟨K.starProjection f, K.starProjection_apply_mem f⟩ : H) =
      ((compressedOperatorEquiv hP hA).symm
        ⟨K.starProjection f, LinearMap.mem_range_self K.starProjection.toLinearMap f⟩ : H) := by
    rfl
  simpa only [hv_eq, heq] using compressedOperatorEquiv_symm_min_iff hP hA hSA f w

end SubspaceAndCompression

section CorollaryCounterexamples

private def planarSwapLIE : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![x 1, x 0]
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' c x := by
    ext i
    fin_cases i <;> simp
  invFun x := WithLp.toLp 2 ![x 1, x 0]
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> simp
  norm_map' x := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, add_comm]

private lemma planar_inner_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- On `EuclideanSpace ℝ (Fin 2)`, the self-adjoint continuous linear equivalence
`A(x₀, x₁) = (x₁, x₀)` and the nontrivial closed coordinate subspace `K = ℝ ∙ e₀` show that without
coercivity, the restricted variational equation `⟪A v, u⟫_ℝ = ⟪f, u⟫_ℝ` on `K` can fail both
existence (with `operatorEnergy` unbounded below on `K`) and uniqueness, and the compressed operator
`P A P` vanishes identically. -/
theorem exists_selfAdjoint_equiv_not_subspace_invertible :
    ∃ (A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
      (K : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      IsSelfAdjoint (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ∧
      ((K : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧ K ≠ ⊥) ∧
      (∃ f : EuclideanSpace ℝ (Fin 2),
        (¬ ∃ v ∈ K, ∀ u ∈ K, ⟪A v, u⟫_ℝ = ⟪f, u⟫_ℝ) ∧
        ¬ BddBelow (operatorEnergy (A : _ →L[ℝ] _) f '' (K : Set _))) ∧
      (∃ v₁ ∈ K, ∃ v₂ ∈ K, v₁ ≠ v₂ ∧
        (∀ u ∈ K, ⟪A v₁, u⟫_ℝ = 0) ∧ (∀ u ∈ K, ⟪A v₂, u⟫_ℝ = 0)) ∧
      K.starProjection.comp ((A : _ →L[ℝ] _).comp K.starProjection) = 0 := by
  let A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    planarSwapLIE.toContinuousLinearEquiv
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e₀
  have he₀_zero : e₀ 0 = 1 := by simp [e₀]
  have he₀_one : e₀ 1 = 0 := by simp [e₀]
  have hmem_one : ∀ w ∈ K, w 1 = 0 := by
    intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    simp [he₀_one]
  have hA_apply : ∀ x : EuclideanSpace ℝ (Fin 2), (A x) 0 = x 1 ∧ (A x) 1 = x 0 := by
    intro x
    exact ⟨rfl, rfl⟩
  have hK_ortho : ∀ v ∈ K, ∀ u ∈ K, ⟪A v, u⟫_ℝ = 0 := by
    intro v hv u hu
    rw [planar_inner_eq, (hA_apply v).1, (hA_apply v).2, hmem_one v hv, hmem_one u hu]
    ring
  refine ⟨A, K, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ
    rw [planar_inner_eq, planar_inner_eq, (hA_apply x).1, (hA_apply x).2,
      (hA_apply y).1, (hA_apply y).2]
    ring
  · refine ⟨⟨0, K.zero_mem⟩, fun hbot ↦ ?_⟩
    have he₀_mem : e₀ ∈ K := Submodule.mem_span_singleton_self e₀
    rw [hbot, Submodule.mem_bot] at he₀_mem
    have : e₀ 0 = 0 := by simp [he₀_mem]
    linarith
  · refine ⟨e₀, ?_, ?_⟩
    · rintro ⟨v, hvK, hv_eq⟩
      have h0 : ⟪A v, e₀⟫_ℝ = 0 := hK_ortho v hvK e₀ (Submodule.mem_span_singleton_self e₀)
      have h1 : ⟪e₀, e₀⟫_ℝ = 1 := by
        rw [planar_inner_eq, he₀_zero, he₀_one]
        ring
      have h2 := hv_eq e₀ (Submodule.mem_span_singleton_self e₀)
      linarith
    · rintro ⟨b, hb⟩
      let u_t : EuclideanSpace ℝ (Fin 2) := (-b + 1) • e₀
      have hut_mem : u_t ∈ K := Submodule.smul_mem K (-b + 1) (Submodule.mem_span_singleton_self e₀)
      have hJ : operatorEnergy (A : _ →L[ℝ] _) e₀ u_t = b - 1 := by
        rw [operatorEnergy_apply, ContinuousLinearEquiv.coe_coe,
          hK_ortho u_t hut_mem u_t hut_mem, planar_inner_eq]
        simp only [u_t, PiLp.smul_apply, smul_eq_mul, he₀_zero, he₀_one]
        ring
      have hble : b ≤ operatorEnergy (A : _ →L[ℝ] _) e₀ u_t := hb ⟨u_t, hut_mem, rfl⟩
      linarith
  · refine ⟨0, K.zero_mem, e₀, Submodule.mem_span_singleton_self e₀, ?_,
      hK_ortho 0 K.zero_mem, hK_ortho e₀ (Submodule.mem_span_singleton_self e₀)⟩
    intro h0e
    have : e₀ 0 = 0 := by simp [← h0e]
    linarith
  · refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
    have hsymK : ∀ u v : EuclideanSpace ℝ (Fin 2),
        ⟪K.starProjection u, v⟫_ℝ = ⟪u, K.starProjection v⟫_ℝ :=
      (isSelfAdjoint_starProjection K).isSymmetric
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, zero_apply]
    rw [hsymK (A (K.starProjection x)) y, inner_zero_left]
    exact hK_ortho (K.starProjection x) (K.starProjection_apply_mem x)
      (K.starProjection y) (K.starProjection_apply_mem y)

private def planarRotScaleLE : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![x 0 - x 1, x 0 + x 1]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring
  invFun y := WithLp.toLp 2 ![(1 / 2 : ℝ) * (y 0 + y 1), (1 / 2 : ℝ) * (y 1 - y 0)]
  left_inv x := by
    ext i
    fin_cases i <;> simp <;> ring
  right_inv y := by
    ext i
    fin_cases i <;> simp <;> ring

/-- On `EuclideanSpace ℝ (Fin 2)`, the coercive non-self-adjoint continuous linear equivalence
`A(x₀, x₁) = (x₀ - x₁, x₀ + x₁)` satisfies `operatorEnergy A f f < operatorEnergy A f (A.symm f)`
for `f = e₀`, showing that self-adjointness is required for `A⁻¹ f` to minimize `operatorEnergy`. -/
theorem exists_coercive_equiv_not_min_operatorEnergy :
    ∃ (A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
      (f : EuclideanSpace ℝ (Fin 2)),
      IsCoerciveOperator (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ∧
      ∃ u : EuclideanSpace ℝ (Fin 2),
        operatorEnergy (A : _ →L[ℝ] _) f u <
          operatorEnergy (A : _ →L[ℝ] _) f (A.symm f) := by
  let A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    planarRotScaleLE.toContinuousLinearEquiv
  let f : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hdiag : ∀ x : EuclideanSpace ℝ (Fin 2), ⟪A x, x⟫_ℝ = x 0 ^ 2 + x 1 ^ 2 := by
    intro x
    rw [planar_inner_eq]
    change (x 0 - x 1) * x 0 + (x 0 + x 1) * x 1 = x 0 ^ 2 + x 1 ^ 2
    ring
  refine ⟨A, f, ?_, f, ?_⟩
  · refine ⟨1, one_pos, fun x ↦ ?_⟩
    rw [ContinuousLinearEquiv.coe_coe, hdiag x, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
  · have hf0 : f 0 = 1 := by simp [f]
    have hf1 : f 1 = 0 := by simp [f]
    have hsymm0 : (A.symm f) 0 = 1 / 2 := by
      change (1 / 2 : ℝ) * (f 0 + f 1) = 1 / 2
      rw [hf0, hf1]
      ring
    have hsymm1 : (A.symm f) 1 = -(1 / 2 : ℝ) := by
      change (1 / 2 : ℝ) * (f 1 - f 0) = -(1 / 2 : ℝ)
      rw [hf0, hf1]
      ring
    have hJf : operatorEnergy (A : _ →L[ℝ] _) f f = -(1 / 2 : ℝ) := by
      rw [operatorEnergy_apply, ContinuousLinearEquiv.coe_coe, hdiag f, planar_inner_eq, hf0, hf1]
      ring
    have hJinv : operatorEnergy (A : _ →L[ℝ] _) f (A.symm f) = -(1 / 4 : ℝ) := by
      rw [operatorEnergy_apply, ContinuousLinearEquiv.coe_coe, hdiag (A.symm f),
        planar_inner_eq, hf0, hf1, hsymm0, hsymm1]
      ring
    linarith

end CorollaryCounterexamples

/-! ### Part 5: Radial-Sphere Infimum Decomposition and Sharpness Counterexamples -/

section RadialSphereInfimum

/-- Infimum of a real-valued functional `F : E → ℝ` over the sphere `{y : E | ‖y‖ = r}` of radius
`r`. -/
@[expose] def sphereInf {E : Type*} [NormedAddCommGroup E] (F : E → ℝ) (r : ℝ) : ℝ :=
  sInf (F '' {y : E | ‖y‖ = r})

/-- Definitional unfolding of `sphereInf`. -/
theorem sphereInf_def {E : Type*} [NormedAddCommGroup E] (F : E → ℝ) (r : ℝ) :
    sphereInf F r = sInf (F '' {y : E | ‖y‖ = r}) :=
  rfl

/-- Every positive-radius sphere `{y : E | ‖y‖ = r}` (`r > 0`) in a nontrivial real normed space is
nonempty. -/
theorem sphere_nonempty_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {r : ℝ} (hr : 0 < r) :
    ({y : E | ‖y‖ = r}).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨(r / ‖v‖) • v, ?_⟩
  rw [Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hv_pos),
    div_mul_cancel₀ r hv_pos.ne']

/-- Every nonnegative-radius sphere `{y : E | ‖y‖ = r}` (`0 ≤ r`) in a nontrivial real normed space
is nonempty. -/
theorem sphere_nonempty_of_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {r : ℝ} (hr : 0 ≤ r) :
    ({y : E | ‖y‖ = r}).Nonempty := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · exact ⟨0, norm_zero⟩
  · exact sphere_nonempty_of_pos hr_pos

/-- If `F` attains a global lower bound at `x₀`, then its image on any sphere `{y : E | ‖y‖ = r}` is
bounded below. -/
theorem bddBelow_image_sphere_of_min {E : Type*} [NormedAddCommGroup E] {F : E → ℝ} {x₀ : E}
    (hmin : ∀ x : E, F x₀ ≤ F x) (r : ℝ) :
    BddBelow (F '' {y : E | ‖y‖ = r}) := by
  refine ⟨F x₀, ?_⟩
  rintro _ ⟨y, -, rfl⟩
  exact hmin y

/-- In a nontrivial real normed space, a global minimum `F x₀` bounds `sphereInf F r` from below for
every `0 ≤ r`. -/
theorem le_sphereInf_of_min_of_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {F : E → ℝ} {x₀ : E} (hmin : ∀ x : E, F x₀ ≤ F x) {r : ℝ} (hr : 0 ≤ r) :
    F x₀ ≤ sphereInf F r := by
  refine le_csInf ((sphere_nonempty_of_nonneg hr).image F) ?_
  rintro _ ⟨y, -, rfl⟩
  exact hmin y

/-- In a nontrivial real normed space, if `F` attains its global minimum at `x₀`, then
`sphereInf F '' Set.Ioi 0` is bounded below. -/
theorem bddBelow_image_pos_sphereInf_of_min {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {F : E → ℝ} {x₀ : E} (hmin : ∀ x : E, F x₀ ≤ F x) :
    BddBelow (sphereInf F '' Set.Ioi 0) := by
  refine ⟨F x₀, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  exact le_sphereInf_of_min_of_nonneg hmin (Set.mem_Ioi.mp hr).le

/-- Radial-sphere infimum decomposition over positive radii `r > 0`: on a nontrivial real normed
space, if `F : E → ℝ` attains its global minimum at `x₀` and either `ContinuousAt F 0` or `x₀ ≠ 0`,
then `F x₀ = sInf (sphereInf F '' Set.Ioi 0)`. -/
theorem min_eq_sInf_pos_sphereInf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {F : E → ℝ} {x₀ : E} (hmin : ∀ x : E, F x₀ ≤ F x)
    (hcont : ContinuousAt F 0 ∨ x₀ ≠ 0) :
    F x₀ = sInf (sphereInf F '' Set.Ioi 0) := by
  refine le_antisymm ?_ ?_
  · refine le_csInf (Set.nonempty_Ioi.image (sphereInf F)) ?_
    rintro _ ⟨r, hr, rfl⟩
    exact le_sphereInf_of_min_of_nonneg hmin (Set.mem_Ioi.mp hr).le
  · rcases eq_or_ne x₀ 0 with rfl | hx₀
    · have hcont0 : ContinuousAt F 0 := hcont.resolve_right (not_not.mpr rfl)
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont0 ε hε
      let r : ℝ := δ / 2
      have hr : 0 < r := half_pos hδ
      obtain ⟨y, hy⟩ := sphere_nonempty_of_pos (E := E) hr
      have hy_norm : ‖y‖ = r := hy
      have hy_dist : dist y 0 < δ := by
        rw [dist_zero_right, hy_norm]
        dsimp only [r]
        linarith
      have hFy : F y < F 0 + ε := by
        have hd := hball hy_dist
        rw [Real.dist_eq, abs_lt] at hd
        linarith
      have h1 : sInf (sphereInf F '' Set.Ioi 0) ≤ sphereInf F r :=
        csInf_le (bddBelow_image_pos_sphereInf_of_min hmin) ⟨r, hr, rfl⟩
      have h2 : sphereInf F r ≤ F y :=
        csInf_le (bddBelow_image_sphere_of_min hmin r) ⟨y, hy, rfl⟩
      linarith
    · have hr₀ : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
      have h1 : sInf (sphereInf F '' Set.Ioi 0) ≤ sphereInf F ‖x₀‖ :=
        csInf_le (bddBelow_image_pos_sphereInf_of_min hmin) ⟨‖x₀‖, hr₀, rfl⟩
      have h2 : sphereInf F ‖x₀‖ ≤ F x₀ :=
        csInf_le (bddBelow_image_sphere_of_min hmin ‖x₀‖) ⟨x₀, rfl, rfl⟩
      exact h1.trans h2

/-- Radial-sphere infimum decomposition over positive radii `r > 0` for a continuous functional
attaining its global minimum at `x₀`. -/
theorem min_eq_sInf_pos_sphereInf_of_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {F : E → ℝ} {x₀ : E} (hF : Continuous F)
    (hmin : ∀ x : E, F x₀ ≤ F x) :
    F x₀ = sInf (sphereInf F '' Set.Ioi 0) :=
  min_eq_sInf_pos_sphereInf hmin (Or.inl hF.continuousAt)

/-- Radial-sphere infimum decomposition over all nonnegative radii `r ≥ 0` (`Set.Ici 0`), holding
without any continuity assumption on `F`. -/
theorem min_eq_sInf_nonneg_sphereInf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {F : E → ℝ} {x₀ : E} (hmin : ∀ x : E, F x₀ ≤ F x) :
    F x₀ = sInf (sphereInf F '' Set.Ici 0) := by
  have hbdd : BddBelow (sphereInf F '' Set.Ici 0) := by
    refine ⟨F x₀, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact le_sphereInf_of_min_of_nonneg hmin (Set.mem_Ici.mp hr)
  refine le_antisymm ?_ ?_
  · refine le_csInf (Set.nonempty_Ici.image (sphereInf F)) ?_
    rintro _ ⟨r, hr, rfl⟩
    exact le_sphereInf_of_min_of_nonneg hmin (Set.mem_Ici.mp hr)
  · have h1 : sInf (sphereInf F '' Set.Ici 0) ≤ sphereInf F ‖x₀‖ :=
      csInf_le hbdd ⟨‖x₀‖, norm_nonneg x₀, rfl⟩
    have h2 : sphereInf F ‖x₀‖ ≤ F x₀ :=
      csInf_le (bddBelow_image_sphere_of_min hmin ‖x₀‖) ⟨x₀, rfl, rfl⟩
    exact h1.trans h2

end RadialSphereInfimum

section SphereInfCounterexamples

/-- On `EuclideanSpace ℝ (Fin 2)`, the discontinuous indicator functional sending `0` to `0` and
every nonzero vector to `1` attains its global minimum `0` at `0` and attains minimum `1` on every
positive-radius sphere, so `sInf (sphereInf F '' Set.Ioi 0) = 1 ≠ 0 = F 0`. -/
theorem exists_min_ne_sInf_pos_sphereInf :
    ∃ F : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ x, F 0 ≤ F x) ∧
      (∀ r > 0, IsLeast (F '' {y : EuclideanSpace ℝ (Fin 2) | ‖y‖ = r}) 1) ∧
      sInf (sphereInf F '' Set.Ioi 0) = 1 ∧
      F 0 ≠ sInf (sphereInf F '' Set.Ioi 0) := by
  classical
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ if x = 0 then 0 else 1
  have hF0 : F 0 = 0 := by simp [F]
  have hmin : ∀ x, F 0 ≤ F x := by
    intro x
    rw [hF0]
    dsimp only [F]
    split_ifs <;> norm_num
  have hleast : ∀ r > 0, IsLeast (F '' {y : EuclideanSpace ℝ (Fin 2) | ‖y‖ = r}) 1 := by
    intro r hr
    obtain ⟨y₀, hy₀⟩ := sphere_nonempty_of_pos (E := EuclideanSpace ℝ (Fin 2)) hr
    have hy₀_ne : y₀ ≠ 0 := by
      intro h0
      rw [h0, Set.mem_ofPred_eq, norm_zero] at hy₀
      linarith
    refine ⟨⟨y₀, hy₀, by simp [F, hy₀_ne]⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hy_ne : y ≠ 0 := by
      intro h0
      rw [h0, Set.mem_ofPred_eq, norm_zero] at hy
      linarith
    simp [F, hy_ne]
  have hsphere : ∀ r > 0, sphereInf F r = 1 := by
    intro r hr
    obtain ⟨hmem, hlb⟩ := hleast r hr
    exact le_antisymm (csInf_le ⟨1, hlb⟩ hmem) (le_csInf ⟨1, hmem⟩ hlb)
  have hsInf : sInf (sphereInf F '' Set.Ioi 0) = 1 := by
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨1, ?_⟩ ⟨1, Set.mem_Ioi.mpr one_pos, hsphere 1 one_pos⟩
      rintro _ ⟨r, hr, rfl⟩
      rw [hsphere r (Set.mem_Ioi.mp hr)]
    · refine le_csInf (Set.nonempty_Ioi.image (sphereInf F)) ?_
      rintro _ ⟨r, hr, rfl⟩
      rw [hsphere r (Set.mem_Ioi.mp hr)]
  refine ⟨F, hmin, hleast, hsInf, ?_⟩
  rw [hF0, hsInf]
  norm_num

private def frameWeight (n : ℕ) : ℝ :=
  1 + 1 / ((n : ℝ) + 1)

private lemma frameWeight_gt_one (n : ℕ) : 1 < frameWeight n := by
  dsimp only [frameWeight]
  have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
  linarith

private lemma frameWeight_le_two (n : ℕ) : frameWeight n ≤ 2 := by
  dsimp only [frameWeight]
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  linarith

private lemma frameWeight_mul_memℓp (y : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun n ↦ frameWeight n * y n) 2 := by
  refine Memℓp.mono' (lp.memℓp ((2 : ℝ) • y)) fun n ↦ ?_
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul,
    Real.norm_of_nonneg (by linarith [frameWeight_gt_one n]),
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_right (frameWeight_le_two n) (norm_nonneg (y n))

private def diagFrameOp : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ ⟨fun n ↦ frameWeight n * y n, frameWeight_mul_memℓp y⟩
      map_add' := fun x y ↦ by
        ext n
        change frameWeight n * (x n + y n) = frameWeight n * x n + frameWeight n * y n
        ring
      map_smul' := fun c x ↦ by
        ext n
        change frameWeight n * (c * x n) = c * (frameWeight n * x n)
        ring }
    2
    fun y ↦ by
      have hmono : ‖(⟨fun n ↦ frameWeight n * y n, frameWeight_mul_memℓp y⟩ :
          lp (fun _ : ℕ ↦ ℝ) 2)‖ ≤ ‖(2 : ℝ) • y‖ := by
        refine lp.norm_mono (by norm_num) fun n ↦ ?_
        change ‖frameWeight n * y n‖ ≤ ‖((2 : ℝ) • y) n‖
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul,
          Real.norm_of_nonneg (by linarith [frameWeight_gt_one n]),
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_right (frameWeight_le_two n) (norm_nonneg (y n))
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      simpa only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using hmono

private lemma diagFrameOp_apply (y : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    (diagFrameOp y) n = (1 + 1 / ((n : ℝ) + 1)) * y n :=
  rfl

/-- On `lp (fun _ : ℕ ↦ ℝ) 2`, the continuous frame-type quadratic functional
`F y = (1 / 2) * ∑' n, (1 + 1 / (n + 1)) * (y n) ^ 2` attains its global minimum `0` at `0` and has
unit-sphere infimum `sphereInf F 1 = 1 / 2`, yet no unit vector `y` satisfies `F y ≤ 1 / 2`. -/
theorem exists_frame_quadratic_sphere_no_min :
    ∃ F : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ,
      (∀ y : lp (fun _ : ℕ ↦ ℝ) 2,
        F y = (1 / 2 : ℝ) * ∑' n : ℕ, (1 + 1 / ((n : ℝ) + 1)) * (y n) ^ 2) ∧
      (∀ y, F 0 ≤ F y) ∧
      Continuous F ∧
      sphereInf F 1 = 1 / 2 ∧
      ¬ ∃ y : lp (fun _ : ℕ ↦ ℝ) 2, ‖y‖ = 1 ∧ F y ≤ 1 / 2 := by
  let F : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ :=
    fun y ↦ (1 / 2 : ℝ) * ∑' n : ℕ, (1 + 1 / ((n : ℝ) + 1)) * (y n) ^ 2
  have hF_inner : ∀ y : lp (fun _ : ℕ ↦ ℝ) 2, F y = (1 / 2 : ℝ) * ⟪diagFrameOp y, y⟫_ℝ := by
    intro y
    dsimp only [F]
    rw [lp.inner_eq_tsum]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [diagFrameOp_apply]
    change (1 + 1 / ((n : ℝ) + 1)) * (y n) ^ 2 = y n * ((1 + 1 / ((n : ℝ) + 1)) * y n)
    ring
  have hF0 : F 0 = 0 := by
    rw [hF_inner, map_zero, inner_zero_left, mul_zero]
  have hmin : ∀ y, F 0 ≤ F y := by
    intro y
    rw [hF0]
    refine mul_nonneg (by norm_num) (tsum_nonneg fun n ↦ ?_)
    have hw : 0 ≤ 1 + 1 / ((n : ℝ) + 1) := by positivity
    exact mul_nonneg hw (sq_nonneg (y n))
  have hcont : Continuous F := by
    have heq : F = fun y : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (1 / 2 : ℝ) * ⟪diagFrameOp y, y⟫_ℝ :=
      funext hF_inner
    rw [heq]
    exact continuous_const.mul
      (Continuous.inner (α := lp (fun _ : ℕ ↦ ℝ) 2) diagFrameOp.continuous continuous_id)
  have hstrict : ∀ y : lp (fun _ : ℕ ↦ ℝ) 2, ‖y‖ = 1 → (1 / 2 : ℝ) < F y := by
    intro y hy
    have hy_ne : y ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hy
      norm_num at hy
    have hex_k : ∃ k : ℕ, y k ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hy_ne
      ext n
      exact hall n
    obtain ⟨k, hk⟩ := hex_k
    have hsum_wy : Summable (fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 1)) * (y n) ^ 2) := by
      have hs := lp.summable_inner (𝕜 := ℝ) (diagFrameOp y) y
      refine hs.congr fun n ↦ ?_
      rw [diagFrameOp_apply]
      change y n * ((1 + 1 / ((n : ℝ) + 1)) * y n) = (1 + 1 / ((n : ℝ) + 1)) * (y n) ^ 2
      ring
    have hsum_y : Summable (fun n : ℕ ↦ (y n) ^ 2) := by
      have hs := lp.summable_inner (𝕜 := ℝ) y y
      refine hs.congr fun n ↦ ?_
      change y n * y n = (y n) ^ 2
      ring
    have hnorm_tsum : ∑' n : ℕ, (y n) ^ 2 = 1 := by
      have h1 : ⟪y, y⟫_ℝ = ‖y‖ ^ 2 := real_inner_self_eq_norm_sq y
      rw [hy, one_pow, lp.inner_eq_tsum] at h1
      rw [← h1]
      refine tsum_congr fun n ↦ ?_
      change (y n) ^ 2 = y n * y n
      ring
    have hsum_diff : Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * (y n) ^ 2) := by
      refine (hsum_wy.sub hsum_y).congr fun n ↦ ?_
      ring
    have hpos_k : 0 < (1 / ((k : ℝ) + 1)) * (y k) ^ 2 :=
      mul_pos (by positivity) (sq_pos_of_ne_zero hk)
    have hle_diff : (1 / ((k : ℝ) + 1)) * (y k) ^ 2 ≤
        ∑' n : ℕ, (1 / ((n : ℝ) + 1)) * (y n) ^ 2 :=
      hsum_diff.le_tsum k fun n _ ↦ mul_nonneg (by positivity) (sq_nonneg (y n))
    have hsplit : (∑' n : ℕ, (1 + 1 / ((n : ℝ) + 1)) * (y n) ^ 2) -
        ∑' n : ℕ, (y n) ^ 2 = ∑' n : ℕ, (1 / ((n : ℝ) + 1)) * (y n) ^ 2 := by
      rw [← hsum_wy.tsum_sub hsum_y]
      refine tsum_congr fun n ↦ ?_
      ring
    have hgt1 : 1 < ∑' n : ℕ, (1 + 1 / ((n : ℝ) + 1)) * (y n) ^ 2 := by linarith
    dsimp only [F]
    linarith
  have he_norm : ∀ k : ℕ, ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)‖ = 1 := by
    intro k
    rw [lp.norm_single (by norm_num)]
    exact norm_one
  have hsphere : sphereInf F 1 = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / (2 * ε))
      let ek : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 k (1 : ℝ)
      have hek_norm : ‖ek‖ = 1 := he_norm k
      have hek_F : F ek = 1 / 2 + 1 / (2 * ((k : ℝ) + 1)) := by
        rw [hF_inner, lp.inner_single_right, RCLike.inner_apply, conj_trivial, one_mul,
          diagFrameOp_apply]
        have hek_k : ek k = 1 := by simp [ek]
        rw [hek_k]
        field_simp
      have hle_ek : sphereInf F 1 ≤ F ek :=
        csInf_le (bddBelow_image_sphere_of_min hmin 1) ⟨ek, hek_norm, rfl⟩
      have hbound : 1 / (2 * ((k : ℝ) + 1)) < ε := by
        have hk_pos : 0 < 2 * ((k : ℝ) + 1) := by positivity
        rw [div_lt_iff₀ hk_pos]
        have hk' : 1 < 2 * ε * (k : ℝ) := by
          have h2ε : 0 < 2 * ε := by positivity
          rwa [div_lt_iff₀ h2ε, mul_comm] at hk
        nlinarith
      linarith
    · refine le_csInf ⟨F (lp.single 2 0 (1 : ℝ)), ⟨lp.single 2 0 (1 : ℝ), he_norm 0, rfl⟩⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      exact (hstrict y hy).le
  refine ⟨F, fun _ ↦ rfl, hmin, hcont, hsphere, ?_⟩
  rintro ⟨y, hy, hle⟩
  linarith [hstrict y hy]

end SphereInfCounterexamples

end Papers.arxiv_2212_01102
