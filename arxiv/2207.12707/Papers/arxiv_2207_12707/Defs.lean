module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Sonntag, Sebastian Peitz, "Fast
   Multiobjective Gradient Methods with Nesterov Acceleration via Inertial Gradient-like
   Systems", arXiv:2207.12707, https://arxiv.org/abs/2207.12707. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DifferentialInclusion
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import PaperLib.Optimization.Multiobjective.MeritFunction
public import PaperLib.Optimization.Multiobjective.Simplicial
public import PaperLib.Optimization.Multiobjective.SteepestDescent
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shared Definitions and Convex Projection Lemmas for Inertial Multiobjective Gradient Systems

This module establishes the shared problem carriers, dynamical-system and algorithm definitions,
smoothness and convex-optimality relations, and Appendix A convex-projection lemmas for the
formalization of inertial and Nesterov-accelerated multiobjective gradient methods on real Hilbert
spaces under standard Lean axioms.

## Main definitions and results

* `Papers.arxiv_2207_12707.metricProj_add_singleton`, `metricProj_sub_singleton`,
  `metricProj_smul`: translation and positive-scaling equivariance of `Optimization.metricProj`.
* `Papers.arxiv_2207_12707.argMinInner`, `eq_metricProj_add_singleton_zero_iff`,
  `neg_smul_add_eq_metricProj_add_singleton_zero_iff`: linear minimization over convex sets and the
  two inverse convex-projection characterizations of Appendix A.
* `Papers.arxiv_2207_12707.unitSimplex`, `gradHull`, `objSublevelSet`, `componentSublevelSet`,
  `isLocallyEfficient_iff_isEfficient_of_convex`,
  `isLocallyWeaklyEfficient_iff_isWeaklyEfficient_of_convex`, `mopMerit`, `HasLipschitzGradOn`,
  `HasBoundedSetLipschitzGrad`: unconstrained multiobjective problem setup, smooth convex optimality
  equivalence, Tanabe–Fukuda–Yamashita merit function specialization, and local descent inequality
  on convex sets.
* `Papers.arxiv_2207_12707.imogSecondComp`, `imogSetValuedMap`, `IsDISolutionOn`, `IsDISolution`,
  `IsCPSolution`, `IsClassicalCPSolution`, `imogEnergy`: continuous-time first-order differential
  inclusion and Cauchy problem formulations for the inertial multiobjective system.
* `Papers.arxiv_2207_12707.inertialSeq`, `IsInertialMOGSeq`, `discreteInertialEnergy`,
  `accGradAuxY`, `accGradSeq`, `IsAccMOGSeq`, `accGradEnergy`, `sigmaSeq`,
  `IsAccMOGWithoutQPSeq`, `SatisfiesBacktrackCond`: discrete inertial, Nesterov-accelerated,
  subproblem-free, and backtracking multiobjective gradient schemes.

## Source correspondence

* Appendix A, Lemma A.1 and Lemma A.2 in
  `paper_arXiv.tex` (`arXiv:2207.12707`).
* Section 2 in `paper_arXiv.tex`.
* Sections 3 and 4 in
  `paper_arXiv.tex`.
* Sections 5, 6, and 7 in
  `paper_arXiv.tex`.
-/

public section

namespace Papers.arxiv_2207_12707

open MeasureTheory Filter Set
open scoped Pointwise InnerProductSpace Topology

/-! ### Appendix A: Convex projection lemmas -/

section ConvexProjection

private lemma isClosed_add_singleton {H : Type*} [NormedAddCommGroup H] {C : Set H}
    (hcl : IsClosed C) (ξ : H) : IsClosed (C + {ξ}) := by
  have heq : C + ({ξ} : Set H) = (fun y : H ↦ y - ξ) ⁻¹' C := by
    ext y; simp only [Set.add_singleton, Set.mem_image, Set.mem_preimage]
    exact ⟨by rintro ⟨z, hz, rfl⟩; simpa using hz, fun hy ↦ ⟨y - ξ, hy, sub_add_cancel y ξ⟩⟩
  exact heq ▸ hcl.preimage (continuous_id.sub continuous_const)

private lemma isClosed_smul_pos {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {C : Set H}
    (hcl : IsClosed C) {c : ℝ} (hc : 0 < c) : IsClosed (c • C) := by
  have hc0 : c ≠ 0 := hc.ne'
  have heq : c • C = (fun y : H ↦ c⁻¹ • y) ⁻¹' C := by
    ext y; simp only [Set.mem_smul_set, Set.mem_preimage]
    exact ⟨by rintro ⟨z, hz, rfl⟩; rwa [inv_smul_smul₀ hc0],
      fun hy ↦ ⟨c⁻¹ • y, hy, smul_inv_smul₀ hc0 y⟩⟩
  exact heq ▸ hcl.preimage (continuous_const.smul continuous_id)

section CompleteInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Translation equivariance of `Optimization.metricProj` along `C + {ξ}` on a nonempty closed
convex subset `C` of a real Hilbert space. -/
theorem metricProj_add_singleton {C : Set H} (hne : C.Nonempty) (hcl : IsClosed C)
    (hconv : Convex ℝ C) (ξ x : H) :
    Optimization.metricProj (C + {ξ}) x = Optimization.metricProj C (x - ξ) + ξ := by
  symm
  rw [Optimization.eq_metricProj_iff (hne.add (Set.singleton_nonempty ξ))
    (isClosed_add_singleton hcl ξ) (hconv.add (convex_singleton ξ))]
  refine ⟨Set.add_mem_add (Optimization.metricProj_mem hne hcl hconv (x - ξ)) rfl, fun y hy ↦ ?_⟩
  rcases Set.mem_add.mp hy with ⟨z, hz, w, hw, rfl⟩
  rw [Set.mem_singleton_iff.mp hw]
  have hsub1 : x - (Optimization.metricProj C (x - ξ) + ξ) =
      (x - ξ) - Optimization.metricProj C (x - ξ) := by abel
  have hsub2 : z + ξ - (Optimization.metricProj C (x - ξ) + ξ) =
      z - Optimization.metricProj C (x - ξ) := by abel
  rw [hsub1, hsub2]
  exact Optimization.inner_sub_metricProj_le_zero hne hcl hconv (x - ξ) hz

/-- Subtraction-shift equivariance of `Optimization.metricProj` along `C - {ξ}` on a nonempty
closed convex subset `C` of a real Hilbert space. -/
theorem metricProj_sub_singleton {C : Set H} (hne : C.Nonempty) (hcl : IsClosed C)
    (hconv : Convex ℝ C) (ξ x : H) :
    Optimization.metricProj (C - {ξ}) x = Optimization.metricProj C (x + ξ) - ξ := by
  have hsub : C - ({ξ} : Set H) = C + {-ξ} := by ext y; simp [sub_eq_add_neg]
  rw [hsub, metricProj_add_singleton hne hcl hconv (-ξ) x, sub_neg_eq_add, ← sub_eq_add_neg]

/-- Positive-scaling equivariance of `Optimization.metricProj` on a nonempty closed convex subset
`C` of a real Hilbert space. -/
theorem metricProj_smul {C : Set H} (hne : C.Nonempty) (hcl : IsClosed C) (hconv : Convex ℝ C)
    {c : ℝ} (hc : 0 < c) (x : H) :
    Optimization.metricProj (c • C) (c • x) = c • Optimization.metricProj C x := by
  symm
  rw [Optimization.eq_metricProj_iff hne.smul_set (isClosed_smul_pos hcl hc) (hconv.smul c)]
  refine ⟨Set.smul_mem_smul_set (Optimization.metricProj_mem hne hcl hconv x), fun y hy ↦ ?_⟩
  rcases Set.mem_smul_set.mp hy with ⟨z, hz, rfl⟩
  rw [← smul_sub, ← smul_sub, real_inner_smul_left, real_inner_smul_right]
  have hvi := Optimization.inner_sub_metricProj_le_zero hne hcl hconv x hz
  exact mul_nonpos_of_nonneg_of_nonpos hc.le (mul_nonpos_of_nonneg_of_nonpos hc.le hvi)

end CompleteInner

section ArgMinInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The set of minimizers of the linear functional `μ ↦ ⟪μ, η⟫_ℝ` over `C : Set H`. -/
def argMinInner (C : Set H) (η : H) : Set H := {μ ∈ C | ∀ x ∈ C, ⟪μ, η⟫_ℝ ≤ ⟪x, η⟫_ℝ}

/-- Definitional equality for `argMinInner`. -/
theorem argMinInner_def (C : Set H) (η : H) :
    argMinInner C η = {μ ∈ C | ∀ x ∈ C, ⟪μ, η⟫_ℝ ≤ ⟪x, η⟫_ℝ} := by rfl

/-- Membership characterization for `argMinInner`. -/
@[simp, grind =] theorem mem_argMinInner_iff {C : Set H} {η μ : H} :
    μ ∈ argMinInner C η ↔ μ ∈ C ∧ ∀ x ∈ C, ⟪μ, η⟫_ℝ ≤ ⟪x, η⟫_ℝ := by rfl

/-- `argMinInner C η` is convex whenever `C` is convex. -/
theorem convex_argMinInner {C : Set H} (hconv : Convex ℝ C) (η : H) :
    Convex ℝ (argMinInner C η) := by
  intro μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab
  refine ⟨hconv hμ₁.1 hμ₂.1 ha hb hab, fun x hx ↦ ?_⟩
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h1 := mul_le_mul_of_nonneg_left (hμ₁.2 x hx) ha
  have h2 := mul_le_mul_of_nonneg_left (hμ₂.2 x hx) hb
  linarith [show a * ⟪x, η⟫_ℝ + b * ⟪x, η⟫_ℝ = ⟪x, η⟫_ℝ by rw [← add_mul, hab, one_mul]]

/-- `argMinInner C η` is closed whenever `C` is closed. -/
theorem isClosed_argMinInner {C : Set H} (hcl : IsClosed C) (η : H) :
    IsClosed (argMinInner C η) := by
  have heq : argMinInner C η = C ∩ ⋂ x ∈ C, {μ : H | ⟪μ, η⟫_ℝ ≤ ⟪x, η⟫_ℝ} := by
    ext μ; simp [argMinInner_def]
  exact heq ▸ hcl.inter (isClosed_biInter fun x _ ↦
    isClosed_le (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const) continuous_const)

/-- `argMinInner C η` is compact whenever `C` is compact. -/
theorem isCompact_argMinInner {C : Set H} (hK : IsCompact C) (η : H) :
    IsCompact (argMinInner C η) :=
  hK.of_isClosed_subset (isClosed_argMinInner hK.isClosed η) fun _ h ↦ h.1

/-- On a nonempty compact set `C`, the linear functional `μ ↦ ⟪μ, η⟫_ℝ` attains its minimum. -/
theorem nonempty_argMinInner_of_isCompact {C : Set H} (hne : C.Nonempty) (hK : IsCompact C)
    (η : H) : (argMinInner C η).Nonempty := by
  obtain ⟨μ, hμC, hmin⟩ := hK.exists_isMinOn hne
    (Continuous.inner (𝕜 := ℝ) continuous_id (continuous_const (y := η))).continuousOn
  exact ⟨μ, hμC, fun x hx ↦ isMinOn_iff.mp hmin x hx⟩

end ArgMinInner

section InverseProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Characterization of `η = metricProj (C + {ξ}) 0` in terms of `η - ξ ∈ argMinInner C η` for
a nonempty closed convex set `C`. -/
theorem eq_metricProj_add_singleton_zero_iff_sub_mem {C : Set H} (hne : C.Nonempty)
    (hcl : IsClosed C) (hconv : Convex ℝ C) (η ξ : H) :
    η = Optimization.metricProj (C + {ξ}) 0 ↔ η - ξ ∈ argMinInner C η := by
  rw [metricProj_add_singleton hne hcl hconv ξ 0, zero_sub, ← sub_eq_iff_eq_add,
    Optimization.eq_metricProj_iff hne hcl hconv, mem_argMinInner_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  have hsub : -ξ - (η - ξ) = -η := by abel
  rw [hsub, inner_neg_left, inner_sub_right, neg_sub, sub_nonpos, real_inner_comm η (η - ξ),
    real_inner_comm η x]

/-- Closed-convex inverse projection characterization: `η = metricProj (C + {ξ}) 0` holds if and
only if `ξ = η - μ` for some `μ ∈ argMinInner C η`. -/
theorem eq_metricProj_add_singleton_zero_iff_of_isClosed {C : Set H} (hne : C.Nonempty)
    (hcl : IsClosed C) (hconv : Convex ℝ C) (η ξ : H) :
    η = Optimization.metricProj (C + {ξ}) 0 ↔ ∃ μ ∈ argMinInner C η, ξ = η - μ := by
  rw [eq_metricProj_add_singleton_zero_iff_sub_mem hne hcl hconv η ξ]
  exact ⟨fun h ↦ ⟨η - ξ, h, by abel⟩, by rintro ⟨μ, hμ, rfl⟩; simpa using hμ⟩

/-- Compact-convex inverse projection characterization: for a nonempty compact convex set `C`,
`η = metricProj (C + {ξ}) 0` holds if and only if `ξ = η - μ` for some `μ ∈ argMinInner C η`. -/
theorem eq_metricProj_add_singleton_zero_iff {C : Set H} (hne : C.Nonempty) (hK : IsCompact C)
    (hconv : Convex ℝ C) (η ξ : H) :
    η = Optimization.metricProj (C + {ξ}) 0 ↔ ∃ μ ∈ argMinInner C η, ξ = η - μ :=
  eq_metricProj_add_singleton_zero_iff_of_isClosed hne hK.isClosed hconv η ξ

/-- Explicit solution formula for `-a • (ξ + ν) = metricProj (C + {ξ}) 0` when `C` is nonempty,
closed, and convex and `0 < a`. -/
theorem neg_smul_add_eq_metricProj_add_singleton_zero_iff {C : Set H} (hne : C.Nonempty)
    (hcl : IsClosed C) (hconv : Convex ℝ C) {a : ℝ} (ha : 0 < a) (ν ξ : H) :
    -a • (ξ + ν) = Optimization.metricProj (C + {ξ}) 0 ↔
      ξ = -((1 / (1 + a)) • Optimization.metricProj C ν + (a / (1 + a)) • ν) := by
  have ha1 : 0 < 1 + a := by linarith
  have ha1_ne : 1 + a ≠ 0 := ha1.ne'
  rw [metricProj_add_singleton hne hcl hconv ξ 0, zero_sub, ← sub_eq_iff_eq_add]
  set q : H := -a • (ξ + ν) - ξ
  have hq_def : q = -((1 + a) • ξ + a • ν) := by simp only [q]; module
  have hν_sub : ν - q = (1 + a) • (ξ + ν) := by rw [hq_def]; module
  have hvi_equiv : q = Optimization.metricProj C (-ξ) ↔ q = Optimization.metricProj C ν := by
    rw [Optimization.eq_metricProj_iff hne hcl hconv, Optimization.eq_metricProj_iff hne hcl hconv]
    refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
    have hlhs : -ξ - q = a • (ξ + ν) := by simp only [q]; module
    rw [hlhs, hν_sub, real_inner_smul_left, real_inner_smul_left]
    exact ⟨fun h ↦ mul_nonpos_of_nonneg_of_nonpos ha1.le (nonpos_of_mul_nonpos_right h ha),
      fun h ↦ mul_nonpos_of_nonneg_of_nonpos ha.le (nonpos_of_mul_nonpos_right h ha1)⟩
  rw [hvi_equiv]
  constructor
  · intro hq
    have hsum : (1 + a) • ξ = -(Optimization.metricProj C ν + a • ν) := by
      have h1 : -((1 + a) • ξ + a • ν) = Optimization.metricProj C ν := hq_def ▸ hq
      calc (1 + a) • ξ = -(-((1 + a) • ξ + a • ν)) - a • ν := by abel
        _ = -Optimization.metricProj C ν - a • ν := by rw [h1]
        _ = -(Optimization.metricProj C ν + a • ν) := by abel
    calc ξ = (1 + a)⁻¹ • ((1 + a) • ξ) := by rw [inv_smul_smul₀ ha1_ne]
      _ = (1 + a)⁻¹ • -(Optimization.metricProj C ν + a • ν) := by rw [hsum]
      _ = -((1 / (1 + a)) • Optimization.metricProj C ν + (a / (1 + a)) • ν) := by
          rw [smul_neg, smul_add, smul_smul, one_div, div_eq_inv_mul]
  · intro hξ
    rw [hq_def, hξ]
    have hlin : (1 + a) • (-((1 / (1 + a)) • Optimization.metricProj C ν + (a / (1 + a)) • ν)) +
        a • ν = -Optimization.metricProj C ν := by
      rw [smul_neg, smul_add, smul_smul, smul_smul]
      have h1 : (1 + a) * (1 / (1 + a)) = 1 := by field_simp [ha1_ne]
      have h2 : (1 + a) * (a / (1 + a)) = a := by field_simp [ha1_ne]
      rw [h1, h2, one_smul]; abel
    rw [hlin, neg_neg]

/-- Unique solvability of `-a • (ξ + ν) = metricProj (C + {ξ}) 0` for a nonempty closed convex set
`C` and `0 < a`. -/
theorem existsUnique_neg_smul_add_eq_metricProj_add_singleton_zero {C : Set H} (hne : C.Nonempty)
    (hcl : IsClosed C) (hconv : Convex ℝ C) {a : ℝ} (ha : 0 < a) (ν : H) :
    ∃! ξ : H, -a • (ξ + ν) = Optimization.metricProj (C + {ξ}) 0 := by
  simp_rw [neg_smul_add_eq_metricProj_add_singleton_zero_iff hne hcl hconv ha ν]
  exact existsUnique_eq

end InverseProjection

end ConvexProjection

/-! ### Section 2: Problem `(MOP)`, unit simplex, gradient hull, optimality, and merit function -/

section ProblemMOP

section UnitSimplex

/-- The unit probability simplex `Δ = {w : ι → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}`. -/
def unitSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

/-- Definitional equality for `unitSimplex`. -/
theorem unitSimplex_def (ι : Type*) [Fintype ι] :
    unitSimplex ι = {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by rfl

/-- Membership characterization for `unitSimplex`. -/
@[simp, grind =] theorem mem_unitSimplex_iff {ι : Type*} [Fintype ι] {w : ι → ℝ} :
    w ∈ unitSimplex ι ↔ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 := by rfl

/-- Identification of `unitSimplex ι` with the weight vectors of `Convexity.StdSimplex ℝ ι`. -/
theorem unitSimplex_eq_range_weights (ι : Type*) [Fintype ι] :
    unitSimplex ι = Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights) := by
  ext w; rw [mem_unitSimplex_iff, Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]

/-- Identification of `unitSimplex (Fin m)` with `Multiobjective.stdSimplexSet m`. -/
theorem unitSimplex_fin_eq_stdSimplexSet (m : ℕ) :
    unitSimplex (Fin m) = Multiobjective.stdSimplexSet m := by
  ext w; simp [Multiobjective.mem_stdSimplexSet_iff]

/-- `unitSimplex ι` is convex. -/
theorem convex_unitSimplex (ι : Type*) [Fintype ι] : Convex ℝ (unitSimplex ι) :=
  unitSimplex_eq_range_weights ι ▸ Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ ι

/-- `unitSimplex ι` is compact. -/
theorem isCompact_unitSimplex (ι : Type*) [Fintype ι] : IsCompact (unitSimplex ι) :=
  unitSimplex_eq_range_weights ι ▸
    isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous

/-- `unitSimplex ι` is closed. -/
theorem isClosed_unitSimplex (ι : Type*) [Fintype ι] : IsClosed (unitSimplex ι) :=
  (isCompact_unitSimplex ι).isClosed

/-- `unitSimplex ι` is nonempty whenever `ι` is nonempty. -/
theorem nonempty_unitSimplex (ι : Type*) [Fintype ι] [Nonempty ι] :
    (unitSimplex ι).Nonempty := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨Pi.single i₀ (1 : ℝ), ⟨fun i ↦ by by_cases h : i = i₀ <;> simp [h], by simp⟩⟩

end UnitSimplex

section GradHull

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The convex hull `C(x) = conv {∇J_i(x) : i : ι}` of the component gradients at `x : H`. -/
noncomputable def gradHull (J : H → ι → ℝ) (x : H) : Set H :=
  convexHull ℝ (Set.range fun i ↦ gradient (fun y ↦ J y i) x)

/-- Unapplied definitional equality for `gradHull`. -/
theorem gradHull_def (J : H → ι → ℝ) :
    gradHull J = fun x ↦ convexHull ℝ (Set.range fun i ↦ gradient (fun y ↦ J y i) x) := by rfl

/-- Pointwise evaluation of `gradHull`. -/
@[grind =] theorem gradHull_apply (J : H → ι → ℝ) (x : H) :
    gradHull J x = convexHull ℝ (Set.range fun i ↦ gradient (fun y ↦ J y i) x) := by rfl

/-- Every coordinate gradient `∇J_i(x)` belongs to `gradHull J x`. -/
theorem gradient_mem_gradHull (J : H → ι → ℝ) (x : H) (i : ι) :
    gradient (fun y ↦ J y i) x ∈ gradHull J x := subset_convexHull ℝ _ ⟨i, rfl⟩

/-- `gradHull J x` is convex. -/
theorem convex_gradHull (J : H → ι → ℝ) (x : H) : Convex ℝ (gradHull J x) :=
  convex_convexHull ℝ _

/-- `gradHull J x` is nonempty when `ι` is nonempty. -/
theorem nonempty_gradHull [Nonempty ι] (J : H → ι → ℝ) (x : H) : (gradHull J x).Nonempty :=
  (Set.range_nonempty _).convexHull

/-- `gradHull J x` is compact when `ι` is finite. -/
theorem isCompact_gradHull [Finite ι] (J : H → ι → ℝ) (x : H) : IsCompact (gradHull J x) := by
  cases nonempty_fintype ι; exact Multiobjective.isCompact_convexHull_range _

/-- `gradHull J x` is closed when `ι` is finite. -/
theorem isClosed_gradHull [Finite ι] (J : H → ι → ℝ) (x : H) : IsClosed (gradHull J x) :=
  (isCompact_gradHull J x).isClosed

/-- Simplex representation of `gradHull J x` for finite `ι`. -/
theorem mem_gradHull_iff_simplex [Fintype ι] {J : H → ι → ℝ} {x g : H} :
    g ∈ gradHull J x ↔ ∃ α ∈ unitSimplex ι, g = ∑ i, α i • gradient (fun y ↦ J y i) x := by
  rw [gradHull_apply, Multiobjective.mem_convexHull_range_iff_simplex]
  exact ⟨fun ⟨α, h0, h1, hg⟩ ↦ ⟨α, ⟨h0, h1⟩, hg⟩, fun ⟨α, ⟨h0, h1⟩, hg⟩ ↦ ⟨α, h0, h1, hg⟩⟩

/-- `0 ∈ gradHull J x` is equivalent to `Multiobjective.IsParetoCritical J x`. -/
theorem zero_mem_gradHull_iff_isParetoCritical [Fintype ι] {J : H → ι → ℝ} {x : H} :
    (0 : H) ∈ gradHull J x ↔ Multiobjective.IsParetoCritical J x :=
  (Multiobjective.isParetoCritical_iff_mem_convexHull_gradient (J := J) (x := x)).symm

/-- `metricProj (gradHull J x) 0 = 0` is equivalent to `Multiobjective.IsParetoCritical J x`. -/
theorem metricProj_gradHull_zero_eq_zero_iff_isParetoCritical [Fintype ι] [Nonempty ι]
    {J : H → ι → ℝ} {x : H} :
    Optimization.metricProj (gradHull J x) 0 = 0 ↔ Multiobjective.IsParetoCritical J x :=
  (Optimization.metricProj_eq_self_iff (nonempty_gradHull J x) (isClosed_gradHull J x)
    (convex_gradHull J x)).trans zero_mem_gradHull_iff_isParetoCritical

end GradHull

section SublevelAndOptimality

/-- The joint objective sublevel set `{x | ∀ i, J x i ≤ J x₀ i}` relative to `x₀`. -/
def objSublevelSet {U ι : Type*} (J : U → ι → ℝ) (x₀ : U) : Set U := {x : U | ∀ i, J x i ≤ J x₀ i}

/-- Definitional equality for `objSublevelSet`. -/
theorem objSublevelSet_def {U ι : Type*} (J : U → ι → ℝ) (x₀ : U) :
    objSublevelSet J x₀ = {x : U | ∀ i, J x i ≤ J x₀ i} := by rfl

/-- Membership characterization for `objSublevelSet`. -/
@[simp, grind =] theorem mem_objSublevelSet_iff {U ι : Type*} {J : U → ι → ℝ} {x₀ x : U} :
    x ∈ objSublevelSet J x₀ ↔ ∀ i, J x i ≤ J x₀ i := by rfl

/-- Reflexivity `x₀ ∈ objSublevelSet J x₀`. -/
theorem self_mem_objSublevelSet {U ι : Type*} (J : U → ι → ℝ) (x₀ : U) :
    x₀ ∈ objSublevelSet J x₀ := fun _ ↦ le_rfl

/-- The `i`-th coordinate sublevel set `{x | J x i ≤ c}`. -/
def componentSublevelSet {U ι : Type*} (J : U → ι → ℝ) (i : ι) (c : ℝ) : Set U :=
  {x : U | J x i ≤ c}

/-- Definitional equality for `componentSublevelSet`. -/
theorem componentSublevelSet_def {U ι : Type*} (J : U → ι → ℝ) (i : ι) (c : ℝ) :
    componentSublevelSet J i c = {x : U | J x i ≤ c} := by rfl

/-- Membership characterization for `componentSublevelSet`. -/
@[simp, grind =] theorem mem_componentSublevelSet_iff {U ι : Type*} {J : U → ι → ℝ} {i : ι}
    {c : ℝ} {x : U} : x ∈ componentSublevelSet J i c ↔ J x i ≤ c := by rfl

/-- For unconstrained convex multiobjective problems, local Pareto optimality coincides with
global Pareto optimality. -/
theorem isLocallyEfficient_iff_isEfficient_of_convex {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {J : E → ι → ℝ} {x : E}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i)) :
    Multiobjective.IsLocallyEfficient Set.univ J x ↔ Multiobjective.IsEfficient Set.univ J x :=
  Multiobjective.isLocallyEfficient_iff_isEfficient_of_convex convex_univ hconv

/-- For unconstrained convex multiobjective problems, local weak Pareto optimality coincides with
global weak Pareto optimality. -/
theorem isLocallyWeaklyEfficient_iff_isWeaklyEfficient_of_convex {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {J : E → ι → ℝ} {x : E}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i)) :
    Multiobjective.IsLocallyWeaklyEfficient Set.univ J x ↔
      Multiobjective.IsWeaklyEfficient Set.univ J x :=
  Multiobjective.isLocallyWeaklyEfficient_iff_isWeaklyEfficient_of_convex convex_univ hconv

/-- In smooth convex unconstrained multiobjective optimization, the Pareto set `P`, weak Pareto
set `P_w`, and Pareto critical set `P_c` satisfy `P ⊆ P_w ∧ P_w = P_c`. -/
theorem paretoSet_subset_weakParetoSet_and_eq_paretoCriticalSet {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [Nonempty ι] {J : E → ι → ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hdiff : ∀ i, Differentiable ℝ (fun y ↦ J y i)) :
    Multiobjective.paretoSet Set.univ J ⊆ Multiobjective.weakParetoSet Set.univ J ∧
      Multiobjective.weakParetoSet Set.univ J = Multiobjective.paretoCriticalSet J :=
  ⟨Multiobjective.paretoSet_subset_weakParetoSet Set.univ J,
    Multiobjective.weakParetoSet_univ_eq_paretoCriticalSet_of_convex hconv hdiff⟩

end SublevelAndOptimality

section MeritFunction

/-- Unconstrained Tanabe–Fukuda–Yamashita merit function `u₀(x) = sup_{z} min_i (J x i - J z i)`. -/
noncomputable def mopMerit {U ι : Type*} [Fintype ι] [Nonempty ι] (J : U → ι → ℝ) (x : U) :
    EReal := Multiobjective.meritU0 Set.univ J x

/-- Unapplied definitional equality for `mopMerit`. -/
theorem mopMerit_def {U ι : Type*} [Fintype ι] [Nonempty ι] (J : U → ι → ℝ) :
    mopMerit J = Multiobjective.meritU0 Set.univ J := by rfl

/-- Pointwise evaluation of `mopMerit`. -/
@[simp, grind =] theorem mopMerit_apply {U ι : Type*} [Fintype ι] [Nonempty ι] (J : U → ι → ℝ)
    (x : U) : mopMerit J x = Multiobjective.meritU0 Set.univ J x := by rfl

/-- Nonnegativity `0 ≤ u₀(x)` and weak-Pareto characterization `u₀(x) = 0 ↔ IsWeaklyEfficient`. -/
theorem mopMerit_nonneg_and_eq_zero_iff {U ι : Type*} [Fintype ι] [Nonempty ι]
    (J : U → ι → ℝ) (x : U) :
    0 ≤ mopMerit J x ∧ (mopMerit J x = 0 ↔ Multiobjective.IsWeaklyEfficient Set.univ J x) :=
  ⟨Multiobjective.meritU0_univ_nonneg J x,
    Multiobjective.meritU0_univ_eq_zero_iff_isWeaklyEfficient⟩

/-- Lower semicontinuity of `mopMerit J` when every coordinate `J · i` is continuous. -/
theorem lowerSemicontinuous_mopMerit {U ι : Type*} [TopologicalSpace U] [Fintype ι] [Nonempty ι]
    {J : U → ι → ℝ} (hJ : ∀ i, Continuous (fun x ↦ J x i)) :
    LowerSemicontinuous (mopMerit J) :=
  Multiobjective.lowerSemicontinuous_meritU0 Set.univ hJ

/-- Every cluster point of a sequence along which `mopMerit J (x k) → 0` is weakly Pareto optimal.
-/
theorem isWeaklyEfficient_of_tendsto_mopMerit_zero_of_mapClusterPt {U ι : Type*}
    [TopologicalSpace U] [Fintype ι] [Nonempty ι] {J : U → ι → ℝ}
    (hJ : ∀ i, Continuous (fun x ↦ J x i)) {x : ℕ → U} {xStar : U}
    (hlim : Tendsto (fun k ↦ mopMerit J (x k)) atTop (𝓝 0))
    (hcluster : MapClusterPt xStar atTop x) :
    Multiobjective.IsWeaklyEfficient Set.univ J xStar :=
  Multiobjective.isWeaklyEfficient_univ_of_tendsto_meritU0_zero_of_mapClusterPt hJ hlim hcluster

end MeritFunction

section Smoothness

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Uniform `L`-Lipschitz gradient regularity of `J : H → ι → ℝ` restricted to `S : Set H`, paired
with global differentiability of each objective component. -/
def HasLipschitzGradOn (L : ℝ) (S : Set H) (J : H → ι → ℝ) : Prop :=
  0 ≤ L ∧ (∀ i, Differentiable ℝ (fun y ↦ J y i)) ∧
    ∀ i, ∀ x ∈ S, ∀ y ∈ S,
      ‖gradient (fun z ↦ J z i) x - gradient (fun z ↦ J z i) y‖ ≤ L * ‖x - y‖

/-- Definitional equality for `HasLipschitzGradOn`. -/
theorem hasLipschitzGradOn_def (L : ℝ) (S : Set H) (J : H → ι → ℝ) :
    HasLipschitzGradOn L S J = (0 ≤ L ∧ (∀ i, Differentiable ℝ (fun y ↦ J y i)) ∧
      ∀ i, ∀ x ∈ S, ∀ y ∈ S,
        ‖gradient (fun z ↦ J z i) x - gradient (fun z ↦ J z i) y‖ ≤ L * ‖x - y‖) := by rfl

/-- Equivalence characterization for `HasLipschitzGradOn`. -/
@[simp, grind =] theorem hasLipschitzGradOn_iff {L : ℝ} {S : Set H} {J : H → ι → ℝ} :
    HasLipschitzGradOn L S J ↔ 0 ≤ L ∧ (∀ i, Differentiable ℝ (fun y ↦ J y i)) ∧
      ∀ i, ∀ x ∈ S, ∀ y ∈ S,
        ‖gradient (fun z ↦ J z i) x - gradient (fun z ↦ J z i) y‖ ≤ L * ‖x - y‖ := by rfl

/-- Local Lipschitz continuity of coordinate gradients on every bounded subset `B ⊆ H`. -/
def HasBoundedSetLipschitzGrad (J : H → ι → ℝ) : Prop :=
  (∀ i, Differentiable ℝ (fun y ↦ J y i)) ∧
    ∀ B : Set H, Bornology.IsBounded B →
      ∃ L ≥ 0, ∀ i, ∀ x ∈ B, ∀ y ∈ B,
        ‖gradient (fun z ↦ J z i) x - gradient (fun z ↦ J z i) y‖ ≤ L * ‖x - y‖

/-- Definitional equality for `HasBoundedSetLipschitzGrad`. -/
theorem hasBoundedSetLipschitzGrad_def (J : H → ι → ℝ) :
    HasBoundedSetLipschitzGrad J = ((∀ i, Differentiable ℝ (fun y ↦ J y i)) ∧
      ∀ B : Set H, Bornology.IsBounded B →
        ∃ L ≥ 0, ∀ i, ∀ x ∈ B, ∀ y ∈ B,
          ‖gradient (fun z ↦ J z i) x - gradient (fun z ↦ J z i) y‖ ≤ L * ‖x - y‖) := by rfl

/-- Equivalence characterization for `HasBoundedSetLipschitzGrad`. -/
@[simp, grind =] theorem hasBoundedSetLipschitzGrad_iff {J : H → ι → ℝ} :
    HasBoundedSetLipschitzGrad J ↔ (∀ i, Differentiable ℝ (fun y ↦ J y i)) ∧
      ∀ B : Set H, Bornology.IsBounded B →
        ∃ L ≥ 0, ∀ i, ∀ x ∈ B, ∀ y ∈ B,
          ‖gradient (fun z ↦ J z i) x - gradient (fun z ↦ J z i) y‖ ≤ L * ‖x - y‖ := by rfl

/-- Under `TauCeti.HasLipschitzGrad L f g`, the Hilbert-space `gradient f` equals `g`. -/
theorem gradient_eq_of_hasLipschitzGrad {L : ℝ} {f : H → ℝ} {g : H → H}
    (h : TauCeti.HasLipschitzGrad L f g) (x : H) : gradient f x = g x :=
  (hasGradientAt_iff_hasFDerivAt.mpr (h.hasFDerivAt x)).gradient

/-- Global `TauCeti.HasLipschitzGrad` on every coordinate implies `HasLipschitzGradOn L S J`. -/
theorem hasLipschitzGradOn_of_hasLipschitzGrad [Nonempty ι] {L : ℝ} {J : H → ι → ℝ}
    {g : ι → H → H} (h : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (g i)) (S : Set H) :
    HasLipschitzGradOn L S J := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨(h i₀).nonneg, fun i x ↦ ((h i).hasFDerivAt x).differentiableAt, fun i x _ y _ ↦ ?_⟩
  rw [gradient_eq_of_hasLipschitzGrad (h i) x, gradient_eq_of_hasLipschitzGrad (h i) y]
  exact (h i).lipschitz x y

/-- Global `TauCeti.HasLipschitzGrad` on every coordinate implies `HasBoundedSetLipschitzGrad J`. -/
theorem hasBoundedSetLipschitzGrad_of_hasLipschitzGrad {L : ℝ} {J : H → ι → ℝ} {g : ι → H → H}
    (h : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (g i)) :
    HasBoundedSetLipschitzGrad J := by
  refine ⟨fun i x ↦ ((h i).hasFDerivAt x).differentiableAt,
    fun B _ ↦ ⟨max L 0, le_max_right _ _, fun i x _ y _ ↦ ?_⟩⟩
  rw [gradient_eq_of_hasLipschitzGrad (h i) x, gradient_eq_of_hasLipschitzGrad (h i) y]
  exact ((h i).lipschitz x y).trans
    (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg (x - y)))

/-- Under `HasBoundedSetLipschitzGrad J`, every coordinate gradient `∇J_i` is continuous. -/
theorem HasBoundedSetLipschitzGrad.continuous_gradient {J : H → ι → ℝ}
    (hJ : HasBoundedSetLipschitzGrad J) (i : ι) :
    Continuous (gradient (fun y ↦ J y i)) := by
  rw [continuous_iff_continuousAt]; intro x
  obtain ⟨L, hL0, hLip⟩ := hJ.2 (Metric.ball x 1) Metric.isBounded_ball
  have hLipOn : LipschitzOnWith (Real.toNNReal L) (gradient (fun y ↦ J y i)) (Metric.ball x 1) :=
    LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal L hL0] using hLip i u hu v hv
  exact hLipOn.continuousOn.continuousAt (Metric.ball_mem_nhds x zero_lt_one)

/-- Under `HasBoundedSetLipschitzGrad J`, each coordinate objective `J · i` maps bounded sets to
bounded sets. -/
theorem HasBoundedSetLipschitzGrad.isBounded_image_of_isBounded {J : H → ι → ℝ}
    (hJ : HasBoundedSetLipschitzGrad J) {B : Set H} (hB : Bornology.IsBounded B) (i : ι) :
    Bornology.IsBounded ((fun y ↦ J y i) '' B) := by
  obtain ⟨R, hBR⟩ := hB.subset_closedBall (0 : H)
  set R' : ℝ := max R 0
  have hR'0 : 0 ≤ R' := le_max_right R 0
  have hBK : B ⊆ Metric.closedBall (0 : H) R' :=
    hBR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
  obtain ⟨L, _, hLip⟩ := hJ.2 (Metric.closedBall (0 : H) R') Metric.isBounded_closedBall
  set f : H → ℝ := fun y ↦ J y i
  have h0K : (0 : H) ∈ Metric.closedBall (0 : H) R' := Metric.mem_closedBall_self hR'0
  set M : ℝ := ‖gradient f 0‖ + L * R'
  have hfderiv_le : ∀ y ∈ Metric.closedBall (0 : H) R', ‖fderiv ℝ f y‖ ≤ M := fun y hy ↦ by
    have hgrad : HasGradientAt f (gradient f y) y := (hJ.1 i y).hasGradientAt
    rw [hgrad.hasFDerivAt.fderiv, LinearIsometryEquiv.norm_map]
    have hy_norm : ‖y‖ ≤ R' := by simpa [dist_zero_right] using hy
    have hsub := hLip i y hy 0 h0K
    rw [sub_zero] at hsub
    calc ‖gradient f y‖ ≤ ‖gradient f 0‖ + ‖gradient f y - gradient f 0‖ :=
          norm_le_insert' (gradient f y) (gradient f 0)
      _ ≤ ‖gradient f 0‖ + L * ‖y‖ := by linarith
      _ ≤ ‖gradient f 0‖ + L * R' := by gcongr
  rw [isBounded_iff_forall_norm_le]
  refine ⟨‖f 0‖ + M * R', ?_⟩
  rintro _ ⟨y, hyB, rfl⟩
  have hyK : y ∈ Metric.closedBall (0 : H) R' := hBK hyB
  have hy_norm : ‖y‖ ≤ R' := by simpa [dist_zero_right] using hyK
  have hmvt : ‖f y - f 0‖ ≤ M * ‖y - 0‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hJ.1 i z) hfderiv_le
      (convex_closedBall (0 : H) R') h0K hyK
  rw [sub_zero] at hmvt
  calc ‖f y‖ ≤ ‖f 0‖ + ‖f y - f 0‖ := norm_le_insert' (f y) (f 0)
    _ ≤ ‖f 0‖ + M * ‖y‖ := by linarith
    _ ≤ ‖f 0‖ + M * R' := by gcongr

/-- Quadratic upper bound (local descent lemma) on any convex set `S` on which `J` satisfies
`HasLipschitzGradOn L S J`. -/
theorem HasLipschitzGradOn.apply_le_add_inner_add_div_norm_sq {L : ℝ} {S : Set H}
    {J : H → ι → ℝ} (hJ : HasLipschitzGradOn L S J) (hS : Convex ℝ S) {x y : H}
    (hx : x ∈ S) (hy : y ∈ S) (i : ι) :
    J y i ≤ J x i + ⟪gradient (fun z ↦ J z i) x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := by
  set f : H → ℝ := fun z ↦ J z i
  set d : H := y - x
  set ψ : ℝ → ℝ := fun t ↦
    f (x + t • d) - f x - t * ⟪gradient f x, d⟫_ℝ - (L / 2) * t ^ 2 * ‖d‖ ^ 2
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ
      (⟪gradient f (x + t • d) - gradient f x, d⟫_ℝ - L * t * ‖d‖ ^ 2) t := fun t ↦ by
    have hseg : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
      simpa using (hasDerivAt_id t).smul_const d |>.const_add x
    have hf_comp : HasDerivAt (fun s : ℝ ↦ f (x + s • d)) ⟪gradient f (x + t • d), d⟫_ℝ t := by
      have hc := ((hJ.2.1 i (x + t • d)).hasGradientAt).hasFDerivAt.comp_hasDerivAt t hseg
      rwa [InnerProductSpace.toDual_apply_apply] at hc
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪gradient f x, d⟫_ℝ) ⟪gradient f x, d⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪gradient f x, d⟫_ℝ
    have hquad : HasDerivAt (fun s : ℝ ↦ (L / 2) * s ^ 2 * ‖d‖ ^ 2) (L * t * ‖d‖ ^ 2) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        convert (hasDerivAt_id t).fun_mul (hasDerivAt_id t) using 1
        · ext s; simp [sq]
        · simp; ring
      convert (hsq.const_mul (L / 2)).mul_const (‖d‖ ^ 2) using 1; ring
    convert ((hf_comp.sub_const (f x)).sub hlin).sub hquad using 1
    rw [inner_sub_left]
  have hanti : AntitoneOn ψ (Set.Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hψ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hψ_deriv t).deriv]
    have hmem : x + t • d ∈ S := by
      have hcomb : (1 - t) • x + t • y = x + t • d := by simp only [d]; module
      exact hcomb ▸ hS hx hy (by linarith [ht.2]) ht.1.le (sub_add_cancel 1 t)
    have hcs : ⟪gradient f (x + t • d) - gradient f x, d⟫_ℝ ≤
        ‖gradient f (x + t • d) - gradient f x‖ * ‖d‖ := real_inner_le_norm _ _
    have hlip : ‖gradient f (x + t • d) - gradient f x‖ ≤ L * (t * ‖d‖) := by
      have h1 := hJ.2.2 i (x + t • d) hmem x hx
      rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le] at h1
    have hprod : ‖gradient f (x + t • d) - gradient f x‖ * ‖d‖ ≤ L * t * ‖d‖ ^ 2 := by
      calc ‖gradient f (x + t • d) - gradient f x‖ * ‖d‖ ≤ (L * (t * ‖d‖)) * ‖d‖ :=
            mul_le_mul_of_nonneg_right hlip (norm_nonneg d)
        _ = L * t * ‖d‖ ^ 2 := by ring
    linarith
  have hle : ψ 1 ≤ ψ 0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ1 : ψ 1 = f y - f x - ⟪gradient f x, d⟫_ℝ - (L / 2) * ‖d‖ ^ 2 := by simp [ψ, d]
  linarith

end Smoothness

end ProblemMOP

/-! ### Sections 3 and 4: Continuous-time `(DI)` and `(CP)` / `(IMOG')` definitions -/

section ContinuousTime

section InclusionAndCP

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Second velocity-derivative component `(-argMinInner (gradHull J u) v) - {α • v}` of `(DI)`. -/
noncomputable def imogSecondComp (J : H → ι → ℝ) (α : ℝ) (u v : H) : Set H :=
  (-argMinInner (gradHull J u) v) - {α • v}

/-- Definitional equality for `imogSecondComp`. -/
theorem imogSecondComp_def (J : H → ι → ℝ) (α : ℝ) (u v : H) :
    imogSecondComp J α u v = (-argMinInner (gradHull J u) v) - {α • v} := by rfl

/-- Membership characterization for `imogSecondComp`. -/
@[simp, grind =] theorem mem_imogSecondComp_iff {J : H → ι → ℝ} {α : ℝ} {u v w : H} :
    w ∈ imogSecondComp J α u v ↔ ∃ z ∈ argMinInner (gradHull J u) v, w = -z - α • v := by
  rw [imogSecondComp_def, Set.sub_singleton]; simp only [Set.mem_image, Set.mem_neg]
  exact ⟨by rintro ⟨a, ha, rfl⟩; exact ⟨-a, ha, by abel⟩,
    by rintro ⟨z, hz, rfl⟩; exact ⟨-z, by simpa using hz, rfl⟩⟩

/-- First-order set-valued map `F(u, v) = {v} × ((-argMinInner (gradHull J u) v) - {α • v})` on
`WithLp 2 (H × H)`. -/
noncomputable def imogSetValuedMap (J : H → ι → ℝ) (α : ℝ) (p : WithLp 2 (H × H)) :
    Set (WithLp 2 (H × H)) :=
  {q | q.ofLp.1 = p.ofLp.2 ∧ q.ofLp.2 ∈ imogSecondComp J α p.ofLp.1 p.ofLp.2}

/-- Definitional equality for `imogSetValuedMap`. -/
theorem imogSetValuedMap_def (J : H → ι → ℝ) (α : ℝ) (p : WithLp 2 (H × H)) :
    imogSetValuedMap J α p =
      {q | q.ofLp.1 = p.ofLp.2 ∧ q.ofLp.2 ∈ imogSecondComp J α p.ofLp.1 p.ofLp.2} := by rfl

/-- Membership characterization for `imogSetValuedMap`. -/
@[simp, grind =] theorem mem_imogSetValuedMap_iff {J : H → ι → ℝ} {α : ℝ}
    {p q : WithLp 2 (H × H)} :
    q ∈ imogSetValuedMap J α p ↔
      q.ofLp.1 = p.ofLp.2 ∧ q.ofLp.2 ∈ imogSecondComp J α p.ofLp.1 p.ofLp.2 := by rfl

/-- Carathéodory solution on `[0, T]` (`T > 0`) of the first-order differential inclusion `(DI)`
with initial state `(u₀, v₀)`. -/
def IsDISolutionOn (J : H → ι → ℝ) (α : ℝ) (u₀ v₀ : H) (T : ℝ) (u v : ℝ → H) : Prop :=
  0 < T ∧ u 0 = u₀ ∧ v 0 = v₀ ∧ ∃ a : ℝ → H,
    IntervalIntegrable v volume 0 T ∧ IntervalIntegrable a volume 0 T ∧
    (∀ t ∈ Set.Icc 0 T, u t = u₀ + ∫ s in (0 : ℝ)..t, v s ∧ v t = v₀ + ∫ s in (0 : ℝ)..t, a s) ∧
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), HasDerivAt v (a t) t ∧ a t ∈ imogSecondComp J α (u t) (v t)

/-- Definitional equality for `IsDISolutionOn`. -/
theorem isDISolutionOn_def (J : H → ι → ℝ) (α : ℝ) (u₀ v₀ : H) (T : ℝ) (u v : ℝ → H) :
    IsDISolutionOn J α u₀ v₀ T u v = (0 < T ∧ u 0 = u₀ ∧ v 0 = v₀ ∧ ∃ a : ℝ → H,
      IntervalIntegrable v volume 0 T ∧ IntervalIntegrable a volume 0 T ∧
      (∀ t ∈ Set.Icc 0 T,
        u t = u₀ + ∫ s in (0 : ℝ)..t, v s ∧ v t = v₀ + ∫ s in (0 : ℝ)..t, a s) ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        HasDerivAt v (a t) t ∧ a t ∈ imogSecondComp J α (u t) (v t)) := by rfl

/-- Equivalence characterization for `IsDISolutionOn`. -/
@[simp, grind =] theorem isDISolutionOn_iff {J : H → ι → ℝ} {α : ℝ} {u₀ v₀ : H} {T : ℝ}
    {u v : ℝ → H} :
    IsDISolutionOn J α u₀ v₀ T u v ↔ 0 < T ∧ u 0 = u₀ ∧ v 0 = v₀ ∧ ∃ a : ℝ → H,
      IntervalIntegrable v volume 0 T ∧ IntervalIntegrable a volume 0 T ∧
      (∀ t ∈ Set.Icc 0 T,
        u t = u₀ + ∫ s in (0 : ℝ)..t, v s ∧ v t = v₀ + ∫ s in (0 : ℝ)..t, a s) ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        HasDerivAt v (a t) t ∧ a t ∈ imogSecondComp J α (u t) (v t) := by rfl

/-- Bridge from an a.e. product differential inclusion `(du, dv) ∈ imogSetValuedMap J α (u, v)` on
`[0, T]` to `IsDISolutionOn J α u₀ v₀ T u v`. -/
theorem isDISolutionOn_of_pair_ae {J : H → ι → ℝ} {α : ℝ} {u₀ v₀ : H} {T : ℝ}
    {u v du dv : ℝ → H} (hT : 0 < T) (hu0 : u 0 = u₀) (hv0 : v 0 = v₀)
    (hdu : IntervalIntegrable du volume 0 T) (hdv : IntervalIntegrable dv volume 0 T)
    (hrep : ∀ t ∈ Set.Icc 0 T,
      u t = u₀ + ∫ s in (0 : ℝ)..t, du s ∧ v t = v₀ + ∫ s in (0 : ℝ)..t, dv s)
    (hae : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      WithLp.toLp 2 (du t, dv t) ∈ imogSetValuedMap J α (WithLp.toLp 2 (u t, v t))) :
    IsDISolutionOn J α u₀ v₀ T u v := by
  have hdu_eq_v : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), du t = v t := hae.mono fun t ht ↦ ht.1
  have hv_int : IntervalIntegrable v volume 0 T := by
    refine hdu.congr_ae ?_
    rw [uIoc_of_le hT.le]
    exact ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hdu_eq_v
  have hv_deriv : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), HasDerivAt v (dv t) t :=
    ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hdv fun t ht ↦ hv0.symm ▸ (hrep t ht).2
  refine ⟨hT, hu0, hv0, dv, hv_int, hdv, fun t ht ↦ ⟨?_, (hrep t ht).2⟩, ?_⟩
  · have hae_sub : ∀ᵐ s ∂volume.restrict (uIoc 0 t), du s = v s := by
      rw [uIoc_of_le ht.1]
      exact ae_restrict_of_ae_restrict_of_subset
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)) hdu_eq_v
    rw [(hrep t ht).1, intervalIntegral.integral_congr_ae_restrict hae_sub]
  · filter_upwards [hv_deriv, hae] with t hdt htmem using ⟨hdt, htmem.2⟩

/-- Both state and velocity components of `IsDISolutionOn` satisfy `ODE.IsAbsolutelyContinuousOn`.
-/
theorem IsDISolutionOn.isAbsolutelyContinuousOn {J : H → ι → ℝ} {α : ℝ} {u₀ v₀ : H} {T : ℝ}
    {u v : ℝ → H} (hsol : IsDISolutionOn J α u₀ v₀ T u v) :
    ODE.IsAbsolutelyContinuousOn u 0 T ∧ ODE.IsAbsolutelyContinuousOn v 0 T := by
  rcases hsol with ⟨_, hu0, hv0, a, hv, ha, hrep, _⟩
  exact ⟨⟨v, hv, fun t ht ↦ hu0.symm ▸ (hrep t ht).1⟩, ⟨a, ha, fun t ht ↦ hv0.symm ▸ (hrep t ht).2⟩⟩

/-- Global forward solution of `(DI)` on `[0, +∞)`. -/
def IsDISolution (J : H → ι → ℝ) (α : ℝ) (u₀ v₀ : H) (u v : ℝ → H) : Prop :=
  ∀ T > 0, IsDISolutionOn J α u₀ v₀ T u v

/-- Definitional equality for `IsDISolution`. -/
theorem isDISolution_def (J : H → ι → ℝ) (α : ℝ) (u₀ v₀ : H) (u v : ℝ → H) :
    IsDISolution J α u₀ v₀ u v = (∀ T > 0, IsDISolutionOn J α u₀ v₀ T u v) := by rfl

/-- Equivalence characterization for `IsDISolution`. -/
@[simp, grind =] theorem isDISolution_iff {J : H → ι → ℝ} {α : ℝ} {u₀ v₀ : H} {u v : ℝ → H} :
    IsDISolution J α u₀ v₀ u v ↔ ∀ T > 0, IsDISolutionOn J α u₀ v₀ T u v := by rfl

/-- Global Carathéodory solution `x : ℝ → H` on `[0, +∞)` of the inertial multiobjective Cauchy
problem `(CP)` (`x''(t) + α • x'(t) + metricProj (gradHull J (x t)) (-x''(t)) = 0` a.e.). -/
def IsCPSolution (J : H → ι → ℝ) (α : ℝ) (x₀ v₀ : H) (x : ℝ → H) : Prop :=
  x 0 = x₀ ∧ ∃ v a : ℝ → H, v 0 = v₀ ∧
    (∀ t ≥ 0, HasDerivWithinAt x (v t) (Set.Ici 0) t) ∧ (∀ t > 0, HasDerivAt x (v t) t) ∧
    (∀ T > 0, IntervalIntegrable a volume 0 T ∧
      ∀ t ∈ Set.Icc 0 T, v t = v₀ + ∫ s in (0 : ℝ)..t, a s) ∧
    ∀ᵐ t ∂volume.restrict (Set.Ioi 0),
      HasDerivAt v (a t) t ∧ a t + α • v t + Optimization.metricProj (gradHull J (x t)) (-a t) = 0

/-- Definitional equality for `IsCPSolution`. -/
theorem isCPSolution_def (J : H → ι → ℝ) (α : ℝ) (x₀ v₀ : H) (x : ℝ → H) :
    IsCPSolution J α x₀ v₀ x = (x 0 = x₀ ∧ ∃ v a : ℝ → H, v 0 = v₀ ∧
      (∀ t ≥ 0, HasDerivWithinAt x (v t) (Set.Ici 0) t) ∧ (∀ t > 0, HasDerivAt x (v t) t) ∧
      (∀ T > 0, IntervalIntegrable a volume 0 T ∧
        ∀ t ∈ Set.Icc 0 T, v t = v₀ + ∫ s in (0 : ℝ)..t, a s) ∧
      ∀ᵐ t ∂volume.restrict (Set.Ioi 0), HasDerivAt v (a t) t ∧
        a t + α • v t + Optimization.metricProj (gradHull J (x t)) (-a t) = 0) := by rfl

/-- Equivalence characterization for `IsCPSolution`. -/
@[simp, grind =] theorem isCPSolution_iff {J : H → ι → ℝ} {α : ℝ} {x₀ v₀ : H} {x : ℝ → H} :
    IsCPSolution J α x₀ v₀ x ↔ x 0 = x₀ ∧ ∃ v a : ℝ → H, v 0 = v₀ ∧
      (∀ t ≥ 0, HasDerivWithinAt x (v t) (Set.Ici 0) t) ∧ (∀ t > 0, HasDerivAt x (v t) t) ∧
      (∀ T > 0, IntervalIntegrable a volume 0 T ∧
        ∀ t ∈ Set.Icc 0 T, v t = v₀ + ∫ s in (0 : ℝ)..t, a s) ∧
      ∀ᵐ t ∂volume.restrict (Set.Ioi 0), HasDerivAt v (a t) t ∧
        a t + α • v t + Optimization.metricProj (gradHull J (x t)) (-a t) = 0 := by rfl

/-- Classical twice continuously differentiable solution `x : ℝ → H` on `[0, +∞)` of `(CP)`. -/
def IsClassicalCPSolution (J : H → ι → ℝ) (α : ℝ) (x₀ v₀ : H) (x : ℝ → H) : Prop :=
  x 0 = x₀ ∧ ∃ v a : ℝ → H, v 0 = v₀ ∧ ContinuousOn v (Set.Ici 0) ∧ ContinuousOn a (Set.Ici 0) ∧
    (∀ t ≥ 0, HasDerivWithinAt x (v t) (Set.Ici 0) t) ∧ (∀ t > 0, HasDerivAt x (v t) t) ∧
    (∀ t ≥ 0, HasDerivWithinAt v (a t) (Set.Ici 0) t) ∧ (∀ t > 0, HasDerivAt v (a t) t) ∧
    ∀ t > 0, a t + α • v t + Optimization.metricProj (gradHull J (x t)) (-a t) = 0

/-- Definitional equality for `IsClassicalCPSolution`. -/
theorem isClassicalCPSolution_def (J : H → ι → ℝ) (α : ℝ) (x₀ v₀ : H) (x : ℝ → H) :
    IsClassicalCPSolution J α x₀ v₀ x = (x 0 = x₀ ∧ ∃ v a : ℝ → H, v 0 = v₀ ∧
      ContinuousOn v (Set.Ici 0) ∧ ContinuousOn a (Set.Ici 0) ∧
      (∀ t ≥ 0, HasDerivWithinAt x (v t) (Set.Ici 0) t) ∧ (∀ t > 0, HasDerivAt x (v t) t) ∧
      (∀ t ≥ 0, HasDerivWithinAt v (a t) (Set.Ici 0) t) ∧ (∀ t > 0, HasDerivAt v (a t) t) ∧
      ∀ t > 0, a t + α • v t + Optimization.metricProj (gradHull J (x t)) (-a t) = 0) := by rfl

/-- Equivalence characterization for `IsClassicalCPSolution`. -/
@[simp, grind =] theorem isClassicalCPSolution_iff {J : H → ι → ℝ} {α : ℝ} {x₀ v₀ : H}
    {x : ℝ → H} :
    IsClassicalCPSolution J α x₀ v₀ x ↔ x 0 = x₀ ∧ ∃ v a : ℝ → H, v 0 = v₀ ∧
      ContinuousOn v (Set.Ici 0) ∧ ContinuousOn a (Set.Ici 0) ∧
      (∀ t ≥ 0, HasDerivWithinAt x (v t) (Set.Ici 0) t) ∧ (∀ t > 0, HasDerivAt x (v t) t) ∧
      (∀ t ≥ 0, HasDerivWithinAt v (a t) (Set.Ici 0) t) ∧ (∀ t > 0, HasDerivAt v (a t) t) ∧
      ∀ t > 0, a t + α • v t + Optimization.metricProj (gradHull J (x t)) (-a t) = 0 := by rfl

/-- Every classical twice continuously differentiable solution of `(CP)` is a Carathéodory
`IsCPSolution`. -/
theorem IsClassicalCPSolution.isCPSolution {J : H → ι → ℝ} {α : ℝ} {x₀ v₀ : H} {x : ℝ → H}
    (h : IsClassicalCPSolution J α x₀ v₀ x) : IsCPSolution J α x₀ v₀ x := by
  rcases h with ⟨hx0, v, a, hv0, hv_cont, ha_cont, hx_within, hx_deriv, _, hv_deriv, heq⟩
  refine ⟨hx0, v, a, hv0, hx_within, hx_deriv, fun T hT ↦ ?_,
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ⟨hv_deriv t ht, heq t ht⟩⟩
  refine ⟨(ha_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [hv0]
  · have hftc : ∫ s in (0 : ℝ)..t, a s = v t - v 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le
        (hv_cont.mono Set.Icc_subset_Ici_self) (fun s hs ↦ hv_deriv s hs.1)
        ((ha_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht_pos.le)
    rw [hftc, hv0, add_sub_cancel]

/-- Equivalent shifted-projection form `-α • v = metricProj (gradHull J x + {a}) 0` of the `(IMOG')`
equation `a + α • v + metricProj (gradHull J x) (-a) = 0`. -/
theorem imog_eq_zero_iff_neg_smul_eq_metricProj_add_singleton [Finite ι] [Nonempty ι]
    {J : H → ι → ℝ} {α : ℝ} {x v a : H} :
    a + α • v + Optimization.metricProj (gradHull J x) (-a) = 0 ↔
      -α • v = Optimization.metricProj (gradHull J x + {a}) 0 := by
  rw [metricProj_add_singleton (nonempty_gradHull J x) (isClosed_gradHull J x)
    (convex_gradHull J x) a 0, zero_sub]
  constructor <;> intro h
  · calc -α • v = a + Optimization.metricProj (gradHull J x) (-a) -
          (a + α • v + Optimization.metricProj (gradHull J x) (-a)) := by module
      _ = Optimization.metricProj (gradHull J x) (-a) + a := by rw [h]; abel
  · calc a + α • v + Optimization.metricProj (gradHull J x) (-a) =
          (Optimization.metricProj (gradHull J x) (-a) + a) - (-α • v) := by module
      _ = 0 := by rw [← h, sub_self]

end InclusionAndCP

section ContinuousEnergy

/-- Continuous-time component Lyapunov energy `E_i(t) = J (x t) i + (1 / 2) * ‖v t‖ ^ 2`. -/
noncomputable def imogEnergy {H ι : Type*} [NormedAddCommGroup H] (J : H → ι → ℝ) (i : ι)
    (x v : ℝ → H) (t : ℝ) : ℝ := J (x t) i + (1 / 2 : ℝ) * ‖v t‖ ^ 2

/-- Unapplied definitional equality for `imogEnergy`. -/
theorem imogEnergy_def {H ι : Type*} [NormedAddCommGroup H] (J : H → ι → ℝ) (i : ι)
    (x v : ℝ → H) : imogEnergy J i x v = fun t ↦ J (x t) i + (1 / 2 : ℝ) * ‖v t‖ ^ 2 := by rfl

/-- Pointwise evaluation of `imogEnergy`. -/
@[simp, grind =] theorem imogEnergy_apply {H ι : Type*} [NormedAddCommGroup H] (J : H → ι → ℝ)
    (i : ι) (x v : ℝ → H) (t : ℝ) :
    imogEnergy J i x v t = J (x t) i + (1 / 2 : ℝ) * ‖v t‖ ^ 2 := by rfl

end ContinuousEnergy

end ContinuousTime

/-! ### Sections 5, 6, and 7: Discrete inertial and accelerated multiobjective schemes -/

section DiscreteSchemes

section SimplexProjectionHelper

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma smul_gradHull_eq_convexHull_range (J : H → ι → ℝ) (c : ℝ) (z : H) :
    c • gradHull J z = convexHull ℝ (Set.range fun i ↦ c • gradient (fun y ↦ J y i) z) := by
  rw [gradHull_apply]
  have hmap : c • convexHull ℝ (Set.range fun i ↦ gradient (fun y ↦ J y i) z) =
      (LinearMap.lsmul ℝ H c) '' convexHull ℝ (Set.range fun i ↦ gradient (fun y ↦ J y i) z) := by
    ext u; simp [Set.mem_smul_set]
  rw [hmap, (LinearMap.lsmul ℝ H c).image_convexHull, ← Set.range_comp]; rfl

/-- Variational equivalence between `metricProj (c • gradHull J z - {d}) 0` and minimizing the
squared Euclidean residual `‖c • ∑ i, w i • ∇J_i(z) - d‖ ^ 2` over `w ∈ unitSimplex ι`. -/
theorem isMinOn_unitSimplex_norm_sq_iff_eq_metricProj [Fintype ι] [Nonempty ι]
    (J : H → ι → ℝ) (c : ℝ) (z d : H) {θ : ι → ℝ} (hθ : θ ∈ unitSimplex ι) :
    IsMinOn (fun w : ι → ℝ ↦
      ‖c • (∑ i, w i • gradient (fun y ↦ J y i) z) - d‖ ^ 2) (unitSimplex ι) θ ↔
    c • (∑ i, θ i • gradient (fun y ↦ J y i) z) - d =
      Optimization.metricProj (c • gradHull J z - {d}) 0 := by
  set C : Set H := convexHull ℝ (Set.range fun i ↦ c • gradient (fun y ↦ J y i) z)
  have hne : C.Nonempty := (Set.range_nonempty _).convexHull
  have hcl : IsClosed C := Multiobjective.isClosed_convexHull_range _
  have hconv : Convex ℝ C := convex_convexHull ℝ _
  rw [smul_gradHull_eq_convexHull_range J c z, metricProj_sub_singleton hne hcl hconv d 0,
    zero_add, sub_left_inj]
  set pθ : H := c • (∑ i, θ i • gradient (fun y ↦ J y i) z)
  have hpθ_mem : pθ ∈ C := by
    rw [Multiobjective.mem_convexHull_range_iff_simplex]
    exact ⟨θ, hθ.1, hθ.2, by simp only [pθ, Finset.smul_sum, smul_comm c]⟩
  constructor
  · intro hmin
    rw [Optimization.eq_metricProj_iff hne hcl hconv]
    refine ⟨hpθ_mem, fun y hy ↦ ?_⟩
    rcases Multiobjective.mem_convexHull_range_iff_simplex.mp hy with ⟨w, hw0, hw1, rfl⟩
    by_contra hpos; push Not at hpos
    set py : H := ∑ i, w i • c • gradient (fun y ↦ J y i) z
    have hpy_eq : py = c • ∑ i, w i • gradient (fun y ↦ J y i) z := by
      simp only [py, Finset.smul_sum, smul_comm c]
    by_cases hdiff0 : py - pθ = 0
    · rw [hdiff0, inner_zero_right] at hpos; exact lt_irrefl 0 hpos
    · have hnorm_pos : 0 < ‖py - pθ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdiff0)
      set t : ℝ := min (1 : ℝ) (⟪d - pθ, py - pθ⟫_ℝ / ‖py - pθ‖ ^ 2)
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos hnorm_pos)
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have ht_mul : t * ‖py - pθ‖ ^ 2 ≤ ⟪d - pθ, py - pθ⟫_ℝ :=
        (le_div_iff₀ hnorm_pos).mp (min_le_right _ _)
      set w' : ι → ℝ := fun i ↦ (1 - t) * θ i + t * w i
      have hw'_mem : w' ∈ unitSimplex ι := ⟨fun i ↦ add_nonneg
        (mul_nonneg (by linarith) (hθ.1 i)) (mul_nonneg ht_pos.le (hw0 i)), by
          simp only [w', Finset.sum_add_distrib, ← Finset.mul_sum, hθ.2, hw1]; ring⟩
      have hpw' : c • (∑ i, w' i • gradient (fun y ↦ J y i) z) - d =
          (pθ - d) + t • (py - pθ) := by
        have hsum : c • (∑ i, w' i • gradient (fun y ↦ J y i) z) = (1 - t) • pθ + t • py := by
          rw [hpy_eq]
          simp only [w', pθ, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
          rw [smul_add, smul_comm c (1 - t), smul_comm c t]
        rw [hsum]; module
      have hle := isMinOn_iff.mp hmin w' hw'_mem
      rw [hpw', norm_add_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg ht_pos.le, mul_pow,
        show ⟪pθ - d, py - pθ⟫_ℝ = -⟪d - pθ, py - pθ⟫_ℝ by rw [← inner_neg_left, neg_sub]] at hle
      nlinarith [mul_lt_mul_of_pos_left
        (show t * ‖py - pθ‖ ^ 2 < 2 * ⟪d - pθ, py - pθ⟫_ℝ by linarith) ht_pos]
  · intro hp_eq
    rw [Optimization.eq_metricProj_iff hne hcl hconv] at hp_eq
    refine isMinOn_iff.mpr fun w hw ↦ ?_
    set pw : H := c • (∑ i, w i • gradient (fun y ↦ J y i) z)
    have hvi : ⟪d - pθ, pw - pθ⟫_ℝ ≤ 0 := hp_eq.2 pw
      (Multiobjective.mem_convexHull_range_iff_simplex.mpr
        ⟨w, hw.1, hw.2, by simp only [pw, Finset.smul_sum, smul_comm c]⟩)
    have hsplit : pw - d = (pθ - d) + (pw - pθ) := by abel
    rw [hsplit, norm_add_sq_real,
      show ⟪pθ - d, pw - pθ⟫_ℝ = -⟪d - pθ, pw - pθ⟫_ℝ by rw [← inner_neg_left, neg_sub]]
    nlinarith [sq_nonneg ‖pw - pθ‖]

/-- Existence of a simplex weight vector `θ ∈ unitSimplex ι` solving the quadratic subproblem and
realizing `metricProj (c • gradHull J z - {d}) 0`. -/
theorem exists_unitSimplex_isMinOn_eq_metricProj [Fintype ι] [Nonempty ι]
    (J : H → ι → ℝ) (c : ℝ) (z d : H) :
    ∃ θ ∈ unitSimplex ι,
      IsMinOn (fun w : ι → ℝ ↦
        ‖c • (∑ i, w i • gradient (fun y ↦ J y i) z) - d‖ ^ 2) (unitSimplex ι) θ ∧
      c • (∑ i, θ i • gradient (fun y ↦ J y i) z) - d =
        Optimization.metricProj (c • gradHull J z - {d}) 0 := by
  set C : Set H := convexHull ℝ (Set.range fun i ↦ c • gradient (fun y ↦ J y i) z)
  have hne : C.Nonempty := (Set.range_nonempty _).convexHull
  have hcl : IsClosed C := Multiobjective.isClosed_convexHull_range _
  have hconv : Convex ℝ C := convex_convexHull ℝ _
  rcases Multiobjective.mem_convexHull_range_iff_simplex.mp
    (Optimization.metricProj_mem hne hcl hconv d) with ⟨θ, hθ0, hθ1, hp_eq⟩
  have hθ : θ ∈ unitSimplex ι := ⟨hθ0, hθ1⟩
  have hpθ : c • (∑ i, θ i • gradient (fun y ↦ J y i) z) - d =
      Optimization.metricProj (c • gradHull J z - {d}) 0 := by
    rw [smul_gradHull_eq_convexHull_range J c z, metricProj_sub_singleton hne hcl hconv d 0,
      zero_add, hp_eq]
    simp only [Finset.smul_sum, smul_comm c]
  exact ⟨θ, hθ, (isMinOn_unitSimplex_norm_sq_iff_eq_metricProj J c z d hθ).mpr hpθ, hpθ⟩

end SimplexProjectionHelper

section InertialAlgorithm

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Canonical sequence `(x^k)_{k ≥ 0}` generated by the explicit discretization of `(IMOG')` with
initial condition `x^0 = x^1 = x₀`, damping `α`, and step parameter `h`. -/
noncomputable def inertialSeq (J : H → ι → ℝ) (α h : ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | 1 => x₀
  | n + 2 =>
    let xk := inertialSeq J α h x₀ (n + 1)
    let xprev := inertialSeq J α h x₀ n
    xk - (1 / (1 + α * h)) • Optimization.metricProj (h ^ 2 • gradHull J xk - {xk - xprev}) 0

/-- Initial iterate `inertialSeq J α h x₀ 0 = x₀`. -/
@[simp, grind =] theorem inertialSeq_zero (J : H → ι → ℝ) (α h : ℝ) (x₀ : H) :
    inertialSeq J α h x₀ 0 = x₀ := by rfl

/-- First iterate `inertialSeq J α h x₀ 1 = x₀`. -/
@[simp, grind =] theorem inertialSeq_one (J : H → ι → ℝ) (α h : ℝ) (x₀ : H) :
    inertialSeq J α h x₀ 1 = x₀ := by rfl

/-- Two-step recursion formula for `inertialSeq J α h x₀ (n + 2)`. -/
@[simp, grind =] theorem inertialSeq_succ_succ (J : H → ι → ℝ) (α h : ℝ) (x₀ : H) (n : ℕ) :
    inertialSeq J α h x₀ (n + 2) = inertialSeq J α h x₀ (n + 1) - (1 / (1 + α * h)) •
      Optimization.metricProj (h ^ 2 • gradHull J (inertialSeq J α h x₀ (n + 1)) -
        {inertialSeq J α h x₀ (n + 1) - inertialSeq J α h x₀ n}) 0 := by rfl

/-- Step recursion formula for `inertialSeq J α h x₀ (k + 1)` for all `k ≥ 1`. -/
theorem inertialSeq_succ_of_ge_one (J : H → ι → ℝ) (α h : ℝ) (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    inertialSeq J α h x₀ (k + 1) = inertialSeq J α h x₀ k - (1 / (1 + α * h)) •
      Optimization.metricProj (h ^ 2 • gradHull J (inertialSeq J α h x₀ k) -
        {inertialSeq J α h x₀ k - inertialSeq J α h x₀ (k - 1)}) 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- Sequence-and-multiplier specification of the inertial multiobjective gradient algorithm. -/
def IsInertialMOGSeq [Fintype ι] (J : H → ι → ℝ) (α h : ℝ) (x : ℕ → H) (θ : ℕ → ι → ℝ) : Prop :=
  x 0 = x 1 ∧ ∀ k ≥ 1, θ k ∈ unitSimplex ι ∧
    IsMinOn (fun w : ι → ℝ ↦
      ‖h ^ 2 • (∑ i, w i • gradient (fun y ↦ J y i) (x k)) - (x k - x (k - 1))‖ ^ 2)
      (unitSimplex ι) (θ k) ∧
    x (k + 1) = x k + (1 / (1 + α * h)) • (x k - x (k - 1)) -
      (h ^ 2 / (1 + α * h)) • ∑ i, θ k i • gradient (fun y ↦ J y i) (x k)

/-- Definitional equality for `IsInertialMOGSeq`. -/
theorem isInertialMOGSeq_def [Fintype ι] (J : H → ι → ℝ) (α h : ℝ) (x : ℕ → H)
    (θ : ℕ → ι → ℝ) :
    IsInertialMOGSeq J α h x θ = (x 0 = x 1 ∧ ∀ k ≥ 1, θ k ∈ unitSimplex ι ∧
      IsMinOn (fun w : ι → ℝ ↦
        ‖h ^ 2 • (∑ i, w i • gradient (fun y ↦ J y i) (x k)) - (x k - x (k - 1))‖ ^ 2)
        (unitSimplex ι) (θ k) ∧
      x (k + 1) = x k + (1 / (1 + α * h)) • (x k - x (k - 1)) -
        (h ^ 2 / (1 + α * h)) • ∑ i, θ k i • gradient (fun y ↦ J y i) (x k)) := by rfl

/-- Equivalence characterization for `IsInertialMOGSeq`. -/
@[simp, grind =] theorem isInertialMOGSeq_iff [Fintype ι] {J : H → ι → ℝ} {α h : ℝ} {x : ℕ → H}
    {θ : ℕ → ι → ℝ} :
    IsInertialMOGSeq J α h x θ ↔ x 0 = x 1 ∧ ∀ k ≥ 1, θ k ∈ unitSimplex ι ∧
      IsMinOn (fun w : ι → ℝ ↦
        ‖h ^ 2 • (∑ i, w i • gradient (fun y ↦ J y i) (x k)) - (x k - x (k - 1))‖ ^ 2)
        (unitSimplex ι) (θ k) ∧
      x (k + 1) = x k + (1 / (1 + α * h)) • (x k - x (k - 1)) -
        (h ^ 2 / (1 + α * h)) • ∑ i, θ k i • gradient (fun y ↦ J y i) (x k) := by rfl

/-- Every `IsInertialMOGSeq` sequence satisfies the shifted metric-projection equation at step
`k ≥ 1`. -/
theorem IsInertialMOGSeq.step_eq_sub_metricProj [Fintype ι] [Nonempty ι] {J : H → ι → ℝ}
    {α h : ℝ} {x : ℕ → H} {θ : ℕ → ι → ℝ} (hx : IsInertialMOGSeq J α h x θ) {k : ℕ}
    (hk : 1 ≤ k) :
    x (k + 1) = x k - (1 / (1 + α * h)) •
      Optimization.metricProj (h ^ 2 • gradHull J (x k) - {x k - x (k - 1)}) 0 := by
  rcases hx.2 k hk with ⟨hθ_mem, hθ_min, hstep⟩
  have hproj := (isMinOn_unitSimplex_norm_sq_iff_eq_metricProj J (h ^ 2) (x k)
    (x k - x (k - 1)) hθ_mem).mp hθ_min
  calc x (k + 1)
      = x k + (1 / (1 + α * h)) • (x k - x (k - 1)) -
          ((1 / (1 + α * h)) * h ^ 2) • ∑ i, θ k i • gradient (fun y ↦ J y i) (x k) := by
        rw [hstep, one_div_mul_eq_div]
    _ = x k - (1 / (1 + α * h)) •
          (h ^ 2 • ∑ i, θ k i • gradient (fun y ↦ J y i) (x k) - (x k - x (k - 1))) := by
        symm; rw [smul_sub, smul_smul]; abel
    _ = x k - (1 / (1 + α * h)) •
          Optimization.metricProj (h ^ 2 • gradHull J (x k) - {x k - x (k - 1)}) 0 := by
        rw [hproj]

/-- Every `IsInertialMOGSeq` sequence coincides with `inertialSeq J α h (x 0)`. -/
theorem IsInertialMOGSeq.eq_inertialSeq [Fintype ι] [Nonempty ι] {J : H → ι → ℝ} {α h : ℝ}
    {x : ℕ → H} {θ : ℕ → ι → ℝ} (hx : IsInertialMOGSeq J α h x θ) (k : ℕ) :
    x k = inertialSeq J α h (x 0) k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 => exact hx.1.symm
    | n + 2 =>
      have hstep := hx.step_eq_sub_metricProj (k := n + 1) (by omega)
      rw [Nat.add_sub_cancel] at hstep
      rw [hstep, inertialSeq_succ_succ, ih (n + 1) (by omega), ih n (by omega)]

/-- Existence of simplex multiplier sequences `θ` realizing `inertialSeq J α h x₀`. -/
theorem exists_isInertialMOGSeq_inertialSeq [Fintype ι] [Nonempty ι] (J : H → ι → ℝ) (α h : ℝ)
    (x₀ : H) : ∃ θ : ℕ → ι → ℝ, IsInertialMOGSeq J α h (inertialSeq J α h x₀) θ := by
  set x := inertialSeq J α h x₀
  obtain ⟨θ, hθ⟩ := Classical.axiomOfChoice fun k : ℕ ↦
    exists_unitSimplex_isMinOn_eq_metricProj J (h ^ 2) (x k) (x k - x (k - 1))
  refine ⟨θ, rfl, fun k hk ↦ ?_⟩
  rcases hθ k with ⟨hmem, hmin, hproj⟩
  refine ⟨hmem, hmin, ?_⟩
  have hrec : x (k + 1) = x k - (1 / (1 + α * h)) •
      Optimization.metricProj (h ^ 2 • gradHull J (x k) - {x k - x (k - 1)}) 0 :=
    inertialSeq_succ_of_ge_one J α h x₀ hk
  calc x (k + 1)
      = x k - (1 / (1 + α * h)) •
          (h ^ 2 • ∑ i, θ k i • gradient (fun y ↦ J y i) (x k) - (x k - x (k - 1))) := by
        rw [hrec, ← hproj]
    _ = x k + (1 / (1 + α * h)) • (x k - x (k - 1)) -
          ((1 / (1 + α * h)) * h ^ 2) • ∑ i, θ k i • gradient (fun y ↦ J y i) (x k) := by
        rw [smul_sub, smul_smul]; abel
    _ = x k + (1 / (1 + α * h)) • (x k - x (k - 1)) -
          (h ^ 2 / (1 + α * h)) • ∑ i, θ k i • gradient (fun y ↦ J y i) (x k) := by
        rw [one_div_mul_eq_div]

end InertialAlgorithm

section DiscreteInertialEnergy

/-- Discrete Lyapunov energy `E_{i,k} = J (x k) i + (1 / (2 * h ^ 2)) * ‖x k - x (k - 1)‖ ^ 2` for
the inertial multiobjective gradient method. -/
noncomputable def discreteInertialEnergy {H ι : Type*} [NormedAddCommGroup H] (J : H → ι → ℝ)
    (h : ℝ) (i : ι) (x : ℕ → H) (k : ℕ) : ℝ :=
  J (x k) i + (1 / (2 * h ^ 2)) * ‖x k - x (k - 1)‖ ^ 2

/-- Unapplied definitional equality for `discreteInertialEnergy`. -/
theorem discreteInertialEnergy_def {H ι : Type*} [NormedAddCommGroup H] (J : H → ι → ℝ) (h : ℝ)
    (i : ι) (x : ℕ → H) :
    discreteInertialEnergy J h i x =
      fun k ↦ J (x k) i + (1 / (2 * h ^ 2)) * ‖x k - x (k - 1)‖ ^ 2 := by rfl

/-- Pointwise evaluation of `discreteInertialEnergy`. -/
@[simp, grind =] theorem discreteInertialEnergy_apply {H ι : Type*} [NormedAddCommGroup H]
    (J : H → ι → ℝ) (h : ℝ) (i : ι) (x : ℕ → H) (k : ℕ) :
    discreteInertialEnergy J h i x k =
      J (x k) i + (1 / (2 * h ^ 2)) * ‖x k - x (k - 1)‖ ^ 2 := by rfl

end DiscreteInertialEnergy

section AcceleratedMethod

/-- Nesterov extrapolation point `y^k = x^k + ((k - 1) / (k + 2)) • (x^k - x^{k-1})`. -/
noncomputable def accGradAuxY {H : Type*} [AddCommGroup H] [Module ℝ H] (x : ℕ → H) (k : ℕ) : H :=
  x k + (((k : ℝ) - 1) / ((k : ℝ) + 2)) • (x k - x (k - 1))

/-- Unapplied definitional equality for `accGradAuxY`. -/
theorem accGradAuxY_def {H : Type*} [AddCommGroup H] [Module ℝ H] (x : ℕ → H) :
    accGradAuxY x = fun k ↦ x k + (((k : ℝ) - 1) / ((k : ℝ) + 2)) • (x k - x (k - 1)) := by rfl

/-- Pointwise evaluation of `accGradAuxY`. -/
@[simp, grind =] theorem accGradAuxY_apply {H : Type*} [AddCommGroup H] [Module ℝ H] (x : ℕ → H)
    (k : ℕ) :
    accGradAuxY x k = x k + (((k : ℝ) - 1) / ((k : ℝ) + 2)) • (x k - x (k - 1)) := by rfl

section AccGradHilbert

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Canonical iterate sequence `(x^k)_{k ≥ 0}` of the accelerated multiobjective gradient method
with initial condition `x^0 = x^1 = x₀` and step size `s`. -/
noncomputable def accGradSeq (J : H → ι → ℝ) (s : ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | 1 => x₀
  | n + 2 =>
    let k := n + 1
    let xk := accGradSeq J s x₀ k
    let xprev := accGradSeq J s x₀ n
    let yk := xk + (((k : ℝ) - 1) / ((k : ℝ) + 2)) • (xk - xprev)
    xk - Optimization.metricProj
      (s • gradHull J yk - {(((k : ℝ) - 1) / ((k : ℝ) + 2)) • (xk - xprev)}) 0

/-- Initial iterate `accGradSeq J s x₀ 0 = x₀`. -/
@[simp, grind =] theorem accGradSeq_zero (J : H → ι → ℝ) (s : ℝ) (x₀ : H) :
    accGradSeq J s x₀ 0 = x₀ := by rfl

/-- First iterate `accGradSeq J s x₀ 1 = x₀`. -/
@[simp, grind =] theorem accGradSeq_one (J : H → ι → ℝ) (s : ℝ) (x₀ : H) :
    accGradSeq J s x₀ 1 = x₀ := by rfl

/-- Two-step recursion formula for `accGradSeq J s x₀ (n + 2)`. -/
@[simp, grind =] theorem accGradSeq_succ_succ (J : H → ι → ℝ) (s : ℝ) (x₀ : H) (n : ℕ) :
    accGradSeq J s x₀ (n + 2) =
      let k := n + 1
      let xk := accGradSeq J s x₀ k
      let xprev := accGradSeq J s x₀ n
      let yk := xk + (((k : ℝ) - 1) / ((k : ℝ) + 2)) • (xk - xprev)
      xk - Optimization.metricProj
        (s • gradHull J yk - {(((k : ℝ) - 1) / ((k : ℝ) + 2)) • (xk - xprev)}) 0 := by rfl

/-- Step recursion formula for `accGradSeq J s x₀ (k + 1)` for all `k ≥ 1`. -/
theorem accGradSeq_succ_of_ge_one (J : H → ι → ℝ) (s : ℝ) (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    accGradSeq J s x₀ (k + 1) = accGradSeq J s x₀ k - Optimization.metricProj
      (s • gradHull J (accGradAuxY (accGradSeq J s x₀) k) -
        {(((k : ℝ) - 1) / ((k : ℝ) + 2)) •
          (accGradSeq J s x₀ k - accGradSeq J s x₀ (k - 1))}) 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- Sequence-and-multiplier specification of the accelerated multiobjective gradient method
(Algorithm 1). -/
def IsAccMOGSeq [Fintype ι] (J : H → ι → ℝ) (s : ℝ) (x : ℕ → H) (θ : ℕ → ι → ℝ) : Prop :=
  x 0 = x 1 ∧ ∀ k ≥ 1, θ k ∈ unitSimplex ι ∧
    IsMinOn (fun w : ι → ℝ ↦
      ‖s • (∑ i, w i • gradient (fun y ↦ J y i) (accGradAuxY x k)) -
        (((k : ℝ) - 1) / ((k : ℝ) + 2)) • (x k - x (k - 1))‖ ^ 2)
      (unitSimplex ι) (θ k) ∧
    x (k + 1) = accGradAuxY x k - s • ∑ i, θ k i • gradient (fun y ↦ J y i) (accGradAuxY x k)

/-- Definitional equality for `IsAccMOGSeq`. -/
theorem isAccMOGSeq_def [Fintype ι] (J : H → ι → ℝ) (s : ℝ) (x : ℕ → H) (θ : ℕ → ι → ℝ) :
    IsAccMOGSeq J s x θ = (x 0 = x 1 ∧ ∀ k ≥ 1, θ k ∈ unitSimplex ι ∧
      IsMinOn (fun w : ι → ℝ ↦
        ‖s • (∑ i, w i • gradient (fun y ↦ J y i) (accGradAuxY x k)) -
          (((k : ℝ) - 1) / ((k : ℝ) + 2)) • (x k - x (k - 1))‖ ^ 2)
        (unitSimplex ι) (θ k) ∧
      x (k + 1) = accGradAuxY x k -
        s • ∑ i, θ k i • gradient (fun y ↦ J y i) (accGradAuxY x k)) := by rfl

/-- Equivalence characterization for `IsAccMOGSeq`. -/
@[simp, grind =] theorem isAccMOGSeq_iff [Fintype ι] {J : H → ι → ℝ} {s : ℝ} {x : ℕ → H}
    {θ : ℕ → ι → ℝ} :
    IsAccMOGSeq J s x θ ↔ x 0 = x 1 ∧ ∀ k ≥ 1, θ k ∈ unitSimplex ι ∧
      IsMinOn (fun w : ι → ℝ ↦
        ‖s • (∑ i, w i • gradient (fun y ↦ J y i) (accGradAuxY x k)) -
          (((k : ℝ) - 1) / ((k : ℝ) + 2)) • (x k - x (k - 1))‖ ^ 2)
        (unitSimplex ι) (θ k) ∧
      x (k + 1) = accGradAuxY x k -
        s • ∑ i, θ k i • gradient (fun y ↦ J y i) (accGradAuxY x k) := by rfl

/-- Every `IsAccMOGSeq` sequence satisfies the shifted metric-projection equation at step `k ≥ 1`.
-/
theorem IsAccMOGSeq.step_eq_sub_metricProj [Fintype ι] [Nonempty ι] {J : H → ι → ℝ} {s : ℝ}
    {x : ℕ → H} {θ : ℕ → ι → ℝ} (hx : IsAccMOGSeq J s x θ) {k : ℕ} (hk : 1 ≤ k) :
    x (k + 1) = x k - Optimization.metricProj
      (s • gradHull J (accGradAuxY x k) -
        {(((k : ℝ) - 1) / ((k : ℝ) + 2)) • (x k - x (k - 1))}) 0 := by
  rcases hx.2 k hk with ⟨hθ_mem, hθ_min, hstep⟩
  have hproj := (isMinOn_unitSimplex_norm_sq_iff_eq_metricProj J s (accGradAuxY x k)
    ((((k : ℝ) - 1) / ((k : ℝ) + 2)) • (x k - x (k - 1))) hθ_mem).mp hθ_min
  rw [hstep, ← hproj, accGradAuxY_apply]; abel

/-- Every `IsAccMOGSeq` sequence coincides with `accGradSeq J s (x 0)`. -/
theorem IsAccMOGSeq.eq_accGradSeq [Fintype ι] [Nonempty ι] {J : H → ι → ℝ} {s : ℝ}
    {x : ℕ → H} {θ : ℕ → ι → ℝ} (hx : IsAccMOGSeq J s x θ) (k : ℕ) :
    x k = accGradSeq J s (x 0) k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 => exact hx.1.symm
    | n + 2 =>
      have hstep := hx.step_eq_sub_metricProj (k := n + 1) (by omega)
      have hrec := accGradSeq_succ_of_ge_one J s (x 0) (k := n + 1) (by omega)
      rw [Nat.add_sub_cancel] at hstep hrec
      have ih1 : x (n + 1) = accGradSeq J s (x 0) (n + 1) := ih (n + 1) (by omega)
      have ih0 : x n = accGradSeq J s (x 0) n := ih n (by omega)
      have hy : accGradAuxY x (n + 1) = accGradAuxY (accGradSeq J s (x 0)) (n + 1) := by
        simp [accGradAuxY_apply, ih1, ih0]
      rw [hstep, hrec, hy, ih1, ih0]

/-- Existence of simplex multiplier sequences `θ` realizing `accGradSeq J s x₀`. -/
theorem exists_isAccMOGSeq_accGradSeq [Fintype ι] [Nonempty ι] (J : H → ι → ℝ) (s : ℝ) (x₀ : H) :
    ∃ θ : ℕ → ι → ℝ, IsAccMOGSeq J s (accGradSeq J s x₀) θ := by
  set x := accGradSeq J s x₀
  obtain ⟨θ, hθ⟩ := Classical.axiomOfChoice fun k : ℕ ↦
    exists_unitSimplex_isMinOn_eq_metricProj J s (accGradAuxY x k)
      ((((k : ℝ) - 1) / ((k : ℝ) + 2)) • (x k - x (k - 1)))
  refine ⟨θ, rfl, fun k hk ↦ ?_⟩
  rcases hθ k with ⟨hmem, hmin, hproj⟩
  refine ⟨hmem, hmin, ?_⟩
  have hrec : x (k + 1) = x k - Optimization.metricProj
      (s • gradHull J (accGradAuxY x k) -
        {(((k : ℝ) - 1) / ((k : ℝ) + 2)) • (x k - x (k - 1))}) 0 :=
    accGradSeq_succ_of_ge_one J s x₀ hk
  rw [hrec, ← hproj, accGradAuxY_apply]; abel

end AccGradHilbert

/-- Discrete energy sequence `E_{i,k} = J (x k) i + (1 / (2 * s)) * ‖x k - x (k - 1)‖ ^ 2` for
the accelerated multiobjective gradient method. -/
noncomputable def accGradEnergy {H ι : Type*} [NormedAddCommGroup H] (J : H → ι → ℝ) (s : ℝ)
    (i : ι) (x : ℕ → H) (k : ℕ) : ℝ :=
  J (x k) i + (1 / (2 * s)) * ‖x k - x (k - 1)‖ ^ 2

/-- Unapplied definitional equality for `accGradEnergy`. -/
theorem accGradEnergy_def {H ι : Type*} [NormedAddCommGroup H] (J : H → ι → ℝ) (s : ℝ) (i : ι)
    (x : ℕ → H) :
    accGradEnergy J s i x = fun k ↦ J (x k) i + (1 / (2 * s)) * ‖x k - x (k - 1)‖ ^ 2 := by rfl

/-- Pointwise evaluation of `accGradEnergy`. -/
@[simp, grind =] theorem accGradEnergy_apply {H ι : Type*} [NormedAddCommGroup H] (J : H → ι → ℝ)
    (s : ℝ) (i : ι) (x : ℕ → H) (k : ℕ) :
    accGradEnergy J s i x k = J (x k) i + (1 / (2 * s)) * ‖x k - x (k - 1)‖ ^ 2 := by rfl

/-- Merit-function gap sequence `σ_k(z) = min_i (J (x k) i - J z i)` along `x : ℕ → U`. -/
def sigmaSeq {U ι : Type*} [Fintype ι] [Nonempty ι] (J : U → ι → ℝ) (x : ℕ → U) (k : ℕ)
    (z : U) : ℝ := Multiobjective.meritStepGap J (x k) z

/-- Unapplied definitional equality for `sigmaSeq`. -/
theorem sigmaSeq_def {U ι : Type*} [Fintype ι] [Nonempty ι] (J : U → ι → ℝ) (x : ℕ → U) :
    sigmaSeq J x = fun k z ↦ Multiobjective.meritStepGap J (x k) z := by rfl

/-- Pointwise evaluation of `sigmaSeq`. -/
@[simp, grind =] theorem sigmaSeq_apply {U ι : Type*} [Fintype ι] [Nonempty ι] (J : U → ι → ℝ)
    (x : ℕ → U) (k : ℕ) (z : U) : sigmaSeq J x k z = Multiobjective.meritStepGap J (x k) z := by
  rfl

end AcceleratedMethod

section SubproblemFreeAndBacktracking

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Sequence-and-index specification of the accelerated multiobjective gradient method without
quadratic subproblems (Algorithm 2). -/
def IsAccMOGWithoutQPSeq (J : H → ι → ℝ) (s : ℝ) (x : ℕ → H) (j : ℕ → ι) : Prop :=
  x 0 = x 1 ∧ ∀ k ≥ 1,
    (∀ i, ⟪gradient (fun y ↦ J y i) (accGradAuxY x k), x k - x (k - 1)⟫_ℝ ≤
      ⟪gradient (fun y ↦ J y (j k)) (accGradAuxY x k), x k - x (k - 1)⟫_ℝ) ∧
    x (k + 1) = accGradAuxY x k - s • gradient (fun y ↦ J y (j k)) (accGradAuxY x k)

/-- Definitional equality for `IsAccMOGWithoutQPSeq`. -/
theorem isAccMOGWithoutQPSeq_def (J : H → ι → ℝ) (s : ℝ) (x : ℕ → H) (j : ℕ → ι) :
    IsAccMOGWithoutQPSeq J s x j = (x 0 = x 1 ∧ ∀ k ≥ 1,
      (∀ i, ⟪gradient (fun y ↦ J y i) (accGradAuxY x k), x k - x (k - 1)⟫_ℝ ≤
        ⟪gradient (fun y ↦ J y (j k)) (accGradAuxY x k), x k - x (k - 1)⟫_ℝ) ∧
      x (k + 1) = accGradAuxY x k - s • gradient (fun y ↦ J y (j k)) (accGradAuxY x k)) := by rfl

/-- Equivalence characterization for `IsAccMOGWithoutQPSeq`. -/
@[simp, grind =] theorem isAccMOGWithoutQPSeq_iff {J : H → ι → ℝ} {s : ℝ} {x : ℕ → H}
    {j : ℕ → ι} :
    IsAccMOGWithoutQPSeq J s x j ↔ x 0 = x 1 ∧ ∀ k ≥ 1,
      (∀ i, ⟪gradient (fun y ↦ J y i) (accGradAuxY x k), x k - x (k - 1)⟫_ℝ ≤
        ⟪gradient (fun y ↦ J y (j k)) (accGradAuxY x k), x k - x (k - 1)⟫_ℝ) ∧
      x (k + 1) = accGradAuxY x k - s • gradient (fun y ↦ J y (j k)) (accGradAuxY x k) := by rfl

/-- Multiobjective quadratic backtracking condition at base point `w` along step direction `d` with
step size `s`. -/
def SatisfiesBacktrackCond (J : H → ι → ℝ) (w d : H) (s : ℝ) : Prop :=
  ∀ i, J (w - s • d) i ≤ J w i - s * ⟪gradient (fun y ↦ J y i) w, d⟫_ℝ + (s / 2) * ‖d‖ ^ 2

/-- Definitional equality for `SatisfiesBacktrackCond`. -/
theorem satisfiesBacktrackCond_def (J : H → ι → ℝ) (w d : H) (s : ℝ) :
    SatisfiesBacktrackCond J w d s =
      (∀ i, J (w - s • d) i ≤
        J w i - s * ⟪gradient (fun y ↦ J y i) w, d⟫_ℝ + (s / 2) * ‖d‖ ^ 2) := by rfl

/-- Equivalence characterization for `SatisfiesBacktrackCond`. -/
@[simp, grind =] theorem satisfiesBacktrackCond_iff {J : H → ι → ℝ} {w d : H} {s : ℝ} :
    SatisfiesBacktrackCond J w d s ↔
      ∀ i, J (w - s • d) i ≤
        J w i - s * ⟪gradient (fun y ↦ J y i) w, d⟫_ℝ + (s / 2) * ‖d‖ ^ 2 := by rfl

/-- Sufficient condition `s * L ≤ 1` (`0 ≤ s`) for `SatisfiesBacktrackCond J w d s` on a convex set
`S` where `HasLipschitzGradOn L S J` holds. -/
theorem HasLipschitzGradOn.satisfiesBacktrackCond {L : ℝ} {S : Set H} {J : H → ι → ℝ}
    (hJ : HasLipschitzGradOn L S J) (hS : Convex ℝ S) {w d : H} {s : ℝ}
    (hw : w ∈ S) (hstep : w - s • d ∈ S) (hs : 0 ≤ s) (hsL : s * L ≤ 1) :
    SatisfiesBacktrackCond J w d s := fun i ↦ by
  have hdesc := hJ.apply_le_add_inner_add_div_norm_sq hS hw hstep i
  have hsub : w - s • d - w = -(s • d) := by abel
  simp only [hsub, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    Real.norm_of_nonneg hs, mul_pow] at hdesc
  have hquad : (L / 2) * (s ^ 2 * ‖d‖ ^ 2) ≤ (s / 2) * ‖d‖ ^ 2 := by
    have hsl2 : L * s ^ 2 ≤ s := by nlinarith
    nlinarith [sq_nonneg ‖d‖]
  linarith

end SubproblemFreeAndBacktracking

end DiscreteSchemes

end Papers.arxiv_2207_12707
