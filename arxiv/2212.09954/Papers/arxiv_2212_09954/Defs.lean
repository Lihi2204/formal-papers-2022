module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kramkov, Mihai Sîrbu, "Singularities
   of Fitzpatrick and convex functions", arXiv:2212.09954, https://arxiv.org/abs/2212.09954.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.ClusterSubdiff
public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Singularities of Fitzpatrick and convex functions: Core Definitions

Core definitions and API lemmas for Sections 1–3 of Kramkov and Sîrbu, *Singularities of
Fitzpatrick and convex functions* (`arXiv:2212.09954`).

## Main declarations

* `HasLinearGrowth`, `domGradReal`, `domGrad`, `rangeGrad`: linear growth and gradient domains.
* `splitCoord`, `dropCoord`, `insertCoord`: isometric coordinate splitting on `ℝ^{n+1}`.
* `normalizedCompactClass` (`𝒞^j`), `rescaleSet` (`θ^j`), `ccSurfaceFamily` (`ℋ^j_C`).
* `IsRegularNormal`, `IsNormal`: Rockafellar–Wets regular and limiting normal vectors.
* `envelopeFun` (`f_A`), `argMaxEnvelope` (`Arg_A`), `pairSingSet` (`Σ_{C₁,C₂}`).
* `multivaluedDom`, `coordSingSet` (`Σ^j_A`), `singSet` (`Σ`),
  `clarkeConvexSubdiff` (`\overline{∂}`).

## Source correspondence

Definitions correspond to Sections 1–3 (`main.tex` lines 290–729) of `arXiv:2212.09954`.

## Formalization Notes

None in definitions.
-/

namespace Papers.arxiv_2212_09954

open Filter Topology
open scoped InnerProductSpace

public section

/-! ### Linear growth, domains, and coordinate splitting -/

/-- A real-valued function `g` on a normed group has linear growth if there exists `K > 0`
such that `|g x| ≤ K * (1 + ‖x‖)` everywhere. -/
def HasLinearGrowth {E : Type*} [NormedAddCommGroup E] (g : E → ℝ) : Prop :=
  ∃ K > (0 : ℝ), ∀ x : E, |g x| ≤ K * (1 + ‖x‖)

/-- Definitional unfolding of `HasLinearGrowth`. -/
theorem hasLinearGrowth_def {E : Type*} [NormedAddCommGroup E] (g : E → ℝ) :
    HasLinearGrowth g ↔ ∃ K > (0 : ℝ), ∀ x : E, |g x| ≤ K * (1 + ‖x‖) := by rfl

@[simp]
theorem hasLinearGrowth_iff {E : Type*} [NormedAddCommGroup E] {g : E → ℝ} :
    HasLinearGrowth g ↔ ∃ K > (0 : ℝ), ∀ x : E, |g x| ≤ K * (1 + ‖x‖) := by rfl

/-- Domain of differentiability for a real-valued function. -/
def domGradReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : E → ℝ) : Set E :=
  {x | DifferentiableAt ℝ g x}

/-- Definitional unfolding of `domGradReal`. -/
theorem domGradReal_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : E → ℝ) :
    domGradReal g = {x | DifferentiableAt ℝ g x} := by rfl

@[simp]
theorem mem_domGradReal_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x : E} :
    x ∈ domGradReal g ↔ DifferentiableAt ℝ g x := by rfl

/-- Domain of differentiability of an extended-real function inside the interior of its effective
domain `{z | f z ≠ ⊤}`. -/
def domGrad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) : Set E :=
  {x ∈ interior {z | f z ≠ ⊤} | DifferentiableAt ℝ (fun z ↦ (f z).toReal) x}

/-- Definitional unfolding of `domGrad`. -/
theorem domGrad_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) :
    domGrad f = {x ∈ interior {z | f z ≠ ⊤} | DifferentiableAt ℝ (fun z ↦ (f z).toReal) x} := by
  rfl

@[simp]
theorem mem_domGrad_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {x : E} :
    x ∈ domGrad f ↔
      x ∈ interior {z | f z ≠ ⊤} ∧ DifferentiableAt ℝ (fun z ↦ (f z).toReal) x := by rfl

/-- Image of `domGrad f` under the gradient of `(fun z ↦ (f z).toReal)`. -/
noncomputable def rangeGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → EReal) : Set E :=
  gradient (fun z ↦ (f z).toReal) '' domGrad f

/-- Definitional unfolding of `rangeGrad`. -/
theorem rangeGrad_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → EReal) :
    rangeGrad f = gradient (fun z ↦ (f z).toReal) '' domGrad f := by rfl

@[simp]
theorem mem_rangeGrad_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → EReal} {y : E} :
    y ∈ rangeGrad f ↔ ∃ x ∈ domGrad f, gradient (fun z ↦ (f z).toReal) x = y := by rfl

/-- Linear isometric equivalence splitting off coordinate `j : Fin (n + 1)` from
`EuclideanSpace ℝ (Fin (n + 1))` into `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))`. -/
noncomputable def splitCoord {n : ℕ} (j : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) where
  toFun x := WithLp.toLp 2 (x j, WithLp.toLp 2 (fun i : Fin n ↦ x (j.succAbove i)))
  invFun p := WithLp.toLp 2 (j.insertNth (WithLp.ofLp p).1 (fun i : Fin n ↦ (WithLp.ofLp p).2 i))
  left_inv x := by
    ext k
    refine Fin.succAboveCases j ?_ ?_ k
    · simp
    · intro i
      simp
  right_inv p := by
    rcases p with ⟨⟨t, u⟩⟩
    dsimp only
    congr 1
    exact Prod.ext (by simp [Fin.insertNth_apply_same])
      (by ext i; simp [Fin.insertNth_apply_succAbove])
  map_add' x y := by
    congr 1
  map_smul' c x := by
    congr 1
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [WithLp.prod_inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    change x j * x j + ∑ i : Fin n, x (j.succAbove i) * x (j.succAbove i) =
      ∑ k : Fin (n + 1), x k * x k
    rw [← Fin.sum_univ_succAbove (fun k : Fin (n + 1) ↦ x k * x k) j]

/-- Projection dropping the `j`-th coordinate of `x : EuclideanSpace ℝ (Fin (n + 1))`. -/
noncomputable def dropCoord {n : ℕ} (j : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin n) :=
  (splitCoord j x).snd

/-- Insertion of scalar `t` at coordinate `j` into `u : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def insertCoord {n : ℕ} (j : Fin (n + 1)) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (splitCoord j).symm (WithLp.toLp 2 (t, u))

@[simp]
theorem splitCoord_apply_fst {n : ℕ} (j : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (splitCoord j x).fst = x j := by rfl

@[simp]
theorem splitCoord_apply_snd {n : ℕ} (j : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (splitCoord j x).snd = dropCoord j x := by rfl

/-- The inverse of `splitCoord j` sends `(t, u)` to `insertCoord j t u`. -/
theorem splitCoord_symm_toLp {n : ℕ} (j : Fin (n + 1)) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    (splitCoord j).symm (WithLp.toLp 2 (t, u)) = insertCoord j t u := by rfl

@[simp]
theorem splitCoord_insertCoord {n : ℕ} (j : Fin (n + 1)) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    splitCoord j (insertCoord j t u) = WithLp.toLp 2 (t, u) := by
  simp [insertCoord]

@[simp]
theorem dropCoord_apply {n : ℕ} (j : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin n) :
    dropCoord j x i = x (j.succAbove i) := by rfl

@[simp]
theorem insertCoord_apply_self {n : ℕ} (j : Fin (n + 1)) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    insertCoord j t u j = t := by
  change (@Fin.insertNth n (fun _ ↦ ℝ) j t (fun i : Fin n ↦ u i)) j = t
  simp

@[simp]
theorem insertCoord_apply_succAbove {n : ℕ} (j : Fin (n + 1)) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    insertCoord j t u (j.succAbove i) = u i := by
  change (@Fin.insertNth n (fun _ ↦ ℝ) j t (fun k : Fin n ↦ u k)) (j.succAbove i) = u i
  simp

@[simp]
theorem insertCoord_dropCoord {n : ℕ} (j : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    insertCoord j (x j) (dropCoord j x) = x := by
  ext k
  refine Fin.succAboveCases j ?_ ?_ k
  · simp
  · intro i
    simp

@[simp]
theorem dropCoord_insertCoord {n : ℕ} (j : Fin (n + 1)) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    dropCoord j (insertCoord j t u) = u := by
  ext i
  simp

/-- Dropping coordinate `j` distributes over vector addition. -/
theorem dropCoord_add {n : ℕ} (j : Fin (n + 1)) (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    dropCoord j (x + y) = dropCoord j x + dropCoord j y := by
  ext i
  simp

/-- Dropping coordinate `j` distributes over vector subtraction. -/
theorem dropCoord_sub {n : ℕ} (j : Fin (n + 1)) (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    dropCoord j (x - y) = dropCoord j x - dropCoord j y := by
  ext i
  simp

/-- Dropping coordinate `j` commutes with scalar multiplication. -/
theorem dropCoord_smul {n : ℕ} (j : Fin (n + 1)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    dropCoord j (c • x) = c • dropCoord j x := by
  ext i
  simp

/-- Inserting coordinate `j` is additive in the scalar and remaining vector. -/
theorem insertCoord_add {n : ℕ} (j : Fin (n + 1)) (t₁ t₂ : ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin n)) :
    insertCoord j (t₁ + t₂) (u₁ + u₂) = insertCoord j t₁ u₁ + insertCoord j t₂ u₂ := by
  dsimp [insertCoord]
  rw [← map_add]
  congr 1

/-- Inserting coordinate `j` preserves subtraction in both components. -/
theorem insertCoord_sub {n : ℕ} (j : Fin (n + 1)) (t₁ t₂ : ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin n)) :
    insertCoord j (t₁ - t₂) (u₁ - u₂) = insertCoord j t₁ u₁ - insertCoord j t₂ u₂ := by
  dsimp [insertCoord]
  rw [← map_sub]
  congr 1

/-- Inserting coordinate `j` commutes with scalar multiplication. -/
theorem insertCoord_smul {n : ℕ} (j : Fin (n + 1)) (c t : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    insertCoord j (c * t) (c • u) = c • insertCoord j t u := by
  dsimp [insertCoord]
  rw [← map_smul]
  congr 1

/-- Inner product decomposition along coordinate `j` and its complement. -/
theorem inner_insertCoord {n : ℕ} (j : Fin (n + 1)) (t₁ t₂ : ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin n)) :
    ⟪insertCoord j t₁ u₁, insertCoord j t₂ u₂⟫_ℝ = t₁ * t₂ + ⟪u₁, u₂⟫_ℝ := by
  have h : ⟪insertCoord j t₁ u₁, insertCoord j t₂ u₂⟫_ℝ =
      ⟪splitCoord j (insertCoord j t₁ u₁), splitCoord j (insertCoord j t₂ u₂)⟫_ℝ :=
    ((splitCoord j).inner_map_map _ _).symm
  rw [h, splitCoord_insertCoord, splitCoord_insertCoord, WithLp.prod_inner_apply]
  simp [mul_comm]

/-- Euclidean norm squared decomposition along coordinate `j` and its complement. -/
theorem norm_sq_insertCoord {n : ℕ} (j : Fin (n + 1)) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    ‖insertCoord j t u‖ ^ 2 = t ^ 2 + ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_insertCoord, real_inner_self_eq_norm_sq]
  ring

/-- Dropping coordinate `j` does not increase the Euclidean norm. -/
theorem norm_dropCoord_le {n : ℕ} (j : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖dropCoord j x‖ ≤ ‖x‖ := by
  have hsq : ‖dropCoord j x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hx := norm_sq_insertCoord j (x j) (dropCoord j x)
    rw [insertCoord_dropCoord] at hx
    nlinarith [sq_nonneg (x j)]
  exact le_of_sq_le_sq hsq (norm_nonneg x)

/-- Each coordinate has absolute value at most the Euclidean norm. -/
theorem abs_coord_le_norm {n : ℕ} (j : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    |x j| ≤ ‖x‖ := by
  have hsq : |x j| ^ 2 ≤ ‖x‖ ^ 2 := by
    have hx := norm_sq_insertCoord j (x j) (dropCoord j x)
    rw [insertCoord_dropCoord] at hx
    rw [sq_abs]
    nlinarith [sq_nonneg ‖dropCoord j x‖]
  exact le_of_sq_le_sq hsq (norm_nonneg x)

/-- Continuity of dropping coordinate `j`. -/
theorem continuous_dropCoord {n : ℕ} (j : Fin (n + 1)) :
    Continuous (dropCoord j : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n)) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε, hε, fun {y} hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  rw [← dropCoord_sub]
  exact (norm_dropCoord_le j (y - x)).trans_lt hy

/-- Joint continuity of inserting scalar `t` at coordinate `j` into `u`. -/
theorem continuous_insertCoord {n : ℕ} (j : Fin (n + 1)) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ insertCoord j p.1 p.2) := by
  exact (splitCoord j).symm.continuous.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous

/-- Continuous linear map dropping the `j`-th coordinate. -/
noncomputable def dropCoordCLM {n : ℕ} (j : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := dropCoord j
  map_add' := dropCoord_add j
  map_smul' := dropCoord_smul j
  cont := continuous_dropCoord j

@[simp]
theorem dropCoordCLM_apply {n : ℕ} (j : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    dropCoordCLM j x = dropCoord j x := by rfl

/-- Differentiability and gradient formula for
`z ↦ z j + g₁ (dropCoord j z) - g₂ (dropCoord j z)`. -/
theorem gradient_add_comp_dropCoord {n : ℕ} (j : Fin (n + 1))
    (g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin (n + 1)))
    (hg₁ : DifferentiableAt ℝ g₁ (dropCoord j x))
    (hg₂ : DifferentiableAt ℝ g₂ (dropCoord j x)) :
    DifferentiableAt ℝ (fun z ↦ z j + g₁ (dropCoord j z) - g₂ (dropCoord j z)) x ∧
      gradient (fun z ↦ z j + g₁ (dropCoord j z) - g₂ (dropCoord j z)) x =
        insertCoord j 1 (gradient g₁ (dropCoord j x) - gradient g₂ (dropCoord j x)) := by
  have hc : HasGradientAt
      (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ (EuclideanSpace.proj (𝕜 := ℝ) j) z)
      (insertCoord j 1 0) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hL : (EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) =
        InnerProductSpace.toDual ℝ _ (insertCoord j 1 0) := by
      ext z
      nth_rw 2 [← insertCoord_dropCoord j z]
      rw [InnerProductSpace.toDual_apply_apply, inner_insertCoord]
      simp
    rw [← hL]
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have h1 : HasGradientAt (fun z ↦ g₁ (dropCoord j z))
      (insertCoord j 0 (gradient g₁ (dropCoord j x))) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hcomp := (hg₁.hasGradientAt.hasFDerivAt).comp x (dropCoordCLM j).hasFDerivAt
    have hL : (InnerProductSpace.toDual ℝ _ (gradient g₁ (dropCoord j x))).comp
        (dropCoordCLM j) =
        InnerProductSpace.toDual ℝ _ (insertCoord j 0 (gradient g₁ (dropCoord j x))) := by
      ext z
      nth_rw 2 [← insertCoord_dropCoord j z]
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, dropCoordCLM_apply,
        InnerProductSpace.toDual_apply_apply, inner_insertCoord, zero_mul, zero_add]
    rwa [← hL]
  have h2 : HasGradientAt (fun z ↦ g₂ (dropCoord j z))
      (insertCoord j 0 (gradient g₂ (dropCoord j x))) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hcomp := (hg₂.hasGradientAt.hasFDerivAt).comp x (dropCoordCLM j).hasFDerivAt
    have hL : (InnerProductSpace.toDual ℝ _ (gradient g₂ (dropCoord j x))).comp
        (dropCoordCLM j) =
        InnerProductSpace.toDual ℝ _ (insertCoord j 0 (gradient g₂ (dropCoord j x))) := by
      ext z
      nth_rw 2 [← insertCoord_dropCoord j z]
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, dropCoordCLM_apply,
        InnerProductSpace.toDual_apply_apply, inner_insertCoord, zero_mul, zero_add]
    rwa [← hL]
  have hvec : insertCoord j 1 0 + insertCoord j 0 (gradient g₁ (dropCoord j x)) -
      insertCoord j 0 (gradient g₂ (dropCoord j x)) =
      insertCoord j 1 (gradient g₁ (dropCoord j x) - gradient g₂ (dropCoord j x)) := by
    rw [← insertCoord_add, ← insertCoord_sub]
    simp
  have hall : HasGradientAt (fun z ↦ z j + g₁ (dropCoord j z) - g₂ (dropCoord j z))
      (insertCoord j 1 (gradient g₁ (dropCoord j x) - gradient g₂ (dropCoord j x))) x := by
    rw [hasGradientAt_iff_hasFDerivAt, ← hvec, map_sub, map_add]
    exact (hc.hasFDerivAt.add h1.hasFDerivAt).sub h2.hasFDerivAt
  exact ⟨hall.differentiableAt, hall.gradient⟩

/-! ### Normalized compacts, rescaling, and `c-c` surface families -/

/-- Class `𝒞^j` of compact subsets of `ℝ^{n+1}` whose `j`-th coordinate is identically `1`. -/
def normalizedCompactClass {n : ℕ} (j : Fin (n + 1)) :
    Set (Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
  {C | IsCompact C ∧ ∀ y ∈ C, y j = 1}

/-- Definitional unfolding of `normalizedCompactClass`. -/
theorem normalizedCompactClass_def {n : ℕ} (j : Fin (n + 1)) :
    normalizedCompactClass j = {C | IsCompact C ∧ ∀ y ∈ C, y j = 1} := by rfl

@[simp]
theorem mem_normalizedCompactClass_iff {n : ℕ} {j : Fin (n + 1)}
    {C : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    C ∈ normalizedCompactClass j ↔ IsCompact C ∧ ∀ y ∈ C, y j = 1 := by rfl

/-- Rescaling operator `θ^j(C) = {y / y^j | y ∈ C}`. Intended for sets `C ⊆ {y | y^j > 0}`. -/
noncomputable def rescaleSet {n : ℕ} (j : Fin (n + 1))
    (C : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  (fun y ↦ (y j)⁻¹ • y) '' C

/-- Definitional unfolding of `rescaleSet`. -/
theorem rescaleSet_def {n : ℕ} (j : Fin (n + 1))
    (C : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    rescaleSet j C = (fun y ↦ (y j)⁻¹ • y) '' C := by rfl

@[simp]
theorem mem_rescaleSet_iff {n : ℕ} {j : Fin (n + 1)}
    {C : Set (EuclideanSpace ℝ (Fin (n + 1)))} {w : EuclideanSpace ℝ (Fin (n + 1))} :
    w ∈ rescaleSet j C ↔ ∃ y ∈ C, (y j)⁻¹ • y = w := by rfl

/-- Predicate recording that `h(x) = x^j + g₁(x^{-j}) - g₂(x^{-j})` is a difference-of-convex
representation on `ℝ^{n+1}` with normal directions in `C` on `dom ∇g₁ ∩ dom ∇g₂`. -/
def HasCCDecompWith {n : ℕ} (j : Fin (n + 1))
    (C : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ConvexOn ℝ Set.univ g₁ ∧ HasLinearGrowth g₁ ∧
    ConvexOn ℝ Set.univ g₂ ∧ HasLinearGrowth g₂ ∧
    (∀ x, h x = x j + g₁ (dropCoord j x) - g₂ (dropCoord j x)) ∧
    (∀ x, dropCoord j x ∈ domGradReal g₁ ∩ domGradReal g₂ → gradient h x ∈ C)

/-- Definitional unfolding of `HasCCDecompWith`. -/
theorem hasCCDecompWith_def {n : ℕ} (j : Fin (n + 1))
    (C : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasCCDecompWith j C h g₁ g₂ ↔
      ConvexOn ℝ Set.univ g₁ ∧ HasLinearGrowth g₁ ∧
      ConvexOn ℝ Set.univ g₂ ∧ HasLinearGrowth g₂ ∧
      (∀ x, h x = x j + g₁ (dropCoord j x) - g₂ (dropCoord j x)) ∧
      (∀ x, dropCoord j x ∈ domGradReal g₁ ∩ domGradReal g₂ → gradient h x ∈ C) := by rfl

/-- Family `ℋ^j_C` of functions `h` admitting a difference-of-convex decomposition with
`∇h(x) ∈ C` whenever `x^{-j} ∈ dom ∇g₁ ∩ dom ∇g₂`. -/
def ccSurfaceFamily {n : ℕ} (j : Fin (n + 1))
    (C : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Set (EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :=
  {h | ∃ g₁ g₂, HasCCDecompWith j C h g₁ g₂}

/-- Definitional unfolding of `ccSurfaceFamily`. -/
theorem ccSurfaceFamily_def {n : ℕ} (j : Fin (n + 1))
    (C : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    ccSurfaceFamily j C = {h | ∃ g₁ g₂, HasCCDecompWith j C h g₁ g₂} := by rfl

@[simp]
theorem mem_ccSurfaceFamily_iff {n : ℕ} {j : Fin (n + 1)}
    {C : Set (EuclideanSpace ℝ (Fin (n + 1)))} {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} :
    h ∈ ccSurfaceFamily j C ↔ ∃ g₁ g₂, HasCCDecompWith j C h g₁ g₂ := by rfl

/-! ### Regular normals, limiting normals, envelopes, and singular sets -/

/-- A vector `w` is a regular (Fréchet) normal to `H` at `x` when its dual functional belongs to
`VariationalAnalysis.frechetNormalCone H x`. -/
noncomputable def IsRegularNormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (H : Set E) (x w : E) : Prop :=
  InnerProductSpace.toDual ℝ E w ∈ VariationalAnalysis.frechetNormalCone H x

/-- Definitional unfolding of `IsRegularNormal`. -/
theorem isRegularNormal_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (H : Set E) (x w : E) :
    IsRegularNormal H x w ↔
      InnerProductSpace.toDual ℝ E w ∈ VariationalAnalysis.frechetNormalCone H x := by rfl

theorem isRegularNormal_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {H : Set E} {x w : E} :
    IsRegularNormal H x w ↔
      x ∈ H ∧ ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝[H] x, ⟪w, y - x⟫_ℝ ≤ ε * ‖y - x‖ := by
  simp [IsRegularNormal, VariationalAnalysis.mem_frechetNormalCone_iff]

/-- A vector `w` is a (limiting) normal to `H` at `x` when its dual functional belongs to
`VariationalAnalysis.limitingNormalCone H x`. -/
noncomputable def IsNormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (H : Set E) (x w : E) : Prop :=
  InnerProductSpace.toDual ℝ E w ∈ VariationalAnalysis.limitingNormalCone H x

/-- Definitional unfolding of `IsNormal`. -/
theorem isNormal_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (H : Set E) (x w : E) :
    IsNormal H x w ↔
      InnerProductSpace.toDual ℝ E w ∈ VariationalAnalysis.limitingNormalCone H x := by rfl

theorem isNormal_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {H : Set E} {x w : E} :
    IsNormal H x w ↔ ∃ (u wSeq : ℕ → E), (∀ k, IsRegularNormal H (u k) (wSeq k)) ∧
      Tendsto u atTop (𝓝 x) ∧ Tendsto wSeq atTop (𝓝 w) := by
  rw [isNormal_def, VariationalAnalysis.mem_limitingNormalCone_iff]
  constructor
  · rintro ⟨u, η, hη, hu, hlim⟩
    refine ⟨u, fun k ↦ (InnerProductSpace.toDual ℝ E).symm (η k), fun k ↦ ?_, hu, ?_⟩
    · simpa [IsRegularNormal] using hη k
    · have h := (InnerProductSpace.toDual ℝ E).symm.continuous.continuousAt.tendsto.comp hlim
      rw [LinearIsometryEquiv.symm_apply_apply] at h
      exact h
  · rintro ⟨u, wSeq, hw, hu, hlim⟩
    refine ⟨u, fun k ↦ InnerProductSpace.toDual ℝ E (wSeq k), hw, hu, ?_⟩
    exact (InnerProductSpace.toDual ℝ E).continuous.continuousAt.tendsto.comp hlim

/-- Pairwise singular set `Σ_{C₁, C₂}(Ψ) = {x | Ψ x ∩ C₁ ≠ ∅ ∧ Ψ x ∩ C₂ ≠ ∅}`. -/
def pairSingSet {E F : Type*} (Ψ : E → Set F) (C₁ C₂ : Set F) : Set E :=
  {x | (Ψ x ∩ C₁).Nonempty ∧ (Ψ x ∩ C₂).Nonempty}

/-- Definitional unfolding of `pairSingSet`. -/
theorem pairSingSet_def {E F : Type*} (Ψ : E → Set F) (C₁ C₂ : Set F) :
    pairSingSet Ψ C₁ C₂ = {x | (Ψ x ∩ C₁).Nonempty ∧ (Ψ x ∩ C₂).Nonempty} := by rfl

@[simp]
theorem mem_pairSingSet_iff {E F : Type*} {Ψ : E → Set F} {C₁ C₂ : Set F} {x : E} :
    x ∈ pairSingSet Ψ C₁ C₂ ↔ (Ψ x ∩ C₁).Nonempty ∧ (Ψ x ∩ C₂).Nonempty := by rfl

/-- Compact/closed convex envelope `f_A(x) = sup_{y ∈ A} (⟪x, y⟫ - f^*(y))`. -/
noncomputable def envelopeFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (A : Set E) (x : E) : EReal :=
  TauCeti.fenchelConjugate (innerₗ E)
    (fun y ↦ @ite EReal (y ∈ A) (Classical.propDecidable _)
      (TauCeti.fenchelConjugate (innerₗ E) f y) ⊤) x

/-- Definitional unfolding of `envelopeFun`. -/
theorem envelopeFun_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (A : Set E) (x : E) :
    envelopeFun f A x = TauCeti.fenchelConjugate (innerₗ E)
      (fun y ↦ @ite EReal (y ∈ A) (Classical.propDecidable _)
        (TauCeti.fenchelConjugate (innerₗ E) f y) ⊤) x := by rfl

theorem envelopeFun_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (A : Set E) (x : E) :
    envelopeFun f A x =
      ⨆ y ∈ A, ((⟪x, y⟫_ℝ : EReal) - TauCeti.fenchelConjugate (innerₗ E) f y) := by
  classical
  rw [envelopeFun_def, TauCeti.fenchelConjugate_apply]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun y ↦ ?_
    by_cases hy : y ∈ A
    · simp only [hy, ↓reduceIte, innerₗ_apply_apply]
      rw [real_inner_comm]
      exact le_iSup₂ (f := fun z _ ↦
        ((⟪x, z⟫_ℝ : EReal) - TauCeti.fenchelConjugate (innerₗ E) f z)) y hy
    · simp [hy, EReal.sub_top]
  · refine iSup₂_le fun y hy ↦ ?_
    have hle := le_iSup (fun z ↦ (innerₗ E z x : EReal) -
      (if z ∈ A then TauCeti.fenchelConjugate (innerₗ E) f z else ⊤)) y
    simpa [hy, innerₗ_apply_apply, real_inner_comm] using hle

/-- Maximizing set `Arg_A(x) = argmax_{y ∈ A} (⟪x, y⟫ - f^*(y))`, restricted to `y ∈ dom f^*`. -/
noncomputable def argMaxEnvelope {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (A : Set E) (x : E) : Set E :=
  {y ∈ A | TauCeti.fenchelConjugate (innerₗ E) f y ≠ ⊤ ∧
    ∀ z ∈ A, ((⟪x, z⟫_ℝ : EReal) - TauCeti.fenchelConjugate (innerₗ E) f z) ≤
      ((⟪x, y⟫_ℝ : EReal) - TauCeti.fenchelConjugate (innerₗ E) f y)}

/-- Definitional unfolding of `argMaxEnvelope`. -/
theorem argMaxEnvelope_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (A : Set E) (x : E) :
    argMaxEnvelope f A x =
      {y ∈ A | TauCeti.fenchelConjugate (innerₗ E) f y ≠ ⊤ ∧
        ∀ z ∈ A, ((⟪x, z⟫_ℝ : EReal) - TauCeti.fenchelConjugate (innerₗ E) f z) ≤
          ((⟪x, y⟫_ℝ : EReal) - TauCeti.fenchelConjugate (innerₗ E) f y)} := by rfl

@[simp]
theorem mem_argMaxEnvelope_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → EReal} {A : Set E} {x y : E} :
    y ∈ argMaxEnvelope f A x ↔ y ∈ A ∧ TauCeti.fenchelConjugate (innerₗ E) f y ≠ ⊤ ∧
      ∀ z ∈ A, ((⟪x, z⟫_ℝ : EReal) - TauCeti.fenchelConjugate (innerₗ E) f z) ≤
        ((⟪x, y⟫_ℝ : EReal) - TauCeti.fenchelConjugate (innerₗ E) f y) := by rfl

/-- Effective domain `{x | (Ψ x).Nonempty}` of a set-valued map `Ψ`. -/
def multivaluedDom {E F : Type*} (Ψ : E → Set F) : Set E :=
  {x | (Ψ x).Nonempty}

/-- Definitional unfolding of `multivaluedDom`. -/
theorem multivaluedDom_def {E F : Type*} (Ψ : E → Set F) :
    multivaluedDom Ψ = {x | (Ψ x).Nonempty} := by rfl

@[simp]
theorem mem_multivaluedDom_iff {E F : Type*} {Ψ : E → Set F} {x : E} :
    x ∈ multivaluedDom Ψ ↔ (Ψ x).Nonempty := by rfl

/-- Coordinate singular set `Σ^j_A(Ψ)` of points where `Ψ x ∩ A` contains two elements
differing in the `j`-th coordinate. -/
def coordSingSet {n : ℕ} (j : Fin (n + 1))
    (A : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (Ψ : EuclideanSpace ℝ (Fin (n + 1)) → Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x ∈ multivaluedDom Ψ | ∃ y₁ ∈ Ψ x ∩ A, ∃ y₂ ∈ Ψ x ∩ A, y₁ j ≠ y₂ j}

/-- Definitional unfolding of `coordSingSet`. -/
theorem coordSingSet_def {n : ℕ} (j : Fin (n + 1))
    (A : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (Ψ : EuclideanSpace ℝ (Fin (n + 1)) → Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    coordSingSet j A Ψ =
      {x ∈ multivaluedDom Ψ | ∃ y₁ ∈ Ψ x ∩ A, ∃ y₂ ∈ Ψ x ∩ A, y₁ j ≠ y₂ j} := by rfl

@[simp]
theorem mem_coordSingSet_iff {n : ℕ} {j : Fin (n + 1)}
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {Ψ : EuclideanSpace ℝ (Fin (n + 1)) → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ coordSingSet j A Ψ ↔
      (Ψ x).Nonempty ∧ ∃ y₁ ∈ Ψ x ∩ A, ∃ y₂ ∈ Ψ x ∩ A, y₁ j ≠ y₂ j := by rfl

/-- Singular set `Σ(Ψ) = {x | (Ψ x).Nonempty ∧ ¬ (Ψ x).Subsingleton}`. -/
def singSet {E F : Type*} (Ψ : E → Set F) : Set E :=
  {x ∈ multivaluedDom Ψ | ¬ (Ψ x).Subsingleton}

/-- Definitional unfolding of `singSet`. -/
theorem singSet_def {E F : Type*} (Ψ : E → Set F) :
    singSet Ψ = {x ∈ multivaluedDom Ψ | ¬ (Ψ x).Subsingleton} := by rfl

@[simp]
theorem mem_singSet_iff {E F : Type*} {Ψ : E → Set F} {x : E} :
    x ∈ singSet Ψ ↔ (Ψ x).Nonempty ∧ ¬ (Ψ x).Subsingleton := by rfl

/-- Clarke-type convex subdifferential `\overline{∂} f(x) = cl conv (gradClusterSet f x)`. -/
noncomputable def clarkeConvexSubdiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → EReal) (x : E) : Set E :=
  closure (convexHull ℝ (ConvexAnalysis.gradClusterSet f x))

/-- Definitional unfolding of `clarkeConvexSubdiff`. -/
theorem clarkeConvexSubdiff_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → EReal) (x : E) :
    clarkeConvexSubdiff f x = closure (convexHull ℝ (ConvexAnalysis.gradClusterSet f x)) := by rfl

@[simp]
theorem mem_clarkeConvexSubdiff_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → EReal} {x y : E} :
    y ∈ clarkeConvexSubdiff f x ↔
      y ∈ closure (convexHull ℝ (ConvexAnalysis.gradClusterSet f x)) := by rfl

end

end Papers.arxiv_2212_09954
