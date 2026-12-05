module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petre Birtea, Ioana Gavra, "Parametric Lie
   group structures on the probabilistic simplex and generalized Compositional Data",
   arXiv:2206.03774, https://arxiv.org/abs/2206.03774, DOI:
   https://doi.org/10.1016/j.geomphys.2023.105061. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03774.LieExponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Induced Inner Products, Metric Isometry, and Projective Parametrization

Formalizes Section 2 Part III of Birtea and Gavra (`arXiv:2206.03774`, lines 296–346):
1. Euclidean subspace `zeroSumEuclidean ι` inside `EuclideanSpace ℝ ι` and `zeroSumToEuclidean`.
2. General induced inner product, norm, metric, bi-invariance, and linear isometry equivalence
   (`simplexInnerGen`, `simplexDistGen_biinvariant`, `simplexLogIsometryEquivGen`).
3. Canonical Euclidean metric (`instMetricSpaceSimplexQuotient` matching
   `instTopologicalSpaceSimplexQuotient`, `instInnerProductSpaceAdditiveSimplexQuotient`) and
   Theorem 2 (`simplexDist_biinvariant`, `simplexLogIsometryEquiv`, `simplexDist_sq_eq`).
4. Projective parametrization on `ℙ ℝ (ι → ℝ)`, Lemma 2 (`lemma2_projective_eq_log_neutralElem`),
   and converse (`neutralElem_orthantLog_eq`) for `2 ≤ Fintype.card ι`.

## Formalization Notes

None.
-/

public section

open Set Finset Filter Function
open scoped Topology Manifold LinearAlgebra.Projectivization InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2206_03774

/-! ### 1. Euclidean Hilbert Subspace on the Zero-Sum Tangent Space -/

section ZeroSumEuclidean

/-- The zero-sum hyperplane inside `EuclideanSpace ℝ ι`, carrying Mathlib's `L^2` inner product
and Euclidean norm. -/
def zeroSumEuclidean (ι : Type*) [Fintype ι] : Submodule ℝ (EuclideanSpace ℝ ι) where
  carrier := {ξ | ∑ i, ξ i = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply] at hx hy ⊢
    rw [Finset.sum_add_distrib, hx, hy, add_zero]
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at hx ⊢
    rw [← Finset.mul_sum, hx, mul_zero]

lemma zeroSumEuclidean_def (ι : Type*) [Fintype ι] :
    (zeroSumEuclidean ι : Set (EuclideanSpace ℝ ι)) = {ξ | ∑ i, ξ i = 0} := by
  rw [zeroSumEuclidean]; rfl

variable {ι : Type*} [Fintype ι]

@[simp] lemma mem_zeroSumEuclidean_iff {ξ : EuclideanSpace ℝ ι} :
    ξ ∈ zeroSumEuclidean ι ↔ ∑ i, ξ i = 0 := by
  rw [← SetLike.mem_coe, zeroSumEuclidean_def, Set.mem_ofPred_eq]

/-- Canonical continuous linear equivalence identifying `ZeroSumTangent ι` and
`zeroSumEuclidean ι`. -/
noncomputable def zeroSumToEuclidean : ZeroSumTangent ι ≃L[ℝ] zeroSumEuclidean ι :=
  let leq : ZeroSumTangent ι ≃ₗ[ℝ] zeroSumEuclidean ι :=
    { toFun := fun ξ ↦ ⟨(EuclideanSpace.equiv ι ℝ).symm ξ.1, by
        rw [mem_zeroSumEuclidean_iff]; exact Convexity.mem_zeroSumHyperplane.mp ξ.2⟩
      invFun := fun η ↦ ⟨EuclideanSpace.equiv ι ℝ η.1, by
        rw [Convexity.mem_zeroSumHyperplane]; exact mem_zeroSumEuclidean_iff.mp η.2⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      right_inv := fun _ ↦ Subtype.ext (by ext _; rfl)
      map_add' := fun _ _ ↦ Subtype.ext (by ext _; rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext _; rfl) }
  { toLinearEquiv := leq
    continuous_toFun := by
      change Continuous fun ξ : ZeroSumTangent ι ↦
        (⟨(EuclideanSpace.equiv ι ℝ).symm ξ.1, _⟩ : zeroSumEuclidean ι)
      exact ((EuclideanSpace.equiv ι ℝ).symm.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := by
      change Continuous fun η : zeroSumEuclidean ι ↦
        (⟨EuclideanSpace.equiv ι ℝ η.1, _⟩ : ZeroSumTangent ι)
      exact ((EuclideanSpace.equiv ι ℝ).continuous.comp continuous_subtype_val).subtype_mk _ }

/-- Inverse continuous linear equivalence `zeroSumEuclidean ι ≃L[ℝ] ZeroSumTangent ι`. -/
noncomputable def zeroSumFromEuclidean : zeroSumEuclidean ι ≃L[ℝ] ZeroSumTangent ι :=
  zeroSumToEuclidean.symm

lemma zeroSumFromEuclidean_def :
    (zeroSumFromEuclidean (ι := ι)) = zeroSumToEuclidean.symm := by rw [zeroSumFromEuclidean]

@[simp] lemma zeroSumToEuclidean_val (ξ : ZeroSumTangent ι) (i : ι) :
    (zeroSumToEuclidean ξ).1 i = ξ.1 i := by rw [zeroSumToEuclidean]; rfl

@[simp] lemma zeroSumFromEuclidean_val (η : zeroSumEuclidean ι) (i : ι) :
    (zeroSumFromEuclidean η).1 i = η.1 i := by
  rw [zeroSumFromEuclidean_def, zeroSumToEuclidean]; rfl

@[simp] lemma zeroSumToEuclidean_symm :
    (zeroSumToEuclidean (ι := ι)).symm = zeroSumFromEuclidean := by rw [zeroSumFromEuclidean_def]

@[simp] lemma zeroSumFromEuclidean_symm :
    (zeroSumFromEuclidean (ι := ι)).symm = zeroSumToEuclidean := by
  rw [zeroSumFromEuclidean_def, ContinuousLinearEquiv.symm_symm]

theorem zeroSumEuclidean_inner_eq (x y : zeroSumEuclidean ι) : ⟪x, y⟫_ℝ = ∑ i, x.1 i * y.1 i := by
  rw [Submodule.coe_inner, PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

theorem zeroSumEuclidean_norm_sq_eq (x : zeroSumEuclidean ι) : ‖x‖ ^ 2 = ∑ i, (x.1 i) ^ 2 := by
  change ‖(x : EuclideanSpace ℝ ι)‖ ^ 2 = _; rw [EuclideanSpace.real_norm_sq_eq]

end ZeroSumEuclidean

/-! ### 2. General Induced Inner Product, Norm, and Metric (Theorem 2(i)–(ii)) -/

section GeneralInnerProduct

variable {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ} (ha : HasSameSign a)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (L : ZeroSumTangent ι ≃ₗ[ℝ] H)

/-- Induced scalar product `⟨λ, μ⟩_{C_a}` from `(H, L)` (`BG_QuotientMetrics.tex`, L297–300). -/
noncomputable def simplexInnerGen (π₁ π₂ : SimplexQuotient ha) : ℝ :=
  ⟪L (simplexLog ha π₁), L (simplexLog ha π₂)⟫_ℝ

lemma simplexInnerGen_def (π₁ π₂ : SimplexQuotient ha) :
    simplexInnerGen ha L π₁ π₂ = ⟪L (simplexLog ha π₁), L (simplexLog ha π₂)⟫_ℝ := by
  rw [simplexInnerGen]

/-- Induced norm `‖λ‖_{C_a}` from `(H, L)` (`BG_QuotientMetrics.tex`, line 301). -/
noncomputable def simplexNormGen (π : SimplexQuotient ha) : ℝ := ‖L (simplexLog ha π)‖

lemma simplexNormGen_def (π : SimplexQuotient ha) :
    simplexNormGen ha L π = ‖L (simplexLog ha π)‖ := by rw [simplexNormGen]

theorem simplexNormGen_eq_sqrt (π : SimplexQuotient ha) :
    simplexNormGen ha L π = √(simplexInnerGen ha L π π) := by
  rw [simplexNormGen_def, simplexInnerGen_def, norm_eq_sqrt_real_inner]

theorem simplexNormGen_inv (π : SimplexQuotient ha) :
    simplexNormGen ha L (π⁻¹) = simplexNormGen ha L π := by
  rw [simplexNormGen_def, simplexLog_inv, map_neg, norm_neg, ← simplexNormGen_def]

/-- Parameterized induced distance `d_{C_a}(λ, μ) := ‖λ ⊖_{C_a} μ‖_{C_a}` (`BG_QuotientMetrics.tex`,
lines 303–306). -/
noncomputable def simplexDistGen (π₁ π₂ : SimplexQuotient ha) : ℝ :=
  simplexNormGen ha L (π₁ * simplexSmul ha (-1) π₂)

lemma simplexDistGen_def (π₁ π₂ : SimplexQuotient ha) :
    simplexDistGen ha L π₁ π₂ = simplexNormGen ha L (π₁ * simplexSmul ha (-1) π₂) := by
  rw [simplexDistGen]

theorem simplexDistGen_eq_norm_div (π₁ π₂ : SimplexQuotient ha) :
    simplexDistGen ha L π₁ π₂ = simplexNormGen ha L (π₁ * π₂⁻¹) := by
  rw [simplexDistGen_def, neg_one_simplexSmul]

theorem simplexDistGen_eq_norm_sub (π₁ π₂ : SimplexQuotient ha) :
    simplexDistGen ha L π₁ π₂ = ‖L (simplexLog ha π₁) - L (simplexLog ha π₂)‖ := by
  rw [simplexDistGen_eq_norm_div, simplexNormGen_def, simplexLog_mul, simplexLog_inv, map_add,
    map_neg, ← sub_eq_add_neg]

theorem simplexDistGen_eq_dist (π₁ π₂ : SimplexQuotient ha) :
    simplexDistGen ha L π₁ π₂ = dist (L (simplexLog ha π₁)) (L (simplexLog ha π₂)) := by
  rw [simplexDistGen_eq_norm_sub, dist_eq_norm]

/-- **Theorem 2 (i)** (general inner product, left invariance, line 309). -/
theorem simplexDistGen_mul_left (γ π₁ π₂ : SimplexQuotient ha) :
    simplexDistGen ha L (γ * π₁) (γ * π₂) = simplexDistGen ha L π₁ π₂ := by
  rw [simplexDistGen_eq_norm_div, simplexDistGen_eq_norm_div]; congr 1
  rw [mul_inv, ← mul_assoc, mul_comm γ π₁, mul_inv_cancel_right]

theorem simplexDistGen_mul_right (γ π₁ π₂ : SimplexQuotient ha) :
    simplexDistGen ha L (π₁ * γ) (π₂ * γ) = simplexDistGen ha L π₁ π₂ := by
  rw [mul_comm π₁ γ, mul_comm π₂ γ]; exact simplexDistGen_mul_left ha L γ π₁ π₂

theorem simplexDistGen_biinvariant (γ₁ γ₂ π₁ π₂ : SimplexQuotient ha) :
    simplexDistGen ha L (γ₁ * π₁ * γ₂) (γ₁ * π₂ * γ₂) = simplexDistGen ha L π₁ π₂ := by
  rw [simplexDistGen_mul_right, simplexDistGen_mul_left]

/-- Linear equivalence `Additive (SimplexQuotient ha) ≃ₗ[ℝ] H` induced by `L ∘ Log_{C_a}`. -/
noncomputable def simplexLogLinearEquivGen : Additive (SimplexQuotient ha) ≃ₗ[ℝ] H :=
  (simplexLogLinearEquiv ha).trans L

lemma simplexLogLinearEquivGen_def :
    simplexLogLinearEquivGen ha L = (simplexLogLinearEquiv ha).trans L := by
  rw [simplexLogLinearEquivGen]

@[simp] lemma simplexLogLinearEquivGen_apply (π : Additive (SimplexQuotient ha)) :
    simplexLogLinearEquivGen ha L π = L (simplexLog ha π.toMul) := by
  rw [simplexLogLinearEquivGen_def, LinearEquiv.trans_apply, simplexLogLinearEquiv_apply]

@[simp] lemma simplexLogLinearEquivGen_symm_apply (u : H) :
    (simplexLogLinearEquivGen ha L).symm u = Additive.ofMul (simplexExp ha (L.symm u)) := by
  rw [simplexLogLinearEquivGen_def, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    simplexLogLinearEquiv_symm_apply]

theorem simplexLogLinearEquivGen_inner (x y : Additive (SimplexQuotient ha)) :
    ⟪simplexLogLinearEquivGen ha L x, simplexLogLinearEquivGen ha L y⟫_ℝ =
      simplexInnerGen ha L x.toMul y.toMul := by
  rw [simplexLogLinearEquivGen_apply, simplexLogLinearEquivGen_apply, simplexInnerGen_def]

/-- Homeomorphism `SimplexQuotient ha ≃ₜ H` induced by `L ∘ simplexLog ha`. -/
noncomputable def simplexLogHomeomorphGen : SimplexQuotient ha ≃ₜ H :=
  let _ : FiniteDimensional ℝ H := Module.Finite.equiv L
  let Lc : ZeroSumTangent ι ≃L[ℝ] H :=
    { toLinearEquiv := L
      continuous_toFun := L.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := L.symm.toLinearMap.continuous_of_finiteDimensional }
  (simplexExpDiffeomorph ha).symm.toHomeomorph.trans Lc.toHomeomorph

@[simp] lemma simplexLogHomeomorphGen_apply (π : SimplexQuotient ha) :
    simplexLogHomeomorphGen ha L π = L (simplexLog ha π) := by
  rw [simplexLogHomeomorphGen]
  dsimp only [Homeomorph.trans_apply, ContinuousLinearEquiv.coe_toHomeomorph]
  rw [Diffeomorph.coe_toHomeomorph, simplexExpDiffeomorph_symm_apply]; rfl

@[simp] lemma simplexLogHomeomorphGen_symm_apply (u : H) :
    (simplexLogHomeomorphGen ha L).symm u = simplexExp ha (L.symm u) := by
  rw [simplexLogHomeomorphGen]
  change (simplexExpDiffeomorph ha).symm.toHomeomorph.symm (L.symm u) = _
  rw [Diffeomorph.symm_toHomeomorph, Homeomorph.symm_symm, Diffeomorph.coe_toHomeomorph,
    simplexExpDiffeomorph_apply]

/-- Pullback `MetricSpace (SimplexQuotient ha)` from `H`, preserving
`instTopologicalSpaceSimplexQuotient ha` definitionally. -/
@[expose, instance_reducible]
noncomputable def simplexMetricSpaceGen : MetricSpace (SimplexQuotient ha) :=
  MetricSpace.replaceTopology
    (MetricSpace.induced (simplexLogHomeomorphGen ha L)
      (simplexLogHomeomorphGen ha L).injective inferInstance)
    (simplexLogHomeomorphGen ha L).isEmbedding.eq_induced

theorem simplexMetricSpaceGen_dist (π₁ π₂ : SimplexQuotient ha) :
    @dist (SimplexQuotient ha) (simplexMetricSpaceGen ha L).toDist π₁ π₂ =
      simplexDistGen ha L π₁ π₂ := by
  change dist (simplexLogHomeomorphGen ha L π₁) (simplexLogHomeomorphGen ha L π₂) = _
  rw [simplexLogHomeomorphGen_apply, simplexLogHomeomorphGen_apply, simplexDistGen_eq_dist]

/-- Pullback `NormedCommGroup (SimplexQuotient ha)` for an arbitrary `(H, L)`. -/
@[expose, instance_reducible]
noncomputable def simplexNormedCommGroupGen : NormedCommGroup (SimplexQuotient ha) where
  toCommGroup := instCommGroupSimplexQuotient ha
  toMetricSpace := simplexMetricSpaceGen ha L
  norm := simplexNormGen ha L
  dist_eq π₁ π₂ := by
    rw [simplexMetricSpaceGen_dist, simplexDistGen_eq_norm_div,
      ← simplexNormGen_inv ha L (π₁ * π₂⁻¹), mul_inv, inv_inv, mul_comm π₁⁻¹ π₂]

/-- **Theorem 2 (ii)** (general inner product, line 310): `L ∘ Log_{C_a}` is a linear isometry
equivalence `Additive (SimplexQuotient ha) ≃ₗᵢ[ℝ] H`. -/
noncomputable def simplexLogIsometryEquivGen :
    let _ : NormedCommGroup (SimplexQuotient ha) := simplexNormedCommGroupGen ha L
    Additive (SimplexQuotient ha) ≃ₗᵢ[ℝ] H :=
  let _ : NormedCommGroup (SimplexQuotient ha) := simplexNormedCommGroupGen ha L
  { toLinearEquiv := simplexLogLinearEquivGen ha L
    norm_map' := fun x ↦ by
      rw [simplexLogLinearEquivGen_apply]
      change ‖L (simplexLog ha x.toMul)‖ = simplexNormGen ha L x.toMul; rw [simplexNormGen_def] }

theorem simplexLogIsometryEquivGen_apply (π : Additive (SimplexQuotient ha)) :
    let _ : NormedCommGroup (SimplexQuotient ha) := simplexNormedCommGroupGen ha L
    simplexLogIsometryEquivGen ha L π = L (simplexLog ha π.toMul) := by
  rw [simplexLogIsometryEquivGen]; exact simplexLogLinearEquivGen_apply ha L π

theorem simplexLogIsometryEquivGen_symm_apply (u : H) :
    let _ : NormedCommGroup (SimplexQuotient ha) := simplexNormedCommGroupGen ha L
    (simplexLogIsometryEquivGen ha L).symm u = Additive.ofMul (simplexExp ha (L.symm u)) := by
  rw [simplexLogIsometryEquivGen]; exact simplexLogLinearEquivGen_symm_apply ha L u

end GeneralInnerProduct

/-! ### 3. Canonical Euclidean Metric, Inner Product Space, and Theorem 2 -/

section EuclideanMetric

variable {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ} (ha : HasSameSign a)

/-- Canonical Euclidean inner product `⟨λ, μ⟩_{C_a}` on `SimplexQuotient ha`. -/
noncomputable def simplexInner (π₁ π₂ : SimplexQuotient ha) : ℝ :=
  simplexInnerGen ha (zeroSumToEuclidean (ι := ι)).toLinearEquiv π₁ π₂

lemma simplexInner_def (π₁ π₂ : SimplexQuotient ha) :
    simplexInner ha π₁ π₂ =
      ⟪zeroSumToEuclidean (simplexLog ha π₁), zeroSumToEuclidean (simplexLog ha π₂)⟫_ℝ := by
  rw [simplexInner, simplexInnerGen_def]; rfl

theorem simplexInner_apply (π₁ π₂ : SimplexQuotient ha) :
    simplexInner ha π₁ π₂ = ∑ i, (simplexLog ha π₁).1 i * (simplexLog ha π₂).1 i := by
  rw [simplexInner_def, zeroSumEuclidean_inner_eq]; simp only [zeroSumToEuclidean_val]

/-- Canonical Euclidean norm `‖λ‖_{C_a}` on `SimplexQuotient ha`. -/
noncomputable def simplexNorm (π : SimplexQuotient ha) : ℝ :=
  simplexNormGen ha (zeroSumToEuclidean (ι := ι)).toLinearEquiv π

lemma simplexNorm_def (π : SimplexQuotient ha) :
    simplexNorm ha π = ‖zeroSumToEuclidean (simplexLog ha π)‖ := by
  rw [simplexNorm, simplexNormGen_def]; rfl

theorem simplexNorm_eq_sqrt (π : SimplexQuotient ha) :
    simplexNorm ha π = √(simplexInner ha π π) := by
  rw [simplexNorm, simplexInner]; exact simplexNormGen_eq_sqrt ha _ π

theorem simplexNorm_sq (π : SimplexQuotient ha) :
    simplexNorm ha π ^ 2 = ∑ i, ((simplexLog ha π).1 i) ^ 2 := by
  rw [simplexNorm_def, zeroSumEuclidean_norm_sq_eq]; simp only [zeroSumToEuclidean_val]

theorem simplexNorm_inv (π : SimplexQuotient ha) : simplexNorm ha (π⁻¹) = simplexNorm ha π := by
  rw [simplexNorm, simplexNorm]; exact simplexNormGen_inv ha _ π

/-- Canonical Euclidean distance `d_{C_a}(λ, μ) := ‖λ ⊖_{C_a} μ‖_{C_a}` (`BG_QuotientMetrics.tex`,
Theorem 2, lines 303–315). -/
noncomputable def simplexDist (π₁ π₂ : SimplexQuotient ha) : ℝ :=
  simplexDistGen ha (zeroSumToEuclidean (ι := ι)).toLinearEquiv π₁ π₂

lemma simplexDist_def (π₁ π₂ : SimplexQuotient ha) :
    simplexDist ha π₁ π₂ = simplexNorm ha (π₁ * simplexSmul ha (-1) π₂) := by
  rw [simplexDist, simplexDistGen_def, simplexNorm]

theorem simplexDist_eq_norm_div (π₁ π₂ : SimplexQuotient ha) :
    simplexDist ha π₁ π₂ = simplexNorm ha (π₁ * π₂⁻¹) := by
  rw [simplexDist, simplexNorm]; exact simplexDistGen_eq_norm_div ha _ π₁ π₂

theorem simplexDist_eq_norm_sub (π₁ π₂ : SimplexQuotient ha) :
    simplexDist ha π₁ π₂ =
      ‖zeroSumToEuclidean (simplexLog ha π₁) - zeroSumToEuclidean (simplexLog ha π₂)‖ := by
  rw [simplexDist]; exact simplexDistGen_eq_norm_sub ha _ π₁ π₂

/-- Homeomorphism `SimplexQuotient ha ≃ₜ zeroSumEuclidean ι` given by
`zeroSumToEuclidean ∘ simplexLog ha`. -/
noncomputable def simplexLogEuclidHomeomorph : SimplexQuotient ha ≃ₜ zeroSumEuclidean ι :=
  (simplexExpDiffeomorph ha).symm.toHomeomorph.trans zeroSumToEuclidean.toHomeomorph

lemma simplexLogEuclidHomeomorph_def :
    simplexLogEuclidHomeomorph ha =
      (simplexExpDiffeomorph ha).symm.toHomeomorph.trans zeroSumToEuclidean.toHomeomorph := by
  rw [simplexLogEuclidHomeomorph]

@[simp] lemma simplexLogEuclidHomeomorph_apply (π : SimplexQuotient ha) :
    simplexLogEuclidHomeomorph ha π = zeroSumToEuclidean (simplexLog ha π) := by
  rw [simplexLogEuclidHomeomorph_def, Homeomorph.trans_apply,
    ContinuousLinearEquiv.coe_toHomeomorph, Diffeomorph.coe_toHomeomorph,
    simplexExpDiffeomorph_symm_apply]

@[simp] lemma simplexLogEuclidHomeomorph_symm_apply (η : zeroSumEuclidean ι) :
    (simplexLogEuclidHomeomorph ha).symm η = simplexExp ha (zeroSumFromEuclidean η) := by
  rw [simplexLogEuclidHomeomorph_def, Homeomorph.symm_trans_apply, Diffeomorph.symm_toHomeomorph,
    Homeomorph.symm_symm, Diffeomorph.coe_toHomeomorph, simplexExpDiffeomorph_apply]; congr 1

/-- Canonical `MetricSpace (SimplexQuotient ha)` induced from `zeroSumEuclidean ι` via
`MetricSpace.replaceTopology` so `.toTopologicalSpace` equals `instTopologicalSpaceSimplexQuotient`
definitionally. -/
noncomputable instance instMetricSpaceSimplexQuotient : MetricSpace (SimplexQuotient ha) :=
  MetricSpace.replaceTopology
    (MetricSpace.induced (simplexLogEuclidHomeomorph ha)
      (simplexLogEuclidHomeomorph ha).injective inferInstance)
    (simplexLogEuclidHomeomorph ha).isEmbedding.eq_induced

@[simp] lemma simplexDist_eq_dist (π₁ π₂ : SimplexQuotient ha) :
    dist π₁ π₂ = simplexDist ha π₁ π₂ := by
  change dist (simplexLogEuclidHomeomorph ha π₁) (simplexLogEuclidHomeomorph ha π₂) = _
  rw [simplexLogEuclidHomeomorph_apply, simplexLogEuclidHomeomorph_apply,
    simplexDist_eq_norm_sub, dist_eq_norm]

theorem simplexDist_eq_zero_iff (π₁ π₂ : SimplexQuotient ha) :
    simplexDist ha π₁ π₂ = 0 ↔ π₁ = π₂ := by rw [← simplexDist_eq_dist, dist_eq_zero]

noncomputable instance instNormSimplexQuotient : Norm (SimplexQuotient ha) where
  norm := simplexNorm ha

@[simp] lemma norm_eq_simplexNorm (π : SimplexQuotient ha) : ‖π‖ = simplexNorm ha π := rfl

noncomputable instance instNormedCommGroupSimplexQuotient :
    NormedCommGroup (SimplexQuotient ha) where
  toNorm := instNormSimplexQuotient ha
  toCommGroup := instCommGroupSimplexQuotient ha
  toMetricSpace := instMetricSpaceSimplexQuotient ha
  dist_eq π₁ π₂ := by
    rw [simplexDist_eq_dist, norm_eq_simplexNorm, simplexDist_eq_norm_div,
      ← simplexNorm_inv ha (π₁ * π₂⁻¹), mul_inv, inv_inv, mul_comm π₁⁻¹ π₂]

noncomputable instance instNormedSpaceAdditiveSimplexQuotient :
    NormedSpace ℝ (Additive (SimplexQuotient ha)) where
  norm_smul_le c x := by
    change simplexNorm ha (simplexSmul ha c x.toMul) ≤ ‖c‖ * simplexNorm ha x.toMul
    rw [simplexNorm_def, simplexLog_simplexSmul, map_smul, norm_smul, ← simplexNorm_def]

noncomputable instance instInnerAdditiveSimplexQuotient :
    Inner ℝ (Additive (SimplexQuotient ha)) where
  inner x y := simplexInner ha x.toMul y.toMul

noncomputable instance instInnerProductSpaceAdditiveSimplexQuotient :
    InnerProductSpace ℝ (Additive (SimplexQuotient ha)) where
  toNormedSpace := instNormedSpaceAdditiveSimplexQuotient ha
  toInner := instInnerAdditiveSimplexQuotient ha
  norm_sq_eq_re_inner x := by
    change simplexNorm ha x.toMul ^ 2 = simplexInner ha x.toMul x.toMul
    rw [simplexNorm_def, simplexInner_def, real_inner_self_eq_norm_sq]
  conj_inner_symm x y := by
    change simplexInner ha y.toMul x.toMul = simplexInner ha x.toMul y.toMul
    rw [simplexInner_def, simplexInner_def, real_inner_comm]
  add_left x y z := by
    change simplexInner ha (x.toMul * y.toMul) z.toMul =
      simplexInner ha x.toMul z.toMul + simplexInner ha y.toMul z.toMul
    rw [simplexInner_def, simplexInner_def, simplexInner_def, simplexLog_mul, map_add,
      inner_add_left]
  smul_left x y r := by
    change simplexInner ha (simplexSmul ha r x.toMul) y.toMul = r * simplexInner ha x.toMul y.toMul
    rw [simplexInner_def, simplexLog_simplexSmul, map_smul, real_inner_smul_left]; rfl

@[simp] lemma inner_additive_eq_simplexInner (x y : Additive (SimplexQuotient ha)) :
    ⟪x, y⟫_ℝ = simplexInner ha x.toMul y.toMul := rfl

/-- **Theorem 2 (i)** (, line 309): left invariance of `simplexDist`. -/
theorem simplexDist_mul_left (γ π₁ π₂ : SimplexQuotient ha) :
    simplexDist ha (γ * π₁) (γ * π₂) = simplexDist ha π₁ π₂ := by
  rw [simplexDist, simplexDist]; exact simplexDistGen_mul_left ha _ γ π₁ π₂

theorem simplexDist_mul_right (γ π₁ π₂ : SimplexQuotient ha) :
    simplexDist ha (π₁ * γ) (π₂ * γ) = simplexDist ha π₁ π₂ := by
  rw [simplexDist, simplexDist]; exact simplexDistGen_mul_right ha _ γ π₁ π₂

theorem simplexDist_biinvariant (γ₁ γ₂ π₁ π₂ : SimplexQuotient ha) :
    simplexDist ha (γ₁ * π₁ * γ₂) (γ₁ * π₂ * γ₂) = simplexDist ha π₁ π₂ := by
  rw [simplexDist, simplexDist]; exact simplexDistGen_biinvariant ha _ γ₁ γ₂ π₁ π₂

/-- **Theorem 2 (ii)** (, line 310): `zeroSumToEuclidean ∘ Log_{C_a}` is a
linear isometry equivalence `Additive (SimplexQuotient ha) ≃ₗᵢ[ℝ] zeroSumEuclidean ι`. -/
noncomputable def simplexLogIsometryEquiv :
    Additive (SimplexQuotient ha) ≃ₗᵢ[ℝ] zeroSumEuclidean ι where
  toLinearEquiv := (simplexLogLinearEquiv ha).trans zeroSumToEuclidean.toLinearEquiv
  norm_map' x := by
    rw [LinearEquiv.trans_apply, simplexLogLinearEquiv_apply]
    change ‖zeroSumToEuclidean (simplexLog ha x.toMul)‖ = simplexNorm ha x.toMul
    rw [← simplexNorm_def]

lemma simplexLogIsometryEquiv_def :
    (simplexLogIsometryEquiv ha).toLinearEquiv =
      (simplexLogLinearEquiv ha).trans zeroSumToEuclidean.toLinearEquiv := by
  rw [simplexLogIsometryEquiv]

@[simp] lemma simplexLogIsometryEquiv_apply (π : Additive (SimplexQuotient ha)) :
    simplexLogIsometryEquiv ha π = zeroSumToEuclidean (simplexLog ha π.toMul) := by
  rw [simplexLogIsometryEquiv]; exact congrArg zeroSumToEuclidean (simplexLogLinearEquiv_apply ha π)

@[simp] lemma simplexLogIsometryEquiv_symm_apply (η : zeroSumEuclidean ι) :
    (simplexLogIsometryEquiv ha).symm η =
      Additive.ofMul (simplexExp ha (zeroSumFromEuclidean η)) := by
  rw [simplexLogIsometryEquiv]
  change (simplexLogLinearEquiv ha).symm (zeroSumToEuclidean.symm η) = _
  rw [simplexLogLinearEquiv_symm_apply, zeroSumFromEuclidean_def]

theorem simplexLogIsometryEquiv_inner (x y : Additive (SimplexQuotient ha)) :
    ⟪simplexLogIsometryEquiv ha x, simplexLogIsometryEquiv ha y⟫_ℝ = ⟪x, y⟫_ℝ :=
  (simplexLogIsometryEquiv ha).inner_map_map x y

theorem isometry_simplexLogEuclid :
    Isometry (fun π : SimplexQuotient ha ↦ zeroSumToEuclidean (simplexLog ha π)) := by
  intro π₁ π₂
  change edist (zeroSumToEuclidean (simplexLog ha π₁))
    (zeroSumToEuclidean (simplexLog ha π₂)) = edist π₁ π₂
  rw [edist_dist, edist_dist, simplexDist_eq_dist, simplexDist_eq_norm_sub, dist_eq_norm]

/-- **Theorem 2 (iii)** (, line 313): explicit Euclidean squared distance
formula on the open simplex. -/
theorem simplexDist_sq_eq (π₁ π₂ : SimplexQuotient ha) :
    simplexDist ha π₁ π₂ ^ 2 =
      ∑ i, ((neutralElem ha).1 i) ^ 2 *
        (Real.log (π₁.toSimplex.1 i / π₂.toSimplex.1 i) -
          (a i / weightSum ha) *
            ∑ j, (neutralElem ha).1 j * Real.log (π₁.toSimplex.1 j / π₂.toSimplex.1 j)) ^ 2 := by
  rw [simplexDist_eq_norm_div, simplexNorm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlog (k : ι) : Real.log (π₁.toSimplex.1 k) - Real.log (π₂.toSimplex.1 k) =
      Real.log (π₁.toSimplex.1 k / π₂.toSimplex.1 k) :=
    (Real.log_div ((Convexity.mem_openSimplex_iff.mp π₁.toSimplex.2).1 k).ne'
      ((Convexity.mem_openSimplex_iff.mp π₂.toSimplex.2).1 k).ne').symm
  have hsum : (∑ j, (neutralElem ha).1 j * Real.log (π₁.toSimplex.1 j)) -
      (∑ j, (neutralElem ha).1 j * Real.log (π₂.toSimplex.1 j)) =
      ∑ j, (neutralElem ha).1 j * Real.log (π₁.toSimplex.1 j / π₂.toSimplex.1 j) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_sub, hlog j]
  have hcoord : (simplexLog ha (π₁ * π₂⁻¹)).1 i = (neutralElem ha).1 i *
      (Real.log (π₁.toSimplex.1 i / π₂.toSimplex.1 i) - (a i / weightSum ha) *
        ∑ j, (neutralElem ha).1 j * Real.log (π₁.toSimplex.1 j / π₂.toSimplex.1 j)) := by
    rw [simplexLog_mul, simplexLog_inv]; change (simplexLog ha π₁).1 i - (simplexLog ha π₂).1 i = _
    rw [simplexLog_apply, simplexLog_apply, ← hlog i, ← hsum]; ring
  rw [hcoord, mul_pow]

theorem dist_sq_eq (π₁ π₂ : SimplexQuotient ha) :
    dist π₁ π₂ ^ 2 =
      ∑ i, ((neutralElem ha).1 i) ^ 2 *
        (Real.log (π₁.toSimplex.1 i / π₂.toSimplex.1 i) -
          (a i / weightSum ha) *
            ∑ j, (neutralElem ha).1 j * Real.log (π₁.toSimplex.1 j / π₂.toSimplex.1 j)) ^ 2 := by
  rw [simplexDist_eq_dist, simplexDist_sq_eq]

end EuclideanMetric

/-! ### 4. Projective Parametrization and Lemma 2 (`BG_QuotientMetrics.tex`, lines 336–344) -/

section ProjectiveParametrization

variable {ι : Type*}

/-- Any vector with `HasSameSign` on a nonempty index type is nonzero. -/
theorem hasSameSign_ne_zero [Nonempty ι] {a : ι → ℝ} (ha : HasSameSign a) : a ≠ 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  intro h0; rcases ha with h | h <;> exact lt_irrefl 0 (by simpa [h0] using h i₀)

/-- Rescaling `a` by a nonzero scalar preserves `HasSameSign`. -/
theorem hasSameSign_smul {c : ℝ} (hc : c ≠ 0) {a : ι → ℝ} (ha : HasSameSign a) :
    HasSameSign (c • a) := by
  rcases lt_or_gt_of_ne hc with hcneg | hcpos
  · rcases ha with h | h
    · exact Or.inr fun i ↦ mul_neg_of_neg_of_pos hcneg (h i)
    · exact Or.inl fun i ↦ mul_pos_of_neg_of_neg hcneg (h i)
  · rcases ha with h | h
    · exact Or.inl fun i ↦ mul_pos hcpos (h i)
    · exact Or.inr fun i ↦ mul_neg_of_pos_of_neg hcpos (h i)

theorem hasSameSign_smul_iff {c : ℝ} (hc : c ≠ 0) (a : ι → ℝ) :
    HasSameSign (c • a) ↔ HasSameSign a :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ hc] using hasSameSign_smul (inv_ne_zero hc) h,
    hasSameSign_smul hc⟩

/-- Equality in `ℙ ℝ V` holds iff the representatives differ by a nonzero real scalar. -/
theorem projectivization_eq_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (v w : V) (hv : v ≠ 0) (hw : w ≠ 0) :
    Projectivization.mk ℝ v hv = Projectivization.mk ℝ w hw ↔ ∃ c : ℝ, c ≠ 0 ∧ c • w = v := by
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun hc0 ↦ hv (by rw [← hc, hc0, zero_smul]), hc⟩,
    fun ⟨c, _, hc⟩ ↦ ⟨c, hc⟩⟩

theorem subgroupH_eq_of_mk_eq {a b : ι → ℝ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hmk : Projectivization.mk ℝ a ha0 = Projectivization.mk ℝ b hb0) :
    subgroupH a = subgroupH b := by
  obtain ⟨c, hc, hcb⟩ := (projectivization_eq_iff a b ha0 hb0).mp hmk
  subst hcb; exact subgroupH_eq_smul b hc

/-- Every coordinate of `orthantLog π.toPositiveOrthant` is negative when `2 ≤ Fintype.card ι`. -/
theorem orthantLog_openSimplex_neg [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    (π : OpenSimplexCarrier ι) (i : ι) : orthantLog π.toPositiveOrthant i < 0 := by
  rw [orthantLog_apply, OpenSimplexCarrier.toPositiveOrthant_val]
  exact Real.log_neg ((Convexity.mem_openSimplex_iff.mp π.2).1 i)
    (Convexity.apply_lt_one_of_mem_openSimplex hcard π.2 i)

theorem hasSameSign_orthantLog_openSimplex [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    (π : OpenSimplexCarrier ι) : HasSameSign (orthantLog π.toPositiveOrthant) :=
  Or.inr (orthantLog_openSimplex_neg hcard π)

variable [Fintype ι] [Nonempty ι]

theorem implicitTime_smul {a : ι → ℝ} {c : ℝ} (hc : c ≠ 0) (ha : HasSameSign a)
    (x : PositiveOrthant ι) : implicitTime (hasSameSign_smul hc ha) x = implicitTime ha x / c := by
  symm; refine implicitTime_eq_of_mem_openSimplex (hasSameSign_smul hc ha) ?_
  have hcurve : rayCurve x (c • a) (implicitTime ha x / c) = rayCurve x a (implicitTime ha x) := by
    ext i; simp only [rayCurve_val, Pi.smul_apply, smul_eq_mul]
    rw [show implicitTime ha x / c * (c * a i) = implicitTime ha x * a i by field_simp [hc]]
  rw [hcurve]; exact implicitTime_spec ha x

theorem closureMap_smul {a : ι → ℝ} {c : ℝ} (hc : c ≠ 0) (ha : HasSameSign a)
    (x : PositiveOrthant ι) : closureMap (hasSameSign_smul hc ha) x = closureMap ha x := by
  ext i; simp only [closureMap_val, implicitTime_smul hc ha, Pi.smul_apply, smul_eq_mul]
  rw [show implicitTime ha x / c * (c * a i) = implicitTime ha x * a i by field_simp [hc]]

theorem neutralElem_smul {a : ι → ℝ} {c : ℝ} (hc : c ≠ 0) (ha : HasSameSign a) :
    neutralElem (hasSameSign_smul hc ha) = neutralElem ha := closureMap_smul hc ha 1

theorem simplexMul_smul {a : ι → ℝ} {c : ℝ} (hc : c ≠ 0) (ha : HasSameSign a)
    (π₁ π₂ : OpenSimplexCarrier ι) :
    simplexMul (hasSameSign_smul hc ha) π₁ π₂ = simplexMul ha π₁ π₂ :=
  closureMap_smul hc ha (π₁.toPositiveOrthant * π₂.toPositiveOrthant)

theorem simplexLog_smul_param {a : ι → ℝ} {c : ℝ} (hc : c ≠ 0) (ha : HasSameSign a)
    (π : SimplexQuotient ha) :
    simplexLog (hasSameSign_smul hc ha) ⟨π.toSimplex⟩ = simplexLog ha π := by
  ext i; rw [simplexLog_apply, simplexLog_apply, neutralElem_smul hc ha]
  have hw : weightSum (hasSameSign_smul hc ha) = c * weightSum ha := by
    change ∑ k, (c • a) k * (neutralElem (hasSameSign_smul hc ha)).1 k =
      c * ∑ k, a k * (neutralElem ha).1 k
    simp only [neutralElem_smul hc ha, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hw, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

theorem simplexDist_smul {a : ι → ℝ} {c : ℝ} (hc : c ≠ 0) (ha : HasSameSign a)
    (π₁ π₂ : SimplexQuotient ha) :
    simplexDist (hasSameSign_smul hc ha) ⟨π₁.toSimplex⟩ ⟨π₂.toSimplex⟩ =
      simplexDist ha π₁ π₂ := by
  rw [simplexDist_eq_norm_sub, simplexDist_eq_norm_sub, simplexLog_smul_param hc ha,
    simplexLog_smul_param hc ha]

theorem closureMap_eq_of_mk_eq {a b : ι → ℝ} (ha : HasSameSign a) (hb : HasSameSign b)
    (hmk : Projectivization.mk ℝ a (hasSameSign_ne_zero ha) =
      Projectivization.mk ℝ b (hasSameSign_ne_zero hb))
    (x : PositiveOrthant ι) : closureMap ha x = closureMap hb x := by
  obtain ⟨c, hc, hcb⟩ := (projectivization_eq_iff a b _ _).mp hmk
  subst hcb; exact closureMap_smul hc hb x

theorem neutralElem_eq_of_mk_eq {a b : ι → ℝ} (ha : HasSameSign a) (hb : HasSameSign b)
    (hmk : Projectivization.mk ℝ a (hasSameSign_ne_zero ha) =
      Projectivization.mk ℝ b (hasSameSign_ne_zero hb)) :
    neutralElem ha = neutralElem hb := closureMap_eq_of_mk_eq ha hb hmk 1

theorem simplexDist_eq_of_mk_eq {a b : ι → ℝ} (ha : HasSameSign a) (hb : HasSameSign b)
    (hmk : Projectivization.mk ℝ a (hasSameSign_ne_zero ha) =
      Projectivization.mk ℝ b (hasSameSign_ne_zero hb))
    (π₁ π₂ : OpenSimplexCarrier ι) :
    simplexDist ha ⟨π₁⟩ ⟨π₂⟩ = simplexDist hb ⟨π₁⟩ ⟨π₂⟩ := by
  obtain ⟨c, hc, hcb⟩ := (projectivization_eq_iff a b _ _).mp hmk
  subst hcb; exact simplexDist_smul hc hb ⟨π₁⟩ ⟨π₂⟩

/-- When `2 ≤ Fintype.card ι`, the implicit time parameter `implicitTime ha 1` is nonzero. -/
theorem implicitTime_one_ne_zero (hcard : 2 ≤ Fintype.card ι) {a : ι → ℝ} (ha : HasSameSign a) :
    implicitTime ha 1 ≠ 0 := by
  intro ht0; obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hlt : (neutralElem ha).1 i₀ < 1 :=
    Convexity.apply_lt_one_of_mem_openSimplex hcard (neutralElem ha).2 i₀
  have h1 : (neutralElem ha).1 i₀ = 1 := by rw [neutralElem_val, ht0, mul_zero, Real.exp_zero]
  linarith

theorem orthantLog_neutralElem_eq_smul {a : ι → ℝ} (ha : HasSameSign a) :
    orthantLog (neutralElem ha).toPositiveOrthant = implicitTime ha 1 • a := by
  ext i; rw [orthantLog_apply, OpenSimplexCarrier.toPositiveOrthant_val, neutralElem_val,
    Real.log_exp, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem orthantLog_neutralElem_ne_zero (hcard : 2 ≤ Fintype.card ι) {a : ι → ℝ}
    (ha : HasSameSign a) : orthantLog (neutralElem ha).toPositiveOrthant ≠ 0 := by
  rw [orthantLog_neutralElem_eq_smul ha]
  exact smul_ne_zero (implicitTime_one_ne_zero hcard ha) (hasSameSign_ne_zero ha)

/-- **Lemma 2** (`BG_QuotientMetrics.tex`, lines 341–344): in `ℙ ℝ (ι → ℝ)` (for `2 ≤ |ι|`),
the projective parameter `[a]_1` equals `[ln (e_a)_i]_1`. -/
theorem lemma2_projective_eq_log_neutralElem (hcard : 2 ≤ Fintype.card ι) {a : ι → ℝ}
    (ha : HasSameSign a) :
    Projectivization.mk ℝ a (hasSameSign_ne_zero ha) =
      Projectivization.mk ℝ (orthantLog (neutralElem ha).toPositiveOrthant)
        (orthantLog_neutralElem_ne_zero hcard ha) := by
  symm; rw [projectivization_eq_iff]
  exact ⟨implicitTime ha 1, implicitTime_one_ne_zero hcard ha,
    (orthantLog_neutralElem_eq_smul ha).symm⟩

/-- Converse to Lemma 2 (`BG_QuotientMetrics.tex`, lines 338–339): for any `π ∈ Δ_ι^0` (with
`2 ≤ |ι|`), `b := orthantLog π.toPositiveOrthant` generates a quotient structure whose neutral
element is `π`. -/
theorem neutralElem_orthantLog_eq (hcard : 2 ≤ Fintype.card ι) (π : OpenSimplexCarrier ι) :
    neutralElem (hasSameSign_orthantLog_openSimplex hcard π) = π := by
  let hb := hasSameSign_orthantLog_openSimplex hcard π
  have hmem : (rayCurve (1 : PositiveOrthant ι) (orthantLog π.toPositiveOrthant) 1).1 ∈
      Convexity.openSimplex ι := by
    have hcurve :
        (rayCurve (1 : PositiveOrthant ι) (orthantLog π.toPositiveOrthant) 1).1 = π.1 := by
      ext i; rw [rayCurve_val, PositiveOrthant.one_val, one_mul, one_mul, orthantLog_apply,
        OpenSimplexCarrier.toPositiveOrthant_val,
        Real.exp_log ((Convexity.mem_openSimplex_iff.mp π.2).1 i)]
    rw [hcurve]; exact π.2
  have ht1 : 1 = implicitTime hb 1 := implicitTime_eq_of_mem_openSimplex hb hmem
  ext i; rw [neutralElem_val, ← ht1, mul_one, orthantLog_apply,
    OpenSimplexCarrier.toPositiveOrthant_val,
    Real.exp_log ((Convexity.mem_openSimplex_iff.mp π.2).1 i)]

end ProjectiveParametrization

end Papers.arxiv_2206_03774
