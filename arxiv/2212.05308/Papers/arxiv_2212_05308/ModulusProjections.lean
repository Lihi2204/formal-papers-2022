/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Colonius, Alexandre Santana, Juliana
   Setti, "Controllability of periodic linear systems, the Poincare sphere, and quasi-affine
   systems", arXiv:2212.05308, https://arxiv.org/abs/2212.05308, DOI:
   https://doi.org/10.1007/s00498-023-00369-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Module.Complement
public import Papers.arxiv_2212_05308.ModulusSubspace

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import TauCeti.Analysis.Normed.Module.Complexification
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Intertwining

/-!
# Bounded Modulus Projections and Uniform Gelfand Contraction Bounds

Constructs the continuous idempotent projections `modulusProjL`, `stableProjL`, `centerProjL`,
`unstableProjL`, `centerStableProjL`, and `centerUnstableProjL` onto the modulus subspaces in
finite dimension, together with uniform Gelfand-radius contraction and projection bounds across
conjugated operator families.

## Main declarations

- `Papers.arxiv_2212_05308.isTopCompl_of_finiteDimensional`
- `Papers.arxiv_2212_05308.modulusProjL`, `Papers.arxiv_2212_05308.modulusProjL_def`,
  `Papers.arxiv_2212_05308.stableProjL`, `Papers.arxiv_2212_05308.centerProjL`,
  `Papers.arxiv_2212_05308.unstableProjL`, `Papers.arxiv_2212_05308.centerStableProjL`,
  `Papers.arxiv_2212_05308.centerUnstableProjL`,
  `Papers.arxiv_2212_05308.commute_modulusProjL`,
  `Papers.arxiv_2212_05308.stableProjL_add_centerProjL_add_unstableProjL`,
  `Papers.arxiv_2212_05308.sum_modulusProjL_moduliSet`,
  `Papers.arxiv_2212_05308.modulusProjL_conj`
- `Papers.arxiv_2212_05308.exists_opNorm_bounds_of_compact`,
  `Papers.arxiv_2212_05308.exists_norm_pow_le_of_aeval_restrict_eq_zero`,
  `Papers.arxiv_2212_05308.exists_norm_pow_le_on_modulusSubspace_lt`,
  `Papers.arxiv_2212_05308.exists_norm_pow_le_on_stableSubspace`,
  `Papers.arxiv_2212_05308.exists_uniform_norm_pow_le_on_stableSubspace_conj`,
  `Papers.arxiv_2212_05308.exists_uniform_norm_symm_pow_le_on_unstableSubspace_conj`,
  `Papers.arxiv_2212_05308.exists_uniform_norm_modulusProjL_le_conj`

## Source correspondence

- `main.tex` (`arXiv:2212.05308v1`):
  - Section 4 (`lines 1121–1140`): `exists_uniform_norm_pow_le_on_stableSubspace_conj`,
    `exists_uniform_norm_symm_pow_le_on_unstableSubspace_conj`,
    `exists_uniform_norm_modulusProjL_le_conj`, `exists_opNorm_bounds_of_compact`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05308

open Filter Module Module.End Polynomial Set ContinuousLinearMap
open scoped NNReal Topology TensorProduct

/-! ### Bounded modulus projections in finite dimension -/

/-- Every algebraic complement pair in a finite-dimensional real normed space is a topological
complement pair. -/
theorem isTopCompl_of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {p q : Submodule ℝ E} (h : IsCompl p q) :
    Submodule.IsTopCompl p q :=
  ⟨h, (p.projection q h).continuous_of_finiteDimensional⟩

section Projections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The bounded projection of `T : E →L[ℝ] E` onto `modulusSubspace T P` along
`modulusSubspace T (fun r ↦ ¬ P r)`. -/
noncomputable def modulusProjL (T : E →L[ℝ] E) (P : ℝ → Prop) : E →L[ℝ] E :=
  (modulusSubspace (T : End ℝ E) P).projectionL
    (modulusSubspace (T : End ℝ E) (fun r ↦ ¬ P r))
    (isTopCompl_of_finiteDimensional (modulusSubspace_isCompl_not (T : End ℝ E) P))

/-- The bounded projection of `T` onto `stableSubspace T` along `centerUnstableSubspace T`. -/
noncomputable def stableProjL (T : E →L[ℝ] E) : E →L[ℝ] E := modulusProjL T (· < 1)

/-- The bounded projection of `T` onto `centerSubspace T` along `modulusSubspace T (· ≠ 1)`. -/
noncomputable def centerProjL (T : E →L[ℝ] E) : E →L[ℝ] E := modulusProjL T (· = 1)

/-- The bounded projection of `T` onto `unstableSubspace T` along `centerStableSubspace T`. -/
noncomputable def unstableProjL (T : E →L[ℝ] E) : E →L[ℝ] E := modulusProjL T (1 < ·)

/-- The bounded projection of `T` onto `centerStableSubspace T` along `unstableSubspace T`. -/
noncomputable def centerStableProjL (T : E →L[ℝ] E) : E →L[ℝ] E := modulusProjL T (· ≤ 1)

/-- The bounded projection of `T` onto `centerUnstableSubspace T` along `stableSubspace T`. -/
noncomputable def centerUnstableProjL (T : E →L[ℝ] E) : E →L[ℝ] E := modulusProjL T (1 ≤ ·)

theorem modulusProjL_def (T : E →L[ℝ] E) (P : ℝ → Prop) :
    modulusProjL T P =
      (modulusSubspace (T : End ℝ E) P).projectionL
        (modulusSubspace (T : End ℝ E) (fun r ↦ ¬ P r))
        (isTopCompl_of_finiteDimensional (modulusSubspace_isCompl_not (T : End ℝ E) P)) := by rfl

theorem stableProjL_def (T : E →L[ℝ] E) : stableProjL T = modulusProjL T (· < 1) := by rfl
theorem centerProjL_def (T : E →L[ℝ] E) : centerProjL T = modulusProjL T (· = 1) := by rfl
theorem unstableProjL_def (T : E →L[ℝ] E) : unstableProjL T = modulusProjL T (1 < ·) := by rfl
theorem centerStableProjL_def (T : E →L[ℝ] E) :
    centerStableProjL T = modulusProjL T (· ≤ 1) := by rfl
theorem centerUnstableProjL_def (T : E →L[ℝ] E) :
    centerUnstableProjL T = modulusProjL T (1 ≤ ·) := by rfl

/-- `modulusProjL T P` is an idempotent continuous linear map. -/
@[simp] theorem isIdempotentElem_modulusProjL (T : E →L[ℝ] E) (P : ℝ → Prop) :
    IsIdempotentElem (modulusProjL T P) :=
  modulusProjL_def T P ▸ Submodule.isIdempotentElem_projectionL _

/-- The range of `modulusProjL T P` is `modulusSubspace T P`. -/
@[simp] theorem range_modulusProjL (T : E →L[ℝ] E) (P : ℝ → Prop) :
    (modulusProjL T P).range = modulusSubspace (T : End ℝ E) P :=
  modulusProjL_def T P ▸ Submodule.range_projectionL _

/-- The kernel of `modulusProjL T P` is `modulusSubspace T (fun r ↦ ¬ P r)`. -/
@[simp] theorem ker_modulusProjL (T : E →L[ℝ] E) (P : ℝ → Prop) :
    (modulusProjL T P).ker = modulusSubspace (T : End ℝ E) (fun r ↦ ¬ P r) :=
  modulusProjL_def T P ▸ Submodule.ker_projectionL _

/-- Every value `modulusProjL T P x` belongs to `modulusSubspace T P`. -/
theorem modulusProjL_apply_mem (T : E →L[ℝ] E) (P : ℝ → Prop) (x : E) :
    modulusProjL T P x ∈ modulusSubspace (T : End ℝ E) P := by
  rw [modulusProjL_def]; exact Submodule.projectionL_apply_mem _ x

/-- `modulusProjL T P` acts as the identity on `modulusSubspace T P`. -/
theorem modulusProjL_apply_of_mem (T : E →L[ℝ] E) {P : ℝ → Prop} {x : E}
    (hx : x ∈ modulusSubspace (T : End ℝ E) P) : modulusProjL T P x = x := by
  rw [modulusProjL_def]; exact Submodule.projectionL_apply_left _ ⟨x, hx⟩

/-- `modulusProjL T P x = 0` iff `x ∈ modulusSubspace T (fun r ↦ ¬ P r)`. -/
theorem modulusProjL_apply_eq_zero_iff (T : E →L[ℝ] E) (P : ℝ → Prop) (x : E) :
    modulusProjL T P x = 0 ↔ x ∈ modulusSubspace (T : End ℝ E) (fun r ↦ ¬ P r) := by
  rw [modulusProjL_def]; exact Submodule.projectionL_apply_eq_zero_iff _

/-- `modulusProjL T P` commutes with `T`. -/
theorem commute_modulusProjL (T : E →L[ℝ] E) (P : ℝ → Prop) : Commute T (modulusProjL T P) := by
  ext x
  have hx : x = modulusProjL T P x + (x - modulusProjL T P x) := by abel
  have h1 : T (modulusProjL T P x) ∈ modulusSubspace (T : End ℝ E) P :=
    mapsTo_modulusSubspace (T : End ℝ E) P (modulusProjL_apply_mem T P x)
  have h2 : T (x - modulusProjL T P x) ∈ modulusSubspace (T : End ℝ E) (fun r ↦ ¬ P r) := by
    refine mapsTo_modulusSubspace (T : End ℝ E) (fun r ↦ ¬ P r) ?_
    rw [SetLike.mem_coe, ← modulusProjL_apply_eq_zero_iff, map_sub,
      modulusProjL_apply_of_mem T (modulusProjL_apply_mem T P x), sub_self]
  calc (T * modulusProjL T P) x = T (modulusProjL T P x) := rfl
    _ = modulusProjL T P (T (modulusProjL T P x)) +
          modulusProjL T P (T (x - modulusProjL T P x)) := by
        rw [modulusProjL_apply_of_mem T h1,
          (modulusProjL_apply_eq_zero_iff T P _).mpr h2, add_zero]
    _ = (modulusProjL T P * T) x := by
        change modulusProjL T P (T (modulusProjL T P x)) +
          modulusProjL T P (T (x - modulusProjL T P x)) = modulusProjL T P (T x)
        rw [← map_add, ← map_add, ← hx]

/-- `modulusProjL T P` commutes pointwise with applying `T`. -/
theorem modulusProjL_apply_apply (T : E →L[ℝ] E) (P : ℝ → Prop) (x : E) :
    modulusProjL T P (T x) = T (modulusProjL T P x) :=
  DFunLike.congr_fun (commute_modulusProjL T P).symm.eq x

/-- `modulusProjL T P` commutes with powers `T ^ n`. -/
theorem modulusProjL_pow_apply (T : E →L[ℝ] E) (P : ℝ → Prop) (n : ℕ) (x : E) :
    modulusProjL T P ((T ^ n) x) = (T ^ n) (modulusProjL T P x) :=
  DFunLike.congr_fun ((commute_modulusProjL T P).symm.pow_right n).eq x

/-- The projections `stableProjL`, `centerProjL`, and `unstableProjL` sum to `id`. -/
theorem stableProjL_add_centerProjL_add_unstableProjL (T : E →L[ℝ] E) :
    stableProjL T + centerProjL T + unstableProjL T = ContinuousLinearMap.id ℝ E := by
  ext x
  have hx : x ∈ stableSubspace (T : End ℝ E) ⊔
      (centerSubspace (T : End ℝ E) ⊔ unstableSubspace (T : End ℝ E)) := by
    rw [centerSubspace_sup_unstableSubspace,
      (isCompl_stableSubspace_centerUnstableSubspace _).sup_eq_top]
    trivial
  obtain ⟨x₀, hx₀, x₁₂, hx₁₂, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx₁₂
  rw [stableSubspace_def] at hx₀
  rw [centerSubspace_def] at hx₁
  rw [unstableSubspace_def] at hx₂
  have hS : stableProjL T (x₀ + (x₁ + x₂)) = x₀ := by
    rw [stableProjL_def, map_add, map_add, modulusProjL_apply_of_mem T hx₀,
      (modulusProjL_apply_eq_zero_iff T (· < 1) x₁).mpr
        (modulusSubspace_mono _ (fun _ h ↦ h ▸ by norm_num) hx₁),
      (modulusProjL_apply_eq_zero_iff T (· < 1) x₂).mpr
        (modulusSubspace_mono _ (fun _ h ↦ h.not_gt) hx₂), add_zero, add_zero]
  have hC : centerProjL T (x₀ + (x₁ + x₂)) = x₁ := by
    rw [centerProjL_def, map_add, map_add,
      (modulusProjL_apply_eq_zero_iff T (· = 1) x₀).mpr
        (modulusSubspace_mono _ (fun _ h ↦ h.ne) hx₀),
      modulusProjL_apply_of_mem T hx₁,
      (modulusProjL_apply_eq_zero_iff T (· = 1) x₂).mpr
        (modulusSubspace_mono _ (fun _ h ↦ h.ne') hx₂), zero_add, add_zero]
  have hU : unstableProjL T (x₀ + (x₁ + x₂)) = x₂ := by
    rw [unstableProjL_def, map_add, map_add,
      (modulusProjL_apply_eq_zero_iff T (1 < ·) x₀).mpr
        (modulusSubspace_mono _ (fun _ h ↦ h.not_gt) hx₀),
      (modulusProjL_apply_eq_zero_iff T (1 < ·) x₁).mpr
        (modulusSubspace_mono _ (fun _ h ↦ h ▸ by norm_num) hx₁),
      modulusProjL_apply_of_mem T hx₂, zero_add, zero_add]
  simp only [add_apply, id_apply, hS, hC, hU]
  abel

/-- The modulus-level projections over `moduliSet (T : End ℝ E).charpoly` sum to `id`. -/
theorem sum_modulusProjL_moduliSet (T : E →L[ℝ] E) :
    ∑ r ∈ moduliSet (T : End ℝ E).charpoly, modulusProjL T (· = r) =
      ContinuousLinearMap.id ℝ E := by
  classical
  ext x
  have hx : x ∈ ⨆ r ∈ moduliSet (T : End ℝ E).charpoly, modulusSubspace (T : End ℝ E) (· = r) := by
    rw [iSup_modulusSubspace_eq_top]; trivial
  rw [sum_apply, id_apply]
  induction hx using Submodule.iSup_induction' with
  | mem s y hy =>
    by_cases hs : s ∈ moduliSet (T : End ℝ E).charpoly
    · have hy' : y ∈ modulusSubspace (T : End ℝ E) (· = s) := by simpa [hs] using hy
      rw [Finset.sum_eq_single s]
      · exact modulusProjL_apply_of_mem T hy'
      · intro r _ hrs
        exact (modulusProjL_apply_eq_zero_iff T (· = r) y).mpr
          (modulusSubspace_mono _ (fun _ h ↦ h.symm ▸ hrs.symm) hy')
      · intro hns; exact absurd hs hns
    · simp only [hs, iSup_false, Submodule.mem_bot] at hy
      simp [hy]
  | zero => simp
  | add y z _ _ hy hz => simp only [map_add, Finset.sum_add_distrib, hy, hz]

/-- Conjugation covariance of `modulusProjL` under continuous linear equivalences. -/
theorem modulusProjL_conj {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] (e : E ≃L[ℝ] E') (T : E →L[ℝ] E) (P : ℝ → Prop) :
    modulusProjL (e.toContinuousLinearMap ∘L T ∘L e.symm.toContinuousLinearMap) P =
      e.toContinuousLinearMap ∘L modulusProjL T P ∘L e.symm.toContinuousLinearMap := by
  let T' := e.toContinuousLinearMap ∘L T ∘L e.symm.toContinuousLinearMap
  have hT'_coe : (T' : End ℝ E') = e.toLinearEquiv.conj (T : End ℝ E) := by ext x; rfl
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  have hdec : x = modulusProjL T P x + (x - modulusProjL T P x) := by abel
  have h1 : e (modulusProjL T P x) ∈ modulusSubspace (T' : End ℝ E') P := by
    rw [hT'_coe, modulusSubspace_conj]
    exact Submodule.mem_map_of_mem (modulusProjL_apply_mem T P x)
  have h2 : e (x - modulusProjL T P x) ∈ modulusSubspace (T' : End ℝ E') (fun r ↦ ¬ P r) := by
    rw [hT'_coe, modulusSubspace_conj]
    refine Submodule.mem_map_of_mem ?_
    rw [← modulusProjL_apply_eq_zero_iff, map_sub,
      modulusProjL_apply_of_mem T (modulusProjL_apply_mem T P x), sub_self]
  rw [comp_apply, comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    e.symm_apply_apply]
  change modulusProjL T' P (e x) = e (modulusProjL T P x)
  conv_lhs => rw [hdec, map_add, map_add]
  rw [modulusProjL_apply_of_mem T' h1, (modulusProjL_apply_eq_zero_iff T' P _).mpr h2, add_zero]

end Projections

/-! ### Uniform Gelfand-radius contraction and projection bounds -/

section UniformBounds

section NoFinDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma restrict_pow_coe {T : E →L[ℝ] E} {W : Submodule ℝ E}
    {S : W →L[ℝ] W} (hS : ∀ w : W, (S w : E) = T (w : E)) (n : ℕ) (w : W) :
    ((S ^ n) w : E) = (T ^ n) (w : E) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_def, comp_apply, pow_succ', mul_def, comp_apply, hS, ih]

private lemma aeval_restrict {T : E →L[ℝ] E} {W : Submodule ℝ E}
    {S : W →L[ℝ] W} (hS : ∀ w : W, (S w : E) = T (w : E)) (p : ℝ[X]) (w : W) :
    ((aeval (S : W →ₗ[ℝ] W) p w : W) : E) = aeval (T : End ℝ E) p (w : E) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hp, hq]
  | monomial n r =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp,
      LinearMap.smul_apply, one_apply_eq_self, Submodule.coe_smul_of_tower]
    have hpow : ∀ m : ℕ, (((S : W →ₗ[ℝ] W) ^ m) w : E) = ((T : End ℝ E) ^ m) (w : E) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
        change (S (((S : W →ₗ[ℝ] W) ^ m) w) : E) = T (((T : End ℝ E) ^ m) (w : E))
        rw [hS, ihm]
    exact congrArg (r • ·) (hpow n)

/-- Continuous families of continuous linear equivalences on a compact index space have uniform
operator-norm bounds for both the forward and inverse maps. -/
theorem exists_opNorm_bounds_of_compact {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    (Φ : ι → E ≃L[ℝ] E) (h1 : Continuous fun i ↦ (Φ i : E →L[ℝ] E))
    (h2 : Continuous fun i ↦ ((Φ i).symm : E →L[ℝ] E)) :
    ∃ R₁ R₂ : ℝ, (∀ i, ‖(Φ i : E →L[ℝ] E)‖ ≤ R₁) ∧
      (∀ i, ‖((Φ i).symm : E →L[ℝ] E)‖ ≤ R₂) := by
  rcases isEmpty_or_nonempty ι with hempty | hne
  · exact ⟨0, 0, fun i ↦ (hempty.false i).elim, fun i ↦ (hempty.false i).elim⟩
  · obtain ⟨i₁, _, hi₁⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (continuous_norm.comp h1).continuousOn
    obtain ⟨i₂, _, hi₂⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (continuous_norm.comp h2).continuousOn
    exact ⟨‖(Φ i₁ : E →L[ℝ] E)‖, ‖((Φ i₂).symm : E →L[ℝ] E)‖,
      fun i ↦ hi₁ (Set.mem_univ i), fun i ↦ hi₂ (Set.mem_univ i)⟩

end NoFinDim

section FinDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Core Gelfand-radius power bound on any `T`-invariant subspace `W` whose restriction is
annihilated by a real polynomial `q` with all complex roots in the open disc `{z | ‖z‖ < R}`. -/
theorem exists_norm_pow_le_of_aeval_restrict_eq_zero {T : E →L[ℝ] E} {W : Submodule ℝ E}
    {S : W →L[ℝ] W} (hS : ∀ w : W, (S w : E) = T (w : E)) {q : ℝ[X]}
    (hq : aeval (S : W →ₗ[ℝ] W) q = 0)
    {R : ℝ} (hR : 0 < R) (hroots : ∀ z : ℂ, aeval z q = 0 → ‖z‖ < R) :
    ∃ C ≥ (1 : ℝ), ∃ a ∈ Set.Ioo (0 : ℝ) R, ∀ (n : ℕ) (x : E), x ∈ W →
      ‖(T ^ n) x‖ ≤ C * a ^ n * ‖x‖ := by
  rcases subsingleton_or_nontrivial W with _ | _
  · refine ⟨1, le_rfl, R / 2, ⟨half_pos hR, half_lt_self hR⟩, fun n x hx ↦ ?_⟩
    have hx0 : (⟨x, hx⟩ : W) = 0 := Subsingleton.elim _ _
    have hxE : x = 0 := congrArg Subtype.val hx0
    simp [hxE]
  · have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
    have : FiniteDimensional ℝ (TauCeti.Complexification W) :=
      (TauCeti.Complexification.equivProd W).symm.toLinearEquiv.finiteDimensional
    have : FiniteDimensional ℂ (TauCeti.Complexification W) :=
      Module.Finite.of_restrictScalars_finite ℝ ℂ _
    have : CompleteSpace (TauCeti.Complexification W) := FiniteDimensional.completeSpace ℂ _
    have : Nontrivial (TauCeti.Complexification W) :=
      (TauCeti.Complexification.ofRealLI W).injective.nontrivial
    have hqC : aeval S.complexify (q.map (algebraMap ℝ ℂ)) = 0 := by
      rw [aeval_map_algebraMap, ← complexifyAlgHom_apply, aeval_algHom_apply]
      have hS0 : aeval S q = 0 :=
        coe_injective (by rw [toLinearMap_aeval, toLinearMap_zero]; exact hq)
      rw [hS0, map_zero]
    let rnn : ℝ≥0 := Real.toNNReal R
    have hspec : ∀ z ∈ spectrum ℂ S.complexify, ‖z‖₊ < rnn := by
      intro z hz
      have hsub := spectrum.subset_polynomial_aeval S.complexify (q.map (algebraMap ℝ ℂ))
        ⟨z, hz, rfl⟩
      rw [hqC, spectrum.zero_eq, Set.mem_singleton_iff] at hsub
      rw [← NNReal.coe_lt_coe, coe_nnNorm, Real.coe_toNNReal R hR.le]
      exact hroots z (by rwa [← eval_map_algebraMap])
    have hρ := spectrum.spectralRadius_lt_of_forall_lt _ hspec
    rw [spectrum.spectralRadius_eq_gelfandRadius,
      ENNReal.ofReal_lt_coe_iff (gelfandRadius_nonneg _), Real.coe_toNNReal R hR.le] at hρ
    let a : ℝ := (gelfandRadius S.complexify + R) / 2
    have ha0 : 0 < a := by
      have hg : 0 ≤ gelfandRadius S.complexify := gelfandRadius_nonneg _
      dsimp only [a]; linarith
    have haR : a < R := by dsimp only [a]; linarith
    have hga : gelfandRadius S.complexify < a := by dsimp only [a]; linarith
    obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt S.complexify hga
    refine ⟨max C 1, le_max_right C 1, a, ⟨ha0, haR⟩, fun n x hx ↦ ?_⟩
    have hSn : ‖S ^ n‖ ≤ max C 1 * a ^ n := by
      rw [← norm_complexify, complexify_pow]
      exact (hC n).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (pow_nonneg ha0.le n))
    calc ‖(T ^ n) x‖ = ‖((S ^ n) ⟨x, hx⟩ : E)‖ := by rw [restrict_pow_coe hS n ⟨x, hx⟩]
      _ = ‖(S ^ n) ⟨x, hx⟩‖ := rfl
      _ ≤ ‖S ^ n‖ * ‖(⟨x, hx⟩ : W)‖ := le_opNorm _ _
      _ ≤ (max C 1 * a ^ n) * ‖x‖ := mul_le_mul_of_nonneg_right hSn (norm_nonneg x)

/-- Uniform operator-norm bound on `modulusSubspace (T : End ℝ E) (· < R)` for `0 < R`. -/
theorem exists_norm_pow_le_on_modulusSubspace_lt (T : E →L[ℝ] E) {R : ℝ} (hR : 0 < R) :
    ∃ C ≥ (1 : ℝ), ∃ a ∈ Set.Ioo (0 : ℝ) R, ∀ (n : ℕ) (x : E),
      x ∈ modulusSubspace (T : End ℝ E) (· < R) → ‖(T ^ n) x‖ ≤ C * a ^ n * ‖x‖ := by
  obtain ⟨p₁, p₂, hcop, hmul, h₁, h₂⟩ :=
    exists_isCoprime_mul_eq_of_norm (T : End ℝ E).charpoly_monic.ne_zero (· < R)
  have hker := modulusSubspace_eq_ker_aeval (P := (· < R)) (T : End ℝ E)
    (T : End ℝ E).aeval_self_charpoly hcop hmul h₁ h₂
  have hW : ∀ x ∈ modulusSubspace (T : End ℝ E) (· < R),
      T x ∈ modulusSubspace (T : End ℝ E) (· < R) :=
    mapsTo_modulusSubspace (T : End ℝ E) (· < R)
  let S : modulusSubspace (T : End ℝ E) (· < R) →L[ℝ] modulusSubspace (T : End ℝ E) (· < R) :=
    (T.comp (modulusSubspace (T : End ℝ E) (· < R)).subtypeL).codRestrict _ fun u ↦ hW u u.2
  have hS : ∀ w : modulusSubspace (T : End ℝ E) (· < R), (S w : E) = T (w : E) := fun _ ↦ rfl
  refine exists_norm_pow_le_of_aeval_restrict_eq_zero hS (q := p₁) ?_ hR h₁
  ext w
  rw [LinearMap.zero_apply, Submodule.coe_zero, aeval_restrict hS]
  exact LinearMap.mem_ker.mp (hker ▸ w.2)

/-- Uniform exponential contraction bound on the stable subspace `E⁻(T)`. -/
theorem exists_norm_pow_le_on_stableSubspace (T : E →L[ℝ] E) :
    ∃ C ≥ (1 : ℝ), ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∀ (n : ℕ) (x : E),
      x ∈ stableSubspace (T : End ℝ E) → ‖(T ^ n) x‖ ≤ C * a ^ n * ‖x‖ := by
  rw [stableSubspace_def]
  exact exists_norm_pow_le_on_modulusSubspace_lt T one_pos

/-- Uniform bounded-family contraction bound for a family `Φ i ∘L T₀ ∘L (Φ i)⁻¹` of conjugates
of `T₀` with uniformly bounded forward/inverse norms. -/
theorem exists_uniform_norm_pow_le_on_stableSubspace_conj {ι : Type*} (T₀ : E →L[ℝ] E)
    (Φ : ι → E ≃L[ℝ] E) {R₁ R₂ : ℝ}
    (hR₁ : ∀ i, ‖(Φ i : E →L[ℝ] E)‖ ≤ R₁) (hR₂ : ∀ i, ‖((Φ i).symm : E →L[ℝ] E)‖ ≤ R₂) :
    ∃ C ≥ (1 : ℝ), ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∀ (i : ι) (n : ℕ) (x : E),
      x ∈ stableSubspace (((Φ i).toContinuousLinearMap ∘L T₀ ∘L
        (Φ i).symm.toContinuousLinearMap : E →L[ℝ] E) : End ℝ E) →
      ‖(((Φ i).toContinuousLinearMap ∘L T₀ ∘L
        (Φ i).symm.toContinuousLinearMap) ^ n) x‖ ≤ C * a ^ n * ‖x‖ := by
  obtain ⟨C₀, hC₀, a, ha, hbound⟩ := exists_norm_pow_le_on_stableSubspace T₀
  refine ⟨max (max R₁ 0 * C₀ * max R₂ 0) 1, le_max_right _ _, a, ha, fun i n x hx ↦ ?_⟩
  let M : E →L[ℝ] E := (Φ i).toContinuousLinearMap ∘L T₀ ∘L (Φ i).symm.toContinuousLinearMap
  have hM_coe : (M : End ℝ E) = (Φ i).toLinearEquiv.conj (T₀ : End ℝ E) := by ext; rfl
  rw [stableSubspace_def, hM_coe, modulusSubspace_conj, Submodule.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hpow : (M ^ n) ((Φ i) y) = (Φ i) ((T₀ ^ n) y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_def, comp_apply, ih, pow_succ', mul_def, comp_apply]
      change (Φ i) (T₀ ((Φ i).symm ((Φ i) ((T₀ ^ n) y)))) = (Φ i) (T₀ ((T₀ ^ n) y))
      rw [(Φ i).symm_apply_apply]
  have hy_norm : ‖y‖ ≤ max R₂ 0 * ‖(Φ i) y‖ := by
    calc ‖y‖ = ‖((Φ i).symm : E →L[ℝ] E) ((Φ i) y)‖ := by simp
      _ ≤ ‖((Φ i).symm : E →L[ℝ] E)‖ * ‖(Φ i) y‖ := le_opNorm _ _
      _ ≤ max R₂ 0 * ‖(Φ i) y‖ :=
        mul_le_mul_of_nonneg_right ((hR₂ i).trans (le_max_left _ _)) (norm_nonneg _)
  have hhy : y ∈ stableSubspace (T₀ : End ℝ E) := by rw [stableSubspace_def]; exact hy
  calc ‖(M ^ n) ((Φ i) y)‖ = ‖((Φ i) : E →L[ℝ] E) ((T₀ ^ n) y)‖ := by rw [hpow]; rfl
    _ ≤ ‖(Φ i : E →L[ℝ] E)‖ * ‖(T₀ ^ n) y‖ := le_opNorm _ _
    _ ≤ max R₁ 0 * (C₀ * a ^ n * ‖y‖) := by
        refine mul_le_mul ((hR₁ i).trans (le_max_left _ _)) (hbound n y hhy) (norm_nonneg _)
          (le_max_right _ _)
    _ ≤ max R₁ 0 * (C₀ * a ^ n * (max R₂ 0 * ‖(Φ i) y‖)) := by
        have hpos : 0 ≤ C₀ * a ^ n := mul_nonneg (by linarith) (pow_nonneg ha.1.le n)
        gcongr
    _ = (max R₁ 0 * C₀ * max R₂ 0) * a ^ n * ‖(Φ i) y‖ := by ring
    _ ≤ max (max R₁ 0 * C₀ * max R₂ 0) 1 * a ^ n * ‖(Φ i) y‖ := by
        have hpos : 0 ≤ a ^ n := pow_nonneg ha.1.le n
        gcongr
        exact le_max_left _ _

/-- Uniform backward contraction bound for `(Φ i ∘L e₀ ∘L (Φ i)⁻¹)⁻¹` on the unstable
subspace of the conjugated operator across a uniformly bounded conjugacy family. -/
theorem exists_uniform_norm_symm_pow_le_on_unstableSubspace_conj {ι : Type*}
    (e₀ : E ≃L[ℝ] E) (Φ : ι → E ≃L[ℝ] E) {R₁ R₂ : ℝ}
    (hR₁ : ∀ i, ‖(Φ i : E →L[ℝ] E)‖ ≤ R₁) (hR₂ : ∀ i, ‖((Φ i).symm : E →L[ℝ] E)‖ ≤ R₂) :
    ∃ C ≥ (1 : ℝ), ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∀ (i : ι) (n : ℕ) (x : E),
      x ∈ unstableSubspace (((Φ i).toContinuousLinearMap ∘L (e₀ : E →L[ℝ] E) ∘L
        (Φ i).symm.toContinuousLinearMap : E →L[ℝ] E) : End ℝ E) →
      ‖(((Φ i).toContinuousLinearMap ∘L (e₀.symm : E →L[ℝ] E) ∘L
        (Φ i).symm.toContinuousLinearMap) ^ n) x‖ ≤ C * a ^ n * ‖x‖ := by
  obtain ⟨C, hC, a, ha, hbound⟩ :=
    exists_uniform_norm_pow_le_on_stableSubspace_conj (e₀.symm : E →L[ℝ] E) Φ hR₁ hR₂
  refine ⟨C, hC, a, ha, fun i n x hx ↦ hbound i n x ?_⟩
  let ei : E ≃L[ℝ] E := (Φ i).symm.trans (e₀.trans (Φ i))
  have h1 : (ei.toLinearEquiv : End ℝ E) = (((Φ i).toContinuousLinearMap ∘L (e₀ : E →L[ℝ] E) ∘L
      (Φ i).symm.toContinuousLinearMap : E →L[ℝ] E) : End ℝ E) := by
    apply LinearMap.ext; intro y; rfl
  have h2 : (ei.toLinearEquiv.symm : End ℝ E) = (((Φ i).toContinuousLinearMap ∘L
      (e₀.symm : E →L[ℝ] E) ∘L (Φ i).symm.toContinuousLinearMap : E →L[ℝ] E) : End ℝ E) := by
    apply LinearMap.ext; intro y; rfl
  change x ∈ stableSubspace (((Φ i).toContinuousLinearMap ∘L (e₀.symm : E →L[ℝ] E) ∘L
      (Φ i).symm.toContinuousLinearMap : E →L[ℝ] E) : End ℝ E)
  rw [← h2, stableSubspace_symm, h1]
  exact hx

/-- Uniform operator-norm bound on `modulusProjL` across a uniformly bounded conjugated family. -/
theorem exists_uniform_norm_modulusProjL_le_conj {ι : Type*} (T₀ : E →L[ℝ] E)
    (Φ : ι → E ≃L[ℝ] E) {R₁ R₂ : ℝ}
    (hR₁ : ∀ i, ‖(Φ i : E →L[ℝ] E)‖ ≤ R₁) (hR₂ : ∀ i, ‖((Φ i).symm : E →L[ℝ] E)‖ ≤ R₂)
    (P : ℝ → Prop) :
    ∃ K > (0 : ℝ), ∀ i : ι,
      ‖modulusProjL ((Φ i).toContinuousLinearMap ∘L T₀ ∘L
        (Φ i).symm.toContinuousLinearMap) P‖ ≤ K := by
  refine ⟨max (max R₁ 0 * ‖modulusProjL T₀ P‖ * max R₂ 0) 1, by positivity, fun i ↦ ?_⟩
  rw [modulusProjL_conj]
  calc ‖(Φ i).toContinuousLinearMap ∘L modulusProjL T₀ P ∘L (Φ i).symm.toContinuousLinearMap‖
      ≤ ‖(Φ i : E →L[ℝ] E)‖ * ‖modulusProjL T₀ P ∘L (Φ i).symm.toContinuousLinearMap‖ :=
        opNorm_comp_le _ _
    _ ≤ max R₁ 0 * (‖modulusProjL T₀ P‖ * ‖((Φ i).symm : E →L[ℝ] E)‖) :=
        mul_le_mul ((hR₁ i).trans (le_max_left _ _)) (opNorm_comp_le _ _) (norm_nonneg _)
          (le_max_right _ _)
    _ ≤ max R₁ 0 * (‖modulusProjL T₀ P‖ * max R₂ 0) := by
        gcongr
        exact (hR₂ i).trans (le_max_left _ _)
    _ = max R₁ 0 * ‖modulusProjL T₀ P‖ * max R₂ 0 := by ring
    _ ≤ max (max R₁ 0 * ‖modulusProjL T₀ P‖ * max R₂ 0) 1 := le_max_left _ _

end FinDim

end UniformBounds

end Papers.arxiv_2212_05308
