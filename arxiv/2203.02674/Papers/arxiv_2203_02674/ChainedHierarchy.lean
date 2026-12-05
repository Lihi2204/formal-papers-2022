module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Feasibility and method of
   multi-step Hermitization of crypto-Hermitian quantum Hamiltonians", arXiv:2203.02674 (v1),
   https://arxiv.org/abs/2203.02674, DOI: https://doi.org/10.1140/epjp/s13360-022-02567-0.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.ChainedMetric.Basic

import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

/-!
# Chained Metric Hierarchies, Conjugation Recurrences, and Relegation

Given a sequence of bounded operators `Z : ℕ → (E →L[𝕜] E)` on a complete Hilbert space `E` over
`𝕜` (`[RCLike 𝕜]`) and a chain depth `N : ℕ`, the descending operator products
`levelMetric Z N j = ChainedMetric.descendProd Z N j` (`j ≤ N`) induce the `K`-plet (`K = N + 1`)
of deformed sesquilinear forms `levelInner Z N j x y = ⟪x, levelMetric Z N j y⟫_𝕜`, antilinear
duality maps `levelBra Z N j : E →ₗ⋆[𝕜] StrongDual 𝕜 E`, and metric-twisted adjoints
`levelAdjoint Z N j Λ = (levelMetric Z N j).metricAdjoint Λ`.

## Main declarations

* `Papers.arxiv_2203_02674.levelMetric`, `Papers.arxiv_2203_02674.levelInner`,
  `Papers.arxiv_2203_02674.levelBra`, `Papers.arxiv_2203_02674.levelAdjoint`,
  `Papers.arxiv_2203_02674.IsLevelSelfAdjoint`,
  `Papers.arxiv_2203_02674.IsLevelStrictlyPositive`: chained deformed inner-product hierarchy
  and level-dependent self-adjointness and positivity.
* `Papers.arxiv_2203_02674.isStrictlyPositive_levelMetric`: inductive strict positivity of
  `levelMetric Z N j` (`j ≤ N`) when each `Z j` (`1 ≤ j ≤ N`) is level-`j` strictly positive.
* `Papers.arxiv_2203_02674.levelAdjoint_succ_right`,
  `Papers.arxiv_2203_02674.levelAdjoint_step`: one-step and multi-step metric-twisted conjugation
  recurrences.
* `Papers.arxiv_2203_02674.isLevelSelfAdjoint_iff_quasiHermitian`: relegation equivalence between
  level-`j` self-adjointness and level-`m` quasi-Hermiticity.
* `Papers.arxiv_2203_02674.isLevelSelfAdjoint_prefixProd`,
  `Papers.arxiv_2203_02674.levelAdjoint_quasiHermitian_of_lt`,
  `Papers.arxiv_2203_02674.isLevelSelfAdjoint_zero_levelMetric`,
  `Papers.arxiv_2203_02674.isLevelSelfAdjoint_zero_iff_commute`: self-adjointness of prefix
  products and intermediate metrics, and commutativity characterization of level-`0` observability.

## Source correspondence

* Section 4, Eqs. (16)–(31) and Tables 1–2: $K$-plet metric hierarchy, recurrences, and
  relegation framework.
* Section 5.1–5.2, Eqs. (32)–(34): conjugation recurrences and
  charge observability foundations.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open ChainedMetric ContinuousLinearMap
open scoped ComplexConjugate InnerProduct InnerProductSpace

namespace Papers.arxiv_2203_02674

section LevelDefinitions

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Descending metric operator `Θ_{(N, j)} = Z N ∘L Z (N - 1) ∘L ... ∘L Z (j + 1)` for a chain
of length `N`. -/
def levelMetric (Z : ℕ → (E →L[𝕜] E)) (N j : ℕ) : E →L[𝕜] E :=
  descendProd Z N j

/-- Definitional expansion of `levelMetric`. -/
theorem levelMetric_def (Z : ℕ → (E →L[𝕜] E)) (N j : ℕ) :
    levelMetric Z N j = descendProd Z N j := rfl

@[simp, grind =]
theorem levelMetric_self (Z : ℕ → (E →L[𝕜] E)) (N : ℕ) : levelMetric Z N N = 1 :=
  descendProd_self Z N

@[simp, grind =]
theorem levelMetric_eq_one_of_le (Z : ℕ → (E →L[𝕜] E)) {N j : ℕ} (h : N ≤ j) :
    levelMetric Z N j = 1 :=
  descendProd_eq_one_of_le Z h

/-- Right-peeling identity for `levelMetric`: when `j < N`,
`levelMetric Z N j = levelMetric Z N (j + 1) ∘L Z (j + 1)`. -/
theorem levelMetric_succ_right (Z : ℕ → (E →L[𝕜] E)) {N j : ℕ} (h : j < N) :
    levelMetric Z N j = levelMetric Z N (j + 1) ∘L Z (j + 1) :=
  descendProd_eq_mul_succ_right Z h

/-- Cocycle identity for `levelMetric`: when `k ≤ j ≤ N`,
`levelMetric Z N j ∘L levelMetric Z j k = levelMetric Z N k`. -/
theorem levelMetric_comp_levelMetric (Z : ℕ → (E →L[𝕜] E)) {k j N : ℕ} (hkj : k ≤ j)
    (hjN : j ≤ N) : levelMetric Z N j ∘L levelMetric Z j k = levelMetric Z N k :=
  descendProd_mul_descendProd Z hkj hjN

/-- Level-`j` deformed inner product `⟪x, levelMetric Z N j y⟫_𝕜`. -/
def levelInner (Z : ℕ → (E →L[𝕜] E)) (N j : ℕ) (x y : E) : 𝕜 :=
  ⟪x, levelMetric Z N j y⟫_𝕜

/-- Definitional expansion of `levelInner`. -/
theorem levelInner_def (Z : ℕ → (E →L[𝕜] E)) (N j : ℕ) (x y : E) :
    levelInner Z N j x y = ⟪x, levelMetric Z N j y⟫_𝕜 := rfl

@[simp, grind =]
theorem levelInner_self (Z : ℕ → (E →L[𝕜] E)) (N : ℕ) (x y : E) :
    levelInner Z N N x y = ⟪x, y⟫_𝕜 := by
  simp [levelInner_def]

/-- Recursive relation for `levelInner`: when `j < N`,
`levelInner Z N j x y = levelInner Z N (j + 1) x (Z (j + 1) y)`. -/
theorem levelInner_succ_right (Z : ℕ → (E →L[𝕜] E)) {N j : ℕ} (h : j < N) (x y : E) :
    levelInner Z N j x y = levelInner Z N (j + 1) x (Z (j + 1) y) := by
  rw [levelInner_def, levelMetric_succ_right Z h, comp_apply, levelInner_def]

end LevelDefinitions

section ChainedHierarchy

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- Level-`j` antilinear Riesz duality map sending `x : E` to `y ↦ levelInner Z N j x y`. -/
def levelBra (Z : ℕ → (E →L[𝕜] E)) (N j : ℕ) : E →ₗ⋆[𝕜] StrongDual 𝕜 E where
  toFun x := (InnerProductSpace.toDual 𝕜 E x).comp (levelMetric Z N j)
  map_add' x y := by ext z; simp
  map_smul' c x := by ext z; simp [inner_smul_left]

/-- Definitional expansion of `levelBra`. -/
theorem levelBra_def (Z : ℕ → (E →L[𝕜] E)) (N j : ℕ) (x : E) :
    levelBra Z N j x = (InnerProductSpace.toDual 𝕜 E x).comp (levelMetric Z N j) := rfl

@[simp, grind =]
theorem levelBra_apply (Z : ℕ → (E →L[𝕜] E)) (N j : ℕ) (x y : E) :
    levelBra Z N j x y = levelInner Z N j x y := rfl

@[simp]
theorem levelBra_self (Z : ℕ → (E →L[𝕜] E)) (N : ℕ) (x : E) :
    levelBra Z N N x = InnerProductSpace.toDual 𝕜 E x := by
  ext y
  simp

/-- Recursive relation for `levelBra`: when `j < N`,
`levelBra Z N j x = (levelBra Z N (j + 1) x).comp (Z (j + 1))`. -/
theorem levelBra_succ_right (Z : ℕ → (E →L[𝕜] E)) {N j : ℕ} (h : j < N) (x : E) :
    levelBra Z N j x = (levelBra Z N (j + 1) x).comp (Z (j + 1)) := by
  ext y
  simp [levelInner_succ_right Z h]

/-- When `levelMetric Z N j` is invertible, `levelBra Z N j` coincides pointwise with the
Riesz duality equivalence `metricDualEquiv`. -/
theorem levelBra_eq_metricDualEquiv {Z : ℕ → (E →L[𝕜] E)} {N j : ℕ}
    (hM : IsUnit (levelMetric Z N j)) (x : E) :
    levelBra Z N j x = metricDualEquiv hM x := rfl

/-- Level-`j` metric-twisted adjoint `(levelMetric Z N j).metricAdjoint Λ`. -/
def levelAdjoint (Z : ℕ → (E →L[𝕜] E)) (N j : ℕ) (Λ : E →L[𝕜] E) : E →L[𝕜] E :=
  (levelMetric Z N j).metricAdjoint Λ

/-- Definitional expansion of `levelAdjoint`. -/
theorem levelAdjoint_def (Z : ℕ → (E →L[𝕜] E)) (N j : ℕ) (Λ : E →L[𝕜] E) :
    levelAdjoint Z N j Λ = (levelMetric Z N j).metricAdjoint Λ := rfl

@[simp, grind =]
theorem levelAdjoint_self (Z : ℕ → (E →L[𝕜] E)) (N : ℕ) (Λ : E →L[𝕜] E) :
    levelAdjoint Z N N Λ = Λ.adjoint := by
  rw [levelAdjoint_def, levelMetric_self, metricAdjoint_one]

/-- Closed-form expression for `levelAdjoint`:
`levelAdjoint Z N j Λ = Ring.inverse (levelMetric Z N j) ∘L Λ.adjoint ∘L levelMetric Z N j`. -/
theorem levelAdjoint_eq_closedForm (Z : ℕ → (E →L[𝕜] E)) (N j : ℕ) (Λ : E →L[𝕜] E) :
    levelAdjoint Z N j Λ = Ring.inverse (levelMetric Z N j) ∘L Λ.adjoint ∘L levelMetric Z N j :=
  rfl

/-- One-step conjugation recurrence: when `j < N` and all factors `Z k` (`j < k ≤ N`) are units,
`levelAdjoint Z N j Λ = Ring.inverse (Z (j + 1)) ∘L levelAdjoint Z N (j + 1) Λ ∘L Z (j + 1)`. -/
theorem levelAdjoint_succ_right {Z : ℕ → (E →L[𝕜] E)} {N j : ℕ} (h : j < N)
    (hunits : ∀ k, j < k → k ≤ N → IsUnit (Z k)) (Λ : E →L[𝕜] E) :
    levelAdjoint Z N j Λ =
      Ring.inverse (Z (j + 1)) ∘L levelAdjoint Z N (j + 1) Λ ∘L Z (j + 1) := by
  have hM : IsUnit (levelMetric Z N (j + 1)) :=
    isUnit_descendProd fun k hk1 hk2 ↦ hunits k (by omega) hk2
  have hZ : IsUnit (Z (j + 1)) := hunits (j + 1) (by omega) (by omega)
  rw [levelAdjoint_def, levelMetric_succ_right Z h, metricAdjoint_comp_metric hM hZ,
    ← levelAdjoint_def]

/-- Multi-step conjugation transition: when `j ≤ m ≤ N` and all factors `Z k` (`j < k ≤ N`) are
units, `levelAdjoint Z N j Λ =
Ring.inverse (levelMetric Z m j) ∘L levelAdjoint Z N m Λ ∘L levelMetric Z m j`. -/
theorem levelAdjoint_step {Z : ℕ → (E →L[𝕜] E)} {j m N : ℕ} (hjm : j ≤ m) (hmN : m ≤ N)
    (hunits : ∀ k, j < k → k ≤ N → IsUnit (Z k)) (Λ : E →L[𝕜] E) :
    levelAdjoint Z N j Λ =
      Ring.inverse (levelMetric Z m j) ∘L levelAdjoint Z N m Λ ∘L levelMetric Z m j := by
  have hM1 : IsUnit (levelMetric Z N m) :=
    isUnit_descendProd fun k hk1 hk2 ↦ hunits k (by omega) hk2
  have hM2 : IsUnit (levelMetric Z m j) :=
    isUnit_descendProd fun k hk1 hk2 ↦ hunits k hk1 (hk2.trans hmN)
  rw [levelAdjoint_def, ← levelMetric_comp_levelMetric Z hjm hmN,
    metricAdjoint_comp_metric hM1 hM2, ← levelAdjoint_def]

/-- `Λ` is self-adjoint in level `j` (`levelAdjoint Z N j Λ = Λ`). -/
def IsLevelSelfAdjoint (Z : ℕ → (E →L[𝕜] E)) (N j : ℕ) (Λ : E →L[𝕜] E) : Prop :=
  levelAdjoint Z N j Λ = Λ

/-- Definitional expansion of `IsLevelSelfAdjoint`. -/
theorem isLevelSelfAdjoint_def (Z : ℕ → (E →L[𝕜] E)) (N j : ℕ) (Λ : E →L[𝕜] E) :
    IsLevelSelfAdjoint Z N j Λ = (levelAdjoint Z N j Λ = Λ) := rfl

@[simp, grind =]
theorem isLevelSelfAdjoint_iff (Z : ℕ → (E →L[𝕜] E)) (N j : ℕ) (Λ : E →L[𝕜] E) :
    IsLevelSelfAdjoint Z N j Λ ↔ levelAdjoint Z N j Λ = Λ := Iff.rfl

theorem isLevelSelfAdjoint_self_iff (Z : ℕ → (E →L[𝕜] E)) (N : ℕ) (Λ : E →L[𝕜] E) :
    IsLevelSelfAdjoint Z N N Λ ↔ IsSelfAdjoint Λ := by
  rw [isLevelSelfAdjoint_iff, levelAdjoint_self, isSelfAdjoint_iff']

/-- `Λ` is strictly positive in level `j`: it is level-`j` self-adjoint, invertible, and
`0 ≤ re (levelInner Z N j x (Λ x))` for all `x : E`. -/
def IsLevelStrictlyPositive (Z : ℕ → (E →L[𝕜] E)) (N j : ℕ) (Λ : E →L[𝕜] E) : Prop :=
  IsLevelSelfAdjoint Z N j Λ ∧ IsUnit Λ ∧ ∀ x : E, 0 ≤ RCLike.re (levelInner Z N j x (Λ x))

/-- Definitional expansion of `IsLevelStrictlyPositive`. -/
theorem isLevelStrictlyPositive_def (Z : ℕ → (E →L[𝕜] E)) (N j : ℕ) (Λ : E →L[𝕜] E) :
    IsLevelStrictlyPositive Z N j Λ =
      (IsLevelSelfAdjoint Z N j Λ ∧ IsUnit Λ ∧
        ∀ x : E, 0 ≤ RCLike.re (levelInner Z N j x (Λ x))) := rfl

@[simp, grind =]
theorem isLevelStrictlyPositive_iff (Z : ℕ → (E →L[𝕜] E)) (N j : ℕ) (Λ : E →L[𝕜] E) :
    IsLevelStrictlyPositive Z N j Λ ↔
      IsLevelSelfAdjoint Z N j Λ ∧ IsUnit Λ ∧
        ∀ x : E, 0 ≤ RCLike.re (levelInner Z N j x (Λ x)) := Iff.rfl

section ExplicitCFC

variable [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

private lemma isLevelStrictlyPositive_self_iff_aux (Z : ℕ → (E →L[𝕜] E)) (N : ℕ)
    (Λ : E →L[𝕜] E) : IsLevelStrictlyPositive Z N N Λ ↔ IsStrictlyPositive Λ := by
  rw [isLevelStrictlyPositive_iff, isLevelSelfAdjoint_self_iff]
  refine ⟨fun ⟨hsa, hunit, hpos⟩ ↦ ?_, fun hsp ↦ ?_⟩
  · have hnn : 0 ≤ Λ := by
      rw [nonneg_iff_isPositive, isPositive_def']
      refine ⟨hsa, fun x ↦ ?_⟩
      rw [reApplyInnerSelf_apply, inner_re_symm]
      simpa [levelInner_self] using hpos x
    exact IsStrictlyPositive.iff_of_unital.mpr ⟨hnn, hunit⟩
  · refine ⟨hsp.nonneg.isSelfAdjoint, hsp.isUnit, fun x ↦ ?_⟩
    simpa [levelInner_self] using (nonneg_iff_isPositive.mp hsp.nonneg).re_inner_nonneg_right x

private lemma isStrictlyPositive_levelMetric_aux {Z : ℕ → (E →L[𝕜] E)} {N : ℕ}
    (hZ : ∀ j ∈ Set.Icc 1 N, IsLevelStrictlyPositive Z N j (Z j)) :
    ∀ j ≤ N, IsStrictlyPositive (levelMetric Z N j) := by
  intro j hj
  obtain ⟨d, hd⟩ : ∃ d : ℕ, N = j + d := ⟨N - j, by omega⟩
  subst hd
  induction d generalizing j with
  | zero =>
      rw [add_zero, levelMetric_self]
      exact isStrictlyPositive_one
  | succ d ih =>
      have hj1 : j + 1 ≤ j + (d + 1) := by omega
      have hZ1 : ∀ k ∈ Set.Icc 1 (j + 1 + d), IsLevelStrictlyPositive Z (j + 1 + d) k (Z k) := by
        intro k hk
        have heq : j + 1 + d = j + (d + 1) := by omega
        simpa only [heq] using hZ k ⟨hk.1, hk.2.trans_eq heq⟩
      have hM : IsStrictlyPositive (levelMetric Z (j + (d + 1)) (j + 1)) := by
        rw [show j + (d + 1) = j + 1 + d by omega]
        exact ih (j + 1) hZ1 (by omega)
      have hZj1 := hZ (j + 1) ⟨by omega, hj1⟩
      rw [levelMetric_succ_right Z (by omega)]
      exact isStrictlyPositive_comp_of_metricAdjoint hM hZj1.1 hZj1.2.1 hZj1.2.2

end ExplicitCFC

/-- At the top level `j = N`, `IsLevelStrictlyPositive Z N N Λ` coincides with
`IsStrictlyPositive Λ`. -/
theorem isLevelStrictlyPositive_self_iff (Z : ℕ → (E →L[𝕜] E)) (N : ℕ) (Λ : E →L[𝕜] E) :
    IsLevelStrictlyPositive Z N N Λ ↔ IsStrictlyPositive Λ :=
  @isLevelStrictlyPositive_self_iff_aux 𝕜 E _ _ _ _
    ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower Z N Λ

/-- Inductive strict positivity of the chained metric hierarchy: if `Z j` is level-`j` strictly
positive for every `1 ≤ j ≤ N`, then `levelMetric Z N j` is strictly positive on `E` for every
`j ≤ N` (in particular, `levelMetric Z N 0` is strictly positive). -/
theorem isStrictlyPositive_levelMetric {Z : ℕ → (E →L[𝕜] E)} {N : ℕ}
    (hZ : ∀ j ∈ Set.Icc 1 N, IsLevelStrictlyPositive Z N j (Z j)) :
    ∀ j ≤ N, IsStrictlyPositive (levelMetric Z N j) :=
  @isStrictlyPositive_levelMetric_aux 𝕜 E _ _ _ _
    ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower Z N hZ

/-- Relegation equivalence: when all factors `Z k` (`j < k ≤ N`) are units and `j ≤ m ≤ N`,
`IsLevelSelfAdjoint Z N j Λ` holds iff
`levelAdjoint Z N m Λ ∘L levelMetric Z m j = levelMetric Z m j ∘L Λ`. -/
theorem isLevelSelfAdjoint_iff_quasiHermitian {Z : ℕ → (E →L[𝕜] E)} {j m N : ℕ}
    (hjm : j ≤ m) (hmN : m ≤ N) (hunits : ∀ k, j < k → k ≤ N → IsUnit (Z k))
    (Λ : E →L[𝕜] E) :
    IsLevelSelfAdjoint Z N j Λ ↔
      levelAdjoint Z N m Λ ∘L levelMetric Z m j = levelMetric Z m j ∘L Λ := by
  have hM : IsUnit (levelMetric Z m j) :=
    isUnit_descendProd fun k hk1 hk2 ↦ hunits k hk1 (hk2.trans hmN)
  rw [isLevelSelfAdjoint_iff, levelAdjoint_step hjm hmN hunits Λ]
  conv_lhs => rw [← adjoint_adjoint (levelAdjoint Z N m Λ), ← metricAdjoint_def]
  exact metricAdjoint_adjoint_eq_iff hM

/-- Prefix-product self-adjointness: if `Z k` is a unit for `1 ≤ k ≤ N` and
`IsLevelSelfAdjoint Z N k (Z k)` for all `k ≤ b` (`b ≤ N`), then `prefixProd Z b a` is level-`b`
self-adjoint for all `a ≤ b`. -/
theorem isLevelSelfAdjoint_prefixProd {Z : ℕ → (E →L[𝕜] E)} {N a b : ℕ} (hab : a ≤ b)
    (hbN : b ≤ N) (hunits : ∀ k ∈ Set.Icc 1 N, IsUnit (Z k))
    (hsa : ∀ k ≤ b, IsLevelSelfAdjoint Z N k (Z k)) :
    IsLevelSelfAdjoint Z N b (prefixProd Z b a) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, b = a + d := ⟨b - a, by omega⟩
  induction d with
  | zero =>
      rw [add_zero, prefixProd_self]
      exact hsa a le_rfl
  | succ d ih =>
      have hba : a ≤ a + d := by omega
      have ih' := ih hba (by omega) fun k hk ↦ hsa k (by omega)
      have hunits' : ∀ k, a + d < k → k ≤ N → IsUnit (Z k) :=
        fun k hk1 hk2 ↦ hunits k ⟨by omega, hk2⟩
      have hqh : levelAdjoint Z N (a + d + 1) (prefixProd Z (a + d) a) ∘L Z (a + d + 1) =
          Z (a + d + 1) ∘L prefixProd Z (a + d) a := by
        have h := (isLevelSelfAdjoint_iff_quasiHermitian (N := N) (j := a + d)
          (m := a + d + 1) (Nat.le_succ _) hbN hunits' (prefixProd Z (a + d) a)).mp ih'
        simpa [levelMetric] using h
      have hMb : IsUnit (levelMetric Z N (a + d + 1)) :=
        isUnit_descendProd fun k hk1 hk2 ↦ hunits k ⟨by omega, hk2⟩
      rw [← add_assoc, prefixProd_succ_left Z hba, isLevelSelfAdjoint_iff, levelAdjoint_def,
        mul_def, metricAdjoint_comp hMb, ← levelAdjoint_def, ← levelAdjoint_def,
        (isLevelSelfAdjoint_iff _ _ _ _).mp (hsa (a + d + 1) le_rfl), hqh]

/-- Auxiliary quasi-Hermiticity of `Z k` in level `j` for all `k < j ≤ N`. -/
theorem levelAdjoint_quasiHermitian_of_lt {Z : ℕ → (E →L[𝕜] E)} {N k j : ℕ} (hkj : k < j)
    (hjN : j ≤ N) (hunits : ∀ m ∈ Set.Icc 1 N, IsUnit (Z m))
    (hsa : ∀ m ≤ j, IsLevelSelfAdjoint Z N m (Z m)) :
    levelAdjoint Z N j (Z k) ∘L levelMetric Z j k = levelMetric Z j k ∘L Z k := by
  have hMj : IsUnit (levelMetric Z N j) :=
    isUnit_descendProd fun m hm1 hm2 ↦ hunits m ⟨by omega, hm2⟩
  have h1 : IsLevelSelfAdjoint Z N j (levelMetric Z j k) := by
    rw [levelMetric_def, descendProd_eq_prefixProd_succ Z hkj]
    exact isLevelSelfAdjoint_prefixProd hkj hjN hunits hsa
  have h2 : IsLevelSelfAdjoint Z N j (levelMetric Z j k ∘L Z k) := by
    rw [levelMetric_def, ← mul_def, ← prefixProd_def]
    exact isLevelSelfAdjoint_prefixProd hkj.le hjN hunits hsa
  have h1' : levelAdjoint Z N j (levelMetric Z j k) = levelMetric Z j k := h1
  have h2' : levelAdjoint Z N j (levelMetric Z j k ∘L Z k) = levelMetric Z j k ∘L Z k := h2
  rw [levelAdjoint_def, metricAdjoint_comp hMj, ← levelAdjoint_def, ← levelAdjoint_def, h1'] at h2'
  exact h2'

/-- Every intermediate prefix metric `levelMetric Z m 0 = Z m ∘L ... ∘L Z 1` (`1 ≤ m ≤ N`) is
self-adjoint in level `0` (`levelAdjoint Z N 0 (levelMetric Z m 0) = levelMetric Z m 0`). -/
theorem isLevelSelfAdjoint_zero_levelMetric {Z : ℕ → (E →L[𝕜] E)} {N m : ℕ} (hm1 : 1 ≤ m)
    (hmN : m ≤ N) (hunits : ∀ k ∈ Set.Icc 1 N, IsUnit (Z k))
    (hsa : ∀ k ∈ Set.Icc 1 N, IsLevelSelfAdjoint Z N k (Z k)) :
    IsLevelSelfAdjoint Z N 0 (levelMetric Z m 0) := by
  have hMm0 : IsUnit (levelMetric Z m 0) :=
    isUnit_descendProd fun k hk1 hk2 ↦ hunits k ⟨hk1, hk2.trans hmN⟩
  have hm_sa : IsLevelSelfAdjoint Z N m (levelMetric Z m 0) := by
    rw [levelMetric_def, descendProd_eq_prefixProd_succ Z hm1]
    obtain ⟨d, hd⟩ : ∃ d : ℕ, m = 1 + d := ⟨m - 1, by omega⟩
    subst hd
    induction d with
    | zero =>
        rw [add_zero, prefixProd_self]
        exact hsa 1 ⟨le_rfl, hmN⟩
    | succ d ih =>
        have h1d : 1 ≤ 1 + d := by omega
        have ih' := ih h1d (by omega) (isUnit_descendProd fun k hk1 hk2 ↦
          hunits k ⟨by omega, hk2.trans (by omega)⟩)
        have hunits' : ∀ k, 1 + d < k → k ≤ N → IsUnit (Z k) :=
          fun k hk1 hk2 ↦ hunits k ⟨by omega, hk2⟩
        have hqh : levelAdjoint Z N (1 + d + 1) (prefixProd Z (1 + d) 1) ∘L Z (1 + d + 1) =
            Z (1 + d + 1) ∘L prefixProd Z (1 + d) 1 := by
          have h := (isLevelSelfAdjoint_iff_quasiHermitian (N := N) (j := 1 + d)
            (m := 1 + d + 1) (Nat.le_succ _) hmN hunits' (prefixProd Z (1 + d) 1)).mp ih'
          simpa [levelMetric] using h
        have hMb' : IsUnit (levelMetric Z N (1 + d + 1)) :=
          isUnit_descendProd fun k hk1 hk2 ↦ hunits k ⟨by omega, hk2⟩
        rw [← add_assoc, prefixProd_succ_left Z h1d, isLevelSelfAdjoint_iff, levelAdjoint_def,
          mul_def, metricAdjoint_comp hMb', ← levelAdjoint_def, ← levelAdjoint_def,
          (isLevelSelfAdjoint_iff _ _ _ _).mp (hsa (1 + d + 1) ⟨by omega, hmN⟩), hqh]
  rw [isLevelSelfAdjoint_iff, levelAdjoint_step (Nat.zero_le m) hmN (fun k hk1 hk2 ↦
    hunits k ⟨hk1, hk2⟩) (levelMetric Z m 0), (isLevelSelfAdjoint_iff _ _ _ _).mp hm_sa,
    ← comp_assoc, ← mul_def (Ring.inverse (levelMetric Z m 0)) (levelMetric Z m 0),
    Ring.inverse_mul_cancel (levelMetric Z m 0) hMm0, one_def, id_comp]

/-- Intermediate-operator observability criterion: for `1 ≤ j ≤ N`, `Z j` is level-`0`
self-adjoint if and only if `Z j` commutes with `levelMetric Z (j - 1) 0`. -/
theorem isLevelSelfAdjoint_zero_iff_commute {Z : ℕ → (E →L[𝕜] E)} {N j : ℕ} (hj1 : 1 ≤ j)
    (hjN : j ≤ N) (hunits : ∀ k ∈ Set.Icc 1 N, IsUnit (Z k))
    (hsa : ∀ k ∈ Set.Icc 1 N, IsLevelSelfAdjoint Z N k (Z k)) :
    IsLevelSelfAdjoint Z N 0 (Z j) ↔ Commute (Z j) (levelMetric Z (j - 1) 0) := by
  have hunits0 : ∀ k, 0 < k → k ≤ N → IsUnit (Z k) := fun k hk1 hk2 ↦ hunits k ⟨hk1, hk2⟩
  rw [isLevelSelfAdjoint_iff_quasiHermitian (Nat.zero_le N) le_rfl hunits0 (Z j),
    levelAdjoint_self]
  have hMjN : IsUnit (levelMetric Z N j) :=
    isUnit_descendProd fun k hk1 hk2 ↦ hunits k ⟨by omega, hk2⟩
  have hZj : IsUnit (Z j) := hunits j ⟨hj1, hjN⟩
  have hsplit : levelMetric Z N 0 = levelMetric Z N j ∘L Z j ∘L levelMetric Z (j - 1) 0 := by
    calc
      levelMetric Z N 0
          = levelMetric Z N (j - 1) ∘L levelMetric Z (j - 1) 0 :=
            (levelMetric_comp_levelMetric Z (Nat.zero_le (j - 1)) (by omega)).symm
      _ = (levelMetric Z N j ∘L Z j) ∘L levelMetric Z (j - 1) 0 := by
            have hj_eq : j - 1 + 1 = j := Nat.sub_add_cancel hj1
            have h := levelMetric_succ_right Z (N := N) (j := j - 1) (by omega)
            rw [hj_eq] at h
            rw [h]
      _ = levelMetric Z N j ∘L Z j ∘L levelMetric Z (j - 1) 0 := by simp only [comp_assoc]
  have hZadj_MjN : (Z j).adjoint ∘L levelMetric Z N j = levelMetric Z N j ∘L Z j := by
    have h := (isLevelSelfAdjoint_iff_quasiHermitian (N := N) (j := j) (m := N) hjN le_rfl
      (fun k hk1 hk2 ↦ hunits k ⟨by omega, hk2⟩) (Z j)).mp (hsa j ⟨hj1, hjN⟩)
    rwa [levelAdjoint_self] at h
  rw [hsplit]
  have hL : (Z j).adjoint ∘L (levelMetric Z N j ∘L Z j ∘L levelMetric Z (j - 1) 0) =
      levelMetric Z N j ∘L Z j ∘L (Z j ∘L levelMetric Z (j - 1) 0) := by
    calc
      (Z j).adjoint ∘L (levelMetric Z N j ∘L Z j ∘L levelMetric Z (j - 1) 0)
          = ((Z j).adjoint ∘L levelMetric Z N j) ∘L Z j ∘L levelMetric Z (j - 1) 0 := by
            simp only [comp_assoc]
      _ = (levelMetric Z N j ∘L Z j) ∘L Z j ∘L levelMetric Z (j - 1) 0 := by rw [hZadj_MjN]
      _ = levelMetric Z N j ∘L Z j ∘L (Z j ∘L levelMetric Z (j - 1) 0) := by
            simp only [comp_assoc]
  have hR : (levelMetric Z N j ∘L Z j ∘L levelMetric Z (j - 1) 0) ∘L Z j =
      levelMetric Z N j ∘L Z j ∘L (levelMetric Z (j - 1) 0 ∘L Z j) := by
    simp only [comp_assoc]
  rw [hL, hR]
  have hMZ : IsUnit (levelMetric Z N j ∘L Z j) := hMjN.mul hZj
  constructor
  · intro heq
    change Z j ∘L levelMetric Z (j - 1) 0 = levelMetric Z (j - 1) 0 ∘L Z j
    calc
      Z j ∘L levelMetric Z (j - 1) 0
          = (Ring.inverse (levelMetric Z N j ∘L Z j) ∘L (levelMetric Z N j ∘L Z j)) ∘L
              (Z j ∘L levelMetric Z (j - 1) 0) := by
            rw [← mul_def (Ring.inverse _),
              Ring.inverse_mul_cancel (levelMetric Z N j ∘L Z j) hMZ, one_def, id_comp]
      _ = Ring.inverse (levelMetric Z N j ∘L Z j) ∘L
            (levelMetric Z N j ∘L Z j ∘L (Z j ∘L levelMetric Z (j - 1) 0)) := by
            simp only [comp_assoc]
      _ = Ring.inverse (levelMetric Z N j ∘L Z j) ∘L
            (levelMetric Z N j ∘L Z j ∘L (levelMetric Z (j - 1) 0 ∘L Z j)) := by rw [heq]
      _ = (Ring.inverse (levelMetric Z N j ∘L Z j) ∘L (levelMetric Z N j ∘L Z j)) ∘L
            (levelMetric Z (j - 1) 0 ∘L Z j) := by simp only [comp_assoc]
      _ = levelMetric Z (j - 1) 0 ∘L Z j := by
            rw [← mul_def (Ring.inverse _),
              Ring.inverse_mul_cancel (levelMetric Z N j ∘L Z j) hMZ, one_def, id_comp]
  · intro hcomm
    have hc : Z j ∘L levelMetric Z (j - 1) 0 = levelMetric Z (j - 1) 0 ∘L Z j := hcomm
    rw [hc]

end ChainedHierarchy

end Papers.arxiv_2203_02674
