module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandru Doicu, Lei Zhao, Adrian Doicu, "A
   numerical analysis of planar central and balanced configurations in the (n+1)-body problem
   with a small mass", arXiv:2207.04413 (v1), https://arxiv.org/abs/2207.04413. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Papers.arxiv_2207_04413.Basic

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Variational Theory, Hessian Operators, Non-Degeneracy, and Slice Reduction

Formalization of the variational characterization of normalized $S$-balanced configurations,
Hessian operators on $\mathcal{N}(m, S)$, quotient descent for central configurations,
non-degeneracy and rank criteria, rotational slice invertibility, and restricted $(n+1)$-body
non-degeneracy for `arXiv:2207.04413v1`.

## Main declarations

- **Tangent/normal & variational equivalence**: `constConfig`, `tangentNormalized`,
  `constraintSpanMap`, `normalConstraintSubmodule`, `two_le_of_mem_normalizedConfigSet`,
  `finrank_planarConfig`, `finrank_normalConstraintSubmodule`,
  `isCompl_tangentNormalized_normalConstraintSubmodule`, `finrank_tangentNormalized`,
  `IsNormalizedCriticalPoint`, `mem_tangentNormalized_of_curve`,
  `exists_curve_in_normalizedConfigSet`, `isNormalizedCriticalPoint_iff_curve`,
  `isNormalizedBalancedConfig_iff_isNormalizedCriticalPoint`,
  `isBalancedConfig_iff_normalizeConfig_isNormalizedCriticalPoint`.
- **Hessian, Jacobian, & rank reduction**: `massMulConfig`, `bcHessianLin`, `bcHessianEuclidLin`,
  `bcHessianBilin`, `bcHessianBilin_symm`, `bcHessianBilin_eq_second_fderiv`,
  `second_deriv_newtonianPotential_along_curve`, `bcHessianBilin_tangent_constraint_eq_zero`,
  `bcHessianBilin_constraint_pos`, `tangentHessianBilin`, `ker_bcHessianLin_le_tangentNormalized`,
  `ker_tangentHessianBilin_eq`, `finrank_ker_bcHessianLin_eq_finrank_ker_tangentHessianBilin`,
  `finrank_range_bcHessianEuclidLin_eq_bcHessianLin`, `relEqMapFDeriv`, `analyticAt_relEqMap`,
  `hasFDerivAt_relEqMap`, `relEqMapFDeriv_isInvertible_iff_bcHessianLin`.
- **Quotient, non-degeneracy, slice, & restricted problem**: `rotConfig_mem_tangentNormalized`,
  `rotConfig_mem_ker_bcHessianLin`, `rotOrbitSubmodule`, `ccQuotHessianBilin`,
  `ker_ccQuotHessianBilin_eq_bot_iff`, `IsNondegenerateNormalizedBC`, `IsNondegenerateBC`,
  `rem_moczurad_cc`, `rem_moczurad_bc`, `rotSliceSubmodule`, `rotSliceProj`,
  `rotSliceProj_bcHessianLin_isInvertible_of_nondegenerate`,
  `rotSliceProj_relEqMapFDeriv_isInvertible_of_nondegenerate`, `IsRestrictedBC`,
  `IsNondegenerateRestrictedBC`, `isNondegenerateRestrictedBC_iff_isInvertible`.

## Source correspondence

From `AlgorithmNmasZeroFinal.tex`: Section 2 — variational equivalence, Hessian,
rank reduction, quotient Hessian, non-degeneracy; Section 3 — slice reduction
and restricted $(n+1)$-body non-degeneracy.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_04413

open scoped InnerProductSpace RealInnerProductSpace Matrix

private lemma posDef_isSymm {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) : S.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hS.isHermitian

private lemma isInvertible_iff_ker_eq_bot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (T : E →L[ℝ] E) :
    T.IsInvertible ↔ LinearMap.ker (T : E →ₗ[ℝ] E) = ⊥ := by
  refine ⟨fun ⟨A, hA⟩ ↦ LinearMap.ker_eq_bot.mpr fun x y hxy ↦ A.injective
    (by change (A : E →L[ℝ] E) x = (A : E →L[ℝ] E) y; rw [hA]; exact hxy), fun hker ↦ ?_⟩
  have hinj : Function.Injective (T : E →ₗ[ℝ] E) := LinearMap.ker_eq_bot.mp hker
  have hsurj : Function.Surjective (T : E →ₗ[ℝ] E) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective (T : E →ₗ[ℝ] E) ⟨hinj, hsurj⟩
  exact ⟨{ e with continuous_toFun := T.continuous
                  continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional },
    by ext x; rfl⟩

private lemma isInvertible_iff_finrank_range_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (T : E →L[ℝ] E) :
    T.IsInvertible ↔ Module.finrank ℝ (LinearMap.range (T : E →ₗ[ℝ] E)) = Module.finrank ℝ E := by
  rw [isInvertible_iff_ker_eq_bot]
  have hrank := LinearMap.finrank_range_add_finrank_ker (T : E →ₗ[ℝ] E)
  rw [← Submodule.finrank_eq_zero (R := ℝ) (M := E)]; omega

/-! ### Tangent space, constraint complement, and direct-sum decomposition -/

section TangentAndNormal

/-- Constant configuration placing every body at `c : PlanarVec`. -/
def constConfig {n : ℕ} (c : PlanarVec) : PlanarConfig n := fun _ ↦ c

lemma constConfig_def {n : ℕ} (c : PlanarVec) : constConfig (n := n) c = fun _ ↦ c := by rfl
@[simp, grind =] lemma constConfig_apply {n : ℕ} (c : PlanarVec) (i : Fin n) :
    constConfig (n := n) c i = c := by rfl
@[simp] lemma constConfig_zero {n : ℕ} : constConfig (n := n) 0 = 0 := by rfl
@[simp] lemma constConfig_add {n : ℕ} (c₁ c₂ : PlanarVec) :
    constConfig (n := n) (c₁ + c₂) = constConfig c₁ + constConfig c₂ := by rfl
@[simp] lemma constConfig_smul {n : ℕ} (r : ℝ) (c : PlanarVec) :
    constConfig (n := n) (r • c) = r • constConfig c := by rfl
lemma constConfig_inj {n : ℕ} (hn : 0 < n) : Function.Injective (constConfig (n := n)) :=
  fun _ _ h ↦ congr_fun h ⟨0, hn⟩

/-- Tangent space $T_q \mathcal{N}(m, S)$ to the $S$-normalized configuration manifold
$\mathcal{N}(m, S)$ at $q$: displacements preserving zero center of mass and unit $S$-inertia. -/
noncomputable def tangentNormalized {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : Submodule ℝ (PlanarConfig n) where
  carrier := {v | (∑ i, m i • v i = 0) ∧ Dynamics.massInner m (matMulConfig S q) v = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv :=
    ⟨by simp only [Set.mem_ofPred_eq, Pi.add_apply, smul_add, Finset.sum_add_distrib] at hu hv ⊢
        rw [hu.1, hv.1, add_zero],
     by simp only [Set.mem_ofPred_eq, Dynamics.massInner_add_right] at hu hv ⊢
        rw [hu.2, hv.2, add_zero]⟩
  smul_mem' c {u} hu :=
    ⟨by simp only [Set.mem_ofPred_eq, Pi.smul_apply] at hu ⊢
        calc ∑ i, m i • c • u i = c • ∑ i, m i • u i := by
              rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_comm (m i) c (u i)
          _ = 0 := by rw [hu.1, smul_zero],
     by simp only [Set.mem_ofPred_eq, Dynamics.massInner_smul_right] at hu ⊢; rw [hu.2, mul_zero]⟩

lemma tangentNormalized_def {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : (tangentNormalized S m q : Set (PlanarConfig n)) =
      {v | (∑ i, m i • v i = 0) ∧ Dynamics.massInner m (matMulConfig S q) v = 0} := by rfl
lemma mem_tangentNormalized_iff {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} {m : Fin n → ℝ}
    {q v : PlanarConfig n} : v ∈ tangentNormalized S m q ↔
      (∑ i, m i • v i = 0) ∧ Dynamics.massInner m (matMulConfig S q) v = 0 := Iff.rfl
lemma mem_tangentNormalized_iff_barycenter {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    {m : Fin n → ℝ} (hm : Dynamics.totalMass m ≠ 0) {q v : PlanarConfig n} :
    v ∈ tangentNormalized S m q ↔
      Dynamics.barycenter m v = 0 ∧ Dynamics.massInner m (matMulConfig S q) v = 0 := by
  rw [mem_tangentNormalized_iff, Dynamics.barycenter_eq_zero_iff hm]

/-- Linear parametrization `(w, t) ↦ constConfig w + t • q` of the $3$-dimensional normal
constraint complement at `q`. -/
def constraintSpanMap {n : ℕ} (q : PlanarConfig n) :
    PlanarVec × ℝ →ₗ[ℝ] PlanarConfig n where
  toFun p := constConfig p.1 + p.2 • q
  map_add' p₁ p₂ := by ext i k; simp [add_smul]; ring
  map_smul' c p := by ext i k; simp [smul_smul]

lemma constraintSpanMap_def {n : ℕ} (q : PlanarConfig n) : constraintSpanMap q =
    { toFun := fun p : PlanarVec × ℝ ↦ constConfig p.1 + p.2 • q
      map_add' := fun p₁ p₂ ↦ by ext i k; simp [add_smul]; ring
      map_smul' := fun c p ↦ by ext i k; simp [smul_smul] } := by rfl
@[simp, grind =] lemma constraintSpanMap_apply {n : ℕ} (q : PlanarConfig n) (p : PlanarVec × ℝ) :
    constraintSpanMap q p = constConfig p.1 + p.2 • q := by rfl

/-- Three-dimensional constraint complement $W_q = \{ \mathrm{const}(w) + t q \}$ complementary to
$T_q \mathcal{N}(m, S)$. -/
def normalConstraintSubmodule {n : ℕ} (q : PlanarConfig n) : Submodule ℝ (PlanarConfig n) :=
  LinearMap.range (constraintSpanMap q)

lemma normalConstraintSubmodule_def {n : ℕ} (q : PlanarConfig n) :
    normalConstraintSubmodule q = LinearMap.range (constraintSpanMap q) := by rfl
lemma mem_normalConstraintSubmodule_iff {n : ℕ} {q w : PlanarConfig n} :
    w ∈ normalConstraintSubmodule q ↔ ∃ (c : PlanarVec) (t : ℝ), constConfig c + t • q = w := by
  simp only [normalConstraintSubmodule, LinearMap.mem_range, constraintSpanMap_apply, Prod.exists]
lemma constConfig_mem_normalConstraintSubmodule {n : ℕ} (q : PlanarConfig n) (c : PlanarVec) :
    constConfig c ∈ normalConstraintSubmodule q :=
  mem_normalConstraintSubmodule_iff.mpr ⟨c, 0, by simp⟩
lemma self_mem_normalConstraintSubmodule {n : ℕ} (q : PlanarConfig n) :
    q ∈ normalConstraintSubmodule q := mem_normalConstraintSubmodule_iff.mpr ⟨0, 1, by simp⟩

/-- Any $S$-normalized configuration with strictly positive masses requires at least two bodies. -/
theorem two_le_of_mem_normalizedConfigSet {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q : PlanarConfig n} (hq : q ∈ normalizedConfigSet m S) :
    2 ≤ n := by
  rw [mem_normalizedConfigSet_iff] at hq; by_contra hlt
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : n ≤ 1) with rfl | rfl
  · have hI := hq.2.2; simp [matInertiaOrigin_def] at hI
  · have hsum : ∑ i : Fin 1, m i • q i = 0 :=
      (Dynamics.barycenter_eq_zero_iff (Dynamics.totalMass_ne_zero zero_lt_one hm)).mp hq.2.1
    rw [Fin.sum_univ_one, smul_eq_zero] at hsum
    have hq_zero : q = 0 := funext fun i ↦ by fin_cases i; exact hsum.resolve_left (hm 0).ne'
    have hI := hq.2.2
    rw [hq_zero, matInertiaOrigin_eq_dynamics, Dynamics.matInertiaOrigin_zero] at hI
    exact zero_ne_one hI

/-- Real dimension of the planar $n$-body configuration space `PlanarConfig n` equals $2n$. -/
theorem finrank_planarConfig {n : ℕ} : Module.finrank ℝ (PlanarConfig n) = 2 * n := by
  rw [Module.finrank_pi_fintype, finrank_euclideanSpace_fin, Finset.sum_const, Finset.card_fin,
    smul_eq_mul, mul_comm]

private lemma massInner_constConfig_left {n : ℕ} (m : Fin n → ℝ) (w : PlanarVec)
    (v : PlanarConfig n) : Dynamics.massInner m (constConfig w) v = ⟪w, ∑ i, m i • v i⟫_ℝ := by
  rw [Dynamics.massInner_def]; simp only [constConfig_apply, inner_sum, real_inner_smul_right]

private lemma massInner_matMulConfig_constConfig {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ)
    {m : Fin n → ℝ} (hm : Dynamics.totalMass m ≠ 0) {q : PlanarConfig n}
    (hb : Dynamics.barycenter m q = 0) (c : PlanarVec) :
    Dynamics.massInner m (matMulConfig S q) (constConfig c) = 0 := by
  rw [Dynamics.massInner_comm, massInner_constConfig_left, real_inner_comm]
  simp only [matMulConfig_apply, ← map_smul, ← map_sum, (Dynamics.barycenter_eq_zero_iff hm).mp hb,
    map_zero, inner_zero_left]

private lemma massInner_matMulConfig_self {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ)
    (m : Fin n → ℝ) (q : PlanarConfig n) :
    Dynamics.massInner m (matMulConfig S q) q = matInertiaOrigin S m q := by
  rw [Dynamics.massInner_def, matInertiaOrigin_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [matMulConfig_apply, real_inner_comm]

private lemma massInner_newtonianGrad_constConfig {n : ℕ} (m : Fin n → ℝ) (q : PlanarConfig n)
    (c : PlanarVec) : Dynamics.massInner m (Dynamics.newtonianGrad m q) (constConfig c) = 0 := by
  rw [Dynamics.massInner_comm, massInner_constConfig_left, Dynamics.sum_smul_newtonianGrad,
    inner_zero_right]

private lemma sum_smul_smul_eq_zero {n : ℕ} {m : Fin n → ℝ} {q : PlanarConfig n}
    (hsum_q : ∑ i, m i • q i = 0) (t : ℝ) : ∑ i, m i • t • q i = 0 := by
  rw [Finset.sum_congr rfl fun i _ ↦ smul_comm (m i) t (q i), ← Finset.smul_sum, hsum_q, smul_zero]

private lemma sum_smul_constraint {n : ℕ} {m : Fin n → ℝ} {q : PlanarConfig n}
    (hsum_q : ∑ i, m i • q i = 0) (c : PlanarVec) (t : ℝ) :
    ∑ i, m i • (constConfig c i + t • q i) = Dynamics.totalMass m • c := by
  simp only [constConfig_apply, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
    ← Dynamics.totalMass_def]
  rw [sum_smul_smul_eq_zero hsum_q, add_zero]

theorem constraintSpanMap_injective {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} {m : Fin n → ℝ}
    (hm : ∀ i, 0 < m i) {q : PlanarConfig n} (hq : q ∈ normalizedConfigSet m S) :
    Function.Injective (constraintSpanMap q) := by
  have hn := two_le_of_mem_normalizedConfigSet hm hq; rw [mem_normalizedConfigSet_iff] at hq
  have hM := Dynamics.totalMass_ne_zero (by omega) hm
  have hsum_q := (Dynamics.barycenter_eq_zero_iff hM).mp hq.2.1
  rw [injective_iff_map_eq_zero]; intro p hp
  have hpi : ∀ i, constConfig p.1 i + p.2 • q i = 0 := fun i ↦ congr_fun hp i
  have hsum : ∑ i, m i • (constConfig p.1 i + p.2 • q i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hpi i, smul_zero]
  rw [sum_smul_constraint hsum_q, smul_eq_zero] at hsum
  have hp1 : p.1 = 0 := hsum.resolve_left hM
  have hp2_inner : Dynamics.massInner m (matMulConfig S q) (p.2 • q) = 0 := by
    rw [show p.2 • q = 0 by simpa [hp1] using hp, Dynamics.massInner_zero_right]
  rw [Dynamics.massInner_smul_right, massInner_matMulConfig_self, hq.2.2, mul_one] at hp2_inner
  exact Prod.ext hp1 hp2_inner

/-- Dimension of `normalConstraintSubmodule q` is $3$ at any normalized configuration. -/
theorem finrank_normalConstraintSubmodule {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} {m : Fin n → ℝ}
    (hm : ∀ i, 0 < m i) {q : PlanarConfig n} (hq : q ∈ normalizedConfigSet m S) :
    Module.finrank ℝ (normalConstraintSubmodule q) = 3 := by
  let e := LinearEquiv.ofInjective (constraintSpanMap q) (constraintSpanMap_injective hm hq)
  rw [normalConstraintSubmodule_def, ← e.finrank_eq, Module.finrank_prod,
    finrank_euclideanSpace_fin, Module.finrank_self]

lemma eq_tangent_add_constraint {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} {m : Fin n → ℝ}
    (hm : ∀ i, 0 < m i) {q : PlanarConfig n} (hq : q ∈ normalizedConfigSet m S)
    (u : PlanarConfig n) : ∃ uT ∈ tangentNormalized S m q,
      u = uT + (constConfig (Dynamics.barycenter m u) +
        Dynamics.massInner m (matMulConfig S q) u • q) := by
  have hn := two_le_of_mem_normalizedConfigSet hm hq; have hq' := hq
  rw [mem_normalizedConfigSet_iff] at hq; have hM := Dynamics.totalMass_ne_zero (by omega) hm
  have hsum_q := (Dynamics.barycenter_eq_zero_iff hM).mp hq.2.1
  let w := Dynamics.barycenter m u; let t := Dynamics.massInner m (matMulConfig S q) u
  refine ⟨u - (constConfig w + t • q), ⟨?_, ?_⟩, (sub_add_cancel u _).symm⟩
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_sub, Finset.sum_sub_distrib]
    rw [sum_smul_constraint hsum_q, show Dynamics.totalMass m • w = ∑ i, m i • u i by
      dsimp only [w]; rw [Dynamics.barycenter_def, smul_inv_smul₀ hM], sub_self]
  · simp only [Dynamics.massInner_sub_right, Dynamics.massInner_add_right,
      massInner_matMulConfig_constConfig S hM hq.2.1 w, zero_add, Dynamics.massInner_smul_right,
      massInner_matMulConfig_self, hq.2.2, mul_one]; exact sub_self _

/-- Direct-sum decomposition $\mathbb{R}^{2n} = T_q \mathcal{N}(m, S) \oplus W_q$. -/
theorem isCompl_tangentNormalized_normalConstraintSubmodule {n : ℕ}
    {S : Matrix (Fin 2) (Fin 2) ℝ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q : PlanarConfig n} (hq : q ∈ normalizedConfigSet m S) :
    IsCompl (tangentNormalized S m q) (normalConstraintSubmodule q) := by
  have hn := two_le_of_mem_normalizedConfigSet hm hq; have hq' := hq
  rw [mem_normalizedConfigSet_iff] at hq; have hM := Dynamics.totalMass_ne_zero (by omega) hm
  have hsum_q := (Dynamics.barycenter_eq_zero_iff hM).mp hq.2.1
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨eq_bot_iff.mpr fun v ⟨hvT, hvW⟩ ↦ ?_, eq_top_iff.mpr fun u _ ↦ ?_⟩
  · obtain ⟨c, t, rfl⟩ := mem_normalConstraintSubmodule_iff.mp hvW
    change constConfig c + t • q ∈ tangentNormalized S m q at hvT
    rw [mem_tangentNormalized_iff] at hvT
    have hsum := hvT.1; simp only [Pi.add_apply, Pi.smul_apply] at hsum
    rw [sum_smul_constraint hsum_q, smul_eq_zero] at hsum
    have hc : c = 0 := hsum.resolve_left hM
    have hin := hvT.2
    rw [Dynamics.massInner_add_right, massInner_matMulConfig_constConfig S hM hq.2.1 c, zero_add,
      Dynamics.massInner_smul_right, massInner_matMulConfig_self, hq.2.2, mul_one] at hin
    simp [hc, hin]
  · obtain ⟨uT, huT, hu⟩ := eq_tangent_add_constraint hm hq' u
    rw [hu]; exact Submodule.add_mem_sup huT (Submodule.add_mem _
      (constConfig_mem_normalConstraintSubmodule _ _)
      (Submodule.smul_mem _ _ (self_mem_normalConstraintSubmodule q)))

/-- Real dimension of the tangent space $T_q \mathcal{N}(m, S)$ equals $2n - 3$. -/
theorem finrank_tangentNormalized {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} {m : Fin n → ℝ}
    (hm : ∀ i, 0 < m i) {q : PlanarConfig n} (hq : q ∈ normalizedConfigSet m S) :
    Module.finrank ℝ (tangentNormalized S m q) = 2 * n - 3 := by
  have hn := two_le_of_mem_normalizedConfigSet hm hq
  have hadd := Submodule.finrank_add_eq_of_isCompl
    (isCompl_tangentNormalized_normalConstraintSubmodule hm hq)
  rw [finrank_normalConstraintSubmodule hm hq, finrank_planarConfig] at hadd; omega

end TangentAndNormal

/-! ### Variational equivalence on normalized configuration space -/

section VariationalEquivalence

private lemma newtonianGrad_eq_neg_smul_matMulConfig {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosDef) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q : PlanarConfig n}
    (hq : IsNormalizedBalancedConfig S m q) :
    Dynamics.newtonianGrad m q = -(Dynamics.newtonianPotential m q • matMulConfig S q) := by
  have hn := two_le_of_mem_normalizedConfigSet hm hq.mem_normalizedConfigSet
  have hrel := ((isNormalizedBalancedConfig_iff_relEqVec hS hm hn q).mp hq).2.2
  ext i k; have hi := congr_arg (· k) (hrel i)
  rw [relEqVec_eq_newtonianGrad_add, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
    smul_eq_mul] at hi
  simp only [Pi.neg_apply, Pi.smul_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    matMulConfig_apply]; linarith

/-- A normalized configuration `q ∈ normalizedConfigSet m S` is a critical point of the
restricted potential $U_n|_{\mathcal{N}(m, S)}$ if $D U_n(q)$ vanishes on
`tangentNormalized S m q`. -/
def IsNormalizedCriticalPoint {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : Prop := q ∈ normalizedConfigSet m S ∧
  ∀ v ∈ tangentNormalized S m q, fderiv ℝ (Dynamics.newtonianPotential m) q v = 0

lemma isNormalizedCriticalPoint_def {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : IsNormalizedCriticalPoint S m q = (q ∈ normalizedConfigSet m S ∧
      ∀ v ∈ tangentNormalized S m q, fderiv ℝ (Dynamics.newtonianPotential m) q v = 0) := by rfl
lemma isNormalizedCriticalPoint_iff {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} {m : Fin n → ℝ}
    {q : PlanarConfig n} : IsNormalizedCriticalPoint S m q ↔ q ∈ normalizedConfigSet m S ∧
      ∀ v ∈ tangentNormalized S m q, fderiv ℝ (Dynamics.newtonianPotential m) q v = 0 := Iff.rfl

/-- Every velocity vector of a differentiable curve remaining in `normalizedConfigSet m S` near
`t = 0` belongs to `tangentNormalized S m q`. -/
theorem mem_tangentNormalized_of_curve {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q v : PlanarConfig n} {γ : ℝ → PlanarConfig n}
    (hγ0 : γ 0 = q) (hγ_mem : ∀ᶠ t in nhds 0, γ t ∈ normalizedConfigSet m S)
    (hγ_deriv : HasDerivAt γ v 0) : v ∈ tangentNormalized S m q := by
  have hq : q ∈ normalizedConfigSet m S := hγ0 ▸ hγ_mem.self_of_nhds
  have hn := two_le_of_mem_normalizedConfigSet hm hq
  have hM := Dynamics.totalMass_ne_zero (by omega) hm
  refine ⟨?_, ?_⟩
  · exact (HasDerivAt.fun_sum fun i _ ↦ ((hasDerivAt_pi.mp hγ_deriv) i).const_smul (m i)).unique
      ((hasDerivAt_const 0 (0 : PlanarVec)).congr_of_eventuallyEq
        (hγ_mem.mono fun t ht ↦
          (Dynamics.barycenter_eq_zero_iff hM).mp (mem_normalizedConfigSet_iff.mp ht).2.1))
  · have hfd0 : HasFDerivAt (fun x ↦ (1 / 2 : ℝ) * matInertiaOrigin S m x)
        (Dynamics.massInnerSL m (matMulConfig S q)) (γ 0) := by
      rw [hγ0]; exact hasFDerivAt_half_matInertiaOrigin hS m q
    have hd : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * matInertiaOrigin S m (γ t))
        (Dynamics.massInner m (matMulConfig S q) v) 0 := by
      simpa only [Function.comp_def, Dynamics.massInnerSL_apply] using
        hfd0.comp_hasDerivAt 0 hγ_deriv
    exact hd.unique ((hasDerivAt_const 0 (1 / 2 : ℝ)).congr_of_eventuallyEq
      (hγ_mem.mono fun t ht ↦ by simp [(mem_normalizedConfigSet_iff.mp ht).2.2]))

/-- Radial renormalization curve $t \mapsto I_S(m, q + t v)^{-1/2} (q + t v)$ through `q` with
velocity `v`. -/
noncomputable def normalizedVariationCurve {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ)
    (m : Fin n → ℝ) (q v : PlanarConfig n) (t : ℝ) : PlanarConfig n :=
  (Real.sqrt (matInertiaOrigin S m (q + t • v)))⁻¹ • (q + t • v)

/-- Every tangent vector `v ∈ tangentNormalized S m q` is the velocity at `t = 0` of a
real-analytic curve inside `normalizedConfigSet m S`. -/
theorem exists_curve_in_normalizedConfigSet {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.IsSymm) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q : PlanarConfig n}
    (hq : q ∈ normalizedConfigSet m S) {v : PlanarConfig n} (hv : v ∈ tangentNormalized S m q) :
    ∃ γ : ℝ → PlanarConfig n, AnalyticAt ℝ γ 0 ∧ γ 0 = q ∧ HasDerivAt γ v 0 ∧
      ∀ᶠ t in nhds 0, γ t ∈ normalizedConfigSet m S := by
  have hn := two_le_of_mem_normalizedConfigSet hm hq
  rw [mem_normalizedConfigSet_iff] at hq
  have hM := Dynamics.totalMass_ne_zero (by omega) hm
  have hsum_q := (Dynamics.barycenter_eq_zero_iff hM).mp hq.2.1
  let f : ℝ → PlanarConfig n := fun t ↦ q + t • v
  let g : ℝ → ℝ := fun t ↦ matInertiaOrigin S m (f t)
  let γ : ℝ → PlanarConfig n := normalizedVariationCurve S m q v
  have hf0 : f 0 = q := by simp [f]
  have hg0 : g 0 = 1 := by simp [g, f, hq.2.2]
  have hγ0 : γ 0 = q := by simp [γ, normalizedVariationCurve, hq.2.2]
  have hf_an : AnalyticAt ℝ f 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hg_an : AnalyticAt ℝ g 0 := (analyticAt_matInertiaOrigin S m q).comp_of_eq hf_an hf0
  have hg_pos : ∀ᶠ t in nhds 0, 0 < g t :=
    hg_an.continuousAt.eventually (isOpen_Ioi.mem_nhds (by rw [hg0]; exact zero_lt_one))
  have hscale_eq : (fun t ↦ Real.exp ((-1 / 2 : ℝ) * Real.log (g t))) =ᶠ[nhds 0]
      fun t ↦ (Real.sqrt (g t))⁻¹ := hg_pos.mono fun t ht ↦ by
    dsimp only; rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht, ← Real.exp_neg]; congr 1; ring
  have hγ_an : AnalyticAt ℝ γ 0 :=
    (((analyticAt_rexp.comp (analyticAt_const.mul (analyticAt_log zero_lt_one))).comp_of_eq
      hg_an hg0).congr hscale_eq).smul hf_an
  have hf_deriv : HasDerivAt f v 0 := by
    simpa [f] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have hg_deriv : HasDerivAt g 0 0 := by
    have h_mat0 : HasFDerivAt (matInertiaOrigin S m)
        (2 • Dynamics.massInnerSL m (matMulConfig S q)) (f 0) := by
      rw [hf0]; exact hasFDerivAt_matInertiaOrigin hS m q
    simpa [Function.comp_def, g, hv.2] using h_mat0.comp_hasDerivAt 0 hf_deriv
  have hscale_deriv : HasDerivAt (fun t ↦ (Real.sqrt (g t))⁻¹) 0 0 := by
    have hsq := (Real.hasDerivAt_sqrt (by rw [hg0]; exact one_ne_zero)).comp 0 hg_deriv
    simpa [Function.comp_def, hg0] using
      (hasDerivAt_inv (by simp [hg0] : Real.sqrt (g 0) ≠ 0)).comp 0 hsq
  have hγ_deriv : HasDerivAt γ v 0 := by
    have hd := hscale_deriv.smul hf_deriv
    simp only [hg0, Real.sqrt_one, inv_one, zero_smul, one_smul, add_zero] at hd; exact hd
  refine ⟨γ, hγ_an, hγ0, hγ_deriv, ?_⟩
  have hcf : ∀ᶠ t in nhds 0, Dynamics.IsCollisionFree (γ t) :=
    hγ_an.continuousAt.eventually (isOpen_isCollisionFree.mem_nhds (by rw [hγ0]; exact hq.1))
  filter_upwards [hcf, hg_pos] with t htcf htpos
  rw [mem_normalizedConfigSet_iff]
  refine ⟨htcf, ?_, ?_⟩
  · rw [Dynamics.barycenter_eq_zero_iff hM]
    have hsum_f : ∑ i, m i • (q i + t • v i) = 0 := by
      simp only [smul_add, Finset.sum_add_distrib, hsum_q, zero_add]
      exact sum_smul_smul_eq_zero hv.1 t
    simp only [γ, normalizedVariationCurve, Pi.smul_apply, Pi.add_apply]
    calc ∑ i, m i • (Real.sqrt (g t))⁻¹ • (q i + t • v i)
        = (Real.sqrt (g t))⁻¹ • ∑ i, m i • (q i + t • v i) := by
            rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
      _ = 0 := by rw [hsum_f, smul_zero]
  · rw [matInertiaOrigin_eq_dynamics]
    change Dynamics.matInertiaOrigin S m ((Real.sqrt (g t))⁻¹ • f t) = 1
    rw [Dynamics.matInertiaOrigin_smul, inv_pow, Real.sq_sqrt htpos.le,
      ← matInertiaOrigin_eq_dynamics, inv_mul_cancel₀ htpos.ne']

/-- Variational curve characterization of `IsNormalizedCriticalPoint S m q`. -/
theorem isNormalizedCriticalPoint_iff_curve {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.IsSymm) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q : PlanarConfig n}
    (hq : q ∈ normalizedConfigSet m S) :
    IsNormalizedCriticalPoint S m q ↔
      ∀ (γ : ℝ → PlanarConfig n) (v : PlanarConfig n), γ 0 = q →
        (∀ᶠ t in nhds 0, γ t ∈ normalizedConfigSet m S) → HasDerivAt γ v 0 →
        HasDerivAt (Dynamics.newtonianPotential m ∘ γ) 0 0 := by
  have hcf_q : Dynamics.IsCollisionFree q := (mem_normalizedConfigSet_iff.mp hq).1
  have hd_eq : ∀ {γ : ℝ → PlanarConfig n} {v : PlanarConfig n}, γ 0 = q → HasDerivAt γ v 0 →
      HasDerivAt (Dynamics.newtonianPotential m ∘ γ)
        (fderiv ℝ (Dynamics.newtonianPotential m) q v) 0 := by
    intro γ v hγ0 hγ_deriv
    have hfd0 : HasFDerivAt (Dynamics.newtonianPotential m)
        (fderiv ℝ (Dynamics.newtonianPotential m) q) (γ 0) := by
      rw [hγ0, (Dynamics.hasFDerivAt_newtonianPotential m hcf_q).fderiv]
      exact Dynamics.hasFDerivAt_newtonianPotential m hcf_q
    exact hfd0.comp_hasDerivAt 0 hγ_deriv
  refine ⟨fun hcrit γ v hγ0 hγ_mem hγ_deriv ↦ ?_, fun hcurve ↦ ⟨hq, fun v hv ↦ ?_⟩⟩
  · have hv := mem_tangentNormalized_of_curve hS hm hγ0 hγ_mem hγ_deriv
    simpa only [hcrit.2 v hv] using hd_eq hγ0 hγ_deriv
  · obtain ⟨γ, _, hγ0, hγ_deriv, hγ_mem⟩ := exists_curve_in_normalizedConfigSet hS hm hq hv
    exact (hd_eq hγ0 hγ_deriv).unique (hcurve γ v hγ0 hγ_mem hγ_deriv)

/-- Moeckel's variational equivalence: for $S \succ 0$ and $m > 0$, a configuration is a
normalized $S$-balanced configuration if and only if it is a critical point of $U_n$ on
$\mathcal{N}(m, S)$. -/
theorem isNormalizedBalancedConfig_iff_isNormalizedCriticalPoint {n : ℕ}
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (q : PlanarConfig n) : IsNormalizedBalancedConfig S m q ↔ IsNormalizedCriticalPoint S m q := by
  constructor
  · intro hq; refine ⟨hq.mem_normalizedConfigSet, fun v hv ↦ ?_⟩
    rw [Dynamics.fderiv_newtonianPotential_apply m hq.isCollisionFree v,
      newtonianGrad_eq_neg_smul_matMulConfig hS hm hq, Dynamics.massInner_neg_left,
      Dynamics.massInner_smul_left, hv.2, mul_zero, neg_zero]
  · rintro ⟨hq_mem, hcrit⟩
    have hn := two_le_of_mem_normalizedConfigSet hm hq_mem
    have hq_unp := mem_normalizedConfigSet_iff.mp hq_mem
    have hM := Dynamics.totalMass_ne_zero (by omega) hm
    rw [isNormalizedBalancedConfig_iff_relEqVec_of_isCollisionFree hS hm hn hq_unp.1]
    set res : PlanarConfig n := relEqMap S m q
    have hres_eq : res = Dynamics.newtonianGrad m q +
        Dynamics.newtonianPotential m q • matMulConfig S q := funext fun i ↦ by
      rw [show res i = relEqVec S m q i from relEqMap_apply S m q i,
        relEqVec_eq_newtonianGrad_add]; simp [matMulConfig_apply]
    have hres_orth : ∀ u : PlanarConfig n, Dynamics.massInner m res u = 0 := by
      intro u; obtain ⟨uT, huT, hu⟩ := eq_tangent_add_constraint hm hq_mem u
      rw [hu, Dynamics.massInner_add_right, Dynamics.massInner_add_right, hres_eq]
      simp only [Dynamics.massInner_add_left, Dynamics.massInner_smul_left,
        Dynamics.massInner_smul_right, ← Dynamics.fderiv_newtonianPotential_apply m hq_unp.1 uT,
        hcrit uT huT, huT.2, massInner_newtonianGrad_constConfig m q,
        massInner_matMulConfig_constConfig S hM hq_unp.2.1,
        Dynamics.massInner_newtonianGrad_self m hq_unp.1, massInner_matMulConfig_self,
        hq_unp.2.2]; ring
    exact fun i ↦ congr_fun ((Dynamics.massNormSq_eq_zero_iff hm).mp
      (by rw [Dynamics.massNormSq_def, ← relEqMap_def]; exact hres_orth res)) i

/-- Unnormalized variational bridge: `q` is $S$-balanced iff `normalizeConfig S m q` is a
critical point of $U_n$ on $\mathcal{N}(m, S)$. -/
theorem isBalancedConfig_iff_normalizeConfig_isNormalizedCriticalPoint {n : ℕ}
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (hn : 2 ≤ n) (q : PlanarConfig n) :
    IsBalancedConfig S m q ↔ IsNormalizedCriticalPoint S m (normalizeConfig S m q) :=
  (isNormalizedBalancedConfig_normalizeConfig_iff hS hm hn q).symm.trans
    (isNormalizedBalancedConfig_iff_isNormalizedCriticalPoint hS hm (normalizeConfig S m q))

end VariationalEquivalence

/-! ### Hessian operators, second variation, and kernel/rank reduction -/

section HessianOperators

/-- Mass multiplication operator `u ↦ (fun i ↦ m i • u i)` on `PlanarConfig n`. -/
noncomputable def massMulConfig {n : ℕ} (m : Fin n → ℝ) : PlanarConfig n →L[ℝ] PlanarConfig n :=
  ContinuousLinearMap.pi fun i ↦
    m i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ PlanarVec) i

@[simp, grind =] lemma massMulConfig_apply {n : ℕ} (m : Fin n → ℝ) (u : PlanarConfig n)
    (i : Fin n) : massMulConfig m u i = m i • u i := by rfl

lemma massMulConfig_isInvertible {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, m i ≠ 0) :
    (massMulConfig m).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := massMulConfig (fun i ↦ (m i)⁻¹)) ?_ ?_ <;> ext u i k <;> simp [hm i]

/-- Mass-metric balanced-configuration Hessian linear operator
$M^{-1} D^2 U_n(q) + U_n(m, q) \widehat{S}$ on `PlanarConfig n`. -/
noncomputable def bcHessianLin {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : PlanarConfig n →L[ℝ] PlanarConfig n :=
  newtonianGradFDeriv m q + Dynamics.newtonianPotential m q • matMulConfig S

lemma bcHessianLin_def {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ) (q : PlanarConfig n) :
    bcHessianLin S m q =
      newtonianGradFDeriv m q + Dynamics.newtonianPotential m q • matMulConfig S := by rfl
@[simp, grind =] lemma bcHessianLin_apply {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q u : PlanarConfig n) : bcHessianLin S m q u =
      newtonianGradFDeriv m q u + Dynamics.newtonianPotential m q • matMulConfig S u := by rfl

/-- Euclidean Hessian matrix operator $\mathbf{H}(q) = D^2 U_n(q) + U_n(m, q) \widehat{S} M$
on `PlanarConfig n`. -/
noncomputable def bcHessianEuclidLin {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : PlanarConfig n →L[ℝ] PlanarConfig n :=
  (massMulConfig m).comp (bcHessianLin S m q)

lemma bcHessianEuclidLin_def {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) :
    bcHessianEuclidLin S m q = (massMulConfig m).comp (bcHessianLin S m q) := by rfl
@[simp, grind =] lemma bcHessianEuclidLin_apply {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ)
    (m : Fin n → ℝ) (q u : PlanarConfig n) (i : Fin n) :
    bcHessianEuclidLin S m q u i = m i • bcHessianLin S m q u i := by rfl

/-- Hessian bilinear form $D^2 U_n(q) + U_n(m, q) M \widehat{S}$ on `PlanarConfig n`. -/
noncomputable def bcHessianBilin {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : PlanarConfig n →L[ℝ] PlanarConfig n →L[ℝ] ℝ :=
  newtonianHessianCLM m q +
    Dynamics.newtonianPotential m q • ((massInnerCLM PlanarVec m).comp (matMulConfig S))

lemma bcHessianBilin_def {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : bcHessianBilin S m q = newtonianHessianCLM m q +
      Dynamics.newtonianPotential m q • ((massInnerCLM PlanarVec m).comp (matMulConfig S)) := by rfl
@[simp, grind =] lemma bcHessianBilin_apply {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ)
    (m : Fin n → ℝ) (q u v : PlanarConfig n) :
    bcHessianBilin S m q u v = Dynamics.massInner m (bcHessianLin S m q u) v := by
  simp [bcHessianBilin_def, bcHessianLin_def]

/-- Pairing `bcHessianEuclidLin` against `v` in the Euclidean inner product recovers
`bcHessianBilin`. -/
theorem sum_inner_bcHessianEuclidLin {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q u v : PlanarConfig n) :
    ∑ i, ⟪bcHessianEuclidLin S m q u i, v i⟫_ℝ = bcHessianBilin S m q u v := by
  rw [bcHessianBilin_apply, Dynamics.massInner_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [bcHessianEuclidLin_apply, real_inner_smul_left]

/-- Flattened Euclidean dot product representation of `bcHessianEuclidLin`. -/
theorem dotProduct_planarConfigFlatEquiv_bcHessianEuclidLin {n : ℕ}
    (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ) (q u v : PlanarConfig n) :
    dotProduct (planarConfigFlatEquiv n (bcHessianEuclidLin S m q u))
        (planarConfigFlatEquiv n v) = bcHessianBilin S m q u v := by
  rw [← sum_inner_bcHessianEuclidLin]
  let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
    { toFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by omega⟩
      invFun := fun k ↦ (⟨k.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩,
        ⟨k.val % 2, Nat.mod_lt _ (by omega)⟩)
      left_inv := fun p ↦ by ext <;> dsimp <;> omega
      right_inv := fun k ↦ Fin.ext (by dsimp; omega) }
  rw [dotProduct, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    show e (i, 0) = ⟨2 * i.val, by omega⟩ from Fin.ext (by simp [e]),
    show e (i, 1) = ⟨2 * i.val + 1, by omega⟩ from Fin.ext (by simp [e]),
    planarConfigFlatEquiv_apply_even, planarConfigFlatEquiv_apply_even,
    planarConfigFlatEquiv_apply_odd, planarConfigFlatEquiv_apply_odd]
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Symmetry of `bcHessianBilin` when `S` is symmetric. -/
theorem bcHessianBilin_symm {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm)
    (m : Fin n → ℝ) (q u v : PlanarConfig n) :
    bcHessianBilin S m q u v = bcHessianBilin S m q v u := by
  simp only [bcHessianBilin_def, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    massInnerCLM_apply, smul_eq_mul]
  refine congr_arg₂ (· + ·) (newtonianHessianCLM_symm m q u v) (congr_arg _ ?_)
  rw [Dynamics.massInner_def, Dynamics.massInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [matMulConfig_apply]
  rw [(Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hS))
    (u i) (v i), real_inner_comm]

theorem bcHessianEuclidLin_symm {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm)
    (m : Fin n → ℝ) (q u v : PlanarConfig n) :
    ∑ i, ⟪bcHessianEuclidLin S m q u i, v i⟫_ℝ = ∑ i, ⟪u i, bcHessianEuclidLin S m q v i⟫_ℝ := by
  rw [sum_inner_bcHessianEuclidLin, bcHessianBilin_symm hS, ← sum_inner_bcHessianEuclidLin]
  exact Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _

/-- Second Fréchet derivative of the augmented Lagrangian
$x \mapsto U_n(m, x) + \frac{1}{2} U_n(m, q) I_S(m, x)$ at `q` equals `bcHessianBilin S m q`. -/
theorem hasFDerivAt_fderiv_augmentedPotential {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.IsSymm) (m : Fin n → ℝ) {q : PlanarConfig n} (hq : Dynamics.IsCollisionFree q) :
    HasFDerivAt
      (fderiv ℝ fun x ↦ Dynamics.newtonianPotential m x +
        Dynamics.newtonianPotential m q * ((1 / 2 : ℝ) * matInertiaOrigin S m x))
      (bcHessianBilin S m q) q := by
  have hev : (fderiv ℝ fun x ↦ Dynamics.newtonianPotential m x +
      Dynamics.newtonianPotential m q * ((1 / 2 : ℝ) * matInertiaOrigin S m x)) =ᶠ[nhds q]
      fun y ↦ fderiv ℝ (Dynamics.newtonianPotential m) y + Dynamics.newtonianPotential m q •
        fderiv ℝ (fun x ↦ (1 / 2 : ℝ) * matInertiaOrigin S m x) y := by
    filter_upwards [isOpen_isCollisionFree.mem_nhds hq] with y hy
    exact ((Dynamics.hasFDerivAt_newtonianPotential m hy).differentiableAt.hasFDerivAt.add
      ((hasFDerivAt_half_matInertiaOrigin hS m y).differentiableAt.hasFDerivAt.const_mul _)).fderiv
  have hd2 : HasFDerivAt (fun y ↦ Dynamics.newtonianPotential m q •
      fderiv ℝ (fun x ↦ (1 / 2 : ℝ) * matInertiaOrigin S m x) y)
      (Dynamics.newtonianPotential m q • ((massInnerCLM PlanarVec m).comp (matMulConfig S))) q :=
    (hasFDerivAt_fderiv_half_matInertiaOrigin hS m q).const_smul (Dynamics.newtonianPotential m q)
  exact ((hasFDerivAt_fderiv_newtonianPotential m hq).add hd2).congr_of_eventuallyEq hev

theorem bcHessianBilin_eq_second_fderiv {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm)
    (m : Fin n → ℝ) {q : PlanarConfig n} (hq : Dynamics.IsCollisionFree q) :
    fderiv ℝ (fderiv ℝ fun x ↦ Dynamics.newtonianPotential m x +
      Dynamics.newtonianPotential m q * ((1 / 2 : ℝ) * matInertiaOrigin S m x)) q =
      bcHessianBilin S m q := (hasFDerivAt_fderiv_augmentedPotential hS m hq).fderiv

/-- Second-variation formula along any $C^2$ curve in $\mathcal{N}(m, S)$ through a normalized
$S$-balanced configuration `q`. -/
theorem second_deriv_newtonianPotential_along_curve {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosDef) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q v : PlanarConfig n}
    (hq : IsNormalizedBalancedConfig S m q) {γ : ℝ → PlanarConfig n}
    (hγ_diff : ContDiffAt ℝ 2 γ 0) (hγ0 : γ 0 = q) (hγ_deriv : HasDerivAt γ v 0)
    (hγ_mem : ∀ᶠ t in nhds 0, γ t ∈ normalizedConfigSet m S) :
    HasDerivAt (fun t ↦ deriv (Dynamics.newtonianPotential m ∘ γ) t)
      (bcHessianBilin S m q v v) 0 := by
  have hS_sym : S.IsSymm := posDef_isSymm hS
  have hgrad_q := newtonianGrad_eq_neg_smul_matMulConfig hS hm hq
  have hγ_ev : ∀ᶠ t in nhds 0, HasDerivAt γ (deriv γ t) t :=
    (hγ_diff.eventually (by simp)).mono fun t ht ↦ (ht.differentiableAt (by simp)).hasDerivAt
  have ha_deriv : HasDerivAt (deriv γ) (deriv (deriv γ) 0) 0 :=
    ((hγ_diff.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  set a := deriv (deriv γ) 0; have hv_eq : deriv γ 0 = v := hγ_deriv.deriv
  have hev_U : (fun t ↦ deriv (Dynamics.newtonianPotential m ∘ γ) t) =ᶠ[nhds 0]
      fun t ↦ Dynamics.massInner m (Dynamics.newtonianGrad m (γ t)) (deriv γ t) := by
    filter_upwards [hγ_mem, hγ_ev] with t ht_mem ht_d
    rw [← Dynamics.massInnerSL_apply]
    exact ((Dynamics.hasFDerivAt_newtonianPotential m
      (mem_normalizedConfigSet_iff.mp ht_mem).1).comp_hasDerivAt t ht_d).deriv
  have hev_I : (fun t ↦ Dynamics.massInner m (matMulConfig S (γ t)) (deriv γ t)) =ᶠ[nhds 0] 0 := by
    filter_upwards [eventually_eventually_nhds.mpr hγ_mem, hγ_ev] with t ht_nh ht_d
    have hdI : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * matInertiaOrigin S m (γ s))
        (Dynamics.massInner m (matMulConfig S (γ t)) (deriv γ t)) t := by
      simpa only [Function.comp_def, Dynamics.massInnerSL_apply] using
        (hasFDerivAt_half_matInertiaOrigin hS_sym m (γ t)).comp_hasDerivAt t ht_d
    exact hdI.unique ((hasDerivAt_const t (1 / 2 : ℝ)).congr_of_eventuallyEq
      (ht_nh.mono fun s hs ↦ by simp [(mem_normalizedConfigSet_iff.mp hs).2.2]))
  have ha_orth : Dynamics.massInner m (matMulConfig S v) v +
      Dynamics.massInner m (matMulConfig S q) a = 0 := by
    have h1 : HasDerivAt (fun t ↦ matMulConfig S (γ t)) (matMulConfig S v) 0 := by
      simpa only [Function.comp_def] using (matMulConfig S).hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
    have h_prod : HasDerivAt (fun t ↦ Dynamics.massInner m (matMulConfig S (γ t)) (deriv γ t))
        (Dynamics.massInner m (matMulConfig S v) v + Dynamics.massInner m (matMulConfig S q) a)
        0 := by simpa only [hγ0, hv_eq] using Dynamics.hasDerivAt_massInner m h1 ha_deriv
    exact h_prod.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq hev_I)
  have h_grad_γ : HasDerivAt (fun t ↦ Dynamics.newtonianGrad m (γ t))
      (newtonianGradFDeriv m q v) 0 := by
    have hfd0 : HasFDerivAt (Dynamics.newtonianGrad m) (newtonianGradFDeriv m q) (γ 0) := by
      rw [hγ0]; exact hasFDerivAt_newtonianGrad m hq.isCollisionFree
    simpa only [Function.comp_def] using hfd0.comp_hasDerivAt 0 hγ_deriv
  have h_prod_U : HasDerivAt (fun t ↦ Dynamics.massInner m (Dynamics.newtonianGrad m (γ t))
      (deriv γ t)) (Dynamics.massInner m (newtonianGradFDeriv m q v) v +
        Dynamics.massInner m (Dynamics.newtonianGrad m q) a) 0 := by
    simpa only [hγ0, hv_eq] using Dynamics.hasDerivAt_massInner m h_grad_γ ha_deriv
  refine (h_prod_U.congr_of_eventuallyEq hev_U).congr_deriv ?_
  rw [bcHessianBilin_apply, bcHessianLin_apply, Dynamics.massInner_add_left,
    Dynamics.massInner_smul_left, hgrad_q, Dynamics.massInner_neg_left,
    Dynamics.massInner_smul_left, show Dynamics.massInner m (matMulConfig S q) a =
      -Dynamics.massInner m (matMulConfig S v) v by linarith]; ring

lemma bcHessianLin_constConfig {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) (w : PlanarVec) : bcHessianLin S m q (constConfig w) =
      constConfig (Dynamics.newtonianPotential m q • S.toEuclideanLin w) := by
  ext i k; simp [bcHessianLin_apply]

theorem bcHessianLin_self {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q : PlanarConfig n}
    (hq : IsNormalizedBalancedConfig S m q) :
    bcHessianLin S m q q = (3 * Dynamics.newtonianPotential m q) • matMulConfig S q := by
  have hgrad_q := newtonianGrad_eq_neg_smul_matMulConfig hS hm hq
  rw [bcHessianLin_apply, newtonianGradFDeriv_self m hq.isCollisionFree, hgrad_q]
  ext i k; simp; ring

/-- Block-diagonalization: `tangentNormalized S m q` and `normalConstraintSubmodule q` are
`bcHessianBilin`-orthogonal at any normalized balanced configuration. -/
theorem bcHessianBilin_tangent_constraint_eq_zero {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosDef) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q v w : PlanarConfig n}
    (hq : IsNormalizedBalancedConfig S m q) (hv : v ∈ tangentNormalized S m q)
    (hw : w ∈ normalConstraintSubmodule q) : bcHessianBilin S m q v w = 0 := by
  obtain ⟨c, t, rfl⟩ := mem_normalConstraintSubmodule_iff.mp hw
  rw [bcHessianBilin_symm (posDef_isSymm hS), bcHessianBilin_apply, map_add, map_smul,
    bcHessianLin_constConfig, bcHessianLin_self hS hm hq, Dynamics.massInner_add_left,
    Dynamics.massInner_smul_left, Dynamics.massInner_smul_left, massInner_constConfig_left,
    hv.1, inner_zero_right, hv.2, mul_zero, mul_zero, add_zero]

theorem bcHessianBilin_tangent_constraint_eq_zero_left {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosDef) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q v w : PlanarConfig n}
    (hq : IsNormalizedBalancedConfig S m q) (hw : w ∈ normalConstraintSubmodule q)
    (hv : v ∈ tangentNormalized S m q) : bcHessianBilin S m q w v = 0 := by
  rw [bcHessianBilin_symm (posDef_isSymm hS),
    bcHessianBilin_tangent_constraint_eq_zero hS hm hq hv hw]

/-- Explicit positive-definite quadratic formula for `bcHessianBilin` on
`normalConstraintSubmodule q`. -/
theorem bcHessianBilin_constraint_eq {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q : PlanarConfig n}
    (hq : IsNormalizedBalancedConfig S m q) (c : PlanarVec) (t : ℝ) :
    bcHessianBilin S m q (constConfig c + t • q) (constConfig c + t • q) =
      Dynamics.newtonianPotential m q *
        (Dynamics.totalMass m * ⟪c, S.toEuclideanLin c⟫_ℝ + 3 * t ^ 2) := by
  have hn := two_le_of_mem_normalizedConfigSet hm hq.mem_normalizedConfigSet
  have hM := Dynamics.totalMass_ne_zero (by omega) hm
  have hsum_q := (Dynamics.barycenter_eq_zero_iff hM).mp hq.barycenter_eq_zero
  rw [bcHessianBilin_apply, map_add, map_smul, bcHessianLin_constConfig,
    bcHessianLin_self hS hm hq, Dynamics.massInner_add_left, Dynamics.massInner_add_right,
    Dynamics.massInner_add_right]
  have h1 : Dynamics.massInner m (constConfig (Dynamics.newtonianPotential m q •
      S.toEuclideanLin c)) (constConfig c) =
      Dynamics.newtonianPotential m q * Dynamics.totalMass m * ⟪c, S.toEuclideanLin c⟫_ℝ := by
    simp only [Dynamics.massInner_def, constConfig_apply, real_inner_smul_left, ← Finset.sum_mul,
      Dynamics.totalMass_def]; rw [real_inner_comm (S.toEuclideanLin c) c]; ring
  rw [h1, Dynamics.massInner_smul_right, massInner_constConfig_left, hsum_q, inner_zero_right,
    mul_zero, Dynamics.massInner_smul_left, Dynamics.massInner_smul_left,
    massInner_matMulConfig_constConfig S hM hq.barycenter_eq_zero c, Dynamics.massInner_smul_left,
    Dynamics.massInner_smul_left, Dynamics.massInner_smul_right, massInner_matMulConfig_self,
    hq.matInertiaOrigin_eq_one]; ring

/-- Strict positivity of `bcHessianBilin` on nonzero vectors in `normalConstraintSubmodule q`. -/
theorem bcHessianBilin_constraint_pos {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q w : PlanarConfig n}
    (hq : IsNormalizedBalancedConfig S m q) (hw : w ∈ normalConstraintSubmodule q)
    (hw0 : w ≠ 0) : 0 < bcHessianBilin S m q w w := by
  obtain ⟨c, t, rfl⟩ := mem_normalConstraintSubmodule_iff.mp hw
  have hn := two_le_of_mem_normalizedConfigSet hm hq.mem_normalizedConfigSet
  have hU := Dynamics.newtonianPotential_pos hm hn hq.isCollisionFree
  have hM := Dynamics.totalMass_pos (by omega) hm
  rw [bcHessianBilin_constraint_eq hS hm hq]; refine mul_pos hU ?_
  by_cases hc : c = 0
  · subst hc; have ht : t ≠ 0 := fun ht0 ↦ hw0 (by simp [ht0])
    simpa using mul_pos (by norm_num : (0 : ℝ) < 3) (sq_pos_iff.mpr ht)
  · have hSc : 0 < ⟪c, S.toEuclideanLin c⟫_ℝ := by
      simpa [Dynamics.matNormSq_def, Dynamics.matInner_def] using Dynamics.matNormSq_pos hS hc
    exact add_pos_of_pos_of_nonneg (mul_pos hM hSc) (mul_nonneg (by norm_num) (sq_nonneg t))

/-- Restricted Hessian bilinear form $\mathbf{H}(\widetilde{q})$ on the tangent space
$T_{\widetilde{q}} \mathcal{N}(m, S)$. -/
noncomputable def tangentHessianBilin {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : tangentNormalized S m q →ₗ[ℝ] tangentNormalized S m q →ₗ[ℝ] ℝ :=
  (bcHessianBilin S m q).toBilinForm.domRestrict₁₂
    (tangentNormalized S m q) (tangentNormalized S m q)

lemma tangentHessianBilin_def {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : tangentHessianBilin S m q =
      (bcHessianBilin S m q).toBilinForm.domRestrict₁₂
        (tangentNormalized S m q) (tangentNormalized S m q) := by rfl
@[simp, grind =] lemma tangentHessianBilin_apply {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ)
    (m : Fin n → ℝ) (q : PlanarConfig n) (u v : tangentNormalized S m q) :
    tangentHessianBilin S m q u v = bcHessianBilin S m q u.1 v.1 := by rfl
theorem tangentHessianBilin_isSymm {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm)
    (m : Fin n → ℝ) (q : PlanarConfig n) : (tangentHessianBilin S m q).IsSymm :=
  ⟨fun u v ↦ bcHessianBilin_symm hS m q u.1 v.1⟩

private lemma constraint_mem_normalConstraintSubmodule {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ)
    (m : Fin n → ℝ) (q z : PlanarConfig n) :
    constConfig (Dynamics.barycenter m z) + Dynamics.massInner m (matMulConfig S q) z • q ∈
      normalConstraintSubmodule q := Submodule.add_mem _
  (constConfig_mem_normalConstraintSubmodule q _)
  (Submodule.smul_mem _ _ (self_mem_normalConstraintSubmodule q))

/-- Every kernel vector of `bcHessianLin S m q` lies in `tangentNormalized S m q`. -/
theorem ker_bcHessianLin_le_tangentNormalized {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosDef) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q : PlanarConfig n}
    (hq : IsNormalizedBalancedConfig S m q) :
    LinearMap.ker (bcHessianLin S m q : PlanarConfig n →ₗ[ℝ] PlanarConfig n) ≤
      tangentNormalized S m q := by
  intro u hu; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu
  obtain ⟨uT, huT, hu_eq⟩ := eq_tangent_add_constraint hm hq.mem_normalizedConfigSet u
  set uW := constConfig (Dynamics.barycenter m u) + Dynamics.massInner m (matMulConfig S q) u • q
  have huW := constraint_mem_normalConstraintSubmodule S m q u
  have hbil0 : bcHessianBilin S m q u uW = 0 := by
    rw [bcHessianBilin_apply, hu, Dynamics.massInner_zero_left]
  rw [hu_eq, map_add (bcHessianBilin S m q) uT uW, add_apply,
    bcHessianBilin_tangent_constraint_eq_zero hS hm hq huT huW, zero_add] at hbil0
  have huW0 : uW = 0 := by
    by_contra hne; exact (bcHessianBilin_constraint_pos hS hm hq huW hne).ne' hbil0
  rwa [hu_eq, huW0, add_zero]

theorem mem_ker_tangentHessianBilin_iff {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q : PlanarConfig n}
    (hq : IsNormalizedBalancedConfig S m q) (v : tangentNormalized S m q) :
    v ∈ LinearMap.ker (tangentHessianBilin S m q) ↔
      v.1 ∈ LinearMap.ker (bcHessianLin S m q : PlanarConfig n →ₗ[ℝ] PlanarConfig n) := by
  constructor
  · intro hv; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have hv' : ∀ u : tangentNormalized S m q, bcHessianBilin S m q v.1 u.1 = 0 := fun u ↦ by
      simpa only [← tangentHessianBilin_apply, LinearMap.zero_apply] using LinearMap.ext_iff.mp hv u
    have h_all : ∀ z : PlanarConfig n, Dynamics.massInner m (bcHessianLin S m q v.1) z = 0 := by
      intro z; obtain ⟨zT, hzT, hz⟩ := eq_tangent_add_constraint hm hq.mem_normalizedConfigSet z
      rw [← bcHessianBilin_apply, hz, map_add, hv' ⟨zT, hzT⟩,
        bcHessianBilin_tangent_constraint_eq_zero hS hm hq v.2
          (constraint_mem_normalConstraintSubmodule S m q z), add_zero]
    exact (Dynamics.massNormSq_eq_zero_iff hm).mp (by rw [Dynamics.massNormSq_def]; exact h_all _)
  · intro hv; rw [LinearMap.mem_ker] at hv ⊢; ext u
    simp only [tangentHessianBilin_apply, bcHessianBilin_apply, ContinuousLinearMap.coe_coe] at hv ⊢
    rw [hv, Dynamics.massInner_zero_left, LinearMap.zero_apply]

/-- The radical of `tangentHessianBilin S m q` embeds onto `LinearMap.ker (bcHessianLin S m q)`.
-/
theorem ker_tangentHessianBilin_eq {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q : PlanarConfig n}
    (hq : IsNormalizedBalancedConfig S m q) :
    Submodule.map (tangentNormalized S m q).subtype (LinearMap.ker (tangentHessianBilin S m q)) =
      LinearMap.ker (bcHessianLin S m q : PlanarConfig n →ₗ[ℝ] PlanarConfig n) := by
  ext u; rw [Submodule.mem_map]
  refine ⟨?_, fun hu ↦ ⟨⟨u, ker_bcHessianLin_le_tangentNormalized hS hm hq hu⟩,
    (mem_ker_tangentHessianBilin_iff hS hm hq _).mpr hu, rfl⟩⟩
  rintro ⟨v, hv, rfl⟩; exact (mem_ker_tangentHessianBilin_iff hS hm hq v).mp hv

theorem finrank_ker_bcHessianLin_eq_finrank_ker_tangentHessianBilin {n : ℕ}
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q : PlanarConfig n} (hq : IsNormalizedBalancedConfig S m q) :
    Module.finrank ℝ (LinearMap.ker (bcHessianLin S m q : PlanarConfig n →ₗ[ℝ] PlanarConfig n)) =
      Module.finrank ℝ (LinearMap.ker (tangentHessianBilin S m q)) := by
  rw [← ker_tangentHessianBilin_eq hS hm hq]; exact Submodule.finrank_map_subtype_eq _ _

theorem finrank_range_bcHessianEuclidLin_eq_bcHessianLin {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (q : PlanarConfig n) : Module.finrank ℝ
      (LinearMap.range (bcHessianEuclidLin S m q : PlanarConfig n →ₗ[ℝ] PlanarConfig n)) =
    Module.finrank ℝ (LinearMap.range
      (bcHessianLin S m q : PlanarConfig n →ₗ[ℝ] PlanarConfig n)) := by
  obtain ⟨M, hM⟩ := massMulConfig_isInvertible (fun i ↦ (hm i).ne')
  have hcomp : (bcHessianEuclidLin S m q : PlanarConfig n →ₗ[ℝ] PlanarConfig n) =
      (M : PlanarConfig n →ₗ[ℝ] PlanarConfig n).comp
        (bcHessianLin S m q : PlanarConfig n →ₗ[ℝ] PlanarConfig n) := by
    apply LinearMap.ext; intro x; ext i k
    change (massMulConfig m (bcHessianLin S m q x) i).ofLp k = (M (bcHessianLin S m q x) i).ofLp k
    rw [← hM]; rfl
  rw [hcomp, LinearMap.range_comp]; exact LinearEquiv.finrank_map_eq M.toLinearEquiv _

theorem finrank_range_bcHessianEuclidLin_eq {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q : PlanarConfig n}
    (hq : IsNormalizedBalancedConfig S m q) : Module.finrank ℝ
      (LinearMap.range (bcHessianEuclidLin S m q : PlanarConfig n →ₗ[ℝ] PlanarConfig n)) =
    2 * n - Module.finrank ℝ (LinearMap.ker (tangentHessianBilin S m q)) := by
  rw [finrank_range_bcHessianEuclidLin_eq_bcHessianLin S hm q]
  have hrank := LinearMap.finrank_range_add_finrank_ker
    (bcHessianLin S m q : PlanarConfig n →ₗ[ℝ] PlanarConfig n)
  rw [finrank_planarConfig, finrank_ker_bcHessianLin_eq_finrank_ker_tangentHessianBilin hS hm hq]
    at hrank; omega

theorem finrank_range_bcHessianLin_eq {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q : PlanarConfig n}
    (hq : IsNormalizedBalancedConfig S m q) : Module.finrank ℝ
      (LinearMap.range (bcHessianLin S m q : PlanarConfig n →ₗ[ℝ] PlanarConfig n)) =
    2 * n - Module.finrank ℝ (LinearMap.ker (tangentHessianBilin S m q)) := by
  rw [← finrank_range_bcHessianEuclidLin_eq_bcHessianLin S hm q,
    finrank_range_bcHessianEuclidLin_eq hS hm hq]

theorem bcHessianLin_isInvertible_iff_ker_tangentHessianBilin_eq_bot {n : ℕ}
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q : PlanarConfig n} (hq : IsNormalizedBalancedConfig S m q) :
    (bcHessianLin S m q).IsInvertible ↔ LinearMap.ker (tangentHessianBilin S m q) = ⊥ := by
  rw [isInvertible_iff_ker_eq_bot, ← Submodule.finrank_eq_zero (R := ℝ),
    ← Submodule.finrank_eq_zero (R := ℝ),
    finrank_ker_bcHessianLin_eq_finrank_ker_tangentHessianBilin hS hm hq]

theorem tangentHessianBilin_nondegenerate_iff_ker_eq_bot {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.IsSymm) (m : Fin n → ℝ) (q : PlanarConfig n) :
    (tangentHessianBilin S m q).Nondegenerate ↔ LinearMap.ker (tangentHessianBilin S m q) = ⊥ := by
  rw [(tangentHessianBilin_isSymm hS m q).isRefl.nondegenerate_iff_separatingLeft,
    LinearMap.separatingLeft_iff_ker_eq_bot]

end HessianOperators

/-! ### Analyticity and Fréchet derivative of `relEqMap` -/

section RelEqFDeriv

/-- Fréchet derivative $D_{\mathbf{q}} \mathbf{f}^{(n)}(m, q)$ of the normalized relative
equilibrium map `relEqMap S m` at `q`. -/
noncomputable def relEqMapFDeriv {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : PlanarConfig n →L[ℝ] PlanarConfig n :=
  bcHessianLin S m q +
    (Dynamics.massInnerSL m (Dynamics.newtonianGrad m q)).smulRight (matMulConfig S q)

lemma relEqMapFDeriv_def {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : relEqMapFDeriv S m q = bcHessianLin S m q +
      (Dynamics.massInnerSL m (Dynamics.newtonianGrad m q)).smulRight (matMulConfig S q) := by rfl
@[simp, grind =] lemma relEqMapFDeriv_apply {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ)
    (m : Fin n → ℝ) (q v : PlanarConfig n) : relEqMapFDeriv S m q v = bcHessianLin S m q v +
      Dynamics.massInner m (Dynamics.newtonianGrad m q) v • matMulConfig S q := by
  simp [relEqMapFDeriv_def]

private lemma relEqMap_eq_newtonianGrad_add {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ)
    (m : Fin n → ℝ) : relEqMap S m = fun y ↦ Dynamics.newtonianGrad m y +
      Dynamics.newtonianPotential m y • matMulConfig S y := by
  funext y; ext i k; simp [relEqVec_eq_newtonianGrad_add]

/-- Real-analyticity of `relEqMap S m` at any collision-free configuration. -/
theorem analyticAt_relEqMap {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    {q : PlanarConfig n} (hq : Dynamics.IsCollisionFree q) : AnalyticAt ℝ (relEqMap S m) q := by
  rw [relEqMap_eq_newtonianGrad_add]; exact (analyticAt_newtonianGrad m hq).add
    ((analyticAt_newtonianPotential m hq).smul ((matMulConfig S).analyticAt q))

/-- Fréchet differentiability of `relEqMap S m` at any collision-free configuration. -/
theorem hasFDerivAt_relEqMap {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    {q : PlanarConfig n} (hq : Dynamics.IsCollisionFree q) :
    HasFDerivAt (relEqMap S m) (relEqMapFDeriv S m q) q := by
  rw [relEqMap_eq_newtonianGrad_add]
  refine ((hasFDerivAt_newtonianGrad m hq).add ((Dynamics.hasFDerivAt_newtonianPotential m hq).smul
    (matMulConfig S).hasFDerivAt)).congr_fderiv ?_
  ext v i k; simp [relEqMapFDeriv_apply, bcHessianLin_apply]; ring

theorem relEqMapFDeriv_apply_tangent {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q v : PlanarConfig n}
    (hq : IsNormalizedBalancedConfig S m q) (hv : v ∈ tangentNormalized S m q) :
    relEqMapFDeriv S m q v = bcHessianLin S m q v := by
  rw [relEqMapFDeriv_apply, newtonianGrad_eq_neg_smul_matMulConfig hS hm hq,
    Dynamics.massInner_neg_left, Dynamics.massInner_smul_left, hv.2, mul_zero, neg_zero,
    zero_smul, add_zero]

theorem ker_relEqMapFDeriv_eq_ker_bcHessianLin {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosDef) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q : PlanarConfig n}
    (hq : IsNormalizedBalancedConfig S m q) :
    LinearMap.ker (relEqMapFDeriv S m q : PlanarConfig n →ₗ[ℝ] PlanarConfig n) =
      LinearMap.ker (bcHessianLin S m q : PlanarConfig n →ₗ[ℝ] PlanarConfig n) := by
  have hn := two_le_of_mem_normalizedConfigSet hm hq.mem_normalizedConfigSet
  have hM := Dynamics.totalMass_ne_zero (by omega) hm
  have hU := Dynamics.newtonianPotential_pos hm hn hq.isCollisionFree
  ext u; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]; constructor
  · intro hu; have hu0 : relEqMapFDeriv S m q u = 0 := hu
    obtain ⟨uT, huT, hu_eq⟩ := eq_tangent_add_constraint hm hq.mem_normalizedConfigSet u
    set c := Dynamics.barycenter m u; set t := Dynamics.massInner m (matMulConfig S q) u
    have h_exp : relEqMapFDeriv S m q u = bcHessianLin S m q uT +
        constConfig (Dynamics.newtonianPotential m q • S.toEuclideanLin c) +
        (2 * t * Dynamics.newtonianPotential m q) • matMulConfig S q := by
      rw [hu_eq, map_add, map_add, relEqMapFDeriv_apply_tangent hS hm hq huT,
        relEqMapFDeriv_apply, bcHessianLin_constConfig, massInner_newtonianGrad_constConfig,
        zero_smul, add_zero, map_smul (relEqMapFDeriv S m q) t q, relEqMapFDeriv_apply,
        bcHessianLin_self hS hm hq, Dynamics.massInner_newtonianGrad_self m hq.isCollisionFree]
      ext i k; simp only [Pi.add_apply, PiLp.add_apply, Pi.smul_apply, PiLp.smul_apply,
        smul_eq_mul]; ring
    rw [h_exp] at hu
    have huT_orth : ∀ w ∈ normalConstraintSubmodule q,
        Dynamics.massInner m (bcHessianLin S m q uT) w = 0 := fun w hw ↦ by
      rw [← bcHessianBilin_apply]; exact bcHessianBilin_tangent_constraint_eq_zero hS hm hq huT hw
    have h_inner_c := congr_arg (Dynamics.massInner m · (constConfig c)) hu
    rw [Dynamics.massInner_zero_left, Dynamics.massInner_add_left, Dynamics.massInner_add_left,
      huT_orth _ (constConfig_mem_normalConstraintSubmodule q c), zero_add,
      Dynamics.massInner_smul_left, massInner_matMulConfig_constConfig S hM hq.barycenter_eq_zero c,
      mul_zero, add_zero] at h_inner_c
    have hc0 : c = 0 := by
      by_contra hc_ne
      have h_c_eq : Dynamics.newtonianPotential m q * Dynamics.totalMass m *
          ⟪c, S.toEuclideanLin c⟫_ℝ = 0 := by
        rw [← h_inner_c]; simp only [Dynamics.massInner_def, constConfig_apply,
          real_inner_smul_left, ← Finset.sum_mul, Dynamics.totalMass_def]
        rw [real_inner_comm (S.toEuclideanLin c) c]; ring
      have hSc : 0 < ⟪c, S.toEuclideanLin c⟫_ℝ := by
        simpa [Dynamics.matNormSq_def, Dynamics.matInner_def] using Dynamics.matNormSq_pos hS hc_ne
      exact (mul_pos (mul_pos hU (Dynamics.totalMass_pos (by omega) hm)) hSc).ne' h_c_eq
    have h_inner_q := congr_arg (Dynamics.massInner m · q) hu
    rw [Dynamics.massInner_zero_left, Dynamics.massInner_add_left, Dynamics.massInner_add_left,
      huT_orth _ (self_mem_normalConstraintSubmodule q), zero_add, hc0, map_zero, smul_zero,
      constConfig_zero, Dynamics.massInner_zero_left, zero_add, Dynamics.massInner_smul_left,
      massInner_matMulConfig_self, hq.matInertiaOrigin_eq_one, mul_one] at h_inner_q
    have ht0 : t = 0 := by
      rcases mul_eq_zero.mp h_inner_q with ht2 | hU0
      · linarith
      · exact absurd hU0 hU.ne'
    have hu_mem : u ∈ tangentNormalized S m q := by
      rwa [hu_eq, hc0, ht0, constConfig_zero, zero_smul, add_zero, add_zero]
    rw [← relEqMapFDeriv_apply_tangent hS hm hq hu_mem]; exact hu0
  · intro hu; rw [relEqMapFDeriv_apply_tangent hS hm hq
      (ker_bcHessianLin_le_tangentNormalized hS hm hq (by simpa using hu)), hu]

theorem relEqMapFDeriv_isInvertible_iff_bcHessianLin {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosDef) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q : PlanarConfig n}
    (hq : IsNormalizedBalancedConfig S m q) :
    (relEqMapFDeriv S m q).IsInvertible ↔ (bcHessianLin S m q).IsInvertible := by
  rw [isInvertible_iff_ker_eq_bot, isInvertible_iff_ker_eq_bot,
    ker_relEqMapFDeriv_eq_ker_bcHessianLin hS hm hq]

end RelEqFDeriv

/-! ### Central configuration quotient, non-degeneracy, slice, and restricted problem -/

section QuotientAndNondegeneracy

private lemma diagMat2_diag_toEuclideanLin (σ : ℝ) (v : PlanarVec) :
    (diagMat2 σ σ).toEuclideanLin v = σ • v := by ext i; fin_cases i <;> simp

private lemma matMulConfig_diagMat2_diag {n : ℕ} (σ : ℝ) (q : PlanarConfig n) :
    matMulConfig (diagMat2 σ σ) q = σ • q := by
  ext i k; simp [diagMat2_diag_toEuclideanLin]

private lemma rotConfig_sum_smul {n : ℕ} (m : Fin n → ℝ) (q : PlanarConfig n) :
    ∑ i, m i • rotConfig q i = rot90 (∑ i, m i • q i) := by
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [rotConfig_apply, map_smul]

theorem rotConfig_mem_tangentNormalized {n : ℕ} {σ : ℝ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q : PlanarConfig n} (hq : q ∈ normalizedConfigSet m (diagMat2 σ σ)) :
    rotConfig q ∈ tangentNormalized (diagMat2 σ σ) m q := by
  have hn := two_le_of_mem_normalizedConfigSet hm hq
  have hM := Dynamics.totalMass_ne_zero (by omega) hm
  have hsum_q := (Dynamics.barycenter_eq_zero_iff hM).mp (mem_normalizedConfigSet_iff.mp hq).2.1
  refine ⟨by rw [rotConfig_sum_smul, hsum_q, map_zero], ?_⟩
  rw [matMulConfig_diagMat2_diag, Dynamics.massInner_smul_left, Dynamics.massInner_comm,
    massInner_rotConfig_self, mul_zero]

theorem rotConfig_ne_zero_of_normalized {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} {m : Fin n → ℝ}
    {q : PlanarConfig n} (hq : q ∈ normalizedConfigSet m S) : rotConfig q ≠ 0 := by
  intro h0
  have hq0 : q = 0 := rotConfig_inj (h0.trans (by ext i k; simp [rotConfig_apply]))
  have hI := (mem_normalizedConfigSet_iff.mp hq).2.2
  rw [hq0, matInertiaOrigin_eq_dynamics, Dynamics.matInertiaOrigin_zero] at hI; exact zero_ne_one hI

theorem bcHessianLin_rotConfig_eq_zero {n : ℕ} {σ : ℝ} (hσ : 0 < σ) {m : Fin n → ℝ}
    (hm : ∀ i, 0 < m i) {q : PlanarConfig n} (hq : IsNormalizedBalancedConfig (diagMat2 σ σ) m q) :
    bcHessianLin (diagMat2 σ σ) m q (rotConfig q) = 0 := by
  have hS : (diagMat2 σ σ).PosDef := (diagMat2_posDef_iff σ σ).mpr ⟨hσ, hσ⟩
  have hgrad := newtonianGrad_eq_neg_smul_matMulConfig hS hm hq
  rw [bcHessianLin_apply, newtonianGradFDeriv_rotConfig m hq.isCollisionFree, hgrad,
    matMulConfig_diagMat2_diag, matMulConfig_diagMat2_diag, ← neg_smul, rotConfig_smul,
    rotConfig_smul, neg_smul, neg_add_cancel]

theorem rotConfig_mem_ker_bcHessianLin {n : ℕ} {σ : ℝ} (hσ : 0 < σ) {m : Fin n → ℝ}
    (hm : ∀ i, 0 < m i) {q : PlanarConfig n}
    (hq : IsNormalizedBalancedConfig (diagMat2 σ σ) m q) :
    rotConfig q ∈
      LinearMap.ker (bcHessianLin (diagMat2 σ σ) m q : PlanarConfig n →ₗ[ℝ] PlanarConfig n) :=
  LinearMap.mem_ker.mpr (bcHessianLin_rotConfig_eq_zero hσ hm hq)

/-- One-dimensional rotational orbit tangent subspace $T_q(\mathrm{O}(2) \cdot q) \subset
T_q \mathcal{N}(m, \sigma I_2)$. -/
noncomputable def rotOrbitSubmodule {n : ℕ} (σ : ℝ) (m : Fin n → ℝ) (q : PlanarConfig n) :
    Submodule ℝ (tangentNormalized (diagMat2 σ σ) m q) :=
  Submodule.comap (tangentNormalized (diagMat2 σ σ) m q).subtype (ℝ ∙ rotConfig q)

lemma rotOrbitSubmodule_def {n : ℕ} (σ : ℝ) (m : Fin n → ℝ) (q : PlanarConfig n) :
    rotOrbitSubmodule σ m q =
      Submodule.comap (tangentNormalized (diagMat2 σ σ) m q).subtype (ℝ ∙ rotConfig q) := by rfl
lemma mem_rotOrbitSubmodule_iff {n : ℕ} (σ : ℝ) (m : Fin n → ℝ) (q : PlanarConfig n)
    (v : tangentNormalized (diagMat2 σ σ) m q) :
    v ∈ rotOrbitSubmodule σ m q ↔ ∃ c : ℝ, c • rotConfig q = v.1 := by
  simp [rotOrbitSubmodule_def, Submodule.mem_span_singleton]
theorem rotOrbitSubmodule_eq_span {n : ℕ} {σ : ℝ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q : PlanarConfig n} (hq : q ∈ normalizedConfigSet m (diagMat2 σ σ)) :
    rotOrbitSubmodule σ m q = ℝ ∙ ⟨rotConfig q, rotConfig_mem_tangentNormalized hm hq⟩ := by
  ext v; simp only [mem_rotOrbitSubmodule_iff, Submodule.mem_span_singleton, Subtype.ext_iff]; rfl
theorem finrank_rotOrbitSubmodule {n : ℕ} {σ : ℝ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q : PlanarConfig n} (hq : q ∈ normalizedConfigSet m (diagMat2 σ σ)) :
    Module.finrank ℝ (rotOrbitSubmodule σ m q) = 1 := by
  rw [rotOrbitSubmodule_eq_span hm hq]
  exact finrank_span_singleton
    (fun h ↦ rotConfig_ne_zero_of_normalized hq (congr_arg Subtype.val h))

theorem rotOrbitSubmodule_le_ker_tangentHessianBilin {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q : PlanarConfig n}
    (hq : IsNormalizedBalancedConfig (diagMat2 σ σ) m q) :
    rotOrbitSubmodule σ m q ≤ LinearMap.ker (tangentHessianBilin (diagMat2 σ σ) m q) := by
  have hS : (diagMat2 σ σ).PosDef := (diagMat2_posDef_iff σ σ).mpr ⟨hσ, hσ⟩
  intro v hv; obtain ⟨c, hc⟩ := (mem_rotOrbitSubmodule_iff σ m q v).mp hv
  rw [mem_ker_tangentHessianBilin_iff hS hm hq, ← hc]
  exact Submodule.smul_mem _ c (rotConfig_mem_ker_bcHessianLin hσ hm hq)

/-- Quotient Hessian $\widehat{\mathbf{H}}([\widetilde{q}])$ on
$T_{\widetilde{q}} \mathcal{N}(m, \sigma I_2) / T_{\widetilde{q}}(\mathrm{O}(2) \cdot
\widetilde{q})$. -/
noncomputable def ccQuotHessianBilin {n : ℕ} (σ : ℝ) (m : Fin n → ℝ) (q : PlanarConfig n) :
    (tangentNormalized (diagMat2 σ σ) m q ⧸ rotOrbitSubmodule σ m q) →ₗ[ℝ]
      (tangentNormalized (diagMat2 σ σ) m q ⧸ rotOrbitSubmodule σ m q) →ₗ[ℝ] ℝ :=
  @dite _ (rotOrbitSubmodule σ m q ≤ LinearMap.ker (tangentHessianBilin (diagMat2 σ σ) m q))
    (Classical.propDecidable _)
    (fun h ↦ (tangentHessianBilin (diagMat2 σ σ) m q).liftQ₂
      (rotOrbitSubmodule σ m q) (rotOrbitSubmodule σ m q) h
      ((tangentHessianBilin_isSymm (diagMat2_isSymm σ σ) m q).isRefl.ker_flip ▸ h))
    (fun _ ↦ 0)

theorem ccQuotHessianBilin_mk {n : ℕ} {σ : ℝ} (hσ : 0 < σ) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q : PlanarConfig n} (hq : IsNormalizedBalancedConfig (diagMat2 σ σ) m q)
    (u v : tangentNormalized (diagMat2 σ σ) m q) :
    ccQuotHessianBilin σ m q (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) =
      tangentHessianBilin (diagMat2 σ σ) m q u v := by
  classical
  have h := rotOrbitSubmodule_le_ker_tangentHessianBilin hσ hm hq
  simp only [ccQuotHessianBilin]; split_ifs with h'
  · exact LinearMap.liftQ₂_mk _ _ _ _
  · exact absurd h h'

theorem ccQuotHessianBilin_isSymm {n : ℕ} (σ : ℝ) (m : Fin n → ℝ) (q : PlanarConfig n) :
    (ccQuotHessianBilin σ m q).IsSymm := by
  classical
  constructor; intro x y
  induction x using Submodule.Quotient.induction_on with | _ u =>
  induction y using Submodule.Quotient.induction_on with | _ v =>
  rw [ccQuotHessianBilin]; split_ifs with h
  · simp only [LinearMap.liftQ₂_mk]
    exact (tangentHessianBilin_isSymm (diagMat2_isSymm σ σ) m q).eq u v
  · simp

private lemma ker_ccQuotHessianBilin_chain {n : ℕ} {σ : ℝ} (hσ : 0 < σ) {m : Fin n → ℝ}
    (hm : ∀ i, 0 < m i) {q : PlanarConfig n} (hq : IsNormalizedBalancedConfig (diagMat2 σ σ) m q) :
    ((ccQuotHessianBilin σ m q).Nondegenerate ↔ LinearMap.ker (ccQuotHessianBilin σ m q) = ⊥) ∧
    (LinearMap.ker (ccQuotHessianBilin σ m q) = ⊥ ↔
      LinearMap.ker (bcHessianLin (diagMat2 σ σ) m q : PlanarConfig n →ₗ[ℝ] PlanarConfig n) =
        ℝ ∙ rotConfig q) ∧
    (LinearMap.ker (bcHessianLin (diagMat2 σ σ) m q : PlanarConfig n →ₗ[ℝ] PlanarConfig n) =
        ℝ ∙ rotConfig q ↔
      Module.finrank ℝ (LinearMap.range
        (bcHessianEuclidLin (diagMat2 σ σ) m q : PlanarConfig n →ₗ[ℝ] PlanarConfig n)) =
        2 * n - 1) := by
  have hS : (diagMat2 σ σ).PosDef := (diagMat2_posDef_iff σ σ).mpr ⟨hσ, hσ⟩
  have hn := two_le_of_mem_normalizedConfigSet hm hq.mem_normalizedConfigSet
  have hnd : (ccQuotHessianBilin σ m q).Nondegenerate ↔
      LinearMap.ker (ccQuotHessianBilin σ m q) = ⊥ := by
    rw [(ccQuotHessianBilin_isSymm σ m q).isRefl.nondegenerate_iff_separatingLeft,
      LinearMap.separatingLeft_iff_ker_eq_bot]
  have hquot : LinearMap.ker (ccQuotHessianBilin σ m q) = ⊥ ↔
      LinearMap.ker (tangentHessianBilin (diagMat2 σ σ) m q) = rotOrbitSubmodule σ m q := by
    rw [Submodule.eq_bot_iff]; constructor
    · intro hker
      refine le_antisymm (fun u hu ↦ ?_) (rotOrbitSubmodule_le_ker_tangentHessianBilin hσ hm hq)
      have hq0 : Submodule.Quotient.mk u ∈ LinearMap.ker (ccQuotHessianBilin σ m q) := by
        rw [LinearMap.mem_ker]; ext v
        change ccQuotHessianBilin σ m q (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) = 0
        rw [ccQuotHessianBilin_mk hσ hm hq]
        simpa only [LinearMap.zero_apply] using LinearMap.ext_iff.mp (LinearMap.mem_ker.mp hu) v
      exact (Submodule.Quotient.mk_eq_zero _).mp (hker _ hq0)
    · intro hker x hx
      induction x using Submodule.Quotient.induction_on with | _ u =>
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      rw [← hker, LinearMap.mem_ker]; ext v; rw [← ccQuotHessianBilin_mk hσ hm hq]
      exact LinearMap.ext_iff.mp (LinearMap.mem_ker.mp hx) (Submodule.Quotient.mk v)
  have htan : LinearMap.ker (tangentHessianBilin (diagMat2 σ σ) m q) = rotOrbitSubmodule σ m q ↔
      LinearMap.ker (bcHessianLin (diagMat2 σ σ) m q : PlanarConfig n →ₗ[ℝ] PlanarConfig n) =
        ℝ ∙ rotConfig q := by
    have hmap : Submodule.map (tangentNormalized (diagMat2 σ σ) m q).subtype
        (rotOrbitSubmodule σ m q) = ℝ ∙ rotConfig q := by
      rw [rotOrbitSubmodule_eq_span hm hq.mem_normalizedConfigSet, Submodule.map_span,
        Set.image_singleton]; rfl
    rw [← ker_tangentHessianBilin_eq hS hm hq]
    exact ⟨fun h ↦ by rw [h, hmap], fun h ↦ Submodule.map_injective_of_injective
      (tangentNormalized (diagMat2 σ σ) m q).injective_subtype (h.trans hmap.symm)⟩
  have hrank :
      LinearMap.ker (bcHessianLin (diagMat2 σ σ) m q : PlanarConfig n →ₗ[ℝ] PlanarConfig n) =
        ℝ ∙ rotConfig q ↔ Module.finrank ℝ (LinearMap.range
          (bcHessianEuclidLin (diagMat2 σ σ) m q : PlanarConfig n →ₗ[ℝ] PlanarConfig n)) =
          2 * n - 1 := by
    have hle : ℝ ∙ rotConfig q ≤
        LinearMap.ker (bcHessianLin (diagMat2 σ σ) m q : PlanarConfig n →ₗ[ℝ] PlanarConfig n) :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (rotConfig_mem_ker_bcHessianLin hσ hm hq))
    have hfr_rot : Module.finrank ℝ (ℝ ∙ rotConfig q) = 1 :=
      finrank_span_singleton (rotConfig_ne_zero_of_normalized hq.mem_normalizedConfigSet)
    rw [finrank_range_bcHessianEuclidLin_eq hS hm hq,
      ← finrank_ker_bcHessianLin_eq_finrank_ker_tangentHessianBilin hS hm hq]
    refine ⟨fun h ↦ by rw [h, hfr_rot], fun hr ↦ ?_⟩
    have hker_le : Module.finrank ℝ (LinearMap.ker
        (bcHessianLin (diagMat2 σ σ) m q : PlanarConfig n →ₗ[ℝ] PlanarConfig n)) ≤ 2 * n :=
      (Submodule.finrank_le _).trans_eq finrank_planarConfig
    exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
  exact ⟨hnd, hquot.trans htan, hrank⟩

/-- Non-degeneracy of `ccQuotHessianBilin` coincides with having a $1$-dimensional rotational
kernel `ℝ ∙ rotConfig q` and rank `2 * n - 1` for `bcHessianEuclidLin`. -/
theorem ker_ccQuotHessianBilin_eq_bot_iff {n : ℕ} {σ : ℝ} (hσ : 0 < σ) {m : Fin n → ℝ}
    (hm : ∀ i, 0 < m i) {q : PlanarConfig n} (hq : IsNormalizedBalancedConfig (diagMat2 σ σ) m q) :
    (ccQuotHessianBilin σ m q).Nondegenerate ↔ LinearMap.ker (ccQuotHessianBilin σ m q) = ⊥ ∧
      LinearMap.ker (bcHessianLin (diagMat2 σ σ) m q : PlanarConfig n →ₗ[ℝ] PlanarConfig n) =
        ℝ ∙ rotConfig q ∧ Module.finrank ℝ (LinearMap.range (bcHessianEuclidLin
          (diagMat2 σ σ) m q : PlanarConfig n →ₗ[ℝ] PlanarConfig n)) = 2 * n - 1 := by
  obtain ⟨h1, h2, h3⟩ := ker_ccQuotHessianBilin_chain hσ hm hq
  exact ⟨fun h ↦ ⟨h1.mp h, h2.mp (h1.mp h), h3.mp (h2.mp (h1.mp h))⟩, fun ⟨h, _, _⟩ ↦ h1.mpr h⟩

theorem ccQuotHessianBilin_nondegenerate_iff_finrank_range {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q : PlanarConfig n}
    (hq : IsNormalizedBalancedConfig (diagMat2 σ σ) m q) :
    (ccQuotHessianBilin σ m q).Nondegenerate ↔ Module.finrank ℝ (LinearMap.range
      (bcHessianEuclidLin (diagMat2 σ σ) m q : PlanarConfig n →ₗ[ℝ] PlanarConfig n)) =
      2 * n - 1 := by
  obtain ⟨h1, h2, h3⟩ := ker_ccQuotHessianBilin_chain hσ hm hq; exact h1.trans (h2.trans h3)

/-- Non-degeneracy of a normalized $\mathrm{diag}(\sigma_x, \sigma_y)$-balanced configuration. -/
def IsNondegenerateNormalizedBC {n : ℕ} (σx σy : ℝ) (m : Fin n → ℝ) (q : PlanarConfig n) : Prop :=
  IsNormalizedBalancedConfig (diagMat2 σx σy) m q ∧
    (σx = σy → (ccQuotHessianBilin σx m q).Nondegenerate) ∧
    (σx ≠ σy → (tangentHessianBilin (diagMat2 σx σy) m q).Nondegenerate)

lemma isNondegenerateNormalizedBC_def {n : ℕ} (σx σy : ℝ) (m : Fin n → ℝ) (q : PlanarConfig n) :
    IsNondegenerateNormalizedBC σx σy m q = (IsNormalizedBalancedConfig (diagMat2 σx σy) m q ∧
      (σx = σy → (ccQuotHessianBilin σx m q).Nondegenerate) ∧
      (σx ≠ σy → (tangentHessianBilin (diagMat2 σx σy) m q).Nondegenerate)) := by rfl
lemma isNondegenerateNormalizedBC_iff {n : ℕ} {σx σy : ℝ} {m : Fin n → ℝ} {q : PlanarConfig n} :
    IsNondegenerateNormalizedBC σx σy m q ↔ IsNormalizedBalancedConfig (diagMat2 σx σy) m q ∧
      (σx = σy → (ccQuotHessianBilin σx m q).Nondegenerate) ∧
      (σx ≠ σy → (tangentHessianBilin (diagMat2 σx σy) m q).Nondegenerate) := Iff.rfl

/-- Non-degeneracy of a (possibly unnormalized) $\mathrm{diag}(\sigma_x, \sigma_y)$-balanced
configuration via its normalized representative. -/
def IsNondegenerateBC {n : ℕ} (σx σy : ℝ) (m : Fin n → ℝ) (q : PlanarConfig n) : Prop :=
  IsBalancedConfig (diagMat2 σx σy) m q ∧
    IsNondegenerateNormalizedBC σx σy m (normalizeConfig (diagMat2 σx σy) m q)

lemma isNondegenerateBC_def {n : ℕ} (σx σy : ℝ) (m : Fin n → ℝ) (q : PlanarConfig n) :
    IsNondegenerateBC σx σy m q = (IsBalancedConfig (diagMat2 σx σy) m q ∧
      IsNondegenerateNormalizedBC σx σy m (normalizeConfig (diagMat2 σx σy) m q)) := by rfl
lemma normalizeConfig_eq_self_of_mem_normalizedConfigSet {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    {m : Fin n → ℝ} {q : PlanarConfig n} (hq : q ∈ normalizedConfigSet m S) :
    normalizeConfig S m q = q := by
  obtain ⟨_, hbar, hI⟩ := mem_normalizedConfigSet_iff.mp hq
  rw [normalizeConfig_def, ← Dynamics.matInertiaOrigin_eq_matInertia_of_barycenter_eq_zero S hbar,
    ← matInertiaOrigin_eq_dynamics, hI, Real.sqrt_one, inv_one, one_smul]; ext i k; simp [hbar]
theorem IsNormalizedBalancedConfig.isNondegenerateBC_iff {n : ℕ} {σx σy : ℝ} {m : Fin n → ℝ}
    {q : PlanarConfig n} (hq : IsNormalizedBalancedConfig (diagMat2 σx σy) m q) :
    IsNondegenerateBC σx σy m q ↔ IsNondegenerateNormalizedBC σx σy m q := by
  rw [isNondegenerateBC_def, normalizeConfig_eq_self_of_mem_normalizedConfigSet
    hq.mem_normalizedConfigSet]; exact and_iff_right hq.isBalancedConfig

/-- Moczurad–Zgliczynski rank criterion for normalized central configurations ($\sigma_x =
\sigma_y$): non-degeneracy holds iff the Euclidean Hessian has rank $2n - 1$. -/
theorem rem_moczurad_cc {n : ℕ} {σ : ℝ} (hσ : 0 < σ) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q : PlanarConfig n} (hq : IsNormalizedBalancedConfig (diagMat2 σ σ) m q) :
    IsNondegenerateNormalizedBC σ σ m q ↔ Module.finrank ℝ (LinearMap.range
      (bcHessianEuclidLin (diagMat2 σ σ) m q : PlanarConfig n →ₗ[ℝ] PlanarConfig n)) =
      2 * n - 1 := by
  rw [isNondegenerateNormalizedBC_iff, ccQuotHessianBilin_nondegenerate_iff_finrank_range hσ hm hq]
  exact ⟨fun ⟨_, h1, _⟩ ↦ h1 rfl, fun hrank ↦ ⟨hq, fun _ ↦ hrank, fun hne ↦ absurd rfl hne⟩⟩

theorem rem_moczurad_cc_lin {n : ℕ} {σ : ℝ} (hσ : 0 < σ) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q : PlanarConfig n} (hq : IsNormalizedBalancedConfig (diagMat2 σ σ) m q) :
    IsNondegenerateNormalizedBC σ σ m q ↔ Module.finrank ℝ (LinearMap.range
      (bcHessianLin (diagMat2 σ σ) m q : PlanarConfig n →ₗ[ℝ] PlanarConfig n)) = 2 * n - 1 := by
  rw [rem_moczurad_cc hσ hm hq, finrank_range_bcHessianEuclidLin_eq_bcHessianLin _ hm]

theorem ker_bcHessianLin_eq_rot_of_nondegenerate {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q : PlanarConfig n}
    (hq : IsNormalizedBalancedConfig (diagMat2 σ σ) m q)
    (hnd : IsNondegenerateNormalizedBC σ σ m q) :
    LinearMap.ker (bcHessianLin (diagMat2 σ σ) m q : PlanarConfig n →ₗ[ℝ] PlanarConfig n) =
      ℝ ∙ rotConfig q := ((ker_ccQuotHessianBilin_eq_bot_iff hσ hm hq).mp (hnd.2.1 rfl)).2.1

/-- Moczurad–Zgliczynski full-rank criterion for anisotropic normalized balanced configurations
($\sigma_x \ne \sigma_y$): non-degeneracy holds iff the Euclidean Hessian has full rank $2n$. -/
theorem rem_moczurad_bc {n : ℕ} {σx σy : ℝ} (hσx : 0 < σx) (hσy : 0 < σy) (hne : σx ≠ σy)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q : PlanarConfig n}
    (hq : IsNormalizedBalancedConfig (diagMat2 σx σy) m q) :
    IsNondegenerateNormalizedBC σx σy m q ↔ Module.finrank ℝ (LinearMap.range
      (bcHessianEuclidLin (diagMat2 σx σy) m q : PlanarConfig n →ₗ[ℝ] PlanarConfig n)) = 2 * n := by
  have hS : (diagMat2 σx σy).PosDef := (diagMat2_posDef_iff σx σy).mpr ⟨hσx, hσy⟩
  rw [isNondegenerateNormalizedBC_iff, finrank_range_bcHessianEuclidLin_eq hS hm hq,
    tangentHessianBilin_nondegenerate_iff_ker_eq_bot (diagMat2_isSymm σx σy)]
  have hle : Module.finrank ℝ
      (LinearMap.ker (tangentHessianBilin (diagMat2 σx σy) m q)) ≤ 2 * n := by
    rw [← finrank_ker_bcHessianLin_eq_finrank_ker_tangentHessianBilin hS hm hq]
    exact (Submodule.finrank_le _).trans_eq finrank_planarConfig
  rw [← Submodule.finrank_eq_zero (R := ℝ)]
  refine ⟨fun ⟨_, _, h2⟩ ↦ by have := h2 hne; omega,
    fun h0 ↦ ⟨hq, fun heq ↦ absurd heq hne, fun _ ↦ by omega⟩⟩

theorem rem_moczurad_bc_lin {n : ℕ} {σx σy : ℝ} (hσx : 0 < σx) (hσy : 0 < σy) (hne : σx ≠ σy)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q : PlanarConfig n}
    (hq : IsNormalizedBalancedConfig (diagMat2 σx σy) m q) :
    IsNondegenerateNormalizedBC σx σy m q ↔ Module.finrank ℝ (LinearMap.range
      (bcHessianLin (diagMat2 σx σy) m q : PlanarConfig n →ₗ[ℝ] PlanarConfig n)) = 2 * n := by
  rw [rem_moczurad_bc hσx hσy hne hm hq, finrank_range_bcHessianEuclidLin_eq_bcHessianLin _ hm]

theorem bcHessianLin_isInvertible_of_nondegenerate {n : ℕ} {σx σy : ℝ} (hσx : 0 < σx)
    (hσy : 0 < σy) (hne : σx ≠ σy) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q : PlanarConfig n}
    (hnd : IsNondegenerateNormalizedBC σx σy m q) :
    (bcHessianLin (diagMat2 σx σy) m q).IsInvertible := by
  rw [isInvertible_iff_finrank_range_eq, finrank_planarConfig]
  exact (rem_moczurad_bc_lin hσx hσy hne hm hnd.1).mp hnd

theorem relEqMapFDeriv_isInvertible_of_nondegenerate {n : ℕ} {σx σy : ℝ} (hσx : 0 < σx)
    (hσy : 0 < σy) (hne : σx ≠ σy) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q : PlanarConfig n}
    (hnd : IsNondegenerateNormalizedBC σx σy m q) :
    (relEqMapFDeriv (diagMat2 σx σy) m q).IsInvertible := by
  have hS : (diagMat2 σx σy).PosDef := (diagMat2_posDef_iff σx σy).mpr ⟨hσx, hσy⟩
  rw [relEqMapFDeriv_isInvertible_iff_bcHessianLin hS hm hnd.1]
  exact bcHessianLin_isInvertible_of_nondegenerate hσx hσy hne hm hnd

/-! ### Orthogonal slice operators for $\mathrm{SO}(2)$ reduction -/

/-- Orthogonal slice submodule $(J q_0)^{\perp_M} = \{ u \mid \langle J q_0, u \rangle_M = 0 \}$
transverse to the rotational orbit through $q_0$. -/
noncomputable def rotSliceSubmodule {n : ℕ} (m : Fin n → ℝ) (q₀ : PlanarConfig n) :
    Submodule ℝ (PlanarConfig n) where
  carrier := {u | Dynamics.massInner m (rotConfig q₀) u = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, Dynamics.massInner_add_right] at hu hv ⊢; rw [hu, hv, add_zero]
  smul_mem' c {u} hu := by
    simp only [Set.mem_ofPred_eq, Dynamics.massInner_smul_right] at hu ⊢; rw [hu, mul_zero]

lemma rotSliceSubmodule_def {n : ℕ} (m : Fin n → ℝ) (q₀ : PlanarConfig n) :
    (rotSliceSubmodule m q₀ : Set (PlanarConfig n)) =
      {u | Dynamics.massInner m (rotConfig q₀) u = 0} := by rfl
lemma mem_rotSliceSubmodule_iff {n : ℕ} {m : Fin n → ℝ} {q₀ u : PlanarConfig n} :
    u ∈ rotSliceSubmodule m q₀ ↔ Dynamics.massInner m (rotConfig q₀) u = 0 := Iff.rfl
theorem massNormSq_rotConfig_pos {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} {m : Fin n → ℝ}
    (hm : ∀ i, 0 < m i) {q₀ : PlanarConfig n} (hq₀ : q₀ ∈ normalizedConfigSet m S) :
    0 < Dynamics.massNormSq m (rotConfig q₀) :=
  (Dynamics.massNormSq_pos_iff hm).mpr (rotConfig_ne_zero_of_normalized hq₀)

/-- Mass-orthogonal projection onto `rotSliceSubmodule m q₀` along `ℝ ∙ rotConfig q₀`. -/
noncomputable def rotSliceProj {n : ℕ} (m : Fin n → ℝ) (q₀ : PlanarConfig n) :
    PlanarConfig n →L[ℝ] rotSliceSubmodule m q₀ :=
  @dite _ (Dynamics.massNormSq m (rotConfig q₀) ≠ 0) (Classical.propDecidable _)
    (fun h ↦ ContinuousLinearMap.codRestrict (ContinuousLinearMap.id ℝ (PlanarConfig n) -
        (Dynamics.massNormSq m (rotConfig q₀))⁻¹ •
          (Dynamics.massInnerSL m (rotConfig q₀)).smulRight (rotConfig q₀))
      (rotSliceSubmodule m q₀) fun u ↦ by
        rw [mem_rotSliceSubmodule_iff, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply, Dynamics.massInnerSL_apply,
          Dynamics.massInner_sub_right, Dynamics.massInner_smul_right,
          Dynamics.massInner_smul_right, ← Dynamics.massNormSq_def, mul_left_comm,
          inv_mul_cancel₀ h, mul_one, sub_self])
    (fun _ ↦ 0)

theorem rotSliceProj_coe_of_ne_zero {n : ℕ} {m : Fin n → ℝ} {q₀ : PlanarConfig n}
    (hnorm : Dynamics.massNormSq m (rotConfig q₀) ≠ 0) (u : PlanarConfig n) :
    (rotSliceProj m q₀ u : PlanarConfig n) = u - (Dynamics.massInner m (rotConfig q₀) u /
      Dynamics.massNormSq m (rotConfig q₀)) • rotConfig q₀ := by
  classical
  simp only [rotSliceProj]; split_ifs
  simp only [ContinuousLinearMap.coe_codRestrict_apply, sub_apply, ContinuousLinearMap.id_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, Dynamics.massInnerSL_apply, smul_smul,
    mul_comm, div_eq_mul_inv]

theorem rotSliceProj_apply_self_mem {n : ℕ} {m : Fin n → ℝ} {q₀ : PlanarConfig n}
    (hnorm : Dynamics.massNormSq m (rotConfig q₀) ≠ 0) {u : PlanarConfig n}
    (hu : u ∈ rotSliceSubmodule m q₀) : rotSliceProj m q₀ u = ⟨u, hu⟩ := by
  ext i k; rw [rotSliceProj_coe_of_ne_zero hnorm, hu, zero_div, zero_smul, sub_zero]

theorem rotSliceProj_eq_zero_iff {n : ℕ} {m : Fin n → ℝ} {q₀ : PlanarConfig n}
    (hnorm : Dynamics.massNormSq m (rotConfig q₀) ≠ 0) (u : PlanarConfig n) :
    rotSliceProj m q₀ u = 0 ↔ u ∈ ℝ ∙ rotConfig q₀ := by
  rw [← Subtype.coe_inj, Submodule.coe_zero, rotSliceProj_coe_of_ne_zero hnorm, sub_eq_zero,
    Submodule.mem_span_singleton]
  exact ⟨fun h ↦ ⟨_, h.symm⟩, fun ⟨c, hc⟩ ↦ by rw [← hc, Dynamics.massInner_smul_right,
    ← Dynamics.massNormSq_def, mul_div_cancel_right₀ _ hnorm]⟩

private lemma rotSliceProj_comp_isInvertible_of_ker {n : ℕ} {m : Fin n → ℝ}
    {q₀ : PlanarConfig n} (hnorm : Dynamics.massNormSq m (rotConfig q₀) ≠ 0)
    (L : PlanarConfig n →L[ℝ] PlanarConfig n)
    (horth : ∀ u : rotSliceSubmodule m q₀, Dynamics.massInner m (rotConfig q₀) (L u.1) = 0)
    (hker_eq : LinearMap.ker (L : PlanarConfig n →ₗ[ℝ] PlanarConfig n) = ℝ ∙ rotConfig q₀) :
    ((rotSliceProj m q₀).comp (L.comp (rotSliceSubmodule m q₀).subtypeL)).IsInvertible := by
  rw [isInvertible_iff_ker_eq_bot, Submodule.eq_bot_iff]; intro u hu
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, rotSliceProj_eq_zero_iff hnorm] at hu
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu
  have horth_u := horth u
  rw [← hc, Dynamics.massInner_smul_right, ← Dynamics.massNormSq_def] at horth_u
  have hc0 : c = 0 := (mul_eq_zero.mp horth_u).resolve_right hnorm
  have hker : u.1 ∈ LinearMap.ker (L : PlanarConfig n →ₗ[ℝ] PlanarConfig n) := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← hc, hc0, zero_smul]
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp (hker_eq ▸ hker)
  have hu_slice := u.2
  rw [mem_rotSliceSubmodule_iff, ← hd, Dynamics.massInner_smul_right,
    ← Dynamics.massNormSq_def] at hu_slice
  exact Subtype.ext (by
    have hd0 : d = 0 := (mul_eq_zero.mp hu_slice).resolve_right hnorm; simpa [hd0] using hd.symm)

private lemma massInner_rotConfig_bcHessianLin {n : ℕ} {σ : ℝ} (hσ : 0 < σ) {m : Fin n → ℝ}
    (hm : ∀ i, 0 < m i) {q₀ : PlanarConfig n}
    (hq₀ : IsNormalizedBalancedConfig (diagMat2 σ σ) m q₀) (u : PlanarConfig n) :
    Dynamics.massInner m (rotConfig q₀) (bcHessianLin (diagMat2 σ σ) m q₀ u) = 0 := by
  rw [Dynamics.massInner_comm, ← bcHessianBilin_apply, bcHessianBilin_symm (diagMat2_isSymm σ σ),
    bcHessianBilin_apply, bcHessianLin_rotConfig_eq_zero hσ hm hq₀, Dynamics.massInner_zero_left]

/-- Invertibility of the slice-projected Hessian `rotSliceProj ∘ bcHessianLin ∘ subtypeL` for a
non-degenerate normalized central configuration ($\sigma_x = \sigma_y$). -/
theorem rotSliceProj_bcHessianLin_isInvertible_of_nondegenerate {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q₀ : PlanarConfig n}
    (hq₀ : IsNormalizedBalancedConfig (diagMat2 σ σ) m q₀)
    (hnd : IsNondegenerateNormalizedBC σ σ m q₀) : ((rotSliceProj m q₀).comp
      ((bcHessianLin (diagMat2 σ σ) m q₀).comp (rotSliceSubmodule m q₀).subtypeL)).IsInvertible :=
  rotSliceProj_comp_isInvertible_of_ker
    (massNormSq_rotConfig_pos hm hq₀.mem_normalizedConfigSet).ne'
    (bcHessianLin (diagMat2 σ σ) m q₀) (fun u ↦ massInner_rotConfig_bcHessianLin hσ hm hq₀ u.1)
    (ker_bcHessianLin_eq_rot_of_nondegenerate hσ hm hq₀ hnd)

/-- Invertibility of the slice-projected relative equilibrium Jacobian
`rotSliceProj ∘ relEqMapFDeriv ∘ subtypeL` for a non-degenerate normalized central configuration
($\sigma_x = \sigma_y$). -/
theorem rotSliceProj_relEqMapFDeriv_isInvertible_of_nondegenerate {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q₀ : PlanarConfig n}
    (hq₀ : IsNormalizedBalancedConfig (diagMat2 σ σ) m q₀)
    (hnd : IsNondegenerateNormalizedBC σ σ m q₀) : ((rotSliceProj m q₀).comp
      ((relEqMapFDeriv (diagMat2 σ σ) m q₀).comp
        (rotSliceSubmodule m q₀).subtypeL)).IsInvertible := by
  have hS : (diagMat2 σ σ).PosDef := (diagMat2_posDef_iff σ σ).mpr ⟨hσ, hσ⟩
  refine rotSliceProj_comp_isInvertible_of_ker
    (massNormSq_rotConfig_pos hm hq₀.mem_normalizedConfigSet).ne'
    (relEqMapFDeriv (diagMat2 σ σ) m q₀) (fun u ↦ ?_)
    ((ker_relEqMapFDeriv_eq_ker_bcHessianLin hS hm hq₀).trans
      (ker_bcHessianLin_eq_rot_of_nondegenerate hσ hm hq₀ hnd))
  rw [relEqMapFDeriv_apply, Dynamics.massInner_add_right, Dynamics.massInner_smul_right,
    massInner_rotConfig_bcHessianLin hσ hm hq₀ u.1, matMulConfig_diagMat2_diag,
    Dynamics.massInner_smul_right, massInner_rotConfig_self, mul_zero, mul_zero, add_zero]

/-! ### Restricted (n+1)-body balanced configurations and non-degeneracy -/

/-- A position `qNext : PlanarVec` avoids all primaries `q j` and is a critical point of the
restricted $(n+1)$-body potential $V_{\mathbf{S}n}(m, q, \cdot)$. -/
def IsRestrictedBC {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) (qNext : PlanarVec) : Prop :=
  (∀ j, q j ≠ qNext) ∧ restrictedGrad S m q qNext = 0

lemma isRestrictedBC_def {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) (qNext : PlanarVec) :
    IsRestrictedBC S m q qNext = ((∀ j, q j ≠ qNext) ∧ restrictedGrad S m q qNext = 0) := by rfl
lemma isRestrictedBC_iff {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} {m : Fin n → ℝ}
    {q : PlanarConfig n} {qNext : PlanarVec} :
    IsRestrictedBC S m q qNext ↔ (∀ j, q j ≠ qNext) ∧ restrictedGrad S m q qNext = 0 := Iff.rfl
lemma IsRestrictedBC.sep {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} {m : Fin n → ℝ}
    {q : PlanarConfig n} {qNext : PlanarVec} (h : IsRestrictedBC S m q qNext) :
    ∀ j, q j ≠ qNext := h.1
lemma IsRestrictedBC.restrictedGrad_eq_zero {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    {m : Fin n → ℝ} {q : PlanarConfig n} {qNext : PlanarVec} (h : IsRestrictedBC S m q qNext) :
    restrictedGrad S m q qNext = 0 := h.2

theorem isRestrictedBC_iff_fderiv_eq_zero {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm)
    (m : Fin n → ℝ) (q : PlanarConfig n) (qNext : PlanarVec) : IsRestrictedBC S m q qNext ↔
      (∀ j, q j ≠ qNext) ∧ fderiv ℝ (restrictedPotential S m q) qNext = 0 := by
  rw [isRestrictedBC_iff]; refine and_congr_right fun hsep ↦ ?_
  rw [(hasGradientAt_restrictedPotential hS m q hsep).fderiv]
  exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ by
    have h0 := congr_arg (· (restrictedGrad S m q qNext)) h; simpa [inner_self_eq_zero] using h0⟩

/-- A restricted balanced configuration `qNext` is non-degenerate if the $2 \times 2$ Hessian
$D^2_{q_{n+1}} V_{\mathbf{S}n}(m, q, q_{n+1})$ has full rank $2$. -/
def IsNondegenerateRestrictedBC {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) (qNext : PlanarVec) : Prop := IsRestrictedBC S m q qNext ∧
  Module.finrank ℝ
    (LinearMap.range (restrictedHessianLin S m q qNext : PlanarVec →ₗ[ℝ] PlanarVec)) = 2

lemma isNondegenerateRestrictedBC_def {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) (qNext : PlanarVec) : IsNondegenerateRestrictedBC S m q qNext =
      (IsRestrictedBC S m q qNext ∧ Module.finrank ℝ (LinearMap.range
        (restrictedHessianLin S m q qNext : PlanarVec →ₗ[ℝ] PlanarVec)) = 2) := by rfl
lemma isNondegenerateRestrictedBC_iff {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} {m : Fin n → ℝ}
    {q : PlanarConfig n} {qNext : PlanarVec} : IsNondegenerateRestrictedBC S m q qNext ↔
      IsRestrictedBC S m q qNext ∧ Module.finrank ℝ (LinearMap.range
        (restrictedHessianLin S m q qNext : PlanarVec →ₗ[ℝ] PlanarVec)) = 2 := Iff.rfl

theorem isNondegenerateRestrictedBC_iff_isInvertible {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ)
    (m : Fin n → ℝ) (q : PlanarConfig n) (qNext : PlanarVec) :
    IsNondegenerateRestrictedBC S m q qNext ↔
      IsRestrictedBC S m q qNext ∧ (restrictedHessianLin S m q qNext).IsInvertible := by
  rw [isNondegenerateRestrictedBC_iff, isInvertible_iff_finrank_range_eq,
    finrank_euclideanSpace_fin]

theorem isNondegenerateRestrictedBC_iff_ker_eq_bot {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ)
    (m : Fin n → ℝ) (q : PlanarConfig n) (qNext : PlanarVec) :
    IsNondegenerateRestrictedBC S m q qNext ↔ IsRestrictedBC S m q qNext ∧
      LinearMap.ker (restrictedHessianLin S m q qNext : PlanarVec →ₗ[ℝ] PlanarVec) = ⊥ := by
  rw [isNondegenerateRestrictedBC_iff_isInvertible, isInvertible_iff_ker_eq_bot]

end QuotientAndNondegeneracy

end Papers.arxiv_2207_04413
