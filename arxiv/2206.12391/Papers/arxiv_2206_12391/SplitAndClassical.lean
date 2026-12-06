module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Bilbao, Michele Ducceschi, Fabiana
   Zama, "Explicit Exactly Energy-conserving Methods for Hamiltonian Systems", arXiv:2206.12391,
   https://arxiv.org/abs/2206.12391. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12391.Hamiltonian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Störmer–Verlet, Marazzato et al. Free-Flight, and Split-Potential Explicit Schemes

This module formalizes Sections 3.1, 3.2, 3.4, and 3.5 (Remarks 1–2) of Stefan Bilbao, Michele
Ducceschi, and Fabiana Zama, *Explicit Exactly Energy-conserving Methods for Hamiltonian Systems*
(`arXiv:2206.12391v1`), over finite-dimensional real Euclidean spaces `EuclideanSpace ℝ ι`:

1. **Störmer–Verlet integration (Section 3.1, eqs. (18)–(19))**:
   first-step initialization `svInitCoord1`, two-step update `IsStormerVerletStep`, infinite and
   finite-horizon trajectories, discrete time-reversibility (`i ↦ i.rev`), exact discrete energy
   conservation under linear conditions (Section 3.5 Remark 1), and `O(k⁴)` local truncation
   error for `C⁴` solutions of `M q̈ = -∇V(q)`.
2. **Explicit energy-conserving scheme of Marazzato et al. (Section 3.2,
   eqs. (20)–(22))**: piecewise-linear free-flight path
   `freeFlightTrajectory`, interleaved update `IsMarazzatoStep`, exact numerical energy
   conservation via the fundamental theorem of calculus for Bochner interval integrals, and an
   explicit counterexample on `EuclideanSpace ℝ (Fin 2)` showing that the conserved numerical
   energy can be strictly negative even when `V ≥ 0` (Remark 8 of Marazzato et al.).
3. **Split-potential quadratised scheme (Section 3.4, eqs. (34)–(40))**:
   three-equation interleaved scheme `IsSplitQuadStep`, equivalence with the rank-1 perturbed
   linear system `Aⁿ q^{n+1} = bⁿ`, closed-form Sherman–Morrison explicit update, exact discrete
   split-energy conservation, quadratic lower bound via completing the square, sharp conditional
   stability condition `k² λ_max(M⁻¹/² K M⁻ᵀ/²) ≤ 4` (repairing the missing square root in
   eq. (40)), and spectral momentum bounds.
4. **Remarks on linear conditions and generalized splitting (Section 3.5, Remarks 1–2)**:
   exact reduction of the split scheme with `V' = 0` to Störmer–Verlet together with equality of
   their conserved energies, and energy conservation / stability under arbitrary decompositions
   `K = K₀ + K'`.

## Main declarations

* `svInitCoord1`, `IsStormerVerletStep`, `IsStormerVerletTrajectory`,
  `IsStormerVerletFiniteTrajectory`, `isStormerVerletStep_symm`,
  `isStormerVerletTrajectory_rev`, `stormerVerletLinearEnergy`,
  `stormerVerletLinearEnergy_step_eq`, `stormerVerlet_local_truncation_bound`.
* `freeFlightTrajectory`, `IsMarazzatoStep`, `marazzatoEnergy`, `marazzatoEnergy_step_eq`,
  `exists_marazzatoEnergy_neg_of_nonneg`.
* `IsSplitQuadStep`, `splitExplicitAlpha`, `splitExplicitBeta`, `splitExplicitMatrix`,
  `splitExplicitRhs`, `splitExplicitNextCoord`, `isSplitQuadStep_iff_linearSystem`,
  `isSplitQuadStep_splitExplicitNext`, `splitDiscreteEnergy`, `splitDiscreteEnergy_step_eq`,
  `half_inner_stiffness_ge`, `splitStabilityMatrix`, `splitDiscreteEnergy_ge_quadForm`,
  `splitStabilityMatrix_posSemidef_of_rayleigh_bound`, `rayleigh_bound_of_sqrt_inv_maxEigenvalue`,
  `splitDiscreteEnergy_nonneg_of_rayleigh_bound`, `norm_momentum_le_along_splitQuadStep`.
* `isSplitQuadStep_zero_iff_isStormerVerlet`,
  `splitDiscreteEnergy_zero_eq_stormerVerletLinearEnergy`,
  `generalizedSplitting_potential_eq`, `generalizedSplitting_step_conserved`.

## Source correspondence

All declarations below reside in `namespace Papers.arxiv_2206_12391`:

* Section 3.1 (eqs. (18), (19)): `svInitCoord1`,
  `IsStormerVerletStep`, `IsStormerVerletTrajectory`, `IsStormerVerletFiniteTrajectory`,
  `isStormerVerletStep_symm`, `isStormerVerletTrajectory_rev`,
  `stormerVerlet_local_truncation_bound`.
* Section 3.2 (eqs. (20), (21), (22)):
  `freeFlightTrajectory`, `IsMarazzatoStep`, `marazzatoEnergy`, `marazzatoEnergy_step_eq`,
  `exists_marazzatoEnergy_neg_of_nonneg`.
* Section 3.4 (eqs. (34), (37), (40)):
  `IsSplitQuadStep`, `splitExplicitAlpha`, `splitExplicitBeta`, `splitExplicitMatrix`,
  `splitExplicitRhs`, `splitExplicitNextCoord`, `isSplitQuadStep_iff_linearSystem`,
  `isSplitQuadStep_splitExplicitNext`, `splitDiscreteEnergy`, `splitDiscreteEnergy_step_eq`,
  `half_inner_stiffness_ge`, `splitStabilityMatrix`, `splitDiscreteEnergy_ge_quadForm`,
  `splitStabilityMatrix_posSemidef_of_rayleigh_bound`, `rayleigh_bound_of_sqrt_inv_maxEigenvalue`,
  `splitDiscreteEnergy_nonneg_of_rayleigh_bound`, `norm_momentum_le_along_splitQuadStep`.
* Section 3.5 (Remarks 1–2): `stormerVerletLinearEnergy`,
  `stormerVerletLinearEnergy_step_eq`, `isSplitQuadStep_zero_iff_isStormerVerlet`,
  `splitDiscreteEnergy_zero_eq_stormerVerletLinearEnergy`,
  `generalizedSplitting_potential_eq`, `generalizedSplitting_step_conserved`.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2206_12391

section Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_eq_dot (A : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = dotProduct u.ofLp (A *ᵥ v.ofLp) := by
  change ⟪WithLp.toLp 2 u.ofLp, A.toEuclideanLin (WithLp.toLp 2 v.ofLp)⟫_ℝ = _
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_toLp, Matrix.toLin'_apply,
    RCLike.inner_apply', RCLike.conj_to_real, dotProduct]

private lemma isSymm_inv {M : Matrix ι ι ℝ} (hM : M.IsSymm) : M⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hM.eq]

private lemma inner_toEuclideanLin_symm {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪A.toEuclideanLin u, v⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dot, real_inner_comm, inner_toEuclideanLin_eq_dot,
    Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hA.eq, dotProduct_comm]

private lemma toEuclideanLin_inv_apply {M : Matrix ι ι ℝ} (hM : IsUnit M)
    (v : EuclideanSpace ℝ ι) : M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  ext i; change (M *ᵥ (M⁻¹ *ᵥ v.ofLp)) i = v.ofLp i
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]

private lemma inv_toEuclideanLin_apply {M : Matrix ι ι ℝ} (hM : IsUnit M)
    (v : EuclideanSpace ℝ ι) : M⁻¹.toEuclideanLin (M.toEuclideanLin v) = v := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  ext i; change (M⁻¹ *ᵥ (M *ᵥ v.ofLp)) i = v.ofLp i
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]

private lemma toEuclideanLin_one_apply (w : EuclideanSpace ℝ ι) :
    (1 : Matrix ι ι ℝ).toEuclideanLin w = w := by
  ext i; change ((1 : Matrix ι ι ℝ) *ᵥ w.ofLp) i = w.ofLp i; rw [Matrix.one_mulVec]

private lemma vecMulVec_toEuclideanLin_apply (u v w : EuclideanSpace ℝ ι) :
    (Matrix.vecMulVec u.ofLp v.ofLp).toEuclideanLin w = ⟪v, w⟫_ℝ • u := by
  ext i
  change ((Matrix.vecMulVec u.ofLp v.ofLp) *ᵥ w.ofLp) i = (⟪v, w⟫_ℝ • u).ofLp i
  rw [Matrix.vecMulVec_mulVec]
  have hdot : dotProduct v.ofLp w.ofLp = ⟪v, w⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [hdot]; simp [mul_comm]

omit [DecidableEq ι] in
private lemma dotProduct_conj_symm {B K : Matrix ι ι ℝ} (hB : B.IsSymm) (x : ι → ℝ) :
    dotProduct x ((B * K * B) *ᵥ x) = dotProduct (B *ᵥ x) (K *ᵥ (B *ᵥ x)) := by
  calc dotProduct x ((B * K * B) *ᵥ x)
      = dotProduct x (B *ᵥ ((K * B) *ᵥ x)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    _ = dotProduct (x ᵥ* B) (K *ᵥ (B *ᵥ x)) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]
    _ = dotProduct (B *ᵥ x) (K *ᵥ (B *ᵥ x)) := by
        rw [← Matrix.mulVec_transpose, hB.eq]

private lemma dotProduct_inv_self_eq {M : Matrix ι ι ℝ} (hM : M.PosDef) (x : ι → ℝ) :
    dotProduct x (M⁻¹ *ᵥ x) = dotProduct (M⁻¹ *ᵥ x) (M *ᵥ (M⁻¹ *ᵥ x)) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMy : M *ᵥ (M⁻¹ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  calc dotProduct x (M⁻¹ *ᵥ x)
      = dotProduct (M *ᵥ (M⁻¹ *ᵥ x)) (M⁻¹ *ᵥ x) := by rw [hMy]
    _ = dotProduct (M⁻¹ *ᵥ x) (M *ᵥ (M⁻¹ *ᵥ x)) := dotProduct_comm _ _

private lemma taylorWithinEval_three_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ → E) (t y : ℝ) :
    taylorWithinEval q 3 Set.univ t y =
      q t + (y - t) • deriv q t + ((y - t) ^ 2 / 2) • deriv (deriv q) t +
        ((y - t) ^ 3 / 6) • iteratedDeriv 3 q t := by
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
    iteratedDeriv_succ, iteratedDeriv_zero, Nat.factorial_zero, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat, zero_add, one_mul, inv_one,
    pow_one]
  have h3 : (((2 + 1 : ℝ) * 2)⁻¹ * (y - t) ^ (2 + 1)) = (y - t) ^ 3 / 6 := by ring
  rw [h3]; module

end Helpers

/-! ### 1. Störmer–Verlet Integration (Section 3.1) -/

section StormerVerlet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Second-order Taylor initialization `q¹ = q⁰ + k M⁻¹ p⁰` for Störmer–Verlet
(eq. (19)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def svInitCoord1 (M : Matrix ι ι ℝ) (k : ℝ) (q₀ p₀ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  q₀ + k • M⁻¹.toEuclideanLin p₀

theorem svInitCoord1_def (M : Matrix ι ι ℝ) (k : ℝ) (q₀ p₀ : EuclideanSpace ℝ ι) :
    svInitCoord1 M k q₀ p₀ = q₀ + k • M⁻¹.toEuclideanLin p₀ := rfl

@[simp] theorem svInitCoord1_zero_step (M : Matrix ι ι ℝ) (q₀ p₀ : EuclideanSpace ℝ ι) :
    svInitCoord1 M 0 q₀ p₀ = q₀ := by simp [svInitCoord1_def]

/-- Two-step Störmer–Verlet update `q^{n+1} = 2 qⁿ - q^{n-1} - k² M⁻¹ ∇V(qⁿ)`
(eq. (18)). -/
@[expose, nolint defsWithUnderscore]
def IsStormerVerletStep (M : Matrix ι ι ℝ) (V : EuclideanSpace ℝ ι → ℝ) (k : ℝ)
    (qPrev qCur qNext : EuclideanSpace ℝ ι) : Prop :=
  qNext = (2 : ℝ) • qCur - qPrev - (k ^ 2) • M⁻¹.toEuclideanLin (gradient V qCur)

theorem isStormerVerletStep_def (M : Matrix ι ι ℝ) (V : EuclideanSpace ℝ ι → ℝ) (k : ℝ)
    (qPrev qCur qNext : EuclideanSpace ℝ ι) :
    IsStormerVerletStep M V k qPrev qCur qNext =
      (qNext = (2 : ℝ) • qCur - qPrev - (k ^ 2) • M⁻¹.toEuclideanLin (gradient V qCur)) := rfl

@[simp] theorem isStormerVerletStep_iff (M : Matrix ι ι ℝ) (V : EuclideanSpace ℝ ι → ℝ) (k : ℝ)
    (qPrev qCur qNext : EuclideanSpace ℝ ι) :
    IsStormerVerletStep M V k qPrev qCur qNext ↔
      qNext = (2 : ℝ) • qCur - qPrev - (k ^ 2) • M⁻¹.toEuclideanLin (gradient V qCur) := Iff.rfl

/-- Symmetry of a single Störmer–Verlet step under swapping `qPrev` and `qNext`. -/
theorem isStormerVerletStep_symm (M : Matrix ι ι ℝ) (V : EuclideanSpace ℝ ι → ℝ) (k : ℝ)
    (qPrev qCur qNext : EuclideanSpace ℝ ι) :
    IsStormerVerletStep M V k qPrev qCur qNext ↔
      IsStormerVerletStep M V k qNext qCur qPrev := by
  simp only [isStormerVerletStep_iff]
  constructor <;> intro h <;> rw [h] <;> abel

/-- Infinite-horizon Störmer–Verlet trajectory on `ℕ`. -/
@[expose, nolint defsWithUnderscore]
def IsStormerVerletTrajectory (M : Matrix ι ι ℝ) (V : EuclideanSpace ℝ ι → ℝ) (k : ℝ)
    (q : ℕ → EuclideanSpace ℝ ι) : Prop :=
  ∀ n : ℕ, IsStormerVerletStep M V k (q n) (q (n + 1)) (q (n + 2))

theorem isStormerVerletTrajectory_def (M : Matrix ι ι ℝ) (V : EuclideanSpace ℝ ι → ℝ) (k : ℝ)
    (q : ℕ → EuclideanSpace ℝ ι) :
    IsStormerVerletTrajectory M V k q =
      (∀ n : ℕ, IsStormerVerletStep M V k (q n) (q (n + 1)) (q (n + 2))) := rfl

@[simp] theorem isStormerVerletTrajectory_iff (M : Matrix ι ι ℝ) (V : EuclideanSpace ℝ ι → ℝ)
    (k : ℝ) (q : ℕ → EuclideanSpace ℝ ι) :
    IsStormerVerletTrajectory M V k q ↔
      ∀ n : ℕ, IsStormerVerletStep M V k (q n) (q (n + 1)) (q (n + 2)) := Iff.rfl

/-- Finite-horizon Störmer–Verlet trajectory on `Fin (N + 2)`. -/
@[expose, nolint defsWithUnderscore]
def IsStormerVerletFiniteTrajectory (M : Matrix ι ι ℝ) (V : EuclideanSpace ℝ ι → ℝ) (k : ℝ)
    {N : ℕ} (q : Fin (N + 2) → EuclideanSpace ℝ ι) : Prop :=
  ∀ n : Fin N, IsStormerVerletStep M V k
    (q ⟨n.1, by omega⟩) (q ⟨n.1 + 1, by omega⟩) (q ⟨n.1 + 2, by omega⟩)

theorem isStormerVerletFiniteTrajectory_def (M : Matrix ι ι ℝ) (V : EuclideanSpace ℝ ι → ℝ)
    (k : ℝ) {N : ℕ} (q : Fin (N + 2) → EuclideanSpace ℝ ι) :
    IsStormerVerletFiniteTrajectory M V k q =
      (∀ n : Fin N, IsStormerVerletStep M V k
        (q ⟨n.1, by omega⟩) (q ⟨n.1 + 1, by omega⟩) (q ⟨n.1 + 2, by omega⟩)) := rfl

@[simp] theorem isStormerVerletFiniteTrajectory_iff (M : Matrix ι ι ℝ)
    (V : EuclideanSpace ℝ ι → ℝ) (k : ℝ) {N : ℕ} (q : Fin (N + 2) → EuclideanSpace ℝ ι) :
    IsStormerVerletFiniteTrajectory M V k q ↔
      ∀ n : Fin N, IsStormerVerletStep M V k
        (q ⟨n.1, by omega⟩) (q ⟨n.1 + 1, by omega⟩) (q ⟨n.1 + 2, by omega⟩) := Iff.rfl

/-- Discrete time-reversibility of Störmer–Verlet: reversing a finite trajectory `i ↦ q i.rev`
preserves the Störmer–Verlet recurrence. -/
theorem isStormerVerletTrajectory_rev (M : Matrix ι ι ℝ) (V : EuclideanSpace ℝ ι → ℝ) (k : ℝ)
    {N : ℕ} {q : Fin (N + 2) → EuclideanSpace ℝ ι}
    (hq : IsStormerVerletFiniteTrajectory M V k q) :
    IsStormerVerletFiniteTrajectory M V k (fun i ↦ q i.rev) := by
  intro n
  dsimp only
  let m : Fin N := ⟨N - 1 - n.1, by omega⟩
  have h0 : (⟨n.1, by omega⟩ : Fin (N + 2)).rev = ⟨m.1 + 2, by omega⟩ := by ext; simp [m]; omega
  have h1 : (⟨n.1 + 1, by omega⟩ : Fin (N + 2)).rev = ⟨m.1 + 1, by omega⟩ := by
    ext; simp [m]; omega
  have h2 : (⟨n.1 + 2, by omega⟩ : Fin (N + 2)).rev = ⟨m.1, by omega⟩ := by ext; simp [m]; omega
  rw [h0, h1, h2]
  exact (isStormerVerletStep_symm M V k _ _ _).mp (hq m)

/-- Conserved discrete energy of Störmer–Verlet under linear conditions
`V(q) = (1 / 2) ⟪q, K q⟫_ℝ` (Section 3.5 Remark 1). -/
@[expose, nolint defsWithUnderscore]
noncomputable def stormerVerletLinearEnergy (M K : Matrix ι ι ℝ) (k : ℝ)
    (qPrev qCur : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ⟪(1 / k) • (qCur - qPrev), M.toEuclideanLin ((1 / k) • (qCur - qPrev))⟫_ℝ +
    (1 / 2 : ℝ) * ⟪qCur, K.toEuclideanLin qPrev⟫_ℝ

theorem stormerVerletLinearEnergy_def (M K : Matrix ι ι ℝ) (k : ℝ)
    (qPrev qCur : EuclideanSpace ℝ ι) :
    stormerVerletLinearEnergy M K k qPrev qCur =
      (1 / 2 : ℝ) * ⟪(1 / k) • (qCur - qPrev), M.toEuclideanLin ((1 / k) • (qCur - qPrev))⟫_ℝ +
        (1 / 2 : ℝ) * ⟪qCur, K.toEuclideanLin qPrev⟫_ℝ := rfl

/-- Exact energy conservation of Störmer–Verlet for linear systems `V = stiffnessEnergy K`
when `M` and `K` are symmetric, `IsUnit M`, and `k ≠ 0` (Section 3.5 Remark 1). -/
theorem stormerVerletLinearEnergy_step_eq {M K : Matrix ι ι ℝ} (hM_symm : M.IsSymm)
    (hK_symm : K.IsSymm) (hM_unit : IsUnit M) {k : ℝ} (hk : k ≠ 0)
    {qPrev qCur qNext : EuclideanSpace ℝ ι}
    (hStep : IsStormerVerletStep M (stiffnessEnergy K) k qPrev qCur qNext) :
    stormerVerletLinearEnergy M K k qCur qNext = stormerVerletLinearEnergy M K k qPrev qCur := by
  let v₁ : EuclideanSpace ℝ ι := (1 / k) • (qCur - qPrev)
  let v₂ : EuclideanSpace ℝ ι := (1 / k) • (qNext - qCur)
  have hstep' : qNext =
      (2 : ℝ) • qCur - qPrev - (k ^ 2) • M⁻¹.toEuclideanLin (K.toEuclideanLin qCur) := by
    rw [isStormerVerletStep_iff, gradient_stiffnessEnergy hK_symm] at hStep; exact hStep
  have hv_sum : v₂ + v₁ = (1 / k) • (qNext - qPrev) := by
    simp only [v₂, v₁, ← smul_add]; congr 1; abel
  have hv_diff : v₂ - v₁ = (-k) • M⁻¹.toEuclideanLin (K.toEuclideanLin qCur) := by
    have hqdiff : (qNext - qCur) - (qCur - qPrev) =
        (-(k ^ 2)) • M⁻¹.toEuclideanLin (K.toEuclideanLin qCur) := by rw [hstep']; module
    calc v₂ - v₁ = (1 / k) • ((qNext - qCur) - (qCur - qPrev)) := by
          simp only [v₂, v₁, ← smul_sub]
      _ = (1 / k) • ((-(k ^ 2)) • M⁻¹.toEuclideanLin (K.toEuclideanLin qCur)) := by rw [hqdiff]
      _ = (-k) • M⁻¹.toEuclideanLin (K.toEuclideanLin qCur) := by
          rw [smul_smul]; congr 1; field_simp [hk]
  have hkin_diff :
      ⟪v₂, M.toEuclideanLin v₂⟫_ℝ - ⟪v₁, M.toEuclideanLin v₁⟫_ℝ =
        ⟪v₂ + v₁, M.toEuclideanLin (v₂ - v₁)⟫_ℝ := by
    rw [map_sub, inner_add_left, inner_sub_right, inner_sub_right,
      inner_toEuclideanLin_symm hM_symm v₂ v₁, real_inner_comm (M.toEuclideanLin v₂) v₁]
    ring
  have hkin_eval :
      ⟪v₂ + v₁, M.toEuclideanLin (v₂ - v₁)⟫_ℝ =
        -(⟪qNext, K.toEuclideanLin qCur⟫_ℝ - ⟪qCur, K.toEuclideanLin qPrev⟫_ℝ) := by
    rw [hv_sum, hv_diff, map_smul, toEuclideanLin_inv_apply hM_unit,
      real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      inner_toEuclideanLin_symm hK_symm qPrev qCur, real_inner_comm (K.toEuclideanLin qPrev) qCur]
    have hk_cancel : (1 / k) * -k = -1 := by field_simp [hk]
    rw [← mul_assoc, hk_cancel]; ring
  rw [stormerVerletLinearEnergy_def, stormerVerletLinearEnergy_def]
  change (1 / 2 : ℝ) * ⟪v₂, M.toEuclideanLin v₂⟫_ℝ +
        (1 / 2 : ℝ) * ⟪qNext, K.toEuclideanLin qCur⟫_ℝ =
      (1 / 2 : ℝ) * ⟪v₁, M.toEuclideanLin v₁⟫_ℝ +
        (1 / 2 : ℝ) * ⟪qCur, K.toEuclideanLin qPrev⟫_ℝ
  linarith [hkin_diff, hkin_eval]

/-- Local truncation error `O(k⁴)` of the Störmer–Verlet residual along any `C⁴` solution of
`M q̈(t) = -∇V(q(t))` (`IsUnit M`), establishing second-order consistency in `k`. -/
theorem stormerVerlet_local_truncation_bound {M : Matrix ι ι ℝ} (hM : IsUnit M)
    (V : EuclideanSpace ℝ ι → ℝ) {q : ℝ → EuclideanSpace ℝ ι} (hq : ContDiff ℝ 4 q)
    (heq : ∀ s : ℝ, M.toEuclideanLin (deriv (deriv q) s) = -gradient V (q s))
    (t R : ℝ) (hR : 0 < R) :
    ∃ C ≥ 0, ∀ k : ℝ, |k| ≤ R →
      ‖q (t + k) - (2 : ℝ) • q t + q (t - k) +
          (k ^ 2) • M⁻¹.toEuclideanLin (gradient V (q t))‖ ≤ C * k ^ 4 := by
  have hcont4 : Continuous (iteratedDeriv 4 q) := hq.continuous_iteratedDeriv 4 le_rfl
  obtain ⟨M₄, hM₄⟩ := (isCompact_Icc (a := t - R) (b := t + R)).exists_bound_of_continuousOn
    hcont4.continuousOn
  let C₄ : ℝ := max M₄ 0
  have hC₄_nonneg : 0 ≤ C₄ := le_max_right M₄ 0
  refine ⟨C₄ / 3, by positivity, fun k hk ↦ ?_⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · have hzero : q (t + 0) - (2 : ℝ) • q t + q (t - 0) +
        (0 ^ 2 : ℝ) • M⁻¹.toEuclideanLin (gradient V (q t)) = 0 := by
      simp only [add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_smul]
      module
    rw [hzero, norm_zero]; simp
  have hpoly_sum :
      taylorWithinEval q 3 Set.univ t (t + k) + taylorWithinEval q 3 Set.univ t (t - k) =
        (2 : ℝ) • q t + (k ^ 2) • deriv (deriv q) t := by
    rw [taylorWithinEval_three_univ, taylorWithinEval_three_univ,
      add_sub_cancel_left, sub_sub_cancel_left]
    have hsq : (-k) ^ 2 / 2 = k ^ 2 / 2 := by ring
    have hcu : (-k) ^ 3 / 6 = -(k ^ 3 / 6) := by ring
    rw [hsq, hcu]; module
  have hddq : deriv (deriv q) t = -M⁻¹.toEuclideanLin (gradient V (q t)) := by
    rw [← inv_toEuclideanLin_apply hM (deriv (deriv q) t), heq t, map_neg]
  have hres_eq :
      q (t + k) - (2 : ℝ) • q t + q (t - k) + (k ^ 2) • M⁻¹.toEuclideanLin (gradient V (q t)) =
        (q (t + k) - taylorWithinEval q 3 Set.univ t (t + k)) +
          (q (t - k) - taylorWithinEval q 3 Set.univ t (t - k)) := by
    have hsum' :
        taylorWithinEval q 3 Set.univ t (t + k) + taylorWithinEval q 3 Set.univ t (t - k) =
          (2 : ℝ) • q t - (k ^ 2) • M⁻¹.toEuclideanLin (gradient V (q t)) := by
      rw [hpoly_sum, hddq, smul_neg, ← sub_eq_add_neg]
    calc q (t + k) - (2 : ℝ) • q t + q (t - k) +
            (k ^ 2) • M⁻¹.toEuclideanLin (gradient V (q t))
        = (q (t + k) + q (t - k)) -
            ((2 : ℝ) • q t - (k ^ 2) • M⁻¹.toEuclideanLin (gradient V (q t))) := by module
      _ = (q (t + k) + q (t - k)) -
            (taylorWithinEval q 3 Set.univ t (t + k) +
              taylorWithinEval q 3 Set.univ t (t - k)) := by rw [hsum']
      _ = (q (t + k) - taylorWithinEval q 3 Set.univ t (t + k)) +
            (q (t - k) - taylorWithinEval q 3 Set.univ t (t - k)) := by module
  have hbound_pt : ∀ y : ℝ, |y - t| ≤ R →
      ‖q y - taylorWithinEval q 3 Set.univ t y‖ ≤ C₄ * |y - t| ^ 4 / 6 := by
    intro y hy
    rcases lt_trichotomy t y with hty | rfl | hyt
    · have hrem := taylor_mean_remainder_bound (n := 3) (C := C₄)
        (hq.contDiffOn) (Set.right_mem_Icc.mpr hty.le) fun s hs ↦ ?_
      · have hIcc_eq : taylorWithinEval q 3 (Set.Icc t y) t y =
            taylorWithinEval q 3 Set.univ t y := by
          simp only [taylor_within_apply, iteratedDerivWithin_univ]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm4 : (m : WithTop ℕ∞) ≤ 4 := by
            have := Nat.le_of_lt_succ (Finset.mem_range.1 hm)
            exact_mod_cast (by omega : m ≤ 4)
          rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hty)
            (hq.contDiffAt.of_le hm4) (Set.left_mem_Icc.mpr hty.le)]
        have hfact3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
        have habs_sub : y - t = |y - t| := (abs_of_pos (sub_pos.mpr hty)).symm
        rw [hIcc_eq, habs_sub, hfact3] at hrem
        simpa using hrem
      · rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hty) hq.contDiffAt hs]
        have hs_mem : s ∈ Set.Icc (t - R) (t + R) := by
          rw [abs_le] at hy
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact (hM₄ s hs_mem).trans (le_max_left M₄ 0)
    · simp
    · let qNeg : ℝ → EuclideanSpace ℝ ι := fun s ↦ q (-s)
      have hqNeg : ContDiff ℝ 4 qNeg := hq.comp contDiff_neg
      have hrem := taylor_mean_remainder_bound (n := 3) (C := C₄)
        (hqNeg.contDiffOn) (Set.right_mem_Icc.mpr (neg_lt_neg hyt).le) fun s hs ↦ ?_
      · have hIcc_eq : taylorWithinEval qNeg 3 (Set.Icc (-t) (-y)) (-t) (-y) =
            taylorWithinEval q 3 Set.univ t y := by
          simp only [taylor_within_apply, iteratedDerivWithin_univ]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm4 : (m : WithTop ℕ∞) ≤ 4 := by
            have := Nat.le_of_lt_succ (Finset.mem_range.1 hm)
            exact_mod_cast (by omega : m ≤ 4)
          rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (neg_lt_neg hyt))
            (hqNeg.contDiffAt.of_le hm4) (Set.left_mem_Icc.mpr (neg_lt_neg hyt).le)]
          dsimp only [qNeg]
          rw [iteratedDeriv_comp_neg m q (-t), neg_neg]
          have hsub : (-y - -t) = -(y - t) := by ring
          rw [hsub, neg_eq_neg_one_mul (y - t), mul_pow, smul_smul]
          congr 1
          calc ((m.factorial : ℝ)⁻¹ * ((-1 : ℝ) ^ m * (y - t) ^ m)) * (-1 : ℝ) ^ m
              = (m.factorial : ℝ)⁻¹ * (((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * (y - t) ^ m) := by ring
            _ = (m.factorial : ℝ)⁻¹ * (1 * (y - t) ^ m) := by
                rw [← mul_pow]; norm_num
            _ = (m.factorial : ℝ)⁻¹ * (y - t) ^ m := by ring
        have hfact3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
        have hsub_pos : (-y - -t) = |y - t| := by rw [abs_of_neg (sub_neg.mpr hyt)]; ring
        rw [hIcc_eq, hsub_pos, hfact3] at hrem
        simpa [qNeg] using hrem
      · rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (neg_lt_neg hyt))
          hqNeg.contDiffAt hs]
        dsimp only [qNeg]
        rw [iteratedDeriv_comp_neg 4 q s, norm_smul]
        norm_num
        have hs_mem : -s ∈ Set.Icc (t - R) (t + R) := by
          rw [abs_le] at hy
          exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
        exact (hM₄ (-s) hs_mem).trans (le_max_left M₄ 0)
  have h1 := hbound_pt (t + k) (by simpa [add_sub_cancel_left] using hk)
  have h2 := hbound_pt (t - k) (by simpa [sub_sub_cancel_left] using hk)
  simp only [add_sub_cancel_left, sub_sub_cancel_left, abs_neg] at h1 h2
  rw [hres_eq]
  calc ‖(q (t + k) - taylorWithinEval q 3 Set.univ t (t + k)) +
          (q (t - k) - taylorWithinEval q 3 Set.univ t (t - k))‖
      ≤ ‖q (t + k) - taylorWithinEval q 3 Set.univ t (t + k)‖ +
          ‖q (t - k) - taylorWithinEval q 3 Set.univ t (t - k)‖ := norm_add_le _ _
    _ ≤ C₄ * |k| ^ 4 / 6 + C₄ * |k| ^ 4 / 6 := add_le_add h1 h2
    _ = (C₄ / 3) * k ^ 4 := by
          have hk4 : |k| ^ 4 = k ^ 4 := by
            calc |k| ^ 4 = (|k| ^ 2) ^ 2 := by ring
              _ = (k ^ 2) ^ 2 := by rw [sq_abs]
              _ = k ^ 4 := by ring
          rw [hk4]; ring

end StormerVerlet

/-! ### 2. Explicit Energy-Conserving Method of Marazzato et al. (Section 3.2) -/

section Marazzato

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Piecewise-linear free-flight path `q̃ⁿ(t) = qⁿ + (t - n k) M⁻¹ p^{n+1/2}`
(eq. (21)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def freeFlightTrajectory (M : Matrix ι ι ℝ) (k : ℝ) (n : ℕ)
    (qCur pHalf : EuclideanSpace ℝ ι) (t : ℝ) : EuclideanSpace ℝ ι :=
  qCur + (t - (n : ℝ) * k) • M⁻¹.toEuclideanLin pHalf

theorem freeFlightTrajectory_def (M : Matrix ι ι ℝ) (k : ℝ) (n : ℕ)
    (qCur pHalf : EuclideanSpace ℝ ι) (t : ℝ) :
    freeFlightTrajectory M k n qCur pHalf t =
      qCur + (t - (n : ℝ) * k) • M⁻¹.toEuclideanLin pHalf := rfl

@[simp] theorem freeFlightTrajectory_left (M : Matrix ι ι ℝ) (k : ℝ) (n : ℕ)
    (qCur pHalf : EuclideanSpace ℝ ι) :
    freeFlightTrajectory M k n qCur pHalf ((n : ℝ) * k) = qCur := by
  simp [freeFlightTrajectory_def]

theorem freeFlightTrajectory_right (M : Matrix ι ι ℝ) (k : ℝ) (n : ℕ)
    (qCur pHalf : EuclideanSpace ℝ ι) :
    freeFlightTrajectory M k n qCur pHalf (((n + 1 : ℕ) : ℝ) * k) =
      qCur + k • M⁻¹.toEuclideanLin pHalf := by
  rw [freeFlightTrajectory_def]
  have hstep : (((n + 1 : ℕ) : ℝ) * k - (n : ℝ) * k) = k := by push_cast; ring
  rw [hstep]

theorem hasDerivAt_freeFlightTrajectory (M : Matrix ι ι ℝ) (k : ℝ) (n : ℕ)
    (qCur pHalf : EuclideanSpace ℝ ι) (t : ℝ) :
    HasDerivAt (freeFlightTrajectory M k n qCur pHalf) (M⁻¹.toEuclideanLin pHalf) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s - (n : ℝ) * k) 1 t := (hasDerivAt_id t).sub_const _
  have hsmul : HasDerivAt (fun s : ℝ ↦ qCur + (s - (n : ℝ) * k) • M⁻¹.toEuclideanLin pHalf)
      ((1 : ℝ) • M⁻¹.toEuclideanLin pHalf) t :=
    (hlin.smul_const (M⁻¹.toEuclideanLin pHalf)).const_add qCur
  rw [one_smul] at hsmul
  exact hsmul

/-- Time-interleaved explicit step of Marazzato et al. (eq. (20)). -/
@[expose, nolint defsWithUnderscore]
def IsMarazzatoStep (M : Matrix ι ι ℝ) (V : EuclideanSpace ℝ ι → ℝ) (k : ℝ) (n : ℕ)
    (qCur qNext pPrev pHalf pNext : EuclideanSpace ℝ ι) : Prop :=
  qNext = qCur + k • M⁻¹.toEuclideanLin pHalf ∧
    pNext = pPrev - (2 : ℝ) •
      ∫ t in ((n : ℝ) * k)..(((n + 1 : ℕ) : ℝ) * k),
        gradient V (freeFlightTrajectory M k n qCur pHalf t)

theorem isMarazzatoStep_def (M : Matrix ι ι ℝ) (V : EuclideanSpace ℝ ι → ℝ) (k : ℝ) (n : ℕ)
    (qCur qNext pPrev pHalf pNext : EuclideanSpace ℝ ι) :
    IsMarazzatoStep M V k n qCur qNext pPrev pHalf pNext =
      (qNext = qCur + k • M⁻¹.toEuclideanLin pHalf ∧
        pNext = pPrev - (2 : ℝ) •
          ∫ t in ((n : ℝ) * k)..(((n + 1 : ℕ) : ℝ) * k),
            gradient V (freeFlightTrajectory M k n qCur pHalf t)) := rfl

@[simp] theorem isMarazzatoStep_iff (M : Matrix ι ι ℝ) (V : EuclideanSpace ℝ ι → ℝ) (k : ℝ)
    (n : ℕ) (qCur qNext pPrev pHalf pNext : EuclideanSpace ℝ ι) :
    IsMarazzatoStep M V k n qCur qNext pPrev pHalf pNext ↔
      (qNext = qCur + k • M⁻¹.toEuclideanLin pHalf ∧
        pNext = pPrev - (2 : ℝ) •
          ∫ t in ((n : ℝ) * k)..(((n + 1 : ℕ) : ℝ) * k),
            gradient V (freeFlightTrajectory M k n qCur pHalf t)) := Iff.rfl

/-- Conserved numerical energy `Hⁿ = (1 / 2) ⟪p^{n+1/2}, M⁻¹ p^{n-1/2}⟫_ℝ + V(qⁿ)` of the
Marazzato et al. integrator (eq. (22)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def marazzatoEnergy (M : Matrix ι ι ℝ) (V : EuclideanSpace ℝ ι → ℝ)
    (qCur pPrev pHalf : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ⟪pHalf, M⁻¹.toEuclideanLin pPrev⟫_ℝ + V qCur

theorem marazzatoEnergy_def (M : Matrix ι ι ℝ) (V : EuclideanSpace ℝ ι → ℝ)
    (qCur pPrev pHalf : EuclideanSpace ℝ ι) :
    marazzatoEnergy M V qCur pPrev pHalf =
      (1 / 2 : ℝ) * ⟪pHalf, M⁻¹.toEuclideanLin pPrev⟫_ℝ + V qCur := rfl

/-- Exact energy conservation of the Marazzato et al. scheme when `M` is symmetric and `V` is
`C¹`, proved via the fundamental theorem of calculus along the free-flight trajectory. -/
theorem marazzatoEnergy_step_eq {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    {V : EuclideanSpace ℝ ι → ℝ} (hV : ContDiff ℝ 1 V) (k : ℝ) (n : ℕ)
    {qCur qNext pPrev pHalf pNext : EuclideanSpace ℝ ι}
    (hStep : IsMarazzatoStep M V k n qCur qNext pPrev pHalf pNext) :
    marazzatoEnergy M V qNext pHalf pNext = marazzatoEnergy M V qCur pPrev pHalf := by
  let a : ℝ := (n : ℝ) * k
  let b : ℝ := ((n + 1 : ℕ) : ℝ) * k
  let u : EuclideanSpace ℝ ι := M⁻¹.toEuclideanLin pHalf
  let γ : ℝ → EuclideanSpace ℝ ι := freeFlightTrajectory M k n qCur pHalf
  have hV_diff : Differentiable ℝ V := hV.differentiable one_ne_zero
  have hgrad_cont : Continuous (gradient V) := by
    have hfderiv_cont : Continuous (fderiv ℝ V) := (contDiff_one_iff_fderiv.mp hV).2
    have hmap : gradient V = fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm
        (fderiv ℝ V x) := rfl
    rw [hmap]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.continuous.comp hfderiv_cont
  have hγ_cont : Continuous γ :=
    continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  have hint_grad : IntervalIntegrable (fun t ↦ gradient V (γ t)) MeasureTheory.volume a b :=
    (hgrad_cont.comp hγ_cont).intervalIntegrable a b
  have hderiv_V : ∀ t : ℝ, HasDerivAt (fun s ↦ V (γ s)) ⟪gradient V (γ t), u⟫_ℝ t := by
    intro t
    have h := HasFDerivAt.comp_hasDerivAt t (hV_diff (γ t)).hasGradientAt.hasFDerivAt
      (hasDerivAt_freeFlightTrajectory M k n qCur pHalf t)
    rwa [InnerProductSpace.toDual_apply_apply] at h
  have hint_deriv : IntervalIntegrable (fun t ↦ ⟪gradient V (γ t), u⟫_ℝ)
      MeasureTheory.volume a b :=
    ((hgrad_cont.comp hγ_cont).inner continuous_const).intervalIntegrable a b
  have hftc : ⟪u, ∫ t in a..b, gradient V (γ t)⟫_ℝ = V qNext - V qCur := by
    let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := innerSL ℝ u
    have hcomm : ⟪u, ∫ t in a..b, gradient V (γ t)⟫_ℝ =
        ∫ t in a..b, ⟪u, gradient V (γ t)⟫_ℝ :=
      (L.intervalIntegral_comp_comm hint_grad).symm
    rw [hcomm]
    have hcomm_in : (fun t ↦ ⟪u, gradient V (γ t)⟫_ℝ) = (fun t ↦ ⟪gradient V (γ t), u⟫_ℝ) :=
      funext fun t ↦ (real_inner_comm u _).symm
    rw [hcomm_in,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv_V t) hint_deriv]
    dsimp only [γ, a, b]
    rw [freeFlightTrajectory_left, freeFlightTrajectory_right, ← hStep.1]
  rw [marazzatoEnergy_def, marazzatoEnergy_def]
  rw [real_inner_comm (M⁻¹.toEuclideanLin pHalf) pNext]
  rw [inner_toEuclideanLin_symm (isSymm_inv hM) pHalf pPrev, hStep.2]
  change (1 / 2 : ℝ) * ⟪u, pPrev - (2 : ℝ) • ∫ t in a..b, gradient V (γ t)⟫_ℝ + V qNext =
    (1 / 2 : ℝ) * ⟪u, pPrev⟫_ℝ + V qCur
  rw [inner_sub_right, real_inner_smul_right, hftc]
  ring

/-- Non-coercivity / indefiniteness of `marazzatoEnergy`: even for `M = 1` and `V = 0` (`V ≥ 0`),
for every `R > 0` there exist interleaved states with `‖pHalf‖ = R` and
`marazzatoEnergy M V qCur pPrev pHalf = -(1 / 2) R² < 0` (Remark 8 of Marazzato et al.). -/
theorem exists_marazzatoEnergy_neg_of_nonneg (R : ℝ) (hR : 0 < R) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    ∃ qCur pPrev pHalf : EuclideanSpace ℝ (Fin 2),
      (∀ q, 0 ≤ V q) ∧ ‖pHalf‖ = R ∧
      marazzatoEnergy M V qCur pPrev pHalf = -(1 / 2 : ℝ) * R ^ 2 ∧
      marazzatoEnergy M V qCur pPrev pHalf < 0 := by
  intro M V
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let pHalf : EuclideanSpace ℝ (Fin 2) := R • e₀
  have hp_norm : ‖pHalf‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg hR.le]; simp [e₀]
  have hInv : M⁻¹.toEuclideanLin (-pHalf) = -pHalf := by ext i; simp [M]
  refine ⟨0, -pHalf, pHalf, fun _ ↦ le_rfl, hp_norm, ?_, ?_⟩
  · rw [marazzatoEnergy_def, hInv, inner_neg_right, real_inner_self_eq_norm_sq, hp_norm]
    simp only [V]; ring
  · rw [marazzatoEnergy_def, hInv, inner_neg_right, real_inner_self_eq_norm_sq, hp_norm]
    simp only [V]; nlinarith [sq_pos_of_pos hR]

end Marazzato

/-! ### 3. Split-Potential Quadratised Scheme and Sharp Stability (Section 3.4) -/

section SplitScheme

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Three-equation split-potential quadratised update (eqs. (34a)–(34c)). -/
@[expose, nolint defsWithUnderscore]
def IsSplitQuadStep (M K : Matrix ι ι ℝ) (k : ℝ)
    (g qPrev qCur qNext pPrev pNext : EuclideanSpace ℝ ι) (ψPrev ψNext : ℝ) : Prop :=
  qNext = qCur + k • M⁻¹.toEuclideanLin pNext ∧
    pNext = pPrev - k • K.toEuclideanLin qCur - ((k / 2 : ℝ) * (ψNext + ψPrev)) • g ∧
    ψNext = ψPrev + (1 / 2 : ℝ) * ⟪g, qNext - qPrev⟫_ℝ

theorem isSplitQuadStep_def (M K : Matrix ι ι ℝ) (k : ℝ)
    (g qPrev qCur qNext pPrev pNext : EuclideanSpace ℝ ι) (ψPrev ψNext : ℝ) :
    IsSplitQuadStep M K k g qPrev qCur qNext pPrev pNext ψPrev ψNext =
      (qNext = qCur + k • M⁻¹.toEuclideanLin pNext ∧
        pNext = pPrev - k • K.toEuclideanLin qCur - ((k / 2 : ℝ) * (ψNext + ψPrev)) • g ∧
        ψNext = ψPrev + (1 / 2 : ℝ) * ⟪g, qNext - qPrev⟫_ℝ) := rfl

@[simp] theorem isSplitQuadStep_iff (M K : Matrix ι ι ℝ) (k : ℝ)
    (g qPrev qCur qNext pPrev pNext : EuclideanSpace ℝ ι) (ψPrev ψNext : ℝ) :
    IsSplitQuadStep M K k g qPrev qCur qNext pPrev pNext ψPrev ψNext ↔
      (qNext = qCur + k • M⁻¹.toEuclideanLin pNext ∧
        pNext = pPrev - k • K.toEuclideanLin qCur - ((k / 2 : ℝ) * (ψNext + ψPrev)) • g ∧
        ψNext = ψPrev + (1 / 2 : ℝ) * ⟪g, qNext - qPrev⟫_ℝ) := Iff.rfl

/-- Rank-1 left factor `αⁿ = (k / 2) M⁻¹ gⁿ` (eq. (27)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def splitExplicitAlpha (M : Matrix ι ι ℝ) (k : ℝ) (g : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  (k / 2 : ℝ) • M⁻¹.toEuclideanLin g

/-- Rank-1 right factor `βⁿ = (k / 2) gⁿ` (eq. (27)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def splitExplicitBeta (k : ℝ) (g : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (k / 2 : ℝ) • g

/-- Rank-1 perturbed linear system matrix `Aⁿ = I + αⁿ (βⁿ)ᵀ` (eq. (27)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def splitExplicitMatrix (M : Matrix ι ι ℝ) (k : ℝ) (g : EuclideanSpace ℝ ι) :
    Matrix ι ι ℝ :=
  1 + Matrix.vecMulVec (splitExplicitAlpha M k g).ofLp (splitExplicitBeta k g).ofLp

/-- Explicit right-hand side vector `bⁿ` for the split-potential update (eq. (34)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def splitExplicitRhs (M K : Matrix ι ι ℝ) (k : ℝ)
    (g qPrev qCur : EuclideanSpace ℝ ι) (ψPrev : ℝ) : EuclideanSpace ℝ ι :=
  ((2 : ℝ) • (1 : Matrix ι ι ℝ) - (k ^ 2) • (M⁻¹ * K)).toEuclideanLin qCur -
    (2 * k * ψPrev) • splitExplicitAlpha M k g -
    (1 - Matrix.vecMulVec (splitExplicitAlpha M k g).ofLp
      (splitExplicitBeta k g).ofLp).toEuclideanLin qPrev

/-- Closed-form Sherman–Morrison next coordinate `q^{n+1} = (Aⁿ)⁻¹ bⁿ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def splitExplicitNextCoord (M K : Matrix ι ι ℝ) (k : ℝ)
    (g qPrev qCur : EuclideanSpace ℝ ι) (ψPrev : ℝ) : EuclideanSpace ℝ ι :=
  (1 - (1 + dotProduct (splitExplicitBeta k g).ofLp (splitExplicitAlpha M k g).ofLp)⁻¹ •
      Matrix.vecMulVec (splitExplicitAlpha M k g).ofLp (splitExplicitBeta k g).ofLp).toEuclideanLin
    (splitExplicitRhs M K k g qPrev qCur ψPrev)

/-- Equivalence between `IsSplitQuadStep` (given `qCur = qPrev + k M⁻¹ pPrev`) and the rank-1
linear system `Aⁿ qNext = bⁿ` together with explicit updates for `ψNext` and `pNext`. -/
theorem isSplitQuadStep_iff_linearSystem (M K : Matrix ι ι ℝ) (k : ℝ)
    (g qPrev qCur qNext pPrev pNext : EuclideanSpace ℝ ι) (ψPrev ψNext : ℝ)
    (hPrev : qCur = qPrev + k • M⁻¹.toEuclideanLin pPrev) :
    IsSplitQuadStep M K k g qPrev qCur qNext pPrev pNext ψPrev ψNext ↔
      ((splitExplicitMatrix M k g).toEuclideanLin qNext =
          splitExplicitRhs M K k g qPrev qCur ψPrev ∧
        ψNext = ψPrev + (1 / 2 : ℝ) * ⟪g, qNext - qPrev⟫_ℝ ∧
        pNext = pPrev - k • K.toEuclideanLin qCur - ((k / 2 : ℝ) * (ψNext + ψPrev)) • g) := by
  have hA_apply : ∀ w : EuclideanSpace ℝ ι,
      (splitExplicitMatrix M k g).toEuclideanLin w =
        w + ⟪splitExplicitBeta k g, w⟫_ℝ • splitExplicitAlpha M k g := by
    intro w
    simp only [splitExplicitMatrix, map_add, LinearMap.add_apply, vecMulVec_toEuclideanLin_apply]
    rw [toEuclideanLin_one_apply]
  have hB_apply :
      splitExplicitRhs M K k g qPrev qCur ψPrev =
        (2 : ℝ) • qCur - (k ^ 2) • M⁻¹.toEuclideanLin (K.toEuclideanLin qCur) -
          (2 * k * ψPrev) • splitExplicitAlpha M k g -
          (qPrev - ⟪splitExplicitBeta k g, qPrev⟫_ℝ • splitExplicitAlpha M k g) := by
    simp only [splitExplicitRhs, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      vecMulVec_toEuclideanLin_apply]
    rw [toEuclideanLin_one_apply, toEuclideanLin_one_apply]
    have hmul : (M⁻¹ * K).toEuclideanLin qCur = M⁻¹.toEuclideanLin (K.toEuclideanLin qCur) := by
      ext i; change ((M⁻¹ * K) *ᵥ qCur.ofLp) i = (M⁻¹ *ᵥ (K *ᵥ qCur.ofLp)) i
      rw [Matrix.mulVec_mulVec]
    rw [hmul]
  rw [isSplitQuadStep_iff]
  constructor
  · rintro ⟨hq, hp, hψ⟩
    refine ⟨?_, hψ, hp⟩
    have hq_exp : qNext =
        (2 : ℝ) • qCur - qPrev - (k ^ 2) • M⁻¹.toEuclideanLin (K.toEuclideanLin qCur) -
          (2 * k * ψPrev + ⟪splitExplicitBeta k g, qNext - qPrev⟫_ℝ) •
            splitExplicitAlpha M k g := by
      calc qNext = qCur + k • M⁻¹.toEuclideanLin
              (pPrev - k • K.toEuclideanLin qCur - ((k / 2 : ℝ) * (ψNext + ψPrev)) • g) := by
            rw [hq, hp]
        _ = (qCur + k • M⁻¹.toEuclideanLin pPrev) -
              (k ^ 2) • M⁻¹.toEuclideanLin (K.toEuclideanLin qCur) -
              (k * ((k / 2 : ℝ) * (ψNext + ψPrev))) • M⁻¹.toEuclideanLin g := by
            rw [map_sub, map_sub, map_smul, map_smul, smul_sub, smul_sub, smul_smul, smul_smul]
            have hk2 : k * k = k ^ 2 := by ring
            rw [hk2]; module
        _ = (2 : ℝ) • qCur - qPrev - (k ^ 2) • M⁻¹.toEuclideanLin (K.toEuclideanLin qCur) -
              (2 * k * ψPrev + ⟪splitExplicitBeta k g, qNext - qPrev⟫_ℝ) •
                splitExplicitAlpha M k g := by
            have h2q : qCur + k • M⁻¹.toEuclideanLin pPrev = (2 : ℝ) • qCur - qPrev := by
              rw [hPrev]; module
            rw [h2q, hψ, splitExplicitAlpha, splitExplicitBeta, real_inner_smul_left, smul_smul]
            congr 1
            have hcoeff : k * ((k / 2 : ℝ) * (ψPrev + (1 / 2 : ℝ) * ⟪g, qNext - qPrev⟫_ℝ + ψPrev)) =
                (2 * k * ψPrev + (k / 2 : ℝ) * ⟪g, qNext - qPrev⟫_ℝ) * (k / 2 : ℝ) := by ring
            rw [hcoeff]
    rw [hA_apply, hB_apply]
    nth_rw 1 [hq_exp]
    rw [inner_sub_right]
    module
  · rintro ⟨hlin, hψ, hp⟩
    refine ⟨?_, hp, hψ⟩
    rw [hA_apply, hB_apply] at hlin
    have hq_sub : qNext =
        (2 : ℝ) • qCur - qPrev - (k ^ 2) • M⁻¹.toEuclideanLin (K.toEuclideanLin qCur) -
          (2 * k * ψPrev + ⟪splitExplicitBeta k g, qNext - qPrev⟫_ℝ) •
            splitExplicitAlpha M k g := by
      have h1 := eq_sub_of_add_eq hlin
      rw [inner_sub_right, add_smul, sub_smul]
      nth_rw 1 [h1]
      module
    calc qNext = (2 : ℝ) • qCur - qPrev - (k ^ 2) • M⁻¹.toEuclideanLin (K.toEuclideanLin qCur) -
            (2 * k * ψPrev + ⟪splitExplicitBeta k g, qNext - qPrev⟫_ℝ) •
              splitExplicitAlpha M k g := hq_sub
      _ = (qCur + k • M⁻¹.toEuclideanLin pPrev) -
            (k ^ 2) • M⁻¹.toEuclideanLin (K.toEuclideanLin qCur) -
            (k * ((k / 2 : ℝ) * (ψNext + ψPrev))) • M⁻¹.toEuclideanLin g := by
          have h2q : (2 : ℝ) • qCur - qPrev = qCur + k • M⁻¹.toEuclideanLin pPrev := by
            rw [hPrev]; module
          rw [h2q, hψ, splitExplicitAlpha, splitExplicitBeta, real_inner_smul_left, smul_smul]
          congr 1
          have hcoeff :
              (2 * k * ψPrev + (k / 2 : ℝ) * ⟪g, qNext - qPrev⟫_ℝ) * (k / 2 : ℝ) =
                k * ((k / 2 : ℝ) * (ψPrev + (1 / 2 : ℝ) * ⟪g, qNext - qPrev⟫_ℝ + ψPrev)) := by ring
          rw [hcoeff]
      _ = qCur + k • M⁻¹.toEuclideanLin pNext := by
          rw [hp, map_sub, map_sub, map_smul, map_smul, smul_sub, smul_sub, smul_smul, smul_smul]
          have hk2 : k * k = k ^ 2 := by ring
          rw [hk2]; module

/-- When `M` is symmetric positive definite (`M.PosDef`), `Aⁿ = I + αⁿ (βⁿ)ᵀ` is invertible
with explicit Sherman–Morrison inverse, so `splitExplicitNextCoord` yields a valid explicit
split-potential step. -/
theorem isSplitQuadStep_splitExplicitNext {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (K : Matrix ι ι ℝ) (k : ℝ) (g qPrev qCur pPrev : EuclideanSpace ℝ ι) (ψPrev : ℝ)
    (hPrev : qCur = qPrev + k • M⁻¹.toEuclideanLin pPrev) :
    let qNext := splitExplicitNextCoord M K k g qPrev qCur ψPrev
    let ψNext := ψPrev + (1 / 2 : ℝ) * ⟪g, qNext - qPrev⟫_ℝ
    let pNext := pPrev - k • K.toEuclideanLin qCur - ((k / 2 : ℝ) * (ψNext + ψPrev)) • g
    IsSplitQuadStep M K k g qPrev qCur qNext pPrev pNext ψPrev ψNext := by
  intro qNext ψNext pNext
  rw [isSplitQuadStep_iff_linearSystem M K k g qPrev qCur qNext pPrev pNext ψPrev ψNext hPrev]
  refine ⟨?_, rfl, rfl⟩
  let α : ι → ℝ := (splitExplicitAlpha M k g).ofLp
  let β : ι → ℝ := (splitExplicitBeta k g).ofLp
  have h1_unit : IsUnit (1 : Matrix ι ι ℝ) := isUnit_one
  have h1_inv : (1 : Matrix ι ι ℝ)⁻¹ = 1 := inv_one
  have hden_pos : 0 < 1 + dotProduct β ((1 : Matrix ι ι ℝ)⁻¹ *ᵥ α) := by
    rw [h1_inv, Matrix.one_mulVec]
    have hdot : dotProduct β α = (k / 2 : ℝ) ^ 2 * dotProduct g.ofLp (M⁻¹ *ᵥ g.ofLp) := by
      change dotProduct ((k / 2 : ℝ) • g.ofLp) ((k / 2 : ℝ) • (M⁻¹ *ᵥ g.ofLp)) = _
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    have hpsd : 0 ≤ dotProduct g.ofLp (M⁻¹ *ᵥ g.ofLp) := by
      simpa only [star_trivial] using hM.inv.posSemidef.dotProduct_mulVec_nonneg g.ofLp
    rw [hdot]; nlinarith [sq_nonneg (k / 2 : ℝ)]
  have hinv_eq : (splitExplicitMatrix M k g)⁻¹ =
      1 - (1 + dotProduct β α)⁻¹ • Matrix.vecMulVec α β := by
    rw [splitExplicitMatrix]
    have hsm := Matrix.sherman_morrison_inv h1_unit (u := α) (v := β) hden_pos.ne'
    simpa only [h1_inv, Matrix.one_mulVec, Matrix.vecMul_one] using hsm
  have hunit : IsUnit (splitExplicitMatrix M k g) :=
    (Matrix.sherman_morrison_isUnit_iff h1_unit α β).mpr hden_pos.ne'
  have hdet : IsUnit (splitExplicitMatrix M k g).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  ext i
  change ((splitExplicitMatrix M k g) *ᵥ
    (((1 - (1 + dotProduct β α)⁻¹ • Matrix.vecMulVec α β) *ᵥ
      (splitExplicitRhs M K k g qPrev qCur ψPrev).ofLp))) i =
    (splitExplicitRhs M K k g qPrev qCur ψPrev).ofLp i
  rw [← hinv_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Conserved discrete energy
`H^{n+1/2} = T(p^{n+1/2}) + (1/2) ⟪q^{n+1}, K qⁿ⟫_ℝ + (1/2) (ψ^{n+1/2})²`
of the split-potential scheme (eq. (37)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def splitDiscreteEnergy (M K : Matrix ι ι ℝ)
    (qCur qNext pHalf : EuclideanSpace ℝ ι) (ψHalf : ℝ) : ℝ :=
  kineticEnergy M pHalf + (1 / 2 : ℝ) * ⟪qNext, K.toEuclideanLin qCur⟫_ℝ +
    (1 / 2 : ℝ) * ψHalf ^ 2

theorem splitDiscreteEnergy_def (M K : Matrix ι ι ℝ)
    (qCur qNext pHalf : EuclideanSpace ℝ ι) (ψHalf : ℝ) :
    splitDiscreteEnergy M K qCur qNext pHalf ψHalf =
      kineticEnergy M pHalf + (1 / 2 : ℝ) * ⟪qNext, K.toEuclideanLin qCur⟫_ℝ +
        (1 / 2 : ℝ) * ψHalf ^ 2 := rfl

/-- Exact discrete energy conservation `H^{n+1/2} = H^{n-1/2}` along every step of the
split-potential scheme when `M` and `K` are symmetric. -/
theorem splitDiscreteEnergy_step_eq {M K : Matrix ι ι ℝ} (hM : M.IsSymm) (hK : K.IsSymm)
    {k : ℝ} {g qPrev qCur qNext pPrev pNext : EuclideanSpace ℝ ι} {ψPrev ψNext : ℝ}
    (hPrev : qCur = qPrev + k • M⁻¹.toEuclideanLin pPrev)
    (hStep : IsSplitQuadStep M K k g qPrev qCur qNext pPrev pNext ψPrev ψNext) :
    splitDiscreteEnergy M K qCur qNext pNext ψNext =
      splitDiscreteEnergy M K qPrev qCur pPrev ψPrev := by
  have hq_span : qNext - qPrev = k • M⁻¹.toEuclideanLin (pNext + pPrev) := by
    calc qNext - qPrev = (qNext - qCur) + (qCur - qPrev) := by abel
      _ = k • M⁻¹.toEuclideanLin pNext + k • M⁻¹.toEuclideanLin pPrev := by
          rw [hStep.1, hPrev]; abel
      _ = k • M⁻¹.toEuclideanLin (pNext + pPrev) := by rw [map_add, smul_add]
  have hp_diff : pNext - pPrev =
      -k • K.toEuclideanLin qCur - ((k / 2 : ℝ) * (ψNext + ψPrev)) • g := by
    rw [hStep.2.1]; module
  have hkin_diff :
      kineticEnergy M pNext - kineticEnergy M pPrev =
        (1 / 2 : ℝ) * ⟪M⁻¹.toEuclideanLin (pNext + pPrev), pNext - pPrev⟫_ℝ := by
    rw [kineticEnergy_def, kineticEnergy_def, map_add, inner_add_left, inner_sub_right,
      inner_sub_right, real_inner_comm (M⁻¹.toEuclideanLin pNext) pNext,
      ← inner_toEuclideanLin_symm (isSymm_inv hM) pNext pPrev,
      real_inner_comm pNext (M⁻¹.toEuclideanLin pPrev),
      real_inner_comm (M⁻¹.toEuclideanLin pPrev) pPrev]
    ring
  have hkin_eval :
      (1 / 2 : ℝ) * ⟪M⁻¹.toEuclideanLin (pNext + pPrev), pNext - pPrev⟫_ℝ =
        -(1 / 2 : ℝ) * (⟪qNext, K.toEuclideanLin qCur⟫_ℝ - ⟪qCur, K.toEuclideanLin qPrev⟫_ℝ) -
          (1 / 2 : ℝ) * (ψNext ^ 2 - ψPrev ^ 2) := by
    rw [hp_diff, inner_sub_right, neg_smul, inner_neg_right, real_inner_smul_right,
      real_inner_smul_right]
    have hK_term : k * ⟪M⁻¹.toEuclideanLin (pNext + pPrev), K.toEuclideanLin qCur⟫_ℝ =
        ⟪qNext, K.toEuclideanLin qCur⟫_ℝ - ⟪qCur, K.toEuclideanLin qPrev⟫_ℝ := by
      rw [← real_inner_smul_left, ← hq_span, inner_sub_left,
        inner_toEuclideanLin_symm hK qPrev qCur, real_inner_comm (K.toEuclideanLin qPrev) qCur]
    have hg_term : (k / 2 : ℝ) * (ψNext + ψPrev) *
          ⟪M⁻¹.toEuclideanLin (pNext + pPrev), g⟫_ℝ =
        ψNext ^ 2 - ψPrev ^ 2 := by
      have h1 : (k / 2 : ℝ) * (ψNext + ψPrev) * ⟪M⁻¹.toEuclideanLin (pNext + pPrev), g⟫_ℝ =
          (ψNext + ψPrev) * ((1 / 2 : ℝ) * ⟪g, k • M⁻¹.toEuclideanLin (pNext + pPrev)⟫_ℝ) := by
        rw [real_inner_smul_right, real_inner_comm g]; ring
      have hψ_diff : (1 / 2 : ℝ) * ⟪g, qNext - qPrev⟫_ℝ = ψNext - ψPrev := by
        linarith [hStep.2.2]
      rw [h1, ← hq_span, hψ_diff]; ring
    rw [hK_term, hg_term]; ring
  rw [splitDiscreteEnergy_def, splitDiscreteEnergy_def]
  linarith [hkin_diff, hkin_eval]

/-- Completing-the-square lower bound `(1/2) ⟪qNext, K qCur⟫_ℝ ≥ -(k²/8) pNextᵀ M⁻¹ K M⁻¹ pNext`
for positive semi-definite `K` when `qNext = qCur + k M⁻¹ pNext` (eq. (37)). -/
theorem half_inner_stiffness_ge {M K : Matrix ι ι ℝ} (hM : M.IsSymm) (hK : K.PosSemidef)
    {k : ℝ} {qCur qNext pNext : EuclideanSpace ℝ ι}
    (hq : qNext = qCur + k • M⁻¹.toEuclideanLin pNext) :
    -((k ^ 2) / 8) * dotProduct pNext.ofLp ((M⁻¹ * K * M⁻¹) *ᵥ pNext.ofLp) ≤
      (1 / 2 : ℝ) * ⟪qNext, K.toEuclideanLin qCur⟫_ℝ := by
  have hK_symm : K.IsSymm := hK.isHermitian.isSymm
  have hsum_nonneg : 0 ≤ ⟪qNext + qCur, K.toEuclideanLin (qNext + qCur)⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dot]
    simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg (qNext + qCur).ofLp
  have hpar :
      (1 / 8 : ℝ) * ⟪qNext + qCur, K.toEuclideanLin (qNext + qCur)⟫_ℝ =
        (1 / 2 : ℝ) * ⟪qNext, K.toEuclideanLin qCur⟫_ℝ +
          (1 / 8 : ℝ) * ⟪qNext - qCur, K.toEuclideanLin (qNext - qCur)⟫_ℝ := by
    rw [map_add, map_sub, inner_add_left, inner_add_right, inner_add_right,
      inner_sub_left, inner_sub_right, inner_sub_right,
      inner_toEuclideanLin_symm hK_symm qCur qNext,
      real_inner_comm (K.toEuclideanLin qCur) qNext]
    ring
  have hdiff_eq :
      ⟪qNext - qCur, K.toEuclideanLin (qNext - qCur)⟫_ℝ =
        k ^ 2 * dotProduct pNext.ofLp ((M⁻¹ * K * M⁻¹) *ᵥ pNext.ofLp) := by
    have hq_diff : qNext - qCur = k • M⁻¹.toEuclideanLin pNext := sub_eq_of_eq_add' hq
    rw [hq_diff, map_smul, real_inner_smul_left, real_inner_smul_right,
      inner_toEuclideanLin_eq_dot, dotProduct_conj_symm (isSymm_inv hM)]
    change k * (k * dotProduct (M⁻¹ *ᵥ pNext.ofLp) (K *ᵥ (M⁻¹ *ᵥ pNext.ofLp))) = _
    ring
  linarith [hsum_nonneg, hpar, hdiff_eq]

/-- Effective stability matrix `M⁻¹ - (k² / 4) M⁻¹ K M⁻¹` governing the quadratic lower bound
of `splitDiscreteEnergy` (eq. (39)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def splitStabilityMatrix (M K : Matrix ι ι ℝ) (k : ℝ) : Matrix ι ι ℝ :=
  M⁻¹ - ((k ^ 2) / 4) • (M⁻¹ * K * M⁻¹)

theorem splitStabilityMatrix_def (M K : Matrix ι ι ℝ) (k : ℝ) :
    splitStabilityMatrix M K k = M⁻¹ - ((k ^ 2) / 4) • (M⁻¹ * K * M⁻¹) := rfl

/-- Quadratic lower bound `H^{n+1/2} ≥ (1/2) pᵀ (M⁻¹ - (k²/4) M⁻¹ K M⁻¹) p + (1/2) ψ²`
for the split-potential discrete energy (eq. (39)). -/
theorem splitDiscreteEnergy_ge_quadForm {M K : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hK : K.PosSemidef) {k : ℝ} {qCur qNext pNext : EuclideanSpace ℝ ι} (ψNext : ℝ)
    (hq : qNext = qCur + k • M⁻¹.toEuclideanLin pNext) :
    (1 / 2 : ℝ) * dotProduct pNext.ofLp (splitStabilityMatrix M K k *ᵥ pNext.ofLp) +
        (1 / 2 : ℝ) * ψNext ^ 2 ≤
      splitDiscreteEnergy M K qCur qNext pNext ψNext := by
  have hstiff := half_inner_stiffness_ge hM hK hq
  rw [splitDiscreteEnergy_def, kineticEnergy_eq_dotProduct, splitStabilityMatrix_def,
    Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  linarith

/-- Positive semi-definiteness of `splitStabilityMatrix M K k` under the sharp Rayleigh condition
`k² (y ⬝ᵥ K y) ≤ 4 (y ⬝ᵥ M y)` for all `y`. -/
theorem splitStabilityMatrix_posSemidef_of_rayleigh_bound {M K : Matrix ι ι ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) {k : ℝ}
    (hRay : ∀ y : ι → ℝ, k ^ 2 * dotProduct y (K *ᵥ y) ≤ 4 * dotProduct y (M *ᵥ y)) :
    (splitStabilityMatrix M K k).PosSemidef := by
  have hM_symm : M.IsSymm := hM.isHermitian.isSymm
  have hK_symm : K.IsSymm := hK.isHermitian.isSymm
  have hsymm : (splitStabilityMatrix M K k).IsSymm := by
    rw [splitStabilityMatrix_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_mul, (isSymm_inv hM_symm).eq, hK_symm.eq,
      Matrix.mul_assoc]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun x ↦ ?_
  rw [star_trivial, splitStabilityMatrix_def, Matrix.sub_mulVec, dotProduct_sub,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_inv_self_eq hM x,
    dotProduct_conj_symm (isSymm_inv hM_symm) x]
  linarith [hRay (M⁻¹ *ᵥ x)]

private lemma dotProduct_le_conj_inv_maxEigenvalue {M K R : Matrix ι ι ℝ}
    (hR_symm : R.IsSymm) (hR_sq : R * R = M) (hR_unit : IsUnit R)
    (hS_symm : (R⁻¹ * K * (R⁻¹)ᵀ).IsSymm) (y : ι → ℝ) :
    dotProduct y (K *ᵥ y) ≤ hS_symm.maxEigenvalue * dotProduct y (M *ᵥ y) := by
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
  have hRinv_symm : R⁻¹.IsSymm := isSymm_inv hR_symm
  have hRinv_z : R⁻¹ *ᵥ (R *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R hR_det, Matrix.one_mulVec]
  have hzz : dotProduct (R *ᵥ y) (R *ᵥ y) = dotProduct y (M *ᵥ y) := by
    calc dotProduct (R *ᵥ y) (R *ᵥ y)
        = dotProduct (y ᵥ* Rᵀ) (R *ᵥ y) := by rw [Matrix.vecMul_transpose]
      _ = dotProduct (y ᵥ* R) (R *ᵥ y) := by rw [hR_symm.eq]
      _ = dotProduct y (R *ᵥ (R *ᵥ y)) := (Matrix.dotProduct_mulVec y R (R *ᵥ y)).symm
      _ = dotProduct y (M *ᵥ y) := by rw [Matrix.mulVec_mulVec, hR_sq]
  have hzSz : dotProduct (R *ᵥ y) ((R⁻¹ * K * (R⁻¹)ᵀ) *ᵥ (R *ᵥ y)) = dotProduct y (K *ᵥ y) := by
    rw [hRinv_symm.eq, dotProduct_conj_symm hRinv_symm (R *ᵥ y), hRinv_z]
  have hray := hS_symm.dotProduct_mulVec_le_maxEigenvalue_mul (R *ᵥ y)
  rwa [hzSz, hzz] at hray

end SplitScheme

section SplitSchemeSpectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isUnit_cfcSqrt_of_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    IsUnit (CFC.sqrt M) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  have hsq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hpos := hM.det_pos
  rw [← hsq, Matrix.det_mul, hdet, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Spectral sufficient condition for the Rayleigh bound via the preconditioned stiffness matrix
`S = (CFC.sqrt M)⁻¹ * K * ((CFC.sqrt M)⁻¹)ᵀ`: `k² λ_max(S) ≤ 4` (repairing the missing
square root in eq. (40)). -/
theorem rayleigh_bound_of_sqrt_inv_maxEigenvalue {M K : Matrix ι ι ℝ}
    (hM : M.PosDef) {k : ℝ}
    (hS_symm : ((CFC.sqrt M)⁻¹ * K * ((CFC.sqrt M)⁻¹)ᵀ).IsSymm)
    (hSpec : k ^ 2 * hS_symm.maxEigenvalue ≤ 4) (y : ι → ℝ) :
    k ^ 2 * dotProduct y (K *ᵥ y) ≤ 4 * dotProduct y (M *ᵥ y) := by
  have hR_symm : (CFC.sqrt M).IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M)).isHermitian.eq]
  have hsq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hray := dotProduct_le_conj_inv_maxEigenvalue hR_symm hsq (isUnit_cfcSqrt_of_posDef hM)
    hS_symm y
  calc k ^ 2 * dotProduct y (K *ᵥ y)
      ≤ k ^ 2 * (hS_symm.maxEigenvalue * dotProduct y (M *ᵥ y)) :=
        mul_le_mul_of_nonneg_left hray (sq_nonneg k)
    _ = (k ^ 2 * hS_symm.maxEigenvalue) * dotProduct y (M *ᵥ y) := by ring
    _ ≤ 4 * dotProduct y (M *ᵥ y) := by
        refine mul_le_mul_of_nonneg_right hSpec ?_
        simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg y

/-- Non-negativity of `splitDiscreteEnergy` under the sharp Rayleigh stability condition
`k² (y ⬝ᵥ K y) ≤ 4 (y ⬝ᵥ M y)`. -/
theorem splitDiscreteEnergy_nonneg_of_rayleigh_bound {M K : Matrix ι ι ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) {k : ℝ} {qCur qNext pNext : EuclideanSpace ℝ ι}
    (ψNext : ℝ) (hq : qNext = qCur + k • M⁻¹.toEuclideanLin pNext)
    (hRay : ∀ y : ι → ℝ, k ^ 2 * dotProduct y (K *ᵥ y) ≤ 4 * dotProduct y (M *ᵥ y)) :
    0 ≤ splitDiscreteEnergy M K qCur qNext pNext ψNext := by
  have hpsd := splitStabilityMatrix_posSemidef_of_rayleigh_bound hM hK hRay
  have hquad : 0 ≤ dotProduct pNext.ofLp (splitStabilityMatrix M K k *ᵥ pNext.ofLp) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg pNext.ofLp
  have hge := splitDiscreteEnergy_ge_quadForm hM.isHermitian.isSymm hK ψNext hq
  linarith [sq_nonneg ψNext]

/-- Spectral momentum stability bound along a split-potential step: when
`k² λ_max(S) ≤ 4` for `S = (CFC.sqrt M)⁻¹ * K * ((CFC.sqrt M)⁻¹)ᵀ`,
`((4 - k² λ_max(S)) / (8 λ_max(M))) ‖pNext‖² ≤ splitDiscreteEnergy M K qCur qNext pNext ψNext`. -/
theorem norm_momentum_le_along_splitQuadStep [Nonempty ι] {M K : Matrix ι ι ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) {k : ℝ} {qCur qNext pNext : EuclideanSpace ℝ ι}
    (ψNext : ℝ) (hq : qNext = qCur + k • M⁻¹.toEuclideanLin pNext)
    (hS_symm : ((CFC.sqrt M)⁻¹ * K * ((CFC.sqrt M)⁻¹)ᵀ).IsSymm)
    (hSpec : k ^ 2 * hS_symm.maxEigenvalue ≤ 4) :
    ((4 - k ^ 2 * hS_symm.maxEigenvalue) / (8 * hM.isHermitian.isSymm.maxEigenvalue)) *
        ‖pNext‖ ^ 2 ≤
      splitDiscreteEnergy M K qCur qNext pNext ψNext := by
  have hM_symm : M.IsSymm := hM.isHermitian.isSymm
  let x : ι → ℝ := pNext.ofLp
  have hR_symm : (CFC.sqrt M).IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M)).isHermitian.eq]
  have hsq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hray := dotProduct_le_conj_inv_maxEigenvalue hR_symm hsq (isUnit_cfcSqrt_of_posDef hM)
    hS_symm (M⁻¹ *ᵥ x)
  have hstab_ge :
      ((4 - k ^ 2 * hS_symm.maxEigenvalue) / 4) * dotProduct x (M⁻¹ *ᵥ x) ≤
        dotProduct x (splitStabilityMatrix M K k *ᵥ x) := by
    rw [splitStabilityMatrix_def, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, dotProduct_inv_self_eq hM x,
      dotProduct_conj_symm (isSymm_inv hM_symm) x]
    have hmul_k : k ^ 2 / 4 * dotProduct (M⁻¹ *ᵥ x) (K *ᵥ (M⁻¹ *ᵥ x)) ≤
        k ^ 2 / 4 * (hS_symm.maxEigenvalue * dotProduct (M⁻¹ *ᵥ x) (M *ᵥ (M⁻¹ *ᵥ x))) :=
      mul_le_mul_of_nonneg_left hray (by positivity)
    linarith
  have hkin_bound := norm_sq_le_two_mul_maxEigenvalue_mul_kineticEnergy hM pNext
  rw [kineticEnergy_eq_dotProduct] at hkin_bound
  have hlam_pos : 0 < hM_symm.maxEigenvalue := hM.maxEigenvalue_pos
  have hc_nonneg : 0 ≤ (4 - k ^ 2 * hS_symm.maxEigenvalue) / 4 := by linarith
  have hmul : ((4 - k ^ 2 * hS_symm.maxEigenvalue) / 4) *
        ((1 / (2 * hM_symm.maxEigenvalue)) * ‖pNext‖ ^ 2) ≤
      ((4 - k ^ 2 * hS_symm.maxEigenvalue) / 4) * ((1 / 2 : ℝ) * dotProduct x (M⁻¹ *ᵥ x)) := by
    refine mul_le_mul_of_nonneg_left ?_ hc_nonneg
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hcoeff :
      ((4 - k ^ 2 * hS_symm.maxEigenvalue) / 4) *
          ((1 / (2 * hM_symm.maxEigenvalue)) * ‖pNext‖ ^ 2) =
        ((4 - k ^ 2 * hS_symm.maxEigenvalue) / (8 * hM_symm.maxEigenvalue)) * ‖pNext‖ ^ 2 := by
    ring
  have hge := splitDiscreteEnergy_ge_quadForm hM_symm hK ψNext hq
  linarith [sq_nonneg ψNext]

end SplitSchemeSpectral

/-! ### 4. Linear Conditions and Generalized Splitting (Section 3.5, Remarks 1–2) -/

section Remarks

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Under linear conditions (`g = 0`, `ψPrev = 0`), a split-potential step forces `ψNext = 0`
and reduces to Störmer–Verlet for `V(q) = (1 / 2) ⟪q, K q⟫_ℝ` (Section 3.5 Remark 1). -/
theorem isSplitQuadStep_zero_iff_isStormerVerlet (M : Matrix ι ι ℝ) {K : Matrix ι ι ℝ}
    (hK : K.IsSymm) (k : ℝ) (qPrev qCur qNext pPrev : EuclideanSpace ℝ ι)
    (hPrev : qCur = qPrev + k • M⁻¹.toEuclideanLin pPrev) :
    (∃ pNext ψNext, IsSplitQuadStep M K k 0 qPrev qCur qNext pPrev pNext 0 ψNext) ↔
      IsStormerVerletStep M (stiffnessEnergy K) k qPrev qCur qNext := by
  rw [isStormerVerletStep_iff, gradient_stiffnessEnergy hK]
  constructor
  · rintro ⟨pNext, ψNext, hq, hp, _⟩
    simp only [smul_zero, sub_zero] at hp
    calc qNext = qCur + k • M⁻¹.toEuclideanLin (pPrev - k • K.toEuclideanLin qCur) := by
          rw [hq, hp]
      _ = (qCur + k • M⁻¹.toEuclideanLin pPrev) -
            (k ^ 2) • M⁻¹.toEuclideanLin (K.toEuclideanLin qCur) := by
          rw [map_sub, map_smul, smul_sub, smul_smul]
          have hk2 : k * k = k ^ 2 := by ring
          rw [hk2]; abel
      _ = (2 : ℝ) • qCur - qPrev - (k ^ 2) • M⁻¹.toEuclideanLin (K.toEuclideanLin qCur) := by
          have h2q : qCur + k • M⁻¹.toEuclideanLin pPrev = (2 : ℝ) • qCur - qPrev := by
            rw [hPrev]; module
          rw [h2q]
  · intro hSV
    refine ⟨pPrev - k • K.toEuclideanLin qCur, 0, ?_, ?_, ?_⟩
    · calc qNext = (2 : ℝ) • qCur - qPrev -
              (k ^ 2) • M⁻¹.toEuclideanLin (K.toEuclideanLin qCur) := hSV
        _ = (qCur + k • M⁻¹.toEuclideanLin pPrev) -
              (k ^ 2) • M⁻¹.toEuclideanLin (K.toEuclideanLin qCur) := by
            have h2q : (2 : ℝ) • qCur - qPrev = qCur + k • M⁻¹.toEuclideanLin pPrev := by
              rw [hPrev]; module
            rw [h2q]
        _ = qCur + k • M⁻¹.toEuclideanLin (pPrev - k • K.toEuclideanLin qCur) := by
            rw [map_sub, map_smul, smul_sub, smul_smul]
            have hk2 : k * k = k ^ 2 := by ring
            rw [hk2]; abel
    · simp
    · simp

/-- Equality of the split discrete energy at `ψ = 0` and the linear Störmer–Verlet energy
when `qCur = qPrev + k M⁻¹ pPrev`, `IsUnit M`, and `k ≠ 0` (Section 3.5 Remark 1). -/
theorem splitDiscreteEnergy_zero_eq_stormerVerletLinearEnergy {M : Matrix ι ι ℝ}
    (hM_symm : M.IsSymm) (hM_unit : IsUnit M) (K : Matrix ι ι ℝ) {k : ℝ} (hk : k ≠ 0)
    (qPrev qCur pPrev : EuclideanSpace ℝ ι)
    (hPrev : qCur = qPrev + k • M⁻¹.toEuclideanLin pPrev) :
    splitDiscreteEnergy M K qPrev qCur pPrev 0 =
      stormerVerletLinearEnergy M K k qPrev qCur := by
  have hv : (1 / k) • (qCur - qPrev) = M⁻¹.toEuclideanLin pPrev := by
    have hdiff : qCur - qPrev = k • M⁻¹.toEuclideanLin pPrev := sub_eq_of_eq_add' hPrev
    rw [hdiff, smul_smul, one_div_mul_cancel hk, one_smul]
  rw [splitDiscreteEnergy_def, stormerVerletLinearEnergy_def, hv,
    toEuclideanLin_inv_apply hM_unit, kineticEnergy_def,
    inner_toEuclideanLin_symm (isSymm_inv hM_symm) pPrev pPrev]
  ring

/-- Potential decomposition identity for generalized splitting `K = K₀ + K'`
(Section 3.5 Remark 2). -/
theorem generalizedSplitting_potential_eq (K₀ K' : Matrix ι ι ℝ)
    (V_nl : EuclideanSpace ℝ ι → ℝ) :
    splitPotential (K₀ + K') V_nl = splitPotential K₀ (splitPotential K' V_nl) := by
  funext q
  rw [splitPotential_def, splitPotential_def, splitPotential_def,
    stiffnessEnergy_eq_dotProduct, stiffnessEnergy_eq_dotProduct, stiffnessEnergy_eq_dotProduct,
    Matrix.add_mulVec, dotProduct_add]
  ring

/-- Exact discrete energy conservation for any generalized splitting `K = K₀ + K'` where `K₀`
is retained explicitly and `K'` is absorbed into `V' = V_nl + (1/2) ⟪q, K' q⟫_ℝ`
(Section 3.5 Remark 2). -/
theorem generalizedSplitting_step_conserved {M K₀ : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hK₀ : K₀.IsSymm) {k : ℝ} {g qPrev qCur qNext pPrev pNext : EuclideanSpace ℝ ι}
    {ψPrev ψNext : ℝ} (hPrev : qCur = qPrev + k • M⁻¹.toEuclideanLin pPrev)
    (hStep : IsSplitQuadStep M K₀ k g qPrev qCur qNext pPrev pNext ψPrev ψNext) :
    splitDiscreteEnergy M K₀ qCur qNext pNext ψNext =
      splitDiscreteEnergy M K₀ qPrev qCur pPrev ψPrev :=
  splitDiscreteEnergy_step_eq hM hK₀ hPrev hStep

end Remarks

end Papers.arxiv_2206_12391
