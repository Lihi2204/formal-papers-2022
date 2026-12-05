module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Caravelli, Fabio L. Traversa,
   Michele Bonnin, Fabrizio Bonani, "Projective Embedding of Dynamical Systems: uniform mean
   field equations", arXiv:2201.02355 (arXiv:2201.02355v1), https://arxiv.org/abs/2201.02355,
   DOI: https://doi.org/10.1016/j.physd.2023.133747. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02355.MatrixMaps

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic

/-!
# Projective Embedding of Dynamical Systems: Multivariate Fixed-Point Jacobians

Formalizes Section 3.4.2 ( and `Draft_JNS.tex:1133-1189`) of
Caravelli, Traversa, Bonnin, and Bonani, *Projective Embedding of Dynamical Systems: uniform
mean field equations* (`arXiv:2201.02355v1`), proved under standard Lean axioms (see
`MixedCommJacobian.lean` for Proposition 3.10  and its boundary
counterexample):

## Main declarations

- `Papers.arxiv_2201_02355.uncurriedMvPedsCommField`,
  `Papers.arxiv_2201_02355.uncurriedMvPedsMixedCommField`,
  `Papers.arxiv_2201_02355.uncurriedMvPedsNoncommField`,
  `Papers.arxiv_2201_02355.uniformVecState`, `Papers.arxiv_2201_02355.jacobianBlock`.
- `Papers.arxiv_2201_02355.differentiable_of_entire_mvSeries`,
  `Papers.arxiv_2201_02355.partialDeriv_of_entire_mvSeries`.
- `Papers.arxiv_2201_02355.mvPedsComm_jacobianBlock_at_uniform`,
  `Papers.arxiv_2201_02355.prop_noncomm_jacobian`.

## Source correspondence

- `Draft_JNS.tex:1040-1067`:
  `mvPedsComm_jacobianBlock_at_uniform`.
- `Draft_JNS.tex:1133-1189` (Proposition 3.11): `prop_noncomm_jacobian`.

## Formalization Notes

None for the standard commutative and non-commutative multivariate Jacobians.
-/

public section

namespace Papers.arxiv_2201_02355

open Matrix Filter Set
open scoped BigOperators Topology

/-! ### Uncurried multivariate PEDS vector fields, uniform states, and Jacobian blocks -/

/-- Uncurried `mN`-dimensional PEDS vector field for the standard commutative matrix map. -/
noncomputable def uncurriedMvPedsCommField {m N : ℕ} (φ : Fin m → MvPowerSeries (Fin m) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (G : Fin m → (Fin N → ℝ) → (Fin N → ℝ))
    (b : Fin m → Fin N → ℝ) (z : Fin m × Fin N → ℝ) : Fin m × Fin N → ℝ :=
  fun p ↦ mvPedsCommField φ Ω G b (Function.curry z) p.1 p.2

theorem uncurriedMvPedsCommField_def {m N : ℕ} (φ : Fin m → MvPowerSeries (Fin m) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (G : Fin m → (Fin N → ℝ) → (Fin N → ℝ))
    (b : Fin m → Fin N → ℝ) :
    uncurriedMvPedsCommField φ Ω G b =
      fun z p ↦ mvPedsCommField φ Ω G b (Function.curry z) p.1 p.2 := by rfl

@[simp, grind =]
theorem uncurriedMvPedsCommField_apply {m N : ℕ} (φ : Fin m → MvPowerSeries (Fin m) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (G : Fin m → (Fin N → ℝ) → (Fin N → ℝ))
    (b : Fin m → Fin N → ℝ) (z : Fin m × Fin N → ℝ) (p : Fin m × Fin N) :
    uncurriedMvPedsCommField φ Ω G b z p =
      mvPedsCommField φ Ω G b (Function.curry z) p.1 p.2 := by rfl

/-- Uncurried `mN`-dimensional PEDS vector field for the mixed commutative matrix map. -/
noncomputable def uncurriedMvPedsMixedCommField {m N : ℕ} (φ : Fin m → MvPowerSeries (Fin m) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (G : Fin m → (Fin N → ℝ) → (Fin N → ℝ))
    (b : Fin m → Fin N → ℝ) (z : Fin m × Fin N → ℝ) : Fin m × Fin N → ℝ :=
  fun p ↦ mvPedsMixedCommField φ Ω G b (Function.curry z) p.1 p.2

theorem uncurriedMvPedsMixedCommField_def {m N : ℕ} (φ : Fin m → MvPowerSeries (Fin m) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (G : Fin m → (Fin N → ℝ) → (Fin N → ℝ))
    (b : Fin m → Fin N → ℝ) :
    uncurriedMvPedsMixedCommField φ Ω G b =
      fun z p ↦ mvPedsMixedCommField φ Ω G b (Function.curry z) p.1 p.2 := by rfl

@[simp, grind =]
theorem uncurriedMvPedsMixedCommField_apply {m N : ℕ} (φ : Fin m → MvPowerSeries (Fin m) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (G : Fin m → (Fin N → ℝ) → (Fin N → ℝ))
    (b : Fin m → Fin N → ℝ) (z : Fin m × Fin N → ℝ) (p : Fin m × Fin N) :
    uncurriedMvPedsMixedCommField φ Ω G b z p =
      mvPedsMixedCommField φ Ω G b (Function.curry z) p.1 p.2 := by rfl

/-- Uncurried `mN`-dimensional PEDS vector field for the standard non-commutative matrix map. -/
noncomputable def uncurriedMvPedsNoncommField {m N : ℕ} (φ : Fin m → MvPowerSeries (Fin m) ℝ)
    (S : VariableOrdering m) (Ω : Matrix (Fin N) (Fin N) ℝ)
    (G : Fin m → (Fin N → ℝ) → (Fin N → ℝ)) (b : Fin m → Fin N → ℝ)
    (z : Fin m × Fin N → ℝ) : Fin m × Fin N → ℝ :=
  fun p ↦ mvPedsNoncommField φ S Ω G b (Function.curry z) p.1 p.2

theorem uncurriedMvPedsNoncommField_def {m N : ℕ} (φ : Fin m → MvPowerSeries (Fin m) ℝ)
    (S : VariableOrdering m) (Ω : Matrix (Fin N) (Fin N) ℝ)
    (G : Fin m → (Fin N → ℝ) → (Fin N → ℝ)) (b : Fin m → Fin N → ℝ) :
    uncurriedMvPedsNoncommField φ S Ω G b =
      fun z p ↦ mvPedsNoncommField φ S Ω G b (Function.curry z) p.1 p.2 := by rfl

@[simp, grind =]
theorem uncurriedMvPedsNoncommField_apply {m N : ℕ} (φ : Fin m → MvPowerSeries (Fin m) ℝ)
    (S : VariableOrdering m) (Ω : Matrix (Fin N) (Fin N) ℝ)
    (G : Fin m → (Fin N → ℝ) → (Fin N → ℝ)) (b : Fin m → Fin N → ℝ)
    (z : Fin m × Fin N → ℝ) (p : Fin m × Fin N) :
    uncurriedMvPedsNoncommField φ S Ω G b z p =
      mvPedsNoncommField φ S Ω G b (Function.curry z) p.1 p.2 := by rfl

/-- Homogeneous extended state `X_r = x_r 1` in `Fin m × Fin N → ℝ` lifted from
`x : Fin m → ℝ`. -/
def uniformVecState {m : ℕ} (N : ℕ) (x : Fin m → ℝ) : Fin m × Fin N → ℝ := fun p ↦ x p.1

theorem uniformVecState_def {m : ℕ} (N : ℕ) (x : Fin m → ℝ) :
    uniformVecState N x = fun p ↦ x p.1 := by rfl

@[simp, grind =]
theorem uniformVecState_apply {m : ℕ} (N : ℕ) (x : Fin m → ℝ) (p : Fin m × Fin N) :
    uniformVecState N x p = x p.1 := by rfl

theorem curry_uniformVecState {m : ℕ} (N : ℕ) (x : Fin m → ℝ) :
    Function.curry (uniformVecState N x) = fun r ↦ x r • onesVec N := by
  ext r s; simp [uniformVecState_apply, onesVec_apply]

/-- The `(i, j)` block of size `N × N` extracted from an `(m × N) × (m × N)` Jacobian matrix. -/
def jacobianBlock {m N : ℕ} (J : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ)
    (i j : Fin m) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k s ↦ J (i, k) (j, s)

theorem jacobianBlock_def {m N : ℕ} (J : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ)
    (i j : Fin m) :
    jacobianBlock J i j = Matrix.of fun k s ↦ J (i, k) (j, s) := by rfl

@[simp, grind =]
theorem jacobianBlock_apply {m N : ℕ} (J : Matrix (Fin m × Fin N) (Fin m × Fin N) ℝ)
    (i j : Fin m) (k s : Fin N) :
    jacobianBlock J i j k s = J (i, k) (j, s) := by rfl

/-- Evaluates the `(i, j)` Jacobian block from a known Fréchet derivative `L` at `z`. -/
theorem jacobianBlock_eq_of_hasFDerivAt {m N : ℕ}
    {F : (Fin m × Fin N → ℝ) → (Fin m × Fin N → ℝ)}
    {L : (Fin m × Fin N → ℝ) →L[ℝ] (Fin m × Fin N → ℝ)}
    {z : Fin m × Fin N → ℝ} (hF : HasFDerivAt F L z) (i j : Fin m) :
    jacobianBlock (jacobianMatrix F z) i j =
      Matrix.of fun k s ↦ L (Pi.single (j, s) 1) (i, k) := by
  ext k s
  rw [jacobianBlock_apply, HasFDerivAt.jacobianMatrix_eq hF, LinearMap.toMatrix'_apply]
  rfl

private lemma norm_proj_pi_le {ι : Type*} [Fintype ι] (i : ι) :
    ‖(ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simpa using norm_le_pi_norm v i

/-- Nonnegativity of `meanVal` for entrywise nonnegative vectors. -/
theorem meanVal_nonneg_of_nonneg {N : ℕ} {v : Fin N → ℝ} (hv : ∀ s, 0 ≤ v s) :
    0 ≤ meanVal v := by
  rw [meanVal_def]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦ hv s)

/-- Upper bound on `meanVal` from a uniform entrywise upper bound. -/
theorem meanVal_le_of_le {N : ℕ} [NeZero N] {v : Fin N → ℝ} {B : ℝ} (hv : ∀ s, v s ≤ B) :
    meanVal v ≤ B := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [meanVal_def]
  calc (N : ℝ)⁻¹ * ∑ s : Fin N, v s ≤ (N : ℝ)⁻¹ * ∑ _s : Fin N, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hv s) (inv_nonneg.mpr hNpos.le)
    _ = B := by simp [← mul_assoc, inv_mul_cancel₀ hNpos.ne']

/-- Upper bound on `|meanVal v|` from a uniform entrywise absolute-value bound. -/
theorem abs_meanVal_le_of_abs_le {N : ℕ} [NeZero N] {v : Fin N → ℝ} {B : ℝ}
    (hv : ∀ s, |v s| ≤ B) : |meanVal v| ≤ B := by
  rw [meanVal_def, abs_mul, abs_of_nonneg (by positivity)]
  calc (N : ℝ)⁻¹ * |∑ s : Fin N, v s| ≤ (N : ℝ)⁻¹ * ∑ s : Fin N, |v s| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = meanVal (fun s ↦ |v s|) := (meanVal_def _).symm
    _ ≤ B := meanVal_le_of_le hv

/-- Monotonicity of finite products of nonnegative real families. -/
theorem finset_prod_le_prod {ι : Type*} (t : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ t, 0 ≤ a i) (hab : ∀ i ∈ t, a i ≤ b i) :
    ∏ i ∈ t, a i ≤ ∏ i ∈ t, b i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert x u hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact mul_le_mul (hab x (Finset.mem_insert_self _ _))
      (ih (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hab i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
      ((ha x (Finset.mem_insert_self _ _)).trans (hab x (Finset.mem_insert_self _ _)))

/-- Interchanges `uniformMeanFieldProj N *ᵥ (· *ᵥ onesVec N)` with an infinite matrix sum. -/
theorem hasSum_uniformMeanFieldProj_mulVec_ones {N : ℕ}
    {M : ℕ → Matrix (Fin N) (Fin N) ℝ} (hsum : Summable M) (r₀ : Fin N) :
    HasSum (fun k : ℕ ↦ (uniformMeanFieldProj N *ᵥ (M k *ᵥ onesVec N)) r₀)
      ((uniformMeanFieldProj N *ᵥ ((∑' k : ℕ, M k) *ᵥ onesVec N)) r₀) := by
  have h_entry : ∀ a b : Fin N, HasSum (fun k : ℕ ↦ M k a b) ((∑' k : ℕ, M k) a b) :=
    fun a b ↦ Pi.hasSum.mp (Pi.hasSum.mp hsum.hasSum a) b
  simp only [Matrix.mulVec, dotProduct]
  exact hasSum_sum fun a _ ↦ (hasSum_sum fun b _ ↦ (h_entry a b).mul_right _).mul_left _

/-- Continuous linear functional computing the empirical mean `meanVal` of `Fin N → ℝ`. -/
noncomputable def meanValCLM (N : ℕ) : (Fin N → ℝ) →L[ℝ] ℝ :=
  (N : ℝ)⁻¹ • ∑ s : Fin N, ContinuousLinearMap.proj s

@[simp, grind =]
theorem meanValCLM_apply {N : ℕ} (v : Fin N → ℝ) : meanValCLM N v = meanVal v := by
  simp [meanValCLM, sum_apply, smul_eq_mul, meanVal_def]

/-- Operator norm bound `‖meanValCLM N‖ ≤ 1`. -/
theorem norm_meanValCLM_le {N : ℕ} [NeZero N] : ‖meanValCLM N‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [meanValCLM_apply, Real.norm_eq_abs, one_mul]
    exact abs_meanVal_le_of_abs_le fun s ↦ norm_le_pi_norm v s

/-! ### Entire multivariate Taylor series differentiation -/

private lemma succ_mul_pow_le_add_one_pow {R : ℝ} (hR : 0 ≤ R) (k : ℕ) :
    (k + 1 : ℝ) * R ^ k ≤ (R + 1) ^ (k + 1) := by
  induction k with
  | zero => simp [hR]
  | succ k ih =>
    have h1 := mul_le_mul_of_nonneg_left ih hR
    have h2 : R ^ (k + 1) ≤ (R + 1) ^ (k + 1) := pow_le_pow_left₀ hR (by linarith) (k + 1)
    calc ((k + 1 : ℕ) + 1 : ℝ) * R ^ (k + 1) = R * ((k + 1 : ℝ) * R ^ k) + R ^ (k + 1) := by
          push_cast; rw [pow_succ]; ring
      _ ≤ R * (R + 1) ^ (k + 1) + (R + 1) ^ (k + 1) := add_le_add h1 h2
      _ = (R + 1) ^ (k + 2) := by rw [pow_succ]; ring

/-- Majorant summability for differentiated homogeneous degree norms of an entire series. -/
theorem summable_mvDegreeNorm_succ_mul_pow {m : ℕ} {ψ : MvPowerSeries (Fin m) ℝ}
    (hconv : ∀ R : ℝ, 0 ≤ R → Summable (fun k : ℕ ↦ mvDegreeNorm ψ k * R ^ k))
    {R : ℝ} (hR : 0 ≤ R) :
    Summable (fun k : ℕ ↦ mvDegreeNorm ψ (k + 1) * ((k + 1 : ℝ) * R ^ k)) :=
  Summable.of_nonneg_of_le (fun k ↦ by positivity [mvDegreeNorm_nonneg ψ (k + 1)])
    (fun k ↦ mul_le_mul_of_nonneg_left (succ_mul_pow_le_add_one_pow hR k)
      (mvDegreeNorm_nonneg ψ (k + 1)))
    ((summable_nat_add_iff 1).mpr (hconv (R + 1) (by positivity)))

private noncomputable def monomialFDeriv (m : ℕ) (α : Fin m →₀ ℕ) (x : Fin m → ℝ) :
    (Fin m → ℝ) →L[ℝ] ℝ :=
  ∑ r : Fin m, (∏ s ∈ Finset.univ.erase r, x s ^ α s) •
    ((α r : ℝ) * x r ^ (α r - 1)) • ContinuousLinearMap.proj r

private lemma norm_monomialFDeriv_le {m k : ℕ} {α : Fin m →₀ ℕ}
    (hα : α ∈ homogeneousFinsupps m k) {R : ℝ} (hR : 0 ≤ R) {x : Fin m → ℝ}
    (hx : ∀ r : Fin m, |x r| ≤ R) :
    ‖monomialFDeriv m α x‖ ≤ (k : ℝ) * R ^ (k - 1) := by
  have hsum : ∑ r : Fin m, α r = k := mem_homogeneousFinsupps_iff.mp hα
  calc ‖monomialFDeriv m α x‖
      ≤ ∑ r : Fin m, ‖(∏ s ∈ Finset.univ.erase r, x s ^ α s) •
          ((α r : ℝ) * x r ^ (α r - 1)) • (ContinuousLinearMap.proj r : (Fin m → ℝ) →L[ℝ] ℝ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ r : Fin m, (α r : ℝ) * R ^ (k - 1) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rcases Nat.eq_zero_or_pos (α r) with hr0 | hrpos
        · simp [hr0]
        · have herase : ∏ s ∈ Finset.univ.erase r, |x s| ^ α s ≤
              ∏ s ∈ Finset.univ.erase r, R ^ α s :=
            finset_prod_le_prod _ (fun _ _ ↦ by positivity) fun s _ ↦
              pow_le_pow_left₀ (abs_nonneg _) (hx s) (α s)
          have hpow := pow_le_pow_left₀ (abs_nonneg _) (hx r) (α r - 1)
          have hexp : (∑ s ∈ Finset.univ.erase r, α s) + (α r - 1) = k - 1 := by
            have := Finset.sum_erase_add Finset.univ (fun s ↦ α s) (Finset.mem_univ r); omega
          have hproj := norm_proj_pi_le r
          calc ‖(∏ s ∈ Finset.univ.erase r, x s ^ α s) • ((α r : ℝ) * x r ^ (α r - 1)) •
                  (ContinuousLinearMap.proj r : (Fin m → ℝ) →L[ℝ] ℝ)‖
              = (∏ s ∈ Finset.univ.erase r, |x s| ^ α s) * ((α r : ℝ) * |x r| ^ (α r - 1)) *
                  ‖(ContinuousLinearMap.proj r : (Fin m → ℝ) →L[ℝ] ℝ)‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Finset.abs_prod, Real.norm_eq_abs,
                  abs_mul, Nat.abs_cast, abs_pow]
                simp_rw [abs_pow]; ring
            _ ≤ (∏ s ∈ Finset.univ.erase r, R ^ α s) * ((α r : ℝ) * R ^ (α r - 1)) * 1 := by
                gcongr
            _ = (α r : ℝ) * R ^ (k - 1) := by
                rw [Finset.prod_pow_eq_pow_sum (Finset.univ.erase r) α R, mul_one, mul_left_comm,
                  ← pow_add, hexp]
    _ = (k : ℝ) * R ^ (k - 1) := by rw [← Finset.sum_mul, ← Nat.cast_sum, hsum]

private noncomputable def homogeneousFDeriv {m : ℕ} (ψ : MvPowerSeries (Fin m) ℝ)
    (k : ℕ) (x : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] ℝ :=
  ∑ α ∈ homogeneousFinsupps m k, MvPowerSeries.coeff α ψ • monomialFDeriv m α x

private lemma norm_homogeneousFDeriv_le {m k : ℕ} (ψ : MvPowerSeries (Fin m) ℝ)
    {R : ℝ} (hR : 0 ≤ R) {x : Fin m → ℝ} (hx : x ∈ Metric.ball (0 : Fin m → ℝ) R) :
    ‖homogeneousFDeriv ψ k x‖ ≤ mvDegreeNorm ψ k * ((k : ℝ) * R ^ (k - 1)) := by
  have hxR : ∀ r : Fin m, |x r| ≤ R := fun r ↦
    (norm_le_pi_norm x r).trans (by simpa [dist_zero_right] using (Metric.mem_ball.mp hx).le)
  calc ‖homogeneousFDeriv ψ k x‖
      ≤ ∑ α ∈ homogeneousFinsupps m k, |MvPowerSeries.coeff α ψ| * ((k : ℝ) * R ^ (k - 1)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun α hα ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (norm_monomialFDeriv_le hα hR hxR) (abs_nonneg _))
    _ = mvDegreeNorm ψ k * ((k : ℝ) * R ^ (k - 1)) := by rw [← Finset.sum_mul, mvDegreeNorm_def]

private lemma hasFDerivAt_of_entire_mvSeries {m : ℕ} {ψ : MvPowerSeries (Fin m) ℝ}
    {g : (Fin m → ℝ) → ℝ}
    (hconv : ∀ R : ℝ, 0 ≤ R → Summable (fun k : ℕ ↦ mvDegreeNorm ψ k * R ^ k))
    (hg : ∀ x : Fin m → ℝ, HasSum (fun k : ℕ ↦ mvHomogeneousEval ψ k x) (g x))
    (x : Fin m → ℝ) :
    HasFDerivAt g (∑' k : ℕ, homogeneousFDeriv ψ k x) x := by
  let R : ℝ := ‖x‖ + 1
  have hR : 0 < R := by positivity
  let u : ℕ → ℝ | 0 => 0 | k + 1 => mvDegreeNorm ψ (k + 1) * ((k + 1 : ℝ) * R ^ k)
  have hu : Summable u :=
    (summable_nat_add_iff 1).mp (summable_mvDegreeNorm_succ_mul_pow hconv hR.le)
  have hterm : ∀ k : ℕ, ∀ y ∈ Metric.ball (0 : Fin m → ℝ) R,
      HasFDerivAt (mvHomogeneousEval ψ k) (homogeneousFDeriv ψ k y) y := fun k y _ ↦ by
    have hev : mvHomogeneousEval ψ k = fun w ↦
        ∑ α ∈ homogeneousFinsupps m k, MvPowerSeries.coeff α ψ * ∏ r : Fin m, w r ^ α r :=
      funext fun w ↦ mvHomogeneousEval_def ψ k w
    rw [hev]
    exact HasFDerivAt.fun_sum fun α _ ↦
      (TauCeti.hasFDerivAt_prod_comp_eval fun r ↦ hasDerivAt_pow (α r) (y r)).const_smul
        (MvPowerSeries.coeff α ψ)
  have hx : x ∈ Metric.ball (0 : Fin m → ℝ) R := by simp [Metric.mem_ball, dist_zero_right, R]
  have htsum := hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : Fin m → ℝ) R).isPreconnected hterm
    (by rintro (_ | k) y hy
        · simp [homogeneousFDeriv, monomialFDeriv, u]
        · exact (norm_homogeneousFDeriv_le ψ hR.le hy).trans_eq (by simp [u]))
    (Metric.mem_ball_self hR) (hg 0).summable hx
  rwa [show (fun y : Fin m → ℝ ↦ ∑' k : ℕ, mvHomogeneousEval ψ k y) = g from
    funext fun y ↦ (hg y).tsum_eq] at htsum

/-- Every function represented by an everywhere-convergent multivariate power series is
Fréchet differentiable everywhere on `Fin m → ℝ`. -/
theorem differentiable_of_entire_mvSeries {m : ℕ} {ψ : MvPowerSeries (Fin m) ℝ}
    {g : (Fin m → ℝ) → ℝ}
    (hconv : ∀ R : ℝ, 0 ≤ R → Summable (fun k : ℕ ↦ mvDegreeNorm ψ k * R ^ k))
    (hg : ∀ x : Fin m → ℝ, HasSum (fun k : ℕ ↦ mvHomogeneousEval ψ k x) (g x)) :
    Differentiable ℝ g :=
  fun x ↦ (hasFDerivAt_of_entire_mvSeries hconv hg x).differentiableAt

/-- Term-by-term partial derivative formula for an entire multivariate power series. -/
theorem partialDeriv_of_entire_mvSeries {m : ℕ} {ψ : MvPowerSeries (Fin m) ℝ}
    {g : (Fin m → ℝ) → ℝ}
    (hconv : ∀ R : ℝ, 0 ≤ R → Summable (fun k : ℕ ↦ mvDegreeNorm ψ k * R ^ k))
    (hg : ∀ x : Fin m → ℝ, HasSum (fun k : ℕ ↦ mvHomogeneousEval ψ k x) (g x))
    (j : Fin m) (x : Fin m → ℝ) :
    partialDeriv j g x =
      ∑' k : ℕ, ∑ α ∈ homogeneousFinsupps m (k + 1), MvPowerSeries.coeff α ψ *
        ((∏ s ∈ Finset.univ.erase j, x s ^ α s) * ((α j : ℝ) * x j ^ (α j - 1))) := by
  let R : ℝ := ‖x‖ + 1
  have hR : 0 < R := by positivity
  let u : ℕ → ℝ | 0 => 0 | k + 1 => mvDegreeNorm ψ (k + 1) * ((k + 1 : ℝ) * R ^ k)
  have hu : Summable u :=
    (summable_nat_add_iff 1).mp (summable_mvDegreeNorm_succ_mul_pow hconv hR.le)
  have hx : x ∈ Metric.ball (0 : Fin m → ℝ) R := by simp [Metric.mem_ball, dist_zero_right, R]
  have hsum_deriv : Summable (fun k : ℕ ↦ homogeneousFDeriv ψ k x) :=
    Summable.of_norm_bounded hu fun k ↦ by
      rcases k with _ | k
      · simp [homogeneousFDeriv, monomialFDeriv, u]
      · exact (norm_homogeneousFDeriv_le ψ hR.le hx).trans_eq (by simp [u])
  have htsum0 := (hsum_deriv.map (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1))
    (ContinuousLinearMap.continuous _)).tsum_eq_zero_add
  simp only [Function.comp_apply] at htsum0
  rw [partialDeriv_def, (hasFDerivAt_of_entire_mvSeries hconv hg x).fderiv,
    ← ContinuousLinearMap.apply_apply (𝕜 := ℝ) (Pi.single j 1),
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).map_tsum hsum_deriv, htsum0]
  have hzero : (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) (homogeneousFDeriv ψ 0 x) = 0 := by
    simp [homogeneousFDeriv, monomialFDeriv]
  rw [hzero, zero_add]
  refine tsum_congr fun k ↦ ?_
  simp [homogeneousFDeriv, monomialFDeriv, Pi.single_apply, smul_eq_mul, mul_comm]

/-! ### Standard commuting multivariate fixed-point Jacobian -/

/-- Node-`s` coordinate slice map `z ↦ (r ↦ z (r, s))` as a continuous linear map. -/
noncomputable def coordSliceCLM (m N : ℕ) (s : Fin N) :
    (Fin m × Fin N → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun r : Fin m ↦ ContinuousLinearMap.proj (r, s)

@[simp, grind =]
theorem coordSliceCLM_apply (m N : ℕ) (s : Fin N) (z : Fin m × Fin N → ℝ) (r : Fin m) :
    coordSliceCLM m N s z r = z (r, s) := by rfl

/-- Row `(i, k)` of the block-diagonal linear decay operator `z ↦ (Q i *ᵥ Function.curry z i) k`. -/
noncomputable def linearDecayRowCLM {m N : ℕ} (Q : Fin m → Matrix (Fin N) (Fin N) ℝ)
    (i : Fin m) (k : Fin N) : (Fin m × Fin N → ℝ) →L[ℝ] ℝ :=
  ∑ s : Fin N, Q i k s • ContinuousLinearMap.proj (i, s)

theorem linearDecayRowCLM_apply {m N : ℕ} (Q : Fin m → Matrix (Fin N) (Fin N) ℝ)
    (i : Fin m) (k : Fin N) (z : Fin m × Fin N → ℝ) :
    linearDecayRowCLM Q i k z = ∑ s : Fin N, Q i k s * z (i, s) := by
  simp [linearDecayRowCLM, smul_eq_mul]

theorem linearDecayRowCLM_apply_single {m N : ℕ} (Q : Fin m → Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin m) (k s₀ : Fin N) :
    linearDecayRowCLM Q i k (Pi.single (j, s₀) 1) = if i = j then Q i k s₀ else 0 := by
  rw [linearDecayRowCLM_apply]
  by_cases hij : i = j
  · subst hij; simp [Pi.single_apply]
  · simp [hij]

private lemma hasFDerivAt_uncurriedMvPedsCommField_at_uniform {m N : ℕ}
    {φ : Fin m → MvPowerSeries (Fin m) ℝ} {f : Fin m → (Fin m → ℝ) → ℝ}
    (hconv : ∀ (i : Fin m) (R : ℝ), 0 ≤ R → Summable (fun k : ℕ ↦ mvDegreeNorm (φ i) k * R ^ k))
    (hf : ∀ (i : Fin m) (x : Fin m → ℝ), HasSum (fun k : ℕ ↦ mvHomogeneousEval (φ i) k x) (f i x))
    (Q : Fin m → Matrix (Fin N) (Fin N) ℝ) (xStar : Fin m → ℝ) :
    HasFDerivAt
      (uncurriedMvPedsCommField φ (uniformMeanFieldProj N) (fun r X_r ↦ Q r *ᵥ X_r)
        (fun _ ↦ onesVec N))
      (ContinuousLinearMap.pi fun p : Fin m × Fin N ↦
        (N : ℝ)⁻¹ • (∑ s : Fin N, (fderiv ℝ (f p.1) xStar).comp (coordSliceCLM m N s)) +
          linearDecayRowCLM Q p.1 p.2)
      (uniformVecState N xStar) := by
  rw [hasFDerivAt_pi]
  rintro ⟨i, k⟩
  have heq : (fun z ↦ uncurriedMvPedsCommField φ (uniformMeanFieldProj N) (fun r X_r ↦ Q r *ᵥ X_r)
      (fun _ ↦ onesVec N) z (i, k)) =
      fun z ↦ (N : ℝ)⁻¹ * ∑ s : Fin N, f i (coordSliceCLM m N s z) +
        linearDecayRowCLM Q i k z := by
    ext z
    rw [uncurriedMvPedsCommField_apply, mvPedsCommField_apply,
      mvCommMatrixMap_eq_diagMat (fun s ↦ hf i (fun r ↦ Function.curry z r s)),
      diagMat_mulVec_ones, uniformMeanFieldProj_mulVec]
    have hcs : ∀ s : Fin N, coordSliceCLM m N s z = fun r ↦ z (r, s) := fun _ ↦ rfl
    simp [meanVal_def, linearDecayRowCLM_apply, Matrix.mulVec, dotProduct, hcs]
  rw [heq]
  have hfi := differentiable_of_entire_mvSeries (hconv i) (hf i)
  have hslice : ∀ s : Fin N, coordSliceCLM m N s (uniformVecState N xStar) = xStar := fun _ ↦ rfl
  exact ((HasFDerivAt.fun_sum fun s _ ↦
    (hslice s ▸ (hfi xStar).hasFDerivAt).comp (uniformVecState N xStar)
      (coordSliceCLM m N s).hasFDerivAt).const_smul (N : ℝ)⁻¹).add
    (linearDecayRowCLM Q i k).hasFDerivAt

/-- Differentiability of `uncurriedMvPedsCommField` at every uniform equilibrium state under the
uniform mean-field projector. -/
theorem differentiableAt_uncurriedMvPedsCommField_at_uniform {m N : ℕ}
    {φ : Fin m → MvPowerSeries (Fin m) ℝ} {f : Fin m → (Fin m → ℝ) → ℝ}
    (hconv : ∀ (i : Fin m) (R : ℝ), 0 ≤ R → Summable (fun k : ℕ ↦ mvDegreeNorm (φ i) k * R ^ k))
    (hf : ∀ (i : Fin m) (x : Fin m → ℝ), HasSum (fun k : ℕ ↦ mvHomogeneousEval (φ i) k x) (f i x))
    (Q : Fin m → Matrix (Fin N) (Fin N) ℝ) (xStar : Fin m → ℝ) :
    DifferentiableAt ℝ
      (uncurriedMvPedsCommField φ (uniformMeanFieldProj N) (fun r X_r ↦ Q r *ᵥ X_r)
        (fun _ ↦ onesVec N))
      (uniformVecState N xStar) :=
  (hasFDerivAt_uncurriedMvPedsCommField_at_uniform hconv hf Q xStar).differentiableAt

/-- Standard commuting multivariate fixed-point Jacobian block formula: at `X_r* = x_r* 1` under
`Ω₁`, the `(i, j)` block equals `(∂f_i/∂x_j)(x*) Ω₁ + δ_{ij} Q_i`. -/
theorem mvPedsComm_jacobianBlock_at_uniform {m N : ℕ}
    {φ : Fin m → MvPowerSeries (Fin m) ℝ} {f : Fin m → (Fin m → ℝ) → ℝ}
    (hconv : ∀ (i : Fin m) (R : ℝ), 0 ≤ R → Summable (fun k : ℕ ↦ mvDegreeNorm (φ i) k * R ^ k))
    (hf : ∀ (i : Fin m) (x : Fin m → ℝ), HasSum (fun k : ℕ ↦ mvHomogeneousEval (φ i) k x) (f i x))
    (Q : Fin m → Matrix (Fin N) (Fin N) ℝ) (xStar : Fin m → ℝ) (i j : Fin m) :
    jacobianBlock
        (jacobianMatrix
          (uncurriedMvPedsCommField φ (uniformMeanFieldProj N) (fun r X_r ↦ Q r *ᵥ X_r)
            (fun _ ↦ onesVec N))
          (uniformVecState N xStar))
        i j =
      partialDeriv j (f i) xStar • uniformMeanFieldProj N + (if i = j then Q i else 0) := by
  rw [jacobianBlock_eq_of_hasFDerivAt
    (hasFDerivAt_uncurriedMvPedsCommField_at_uniform hconv hf Q xStar) i j]
  ext k s₀
  rw [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    uniformMeanFieldProj_apply]
  have hsingle : ∀ s : Fin N, coordSliceCLM m N s (Pi.single (j, s₀) 1) =
      if s = s₀ then Pi.single j 1 else 0 := fun s ↦ by
    ext r; by_cases hs : s = s₀
    · subst hs; simp [coordSliceCLM_apply, Pi.single_apply]
    · simp [coordSliceCLM_apply, hs]
  simp only [ContinuousLinearMap.pi_apply, add_apply, smul_apply, sum_apply,
    ContinuousLinearMap.comp_apply, hsingle, linearDecayRowCLM_apply_single, smul_eq_mul]
  have hsum : ∑ s : Fin N, fderiv ℝ (f i) xStar (if s = s₀ then Pi.single j 1 else 0) =
      fderiv ℝ (f i) xStar (Pi.single j 1) := by
    rw [Finset.sum_eq_single s₀]
    · simp
    · intro s _ hs; simp [hs]
    · intro hs; exact (hs (Finset.mem_univ s₀)).elim
  rw [hsum, partialDeriv_def]
  by_cases hij : i = j <;> simp [hij, mul_comm]

/-! ### Proposition 3.9 (`Draft_JNS.tex:1133-1189`) — non-commutative fixed-point Jacobian -/

private lemma orderedMatrixMonomial_uniformMeanFieldProj_mulVec_ones {m N : ℕ}
    (S : VariableOrdering m) (X : Fin m → Fin N → ℝ) (α : Fin m → ℕ) :
    orderedMatrixMonomial S (uniformMeanFieldProj N) X α *ᵥ onesVec N =
      (∏ r : Fin m, meanVal (X r) ^ α r) • onesVec N := by
  have hfac : ∀ σ : Equiv.Perm (Fin m),
      matrixFactorProduct (uniformMeanFieldProj N) X α σ *ᵥ onesVec N =
        (∏ r : Fin m, meanVal (X r) ^ α r) • onesVec N := fun σ ↦ by
    have hl : ∀ l : List (Fin m),
        (l.map fun r ↦ (uniformMeanFieldProj N * diagMat (X (σ r))) ^ α (σ r)).prod *ᵥ
          onesVec N = (l.map fun r ↦ meanVal (X (σ r)) ^ α (σ r)).prod • onesVec N := fun l ↦ by
      induction l with
      | nil => simp
      | cons hd tl ih =>
        rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
          pow_uniformMeanFieldProj_mul_diagMat_mulVec_ones, smul_smul, List.map_cons,
          List.prod_cons, mul_comm]
    rw [matrixFactorProduct_def, List.ofFn_eq_map, hl, ← List.ofFn_eq_map, List.prod_ofFn,
      Equiv.prod_comp σ (fun r ↦ meanVal (X r) ^ α r)]
  rw [orderedMatrixMonomial_def, Matrix.sum_mulVec]
  simp_rw [Matrix.smul_mulVec, hfac, ← Finset.sum_smul, S.sum_weights, one_smul]

private noncomputable def coordMeanCLM (m N : ℕ) : (Fin m × Fin N → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun r : Fin m ↦ (meanValCLM N).comp
    (ContinuousLinearMap.pi fun s : Fin N ↦ ContinuousLinearMap.proj (r, s))

private lemma coordMeanCLM_apply {m N : ℕ} (z : Fin m × Fin N → ℝ) (r : Fin m) :
    coordMeanCLM m N z r = meanVal (Function.curry z r) := by
  simp only [coordMeanCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    meanValCLM_apply]; rfl

private lemma uncurriedMvPedsNoncommField_eq {m N : ℕ} [NeZero N]
    {φ : Fin m → MvPowerSeries (Fin m) ℝ} {f : Fin m → (Fin m → ℝ) → ℝ}
    (hconv : ∀ (i : Fin m) (R : ℝ), 0 ≤ R → Summable (fun k : ℕ ↦ mvDegreeNorm (φ i) k * R ^ k))
    (hf : ∀ (i : Fin m) (x : Fin m → ℝ), HasSum (fun k : ℕ ↦ mvHomogeneousEval (φ i) k x) (f i x))
    (S : VariableOrdering m) (Q : Fin m → Matrix (Fin N) (Fin N) ℝ)
    (z : Fin m × Fin N → ℝ) (i : Fin m) (k : Fin N) :
    uncurriedMvPedsNoncommField φ S (uniformMeanFieldProj N) (fun r X_r ↦ Q r *ᵥ X_r)
      (fun _ ↦ onesVec N) z (i, k) =
      f i (coordMeanCLM m N z) + linearDecayRowCLM Q i k z := by
  let B : ℝ := max 1 (max (N : ℝ) ‖z‖)
  have h1B : 1 ≤ B := le_max_left _ _
  have hNB : (N : ℝ) ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hzB : ∀ p : Fin m × Fin N, |z p| ≤ B := fun p ↦
    (norm_le_pi_norm z p).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hinv1 : (N : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)))
  have hfac1 : ∀ (r : Fin m) (d : ℕ) (a b : Fin N),
      |((uniformMeanFieldProj N * diagMat (Function.curry z r)) ^ d) a b| ≤ B ^ (d + 1) := by
    intro r d a b
    rcases d with _ | d
    · simp only [pow_zero, zero_add, pow_one, Matrix.one_apply]
      split_ifs <;> simp [h1B, zero_le_one.trans h1B]
    · rw [pow_succ_uniformMeanFieldProj_mul_diagMat, Matrix.smul_apply, smul_eq_mul,
        uniformMeanFieldProj_mul_diagMat_apply, abs_mul, abs_mul, abs_pow,
        abs_of_pos (inv_pos.mpr hNpos)]
      calc |meanVal (Function.curry z r)| ^ d * ((N : ℝ)⁻¹ * |Function.curry z r b|)
          ≤ B ^ d * (1 * B) := mul_le_mul
            (pow_le_pow_left₀ (abs_nonneg _) (abs_meanVal_le_of_abs_le fun s ↦ hzB (r, s)) d)
            (mul_le_mul hinv1 (hzB (r, b)) (abs_nonneg _) zero_le_one) (by positivity)
            (pow_nonneg (zero_le_one.trans h1B) d)
        _ ≤ B ^ (d + 1 + 1) := by
            rw [one_mul, ← pow_succ]; exact pow_le_pow_right₀ h1B (Nat.le_succ _)
  have hlist_le : ∀ (σ : Equiv.Perm (Fin m)) (α : Fin m → ℕ) (l : List (Fin m))
      (a b : Fin N),
      |((l.map fun r ↦
          (uniformMeanFieldProj N * diagMat (Function.curry z (σ r))) ^ α (σ r)).prod) a b| ≤
        B ^ ((l.map fun r ↦ α (σ r)).sum + 2 * l.length) := by
    intro σ α l; induction l with
    | nil =>
      intro a b
      simp only [List.map_nil, List.prod_nil, List.sum_nil, List.length_nil, mul_zero, add_zero,
        pow_zero, Matrix.one_apply]
      split_ifs <;> simp
    | cons hd tl ih =>
      intro a b; rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
      calc |∑ c : Fin N,
              ((uniformMeanFieldProj N * diagMat (Function.curry z (σ hd))) ^ α (σ hd)) a c *
              ((tl.map fun r ↦ (uniformMeanFieldProj N * diagMat (Function.curry z (σ r))) ^
                α (σ r)).prod) c b|
          ≤ ∑ _c : Fin N,
              B ^ (α (σ hd) + 1) * B ^ ((tl.map fun r ↦ α (σ r)).sum + 2 * tl.length) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ by
              rw [abs_mul]
              exact mul_le_mul (hfac1 (σ hd) (α (σ hd)) a c) (ih c b) (abs_nonneg _)
                (pow_nonneg (zero_le_one.trans h1B) _))
        _ ≤ B * (B ^ (α (σ hd) + 1) *
              B ^ ((tl.map fun r ↦ α (σ r)).sum + 2 * tl.length)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hNB (by positivity)
        _ = B ^ (((hd :: tl).map fun r ↦ α (σ r)).sum + 2 * (hd :: tl).length) := by
            rw [← pow_add, ← pow_succ']; congr 1
            simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  let W : ℝ := ∑ σ : Equiv.Perm (Fin m), |S.weights σ|
  have hsum_mat : Summable fun n : ℕ ↦ ∑ α ∈ homogeneousFinsupps m n,
      MvPowerSeries.coeff α (φ i) •
        orderedMatrixMonomial S (uniformMeanFieldProj N) (Function.curry z) (fun r ↦ α r) := by
    change Summable fun n : ℕ ↦ fun a b ↦ (∑ α ∈ homogeneousFinsupps m n,
      MvPowerSeries.coeff α (φ i) •
        orderedMatrixMonomial S (uniformMeanFieldProj N) (Function.curry z) (fun r ↦ α r)) a b
    rw [Pi.summable]; intro a; rw [Pi.summable]; intro b
    refine Summable.of_norm_bounded
      ((hconv i B (zero_le_one.trans h1B)).mul_left (W * B ^ (2 * m))) fun n ↦ ?_
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    have hord_le : ∀ α ∈ homogeneousFinsupps m n,
        |orderedMatrixMonomial S (uniformMeanFieldProj N) (Function.curry z) (fun r ↦ α r) a b| ≤
          W * B ^ (2 * m) * B ^ n := fun α hα ↦ by
      have hsum_α : ∑ r : Fin m, α r = n := mem_homogeneousFinsupps_iff.mp hα
      rw [orderedMatrixMonomial_def, Matrix.sum_apply]
      calc |∑ σ : Equiv.Perm (Fin m), S.weights σ *
              matrixFactorProduct (uniformMeanFieldProj N) (Function.curry z) (fun r ↦ α r) σ a b|
          ≤ ∑ σ : Equiv.Perm (Fin m), |S.weights σ| * (B ^ (2 * m) * B ^ n) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ by
              rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              rw [matrixFactorProduct_def, List.ofFn_eq_map]
              refine (hlist_le σ (fun r ↦ α r) (List.finRange m) a b).trans_eq ?_
              have hfn : ((List.finRange m).map fun r ↦ α (σ r)) =
                  List.ofFn (fun r : Fin m ↦ α (σ r)) := (List.ofFn_eq_map).symm
              rw [show ((List.finRange m).map fun r ↦ α (σ r)).sum = n by
                rw [hfn, List.sum_ofFn, Equiv.sum_comp σ (fun r ↦ α r), hsum_α],
                List.length_finRange, add_comm, pow_add])
        _ = W * B ^ (2 * m) * B ^ n := by rw [← Finset.sum_mul, mul_assoc]
    calc |∑ α ∈ homogeneousFinsupps m n, MvPowerSeries.coeff α (φ i) *
            orderedMatrixMonomial S (uniformMeanFieldProj N) (Function.curry z)
              (fun r ↦ α r) a b|
        ≤ ∑ α ∈ homogeneousFinsupps m n,
            |MvPowerSeries.coeff α (φ i)| * (W * B ^ (2 * m) * B ^ n) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α hα ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hord_le α hα) (abs_nonneg _))
      _ = W * B ^ (2 * m) * (mvDegreeNorm (φ i) n * B ^ n) := by
          rw [← Finset.sum_mul, mvDegreeNorm_def]; ring
  rw [uncurriedMvPedsNoncommField_apply, mvPedsNoncommField_apply, mvNoncommMatrixMap_def,
    Pi.add_apply, ← (hasSum_uniformMeanFieldProj_mulVec_ones hsum_mat k).tsum_eq]
  have htsum_eq :
      (∑' n : ℕ, (uniformMeanFieldProj N *ᵥ ((∑ α ∈ homogeneousFinsupps m n,
        MvPowerSeries.coeff α (φ i) •
          orderedMatrixMonomial S (uniformMeanFieldProj N) (Function.curry z)
            (fun r ↦ α r)) *ᵥ onesVec N)) k) =
      f i (coordMeanCLM m N z) := by
    rw [← (hf i (coordMeanCLM m N z)).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [Matrix.sum_mulVec, Matrix.mulVec_sum, Finset.sum_apply, mvHomogeneousEval_def]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul,
      orderedMatrixMonomial_uniformMeanFieldProj_mulVec_ones, Matrix.mulVec_smul,
      uniformMeanFieldProj_mulVec_ones, Pi.smul_apply, Pi.smul_apply, onesVec_apply,
      smul_eq_mul, smul_eq_mul, mul_one]
    simp_rw [coordMeanCLM_apply]
  rw [htsum_eq]
  simp [linearDecayRowCLM_apply, Matrix.mulVec, dotProduct]

private lemma hasFDerivAt_uncurriedMvPedsNoncommField_at_uniform {m N : ℕ} [NeZero N]
    {φ : Fin m → MvPowerSeries (Fin m) ℝ} {f : Fin m → (Fin m → ℝ) → ℝ}
    (hconv : ∀ (i : Fin m) (R : ℝ), 0 ≤ R → Summable (fun k : ℕ ↦ mvDegreeNorm (φ i) k * R ^ k))
    (hf : ∀ (i : Fin m) (x : Fin m → ℝ), HasSum (fun k : ℕ ↦ mvHomogeneousEval (φ i) k x) (f i x))
    (S : VariableOrdering m) (Q : Fin m → Matrix (Fin N) (Fin N) ℝ) (xStar : Fin m → ℝ) :
    HasFDerivAt
      (uncurriedMvPedsNoncommField φ S (uniformMeanFieldProj N) (fun r X_r ↦ Q r *ᵥ X_r)
        (fun _ ↦ onesVec N))
      (ContinuousLinearMap.pi fun p : Fin m × Fin N ↦
        (fderiv ℝ (f p.1) xStar).comp (coordMeanCLM m N) + linearDecayRowCLM Q p.1 p.2)
      (uniformVecState N xStar) := by
  rw [hasFDerivAt_pi]
  rintro ⟨i, k⟩
  have heq : (fun z ↦ uncurriedMvPedsNoncommField φ S (uniformMeanFieldProj N)
      (fun r X_r ↦ Q r *ᵥ X_r) (fun _ ↦ onesVec N) z (i, k)) =
      fun z ↦ f i (coordMeanCLM m N z) + linearDecayRowCLM Q i k z :=
    funext fun z ↦ uncurriedMvPedsNoncommField_eq hconv hf S Q z i k
  rw [heq]
  have hfi := differentiable_of_entire_mvSeries (hconv i) (hf i)
  have hmean_x : coordMeanCLM m N (uniformVecState N xStar) = xStar := by
    ext r; rw [coordMeanCLM_apply, curry_uniformVecState, meanVal_smul_ones]
  have hcomp : HasFDerivAt (fun z ↦ f i (coordMeanCLM m N z))
      ((fderiv ℝ (f i) xStar).comp (coordMeanCLM m N)) (uniformVecState N xStar) := by
    simpa [Function.comp_def, hmean_x] using
      (hfi (coordMeanCLM m N (uniformVecState N xStar))).hasFDerivAt.comp
        (uniformVecState N xStar) (coordMeanCLM m N).hasFDerivAt
  exact hcomp.add (linearDecayRowCLM Q i k).hasFDerivAt

/-- Differentiability of `uncurriedMvPedsNoncommField` at every uniform equilibrium state on all
of `ℝ^m` under the uniform mean-field projector, for any variable ordering `S`. -/
theorem differentiableAt_uncurriedMvPedsNoncommField_at_uniform {m N : ℕ} [NeZero N]
    {φ : Fin m → MvPowerSeries (Fin m) ℝ} {f : Fin m → (Fin m → ℝ) → ℝ}
    (hconv : ∀ (i : Fin m) (R : ℝ), 0 ≤ R → Summable (fun k : ℕ ↦ mvDegreeNorm (φ i) k * R ^ k))
    (hf : ∀ (i : Fin m) (x : Fin m → ℝ), HasSum (fun k : ℕ ↦ mvHomogeneousEval (φ i) k x) (f i x))
    (S : VariableOrdering m) (Q : Fin m → Matrix (Fin N) (Fin N) ℝ) (xStar : Fin m → ℝ) :
    DifferentiableAt ℝ
      (uncurriedMvPedsNoncommField φ S (uniformMeanFieldProj N) (fun r X_r ↦ Q r *ᵥ X_r)
        (fun _ ↦ onesVec N))
      (uniformVecState N xStar) :=
  (hasFDerivAt_uncurriedMvPedsNoncommField_at_uniform hconv hf S Q xStar).differentiableAt

/-- For the non-commutative multivariate PEDS under `Ω₁` and any variable ordering `S`, at
`X_r* = x_r* 1` for any `x* ∈ ℝ^m`, the `(i, j)` Jacobian block equals
`(∂f_i/∂x_j)(x*) Ω₁ + δ_{ij} Q_i`. -/
theorem prop_noncomm_jacobian {m N : ℕ} [NeZero N]
    {φ : Fin m → MvPowerSeries (Fin m) ℝ} {f : Fin m → (Fin m → ℝ) → ℝ}
    (hconv : ∀ (i : Fin m) (R : ℝ), 0 ≤ R → Summable (fun k : ℕ ↦ mvDegreeNorm (φ i) k * R ^ k))
    (hf : ∀ (i : Fin m) (x : Fin m → ℝ), HasSum (fun k : ℕ ↦ mvHomogeneousEval (φ i) k x) (f i x))
    (S : VariableOrdering m) (Q : Fin m → Matrix (Fin N) (Fin N) ℝ) (xStar : Fin m → ℝ)
    (i j : Fin m) :
    jacobianBlock
        (jacobianMatrix
          (uncurriedMvPedsNoncommField φ S (uniformMeanFieldProj N) (fun r X_r ↦ Q r *ᵥ X_r)
            (fun _ ↦ onesVec N))
          (uniformVecState N xStar))
        i j =
      partialDeriv j (f i) xStar • uniformMeanFieldProj N + (if i = j then Q i else 0) := by
  rw [jacobianBlock_eq_of_hasFDerivAt
    (hasFDerivAt_uncurriedMvPedsNoncommField_at_uniform hconv hf S Q xStar) i j]
  ext k s₀
  rw [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    uniformMeanFieldProj_apply]
  have hsingle : coordMeanCLM m N (Pi.single (j, s₀) 1) = (N : ℝ)⁻¹ • Pi.single j 1 := by
    ext r
    rw [coordMeanCLM_apply, meanVal_def, Pi.smul_apply, smul_eq_mul]
    by_cases hr : r = j
    · subst hr
      simp only [Function.curry_apply, Pi.single_apply, Prod.mk.injEq, true_and, ite_true,
        mul_one]
      rw [Finset.sum_eq_single s₀]
      · simp
      · intro s _ hs; simp [hs]
      · intro hs; exact (hs (Finset.mem_univ s₀)).elim
    · simp [Function.curry_apply, hr]
  simp only [ContinuousLinearMap.pi_apply, add_apply, ContinuousLinearMap.comp_apply,
    hsingle, linearDecayRowCLM_apply_single, map_smul, smul_eq_mul, partialDeriv_def]
  by_cases hij : i = j <;> simp [hij, mul_comm]

end Papers.arxiv_2201_02355
