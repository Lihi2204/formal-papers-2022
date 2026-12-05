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

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2201_02355.Defs

/-!
# Projective Embedding of Dynamical Systems: Taylor Matrix Maps, Vector Fields, and Jacobians

This module formalizes Section 2.3 of Caravelli,
Traversa, Bonnin, and Bonani, *Projective Embedding of Dynamical Systems: uniform mean field
equations* (`arXiv:2201.02355v1`):

1. **Homogeneous multi-index decomposition**: `homogeneousFinsupps`, `mvDegreeNorm`, and
   `mvHomogeneousEval` matching the degree-grouped Taylor expansion.
2. **Scalar and multivariate matrix maps**: `scalarCommMatrixMap`, `scalarNoncommMatrixMap`,
   `mvCommMatrixMap`, `mvMixedCommMatrixMap`, and
   `mvNoncommMatrixMap`, together with the diagonal representation of
   the standard commutative map and scalar reduction of the mixed
   commutative map on nonnegative states.
3. **PEDS extended vector fields and Jacobian matrix**: single-block and multivariate PEDS vector
   fields (`scalarPedsCommField`, `scalarPedsNoncommField`, `mvPedsCommField`,
   `mvPedsMixedCommField`, `mvPedsNoncommField`), coordinatewise decoupling at the trivial projector
   `Ω = 1`, and the canonical Fréchet Jacobian matrix `jacobianMatrix`.

## Main declarations

- `Papers.arxiv_2201_02355.homogeneousFinsupps`, `Papers.arxiv_2201_02355.mvDegreeNorm`,
  `Papers.arxiv_2201_02355.mvHomogeneousEval`.
- `Papers.arxiv_2201_02355.scalarCommMatrixMap`,
  `Papers.arxiv_2201_02355.scalarNoncommMatrixMap`,
  `Papers.arxiv_2201_02355.scalarCommMatrixMap_eq_diagMat`.
- `Papers.arxiv_2201_02355.mvCommMatrixMap`, `Papers.arxiv_2201_02355.mvMixedCommMatrixMap`,
  `Papers.arxiv_2201_02355.mvNoncommMatrixMap`,
  `Papers.arxiv_2201_02355.mvCommMatrixMap_eq_diagMat`,
  `Papers.arxiv_2201_02355.mvMixedCommMatrixMap_fin_one_eq_scalarNoncomm`.
- `Papers.arxiv_2201_02355.scalarPedsCommField`,
  `Papers.arxiv_2201_02355.scalarPedsNoncommField`,
  `Papers.arxiv_2201_02355.mvPedsCommField`,
  `Papers.arxiv_2201_02355.mvPedsMixedCommField`,
  `Papers.arxiv_2201_02355.mvPedsNoncommField`,
  `Papers.arxiv_2201_02355.mvPedsNoncommField_one_eq_coordwise`.
- `Papers.arxiv_2201_02355.jacobianMatrix`, `Papers.arxiv_2201_02355.partialDeriv`.

## Source correspondence

- `Draft_JNS.tex:355-418`: `homogeneousFinsupps`, `mvDegreeNorm`, `mvHomogeneousEval`,
  `scalarCommMatrixMap`, `scalarNoncommMatrixMap`, `scalarCommMatrixMap_eq_diagMat`,
  `mvCommMatrixMap`, `mvCommMatrixMap_eq_diagMat`, `mvMixedCommMatrixMap`,
  `mvMixedCommMatrixMap_fin_one_eq_scalarNoncomm`, `mvNoncommMatrixMap`, `pedsStep`,
  `scalarPedsCommField`, `scalarPedsNoncommField`, `mvPedsCommField`, `mvPedsMixedCommField`,
  `mvPedsNoncommField`.
- `Draft_JNS.tex:480-485`: `mvPedsNoncommField_one_eq_coordwise`.
- `Draft_JNS.tex:838-841, 1052`: `jacobianMatrix`, `partialDeriv`.

## Formalization Notes

None in Section 2.3 definitions (positivity and nonnegativity domain properties of the fractional
root in `mvMixedCommMatrixMap` are analyzed in `VectorDynamics.lean` and `MixedCommJacobian.lean`).
-/

public section

namespace Papers.arxiv_2201_02355

open Matrix Filter
open scoped BigOperators Topology

/-! ### Homogeneous multi-indices and multivariate power-series slices -/

/-- The finite set of multi-indices `α : Fin m →₀ ℕ` of total homogeneous degree `∑_r α_r = k`. -/
noncomputable def homogeneousFinsupps (m k : ℕ) : Finset (Fin m →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin m ↦ Finset.range (k + 1)).filter
    fun α ↦ ∑ r : Fin m, α r = k).map
    ⟨Finsupp.equivFunOnFinite.symm, Finsupp.equivFunOnFinite.symm.injective⟩

/-- Membership characterization for `homogeneousFinsupps m k`: `α ∈ homogeneousFinsupps m k` iff
the sum of exponents `∑ r, α r` equals `k`. -/
@[simp, grind =]
theorem mem_homogeneousFinsupps_iff {m k : ℕ} {α : Fin m →₀ ℕ} :
    α ∈ homogeneousFinsupps m k ↔ ∑ r : Fin m, α r = k := by
  simp only [homogeneousFinsupps, Finset.mem_map, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_range, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨β, ⟨_, hsum⟩, rfl⟩
    exact hsum
  · intro hsum
    refine ⟨α, ⟨fun r ↦ Nat.lt_succ_of_le ?_, hsum⟩, Finsupp.equivFunOnFinite.symm_apply_apply α⟩
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)

@[simp]
theorem homogeneousFinsupps_zero (m : ℕ) :
    homogeneousFinsupps m 0 = {0} := by
  ext α
  rw [mem_homogeneousFinsupps_iff, Finset.mem_singleton, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    ext1 r
    exact h r (Finset.mem_univ r)
  · rintro rfl
    simp

/-- Total `ℓ₁` coefficient norm `∑_{|α|=k} |a_α|` of the degree-`k` homogeneous part of
`φ : MvPowerSeries (Fin m) ℝ`. -/
noncomputable def mvDegreeNorm {m : ℕ} (φ : MvPowerSeries (Fin m) ℝ) (k : ℕ) : ℝ :=
  ∑ α ∈ homogeneousFinsupps m k, |MvPowerSeries.coeff α φ|

theorem mvDegreeNorm_def {m : ℕ} (φ : MvPowerSeries (Fin m) ℝ) (k : ℕ) :
    mvDegreeNorm φ k = ∑ α ∈ homogeneousFinsupps m k, |MvPowerSeries.coeff α φ| := by rfl

theorem mvDegreeNorm_nonneg {m : ℕ} (φ : MvPowerSeries (Fin m) ℝ) (k : ℕ) :
    0 ≤ mvDegreeNorm φ k :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Degree-`k` homogeneous polynomial evaluation `∑_{|α|=k} a_α ∏_r x_r^{α_r}` of
`φ : MvPowerSeries (Fin m) ℝ` at `x : Fin m → ℝ`. -/
noncomputable def mvHomogeneousEval {m : ℕ} (φ : MvPowerSeries (Fin m) ℝ) (k : ℕ)
    (x : Fin m → ℝ) : ℝ :=
  ∑ α ∈ homogeneousFinsupps m k, MvPowerSeries.coeff α φ * ∏ r : Fin m, x r ^ α r

theorem mvHomogeneousEval_def {m : ℕ} (φ : MvPowerSeries (Fin m) ℝ) (k : ℕ) (x : Fin m → ℝ) :
    mvHomogeneousEval φ k x =
      ∑ α ∈ homogeneousFinsupps m k, MvPowerSeries.coeff α φ * ∏ r : Fin m, x r ^ α r := by rfl

@[simp]
theorem mvHomogeneousEval_zero_deg {m : ℕ} (φ : MvPowerSeries (Fin m) ℝ) (x : Fin m → ℝ) :
    mvHomogeneousEval φ 0 x = MvPowerSeries.constantCoeff φ := by
  simp [mvHomogeneousEval, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

/-! ### Scalar and multivariate Taylor matrix maps -/

/-- Scalar *standard commutative matrix map* `F^{(c)}(X) = ∑'_{k=0}^∞ a_k X^k` for Taylor
coefficients `a : ℕ → ℝ`. -/
noncomputable def scalarCommMatrixMap {N : ℕ} (a : ℕ → ℝ) (X : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  ∑' k : ℕ, a k • diagMat X ^ k

theorem scalarCommMatrixMap_def {N : ℕ} (a : ℕ → ℝ) (X : Fin N → ℝ) :
    scalarCommMatrixMap a X = ∑' k : ℕ, a k • diagMat X ^ k := by rfl

/-- Scalar *standard non-commutative matrix map* `F^{(nc)}(Ω; X) = ∑'_{k=0}^∞ a_k (Ω X)^k`. -/
noncomputable def scalarNoncommMatrixMap {N : ℕ} (a : ℕ → ℝ) (Ω : Matrix (Fin N) (Fin N) ℝ)
    (X : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ∑' k : ℕ, a k • (Ω * diagMat X) ^ k

theorem scalarNoncommMatrixMap_def {N : ℕ} (a : ℕ → ℝ) (Ω : Matrix (Fin N) (Fin N) ℝ)
    (X : Fin N → ℝ) :
    scalarNoncommMatrixMap a Ω X = ∑' k : ℕ, a k • (Ω * diagMat X) ^ k := by rfl

/-- Diagonal closed-form representation `F^{(c)}(X) = diag(f(X_1), …, f(X_N))` of the scalar
standard commutative matrix map when `∑ a_k x^k = f(x)` for each coordinate `X_s`. -/
theorem scalarCommMatrixMap_eq_diagMat {N : ℕ} {a : ℕ → ℝ} {f : ℝ → ℝ} {X : Fin N → ℝ}
    (hf : ∀ s : Fin N, HasSum (fun k : ℕ ↦ a k * X s ^ k) (f (X s))) :
    scalarCommMatrixMap a X = diagMat (fun s ↦ f (X s)) := by
  have hpi : HasSum (fun k : ℕ ↦ fun s : Fin N ↦ a k * X s ^ k) (fun s ↦ f (X s)) :=
    Pi.hasSum.mpr hf
  have hdiag := hpi.matrix_diagonal
  have hterm : (fun k : ℕ ↦ Matrix.diagonal (fun s : Fin N ↦ a k * X s ^ k)) =
      fun k : ℕ ↦ a k • diagMat X ^ k := by
    ext k i j
    by_cases hij : i = j <;> simp [diagMat_pow, diagMat_apply, hij]
  rw [hterm] at hdiag
  rw [scalarCommMatrixMap, hdiag.tsum_eq, diagMat_def]

/-- Multivariate *standard commutative matrix map*
`F^{(c)}(X₁, …, Xₘ) = ∑'_{k=0}^∞ ∑_{|α|=k} a_α X₁^{α₁} ⋯ Xₘ^{αₘ}`. -/
noncomputable def mvCommMatrixMap {m N : ℕ} (φ : MvPowerSeries (Fin m) ℝ)
    (X : Fin m → Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ∑' k : ℕ, ∑ α ∈ homogeneousFinsupps m k,
    MvPowerSeries.coeff α φ • diagMat (fun s ↦ ∏ r : Fin m, X r s ^ α r)

theorem mvCommMatrixMap_def {m N : ℕ} (φ : MvPowerSeries (Fin m) ℝ)
    (X : Fin m → Fin N → ℝ) :
    mvCommMatrixMap φ X =
      ∑' k : ℕ, ∑ α ∈ homogeneousFinsupps m k,
        MvPowerSeries.coeff α φ • diagMat (fun s ↦ ∏ r : Fin m, X r s ^ α r) := by rfl

/-- Diagonal representation `F^{(c)}(X₁, …, Xₘ) = diag(f(X_{1,1},…,X_{m,1}), …,
f(X_{1,N},…,X_{m,N}))`. -/
theorem mvCommMatrixMap_eq_diagMat {m N : ℕ} {φ : MvPowerSeries (Fin m) ℝ}
    {f : (Fin m → ℝ) → ℝ} {X : Fin m → Fin N → ℝ}
    (hf : ∀ s : Fin N, HasSum (fun k : ℕ ↦ mvHomogeneousEval φ k (fun r ↦ X r s))
      (f (fun r ↦ X r s))) :
    mvCommMatrixMap φ X = diagMat (fun s ↦ f (fun r ↦ X r s)) := by
  have hpi : HasSum (fun k : ℕ ↦ fun s : Fin N ↦ mvHomogeneousEval φ k (fun r ↦ X r s))
      (fun s ↦ f (fun r ↦ X r s)) :=
    Pi.hasSum.mpr hf
  have hdiag := hpi.matrix_diagonal
  have hterm : (fun k : ℕ ↦ Matrix.diagonal (fun s : Fin N ↦
        mvHomogeneousEval φ k (fun r ↦ X r s))) =
      fun k : ℕ ↦ ∑ α ∈ homogeneousFinsupps m k,
        MvPowerSeries.coeff α φ • diagMat (fun s ↦ ∏ r : Fin m, X r s ^ α r) := by
    ext k i j
    by_cases hij : i = j
    · subst hij
      simp [mvHomogeneousEval, Matrix.sum_apply, diagMat_def]
    · simp [Matrix.sum_apply, diagMat_apply, hij]
  rw [hterm] at hdiag
  rw [mvCommMatrixMap, hdiag.tsum_eq, diagMat_def]

/-- Multivariate *mixed commutative matrix map*
`F^{(mc)}(Ω; X₁, …, Xₘ) = a_0 I + ∑'_{k=1}^∞ ∑_{|α|=k} a_α (Ω (X₁^{α₁} ⋯ Xₘ^{αₘ})^{1/k})^k`. -/
noncomputable def mvMixedCommMatrixMap {m N : ℕ} (φ : MvPowerSeries (Fin m) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (X : Fin m → Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  MvPowerSeries.constantCoeff φ • 1 +
    ∑' k : ℕ, ∑ α ∈ homogeneousFinsupps m (k + 1),
      MvPowerSeries.coeff α φ •
        (Ω * diagMat (fun s ↦ (∏ r : Fin m, X r s ^ α r) ^ (((k + 1 : ℕ) : ℝ)⁻¹))) ^ (k + 1)

theorem mvMixedCommMatrixMap_def {m N : ℕ} (φ : MvPowerSeries (Fin m) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (X : Fin m → Fin N → ℝ) :
    mvMixedCommMatrixMap φ Ω X =
      MvPowerSeries.constantCoeff φ • 1 +
        ∑' k : ℕ, ∑ α ∈ homogeneousFinsupps m (k + 1),
          MvPowerSeries.coeff α φ •
            (Ω * diagMat (fun s ↦
              (∏ r : Fin m, X r s ^ α r) ^ (((k + 1 : ℕ) : ℝ)⁻¹))) ^ (k + 1) := by rfl

/-- For `m = 1` on nonnegative extended states `0 ≤ X s`, the mixed commutative matrix map
coincides with the standard non-commutative matrix map. -/
theorem mvMixedCommMatrixMap_fin_one_eq_scalarNoncomm {N : ℕ} (φ : MvPowerSeries (Fin 1) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (X : Fin 1 → Fin N → ℝ) (hX : ∀ s : Fin N, 0 ≤ X 0 s)
    (hsum : Summable fun k : ℕ ↦
      MvPowerSeries.coeff (Finsupp.single 0 k) φ • (Ω * diagMat (X 0)) ^ k) :
    mvMixedCommMatrixMap φ Ω X =
      scalarNoncommMatrixMap (fun k ↦ MvPowerSeries.coeff (Finsupp.single 0 k) φ) Ω (X 0) := by
  have hfin : ∀ k : ℕ, homogeneousFinsupps 1 k = {Finsupp.single 0 k} := by
    intro k; ext α
    rw [mem_homogeneousFinsupps_iff, Finset.mem_singleton, Fin.sum_univ_one]
    constructor
    · intro h
      ext
      simpa using h
    · rintro rfl
      simp
  have hroot : ∀ (k : ℕ) (s : Fin N),
      (X 0 s ^ (k + 1)) ^ (((k + 1 : ℕ) : ℝ)⁻¹) = X 0 s := by
    intro k s
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hX s),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)), Real.rpow_one]
  rw [mvMixedCommMatrixMap, scalarNoncommMatrixMap, hsum.tsum_eq_zero_add]
  congr 1
  · have h0 : Finsupp.single (0 : Fin 1) 0 = 0 := Finsupp.single_zero 0
    rw [h0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, pow_zero]
  · refine tsum_congr fun k ↦ ?_
    rw [hfin (k + 1), Finset.sum_singleton]
    congr 2
    have hdiag_eq : (diagMat fun s : Fin N ↦ (∏ r : Fin 1, X r s ^ (Finsupp.single 0 (k + 1)) r) ^
          (((k + 1 : ℕ) : ℝ)⁻¹)) = diagMat (X 0) := by
      congr 1; ext s
      rw [Fin.prod_univ_one, Finsupp.single_eq_same]
      exact hroot k s
    rw [hdiag_eq]

/-- Multivariate *standard non-commutative matrix map*
`F^{(nc)}(Ω; X₁, …, Xₘ) = ∑'_{k=0}^∞ ∑_{|α|=k} a_α {(Ω X₁)^{α₁} ⋯ (Ω Xₘ)^{αₘ}}_S`. -/
noncomputable def mvNoncommMatrixMap {m N : ℕ} (φ : MvPowerSeries (Fin m) ℝ)
    (S : VariableOrdering m) (Ω : Matrix (Fin N) (Fin N) ℝ) (X : Fin m → Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  ∑' k : ℕ, ∑ α ∈ homogeneousFinsupps m k,
    MvPowerSeries.coeff α φ • orderedMatrixMonomial S Ω X (fun r ↦ α r)

theorem mvNoncommMatrixMap_def {m N : ℕ} (φ : MvPowerSeries (Fin m) ℝ)
    (S : VariableOrdering m) (Ω : Matrix (Fin N) (Fin N) ℝ) (X : Fin m → Fin N → ℝ) :
    mvNoncommMatrixMap φ S Ω X =
      ∑' k : ℕ, ∑ α ∈ homogeneousFinsupps m k,
        MvPowerSeries.coeff α φ • orderedMatrixMonomial S Ω X (fun r ↦ α r) := by rfl

/-! ### PEDS vector fields and Fréchet Jacobian matrices -/

/-- Single-block PEDS ODE right-hand side `Ω (F b) + G`. -/
def pedsStep {N : ℕ} (Ω F : Matrix (Fin N) (Fin N) ℝ) (b G_val : Fin N → ℝ) : Fin N → ℝ :=
  Ω *ᵥ (F *ᵥ b) + G_val

theorem pedsStep_def {N : ℕ} (Ω F : Matrix (Fin N) (Fin N) ℝ) (b G_val : Fin N → ℝ) :
    pedsStep Ω F b G_val = Ω *ᵥ (F *ᵥ b) + G_val := by rfl

@[simp, grind =]
theorem pedsStep_apply {N : ℕ} (Ω F : Matrix (Fin N) (Fin N) ℝ) (b G_val : Fin N → ℝ) (i : Fin N) :
    pedsStep Ω F b G_val i = (Ω *ᵥ (F *ᵥ b)) i + G_val i := by rfl

/-- Scalar PEDS vector field with the standard commutative matrix map. -/
noncomputable def scalarPedsCommField {N : ℕ} (a : ℕ → ℝ) (Ω : Matrix (Fin N) (Fin N) ℝ)
    (G : (Fin N → ℝ) → (Fin N → ℝ)) (b : Fin N → ℝ) (X : Fin N → ℝ) : Fin N → ℝ :=
  pedsStep Ω (scalarCommMatrixMap a X) b (G X)

theorem scalarPedsCommField_def {N : ℕ} (a : ℕ → ℝ) (Ω : Matrix (Fin N) (Fin N) ℝ)
    (G : (Fin N → ℝ) → (Fin N → ℝ)) (b : Fin N → ℝ) :
    scalarPedsCommField a Ω G b = fun X ↦ pedsStep Ω (scalarCommMatrixMap a X) b (G X) := by rfl

@[simp, grind =]
theorem scalarPedsCommField_apply {N : ℕ} (a : ℕ → ℝ) (Ω : Matrix (Fin N) (Fin N) ℝ)
    (G : (Fin N → ℝ) → (Fin N → ℝ)) (b : Fin N → ℝ) (X : Fin N → ℝ) :
    scalarPedsCommField a Ω G b X = Ω *ᵥ (scalarCommMatrixMap a X *ᵥ b) + G X := by rfl

/-- Scalar PEDS vector field with the standard non-commutative matrix map. -/
noncomputable def scalarPedsNoncommField {N : ℕ} (a : ℕ → ℝ) (Ω : Matrix (Fin N) (Fin N) ℝ)
    (G : (Fin N → ℝ) → (Fin N → ℝ)) (b : Fin N → ℝ) (X : Fin N → ℝ) : Fin N → ℝ :=
  pedsStep Ω (scalarNoncommMatrixMap a Ω X) b (G X)

theorem scalarPedsNoncommField_def {N : ℕ} (a : ℕ → ℝ) (Ω : Matrix (Fin N) (Fin N) ℝ)
    (G : (Fin N → ℝ) → (Fin N → ℝ)) (b : Fin N → ℝ) :
    scalarPedsNoncommField a Ω G b = fun X ↦ pedsStep Ω (scalarNoncommMatrixMap a Ω X) b (G X) := by
  rfl

@[simp, grind =]
theorem scalarPedsNoncommField_apply {N : ℕ} (a : ℕ → ℝ) (Ω : Matrix (Fin N) (Fin N) ℝ)
    (G : (Fin N → ℝ) → (Fin N → ℝ)) (b : Fin N → ℝ) (X : Fin N → ℝ) :
    scalarPedsNoncommField a Ω G b X = Ω *ᵥ (scalarNoncommMatrixMap a Ω X *ᵥ b) + G X := by rfl

/-- Multivariate PEDS vector field with the standard commutative matrix map. -/
noncomputable def mvPedsCommField {m N : ℕ} (φ : Fin m → MvPowerSeries (Fin m) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (G : Fin m → (Fin N → ℝ) → (Fin N → ℝ))
    (b : Fin m → Fin N → ℝ) (X : Fin m → Fin N → ℝ) (i : Fin m) : Fin N → ℝ :=
  pedsStep Ω (mvCommMatrixMap (φ i) X) (b i) (G i (X i))

theorem mvPedsCommField_def {m N : ℕ} (φ : Fin m → MvPowerSeries (Fin m) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (G : Fin m → (Fin N → ℝ) → (Fin N → ℝ))
    (b : Fin m → Fin N → ℝ) :
    mvPedsCommField φ Ω G b =
      fun X i ↦ pedsStep Ω (mvCommMatrixMap (φ i) X) (b i) (G i (X i)) := by rfl

@[simp, grind =]
theorem mvPedsCommField_apply {m N : ℕ} (φ : Fin m → MvPowerSeries (Fin m) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (G : Fin m → (Fin N → ℝ) → (Fin N → ℝ))
    (b : Fin m → Fin N → ℝ) (X : Fin m → Fin N → ℝ) (i : Fin m) :
    mvPedsCommField φ Ω G b X i = Ω *ᵥ (mvCommMatrixMap (φ i) X *ᵥ b i) + G i (X i) := by rfl

/-- Multivariate PEDS vector field with the mixed commutative matrix map. -/
noncomputable def mvPedsMixedCommField {m N : ℕ} (φ : Fin m → MvPowerSeries (Fin m) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (G : Fin m → (Fin N → ℝ) → (Fin N → ℝ))
    (b : Fin m → Fin N → ℝ) (X : Fin m → Fin N → ℝ) (i : Fin m) : Fin N → ℝ :=
  pedsStep Ω (mvMixedCommMatrixMap (φ i) Ω X) (b i) (G i (X i))

theorem mvPedsMixedCommField_def {m N : ℕ} (φ : Fin m → MvPowerSeries (Fin m) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (G : Fin m → (Fin N → ℝ) → (Fin N → ℝ))
    (b : Fin m → Fin N → ℝ) :
    mvPedsMixedCommField φ Ω G b =
      fun X i ↦ pedsStep Ω (mvMixedCommMatrixMap (φ i) Ω X) (b i) (G i (X i)) := by rfl

@[simp, grind =]
theorem mvPedsMixedCommField_apply {m N : ℕ} (φ : Fin m → MvPowerSeries (Fin m) ℝ)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (G : Fin m → (Fin N → ℝ) → (Fin N → ℝ))
    (b : Fin m → Fin N → ℝ) (X : Fin m → Fin N → ℝ) (i : Fin m) :
    mvPedsMixedCommField φ Ω G b X i = Ω *ᵥ (mvMixedCommMatrixMap (φ i) Ω X *ᵥ b i) + G i (X i) :=
  by rfl

/-- Multivariate PEDS vector field with the standard non-commutative matrix map. -/
noncomputable def mvPedsNoncommField {m N : ℕ} (φ : Fin m → MvPowerSeries (Fin m) ℝ)
    (S : VariableOrdering m) (Ω : Matrix (Fin N) (Fin N) ℝ)
    (G : Fin m → (Fin N → ℝ) → (Fin N → ℝ)) (b : Fin m → Fin N → ℝ)
    (X : Fin m → Fin N → ℝ) (i : Fin m) : Fin N → ℝ :=
  pedsStep Ω (mvNoncommMatrixMap (φ i) S Ω X) (b i) (G i (X i))

theorem mvPedsNoncommField_def {m N : ℕ} (φ : Fin m → MvPowerSeries (Fin m) ℝ)
    (S : VariableOrdering m) (Ω : Matrix (Fin N) (Fin N) ℝ)
    (G : Fin m → (Fin N → ℝ) → (Fin N → ℝ)) (b : Fin m → Fin N → ℝ) :
    mvPedsNoncommField φ S Ω G b =
      fun X i ↦ pedsStep Ω (mvNoncommMatrixMap (φ i) S Ω X) (b i) (G i (X i)) := by rfl

@[simp, grind =]
theorem mvPedsNoncommField_apply {m N : ℕ} (φ : Fin m → MvPowerSeries (Fin m) ℝ)
    (S : VariableOrdering m) (Ω : Matrix (Fin N) (Fin N) ℝ)
    (G : Fin m → (Fin N → ℝ) → (Fin N → ℝ)) (b : Fin m → Fin N → ℝ)
    (X : Fin m → Fin N → ℝ) (i : Fin m) :
    mvPedsNoncommField φ S Ω G b X i =
      Ω *ᵥ (mvNoncommMatrixMap (φ i) S Ω X *ᵥ b i) + G i (X i) := by rfl

/-- For the trivial projector `Ω = 1` with zero decay (`G = 0`), the non-commutative PEDS vector
field decouples coordinatewise into `(X_{1,s}, …, X_{m,s}) ↦ f_i(X_{1,s}, …, X_{m,s}) b_{i,s}`. -/
theorem mvPedsNoncommField_one_eq_coordwise {m N : ℕ} (φ : Fin m → MvPowerSeries (Fin m) ℝ)
    (f : Fin m → (Fin m → ℝ) → ℝ) (S : VariableOrdering m) (b : Fin m → Fin N → ℝ)
    (X : Fin m → Fin N → ℝ) (i : Fin m)
    (hf : ∀ s : Fin N, HasSum (fun k : ℕ ↦ mvHomogeneousEval (φ i) k (fun r ↦ X r s))
      (f i (fun r ↦ X r s))) :
    mvPedsNoncommField φ S 1 (fun _ _ ↦ 0) b X i =
      fun s ↦ f i (fun r ↦ X r s) * b i s := by
  have hmap : mvNoncommMatrixMap (φ i) S 1 X = mvCommMatrixMap (φ i) X := by
    simp_rw [mvNoncommMatrixMap, mvCommMatrixMap, orderedMatrixMonomial_one]
  rw [mvPedsNoncommField_apply, hmap, mvCommMatrixMap_eq_diagMat hf, diagMat_def,
    Matrix.one_mulVec, add_zero]
  ext s
  simp [Matrix.mulVec_diagonal]

/-- The partial derivative `(∂f / ∂x_j)(x)` of a scalar function `f : (ι → ℝ) → ℝ` with respect to
coordinate `j : ι`. -/
noncomputable def partialDeriv {ι : Type*} [DecidableEq ι] (j : ι)
    (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single j 1)

theorem partialDeriv_def {ι : Type*} [DecidableEq ι] (j : ι)
    (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    partialDeriv j f x = fderiv ℝ f x (Pi.single j 1) := by rfl

/-- The Jacobian matrix `(∂F_i / ∂x_j)(x)` of a map `F : (ι → ℝ) → (κ → ℝ)` at `x : ι → ℝ`,
defined canonically as the matrix of the Fréchet derivative `fderiv ℝ F x`. -/
noncomputable def jacobianMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) : Matrix κ ι ℝ :=
  LinearMap.toMatrix' (fderiv ℝ F x).toLinearMap

theorem jacobianMatrix_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) :
    jacobianMatrix F x = LinearMap.toMatrix' (fderiv ℝ F x).toLinearMap := by rfl

@[simp, grind =]
theorem jacobianMatrix_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) (i : κ) (j : ι) :
    jacobianMatrix F x i j = fderiv ℝ F x (Pi.single j 1) i := by
  simp [jacobianMatrix, LinearMap.toMatrix'_apply]

/-- If `F` has Fréchet derivative `L` at `x`, then `jacobianMatrix F x` equals
`LinearMap.toMatrix' L.toLinearMap`. -/
theorem HasFDerivAt.jacobianMatrix_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → (κ → ℝ)} {L : (ι → ℝ) →L[ℝ] (κ → ℝ)} {x : ι → ℝ} (hF : HasFDerivAt F L x) :
    jacobianMatrix F x = LinearMap.toMatrix' L.toLinearMap := by
  rw [jacobianMatrix, hF.fderiv]

end Papers.arxiv_2201_02355
