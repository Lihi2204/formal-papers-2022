module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2212_14123.DiscreteUniform

import Mathlib.Analysis.Convex.Birkhoff
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Symmetric Positive Definite Discrete Networks and `GW_2 = GM_2`

Formalizes symmetric positive definite network functions (`IsSymmPosDef`) on `C_n`, realization of
`GW_2(X, Y)` by a measure-preserving bijection via Gram/Cholesky factorization and Birkhoff's
theorem (`Proposition 3.8`), the identity `GM_2(X, Y) = GW_2(X, Y)`, and 3-point examples.

## Main declarations

- `Papers.«arxiv-2212.14123».MeasureNetwork.IsSymmPosDef`,
  `Papers.«arxiv-2212.14123».MeasureNetwork.isSymmPosDef_iff_of_equiv_fin`,
  `Papers.«arxiv-2212.14123».exists_measurePreserving_mapDistortion_two_eq_gwEDist`,
  `Papers.«arxiv-2212.14123».gmEDist_two_eq_gwEDist_of_isSymmPosDef`,
  `Papers.«arxiv-2212.14123».spdPathThreeNet`, `Papers.«arxiv-2212.14123».spdCompleteThreeNet`.

## Source correspondence

- Section (`\label{sec:gw_as_gm}`, Subsection *Discrete Spaces*): `\label{prop:positive_definite}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Set
open scoped ENNReal NNReal Matrix.Norms.Frobenius

namespace Papers.arxiv_2212_14123

universe u u' v v' w

/-! ### Symmetric Positive Definite Network Functions and `GW_2 = GM_2` on `C_n` -/

namespace MeasureNetwork

/-- A measure network `X` has a **symmetric positive definite** network function if the kernel
matrix `(x, x') ↦ X.omega (x, x')` is symmetric positive definite (`Matrix.PosDef`). -/
def IsSymmPosDef (X : MeasureNetwork.{u}) : Prop :=
  Matrix.PosDef (Matrix.of fun x x' : X ↦ X.omega (x, x'))

theorem isSymmPosDef_def (X : MeasureNetwork.{u}) :
    X.IsSymmPosDef = Matrix.PosDef (Matrix.of fun x x' : X ↦ X.omega (x, x')) := rfl

@[simp, grind =]
theorem isSymmPosDef_iff (X : MeasureNetwork.{u}) :
    X.IsSymmPosDef ↔ Matrix.PosDef (Matrix.of fun x x' : X ↦ X.omega (x, x')) := Iff.rfl

/-- `X.IsSymmPosDef` is invariant under reindexing the carrier along any bijection `e : α ≃ X`. -/
theorem isSymmPosDef_iff_of_equiv {α : Type*} {X : MeasureNetwork.{u}} (e : α ≃ X) :
    X.IsSymmPosDef ↔ Matrix.PosDef (Matrix.of fun i j : α ↦ X.omega (e i, e j)) := by
  rw [isSymmPosDef_iff]
  refine ⟨fun h ↦ h.submatrix e.injective, fun h ↦ ?_⟩
  have h' := h.submatrix e.symm.injective
  convert h' using 1
  ext x x'
  simp

/-- Under any enumeration `e : Fin n ≃ X` of an `n`-point measure network, `X.IsSymmPosDef` holds
if and only if the `n × n` matrix `(i, j) ↦ X.omega (e i, e j)` is symmetric positive definite. -/
theorem isSymmPosDef_iff_of_equiv_fin {n : ℕ} {X : MeasureNetwork.{u}} (e : Fin n ≃ X) :
    X.IsSymmPosDef ↔ Matrix.PosDef (Matrix.of fun i j : Fin n ↦ X.omega (e i, e j)) :=
  isSymmPosDef_iff_of_equiv e

/-- Symmetry of a symmetric positive definite network function: `ω_X(x, x') = ω_X(x', x)`. -/
theorem IsSymmPosDef.omega_symm {X : MeasureNetwork.{u}} (hX : X.IsSymmPosDef) (x x' : X) :
    X.omega (x, x') = X.omega (x', x) := by
  have hH := hX.isHermitian
  have h := congrArg (fun M : Matrix X X ℝ ↦ M x' x) hH
  simpa using h

/-- Strict positivity on the diagonal `0 < ω_X(x, x)` for a symmetric positive definite network
function. -/
theorem IsSymmPosDef.omega_diag_pos {X : MeasureNetwork.{u}} (hX : X.IsSymmPosDef) (x : X) :
    0 < X.omega (x, x) :=
  hX.diag_pos

/-- `MeasureNetwork.ofFiniteUniform V K` has a symmetric positive definite network function iff
`Matrix.of (fun u v : V ↦ K (u, v))` is positive definite. -/
theorem isSymmPosDef_ofFiniteUniform (V : Type u) [Fintype V] [Nonempty V]
    [TopologicalSpace V] [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V]
    (K : V × V → ℝ) :
    (ofFiniteUniform V K).IsSymmPosDef ↔ Matrix.PosDef (Matrix.of fun u v : V ↦ K (u, v)) :=
  Iff.rfl

end MeasureNetwork

/-- Squared Frobenius norm of a real matrix equals the sum of squares of its entries. -/
private theorem frobenius_norm_sq_eq_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖M‖ ^ 2 = ∑ r : Fin n, ∑ s : Fin n, (M r s) ^ 2 := by
  have hsum_nonneg : 0 ≤ ∑ r : Fin n, ∑ s : Fin n, ‖M r s‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ Real.rpow_nonneg (norm_nonneg _) 2
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hsum_nonneg]
  norm_num [Real.rpow_two]

/-- Cross-term Gram-Frobenius identity: for `A = Uᵀ * U` and `B = Vᵀ * V`,
`∑_{i,j,k,l} A_{ik} B_{jl} P_{ij} P_{kl} = ‖U * P * Vᵀ‖_F^2`. -/
private theorem sum_gram_mul_eq_frobenius_norm_sq {n : ℕ}
    (U V P : Matrix (Fin n) (Fin n) ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (Uᵀ * U) i k * (Vᵀ * V) j l * P i j * P k l) =
      ‖U * P * Vᵀ‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum]
  have hentry (r s : Fin n) :
      (U * P * Vᵀ) r s = ∑ i : Fin n, ∑ j : Fin n, U r i * V s j * P i j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hentry, sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hswap :
      (∑ r : Fin n, ∑ s : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          U r i * V s j * P i j * (U r k * V s l * P k l)) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ r : Fin n, ∑ s : Fin n,
          (U r i * U r k) * (V s j * V s l) * P i j * P k l := by
    trans ∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ s : Fin n,
        U r i * V s j * P i j * (U r k * V s l * P k l)
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦
        Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hswap]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  symm
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]

/-- Row/column marginal sums `(n : ℝ)⁻¹` and double stochasticity of the rescaled coupling matrix
`P_{ij} = n * (π {(eX i, eY j)}).toReal` for a coupling `π` between `X, Y ∈ C_n`. -/
private theorem coupling_marginals_and_mem_doublyStochastic
    {n : ℕ} (hn : 0 < n) {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    (hX : X.IsFiniteUniformOfCard n) (hY : Y.IsFiniteUniformOfCard n)
    (eX : Fin n ≃ X) (eY : Fin n ≃ Y)
    {π : Measure (X × Y)} (hπ : TauCeti.IsCoupling π X.mu Y.mu)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : ∀ i j : Fin n, P i j = (n : ℝ) * (π {(eX i, eY j)}).toReal) :
    (∀ i : Fin n, ∑ j : Fin n, (π {(eX i, eY j)}).toReal = (n : ℝ)⁻¹) ∧
      (∀ j : Fin n, ∑ i : Fin n, (π {(eX i, eY j)}).toReal = (n : ℝ)⁻¹) ∧
      P ∈ doublyStochastic ℝ (Fin n) := by
  classical
  have _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let W : Fin n → Fin n → ℝ := fun i j ↦ (π {(eX i, eY j)}).toReal
  have hW_nonneg : ∀ i j, 0 ≤ W i j := fun _ _ ↦ ENNReal.toReal_nonneg
  have hW_ofReal : ∀ i j, ENNReal.ofReal (W i j) = π {(eX i, eY j)} := fun i j ↦
    ENNReal.ofReal_toReal (measure_ne_top π _)
  have hfst : π.map Prod.fst = X.mu := hπ.fst_eq
  have hsnd : π.map Prod.snd = Y.mu := hπ.snd_eq
  have hW_row : ∀ i, ∑ j : Fin n, W i j = (n : ℝ)⁻¹ := fun i ↦ by
    have hset : (⋃ j ∈ (Finset.univ : Finset (Fin n)), ({(eX i, eY j)} : Set (X × Y))) =
        Prod.fst ⁻¹' {eX i} := by
      ext ⟨x, y⟩
      constructor
      · intro hmem
        rcases Set.mem_iUnion₂.mp hmem with ⟨j, _, hj⟩
        exact (Prod.mk.inj (Set.mem_singleton_iff.mp hj)).1
      · intro hx
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
        exact Set.mem_iUnion₂.mpr ⟨eY.symm y, Finset.mem_univ _,
          Set.mem_singleton_iff.mpr (Prod.ext hx (eY.apply_symm_apply y).symm)⟩
    have hsum_ennreal : ∑ j : Fin n, π {(eX i, eY j)} = (n : ℝ≥0∞)⁻¹ := by
      rw [← measure_biUnion_finset
        (fun j₁ _ j₂ _ hj ↦ Set.disjoint_singleton.mpr fun h ↦ hj (eY.injective (Prod.mk.inj h).2))
        (fun _ _ ↦ measurableSet_singleton _),
        hset, ← Measure.map_apply measurable_fst (measurableSet_singleton _), hfst, hX.mu_singleton]
    have hof : ENNReal.ofReal (∑ j : Fin n, W i j) = ENNReal.ofReal ((n : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hW_nonneg i j]
      simp_rw [hW_ofReal]
      rw [hsum_ennreal, ENNReal.ofReal_inv_of_pos hn_pos, ENNReal.ofReal_natCast]
    have h1 := congrArg ENNReal.toReal hof
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ ↦ hW_nonneg i j),
      ENNReal.toReal_ofReal (inv_nonneg.mpr hn_pos.le)] at h1
  have hW_col : ∀ j, ∑ i : Fin n, W i j = (n : ℝ)⁻¹ := fun j ↦ by
    have hset : (⋃ i ∈ (Finset.univ : Finset (Fin n)), ({(eX i, eY j)} : Set (X × Y))) =
        Prod.snd ⁻¹' {eY j} := by
      ext ⟨x, y⟩
      constructor
      · intro hmem
        rcases Set.mem_iUnion₂.mp hmem with ⟨i, _, hi⟩
        exact (Prod.mk.inj (Set.mem_singleton_iff.mp hi)).2
      · intro hy
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hy
        exact Set.mem_iUnion₂.mpr ⟨eX.symm x, Finset.mem_univ _,
          Set.mem_singleton_iff.mpr (Prod.ext (eX.apply_symm_apply x).symm hy)⟩
    have hsum_ennreal : ∑ i : Fin n, π {(eX i, eY j)} = (n : ℝ≥0∞)⁻¹ := by
      rw [← measure_biUnion_finset
        (fun i₁ _ i₂ _ hi ↦ Set.disjoint_singleton.mpr fun h ↦ hi (eX.injective (Prod.mk.inj h).1))
        (fun _ _ ↦ measurableSet_singleton _),
        hset, ← Measure.map_apply measurable_snd (measurableSet_singleton _), hsnd, hY.mu_singleton]
    have hof : ENNReal.ofReal (∑ i : Fin n, W i j) = ENNReal.ofReal ((n : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hW_nonneg i j]
      simp_rw [hW_ofReal]
      rw [hsum_ennreal, ENNReal.ofReal_inv_of_pos hn_pos, ENNReal.ofReal_natCast]
    have h1 := congrArg ENNReal.toReal hof
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ hW_nonneg i j),
      ENNReal.toReal_ofReal (inv_nonneg.mpr hn_pos.le)] at h1
  refine ⟨hW_row, hW_col, mem_doublyStochastic_iff_sum.mpr ?_⟩
  exact ⟨fun i j ↦ by rw [hP]; exact mul_nonneg hn_pos.le (hW_nonneg i j),
    fun i ↦ by simp_rw [hP]; rw [← Finset.mul_sum, hW_row i, mul_inv_cancel₀ hn_ne],
    fun j ↦ by simp_rw [hP]; rw [← Finset.mul_sum, hW_col j, mul_inv_cancel₀ hn_ne]⟩

/-- Every coupling `π` between `X ∈ C_n` and `Y ∈ C_n` induces a doubly stochastic `n × n` matrix
`P_{ij} = n * (π {(eX i, eY j)}).toReal` under enumerations `eX : Fin n ≃ X` and
`eY : Fin n ≃ Y`, and its squared `2`-distortion is expressed via `P`. -/
private theorem coupling_matrix_mem_doublyStochastic_and_distortion_sq
    {n : ℕ} (hn : 0 < n) {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    (hX : X.IsFiniteUniformOfCard n) (hY : Y.IsFiniteUniformOfCard n)
    (eX : Fin n ≃ X) (eY : Fin n ≃ Y)
    {π : Measure (X × Y)} (hπ : TauCeti.IsCoupling π X.mu Y.mu)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : ∀ i j : Fin n, P i j = (n : ℝ) * (π {(eX i, eY j)}).toReal) :
    P ∈ doublyStochastic ℝ (Fin n) ∧
      couplingDistortion 2 X Y π ^ (2 : ℝ) =
        ENNReal.ofReal
          ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ k : Fin n, X.omega (eX i, eX k) ^ 2 +
            (n : ℝ)⁻¹ ^ 2 * ∑ j : Fin n, ∑ l : Fin n, Y.omega (eY j, eY l) ^ 2 -
            2 * (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              X.omega (eX i, eX k) * Y.omega (eY j, eY l) * P i j * P k l) := by
  classical
  have _ : Finite X := hX.isFiniteUniform.finite
  have _ : Finite Y := hY.isFiniteUniform.finite
  have _ : Fintype X := Fintype.ofFinite X
  have _ : Fintype Y := Fintype.ofFinite Y
  have _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  obtain ⟨hW_row0, hW_col0, hP_ds⟩ :=
    coupling_marginals_and_mem_doublyStochastic hn hX hY eX eY hπ P hP
  refine ⟨hP_ds, ?_⟩
  let W : Fin n → Fin n → ℝ := fun i j ↦ (π {(eX i, eY j)}).toReal
  have hW_row : ∀ i, ∑ j : Fin n, W i j = (n : ℝ)⁻¹ := hW_row0
  have hW_col : ∀ j, ∑ i : Fin n, W i j = (n : ℝ)⁻¹ := hW_col0
  have hW_nonneg : ∀ i j, 0 ≤ W i j := fun _ _ ↦ ENNReal.toReal_nonneg
  have hW_ofReal : ∀ i j, ENNReal.ofReal (W i j) = π {(eX i, eY j)} := fun i j ↦
    ENNReal.ofReal_toReal (measure_ne_top π _)
  have h2toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hdist := couplingDistortion_rpow_eq_lintegral (p := 2) two_ne_zero ENNReal.ofNat_ne_top hπ
  rw [h2toReal] at hdist
  rw [hdist, lintegral_fintype, ← Equiv.sum_comp ((eX.prodCongr eY).prodCongr (eX.prodCongr eY))]
  simp only [Equiv.prodCongr_apply, Prod.map_apply, Fintype.sum_prod_type]
  have hterm (i j k l : Fin n) :
      edist (X.omega (eX i, eX k)) (Y.omega (eY j, eY l)) ^ (2 : ℝ) *
          (π.prod π) {((eX i, eY j), (eX k, eY l))} =
        ENNReal.ofReal
          ((X.omega (eX i, eX k) - Y.omega (eY j, eY l)) ^ 2 * W i j * W k l) := by
    have hprod : (π.prod π) {((eX i, eY j), (eX k, eY l))} =
        π {(eX i, eY j)} * π {(eX k, eY l)} := by
      rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    have hed : edist (X.omega (eX i, eX k)) (Y.omega (eY j, eY l)) ^ (2 : ℝ) =
        ENNReal.ofReal ((X.omega (eX i, eX k) - Y.omega (eY j, eY l)) ^ 2) := by
      rw [edist_dist, Real.dist_eq, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
    rw [hprod, hed, ← hW_ofReal i j, ← hW_ofReal k l,
      ← ENNReal.ofReal_mul (hW_nonneg i j), ← ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
  refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ hterm i j k l).trans ?_
  have hsum_ofReal :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          ENNReal.ofReal ((X.omega (eX i, eX k) - Y.omega (eY j, eY l)) ^ 2 * W i j * W k l)) =
        ENNReal.ofReal (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (X.omega (eX i, eX k) - Y.omega (eY j, eY l)) ^ 2 * W i j * W k l) := by
    symm
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦
        mul_nonneg (mul_nonneg (sq_nonneg _) (hW_nonneg i j)) (hW_nonneg k l)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
      Finset.sum_nonneg fun l _ ↦
        mul_nonneg (mul_nonneg (sq_nonneg _) (hW_nonneg i j)) (hW_nonneg k l)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (hW_nonneg i j)) (hW_nonneg k l)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun l _ ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (hW_nonneg i j)) (hW_nonneg k l)]
  rw [hsum_ofReal]
  congr 1
  have hW_eq_P : ∀ i j, W i j = (n : ℝ)⁻¹ * P i j := fun i j ↦ by
    rw [hP i j, inv_mul_cancel_left₀ hn_ne]
  have hfirst :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          X.omega (eX i, eX k) ^ 2 * W i j * W k l) =
        (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ k : Fin n, X.omega (eX i, eX k) ^ 2 := by
    calc (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            X.omega (eX i, eX k) ^ 2 * W i j * W k l)
        = ∑ i : Fin n, ∑ k : Fin n,
            X.omega (eX i, eX k) ^ 2 * (∑ j : Fin n, W i j) * (∑ l : Fin n, W k l) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_comm
      _ = (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ k : Fin n, X.omega (eX i, eX k) ^ 2 := by
          simp_rw [hW_row, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hsecond :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          Y.omega (eY j, eY l) ^ 2 * W i j * W k l) =
        (n : ℝ)⁻¹ ^ 2 * ∑ j : Fin n, ∑ l : Fin n, Y.omega (eY j, eY l) ^ 2 := by
    calc (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            Y.omega (eY j, eY l) ^ 2 * W i j * W k l)
        = ∑ j : Fin n, ∑ l : Fin n,
            Y.omega (eY j, eY l) ^ 2 * (∑ i : Fin n, W i j) * (∑ k : Fin n, W k l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          trans ∑ l : Fin n, ∑ i : Fin n, ∑ k : Fin n, Y.omega (eY j, eY l) ^ 2 * W i j * W k l
          · trans ∑ i : Fin n, ∑ l : Fin n, ∑ k : Fin n, Y.omega (eY j, eY l) ^ 2 * W i j * W k l
            · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
            · exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun l _ ↦ ?_
            simp only [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_comm
      _ = (n : ℝ)⁻¹ ^ 2 * ∑ j : Fin n, ∑ l : Fin n, Y.omega (eY j, eY l) ^ 2 := by
          simp_rw [hW_col, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hthird :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (2 * X.omega (eX i, eX k) * Y.omega (eY j, eY l)) * W i j * W k l) =
        2 * (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          X.omega (eX i, eX k) * Y.omega (eY j, eY l) * P i j * P k l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hW_eq_P i j, hW_eq_P k l]
    ring
  calc (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (X.omega (eX i, eX k) - Y.omega (eY j, eY l)) ^ 2 * W i j * W k l)
      = (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          X.omega (eX i, eX k) ^ 2 * W i j * W k l) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          Y.omega (eY j, eY l) ^ 2 * W i j * W k l) -
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (2 * X.omega (eX i, eX k) * Y.omega (eY j, eY l)) * W i j * W k l) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    _ = _ := by rw [hfirst, hsecond, hthird]

/-- **Monge realization of `GW_2` for symmetric positive definite finite uniform measure networks**:
for any `n > 0` and any `X, Y ∈ C_n` whose network functions are symmetric positive definite,
`GW_2(X, Y)` is realized by a measure-preserving map `φ : X → Y`. -/
theorem exists_measurePreserving_mapDistortion_two_eq_gwEDist
    {n : ℕ} (hn : 0 < n) (X : MeasureNetwork.{u}) (Y : MeasureNetwork.{v})
    (hX : X.IsFiniteUniformOfCard n) (hY : Y.IsFiniteUniformOfCard n)
    (hXpd : X.IsSymmPosDef) (hYpd : Y.IsSymmPosDef) :
    ∃ φ : X → Y, MeasurePreserving φ X.mu Y.mu ∧ mapDistortion 2 X Y φ = gwEDist 2 X Y := by
  classical
  have _ : Finite X := hX.isFiniteUniform.finite
  have _ : Finite Y := hY.isFiniteUniform.finite
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let eX : Fin n ≃ X := (Finite.equivFinOfCardEq hX.card_eq).symm
  let eY : Fin n ≃ Y := (Finite.equivFinOfCardEq hY.card_eq).symm
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k ↦ X.omega (eX i, eX k)
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j l ↦ Y.omega (eY j, eY l)
  have hApd : A.PosDef := (MeasureNetwork.isSymmPosDef_iff_of_equiv_fin eX).mp hXpd
  have hBpd : B.PosDef := (MeasureNetwork.isSymmPosDef_iff_of_equiv_fin eY).mp hYpd
  obtain ⟨U, hU⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hApd.posSemidef
  obtain ⟨V, hV⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hBpd.posSemidef
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hU hV
  obtain ⟨σ₀, _, hσ₀_max⟩ :=
    Finset.exists_max_image Finset.univ
      (fun σ : Equiv.Perm (Fin n) ↦ ‖U * σ.permMatrix ℝ * Vᵀ‖) Finset.univ_nonempty
  let φ : X → Y := fun x ↦ eY (σ₀ (eX.symm x))
  have hbij : Function.Bijective φ := (eX.symm.trans (σ₀.trans eY)).bijective
  have hφ : MeasurePreserving φ X.mu Y.mu :=
    (measurePreserving_iff_bijective_of_isFiniteUniformOfCard hX hY φ).mpr hbij
  refine ⟨φ, hφ, le_antisymm ?_ (gwEDist_le (TauCeti.isCoupling_graphPlan hφ.hasLaw))⟩
  refine le_gwEDist fun π hπ ↦ ?_
  rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)]
  let P : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ (n : ℝ) * (π {(eX i, eY j)}).toReal
  have hπ_mat := coupling_matrix_mem_doublyStochastic_and_distortion_sq hn hX hY eX eY hπ
    P (fun _ _ ↦ rfl)
  have hφ_coup : TauCeti.IsCoupling (TauCeti.graphPlan φ X.mu) X.mu Y.mu :=
    TauCeti.isCoupling_graphPlan hφ.hasLaw
  have hPφ_entry : ∀ i j : Fin n,
      σ₀.permMatrix ℝ i j =
        (n : ℝ) * (TauCeti.graphPlan φ X.mu {(eX i, eY j)}).toReal := fun i j ↦ by
    have hgm : Measurable (fun x : X ↦ (x, φ x)) := measurable_of_finite_measureNetwork X _
    rw [TauCeti.graphPlan_def, Measure.map_apply hgm (measurableSet_singleton _)]
    by_cases hij : σ₀ i = j
    · subst hij
      have hpre : ((fun x : X ↦ (x, φ x)) ⁻¹' {(eX i, eY (σ₀ i))}) = {eX i} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, φ]
        exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, by simp [hx]⟩⟩
      rw [hpre, hX.mu_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        mul_inv_cancel₀ hn_ne]
      simp [Equiv.toPEquiv_apply]
    · have hpre : ((fun x : X ↦ (x, φ x)) ⁻¹' {(eX i, eY j)}) = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro rfl hφx
        exact hij (eY.injective (by simpa [φ] using hφx))
      rw [hpre, measure_empty, ENNReal.toReal_zero, mul_zero]
      simp [Equiv.toPEquiv_apply, hij]
  have hφ_mat := coupling_matrix_mem_doublyStochastic_and_distortion_sq hn hX hY eX eY hφ_coup
    (σ₀.permMatrix ℝ) hPφ_entry
  rw [mapDistortion_def, hφ_mat.2, hπ_mat.2]
  refine ENNReal.ofReal_le_ofReal ?_
  have hP_ds : P ∈ doublyStochastic ℝ (Fin n) := hπ_mat.1
  obtain ⟨w, hw_nonneg, hw_sum, hw_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hP_ds
  have hUPV_le : ‖U * P * Vᵀ‖ ≤ ‖U * σ₀.permMatrix ℝ * Vᵀ‖ := by
    have hexpand : U * P * Vᵀ = ∑ σ : Equiv.Perm (Fin n), w σ • (U * σ.permMatrix ℝ * Vᵀ) := by
      rw [← hw_eq, Matrix.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hexpand]
    calc ‖∑ σ : Equiv.Perm (Fin n), w σ • (U * σ.permMatrix ℝ * Vᵀ)‖
        ≤ ∑ σ : Equiv.Perm (Fin n), ‖w σ • (U * σ.permMatrix ℝ * Vᵀ)‖ :=
          norm_sum_le _ _
      _ = ∑ σ : Equiv.Perm (Fin n), w σ * ‖U * σ.permMatrix ℝ * Vᵀ‖ := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hw_nonneg σ)]
      _ ≤ ∑ σ : Equiv.Perm (Fin n), w σ * ‖U * σ₀.permMatrix ℝ * Vᵀ‖ :=
          Finset.sum_le_sum fun σ _ ↦
            mul_le_mul_of_nonneg_left (hσ₀_max σ (Finset.mem_univ σ)) (hw_nonneg σ)
      _ = (∑ σ : Equiv.Perm (Fin n), w σ) * ‖U * σ₀.permMatrix ℝ * Vᵀ‖ :=
          (Finset.sum_mul _ _ _).symm
      _ = ‖U * σ₀.permMatrix ℝ * Vᵀ‖ := by rw [hw_sum, one_mul]
  have hsq_le : ‖U * P * Vᵀ‖ ^ 2 ≤ ‖U * σ₀.permMatrix ℝ * Vᵀ‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hUPV_le 2
  have hgram_P :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          X.omega (eX i, eX k) * Y.omega (eY j, eY l) * P i j * P k l) =
        ‖U * P * Vᵀ‖ ^ 2 := by
    change (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        A i k * B j l * P i j * P k l) = ‖U * P * Vᵀ‖ ^ 2
    rw [hU, hV]
    exact sum_gram_mul_eq_frobenius_norm_sq U V P
  have hgram_σ :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          X.omega (eX i, eX k) * Y.omega (eY j, eY l) *
            σ₀.permMatrix ℝ i j * σ₀.permMatrix ℝ k l) =
        ‖U * σ₀.permMatrix ℝ * Vᵀ‖ ^ 2 := by
    change (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        A i k * B j l * σ₀.permMatrix ℝ i j * σ₀.permMatrix ℝ k l) =
      ‖U * σ₀.permMatrix ℝ * Vᵀ‖ ^ 2
    rw [hU, hV]
    exact sum_gram_mul_eq_frobenius_norm_sq U V (σ₀.permMatrix ℝ)
  rw [hgram_P, hgram_σ]
  have hc_nonneg : 0 ≤ 2 * (n : ℝ)⁻¹ ^ 2 := by positivity
  nlinarith

/-- For symmetric positive definite finite uniform measure networks `X, Y ∈ C_n`, the
Gromov-Monge and Gromov-Wasserstein `2`-distances coincide: `GM_2(X, Y) = GW_2(X, Y)`. -/
theorem gmEDist_two_eq_gwEDist_of_isSymmPosDef
    {n : ℕ} {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    (hX : X.IsFiniteUniformOfCard n) (hY : Y.IsFiniteUniformOfCard n)
    (hXpd : X.IsSymmPosDef) (hYpd : Y.IsSymmPosDef) :
    gmEDist 2 X Y = gwEDist 2 X Y := by
  obtain ⟨φ, hφ, hdist⟩ :=
    exists_measurePreserving_mapDistortion_two_eq_gwEDist hX.pos X Y hX hY hXpd hYpd
  exact le_antisymm ((gmEDist_le hφ).trans_eq hdist) (gwEDist_le_gmEDist 2 X Y)

/-! ### Explicit Three-Point Symmetric Positive Definite Examples -/

/-- Uniform three-point measure network on `Fin 3` equipped with the regularized path-graph kernel
`2 I_3 + A_{P_3}` (`2` on the diagonal, `1` on `(0, 1)` and `(1, 2)`, and `0` on `(0, 2)`). -/
@[reducible] def spdPathThreeNet : MeasureNetwork.{0} :=
  MeasureNetwork.ofFiniteUniform (Fin 3) fun q ↦
    if q.1 = q.2 then 2
    else if (q.1 : ℕ) + 1 = q.2 ∨ (q.2 : ℕ) + 1 = q.1 then 1 else 0

theorem spdPathThreeNet_omega (q : Fin 3 × Fin 3) :
    spdPathThreeNet.omega q =
      if q.1 = q.2 then 2
      else if (q.1 : ℕ) + 1 = q.2 ∨ (q.2 : ℕ) + 1 = q.1 then 1 else 0 := rfl

/-- Uniform three-point measure network on `Fin 3` equipped with the regularized complete-graph
kernel `3 I_3 + A_{K_3}` (`3` on the diagonal and `1` off the diagonal). -/
@[reducible] def spdCompleteThreeNet : MeasureNetwork.{0} :=
  MeasureNetwork.ofFiniteUniform (Fin 3) fun q ↦ if q.1 = q.2 then 3 else 1

theorem spdCompleteThreeNet_omega (q : Fin 3 × Fin 3) :
    spdCompleteThreeNet.omega q = if q.1 = q.2 then 3 else 1 := rfl

/-- `spdPathThreeNet` belongs to `C_3`. -/
theorem isFiniteUniformOfCard_spdPathThreeNet :
    spdPathThreeNet.IsFiniteUniformOfCard 3 := by
  simpa using MeasureNetwork.isFiniteUniformOfCard_ofFiniteUniform (Fin 3) spdPathThreeNet.omega

/-- `spdCompleteThreeNet` belongs to `C_3`. -/
theorem isFiniteUniformOfCard_spdCompleteThreeNet :
    spdCompleteThreeNet.IsFiniteUniformOfCard 3 := by
  simpa using MeasureNetwork.isFiniteUniformOfCard_ofFiniteUniform (Fin 3) spdCompleteThreeNet.omega

/-- `spdPathThreeNet` has a symmetric positive definite network function. -/
theorem isSymmPosDef_spdPathThreeNet : spdPathThreeNet.IsSymmPosDef := by
  rw [MeasureNetwork.isSymmPosDef_iff]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [spdPathThreeNet]
  · have hquad : star x ⬝ᵥ ((Matrix.of fun i j : Fin 3 ↦
        spdPathThreeNet.omega (i, j)) *ᵥ x) =
        x 0 ^ 2 + (x 0 + x 1) ^ 2 + (x 1 + x 2) ^ 2 + x 2 ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_three, Matrix.of_apply, star_trivial]
      norm_num
      ring
    rw [hquad]
    have hnz : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra! hall
      apply hx
      ext i
      fin_cases i
      · exact hall.1
      · exact hall.2.1
      · exact hall.2.2
    rcases hnz with h0 | h1 | h2
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2), sq_nonneg (x 2)]
    · by_cases h0 : x 0 = 0
      · have h01 : x 0 + x 1 ≠ 0 := by simpa [h0] using h1
        have : 0 < (x 0 + x 1) ^ 2 := sq_pos_of_ne_zero h01
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1 + x 2), sq_nonneg (x 2)]
      · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
        nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2), sq_nonneg (x 2)]
    · have : 0 < x 2 ^ 2 := sq_pos_of_ne_zero h2
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2)]

/-- `spdCompleteThreeNet` has a symmetric positive definite network function. -/
theorem isSymmPosDef_spdCompleteThreeNet : spdCompleteThreeNet.IsSymmPosDef := by
  rw [MeasureNetwork.isSymmPosDef_iff]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [spdCompleteThreeNet]
  · have hquad : star x ⬝ᵥ ((Matrix.of fun i j : Fin 3 ↦
        spdCompleteThreeNet.omega (i, j)) *ᵥ x) =
        2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + (x 0 + x 1 + x 2) ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_three, Matrix.of_apply, star_trivial]
      norm_num
      ring
    rw [hquad]
    have hnz : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra! hall
      apply hx
      ext i
      fin_cases i
      · exact hall.1
      · exact hall.2.1
      · exact hall.2.2
    rcases hnz with h0 | h1 | h2
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 0 + x 1 + x 2)]
    · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 2), sq_nonneg (x 0 + x 1 + x 2)]
    · have : 0 < x 2 ^ 2 := sq_pos_of_ne_zero h2
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 + x 1 + x 2)]

/-- `GW_2(spdPathThreeNet, spdCompleteThreeNet)` is realized by a measure-preserving bijection
between the two three-point symmetric positive definite measure networks. -/
theorem exists_measurePreserving_spdPathThreeNet_spdCompleteThreeNet :
    ∃ φ : spdPathThreeNet → spdCompleteThreeNet,
      MeasurePreserving φ spdPathThreeNet.mu spdCompleteThreeNet.mu ∧
      mapDistortion 2 spdPathThreeNet spdCompleteThreeNet φ =
        gwEDist 2 spdPathThreeNet spdCompleteThreeNet :=
  exists_measurePreserving_mapDistortion_two_eq_gwEDist (by decide)
    spdPathThreeNet spdCompleteThreeNet
    isFiniteUniformOfCard_spdPathThreeNet isFiniteUniformOfCard_spdCompleteThreeNet
    isSymmPosDef_spdPathThreeNet isSymmPosDef_spdCompleteThreeNet

/-- `spdPathThreeNet` and `spdCompleteThreeNet` have strictly positive `GW_2` distance, hence are
not weakly isomorphic. -/
theorem gwEDist_two_spdPathThreeNet_spdCompleteThreeNet_pos :
    0 < gwEDist 2 spdPathThreeNet spdCompleteThreeNet := by
  obtain ⟨φ, hφ, hdist⟩ := exists_measurePreserving_spdPathThreeNet_spdCompleteThreeNet
  rw [← hdist]
  refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
  have hrpow_pos : 0 < mapDistortion 2 spdPathThreeNet spdCompleteThreeNet φ ^ (2 : ℝ) := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hint := mapDistortion_rpow_eq_lintegral (p := 2) two_ne_zero ENNReal.ofNat_ne_top
      hφ.measurable
    rw [h2] at hint
    rw [hint, lintegral_fintype]
    refine lt_of_lt_of_le ?_
      (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ ((0 : Fin 3), (0 : Fin 3))))
    have hmu0 : spdPathThreeNet.mu {(0 : Fin 3)} = (3 : ℝ≥0∞)⁻¹ :=
      isFiniteUniformOfCard_spdPathThreeNet.mu_singleton 0
    have hprod0 : (spdPathThreeNet.mu.prod spdPathThreeNet.mu) {((0 : Fin 3), (0 : Fin 3))} =
        (3 : ℝ≥0∞)⁻¹ * (3 : ℝ≥0∞)⁻¹ := by
      rw [← Set.singleton_prod_singleton, Measure.prod_prod, hmu0]
    have homegaX : spdPathThreeNet.omega (0, 0) = 2 := rfl
    have homegaY : spdCompleteThreeNet.omega (φ 0, φ 0) = 3 := by simp
    rw [hprod0, homegaX, homegaY]
    have hed : edist (2 : ℝ) 3 = 1 := by
      rw [edist_dist, Real.dist_eq]
      norm_num
    rw [hed, ENNReal.one_rpow, one_mul]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top 3))
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top 3))
  rw [h0, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] at hrpow_pos
  exact lt_irrefl 0 hrpow_pos

/-- The pure `{0, 1}` adjacency measure network of `K_3` is not symmetric positive definite,
since its diagonal vanishes. -/
theorem not_isSymmPosDef_completeGraph_three :
    ¬ (simpleGraphToMeasureNetwork (SimpleGraph.completeGraph (Fin 3))).IsSymmPosDef := by
  intro hpd
  have hpos := hpd.omega_diag_pos (0 : Fin 3)
  have hzero : (simpleGraphToMeasureNetwork (SimpleGraph.completeGraph (Fin 3))).omega (0, 0) = 0 :=
    (simpleGraphToMeasureNetwork_omega_eq_zero_iff (SimpleGraph.completeGraph (Fin 3)) 0 0).mpr
      (by simp)
  linarith

end Papers.arxiv_2212_14123
