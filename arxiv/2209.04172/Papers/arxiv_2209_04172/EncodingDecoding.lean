module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cuevas, Javier Álvarez-Vizoso,
   Carlos Beltrán, Ignacio Santamaría, Vít Tuček, and Gunnar Peters, "Constellations on the Sphere
   with Efficient Encoding-Decoding for Noncoherent Communications", arXiv:2209.04172 (v1),
   https://arxiv.org/abs/2209.04172. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2209_04172.Defs
public import Papers.arxiv_2209_04172.MappingTheta1
public import Papers.arxiv_2209_04172.MappingTheta2

import Mathlib.Data.Set.Card
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Encoding, Constellation Rate, and Hopf Map for the Grass-Lattice Constellation

Formalization of Section 2 (SIMO channel model and ML chordal-distance detection) and Section 4
(lattice discretization, constellation cardinality, spectral efficiency, and $T = 2$ Hopf map) of
Cuevas, Álvarez-Vizoso, Beltrán, Santamaría, Tuček, and Peters, *"Constellations on the Sphere with
Efficient Encoding-Decoding for Noncoherent Communications"* (`arXiv:2209.04172v1`), under standard
Lean axioms. (Single-antenna and multi-antenna decoders and Section 5 minimum chordal distance and
coherent pilot baseline are formalized in `Papers.arxiv_2209_04172.GrassLatticeDecoders`.)

## Main declarations

* **Section 2 (SIMO channel & ML detection)**: `simoReceivedSignal_noiseless`,
  `ofUnitVec_smul_eq`, `mlMetric_eq_norm_conjTranspose_mulVec`, `mlMetric_colVec_eq_norm_inner_sq`,
  `mlMetric_smul_unitary`, `mlMetric_eq_rank_one_sub_sq_chordalDist`,
  `isMLCodeword_iff_min_chordalDist`, `mlMetric_noiseless_eq`, `isMLCodeword_noiseless`.
* **Section 4 (Lattice, cardinality & spectral efficiency)**: `strictMono_latticePoint`,
  `latticePoint_zero`, `latticePoint_last`, `latticePoint_mem_Icc`, `latticePoint_mem_Ioo`,
  `grassLatticeGrid_subset_hypercubeOpen`, `ncard_latticeSet`, `ncard_grassLatticeGrid`,
  `vartheta3_injective_on_ball`, `vartheta_injOn_hypercubeOpen`, `codewordVec_injOn_hypercubeOpen`,
  `norm_euclidVec_codewordVec`, `ncard_grassLatticeCodebook`, `ncard_grassLatticeCodebookVecs`,
  `spectralEfficiency_eq`, `logb_card_div_eq_spectralEfficiency`,
  `logb_ncard_grassLatticeCodebook_div`.
* **Section 4 (Hopf map for $T = 2$)**: `norm_hopfMap`, `hopfMap_eq_iff`,
  `hopfMap_surjective`, `hopfMap_theta3Vec_two`, `hopfMap_codewordVec_two`,
  `hopfMap_codewordVec_two_eq`.

## Source correspondence

* Section 2:
  noiseless SIMO channel, unit-phase invariance, and rank-`1` ML / chordal-distance equivalence.
* Section 4: lattice discretization, constellation
  cardinality $2^{2B(T-1)}$, spectral efficiency $R = 2B(1 - 1/T)$, and Hopf fibration for $T = 2$.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Module Filter Matrix NormedSpace
open scoped Topology ComplexOrder MatrixOrder InnerProductSpace NNReal

namespace Papers.arxiv_2209_04172

/-! ### 1. Section 2: SIMO Channel Model and ML Detector -/

/-- Entrywise evaluation of the noiseless SIMO channel `simoReceivedSignal x h ρ 0`. -/
@[grind =]
theorem simoReceivedSignal_noiseless_apply {T N : ℕ} (x : Fin T → ℂ) (h : Fin N → ℂ) (ρ : ℝ)
    (t : Fin T) (n : Fin N) :
    simoReceivedSignal x h ρ 0 t n = x t * h n := by
  simp

/-- In the noiseless regime `W = 0`, the SIMO received matrix is the rank-`1` outer product
$\mathbf{Y} = \mathbf{x}\mathbf{h}^{\mathrm{T}}$. -/
theorem simoReceivedSignal_noiseless {T N : ℕ} (x : Fin T → ℂ) (h : Fin N → ℂ) (ρ : ℝ) :
    simoReceivedSignal x h ρ 0 = Matrix.of fun t n => x t * h n := by
  ext t n
  simp

/-- Helper showing that scaling a unit vector `u` by a nonzero complex scalar `c` spans the same
rank-`1` subspace in `TauCeti.finiteGrassmannian ℂ 1 T`. -/
theorem ofUnitVec_smul_eq_self {T : ℕ} {u : EuclideanSpace ℂ (Fin T)} (hu : ‖u‖ = 1)
    {c : ℂ} (hc : c ≠ 0) (hcu : ‖c • u‖ = 1) :
    TauCeti.finiteGrassmannian.ofUnitVec (c • u) hcu =
      TauCeti.finiteGrassmannian.ofUnitVec u hu := by
  apply TauCeti.finiteGrassmannian.toEuclidean_injective
  rw [TauCeti.finiteGrassmannian.toEuclidean_ofUnitVec,
    TauCeti.finiteGrassmannian.toEuclidean_ofUnitVec,
    Submodule.span_singleton_smul_eq (Ne.isUnit hc)]

/-- Scaling a unit vector `x` by any nonzero complex channel scalar `h` produces the same line in
$\mathbb{G}(1, \mathbb{C}^T)$. -/
theorem ofUnitVec_smul_eq {T : ℕ} (x : Fin T → ℂ) (hx : ‖euclidVec T x‖ = 1)
    {h : ℂ} (hh : h ≠ 0) :
    have hy : euclidVec T (h • x) ≠ 0 :=
      fun h0 => hh (by simpa [norm_smul, hx] using congrArg norm h0)
    TauCeti.finiteGrassmannian.ofUnitVec
        (‖euclidVec T (h • x)‖⁻¹ • euclidVec T (h • x)) (norm_smul_inv_norm hy) =
      TauCeti.finiteGrassmannian.ofUnitVec (euclidVec T x) hx := by
  intro hy
  have hsmul : ‖euclidVec T (h • x)‖⁻¹ • euclidVec T (h • x) =
      (((‖euclidVec T (h • x)‖⁻¹ : ℝ) : ℂ) * h) • euclidVec T x := by
    ext t
    simp [mul_assoc]
  have hc : (((‖euclidVec T (h • x)‖⁻¹ : ℝ) : ℂ) * h) ≠ 0 := by
    refine mul_ne_zero ?_ hh
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hy))
  have hnorm : ‖(((‖euclidVec T (h • x)‖⁻¹ : ℝ) : ℂ) * h) • euclidVec T x‖ = 1 := by
    rw [← hsmul]
    exact norm_smul_inv_norm hy
  rw [← ofUnitVec_smul_eq_self hx hc hnorm]
  congr 1

/-- The ML correlation metric `mlMetric Y x` equals the squared Euclidean norm of
$\mathbf{Y}^{\mathrm{H}} \mathbf{x} \in \mathbb{C}^N$. -/
theorem mlMetric_eq_norm_conjTranspose_mulVec {T N : ℕ} (Y : Matrix (Fin T) (Fin N) ℂ)
    (x : Fin T → ℂ) :
    mlMetric Y x = ‖(WithLp.toLp 2 (Yᴴ *ᵥ x) : EuclideanSpace ℂ (Fin N))‖ ^ 2 := by
  rw [mlMetric_def, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, RCLike.star_def]

/-- Single-antenna (`N = 1`) specialization of `mlMetric`: for a received vector
$\mathbf{y} \in \mathbb{C}^T$, `mlMetric` equals $|\langle \mathbf{y}, \mathbf{x} \rangle|^2$. -/
theorem mlMetric_colVec_eq_norm_inner_sq {T : ℕ} (y x : Fin T → ℂ) :
    mlMetric (Matrix.of fun t (_ : Fin 1) => y t) x = ‖⟪euclidVec T y, euclidVec T x⟫_ℂ‖ ^ 2 := by
  rw [mlMetric_def, Fin.sum_univ_one]
  congr 2
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [RCLike.inner_apply, Matrix.of_apply, RCLike.star_def]
  rw [mul_comm]

/-- Unit-modulus phase invariance of the ML detector: `mlMetric Y (u • x) = mlMetric Y x` whenever
`‖u‖ = 1`. -/
theorem mlMetric_smul_unitary {T N : ℕ} (Y : Matrix (Fin T) (Fin N) ℂ) (x : Fin T → ℂ)
    {u : ℂ} (hu : ‖u‖ = 1) :
    mlMetric Y (u • x) = mlMetric Y x := by
  simp only [mlMetric_def, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hsum : (∑ t : Fin T, star (Y t n) * (u * x t)) =
      u * ∑ t : Fin T, star (Y t n) * x t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [hsum, norm_mul, hu, one_mul]

/-- For a single receive antenna (`N = 1`) and a nonzero received vector $\mathbf{y} \in
\mathbb{C}^T$, the ML metric of a unit vector $\mathbf{x} \in \mathbb{C}^T$ equals
$\|\mathbf{y}\|_2^2 \left(1 - d_c([\mathbf{x}], [\mathbf{y}])^2\right)$. -/
theorem mlMetric_eq_rank_one_sub_sq_chordalDist {T : ℕ} (x y : Fin T → ℂ)
    (hx : ‖euclidVec T x‖ = 1) (hy : euclidVec T y ≠ 0) :
    mlMetric (Matrix.of fun t (_ : Fin 1) => y t) x =
      ‖euclidVec T y‖ ^ 2 *
        (1 - TauCeti.finiteGrassmannian.chordalDist
          (TauCeti.finiteGrassmannian.ofUnitVec (euclidVec T x) hx)
          (TauCeti.finiteGrassmannian.ofUnitVec
            (‖euclidVec T y‖⁻¹ • euclidVec T y) (norm_smul_inv_norm hy)) ^ 2) := by
  set uy : EuclideanSpace ℂ (Fin T) := ‖euclidVec T y‖⁻¹ • euclidVec T y
  have huy : ‖uy‖ = 1 := norm_smul_inv_norm hy
  rw [TauCeti.finiteGrassmannian.chordalDist_ofUnitVec_eq_sqrt_one_sub_sq hx huy]
  have hle : ‖⟪euclidVec T x, uy⟫_ℂ‖ ^ 2 ≤ 1 := by
    have hcs : ‖⟪euclidVec T x, uy⟫_ℂ‖ ≤ ‖euclidVec T x‖ * ‖uy‖ := norm_inner_le_norm _ _
    rw [hx, huy, mul_one] at hcs
    nlinarith [norm_nonneg ⟪euclidVec T x, uy⟫_ℂ]
  rw [Real.sq_sqrt (sub_nonneg.mpr hle), sub_sub_cancel]
  have hinner : ‖⟪euclidVec T x, uy⟫_ℂ‖ =
      ‖euclidVec T y‖⁻¹ * ‖⟪euclidVec T y, euclidVec T x⟫_ℂ‖ := by
    have huy' : uy = ((‖euclidVec T y‖⁻¹ : ℝ) : ℂ) • euclidVec T y := by
      ext t
      simp [uy]
    rw [huy', inner_smul_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_inner_symm]
  rw [mlMetric_colVec_eq_norm_inner_sq, hinner, mul_pow]
  have hynorm : ‖euclidVec T y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  field_simp

/-- For `N = 1` and a codebook `C` of unit-norm vectors, ML detection is equivalent to minimizing
the Grassmannian chordal distance to the received line $[\mathbf{y}]$. -/
theorem isMLCodeword_iff_min_chordalDist {T : ℕ} (C : Set (Fin T → ℂ))
    (hC : ∀ x ∈ C, ‖euclidVec T x‖ = 1) (y : Fin T → ℂ) (hy : euclidVec T y ≠ 0)
    (x : Fin T → ℂ) :
    IsMLCodeword C (Matrix.of fun t (_ : Fin 1) => y t) x ↔
      ∃ hx : ‖euclidVec T x‖ = 1, x ∈ C ∧ ∀ x' ∈ C, ∀ hx' : ‖euclidVec T x'‖ = 1,
        TauCeti.finiteGrassmannian.chordalDist
            (TauCeti.finiteGrassmannian.ofUnitVec (euclidVec T x) hx)
            (TauCeti.finiteGrassmannian.ofUnitVec
              (‖euclidVec T y‖⁻¹ • euclidVec T y) (norm_smul_inv_norm hy)) ≤
          TauCeti.finiteGrassmannian.chordalDist
            (TauCeti.finiteGrassmannian.ofUnitVec (euclidVec T x') hx')
            (TauCeti.finiteGrassmannian.ofUnitVec
              (‖euclidVec T y‖⁻¹ • euclidVec T y) (norm_smul_inv_norm hy)) := by
  rw [isMLCodeword_iff]
  have hypos : (0 : ℝ) < ‖euclidVec T y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
  constructor
  · rintro ⟨hxC, hmax⟩
    have hx := hC x hxC
    refine ⟨hx, hxC, fun x' hx'C hx' => ?_⟩
    have hle := hmax x' hx'C
    rw [mlMetric_eq_rank_one_sub_sq_chordalDist x y hx hy,
      mlMetric_eq_rank_one_sub_sq_chordalDist x' y hx' hy] at hle
    have hsq : TauCeti.finiteGrassmannian.chordalDist
        (TauCeti.finiteGrassmannian.ofUnitVec (euclidVec T x) hx)
        (TauCeti.finiteGrassmannian.ofUnitVec
          (‖euclidVec T y‖⁻¹ • euclidVec T y) (norm_smul_inv_norm hy)) ^ 2 ≤
        TauCeti.finiteGrassmannian.chordalDist
        (TauCeti.finiteGrassmannian.ofUnitVec (euclidVec T x') hx')
        (TauCeti.finiteGrassmannian.ofUnitVec
          (‖euclidVec T y‖⁻¹ • euclidVec T y) (norm_smul_inv_norm hy)) ^ 2 := by
      nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (TauCeti.finiteGrassmannian.chordalDist_nonneg _ _) hsq
  · rintro ⟨hx, hxC, hmin⟩
    refine ⟨hxC, fun x' hx'C => ?_⟩
    have hx' := hC x' hx'C
    rw [mlMetric_eq_rank_one_sub_sq_chordalDist x y hx hy,
      mlMetric_eq_rank_one_sub_sq_chordalDist x' y hx' hy]
    have hcd := hmin x' hx'C hx'
    have hsq : TauCeti.finiteGrassmannian.chordalDist
        (TauCeti.finiteGrassmannian.ofUnitVec (euclidVec T x) hx)
        (TauCeti.finiteGrassmannian.ofUnitVec
          (‖euclidVec T y‖⁻¹ • euclidVec T y) (norm_smul_inv_norm hy)) ^ 2 ≤
        TauCeti.finiteGrassmannian.chordalDist
        (TauCeti.finiteGrassmannian.ofUnitVec (euclidVec T x') hx')
        (TauCeti.finiteGrassmannian.ofUnitVec
          (‖euclidVec T y‖⁻¹ • euclidVec T y) (norm_smul_inv_norm hy)) ^ 2 :=
      pow_le_pow_left₀ (TauCeti.finiteGrassmannian.chordalDist_nonneg _ _) hcd 2
    nlinarith

/-- Helper: the inner product of a unit vector in `EuclideanSpace ℂ (Fin T)` with itself is `1`.
-/
theorem inner_self_eq_one_of_norm_eq_one {T : ℕ} {u : EuclideanSpace ℂ (Fin T)}
    (hu : ‖u‖ = 1) :
    ⟪u, u⟫_ℂ = 1 := by
  have hnorm : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
  have hsum : (∑ t : Fin T, u t * (starRingEnd ℂ) (u t)) = 1 := by
    have h0 : ∑ t : Fin T, (Complex.normSq (u t) : ℂ) = 1 := by
      exact_mod_cast (by simpa [EuclideanSpace.norm_sq_eq, Complex.normSq_eq_norm_sq] using hnorm)
    simpa [Complex.mul_conj] using h0
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply]
  rw [← hsum]

/-- In the noiseless SIMO channel, the ML correlation metric of any candidate vector `v` factors as
`‖euclidVec N h‖ ^ 2 * ‖⟪euclidVec T x, euclidVec T v⟫_ℂ‖ ^ 2`. -/
theorem mlMetric_noiseless_eq {T N : ℕ} (x v : Fin T → ℂ) (h : Fin N → ℂ) (ρ : ℝ) :
    mlMetric (simoReceivedSignal x h ρ 0) v =
      ‖euclidVec N h‖ ^ 2 * ‖⟪euclidVec T x, euclidVec T v⟫_ℂ‖ ^ 2 := by
  rw [mlMetric_def, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hsum : (∑ t : Fin T, star (simoReceivedSignal x h ρ 0 t n) * v t) =
      star (h n) * ⟪euclidVec T x, euclidVec T v⟫_ℂ := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [RCLike.inner_apply, mul_comm, mul_left_comm]
  rw [hsum, norm_mul, norm_star]
  ring

/-- In the noiseless SIMO channel with `N` receive antennas, the transmitted unit-norm codeword
`x ∈ C` achieves the maximum-likelihood metric `‖euclidVec N h‖ ^ 2` and satisfies `IsMLCodeword`.
-/
theorem isMLCodeword_noiseless {T N : ℕ} (C : Set (Fin T → ℂ))
    (hC : ∀ x' ∈ C, ‖euclidVec T x'‖ = 1) (x : Fin T → ℂ) (hxC : x ∈ C)
    (h : Fin N → ℂ) (ρ : ℝ) :
    mlMetric (simoReceivedSignal x h ρ 0) x = ‖euclidVec N h‖ ^ 2 ∧
      IsMLCodeword C (simoReceivedSignal x h ρ 0) x := by
  have hx1 : ‖euclidVec T x‖ = 1 := hC x hxC
  have hself : mlMetric (simoReceivedSignal x h ρ 0) x = ‖euclidVec N h‖ ^ 2 := by
    rw [mlMetric_noiseless_eq, inner_self_eq_one_of_norm_eq_one hx1]
    simp
  refine ⟨hself, (isMLCodeword_iff _ _ _).mpr ⟨hxC, fun x' hx'C => ?_⟩⟩
  rw [hself, mlMetric_noiseless_eq]
  have hcs : ‖⟪euclidVec T x, euclidVec T x'⟫_ℂ‖ ≤ 1 := by
    have hle : ‖⟪euclidVec T x, euclidVec T x'⟫_ℂ‖ ≤ ‖euclidVec T x‖ * ‖euclidVec T x'‖ :=
      norm_inner_le_norm _ _
    rwa [hx1, hC x' hx'C, mul_one] at hle
  have hsq : ‖⟪euclidVec T x, euclidVec T x'⟫_ℂ‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg ⟪euclidVec T x, euclidVec T x'⟫_ℂ]
  nlinarith [sq_nonneg ‖euclidVec N h‖]

/-! ### 2. Section 4: Lattice Discretization, Codebook Cardinality, and Spectral Efficiency -/

/-- For `1 ≤ B` and `α < 1 / 2`, the `B`-bit scalar lattice `latticePoint B α` is strictly
increasing on `Fin (2 ^ B)`. -/
theorem strictMono_latticePoint {B : ℕ} (hB : 1 ≤ B) {α : ℝ} (hα : α < 1 / 2) :
    StrictMono (latticePoint B α) := by
  intro p q hpq
  rw [latticePoint_def, latticePoint_def]
  have h2B : (0 : ℝ) < (2 ^ B : ℝ) - 1 := by
    have h2 : 2 ≤ 2 ^ B := Nat.le_self_pow (by omega) 2
    have h1 : (1 : ℝ) < (2 ^ B : ℝ) := by exact_mod_cast (by omega : 1 < 2 ^ B)
    linarith
  have h12 : (0 : ℝ) < 1 - 2 * α := by linarith
  have hpqR : (p : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hpq
  gcongr

/-- The initial lattice point (`p = 0`) equals `α`. -/
@[simp]
theorem latticePoint_zero (B : ℕ) (α : ℝ) :
    latticePoint B α 0 = α := by
  simp [latticePoint_def]

/-- For `1 ≤ B`, the final lattice point (`p = 2 ^ B - 1`) equals `1 - α`. -/
@[simp]
theorem latticePoint_last {B : ℕ} (hB : 1 ≤ B) (α : ℝ) :
    latticePoint B α ⟨2 ^ B - 1, Nat.sub_lt (Nat.two_pow_pos B) zero_lt_one⟩ = 1 - α := by
  rw [latticePoint_def]
  have h2B : (1 : ℝ) < (2 ^ B : ℝ) := by
    have : 2 ≤ 2 ^ B := Nat.le_self_pow (by omega) 2
    exact_mod_cast (by omega : 1 < 2 ^ B)
  have hcast : (((2 ^ B - 1 : ℕ) : ℝ)) = (2 ^ B : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.two_pow_pos B)]
    simp
  rw [hcast, mul_div_cancel_left₀ (1 - 2 * α) (sub_ne_zero.mpr h2B.ne')]
  ring

/-- For `1 ≤ B` and `α < 1 / 2`, every lattice point lies in the closed interval `[α, 1 - α]`. -/
theorem latticePoint_mem_Icc {B : ℕ} (hB : 1 ≤ B) {α : ℝ} (hα : α < 1 / 2)
    (p : Fin (2 ^ B)) :
    latticePoint B α p ∈ Icc α (1 - α) := by
  have hmono := strictMono_latticePoint hB hα
  have h0 : (0 : Fin (2 ^ B)) ≤ p := Fin.zero_le p
  have hlast : p ≤ ⟨2 ^ B - 1, Nat.sub_lt (Nat.two_pow_pos B) zero_lt_one⟩ := by
    change p.1 ≤ 2 ^ B - 1
    omega
  refine ⟨?_, ?_⟩
  · have hle := hmono.monotone h0
    rwa [latticePoint_zero] at hle
  · have hle := hmono.monotone hlast
    rwa [latticePoint_last hB] at hle

/-- For `1 ≤ B` and `0 < α < 1 / 2`, every lattice point lies in the open unit interval `(0, 1)`.
-/
theorem latticePoint_mem_Ioo {B : ℕ} (hB : 1 ≤ B) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2)
    (p : Fin (2 ^ B)) :
    latticePoint B α p ∈ Ioo (0 : ℝ) 1 := by
  have hmem := latticePoint_mem_Icc hB hα₁ p
  exact ⟨lt_of_lt_of_le hα₀ hmem.1, lt_of_le_of_lt hmem.2 (by linarith)⟩

/-- For `1 ≤ B` and `0 < α < 1 / 2`, the product lattice `grassLatticeGrid T B α` is contained in
the open unit hypercube $\mathcal{I} = (0, 1)^{2(T-1)}$. -/
theorem grassLatticeGrid_subset_hypercubeOpen {T B : ℕ} (hB : 1 ≤ B) {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1 / 2) :
    grassLatticeGrid T B α ⊆ hypercubeOpen T := by
  intro p hp
  rw [mem_grassLatticeGrid_iff] at hp
  rw [mem_hypercubeOpen_iff]
  refine ⟨fun k => ?_, fun k => ?_⟩
  · obtain ⟨q, hq⟩ := mem_latticeSet_iff.mp (hp.1 k)
    rw [← hq]
    exact latticePoint_mem_Ioo hB hα₀ hα₁ q
  · obtain ⟨q, hq⟩ := mem_latticeSet_iff.mp (hp.2 k)
    rw [← hq]
    exact latticePoint_mem_Ioo hB hα₀ hα₁ q

/-- For `1 ≤ B` and `α < 1 / 2`, the `B`-bit scalar lattice has cardinality `2 ^ B`. -/
theorem ncard_latticeSet {B : ℕ} (hB : 1 ≤ B) {α : ℝ} (hα : α < 1 / 2) :
    (latticeSet B α).ncard = 2 ^ B := by
  have hrange : latticeSet B α = Set.range (latticePoint B α) :=
    Set.ext fun _ => mem_latticeSet_iff
  rw [hrange, Set.ncard_range_of_injective (strictMono_latticePoint hB hα).injective, Nat.card_fin]

/-- For `1 ≤ B` and `α < 1 / 2`, the product lattice `grassLatticeGrid T B α` has cardinality
`2 ^ (2 * B * (T - 1))`. -/
theorem ncard_grassLatticeGrid {T B : ℕ} (hB : 1 ≤ B) {α : ℝ} (hα : α < 1 / 2) :
    (grassLatticeGrid T B α).ncard = 2 ^ (2 * B * (T - 1)) := by
  let φ : ((Fin (T - 1) → Fin (2 ^ B)) × (Fin (T - 1) → Fin (2 ^ B))) → HypercubePoint T :=
    fun uv => (fun k => latticePoint B α (uv.1 k), fun k => latticePoint B α (uv.2 k))
  have hinj : Function.Injective φ := by
    intro uv₁ uv₂ h
    have hlat := (strictMono_latticePoint hB hα).injective
    exact Prod.ext
      (funext fun k => hlat (congrFun (congrArg Prod.fst h) k))
      (funext fun k => hlat (congrFun (congrArg Prod.snd h) k))
  have hrange : grassLatticeGrid T B α = Set.range φ := by
    ext p
    rw [mem_grassLatticeGrid_iff, Set.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      choose u hu using fun k => (mem_latticeSet_iff.mp (h1 k))
      choose v hv using fun k => (mem_latticeSet_iff.mp (h2 k))
      exact ⟨(u, v), Prod.ext (funext hu) (funext hv)⟩
    · rintro ⟨⟨u, v⟩, rfl⟩
      exact ⟨fun k => mem_latticeSet_iff.mpr ⟨u k, rfl⟩,
        fun k => mem_latticeSet_iff.mpr ⟨v k, rfl⟩⟩
  rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  calc (2 ^ B) ^ (T - 1) * (2 ^ B) ^ (T - 1)
      = 2 ^ (B * (T - 1)) * 2 ^ (B * (T - 1)) := by rw [← pow_mul]
    _ = 2 ^ (B * (T - 1) + B * (T - 1)) := by rw [← pow_add]
    _ = 2 ^ (2 * B * (T - 1)) := by congr 1; ring

/-- Injectivity of $\vartheta_3$ on the open unit ball $\mathbb{B}_{\mathbb{C}^{T-1}}(0, 1)$
for `1 ≤ T`. -/
theorem vartheta3_injective_on_ball {T : ℕ} (hT : 1 ≤ T) {w₁ w₂ : Fin (T - 1) → ℂ}
    (hw₁ : w₁ ∈ complexUnitBall (T - 1)) (hw₂ : w₂ ∈ complexUnitBall (T - 1))
    (h : vartheta3 T hT w₁ = vartheta3 T hT w₂) :
    w₁ = w₂ := by
  rw [vartheta3_of_mem hT hw₁, vartheta3_of_mem hT hw₂] at h
  have hspan : Submodule.span ℂ {euclidVec T (theta3Vec T hT w₁)} =
      Submodule.span ℂ {euclidVec T (theta3Vec T hT w₂)} := by
    have h' := congrArg TauCeti.finiteGrassmannian.toEuclidean h
    simpa only [TauCeti.finiteGrassmannian.toEuclidean_ofUnitVec] using h'
  have hmem : euclidVec T (theta3Vec T hT w₁) ∈
      Submodule.span ℂ {euclidVec T (theta3Vec T hT w₂)} :=
    hspan ▸ Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hc_norm : ‖c‖ = 1 := by
    have hnorm := congrArg norm hc
    rw [norm_smul, norm_euclidVec_theta3Vec hT hw₁,
      norm_euclidVec_theta3Vec hT hw₂, mul_one] at hnorm
    exact hnorm
  set r₁ : ℝ := Real.sqrt (1 - euclidNormSq (T - 1) w₁)
  set r₂ : ℝ := Real.sqrt (1 - euclidNormSq (T - 1) w₂)
  have hr₁ : 0 < r₁ := Real.sqrt_pos.mpr (sub_pos.mpr ((mem_complexUnitBall_iff_normSq w₁).1 hw₁))
  have hr₂ : 0 < r₂ := Real.sqrt_pos.mpr (sub_pos.mpr ((mem_complexUnitBall_iff_normSq w₂).1 hw₂))
  have h0 : c * (r₂ : ℂ) = (r₁ : ℂ) := by
    have hcoord := congrFun (congrArg WithLp.ofLp hc) ⟨0, hT⟩
    simpa [theta3Vec_def, vecCons_zero, r₁, r₂] using hcoord
  have hc_eq : c = 1 := by
    have hc_real : c = ((r₁ / r₂ : ℝ) : ℂ) := by
      have hr₂_ne : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂.ne'
      rw [Complex.ofReal_div, eq_div_iff hr₂_ne]
      exact h0
    have hdiv : r₁ / r₂ = 1 := by
      have hn : ‖((r₁ / r₂ : ℝ) : ℂ)‖ = 1 := hc_real ▸ hc_norm
      rw [Complex.norm_real, Real.norm_of_nonneg (div_pos hr₁ hr₂).le] at hn
      exact hn
    rw [hc_real, hdiv, Complex.ofReal_one]
  rw [hc_eq, one_smul] at hc
  ext k
  have hk := congrFun (congrArg WithLp.ofLp hc) ⟨k.1 + 1, by omega⟩
  simpa [theta3Vec_def, vecCons_succ] using hk.symm

/-- Injectivity of the full Grass-Lattice map $\vartheta$ on the open unit hypercube
$\mathcal{I} = (0, 1)^{2(T-1)}$ for `2 ≤ T`. -/
theorem vartheta_injOn_hypercubeOpen {T : ℕ} (hT : 2 ≤ T) :
    Set.InjOn (vartheta T hT) (hypercubeOpen T) := by
  intro p₁ hp₁ p₂ hp₂ h
  rw [vartheta_def, vartheta_def] at h
  have hw := vartheta3_injective_on_ball (by omega : 1 ≤ T)
    (vartheta2_mem_complexUnitBall hT (vartheta1 T p₁))
    (vartheta2_mem_complexUnitBall hT (vartheta1 T p₂)) h
  have hz := vartheta2_injective hT hw
  have hp := congrArg (vartheta1Inv T) hz
  simpa only [vartheta1Inv_vartheta1 hp₁, vartheta1Inv_vartheta1 hp₂] using hp

/-- Injectivity of the codeword vector map `codewordVec T hT` on `hypercubeOpen T` for `2 ≤ T`.
-/
theorem codewordVec_injOn_hypercubeOpen {T : ℕ} (hT : 2 ≤ T) :
    Set.InjOn (codewordVec T hT) (hypercubeOpen T) := by
  intro p₁ hp₁ p₂ hp₂ h
  refine vartheta_injOn_hypercubeOpen hT hp₁ hp₂ ?_
  rw [vartheta_def, vartheta_def,
    vartheta3_of_mem (by omega) (vartheta2_mem_complexUnitBall hT (vartheta1 T p₁)),
    vartheta3_of_mem (by omega) (vartheta2_mem_complexUnitBall hT (vartheta1 T p₂))]
  have hc : codewordVec T hT p₁ = codewordVec T hT p₂ := h
  rw [codewordVec_def, codewordVec_def] at hc
  congr 1
  exact congrArg (euclidVec T) hc

/-- Every Grass-Lattice codeword vector `codewordVec T hT p` has unit Euclidean norm. -/
theorem norm_euclidVec_codewordVec {T : ℕ} (hT : 2 ≤ T) (p : HypercubePoint T) :
    ‖euclidVec T (codewordVec T hT p)‖ = 1 := by
  rw [codewordVec_def]
  exact norm_euclidVec_theta3Vec (by omega) (vartheta2_mem_complexUnitBall hT (vartheta1 T p))

/-- For `p ∈ grassLatticeGrid T B α`, `vartheta T hT p` belongs to
`grassLatticeCodebook T B hT α`. -/
theorem vartheta_mem_grassLatticeCodebook {T B : ℕ} (hT : 2 ≤ T) {α : ℝ}
    {p : HypercubePoint T} (hp : p ∈ grassLatticeGrid T B α) :
    vartheta T hT p ∈ grassLatticeCodebook T B hT α :=
  (grassLatticeCodebook_def T B hT α).symm ▸ ⟨p, hp, rfl⟩

/-- For `p ∈ grassLatticeGrid T B α`, `codewordVec T hT p` belongs to
`grassLatticeCodebookVecs T B hT α`. -/
theorem codewordVec_mem_grassLatticeCodebookVecs {T B : ℕ} (hT : 2 ≤ T) {α : ℝ}
    {p : HypercubePoint T} (hp : p ∈ grassLatticeGrid T B α) :
    codewordVec T hT p ∈ grassLatticeCodebookVecs T B hT α :=
  (grassLatticeCodebookVecs_def T B hT α).symm ▸ ⟨p, hp, rfl⟩

/-- For `2 ≤ T`, `1 ≤ B`, and `0 < α < 1 / 2`, the Grass-Lattice Grassmannian constellation
`grassLatticeCodebook T B hT α` has cardinality `2 ^ (2 * B * (T - 1))`. -/
theorem ncard_grassLatticeCodebook {T B : ℕ} (hT : 2 ≤ T) (hB : 1 ≤ B) {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1 / 2) :
    (grassLatticeCodebook T B hT α).ncard = 2 ^ (2 * B * (T - 1)) := by
  have himg := grassLatticeCodebook_def T B hT α
  have hinj : Set.InjOn (vartheta T hT) (grassLatticeGrid T B α) :=
    (vartheta_injOn_hypercubeOpen hT).mono (grassLatticeGrid_subset_hypercubeOpen hB hα₀ hα₁)
  rw [himg, hinj.ncard_image, ncard_grassLatticeGrid hB hα₁]

/-- For `2 ≤ T`, `1 ≤ B`, and `0 < α < 1 / 2`, the Grass-Lattice codeword vector set
`grassLatticeCodebookVecs T B hT α` has cardinality `2 ^ (2 * B * (T - 1))`. -/
theorem ncard_grassLatticeCodebookVecs {T B : ℕ} (hT : 2 ≤ T) (hB : 1 ≤ B) {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1 / 2) :
    (grassLatticeCodebookVecs T B hT α).ncard = 2 ^ (2 * B * (T - 1)) := by
  have himg := grassLatticeCodebookVecs_def T B hT α
  have hinj : Set.InjOn (codewordVec T hT) (grassLatticeGrid T B α) :=
    (codewordVec_injOn_hypercubeOpen hT).mono (grassLatticeGrid_subset_hypercubeOpen hB hα₀ hα₁)
  rw [himg, hinj.ncard_image, ncard_grassLatticeGrid hB hα₁]

/-- In the noiseless SIMO channel, the transmitted Grass-Lattice codeword vector
`codewordVec T hT p` is a maximum-likelihood codeword in `grassLatticeCodebookVecs T B hT α`. -/
theorem isMLCodeword_grassLatticeCodebookVecs_noiseless {T N B : ℕ} (hT : 2 ≤ T)
    {α : ℝ} {p : HypercubePoint T} (hp : p ∈ grassLatticeGrid T B α)
    (h : Fin N → ℂ) (ρ : ℝ) :
    IsMLCodeword (grassLatticeCodebookVecs T B hT α)
      (simoReceivedSignal (codewordVec T hT p) h ρ 0) (codewordVec T hT p) := by
  refine (isMLCodeword_noiseless (grassLatticeCodebookVecs T B hT α) ?_
    (codewordVec T hT p) (codewordVec_mem_grassLatticeCodebookVecs hT hp) h ρ).2
  rw [grassLatticeCodebookVecs_def]
  rintro x ⟨q, _, rfl⟩
  exact norm_euclidVec_codewordVec hT q

/-- For `T ≠ 0`, the spectral efficiency equals $2B(1 - 1/T)$ b/s/Hz. -/
theorem spectralEfficiency_eq {T B : ℕ} (hT : T ≠ 0) :
    spectralEfficiency T B = 2 * (B : ℝ) * (1 - 1 / (T : ℝ)) := by
  rw [spectralEfficiency_def]
  have hTR : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
  field_simp

/-- The bit rate $\log_2(2^{2B(T-1)}) / T$ coincides with `spectralEfficiency T B`. -/
theorem logb_card_div_eq_spectralEfficiency (T B : ℕ) :
    Real.logb 2 ((2 ^ (2 * B * (T - 1)) : ℕ) : ℝ) / (T : ℝ) = spectralEfficiency T B := by
  rw [spectralEfficiency_def]
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  have hlog : Real.logb 2 ((2 ^ (2 * B * (T - 1)) : ℕ) : ℝ) =
      2 * (B : ℝ) * ((T : ℝ) - 1) := by
    have h1 : 1 ≤ T := Nat.pos_of_ne_zero hT
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    push_cast [Nat.cast_sub h1]
    ring
  rw [hlog]

/-- For `2 ≤ T`, `1 ≤ B`, and `0 < α < 1 / 2`, the normalized bit rate
$\log_2 |\mathcal{C}| / T$ of the Grass-Lattice constellation equals `spectralEfficiency T B`. -/
theorem logb_ncard_grassLatticeCodebook_div {T B : ℕ} (hT : 2 ≤ T) (hB : 1 ≤ B) {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1 / 2) :
    Real.logb 2 ((grassLatticeCodebook T B hT α).ncard : ℝ) / (T : ℝ) =
      spectralEfficiency T B := by
  rw [ncard_grassLatticeCodebook hT hB hα₀ hα₁, logb_card_div_eq_spectralEfficiency]

/-! ### 3. Section 4: Hopf Map $p : \mathbb{R} \times \mathbb{C} \to \mathbb{S}^2$ for $T = 2$ -/

/-- The Hopf map `hopfMap x₁ x₂` maps unit-norm pairs in $\mathbb{R} \times \mathbb{C}$ into the
unit sphere $\mathbb{S}^2 \subset \mathbb{C} \times \mathbb{R}$. -/
theorem norm_hopfMap {x₁ : ℝ} {x₂ : ℂ} (h : x₁ ^ 2 + ‖x₂‖ ^ 2 = 1) :
    ‖(hopfMap x₁ x₂).1‖ ^ 2 + (hopfMap x₁ x₂).2 ^ 2 = 1 := by
  rw [hopfMap_def]
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, norm_star]
  have hsq : (2 * |x₁| * ‖x₂‖) ^ 2 + (‖x₂‖ ^ 2 - x₁ ^ 2) ^ 2 = (x₁ ^ 2 + ‖x₂‖ ^ 2) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs]
    ring
  rw [hsq, h, one_pow]

/-- Fiber characterization of the Hopf map on unit pairs with nonnegative first coordinate:
two such pairs have the same image iff both lie on the north-pole circle $x_1 = y_1 = 0$ or
they are equal. -/
theorem hopfMap_eq_iff {x₁ y₁ : ℝ} {x₂ y₂ : ℂ}
    (hx : x₁ ^ 2 + ‖x₂‖ ^ 2 = 1) (hy : y₁ ^ 2 + ‖y₂‖ ^ 2 = 1)
    (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁) :
    hopfMap x₁ x₂ = hopfMap y₁ y₂ ↔ (x₁ = 0 ∧ y₁ = 0) ∨ (x₁ = y₁ ∧ x₂ = y₂) := by
  constructor
  · intro h
    rw [hopfMap_def, hopfMap_def, Prod.mk.injEq] at h
    rcases h with ⟨h1, h2⟩
    have hprod : (x₁ - y₁) * (x₁ + y₁) = 0 := by linarith
    have hxy : x₁ = y₁ := by
      rcases mul_eq_zero.mp hprod with hsub | hadd
      · exact sub_eq_zero.mp hsub
      · have hx0 : x₁ = 0 := by linarith
        have hy0 : y₁ = 0 := by linarith
        exact hx0.trans hy0.symm
    rcases eq_or_ne x₁ 0 with rfl | hx0
    · exact Or.inl ⟨rfl, hxy.symm⟩
    · refine Or.inr ⟨hxy, ?_⟩
      subst hxy
      have h2x : (2 : ℂ) * (x₁ : ℂ) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hx0)
      have hstar : star x₂ = star y₂ := by
        apply mul_left_cancel₀ h2x
        simpa [mul_assoc] using h1
      exact star_injective hstar
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have hx2 : ‖x₂‖ ^ 2 = 1 := by linarith
      have hy2 : ‖y₂‖ ^ 2 = 1 := by linarith
      simp [hopfMap_def, hx2, hy2]
    · rfl

/-- Surjectivity of `hopfMap` onto $\mathbb{S}^2$ with nonnegative first coordinate $x_1 \ge 0$. -/
theorem hopfMap_surjective {z : ℂ} {r : ℝ} (h : ‖z‖ ^ 2 + r ^ 2 = 1) :
    ∃ (x₁ : ℝ) (x₂ : ℂ), 0 ≤ x₁ ∧ x₁ ^ 2 + ‖x₂‖ ^ 2 = 1 ∧ hopfMap x₁ x₂ = (z, r) := by
  have hr_le : r ≤ 1 := by
    have : r ^ 2 ≤ 1 := by linarith [sq_nonneg ‖z‖]
    nlinarith
  set x₁ : ℝ := Real.sqrt ((1 - r) / 2)
  have hx₁_nn : 0 ≤ x₁ := Real.sqrt_nonneg _
  have hx₁_sq : x₁ ^ 2 = (1 - r) / 2 := Real.sq_sqrt (by linarith)
  rcases eq_or_ne x₁ 0 with hx0 | hx0
  · have hr1 : r = 1 := by
      rw [hx0, zero_pow two_ne_zero] at hx₁_sq
      linarith
    have hz0 : z = 0 := by
      have : ‖z‖ ^ 2 = 0 := by
        rw [hr1, one_pow] at h
        linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    refine ⟨0, 1, le_rfl, by norm_num, ?_⟩
    simp [hopfMap_def, hz0, hr1]
  · set x₂ : ℂ := star z / (2 * (x₁ : ℂ))
    have hx2_norm : ‖x₂‖ ^ 2 = (1 + r) / 2 := by
      have h1r : 1 - r = 2 * x₁ ^ 2 := by linarith
      rw [norm_div, norm_star, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hx₁_nn, div_pow, mul_pow]
      have hz_sq : ‖z‖ ^ 2 = 1 - r ^ 2 := by linarith
      have hden : (2 : ℝ) ^ 2 * x₁ ^ 2 ≠ 0 := by positivity
      rw [hz_sq, div_eq_iff hden]
      calc 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
        _ = (2 * x₁ ^ 2) * (1 + r) := by rw [h1r]
        _ = (1 + r) / 2 * (2 ^ 2 * x₁ ^ 2) := by ring
    refine ⟨x₁, x₂, hx₁_nn, by linarith, ?_⟩
    rw [hopfMap_def, Prod.mk.injEq]
    refine ⟨?_, by linarith⟩
    have hstar : star x₂ = z / (2 * (x₁ : ℂ)) := by
      simp [x₂, Complex.conj_ofReal]
    have h2x : (2 : ℂ) * (x₁ : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hx0)
    rw [hstar, mul_div_cancel₀ _ h2x]

/-- Explicit Hopf-sphere coordinates of `theta3Vec 2 (by omega) w` for $T = 2$ and
`w : Fin 1 → ℂ` with `‖w 0‖ < 1`. -/
theorem hopfMap_theta3Vec_two (w : Fin 1 → ℂ) (hw : ‖w 0‖ < 1) :
    hopfMap ((theta3Vec 2 (by omega) w 0).re) (theta3Vec 2 (by omega) w 1) =
      (2 * (Real.sqrt (1 - ‖w 0‖ ^ 2) : ℂ) * star (w 0), 2 * ‖w 0‖ ^ 2 - 1) := by
  let w' : Fin (2 - 1) → ℂ := w
  have hnorm : euclidNormSq (2 - 1) w' = ‖w 0‖ ^ 2 := by
    rw [euclidNormSq_def, Fin.sum_univ_one]
  have h0 : theta3Vec 2 (by omega) w 0 = (Real.sqrt (1 - ‖w 0‖ ^ 2) : ℂ) := by
    change theta3Vec 2 (by omega) w' ⟨0, by omega⟩ = _
    rw [theta3Vec_def, vecCons_zero, hnorm]
  have h1 : theta3Vec 2 (by omega) w 1 = w 0 := by
    simpa [theta3Vec_def] using
      vecCons_succ (by omega : 1 ≤ 2) (Real.sqrt (1 - euclidNormSq (2 - 1) w') : ℂ) w' 0
  rw [h0, h1, Complex.ofReal_re, hopfMap_def]
  have hle : ‖w 0‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (w 0)]
  rw [Real.sq_sqrt (sub_nonneg.mpr hle)]
  ring_nf

/-- For $T = 2$, the Hopf map composed with the full Grass-Lattice codeword vector
`codewordVec 2 (by omega) p` maps into the unit sphere $\mathbb{S}^2 \subset \mathbb{C} \times
\mathbb{R}$. -/
theorem hopfMap_codewordVec_two (p : HypercubePoint 2) :
    ‖(hopfMap ((codewordVec 2 (by omega) p 0).re) (codewordVec 2 (by omega) p 1)).1‖ ^ 2 +
      (hopfMap ((codewordVec 2 (by omega) p 0).re) (codewordVec 2 (by omega) p 1)).2 ^ 2 = 1 := by
  refine norm_hopfMap ?_
  have hnorm : ‖euclidVec 2 (codewordVec 2 (by omega) p)‖ ^ 2 = 1 := by
    rw [norm_euclidVec_codewordVec (by omega) p, one_pow]
  rw [norm_sq_euclidVec, euclidNormSq_def, Fin.sum_univ_two] at hnorm
  have h0 : codewordVec 2 (by omega) p 0 =
      (Real.sqrt (1 - euclidNormSq (2 - 1) (vartheta2 2 (vartheta1 2 p))) : ℂ) := by
    rw [codewordVec_def, theta3Vec_def]
    exact vecCons_zero (by omega) _ _
  have hre : ‖codewordVec 2 (by omega) p 0‖ ^ 2 = (codewordVec 2 (by omega) p 0).re ^ 2 := by
    rw [h0, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  linarith

/-- Explicit Hopf-sphere coordinates of the full $T = 2$ Grass-Lattice codeword vector
`codewordVec 2 (by omega) p` in terms of $w_0 = (\vartheta_2(\vartheta_1(p)))_0$. -/
theorem hopfMap_codewordVec_two_eq (p : HypercubePoint 2) :
    let w := vartheta2 2 (vartheta1 2 p)
    hopfMap ((codewordVec 2 (by omega) p 0).re) (codewordVec 2 (by omega) p 1) =
      (2 * (Real.sqrt (1 - ‖w 0‖ ^ 2) : ℂ) * star (w 0), 2 * ‖w 0‖ ^ 2 - 1) := by
  intro w
  have hw : w ∈ complexUnitBall (2 - 1) := vartheta2_mem_complexUnitBall (by omega) (vartheta1 2 p)
  have hsq : ‖w 0‖ ^ 2 < 1 := by
    simpa [euclidNormSq_def, Fin.sum_univ_one] using (mem_complexUnitBall_iff_normSq w).1 hw
  have hw0 : ‖w 0‖ < 1 := by nlinarith [norm_nonneg (w 0)]
  rw [codewordVec_def]
  exact hopfMap_theta3Vec_two w hw0

end Papers.arxiv_2209_04172
