module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyeong Min Kim, "Regions exhibiting
   stationary values of average cross section", arXiv:2211.09704 (v1),
   https://arxiv.org/abs/2211.09704. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2211_09704.CrossSection
public import Papers.arxiv_2211_09704.SphereCoordinates
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel.Transport

/-!
# Deformation Method and Universal Multiplier Theorem

Formalization of Section 5 (Eqs. 5.1--5.8, Fig. 4) of `arXiv:2211.09704v1` (*Regions exhibiting
stationary values of average cross section* by Kyeong Min Kim) on `EuclideanSpace ℝ (Fin n)`,
`Matrix`, `avgCrossSection`, `radialKernelThickness`, `regionMoment`, and
`IsStationaryBoundaryPoint` for arbitrary (possibly disconnected or non-star-shaped) bounded
measurable sets $\Omega \subseteq \mathbb{R}^n$.

## Source correspondence

* `Regionsexhibitingstationaryvaluesofaveragecrosssection.tex`, Section 5, Eqs. (5.1)--(5.8),
  Fig. 4 (`arXiv:2211.09704v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_09704

open MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace Matrix

local notation "EFin " n:arg => EuclideanSpace ℝ (Fin n)

/-! ### 1. Deformation row and matrix (Eqs. 5.1--5.7) -/

/-- Row vector $[\|x\|^{m-1}, \|x\|^{n-1}, \|x\|^{n-1} x_1, \dots, \|x\|^{n-1} x_n] \in
\mathbb{R}^{n+2}$ associated with $x \in \mathbb{R}^n$ (Eqs. 5.2--5.7). -/
@[expose] def deformRow (m n : ℕ) (x : EFin n) : Fin (n + 2) → ℝ := fun k ↦
  if h0 : k.1 = 0 then ‖x‖ ^ (m - 1)
  else if h1 : k.1 = 1 then ‖x‖ ^ (n - 1)
  else ‖x‖ ^ (n - 1) * x ⟨k.1 - 2, by omega⟩

theorem deformRow_def (m n : ℕ) (x : EFin n) :
    deformRow m n x = fun k ↦
      if h0 : k.1 = 0 then ‖x‖ ^ (m - 1)
      else if h1 : k.1 = 1 then ‖x‖ ^ (n - 1)
      else ‖x‖ ^ (n - 1) * x ⟨k.1 - 2, by omega⟩ := rfl

@[simp]
theorem deformRow_zero (m n : ℕ) (x : EFin n) : deformRow m n x 0 = ‖x‖ ^ (m - 1) := by
  simp [deformRow]

@[simp]
theorem deformRow_one (m n : ℕ) (x : EFin n) : deformRow m n x 1 = ‖x‖ ^ (n - 1) := by
  simp [deformRow]

@[simp]
theorem deformRow_addNat (m n : ℕ) (x : EFin n) (j : Fin n) :
    deformRow m n x (Fin.addNat j 2) = ‖x‖ ^ (n - 1) * x j := by
  simp [deformRow, Fin.addNat]

theorem deformRow_natAdd (m n : ℕ) (x : EFin n) (j : Fin n) :
    deformRow m n x ((Fin.natAdd 2 j).cast (Nat.add_comm 2 n)) = ‖x‖ ^ (n - 1) * x j := by
  rw [show (Fin.natAdd 2 j).cast (Nat.add_comm 2 n) = Fin.addNat j 2 from
    Fin.ext (Nat.add_comm 2 j.1), deformRow_addNat]

private lemma sum_fin_add_two {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin (n + 2) → M) :
    ∑ k : Fin (n + 2), f k = f 0 + f 1 + ∑ j : Fin n, f (Fin.addNat j 2) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]; rfl

/-- Spherical-coordinate evaluation of `deformRow` at
$x = r \cdot \mathrm{sphericalUnitVec}\;n\;\phi$ ($0 \le r$, $1 \le n$), matching Eq. (5.7). -/
theorem deformRow_smul_sphericalUnitVec {m n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r)
    (φ : Fin (n - 1) → ℝ) :
    deformRow m n (r • sphericalUnitVec n φ) 0 = r ^ (m - 1) ∧
      deformRow m n (r • sphericalUnitVec n φ) 1 = r ^ (n - 1) ∧
      ∀ j : Fin n, deformRow m n (r • sphericalUnitVec n φ) (Fin.addNat j 2) =
        r ^ n * ((∏ i : Fin (n - 1) with i.1 < j.1, Real.sin (φ i)) *
          if h : j.1 < n - 1 then Real.cos (φ ⟨j.1, h⟩) else 1) := by
  have : NeZero n := ⟨by omega⟩
  have hnorm : ‖r • sphericalUnitVec n φ‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr, norm_sphericalUnitVec, mul_one]
  refine ⟨by simp [hnorm], by simp [hnorm], fun j ↦ ?_⟩
  rw [deformRow_addNat, hnorm, PiLp.smul_apply, smul_eq_mul, ← mul_assoc,
    mul_comm (r ^ (n - 1)), ← pow_succ', Nat.sub_add_cancel hn, sphericalUnitVec_apply]

/-- $(n+2) \times (n+2)$ deformation matrix $R$ whose $i$-th row is `deformRow m n (x i)`
(Eq. 5.7). Note: Eq. (5.7) prints $r_n$ in the bottom row instead of $r_{n+2}$ and omits
point indices on $\phi_1, \dots, \phi_{n-1}$. -/
@[expose] def deformMatrix (m n : ℕ) (x : Fin (n + 2) → EFin n) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  fun i j ↦ deformRow m n (x i) j

theorem deformMatrix_def (m n : ℕ) (x : Fin (n + 2) → EFin n) :
    deformMatrix m n x = fun i j ↦ deformRow m n (x i) j := rfl

@[simp]
theorem deformMatrix_apply (m n : ℕ) (x : Fin (n + 2) → EFin n) (i j : Fin (n + 2)) :
    deformMatrix m n x i j = deformRow m n (x i) j := rfl

/-- Spherical-coordinate entries of `deformMatrix` at $x_i = r_i u(\phi_i)$ ($r_i \ge 0$, $n \ge 1$)
matching Eq. (5.7). -/
theorem deformMatrix_smul_sphericalUnitVec {m n : ℕ} (hn : 1 ≤ n) {r : Fin (n + 2) → ℝ}
    (hr : ∀ i, 0 ≤ r i) (φ : Fin (n + 2) → Fin (n - 1) → ℝ) (i : Fin (n + 2)) :
    deformMatrix m n (fun k ↦ r k • sphericalUnitVec n (φ k)) i 0 = r i ^ (m - 1) ∧
      deformMatrix m n (fun k ↦ r k • sphericalUnitVec n (φ k)) i 1 = r i ^ (n - 1) ∧
      ∀ j : Fin n,
        deformMatrix m n (fun k ↦ r k • sphericalUnitVec n (φ k)) i (Fin.addNat j 2) =
          r i ^ n * sphericalUnitVec n (φ i) j := by
  have h := deformRow_smul_sphericalUnitVec (m := m) hn (hr i) (φ i)
  exact ⟨h.1, h.2.1, fun j ↦ by simpa [deformMatrix_apply, sphericalUnitVec_apply] using h.2.2 j⟩

/-! ### 2. Discrete perturbation system and singularity (Eqs. 5.2--5.7) -/

/-- Equivalence between the $(n+2)$-point homogeneous deformation constraints (Eqs. 5.2--5.6) for
weights $w_i = \delta r_i \delta_{n-1}\Omega_i$ and `(deformMatrix m n x)ᵀ *ᵥ w = 0`. -/
theorem deformMatrix_transpose_mulVec_eq_zero_iff (m n : ℕ) (x : Fin (n + 2) → EFin n)
    (w : Fin (n + 2) → ℝ) :
    (deformMatrix m n x)ᵀ *ᵥ w = 0 ↔
      (∑ i, ‖x i‖ ^ (m - 1) * w i = 0) ∧
      (∑ i, ‖x i‖ ^ (n - 1) * w i = 0) ∧
      (∀ j : Fin n, ∑ i, (‖x i‖ ^ (n - 1) * x i j) * w i = 0) := by
  rw [funext_iff]
  simp only [Matrix.mulVec, Matrix.transpose_apply, deformMatrix_apply, dotProduct, Pi.zero_apply]
  refine ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1,
    fun j ↦ by simpa using h (Fin.addNat j 2)⟩, fun ⟨h0, h1, hj⟩ k ↦ ?_⟩
  by_cases hk0 : k.1 = 0
  · obtain rfl : k = 0 := Fin.ext hk0; simpa using h0
  · by_cases hk1 : k.1 = 1
    · obtain rfl : k = 1 := Fin.ext hk1; simpa using h1
    · obtain ⟨j, rfl⟩ : ∃ j : Fin n, k = Fin.addNat j 2 :=
        ⟨⟨k.1 - 2, by omega⟩, Fin.ext (by simp [Fin.addNat]; omega)⟩
      simpa using hj j

/-- Spherical-coordinate form of `deformMatrix_transpose_mulVec_eq_zero_iff` (Eqs. 5.2--5.6). -/
theorem deformMatrix_transpose_mulVec_spherical_eq_zero_iff {m n : ℕ} (hn : 1 ≤ n)
    {r : Fin (n + 2) → ℝ} (hr : ∀ i, 0 ≤ r i) (φ : Fin (n + 2) → Fin (n - 1) → ℝ)
    (w : Fin (n + 2) → ℝ) :
    (deformMatrix m n (fun i ↦ r i • sphericalUnitVec n (φ i)))ᵀ *ᵥ w = 0 ↔
      (∑ i, r i ^ (m - 1) * w i = 0) ∧
      (∑ i, r i ^ (n - 1) * w i = 0) ∧
      (∀ j : Fin n, ∑ i, (r i ^ n * sphericalUnitVec n (φ i) j) * w i = 0) := by
  rw [deformMatrix_transpose_mulVec_eq_zero_iff]
  have : NeZero n := ⟨by omega⟩
  have hnorm (i : Fin (n + 2)) : ‖r i • sphericalUnitVec n (φ i)‖ = r i := by
    rw [norm_smul, Real.norm_of_nonneg (hr i), norm_sphericalUnitVec, mul_one]
  have hpow (i : Fin (n + 2)) (j : Fin n) :
      r i ^ (n - 1) * (r i • sphericalUnitVec n (φ i)) j =
        r i ^ n * sphericalUnitVec n (φ i) j := by
    rw [PiLp.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm (r i ^ (n - 1)), ← pow_succ',
      Nat.sub_add_cancel hn]
  simp_rw [hnorm, hpow]

/-- A nontrivial solution $w \neq 0$ to `(deformMatrix m n x)ᵀ *ᵥ w = 0` forces
`det (deformMatrix m n x) = 0` (Eq. 5.7). -/
theorem deformMatrix_det_eq_zero_of_transpose_mulVec {m n : ℕ} {x : Fin (n + 2) → EFin n}
    {w : Fin (n + 2) → ℝ} (hw : w ≠ 0) (hsys : (deformMatrix m n x)ᵀ *ᵥ w = 0) :
    Matrix.det (deformMatrix m n x) = 0 := by
  rw [← Matrix.det_transpose]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw, hsys⟩

/-- A nontrivial solution $w \neq 0$ to `(deformMatrix m n x)ᵀ *ᵥ w = 0` forces
`rank (deformMatrix m n x) < n + 2`. -/
theorem deformMatrix_rank_lt_of_transpose_mulVec {m n : ℕ} {x : Fin (n + 2) → EFin n}
    {w : Fin (n + 2) → ℝ} (hw : w ≠ 0) (hsys : (deformMatrix m n x)ᵀ *ᵥ w = 0) :
    Matrix.rank (deformMatrix m n x) < n + 2 := by
  refine lt_of_le_of_ne (Matrix.rank_le_width (deformMatrix m n x)) fun hfull ↦ ?_
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    (deformMatrix_det_eq_zero_of_transpose_mulVec hw hsys)
  have hsurj : Function.Surjective (deformMatrix m n x).mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hfull)
  have hinj : Function.Injective (deformMatrix m n x).mulVecLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj
  exact hv_ne (hinj (by simpa [Matrix.mulVecLin_apply] using hv_ker))

/-- Existence of a nontrivial right-kernel vector $v \neq 0$ for `deformMatrix m n x`. -/
theorem exists_mulVec_eq_zero_of_transpose_mulVec {m n : ℕ} {x : Fin (n + 2) → EFin n}
    {w : Fin (n + 2) → ℝ} (hw : w ≠ 0) (hsys : (deformMatrix m n x)ᵀ *ᵥ w = 0) :
    ∃ v ≠ 0, deformMatrix m n x *ᵥ v = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.mpr (deformMatrix_det_eq_zero_of_transpose_mulVec hw hsys)

/-- Explicit multiplier tuple `(c₀, c₁, mu') ≠ (0, 0, 0)` annihilating every row of
`deformMatrix m n x`. -/
theorem exists_multiplier_tuple_of_transpose_mulVec {m n : ℕ} {x : Fin (n + 2) → EFin n}
    {w : Fin (n + 2) → ℝ} (hw : w ≠ 0) (hsys : (deformMatrix m n x)ᵀ *ᵥ w = 0) :
    ∃ (c₀ c₁ : ℝ) (mu' : EFin n), (c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ mu' ≠ 0) ∧
      ∀ i, c₀ * ‖x i‖ ^ (m - 1) + c₁ * ‖x i‖ ^ (n - 1) +
        ‖x i‖ ^ (n - 1) * ⟪mu', x i⟫ = 0 := by
  obtain ⟨v, hv_ne, hv_ker⟩ := exists_mulVec_eq_zero_of_transpose_mulVec hw hsys
  refine ⟨v 0, v 1, WithLp.toLp 2 (fun j ↦ v (Fin.addNat j 2)), ?_, fun i ↦ ?_⟩
  · by_contra hz; push Not at hz; apply hv_ne; ext k
    by_cases hk0 : k.1 = 0
    · obtain rfl : k = 0 := Fin.ext hk0; exact hz.1
    · by_cases hk1 : k.1 = 1
      · obtain rfl : k = 1 := Fin.ext hk1; exact hz.2.1
      · obtain ⟨j, rfl⟩ : ∃ j : Fin n, k = Fin.addNat j 2 :=
          ⟨⟨k.1 - 2, by omega⟩, Fin.ext (by simp [Fin.addNat]; omega)⟩
        exact congrArg (fun u : EFin n ↦ u j) hz.2.2
  · have hi := congrFun hv_ker i
    simp only [Matrix.mulVec, deformMatrix_apply, dotProduct, Pi.zero_apply, sum_fin_add_two,
      deformRow_zero, deformRow_one, deformRow_addNat] at hi
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Finset.mul_sum]
    have hsum : (∑ j : Fin n, ‖x i‖ ^ (n - 1) * (x i j * v (Fin.addNat j 2))) =
        ∑ j : Fin n, ‖x i‖ ^ (n - 1) * x i j * v (Fin.addNat j 2) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, ← hi]; ring

/-- Normalization to `IsStationaryBoundaryPoint` when the first multiplier coordinate `v 0` is
nonzero. -/
theorem isStationaryBoundaryPoint_of_mulVec_eq_zero {m n : ℕ} {x : Fin (n + 2) → EFin n}
    {v : Fin (n + 2) → ℝ} (hv0 : v 0 ≠ 0) (hv : deformMatrix m n x *ᵥ v = 0) (i : Fin (n + 2)) :
    IsStationaryBoundaryPoint m n (-v 1 / v 0)
      (-(v 0)⁻¹ • WithLp.toLp 2 fun j ↦ v (Fin.addNat j 2)) (x i) := by
  have hi := congrFun hv i
  simp only [Matrix.mulVec, deformMatrix_apply, dotProduct, Pi.zero_apply, sum_fin_add_two,
    deformRow_zero, deformRow_one, deformRow_addNat] at hi
  rw [isStationaryBoundaryPoint_iff, inner_smul_left, RCLike.conj_to_real,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  have hcomb : ‖x i‖ ^ (m - 1) * v 0 + ‖x i‖ ^ (n - 1) * v 1 +
      ‖x i‖ ^ (n - 1) * ∑ j : Fin n, x i j * v (Fin.addNat j 2) = 0 := by
    simpa [Finset.mul_sum, mul_assoc] using hi
  calc ‖x i‖ ^ (m - 1) - -v 1 / v 0 * ‖x i‖ ^ (n - 1) -
        ‖x i‖ ^ (n - 1) * (-(v 0)⁻¹ * ∑ j : Fin n, x i j * v (Fin.addNat j 2))
      = (‖x i‖ ^ (m - 1) * v 0 + ‖x i‖ ^ (n - 1) * v 1 +
          ‖x i‖ ^ (n - 1) * ∑ j : Fin n, x i j * v (Fin.addNat j 2)) / v 0 := by
          field_simp [hv0]; ring
    _ = 0 := by rw [hcomb, zero_div]

/-! ### 3. Universal multiplier theorem for arbitrary boundary sets (Eq. 5.8) -/

/-- A boundary set $B \subseteq \mathbb{R}^n$ is deformation-stationary for $(m, n)$ if every
$(n+2)$-tuple in $B$ and weights $w$ satisfying the $(n+1)$ volume and moment constraints have
vanishing thickness variation. -/
def IsDeformationStationaryOn (m n : ℕ) (B : Set (EFin n)) : Prop :=
  ∀ (x : Fin (n + 2) → EFin n), (∀ i, x i ∈ B) →
    ∀ (w : Fin (n + 2) → ℝ),
      (∑ i, ‖x i‖ ^ (n - 1) * w i = 0) →
      (∀ j : Fin n, ∑ i, (‖x i‖ ^ (n - 1) * x i j) * w i = 0) →
      ∑ i, ‖x i‖ ^ (m - 1) * w i = 0

@[simp]
theorem isDeformationStationaryOn_iff (m n : ℕ) (B : Set (EFin n)) :
    IsDeformationStationaryOn m n B ↔
      ∀ (x : Fin (n + 2) → EFin n), (∀ i, x i ∈ B) →
        ∀ (w : Fin (n + 2) → ℝ),
          (∑ i, ‖x i‖ ^ (n - 1) * w i = 0) →
          (∀ j : Fin n, ∑ i, (‖x i‖ ^ (n - 1) * x i j) * w i = 0) →
          ∑ i, ‖x i‖ ^ (m - 1) * w i = 0 := Iff.rfl

private lemma exists_nonzero_constraint_kernel (n : ℕ) (x : Fin (n + 2) → EFin n) :
    ∃ w : Fin (n + 2) → ℝ, w ≠ 0 ∧
      (∑ i, ‖x i‖ ^ (n - 1) * w i = 0) ∧
      (∀ j : Fin n, ∑ i, (‖x i‖ ^ (n - 1) * x i j) * w i = 0) := by
  let L : (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := fun w k ↦ Fin.cases (∑ i, ‖x i‖ ^ (n - 1) * w i)
        (fun j ↦ ∑ i, (‖x i‖ ^ (n - 1) * x i j) * w i) k
      map_add' := fun w₁ w₂ ↦ by
        ext k; refine Fin.cases ?_ (fun j ↦ ?_) k <;> simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by
        ext k; refine Fin.cases ?_ (fun j ↦ ?_) k <;> simp [Finset.mul_sum, mul_left_comm] }
  have hker : LinearMap.ker L ≠ ⊥ := fun hbot ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    simp only [Module.finrank_fin_fun] at hle; omega
  obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker] at hw_ker
  exact ⟨w, hw_ne, by simpa [L] using congrFun hw_ker 0,
    fun j ↦ by simpa [L] using congrFun hw_ker j.succ⟩

/-- Every $(n+2)$-tuple in a deformation-stationary set $B$ yields a singular deformation matrix
(Eq. 5.7). -/
theorem deformMatrix_det_eq_zero_of_isDeformationStationaryOn {m n : ℕ} {B : Set (EFin n)}
    (hB : IsDeformationStationaryOn m n B) (x : Fin (n + 2) → B) :
    Matrix.det (deformMatrix m n fun i ↦ (x i).1) = 0 := by
  obtain ⟨w, hw_ne, hw_vol, hw_mom⟩ := exists_nonzero_constraint_kernel n (fun i ↦ (x i).1)
  exact deformMatrix_det_eq_zero_of_transpose_mulVec hw_ne
    ((deformMatrix_transpose_mulVec_eq_zero_iff m n _ w).mpr
      ⟨hB _ (fun i ↦ (x i).2) w hw_vol hw_mom, hw_vol, hw_mom⟩)

/-- Every $(n+2)$-tuple in a deformation-stationary set $B$ has deformation matrix rank
$< n + 2$. -/
theorem deformMatrix_rank_lt_of_isDeformationStationaryOn {m n : ℕ} {B : Set (EFin n)}
    (hB : IsDeformationStationaryOn m n B) (x : Fin (n + 2) → B) :
    Matrix.rank (deformMatrix m n fun i ↦ (x i).1) < n + 2 := by
  obtain ⟨w, hw_ne, hw_vol, hw_mom⟩ := exists_nonzero_constraint_kernel n (fun i ↦ (x i).1)
  exact deformMatrix_rank_lt_of_transpose_mulVec hw_ne
    ((deformMatrix_transpose_mulVec_eq_zero_iff m n _ w).mpr
      ⟨hB _ (fun i ↦ (x i).2) w hw_vol hw_mom, hw_vol, hw_mom⟩)

private lemma exists_finset_separating_of_finiteDimensional {α : Type*}
    (W : Submodule ℝ (α → ℝ)) [FiniteDimensional ℝ W] :
    ∃ S : Finset α, S.card ≤ Module.finrank ℝ W ∧
      ∀ h ∈ W, (∀ a ∈ S, h a = 0) → h = 0 := by
  classical
  suffices key : ∀ d : ℕ, ∀ W : Submodule ℝ (α → ℝ), [FiniteDimensional ℝ W] →
      Module.finrank ℝ W ≤ d →
      ∃ S : Finset α, S.card ≤ Module.finrank ℝ W ∧ ∀ h ∈ W, (∀ a ∈ S, h a = 0) → h = 0 from
    key (Module.finrank ℝ W) W le_rfl
  intro d; induction d with
  | zero =>
    intro W _ hd
    refine ⟨∅, Nat.zero_le _, fun h hh _ ↦ ?_⟩
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hd)] at hh; exact hh
  | succ d ih =>
    intro W _ hd
    by_cases htriv : ∀ h ∈ W, h = 0
    · exact ⟨∅, Nat.zero_le _, fun h hh _ ↦ htriv h hh⟩
    · push Not at htriv; obtain ⟨h₀, hh₀W, hh₀_ne⟩ := htriv
      obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hh₀_ne
      let W' : Submodule ℝ (α → ℝ) := W ⊓ LinearMap.ker (LinearMap.proj a₀)
      have hfin_lt : Module.finrank ℝ W' < Module.finrank ℝ W :=
        Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun heq ↦
          ha₀ (LinearMap.mem_ker.mp (heq ▸ hh₀W).2))
      have : FiniteDimensional ℝ W' := Submodule.finiteDimensional_of_le inf_le_left
      obtain ⟨S', hS'_card, hS'_sep⟩ := ih W' (by omega)
      exact ⟨insert a₀ S', (Finset.card_insert_le _ _).trans (by omega), fun h hhW hvan ↦
        hS'_sep h ⟨hhW, hvan a₀ (Finset.mem_insert_self _ _)⟩ fun a ha ↦
          hvan a (Finset.mem_insert_of_mem ha)⟩

/-- Universal multiplier theorem for arbitrary (possibly disconnected or non-star-shaped) sets
(Eq. 5.8): `IsDeformationStationaryOn m n B` yields universal `(lam, mu)` such that
`IsStationaryBoundaryPoint m n lam mu x` holds for every $x \in B$. -/
theorem exists_multipliers_of_isDeformationStationaryOn {m n : ℕ} {B : Set (EFin n)}
    (hB : IsDeformationStationaryOn m n B) :
    ∃ (lam : ℝ) (mu : EFin n), ∀ x ∈ B, IsStationaryBoundaryPoint m n lam mu x := by
  classical
  by_cases hne : B.Nonempty
  · obtain ⟨b₀, hb₀⟩ := hne
    let g : Fin (n + 1) → (↥B → ℝ) := fun k y ↦
      Fin.cases (‖y.1‖ ^ (n - 1)) (fun j ↦ ‖y.1‖ ^ (n - 1) * y.1 j) k
    let f : ↥B → ℝ := fun y ↦ ‖y.1‖ ^ (m - 1)
    suffices hf : f ∈ Submodule.span ℝ (Set.range g) by
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
      refine ⟨c 0, WithLp.toLp 2 (fun j ↦ c j.succ), fun x hx ↦ ?_⟩
      have hev := congrFun hc ⟨x, hx⟩
      simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hev
      have hsum_full : (∑ k ∈ c.support, c k * g k ⟨x, hx⟩) =
          ∑ k : Fin (n + 1), c k * g k ⟨x, hx⟩ :=
        Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
          rw [Finsupp.notMem_support_iff.mp hk, zero_mul]
      rw [hsum_full, Fin.sum_univ_succ] at hev
      simp only [g, f, Fin.cases_zero, Fin.cases_succ] at hev
      rw [isStationaryBoundaryPoint_iff, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Finset.mul_sum]
      have hsum : (∑ j : Fin n, ‖x‖ ^ (n - 1) * (x j * c j.succ)) =
          ∑ j : Fin n, c j.succ * (‖x‖ ^ (n - 1) * x j) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum]; linarith
    by_contra hf_not
    let gens : Option (Fin (n + 1)) → (↥B → ℝ) := Option.elim' f g
    let G : Finset (↥B → ℝ) := Finset.univ.image gens
    have hG_range : (G : Set (↥B → ℝ)) = Set.range gens := by ext z; simp [G]
    let W : Submodule ℝ (↥B → ℝ) := Submodule.span ℝ (Set.range gens)
    have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range gens)
    have hW_dim : Module.finrank ℝ W ≤ n + 2 := by
      have h1 : (G : Set (↥B → ℝ)).finrank ℝ ≤ G.card := finrank_span_finset_le_card (R := ℝ) G
      rw [hG_range] at h1
      exact h1.trans (Finset.card_image_le.trans (by simp))
    obtain ⟨S, hS_card, hS_sep⟩ := exists_finset_separating_of_finiteDimensional W
    let Ψ : (↥S → ℝ) →ₗ[ℝ] (ℝ × (Fin (n + 1) → ℝ)) :=
      { toFun := fun w ↦ (∑ y : ↥S, f y.1 * w y, fun k ↦ ∑ y : ↥S, g k y.1 * w y)
        map_add' := fun w₁ w₂ ↦ by ext <;> simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r w ↦ by ext <;> simp [Finset.mul_sum, mul_left_comm] }
    have h10 : ((1 : ℝ), (0 : Fin (n + 1) → ℝ)) ∈ LinearMap.range Ψ := by
      by_contra h10_not
      obtain ⟨α, hα_ne, hα_ker⟩ := Submodule.exists_le_ker_of_notMem h10_not
      let a : ℝ := α (1, 0); let c : Fin (n + 1) → ℝ := fun k ↦ α (0, Pi.single k 1)
      have ha_ne : a ≠ 0 := hα_ne
      have hα_form (t : ℝ) (u : Fin (n + 1) → ℝ) :
          α (t, u) = t * a + ∑ k : Fin (n + 1), u k * c k := by
        have hd : (t, u) = t • (1, (0 : Fin (n + 1) → ℝ)) +
            ∑ k : Fin (n + 1), u k • ((0 : ℝ), Pi.single k 1) := by
          refine Prod.ext (by simp [Prod.fst_sum]) (funext fun k₀ ↦ ?_)
          simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, Pi.add_apply, Pi.smul_apply,
            Pi.zero_apply, smul_eq_mul, mul_zero, zero_add, Finset.sum_apply]
          rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk.symm])
            (fun hk ↦ absurd (Finset.mem_univ _) hk)]
          simp
        conv_lhs => rw [hd]; simp only [map_add, map_sum, map_smul, smul_eq_mul, a, c]
      let h : ↥B → ℝ := a • f + ∑ k : Fin (n + 1), c k • g k
      have hhW : h ∈ W := Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨none, rfl⟩)) (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨some k, rfl⟩))
      have hhS : ∀ y ∈ S, h y = 0 := fun y hy ↦ by
        let e : ↥S → ℝ := fun z ↦ if z = ⟨y, hy⟩ then 1 else 0
        have hker : α (Ψ e) = 0 := LinearMap.mem_ker.mp (hα_ker (LinearMap.mem_range_self Ψ e))
        rw [hα_form, show (Ψ e).1 = f y by simp [Ψ, e]] at hker
        simp_rw [show ∀ k, (Ψ e).2 k = g k y from fun k ↦ by simp [Ψ, e]] at hker
        simpa [h, Finset.sum_apply, mul_comm] using hker
      have hh0 : h = 0 := hS_sep h hhW hhS
      apply hf_not
      have hf_eq : f = ∑ k : Fin (n + 1), (-a⁻¹ * c k) • g k := by
        ext y; have hy := congrFun hh0 y
        simp only [h, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
          Pi.zero_apply] at hy ⊢
        have hsum_eq : a * f y = -(∑ k : Fin (n + 1), c k * g k y) := eq_neg_of_add_eq_zero_left hy
        rw [show f y = a⁻¹ * (a * f y) by field_simp [ha_ne], hsum_eq, mul_neg, Finset.mul_sum,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hf_eq]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    obtain ⟨w₀, hw₀⟩ := h10
    obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card ↥S ≤ Fintype.card (Fin (n + 2)) by simpa using hS_card.trans hW_dim)
    let x : Fin (n + 2) → EFin n := fun i ↦
      if hi : i ∈ Set.range ι then (Classical.choose hi).1.1 else b₀
    let w : Fin (n + 2) → ℝ := Function.extend ι w₀ 0
    have hsum_eq (φ : EFin n → ℝ) :
        ∑ i : Fin (n + 2), φ (x i) * w i = ∑ y : ↥S, φ y.1.1 * w₀ y := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι))]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ ι.injective h)]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hmem : ι y ∈ Set.range ι := ⟨y, rfl⟩
        have hx_eq : x (ι y) = y.1.1 := by
          have hch : Classical.choose hmem = y := ι.injective (Classical.choose_spec hmem)
          simp only [x, dite_eq_left_of_eq_true (eq_true hmem), hch]
        have hw_eq : w (ι y) = w₀ y := ι.injective.extend_apply w₀ 0 y
        rw [hx_eq, hw_eq]
      · intro i _ hi
        have hw0 : w i = 0 := Function.extend_apply' _ _ _
          (fun ⟨y, hy⟩ ↦ hi (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, hy⟩))
        rw [hw0, mul_zero]
    have hzero := hB x (fun i ↦ by
        dsimp [x]
        split_ifs with hi
        · exact (Classical.choose hi).1.2
        · exact hb₀) w
      (by rw [hsum_eq (fun y ↦ ‖y‖ ^ (n - 1))]; exact congrFun (congrArg Prod.snd hw₀) 0)
      (fun j ↦ by
        rw [hsum_eq (fun y ↦ ‖y‖ ^ (n - 1) * y j)]; exact congrFun (congrArg Prod.snd hw₀) j.succ)
    have hth : ∑ i, ‖x i‖ ^ (m - 1) * w i = 1 := by
      rw [hsum_eq (fun y ↦ ‖y‖ ^ (m - 1))]; exact congrArg Prod.fst hw₀
    linarith
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨0, 0, fun x hx ↦ False.elim (by rw [hne] at hx; exact hx)⟩

/-- If $B$ has at least $n + 2$ points, vanishing of the thickness variation on injective
$(n+2)$-tuples in $B$ implies `IsDeformationStationaryOn m n B`. -/
theorem isDeformationStationaryOn_of_injective {m n : ℕ} {B : Set (EFin n)}
    (hcard : Nonempty (Fin (n + 2) ↪ ↥B))
    (hinj : ∀ (x : Fin (n + 2) → EFin n), Function.Injective x → (∀ i, x i ∈ B) →
      ∀ (w : Fin (n + 2) → ℝ),
        (∑ i, ‖x i‖ ^ (n - 1) * w i = 0) →
        (∀ j : Fin n, ∑ i, (‖x i‖ ^ (n - 1) * x i j) * w i = 0) →
        ∑ i, ‖x i‖ ^ (m - 1) * w i = 0) :
    IsDeformationStationaryOn m n B := by
  classical
  intro x hxB w hw_vol hw_mom
  obtain ⟨e⟩ := hcard
  let U : Finset ↥B := Finset.univ.image fun i ↦ (⟨x i, hxB i⟩ : ↥B)
  let pool : Finset ↥B := (Finset.univ.image e) \ U
  have hpool_card : n + 2 - U.card ≤ pool.card := by
    have hsub : Finset.univ.image e ⊆ U ∪ pool := fun y hy ↦ by
      by_cases hyU : y ∈ U
      · exact Finset.mem_union_left _ hyU
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hy, hyU⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le U pool)
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin] at h1; omega
  obtain ⟨extra, hextra_sub, hextra_card⟩ := Finset.exists_subset_card_eq hpool_card
  let U' : Finset ↥B := U ∪ extra
  have hU'_card : U'.card = n + 2 := by
    rw [Finset.card_union_of_disjoint (disjoint_sdiff_self_right.mono_right hextra_sub),
      hextra_card]
    have hU_le : U.card ≤ n + 2 := (Finset.card_image_le).trans (by simp)
    omega
  let eqv : ↥U' ≃ Fin (n + 2) := Fintype.equivFinOfCardEq (by simp [hU'_card])
  let x' : Fin (n + 2) → EFin n := fun k ↦ (eqv.symm k).1.1
  let w' : Fin (n + 2) → ℝ := fun k ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ x i = x' k), w i
  have hx'_inj : Function.Injective x' :=
    fun _ _ h ↦ eqv.symm.injective (Subtype.ext (Subtype.ext h))
  have hsum_eq (φ : EFin n → ℝ) :
      ∑ k : Fin (n + 2), φ (x' k) * w' k = ∑ i : Fin (n + 2), φ (x i) * w i := by
    simp only [w', Finset.mul_sum]; rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ p.2) (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun i _ ↦ ?_) (fun p hp ↦ ?_)
    · have hk : p₁.1 = p₂.1 :=
        hx'_inj ((Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2.symm.trans
          (h ▸ (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2))
      cases p₁; cases p₂; cases hk; cases h; rfl
    · have hmemU : (⟨x i, hxB i⟩ : ↥B) ∈ U' :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      refine ⟨⟨eqv ⟨⟨x i, hxB i⟩, hmemU⟩, i⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, rfl⟩
      simp [x']
    · rw [(Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2]
  rw [← hsum_eq (fun y ↦ ‖y‖ ^ (m - 1))]
  exact hinj x' hx'_inj (fun k ↦ (eqv.symm k).1.2) w'
    (by rw [hsum_eq (fun y ↦ ‖y‖ ^ (n - 1))]; exact hw_vol)
    (fun j ↦ by rw [hsum_eq (fun y ↦ ‖y‖ ^ (n - 1) * y j)]; exact hw_mom j)

/-- Infinite-set specialization of `isDeformationStationaryOn_of_injective`. -/
theorem isDeformationStationaryOn_of_infinite_injective {m n : ℕ} {B : Set (EFin n)}
    (hinf : B.Infinite)
    (hinj : ∀ (x : Fin (n + 2) → EFin n), Function.Injective x → (∀ i, x i ∈ B) →
      ∀ (w : Fin (n + 2) → ℝ),
        (∑ i, ‖x i‖ ^ (n - 1) * w i = 0) →
        (∀ j : Fin n, ∑ i, (‖x i‖ ^ (n - 1) * x i j) * w i = 0) →
        ∑ i, ‖x i‖ ^ (m - 1) * w i = 0) :
    IsDeformationStationaryOn m n B :=
  have : Infinite ↥B := hinf.to_subtype
  isDeformationStationaryOn_of_injective ⟨(Fin.valEmbedding : Fin (n + 2) ↪ ℕ).trans
    (Infinite.natEmbedding ↥B)⟩ hinj

/-! ### 4. Analytic justification via localized perturbations on arbitrary measurable sets -/

private lemma indicator_localizedPerturb {α E : Type*} [AddCommGroup E] {n : ℕ}
    (Ω : Set α) (A R : Fin (n + 2) → Set α)
    (hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hR_disj : Pairwise fun i j ↦ Disjoint (R i) (R j))
    (hA_Ω : ∀ i, Disjoint (A i) Ω) (hR_Ω : ∀ i, R i ⊆ Ω) (f : α → E) (y : α) :
    ((Ω \ ⋃ i, R i) ∪ ⋃ i, A i).indicator f y =
      Ω.indicator f y + ∑ i, (A i).indicator f y - ∑ i, (R i).indicator f y := by
  classical
  have hsum : ∀ (S : Fin (n + 2) → Set α), (Pairwise fun i j ↦ Disjoint (S i) (S j)) →
      ∑ i, (S i).indicator f y = if y ∈ ⋃ i, S i then f y else 0 := by
    intro S hS; split_ifs with hy
    · obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp hy
      rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ indicator_of_notMem
        (fun h ↦ (hS hne).le_bot ⟨h, hi₀⟩) f) (fun h ↦ absurd (Finset.mem_univ _) h),
        indicator_of_mem hi₀]
    · exact Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (fun h ↦ hy (mem_iUnion.mpr ⟨i, h⟩)) f
  rw [hsum A hA_disj, hsum R hR_disj]
  by_cases hyA : y ∈ ⋃ i, A i
  · obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp hyA
    have hyΩ : y ∉ Ω := fun h ↦ (hA_Ω i₀).le_bot ⟨hi₀, h⟩
    have hyR : y ∉ ⋃ i, R i := fun h ↦ let ⟨j, hj⟩ := mem_iUnion.mp h; hyΩ (hR_Ω j hj)
    simp [hyA, hyΩ, hyR]
  · by_cases hyR : y ∈ ⋃ i, R i
    · obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp hyR
      simp [hyA, hyR, hR_Ω i₀ hi₀]
    · by_cases hyΩ : y ∈ Ω <;> simp [hyA, hyR, hyΩ]

private lemma integrable_and_integral_finset_sum {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset (Fin (n + 2))) (g : Fin (n + 2) → EFin n → E)
    (hg : ∀ i ∈ s, Integrable (g i) volume) :
    Integrable (fun y ↦ ∑ i ∈ s, g i y) volume ∧
      ∫ y, (∑ i ∈ s, g i y) = ∑ i ∈ s, ∫ y, g i y := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have ha' := hg a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]
    exact ⟨ha'.add h1, (integral_add ha' h1).trans (congrArg _ h2)⟩

private lemma setIntegral_localizedPerturb_of_ball {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set (EFin n)} (hΩ : MeasurableSet Ω) {x : Fin (n + 2) → EFin n}
    {δ : ℝ} (hdisj : Pairwise fun i j ↦ Disjoint (ball (x i) δ) (ball (x j) δ))
    {A R : Fin (n + 2) → Set (EFin n)}
    (hA_meas : ∀ i, MeasurableSet (A i)) (hR_meas : ∀ i, MeasurableSet (R i))
    (hA_sub : ∀ i, A i ⊆ ball (x i) δ \ Ω) (hR_sub : ∀ i, R i ⊆ ball (x i) δ ∩ Ω)
    {f : EFin n → E} (hfΩ : IntegrableOn f Ω volume)
    (hfA : ∀ i, IntegrableOn f (A i) volume) (hfR : ∀ i, IntegrableOn f (R i) volume) :
    (∫ y in (Ω \ ⋃ i, R i) ∪ ⋃ i, A i, f y) - ∫ y in Ω, f y =
      ∑ i, ((∫ y in A i, f y) - ∫ y in R i, f y) := by
  have hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j) :=
    fun i j hij ↦ (hdisj hij).mono ((hA_sub i).trans sdiff_subset) ((hA_sub j).trans sdiff_subset)
  have hR_disj : Pairwise fun i j ↦ Disjoint (R i) (R j) := fun i j hij ↦
    (hdisj hij).mono ((hR_sub i).trans inter_subset_left) ((hR_sub j).trans inter_subset_left)
  have hA_Ω : ∀ i, Disjoint (A i) Ω := fun i ↦ disjoint_sdiff_self_left.mono_left (hA_sub i)
  have hR_Ω : ∀ i, R i ⊆ Ω := fun i ↦ (hR_sub i).trans inter_subset_right
  let Ω' : Set (EFin n) := (Ω \ ⋃ i, R i) ∪ ⋃ i, A i
  have hΩ' : MeasurableSet Ω' :=
    (hΩ.diff (MeasurableSet.iUnion hR_meas)).union (MeasurableSet.iUnion hA_meas)
  have hIΩ := hfΩ.integrable_indicator hΩ
  obtain ⟨hsumA, hintA⟩ := integrable_and_integral_finset_sum Finset.univ
    (fun i y ↦ (A i).indicator f y) fun i _ ↦ (hfA i).integrable_indicator (hA_meas i)
  obtain ⟨hsumR, hintR⟩ := integrable_and_integral_finset_sum Finset.univ
    (fun i y ↦ (R i).indicator f y) fun i _ ↦ (hfR i).integrable_indicator (hR_meas i)
  have hint : ∫ y, Ω'.indicator f y =
      ((∫ y, Ω.indicator f y) + ∫ y, ∑ i, (A i).indicator f y) -
        ∫ y, ∑ i, (R i).indicator f y := by
    have h1 : (∫ y, Ω'.indicator f y) =
        ∫ y, (Ω.indicator f y + ∑ i, (A i).indicator f y) - ∑ i, (R i).indicator f y :=
      integral_congr_ae (Filter.Eventually.of_forall
        (indicator_localizedPerturb Ω A R hA_disj hR_disj hA_Ω hR_Ω f))
    have hadd : Integrable (fun y ↦ Ω.indicator f y + ∑ i, (A i).indicator f y) volume :=
      hIΩ.add hsumA
    rw [h1, integral_sub hadd hsumR, integral_add hIΩ hsumA]
  rw [← integral_indicator hΩ', ← integral_indicator hΩ]
  change (∫ y, Ω'.indicator f y) - ∫ y, Ω.indicator f y = _
  rw [hint, hintA, hintR]
  simp only [integral_indicator (hA_meas _), integral_indicator (hR_meas _), Finset.sum_sub_distrib]
  abel

private lemma inv_pow_abs_sub_le {k : ℕ} {r₀ u v : ℝ} (hr₀ : 0 < r₀) (hu : r₀ ≤ u) (hv : r₀ ≤ v) :
    |(u ^ k)⁻¹ - (v ^ k)⁻¹| ≤ ((k : ℝ) / r₀ ^ (k + 1)) * |u - v| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hu0 : 0 < u := hr₀.trans_le hu; have hv0 : 0 < v := hr₀.trans_le hv
    have hid : (u ^ (k + 1))⁻¹ - (v ^ (k + 1))⁻¹ =
        u⁻¹ * ((u ^ k)⁻¹ - (v ^ k)⁻¹) + (u⁻¹ - v⁻¹) * (v ^ k)⁻¹ := by
      field_simp [hu0.ne', hv0.ne']; ring
    have h1 : |u⁻¹| ≤ r₀⁻¹ := by
      rw [abs_of_pos (inv_pos.mpr hu0)]; exact inv_anti₀ hr₀ hu
    have h2 : |u⁻¹ - v⁻¹| ≤ (1 / r₀ ^ 2) * |u - v| := by
      have hprod : r₀ ^ 2 ≤ u * v := by
        calc r₀ ^ 2 = r₀ * r₀ := sq r₀
          _ ≤ u * v := mul_le_mul hu hv hr₀.le hu0.le
      rw [show u⁻¹ - v⁻¹ = (v - u) / (u * v) by field_simp [hu0.ne', hv0.ne'],
        abs_div, abs_sub_comm, abs_of_pos (mul_pos hu0 hv0), one_div, inv_eq_one_div,
          div_mul_eq_mul_div,
        one_mul]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hr₀ 2) hprod
    have h3 : |(v ^ k)⁻¹| ≤ (r₀ ^ k)⁻¹ := by
      rw [abs_of_pos (inv_pos.mpr (pow_pos hv0 k))]
      exact inv_anti₀ (pow_pos hr₀ k) (pow_le_pow_left₀ hr₀.le hv k)
    calc |(u ^ (k + 1))⁻¹ - (v ^ (k + 1))⁻¹|
        ≤ |u⁻¹| * |(u ^ k)⁻¹ - (v ^ k)⁻¹| + |u⁻¹ - v⁻¹| * |(v ^ k)⁻¹| := by
            rw [hid]; exact (abs_add_le _ _).trans (by simp only [abs_mul]; rfl)
      _ ≤ r₀⁻¹ * (((k : ℝ) / r₀ ^ (k + 1)) * |u - v|) +
            ((1 / r₀ ^ 2) * |u - v|) * (r₀ ^ k)⁻¹ := by gcongr
      _ = (((k + 1 : ℕ) : ℝ) / r₀ ^ (k + 1 + 1)) * |u - v| := by
            push_cast; field_simp [hr₀.ne']; ring

/-- Exact volume variation under disjoint localized measurable perturbations
`A i ⊆ ball (x i) δ \ Ω` and `R i ⊆ ball (x i) δ ∩ Ω`. -/
theorem volume_real_localizedPerturb {n : ℕ} {Ω : Set (EFin n)} (hΩ : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {x : Fin (n + 2) → EFin n} {δ : ℝ}
    (hdisj : Pairwise fun i j ↦ Disjoint (ball (x i) δ) (ball (x j) δ))
    {A R : Fin (n + 2) → Set (EFin n)} (hA_meas : ∀ i, MeasurableSet (A i))
    (hR_meas : ∀ i, MeasurableSet (R i)) (hA_sub : ∀ i, A i ⊆ ball (x i) δ \ Ω)
    (hR_sub : ∀ i, R i ⊆ ball (x i) δ ∩ Ω) :
    volume.real ((Ω \ ⋃ i, R i) ∪ ⋃ i, A i) - volume.real Ω =
      ∑ i, (volume.real (A i) - volume.real (R i)) := by
  have h1 : ∀ S : Set (EFin n), Bornology.IsBounded S → IntegrableOn (fun _ : EFin n ↦ (1 : ℝ)) S
      volume := fun S hS ↦ integrableOn_const (hs := hS.measure_lt_top.ne)
  simpa [measureReal_def] using setIntegral_localizedPerturb_of_ball hΩ hdisj hA_meas hR_meas
    hA_sub hR_sub (h1 Ω hΩ_bdd)
    (fun i ↦ h1 _ (isBounded_ball.subset ((hA_sub i).trans sdiff_subset)))
    (fun i ↦ h1 _ (isBounded_ball.subset ((hR_sub i).trans inter_subset_left)))

/-- First-order variation bound for `regionMoment` under disjoint localized perturbations around
`x : Fin (n + 2) → EFin n` (error $O(\delta \sum |\delta V_i|)$). -/
theorem regionMoment_localizedPerturb_norm_sub_le {n : ℕ} {Ω : Set (EFin n)} (hΩ : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {x : Fin (n + 2) → EFin n} {δ : ℝ} (_hδ : 0 < δ)
    (hdisj : Pairwise fun i j ↦ Disjoint (ball (x i) δ) (ball (x j) δ))
    {A R : Fin (n + 2) → Set (EFin n)} (hA_meas : ∀ i, MeasurableSet (A i))
    (hR_meas : ∀ i, MeasurableSet (R i)) (hA_sub : ∀ i, A i ⊆ ball (x i) δ \ Ω)
    (hR_sub : ∀ i, R i ⊆ ball (x i) δ ∩ Ω) :
    ‖regionMoment ((Ω \ ⋃ i, R i) ∪ ⋃ i, A i) - regionMoment Ω -
        ∑ i, (volume.real (A i) - volume.real (R i)) • x i‖ ≤
      δ * ∑ i, (volume.real (A i) + volume.real (R i)) := by
  have hInt : ∀ S : Set (EFin n), Bornology.IsBounded S →
      IntegrableOn (fun y : EFin n ↦ y) S volume := fun S hS ↦ by
    obtain ⟨M, hM⟩ := hS.subset_closedBall (0 : EFin n)
    exact (continuousOn_id.integrableOn_compact (isCompact_closedBall 0 M)).mono_set hM
  have hdiff := setIntegral_localizedPerturb_of_ball hΩ hdisj hA_meas hR_meas hA_sub hR_sub
    (hInt Ω hΩ_bdd) (fun i ↦ hInt _ (isBounded_ball.subset ((hA_sub i).trans sdiff_subset)))
    (fun i ↦ hInt _ (isBounded_ball.subset ((hR_sub i).trans inter_subset_left)))
  simp only [regionMoment_def] at hdiff ⊢
  rw [hdiff, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hbnd : ∀ {S : Set (EFin n)}, S ⊆ ball (x i) δ →
      IntegrableOn (fun y : EFin n ↦ y) S volume →
      ‖(∫ y in S, y) - volume.real S • x i‖ ≤ δ * volume.real S := fun {S} hS hS_int ↦ by
    have hc : IntegrableOn (fun _ : EFin n ↦ x i) S volume :=
      integrableOn_const (hs := (isBounded_ball.subset hS).measure_lt_top.ne)
    rw [← setIntegral_const, ← integral_sub hS_int hc]
    exact norm_setIntegral_le_of_norm_le_const (isBounded_ball.subset hS).measure_lt_top
      fun y hy ↦ (mem_ball_iff_norm.mp (hS hy)).le
  have hAi := hInt _ (isBounded_ball.subset ((hA_sub i).trans sdiff_subset))
  have hRi := hInt _ (isBounded_ball.subset ((hR_sub i).trans inter_subset_left))
  calc ‖(∫ y in A i, y) - (∫ y in R i, y) - (volume.real (A i) - volume.real (R i)) • x i‖
      = ‖((∫ y in A i, y) - volume.real (A i) • x i) -
          ((∫ y in R i, y) - volume.real (R i) • x i)‖ := by rw [sub_smul]; abel_nf
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (hbnd ((hA_sub i).trans sdiff_subset) hAi)
        (hbnd ((hR_sub i).trans inter_subset_left) hRi))
    _ = δ * (volume.real (A i) + volume.real (R i)) := by ring

private lemma localizedPerturb_kernel_term_le {m n : ℕ} (hmn : m ≤ n) {x : EFin n} {δ : ℝ}
    (hδ : 0 < δ) (hδ_half : δ ≤ ‖x‖ / 2) {S : Set (EFin n)} (hS : S ⊆ ball x δ)
    (hSi : IntegrableOn (fun y : EFin n ↦ ‖y‖ ^ (-((n : ℝ) - (m : ℝ)))) S volume) :
    |(∫ y in S, ‖y‖ ^ (-((n : ℝ) - (m : ℝ)))) -
        volume.real S * ‖x‖ ^ (-((n : ℝ) - (m : ℝ)))| ≤
      (((n - m : ℕ) : ℝ) / (‖x‖ / 2) ^ (n - m + 1)) * δ * volume.real S := by
  let g : EFin n → ℝ := fun y ↦ ‖y‖ ^ (-((n : ℝ) - (m : ℝ)))
  have hcS : IntegrableOn (fun _ : EFin n ↦ g x) S volume :=
    integrableOn_const (hs := (isBounded_ball.subset hS).measure_lt_top.ne)
  rw [← smul_eq_mul, ← setIntegral_const, ← integral_sub hSi hcS, ← Real.norm_eq_abs]
  have hbound : ‖∫ y in S, g y - g x‖ ≤
      (((n - m : ℕ) : ℝ) / (‖x‖ / 2) ^ (n - m + 1)) * δ * volume.real S := by
    refine norm_setIntegral_le_of_norm_le_const (isBounded_ball.subset hS).measure_lt_top
      fun y hy ↦ ?_
    have hyb : ‖y - x‖ < δ := mem_ball_iff_norm.mp (hS hy)
    have hy_ge : ‖x‖ / 2 ≤ ‖y‖ := by
      have htri : ‖x‖ - ‖y‖ ≤ ‖y - x‖ := by simpa [norm_sub_rev] using norm_sub_norm_le x y
      linarith
    have hg_eq (z : EFin n) : g z = (‖z‖ ^ (n - m))⁻¹ := by
      dsimp only [g]
      rw [show -((n : ℝ) - (m : ℝ)) = -((n - m : ℕ) : ℝ) by rw [Nat.cast_sub hmn],
        Real.rpow_neg (norm_nonneg z), Real.rpow_natCast]
    change ‖g y - g x‖ ≤ _
    rw [Real.norm_eq_abs, hg_eq y, hg_eq x]
    have hx_ge : ‖x‖ / 2 ≤ ‖x‖ := by have := hδ.trans_le hδ_half; linarith
    have hinv := inv_pow_abs_sub_le (k := n - m) (hδ.trans_le hδ_half) hy_ge hx_ge
    have hnorm_sub : |‖y‖ - ‖x‖| ≤ δ := (abs_norm_sub_norm_le y x).trans hyb.le
    exact hinv.trans (mul_le_mul_of_nonneg_left hnorm_sub (by positivity))
  exact hbound.trans_eq (by ring)

/-- First-order variation bound for `avgCrossSection` under disjoint localized perturbations
around nonzero points `x : Fin (n + 2) → EFin n` (error $O(\delta \sum |\delta V_i|)$). -/
theorem avgCrossSection_localizedPerturb_abs_sub_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {Ω : Set (EFin n)} (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {x : Fin (n + 2) → EFin n} {δ : ℝ} (hδ : 0 < δ) (hδ_half : ∀ i, δ ≤ ‖x i‖ / 2)
    (hdisj : Pairwise fun i j ↦ Disjoint (ball (x i) δ) (ball (x j) δ))
    {A R : Fin (n + 2) → Set (EFin n)} (hA_meas : ∀ i, MeasurableSet (A i))
    (hR_meas : ∀ i, MeasurableSet (R i)) (hA_sub : ∀ i, A i ⊆ ball (x i) δ \ Ω)
    (hR_sub : ∀ i, R i ⊆ ball (x i) δ ∩ Ω) :
    let c := (m : ℝ) * EuclideanSpace.unitBallVolume m / TauCeti.roundSphereVolume (n - 1)
    let C := ∑ i, ((n - m : ℕ) : ℝ) / (‖x i‖ / 2) ^ (n - m + 1)
    |avgCrossSection m n hmn ((Ω \ ⋃ i, R i) ∪ ⋃ i, A i) - avgCrossSection m n hmn Ω -
        c * ∑ i, (volume.real (A i) - volume.real (R i)) *
          ‖x i‖ ^ (-((n : ℝ) - (m : ℝ)))| ≤
      c * C * δ * ∑ i, (volume.real (A i) + volume.real (R i)) := by
  intro c C; let Ω' : Set (EFin n) := (Ω \ ⋃ i, R i) ∪ ⋃ i, A i
  have hΩ' : MeasurableSet Ω' :=
    (hΩ.diff (MeasurableSet.iUnion hR_meas)).union (MeasurableSet.iUnion hA_meas)
  have hΩ'_bdd : Bornology.IsBounded Ω' := (hΩ_bdd.subset sdiff_subset).union
    (Bornology.isBounded_iUnion.mpr fun i ↦ isBounded_ball.subset ((hA_sub i).trans sdiff_subset))
  rw [avgCrossSection_eq_radialKernelThickness_of_isBounded hm hmn hΩ' hΩ'_bdd,
    avgCrossSection_eq_radialKernelThickness_of_isBounded hm hmn hΩ hΩ_bdd,
    radialKernelThickness_def, radialKernelThickness_def]
  let g : EFin n → ℝ := fun y ↦ ‖y‖ ^ (-((n : ℝ) - (m : ℝ)))
  have hc_nonneg : 0 ≤ c := by
    have := TauCeti.roundSphereVolume_pos (n - 1); have := unitBallVolume_nonneg m; positivity
  have hInt : ∀ S : Set (EFin n), Bornology.IsBounded S → IntegrableOn g S volume :=
    fun _ hS ↦ integrableOn_norm_rpow_neg_codim_of_isBounded hm hmn hS
  have hdiff := setIntegral_localizedPerturb_of_ball hΩ hdisj hA_meas hR_meas hA_sub hR_sub
    (hInt Ω hΩ_bdd) (fun i ↦ hInt _ (isBounded_ball.subset ((hA_sub i).trans sdiff_subset)))
    (fun i ↦ hInt _ (isBounded_ball.subset ((hR_sub i).trans inter_subset_left)))
  have hfac : c * (∫ y in Ω', g y) - c * (∫ y in Ω, g y) -
      c * ∑ i, (volume.real (A i) - volume.real (R i)) * g (x i) =
      c * ∑ i, ((∫ y in A i, g y) - (∫ y in R i, g y) -
        (volume.real (A i) - volume.real (R i)) * g (x i)) := by
    rw [← mul_sub, hdiff, ← mul_sub, ← Finset.sum_sub_distrib]
  change |c * (∫ y in Ω', g y) - c * (∫ y in Ω, g y) -
      c * ∑ i, (volume.real (A i) - volume.real (R i)) * g (x i)| ≤ _
  rw [hfac, abs_mul, abs_of_nonneg hc_nonneg, mul_assoc c C, mul_assoc c]
  refine mul_le_mul_of_nonneg_left ?_ hc_nonneg
  have hterm : ∀ i : Fin (n + 2),
      |(∫ y in A i, g y) - (∫ y in R i, g y) - (volume.real (A i) - volume.real (R i)) * g (x i)| ≤
        (((n - m : ℕ) : ℝ) / (‖x i‖ / 2) ^ (n - m + 1)) * δ *
          (volume.real (A i) + volume.real (R i)) := fun i ↦ by
    have hbA := localizedPerturb_kernel_term_le hmn hδ (hδ_half i)
      ((hA_sub i).trans sdiff_subset)
        (hInt _ (isBounded_ball.subset ((hA_sub i).trans sdiff_subset)))
    have hbR := localizedPerturb_kernel_term_le hmn hδ (hδ_half i)
      ((hR_sub i).trans inter_subset_left)
      (hInt _ (isBounded_ball.subset ((hR_sub i).trans inter_subset_left)))
    calc |(∫ y in A i, g y) - (∫ y in R i, g y) - (volume.real (A i) - volume.real (R i)) * g (x i)|
        = |((∫ y in A i, g y) - volume.real (A i) * g (x i)) -
            ((∫ y in R i, g y) - volume.real (R i) * g (x i))| := by ring_nf
      _ ≤ _ := (abs_sub _ _).trans (add_le_add hbA hbR)
      _ = _ := by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_)
  calc ∑ i, (((n - m : ℕ) : ℝ) / (‖x i‖ / 2) ^ (n - m + 1)) * δ *
        (volume.real (A i) + volume.real (R i))
      ≤ ∑ i, C * δ * (volume.real (A i) + volume.real (R i)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hCi : ((n - m : ℕ) : ℝ) / (‖x i‖ / 2) ^ (n - m + 1) ≤ C :=
          Finset.single_le_sum (f := fun j ↦ ((n - m : ℕ) : ℝ) / (‖x j‖ / 2) ^ (n - m + 1))
            (fun j _ ↦ by positivity) (Finset.mem_univ i)
        gcongr
    _ = C * δ * ∑ i, (volume.real (A i) + volume.real (R i)) := (Finset.mul_sum _ _ _).symm

/-- Algebraic radial-kernel cancellation: $\|x\|^{n-1} \|x\|^{-(n-m)} = \|x\|^{m-1}$ for
$x \ne 0$, $1 \le m \le n$. -/
theorem rpow_nat_sub_one_mul_rpow_neg_codim {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {x : EFin n} (hx : x ≠ 0) :
    ‖x‖ ^ (n - 1) * ‖x‖ ^ (-((n : ℝ) - (m : ℝ))) = ‖x‖ ^ (m - 1) := by
  have hn : 1 ≤ n := hm.trans hmn
  rw [← Real.rpow_natCast ‖x‖ (n - 1), ← Real.rpow_natCast ‖x‖ (m - 1),
    ← Real.rpow_add (norm_pos_iff.mpr hx)]
  congr 1; rw [Nat.cast_sub hn, Nat.cast_sub hm, Nat.cast_one]; ring

/-- Any nonempty open set $U \subseteq \mathbb{R}^n$ ($n \ge 1$) contains open Euclidean balls
$\mathrm{ball}(y, \rho) \subseteq U$ realizing every prescribed volume $\alpha \in [0, v_0]$. -/
theorem exists_ball_subset_with_volume {n : ℕ} (hn : 1 ≤ n) {U : Set (EFin n)}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, ∃ r₀ > 0, ball y r₀ ⊆ U ∧
      ∀ α ∈ Icc (0 : ℝ) (volume.real (ball y r₀)),
        ∃ ρ ≥ 0, ball y ρ ⊆ U ∧ volume.real (ball y ρ) = α := by
  obtain ⟨y, hy⟩ := hne; obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hU y hy
  have htrans (s : ℝ) : volume.real (ball y s) = volume.real (ball (0 : EFin n) s) := by
    rw [measureReal_def, measureReal_def, Measure.addHaar_ball_center volume y s]
  have hvol_pos : 0 < volume.real (ball y r₀) := by
    rw [htrans r₀, volume_real_ball_eq_unitBallVolume_mul_pow n hr₀]
    exact mul_pos (EuclideanSpace.unitBallVolume_pos n) (pow_pos hr₀ n)
  refine ⟨y, hy, r₀, hr₀, hball, fun α hα ↦ ?_⟩
  rcases hα.1.eq_or_lt with rfl | hα_pos
  · exact ⟨0, le_rfl, by simp, by simp⟩
  · let v₀ : ℝ := volume.real (ball y r₀); let ρ : ℝ := r₀ * (α / v₀) ^ (1 / (n : ℝ))
    have hρ_pos : 0 < ρ := mul_pos hr₀ (Real.rpow_pos_of_pos (div_pos hα_pos hvol_pos) _)
    have hρ_le : ρ ≤ r₀ := mul_le_of_le_one_right hr₀.le (Real.rpow_le_one
      (div_nonneg hα_pos.le hvol_pos.le) ((div_le_one hvol_pos).mpr hα.2) (by positivity))
    refine ⟨ρ, hρ_pos.le, (ball_subset_ball hρ_le).trans hball, ?_⟩
    rw [htrans ρ, volume_real_ball_eq_unitBallVolume_mul_pow n hρ_pos]
    have hv₀ : v₀ = EuclideanSpace.unitBallVolume n * r₀ ^ n := by
      dsimp only [v₀]; rw [htrans r₀, volume_real_ball_eq_unitBallVolume_mul_pow n hr₀]
    have hpow : ρ ^ n = r₀ ^ n * (α / v₀) := by
      dsimp only [ρ]
      rw [mul_pow, ← Real.rpow_natCast ((α / v₀) ^ (1 / (n : ℝ))) n,
        ← Real.rpow_mul (div_nonneg hα_pos.le hvol_pos.le),
        one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    rw [hpow, ← mul_assoc, ← hv₀, mul_div_cancel₀ _ hvol_pos.ne']

/-- Every frontier point of a regular open set $\Omega$ ($\mathrm{interior}(\overline{\Omega}) =
\Omega$) has positive measure on both $\mathrm{ball}(x, \delta) \cap \Omega$ and
$\mathrm{ball}(x, \delta) \setminus \Omega$ for all $\delta > 0$ (Fig. 4). -/
theorem twoSidedMeasure_of_mem_frontier_regularOpen {n : ℕ} {Ω : Set (EFin n)}
    (hopen : IsOpen Ω) (hreg : interior (closure Ω) = Ω) {x : EFin n} (hx : x ∈ frontier Ω)
    {δ : ℝ} (hδ : 0 < δ) :
    0 < volume (ball x δ ∩ Ω) ∧ 0 < volume (ball x δ \ Ω) := by
  have hx_not_int : x ∉ interior (closure Ω) := by
    have h2 := hx.2; rw [hopen.interior_eq] at h2; rwa [hreg]
  rw [interior_eq_compl_closure_compl, mem_compl_iff, not_not] at hx_not_int
  obtain ⟨y₁, hy₁_mem, hy₁_dist⟩ := Metric.mem_closure_iff.mp hx.1 δ hδ
  obtain ⟨y₂, hy₂_mem, hy₂_dist⟩ := Metric.mem_closure_iff.mp hx_not_int δ hδ
  exact ⟨(isOpen_ball.inter hopen).measure_pos volume ⟨y₁, mem_ball_comm.mp hy₁_dist, hy₁_mem⟩,
    lt_of_lt_of_le ((isOpen_ball.sdiff isClosed_closure).measure_pos volume
      ⟨y₂, mem_ball_comm.mp hy₂_dist, hy₂_mem⟩)
      (measure_mono (sdiff_subset_sdiff_right subset_closure))⟩

private lemma exists_disjoint_half_ball_radius {n : ℕ} {x : Fin (n + 2) → EFin n}
    (hx_inj : Function.Injective x) (hx_ne : ∀ i, x i ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' ∈ Ioc 0 δ, (∀ i, δ' ≤ ‖x i‖ / 2) ∧
      Pairwise fun i j ↦ Disjoint (ball (x i) δ') (ball (x j) δ') := by
  let d_half : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ ‖x i‖ / 2
  let d_pair : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦
    Finset.univ.inf' Finset.univ_nonempty fun j ↦ if i = j then 1 else dist (x i) (x j) / 2
  have hd_half : 0 < d_half :=
    (Finset.lt_inf'_iff _).mpr fun i _ ↦ half_pos (norm_pos_iff.mpr (hx_ne i))
  have hd_pair : 0 < d_pair := (Finset.lt_inf'_iff _).mpr fun i _ ↦
    (Finset.lt_inf'_iff _).mpr fun j _ ↦ by
      split_ifs with h
      · exact zero_lt_one
      · exact half_pos (dist_pos.mpr (hx_inj.ne h))
  let δ' : ℝ := min δ (min d_half d_pair)
  refine ⟨δ', ⟨lt_min hδ (lt_min hd_half hd_pair), min_le_left _ _⟩, fun i ↦
    (min_le_right _ _).trans ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))),
    fun i j hij ↦ Metric.ball_disjoint_ball ?_⟩
  have h1 : d_pair ≤ _ := Finset.inf'_le (f := fun i ↦ Finset.univ.inf' Finset.univ_nonempty
    fun k ↦ if i = k then (1 : ℝ) else dist (x i) (x k) / 2) (Finset.mem_univ i)
  have h2 : _ ≤ if i = j then (1 : ℝ) else dist (x i) (x j) / 2 :=
    Finset.inf'_le (f := fun k ↦ if i = k then (1 : ℝ) else dist (x i) (x k) / 2)
      (Finset.mem_univ j)
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij] at h2
  have hle_dp : δ' ≤ dist (x i) (x j) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (h1.trans h2))
  linarith

private lemma exists_single_localized_bump {n : ℕ} [NeZero n] {Ω : Set (EFin n)}
    (hΩ : MeasurableSet Ω) {c : EFin n} {δ' α : ℝ}
    (hα_in : |α| ≤ volume.real (ball c δ' ∩ Ω)) (hα_out : |α| ≤ volume.real (ball c δ' \ Ω)) :
    ∃ A R : Set (EFin n), (MeasurableSet A ∧ A ⊆ ball c δ' \ Ω) ∧
      (MeasurableSet R ∧ R ⊆ ball c δ' ∩ Ω) ∧
      volume.real A - volume.real R = α ∧ volume.real A + volume.real R = |α| := by
  by_cases hα : 0 ≤ α
  · have hfin : volume (ball c δ' \ Ω) ≠ ⊤ :=
      ((measure_mono sdiff_subset).trans_lt isBounded_ball.measure_lt_top).ne
    have hle : ENNReal.ofReal α ≤ volume (ball c δ' \ Ω) := by
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal (by simpa [measureReal_def, abs_of_nonneg hα] using hα_out)
    obtain ⟨A₀, hA₀_sub, hA₀_meas, hA₀_vol⟩ := Measure.exists_subset_measure_eq_of_nullSingleton
      volume (measurableSet_ball.diff hΩ) hfin hle
    have hvol : volume.real A₀ = α := by rw [measureReal_def, hA₀_vol, ENNReal.toReal_ofReal hα]
    exact ⟨A₀, ∅, ⟨hA₀_meas, hA₀_sub⟩, ⟨MeasurableSet.empty, empty_subset _⟩,
      by simp [hvol], by simp [hvol, abs_of_nonneg hα]⟩
  · have hα_neg : α < 0 := not_le.mp hα
    have hfin : volume (ball c δ' ∩ Ω) ≠ ⊤ :=
      ((measure_mono inter_subset_left).trans_lt isBounded_ball.measure_lt_top).ne
    have hle : ENNReal.ofReal (-α) ≤ volume (ball c δ' ∩ Ω) := by
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal (by simpa [measureReal_def, abs_of_neg hα_neg] using hα_in)
    obtain ⟨R₀, hR₀_sub, hR₀_meas, hR₀_vol⟩ := Measure.exists_subset_measure_eq_of_nullSingleton
      volume (measurableSet_ball.inter hΩ) hfin hle
    have hvol : volume.real R₀ = -α := by
      rw [measureReal_def, hR₀_vol, ENNReal.toReal_ofReal (neg_nonneg.mpr hα_neg.le)]
    exact ⟨∅, R₀, ⟨MeasurableSet.empty, empty_subset _⟩, ⟨hR₀_meas, hR₀_sub⟩,
      by simp [hvol], by simp [hvol, abs_of_neg hα_neg]⟩

/-- Existence of disjoint localized measurable perturbations realizing $\delta V_i = t \|x_i\|^{n-1}
w_i$ in arbitrarily small balls around distinct two-sided nonzero boundary points. -/
theorem exists_localizedPerturbation {n : ℕ} (hn : 1 ≤ n) {Ω : Set (EFin n)}
    (hΩ : MeasurableSet Ω) {x : Fin (n + 2) → EFin n} (hx_inj : Function.Injective x)
    (hx_ne : ∀ i, x i ≠ 0)
    (hpts : ∀ i, ∀ δ > 0, 0 < volume (ball (x i) δ ∩ Ω) ∧ 0 < volume (ball (x i) δ \ Ω))
    (w : Fin (n + 2) → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' ∈ Ioc 0 δ, (∀ i, δ' ≤ ‖x i‖ / 2) ∧
      (Pairwise fun i j ↦ Disjoint (ball (x i) δ') (ball (x j) δ')) ∧
      ∃ t₀ > 0, ∀ t ∈ Ioc 0 t₀, ∃ A R : Fin (n + 2) → Set (EFin n),
        (∀ i, MeasurableSet (A i) ∧ A i ⊆ ball (x i) δ' \ Ω) ∧
        (∀ i, MeasurableSet (R i) ∧ R i ⊆ ball (x i) δ' ∩ Ω) ∧
        (∀ i, volume.real (A i) - volume.real (R i) = t * (‖x i‖ ^ (n - 1) * w i)) ∧
        (∀ i, volume.real (A i) + volume.real (R i) = t * (‖x i‖ ^ (n - 1) * |w i|)) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨δ', hδ'_mem, hδ'_half, hδ'_disj⟩ := exists_disjoint_half_ball_radius hx_inj hx_ne hδ
  let cap : Fin (n + 2) → ℝ := fun i ↦
    min (volume.real (ball (x i) δ' ∩ Ω)) (volume.real (ball (x i) δ' \ Ω))
  have hcap_pos : ∀ i, 0 < cap i := fun i ↦ by
    have hpos := hpts i δ' hδ'_mem.1
    exact lt_min (ENNReal.toReal_pos hpos.1.ne'
        ((measure_mono inter_subset_left).trans_lt isBounded_ball.measure_lt_top).ne)
      (ENNReal.toReal_pos hpos.2.ne'
        ((measure_mono sdiff_subset).trans_lt isBounded_ball.measure_lt_top).ne)
  let v_min : ℝ := Finset.univ.inf' Finset.univ_nonempty cap
  have hv_min_pos : 0 < v_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hcap_pos i
  let M_w : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖x i‖ ^ (n - 1) * |w i|
  have hM_nn : 0 ≤ M_w := (show (0 : ℝ) ≤ ‖x 0‖ ^ (n - 1) * |w 0| by positivity).trans
    (Finset.le_sup' (fun k ↦ ‖x k‖ ^ (n - 1) * |w k|) (Finset.mem_univ 0))
  refine ⟨δ', hδ'_mem, hδ'_half, hδ'_disj, v_min / (M_w + 1), by positivity, fun t ht ↦ ?_⟩
  have hchoose : ∀ i : Fin (n + 2), ∃ AR : Set (EFin n) × Set (EFin n),
      (MeasurableSet AR.1 ∧ AR.1 ⊆ ball (x i) δ' \ Ω) ∧
      (MeasurableSet AR.2 ∧ AR.2 ⊆ ball (x i) δ' ∩ Ω) ∧
      (volume.real AR.1 - volume.real AR.2 = t * (‖x i‖ ^ (n - 1) * w i)) ∧
      (volume.real AR.1 + volume.real AR.2 = t * (‖x i‖ ^ (n - 1) * |w i|)) := fun i ↦ by
    have hMw : ‖x i‖ ^ (n - 1) * |w i| ≤ M_w :=
      Finset.le_sup' (fun k ↦ ‖x k‖ ^ (n - 1) * |w k|) (Finset.mem_univ i)
    have hle_cap : |t * (‖x i‖ ^ (n - 1) * w i)| ≤ cap i := by
      have habs : |t * (‖x i‖ ^ (n - 1) * w i)| = t * (‖x i‖ ^ (n - 1) * |w i|) := by
        rw [abs_mul, abs_mul, abs_of_pos ht.1, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      calc |t * (‖x i‖ ^ (n - 1) * w i)| ≤ (v_min / (M_w + 1)) * M_w := by
            rw [habs]; exact mul_le_mul ht.2 hMw (by positivity) (by positivity)
        _ ≤ v_min := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [hv_min_pos]
        _ ≤ cap i := Finset.inf'_le _ (Finset.mem_univ i)
    obtain ⟨A₀, R₀, hA₀, hR₀, hsub, hadd⟩ := exists_single_localized_bump hΩ
      (hle_cap.trans (min_le_left _ _)) (hle_cap.trans (min_le_right _ _))
    refine ⟨(A₀, R₀), hA₀, hR₀, hsub, ?_⟩
    simpa [abs_mul, abs_of_pos ht.1, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hadd
  choose AR hAR using hchoose
  exact ⟨fun i ↦ (AR i).1, fun i ↦ (AR i).2, fun i ↦ (hAR i).1, fun i ↦ (hAR i).2.1,
    fun i ↦ (hAR i).2.2.1, fun i ↦ (hAR i).2.2.2⟩

/-- Vanishing of the first variation of `avgCrossSection` along localized volume- and
first-order-moment-preserving $(n+2)$-point perturbations on an arbitrary bounded measurable set
$\Omega$ (even disconnected or non-star-shaped,
  Fig. 4) implies `IsDeformationStationaryOn m n B`. -/
theorem isDeformationStationaryOn_of_localizedFirstVariation {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {Ω : Set (EFin n)} (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {B : Set (EFin n)} (hB_ne : ∀ x ∈ B, x ≠ 0)
    (hB_pts : ∀ x ∈ B, ∀ δ > 0, 0 < volume (ball x δ ∩ Ω) ∧ 0 < volume (ball x δ \ Ω))
    (hB_card : Nonempty (Fin (n + 2) ↪ ↥B))
    (hvar : ∀ (x : Fin (n + 2) → EFin n), Function.Injective x → (∀ i, x i ∈ B) →
      ∀ (w : Fin (n + 2) → ℝ),
        (∑ i, ‖x i‖ ^ (n - 1) * w i = 0) →
        (∀ j : Fin n, ∑ i, (‖x i‖ ^ (n - 1) * x i j) * w i = 0) →
        ∀ ε > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioc 0 δ₀, ∀ t > 0, ∀ A R : Fin (n + 2) → Set (EFin n),
          (∀ i, MeasurableSet (A i) ∧ A i ⊆ ball (x i) δ \ Ω) →
          (∀ i, MeasurableSet (R i) ∧ R i ⊆ ball (x i) δ ∩ Ω) →
          (∀ i, volume.real (A i) - volume.real (R i) = t * (‖x i‖ ^ (n - 1) * w i)) →
          (∀ i, volume.real (A i) + volume.real (R i) = t * (‖x i‖ ^ (n - 1) * |w i|)) →
          |avgCrossSection m n hmn ((Ω \ ⋃ i, R i) ∪ ⋃ i, A i) -
            avgCrossSection m n hmn Ω| ≤ ε * t) :
    IsDeformationStationaryOn m n B := by
  refine isDeformationStationaryOn_of_injective hB_card fun x hx_inj hxB w hw_vol hw_mom ↦ ?_
  have hn : 1 ≤ n := hm.trans hmn
  let c := (m : ℝ) * EuclideanSpace.unitBallVolume m / TauCeti.roundSphereVolume (n - 1)
  have hc_pos : 0 < c := div_pos
    (mul_pos (Nat.cast_pos.mpr hm) (EuclideanSpace.unitBallVolume_pos m))
    (TauCeti.roundSphereVolume_pos (n - 1))
  let C := ∑ i, ((n - m : ℕ) : ℝ) / (‖x i‖ / 2) ^ (n - m + 1)
  let M_w := ∑ i, ‖x i‖ ^ (n - 1) * |w i|
  let S := ∑ i, ‖x i‖ ^ (m - 1) * w i
  by_contra hne
  have hS_pos : 0 < |S| := abs_pos.mpr hne
  let ε : ℝ := (c / 3) * |S|
  have hε_pos : 0 < ε := mul_pos (by positivity) hS_pos
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hvar x hx_inj hxB w hw_vol hw_mom ε hε_pos
  have hδ_cap_pos : 0 < min δ₀ (ε / (c * C * M_w + 1)) :=
    lt_min hδ₀_pos (div_pos hε_pos (by positivity))
  obtain ⟨δ', hδ'_mem, hδ'_half, hδ'_disj, t₀, ht₀_pos, hpert⟩ :=
    exists_localizedPerturbation hn hΩ hx_inj (fun i ↦ hB_ne _ (hxB i))
      (fun i ↦ hB_pts _ (hxB i)) w hδ_cap_pos
  obtain ⟨A, R, hA, hR, hδV, habsV⟩ := hpert t₀ ⟨ht₀_pos, le_rfl⟩
  let Δ := avgCrossSection m n hmn ((Ω \ ⋃ i, R i) ∪ ⋃ i, A i) - avgCrossSection m n hmn Ω
  have hvar_bd : |Δ| ≤ ε * t₀ :=
    hδ₀ δ' ⟨hδ'_mem.1, hδ'_mem.2.trans (min_le_left _ _)⟩ t₀ ht₀_pos A R hA hR hδV habsV
  have havg_bd := avgCrossSection_localizedPerturb_abs_sub_le hm hmn hΩ hΩ_bdd hδ'_mem.1 hδ'_half
    hδ'_disj (fun i ↦ (hA i).1) (fun i ↦ (hR i).1) (fun i ↦ (hA i).2) (fun i ↦ (hR i).2)
  dsimp only at havg_bd
  have hsum_main : c * ∑ i : Fin (n + 2), (volume.real (A i) - volume.real (R i)) *
        ‖x i‖ ^ (-((n : ℝ) - (m : ℝ))) = t₀ * (c * S) := by
    simp only [S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hδV i, show t₀ * (‖x i‖ ^ (n - 1) * w i) * ‖x i‖ ^ (-((n : ℝ) - (m : ℝ))) =
      t₀ * w i * (‖x i‖ ^ (n - 1) * ‖x i‖ ^ (-((n : ℝ) - (m : ℝ)))) by ring,
      rpow_nat_sub_one_mul_rpow_neg_codim hm hmn (hB_ne _ (hxB i))]
    ring
  have hsum_abs : ∑ i : Fin (n + 2), (volume.real (A i) + volume.real (R i)) = t₀ * M_w := by
    simp only [M_w, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ habsV i
  have havg_bd' : |Δ - t₀ * (c * S)| ≤ c * C * δ' * (t₀ * M_w) := by
    change |Δ - c * ∑ i, (volume.real (A i) - volume.real (R i)) *
      ‖x i‖ ^ (-((n : ℝ) - (m : ℝ)))| ≤ _ at havg_bd
    rwa [hsum_main, hsum_abs] at havg_bd
  have htri : t₀ * (c * |S|) ≤ |Δ| + c * C * δ' * (t₀ * M_w) := by
    have habs_eq : t₀ * (c * |S|) = |t₀ * (c * S)| := by
      rw [abs_mul, abs_mul, abs_of_pos ht₀_pos, abs_of_pos hc_pos]
    rw [habs_eq, show t₀ * (c * S) = Δ - (Δ - t₀ * (c * S)) by ring]
    exact (abs_sub _ _).trans (add_le_add_right havg_bd' _)
  have hrem_bd : c * C * δ' * (t₀ * M_w) ≤ ε * t₀ := by
    have hδ'_eps : δ' ≤ ε / (c * C * M_w + 1) := hδ'_mem.2.trans (min_le_right _ _)
    have hle1 : c * C * M_w * (ε / (c * C * M_w + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [hε_pos]
    calc c * C * δ' * (t₀ * M_w) = (c * C * M_w * δ') * t₀ := by ring
      _ ≤ (c * C * M_w * (ε / (c * C * M_w + 1))) * t₀ := by gcongr
      _ ≤ ε * t₀ := mul_le_mul_of_nonneg_right hle1 ht₀_pos.le
  have hcontra : t₀ * (c * |S|) ≤ 2 * ε * t₀ := by linarith
  have h2ε : 2 * ε < c * |S| := by dsimp only [ε]; linarith [mul_pos hc_pos hS_pos]
  nlinarith [ht₀_pos]

/-- Complete Section 5 theorem on arbitrary bounded measurable sets (Eq. 5.8, Fig. 4): vanishing
of the first variation of `avgCrossSection` under localized $(n+2)$-point volume- and
moment-preserving perturbations yields universal multipliers `(lam, mu)` such that
`IsStationaryBoundaryPoint m n lam mu x` holds everywhere on $B$. -/
theorem exists_multipliers_of_localizedFirstVariation {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {Ω : Set (EFin n)} (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {B : Set (EFin n)} (hB_ne : ∀ x ∈ B, x ≠ 0)
    (hB_pts : ∀ x ∈ B, ∀ δ > 0, 0 < volume (ball x δ ∩ Ω) ∧ 0 < volume (ball x δ \ Ω))
    (hB_card : Nonempty (Fin (n + 2) ↪ ↥B))
    (hvar : ∀ (x : Fin (n + 2) → EFin n), Function.Injective x → (∀ i, x i ∈ B) →
      ∀ (w : Fin (n + 2) → ℝ),
        (∑ i, ‖x i‖ ^ (n - 1) * w i = 0) →
        (∀ j : Fin n, ∑ i, (‖x i‖ ^ (n - 1) * x i j) * w i = 0) →
        ∀ ε > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioc 0 δ₀, ∀ t > 0, ∀ A R : Fin (n + 2) → Set (EFin n),
          (∀ i, MeasurableSet (A i) ∧ A i ⊆ ball (x i) δ \ Ω) →
          (∀ i, MeasurableSet (R i) ∧ R i ⊆ ball (x i) δ ∩ Ω) →
          (∀ i, volume.real (A i) - volume.real (R i) = t * (‖x i‖ ^ (n - 1) * w i)) →
          (∀ i, volume.real (A i) + volume.real (R i) = t * (‖x i‖ ^ (n - 1) * |w i|)) →
          |avgCrossSection m n hmn ((Ω \ ⋃ i, R i) ∪ ⋃ i, A i) -
            avgCrossSection m n hmn Ω| ≤ ε * t) :
    ∃ (lam : ℝ) (mu : EFin n), ∀ x ∈ B, IsStationaryBoundaryPoint m n lam mu x :=
  exists_multipliers_of_isDeformationStationaryOn
    (isDeformationStationaryOn_of_localizedFirstVariation hm hmn hΩ hΩ_bdd hB_ne hB_pts hB_card
      hvar)

end Papers.arxiv_2211_09704

end

end
