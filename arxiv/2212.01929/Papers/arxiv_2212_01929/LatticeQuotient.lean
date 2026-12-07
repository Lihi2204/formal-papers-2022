module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Paige Helms, "An Extremal Property of the Square Lattice", arXiv:2212.01929v2,
https://arxiv.org/abs/2212.01929. Original paper copyright (c) 2022 Paige Helms, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2212_01929.Defs

/-!
# Unimodular Lattices, Iwasawa Coordinates, and `SO(2, ℝ)` Quotient Distances
# (`arXiv:2212.01929v2`, Sections 1 & 3.1)

Lattice-quotient geometry, Iwasawa/QR coordinate identities, unit-covolume classification, and
`SO(2, ℝ)`-quotient basis metrics for Paige Helms, *An Extremal Property of the Square Lattice*
(`arXiv:2212.01929v2`).
-/

@[expose] public section

namespace Papers.arxiv_2212_01929

open Matrix
open scoped MatrixGroups

noncomputable section

/-! ### 1. Square Lattice, Hexagonal Lattice, and `SL(2, ℝ)` Unimodular Lattices -/

/-- Decomposition of `(k, l)` as an integer linear combination of `stdBasisZero` and `stdBasisOne`.
-/
theorem squareLatticePoint_eq (k l : ℤ) :
    squareLatticePoint k l = k • stdBasisZero + l • stdBasisOne := by
  ext i; fin_cases i <;> simp

private lemma squareLatticePoint_inj {k₁ l₁ k₂ l₂ : ℤ}
    (h : squareLatticePoint k₁ l₁ = squareLatticePoint k₂ l₂) : k₁ = k₂ ∧ l₁ = l₂ := by
  have h0 : (k₁ : ℝ) = k₂ := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have h1 : (l₁ : ℝ) = l₂ := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  exact ⟨Int.cast_injective h0, Int.cast_injective h1⟩

/-- Integer coordinates determine a square lattice point uniquely. -/
theorem squareLatticePoint_injective :
    Function.Injective (fun kl : ℤ × ℤ ↦ squareLatticePoint kl.1 kl.2) := by
  intro ⟨k₁, l₁⟩ ⟨k₂, l₂⟩ h
  obtain ⟨hk, hl⟩ := squareLatticePoint_inj h
  exact Prod.ext hk hl

/-- Definitional characterization of `squareLattice` as the `ℤ`-span of the standard basis. -/
theorem squareLattice_def :
    squareLattice = Submodule.span ℤ {stdBasisZero, stdBasisOne} := by
  rw [squareLattice_eq_stdUnitLattice, ZLattice.stdUnitLattice_def]
  congr 1; ext x; simp [Fin.exists_fin_two, eq_comm]

/-- Every `squareLatticePoint k l` belongs to `squareLattice`. -/
theorem squareLatticePoint_mem (k l : ℤ) : squareLatticePoint k l ∈ squareLattice := by
  rw [squareLattice_def, squareLatticePoint_eq]
  exact add_mem (zsmul_mem (Submodule.subset_span (by simp)) k)
    (zsmul_mem (Submodule.subset_span (by simp)) l)

/-- Membership in `squareLattice` is equivalent to being `squareLatticePoint k l` for some `k, l`.
-/
theorem mem_squareLattice_iff {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ squareLattice ↔ ∃ k l : ℤ, z = squareLatticePoint k l := by
  constructor
  · intro hz; rw [squareLattice_def, Submodule.mem_span_pair] at hz
    obtain ⟨k, l, rfl⟩ := hz; exact ⟨k, l, (squareLatticePoint_eq k l).symm⟩
  · rintro ⟨k, l, rfl⟩; exact squareLatticePoint_mem k l

/-- The deep hole `(1/2, 1/2)` is not a point of `squareLattice`. -/
theorem deepHole_notMem_squareLattice : deepHole ∉ squareLattice := by
  intro h; obtain ⟨k, l, hkl⟩ := mem_squareLattice_iff.mp h
  have h0 : (1 / 2 : ℝ) = k := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hkl
  have hz : (1 : ℤ) = 2 * k := Int.cast_injective (α := ℝ) (by push_cast; linarith)
  omega

/-- Explicit basis description of the unit-covolume hexagonal lattice `Λ`. -/
theorem hexagonalLattice_eq_helms_span :
    hexagonalLattice = Submodule.span ℤ
      {((Real.sqrt 2 / (3 : ℝ) ^ ((1 : ℝ) / 4)) • stdBasisZero),
        ((1 / ((3 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt 2)) •
          (stdBasisZero + Real.sqrt 3 • stdBasisOne))} := by
  rw [hexagonalLattice_def, ZLattice.unitTriangularLattice_def, ZLattice.planarParamLattice_def]
  congr 1
  set y : ℝ := Real.sqrt 3 / 2
  have hy : 0 < y := by positivity
  have h3_sq : ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]; norm_num
  have hinv_eq : (Real.sqrt y)⁻¹ = Real.sqrt 2 / (3 : ℝ) ^ ((1 : ℝ) / 4) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [inv_pow, Real.sq_sqrt hy.le, div_pow, Real.sq_sqrt (by norm_num), h3_sq]
    dsimp [y]; rw [inv_div]
  have hsqrt_eq : Real.sqrt y = Real.sqrt 3 / ((3 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt 2) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [Real.sq_sqrt hy.le, div_pow, mul_pow, Real.sq_sqrt (by norm_num), h3_sq,
      Real.sq_sqrt (by norm_num)]
    dsimp [y]; rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination 2 * Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hv0 : !₂[(Real.sqrt y)⁻¹, 0] =
      (Real.sqrt 2 / (3 : ℝ) ^ ((1 : ℝ) / 4)) • stdBasisZero := by
    ext i; fin_cases i <;> simp [hinv_eq]
  have hv1 : !₂[(1 / 2 : ℝ) * (Real.sqrt y)⁻¹, Real.sqrt y] =
      (1 / ((3 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt 2)) •
        (stdBasisZero + Real.sqrt 3 • stdBasisOne) := by
    ext i; revert i; rw [Fin.forall_fin_two]
    constructor
    · simp only [Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply,
        stdBasisZero_apply_zero, stdBasisOne_apply_zero, mul_zero, add_zero, mul_one]
      rw [hinv_eq, div_mul_div_comm, one_mul, div_eq_div_iff (by positivity) (by positivity)]
      linear_combination (3 : ℝ) ^ ((1 : ℝ) / 4) * Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.smul_apply, smul_eq_mul,
        PiLp.add_apply, stdBasisZero_apply_one, stdBasisOne_apply_one, mul_one, zero_add]
      rw [hsqrt_eq]; ring
  ext z
  simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hv0, hv1, eq_comm]

/-- At `g = 1`, `latticePointOfMatrix 1 k l` is the standard square lattice point `(k, l)`. -/
@[simp]
theorem latticePointOfMatrix_one (k l : ℤ) :
    latticePointOfMatrix 1 k l = squareLatticePoint k l := by
  ext i; fin_cases i <;> simp

/-- The second basis vector `g *ᵥ (0, 1)` equals the second column of `g`. -/
theorem latticePointOfMatrix_zero_one (g : SL(2, ℝ)) :
    latticePointOfMatrix g 0 1 = WithLp.toLp 2 ![g 0 1, g 1 1] := by
  ext i; fin_cases i <;> simp

/-- The first basis vector `g *ᵥ (1, 0)` equals the first column of `g`. -/
theorem latticePointOfMatrix_one_zero (g : SL(2, ℝ)) :
    latticePointOfMatrix g 1 0 = WithLp.toLp 2 ![g 0 0, g 1 0] := by
  ext i; fin_cases i <;> simp

/-- Expression of `latticePointOfMatrix g k l` in the basis `{g *ᵥ e₀, g *ᵥ e₁}`. -/
theorem latticePointOfMatrix_eq_smul (g : SL(2, ℝ)) (k l : ℤ) :
    latticePointOfMatrix g k l =
      k • latticePointOfMatrix g 1 0 + l • latticePointOfMatrix g 0 1 := by
  ext i; fin_cases i <;> simp <;> ring

/-- For any `g : SL(2, ℝ)`, the indexing `(k, l) ↦ latticePointOfMatrix g k l` is injective. -/
theorem latticePointOfMatrix_injective (g : SL(2, ℝ)) :
    Function.Injective (fun kl : ℤ × ℤ ↦ latticePointOfMatrix g kl.1 kl.2) := by
  intro ⟨k₁, l₁⟩ ⟨k₂, l₂⟩ h
  have hvec : (g.1 *ᵥ ![(k₁ : ℝ), (l₁ : ℝ)]) = (g.1 *ᵥ ![(k₂ : ℝ), (l₂ : ℝ)]) := by
    simpa [latticePointOfMatrix_def] using congrArg WithLp.ofLp h
  have hinv := congrArg ((g⁻¹ : SL(2, ℝ)).1 *ᵥ ·) hvec
  simp only [mulVec_mulVec, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
    SpecialLinearGroup.coe_one, one_mulVec] at hinv
  exact Prod.ext (Int.cast_injective (congrFun hinv 0)) (Int.cast_injective (congrFun hinv 1))

/-- Compatibility of `latticePointOfMatrix` with matrix multiplication in `SL(2, ℝ)`. -/
theorem latticePointOfMatrix_mul (g h : SL(2, ℝ)) (k l : ℤ) :
    latticePointOfMatrix (g * h) k l =
      WithLp.toLp 2 (g.1 *ᵥ (latticePointOfMatrix h k l).ofLp) := by
  ext i; simp [latticePointOfMatrix_def, SpecialLinearGroup.coe_mul, mulVec_mulVec]

private lemma latticePointOfMatrix_mul_sl2z (g : SL(2, ℝ)) (γ : SL(2, ℤ)) (k l : ℤ) :
    latticePointOfMatrix (g * (γ : SL(2, ℝ))) k l =
      latticePointOfMatrix g (γ 0 0 * k + γ 0 1 * l) (γ 1 0 * k + γ 1 1 * l) := by
  ext i; fin_cases i <;> simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

/-- At the identity matrix, `unimodularLattice 1` is `squareLattice`. -/
@[simp]
theorem unimodularLattice_one : unimodularLattice 1 = squareLattice := by
  have h10 : latticePointOfMatrix 1 1 0 = stdBasisZero := by
    rw [latticePointOfMatrix_one, squareLatticePoint_eq, one_zsmul, zero_zsmul, add_zero]
  have h01 : latticePointOfMatrix 1 0 1 = stdBasisOne := by
    rw [latticePointOfMatrix_one, squareLatticePoint_eq, zero_zsmul, one_zsmul, zero_add]
  rw [unimodularLattice_def, squareLattice_def, h10, h01]

/-- A point lies in `unimodularLattice g` iff it is `latticePointOfMatrix g k l` for some `k, l`. -/
theorem mem_unimodularLattice_iff (g : SL(2, ℝ)) {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ unimodularLattice g ↔ ∃ k l : ℤ, z = latticePointOfMatrix g k l := by
  constructor
  · intro hz; rw [unimodularLattice_def, Submodule.mem_span_pair] at hz
    obtain ⟨k, l, rfl⟩ := hz; exact ⟨k, l, (latticePointOfMatrix_eq_smul g k l).symm⟩
  · rintro ⟨k, l, rfl⟩; rw [unimodularLattice_def, latticePointOfMatrix_eq_smul g k l]
    exact add_mem (zsmul_mem (Submodule.subset_span (Set.mem_insert _ _)) k)
      (zsmul_mem (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) l)

/-- Right multiplication by `γ : SL(2, ℤ)` preserves the unimodular lattice `g ℤ²`. -/
theorem unimodularLattice_mul_sl2z (g : SL(2, ℝ)) (γ : SL(2, ℤ)) :
    unimodularLattice (g * (γ : SL(2, ℝ))) = unimodularLattice g := by
  ext z; simp only [mem_unimodularLattice_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, l, rfl⟩
    exact ⟨γ 0 0 * k + γ 0 1 * l, γ 1 0 * k + γ 1 1 * l, latticePointOfMatrix_mul_sl2z g γ k l⟩
  · rintro ⟨k, l, rfl⟩
    refine ⟨(γ⁻¹ : SL(2, ℤ)) 0 0 * k + (γ⁻¹ : SL(2, ℤ)) 0 1 * l,
      (γ⁻¹ : SL(2, ℤ)) 1 0 * k + (γ⁻¹ : SL(2, ℤ)) 1 1 * l, ?_⟩
    rw [← latticePointOfMatrix_mul_sl2z, mul_assoc,
      show (γ : SL(2, ℝ)) * ((γ⁻¹ : SL(2, ℤ)) : SL(2, ℝ)) = 1 by
        rw [← map_mul (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)), mul_inv_cancel, map_one],
      mul_one]

/-- Two matrices in `SL(2, ℝ)` generate the same unimodular lattice iff they differ on the right
by an element of `SL(2, ℤ)`. -/
theorem unimodularLattice_eq_iff_exists_sl2z (g₁ g₂ : SL(2, ℝ)) :
    unimodularLattice g₁ = unimodularLattice g₂ ↔ ∃ γ : SL(2, ℤ), g₁ = g₂ * (γ : SL(2, ℝ)) := by
  refine ⟨fun h ↦ ?_, fun ⟨γ, hg⟩ ↦ hg ▸ unimodularLattice_mul_sl2z g₂ γ⟩
  obtain ⟨a, c, hac⟩ := (mem_unimodularLattice_iff g₂).mp
    (h ▸ (mem_unimodularLattice_iff g₁).mpr ⟨1, 0, rfl⟩)
  obtain ⟨b, d, hbd⟩ := (mem_unimodularLattice_iff g₂).mp
    (h ▸ (mem_unimodularLattice_iff g₁).mpr ⟨0, 1, rfl⟩)
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; c, d]
  have hmat : (g₁ : Matrix (Fin 2) (Fin 2) ℝ) =
      (g₂ : Matrix (Fin 2) (Fin 2) ℝ) * M.map (Int.castRingHom ℝ) := by
    have h00 : g₁ 0 0 = g₂ 0 0 * a + g₂ 0 1 * c := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hac
    have h10 : g₁ 1 0 = g₂ 1 0 * a + g₂ 1 1 * c := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hac
    have h01 : g₁ 0 1 = g₂ 0 0 * b + g₂ 0 1 * d := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hbd
    have h11 : g₁ 1 1 = g₂ 1 0 * b + g₂ 1 1 * d := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hbd
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [M, Int.coe_castRingHom, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] <;> assumption
  have hdet : M.det = 1 := by
    apply Int.cast_injective (α := ℝ)
    have h1 := g₁.det_coe
    rw [hmat, Matrix.det_mul, g₂.det_coe, one_mul] at h1
    simp only [Int.coe_castRingHom, Matrix.det_fin_two, Fin.isValue, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Int.cast_sub, Int.cast_mul, Int.cast_one, M] at h1 ⊢
    exact h1
  exact ⟨⟨M, hdet⟩, Subtype.ext hmat⟩

/-! ### 2. Euclidean Basis Distance `d(g ℤ², ℤ²)` -/

/-- The basis distance `latticeBasisDist g` is always nonnegative. -/
theorem latticeBasisDist_nonneg (g : SL(2, ℝ)) : 0 ≤ latticeBasisDist g :=
  Real.sqrt_nonneg _

/-- Squared basis distance in terms of the norms of the basis differences. -/
theorem latticeBasisDist_sq_eq (g : SL(2, ℝ)) :
    latticeBasisDist g ^ 2 = ‖latticePointOfMatrix g 1 0 - stdBasisZero‖ ^ 2 +
      ‖latticePointOfMatrix g 0 1 - stdBasisOne‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Squared basis distance expanded in matrix entries of `g`. -/
theorem latticeBasisDist_sq_eq_entries (g : SL(2, ℝ)) :
    latticeBasisDist g ^ 2 = (g 0 0 - 1) ^ 2 + g 1 0 ^ 2 + g 0 1 ^ 2 + (g 1 1 - 1) ^ 2 := by
  rw [latticeBasisDist_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp; ring

/-- The basis distance `latticeBasisDist g` vanishes iff `g = 1`. -/
theorem latticeBasisDist_eq_zero_iff (g : SL(2, ℝ)) : latticeBasisDist g = 0 ↔ g = 1 := by
  rw [← sq_eq_zero_iff, latticeBasisDist_sq_eq_entries]
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  have h00 : g 0 0 - 1 = 0 := by
    nlinarith [sq_nonneg (g 1 0), sq_nonneg (g 0 1), sq_nonneg (g 1 1 - 1)]
  have h10 : g 1 0 = 0 := by
    nlinarith [sq_nonneg (g 0 0 - 1), sq_nonneg (g 0 1), sq_nonneg (g 1 1 - 1)]
  have h01 : g 0 1 = 0 := by
    nlinarith [sq_nonneg (g 0 0 - 1), sq_nonneg (g 1 0), sq_nonneg (g 1 1 - 1)]
  have h11 : g 1 1 - 1 = 0 := by
    nlinarith [sq_nonneg (g 0 0 - 1), sq_nonneg (g 1 0), sq_nonneg (g 0 1)]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- The identity matrix has zero basis distance from `ℤ²`. -/
@[simp]
theorem latticeBasisDist_one : latticeBasisDist 1 = 0 :=
  (latticeBasisDist_eq_zero_iff 1).mpr rfl

/-! ### 3. Upper-Half-Plane Chart & `SO(2, ℝ)` Iwasawa/QR Decomposition -/

/-- At `(x, y) = (0, 1)`, `upperHalfBasisMatrix 0 1 one_pos` is the identity matrix. -/
@[simp]
theorem upperHalfBasisMatrix_zero_one : upperHalfBasisMatrix 0 1 one_pos = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- At `UpperHalfPlane.I`, `upperHalfPlaneBasisMatrix UpperHalfPlane.I` is the identity matrix. -/
@[simp]
theorem upperHalfPlaneBasisMatrix_I : upperHalfPlaneBasisMatrix UpperHalfPlane.I = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Coordinates of a lattice point in the upper-half-plane chart `(x, y)`. -/
theorem latticePointOfMatrix_upperHalfBasisMatrix (x y : ℝ) (hy : 0 < y) (k l : ℤ) :
    latticePointOfMatrix (upperHalfBasisMatrix x y hy) k l =
      WithLp.toLp 2 ![((k : ℝ) + l * x) / Real.sqrt y, (l : ℝ) * Real.sqrt y] := by
  ext i; fin_cases i <;> simp [div_eq_mul_inv] <;> ring

/-- Global quadratic bound `d(Δ(x, y), ℤ²)² ≤ (x² + (y - 1)²) / y` on the upper half-plane. -/
theorem latticeBasisDist_upperHalfBasisMatrix_sq_le (x y : ℝ) (hy : 0 < y) :
    latticeBasisDist (upperHalfBasisMatrix x y hy) ^ 2 ≤ (x ^ 2 + (y - 1) ^ 2) / y := by
  rw [latticeBasisDist_sq_eq_entries]
  simp only [upperHalfBasisMatrix_apply_zero_zero, upperHalfBasisMatrix_apply_one_zero,
    upperHalfBasisMatrix_apply_zero_one, upperHalfBasisMatrix_apply_one_one]
  set s : ℝ := Real.sqrt y
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hy
  have hs_sq : s ^ 2 = y := Real.sq_sqrt hy.le
  rw [← sub_nonneg, ← hs_sq]
  have hdiff : (x ^ 2 + (s ^ 2 - 1) ^ 2) / s ^ 2 -
      ((s⁻¹ - 1) ^ 2 + 0 ^ 2 + (x * s⁻¹) ^ 2 + (s - 1) ^ 2) = 2 * (s - 1) ^ 2 / s := by
    field_simp; ring
  rw [hdiff]; positivity

/-- Rotation by `0` is the identity matrix. -/
@[simp]
theorem rotationMatrix_zero : rotationMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Every `rotationMatrix θ` belongs to `SO(2, ℝ)`. -/
theorem rotationMatrix_mem_so2 (θ : ℝ) :
    (rotationMatrix θ : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]; exact ⟨rfl, by simp, by simp⟩

/-- Any matrix in `SO(2, ℝ)` preserves Euclidean norms on `EuclideanSpace ℝ (Fin 2)`. -/
theorem so2_mul_norm_eq {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖WithLp.toLp 2 (R *ᵥ v.ofLp)‖ = ‖v‖ := by
  obtain ⟨hdiag, hoff, hnorm⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp hR
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [mulVec, dotProduct, Fin.sum_univ_two]
  rw [← hdiag, hoff]
  have hid : (R 0 0 * v 0 + -(R 1 0) * v 1) ^ 2 + (R 1 0 * v 0 + R 0 0 * v 1) ^ 2 =
      (R 0 0 ^ 2 + R 1 0 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
  have hnorm' : R 0 0 ^ 2 + R 1 0 ^ 2 = 1 := by rw [hoff, neg_sq] at hnorm; exact hnorm
  rw [hid, hnorm', one_mul]

/-- Rotation matrices preserve Euclidean norms on `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_rotationMatrix_mulVec (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖WithLp.toLp 2 ((rotationMatrix θ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v.ofLp)‖ = ‖v‖ :=
  so2_mul_norm_eq (rotationMatrix_mem_so2 θ) v

/-- Squared basis distance of a rotation matrix `rotationMatrix θ` from `ℤ²`. -/
theorem latticeBasisDist_rotationMatrix_sq (θ : ℝ) :
    latticeBasisDist (rotationMatrix θ) ^ 2 = 4 * (1 - Real.cos θ) := by
  rw [latticeBasisDist_sq_eq_entries]
  simp only [rotationMatrix_apply_zero_zero, rotationMatrix_apply_one_zero,
    rotationMatrix_apply_zero_one, rotationMatrix_apply_one_one]
  linear_combination 2 * Real.cos_sq_add_sin_sq θ

/-- Iwasawa/QR factorization: `iwasawaRot g * upperHalfBasisMatrix (iwasawaX g) (iwasawaY g) _ = g`.
-/
theorem iwasawaRot_mul_upperHalfBasisMatrix (g : SL(2, ℝ)) :
    (iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ) *
        (upperHalfBasisMatrix (iwasawaX g) (iwasawaY g) (iwasawaY_pos g) :
          Matrix (Fin 2) (Fin 2) ℝ) =
      (g : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hIwa := Matrix.isIwasawaDecomposition_of_isUnit_det (g.det_coe.symm ▸ isUnit_one)
  set d := Matrix.iwasawaDiag g.1
  set Z := Matrix.iwasawaUnipotent g.1
  have hprod : ∏ i : Fin 2, d i = 1 := hIwa.prod_diag_eq_one_of_det_eq_one g.det_coe
  rw [Fin.prod_univ_two] at hprod
  have hy_sqrt : Real.sqrt (iwasawaY g) = d 1 := by
    rw [iwasawaY_def, Real.sqrt_sq (hIwa.diag_pos 1).le]
  have hd0_eq : d 0 = (Real.sqrt (iwasawaY g))⁻¹ := hy_sqrt ▸ eq_inv_of_mul_eq_one_left hprod
  have hDZ : Matrix.diagonal d * Z =
      (upperHalfBasisMatrix (iwasawaX g) (iwasawaY g) (iwasawaY_pos g) :
        Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hIwa.unipotent.apply_diag 0,
        hIwa.unipotent.apply_diag 1, hIwa.unipotent.apply_of_lt (by decide : (0 : Fin 2) < 1),
        show Z 0 1 = iwasawaX g from rfl, hy_sqrt, hd0_eq, mul_comm]
  rw [iwasawaRot_def, ← hDZ, ← Matrix.mul_assoc]
  exact hIwa.eq_mul.symm

/-- Uniqueness of the `SO(2, ℝ) * upperHalfBasisMatrix` factorization in `SL(2, ℝ)`. -/
theorem eq_of_so2_mul_upperHalfBasisMatrix_eq {g : SL(2, ℝ)} {k : Matrix (Fin 2) (Fin 2) ℝ}
    (hk : k ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) {x y : ℝ} (hy : 0 < y)
    (h : k * (upperHalfBasisMatrix x y hy : Matrix (Fin 2) (Fin 2) ℝ) =
      (g : Matrix (Fin 2) (Fin 2) ℝ)) :
    k = (iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ) ∧ x = iwasawaX g ∧ y = iwasawaY g := by
  have hIwa := Matrix.isIwasawaDecomposition_of_isUnit_det (g.det_coe.symm ▸ isUnit_one)
  let d' : Fin 2 → ℝ := ![(Real.sqrt y)⁻¹, Real.sqrt y]
  let Z' : Matrix (Fin 2) (Fin 2) ℝ := !![1, x; 0, 1]
  have hZ'_uni : Z'.IsUnipotentUpperTriangular := by
    rw [Matrix.isUnipotentUpperTriangular_def]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [Z']
    · fin_cases i <;> simp [Z']
  have hDZ' : Matrix.diagonal d' * Z' =
      (upperHalfBasisMatrix x y hy : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, d', Z', mul_comm]
  have hIwa' : Matrix.IsIwasawaDecomposition (g : Matrix (Fin 2) (Fin 2) ℝ) k d' Z' :=
    (Matrix.isIwasawaDecomposition_def _ _ _ _).mpr
      ⟨hk.1, fun i ↦ by fin_cases i <;> simp [d', hy], hZ'_uni, by rw [Matrix.mul_assoc, hDZ', h]⟩
  obtain ⟨hR, hd, hZ⟩ := hIwa.eq_of_isIwasawaDecomposition hIwa'
  refine ⟨hR.symm, ?_, ?_⟩
  · rw [iwasawaX_def]; simpa [Z'] using (congrFun (congrFun hZ 0) 1).symm
  · have hy1 : Matrix.iwasawaDiag g.1 1 = Real.sqrt y := by simpa [d'] using congrFun hd 1
    rw [iwasawaY_def, hy1, Real.sq_sqrt hy.le]

private lemma iwasawa_col_formulas (g : SL(2, ℝ)) :
    let K : Matrix (Fin 2) (Fin 2) ℝ := iwasawaRot g
    let y : ℝ := iwasawaY g
    let x : ℝ := iwasawaX g
    g 0 0 = K 0 0 * (Real.sqrt y)⁻¹ ∧ g 1 0 = K 1 0 * (Real.sqrt y)⁻¹ ∧
      Real.sqrt (g 0 0 ^ 2 + g 1 0 ^ 2) = (Real.sqrt y)⁻¹ ∧
      g 0 0 ^ 2 + g 1 0 ^ 2 = y⁻¹ ∧ g 0 0 * g 0 1 + g 1 0 * g 1 1 = x * y⁻¹ := by
  intro K y x
  have h := iwasawaRot_mul_upperHalfBasisMatrix g
  obtain ⟨hdiag, hoff, hnorm⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp (iwasawaRot g).2
  have hg00 : g 0 0 = K 0 0 * (Real.sqrt y)⁻¹ := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using (congrFun (congrFun h 0) 0).symm
  have hg10 : g 1 0 = K 1 0 * (Real.sqrt y)⁻¹ := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using (congrFun (congrFun h 1) 0).symm
  have hg01 : g 0 1 = K 0 0 * (x * (Real.sqrt y)⁻¹) - K 1 0 * Real.sqrt y := by
    have h01 := (congrFun (congrFun h 0) 1).symm
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      upperHalfBasisMatrix_apply_zero_one, upperHalfBasisMatrix_apply_one_one] at h01
    rw [hoff] at h01; linarith
  have hg11 : g 1 1 = K 1 0 * (x * (Real.sqrt y)⁻¹) + K 0 0 * Real.sqrt y := by
    have h11 := (congrFun (congrFun h 1) 1).symm
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      upperHalfBasisMatrix_apply_zero_one, upperHalfBasisMatrix_apply_one_one] at h11
    rwa [← hdiag] at h11
  have hnorm' : K 0 0 ^ 2 + K 1 0 ^ 2 = 1 := by rw [hoff, neg_sq] at hnorm; exact hnorm
  have hs_sq : Real.sqrt y ^ 2 = y := Real.sq_sqrt (iwasawaY_pos g).le
  have hsum : g 0 0 ^ 2 + g 1 0 ^ 2 = y⁻¹ := by
    rw [hg00, hg10]
    calc (K 0 0 * (Real.sqrt y)⁻¹) ^ 2 + (K 1 0 * (Real.sqrt y)⁻¹) ^ 2
        = (K 0 0 ^ 2 + K 1 0 ^ 2) * (Real.sqrt y ^ 2)⁻¹ := by ring
      _ = y⁻¹ := by rw [hnorm', hs_sq, one_mul]
  refine ⟨hg00, hg10, by rw [hsum, Real.sqrt_inv], hsum, ?_⟩
  rw [hg00, hg01, hg10, hg11]
  calc K 0 0 * (Real.sqrt y)⁻¹ * (K 0 0 * (x * (Real.sqrt y)⁻¹) - K 1 0 * Real.sqrt y) +
        K 1 0 * (Real.sqrt y)⁻¹ * (K 1 0 * (x * (Real.sqrt y)⁻¹) + K 0 0 * Real.sqrt y)
      = (K 0 0 ^ 2 + K 1 0 ^ 2) * x * (Real.sqrt y ^ 2)⁻¹ := by ring
    _ = x * y⁻¹ := by rw [hnorm', hs_sq, one_mul]

/-- Explicit entry formula `(g₀₀² + g₁₀²)⁻¹` for `iwasawaY g`. -/
theorem iwasawaY_eq (g : SL(2, ℝ)) : iwasawaY g = (g 0 0 ^ 2 + g 1 0 ^ 2)⁻¹ := by
  obtain ⟨_, _, _, hsum, _⟩ := iwasawa_col_formulas g; rw [hsum, inv_inv]

/-- Explicit entry formula `(g₀₀ g₀₁ + g₁₀ g₁₁) / (g₀₀² + g₁₀²)` for `iwasawaX g`. -/
theorem iwasawaX_eq (g : SL(2, ℝ)) :
    iwasawaX g = (g 0 0 * g 0 1 + g 1 0 * g 1 1) / (g 0 0 ^ 2 + g 1 0 ^ 2) := by
  obtain ⟨_, _, _, hsum, hdot⟩ := iwasawa_col_formulas g
  have hy_ne : iwasawaY g ≠ 0 := (iwasawaY_pos g).ne'
  rw [hdot, hsum]; field_simp

/-- Explicit `(0, 0)` entry of `iwasawaRot g`. -/
@[simp, grind =]
theorem iwasawaRot_apply_zero_zero (g : SL(2, ℝ)) :
    (iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
      g 0 0 / Real.sqrt (g 0 0 ^ 2 + g 1 0 ^ 2) := by
  obtain ⟨hg00, _, hr, _, _⟩ := iwasawa_col_formulas g
  have hs_ne : Real.sqrt (iwasawaY g) ≠ 0 := (Real.sqrt_pos.mpr (iwasawaY_pos g)).ne'
  rw [hr, hg00]; field_simp

/-- Explicit `(0, 1)` entry of `iwasawaRot g`. -/
@[simp, grind =]
theorem iwasawaRot_apply_zero_one (g : SL(2, ℝ)) :
    (iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
      -(g 1 0 / Real.sqrt (g 0 0 ^ 2 + g 1 0 ^ 2)) := by
  obtain ⟨_, hg10, hr, _, _⟩ := iwasawa_col_formulas g
  obtain ⟨_, hoff, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp (iwasawaRot g).2
  have hs_ne : Real.sqrt (iwasawaY g) ≠ 0 := (Real.sqrt_pos.mpr (iwasawaY_pos g)).ne'
  rw [hr, hoff, hg10]; field_simp

/-- Explicit `(1, 0)` entry of `iwasawaRot g`. -/
@[simp, grind =]
theorem iwasawaRot_apply_one_zero (g : SL(2, ℝ)) :
    (iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
      g 1 0 / Real.sqrt (g 0 0 ^ 2 + g 1 0 ^ 2) := by
  obtain ⟨_, hg10, hr, _, _⟩ := iwasawa_col_formulas g
  have hs_ne : Real.sqrt (iwasawaY g) ≠ 0 := (Real.sqrt_pos.mpr (iwasawaY_pos g)).ne'
  rw [hr, hg10]; field_simp

/-- Explicit `(1, 1)` entry of `iwasawaRot g`. -/
@[simp, grind =]
theorem iwasawaRot_apply_one_one (g : SL(2, ℝ)) :
    (iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
      g 0 0 / Real.sqrt (g 0 0 ^ 2 + g 1 0 ^ 2) := by
  obtain ⟨hg00, _, hr, _, _⟩ := iwasawa_col_formulas g
  obtain ⟨hdiag, _, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp (iwasawaRot g).2
  have hs_ne : Real.sqrt (iwasawaY g) ≠ 0 := (Real.sqrt_pos.mpr (iwasawaY_pos g)).ne'
  rw [hr, ← hdiag, hg00]; field_simp

/-- Recovering `x` from `upperHalfBasisMatrix x y hy`. -/
@[simp]
theorem iwasawaX_upperHalfBasisMatrix (x y : ℝ) (hy : 0 < y) :
    iwasawaX (upperHalfBasisMatrix x y hy) = x :=
  ((eq_of_so2_mul_upperHalfBasisMatrix_eq (x := x) (y := y)
    (1 : Matrix.specialOrthogonalGroup (Fin 2) ℝ).2 hy
    (by rw [Submonoid.coe_one, Matrix.one_mul])).2.1).symm

/-- Recovering `y` from `upperHalfBasisMatrix x y hy`. -/
@[simp]
theorem iwasawaY_upperHalfBasisMatrix (x y : ℝ) (hy : 0 < y) :
    iwasawaY (upperHalfBasisMatrix x y hy) = y :=
  ((eq_of_so2_mul_upperHalfBasisMatrix_eq (x := x) (y := y)
    (1 : Matrix.specialOrthogonalGroup (Fin 2) ℝ).2 hy
    (by rw [Submonoid.coe_one, Matrix.one_mul])).2.2).symm

/-! ### 4. Unit-Covolume Structure and Planar Fundamental Domain Classification -/

/-- The unimodular lattice of an upper-half-plane basis matrix coincides with
`ZLattice.planarParamLattice x y`. -/
theorem unimodularLattice_upperHalfBasisMatrix (x y : ℝ) (hy : 0 < y) :
    unimodularLattice (upperHalfBasisMatrix x y hy) = ZLattice.planarParamLattice x y := by
  rw [unimodularLattice_def, ZLattice.planarParamLattice_def]
  congr 1
  have hv0 : latticePointOfMatrix (upperHalfBasisMatrix x y hy) 1 0 = !₂[(Real.sqrt y)⁻¹, 0] := by
    ext i; fin_cases i <;> simp
  have hv1 : latticePointOfMatrix (upperHalfBasisMatrix x y hy) 0 1 =
      !₂[x * (Real.sqrt y)⁻¹, Real.sqrt y] := by
    ext i; fin_cases i <;> simp
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hv0, hv1, eq_comm]

/-- The unimodular lattice of `upperHalfPlaneBasisMatrix τ` coincides with
`ZLattice.planarParamLattice τ.re τ.im`. -/
theorem unimodularLattice_upperHalfPlaneBasisMatrix (τ : UpperHalfPlane) :
    unimodularLattice (upperHalfPlaneBasisMatrix τ) = ZLattice.planarParamLattice τ.re τ.im :=
  unimodularLattice_upperHalfBasisMatrix τ.re τ.im τ.im_pos

namespace ZLattice
export PaperLib.ZLattice (IsIsometric isIsometric_iff_exists_map)
end ZLattice

private def so2LinearIsometryEquiv {K : Matrix (Fin 2) (Fin 2) ℝ}
    (hK : K ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 (K *ᵥ v.ofLp)
  invFun v := WithLp.toLp 2 (Kᵀ *ᵥ v.ofLp)
  left_inv v := by ext i; simp [mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hK.1]
  right_inv v := by ext i; simp [mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hK.1]
  map_add' u v := by ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  norm_map' v := so2_mul_norm_eq hK v

private lemma isIsometric_unimodularLattice_planarParam (g : SL(2, ℝ)) :
    ZLattice.IsIsometric (unimodularLattice g)
      (ZLattice.planarParamLattice (iwasawaX g) (iwasawaY g)) := by
  let U := upperHalfBasisMatrix (iwasawaX g) (iwasawaY g) (iwasawaY_pos g)
  have hIU : ZLattice.IsIsometric (unimodularLattice U) (unimodularLattice g) := by
    refine (ZLattice.isIsometric_iff_exists_map).mpr
      ⟨so2LinearIsometryEquiv (iwasawaRot g).2, ?_⟩
    rw [unimodularLattice_def, unimodularLattice_def, Submodule.map_span]
    congr 1
    have hfac : (g : Matrix (Fin 2) (Fin 2) ℝ) =
        (iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ) * (U : Matrix (Fin 2) (Fin 2) ℝ) :=
      (iwasawaRot_mul_upperHalfBasisMatrix g).symm
    have map_pt (k l : ℤ) :
        so2LinearIsometryEquiv (iwasawaRot g).2 (latticePointOfMatrix U k l) =
          latticePointOfMatrix g k l := by
      ext i; simp [so2LinearIsometryEquiv, latticePointOfMatrix_def, mulVec_mulVec, hfac]
    ext z
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff,
      LinearMap.coe_restrictScalars, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
    exact ⟨by rintro ⟨w, rfl | rfl, rfl⟩; exacts [Or.inl (map_pt 1 0), Or.inr (map_pt 0 1)],
      by rintro (rfl | rfl); exacts [⟨_, Or.inl rfl, map_pt 1 0⟩, ⟨_, Or.inr rfl, map_pt 0 1⟩]⟩
  rw [← unimodularLattice_upperHalfBasisMatrix (iwasawaX g) (iwasawaY g) (iwasawaY_pos g)]
  exact hIU.symm

/-- Every unimodular lattice `g ℤ²` has unit covolume. -/
theorem isUnitCovolume_unimodularLattice (g : SL(2, ℝ)) :
    ZLattice.IsUnitCovolume (unimodularLattice g) :=
  ZLattice.IsIsometric.isUnitCovolume (isIsometric_unimodularLattice_planarParam g).symm
    (ZLattice.isUnitCovolume_planarParamLattice (iwasawaX g) (iwasawaY_pos g))

/-- Every unimodular lattice `g ℤ²` has the discrete topology. -/
instance discreteTopology_unimodularLattice (g : SL(2, ℝ)) :
    DiscreteTopology (unimodularLattice g) :=
  (isUnitCovolume_unimodularLattice g).discreteTopology

/-- Every unimodular lattice `g ℤ²` is a full `ℤ`-lattice in `ℝ²`. -/
instance isZLattice_unimodularLattice (g : SL(2, ℝ)) :
    IsZLattice ℝ (unimodularLattice g) :=
  (isUnitCovolume_unimodularLattice g).isZLattice

/-- Every unimodular lattice `g ℤ²` has covolume `1`. -/
theorem covolume_unimodularLattice (g : SL(2, ℝ)) :
    ZLattice.covolume (unimodularLattice g) = 1 :=
  (isUnitCovolume_unimodularLattice g).covolume_eq_one

/-- Every unimodular lattice `g ℤ²` has lattice density `1`. -/
theorem latticeDensity_unimodularLattice (g : SL(2, ℝ)) :
    latticeDensity (unimodularLattice g) = 1 := by
  rw [latticeDensity_def, covolume_unimodularLattice, inv_one]

/-- The standard square lattice `ℤ²` has lattice density `1`. -/
theorem latticeDensity_squareLattice : latticeDensity squareLattice = 1 := by
  rw [latticeDensity_def, squareLattice_eq_stdUnitLattice,
    (ZLattice.isUnitCovolume_stdUnitLattice 2).covolume_eq_one, inv_one]

/-- The unit-covolume hexagonal lattice `Λ` has lattice density `1`. -/
theorem latticeDensity_hexagonalLattice : latticeDensity hexagonalLattice = 1 := by
  rw [latticeDensity_def, hexagonalLattice_def,
    ZLattice.isUnitCovolume_unitTriangularLattice.covolume_eq_one, inv_one]

/-- Every unit-covolume planar lattice is isometric to `unimodularLattice (upperHalfPlaneBasisMatrix
τ)` for some `τ : UpperHalfPlane` in the half fundamental domain. -/
theorem exists_upperHalfPlaneBasisMatrix_isIsometric
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) (hL : ZLattice.IsUnitCovolume L) :
    ∃ τ : UpperHalfPlane, (τ.re, τ.im) ∈ ZLattice.halfFundamentalDomain ∧
      ZLattice.IsIsometric L (unimodularLattice (upperHalfPlaneBasisMatrix τ)) := by
  obtain ⟨x, y, hxy, hiso⟩ := ZLattice.exists_mem_halfFundamentalDomain_isIsometric L hL
  refine ⟨⟨(x : ℂ) + y * Complex.I, by simp [hxy.2.2.1]⟩, by simpa using hxy, ?_⟩
  simpa [unimodularLattice_upperHalfPlaneBasisMatrix] using hiso

/-- Every unit-covolume planar lattice is of the form `unimodularLattice g` for some
`g : SL(2, ℝ)`. -/
theorem exists_sl2_eq_unimodularLattice (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)))
    (hL : ZLattice.IsUnitCovolume L) : ∃ g : SL(2, ℝ), L = unimodularLattice g := by
  obtain ⟨τ, -, hiso⟩ := exists_upperHalfPlaneBasisMatrix_isIsometric L hL
  obtain ⟨e, he⟩ := ZLattice.isIsometric_iff_exists_map.mp hiso.symm
  let g₀ : SL(2, ℝ) := upperHalfPlaneBasisMatrix τ
  let u₀ : EuclideanSpace ℝ (Fin 2) := e stdBasisZero
  let u₁ : EuclideanSpace ℝ (Fin 2) := e stdBasisOne
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![u₀ 0, u₁ 0; u₀ 1, u₁ 1]
  have he_mulVec (v : EuclideanSpace ℝ (Fin 2)) : e v = WithLp.toLp 2 (M *ᵥ v.ofLp) := by
    have hv : v = v 0 • stdBasisZero + v 1 • stdBasisOne := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hv, map_add, map_smul, map_smul]
    ext i; fin_cases i <;> simp [M, mulVec, dotProduct, Fin.sum_univ_two, u₀, u₁] <;> ring
  have hu₀_norm : u₀ 0 ^ 2 + u₀ 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) (e.norm_map stdBasisZero)
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two] at h
    simpa [u₀] using h
  have hu₁_norm : u₁ 0 ^ 2 + u₁ 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) (e.norm_map stdBasisOne)
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two] at h
    simpa [u₁] using h
  have hu_orth : u₀ 0 * u₁ 0 + u₀ 1 * u₁ 1 = 0 := by
    have h := e.inner_map_map stdBasisZero stdBasisOne
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two] at h
    simp only [star_trivial, stdBasisZero_apply_zero, stdBasisZero_apply_one,
      stdBasisOne_apply_zero, stdBasisOne_apply_one, mul_one, mul_zero, add_zero] at h
    linarith
  have hdet_sq : M.det ^ 2 = 1 := by
    rw [Matrix.det_fin_two]
    calc (M 0 0 * M 1 1 - M 0 1 * M 1 0) ^ 2
        = (u₀ 0 ^ 2 + u₀ 1 ^ 2) * (u₁ 0 ^ 2 + u₁ 1 ^ 2) -
            (u₀ 0 * u₁ 0 + u₀ 1 * u₁ 1) ^ 2 := by dsimp [M]; ring
      _ = 1 * 1 - 0 ^ 2 := by rw [hu₀_norm, hu₁_norm, hu_orth]
      _ = 1 := by norm_num
  have hL_span :
      L = Submodule.span ℤ {e (latticePointOfMatrix g₀ 1 0), e (latticePointOfMatrix g₀ 0 1)} := by
    change (unimodularLattice g₀).map (e.toLinearEquiv.toLinearMap.restrictScalars ℤ) = L at he
    rw [← he, unimodularLattice_def, Submodule.map_span]
    congr 1; ext z; simp
  rcases sq_eq_one_iff.mp hdet_sq with hdet | hdet
  · let g : SL(2, ℝ) := ⟨M, hdet⟩ * g₀
    have hg : g.1 = M * g₀.1 := rfl
    refine ⟨g, ?_⟩
    have hpt (k l : ℤ) : e (latticePointOfMatrix g₀ k l) = latticePointOfMatrix g k l := by
      rw [he_mulVec]
      ext i; simp [latticePointOfMatrix_def, mulVec_mulVec, hg]
    rw [hL_span, unimodularLattice_def, hpt 1 0, hpt 0 1]
  · let J : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    have hJ : J.det = -1 := by simp [J, Matrix.det_fin_two]
    let g : SL(2, ℝ) :=
      ⟨M * (g₀.1 * J), by rw [Matrix.det_mul, Matrix.det_mul, hdet, g₀.det_coe, hJ]; ring⟩
    have hg : g.1 = M * (g₀.1 * J) := rfl
    refine ⟨g, ?_⟩
    have hpt0 : e (latticePointOfMatrix g₀ 1 0) = latticePointOfMatrix g 1 0 := by
      rw [he_mulVec]
      ext i; rw [latticePointOfMatrix_def, latticePointOfMatrix_def, hg]
      fin_cases i <;> simp [J, mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
    have hpt1 : e (latticePointOfMatrix g₀ 0 1) = -latticePointOfMatrix g 0 1 := by
      rw [he_mulVec]
      ext i; rw [latticePointOfMatrix_def, latticePointOfMatrix_def, hg]
      fin_cases i <;> simp [J, mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply] <;> ring
    rw [hL_span, unimodularLattice_def, hpt0, hpt1]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro x (rfl | rfl)
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · exact neg_mem (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · rintro x (rfl | rfl)
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · exact SetLike.mem_coe.mpr (by
          simpa only [neg_neg] using neg_mem (Submodule.subset_span
            (Set.mem_insert_of_mem _ (Set.mem_singleton (-latticePointOfMatrix g 0 1)))))

/-! ### 5. `SO(2, ℝ)` Quotient Distances and Bi-Lipschitz Equivalence -/

/-- On an upper-half-plane basis matrix, `quotLatticeDist` agrees with `latticeBasisDist`. -/
theorem quotLatticeDist_upperHalfBasisMatrix (x y : ℝ) (hy : 0 < y) :
    quotLatticeDist (upperHalfBasisMatrix x y hy) =
      latticeBasisDist (upperHalfBasisMatrix x y hy) := by
  rw [quotLatticeDist_def]; simp only [iwasawaX_upperHalfBasisMatrix, iwasawaY_upperHalfBasisMatrix]

/-- Any pure rotation has zero quotient distance from `ℤ²`. -/
@[simp]
theorem quotLatticeDist_rotationMatrix (θ : ℝ) :
    quotLatticeDist (rotationMatrix θ) = 0 := by
  have hfact := eq_of_so2_mul_upperHalfBasisMatrix_eq (g := rotationMatrix θ) (x := 0) (y := 1)
    (rotationMatrix_mem_so2 θ) one_pos
    (by rw [upperHalfBasisMatrix_zero_one, SpecialLinearGroup.coe_one, Matrix.mul_one])
  rw [quotLatticeDist_def]
  simp only [← hfact.2.1, ← hfact.2.2, upperHalfBasisMatrix_zero_one, latticeBasisDist_one]

/-- The `SO(2, ℝ)`-quotient basis distance `quotLatticeDist g` is nonnegative. -/
theorem quotLatticeDist_nonneg (g : SL(2, ℝ)) : 0 ≤ quotLatticeDist g := by
  rw [quotLatticeDist_def]; exact latticeBasisDist_nonneg _

/-- The `SO(2, ℝ)`-quotient distance vanishes iff `iwasawaX g = 0` and `iwasawaY g = 1`. -/
theorem quotLatticeDist_eq_zero_iff (g : SL(2, ℝ)) :
    quotLatticeDist g = 0 ↔ iwasawaX g = 0 ∧ iwasawaY g = 1 := by
  rw [quotLatticeDist_def, latticeBasisDist_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [hx, hy]⟩
  rw [← upperHalfBasisMatrix_zero_one] at h
  exact ⟨by simpa only [iwasawaX_upperHalfBasisMatrix] using congrArg iwasawaX h,
    by simpa only [iwasawaY_upperHalfBasisMatrix] using congrArg iwasawaY h⟩

private def so2MulSL (K : Matrix.specialOrthogonalGroup (Fin 2) ℝ) (g : SL(2, ℝ)) : SL(2, ℝ) :=
  ⟨(K : Matrix (Fin 2) (Fin 2) ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ), by
    rw [Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.mp K.2).2, g.det_coe, mul_one]⟩

private def so2Transpose (K : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  ⟨(K : Matrix (Fin 2) (Fin 2) ℝ)ᵀ, by
    obtain ⟨hdiag, hoff, hnorm⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp K.2
    rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
    exact ⟨by simpa using hdiag, by simp [hoff], by simpa [hoff] using hnorm⟩⟩

private lemma so2QuotLatticeDist_bddBelow (g : SL(2, ℝ)) :
    BddBelow (Set.range fun K : Matrix.specialOrthogonalGroup (Fin 2) ℝ ↦
      latticeBasisDist (so2MulSL K g)) :=
  ⟨0, by rintro _ ⟨_, rfl⟩; exact latticeBasisDist_nonneg _⟩

/-- Left multiplication by `SO(2, ℝ)` leaves `quotLatticeDist` invariant. -/
theorem quotLatticeDist_so2_mul (K : Matrix.specialOrthogonalGroup (Fin 2) ℝ) (g : SL(2, ℝ)) :
    quotLatticeDist
      ⟨(K : Matrix (Fin 2) (Fin 2) ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ), by
        rw [Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.mp K.2).2, g.det_coe, mul_one]⟩ =
      quotLatticeDist g := by
  let Kg := so2MulSL K g
  have hmul :
      ((K : Matrix (Fin 2) (Fin 2) ℝ) * (iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ)) *
          (upperHalfBasisMatrix (iwasawaX g) (iwasawaY g) (iwasawaY_pos g) :
            Matrix (Fin 2) (Fin 2) ℝ) =
        (Kg : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.mul_assoc, iwasawaRot_mul_upperHalfBasisMatrix]; rfl
  have hfact := eq_of_so2_mul_upperHalfBasisMatrix_eq
    (Submonoid.mul_mem _ K.2 (iwasawaRot g).2) (iwasawaY_pos g) hmul
  change quotLatticeDist Kg = quotLatticeDist g
  rw [quotLatticeDist_def, quotLatticeDist_def]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [hfact.2.1, hfact.2.2]

/-- The exact `SO(2, ℝ)`-infimum quotient distance `so2QuotLatticeDist g` is nonnegative. -/
theorem so2QuotLatticeDist_nonneg (g : SL(2, ℝ)) : 0 ≤ so2QuotLatticeDist g :=
  Real.iInf_nonneg fun _ ↦ latticeBasisDist_nonneg _

/-- Left multiplication by `SO(2, ℝ)` leaves `so2QuotLatticeDist` invariant. -/
theorem so2QuotLatticeDist_so2_mul (K : Matrix.specialOrthogonalGroup (Fin 2) ℝ) (g : SL(2, ℝ)) :
    so2QuotLatticeDist
      ⟨(K : Matrix (Fin 2) (Fin 2) ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ), by
        rw [Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.mp K.2).2, g.det_coe, mul_one]⟩ =
      so2QuotLatticeDist g := by
  change so2QuotLatticeDist (so2MulSL K g) = so2QuotLatticeDist g
  refine le_antisymm (le_ciInf fun K' ↦ ?_) (le_ciInf fun K' ↦ ?_)
  · refine (ciInf_le (so2QuotLatticeDist_bddBelow (so2MulSL K g))
      (K' * so2Transpose K)).trans_eq (congrArg latticeBasisDist (Subtype.ext ?_))
    have hKtK : (K : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (K : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp K.2.1
    change ((K' : Matrix (Fin 2) (Fin 2) ℝ) * (K : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) *
        ((K : Matrix (Fin 2) (Fin 2) ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ)) =
      (K' : Matrix (Fin 2) (Fin 2) ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ)
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (K : Matrix (Fin 2) (Fin 2) ℝ)ᵀ, hKtK, Matrix.one_mul]
  · refine (ciInf_le (so2QuotLatticeDist_bddBelow g) (K' * K)).trans_eq
      (congrArg latticeBasisDist (Subtype.ext ?_))
    change ((K' : Matrix (Fin 2) (Fin 2) ℝ) * (K : Matrix (Fin 2) (Fin 2) ℝ)) *
        (g : Matrix (Fin 2) (Fin 2) ℝ) =
      (K' : Matrix (Fin 2) (Fin 2) ℝ) *
        ((K : Matrix (Fin 2) (Fin 2) ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ))
    rw [Matrix.mul_assoc]

/-- The exact `SO(2, ℝ)`-infimum quotient distance is bounded above by `quotLatticeDist`. -/
theorem so2QuotLatticeDist_le_quotLatticeDist (g : SL(2, ℝ)) :
    so2QuotLatticeDist g ≤ quotLatticeDist g := by
  have hle := ciInf_le (so2QuotLatticeDist_bddBelow g) (so2Transpose (iwasawaRot g))
  have hU : so2MulSL (so2Transpose (iwasawaRot g)) g =
      upperHalfBasisMatrix (iwasawaX g) (iwasawaY g) (iwasawaY_pos g) := by
    ext i j
    have hKtK : (iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
        (iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp (iwasawaRot g).2.1
    change ((iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g : Matrix (Fin 2) (Fin 2) ℝ)) i j = _
    rw [← iwasawaRot_mul_upperHalfBasisMatrix g, ← Matrix.mul_assoc, hKtK, Matrix.one_mul]
  rw [quotLatticeDist_def, ← hU]
  exact hle

/-- The chart quotient distance is at most `√2` times the exact `SO(2, ℝ)`-infimum quotient
distance. -/
theorem quotLatticeDist_le_sqrt_two_mul_so2QuotLatticeDist (g : SL(2, ℝ)) :
    quotLatticeDist g ≤ Real.sqrt 2 * so2QuotLatticeDist g := by
  have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
  rw [← div_le_iff₀' hsqrt_pos]
  refine le_ciInf fun K ↦ ?_
  rw [div_le_iff₀' hsqrt_pos]
  let Kg := so2MulSL K g
  have hsq : quotLatticeDist g ^ 2 ≤ 2 * latticeBasisDist Kg ^ 2 := by
    let x := iwasawaX g
    let y := iwasawaY g
    have hy : 0 < y := iwasawaY_pos g
    let s := Real.sqrt y
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hy
    let R : Matrix (Fin 2) (Fin 2) ℝ :=
      (K : Matrix (Fin 2) (Fin 2) ℝ) * (iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ)
    have hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
      Submonoid.mul_mem _ K.2 (iwasawaRot g).2
    obtain ⟨hdiag, hoff, hnorm⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp hR
    let c := R 0 0
    let t := R 1 0
    have hct : c ^ 2 + t ^ 2 = 1 := by rw [hoff, neg_sq] at hnorm; exact hnorm
    have hKg_eq : (Kg : Matrix (Fin 2) (Fin 2) ℝ) =
        R * (upperHalfBasisMatrix x y hy : Matrix (Fin 2) (Fin 2) ℝ) := by
      change (K : Matrix (Fin 2) (Fin 2) ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) =
        ((K : Matrix (Fin 2) (Fin 2) ℝ) * (iwasawaRot g : Matrix (Fin 2) (Fin 2) ℝ)) *
          (upperHalfBasisMatrix x y hy : Matrix (Fin 2) (Fin 2) ℝ)
      rw [Matrix.mul_assoc, iwasawaRot_mul_upperHalfBasisMatrix]
    have hKg00 : Kg 0 0 = c * s⁻¹ := by
      simpa [Kg, Matrix.mul_apply, Fin.sum_univ_two, s] using congrFun (congrFun hKg_eq 0) 0
    have hKg10 : Kg 1 0 = t * s⁻¹ := by
      simpa [Kg, Matrix.mul_apply, Fin.sum_univ_two, s] using congrFun (congrFun hKg_eq 1) 0
    have hKg01 : Kg 0 1 = c * (x * s⁻¹) - t * s := by
      have h01 := congrFun (congrFun hKg_eq 0) 1
      simp only [Kg, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        upperHalfBasisMatrix_apply_zero_one, upperHalfBasisMatrix_apply_one_one] at h01
      change (Kg : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = c * (x * s⁻¹) - t * s
      rw [h01, hoff]; ring
    have hKg11 : Kg 1 1 = t * (x * s⁻¹) + c * s := by
      have h11 := congrFun (congrFun hKg_eq 1) 1
      simp only [Kg, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        upperHalfBasisMatrix_apply_zero_one, upperHalfBasisMatrix_apply_one_one] at h11
      change (Kg : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = t * (x * s⁻¹) + c * s
      rw [h11, ← hdiag]
    let u := s⁻¹ + s
    let v := x * s⁻¹
    have hss : s⁻¹ * s = 1 := inv_mul_cancel₀ hs_pos.ne'
    have hq_sq : quotLatticeDist g ^ 2 = u ^ 2 - 2 * u + v ^ 2 := by
      rw [quotLatticeDist_def, latticeBasisDist_sq_eq_entries]
      simp only [upperHalfBasisMatrix_apply_zero_zero, upperHalfBasisMatrix_apply_one_zero,
        upperHalfBasisMatrix_apply_zero_one, upperHalfBasisMatrix_apply_one_one]
      change (s⁻¹ - 1) ^ 2 + 0 ^ 2 + v ^ 2 + (s - 1) ^ 2 = u ^ 2 - 2 * u + v ^ 2
      linear_combination -2 * hss
    have hKg_sq : latticeBasisDist Kg ^ 2 = u ^ 2 - 2 * c * u + v ^ 2 - 2 * t * v := by
      rw [latticeBasisDist_sq_eq_entries, hKg00, hKg10, hKg01, hKg11]
      change (c * s⁻¹ - 1) ^ 2 + (t * s⁻¹) ^ 2 + (c * v - t * s) ^ 2 + (t * v + c * s - 1) ^ 2 =
        u ^ 2 - 2 * c * u + v ^ 2 - 2 * t * v
      linear_combination (s⁻¹ ^ 2 + v ^ 2 + s ^ 2) * hct - 2 * hss
    have hu_ge : 2 ≤ u := by
      have h1 : 0 ≤ (s - 1) ^ 2 * s⁻¹ := by positivity
      have hid : u - 2 = (s - 1) ^ 2 * s⁻¹ := by linear_combination (2 - s) * hss
      linarith
    have hc_le : c ≤ 1 := by nlinarith [sq_nonneg (1 - c), sq_nonneg t, hct]
    have hX_ge : 3 - 2 * c ≤ u + 1 - 2 * c := by linarith
    have hY_nonneg : 0 ≤ 3 - 2 * c := by linarith
    have hX_sq : (3 - 2 * c) ^ 2 ≤ (u + 1 - 2 * c) ^ 2 := by nlinarith
    have hdiff : 2 * latticeBasisDist Kg ^ 2 - quotLatticeDist g ^ 2 =
        (v - 2 * t) ^ 2 + (u + 1 - 2 * c) ^ 2 + 4 * c - 5 := by
      rw [hKg_sq, hq_sq]; linear_combination -4 * hct
    have hquad : 0 ≤ (v - 2 * t) ^ 2 + (u + 1 - 2 * c) ^ 2 + 4 * c - 5 := by
      nlinarith [sq_nonneg (v - 2 * t), sq_nonneg (1 - c), hX_sq]
    linarith
  have hsq' : quotLatticeDist g ^ 2 ≤ (Real.sqrt 2 * latticeBasisDist Kg) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact hsq
  exact (sq_le_sq₀ (quotLatticeDist_nonneg g)
    (mul_nonneg (Real.sqrt_nonneg 2) (latticeBasisDist_nonneg Kg))).mp hsq'

/-- The exact `SO(2, ℝ)`-infimum quotient distance vanishes iff `iwasawaX g = 0` and
`iwasawaY g = 1`. -/
theorem so2QuotLatticeDist_eq_zero_iff (g : SL(2, ℝ)) :
    so2QuotLatticeDist g = 0 ↔ iwasawaX g = 0 ∧ iwasawaY g = 1 := by
  rw [← quotLatticeDist_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := quotLatticeDist_nonneg g
    have h2 := quotLatticeDist_le_sqrt_two_mul_so2QuotLatticeDist g
    rw [h, mul_zero] at h2; linarith
  · have h1 := so2QuotLatticeDist_nonneg g
    have h2 := so2QuotLatticeDist_le_quotLatticeDist g
    linarith

end

end Papers.arxiv_2212_01929
