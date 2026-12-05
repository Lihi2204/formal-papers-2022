module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Paige Helms, "An Extremal Property of the Square Lattice", arXiv:2212.01929v1,
https://arxiv.org/abs/2212.01929. Original paper copyright (c) 2022 Paige Helms, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2212_01929.Defs

/-!
# Distance Shells and Four-Fold Rotational Symmetry Around the Deep Hole
# (`arXiv:2212.01929v1`, Sections 1–2)

Formalization of distance shells $A_r(\Gamma, q)$ and $A_r$, perturbed shells $C_r(g)$, and
the $\pi/2$-rotational symmetry around the deep hole $p = (1/2, 1/2)$ from Paige Helms,
*An Extremal Property of the Square Lattice* (`arXiv:2212.01929v1`, Sections 1–2):

1. Identification of general lattice shells $A_r(\Gamma, q)$ and $A_r$, perturbed shells $C_r(g)$,
   and finiteness (`squareShell_eq_latticeShell`, `finite_latticeShell`), identification with
   `ZLattice.cosetShell` and `ZLattice.cosetRepresentationNumber`, explicit `Finset` realizations
   `squareShellCoords r`, `squareShellFinset r`, and `perturbedShellFinset g r`, and the minimal
   radius bound $r \ge 1/\sqrt{2}$ (`dist_squareLatticePoint_deepHole_sq`,
   `latticeShell_eq_cosetShell`, `squareShell_eq_cosetShell`,
   `card_squareShellFinset_eq_cosetRepresentationNumber`,
   `inv_sqrt_two_le_of_squareShellFinset_nonempty`, `sum_perturbedShellFinset_eq_sum_coords`).
2. Matrix identities for counterclockwise (`rot90CCW`) and clockwise (`rot90CW`) $\pi/2$ rotations
   in $\mathrm{SO}(2, \mathbb{R})$ and the affine rotation `rotStep` around $p$
   (`rot90CW_eq_transpose`, `rot90CCW_mul_rot90CW`, `rot90CW_mul_rot90CCW`, `rot90CCW_pow_four`,
   `rot90CW_pow_four`, `rot90CCW_mem_so2`, `rot90CW_mem_so2`).
3. Four-point orbit invariance of $p + \mathbb{Z}^2$ under powers of both `rot90CCW` and `rot90CW`
   (Section 2, Lemma 1: `deepHole_add_rot90CCW_pow_mem_orbit`,
   `deepHole_add_rot90CW_pow_mem_orbit`), explicit iterate formulas (`rotStep_two_eq`,
   `rotStep_three_eq`, `rotStep_iterate_four`, `rotStep_squareLatticePoint`,
   `rotStep_two_squareLatticePoint`, `rotStep_three_squareLatticePoint`), divisibility
   `4 ∣ (squareShellFinset r).card` (`four_dvd_card_squareShellFinset`), the quadruple-orbit sum
   identity (`four_mul_sum_perturbedShellFinset`), and the minimal shell $r = 1/\sqrt{2}$
   (`squareShellCoords_inv_sqrt_two`, `card_squareShellFinset_inv_sqrt_two`).

## Formalization Notes

- In `main.tex` (Section 2, lines 218–236), the text defines
  $R = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ (`rot90CW`) on line 218 while computing with
  $R v = w, R w = -v$ (`rot90CCW`) on lines 228–235 and Figure 2, and line 223 omits the
  translation $p +$ in $R^i q$. Both matrices preserve $p + \mathbb{Z}^2$, and both orbit theorems
  (`deepHole_add_rot90CCW_pow_mem_orbit` and `deepHole_add_rot90CW_pow_mem_orbit`) are proved; see
  `Papers/arxiv_2212_01929/README.md` for details.
-/

@[expose] public section

namespace Papers.arxiv_2212_01929

open Matrix
open scoped MatrixGroups

noncomputable section

private lemma squareLatticePoint_inj {k₁ l₁ k₂ l₂ : ℤ}
    (h : squareLatticePoint k₁ l₁ = squareLatticePoint k₂ l₂) : k₁ = k₂ ∧ l₁ = l₂ := by
  have h0 : (k₁ : ℝ) = k₂ := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have h1 : (l₁ : ℝ) = l₂ := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  exact ⟨Int.cast_injective h0, Int.cast_injective h1⟩

private lemma squareLatticePoint_injective :
    Function.Injective (fun kl : ℤ × ℤ ↦ squareLatticePoint kl.1 kl.2) := by
  intro ⟨k₁, l₁⟩ ⟨k₂, l₂⟩ h
  obtain ⟨hk, hl⟩ := squareLatticePoint_inj h
  exact Prod.ext hk hl

private lemma squareLatticePoint_mem (k l : ℤ) : squareLatticePoint k l ∈ squareLattice := by
  rw [ZLattice.mem_stdUnitLattice]
  intro i
  fin_cases i
  · exact ⟨k, by simp⟩
  · exact ⟨l, by simp⟩

private lemma mem_squareLattice_iff {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ squareLattice ↔ ∃ k l : ℤ, z = squareLatticePoint k l := by
  constructor
  · intro hz
    rw [ZLattice.mem_stdUnitLattice] at hz
    obtain ⟨k, hk⟩ := hz 0
    obtain ⟨l, hl⟩ := hz 1
    refine ⟨k, l, ?_⟩
    ext i
    fin_cases i <;> simp [hk, hl]
  · rintro ⟨k, l, rfl⟩
    exact squareLatticePoint_mem k l

private lemma latticePointOfMatrix_injective (g : SL(2, ℝ)) :
    Function.Injective (fun kl : ℤ × ℤ ↦ latticePointOfMatrix g kl.1 kl.2) := by
  intro ⟨k₁, l₁⟩ ⟨k₂, l₂⟩ h
  have hvec : (g.1 *ᵥ ![(k₁ : ℝ), (l₁ : ℝ)]) = (g.1 *ᵥ ![(k₂ : ℝ), (l₂ : ℝ)]) := by
    simpa [latticePointOfMatrix_def] using congrArg WithLp.ofLp h
  have hinv := congrArg ((g⁻¹ : SL(2, ℝ)).1 *ᵥ ·) hvec
  simp only [mulVec_mulVec, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
    SpecialLinearGroup.coe_one, one_mulVec] at hinv
  exact Prod.ext (Int.cast_injective (congrFun hinv 0)) (Int.cast_injective (congrFun hinv 1))

private lemma so2_mul_norm_eq {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖WithLp.toLp 2 (R *ᵥ v.ofLp)‖ = ‖v‖ := by
  obtain ⟨hdiag, hoff, hnorm⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp hR
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [mulVec, dotProduct, Fin.sum_univ_two]
  rw [← hdiag, hoff]
  have hid : (R 0 0 * v 0 + -(R 1 0) * v 1) ^ 2 + (R 1 0 * v 0 + R 0 0 * v 1) ^ 2 =
      (R 0 0 ^ 2 + R 1 0 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
  have hnorm' : R 0 0 ^ 2 + R 1 0 ^ 2 = 1 := by
    rw [hoff, neg_sq] at hnorm
    exact hnorm
  rw [hid, hnorm', one_mul]

/-! ### 1. Distance Shells `A_r(Γ, q)`, `A_r`, and `C_r(g)` -/

/-- Squared Euclidean distance from `(k, l) ∈ ℤ²` to the deep hole `(1/2, 1/2)`. -/
theorem dist_squareLatticePoint_deepHole_sq (k l : ℤ) :
    dist (squareLatticePoint k l) deepHole ^ 2 = ((k : ℝ) - 1 / 2) ^ 2 + ((l : ℝ) - 1 / 2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private lemma half_le_abs_sub_half (m : ℤ) : (1 / 2 : ℝ) ≤ |(m : ℝ) - 1 / 2| := by
  have habsR : (1 : ℝ) ≤ |(2 * (m : ℝ) - 1)| := by
    exact_mod_cast Int.one_le_abs (by omega : (2 * m - 1 : ℤ) ≠ 0)
  have hhalf : |(m : ℝ) - 1 / 2| = |(2 * (m : ℝ) - 1)| / 2 := by
    rw [show (m : ℝ) - 1 / 2 = (2 * (m : ℝ) - 1) / 2 by ring, abs_div,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
  linarith

private lemma inv_sqrt_two_le_dist_squareLatticePoint (k l : ℤ) :
    1 / Real.sqrt 2 ≤ dist (squareLatticePoint k l) deepHole := by
  have hsq : (1 / Real.sqrt 2) ^ 2 ≤ dist (squareLatticePoint k l) deepHole ^ 2 := by
    rw [dist_squareLatticePoint_deepHole_sq, div_pow, one_pow, Real.sq_sqrt two_pos.le]
    have hk : (1 / 4 : ℝ) ≤ ((k : ℝ) - 1 / 2) ^ 2 := by
      have h := half_le_abs_sub_half k
      nlinarith [sq_abs ((k : ℝ) - 1 / 2)]
    have hl : (1 / 4 : ℝ) ≤ ((l : ℝ) - 1 / 2) ^ 2 := by
      have h := half_le_abs_sub_half l
      nlinarith [sq_abs ((l : ℝ) - 1 / 2)]
    linarith
  exact (sq_le_sq₀ (by positivity) dist_nonneg).mp hsq

/-- For `0 ≤ r`, `latticeShell Γ q r` equals `ZLattice.cosetShell Γ (-q) (r ^ 2)`. -/
theorem latticeShell_eq_cosetShell (Γ : Submodule ℤ (EuclideanSpace ℝ (Fin 2)))
    (q : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    latticeShell Γ q r = ZLattice.cosetShell Γ (-q) (r ^ 2) := by
  ext z
  simp only [mem_latticeShell_iff, ZLattice.mem_cosetShell, neg_add_eq_sub, ← dist_eq_norm]
  rw [sq_eq_sq₀ dist_nonneg hr]

/-- For `0 ≤ r`, `squareShell r` equals `ZLattice.cosetShell squareLattice (-deepHole) (r ^ 2)`. -/
theorem squareShell_eq_cosetShell {r : ℝ} (hr : 0 ≤ r) :
    squareShell r = ZLattice.cosetShell squareLattice (-deepHole) (r ^ 2) := by
  ext z
  simp only [mem_squareShell_iff, ZLattice.mem_cosetShell, neg_add_eq_sub, ← dist_eq_norm]
  rw [sq_eq_sq₀ dist_nonneg hr]

/-- The square lattice shell `A_r` equals `latticeShell squareLattice deepHole r`. -/
theorem squareShell_eq_latticeShell (r : ℝ) :
    squareShell r = latticeShell squareLattice deepHole r := by
  ext z
  simp only [mem_squareShell_iff, mem_latticeShell_iff]

/-- Every distance shell `A_r(Γ, q)` of a discrete lattice `Γ` in `ℝ²` is finite. -/
theorem finite_latticeShell (Γ : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) [DiscreteTopology Γ]
    (q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : (latticeShell Γ q r).Finite := by
  rcases le_or_gt 0 r with hr | hr
  · rw [latticeShell_eq_cosetShell Γ q hr]
    exact ZLattice.finite_cosetShell Γ (-q) (r ^ 2)
  · have hempty : latticeShell Γ q r = ∅ :=
      Set.eq_empty_of_forall_notMem fun z hz ↦
        hr.not_ge ((mem_latticeShell_iff.mp hz).2 ▸ dist_nonneg)
    rw [hempty]
    exact Set.finite_empty

private lemma mem_Icc_bound_of_dist_eq {r : ℝ} {m : ℤ}
    (hm : ((m : ℝ) - 1 / 2) ^ 2 ≤ r ^ 2) :
    -(⌈|r|⌉ + 2) ≤ m ∧ m ≤ ⌈|r|⌉ + 2 := by
  have habs_sub : |(m : ℝ) - 1 / 2| ≤ |r| := by
    rw [← sq_le_sq]
    simpa [sq_abs] using hm
  have hm_le_real : (m : ℝ) ≤ |r| + 1 / 2 := by linarith [(abs_le.mp habs_sub).2]
  have neg_le_m_real : -(|r| + 1 / 2) ≤ (m : ℝ) := by linarith [(abs_le.mp habs_sub).1]
  have hceil : |r| ≤ (⌈|r|⌉ : ℝ) := Int.le_ceil |r|
  have hm_lt : (m : ℝ) < ((⌈|r|⌉ + 2 : ℤ) : ℝ) := by push_cast; linarith
  have hneg_lt : ((-(⌈|r|⌉ + 2) : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
  exact ⟨(Int.cast_lt.mp hneg_lt).le, (Int.cast_lt.mp hm_lt).le⟩

/-- `(k, l) ∈ squareShellCoords r` iff `dist (squareLatticePoint k l) deepHole = r`. -/
@[simp, grind =]
theorem mem_squareShellCoords_iff {r : ℝ} {kl : ℤ × ℤ} :
    kl ∈ squareShellCoords r ↔ dist (squareLatticePoint kl.1 kl.2) deepHole = r := by
  rw [squareShellCoords_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun hdist ↦ ⟨?_, hdist⟩⟩
  have hsq : ((kl.1 : ℝ) - 1 / 2) ^ 2 + ((kl.2 : ℝ) - 1 / 2) ^ 2 = r ^ 2 := by
    rw [← dist_squareLatticePoint_deepHole_sq, hdist]
  exact ⟨mem_Icc_bound_of_dist_eq (by nlinarith [sq_nonneg ((kl.2 : ℝ) - 1 / 2)]),
    mem_Icc_bound_of_dist_eq (by nlinarith [sq_nonneg ((kl.1 : ℝ) - 1 / 2)])⟩

/-- Any radius realized in `squareShellCoords r` is strictly positive. -/
theorem pos_of_mem_squareShellCoords {r : ℝ} {kl : ℤ × ℤ} (hkl : kl ∈ squareShellCoords r) :
    0 < r := by
  have h := (mem_squareShellCoords_iff.mp hkl) ▸ inv_sqrt_two_le_dist_squareLatticePoint kl.1 kl.2
  exact lt_of_lt_of_le (by positivity) h

/-- Membership in `squareShellFinset r` agrees with membership in `squareShell r`. -/
@[simp, grind =]
theorem mem_squareShellFinset_iff {r : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ squareShellFinset r ↔ z ∈ squareShell r := by
  rw [squareShellFinset_def, Finset.mem_image, mem_squareShell_iff]
  constructor
  · rintro ⟨⟨k, l⟩, hkl, rfl⟩
    exact ⟨squareLatticePoint_mem k l, mem_squareShellCoords_iff.mp hkl⟩
  · rintro ⟨hz, hdist⟩
    obtain ⟨k, l, rfl⟩ := mem_squareLattice_iff.mp hz
    exact ⟨(k, l), mem_squareShellCoords_iff.mpr hdist, rfl⟩

/-- The cardinality of `squareShellFinset r` equals the cardinality of `squareShellCoords r`. -/
theorem card_squareShellFinset (r : ℝ) :
    (squareShellFinset r).card = (squareShellCoords r).card := by
  rw [squareShellFinset_def]
  exact Finset.card_image_of_injective (squareShellCoords r) squareLatticePoint_injective

/-- For `0 ≤ r`, `(squareShellFinset r).card` equals
`ZLattice.cosetRepresentationNumber squareLattice (-deepHole) (r ^ 2)`. -/
theorem card_squareShellFinset_eq_cosetRepresentationNumber {r : ℝ} (hr : 0 ≤ r) :
    (squareShellFinset r).card =
      ZLattice.cosetRepresentationNumber squareLattice (-deepHole) (r ^ 2) := by
  have hset : (squareShellFinset r : Set (EuclideanSpace ℝ (Fin 2))) =
      ZLattice.cosetShell squareLattice (-deepHole) (r ^ 2) := by
    ext z
    rw [Finset.mem_coe, mem_squareShellFinset_iff, ← squareShell_eq_cosetShell hr]
  rw [ZLattice.cosetRepresentationNumber_def, ← hset, Set.ncard_coe_finset]

/-- Every nonempty shell `A_r` has radius `r ≥ 1 / √2`. -/
theorem inv_sqrt_two_le_of_squareShellFinset_nonempty {r : ℝ}
    (h : (squareShellFinset r).Nonempty) : 1 / Real.sqrt 2 ≤ r := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨hzL, hdist⟩ := mem_squareShell_iff.mp (mem_squareShellFinset_iff.mp hz)
  obtain ⟨k, l, rfl⟩ := mem_squareLattice_iff.mp hzL
  exact hdist ▸ inv_sqrt_two_le_dist_squareLatticePoint k l

/-- Every nonempty shell `A_r` has strictly positive radius `0 < r`. -/
theorem pos_of_squareShellFinset_nonempty {r : ℝ} (h : (squareShellFinset r).Nonempty) :
    0 < r :=
  lt_of_lt_of_le (by positivity) (inv_sqrt_two_le_of_squareShellFinset_nonempty h)

/-- Membership in `perturbedShellFinset g r` agrees with membership in `perturbedShell g r`. -/
@[simp, grind =]
theorem mem_perturbedShellFinset_iff {g : SL(2, ℝ)} {r : ℝ} {δ : EuclideanSpace ℝ (Fin 2)} :
    δ ∈ perturbedShellFinset g r ↔ δ ∈ perturbedShell g r := by
  rw [perturbedShellFinset_def, Finset.mem_image, mem_perturbedShell_iff]
  constructor
  · rintro ⟨kl, hkl, rfl⟩
    exact ⟨kl.1, kl.2, mem_squareShell_iff.mpr
      ⟨squareLatticePoint_mem kl.1 kl.2, mem_squareShellCoords_iff.mp hkl⟩, rfl⟩
  · rintro ⟨k, l, hmem, rfl⟩
    exact ⟨(k, l), mem_squareShellCoords_iff.mpr (mem_squareShell_iff.mp hmem).2, rfl⟩

/-- The cardinality of `perturbedShellFinset g r` equals `(squareShellFinset r).card`. -/
theorem card_perturbedShellFinset (g : SL(2, ℝ)) (r : ℝ) :
    (perturbedShellFinset g r).card = (squareShellFinset r).card := by
  rw [perturbedShellFinset_def,
    Finset.card_image_of_injective (squareShellCoords r) (latticePointOfMatrix_injective g),
    card_squareShellFinset]

/-- Sum over `perturbedShellFinset g r` rewritten as a sum over pairs in `squareShellCoords r`. -/
theorem sum_perturbedShellFinset_eq_sum_coords {M : Type*} [AddCommMonoid M]
    (g : SL(2, ℝ)) (r : ℝ) (F : EuclideanSpace ℝ (Fin 2) → M) :
    ∑ δ ∈ perturbedShellFinset g r, F δ =
      ∑ kl ∈ squareShellCoords r, F (latticePointOfMatrix g kl.1 kl.2) := by
  rw [perturbedShellFinset_def]
  exact Finset.sum_image fun a _ b _ hab ↦ latticePointOfMatrix_injective g hab

/-! ### 2. Section 2 Rotational Symmetry Around the Deep Hole -/

/-- `rot90CW` is the transpose of `rot90CCW`. -/
theorem rot90CW_eq_transpose : rot90CW = rot90CCWᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `rot90CCW * rot90CW = 1`. -/
@[simp]
theorem rot90CCW_mul_rot90CW : rot90CCW * rot90CW = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `rot90CW * rot90CCW = 1`. -/
@[simp]
theorem rot90CW_mul_rot90CCW : rot90CW * rot90CCW = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `rot90CCW ^ 4 = 1`. -/
@[simp]
theorem rot90CCW_pow_four : rot90CCW ^ 4 = 1 := by
  have h2 : rot90CCW ^ 2 = -1 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, h2, neg_sq, one_pow]

/-- `rot90CW ^ 4 = 1`. -/
@[simp]
theorem rot90CW_pow_four : rot90CW ^ 4 = 1 := by
  have h2 : rot90CW ^ 2 = -1 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, h2, neg_sq, one_pow]

/-- `rot90CCW` lies in `SO(2, ℝ)`. -/
theorem rot90CCW_mem_so2 : rot90CCW ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]; simp

/-- `rot90CW` lies in `SO(2, ℝ)`. -/
theorem rot90CW_mem_so2 : rot90CW ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]; simp

private lemma rot90CW_eq_rot90CCW_pow_three : rot90CW = rot90CCW ^ 3 := by
  have h2 : rot90CCW ^ 2 = -1 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [pow_succ rot90CCW 2, h2, neg_one_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit action of `rotStep` on integer coordinates: `(k, l) ↦ (1 - l, k)`. -/
theorem rotStep_squareLatticePoint (k l : ℤ) :
    rotStep (squareLatticePoint k l) = squareLatticePoint (1 - l) k := by
  ext i
  fin_cases i
  · simp [rotStep_def, mulVec, dotProduct, Fin.sum_univ_two]; ring
  · simp [rotStep_def, mulVec, dotProduct, Fin.sum_univ_two]

/-- Second iterate of `rotStep` on integer coordinates: `(k, l) ↦ (1 - k, 1 - l)`. -/
theorem rotStep_two_squareLatticePoint (k l : ℤ) :
    rotStep^[2] (squareLatticePoint k l) = squareLatticePoint (1 - k) (1 - l) := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    rotStep_squareLatticePoint]

/-- Third iterate of `rotStep` on integer coordinates: `(k, l) ↦ (l, 1 - k)`. -/
theorem rotStep_three_squareLatticePoint (k l : ℤ) :
    rotStep^[3] (squareLatticePoint k l) = squareLatticePoint l (1 - k) := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    rotStep_squareLatticePoint]
  congr 1; ring

/-- `rotStep` preserves `squareLattice`. -/
theorem rotStep_mem_squareLattice {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ squareLattice) :
    rotStep z ∈ squareLattice := by
  obtain ⟨k, l, rfl⟩ := mem_squareLattice_iff.mp hz
  rw [rotStep_squareLatticePoint]
  exact squareLatticePoint_mem (1 - l) k

/-- All counterclockwise `π/2` rotations of `q` about `p` stay in `ℤ²` whenever `p + q ∈ ℤ²`. -/
theorem deepHole_add_rot90CCW_pow_mem_squareLattice {q : EuclideanSpace ℝ (Fin 2)}
    (hq : deepHole + q ∈ squareLattice) (i : ℕ) :
    deepHole + WithLp.toLp 2 ((rot90CCW ^ i) *ᵥ q.ofLp) ∈ squareLattice := by
  induction i with
  | zero => simpa using hq
  | succ i ih =>
    have hstep : deepHole + WithLp.toLp 2 ((rot90CCW ^ (i + 1)) *ᵥ q.ofLp) =
        rotStep (deepHole + WithLp.toLp 2 ((rot90CCW ^ i) *ᵥ q.ofLp)) := by
      rw [rotStep_def, add_sub_cancel_left, pow_succ', mulVec_mulVec]
    rw [hstep]
    exact rotStep_mem_squareLattice ih

/-- All clockwise `π/2` rotations of `q` about `p` stay in `ℤ²` whenever `p + q ∈ ℤ²`. -/
theorem deepHole_add_rot90CW_pow_mem_squareLattice {q : EuclideanSpace ℝ (Fin 2)}
    (hq : deepHole + q ∈ squareLattice) (i : ℕ) :
    deepHole + WithLp.toLp 2 ((rot90CW ^ i) *ᵥ q.ofLp) ∈ squareLattice := by
  rw [rot90CW_eq_rot90CCW_pow_three, ← pow_mul]
  exact deepHole_add_rot90CCW_pow_mem_squareLattice hq (3 * i)

private lemma deepHole_add_rot_pow_mem_orbit {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR4 : R ^ 4 = 1) {q : EuclideanSpace ℝ (Fin 2)}
    (hmem : ∀ i : ℕ, deepHole + WithLp.toLp 2 ((R ^ i) *ᵥ q.ofLp) ∈ squareLattice) :
    (∀ i : ℕ, deepHole + WithLp.toLp 2 ((R ^ i) *ᵥ q.ofLp) ∈
      ({deepHole + q,
        deepHole + WithLp.toLp 2 (R *ᵥ q.ofLp),
        deepHole + WithLp.toLp 2 ((R ^ 2) *ᵥ q.ofLp),
        deepHole + WithLp.toLp 2 ((R ^ 3) *ᵥ q.ofLp)} :
          Set (EuclideanSpace ℝ (Fin 2)))) ∧
    ({deepHole + q,
      deepHole + WithLp.toLp 2 (R *ᵥ q.ofLp),
      deepHole + WithLp.toLp 2 ((R ^ 2) *ᵥ q.ofLp),
      deepHole + WithLp.toLp 2 ((R ^ 3) *ᵥ q.ofLp)} :
        Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (squareLattice : Set (EuclideanSpace ℝ (Fin 2))) := by
  constructor
  · intro i
    have hpow : R ^ i = R ^ (i % 4) := by
      conv_lhs => rw [← Nat.div_add_mod i 4]
      rw [pow_add, pow_mul, hR4, one_pow, one_mul]
    rw [hpow]
    have hmod : i % 4 < 4 := Nat.mod_lt i (by norm_num)
    interval_cases h : i % 4 <;> simp
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rw [SetLike.mem_coe]
    rcases hz with rfl | rfl | rfl | rfl
    · simpa using hmem 0
    · simpa only [pow_one] using hmem 1
    · exact hmem 2
    · exact hmem 3

/-- For `q` with `p + q ∈ ℤ²`, every `p + R^i q` (`R = rot90CCW`) lies in the four-point orbit
`{p + q, p + R q, p + R^2 q, p + R^3 q}`, and this four-point set is contained in `ℤ²`. -/
theorem deepHole_add_rot90CCW_pow_mem_orbit {q : EuclideanSpace ℝ (Fin 2)}
    (hq : deepHole + q ∈ squareLattice) :
    (∀ i : ℕ, deepHole + WithLp.toLp 2 ((rot90CCW ^ i) *ᵥ q.ofLp) ∈
      ({deepHole + q,
        deepHole + WithLp.toLp 2 (rot90CCW *ᵥ q.ofLp),
        deepHole + WithLp.toLp 2 ((rot90CCW ^ 2) *ᵥ q.ofLp),
        deepHole + WithLp.toLp 2 ((rot90CCW ^ 3) *ᵥ q.ofLp)} :
          Set (EuclideanSpace ℝ (Fin 2)))) ∧
    ({deepHole + q,
      deepHole + WithLp.toLp 2 (rot90CCW *ᵥ q.ofLp),
      deepHole + WithLp.toLp 2 ((rot90CCW ^ 2) *ᵥ q.ofLp),
      deepHole + WithLp.toLp 2 ((rot90CCW ^ 3) *ᵥ q.ofLp)} :
        Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (squareLattice : Set (EuclideanSpace ℝ (Fin 2))) :=
  deepHole_add_rot_pow_mem_orbit rot90CCW_pow_four
    (deepHole_add_rot90CCW_pow_mem_squareLattice hq)

/-- For `q` with `p + q ∈ ℤ²`, every `p + R^i q` (`R = rot90CW`, matching Section 2 line 218 and
Lemma 1 of `main.tex`) lies in `{p + q, p + R q, p + R^2 q, p + R^3 q} ⊆ ℤ²`. -/
theorem deepHole_add_rot90CW_pow_mem_orbit {q : EuclideanSpace ℝ (Fin 2)}
    (hq : deepHole + q ∈ squareLattice) :
    (∀ i : ℕ, deepHole + WithLp.toLp 2 ((rot90CW ^ i) *ᵥ q.ofLp) ∈
      ({deepHole + q,
        deepHole + WithLp.toLp 2 (rot90CW *ᵥ q.ofLp),
        deepHole + WithLp.toLp 2 ((rot90CW ^ 2) *ᵥ q.ofLp),
        deepHole + WithLp.toLp 2 ((rot90CW ^ 3) *ᵥ q.ofLp)} :
          Set (EuclideanSpace ℝ (Fin 2)))) ∧
    ({deepHole + q,
      deepHole + WithLp.toLp 2 (rot90CW *ᵥ q.ofLp),
      deepHole + WithLp.toLp 2 ((rot90CW ^ 2) *ᵥ q.ofLp),
      deepHole + WithLp.toLp 2 ((rot90CW ^ 3) *ᵥ q.ofLp)} :
        Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (squareLattice : Set (EuclideanSpace ℝ (Fin 2))) :=
  deepHole_add_rot_pow_mem_orbit rot90CW_pow_four
    (deepHole_add_rot90CW_pow_mem_squareLattice hq)

private lemma rotStep_iterate_eq (n : ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    rotStep^[n] z = deepHole + WithLp.toLp 2 ((rot90CCW ^ n) *ᵥ (z - deepHole).ofLp) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, rotStep_def, add_sub_cancel_left, WithLp.ofLp_toLp,
      pow_succ', mulVec_mulVec]

/-- Second iterate of `rotStep`: `rotStep^[2] z = p + rot90CCW ^ 2 *ᵥ (z - p)`. -/
theorem rotStep_two_eq (z : EuclideanSpace ℝ (Fin 2)) :
    rotStep^[2] z = deepHole + WithLp.toLp 2 ((rot90CCW ^ 2) *ᵥ (z - deepHole).ofLp) :=
  rotStep_iterate_eq 2 z

/-- Third iterate of `rotStep`: `rotStep^[3] z = p + rot90CW *ᵥ (z - p)`. -/
theorem rotStep_three_eq (z : EuclideanSpace ℝ (Fin 2)) :
    rotStep^[3] z = deepHole + WithLp.toLp 2 (rot90CW *ᵥ (z - deepHole).ofLp) := by
  rw [rotStep_iterate_eq 3 z, ← rot90CW_eq_rot90CCW_pow_three]

/-- Four applications of `rotStep` return every point to itself. -/
theorem rotStep_iterate_four (z : EuclideanSpace ℝ (Fin 2)) : rotStep^[4] z = z := by
  have h1 (w : EuclideanSpace ℝ (Fin 2)) :
      rotStep w - deepHole = WithLp.toLp 2 (rot90CCW *ᵥ (w - deepHole).ofLp) := by
    rw [rotStep_def, add_sub_cancel_left]
  have h4 : rotStep^[4] z - deepHole =
      WithLp.toLp 2 ((rot90CCW ^ 4) *ᵥ (z - deepHole).ofLp) := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, h1,
      WithLp.ofLp_toLp]
    congr 1
    rw [pow_succ, pow_succ, pow_succ, pow_one, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
  rw [rot90CCW_pow_four, one_mulVec, WithLp.toLp_ofLp] at h4
  exact sub_left_inj.mp h4

/-- `rotStep` preserves distance to the deep hole `p`. -/
theorem dist_rotStep_deepHole (z : EuclideanSpace ℝ (Fin 2)) :
    dist (rotStep z) deepHole = dist z deepHole := by
  rw [dist_eq_norm, rotStep_def, add_sub_cancel_left, so2_mul_norm_eq rot90CCW_mem_so2,
    ← dist_eq_norm]

/-- For every point `z ∈ ℤ²`, its 4-element orbit under `rotStep` consists of distinct points. -/
theorem rotStep_orbit_nodup {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ squareLattice) :
    [z, rotStep z, rotStep^[2] z, rotStep^[3] z].Nodup := by
  obtain ⟨k, l, rfl⟩ := mem_squareLattice_iff.mp hz
  rw [rotStep_squareLatticePoint, rotStep_two_squareLatticePoint,
    rotStep_three_squareLatticePoint]
  have h01 : squareLatticePoint k l ≠ squareLatticePoint (1 - l) k := fun h ↦ by
    obtain ⟨h1, h2⟩ := squareLatticePoint_inj h; omega
  have h02 : squareLatticePoint k l ≠ squareLatticePoint (1 - k) (1 - l) := fun h ↦ by
    obtain ⟨h1, _⟩ := squareLatticePoint_inj h; omega
  have h03 : squareLatticePoint k l ≠ squareLatticePoint l (1 - k) := fun h ↦ by
    obtain ⟨h1, h2⟩ := squareLatticePoint_inj h; omega
  have h12 : squareLatticePoint (1 - l) k ≠ squareLatticePoint (1 - k) (1 - l) := fun h ↦ by
    obtain ⟨h1, h2⟩ := squareLatticePoint_inj h; omega
  have h13 : squareLatticePoint (1 - l) k ≠ squareLatticePoint l (1 - k) := fun h ↦ by
    obtain ⟨h1, _⟩ := squareLatticePoint_inj h; omega
  have h23 : squareLatticePoint (1 - k) (1 - l) ≠ squareLatticePoint l (1 - k) := fun h ↦ by
    obtain ⟨h1, h2⟩ := squareLatticePoint_inj h; omega
  simp [List.nodup_cons, h01, h02, h03, h12, h13, h23]

/-- `rotStep` preserves `squareShellFinset r`. -/
theorem rotStep_mem_squareShellFinset_iff {r : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    rotStep z ∈ squareShellFinset r ↔ z ∈ squareShellFinset r := by
  simp only [mem_squareShellFinset_iff, mem_squareShell_iff, dist_rotStep_deepHole]
  refine ⟨fun ⟨hz, hd⟩ ↦ ⟨?_, hd⟩, fun ⟨hz, hd⟩ ↦ ⟨rotStep_mem_squareLattice hz, hd⟩⟩
  have h4 : rotStep^[3] (rotStep z) = z := by
    simpa [Function.iterate_succ, Function.iterate_zero] using rotStep_iterate_four z
  rw [← h4]
  exact rotStep_mem_squareLattice (rotStep_mem_squareLattice (rotStep_mem_squareLattice hz))

private lemma four_dvd_card_of_step {α : Type*} (f : α → α) (hf4 : ∀ x, f^[4] x = x) :
    ∀ s : Finset α, (∀ x ∈ s, f x ∈ s) →
      (∀ x ∈ s, [x, f x, f^[2] x, f^[3] x].Nodup) → 4 ∣ s.card := by
  classical
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hclosed hnodup
    by_cases hs : s = ∅
    · subst hs; simp
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      let orb : Finset α := {x, f x, f^[2] x, f^[3] x}
      have horb_sub : orb ⊆ s := by
        intro y hy
        simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact hx
        · exact hclosed x hx
        · exact hclosed (f x) (hclosed x hx)
        · exact hclosed (f^[2] x) (hclosed (f x) (hclosed x hx))
      have hinj : Function.Injective f := fun a b hab ↦ by
        have h3 := congrArg f^[3] hab
        rwa [← Function.iterate_succ_apply f 3, ← Function.iterate_succ_apply f 3,
          hf4, hf4] at h3
      have horb_card : orb.card = 4 := by
        have hlist : ([x, f x, f^[2] x, f^[3] x] : List α).toFinset = orb := by
          ext y; simp [orb]
        rw [← hlist, List.toFinset_card_of_nodup (hnodup x hx)]; simp
      have hs'_closed : ∀ y ∈ s \ orb, f y ∈ s \ orb := by
        intro y hy
        rw [Finset.mem_sdiff] at hy ⊢
        refine ⟨hclosed y hy.1, fun hfy ↦ hy.2 ?_⟩
        simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hfy ⊢
        rcases hfy with h | h | h | h
        · have hf4y : f (f^[3] x) = x := by
            simpa [Function.iterate_succ_apply] using hf4 x
          exact Or.inr (Or.inr (Or.inr (hinj (h.trans hf4y.symm))))
        · exact Or.inl (hinj h)
        · exact Or.inr (Or.inl (hinj h))
        · exact Or.inr (Or.inr (Or.inl (hinj h)))
      have hdvd : 4 ∣ (s \ orb).card := ih (s \ orb)
        (Finset.sdiff_ssubset horb_sub ⟨x, by simp [orb]⟩) hs'_closed
        fun y hy ↦ hnodup y (Finset.sdiff_subset hy)
      rw [← Finset.card_sdiff_add_card_eq_card horb_sub, horb_card]
      exact dvd_add hdvd dvd_rfl

/-- Every shell `A_r` has cardinality divisible by `4`. -/
theorem four_dvd_card_squareShellFinset (r : ℝ) : 4 ∣ (squareShellFinset r).card :=
  four_dvd_card_of_step rotStep rotStep_iterate_four (squareShellFinset r)
    (fun _ hz ↦ rotStep_mem_squareShellFinset_iff.mpr hz)
    fun _ hz ↦ rotStep_orbit_nodup (mem_squareShell_iff.mp (mem_squareShellFinset_iff.mp hz)).1

private def coordRot (kl : ℤ × ℤ) : ℤ × ℤ :=
  (1 - kl.2, kl.1)

private lemma coordRot_pow_four (kl : ℤ × ℤ) : coordRot^[4] kl = kl := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, coordRot]
  ext <;> ring

private lemma coordRot_mem_squareShellCoords_iff {r : ℝ} {kl : ℤ × ℤ} :
    coordRot kl ∈ squareShellCoords r ↔ kl ∈ squareShellCoords r := by
  simp only [mem_squareShellCoords_iff, coordRot, ← rotStep_squareLatticePoint]
  rw [dist_rotStep_deepHole]

private lemma sum_squareShellCoords_comp_coordRot {M : Type*} [AddCommMonoid M] (r : ℝ)
    (G : ℤ × ℤ → M) :
    ∑ kl ∈ squareShellCoords r, G (coordRot kl) = ∑ kl ∈ squareShellCoords r, G kl := by
  refine Finset.sum_bij (fun kl _ ↦ coordRot kl)
    (fun kl hkl ↦ coordRot_mem_squareShellCoords_iff.mpr hkl) ?_ ?_ (fun _ _ ↦ rfl)
  · intro a _ b _ hab
    have h3 := congrArg coordRot^[3] hab
    rwa [← Function.iterate_succ_apply coordRot 3, ← Function.iterate_succ_apply coordRot 3,
      coordRot_pow_four, coordRot_pow_four] at h3
  · intro b hb
    refine ⟨coordRot^[3] b, ?_, ?_⟩
    · rw [show coordRot^[3] b = coordRot (coordRot (coordRot b)) from rfl]
      simp only [coordRot_mem_squareShellCoords_iff]
      exact hb
    · rw [← Function.iterate_succ_apply' coordRot 3]
      exact coordRot_pow_four b

/-- Quadruple-orbit identity for sums over the perturbed shell `C_r(g)`. -/
theorem four_mul_sum_perturbedShellFinset {M : Type*} [NonAssocSemiring M]
    (g : SL(2, ℝ)) (r : ℝ) (F : EuclideanSpace ℝ (Fin 2) → M) :
    4 * ∑ δ ∈ perturbedShellFinset g r, F δ =
      ∑ kl ∈ squareShellCoords r,
        (F (latticePointOfMatrix g kl.1 kl.2) +
          F (latticePointOfMatrix g (1 - kl.2) kl.1) +
          F (latticePointOfMatrix g (1 - kl.1) (1 - kl.2)) +
          F (latticePointOfMatrix g kl.2 (1 - kl.1))) := by
  rw [sum_perturbedShellFinset_eq_sum_coords]
  let G : ℤ × ℤ → M := fun kl ↦ F (latticePointOfMatrix g kl.1 kl.2)
  have h1 : ∑ kl ∈ squareShellCoords r, G (coordRot kl) = ∑ kl ∈ squareShellCoords r, G kl :=
    sum_squareShellCoords_comp_coordRot r G
  have h2 : ∑ kl ∈ squareShellCoords r, G (coordRot (coordRot kl)) =
      ∑ kl ∈ squareShellCoords r, G kl := by
    rw [sum_squareShellCoords_comp_coordRot r (fun kl ↦ G (coordRot kl)), h1]
  have h3 : ∑ kl ∈ squareShellCoords r, G (coordRot (coordRot (coordRot kl))) =
      ∑ kl ∈ squareShellCoords r, G kl := by
    rw [sum_squareShellCoords_comp_coordRot r (fun kl ↦ G (coordRot (coordRot kl))), h2]
  have hnsmul : (4 : M) * ∑ kl ∈ squareShellCoords r, G kl =
      4 • ∑ kl ∈ squareShellCoords r, G kl := by
    rw [show (4 : M) = ((4 : ℕ) : M) by norm_num, nsmul_eq_mul]
  rw [hnsmul, show (4 : ℕ) • ∑ kl ∈ squareShellCoords r, G kl =
      ∑ kl ∈ squareShellCoords r, G kl +
        ∑ kl ∈ squareShellCoords r, G (coordRot kl) +
        ∑ kl ∈ squareShellCoords r, G (coordRot (coordRot kl)) +
        ∑ kl ∈ squareShellCoords r, G (coordRot (coordRot (coordRot kl))) by
      rw [h1, h2, h3, show (4 : ℕ) = 1 + 1 + 1 + 1 by rfl, add_nsmul, add_nsmul, add_nsmul,
        one_nsmul]]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun kl _ ↦ ?_
  simp only [G, coordRot, sub_sub_cancel]

/-- Concrete shell benchmark: the minimal shell `r = 1 / √2` consists of the four unit-square
corners `(0, 0), (1, 0), (0, 1), (1, 1)`. -/
theorem squareShellCoords_inv_sqrt_two :
    squareShellCoords (1 / Real.sqrt 2) = {(0, 0), (1, 0), (0, 1), (1, 1)} := by
  ext ⟨k, l⟩
  rw [mem_squareShellCoords_iff, ← sq_eq_sq₀ dist_nonneg (by positivity),
    dist_squareLatticePoint_deepHole_sq]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  have hr : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt two_pos.le]
  rw [hr]
  constructor
  · intro h
    have h4 : (((2 * k - 1 : ℤ) ^ 2 + (2 * l - 1 : ℤ) ^ 2 : ℤ) : ℝ) = ((2 : ℤ) : ℝ) := by
      push_cast; linarith
    have hz : (2 * k - 1) ^ 2 + (2 * l - 1) ^ 2 = 2 := Int.cast_injective h4
    have hk : (2 * k - 1) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (2 * l - 1)]
    have hl : (2 * l - 1) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (2 * k - 1)]
    have hk1 : -1 ≤ 2 * k - 1 ∧ 2 * k - 1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hl1 : -1 ≤ 2 * l - 1 ∧ 2 * l - 1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
      rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;> tauto
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- Cardinality of the minimal shell `A_{1/√2}` is `4`. -/
theorem card_squareShellFinset_inv_sqrt_two :
    (squareShellFinset (1 / Real.sqrt 2)).card = 4 := by
  rw [card_squareShellFinset, squareShellCoords_inv_sqrt_two]
  decide

end

end Papers.arxiv_2212_01929
