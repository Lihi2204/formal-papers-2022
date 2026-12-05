module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ran Gutin, "A visualisation for conveying the dynamics of iterative eigenvalue algorithms over
PSD matrices", arXiv:2204.00383 (2022-03-31), https://arxiv.org/abs/2204.00383. Original paper
copyright (c) 2022 Ran Gutin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2204_00383.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.Topology.Covering.DoubleCover
public import PaperLib.Topology.Covering.Section
public import TauCeti.AlgebraicTopology.NotSimplyConnected

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Topology.Homotopy.Covering

/-!
# Topology of Orthogonal Similarity Orbits of Real Symmetric Matrices

Formalization of the topological structure of the orthogonal similarity orbit
`orthogonalOrbit M = {A | OrthogonallySimilar M A}` (`OrthogonalOrbit M`) of real symmetric
(Hermitian) matrices from `paper2.tex` (Section 5, lines 371–394
and 398–401):

- **Compactness (`isCompact_orthogonalOrbit`, `isClosed_orthogonalOrbit`,
  `instCompactSpaceOrthogonalOrbit`)**: `Matrix.orthogonalGroup (Fin n) ℝ` is closed in
  `Matrix (Fin n) (Fin n) ℝ` and contained in the compact hypercube `[-1, 1]^{n × n}`, hence
  compact; its continuous image `orthogonalOrbit M` under `Q ↦ Qᵀ * M * Q` is compact and closed.
- **Path-connectedness of `SO(n)` (`pathConnectedSpace_specialOrthogonalGroup`)**: For every
  `n : ℕ`, `Matrix.specialOrthogonalGroup (Fin n) ℝ` is path-connected by induction on `n`,
  eliminating the first column onto `Pi.single 0 1` via planar Givens rotations
  `Matrix.givensMatrix` connected to `1` along `t ↦ givensMatrix p q (cos (t * θ)) (sin (t * θ))`
  and reducing to the `(n - 1) × (n - 1)` lower-right block.
- **Connectedness of `OrthogonalOrbit M` (`connectedSpace_orthogonalOrbit`)**: For every real
  Hermitian matrix `M`, conjugating by a diagonal reflection `J = diag(-1, 1, ..., 1)` in the
  eigenbasis produces an orthogonal reflection `R₀` with `det R₀ = -1` and `R₀ᵀ * M * R₀ = M`,
  so `Q ↦ Qᵀ * M * Q` surjects from the connected group `SO(n)` onto `OrthogonalOrbit M`.
- **Non-simple-connectedness and non-contractibility (`not_simplyConnectedSpace_orthogonalOrbit`,
  `not_contractibleSpace_orthogonalOrbit`)**: When a real Hermitian matrix `M` is not a scalar
  multiple of `1`, its largest eigenvalue `λ_max` has multiplicity `1 ≤ m < n`. The orientation
  quotient of orthonormal `m`-frames in the `λ_max`-eigenspace forms a two-sheeted covering map
  (`IsDoubleCover`) over `OrthogonalOrbit M`, locally trivialized via Gram–Schmidt
  orthonormalization of the spectral polynomial projector
  `P(X) = ∏_{μ ≠ λ_max} (λ_max - μ)⁻¹ • (X - μ • 1)`. Rotating in the plane of a
  `λ_max`-eigenvector and a `λ_min`-eigenvector by angle `π t` (`t ∈ [0, 1]`) traces a closed loop
  at `M` whose lift ends on the opposite sheet (`det = -1`), refuting simple connectedness and
  contractibility.

## Main declarations

- **Orbit carrier & compactness**: `orthogonalOrbit`, `orthogonalOrbit_def`,
  `mem_orthogonalOrbit_iff`, `OrthogonalOrbit`, `instNonemptyOrthogonalOrbit`,
  `self_mem_orthogonalOrbit`, `orthogonalOrbit_eq_image`, `isCompact_orthogonalOrbit`,
  `isClosed_orthogonalOrbit`, `instCompactSpaceOrthogonalOrbit`.
- **Connectedness**: `pathConnectedSpace_specialOrthogonalGroup`,
  `connectedSpace_orthogonalOrbit`.
- **Non-simple-connectedness & non-contractibility**:
  `not_simplyConnectedSpace_orthogonalOrbit`, `not_contractibleSpace_orthogonalOrbit`.

## Source correspondence

- `paper2.tex`, Section 5 (lines 371–394, 398–401):
  `connectedSpace_orthogonalOrbit`, `not_simplyConnectedSpace_orthogonalOrbit`,
  `not_contractibleSpace_orthogonalOrbit`.

## Formalization Notes

None.
-/

public section

open scoped Matrix
open Function Set Topology

namespace Papers.arxiv_2204_00383

/-! ### 1. Orthogonal similarity orbit and compactness -/

section OrbitCompact

/-- The orthogonal similarity orbit `{A | OrthogonallySimilar M A}` of a real `n × n` matrix `M`
under conjugation `A = Qᵀ * M * Q` by `Q ∈ O(n)`. -/
def orthogonalOrbit {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A | OrthogonallySimilar M A}

/-- Definitional unfolding of `orthogonalOrbit`. -/
theorem orthogonalOrbit_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    orthogonalOrbit M = {A | OrthogonallySimilar M A} := by
  unfold orthogonalOrbit
  rfl

/-- Membership characterization for `orthogonalOrbit`. -/
@[simp, grind =]
theorem mem_orthogonalOrbit_iff {n : ℕ} {M A : Matrix (Fin n) (Fin n) ℝ} :
    A ∈ orthogonalOrbit M ↔ OrthogonallySimilar M A :=
  Iff.rfl

/-- Subtype carrier of the orthogonal similarity orbit of `M`. -/
abbrev OrthogonalOrbit {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :=
  ↥(orthogonalOrbit M)

/-- The base matrix `M` belongs to its own orthogonal similarity orbit. -/
theorem self_mem_orthogonalOrbit {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M ∈ orthogonalOrbit M :=
  OrthogonallySimilar.refl M

/-- Every orthogonal similarity orbit is nonempty, pointed at `M`. -/
instance instNonemptyOrthogonalOrbit {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Nonempty (OrthogonalOrbit M) :=
  ⟨⟨M, self_mem_orthogonalOrbit M⟩⟩

/-- `orthogonalOrbit M` is the image of `Matrix.orthogonalGroup (Fin n) ℝ` under
`Q ↦ Qᵀ * M * Q`. -/
theorem orthogonalOrbit_eq_image {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    orthogonalOrbit M =
      (fun Q : Matrix (Fin n) (Fin n) ℝ ↦ Qᵀ * M * Q) ''
        (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  ext A
  simp only [mem_orthogonalOrbit_iff, orthogonallySimilar_iff, SetLike.mem_coe, mem_image]
  exact ⟨fun ⟨Q, hQ, hA⟩ ↦ ⟨Q, hQ, hA.symm⟩, fun ⟨Q, hQ, hA⟩ ↦ ⟨Q, hQ, hA.symm⟩⟩

private lemma isClosed_orthogonalGroup (n : ℕ) :
    IsClosed (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  have heq : (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) =
      (fun Q : Matrix (Fin n) (Fin n) ℝ ↦ Q * Qᵀ) ⁻¹' {1} := by
    ext Q; simp [Matrix.mem_orthogonalGroup_iff]
  rw [heq]
  exact isClosed_singleton.preimage (continuous_id.mul continuous_id.matrix_transpose)

private lemma isCompact_orthogonalGroup (n : ℕ) :
    IsCompact (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  let box : Set (Matrix (Fin n) (Fin n) ℝ) :=
    Set.pi Set.univ fun _ : Fin n ↦ Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_orthogonalGroup n) fun Q hQ i _ j _ ↦ ?_
  have hrow : ∑ k : Fin n, Q i k * Q i k = 1 := by
    simpa [Matrix.mul_apply] using
      congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ) i) i
  have hle : Q i j ^ 2 ≤ 1 := by
    calc Q i j ^ 2 = Q i j * Q i j := sq (Q i j)
      _ ≤ ∑ k : Fin n, Q i k * Q i k :=
          Finset.single_le_sum (f := fun k ↦ Q i k * Q i k)
            (fun k _ ↦ mul_self_nonneg (Q i k)) (Finset.mem_univ j)
      _ = 1 := hrow
  rw [Set.mem_Icc]
  refine ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg (Q i j - 1), sq_nonneg (Q i j + 1)]

/-- The orthogonal similarity orbit of any real `n × n` matrix is compact. -/
theorem isCompact_orthogonalOrbit {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    IsCompact (orthogonalOrbit M) := by
  rw [orthogonalOrbit_eq_image]
  exact (isCompact_orthogonalGroup n).image
    ((continuous_id.matrix_transpose.mul continuous_const).mul continuous_id)

/-- The orthogonal similarity orbit of any real `n × n` matrix is closed. -/
theorem isClosed_orthogonalOrbit {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    IsClosed (orthogonalOrbit M) := (isCompact_orthogonalOrbit M).isClosed

/-- `OrthogonalOrbit M` is a compact topological space. -/
instance instCompactSpaceOrthogonalOrbit {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    CompactSpace (OrthogonalOrbit M) := isCompact_iff_compactSpace.mp (isCompact_orthogonalOrbit M)

end OrbitCompact

/-! ### 2. Path-connectedness of `SO(n)` via planar Givens rotations -/

section SpecialOrthogonalPathConnected

private noncomputable def givensRot {n : ℕ} (p q : Fin n) (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.givensMatrix p q (Real.cos θ) (Real.sin θ)

private lemma givensRot_zero {n : ℕ} {p q : Fin n} (hpq : p ≠ q) :
    givensRot p q 0 = 1 := by
  ext i j
  dsimp only [givensRot]
  rw [Matrix.givensMatrix_def]
  simp only [Real.cos_zero, Real.sin_zero, star_trivial, neg_zero, Matrix.of_apply,
    Matrix.one_apply]
  split_ifs <;> simp_all

private lemma givensRot_mem_specialOrthogonalGroup {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (θ : ℝ) :
    givensRot p q θ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  have hcs : ‖Real.cos θ‖ ^ 2 + ‖Real.sin θ‖ ^ 2 = 1 := by
    simp [Real.norm_eq_abs, sq_abs]
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  exact ⟨Matrix.givensMatrix_mem_unitaryGroup hpq hcs, Matrix.det_givensMatrix hpq hcs⟩

private lemma joined_givensRot_one {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (θ : ℝ) :
    Joined (⟨givensRot p q θ, givensRot_mem_specialOrthogonalGroup hpq θ⟩ :
      Matrix.specialOrthogonalGroup (Fin n) ℝ) 1 := by
  refine ⟨⟨⟨fun t : unitInterval ↦ ⟨givensRot p q ((1 - (t : ℝ)) * θ),
      givensRot_mem_specialOrthogonalGroup hpq _⟩, ?_⟩, ?_, ?_⟩⟩
  · refine Continuous.subtype_mk ?_ _
    have hθ : Continuous fun t : unitInterval ↦ (1 - (t : ℝ)) * θ :=
      (continuous_const.sub continuous_subtype_val).mul continuous_const
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp_rw [givensRot, Matrix.givensMatrix_def, Matrix.of_apply]
    split_ifs <;> fun_prop
  · ext i j; simp
  · apply Subtype.ext; change givensRot p q ((1 - (1 : ℝ)) * θ) = 1
    rw [sub_self, zero_mul, givensRot_zero hpq]

private lemma exists_cos_sin_elim (a b : ℝ) :
    ∃ θ : ℝ, Real.cos θ * a + Real.sin θ * b = Real.sqrt (a ^ 2 + b ^ 2) ∧
      -Real.sin θ * a + Real.cos θ * b = 0 := by
  set r := Real.sqrt (a ^ 2 + b ^ 2)
  by_cases hr : r = 0
  · have hab : a ^ 2 + b ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).mp hr
    have ha : a = 0 := by nlinarith [sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a]
    refine ⟨0, ?_, ?_⟩ <;> simp [hr, ha, hb]
  · have hrpos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
    have hrsq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    set c := a / r; set s := b / r
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      dsimp only [c, s]; rw [div_pow, div_pow, ← add_div, ← hrsq, div_self (pow_ne_zero 2 hr)]
    have hc1 : -1 ≤ c := by nlinarith [sq_nonneg s, sq_nonneg (c + 1)]
    have hc2 : c ≤ 1 := by nlinarith [sq_nonneg s, sq_nonneg (c - 1)]
    let θ := if 0 ≤ s then Real.arccos c else -Real.arccos c
    have hcos : Real.cos θ = c := by dsimp only [θ]; split_ifs <;> simp [Real.cos_arccos hc1 hc2]
    have hsin : Real.sin θ = s := by
      dsimp only [θ]; split_ifs with hs
      · rw [Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq hs]
      · rw [Real.sin_neg, Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith,
          Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_not_ge hs), neg_neg]
    refine ⟨θ, ?_, ?_⟩
    · rw [hcos, hsin]; dsimp only [c, s]
      calc a / r * a + b / r * b = r ^ 2 / r := by rw [hrsq]; ring
        _ = r := by rw [sq, mul_div_cancel_right₀ r hr]
    · rw [hcos, hsin]; dsimp only [c, s]; ring

private lemma givensRot_mul_apply_left {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (θ : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    (givensRot p q θ * A) p j = Real.cos θ * A p j + Real.sin θ * A q j := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
  have hrest : ∑ x ∈ (Finset.univ.erase p).erase q, givensRot p q θ p x * A x j = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hx
    dsimp only [givensRot]; rw [Matrix.givensMatrix_def, Matrix.of_apply]; simp [hx.1, hx.2.1]
  rw [hrest, add_zero]; simp [givensRot, hpq]

private lemma givensRot_mul_apply_right {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (θ : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    (givensRot p q θ * A) q j = -Real.sin θ * A p j + Real.cos θ * A q j := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
  have hrest : ∑ x ∈ (Finset.univ.erase p).erase q, givensRot p q θ q x * A x j = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hx
    dsimp only [givensRot]; rw [Matrix.givensMatrix_def, Matrix.of_apply]
    simp [hx.1, hx.2.1, hpq.symm]
  rw [hrest, add_zero]; simp [givensRot, hpq]

private lemma givensRot_mul_apply_of_ne {n : ℕ} {p q i : Fin n} (hip : i ≠ p) (hiq : i ≠ q)
    (θ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    (givensRot p q θ * A) i j = A i j := by
  rw [Matrix.mul_apply]
  refine (Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun h ↦ (h (Finset.mem_univ i)).elim)).trans ?_
  · rw [givensRot, Matrix.givensMatrix_apply_of_ne_row hip hiq,
      ite_eq_right_iff.mpr fun h ↦ (hki h.symm).elim, zero_mul]
  · rw [givensRot, Matrix.givensMatrix_apply_of_ne_row hip hiq,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, one_mul]

private def liftSO {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ B i' j') j) i

@[simp]
private lemma liftSO_zero_zero {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    liftSO B 0 0 = 1 :=
  rfl

@[simp]
private lemma liftSO_zero_succ {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (j : Fin (m + 1)) : liftSO B 0 j.succ = 0 :=
  rfl

@[simp]
private lemma liftSO_succ_zero {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (i : Fin (m + 1)) : liftSO B i.succ 0 = 0 :=
  rfl

@[simp]
private lemma liftSO_succ_succ {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (i j : Fin (m + 1)) : liftSO B i.succ j.succ = B i j :=
  rfl

private lemma liftSO_one {m : ℕ} :
    liftSO (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp
  · simp [(Fin.succ_ne_zero j').symm]
  · simp [Fin.succ_ne_zero i']
  · simp [Matrix.one_apply]

private lemma liftSO_mem_specialOrthogonalGroup {m : ℕ}
    {B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hB : B ∈ Matrix.specialOrthogonalGroup (Fin (m + 1)) ℝ) :
    liftSO B ∈ Matrix.specialOrthogonalGroup (Fin (m + 2)) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hB ⊢
  refine ⟨(Matrix.mem_orthogonalGroup_iff (Fin (m + 2)) ℝ).mpr ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp
    · simp [(Fin.succ_ne_zero j').symm]
    · simp [Fin.succ_ne_zero i']
    · have hrow := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin (m + 1)) ℝ).mp hB.1)
        i') j'
      simpa [Matrix.mul_apply, Matrix.one_apply] using hrow
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hsub : (liftSO B).submatrix Fin.succ Fin.succ = B := by ext i j; rfl
    simp only [Fin.val_zero, pow_zero, one_mul, liftSO_zero_zero, Fin.succAbove_zero, hsub,
      liftSO_zero_succ, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, hB.2]

private lemma continuous_liftSO {m : ℕ} :
    Continuous (liftSO : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ →
      Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_apply j').comp ((continuous_apply i').comp continuous_id)

private lemma exists_elim_col0 {m : ℕ} (Q : Matrix.specialOrthogonalGroup (Fin (m + 2)) ℝ)
    (k : ℕ) (hk : k ≤ m + 1) :
    ∃ G : Matrix.specialOrthogonalGroup (Fin (m + 2)) ℝ,
      Joined G 1 ∧
        (1 ≤ k → 0 ≤ (G.1 * Q.1) 0 0) ∧
        ∀ i : Fin (m + 2), 0 < (i : ℕ) → (i : ℕ) ≤ k → (G.1 * Q.1) i 0 = 0 := by
  induction k with
  | zero =>
    refine ⟨1, Joined.refl 1, fun h1 ↦ by omega, fun i hi0 hik ↦ by omega⟩
  | succ k ih =>
    obtain ⟨G, hG_join, _, hG_zero⟩ := ih (by omega)
    let q : Fin (m + 2) := ⟨k + 1, by omega⟩
    have h0q : (0 : Fin (m + 2)) ≠ q := Fin.ne_of_val_ne (by simp [q])
    obtain ⟨θ, hθ_pos, hθ_zero⟩ := exists_cos_sin_elim ((G.1 * Q.1) 0 0) ((G.1 * Q.1) q 0)
    let R : Matrix.specialOrthogonalGroup (Fin (m + 2)) ℝ :=
      ⟨givensRot 0 q θ, givensRot_mem_specialOrthogonalGroup h0q θ⟩
    refine ⟨R * G, ?_, fun _ ↦ ?_, fun i hi0 hik ↦ ?_⟩
    · simpa only [mul_one] using (joined_givensRot_one h0q θ).mul hG_join
    · rw [Submonoid.coe_mul, Matrix.mul_assoc]
      change 0 ≤ (givensRot 0 q θ * (G.1 * Q.1)) 0 0
      rw [givensRot_mul_apply_left h0q, hθ_pos]
      exact Real.sqrt_nonneg _
    · rw [Submonoid.coe_mul, Matrix.mul_assoc]
      change (givensRot 0 q θ * (G.1 * Q.1)) i 0 = 0
      by_cases hiq : i = q
      · subst hiq
        rw [givensRot_mul_apply_right h0q, hθ_zero]
      · have hi0' : i ≠ 0 := Fin.ne_of_val_ne hi0.ne'
        rw [givensRot_mul_apply_of_ne hi0' hiq]
        refine hG_zero i hi0 ?_
        have hval : (i : ℕ) ≠ k + 1 := fun h ↦ hiq (by ext; exact h)
        omega

/-- For every `n : ℕ`, the special orthogonal group `SO(n)` is path-connected. -/
theorem pathConnectedSpace_specialOrthogonalGroup (n : ℕ) :
    PathConnectedSpace (Matrix.specialOrthogonalGroup (Fin n) ℝ) := by
  induction n with
  | zero =>
    have hsub : Subsingleton (Matrix.specialOrthogonalGroup (Fin 0) ℝ) :=
      ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    exact ⟨⟨1, OneMemClass.one_mem _⟩, fun a b ↦ hsub.elim a b ▸ Joined.refl a⟩
  | succ n ih =>
    cases n with
    | zero =>
      have hsub : Subsingleton (Matrix.specialOrthogonalGroup (Fin 1) ℝ) := by
        refine ⟨fun a b ↦ Subtype.ext ?_⟩
        ext i j
        fin_cases i; fin_cases j
        have ha : a.1 0 0 = 1 := by simpa [Matrix.det_fin_one] using a.2.2
        have hb : b.1 0 0 = 1 := by simpa [Matrix.det_fin_one] using b.2.2
        change a.1 0 0 = b.1 0 0
        rw [ha, hb]
      exact ⟨⟨1, OneMemClass.one_mem _⟩, fun a b ↦ hsub.elim a b ▸ Joined.refl a⟩
    | succ m =>
      have : PathConnectedSpace (Matrix.specialOrthogonalGroup (Fin (m + 1)) ℝ) := ih
      refine ⟨⟨1, OneMemClass.one_mem _⟩, fun Q₁ Q₂ ↦ ?_⟩
      suffices h1 : ∀ Q : Matrix.specialOrthogonalGroup (Fin (m + 2)) ℝ, Joined Q 1 from
        (h1 Q₁).trans (h1 Q₂).symm
      intro Q
      obtain ⟨G, hG_join, h00_nonneg, hcol0⟩ := exists_elim_col0 Q (m + 1) le_rfl
      let A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := (G * Q).1
      have hA_orth : A ∈ Matrix.orthogonalGroup (Fin (m + 2)) ℝ := (G * Q).2.1
      have hcol0' : ∀ i : Fin (m + 2), i ≠ 0 → A i 0 = 0 := fun i hi0 ↦
        hcol0 i (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi0)) (Nat.lt_succ_iff.mp i.2)
      have hA00_sq : A 0 0 ^ 2 = 1 := by
        have h00 := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin (m + 2)) ℝ).mp
          hA_orth) 0) 0
        rw [Matrix.mul_apply, Matrix.one_apply_eq,
          Finset.sum_eq_single (0 : Fin (m + 2))
            (fun i _ hi0 ↦ by simp [hcol0' i hi0])
            (fun h ↦ (h (Finset.mem_univ 0)).elim)] at h00
        simpa [sq] using h00
      have hA00 : A 0 0 = 1 := by
        have hpos : 0 ≤ A 0 0 := h00_nonneg (Nat.le_add_left 1 m)
        nlinarith [sq_nonneg (A 0 0 - 1)]
      have hrow0 : ∀ j : Fin (m + 2), j ≠ 0 → A 0 j = 0 := by
        have h00 := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin (m + 2)) ℝ).mp
          hA_orth) 0) 0
        rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_succ] at h00
        simp only [Matrix.transpose_apply, hA00, mul_one] at h00
        have hsum0 : ∑ i : Fin (m + 1), A 0 i.succ ^ 2 = 0 := by
          have : ∑ i : Fin (m + 1), A 0 i.succ * A 0 i.succ = 0 := by linarith
          simpa [sq] using this
        have hsucc0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (A 0 i.succ))).mp hsum0
        intro j hj0
        obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj0
        exact sq_eq_zero_iff.mp (hsucc0 j' (Finset.mem_univ j'))
      let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := A.submatrix Fin.succ Fin.succ
      have hB_mem : B ∈ Matrix.specialOrthogonalGroup (Fin (m + 1)) ℝ := by
        rw [Matrix.mem_specialOrthogonalGroup_iff]
        refine ⟨(Matrix.mem_orthogonalGroup_iff (Fin (m + 1)) ℝ).mpr ?_, ?_⟩
        · ext i' j'
          have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin (m + 2)) ℝ).mp
            hA_orth) i'.succ) j'.succ
          rw [Matrix.mul_apply, Fin.sum_univ_succ] at h
          simpa [B, Matrix.mul_apply, hcol0' i'.succ (Fin.succ_ne_zero i'),
            Matrix.one_apply] using h
        · have hdet := (G * Q).2.2
          change A.det = 1 at hdet
          rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ] at hdet
          have htail : ∑ i : Fin (m + 1),
              (-1 : ℝ) ^ ((i : ℕ) + 1) * A 0 i.succ *
                (A.submatrix Fin.succ i.succ.succAbove).det = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by simp [hrow0 i.succ (Fin.succ_ne_zero i)]
          have hsub : A.submatrix Fin.succ Fin.succ = B := rfl
          simp only [Fin.val_zero, pow_zero, one_mul, hA00, Fin.succAbove_zero, hsub, Fin.val_succ,
            htail, add_zero] at hdet
          exact hdet
      have hA_eq : G * Q = ⟨liftSO B, liftSO_mem_specialOrthogonalGroup hB_mem⟩ := by
        apply Subtype.ext
        change A = liftSO B
        ext i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
        · simp [hA00]
        · simp [hrow0 j'.succ (Fin.succ_ne_zero j')]
        · simp [hcol0' i'.succ (Fin.succ_ne_zero i')]
        · simp [B]
      obtain ⟨γ⟩ := PathConnectedSpace.joined
        (⟨B, hB_mem⟩ : Matrix.specialOrthogonalGroup (Fin (m + 1)) ℝ) 1
      have hGQ_join : Joined (G * Q) 1 := by
        rw [hA_eq]
        refine ⟨⟨⟨fun t ↦ ⟨liftSO (γ t).1, liftSO_mem_specialOrthogonalGroup (γ t).2⟩,
          (continuous_liftSO.comp (continuous_subtype_val.comp γ.continuous)).subtype_mk _⟩,
          Subtype.ext (congrArg (fun X : Matrix.specialOrthogonalGroup (Fin (m + 1)) ℝ ↦
            liftSO X.1) γ.source),
          Subtype.ext ((congrArg (fun X : Matrix.specialOrthogonalGroup (Fin (m + 1)) ℝ ↦
            liftSO X.1) γ.target).trans liftSO_one)⟩⟩
      have hGQ_from_Q : Joined (G * Q) Q := by
        simpa only [one_mul] using hG_join.mul (Joined.refl Q)
      exact hGQ_from_Q.symm.trans hGQ_join

end SpecialOrthogonalPathConnected

/-! ### 3. Connectedness of the orthogonal similarity orbit -/

section OrbitConnected

private lemma orthogonalGroup_det_sq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Q.det ^ 2 = 1 := by
  calc
    Q.det ^ 2 = Qᵀ.det * Q.det := by rw [Matrix.det_transpose, sq]
    _ = (Qᵀ * Q).det := (Matrix.det_mul Qᵀ Q).symm
    _ = 1 := by rw [(Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ, Matrix.det_one]

/-- The orthogonal similarity orbit of any real symmetric (Hermitian) matrix is connected. -/
theorem connectedSpace_orthogonalOrbit {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : ConnectedSpace (OrthogonalOrbit M) := by
  cases n with
  | zero =>
    have hsub : Subsingleton (OrthogonalOrbit M) :=
      ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    exact
      { isPreconnected_univ := fun U V _ _ _ hneU hneV ↦ by
          obtain ⟨x, hx⟩ := hneU
          obtain ⟨y, hy⟩ := hneV
          exact ⟨x, Set.mem_univ x, hx.2, hsub.elim x y ▸ hy.2⟩
        toNonempty := instNonemptyOrthogonalOrbit M }
  | succ m =>
    have : PathConnectedSpace (Matrix.specialOrthogonalGroup (Fin (m + 1)) ℝ) :=
      pathConnectedSpace_specialOrthogonalGroup (m + 1)
    let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := hM.eigenvectorUnitary
    have hU : U ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff, ← Matrix.conjTranspose_eq_transpose_of_trivial,
        ← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.2
    have hU' : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (m + 1)) ℝ).mp hU
    have hM_spec : M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hM.spectral_theorem
    let J : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.diagonal fun i : Fin (m + 1) ↦ if i = 0 then (-1 : ℝ) else 1
    have hJ : J ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [J]; split_ifs <;> ring
      · simp [J, hij]
    have hJ_det : J.det = -1 := by
      rw [Matrix.det_diagonal, Fin.prod_univ_succ]
      simp
    let R₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := U * J * Uᵀ
    have hR₀ : R₀ ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ :=
      Submonoid.mul_mem _ (Submonoid.mul_mem _ hU hJ)
        ((Matrix.mem_orthogonalGroup_iff (Fin (m + 1)) ℝ).mpr (by simpa using hU'))
    have hR₀_det : R₀.det = -1 := by
      calc
        R₀.det = U.det * J.det * Uᵀ.det := by simp [R₀, Matrix.det_mul]
        _ = (U.det ^ 2) * (-1) := by rw [Matrix.det_transpose, hJ_det]; ring
        _ = -1 := by rw [orthogonalGroup_det_sq hU]; ring
    have hR₀_conj : R₀ᵀ * M * R₀ = M := by
      have hJ_diag : Jᵀ * Matrix.diagonal hM.eigenvalues * J = Matrix.diagonal hM.eigenvalues := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [J]; split_ifs <;> ring
        · simp [J, hij]
      calc
        R₀ᵀ * M * R₀ = U * Jᵀ * (Uᵀ * U) * Matrix.diagonal hM.eigenvalues * (Uᵀ * U) * J * Uᵀ := by
          simp [R₀, hM_spec, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = U * (Jᵀ * Matrix.diagonal hM.eigenvalues * J) * Uᵀ := by
          rw [hU', Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
        _ = M := by rw [hJ_diag, ← hM_spec]
    let φ : Matrix.specialOrthogonalGroup (Fin (m + 1)) ℝ → OrthogonalOrbit M :=
      fun Q ↦ ⟨Q.1ᵀ * M * Q.1, orthogonallySimilar_iff.mpr ⟨Q.1, Q.2.1, rfl⟩⟩
    have hφ_cont : Continuous φ :=
      (((continuous_subtype_val.matrix_transpose.mul continuous_const).mul
        continuous_subtype_val).subtype_mk _)
    have hφ_surj : Function.Surjective φ := by
      rintro ⟨_, hsim⟩
      obtain ⟨Q, hQ, rfl⟩ := orthogonallySimilar_iff.mp hsim
      have hdet_sq := orthogonalGroup_det_sq hQ
      rcases sq_eq_one_iff.mp hdet_sq with hdet1 | hdetm1
      · exact ⟨⟨Q, ⟨hQ, hdet1⟩⟩, rfl⟩
      · refine ⟨⟨R₀ * Q, ?_⟩, ?_⟩
        · rw [Matrix.mem_specialOrthogonalGroup_iff]
          refine ⟨Submonoid.mul_mem _ hR₀ hQ, ?_⟩
          rw [Matrix.det_mul, hR₀_det, hdetm1]; ring
        · apply Subtype.ext
          change (R₀ * Q)ᵀ * M * (R₀ * Q) = Qᵀ * M * Q
          calc
            (R₀ * Q)ᵀ * M * (R₀ * Q) = Qᵀ * (R₀ᵀ * M * R₀) * Q := by
              rw [Matrix.transpose_mul]
              simp only [Matrix.mul_assoc]
            _ = Qᵀ * M * Q := by rw [hR₀_conj]
    exact hφ_surj.connectedSpace hφ_cont

end OrbitConnected

/-! ### 4. Top-eigenframe double cover and non-simple-connectedness -/

section NonSimplyConnected

private noncomputable def euclidNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ r : Fin n, v r ^ 2)

private lemma euclidNorm_sq {n : ℕ} (v : Fin n → ℝ) :
    euclidNorm v ^ 2 = ∑ r : Fin n, v r ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma euclidNorm_ne_zero_of_ne_zero {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) :
    euclidNorm v ≠ 0 := by
  intro h0
  have hsum : ∑ r : Fin n, v r ^ 2 = 0 := by
    rw [← euclidNorm_sq v, h0, sq, zero_mul]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ sq_nonneg (v r))).mp hsum
  apply hv
  ext r
  exact sq_eq_zero_iff.mp (hall r (Finset.mem_univ r))

private noncomputable def gsVec {n m : ℕ} (Y : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) : Fin n → ℝ :=
  if hk : k < m then
    (fun r ↦ Y r ⟨k, hk⟩) -
      ∑ j ∈ Finset.attach (Finset.range k),
        (∑ r : Fin n, ((euclidNorm (gsVec Y j.1))⁻¹ • gsVec Y j.1) r * Y r ⟨k, hk⟩) •
          ((euclidNorm (gsVec Y j.1))⁻¹ • gsVec Y j.1)
  else 0
termination_by k
decreasing_by
  all_goals exact Finset.mem_range.mp j.2

private noncomputable def gsUnit {n m : ℕ} (Y : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) : Fin n → ℝ :=
  (euclidNorm (gsVec Y k))⁻¹ • gsVec Y k

private lemma gsVec_eq {n m : ℕ} (Y : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (hk : k < m) :
    gsVec Y k = (fun r ↦ Y r ⟨k, hk⟩) -
      ∑ j ∈ Finset.range k, (∑ r : Fin n, gsUnit Y j r * Y r ⟨k, hk⟩) • gsUnit Y j := by
  rw [gsVec]
  simp only [hk, ↓reduceDIte, gsUnit]
  congr 1
  exact Finset.sum_attach (Finset.range k)
    fun j ↦ (∑ r : Fin n, ((euclidNorm (gsVec Y j))⁻¹ • gsVec Y j) r * Y r ⟨k, hk⟩) •
      ((euclidNorm (gsVec Y j))⁻¹ • gsVec Y j)

private lemma gsUnit_eq {n m : ℕ} (Y : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) :
    gsUnit Y k = (euclidNorm (gsVec Y k))⁻¹ • gsVec Y k :=
  rfl

private lemma gsVec_eq_linear_comb {n m : ℕ} (Y : Matrix (Fin n) (Fin m) ℝ)
    (hlin : ∀ c : Fin m → ℝ, Y.mulVec c = 0 → c = 0) :
    ∀ k : ℕ, (hk : k < m) →
      (∃ c : Fin m → ℝ, c ⟨k, hk⟩ = 1 ∧ (∀ j : Fin m, k < (j : ℕ) → c j = 0) ∧
        gsVec Y k = Y.mulVec c) ∧
      gsVec Y k ≠ 0 ∧
      (∑ r : Fin n, gsUnit Y k r ^ 2 = 1) ∧
      (∀ j : ℕ, j < k → ∑ r : Fin n, gsUnit Y j r * gsUnit Y k r = 0) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have hspan_u : ∀ j : ℕ, (hj : j < k) →
        ∃ d : Fin m → ℝ, (∀ l : Fin m, j < (l : ℕ) → d l = 0) ∧ gsUnit Y j = Y.mulVec d := by
      intro j hj
      obtain ⟨⟨c, _, hc_hi, hc_eq⟩, _, _, _⟩ := ih j hj (by omega)
      refine ⟨(euclidNorm (gsVec Y j))⁻¹ • c, fun l hl ↦ by simp [hc_hi l hl], ?_⟩
      rw [gsUnit_eq, hc_eq, Matrix.mulVec_smul]
    have hex_c : ∃ c : Fin m → ℝ, c ⟨k, hk⟩ = 1 ∧ (∀ j : Fin m, k < (j : ℕ) → c j = 0) ∧
        gsVec Y k = Y.mulVec c := by
      choose d hd_hi hd_eq using hspan_u
      let c : Fin m → ℝ := Pi.single ⟨k, hk⟩ 1 -
        ∑ j ∈ Finset.attach (Finset.range k),
          (∑ r : Fin n, gsUnit Y j.1 r * Y r ⟨k, hk⟩) • d j.1 (Finset.mem_range.mp j.2)
      refine ⟨c, ?_, ?_, ?_⟩
      · simp only [c, Pi.sub_apply, Pi.single_eq_same, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        have hsum0 : ∑ j ∈ Finset.attach (Finset.range k),
            (∑ r : Fin n, gsUnit Y j.1 r * Y r ⟨k, hk⟩) *
              d j.1 (Finset.mem_range.mp j.2) ⟨k, hk⟩ = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            have hjlt : j.1 < k := Finset.mem_range.mp j.2
            rw [hd_hi j.1 hjlt ⟨k, hk⟩ hjlt, mul_zero]
        linarith
      · intro l hl
        have hne_lk : l ≠ ⟨k, hk⟩ := fun h ↦ by subst h; simp at hl
        have hsum0 : ∑ j ∈ Finset.attach (Finset.range k),
            (∑ r : Fin n, gsUnit Y j.1 r * Y r ⟨k, hk⟩) *
              d j.1 (Finset.mem_range.mp j.2) l = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            have hjk : j.1 < k := Finset.mem_range.mp j.2
            have hjlt : j.1 < (l : ℕ) := by omega
            rw [hd_hi j.1 hjk l hjlt, mul_zero]
        simp only [c, Pi.sub_apply, Pi.single_eq_of_ne hne_lk, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, hsum0, sub_zero]
      · rw [gsVec_eq Y k hk]
        ext r
        have hcol1 : (Y.mulVec (Pi.single ⟨k, hk⟩ (1 : ℝ))) r = Y r ⟨k, hk⟩ := by
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        dsimp only [c]
        rw [Pi.sub_apply, Matrix.mulVec_sub, Pi.sub_apply, hcol1,
          ← Finset.sum_attach (Finset.range k)]
        congr 1
        simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← hd_eq j.1 (Finset.mem_range.mp j.2)]
    obtain ⟨c, hck, hc_hi, hc_eq⟩ := hex_c
    have hv_ne : gsVec Y k ≠ 0 := by
      intro hv0
      rw [hc_eq] at hv0
      have hc0 := congrFun (hlin c hv0) ⟨k, hk⟩
      rw [hck] at hc0
      exact one_ne_zero hc0
    have hnorm_ne : euclidNorm (gsVec Y k) ≠ 0 := euclidNorm_ne_zero_of_ne_zero hv_ne
    have hu_norm : ∑ r : Fin n, gsUnit Y k r ^ 2 = 1 := by
      rw [gsUnit_eq]
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
      rw [← Finset.mul_sum, ← euclidNorm_sq, ← mul_pow, inv_mul_cancel₀ hnorm_ne, one_pow]
    have hu_orth : ∀ j : ℕ, j < k → ∑ r : Fin n, gsUnit Y j r * gsUnit Y k r = 0 := by
      intro j hj
      obtain ⟨_, _, hju_norm, hju_orth⟩ := ih j hj (by omega)
      have hv_orth : ∑ r : Fin n, gsUnit Y j r * gsVec Y k r = 0 := by
        rw [gsVec_eq Y k hk]
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
          Finset.mul_sum, Finset.sum_sub_distrib]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range k)]
        have harg : ∀ x : ℕ,
            (∑ r : Fin n, gsUnit Y j r * ((∑ r' : Fin n, gsUnit Y x r' * Y r' ⟨k, hk⟩) *
              gsUnit Y x r)) =
            (∑ r' : Fin n, gsUnit Y x r' * Y r' ⟨k, hk⟩) *
              (∑ r : Fin n, gsUnit Y j r * gsUnit Y x r) := fun x ↦ by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
        simp_rw [harg]
        have hdiag : ∑ x ∈ Finset.range k,
            (∑ r' : Fin n, gsUnit Y x r' * Y r' ⟨k, hk⟩) *
              (∑ r : Fin n, gsUnit Y j r * gsUnit Y x r) =
            ∑ r : Fin n, gsUnit Y j r * Y r ⟨k, hk⟩ := by
          refine (Finset.sum_eq_single
            (f := fun x ↦ (∑ r' : Fin n, gsUnit Y x r' * Y r' ⟨k, hk⟩) *
              (∑ r : Fin n, gsUnit Y j r * gsUnit Y x r)) j
            (fun x hx hxj ↦ ?_) (fun h ↦ (h (Finset.mem_range.mpr hj)).elim)).trans ?_
          · have h0 : ∑ r : Fin n, gsUnit Y j r * gsUnit Y x r = 0 := by
              rcases lt_trichotomy j x with hlt | rfl | hgt
              · exact (ih x (Finset.mem_range.mp hx)
                  (Nat.lt_trans (Finset.mem_range.mp hx) hk)).2.2.2 j hlt
              · exact (hxj rfl).elim
              · simpa [mul_comm] using hju_orth x hgt
            rw [h0, mul_zero]
          · have hsq : ∑ r : Fin n, gsUnit Y j r * gsUnit Y j r = 1 := by
              simpa [sq] using hju_norm
            rw [hsq, mul_one]
        linarith [hdiag]
      rw [gsUnit_eq]
      calc
        ∑ r : Fin n, gsUnit Y j r * ((euclidNorm (gsVec Y k))⁻¹ • gsVec Y k) r =
          (euclidNorm (gsVec Y k))⁻¹ * ∑ r : Fin n, gsUnit Y j r * gsVec Y k r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by simp [smul_eq_mul]; ring
        _ = 0 := by rw [hv_orth, mul_zero]
    exact ⟨⟨c, hck, hc_hi, hc_eq⟩, hv_ne, hu_norm, hu_orth⟩

private lemma gsUnit_eig {n m : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} {Y : Matrix (Fin n) (Fin m) ℝ}
    {lam : ℝ} (hY : X * Y = lam • Y) (k : ℕ) (hk : k < m) :
    X.mulVec (gsUnit Y k) = lam • gsUnit Y k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hcol : X.mulVec (fun r ↦ Y r ⟨k, hk⟩) = lam • (fun r ↦ Y r ⟨k, hk⟩) := by
      ext r
      have h := congrFun (congrFun hY r) ⟨k, hk⟩
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h
    have hv_eig : X.mulVec (gsVec Y k) = lam • gsVec Y k := by
      rw [gsVec_eq Y k hk, Matrix.mulVec_sub, hcol, Matrix.mulVec_sum, smul_sub, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < k := Finset.mem_range.mp hj
      rw [Matrix.mulVec_smul, ih j hjlt (by omega), smul_comm]
    rw [gsUnit_eq, Matrix.mulVec_smul, hv_eig, smul_comm]

private lemma continuousOn_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} {U : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_gsUnit {α : Type*} [TopologicalSpace α] {n m : ℕ}
    {Y : α → Matrix (Fin n) (Fin m) ℝ} (hY_cont : Continuous Y)
    {U : Set α} (hU_lin : ∀ x ∈ U, ∀ c : Fin m → ℝ, (Y x).mulVec c = 0 → c = 0) :
    ∀ k : ℕ, k < m → ContinuousOn (fun x ↦ gsUnit (Y x) k) U := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    let jk : Fin m := ⟨k, hk⟩
    have hv_def : (fun x ↦ gsVec (Y x) k) = fun x ↦ (fun r ↦ Y x r jk) -
        ∑ j ∈ Finset.range k,
          (∑ r : Fin n, gsUnit (Y x) j r * Y x r jk) • gsUnit (Y x) j := by
      ext x
      rw [gsVec_eq (Y x) k hk]
    have hv_cont : ContinuousOn (fun x ↦ gsVec (Y x) k) U := by
      rw [hv_def]
      refine ContinuousOn.sub ?_ ?_
      · rw [continuousOn_pi]
        intro r
        exact ((continuous_apply jk).comp ((continuous_apply r).comp hY_cont)).continuousOn
      · rw [continuousOn_pi]
        intro r
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine continuousOn_sum_finset _ fun j hj ↦ ?_
        have hjlt : j < k := Finset.mem_range.mp hj
        have hj_cont := ih j hjlt (by omega)
        refine ContinuousOn.mul (continuousOn_sum_finset _ fun r' _ ↦ ?_)
          ((continuous_apply r).comp_continuousOn hj_cont)
        exact ((continuous_apply r').comp_continuousOn hj_cont).mul
          ((continuous_apply jk).comp ((continuous_apply r').comp hY_cont)).continuousOn
    have hnorm_cont : ContinuousOn (fun x ↦ euclidNorm (gsVec (Y x) k)) U :=
      (continuousOn_sum_finset _ fun r _ ↦
        ((continuous_apply r).comp_continuousOn hv_cont).pow 2).sqrt
    have hnorm_ne : ∀ x ∈ U, euclidNorm (gsVec (Y x) k) ≠ 0 := fun x hx ↦
      euclidNorm_ne_zero_of_ne_zero (gsVec_eq_linear_comb (Y x) (hU_lin x hx) k hk).2.1
    rw [show (fun x ↦ gsUnit (Y x) k) = fun x ↦ (euclidNorm (gsVec (Y x) k))⁻¹ • gsVec (Y x) k
      from rfl]
    exact (hnorm_cont.inv₀ hnorm_ne).smul hv_cont

private noncomputable def specProj {n : ℕ} (lamMax : ℝ) (μList : List ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (μList.map fun μ ↦ (lamMax - μ)⁻¹ • (X - μ • 1)).prod

private lemma continuous_specProj {n : ℕ} (lamMax : ℝ) (μList : List ℝ) :
    Continuous (specProj lamMax μList : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  induction μList with
  | nil => exact continuous_const
  | cons a l ih =>
    change Continuous fun X : Matrix (Fin n) (Fin n) ℝ ↦
      ((lamMax - a)⁻¹ • (X - a • 1)) * specProj lamMax l X
    exact ((continuous_const (y := (lamMax - a)⁻¹)).smul
      (continuous_id.sub continuous_const)).mul ih

private lemma list_prod_conj_orthogonal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (l : List ℝ)
    (f : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    (l.map fun μ ↦ Qᵀ * f μ * Q).prod = Qᵀ * (l.map f).prod * Q := by
  have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.mul_one]
    exact ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ).symm
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    calc Qᵀ * f a * Q * (Qᵀ * (l.map f).prod * Q) =
          Qᵀ * f a * (Q * Qᵀ) * (l.map f).prod * Q := by simp only [Matrix.mul_assoc]
      _ = Qᵀ * (f a * (l.map f).prod) * Q := by
        rw [hQQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma list_prod_conj_orthogonal_right {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (l : List ℝ)
    (f : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    (l.map fun μ ↦ U * f μ * Uᵀ).prod = U * (l.map f).prod * Uᵀ := by
  have hUt : Uᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr
      (by simpa using (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU)
  simpa only [Matrix.transpose_transpose] using list_prod_conj_orthogonal hUt l f

private lemma list_prod_diagonal {n : ℕ} (l : List ℝ) (g : ℝ → Fin n → ℝ) :
    (l.map fun μ ↦ Matrix.diagonal (g μ)).prod =
      Matrix.diagonal fun i : Fin n ↦ (l.map fun μ ↦ g μ i).prod := by
  induction l with
  | nil => ext i j; by_cases hij : i = j <;> simp [hij]
  | cons a l ih => simp only [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal]

private lemma specProj_conj {n : ℕ} (lamMax : ℝ) (μList : List ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    specProj lamMax μList (Qᵀ * X * Q) = Qᵀ * specProj lamMax μList X * Q := by
  have hterm : ∀ μ : ℝ,
      (lamMax - μ)⁻¹ • (Qᵀ * X * Q - μ • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        Qᵀ * ((lamMax - μ)⁻¹ • (X - μ • 1)) * Q := fun μ ↦ by
    have hid : Qᵀ * (μ • (1 : Matrix (Fin n) (Fin n) ℝ)) * Q = μ • 1 := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ]
    have hsub : Qᵀ * X * Q - μ • (1 : Matrix (Fin n) (Fin n) ℝ) = Qᵀ * (X - μ • 1) * Q := by
      calc Qᵀ * X * Q - μ • (1 : Matrix (Fin n) (Fin n) ℝ) =
            Qᵀ * X * Q - Qᵀ * (μ • (1 : Matrix (Fin n) (Fin n) ℝ)) * Q := by conv_lhs => rw [← hid]
        _ = Qᵀ * (X - μ • 1) * Q := by simp only [Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub]; simp only [Matrix.smul_mul, Matrix.mul_smul]
  dsimp only [specProj]
  rw [List.map_congr_left fun μ _ ↦ hterm μ]
  exact list_prod_conj_orthogonal hQ μList fun μ ↦ (lamMax - μ)⁻¹ • (X - μ • 1)

private lemma specProj_mul_of_eig {n m : ℕ} (lamMax : ℝ) (μList : List ℝ)
    (hμ : ∀ μ ∈ μList, μ ≠ lamMax) {X : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (hXB : X * B = lamMax • B) :
    specProj lamMax μList X * B = B := by
  dsimp only [specProj]
  induction μList with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc]
    rw [ih fun μ hμ' ↦ hμ μ (List.mem_cons_of_mem a hμ'),
      Matrix.smul_mul, Matrix.sub_mul, hXB, Matrix.smul_mul, Matrix.one_mul,
      ← sub_smul, smul_smul,
      inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm (hμ a List.mem_cons_self))),
      one_smul]

private lemma continuous_matrix_hmul {l m n : ℕ} {α : Type*} [TopologicalSpace α]
    {f : α → Matrix (Fin l) (Fin m) ℝ} {g : α → Matrix (Fin m) (Fin n) ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x ↦ f x * g x := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact continuousOn_univ.mp <| continuousOn_sum_finset _ fun k _ ↦
    (((continuous_apply k).comp ((continuous_apply i).comp hf)).mul
      ((continuous_apply j).comp ((continuous_apply k).comp hg))).continuousOn

/-- For any real symmetric (Hermitian) matrix `M` that is not a scalar multiple of the identity,
its orthogonal similarity orbit `OrthogonalOrbit M` is not simply connected. -/
theorem not_simplyConnectedSpace_orthogonalOrbit {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (hnonscalar : ∀ c : ℝ, M ≠ c • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ¬ SimplyConnectedSpace (OrthogonalOrbit M) := by
  intro hSC
  have hn2 : 2 ≤ n := by
    by_contra hn
    push Not at hn
    interval_cases n
    · exact hnonscalar 0 (Subsingleton.elim _ _)
    · refine hnonscalar (M 0 0) ?_
      ext i j; fin_cases i; fin_cases j; simp
  have hfin_ne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let ev : Fin n → ℝ := hM.eigenvalues
  let S_ev : Finset ℝ := Finset.univ.image ev
  have hS_ev : S_ev.Nonempty := Finset.univ_nonempty.image ev
  let lamMax : ℝ := S_ev.max' hS_ev
  let lamMin : ℝ := S_ev.min' hS_ev
  obtain ⟨iMax, _, hiMax⟩ := Finset.mem_image.mp (Finset.max'_mem S_ev hS_ev)
  obtain ⟨iMin, _, hiMin⟩ := Finset.mem_image.mp (Finset.min'_mem S_ev hS_ev)
  let U : Matrix (Fin n) (Fin n) ℝ := hM.eigenvectorUnitary
  have hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.2
  have hU' : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU
  have hU_mul : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU
  have hM_spec : M = U * Matrix.diagonal ev * Uᵀ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hM.spectral_theorem
  have hgap : lamMin < lamMax := by
    have hle : lamMin ≤ lamMax := Finset.min'_le S_ev lamMax (Finset.max'_mem S_ev hS_ev)
    refine lt_of_le_of_ne hle fun heq ↦ hnonscalar lamMax ?_
    have hall : ∀ i : Fin n, ev i = lamMax := fun i ↦ by
      have h1 : lamMin ≤ ev i :=
        Finset.min'_le S_ev (ev i) (Finset.mem_image_of_mem ev (Finset.mem_univ i))
      have h2 : ev i ≤ lamMax :=
        Finset.le_max' S_ev (ev i) (Finset.mem_image_of_mem ev (Finset.mem_univ i))
      linarith
    have hdiag : Matrix.diagonal ev = lamMax • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij, hall]
    rw [hM_spec, hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul]
  let S_max : Finset (Fin n) := Finset.univ.filter fun i ↦ ev i = lamMax
  let m : ℕ := S_max.card
  have hm_pos : 1 ≤ m :=
    Finset.card_pos.mpr ⟨iMax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiMax⟩⟩
  have hm_lt : m < n := by
    have hss : S_max ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun h ↦ by
        have hev := (Finset.mem_filter.mp (h ▸ Finset.mem_univ iMin)).2; linarith⟩
    simpa [m] using Finset.card_lt_card hss
  let μs : Finset ℝ := S_ev.erase lamMax
  let μList : List ℝ := μs.toList
  let P : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ := specProj lamMax μList
  let dMax : Fin n → ℝ := fun i ↦ if ev i = lamMax then 1 else 0
  have hspec_M : P M = U * Matrix.diagonal dMax * Uᵀ := by
    have hterm : ∀ μ : ℝ,
        (lamMax - μ)⁻¹ • (M - μ • (1 : Matrix (Fin n) (Fin n) ℝ)) =
          U * Matrix.diagonal (fun i : Fin n ↦ (lamMax - μ)⁻¹ * (ev i - μ)) * Uᵀ := fun μ ↦ by
      have hdiag : Matrix.diagonal (fun i : Fin n ↦ (lamMax - μ)⁻¹ * (ev i - μ)) =
          (lamMax - μ)⁻¹ • (Matrix.diagonal ev - μ • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul, ← hM_spec]
    dsimp only [P, specProj]
    rw [List.map_congr_left fun μ _ ↦ hterm μ,
      list_prod_conj_orthogonal_right hU μList
        (fun μ ↦ Matrix.diagonal (fun i : Fin n ↦ (lamMax - μ)⁻¹ * (ev i - μ))),
      list_prod_diagonal]
    congr 1; congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, dMax]
      split_ifs with hev
      · refine List.prod_eq_one fun x hx ↦ ?_
        obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp hx
        have hμ' : μ ∈ μs := Finset.mem_toList.mp hμ
        have hne : lamMax - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase hμ'))
        rw [hev, inv_mul_cancel₀ hne]
      · refine List.prod_eq_zero (List.mem_map.mpr ⟨ev i, ?_, by simp⟩)
        exact Finset.mem_toList.mpr
          (Finset.mem_erase.mpr ⟨hev, Finset.mem_image_of_mem ev (Finset.mem_univ i)⟩)
    · simp [hij]
  have hmul_spec : ∀ {X : Matrix (Fin n) (Fin n) ℝ}, X ∈ orthogonalOrbit M →
      X * P X = lamMax • P X := by
    intro X hX
    rw [mem_orthogonalOrbit_iff, orthogonallySimilar_iff] at hX
    obtain ⟨Q, hQ, rfl⟩ := hX
    have hconj : P (Qᵀ * M * Q) = Qᵀ * P M * Q := specProj_conj lamMax μList hQ M
    rw [hconj, hspec_M, hM_spec]
    have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ
    have hdiag_mul : Matrix.diagonal ev * Matrix.diagonal dMax = lamMax • Matrix.diagonal dMax := by
      ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, dMax]
        split_ifs with hev <;> simp [hev]
      · simp [hij]
    calc
      Qᵀ * (U * Matrix.diagonal ev * Uᵀ) * Q * (Qᵀ * (U * Matrix.diagonal dMax * Uᵀ) * Q) =
          Qᵀ * (U * (Matrix.diagonal ev * Matrix.diagonal dMax) * Uᵀ) * Q := by
        have hmid : (U * Matrix.diagonal ev * Uᵀ) * Q * (Qᵀ * (U * Matrix.diagonal dMax * Uᵀ)) =
            U * (Matrix.diagonal ev * Matrix.diagonal dMax) * Uᵀ := by
          calc
            (U * Matrix.diagonal ev * Uᵀ) * Q * (Qᵀ * (U * Matrix.diagonal dMax * Uᵀ)) =
                U * Matrix.diagonal ev * Uᵀ * (Q * Qᵀ) * U * Matrix.diagonal dMax * Uᵀ := by
              simp only [Matrix.mul_assoc]
            _ = U * (Matrix.diagonal ev * Matrix.diagonal dMax) * Uᵀ := by
              rw [hQQ, Matrix.mul_one]; simp only [Matrix.mul_assoc, hU', Matrix.one_mul]
        calc
          Qᵀ * (U * Matrix.diagonal ev * Uᵀ) * Q * (Qᵀ * (U * Matrix.diagonal dMax * Uᵀ) * Q) =
              Qᵀ * ((U * Matrix.diagonal ev * Uᵀ) * Q *
                (Qᵀ * (U * Matrix.diagonal dMax * Uᵀ))) * Q := by simp only [Matrix.mul_assoc]
          _ = Qᵀ * (U * (Matrix.diagonal ev * Matrix.diagonal dMax) * Uᵀ) * Q := by rw [hmid]
      _ = lamMax • (Qᵀ * (U * Matrix.diagonal dMax * Uᵀ) * Q) := by
        rw [hdiag_mul]; simp only [Matrix.smul_mul, Matrix.mul_smul]
  have hspec_eig_fix : ∀ {X : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ},
      X * B = lamMax • B → P X * B = B :=
    specProj_mul_of_eig lamMax μList fun μ hμ ↦ Finset.ne_of_mem_erase (Finset.mem_toList.mp hμ)
  let e_S : Fin m ≃ S_max := S_max.equivFin.symm
  let B₀ : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun r j ↦ U r (e_S j).1
  have hB₀_orth : B₀ᵀ * B₀ = 1 := by
    ext j₁ j₂
    have h := congrFun (congrFun hU' (e_S j₁).1) (e_S j₂).1
    have hinj : (e_S j₁).1 = (e_S j₂).1 ↔ j₁ = j₂ := Subtype.ext_iff.symm.trans e_S.injective.eq_iff
    simpa [B₀, Matrix.mul_apply, Matrix.one_apply, hinj] using h
  have hB₀_eig : M * B₀ = lamMax • B₀ := by
    ext r j
    have hev_j : ev (e_S j).1 = lamMax := (Finset.mem_filter.mp (e_S j).2).2
    have hMU : M * U = U * Matrix.diagonal ev := by
      rw [hM_spec, Matrix.mul_assoc, Matrix.mul_assoc, hU', Matrix.mul_one]
    have hcol : (M * U) r (e_S j).1 = lamMax * U r (e_S j).1 := by
      rw [hMU, Matrix.mul_apply,
        Finset.sum_eq_single (e_S j).1 (fun k _ hk ↦ by simp [hk])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp [hev_j, mul_comm]
    simpa [B₀, Matrix.mul_apply] using hcol
  have hB₀_proj : B₀ * B₀ᵀ = P M := by
    rw [hspec_M]
    ext r s
    have hsum : ∑ i : Fin n, U r i * dMax i * U s i = ∑ i ∈ S_max, U r i * U s i := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [dMax]; split_ifs <;> ring
    have hrhs : (U * Matrix.diagonal dMax * Uᵀ) r s = ∑ i : Fin n, U r i * dMax i * U s i := by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk])
        (fun h ↦ (h (Finset.mem_univ j)).elim)]
      simp
    have hlhs : (B₀ * B₀ᵀ) r s = ∑ j : Fin m, U r (e_S j).1 * U s (e_S j).1 := by
      simp [B₀, Matrix.mul_apply]
    rw [hlhs, hrhs, hsum, ← Finset.sum_coe_sort S_max (fun i ↦ U r i * U s i)]
    exact Equiv.sum_comp e_S (fun x : S_max ↦ U r x.1 * U s x.1)
  let TopFrame := { p : OrthogonalOrbit M × Matrix (Fin n) (Fin m) ℝ //
    p.2ᵀ * p.2 = 1 ∧ p.1.1 * p.2 = lamMax • p.2 }
  have hFrame_proj : ∀ f : TopFrame, f.1.2 * f.1.2ᵀ = P f.1.1.1 := by
    rintro ⟨⟨⟨_, hXmem⟩, B⟩, hB_orth, hB_eig⟩
    rw [mem_orthogonalOrbit_iff, orthogonallySimilar_iff] at hXmem
    obtain ⟨Q, hQ, rfl⟩ := hXmem
    have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ
    have hQ'Q : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ
    let C : Matrix (Fin n) (Fin m) ℝ := Q * B
    have hC_orth : Cᵀ * C = 1 := by
      calc Cᵀ * C = Bᵀ * (Qᵀ * Q) * B := by simp [C, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hQ'Q, Matrix.mul_one, hB_orth]
    have hC_eig : M * C = lamMax • C := by
      calc M * C = Q * (Qᵀ * M * Q * B) := by simp only [C, ← Matrix.mul_assoc, hQQ, Matrix.one_mul]
        _ = lamMax • C := by rw [hB_eig, Matrix.mul_smul]
    have hC_fix : B₀ * (B₀ᵀ * C) = C := by rw [← Matrix.mul_assoc, hB₀_proj, hspec_eig_fix hC_eig]
    let R : Matrix (Fin m) (Fin m) ℝ := B₀ᵀ * C
    have hR_orth : R ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff']
      calc Rᵀ * R = Cᵀ * (B₀ * B₀ᵀ) * C := by simp [R, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Cᵀ * (P M * C) := by rw [hB₀_proj]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hspec_eig_fix hC_eig, hC_orth]
    have hCC : C * Cᵀ = P M := by
      calc C * Cᵀ = (B₀ * R) * (B₀ * R)ᵀ := by rw [hC_fix]
        _ = B₀ * (R * Rᵀ) * B₀ᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = P M := by
            rw [(Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hR_orth, Matrix.mul_one, hB₀_proj]
    calc B * Bᵀ = Qᵀ * (C * Cᵀ) * Q := by
          have hBB : B * Bᵀ = (Qᵀ * Q) * B * Bᵀ * (Qᵀ * Q) := by
            rw [hQ'Q, Matrix.one_mul, Matrix.mul_one]
          rw [hBB]; simp only [C, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = P (Qᵀ * M * Q) := by rw [hCC]; exact (specProj_conj lamMax μList hQ M).symm
  have hFrame_rel_orth : ∀ {f₁ f₂ : TopFrame}, f₁.1.1 = f₂.1.1 →
      f₁.1.2ᵀ * f₂.1.2 ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
    intro f₁ f₂ hbase
    rw [Matrix.mem_orthogonalGroup_iff']
    calc (f₁.1.2ᵀ * f₂.1.2)ᵀ * (f₁.1.2ᵀ * f₂.1.2) = f₂.1.2ᵀ * (f₁.1.2 * f₁.1.2ᵀ) * f₂.1.2 := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = f₂.1.2ᵀ * (P f₂.1.1.1 * f₂.1.2) := by
          rw [hFrame_proj f₁, hbase]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hspec_eig_fix f₂.2.2, f₂.2.1]
  let frameSetoid : Setoid TopFrame :=
    { r := fun f₁ f₂ ↦ f₁.1.1 = f₂.1.1 ∧ 0 < (f₁.1.2ᵀ * f₂.1.2).det
      iseqv :=
        { refl := fun f ↦ ⟨rfl, by rw [f.2.1, Matrix.det_one]; exact zero_lt_one⟩
          symm := fun {f₁ f₂} h ↦ ⟨h.1.symm, by
            have htr : (f₂.1.2ᵀ * f₁.1.2)ᵀ = f₁.1.2ᵀ * f₂.1.2 := by simp [Matrix.transpose_mul]
            rw [← Matrix.det_transpose, htr]; exact h.2⟩
          trans := fun {f₁ f₂ f₃} h₁₂ h₂₃ ↦ ⟨h₁₂.1.trans h₂₃.1, by
            have hmul : f₁.1.2ᵀ * f₃.1.2 = (f₁.1.2ᵀ * f₂.1.2) * (f₂.1.2ᵀ * f₃.1.2) := by
              calc f₁.1.2ᵀ * f₃.1.2 = f₁.1.2ᵀ * (P f₃.1.1.1 * f₃.1.2) := by
                    rw [hspec_eig_fix f₃.2.2]
                _ = f₁.1.2ᵀ * (f₂.1.2 * f₂.1.2ᵀ) * f₃.1.2 := by
                    rw [← h₂₃.1, hFrame_proj f₂]; simp only [Matrix.mul_assoc]
                _ = (f₁.1.2ᵀ * f₂.1.2) * (f₂.1.2ᵀ * f₃.1.2) := by simp only [Matrix.mul_assoc]
            rw [hmul, Matrix.det_mul]; exact mul_pos h₁₂.2 h₂₃.2⟩ } }
  let TopFrameOrient := Quotient frameSetoid
  let orientProj : TopFrameOrient → OrthogonalOrbit M :=
    Quotient.lift (fun f : TopFrame ↦ f.1.1) fun _ _ h ↦ h.1
  let fJ : Fin m → ℝ := fun j ↦ if j = ⟨0, hm_pos⟩ then (-1 : ℝ) else 1
  let J_m : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fJ
  have hJ_m_orth : J_m ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [J_m, fJ]; split_ifs <;> ring
    · simp [J_m, hij]
  have hJ_m_det : J_m.det = -1 := by
    rw [Matrix.det_diagonal, ← Finset.mul_prod_erase Finset.univ fJ (Finset.mem_univ ⟨0, hm_pos⟩),
      Finset.prod_eq_one fun j hj ↦ by simp [fJ, Finset.ne_of_mem_erase hj]]
    simp [fJ]
  let frameFlip : TopFrame → TopFrame := fun f ↦
    ⟨(f.1.1, f.1.2 * J_m),
      ⟨by
        calc
          (f.1.2 * J_m)ᵀ * (f.1.2 * J_m) = J_mᵀ * (f.1.2ᵀ * f.1.2) * J_m := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = 1 := by
            rw [f.2.1, Matrix.mul_one, (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hJ_m_orth],
       by rw [← Matrix.mul_assoc, f.2.2, Matrix.smul_mul]⟩⟩
  have hframeFlip_cont : Continuous frameFlip :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_matrix_hmul (continuous_snd.comp continuous_subtype_val)
        continuous_const)).subtype_mk _
  have hlocal_sec : ∀ x₀ : OrthogonalOrbit M,
      ∃ (U_open : Set (OrthogonalOrbit M)) (s : U_open → TopFrame),
        IsOpen U_open ∧ x₀ ∈ U_open ∧ Continuous s ∧ ∀ x : U_open, (s x).1.1 = x.1 := by
    rintro ⟨_, hXmem⟩
    rw [mem_orthogonalOrbit_iff, orthogonallySimilar_iff] at hXmem
    obtain ⟨Q₀, hQ₀, rfl⟩ := hXmem
    let x₀ : OrthogonalOrbit M := ⟨Q₀ᵀ * M * Q₀, orthogonallySimilar_iff.mpr ⟨Q₀, hQ₀, rfl⟩⟩
    have hQ₀Q₀ : Q₀ * Q₀ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ₀
    let B_star : Matrix (Fin n) (Fin m) ℝ := Q₀ᵀ * B₀
    have hB_star_orth : B_starᵀ * B_star = 1 := by
      calc B_starᵀ * B_star = B₀ᵀ * (Q₀ * Q₀ᵀ) * B₀ := by
            simp [B_star, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hQ₀Q₀, Matrix.mul_one, hB₀_orth]
    have hB_star_eig : x₀.1 * B_star = lamMax • B_star := by
      calc x₀.1 * B_star = Q₀ᵀ * (M * (Q₀ * Q₀ᵀ) * B₀) := by simp [x₀, B_star, Matrix.mul_assoc]
        _ = lamMax • B_star := by rw [hQ₀Q₀, Matrix.mul_one, hB₀_eig, Matrix.mul_smul]
    let Y : OrthogonalOrbit M → Matrix (Fin n) (Fin m) ℝ := fun x ↦ P x.1 * B_star
    have hY_cont : Continuous Y :=
      continuous_matrix_hmul ((continuous_specProj lamMax μList).comp continuous_subtype_val)
        continuous_const
    let U_open : Set (OrthogonalOrbit M) := { x | 0 < ((Y x)ᵀ * Y x).det }
    have hU_open : IsOpen U_open :=
      isOpen_lt continuous_const
        (continuous_matrix_hmul hY_cont.matrix_transpose hY_cont).matrix_det
    have hx₀_U : x₀ ∈ U_open := by
      change 0 < ((Y x₀)ᵀ * Y x₀).det
      have hYx₀ : Y x₀ = B_star := hspec_eig_fix hB_star_eig
      rw [hYx₀, hB_star_orth, Matrix.det_one]; exact zero_lt_one
    have hU_lin : ∀ x ∈ U_open, ∀ c : Fin m → ℝ, (Y x).mulVec c = 0 → c = 0 := by
      intro x hx c hc
      have hGc : ((Y x)ᵀ * Y x).mulVec c = 0 := by
        rw [← Matrix.mulVec_mulVec, hc, Matrix.mulVec_zero]
      have hunit : IsUnit ((Y x)ᵀ * Y x) :=
        (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hx.ne')
      exact Matrix.mulVec_injective_of_isUnit hunit (hGc.trans (Matrix.mulVec_zero _).symm)
    let B_loc : U_open → Matrix (Fin n) (Fin m) ℝ :=
      fun x ↦ Matrix.of fun r (j : Fin m) ↦ gsUnit (Y x.1) j.1 r
    have hB_loc_cont : Continuous B_loc := by
      refine continuous_pi fun r ↦ continuous_pi fun j ↦ ?_
      exact ((continuous_apply r).comp_continuousOn
        (continuousOn_gsUnit hY_cont hU_lin j.1 j.2)).domRestrict
    have hB_loc_orth : ∀ x : U_open, (B_loc x)ᵀ * B_loc x = 1 := by
      intro x; ext j₁ j₂
      have h1 := gsVec_eq_linear_comb (Y x.1) (hU_lin x.1 x.2) j₁.1 j₁.2
      have h2 := gsVec_eq_linear_comb (Y x.1) (hU_lin x.1 x.2) j₂.1 j₂.2
      simp only [B_loc, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
      rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq | hgt
      · rw [ite_eq_right_iff.mpr fun h ↦ (Fin.ne_of_val_ne hlt.ne h).elim]; exact h2.2.2.2 j₁.1 hlt
      · have hj : j₁ = j₂ := Fin.ext heq; subst hj
        rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; simpa [sq] using h1.2.2.1
      · rw [ite_eq_right_iff.mpr fun h ↦ (Fin.ne_of_val_ne hgt.ne' h).elim]
        have h1' := h1.2.2.2 j₂.1 hgt
        exact (Finset.sum_congr rfl fun r _ ↦ mul_comm _ _).trans h1'
    have hB_loc_eig : ∀ x : U_open, x.1.1 * B_loc x = lamMax • B_loc x := by
      intro x
      have hY_eig : x.1.1 * Y x.1 = lamMax • Y x.1 := by
        dsimp only [Y]; rw [← Matrix.mul_assoc, hmul_spec x.1.2, Matrix.smul_mul]
      ext r j
      have heig := congrFun (gsUnit_eig hY_eig j.1 j.2) r
      simpa [B_loc, Matrix.mulVec, dotProduct, Matrix.mul_apply] using heig
    refine ⟨U_open, fun x ↦ ⟨(x.1, B_loc x), ⟨hB_loc_orth x, hB_loc_eig x⟩⟩,
      hU_open, hx₀_U, ?_, fun _ ↦ rfl⟩
    exact ((continuous_subtype_val.prodMk hB_loc_cont).subtype_mk _)
  have horientProj_cont : Continuous orientProj :=
    Continuous.quotient_lift (continuous_fst.comp continuous_subtype_val) fun _ _ h ↦ And.left h
  have horientProj_dbl : IsDoubleCover orientProj := by
    have hEC_bool : ∀ x₀ : OrthogonalOrbit M, IsEvenlyCovered orientProj x₀ Bool := by
      intro x₀
      classical
      let U_open : Set (OrthogonalOrbit M) := (hlocal_sec x₀).choose
      let s : U_open → TopFrame := (hlocal_sec x₀).choose_spec.choose
      have hU_open : IsOpen U_open := (hlocal_sec x₀).choose_spec.choose_spec.1
      have hs_cont : Continuous s := (hlocal_sec x₀).choose_spec.choose_spec.2.2.1
      have hs_base : ∀ x : U_open, (s x).1.1 = x.1 :=
        (hlocal_sec x₀).choose_spec.choose_spec.2.2.2
      let V_open : Set TopFrameOrient := orientProj ⁻¹' U_open
      have hV_open : IsOpen V_open := hU_open.preimage horientProj_cont
      have hqV : IsQuotientMap (V_open.restrictPreimage (Quotient.mk frameSetoid)) :=
        isQuotientMap_quotient_mk'.restrictPreimage_isOpen hV_open
      let toPre : (Quotient.mk frameSetoid) ⁻¹' V_open → U_open × Bool := fun f ↦
        (⟨f.1.1.1, f.2⟩, decide (0 < (f.1.1.2ᵀ * (s ⟨f.1.1.1, f.2⟩).1.2).det))
      have htoPre_cont : Continuous toPre := by
        have hx_cont : Continuous fun f : (Quotient.mk frameSetoid) ⁻¹' V_open ↦
            (⟨f.1.1.1, f.2⟩ : U_open) :=
          (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
            (fun f ↦ f.2)
        have hdet_cont : Continuous fun f : (Quotient.mk frameSetoid) ⁻¹' V_open ↦
            (f.1.1.2ᵀ * (s ⟨f.1.1.1, f.2⟩).1.2).det :=
          (continuous_matrix_hmul
            (continuous_snd.comp
              (continuous_subtype_val.comp continuous_subtype_val)).matrix_transpose
            (continuous_snd.comp (continuous_subtype_val.comp (hs_cont.comp hx_cont)))).matrix_det
        refine Continuous.prodMk hx_cont ?_
        rw [continuous_discrete_rng]
        rintro (_ | _)
        · have hpre : (fun f : (Quotient.mk frameSetoid) ⁻¹' V_open ↦
              decide (0 < (f.1.1.2ᵀ * (s ⟨f.1.1.1, f.2⟩).1.2).det)) ⁻¹' {false} =
              { f : (Quotient.mk frameSetoid) ⁻¹' V_open |
                (f.1.1.2ᵀ * (s ⟨f.1.1.1, f.2⟩).1.2).det < 0 } := by
            ext f
            simp only [mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
              decide_eq_false_iff_not, not_lt]
            refine ⟨fun hle ↦ lt_of_le_of_ne hle fun h0 ↦ ?_, fun hlt ↦ hlt.le⟩
            have hsq := orthogonalGroup_det_sq (hFrame_rel_orth (hs_base ⟨f.1.1.1, f.2⟩).symm)
            rw [h0] at hsq; norm_num at hsq
          rw [hpre]
          exact isOpen_lt hdet_cont continuous_const
        · have hpre : (fun f : (Quotient.mk frameSetoid) ⁻¹' V_open ↦
              decide (0 < (f.1.1.2ᵀ * (s ⟨f.1.1.1, f.2⟩).1.2).det)) ⁻¹' {true} =
              { f : (Quotient.mk frameSetoid) ⁻¹' V_open |
                0 < (f.1.1.2ᵀ * (s ⟨f.1.1.1, f.2⟩).1.2).det } := by
            ext f
            simp only [mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, decide_eq_true_iff]
          rw [hpre]
          exact isOpen_lt continuous_const hdet_cont
      have htoPre_desc : ∀ f₁ f₂ : (Quotient.mk frameSetoid) ⁻¹' V_open,
          V_open.restrictPreimage (Quotient.mk frameSetoid) f₁ =
            V_open.restrictPreimage (Quotient.mk frameSetoid) f₂ → toPre f₁ = toPre f₂ := by
        intro f₁ f₂ hqeq
        have hrel : frameSetoid.r f₁.1 f₂.1 := Quotient.exact (congrArg Subtype.val hqeq)
        have hx : (⟨f₁.1.1.1, f₁.2⟩ : U_open) = ⟨f₂.1.1.1, f₂.2⟩ := Subtype.ext hrel.1
        refine Prod.ext hx ?_
        have hs_eq : s ⟨f₁.1.1.1, f₁.2⟩ = s ⟨f₂.1.1.1, f₂.2⟩ := congrArg s hx
        have hdet_eq : (f₁.1.1.2ᵀ * (s ⟨f₁.1.1.1, f₁.2⟩).1.2).det =
            (f₁.1.1.2ᵀ * f₂.1.1.2).det * (f₂.1.1.2ᵀ * (s ⟨f₂.1.1.1, f₂.2⟩).1.2).det := by
          have hmul : f₁.1.1.2ᵀ * (s ⟨f₁.1.1.1, f₁.2⟩).1.2 =
              (f₁.1.1.2ᵀ * f₂.1.1.2) * (f₂.1.1.2ᵀ * (s ⟨f₂.1.1.1, f₂.2⟩).1.2) := by
            calc
              f₁.1.1.2ᵀ * (s ⟨f₁.1.1.1, f₁.2⟩).1.2 =
                  f₁.1.1.2ᵀ * (P (s ⟨f₂.1.1.1, f₂.2⟩).1.1.1 * (s ⟨f₂.1.1.1, f₂.2⟩).1.2) := by
                rw [hs_eq, hspec_eig_fix (s ⟨f₂.1.1.1, f₂.2⟩).2.2]
              _ = f₁.1.1.2ᵀ * (f₂.1.1.2 * f₂.1.1.2ᵀ) * (s ⟨f₂.1.1.1, f₂.2⟩).1.2 := by
                rw [hs_base, ← hFrame_proj f₂.1]; simp only [Matrix.mul_assoc]
              _ = (f₁.1.1.2ᵀ * f₂.1.1.2) * (f₂.1.1.2ᵀ * (s ⟨f₂.1.1.1, f₂.2⟩).1.2) := by
                simp only [Matrix.mul_assoc]
          rw [hmul, Matrix.det_mul]
        have hsgn : 0 < (f₁.1.1.2ᵀ * (s ⟨f₁.1.1.1, f₁.2⟩).1.2).det ↔
            0 < (f₂.1.1.2ᵀ * (s ⟨f₂.1.1.1, f₂.2⟩).1.2).det := by
          rw [hdet_eq]
          exact ⟨fun h ↦ pos_of_mul_pos_right h hrel.2.le, fun h ↦ mul_pos hrel.2 h⟩
        simp only [toPre, hsgn]
      let toFun : V_open → U_open × Bool := fun e ↦ toPre (hqV.surjective e).choose
      have htoFun_spec : ∀ f : (Quotient.mk frameSetoid) ⁻¹' V_open,
          toFun (V_open.restrictPreimage (Quotient.mk frameSetoid) f) = toPre f := fun f ↦
        htoPre_desc _ f (hqV.surjective _).choose_spec
      have htoFun_cont : Continuous toFun :=
        hqV.continuous_iff.mpr (by
          rw [show toFun ∘ V_open.restrictPreimage (Quotient.mk frameSetoid) = toPre from
            funext htoFun_spec]
          exact htoPre_cont)
      let invFun : U_open × Bool → V_open := fun p ↦
        if p.2 then
          ⟨Quotient.mk frameSetoid (s p.1), show (s p.1).1.1 ∈ U_open by rw [hs_base]; exact p.1.2⟩
        else
          ⟨Quotient.mk frameSetoid (frameFlip (s p.1)),
            show (frameFlip (s p.1)).1.1 ∈ U_open by
              change (s p.1).1.1 ∈ U_open; rw [hs_base]; exact p.1.2⟩
      have hinvFun_cont : Continuous invFun := by
        rw [continuous_prod_of_discrete_right]
        rintro (_ | _)
        · exact ((continuous_quotient_mk'.comp (hframeFlip_cont.comp hs_cont)).subtype_mk _)
        · exact ((continuous_quotient_mk'.comp hs_cont).subtype_mk _)
      have hleft : ∀ e : V_open, invFun (toFun e) = e := by
        intro e
        obtain ⟨f, rfl⟩ := hqV.surjective e
        rw [htoFun_spec]
        by_cases hpos : 0 < (f.1.1.2ᵀ * (s ⟨f.1.1.1, f.2⟩).1.2).det
        · simp only [toPre, invFun, hpos, decide_true, ↓reduceIte]
          apply Subtype.ext; apply Eq.symm; apply Quotient.sound
          exact ⟨(hs_base ⟨f.1.1.1, f.2⟩).symm, hpos⟩
        · simp only [toPre, invFun, hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
          apply Subtype.ext; apply Eq.symm; apply Quotient.sound
          refine ⟨(hs_base ⟨f.1.1.1, f.2⟩).symm, ?_⟩
          have hsq := orthogonalGroup_det_sq (hFrame_rel_orth (hs_base ⟨f.1.1.1, f.2⟩).symm)
          have hneg : (f.1.1.2ᵀ * (s ⟨f.1.1.1, f.2⟩).1.2).det < 0 := by
            rcases sq_eq_one_iff.mp hsq with h1 | hm1
            · exfalso; apply hpos; linarith
            · linarith
          have hmul : f.1.1.2ᵀ * (frameFlip (s ⟨f.1.1.1, f.2⟩)).1.2 =
              (f.1.1.2ᵀ * (s ⟨f.1.1.1, f.2⟩).1.2) * J_m := by
            simp [frameFlip, Matrix.mul_assoc]
          rw [hmul, Matrix.det_mul, hJ_m_det]; linarith
      have hright : ∀ p : U_open × Bool, toFun (invFun p) = p := by
        rintro ⟨x, _ | _⟩
        · have hf : (frameFlip (s x)).1.1 ∈ U_open := by
            change (s x).1.1 ∈ U_open; rw [hs_base]; exact x.2
          change toFun (V_open.restrictPreimage (Quotient.mk frameSetoid) ⟨frameFlip (s x), hf⟩) =
            (x, false)
          rw [htoFun_spec]; dsimp only [toPre]
          have hx : (⟨(frameFlip (s x)).1.1, hf⟩ : U_open) = x := Subtype.ext (hs_base x)
          refine Prod.ext hx ?_
          rw [decide_eq_false_iff_not, not_lt]
          have hmul : (frameFlip (s x)).1.2ᵀ * (s ⟨(frameFlip (s x)).1.1, hf⟩).1.2 =
              J_mᵀ * ((s x).1.2ᵀ * (s x).1.2) := by
            rw [hx]; simp [frameFlip, Matrix.transpose_mul, Matrix.mul_assoc]
          rw [hmul, (s x).2.1, Matrix.mul_one, Matrix.det_transpose, hJ_m_det]; norm_num
        · have hf : (s x).1.1 ∈ U_open := by rw [hs_base]; exact x.2
          change toFun (V_open.restrictPreimage (Quotient.mk frameSetoid) ⟨s x, hf⟩) = (x, true)
          rw [htoFun_spec]; dsimp only [toPre]
          have hx : (⟨(s x).1.1, hf⟩ : U_open) = x := Subtype.ext (hs_base x)
          refine Prod.ext hx ?_
          rw [decide_eq_true_iff, hx, (s x).2.1, Matrix.det_one]; exact zero_lt_one
      let H : V_open ≃ₜ U_open × Bool :=
        { toFun := toFun, invFun := invFun, left_inv := hleft, right_inv := hright,
          continuous_toFun := htoFun_cont, continuous_invFun := hinvFun_cont }
      exact ⟨inferInstance, U_open, (hlocal_sec x₀).choose_spec.choose_spec.2.1,
        hU_open, hV_open, H, fun e ↦ by
          obtain ⟨f, rfl⟩ := hqV.surjective e
          exact congrArg (fun p : U_open × Bool ↦ p.1.1) (htoFun_spec f)⟩
    exact isDoubleCover_iff.mpr ⟨fun x₀ ↦ (hEC_bool x₀).to_isEvenlyCovered_preimage,
      fun x₀ ↦ (Nat.card_congr (hEC_bool x₀).fiberHomeomorph.symm.toEquiv).trans (by simp)⟩
  have hiMaxMin : iMax ≠ iMin := fun h ↦ by subst h; linarith
  have hiMax_mem : iMax ∈ S_max := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiMax⟩
  let j₀ : Fin m := e_S.symm ⟨iMax, hiMax_mem⟩
  have heS_j₀ : (e_S j₀).1 = iMax := congrArg Subtype.val (e_S.apply_symm_apply ⟨iMax, hiMax_mem⟩)
  let R_loop : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ givensRot iMax iMin (Real.pi * t)
  let Q_loop : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ U * R_loop t * Uᵀ
  have hQ_loop_orth : ∀ t : ℝ, Q_loop t ∈ Matrix.orthogonalGroup (Fin n) ℝ := fun t ↦
    Submonoid.mul_mem _
      (Submonoid.mul_mem _ hU (givensRot_mem_specialOrthogonalGroup hiMaxMin _).1)
      ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr (by simpa using hU'))
  let X_loop : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (Q_loop t)ᵀ * M * Q_loop t
  let B_loop : ℝ → Matrix (Fin n) (Fin m) ℝ := fun t ↦ (Q_loop t)ᵀ * B₀
  have hX_loop_mem : ∀ t : ℝ, X_loop t ∈ orthogonalOrbit M := fun t ↦
    orthogonallySimilar_iff.mpr ⟨Q_loop t, hQ_loop_orth t, rfl⟩
  have hB_loop_orth : ∀ t : ℝ, (B_loop t)ᵀ * B_loop t = 1 := fun t ↦ by
    calc (B_loop t)ᵀ * B_loop t = B₀ᵀ * (Q_loop t * (Q_loop t)ᵀ) * B₀ := by
          simp [B_loop, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by
          rw [(Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp (hQ_loop_orth t),
            Matrix.mul_one, hB₀_orth]
  have hB_loop_eig : ∀ t : ℝ, X_loop t * B_loop t = lamMax • B_loop t := fun t ↦ by
    calc X_loop t * B_loop t = (Q_loop t)ᵀ * (M * (Q_loop t * (Q_loop t)ᵀ) * B₀) := by
          simp [X_loop, B_loop, Matrix.mul_assoc]
      _ = lamMax • B_loop t := by
          rw [(Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp (hQ_loop_orth t),
            Matrix.mul_one, hB₀_eig, Matrix.mul_smul]
  let f_loop : ℝ → TopFrame := fun t ↦
    ⟨(⟨X_loop t, hX_loop_mem t⟩, B_loop t), ⟨hB_loop_orth t, hB_loop_eig t⟩⟩
  have hf_loop_cont : Continuous f_loop := by
    have hR_cont : Continuous R_loop := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      simp_rw [R_loop, givensRot, Matrix.givensMatrix_def, Matrix.of_apply]
      split_ifs <;> fun_prop
    have hQ_cont : Continuous Q_loop := (continuous_const.mul hR_cont).mul continuous_const
    have hX_cont : Continuous X_loop := (hQ_cont.matrix_transpose.mul continuous_const).mul hQ_cont
    have hB_cont : Continuous B_loop :=
      continuous_matrix_hmul hQ_cont.matrix_transpose continuous_const
    exact ((hX_cont.subtype_mk _).prodMk hB_cont).subtype_mk _
  have hR0 : R_loop 0 = 1 := by dsimp only [R_loop]; rw [mul_zero, givensRot_zero hiMaxMin]
  have hQ0 : Q_loop 0 = 1 := by simp [Q_loop, hR0, hU_mul]
  have hX0 : X_loop 0 = M := by simp [X_loop, hQ0]
  have hB0 : B_loop 0 = B₀ := by simp [B_loop, hQ0]
  have hR1 : R_loop 1 = Matrix.givensMatrix iMax iMin (-1) 0 := by simp [R_loop, givensRot]
  have hR1_eq_diag : R_loop 1 =
      Matrix.diagonal (fun i : Fin n ↦ if i = iMax ∨ i = iMin then (-1 : ℝ) else 1) := by
    ext i j
    rw [hR1, Matrix.givensMatrix_def, Matrix.diagonal_apply]
    dsimp only [Matrix.of_apply, star_trivial]
    by_cases h1 : i = iMax
    · rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
      by_cases hj : j = iMax
      · have hij : i = j := h1.trans hj.symm
        rw [ite_eq_left_iff.mpr fun h ↦ (h hj).elim, ite_eq_left_iff.mpr fun h ↦ (h hij).elim,
          ite_eq_left_iff.mpr fun h ↦ (h (Or.inl h1)).elim]
      · have hij : i ≠ j := fun h ↦ hj (h.symm.trans h1)
        rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim, ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
        by_cases hj2 : j = iMin
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hj2).elim]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hj2 h).elim]
    · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
      by_cases h2 : i = iMin
      · rw [ite_eq_left_iff.mpr fun h ↦ (h h2).elim]
        by_cases hj2 : j = iMin
        · have hij : i = j := h2.trans hj2.symm
          have hj1 : j ≠ iMax := fun h ↦ hiMaxMin (h.symm.trans hj2)
          rw [ite_eq_right_iff.mpr fun h ↦ (hj1 h).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hj2).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hij).elim,
            ite_eq_left_iff.mpr fun h ↦ (h (Or.inr h2)).elim]
          exact star_trivial (-1)
        · have hij : i ≠ j := fun h ↦ hj2 (h.symm.trans h2)
          rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
          by_cases hj1 : j = iMax
          · rw [ite_eq_left_iff.mpr fun h ↦ (h hj1).elim, star_zero, neg_zero]
          · rw [ite_eq_right_iff.mpr fun h ↦ (hj1 h).elim,
              ite_eq_right_iff.mpr fun h ↦ (hj2 h).elim]
      · rw [ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]
        by_cases hij : i = j
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hij).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hij).elim,
            ite_eq_right_iff.mpr fun h ↦ (not_or.mpr ⟨h1, h2⟩ h).elim]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim,
            ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
  have hR1_tr : (R_loop 1)ᵀ = R_loop 1 := by rw [hR1_eq_diag, Matrix.diagonal_transpose]
  have hQ1_tr : (Q_loop 1)ᵀ = U * R_loop 1 * Uᵀ := by
    simp [Q_loop, Matrix.transpose_mul, hR1_tr, Matrix.mul_assoc]
  have hR1_diag : R_loop 1 * Matrix.diagonal ev * R_loop 1 = Matrix.diagonal ev := by
    rw [hR1_eq_diag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    by_cases hi : i = iMax ∨ i = iMin <;> simp [hi]
  have hX1 : X_loop 1 = M := by
    calc X_loop 1 = U * R_loop 1 * (Uᵀ * U) * Matrix.diagonal ev * (Uᵀ * U) * R_loop 1 * Uᵀ := by
          dsimp only [X_loop]; rw [hQ1_tr]; simp only [Q_loop, hM_spec, Matrix.mul_assoc]
      _ = U * (R_loop 1 * Matrix.diagonal ev * R_loop 1) * Uᵀ := by
          rw [hU', Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = M := by rw [hR1_diag, ← hM_spec]
  let fD : Fin m → ℝ := fun j ↦ if j = j₀ then (-1 : ℝ) else 1
  let D_neg : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fD
  have hB1 : B_loop 1 = B₀ * D_neg := by
    have hUB₀ : Uᵀ * B₀ =
        Matrix.of fun i : Fin n ↦ fun j : Fin m ↦ if i = (e_S j).1 then 1 else 0 := by
      ext i j
      simpa [B₀, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hU' i) (e_S j).1
    have hRUB₀ : R_loop 1 * (Uᵀ * B₀) =
        Matrix.of fun i : Fin n ↦ fun j : Fin m ↦ if i = (e_S j).1 then fD j else 0 := by
      rw [hR1_eq_diag, hUB₀]
      ext i j
      simp only [Matrix.diagonal_mul, Matrix.of_apply, fD]
      by_cases hi : i = (e_S j).1
      · subst hi; simp only [↓reduceIte, mul_one]
        by_cases hj : j = j₀
        · subst hj; simp [heS_j₀]
        · have hne_max : (e_S j).1 ≠ iMax :=
            fun h ↦ hj (e_S.injective (Subtype.ext (h.trans heS_j₀.symm)))
          have hne_min : (e_S j).1 ≠ iMin := fun h ↦ by
            have hev_j := (Finset.mem_filter.mp (e_S j).2).2
            rw [h, hiMin] at hev_j; linarith
          simp [hj, hne_max, hne_min]
      · simp [hi]
    calc B_loop 1 = U * (R_loop 1 * (Uᵀ * B₀)) := by simp [B_loop, hQ1_tr, Matrix.mul_assoc]
      _ = B₀ * D_neg := by
          rw [hRUB₀]; ext r j
          rw [Matrix.mul_apply (M := B₀) (N := D_neg),
            Finset.sum_eq_single j (fun k _ hk ↦ by simp [D_neg, hk])
              (fun h ↦ (h (Finset.mem_univ j)).elim),
            Matrix.mul_apply, Finset.sum_eq_single (e_S j).1 (fun k _ hk ↦ by simp [hk])
              (fun h ↦ (h (Finset.mem_univ _)).elim)]
          simp [B₀, D_neg]
  let e₀ : TopFrameOrient := Quotient.mk frameSetoid (f_loop 0)
  let e₁ : TopFrameOrient := Quotient.mk frameSetoid (f_loop 1)
  have hjoined : Joined e₀ e₁ :=
    ⟨⟨⟨fun t : unitInterval ↦ Quotient.mk frameSetoid (f_loop (t : ℝ)),
      continuous_quotient_mk'.comp (hf_loop_cont.comp continuous_subtype_val)⟩, rfl, rfl⟩⟩
  have hproj_eq : orientProj e₀ = orientProj e₁ := by
    apply Subtype.ext; change X_loop 0 = X_loop 1; rw [hX0, hX1]
  have he_ne : e₀ ≠ e₁ := by
    intro heq
    have hrel := Quotient.exact heq
    have hdet : ((f_loop 0).1.2ᵀ * (f_loop 1).1.2).det = -1 := by
      change ((B_loop 0)ᵀ * B_loop 1).det = -1
      rw [hB0, hB1, ← Matrix.mul_assoc, hB₀_orth, Matrix.one_mul, Matrix.det_diagonal,
        ← Finset.mul_prod_erase Finset.univ fD (Finset.mem_univ j₀),
        Finset.prod_eq_one fun j hj ↦ by simp [fD, Finset.ne_of_mem_erase hj]]
      simp [fD]
    linarith [hrel.2]
  exact he_ne (horientProj_dbl.isCoveringMap.eq_of_joined hjoined hproj_eq)

/-- For any real symmetric (Hermitian) matrix `M` that is not a scalar multiple of the identity,
its orthogonal similarity orbit `OrthogonalOrbit M` is not contractible. -/
theorem not_contractibleSpace_orthogonalOrbit {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (hnonscalar : ∀ c : ℝ, M ≠ c • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ¬ ContractibleSpace (OrthogonalOrbit M) :=
  TauCeti.not_contractibleSpace_of_not_simplyConnectedSpace
    (not_simplyConnectedSpace_orthogonalOrbit hM hnonscalar)

end NonSimplyConnected

end Papers.arxiv_2204_00383
