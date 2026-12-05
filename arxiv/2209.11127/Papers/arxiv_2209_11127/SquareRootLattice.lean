module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "Phaseless
   sampling on square-root lattices", arXiv:2209.11127, https://arxiv.org/abs/2209.11127, DOI:
   https://doi.org/10.1007/s10208-024-09640-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Square-Root Integers and Square-Root Lattices

This module formalizes the one-dimensional set of square-root integers
$\sqrt{\mathbb{Z}} = \{\pm\sqrt{n} : n \in \mathbb{N}_0\}$, the product sets
$(\sqrt{\mathbb{Z}})^n \subseteq \mathbb{R}^n$, general invertible-matrix square-root lattices
$A(\sqrt{\mathbb{Z}})^n$ with $A \in \mathrm{GL}_n(\mathbb{R})$, rectangular (diagonal) square-root
lattices, rectangular and isotropic phase-space square-root lattices in
$\mathbb{R}^d \times \mathbb{R}^d$, and planar $\mathrm{SL}_2(\mathbb{R})$-deformed square-root
lattices $\alpha S(\sqrt{\mathbb{Z}})^2 \subseteq \mathbb{R}^2$.

It also establishes the asymptotic clustering property of square-root lattices away from the origin
($\sqrt{n+1} - \sqrt{n} \to 0$) and proves non-vacuity and sharpness witnesses, including the fact
that no ordinary lattice $B\mathbb{Z}^n$ ($B \in \mathrm{GL}_n(\mathbb{R})$, $n \ge 1$) is a
square-root lattice and that sheared planar square-root lattices separate general square-root
lattices from rectangular ones.

## Main declarations

* `Papers.«arxiv-2209.11127».sqrtInt`, `Papers.«arxiv-2209.11127».mem_sqrtInt_iff`,
  `Papers.«arxiv-2209.11127».mem_sqrtInt_iff_sq_eq_nat`,
  `Papers.«arxiv-2209.11127».exists_mem_sqrtInt_dist_lt`,
  `Papers.«arxiv-2209.11127».image_mul_sqrtInt`: one-dimensional square-root integers
  $\sqrt{\mathbb{Z}}$, algebraic closure under negation and multiplication, countability,
  unboundedness, clustering, and symmetric sequence representation.
* `Papers.«arxiv-2209.11127».piSqrtInt`, `Papers.«arxiv-2209.11127».squareRootLattice`,
  `Papers.«arxiv-2209.11127».IsSquareRootLattice`,
  `Papers.«arxiv-2209.11127».IsRectangularSquareRootLattice`,
  `Papers.«arxiv-2209.11127».IsRectangularSquareRootLattice.isSquareRootLattice`,
  `Papers.«arxiv-2209.11127».IsSquareRootLattice.smul_image`: Cartesian powers
  $(\sqrt{\mathbb{Z}})^n$, matrix-generated sets $A(\sqrt{\mathbb{Z}})^n$, general and
  rectangular square-root lattice predicates, and nonzero scalar dilation invariance.
* `Papers.«arxiv-2209.11127».phaseRectSquareRootLattice`,
  `Papers.«arxiv-2209.11127».phaseIsoSquareRootLattice`,
  `Papers.«arxiv-2209.11127».phaseSpaceAddLinearEquiv`,
  `Papers.«arxiv-2209.11127».phaseSpaceLinearEquiv`, `Papers.«arxiv-2209.11127».phaseDiagVec`,
  `Papers.«arxiv-2209.11127».image_phaseSpaceAddLinearEquiv_phaseRectSquareRootLattice`,
  `Papers.«arxiv-2209.11127».image_phaseSpaceLinearEquiv_phaseRectSquareRootLattice`,
  `Papers.«arxiv-2209.11127».phaseRectSquareRootLatticeEquiv`: phase-space rectangular and
  isotropic square-root lattices on
  $(\mathrm{Fin}\,d \to \mathbb{R}) \times (\mathrm{Fin}\,d \to \mathbb{R})$ and their
  linear-equivalence bridges to diagonal square-root lattices on
  $\mathrm{Fin}\,(d + d) \to \mathbb{R}$ and $\mathrm{Fin}\,(2 d) \to \mathbb{R}$.
* `Papers.«arxiv-2209.11127».sl2SquareRootLattice`,
  `Papers.«arxiv-2209.11127».sl2SquareRootLattice_one`,
  `Papers.«arxiv-2209.11127».image_finTwoArrow_symm_sl2SquareRootLattice`,
  `Papers.«arxiv-2209.11127».sl2SquareRootLatticeEquiv`,
  `Papers.«arxiv-2209.11127».isSquareRootLattice_sl2`: planar $\mathrm{SL}_2(\mathbb{R})$-deformed
  square-root lattices $\alpha S(\sqrt{\mathbb{Z}})^2$ and their linear-equivalence bridge to
  `squareRootLattice (α • S)`.
* `Papers.«arxiv-2209.11127».sqrt_two_mem_sqrtInt`,
  `Papers.«arxiv-2209.11127».one_half_notMem_sqrtInt`,
  `Papers.«arxiv-2209.11127».isRectangularSquareRootLattice_piSqrtInt`,
  `Papers.«arxiv-2209.11127».IsSquareRootLattice.exists_mem_dist_lt`,
  `Papers.«arxiv-2209.11127».not_isSquareRootLattice_pi_range_intCast`,
  `Papers.«arxiv-2209.11127».exists_isSquareRootLattice_not_rectangular`: non-vacuity and
  sharpness witnesses.

## Source correspondence

* Section 1 (`main.tex`, lines 188, 197–200): definitions of
  $\sqrt{\mathbb{Z}}$, $(\sqrt{\mathbb{Z}})^d$, general square-root lattices
  $\Lambda = A(\sqrt{\mathbb{Z}})^d$ with $A \in \mathrm{GL}(d, \mathbb{R})$, and rectangular
  square-root lattices (`sqrtInt`, `piSqrtInt`, `squareRootLattice`, `IsSquareRootLattice`,
  `IsRectangularSquareRootLattice`).
* Section 1 (`main.tex`, lines 208–218, `\label{thm:main_result}`; lines 222–236,
  `\label{cor:polynomial_times_gauss}`; lines 248–254, `\label{cor:hermite}`): rectangular and
  isotropic phase-space square-root lattices (`phaseRectSquareRootLattice`,
  `phaseIsoSquareRootLattice`, `phaseSpaceLinearEquiv`,
  `image_phaseSpaceLinearEquiv_phaseRectSquareRootLattice`).
* Section 2 (`main.tex`, lines 416–430, `\label{lma:uniqueness_complex_variables}`): symmetric
  scaled square-root sequences (`image_mul_sqrtInt`, `image_mul_sqrtInt_diff_zero`).
* Section 4 (`main.tex`, lines 727–803, `\label{gen}`, `\label{eq:rotationmatrix}`): planar
  $\mathrm{SL}_2(\mathbb{R})$-deformed square-root lattices $\alpha S(\sqrt{\mathbb{Z}})^2$
  (`sl2SquareRootLattice`, `image_finTwoArrow_symm_sl2SquareRootLattice`,
  `isSquareRootLattice_sl2`).
* Section 4 (`main.tex`, line 834): asymptotic clustering of square-root lattice points away from
  the origin and contrast with uniformly discrete ordinary lattices
  (`exists_mem_sqrtInt_dist_lt`, `IsSquareRootLattice.exists_mem_dist_lt`,
  `not_isSquareRootLattice_mulVec_pi_range_intCast`,
  `not_isSquareRootLattice_pi_range_intCast`).

-/

@[expose] public section

namespace Papers.arxiv_2209_11127

/-! ### 1. One-Dimensional Square-Root Integers `sqrtInt` -/

section SqrtInt

/-- The set $\sqrt{\mathbb{Z}} = \{\pm\sqrt{n} : n \in \mathbb{N}_0\} \subseteq \mathbb{R}$ of
real signed square roots of nonnegative integers. -/
def sqrtInt : Set ℝ :=
  {x : ℝ | ∃ n : ℕ, x = Real.sqrt n ∨ x = -Real.sqrt n}

/-- Definitional expansion of `Papers.«arxiv-2209.11127».sqrtInt`. -/
theorem sqrtInt_def :
    sqrtInt = {x : ℝ | ∃ n : ℕ, x = Real.sqrt n ∨ x = -Real.sqrt n} := rfl

/-- Membership characterization for `Papers.«arxiv-2209.11127».sqrtInt`. -/
@[simp low, grind =]
theorem mem_sqrtInt_iff {x : ℝ} :
    x ∈ sqrtInt ↔ ∃ n : ℕ, x = Real.sqrt n ∨ x = -Real.sqrt n := Iff.rfl

/-- A real number belongs to `sqrtInt` if and only if its square is a natural number. -/
theorem mem_sqrtInt_iff_sq_eq_nat {x : ℝ} :
    x ∈ sqrtInt ↔ ∃ n : ℕ, x ^ 2 = (n : ℝ) := by
  rw [mem_sqrtInt_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨n, rfl | rfl⟩
    · exact ⟨n, Real.sq_sqrt (Nat.cast_nonneg n)⟩
    · exact ⟨n, by rw [neg_sq, Real.sq_sqrt (Nat.cast_nonneg n)]⟩
  · rintro ⟨n, hx⟩
    refine ⟨n, sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩
    rw [hx, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- A nonnegative real number belongs to `sqrtInt` if and only if it equals $\sqrt{n}$ for some
$n \in \mathbb{N}$. -/
theorem mem_sqrtInt_of_nonneg_iff {x : ℝ} (hx : 0 ≤ x) :
    x ∈ sqrtInt ↔ ∃ n : ℕ, x = Real.sqrt n := by
  rw [mem_sqrtInt_iff]
  refine ⟨?_, fun ⟨n, hn⟩ ↦ ⟨n, Or.inl hn⟩⟩
  rintro ⟨n, rfl | hneg⟩
  · exact ⟨n, rfl⟩
  · refine ⟨0, ?_⟩
    have h0 : x = 0 := by linarith [Real.sqrt_nonneg n]
    simp [h0]

/-- Zero belongs to `sqrtInt`. -/
@[simp]
theorem zero_mem_sqrtInt : (0 : ℝ) ∈ sqrtInt :=
  ⟨0, Or.inl (by simp)⟩

/-- One belongs to `sqrtInt`. -/
@[simp]
theorem one_mem_sqrtInt : (1 : ℝ) ∈ sqrtInt :=
  ⟨1, Or.inl (by simp)⟩

/-- Negative one belongs to `sqrtInt`. -/
@[simp high]
theorem neg_one_mem_sqrtInt : (-1 : ℝ) ∈ sqrtInt :=
  ⟨1, Or.inr (by simp)⟩

/-- For every $n \in \mathbb{N}$, $\sqrt{n} \in \sqrt{\mathbb{Z}}$. -/
@[simp]
theorem sqrt_nat_mem_sqrtInt (n : ℕ) : Real.sqrt n ∈ sqrtInt :=
  ⟨n, Or.inl rfl⟩

/-- For every $n \in \mathbb{N}$, $-\sqrt{n} \in \sqrt{\mathbb{Z}}$. -/
@[simp high]
theorem neg_sqrt_nat_mem_sqrtInt (n : ℕ) : -Real.sqrt n ∈ sqrtInt :=
  ⟨n, Or.inr rfl⟩

/-- Every natural number cast into `ℝ` belongs to `sqrtInt`. -/
theorem natCast_mem_sqrtInt (n : ℕ) : (n : ℝ) ∈ sqrtInt :=
  mem_sqrtInt_iff_sq_eq_nat.mpr ⟨n ^ 2, by push_cast; ring⟩

/-- Every integer cast into `ℝ` belongs to `sqrtInt`. -/
theorem intCast_mem_sqrtInt (z : ℤ) : (z : ℝ) ∈ sqrtInt :=
  mem_sqrtInt_iff_sq_eq_nat.mpr ⟨z.natAbs ^ 2, by simp⟩

/-- Negation preserves membership in `sqrtInt`. -/
@[simp]
theorem neg_mem_sqrtInt_iff {x : ℝ} : -x ∈ sqrtInt ↔ x ∈ sqrtInt := by
  simp only [mem_sqrtInt_iff_sq_eq_nat, neg_sq]

/-- `sqrtInt` is closed under negation. -/
theorem neg_mem_sqrtInt {x : ℝ} (hx : x ∈ sqrtInt) : -x ∈ sqrtInt :=
  neg_mem_sqrtInt_iff.mpr hx

/-- Taking absolute values preserves membership in `sqrtInt`. -/
@[simp]
theorem abs_mem_sqrtInt_iff {x : ℝ} : |x| ∈ sqrtInt ↔ x ∈ sqrtInt := by
  simp only [mem_sqrtInt_iff_sq_eq_nat, sq_abs]

/-- `sqrtInt` is closed under multiplication. -/
theorem mul_mem_sqrtInt {x y : ℝ} (hx : x ∈ sqrtInt) (hy : y ∈ sqrtInt) :
    x * y ∈ sqrtInt := by
  obtain ⟨m, hm⟩ := mem_sqrtInt_iff_sq_eq_nat.mp hx
  obtain ⟨n, hn⟩ := mem_sqrtInt_iff_sq_eq_nat.mp hy
  refine mem_sqrtInt_iff_sq_eq_nat.mpr ⟨m * n, ?_⟩
  rw [mul_pow, hm, hn, Nat.cast_mul]

/-- `sqrtInt` is nonempty. -/
theorem sqrtInt_nonempty : sqrtInt.Nonempty :=
  ⟨0, zero_mem_sqrtInt⟩

/-- `sqrtInt` is a countable subset of `ℝ`. -/
theorem sqrtInt_countable : sqrtInt.Countable := by
  have heq : sqrtInt =
      Set.range (fun n : ℕ ↦ Real.sqrt n) ∪ Set.range (fun n : ℕ ↦ -Real.sqrt n) := by
    ext x
    simp only [mem_sqrtInt_iff, Set.mem_union, Set.mem_range]
    aesop
  rw [heq]
  exact (Set.countable_range _).union (Set.countable_range _)

/-- `sqrtInt` is an infinite subset of `ℝ`. -/
theorem sqrtInt_infinite : sqrtInt.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (n : ℝ))
    Nat.cast_injective natCast_mem_sqrtInt

/-- `sqrtInt` is not bounded above in `ℝ`. -/
theorem not_bddAbove_sqrtInt : ¬ BddAbove sqrtInt := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt M
  exact hn.not_ge (hM (natCast_mem_sqrtInt n))

/-- `sqrtInt` is not bounded below in `ℝ`. -/
theorem not_bddBelow_sqrtInt : ¬ BddBelow sqrtInt := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (-M)
  have hmem : (-(n : ℝ)) ∈ sqrtInt := neg_mem_sqrtInt (natCast_mem_sqrtInt n)
  linarith [hM hmem]

private lemma exists_nat_sqrt_succ_sub_sqrt_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < Real.sqrt (n + 1 : ℕ) - Real.sqrt n ∧
      Real.sqrt (n + 1 : ℕ) - Real.sqrt n < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε ^ 2)
  refine ⟨n, ?_, ?_⟩
  · have hlt : Real.sqrt n < Real.sqrt (n + 1 : ℕ) :=
      Real.sqrt_lt_sqrt (Nat.cast_nonneg n) (by exact_mod_cast Nat.lt_succ_self n)
    linarith
  · have hsq1 : (Real.sqrt (n + 1 : ℕ)) ^ 2 = (n : ℝ) + 1 := by
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [Real.sq_sqrt (Nat.cast_nonneg (n + 1)), hcast]
    have hsq0 : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hprod :
        (Real.sqrt (n + 1 : ℕ) - Real.sqrt n) * (Real.sqrt (n + 1 : ℕ) + Real.sqrt n) = 1 := by
      nlinarith [hsq1, hsq0]
    have hn' : 1 < (Real.sqrt n * ε) ^ 2 := by
      rw [mul_pow, hsq0]
      exact (div_lt_iff₀ (sq_pos_of_pos hε)).mp hn
    have hsqrt_eps : 1 < Real.sqrt n * ε := by
      have hnn : 0 ≤ Real.sqrt n * ε := mul_nonneg (Real.sqrt_nonneg n) hε.le
      nlinarith
    nlinarith [Real.sqrt_nonneg (n + 1 : ℕ), Real.sqrt_nonneg n]

/-- `sqrtInt` fails to be uniformly discrete: for every $\varepsilon > 0$, there exist distinct
elements $x, y \in \sqrt{\mathbb{Z}}$ with $|x - y| < \varepsilon$, witnessed by consecutive square
roots $\sqrt{n + 1}$ and $\sqrt{n}$. -/
theorem exists_mem_sqrtInt_dist_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ sqrtInt, ∃ y ∈ sqrtInt, x ≠ y ∧ |x - y| < ε := by
  obtain ⟨n, hpos, hlt⟩ := exists_nat_sqrt_succ_sub_sqrt_lt hε
  refine ⟨Real.sqrt (n + 1 : ℕ), sqrt_nat_mem_sqrtInt (n + 1),
    Real.sqrt n, sqrt_nat_mem_sqrtInt n, ?_, ?_⟩
  · linarith
  · rwa [abs_of_pos hpos]

/-- Symmetric sequence representation of a scaled square-root integer set: for any
$\tau \in \mathbb{R}$, $\tau \sqrt{\mathbb{Z}} = \{\pm \tau \sqrt{k} : k \in \mathbb{N}_0\}$. -/
theorem image_mul_sqrtInt (τ : ℝ) :
    (τ * ·) '' sqrtInt = {x : ℝ | ∃ k : ℕ, x = τ * Real.sqrt k ∨ x = -(τ * Real.sqrt k)} := by
  ext x
  simp only [Set.mem_image, mem_sqrtInt_iff, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, ⟨k, rfl | rfl⟩, rfl⟩
    · exact ⟨k, Or.inl rfl⟩
    · exact ⟨k, Or.inr (mul_neg τ (Real.sqrt k))⟩
  · rintro ⟨k, rfl | rfl⟩
    · exact ⟨Real.sqrt k, ⟨k, Or.inl rfl⟩, rfl⟩
    · exact ⟨-Real.sqrt k, ⟨k, Or.inr rfl⟩, mul_neg τ (Real.sqrt k)⟩

/-- For $\tau > 0$, the nonzero elements of $\tau \sqrt{\mathbb{Z}}$ are parameterized without
repetition of zero by the strictly positive sequence $k \mapsto \tau \sqrt{k + 1}$. -/
theorem image_mul_sqrtInt_diff_zero {τ : ℝ} (hτ : 0 < τ) :
    ((τ * ·) '' sqrtInt) \ {0} =
      {x : ℝ | ∃ k : ℕ, x = τ * Real.sqrt (k + 1 : ℕ) ∨ x = -(τ * Real.sqrt (k + 1 : ℕ))} := by
  ext x
  rw [image_mul_sqrtInt, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨k, hx⟩, hx0⟩
    rcases k with _ | m
    · exfalso
      rcases hx with rfl | rfl <;> simp at hx0
    · exact ⟨m, hx⟩
  · rintro ⟨k, rfl | rfl⟩
    · refine ⟨⟨k + 1, Or.inl rfl⟩, ?_⟩
      have hpos : 0 < Real.sqrt (k + 1 : ℕ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast Nat.succ_pos k)
      exact (mul_pos hτ hpos).ne'
    · refine ⟨⟨k + 1, Or.inr rfl⟩, ?_⟩
      have hpos : 0 < Real.sqrt (k + 1 : ℕ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast Nat.succ_pos k)
      linarith [mul_pos hτ hpos]

end SqrtInt

/-! ### 2. Product `(√ℤ)^n` and General `GL_n(ℝ)` Square-Root Lattices -/

section GeneralDimension

/-- The $n$-fold Cartesian power $(\sqrt{\mathbb{Z}})^n$ inside
$\mathrm{Fin}\,n \to \mathbb{R}$. -/
def piSqrtInt (n : ℕ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun _ ↦ sqrtInt

/-- Definitional expansion of `Papers.«arxiv-2209.11127».piSqrtInt`. -/
theorem piSqrtInt_def (n : ℕ) :
    piSqrtInt n = Set.univ.pi fun _ ↦ sqrtInt := rfl

/-- Coordinatewise membership characterization for `Papers.«arxiv-2209.11127».piSqrtInt`. -/
@[simp low, grind =]
theorem mem_piSqrtInt_iff {n : ℕ} {v : Fin n → ℝ} :
    v ∈ piSqrtInt n ↔ ∀ i, v i ∈ sqrtInt := by
  simp [piSqrtInt_def]

/-- The zero vector in `Fin n → ℝ` belongs to `piSqrtInt n`. -/
@[simp]
theorem zero_mem_piSqrtInt (n : ℕ) : (0 : Fin n → ℝ) ∈ piSqrtInt n := by
  simp [mem_piSqrtInt_iff]

/-- Negation preserves membership in `piSqrtInt n`. -/
@[simp]
theorem neg_mem_piSqrtInt_iff {n : ℕ} {v : Fin n → ℝ} :
    -v ∈ piSqrtInt n ↔ v ∈ piSqrtInt n := by
  simp [mem_piSqrtInt_iff]

/-- `piSqrtInt n` is nonempty for every dimension `n`. -/
theorem piSqrtInt_nonempty (n : ℕ) : (piSqrtInt n).Nonempty :=
  ⟨0, zero_mem_piSqrtInt n⟩

/-- `piSqrtInt n` is countable for every dimension `n`. -/
theorem piSqrtInt_countable (n : ℕ) : (piSqrtInt n).Countable := by
  rw [piSqrtInt_def]
  exact Set.countable_univ_pi fun _ ↦ sqrtInt_countable

/-- The subset $A(\sqrt{\mathbb{Z}})^n = \{A z : z \in (\sqrt{\mathbb{Z}})^n\}$ of
$\mathrm{Fin}\,n \to \mathbb{R}$ generated by an $n \times n$ real matrix $A$. -/
def squareRootLattice {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n → ℝ) :=
  A.mulVec '' piSqrtInt n

/-- Definitional expansion of `Papers.«arxiv-2209.11127».squareRootLattice`. -/
theorem squareRootLattice_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    squareRootLattice A = A.mulVec '' piSqrtInt n := rfl

/-- Membership characterization for `Papers.«arxiv-2209.11127».squareRootLattice`. -/
@[simp low, grind =]
theorem mem_squareRootLattice_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} :
    x ∈ squareRootLattice A ↔ ∃ z ∈ piSqrtInt n, A.mulVec z = x := Iff.rfl

/-- Zero belongs to `squareRootLattice A` for every $n \times n$ matrix $A$. -/
@[simp]
theorem zero_mem_squareRootLattice {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (0 : Fin n → ℝ) ∈ squareRootLattice A :=
  ⟨0, zero_mem_piSqrtInt n, Matrix.mulVec_zero A⟩

/-- Negation preserves membership in `squareRootLattice A`. -/
@[simp]
theorem neg_mem_squareRootLattice_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} :
    -x ∈ squareRootLattice A ↔ x ∈ squareRootLattice A := by
  have hmul_neg : ∀ z : Fin n → ℝ, A.mulVec (-z) = -A.mulVec z := fun z ↦ by
    rw [← zero_sub, Matrix.mulVec_sub, Matrix.mulVec_zero, zero_sub]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz, hzx⟩
    refine ⟨-z, neg_mem_piSqrtInt_iff.mpr hz, ?_⟩
    rw [hmul_neg, hzx, neg_neg]
  · rintro ⟨z, hz, rfl⟩
    exact ⟨-z, neg_mem_piSqrtInt_iff.mpr hz, hmul_neg z⟩

/-- The square-root set generated by the $n \times n$ identity matrix is `piSqrtInt n`. -/
@[simp]
theorem squareRootLattice_one (n : ℕ) :
    squareRootLattice (1 : Matrix (Fin n) (Fin n) ℝ) = piSqrtInt n := by
  ext x
  simp [mem_squareRootLattice_iff]

/-- The square-root lattice generated by a diagonal matrix `Matrix.diagonal d` is the coordinatewise
product $\prod_i (d_i \sqrt{\mathbb{Z}})$. -/
theorem squareRootLattice_diagonal {n : ℕ} (d : Fin n → ℝ) :
    squareRootLattice (Matrix.diagonal d) = Set.univ.pi fun i ↦ (d i * ·) '' sqrtInt := by
  ext x
  simp only [mem_squareRootLattice_iff, mem_piSqrtInt_iff, Set.mem_pi, Set.mem_univ,
    Set.mem_image, forall_const]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩ i
    exact ⟨z i, hz i, (Matrix.mulVec_diagonal d z i).symm⟩
  · intro hx
    choose z hz hdz using hx
    refine ⟨z, hz, funext fun i ↦ ?_⟩
    rw [Matrix.mulVec_diagonal, hdz i]

/-- Scalar dilation of a matrix-generated square-root set agrees with scaling the generating
matrix. -/
theorem smul_image_squareRootLattice {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (c • ·) '' squareRootLattice A = squareRootLattice (c • A) := by
  ext x
  simp only [Set.mem_image, mem_squareRootLattice_iff, Matrix.smul_mulVec]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨A.mulVec z, ⟨z, hz, rfl⟩, rfl⟩

/-- Every matrix-generated square-root set `squareRootLattice A` is countable. -/
theorem squareRootLattice_countable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (squareRootLattice A).Countable :=
  (piSqrtInt_countable n).image A.mulVec

/-- A subset $\Lambda \subseteq (\mathrm{Fin}\,n \to \mathbb{R})$ is a *square-root lattice* if
$\Lambda = A(\sqrt{\mathbb{Z}})^n$ for some invertible matrix $A \in \mathrm{GL}_n(\mathbb{R})$
(equivalently, `IsUnit A.det`). -/
def IsSquareRootLattice {n : ℕ} (Λ : Set (Fin n → ℝ)) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) ℝ, IsUnit A.det ∧ Λ = squareRootLattice A

/-- Definitional expansion of `Papers.«arxiv-2209.11127».IsSquareRootLattice`. -/
theorem isSquareRootLattice_def {n : ℕ} (Λ : Set (Fin n → ℝ)) :
    IsSquareRootLattice Λ ↔
      ∃ A : Matrix (Fin n) (Fin n) ℝ, IsUnit A.det ∧ Λ = squareRootLattice A := Iff.rfl

/-- Simp characterization of `Papers.«arxiv-2209.11127».IsSquareRootLattice`. -/
@[simp, grind =]
theorem isSquareRootLattice_iff {n : ℕ} {Λ : Set (Fin n → ℝ)} :
    IsSquareRootLattice Λ ↔
      ∃ A : Matrix (Fin n) (Fin n) ℝ, IsUnit A.det ∧ Λ = squareRootLattice A := Iff.rfl

/-- Over `ℝ`, `IsSquareRootLattice Λ` is equivalent to generation by a matrix of nonzero
determinant. -/
theorem isSquareRootLattice_iff_det_ne_zero {n : ℕ} {Λ : Set (Fin n → ℝ)} :
    IsSquareRootLattice Λ ↔
      ∃ A : Matrix (Fin n) (Fin n) ℝ, A.det ≠ 0 ∧ Λ = squareRootLattice A := by
  simp only [isSquareRootLattice_iff, isUnit_iff_ne_zero]

/-- A subset $\Lambda \subseteq (\mathrm{Fin}\,n \to \mathbb{R})$ is a *rectangular square-root
lattice* if $\Lambda = \mathrm{diag}(d)(\sqrt{\mathbb{Z}})^n$ for a diagonal matrix with all
diagonal entries nonzero. -/
def IsRectangularSquareRootLattice {n : ℕ} (Λ : Set (Fin n → ℝ)) : Prop :=
  ∃ d : Fin n → ℝ, (∀ i, d i ≠ 0) ∧ Λ = squareRootLattice (Matrix.diagonal d)

/-- Definitional expansion of `Papers.«arxiv-2209.11127».IsRectangularSquareRootLattice`. -/
theorem isRectangularSquareRootLattice_def {n : ℕ} (Λ : Set (Fin n → ℝ)) :
    IsRectangularSquareRootLattice Λ ↔
      ∃ d : Fin n → ℝ, (∀ i, d i ≠ 0) ∧ Λ = squareRootLattice (Matrix.diagonal d) := Iff.rfl

/-- Simp characterization of `Papers.«arxiv-2209.11127».IsRectangularSquareRootLattice`. -/
@[simp, grind =]
theorem isRectangularSquareRootLattice_iff {n : ℕ} {Λ : Set (Fin n → ℝ)} :
    IsRectangularSquareRootLattice Λ ↔
      ∃ d : Fin n → ℝ, (∀ i, d i ≠ 0) ∧ Λ = squareRootLattice (Matrix.diagonal d) := Iff.rfl

/-- Every rectangular square-root lattice is a square-root lattice. -/
theorem IsRectangularSquareRootLattice.isSquareRootLattice {n : ℕ} {Λ : Set (Fin n → ℝ)}
    (h : IsRectangularSquareRootLattice Λ) : IsSquareRootLattice Λ := by
  obtain ⟨d, hd, rfl⟩ := h
  refine ⟨Matrix.diagonal d, ?_, rfl⟩
  rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i

/-- Scaling a square-root lattice by a nonzero real scalar $c \neq 0$ yields a square-root
lattice. -/
theorem IsSquareRootLattice.smul_image {n : ℕ} {Λ : Set (Fin n → ℝ)}
    (hΛ : IsSquareRootLattice Λ) {c : ℝ} (hc : c ≠ 0) :
    IsSquareRootLattice ((c • ·) '' Λ) := by
  obtain ⟨A, hA, rfl⟩ := hΛ
  rw [smul_image_squareRootLattice]
  refine ⟨c • A, ?_, rfl⟩
  rw [Matrix.det_smul, Fintype.card_fin, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero n hc) hA.ne_zero

/-- Scaling a rectangular square-root lattice by a nonzero real scalar $c \neq 0$ yields a
rectangular square-root lattice. -/
theorem IsRectangularSquareRootLattice.smul_image {n : ℕ} {Λ : Set (Fin n → ℝ)}
    (hΛ : IsRectangularSquareRootLattice Λ) {c : ℝ} (hc : c ≠ 0) :
    IsRectangularSquareRootLattice ((c • ·) '' Λ) := by
  obtain ⟨d, hd, rfl⟩ := hΛ
  rw [smul_image_squareRootLattice]
  refine ⟨c • d, fun i ↦ mul_ne_zero hc (hd i), ?_⟩
  rw [Matrix.diagonal_smul]

end GeneralDimension

/-! ### 3. Phase-Space Rectangular Square-Root Lattices -/

section PhaseSpace

/-- The rectangular phase-space square-root lattice
$(\prod_j \tau_j \sqrt{\mathbb{Z}}) \times (\prod_j \nu_j \sqrt{\mathbb{Z}}) \subseteq
(\mathrm{Fin}\,d \to \mathbb{R}) \times (\mathrm{Fin}\,d \to \mathbb{R})$. -/
def phaseRectSquareRootLattice {d : ℕ} (τ ν : Fin d → ℝ) :
    Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
  (Set.univ.pi fun j ↦ (τ j * ·) '' sqrtInt) ×ˢ (Set.univ.pi fun j ↦ (ν j * ·) '' sqrtInt)

/-- Definitional expansion of `Papers.«arxiv-2209.11127».phaseRectSquareRootLattice`. -/
theorem phaseRectSquareRootLattice_def {d : ℕ} (τ ν : Fin d → ℝ) :
    phaseRectSquareRootLattice τ ν =
      (Set.univ.pi fun j ↦ (τ j * ·) '' sqrtInt) ×ˢ
        (Set.univ.pi fun j ↦ (ν j * ·) '' sqrtInt) := rfl

/-- Coordinatewise membership characterization for
`Papers.«arxiv-2209.11127».phaseRectSquareRootLattice`. -/
@[simp, grind =]
theorem mem_phaseRectSquareRootLattice_iff {d : ℕ} {τ ν : Fin d → ℝ}
    {p : (Fin d → ℝ) × (Fin d → ℝ)} :
    p ∈ phaseRectSquareRootLattice τ ν ↔
      (∀ j, p.1 j ∈ (τ j * ·) '' sqrtInt) ∧ (∀ j, p.2 j ∈ (ν j * ·) '' sqrtInt) := by
  simp [phaseRectSquareRootLattice_def]

/-- `phaseRectSquareRootLattice τ ν` is the Cartesian product of the $d$-dimensional diagonal
square-root sets generated by `τ` and `ν`. -/
theorem phaseRectSquareRootLattice_eq_prod {d : ℕ} (τ ν : Fin d → ℝ) :
    phaseRectSquareRootLattice τ ν =
      squareRootLattice (Matrix.diagonal τ) ×ˢ squareRootLattice (Matrix.diagonal ν) := by
  rw [phaseRectSquareRootLattice_def, squareRootLattice_diagonal, squareRootLattice_diagonal]

/-- The isotropic phase-space square-root lattice $\alpha (\sqrt{\mathbb{Z}})^{2d}$ realized in
$(\mathrm{Fin}\,d \to \mathbb{R}) \times (\mathrm{Fin}\,d \to \mathbb{R})$. -/
def phaseIsoSquareRootLattice (d : ℕ) (α : ℝ) : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
  phaseRectSquareRootLattice (fun _ : Fin d ↦ α) (fun _ : Fin d ↦ α)

/-- Definitional expansion of `Papers.«arxiv-2209.11127».phaseIsoSquareRootLattice`. -/
theorem phaseIsoSquareRootLattice_def (d : ℕ) (α : ℝ) :
    phaseIsoSquareRootLattice d α =
      phaseRectSquareRootLattice (fun _ : Fin d ↦ α) (fun _ : Fin d ↦ α) := rfl

/-- Coordinatewise membership characterization for
`Papers.«arxiv-2209.11127».phaseIsoSquareRootLattice`. -/
@[simp, grind =]
theorem mem_phaseIsoSquareRootLattice_iff {d : ℕ} {α : ℝ}
    {p : (Fin d → ℝ) × (Fin d → ℝ)} :
    p ∈ phaseIsoSquareRootLattice d α ↔
      (∀ j, p.1 j ∈ (α * ·) '' sqrtInt) ∧ (∀ j, p.2 j ∈ (α * ·) '' sqrtInt) := by
  simp [phaseIsoSquareRootLattice_def]

/-- At unit scale $\alpha = 1$, `phaseIsoSquareRootLattice d 1` equals
`piSqrtInt d ×ˢ piSqrtInt d`. -/
@[simp]
theorem phaseIsoSquareRootLattice_one (d : ℕ) :
    phaseIsoSquareRootLattice d 1 = piSqrtInt d ×ˢ piSqrtInt d := by
  ext p
  simp [mem_phaseIsoSquareRootLattice_iff, mem_piSqrtInt_iff]

/-- Canonical `ℝ`-linear equivalence flattening phase space
$(\mathrm{Fin}\,d \to \mathbb{R}) \times (\mathrm{Fin}\,d \to \mathbb{R})$ to
$\mathrm{Fin}\,(d + d) \to \mathbb{R}$ via `Fin.append`. -/
noncomputable def phaseSpaceAddLinearEquiv (d : ℕ) :
    ((Fin d → ℝ) × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + d) → ℝ) where
  toFun p := Fin.append p.1 p.2
  invFun v := (fun j ↦ v (Fin.castAdd d j), fun j ↦ v (Fin.natAdd d j))
  map_add' p q := funext fun i ↦ by
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [Prod.fst_add, Pi.add_apply, Fin.append_left]
    · simp only [Prod.snd_add, Pi.add_apply, Fin.append_right]
  map_smul' c p := funext fun i ↦ by
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [Prod.smul_fst, Pi.smul_apply, Fin.append_left, RingHom.id_apply]
    · simp only [Prod.smul_snd, Pi.smul_apply, Fin.append_right, RingHom.id_apply]
  left_inv p := by
    ext j
    · exact Fin.append_left p.1 p.2 j
    · exact Fin.append_right p.1 p.2 j
  right_inv v := Fin.append_castAdd_natAdd (f := v)

/-- Definitional formula for forward evaluation of `phaseSpaceAddLinearEquiv`. -/
theorem phaseSpaceAddLinearEquiv_def (d : ℕ) (p : (Fin d → ℝ) × (Fin d → ℝ)) :
    phaseSpaceAddLinearEquiv d p = Fin.append p.1 p.2 := rfl

/-- Coordinatewise forward evaluation of `phaseSpaceAddLinearEquiv`. -/
@[simp, grind =]
theorem phaseSpaceAddLinearEquiv_apply {d : ℕ} (p : (Fin d → ℝ) × (Fin d → ℝ))
    (i : Fin (d + d)) :
    phaseSpaceAddLinearEquiv d p i = Fin.append p.1 p.2 i := rfl

/-- Inverse evaluation of `phaseSpaceAddLinearEquiv`. -/
@[simp, grind =]
theorem phaseSpaceAddLinearEquiv_symm_apply {d : ℕ} (v : Fin (d + d) → ℝ) :
    (phaseSpaceAddLinearEquiv d).symm v =
      (fun j ↦ v (Fin.castAdd d j), fun j ↦ v (Fin.natAdd d j)) := rfl

/-- Under `phaseSpaceAddLinearEquiv d`, `phaseRectSquareRootLattice τ ν` maps onto
`squareRootLattice (Matrix.diagonal (Fin.append τ ν))` in `Fin (d + d) → ℝ`. -/
theorem image_phaseSpaceAddLinearEquiv_phaseRectSquareRootLattice {d : ℕ} (τ ν : Fin d → ℝ) :
    phaseSpaceAddLinearEquiv d '' phaseRectSquareRootLattice τ ν =
      squareRootLattice (Matrix.diagonal (Fin.append τ ν)) := by
  ext v
  rw [squareRootLattice_diagonal]
  simp only [Set.mem_image, mem_phaseRectSquareRootLattice_iff, Set.mem_pi, Set.mem_univ,
    forall_const]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩ i
    simp only [phaseSpaceAddLinearEquiv_apply]
    refine Fin.addCases
      (motive := fun k ↦ Fin.append p.1 p.2 k ∈ (Fin.append τ ν k * ·) '' sqrtInt)
      (fun j ↦ ?_) (fun j ↦ ?_) i
    · rw [Fin.append_left, Fin.append_left]
      exact hp1 j
    · rw [Fin.append_right, Fin.append_right]
      exact hp2 j
  · intro hv
    refine ⟨(phaseSpaceAddLinearEquiv d).symm v, ⟨fun j ↦ ?_, fun j ↦ ?_⟩,
      (phaseSpaceAddLinearEquiv d).apply_symm_apply v⟩
    · have hj := hv (Fin.castAdd d j)
      rw [Fin.append_left] at hj
      exact hj
    · have hj := hv (Fin.natAdd d j)
      rw [Fin.append_right] at hj
      exact hj

/-- Membership equivalence for `phaseSpaceAddLinearEquiv d` between
`phaseRectSquareRootLattice τ ν` and `squareRootLattice (Matrix.diagonal (Fin.append τ ν))`. -/
@[simp]
theorem phaseSpaceAddLinearEquiv_mem_squareRootLattice_iff {d : ℕ} {τ ν : Fin d → ℝ}
    {p : (Fin d → ℝ) × (Fin d → ℝ)} :
    phaseSpaceAddLinearEquiv d p ∈ squareRootLattice (Matrix.diagonal (Fin.append τ ν)) ↔
      p ∈ phaseRectSquareRootLattice τ ν := by
  rw [← image_phaseSpaceAddLinearEquiv_phaseRectSquareRootLattice]
  exact (phaseSpaceAddLinearEquiv d).injective.mem_set_image

/-- Explicit bijection between `phaseRectSquareRootLattice τ ν` and
`squareRootLattice (Matrix.diagonal (Fin.append τ ν))` on `Fin (d + d) → ℝ`. -/
noncomputable def phaseRectSquareRootLatticeAddEquiv {d : ℕ} (τ ν : Fin d → ℝ) :
    phaseRectSquareRootLattice τ ν ≃ squareRootLattice (Matrix.diagonal (Fin.append τ ν)) where
  toFun p := ⟨phaseSpaceAddLinearEquiv d p.1,
    (phaseSpaceAddLinearEquiv_mem_squareRootLattice_iff).mpr p.2⟩
  invFun v := ⟨(phaseSpaceAddLinearEquiv d).symm v.1, by
    have hv : phaseSpaceAddLinearEquiv d ((phaseSpaceAddLinearEquiv d).symm v.1) ∈
        squareRootLattice (Matrix.diagonal (Fin.append τ ν)) := by
      rw [(phaseSpaceAddLinearEquiv d).apply_symm_apply]
      exact v.2
    exact phaseSpaceAddLinearEquiv_mem_squareRootLattice_iff.mp hv⟩
  left_inv p := Subtype.ext ((phaseSpaceAddLinearEquiv d).symm_apply_apply p.1)
  right_inv v := Subtype.ext ((phaseSpaceAddLinearEquiv d).apply_symm_apply v.1)

/-- Coerced forward evaluation of `phaseRectSquareRootLatticeAddEquiv`. -/
@[simp]
theorem phaseRectSquareRootLatticeAddEquiv_coe_apply {d : ℕ} (τ ν : Fin d → ℝ)
    (p : phaseRectSquareRootLattice τ ν) :
    (phaseRectSquareRootLatticeAddEquiv τ ν p : Fin (d + d) → ℝ) =
      phaseSpaceAddLinearEquiv d p.1 := rfl

/-- Coerced inverse evaluation of `phaseRectSquareRootLatticeAddEquiv`. -/
@[simp]
theorem phaseRectSquareRootLatticeAddEquiv_symm_coe_apply {d : ℕ} (τ ν : Fin d → ℝ)
    (v : squareRootLattice (Matrix.diagonal (Fin.append τ ν))) :
    ((phaseRectSquareRootLatticeAddEquiv τ ν).symm v : (Fin d → ℝ) × (Fin d → ℝ)) =
      (phaseSpaceAddLinearEquiv d).symm v.1 := rfl

/-- Canonical `ℝ`-linear equivalence flattening phase space
$(\mathrm{Fin}\,d \to \mathbb{R}) \times (\mathrm{Fin}\,d \to \mathbb{R})$ to
$\mathrm{Fin}\,(2 d) \to \mathbb{R}$ via `Fin.append` composed with `Fin.cast (two_mul d)`. -/
noncomputable def phaseSpaceLinearEquiv (d : ℕ) :
    ((Fin d → ℝ) × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (2 * d) → ℝ) where
  toFun p i := Fin.append p.1 p.2 (Fin.cast (two_mul d) i)
  invFun v :=
    (fun j ↦ v (Fin.cast (two_mul d).symm (Fin.castAdd d j)),
     fun j ↦ v (Fin.cast (two_mul d).symm (Fin.natAdd d j)))
  map_add' p q := funext fun i ↦ by
    simpa using congrFun ((phaseSpaceAddLinearEquiv d).map_add p q) (Fin.cast (two_mul d) i)
  map_smul' c p := funext fun i ↦ by
    simpa using congrFun ((phaseSpaceAddLinearEquiv d).map_smul c p) (Fin.cast (two_mul d) i)
  left_inv p := by
    ext j
    · change Fin.append p.1 p.2 (Fin.cast (two_mul d) (Fin.cast _ (Fin.castAdd d j))) = p.1 j
      rw [Fin.cast_cast, Fin.cast_eq_self, Fin.append_left]
    · change Fin.append p.1 p.2 (Fin.cast (two_mul d) (Fin.cast _ (Fin.natAdd d j))) = p.2 j
      rw [Fin.cast_cast, Fin.cast_eq_self, Fin.append_right]
  right_inv v := funext fun i ↦ by
    have h := congrFun
      (Fin.append_castAdd_natAdd (f := fun k : Fin (d + d) ↦ v (Fin.cast (two_mul d).symm k)))
      (Fin.cast (two_mul d) i)
    simpa only [Fin.cast_cast, Fin.cast_eq_self] using h

/-- Definitional formula for forward evaluation of `phaseSpaceLinearEquiv`. -/
theorem phaseSpaceLinearEquiv_def (d : ℕ) (p : (Fin d → ℝ) × (Fin d → ℝ)) :
    phaseSpaceLinearEquiv d p = fun i ↦ Fin.append p.1 p.2 (Fin.cast (two_mul d) i) := rfl

/-- Coordinatewise forward evaluation of `phaseSpaceLinearEquiv`. -/
@[simp, grind =]
theorem phaseSpaceLinearEquiv_apply {d : ℕ} (p : (Fin d → ℝ) × (Fin d → ℝ))
    (i : Fin (2 * d)) :
    phaseSpaceLinearEquiv d p i = Fin.append p.1 p.2 (Fin.cast (two_mul d) i) := rfl

/-- First component of inverse evaluation of `phaseSpaceLinearEquiv`. -/
@[simp, grind =]
theorem phaseSpaceLinearEquiv_symm_apply_fst {d : ℕ} (v : Fin (2 * d) → ℝ) (j : Fin d) :
    ((phaseSpaceLinearEquiv d).symm v).1 j =
      v (Fin.cast (two_mul d).symm (Fin.castAdd d j)) := rfl

/-- Second component of inverse evaluation of `phaseSpaceLinearEquiv`. -/
@[simp, grind =]
theorem phaseSpaceLinearEquiv_symm_apply_snd {d : ℕ} (v : Fin (2 * d) → ℝ) (j : Fin d) :
    ((phaseSpaceLinearEquiv d).symm v).2 j =
      v (Fin.cast (two_mul d).symm (Fin.natAdd d j)) := rfl

/-- The concatenated diagonal scaling vector $(\tau_1, \dots, \tau_d, \nu_1, \dots, \nu_d)$ indexed
by `Fin (2 * d)`. -/
def phaseDiagVec {d : ℕ} (τ ν : Fin d → ℝ) : Fin (2 * d) → ℝ :=
  fun i ↦ Fin.append τ ν (Fin.cast (two_mul d) i)

/-- Definitional expansion of `Papers.«arxiv-2209.11127».phaseDiagVec`. -/
theorem phaseDiagVec_def {d : ℕ} (τ ν : Fin d → ℝ) :
    phaseDiagVec τ ν = fun i ↦ Fin.append τ ν (Fin.cast (two_mul d) i) := rfl

/-- Coordinatewise evaluation of `Papers.«arxiv-2209.11127».phaseDiagVec`. -/
@[simp, grind =]
theorem phaseDiagVec_apply {d : ℕ} (τ ν : Fin d → ℝ) (i : Fin (2 * d)) :
    phaseDiagVec τ ν i = Fin.append τ ν (Fin.cast (two_mul d) i) := rfl

/-- Under `phaseSpaceLinearEquiv d`, `phaseRectSquareRootLattice τ ν` maps onto
`squareRootLattice (Matrix.diagonal (phaseDiagVec τ ν))` in `Fin (2 * d) → ℝ`. -/
theorem image_phaseSpaceLinearEquiv_phaseRectSquareRootLattice {d : ℕ} (τ ν : Fin d → ℝ) :
    phaseSpaceLinearEquiv d '' phaseRectSquareRootLattice τ ν =
      squareRootLattice (Matrix.diagonal (phaseDiagVec τ ν)) := by
  ext v
  rw [squareRootLattice_diagonal]
  simp only [Set.mem_image, mem_phaseRectSquareRootLattice_iff, Set.mem_pi, Set.mem_univ,
    forall_const, phaseDiagVec_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩ i
    simp only [phaseSpaceLinearEquiv_apply]
    exact Fin.addCases
      (motive := fun k ↦ Fin.append p.1 p.2 k ∈ (Fin.append τ ν k * ·) '' sqrtInt)
      (fun j ↦ by rw [Fin.append_left, Fin.append_left]; exact hp1 j)
      (fun j ↦ by rw [Fin.append_right, Fin.append_right]; exact hp2 j)
      (Fin.cast (two_mul d) i)
  · intro hv
    refine ⟨(phaseSpaceLinearEquiv d).symm v, ⟨fun j ↦ ?_, fun j ↦ ?_⟩,
      (phaseSpaceLinearEquiv d).apply_symm_apply v⟩
    · have hj := hv (Fin.cast (two_mul d).symm (Fin.castAdd d j))
      rw [Fin.cast_cast, Fin.cast_eq_self, Fin.append_left] at hj
      exact hj
    · have hj := hv (Fin.cast (two_mul d).symm (Fin.natAdd d j))
      rw [Fin.cast_cast, Fin.cast_eq_self, Fin.append_right] at hj
      exact hj

/-- The inverse linear equivalence `(phaseSpaceLinearEquiv d).symm` maps
`squareRootLattice (Matrix.diagonal (phaseDiagVec τ ν))` onto `phaseRectSquareRootLattice τ ν`. -/
theorem image_symm_phaseSpaceLinearEquiv_squareRootLattice_diagonal {d : ℕ} (τ ν : Fin d → ℝ) :
    (phaseSpaceLinearEquiv d).symm '' squareRootLattice (Matrix.diagonal (phaseDiagVec τ ν)) =
      phaseRectSquareRootLattice τ ν := by
  rw [← image_phaseSpaceLinearEquiv_phaseRectSquareRootLattice]
  ext p
  simp only [Set.mem_image]
  refine ⟨?_, fun hp ↦ ⟨phaseSpaceLinearEquiv d p, ⟨p, hp, rfl⟩,
    (phaseSpaceLinearEquiv d).symm_apply_apply p⟩⟩
  rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  simpa using hq

/-- Membership equivalence for `phaseSpaceLinearEquiv d` between `phaseRectSquareRootLattice τ ν`
and `squareRootLattice (Matrix.diagonal (phaseDiagVec τ ν))`. -/
@[simp]
theorem phaseSpaceLinearEquiv_mem_squareRootLattice_iff {d : ℕ} {τ ν : Fin d → ℝ}
    {p : (Fin d → ℝ) × (Fin d → ℝ)} :
    phaseSpaceLinearEquiv d p ∈ squareRootLattice (Matrix.diagonal (phaseDiagVec τ ν)) ↔
      p ∈ phaseRectSquareRootLattice τ ν := by
  rw [← image_phaseSpaceLinearEquiv_phaseRectSquareRootLattice]
  exact (phaseSpaceLinearEquiv d).injective.mem_set_image

/-- Explicit bijection between `phaseRectSquareRootLattice τ ν` and
`squareRootLattice (Matrix.diagonal (phaseDiagVec τ ν))` induced by `phaseSpaceLinearEquiv d`. -/
noncomputable def phaseRectSquareRootLatticeEquiv {d : ℕ} (τ ν : Fin d → ℝ) :
    phaseRectSquareRootLattice τ ν ≃ squareRootLattice (Matrix.diagonal (phaseDiagVec τ ν)) where
  toFun p := ⟨phaseSpaceLinearEquiv d p.1,
    phaseSpaceLinearEquiv_mem_squareRootLattice_iff.mpr p.2⟩
  invFun v := ⟨(phaseSpaceLinearEquiv d).symm v.1, by
    have hv : phaseSpaceLinearEquiv d ((phaseSpaceLinearEquiv d).symm v.1) ∈
        squareRootLattice (Matrix.diagonal (phaseDiagVec τ ν)) := by
      rw [(phaseSpaceLinearEquiv d).apply_symm_apply]
      exact v.2
    exact phaseSpaceLinearEquiv_mem_squareRootLattice_iff.mp hv⟩
  left_inv p := Subtype.ext ((phaseSpaceLinearEquiv d).symm_apply_apply p.1)
  right_inv v := Subtype.ext ((phaseSpaceLinearEquiv d).apply_symm_apply v.1)

/-- Coerced forward evaluation of `phaseRectSquareRootLatticeEquiv`. -/
@[simp]
theorem phaseRectSquareRootLatticeEquiv_coe_apply {d : ℕ} (τ ν : Fin d → ℝ)
    (p : phaseRectSquareRootLattice τ ν) :
    (phaseRectSquareRootLatticeEquiv τ ν p : Fin (2 * d) → ℝ) =
      phaseSpaceLinearEquiv d p.1 := rfl

/-- Coerced inverse evaluation of `phaseRectSquareRootLatticeEquiv`. -/
@[simp]
theorem phaseRectSquareRootLatticeEquiv_symm_coe_apply {d : ℕ} (τ ν : Fin d → ℝ)
    (v : squareRootLattice (Matrix.diagonal (phaseDiagVec τ ν))) :
    ((phaseRectSquareRootLatticeEquiv τ ν).symm v : (Fin d → ℝ) × (Fin d → ℝ)) =
      (phaseSpaceLinearEquiv d).symm v.1 := rfl

/-- When all time and frequency step scales `τ j` and `ν j` are nonzero, the flattened image of
`phaseRectSquareRootLattice τ ν` in `Fin (2 * d) → ℝ` is a rectangular square-root lattice. -/
theorem isRectangularSquareRootLattice_phaseRect {d : ℕ} {τ ν : Fin d → ℝ}
    (hτ : ∀ j, τ j ≠ 0) (hν : ∀ j, ν j ≠ 0) :
    IsRectangularSquareRootLattice (phaseSpaceLinearEquiv d '' phaseRectSquareRootLattice τ ν) := by
  rw [image_phaseSpaceLinearEquiv_phaseRectSquareRootLattice]
  refine ⟨phaseDiagVec τ ν, fun i ↦ ?_, rfl⟩
  rw [phaseDiagVec_apply]
  exact Fin.addCases (motive := fun k ↦ Fin.append τ ν k ≠ 0)
    (fun j ↦ by rw [Fin.append_left]; exact hτ j)
    (fun j ↦ by rw [Fin.append_right]; exact hν j)
    (Fin.cast (two_mul d) i)

/-- Under `phaseSpaceLinearEquiv d`, the isotropic phase-space square-root lattice
`phaseIsoSquareRootLattice d α` corresponds to `squareRootLattice (α • 1)` in `Fin (2 * d) → ℝ`. -/
theorem image_phaseSpaceLinearEquiv_phaseIsoSquareRootLattice (d : ℕ) (α : ℝ) :
    phaseSpaceLinearEquiv d '' phaseIsoSquareRootLattice d α =
      squareRootLattice (α • (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ)) := by
  rw [phaseIsoSquareRootLattice_def, image_phaseSpaceLinearEquiv_phaseRectSquareRootLattice]
  congr 2
  have hdiag : phaseDiagVec (fun _ : Fin d ↦ α) (fun _ : Fin d ↦ α) = fun _ ↦ α := by
    ext i
    rw [phaseDiagVec_apply]
    exact Fin.addCases (motive := fun k ↦ Fin.append (fun _ : Fin d ↦ α) (fun _ ↦ α) k = α)
      (fun _ ↦ Fin.append_left _ _ _)
      (fun _ ↦ Fin.append_right _ _ _)
      (Fin.cast (two_mul d) i)
  rw [hdiag, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Pi.smul_def]
  simp

end PhaseSpace

/-! ### 4. Planar `SL(2, ℝ)` Deformed Square-Root Lattices -/

section PlanarSL2

/-- The planar $\mathrm{SL}_2(\mathbb{R})$-deformed square-root lattice
$\alpha S(\sqrt{\mathbb{Z}})^2 \subseteq \mathbb{R} \times \mathbb{R}$. -/
def sl2SquareRootLattice (α : ℝ) (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ u ∈ sqrtInt, ∃ v ∈ sqrtInt,
    p = (α * (S 0 0 * u + S 0 1 * v), α * (S 1 0 * u + S 1 1 * v))}

/-- Definitional expansion of `Papers.«arxiv-2209.11127».sl2SquareRootLattice`. -/
theorem sl2SquareRootLattice_def (α : ℝ) (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    sl2SquareRootLattice α S =
      {p : ℝ × ℝ | ∃ u ∈ sqrtInt, ∃ v ∈ sqrtInt,
        p = (α * (S 0 0 * u + S 0 1 * v), α * (S 1 0 * u + S 1 1 * v))} := rfl

/-- Membership characterization for `Papers.«arxiv-2209.11127».sl2SquareRootLattice`. -/
@[simp low, grind =]
theorem mem_sl2SquareRootLattice_iff {α : ℝ} {S : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {p : ℝ × ℝ} :
    p ∈ sl2SquareRootLattice α S ↔ ∃ u ∈ sqrtInt, ∃ v ∈ sqrtInt,
      p = (α * (S 0 0 * u + S 0 1 * v), α * (S 1 0 * u + S 1 1 * v)) := Iff.rfl

/-- At the identity matrix $1 \in \mathrm{SL}_2(\mathbb{R})$, `sl2SquareRootLattice α 1` coincides
with $(\alpha \sqrt{\mathbb{Z}}) \times (\alpha \sqrt{\mathbb{Z}})$. -/
@[simp]
theorem sl2SquareRootLattice_one (α : ℝ) :
    sl2SquareRootLattice α 1 = ((α * ·) '' sqrtInt) ×ˢ ((α * ·) '' sqrtInt) := by
  ext ⟨x, ω⟩
  have h00 : (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) 0 0 = 1 := rfl
  have h01 : (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) 0 1 = 0 := rfl
  have h10 : (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) 1 0 = 0 := rfl
  have h11 : (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) 1 1 = 1 := rfl
  simp only [mem_sl2SquareRootLattice_iff, h00, h01, h10, h11, one_mul, zero_mul, add_zero,
    zero_add, Prod.mk.injEq, Set.mem_prod, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, v, hv, rfl, rfl⟩
    exact ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
  · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
    exact ⟨u, hu, v, hv, rfl, rfl⟩

/-- Under the canonical linear equivalence
`(LinearEquiv.finTwoArrow ℝ ℝ).symm : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)` sending `(x, ω)` to `![x, ω]`,
`sl2SquareRootLattice α S` maps onto `squareRootLattice (α • (S : Matrix (Fin 2) (Fin 2) ℝ))`. -/
theorem image_finTwoArrow_symm_sl2SquareRootLattice (α : ℝ)
    (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (LinearEquiv.finTwoArrow ℝ ℝ).symm '' sl2SquareRootLattice α S =
      squareRootLattice (α • (S : Matrix (Fin 2) (Fin 2) ℝ)) := by
  ext w
  simp only [Set.mem_image, mem_sl2SquareRootLattice_iff, mem_squareRootLattice_iff,
    mem_piSqrtInt_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    refine ⟨![u, v], fun i ↦ by fin_cases i <;> assumption, ?_⟩
    ext i
    fin_cases i <;>
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
  · rintro ⟨z, hz, rfl⟩
    refine ⟨LinearEquiv.finTwoArrow ℝ ℝ ((α • (S : Matrix (Fin 2) (Fin 2) ℝ)).mulVec z),
      ⟨z 0, hz 0, z 1, hz 1, ?_⟩,
      (LinearEquiv.finTwoArrow ℝ ℝ).symm_apply_apply _⟩
    ext <;>
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring

/-- Applying `LinearEquiv.finTwoArrow ℝ ℝ` maps
`squareRootLattice (α • (S : Matrix (Fin 2) (Fin 2) ℝ))` onto `sl2SquareRootLattice α S`. -/
theorem image_finTwoArrow_squareRootLattice_smul_sl2 (α : ℝ)
    (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    LinearEquiv.finTwoArrow ℝ ℝ '' squareRootLattice (α • (S : Matrix (Fin 2) (Fin 2) ℝ)) =
      sl2SquareRootLattice α S := by
  rw [← image_finTwoArrow_symm_sl2SquareRootLattice]
  ext p
  simp only [Set.mem_image]
  refine ⟨?_, fun hp ↦ ⟨(LinearEquiv.finTwoArrow ℝ ℝ).symm p, ⟨p, hp, rfl⟩,
    (LinearEquiv.finTwoArrow ℝ ℝ).apply_symm_apply p⟩⟩
  rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  simpa using hq

/-- Membership equivalence under `(LinearEquiv.finTwoArrow ℝ ℝ).symm` between
`sl2SquareRootLattice α S` and `squareRootLattice (α • (S : Matrix (Fin 2) (Fin 2) ℝ))`. -/
theorem finTwoArrow_symm_mem_squareRootLattice_smul_sl2_iff {α : ℝ}
    {S : Matrix.SpecialLinearGroup (Fin 2) ℝ} {p : ℝ × ℝ} :
    (LinearEquiv.finTwoArrow ℝ ℝ).symm p ∈
        squareRootLattice (α • (S : Matrix (Fin 2) (Fin 2) ℝ)) ↔
      p ∈ sl2SquareRootLattice α S := by
  rw [← image_finTwoArrow_symm_sl2SquareRootLattice]
  exact (LinearEquiv.finTwoArrow ℝ ℝ).symm.injective.mem_set_image

/-- A 2-vector `![x, ω]` belongs to `squareRootLattice (α • (S : Matrix (Fin 2) (Fin 2) ℝ))` if and
only if `(x, ω)` belongs to `sl2SquareRootLattice α S`. -/
theorem vec2_mem_squareRootLattice_smul_sl2_iff {α : ℝ}
    {S : Matrix.SpecialLinearGroup (Fin 2) ℝ} {x ω : ℝ} :
    ![x, ω] ∈ squareRootLattice (α • (S : Matrix (Fin 2) (Fin 2) ℝ)) ↔
      (x, ω) ∈ sl2SquareRootLattice α S :=
  finTwoArrow_symm_mem_squareRootLattice_smul_sl2_iff (p := (x, ω))

/-- Explicit bijection between `sl2SquareRootLattice α S` and
`squareRootLattice (α • (S : Matrix (Fin 2) (Fin 2) ℝ))` induced by
`(LinearEquiv.finTwoArrow ℝ ℝ).symm`. -/
noncomputable def sl2SquareRootLatticeEquiv (α : ℝ) (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    sl2SquareRootLattice α S ≃ squareRootLattice (α • (S : Matrix (Fin 2) (Fin 2) ℝ)) where
  toFun p := ⟨(LinearEquiv.finTwoArrow ℝ ℝ).symm p.1,
    finTwoArrow_symm_mem_squareRootLattice_smul_sl2_iff.mpr p.2⟩
  invFun w := ⟨LinearEquiv.finTwoArrow ℝ ℝ w.1, by
    have hw : (LinearEquiv.finTwoArrow ℝ ℝ).symm (LinearEquiv.finTwoArrow ℝ ℝ w.1) ∈
        squareRootLattice (α • (S : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [(LinearEquiv.finTwoArrow ℝ ℝ).symm_apply_apply]
      exact w.2
    exact finTwoArrow_symm_mem_squareRootLattice_smul_sl2_iff.mp hw⟩
  left_inv p := Subtype.ext ((LinearEquiv.finTwoArrow ℝ ℝ).apply_symm_apply p.1)
  right_inv w := Subtype.ext ((LinearEquiv.finTwoArrow ℝ ℝ).symm_apply_apply w.1)

/-- Coerced forward evaluation of `sl2SquareRootLatticeEquiv`. -/
@[simp]
theorem sl2SquareRootLatticeEquiv_coe_apply (α : ℝ) (S : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (p : sl2SquareRootLattice α S) :
    (sl2SquareRootLatticeEquiv α S p : Fin 2 → ℝ) =
      (LinearEquiv.finTwoArrow ℝ ℝ).symm p.1 := rfl

/-- Coerced inverse evaluation of `sl2SquareRootLatticeEquiv`. -/
@[simp]
theorem sl2SquareRootLatticeEquiv_symm_coe_apply (α : ℝ) (S : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (w : squareRootLattice (α • (S : Matrix (Fin 2) (Fin 2) ℝ))) :
    ((sl2SquareRootLatticeEquiv α S).symm w : ℝ × ℝ) =
      LinearEquiv.finTwoArrow ℝ ℝ w.1 := rfl

/-- For any $S \in \mathrm{SL}_2(\mathbb{R})$ and $\alpha \neq 0$,
`squareRootLattice (α • (S : Matrix (Fin 2) (Fin 2) ℝ))` is a square-root lattice in
`Fin 2 → ℝ` since $\det(\alpha S) = \alpha^2 \neq 0$. -/
theorem isSquareRootLattice_smul_sl2 (S : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    {α : ℝ} (hα : α ≠ 0) :
    IsSquareRootLattice (squareRootLattice (α • (S : Matrix (Fin 2) (Fin 2) ℝ))) := by
  refine ⟨α • (S : Matrix (Fin 2) (Fin 2) ℝ), ?_, rfl⟩
  rw [Matrix.det_smul, Fintype.card_fin, S.prop, mul_one, isUnit_iff_ne_zero]
  exact pow_ne_zero 2 hα

/-- For any $S \in \mathrm{SL}_2(\mathbb{R})$ and $\alpha \neq 0$, the flattened image of
`sl2SquareRootLattice α S` in `Fin 2 → ℝ` is a square-root lattice. -/
theorem isSquareRootLattice_sl2 (S : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    {α : ℝ} (hα : α ≠ 0) :
    IsSquareRootLattice ((LinearEquiv.finTwoArrow ℝ ℝ).symm '' sl2SquareRootLattice α S) := by
  rw [image_finTwoArrow_symm_sl2SquareRootLattice]
  exact isSquareRootLattice_smul_sl2 S hα

end PlanarSL2

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive membership witness for `sqrtInt`: $\sqrt{2} \in \sqrt{\mathbb{Z}}$. -/
theorem sqrt_two_mem_sqrtInt : Real.sqrt 2 ∈ sqrtInt := by
  simpa using sqrt_nat_mem_sqrtInt 2

/-- Negative membership witness for `sqrtInt`: $\tfrac{1}{2} \notin \sqrt{\mathbb{Z}}$. -/
theorem one_half_notMem_sqrtInt : (1 / 2 : ℝ) ∉ sqrtInt := by
  intro h
  obtain ⟨n, hn⟩ := mem_sqrtInt_iff_sq_eq_nat.mp h
  rcases n with _ | m
  · norm_num at hn
  · have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    linarith

/-- Positive witness for `IsRectangularSquareRootLattice`: $(\sqrt{\mathbb{Z}})^n$ is a rectangular
square-root lattice in every dimension $n$ (in particular when `[NeZero n]`). -/
theorem isRectangularSquareRootLattice_piSqrtInt (n : ℕ) :
    IsRectangularSquareRootLattice (piSqrtInt n) :=
  ⟨fun _ ↦ 1, fun _ ↦ one_ne_zero, by rw [Matrix.diagonal_one, squareRootLattice_one]⟩

/-- Positive witness for `IsSquareRootLattice`: $(\sqrt{\mathbb{Z}})^n$ is a square-root lattice in
every dimension $n$. -/
theorem isSquareRootLattice_piSqrtInt (n : ℕ) :
    IsSquareRootLattice (piSqrtInt n) :=
  (isRectangularSquareRootLattice_piSqrtInt n).isSquareRootLattice

/-- Every square-root lattice in positive dimension $n \ge 1$ contains distinct points arbitrarily
close in supremum norm, constructed along the first column of the generating matrix multiplied by
$\sqrt{k + 1} - \sqrt{k}$. -/
theorem IsSquareRootLattice.exists_mem_dist_lt {n : ℕ} [NeZero n] {Λ : Set (Fin n → ℝ)}
    (hΛ : IsSquareRootLattice Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ Λ, ∃ y ∈ Λ, x ≠ y ∧ ∀ i, |x i - y i| < ε := by
  obtain ⟨A, hA, rfl⟩ := hΛ
  let M : ℝ := 1 + ∑ i : Fin n, |A i 0|
  have hM_pos : 0 < M := by
    have hsum : 0 ≤ ∑ i : Fin n, |A i 0| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    linarith
  obtain ⟨k, hk_pos, hk_lt⟩ := exists_nat_sqrt_succ_sub_sqrt_lt (div_pos hε hM_pos)
  let z₁ : Fin n → ℝ := fun j ↦ if j = 0 then Real.sqrt (k + 1 : ℕ) else 0
  let z₂ : Fin n → ℝ := fun j ↦ if j = 0 then Real.sqrt k else 0
  have hz₁ : z₁ ∈ piSqrtInt n := by
    rw [mem_piSqrtInt_iff]
    intro j
    by_cases hj : j = 0
    · simp only [z₁, hj, ↓reduceIte]
      exact sqrt_nat_mem_sqrtInt (k + 1)
    · simp only [z₁, hj, ↓reduceIte]
      exact zero_mem_sqrtInt
  have hz₂ : z₂ ∈ piSqrtInt n := by
    rw [mem_piSqrtInt_iff]
    intro j
    by_cases hj : j = 0
    · simp only [z₂, hj, ↓reduceIte]
      exact sqrt_nat_mem_sqrtInt k
    · simp only [z₂, hj, ↓reduceIte]
      exact zero_mem_sqrtInt
  refine ⟨A.mulVec z₁, ⟨z₁, hz₁, rfl⟩, A.mulVec z₂, ⟨z₂, hz₂, rfl⟩, ?_, ?_⟩
  · intro heq
    have hsub : A.mulVec (z₁ - z₂) = 0 := by rw [Matrix.mulVec_sub, heq, sub_self]
    have hadj : (Matrix.adjugate A * A).mulVec (z₁ - z₂) = 0 := by
      rw [← Matrix.mulVec_mulVec, hsub, Matrix.mulVec_zero]
    rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
    have h0 := congrFun hadj 0
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_eq_zero] at h0
    rcases h0 with hdet | hz0
    · exact hA.ne_zero hdet
    · simp only [Pi.sub_apply, z₁, z₂, ↓reduceIte] at hz0
      linarith
  · intro i
    have hxi : A.mulVec z₁ i = A i 0 * Real.sqrt (k + 1 : ℕ) := by
      simp [Matrix.mulVec, dotProduct, z₁]
    have hyi : A.mulVec z₂ i = A i 0 * Real.sqrt k := by
      simp [Matrix.mulVec, dotProduct, z₂]
    rw [hxi, hyi, ← mul_sub, abs_mul, abs_of_pos hk_pos]
    have hAi : |A i 0| < M := by
      have hle : |A i 0| ≤ ∑ j : Fin n, |A j 0| :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (A j 0)) (Finset.mem_univ i)
      linarith
    calc
      |A i 0| * (Real.sqrt (k + 1 : ℕ) - Real.sqrt k)
        < M * (Real.sqrt (k + 1 : ℕ) - Real.sqrt k) :=
          mul_lt_mul_of_pos_right hAi hk_pos
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hk_lt hM_pos
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- No ordinary invertible lattice $B \mathbb{Z}^n$ ($B \in \mathrm{GL}_n(\mathbb{R})$) in positive
dimension $n \ge 1$ is a square-root lattice. -/
theorem not_isSquareRootLattice_mulVec_pi_range_intCast {n : ℕ} [NeZero n]
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) :
    ¬ IsSquareRootLattice
        (B.mulVec '' Set.univ.pi fun _ : Fin n ↦ Set.range ((↑) : ℤ → ℝ)) := by
  intro hΛ
  let M : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin n, |Matrix.adjugate B i j|
  have hM_pos : 0 < M := by
    have hsum : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |Matrix.adjugate B i j| :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    linarith
  have hdet_pos : 0 < |B.det| := abs_pos.mpr hB.ne_zero
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ := hΛ.exists_mem_dist_lt (div_pos hdet_pos hM_pos)
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  apply hxy
  suffices huv : u = v by rw [huv]
  ext i
  obtain ⟨a, ha⟩ := hu i (Set.mem_univ i)
  obtain ⟨b, hb⟩ := hv i (Set.mem_univ i)
  have hrel : B.det • (u - v) = (Matrix.adjugate B).mulVec (B.mulVec u - B.mulVec v) := by
    rw [← Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hi := congrFun hrel i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← ha, ← hb] at hi
  have habs : |B.det| * |(a : ℝ) - (b : ℝ)| < |B.det| := by
    rw [← abs_mul, hi]
    calc
      |(Matrix.adjugate B).mulVec (B.mulVec u - B.mulVec v) i|
        = |∑ j : Fin n, Matrix.adjugate B i j * (B.mulVec u j - B.mulVec v j)| := by
          simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ j : Fin n, |Matrix.adjugate B i j * (B.mulVec u j - B.mulVec v j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n, |Matrix.adjugate B i j| * (|B.det| / M) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hdist j).le (abs_nonneg _)
      _ = (∑ j : Fin n, |Matrix.adjugate B i j|) * (|B.det| / M) := by
          rw [← Finset.sum_mul]
      _ < M * (|B.det| / M) := by
          have hrow : ∑ j : Fin n, |Matrix.adjugate B i j| < M := by
            have hle : ∑ j : Fin n, |Matrix.adjugate B i j| ≤
                ∑ i' : Fin n, ∑ j : Fin n, |Matrix.adjugate B i' j| :=
              Finset.single_le_sum
                (f := fun i' : Fin n ↦ ∑ j : Fin n, |Matrix.adjugate B i' j|)
                (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
            linarith
          exact mul_lt_mul_of_pos_right hrow (div_pos hdet_pos hM_pos)
      _ = |B.det| := mul_div_cancel₀ |B.det| hM_pos.ne'
  have hlt_one : |((a - b : ℤ) : ℝ)| < 1 := by
    rw [Int.cast_sub]
    nlinarith
  have hlt_int : |a - b| < (1 : ℤ) := by exact_mod_cast hlt_one
  have ⟨hgt_neg1, hlt_pos1⟩ := abs_lt.mp hlt_int
  have hab_eq : a = b := by omega
  rw [← ha, ← hb, hab_eq]

/-- Negative witness for `IsSquareRootLattice`: the standard integer lattice $\mathbb{Z}^n$ in
dimension $n \ge 1$ (`[NeZero n]`) is not a square-root lattice. -/
theorem not_isSquareRootLattice_pi_range_intCast (n : ℕ) [NeZero n] :
    ¬ IsSquareRootLattice (Set.univ.pi fun _ : Fin n ↦ Set.range ((↑) : ℤ → ℝ)) := by
  have himg :
      (1 : Matrix (Fin n) (Fin n) ℝ).mulVec ''
        (Set.univ.pi fun _ : Fin n ↦ Set.range ((↑) : ℤ → ℝ)) =
        Set.univ.pi fun _ : Fin n ↦ Set.range ((↑) : ℤ → ℝ) := by
    ext x
    simp
  rw [← himg]
  exact not_isSquareRootLattice_mulVec_pi_range_intCast (by simp)

/-- Dimension-zero sharpness witness: without `[NeZero n]`, at $n = 0$ the unique singleton
product $\mathbb{Z}^0$ coincides with $(\sqrt{\mathbb{Z}})^0$ and *is* a square-root lattice. -/
theorem isSquareRootLattice_pi_range_intCast_zero :
    IsSquareRootLattice (Set.univ.pi fun _ : Fin 0 ↦ Set.range ((↑) : ℤ → ℝ)) := by
  have heq :
      (Set.univ.pi fun _ : Fin 0 ↦ Set.range ((↑) : ℤ → ℝ)) = piSqrtInt 0 := by
    ext x
    simp [mem_piSqrtInt_iff]
  rw [heq]
  exact isSquareRootLattice_piSqrtInt 0

private lemma one_add_sqrt_two_notMem_sqrtInt : (1 + Real.sqrt 2 : ℝ) ∉ sqrtInt := by
  intro h
  obtain ⟨n, hn⟩ := mem_sqrtInt_iff_sq_eq_nat.mp h
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlin : 2 * Real.sqrt 2 = (n : ℝ) - 3 := by nlinarith
  have h8_real : (((n : ℤ) - 3 : ℤ) : ℝ) ^ 2 = 8 := by
    push_cast
    nlinarith
  have h8 : ((n : ℤ) - 3) ^ 2 = 8 := by exact_mod_cast h8_real
  set k : ℤ := (n : ℤ) - 3
  rcases le_or_gt k (-3) with hk | hk
  · nlinarith
  · rcases le_or_gt 3 k with hk' | hk'
    · nlinarith
    · interval_cases k <;> norm_num at h8

/-- Strict separation witness in dimension $2$: there exists a planar square-root lattice (generated
by the shear matrix $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{R})$)
that is *not* a rectangular square-root lattice. -/
theorem exists_isSquareRootLattice_not_rectangular :
    ∃ Λ : Set (Fin 2 → ℝ), IsSquareRootLattice Λ ∧ ¬ IsRectangularSquareRootLattice Λ := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
  refine ⟨squareRootLattice S, ?_, ?_⟩
  · refine ⟨S, ?_, rfl⟩
    have hdet : S.det = 1 := by simp [S, Matrix.det_fin_two]
    simp [hdet]
  · rintro ⟨d, _, hrect⟩
    rw [squareRootLattice_diagonal] at hrect
    have hw₁ : ![1 + Real.sqrt 2, Real.sqrt 2] ∈ squareRootLattice S := by
      refine ⟨![1, Real.sqrt 2], ?_, ?_⟩
      · rw [mem_piSqrtInt_iff]
        intro i
        fin_cases i
        · exact one_mem_sqrtInt
        · exact sqrt_two_mem_sqrtInt
      · ext i
        fin_cases i <;> simp [S, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hw₂ : (0 : Fin 2 → ℝ) ∈ squareRootLattice S := zero_mem_squareRootLattice S
    rw [hrect] at hw₁ hw₂
    have hw₃ : ![1 + Real.sqrt 2, 0] ∈ (Set.univ.pi fun i : Fin 2 ↦ (d i * ·) '' sqrtInt) := by
      intro i _
      fin_cases i
      · exact hw₁ 0 (Set.mem_univ 0)
      · exact hw₂ 1 (Set.mem_univ 1)
    rw [← hrect, mem_squareRootLattice_iff] at hw₃
    obtain ⟨z, hz, hz_eq⟩ := hw₃
    have hz1 : z 1 = 0 := by
      have h1 := congrFun hz_eq 1
      simpa [S, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
    have hz0 : z 0 = 1 + Real.sqrt 2 := by
      have h0 := congrFun hz_eq 0
      simp only [S, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, hz1,
        add_zero] at h0
      exact h0
    have hmem : z 0 ∈ sqrtInt := (mem_piSqrtInt_iff.mp hz) 0
    rw [hz0] at hmem
    exact one_add_sqrt_two_notMem_sqrtInt hmem

end Witnesses

end Papers.arxiv_2209_11127
