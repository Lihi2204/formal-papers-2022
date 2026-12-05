module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Polytopes, polyhedra,
   and the Farkas lemma", arXiv:2212.00221, https://arxiv.org/abs/2212.00221. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00221.Defs

/-!
# Projections and Fourier–Motzkin Elimination

Formalizes Section 3 (*Projections*) of Melvyn B. Nathanson, *"Polytopes, polyhedra, and the
Farkas lemma"* (`arXiv:2212.00221`), proving that coordinate projections factor into single-variable
projections, preserve convexity, and preserve convex polyhedra via Fourier–Motzkin elimination.

## Main declarations

- `Papers.arxiv_2212_00221.coordProj_step`,
  `Papers.arxiv_2212_00221.iterCoordProjOne`,
  `Papers.arxiv_2212_00221.coordProj_eq_iterCoordProjOne`: single-step and $k$-fold
  factorization $\pi_{n,k} = \pi_{n-k+1, 1} \cdots \pi_{n-1, 1} \pi_{n, 1}$.
- `Papers.arxiv_2212_00221.coordProj_example_five_two`: concrete check
  $\pi_{4,1} \circ \pi_{5,1} = \pi_{5,2}$.
- `Papers.arxiv_2212_00221.convex_linearMap_image`,
  `Papers.arxiv_2212_00221.convex_coordProj_image`: linear images and coordinate projections of
  convex sets are convex.
- `Papers.arxiv_2212_00221.fourierMotzkinPosRows`,
  `Papers.arxiv_2212_00221.fourierMotzkinNegRows`,
  `Papers.arxiv_2212_00221.fourierMotzkinZeroRows`: row sign partition $S_1, S_{-1}, S_0$ for
  eliminating $x_1$.
- `Papers.arxiv_2212_00221.exists_fourierMotzkin_halfspacePolyhedron`: explicit Fourier–Motzkin
  elimination of the first variable with $|S_1|\,|S_{-1}| + |S_0|$ inequalities.
- `Papers.arxiv_2212_00221.isConvexPolyhedron_coordProj_image`: the projection of a polyhedron in
  $\mathbb{R}^n$ is a polyhedron.
- `Papers.arxiv_2212_00221.appendProj`,
  `Papers.arxiv_2212_00221.isConvexPolyhedron_appendProj_image`: block-coordinate projection
  $\pi_{p+n, p}\binom{\mathbf{y}}{\mathbf{x}} = \mathbf{x}$ on $\mathbb{R}^{p+n}$ used in Weyl's
  theorem.

## Source correspondence

- Equation `\label{Farkas:proj}` and example: `main.tex`,
  lines 310–323.
- Lemma 1: `main.tex`,
  lines 326–346.
- Theorem 1 and Fourier–Motzkin inequalities
  `\label{Farkas:proj-1}`, `\label{Farkas:proj-2}`:
  `main.tex`, lines 348–432.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_00221

open Function Matrix Set BigOperators

/-! ### Projection Factorization and Convexity Preservation -/

/-- Reindexing equivalence on coordinate spaces `Fin m → ℝ` induced by `m₁ = m₂`. -/
def finVecCast {m₁ m₂ : ℕ} (h : m₁ = m₂) : (Fin m₁ → ℝ) ≃ₗ[ℝ] (Fin m₂ → ℝ) where
  toFun x i := x (Fin.cast h.symm i)
  invFun y j := y (Fin.cast h j)
  left_inv x := by ext j; simp
  right_inv y := by ext i; simp
  map_add' x y := by ext i; rfl
  map_smul' r x := by ext i; rfl

@[simp, grind =]
lemma finVecCast_apply {m₁ m₂ : ℕ} (h : m₁ = m₂) (x : Fin m₁ → ℝ) (i : Fin m₂) :
    finVecCast h x i = x (Fin.cast h.symm i) :=
  id rfl

/-- Single-step factorization of coordinate projections: dropping $k + 1$ coordinates equals
dropping $k$ coordinates followed by $\pi_{n-k, 1}$. -/
theorem coordProj_step {n k : ℕ} (hk1 : k + 1 ≤ n) :
    coordProj n (k + 1) hk1 =
      (finVecCast (by omega : n - k - 1 = n - (k + 1))).toLinearMap ∘ₗ
        coordProj (n - k) 1 (by omega) ∘ₗ coordProj n k (by omega) := by
  apply LinearMap.ext
  intro x
  ext i
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, finVecCast_apply]
  rw [coordProj_apply, coordProj_apply, coordProj_apply]
  congr 1
  ext
  simp [Nat.add_assoc]

/-- The $k$-fold composite $\pi_{n-k+1, 1} \circ \cdots \circ \pi_{n-1, 1} \circ \pi_{n, 1}$ of
single-coordinate projections from $\mathbb{R}^n$ to $\mathbb{R}^{n-k}$. -/
def iterCoordProjOne (n : ℕ) : ∀ (k : ℕ), k ≤ n → ((Fin n → ℝ) →ₗ[ℝ] (Fin (n - k) → ℝ))
  | 0, _ => (finVecCast (Nat.sub_zero n).symm).toLinearMap
  | k + 1, hk1 =>
      (finVecCast (by omega : n - k - 1 = n - (k + 1))).toLinearMap ∘ₗ
        coordProj (n - k) 1 (by omega) ∘ₗ iterCoordProjOne n k (by omega)

/-- Coordinate projection factorization: $\pi_{n,k}$ equals the $k$-fold composition
$\pi_{n-k+1, 1} \circ \cdots \circ \pi_{n-1, 1} \circ \pi_{n, 1}$ of single-variable projections. -/
theorem coordProj_eq_iterCoordProjOne {n k : ℕ} (h : k ≤ n) :
    coordProj n k h = iterCoordProjOne n k h := by
  induction k with
  | zero =>
    apply LinearMap.ext
    intro x
    ext i
    rw [coordProj_apply, iterCoordProjOne]
    simp [finVecCast_apply]
  | succ k ih =>
    rw [coordProj_step h, iterCoordProjOne, ih (by omega)]

/-- Concrete projection factorization check $\pi_{4,1} \circ \pi_{5,1} = \pi_{5,2}$ on
$\mathbb{R}^5$. -/
theorem coordProj_example_five_two (x : Fin 5 → ℝ) :
    coordProj 4 1 (by omega) (coordProj 5 1 (by omega) x) = coordProj 5 2 (by omega) x := by
  ext i
  simp only [coordProj_apply]
  congr 1
  ext
  simp
  omega

/-- The image of a convex subset $X \subseteq V$ under an $\mathbb{R}$-linear map
$T : V \to V'$ is convex in $V'$. -/
theorem convex_linearMap_image {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] (T : V →ₗ[ℝ] V') {X : Set V} (hX : Convex ℝ X) :
    Convex ℝ (T '' X) := by
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ l₁ l₂ hl₁ hl₂ hl
  refine ⟨l₁ • x₁ + l₂ • x₂, hX hx₁ hx₂ hl₁ hl₂ hl, ?_⟩
  rw [map_add, map_smul, map_smul]

/-- The coordinate projection $\pi_{n,k}(X)$ of a convex subset $X \subseteq \mathbb{R}^n$ is
convex in $\mathbb{R}^{n-k}$. -/
theorem convex_coordProj_image {n k : ℕ} (h : k ≤ n) {X : Set (Fin n → ℝ)} (hX : Convex ℝ X) :
    Convex ℝ (coordProj n k h '' X) :=
  convex_linearMap_image (coordProj n k h) hX

/-! ### Fourier–Motzkin Elimination of a Single Variable -/

/-- Row indices $S_1 = \{p : a_{p, 1} > 0\}$ where the first column of $A$ is positive. -/
noncomputable def fourierMotzkinPosRows {m d : ℕ} (A : Matrix (Fin m) (Fin (d + 1)) ℝ) :
    Finset (Fin m) :=
  by classical exact Finset.univ.filter fun p ↦ 0 < A p 0

/-- Row indices $S_{-1} = \{q : a_{q, 1} < 0\}$ where the first column of $A$ is negative. -/
noncomputable def fourierMotzkinNegRows {m d : ℕ} (A : Matrix (Fin m) (Fin (d + 1)) ℝ) :
    Finset (Fin m) :=
  by classical exact Finset.univ.filter fun q ↦ A q 0 < 0

/-- Row indices $S_0 = \{r : a_{r, 1} = 0\}$ where the first column of $A$ vanishes. -/
noncomputable def fourierMotzkinZeroRows {m d : ℕ} (A : Matrix (Fin m) (Fin (d + 1)) ℝ) :
    Finset (Fin m) :=
  by classical exact Finset.univ.filter fun r ↦ A r 0 = 0

@[simp]
lemma mem_fourierMotzkinPosRows_iff {m d : ℕ} {A : Matrix (Fin m) (Fin (d + 1)) ℝ} {p : Fin m} :
    p ∈ fourierMotzkinPosRows A ↔ 0 < A p 0 := by
  classical simp [fourierMotzkinPosRows]

@[simp]
lemma mem_fourierMotzkinNegRows_iff {m d : ℕ} {A : Matrix (Fin m) (Fin (d + 1)) ℝ} {q : Fin m} :
    q ∈ fourierMotzkinNegRows A ↔ A q 0 < 0 := by
  classical simp [fourierMotzkinNegRows]

@[simp]
lemma mem_fourierMotzkinZeroRows_iff {m d : ℕ} {A : Matrix (Fin m) (Fin (d + 1)) ℝ} {r : Fin m} :
    r ∈ fourierMotzkinZeroRows A ↔ A r 0 = 0 := by
  classical simp [fourierMotzkinZeroRows]

/-- Bound expression $(b_i - \sum_{j=2}^{d+1} a_{i,j} x_j) / a_{i,1}$ isolating $x_1$ in row $i$. -/
private noncomputable def fmRowBound {m d : ℕ} (A : Matrix (Fin m) (Fin (d + 1)) ℝ)
    (b : Fin m → ℝ) (y : Fin d → ℝ) (i : Fin m) : ℝ :=
  (b i - ∑ j : Fin d, A i j.succ * y j) / A i 0

private lemma mulVec_cons_eq {m d : ℕ} (A : Matrix (Fin m) (Fin (d + 1)) ℝ)
    (x₀ : ℝ) (y : Fin d → ℝ) (i : Fin m) :
    (A *ᵥ Fin.cons x₀ y) i = A i 0 * x₀ + ∑ j : Fin d, A i j.succ * y j := by
  simp [mulVec, dotProduct, Fin.sum_univ_succ]

private lemma le_fmRowBound_of_pos {m d : ℕ} {A : Matrix (Fin m) (Fin (d + 1)) ℝ}
    {b : Fin m → ℝ} {x₀ : ℝ} {y : Fin d → ℝ} {p : Fin m}
    (hp : 0 < A p 0) (hrow : (A *ᵥ Fin.cons x₀ y) p ≤ b p) :
    x₀ ≤ fmRowBound A b y p := by
  rw [mulVec_cons_eq] at hrow
  rw [fmRowBound, le_div_iff₀ hp, mul_comm]
  linarith

private lemma row_le_of_le_fmRowBound_pos {m d : ℕ} {A : Matrix (Fin m) (Fin (d + 1)) ℝ}
    {b : Fin m → ℝ} {x₀ : ℝ} {y : Fin d → ℝ} {p : Fin m}
    (hp : 0 < A p 0) (hx₀ : x₀ ≤ fmRowBound A b y p) :
    (A *ᵥ Fin.cons x₀ y) p ≤ b p := by
  rw [fmRowBound, le_div_iff₀ hp, mul_comm] at hx₀
  rw [mulVec_cons_eq]
  linarith

private lemma fmRowBound_le_of_neg {m d : ℕ} {A : Matrix (Fin m) (Fin (d + 1)) ℝ}
    {b : Fin m → ℝ} {x₀ : ℝ} {y : Fin d → ℝ} {q : Fin m}
    (hq : A q 0 < 0) (hrow : (A *ᵥ Fin.cons x₀ y) q ≤ b q) :
    fmRowBound A b y q ≤ x₀ := by
  rw [mulVec_cons_eq] at hrow
  rw [fmRowBound, div_le_iff_of_neg hq, mul_comm]
  linarith

private lemma row_le_of_fmRowBound_le_neg {m d : ℕ} {A : Matrix (Fin m) (Fin (d + 1)) ℝ}
    {b : Fin m → ℝ} {x₀ : ℝ} {y : Fin d → ℝ} {q : Fin m}
    (hq : A q 0 < 0) (hx₀ : fmRowBound A b y q ≤ x₀) :
    (A *ᵥ Fin.cons x₀ y) q ≤ b q := by
  rw [fmRowBound, div_le_iff_of_neg hq, mul_comm] at hx₀
  rw [mulVec_cons_eq]
  linarith

private lemma fmRowBound_le_iff_linear {m d : ℕ} {A : Matrix (Fin m) (Fin (d + 1)) ℝ}
    {b : Fin m → ℝ} {y : Fin d → ℝ} {p q : Fin m} :
    fmRowBound A b y q ≤ fmRowBound A b y p ↔
      ∑ j : Fin d, (A p j.succ / A p 0 - A q j.succ / A q 0) * y j ≤
        b p / A p 0 - b q / A q 0 := by
  simp only [fmRowBound, sub_div]
  have hsum :
      ∑ j : Fin d, (A p j.succ / A p 0 - A q j.succ / A q 0) * y j =
        (∑ j : Fin d, A p j.succ * y j) / A p 0 -
          (∑ j : Fin d, A q j.succ * y j) / A q 0 := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]
  constructor <;> intro h <;> linarith

/-- Core Fourier–Motzkin elimination equivalence for dropping the first coordinate
$x \mapsto (x_2, \ldots, x_{d+1})$: a vector $\mathbf{y} \in \mathbb{R}^d$ lies in the projection
of $\{\mathbf{x} \in \mathbb{R}^{d+1} : A\mathbf{x} \le \mathbf{b}\}$ if and only if $\mathbf{y}$
satisfies all $|S_1|\,|S_{-1}|$ cross-inequalities between $S_1$ and $S_{-1}$ together with all
$|S_0|$ zero-column inequalities. -/
theorem mem_tail_image_halfspacePolyhedron_iff {m d : ℕ}
    (A : Matrix (Fin m) (Fin (d + 1)) ℝ) (b : Fin m → ℝ) (y : Fin d → ℝ) :
    y ∈ Fin.tail '' (A.halfspacePolyhedron b) ↔
      (∀ p ∈ fourierMotzkinPosRows A, ∀ q ∈ fourierMotzkinNegRows A,
        ∑ j : Fin d, (A p j.succ / A p 0 - A q j.succ / A q 0) * y j ≤
          b p / A p 0 - b q / A q 0) ∧
      (∀ r ∈ fourierMotzkinZeroRows A,
        ∑ j : Fin d, A r j.succ * y j ≤ b r) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
    have hx' : A *ᵥ Fin.cons (x 0) (Fin.tail x) ≤ b := by rwa [hcons]
    refine ⟨fun p hp q hq ↦ ?_, fun r hr ↦ ?_⟩
    · rw [mem_fourierMotzkinPosRows_iff] at hp
      rw [mem_fourierMotzkinNegRows_iff] at hq
      exact fmRowBound_le_iff_linear.mp
        ((fmRowBound_le_of_neg hq (hx' q)).trans (le_fmRowBound_of_pos hp (hx' p)))
    · rw [mem_fourierMotzkinZeroRows_iff] at hr
      have hrow := hx' r
      rw [mulVec_cons_eq, hr, zero_mul, zero_add] at hrow
      exact hrow
  · rintro ⟨hcross, hzero⟩
    have hbound : ∀ p ∈ fourierMotzkinPosRows A, ∀ q ∈ fourierMotzkinNegRows A,
        fmRowBound A b y q ≤ fmRowBound A b y p :=
      fun p hp q hq ↦ fmRowBound_le_iff_linear.mpr (hcross p hp q hq)
    have hex_x₀ : ∃ x₀ : ℝ,
        (∀ q ∈ fourierMotzkinNegRows A, fmRowBound A b y q ≤ x₀) ∧
        (∀ p ∈ fourierMotzkinPosRows A, x₀ ≤ fmRowBound A b y p) := by
      by_cases hneg : (fourierMotzkinNegRows A).Nonempty
      · obtain ⟨q₀, hq₀, hmax⟩ :=
          (fourierMotzkinNegRows A).exists_max_image (fmRowBound A b y) hneg
        exact ⟨fmRowBound A b y q₀, hmax, fun p hp ↦ hbound p hp q₀ hq₀⟩
      · by_cases hpos : (fourierMotzkinPosRows A).Nonempty
        · obtain ⟨p₀, hp₀, hmin⟩ :=
            (fourierMotzkinPosRows A).exists_min_image (fmRowBound A b y) hpos
          refine ⟨fmRowBound A b y p₀, fun q hq ↦ (hneg ⟨q, hq⟩).elim, hmin⟩
        · exact ⟨0, fun q hq ↦ (hneg ⟨q, hq⟩).elim, fun p hp ↦ (hpos ⟨p, hp⟩).elim⟩
    obtain ⟨x₀, hlow, hhigh⟩ := hex_x₀
    refine ⟨Fin.cons x₀ y, ?_, by simp⟩
    rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    intro i
    rcases lt_trichotomy (A i 0) 0 with hi_neg | hi_zero | hi_pos
    · exact row_le_of_fmRowBound_le_neg hi_neg (hlow i (mem_fourierMotzkinNegRows_iff.mpr hi_neg))
    · rw [mulVec_cons_eq, hi_zero, zero_mul, zero_add]
      exact hzero i (mem_fourierMotzkinZeroRows_iff.mpr hi_zero)
    · exact row_le_of_le_fmRowBound_pos hi_pos (hhigh i (mem_fourierMotzkinPosRows_iff.mpr hi_pos))

/-- Explicit Fourier–Motzkin matrix elimination for a single variable: the tail projection of
$A\mathbf{x} \le \mathbf{b}$ in $\mathbb{R}^{d+1}$ equals a half-space polyhedron
$A'\mathbf{y} \le \mathbf{b}'$ in $\mathbb{R}^d$ with $|S_1|\,|S_{-1}| + |S_0|$ rows. -/
theorem exists_fourierMotzkin_halfspacePolyhedron {m d : ℕ}
    (A : Matrix (Fin m) (Fin (d + 1)) ℝ) (b : Fin m → ℝ) :
    ∃ (A' : Matrix
        (Fin ((fourierMotzkinPosRows A).card * (fourierMotzkinNegRows A).card +
          (fourierMotzkinZeroRows A).card)) (Fin d) ℝ)
      (b' : Fin ((fourierMotzkinPosRows A).card * (fourierMotzkinNegRows A).card +
        (fourierMotzkinZeroRows A).card) → ℝ),
      Fin.tail '' (A.halfspacePolyhedron b) = A'.halfspacePolyhedron b' := by
  classical
  let Idx :=
    (fourierMotzkinPosRows A × fourierMotzkinNegRows A) ⊕ fourierMotzkinZeroRows A
  have hcard :
      Fintype.card Idx =
        (fourierMotzkinPosRows A).card * (fourierMotzkinNegRows A).card +
          (fourierMotzkinZeroRows A).card := by
    simp only [Idx, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe]
  let e : Idx ≃ Fin ((fourierMotzkinPosRows A).card * (fourierMotzkinNegRows A).card +
      (fourierMotzkinZeroRows A).card) :=
    (Fintype.equivFin Idx).trans (finCongr hcard)
  let rowVec : Idx → Fin d → ℝ
    | Sum.inl ⟨p, q⟩, j => A p.1 j.succ / A p.1 0 - A q.1 j.succ / A q.1 0
    | Sum.inr r, j => A r.1 j.succ
  let rhsVal : Idx → ℝ
    | Sum.inl ⟨p, q⟩ => b p.1 / A p.1 0 - b q.1 / A q.1 0
    | Sum.inr r => b r.1
  let A' := Matrix.of fun k j ↦ rowVec (e.symm k) j
  let b' := fun k ↦ rhsVal (e.symm k)
  refine ⟨A', b', ?_⟩
  ext y
  rw [mem_tail_image_halfspacePolyhedron_iff, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
  constructor
  · rintro ⟨hcross, hzero⟩ k
    simp only [A', b', mulVec, dotProduct, Matrix.of_apply]
    rcases hmk : e.symm k with ⟨p, q⟩ | r
    · simpa [rowVec, rhsVal] using hcross p.1 p.2 q.1 q.2
    · simpa [rowVec, rhsVal] using hzero r.1 r.2
  · intro hall
    refine ⟨fun p hp q hq ↦ ?_, fun r hr ↦ ?_⟩
    · have hk := hall (e (Sum.inl (⟨p, hp⟩, ⟨q, hq⟩)))
      simpa [A', b', mulVec, dotProduct, rowVec, rhsVal] using hk
    · have hk := hall (e (Sum.inr ⟨r, hr⟩))
      simpa [A', b', mulVec, dotProduct, rowVec, rhsVal] using hk

/-! ### Theorem 1: Projection of a Polyhedron is a Polyhedron -/

private lemma isConvexPolyhedron_finVecCast_image {m₁ m₂ : ℕ} (h : m₁ = m₂)
    {P : Set (Fin m₁ → ℝ)} (hP : TauCeti.IsConvexPolyhedron P) :
    TauCeti.IsConvexPolyhedron (finVecCast h '' P) := by
  subst h
  have hid : (finVecCast rfl : (Fin m₁ → ℝ) → (Fin m₁ → ℝ)) = id := by
    ext x i
    simp [finVecCast_apply]
  simpa [hid] using hP

private lemma isConvexPolyhedron_coordProj_one {n : ℕ} (h : 1 ≤ n)
    {P : Set (Fin n → ℝ)} (hP : TauCeti.IsConvexPolyhedron P) :
    TauCeti.IsConvexPolyhedron (coordProj n 1 h '' P) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m, A, b, rfl⟩ := isConvexPolyhedron_iff_exists_halfspacePolyhedron.mp hP
  obtain ⟨A', b', htail⟩ := exists_fourierMotzkin_halfspacePolyhedron A b
  have heq : coordProj (d + 1) 1 h '' (A.halfspacePolyhedron b) =
      finVecCast (by omega : d = d + 1 - 1) '' (Fin.tail '' (A.halfspacePolyhedron b)) := by
    ext z
    simp only [mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨Fin.tail x, ⟨x, hx, rfl⟩, ?_⟩
      ext i
      rw [finVecCast_apply, coordProj_apply]
      simp [Fin.tail, Fin.succ, Nat.add_comm]
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      ext i
      rw [finVecCast_apply, coordProj_apply]
      simp [Fin.tail, Fin.succ, Nat.add_comm]
  rw [heq, htail]
  exact isConvexPolyhedron_finVecCast_image _ (isConvexPolyhedron_halfspacePolyhedron A' b')

/-- **Projection theorem for polyhedra**: for every $k \le n$, the coordinate projection
$\pi_{n,k}(P)$ of a polyhedron $P \subseteq \mathbb{R}^n$ is a polyhedron in $\mathbb{R}^{n-k}$. -/
theorem isConvexPolyhedron_coordProj_image {n k : ℕ} (h : k ≤ n)
    {P : Set (Fin n → ℝ)} (hP : TauCeti.IsConvexPolyhedron P) :
    TauCeti.IsConvexPolyhedron (coordProj n k h '' P) := by
  induction k with
  | zero =>
    have heq : coordProj n 0 h '' P = finVecCast (by omega : n = n - 0) '' P := by
      ext y
      simp only [mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨x, hx, ?_⟩
        ext i
        rw [finVecCast_apply, coordProj_apply]
        simp
      · rintro ⟨x, hx, rfl⟩
        refine ⟨x, hx, ?_⟩
        ext i
        rw [finVecCast_apply, coordProj_apply]
        simp
    rw [heq]
    exact isConvexPolyhedron_finVecCast_image _ hP
  | succ k ih =>
    have hk : k ≤ n := by omega
    have hstep := coordProj_step h
    have himg : coordProj n (k + 1) h '' P =
        finVecCast (by omega : n - k - 1 = n - (k + 1)) ''
          (coordProj (n - k) 1 (by omega) '' (coordProj n k hk '' P)) := by
      rw [hstep]
      ext z
      simp [Set.mem_image]
    rw [himg]
    exact isConvexPolyhedron_finVecCast_image _
      (isConvexPolyhedron_coordProj_one (by omega) (ih hk))

/-- Block-coordinate projection $\mathbb{R}^{p+n} \to \mathbb{R}^n$ sending
$\binom{\mathbf{y}}{\mathbf{x}} \mapsto \mathbf{x}$. -/
def appendProj (p n : ℕ) : (Fin (p + n) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun z i := z (Fin.natAdd p i)
  map_add' z₁ z₂ := by ext i; rfl
  map_smul' r z := by ext i; rfl

@[simp, grind =]
lemma appendProj_apply {p n : ℕ} (z : Fin (p + n) → ℝ) (i : Fin n) :
    appendProj p n z i = z (Fin.natAdd p i) :=
  id rfl

/-- Evaluating `appendProj p n` on a block vector `Fin.append y x` recovers `x`. -/
@[simp]
theorem appendProj_append {p n : ℕ} (y : Fin p → ℝ) (x : Fin n → ℝ) :
    appendProj p n (Fin.append y x) = x := by
  ext i
  simp [appendProj_apply]

/-- The block-coordinate projection $\binom{\mathbf{y}}{\mathbf{x}} \mapsto \mathbf{x}$ of any
polyhedron $P \subseteq \mathbb{R}^{p+n}$ is a polyhedron in $\mathbb{R}^n$. -/
theorem isConvexPolyhedron_appendProj_image {p n : ℕ}
    {P : Set (Fin (p + n) → ℝ)} (hP : TauCeti.IsConvexPolyhedron P) :
    TauCeti.IsConvexPolyhedron (appendProj p n '' P) := by
  have heq : appendProj p n '' P =
      finVecCast (Nat.add_sub_cancel_left p n) ''
        (coordProj (p + n) p (Nat.le_add_right p n) '' P) := by
    ext x
    simp only [mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨coordProj (p + n) p (Nat.le_add_right p n) z, ⟨z, hz, rfl⟩, ?_⟩
      ext i
      simp [finVecCast_apply, coordProj_apply, appendProj_apply, Fin.natAdd]
    · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨z, hz, ?_⟩
      ext i
      simp [finVecCast_apply, coordProj_apply, appendProj_apply, Fin.natAdd]
  rw [heq]
  exact isConvexPolyhedron_finVecCast_image _
    (isConvexPolyhedron_coordProj_image (Nat.le_add_right p n) hP)

end Papers.arxiv_2212_00221
