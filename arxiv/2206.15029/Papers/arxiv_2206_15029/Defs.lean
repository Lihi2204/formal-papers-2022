module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Praise Adeyemo, Balazs Szendroi, "Refined
   Ehrhart series and bigraded rings", arXiv:2206.15029, https://arxiv.org/abs/2206.15029.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import PaperLib.Combinatorics.Derangements.MajorIndex
public import PaperLib.Combinatorics.LatticePolytope.Ehrhart
public import PaperLib.RingTheory.GradedAlgebra.HilbertReduction
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
public import TauCeti.Analysis.Convex.CoordinateSimplex

import PaperLib.Combinatorics.LatticePolytope.LatticeSize
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Polytopes, Cone Semigroup Algebras, and Projective Toric Embeddings

Foundational geometric definitions and toric cone semigroup coordinate algebras for Adeyemo and
Szendrői, *Refined Ehrhart series and bigraded rings* (`arXiv:2206.15029v1`), formalized in Lean
with standard Lean axioms.

## Main declarations

- Lattice inner product and benchmark polytopes in $\mathbb{R}^d$:
  - `Papers.arxiv_2206_15029.intDot`, `Papers.arxiv_2206_15029.intDotHom`: standard integer
    dot product on `Fin d → ℤ` and its bundled additive homomorphism.
  - `Papers.arxiv_2206_15029.stdSimplex`: the unit coordinate $d$-simplex
    $\Delta_d = \mathrm{conv}\{0, e_1, \dots, e_d\}$, its dilation lattice points, and its
    $d + 1$ degree-$1$ lattice points.
  - `Papers.arxiv_2206_15029.crossPolytope`: the $d$-dimensional cross-polytope $\Xi_d$, its
    signed-vertex convex-hull presentation for $d \ge 1$, its $\ell^1$-ball characterization
    $\sum_j |x_j| \le 1$, its dilation lattice points, and its $2d + 1$ degree-$1$ lattice points.
  - `Papers.arxiv_2206_15029.unitHypercube`: the $d$-dimensional unit hypercube
    $C_d = [0, 1]^d$, its $\{0, 1\}$-vertex convex-hull presentation, its dilation lattice-point
    equivalence with `Fin d → Fin (r + 1)`, and its $2^d$ degree-$1$ lattice points.
- Cone semigroup, graded coordinate ring $R_\Sigma$, normality, and projective toric embedding:
  - `Papers.arxiv_2206_15029.polytopeConeMonoid`, `Papers.arxiv_2206_15029.PolytopeRing`,
    `Papers.arxiv_2206_15029.coneMonomial`: the semigroup $\{(r, v) \mid v \in r\Sigma \cap
    \mathbb{Z}^d\}$, the semigroup algebra $R_\Sigma$, and its monomial basis elements
    $x_{v, r}$ satisfying $x_{v, r} \cdot x_{v', r'} = x_{v + v', r + r'}$.
  - `Papers.arxiv_2206_15029.polytopeGrading`, `Papers.arxiv_2206_15029.polytopeGradingBasis`,
    `Papers.arxiv_2206_15029.polytopeGradingZeroEquiv`,
    `Papers.arxiv_2206_15029.hilbertSeries_polytopeGrading`: the $\mathbb{N}$-grading on
    $R_\Sigma$, monomial basis of each piece $R_{\Sigma, r}$, isomorphism $R_{\Sigma, 0} \cong k$,
    and equality between the Hilbert series of $R_\Sigma$ and the Ehrhart series of $\Sigma$.
  - `Papers.arxiv_2206_15029.IsNormalLatticePolytope`,
    `Papers.arxiv_2206_15029.isNormalLatticePolytope_stdSimplex`,
    `Papers.arxiv_2206_15029.isNormalLatticePolytope_crossPolytope`,
    `Papers.arxiv_2206_15029.isNormalLatticePolytope_unitHypercube`: lattice polytope normality
    and proofs for $\Delta_d$, $\Xi_d$, and $C_d$.
  - `Papers.arxiv_2206_15029.FreePolytopeAlgebra`, `Papers.arxiv_2206_15029.polytopeEvalHom`,
    `Papers.arxiv_2206_15029.polytopeEvalGradedHom`,
    `Papers.arxiv_2206_15029.polytopeEvalHom_surjective_of_isNormal`,
    `Papers.arxiv_2206_15029.isStandardGraded_polytopeGrading_of_isNormal`,
    `Papers.arxiv_2206_15029.toricProjEmbedding`,
    `Papers.arxiv_2206_15029.isClosedImmersion_toricProjEmbedding`: the free polynomial algebra
    $S_\Sigma = k[x_{v, 1} \mid v \in \Sigma \cap \mathbb{Z}^d]$, evaluation $S_\Sigma \to
    R_\Sigma$, surjectivity and degree-$1$ generation under normality, and the closed immersion
    $\nu_\Sigma : \mathrm{Proj}\, R_\Sigma \hookrightarrow \mathrm{Proj}\, S_\Sigma$.

## Source correspondence

- `main.tex`:
  - Notation and §1.1 (Examples 1.1–1.3): `intDot`, `stdSimplex`, `crossPolytope`,
    `unitHypercube`.
  - §1.2 (toric geometry of polytopes): `polytopeConeMonoid`, `PolytopeRing`, `coneMonomial`,
    `coneMonomial_mul`, `polytopeGrading`, `polytopeGradingZeroEquiv`,
    `hilbertSeries_polytopeGrading`, `IsNormalLatticePolytope`,
    `isNormalLatticePolytope_stdSimplex`, `isNormalLatticePolytope_crossPolytope`,
    `isNormalLatticePolytope_unitHypercube`, `FreePolytopeAlgebra`, `polytopeEvalHom`,
    `polytopeEvalHom_surjective_of_isNormal`, `isStandardGraded_polytopeGrading_of_isNormal`,
    `toricProjEmbedding`, `isClosedImmersion_toricProjEmbedding`.
-/

@[expose] public section

open scoped Pointwise Polynomial PowerSeries LaurentPolynomial

namespace Papers.arxiv_2206_15029

/-! ### 1. Lattice Inner Product and Standard Polytopes in `Fin d → ℝ` -/

section LatticeInnerProduct

/-- Standard integer dot product $v \cdot a = \sum_{j = 1}^d v_j a_j$ on $\mathbb{Z}^d$. -/
def intDot {d : ℕ} (v a : Fin d → ℤ) : ℤ :=
  ∑ j : Fin d, v j * a j

/-- Definitional expansion of `intDot`. -/
theorem intDot_def {d : ℕ} (v a : Fin d → ℤ) :
    intDot v a = ∑ j : Fin d, v j * a j := rfl

/-- Symmetry of the integer dot product: $v \cdot a = a \cdot v$. -/
theorem intDot_comm {d : ℕ} (v a : Fin d → ℤ) : intDot v a = intDot a v :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Left zero law for `intDot`. -/
@[simp, grind =]
theorem intDot_zero_left {d : ℕ} (a : Fin d → ℤ) : intDot 0 a = 0 := by simp [intDot]

/-- Right zero law for `intDot`. -/
@[simp, grind =]
theorem intDot_zero_right {d : ℕ} (v : Fin d → ℤ) : intDot v 0 = 0 := by simp [intDot]

/-- Left additivity of `intDot`. -/
@[simp, grind =]
theorem intDot_add_left {d : ℕ} (u v a : Fin d → ℤ) :
    intDot (u + v) a = intDot u a + intDot v a := by
  simp [intDot, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `intDot`. -/
@[simp, grind =]
theorem intDot_add_right {d : ℕ} (v a b : Fin d → ℤ) :
    intDot v (a + b) = intDot v a + intDot v b := by
  simp [intDot, mul_add, Finset.sum_add_distrib]

/-- Left negation law for `intDot`. -/
@[simp, grind =]
theorem intDot_neg_left {d : ℕ} (v a : Fin d → ℤ) : intDot (-v) a = -intDot v a := by
  simp [intDot, Finset.sum_neg_distrib]

/-- Right negation law for `intDot`. -/
@[simp, grind =]
theorem intDot_neg_right {d : ℕ} (v a : Fin d → ℤ) : intDot v (-a) = -intDot v a := by
  simp [intDot, Finset.sum_neg_distrib]

/-- Left subtraction law for `intDot`. -/
@[simp, grind =]
theorem intDot_sub_left {d : ℕ} (u v a : Fin d → ℤ) :
    intDot (u - v) a = intDot u a - intDot v a := by
  rw [sub_eq_add_neg, intDot_add_left, intDot_neg_left, ← sub_eq_add_neg]

/-- Right subtraction law for `intDot`. -/
@[simp, grind =]
theorem intDot_sub_right {d : ℕ} (v a b : Fin d → ℤ) :
    intDot v (a - b) = intDot v a - intDot v b := by
  rw [sub_eq_add_neg, intDot_add_right, intDot_neg_right, ← sub_eq_add_neg]

/-- Left integer scalar-multiplication law for `intDot`. -/
@[grind =]
theorem intDot_smul_left {d : ℕ} (c : ℤ) (v a : Fin d → ℤ) :
    intDot (c • v) a = c * intDot v a := by
  simp [intDot, Finset.mul_sum, mul_assoc]

/-- Left natural scalar-multiplication law for `intDot`. -/
@[grind =]
theorem intDot_nsmul_left {d : ℕ} (n : ℕ) (v a : Fin d → ℤ) :
    intDot (n • v) a = (n : ℤ) * intDot v a := by
  simp [intDot, Finset.mul_sum, mul_assoc]

/-- Evaluation of `intDot` on a coordinate basis multiple `Pi.single j c` on the left. -/
@[simp, grind =]
theorem intDot_single_left {d : ℕ} (j : Fin d) (c : ℤ) (a : Fin d → ℤ) :
    intDot (Pi.single j c) a = c * a j := by simp [intDot, Pi.single_apply]

/-- Evaluation of `intDot` on a coordinate basis multiple `Pi.single j c` on the right. -/
@[simp, grind =]
theorem intDot_single_right {d : ℕ} (v : Fin d → ℤ) (j : Fin d) (c : ℤ) :
    intDot v (Pi.single j c) = v j * c := by simp [intDot, Pi.single_apply]

/-- Bundled additive homomorphism $v \mapsto v \cdot a$ on `Fin d → ℤ`. -/
def intDotHom {d : ℕ} (a : Fin d → ℤ) : (Fin d → ℤ) →+ ℤ where
  toFun v := intDot v a
  map_zero' := intDot_zero_left a
  map_add' u v := intDot_add_left u v a

/-- Definitional unfolding of `intDotHom`. -/
theorem intDotHom_def {d : ℕ} (a : Fin d → ℤ) :
    (intDotHom a : (Fin d → ℤ) → ℤ) = fun v ↦ intDot v a := rfl

/-- Pointwise evaluation of `intDotHom`. -/
@[simp, grind =]
theorem intDotHom_apply {d : ℕ} (a v : Fin d → ℤ) : intDotHom a v = intDot v a := rfl

/-- Linearity of `intDot` over finite sums in the first argument. -/
theorem intDot_sum_left {ι : Type*} {d : ℕ} (s : Finset ι) (f : ι → Fin d → ℤ)
    (a : Fin d → ℤ) :
    intDot (∑ i ∈ s, f i) a = ∑ i ∈ s, intDot (f i) a :=
  map_sum (intDotHom a) f s

end LatticeInnerProduct

section StandardPolytopes

/-! #### The standard $d$-simplex $\Delta_d$ -/

/-- The unit $d$-simplex $\Delta_d \subseteq \mathbb{R}^d$ spanned by the origin and the standard
basis vectors, realized via `TauCeti.coordinateSimplex (Fin d)`. -/
def stdSimplex (d : ℕ) : Set (Fin d → ℝ) :=
  TauCeti.coordinateSimplex (Fin d)

/-- Definitional unfolding of `stdSimplex`. -/
theorem stdSimplex_def (d : ℕ) : stdSimplex d = TauCeti.coordinateSimplex (Fin d) := rfl

/-- Membership in `stdSimplex d` holds iff all coordinates are nonnegative and sum to at most $1$.
-/
@[simp, grind =]
theorem mem_stdSimplex {d : ℕ} {x : Fin d → ℝ} :
    x ∈ stdSimplex d ↔ (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1 :=
  TauCeti.mem_coordinateSimplex (Fin d) x

/-- `stdSimplex d` equals the convex hull of $0$ and the standard basis vectors $e_1, \dots, e_d$.
-/
theorem stdSimplex_eq_convexHull (d : ℕ) :
    stdSimplex d =
      convexHull ℝ (insert (0 : Fin d → ℝ) (Set.range fun j : Fin d ↦ Pi.single j 1)) :=
  LatticePolytope.coordinateSimplex_eq_convexHull_single

/-- The standard $d$-simplex is nonempty for every $d \in \mathbb{N}$. -/
theorem stdSimplex_nonempty (d : ℕ) : (stdSimplex d).Nonempty := ⟨0, by simp⟩

/-- The standard $d$-simplex is compact. -/
theorem isCompact_stdSimplex (d : ℕ) : IsCompact (stdSimplex d) :=
  TauCeti.isCompact_coordinateSimplex (Fin d)

/-- The standard $d$-simplex is bounded. -/
theorem isBounded_stdSimplex (d : ℕ) : Bornology.IsBounded (stdSimplex d) :=
  (isCompact_stdSimplex d).isBounded

/-- The standard $d$-simplex is convex. -/
theorem convex_stdSimplex (d : ℕ) : Convex ℝ (stdSimplex d) :=
  TauCeti.convex_coordinateSimplex (Fin d)

/-- Lattice points in the $r$-th dilation of `stdSimplex d` are integer vectors with nonnegative
coordinates summing to at most $r$. -/
@[grind =]
theorem mem_latticeSet_stdSimplex {d r : ℕ} {z : Fin d → ℤ} :
    z ∈ LatticePolytope.latticeSet (stdSimplex d) r ↔ (∀ j, 0 ≤ z j) ∧ ∑ j, z j ≤ (r : ℤ) := by
  rw [LatticePolytope.mem_latticeSet, stdSimplex_def,
    LatticePolytope.mem_smul_coordinateSimplex_iff (Nat.cast_nonneg r)]
  refine ⟨fun ⟨h0, hs⟩ ↦ ⟨fun j ↦ by exact_mod_cast h0 j, ?_⟩,
    fun ⟨h0, hs⟩ ↦ ⟨fun j ↦ by exact_mod_cast h0 j, ?_⟩⟩
  · rw [← Int.cast_sum] at hs; exact_mod_cast hs
  · rw [← Int.cast_sum]; exact_mod_cast hs

/-- The degree-$1$ lattice points of `stdSimplex d` are $0$ and the standard basis vectors
$e_1, \dots, e_d$. -/
theorem latticeSet_stdSimplex_one (d : ℕ) :
    LatticePolytope.latticeSet (stdSimplex d) 1 =
      insert (0 : Fin d → ℤ) (Set.range fun j : Fin d ↦ Pi.single j (1 : ℤ)) := by
  ext z
  rw [mem_latticeSet_stdSimplex, Nat.cast_one, Set.mem_insert_iff, Set.mem_range]
  refine ⟨fun ⟨h0, hsum⟩ ↦ ?_, ?_⟩
  · by_cases hz : z = 0
    · exact Or.inl hz
    · obtain ⟨j, hj⟩ : ∃ j : Fin d, z j ≠ 0 := by
        by_contra h; push Not at h; exact hz (funext h)
      refine Or.inr ⟨j, funext fun i ↦ ?_⟩
      by_cases hij : i = j
      · subst hij; simp only [Pi.single_eq_same]
        have := Finset.single_le_sum (fun k _ ↦ h0 k) (Finset.mem_univ i)
        have := h0 i; omega
      · simp only [Pi.single_eq_of_ne hij]
        have hpair : z j + z i ≤ ∑ k : Fin d, z k := by
          rw [← Finset.sum_pair (Ne.symm hij)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ h0 k
        have := h0 j; have := h0 i; omega
  · rintro (rfl | ⟨j, rfl⟩)
    · simp
    · exact ⟨fun i ↦ by by_cases hij : i = j <;> simp [hij], by simp⟩

/-- The standard $d$-simplex contains exactly $d + 1$ integer lattice points. -/
@[grind =]
theorem ehrCount_stdSimplex_one (d : ℕ) : LatticePolytope.ehrCount (stdSimplex d) 1 = d + 1 := by
  rw [LatticePolytope.ehrCount_def, latticeSet_stdSimplex_one]
  have hnotMem : (0 : Fin d → ℤ) ∉ Set.range fun j : Fin d ↦ Pi.single j (1 : ℤ) := by
    rintro ⟨j, hj⟩; have h1 := congrFun hj j; simp at h1
  have hinj : Function.Injective (fun j : Fin d ↦ Pi.single j (1 : ℤ)) := fun i j hij ↦ by
    by_contra hne; have h1 := congrFun hij i; simp [hne] at h1
  rw [Set.ncard_insert_of_notMem hnotMem (Set.finite_range _), Set.ncard_range_of_injective hinj,
    Nat.card_fin, add_comm]

/-! #### The $d$-dimensional cross-polytope $\Xi_d$ -/

/-- The $d$-dimensional cross-polytope $\Xi_d \subseteq \mathbb{R}^d$, defined as the convex hull
of the origin together with the standard basis vectors and their negatives (including $0$ ensures
$\Xi_0 = \{0\}$ is nonempty, while $0 = \frac{1}{2} e_1 + \frac{1}{2}(-e_1)$ is redundant for
$d \ge 1$). -/
def crossPolytope (d : ℕ) : Set (Fin d → ℝ) :=
  convexHull ℝ
    ({0} ∪ Set.range (fun j : Fin d ↦ Pi.single j (1 : ℝ)) ∪
      Set.range (fun j : Fin d ↦ -Pi.single j (1 : ℝ)))

/-- Definitional unfolding of `crossPolytope`. -/
theorem crossPolytope_def (d : ℕ) :
    crossPolytope d =
      convexHull ℝ
        ({0} ∪ Set.range (fun j : Fin d ↦ Pi.single j (1 : ℝ)) ∪
          Set.range (fun j : Fin d ↦ -Pi.single j (1 : ℝ))) := rfl

/-- For $d \ge 1$, `crossPolytope d` is the convex hull of the unit coordinate vectors and their
negatives alone. -/
theorem crossPolytope_eq_convexHull_signed {d : ℕ} (hd : 1 ≤ d) :
    crossPolytope d =
      convexHull ℝ
        (Set.range (fun j : Fin d ↦ Pi.single j (1 : ℝ)) ∪
          Set.range (fun j : Fin d ↦ -Pi.single j (1 : ℝ))) := by
  let S : Set (Fin d → ℝ) :=
    Set.range (fun j : Fin d ↦ Pi.single j (1 : ℝ)) ∪
      Set.range (fun j : Fin d ↦ -Pi.single j (1 : ℝ))
  refine Set.Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ S)) (convexHull_mono ?_)
  · rintro x ((rfl | hx) | hx)
    · let j₀ : Fin d := ⟨0, hd⟩
      have hpos : Pi.single j₀ (1 : ℝ) ∈ convexHull ℝ S :=
        subset_convexHull ℝ S (Or.inl ⟨j₀, rfl⟩)
      have hneg : -Pi.single j₀ (1 : ℝ) ∈ convexHull ℝ S :=
        subset_convexHull ℝ S (Or.inr ⟨j₀, rfl⟩)
      simpa [← smul_add] using (convex_convexHull ℝ S) hpos hneg (a := (1 / 2 : ℝ))
        (b := (1 / 2 : ℝ)) (by positivity) (by positivity) (by norm_num)
    · exact subset_convexHull ℝ S (Or.inl hx)
    · exact subset_convexHull ℝ S (Or.inr hx)
  · rintro x (hx | hx)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx

/-- Exact $\ell^1$-ball characterization of `crossPolytope d`: $x \in \Xi_d$ if and only if
$\sum_{j = 1}^d |x_j| \le 1$. -/
@[simp, grind =]
theorem mem_crossPolytope {d : ℕ} {x : Fin d → ℝ} :
    x ∈ crossPolytope d ↔ ∑ j : Fin d, |x j| ≤ 1 := by
  let V : Set (Fin d → ℝ) :=
    {0} ∪ Set.range (fun j : Fin d ↦ Pi.single j (1 : ℝ)) ∪
      Set.range (fun j : Fin d ↦ -Pi.single j (1 : ℝ))
  constructor
  · have hconvB : Convex ℝ {y : Fin d → ℝ | ∑ j : Fin d, |y j| ≤ 1} := by
      intro y hy z hz a b ha hb hab
      change ∑ j : Fin d, |a * y j + b * z j| ≤ 1
      calc ∑ j : Fin d, |a * y j + b * z j|
          ≤ ∑ j : Fin d, (a * |y j| + b * |z j|) :=
            Finset.sum_le_sum fun j _ ↦ (abs_add_le _ _).trans <| by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ = a * (∑ j : Fin d, |y j|) + b * ∑ j : Fin d, |z j| := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hy ha)
            (mul_le_mul_of_nonneg_left hz hb)
        _ = 1 := by linarith
    refine fun hx ↦ convexHull_min (fun y hy ↦ ?_) hconvB hx
    rcases hy with ((rfl | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · simp
    · change ∑ i : Fin d, |Pi.single j (1 : ℝ) i| ≤ 1
      rw [Finset.sum_eq_single j] <;> simp +contextual
    · change ∑ i : Fin d, |(-Pi.single j (1 : ℝ)) i| ≤ 1
      rw [Finset.sum_eq_single j] <;> simp +contextual
  · intro hsum
    let v : Fin d → Fin d → ℝ := fun j ↦
      if 0 ≤ x j then Pi.single j (1 : ℝ) else -Pi.single j (1 : ℝ)
    let w : Option (Fin d) → ℝ := Option.elim' (1 - ∑ j : Fin d, |x j|) (fun j ↦ |x j|)
    let u : Option (Fin d) → Fin d → ℝ := Option.elim' 0 v
    have hw0 : ∀ o ∈ (Finset.univ : Finset (Option (Fin d))), 0 ≤ w o := by
      rintro (_ | j) _
      · dsimp [w]; linarith
      · exact abs_nonneg (x j)
    have hw1 : ∑ o : Option (Fin d), w o = 1 := by rw [Fintype.sum_option]; simp [w]
    have hu : ∀ o ∈ (Finset.univ : Finset (Option (Fin d))), u o ∈ convexHull ℝ V := by
      rintro (_ | j) _
      · exact subset_convexHull ℝ V (Or.inl (Or.inl rfl))
      · dsimp [u, v]; split_ifs
        · exact subset_convexHull ℝ V (Or.inl (Or.inr ⟨j, rfl⟩))
        · exact subset_convexHull ℝ V (Or.inr ⟨j, rfl⟩)
    have hx_eq : ∑ o : Option (Fin d), w o • u o = x := by
      rw [Fintype.sum_option]; funext i
      simp only [Option.elim'_none, Option.elim'_some, smul_zero, zero_add, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, w, u]
      rw [Finset.sum_eq_single i]
      · dsimp [v]; split_ifs with hi
        · simp [abs_of_nonneg hi]
        · simp [abs_of_neg (not_le.mp hi)]
      · intro j _ hji; dsimp [v]; split_ifs <;> simp [Ne.symm hji]
      · simp
    rw [crossPolytope_def, ← hx_eq]
    exact (convex_convexHull ℝ V).sum_mem hw0 hw1 hu

/-- The cross-polytope $\Xi_d$ is nonempty for every $d \in \mathbb{N}$. -/
theorem crossPolytope_nonempty (d : ℕ) : (crossPolytope d).Nonempty := ⟨0, by simp⟩

/-- The cross-polytope $\Xi_d$ is convex. -/
theorem convex_crossPolytope (d : ℕ) : Convex ℝ (crossPolytope d) := convex_convexHull ℝ _

/-- The cross-polytope $\Xi_d$ is bounded. -/
theorem isBounded_crossPolytope (d : ℕ) : Bornology.IsBounded (crossPolytope d) := by
  refine (Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)).mpr ⟨1, fun x hx ↦ ?_⟩
  rw [mem_crossPolytope] at hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro j; rw [Real.norm_eq_abs]
  exact (Finset.single_le_sum (fun i _ ↦ abs_nonneg (x i)) (Finset.mem_univ j)).trans hx

/-- Membership in a nonnegative real dilation $l \cdot \Xi_d$ of `crossPolytope d`. -/
theorem mem_smul_crossPolytope_iff {d : ℕ} {l : ℝ} (hl : 0 ≤ l) {x : Fin d → ℝ} :
    x ∈ l • crossPolytope d ↔ ∑ j : Fin d, |x j| ≤ l := by
  rcases hl.eq_or_lt with rfl | hl_pos
  · rw [Set.zero_smul_set (crossPolytope_nonempty d), Set.mem_zero]
    refine ⟨by rintro rfl; simp, fun h ↦ funext fun j ↦ abs_eq_zero.mp <| le_antisymm ?_
      (abs_nonneg _)⟩
    exact (Finset.single_le_sum (fun i _ ↦ abs_nonneg (x i)) (Finset.mem_univ j)).trans h
  · rw [Set.mem_smul_set_iff_inv_smul_mem₀ hl_pos.ne', mem_crossPolytope]
    have hsum : (∑ j : Fin d, |(l⁻¹ • x) j|) = (∑ j : Fin d, |x j|) / l := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hl_pos, div_eq_inv_mul]
    rw [hsum, div_le_one hl_pos]

/-- Lattice points in the $r$-th dilation of `crossPolytope d` are characterized by
$\sum_{j = 1}^d |z_j| \le r$ in $\mathbb{Z}$. -/
@[grind =]
theorem mem_latticeSet_crossPolytope {d r : ℕ} {z : Fin d → ℤ} :
    z ∈ LatticePolytope.latticeSet (crossPolytope d) r ↔ ∑ j : Fin d, |z j| ≤ (r : ℤ) := by
  rw [LatticePolytope.mem_latticeSet, mem_smul_crossPolytope_iff (Nat.cast_nonneg r)]
  have hcast : (∑ j : Fin d, |(z j : ℝ)|) = ((∑ j : Fin d, |z j| : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast]
  exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩

/-- Equivalent `natAbs` characterization of lattice points in the $r$-th dilation of
`crossPolytope d`. -/
theorem mem_latticeSet_crossPolytope_iff_natAbs {d r : ℕ} {z : Fin d → ℤ} :
    z ∈ LatticePolytope.latticeSet (crossPolytope d) r ↔ ∑ j : Fin d, (z j).natAbs ≤ r := by
  rw [mem_latticeSet_crossPolytope]
  have hcast : (∑ j : Fin d, |z j|) = ((∑ j : Fin d, (z j).natAbs : ℕ) : ℤ) := by
    rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun j _ ↦ (Int.natCast_natAbs (z j)).symm
  rw [hcast, Nat.cast_le]

/-- The degree-$1$ lattice points of `crossPolytope d` are $0$ and $\pm e_j$ ($1 \le j \le d$). -/
theorem latticeSet_crossPolytope_one (d : ℕ) :
    LatticePolytope.latticeSet (crossPolytope d) 1 =
      {0} ∪ Set.range (fun j : Fin d ↦ Pi.single j (1 : ℤ)) ∪
        Set.range (fun j : Fin d ↦ -Pi.single j (1 : ℤ)) := by
  ext z
  rw [mem_latticeSet_crossPolytope_iff_natAbs]
  refine ⟨fun hsum ↦ ?_, ?_⟩
  · by_cases hz : z = 0
    · exact Or.inl (Or.inl hz)
    · obtain ⟨j, hj⟩ : ∃ j : Fin d, z j ≠ 0 := by
        by_contra h; push Not at h; exact hz (funext h)
      have hj1 : 1 ≤ (z j).natAbs := Int.natAbs_pos.mpr hj
      have hzero : ∀ i : Fin d, i ≠ j → z i = 0 := fun i hij ↦ by
        have hpair : ∑ k ∈ ({j, i} : Finset (Fin d)), (z k).natAbs ≤ ∑ k : Fin d, (z k).natAbs :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        rw [Finset.sum_pair (Ne.symm hij)] at hpair
        exact Int.natAbs_eq_zero.mp (by omega)
      have hj_eq : (z j).natAbs = 1 := by
        have := Finset.single_le_sum (f := fun k : Fin d ↦ (z k).natAbs)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        omega
      rcases Int.natAbs_eq_iff.mp hj_eq with hj_pos | hj_neg
      · refine Or.inl (Or.inr ⟨j, funext fun i ↦ ?_⟩)
        by_cases hij : i = j
        · subst hij; simp [hj_pos]
        · simp [hij, hzero i hij]
      · refine Or.inr ⟨j, funext fun i ↦ ?_⟩
        by_cases hij : i = j
        · subst hij; simp [hj_neg]
        · simp [hij, hzero i hij]
  · rintro ((rfl | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · simp
    · rw [Finset.sum_eq_single j] <;> simp +contextual
    · rw [Finset.sum_eq_single j] <;> simp +contextual

/-- The cross-polytope $\Xi_d$ contains exactly $2d + 1$ integer lattice points. -/
@[simp, grind =]
theorem ehrCount_crossPolytope_one (d : ℕ) :
    LatticePolytope.ehrCount (crossPolytope d) 1 = 2 * d + 1 := by
  let f : Option (Fin d ⊕ Fin d) → LatticePolytope.latticeSet (crossPolytope d) 1 := fun
    | none => ⟨0, by rw [latticeSet_crossPolytope_one]; exact Or.inl (Or.inl rfl)⟩
    | some (Sum.inl j) =>
      ⟨Pi.single j 1, by rw [latticeSet_crossPolytope_one]; exact Or.inl (Or.inr ⟨j, rfl⟩)⟩
    | some (Sum.inr j) =>
      ⟨-Pi.single j 1, by rw [latticeSet_crossPolytope_one]; exact Or.inr ⟨j, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · have hval : (f a).1 = (f b).1 := congrArg Subtype.val hab
      rcases a with _ | (i | i) <;> rcases b with _ | (j | j)
      · rfl
      · exfalso; have := congrFun hval j; simp [f] at this
      · exfalso; have := congrFun hval j; simp [f] at this
      · exfalso; have := congrFun hval i; simp [f] at this
      · congr 2; by_contra hij; have := congrFun hval i; simp [f, hij] at this
      · exfalso; have h1 := congrFun hval i; by_cases hij : i = j <;> simp [f, hij] at h1
      · exfalso; have := congrFun hval i; simp [f] at this
      · exfalso; have h1 := congrFun hval i; by_cases hij : i = j <;> simp [f, hij] at h1
      · congr 2; by_contra hij; have := congrFun hval i; simp [f, hij] at this
    · rw [latticeSet_crossPolytope_one] at hz
      rcases hz with ((rfl | ⟨j, rfl⟩) | ⟨j, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some (Sum.inl j), rfl⟩
      · exact ⟨some (Sum.inr j), rfl⟩
  rw [LatticePolytope.ehrCount_def, ← Nat.card_coe_set_eq,
    ← Nat.card_congr (Equiv.ofBijective f hbij)]
  simp [two_mul]

/-! #### The $d$-dimensional unit hypercube $C_d$ -/

/-- The unit $d$-hypercube $C_d = [0, 1]^d \subseteq \mathbb{R}^d$. -/
def unitHypercube (d : ℕ) : Set (Fin d → ℝ) :=
  {x : Fin d → ℝ | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `unitHypercube`. -/
theorem unitHypercube_def (d : ℕ) :
    unitHypercube d = {x : Fin d → ℝ | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} := rfl

/-- `unitHypercube d` equals the pointwise interval `Set.Icc 0 1` in `Fin d → ℝ`. -/
theorem unitHypercube_eq_Icc (d : ℕ) : unitHypercube d = Set.Icc (0 : Fin d → ℝ) 1 := by
  ext x; simp [unitHypercube, Set.mem_Icc, Pi.le_def, forall_and]

/-- Coordinatewise membership characterization for `unitHypercube d`. -/
@[simp, grind =]
theorem mem_unitHypercube {d : ℕ} {x : Fin d → ℝ} :
    x ∈ unitHypercube d ↔ ∀ j, 0 ≤ x j ∧ x j ≤ 1 := Iff.rfl

/-- `unitHypercube d` is the convex hull of its $2^d$ indicator $\{0, 1\}$-vertices. -/
theorem unitHypercube_eq_convexHull (d : ℕ) :
    unitHypercube d =
      convexHull ℝ (Set.range fun s : Finset (Fin d) ↦ fun j : Fin d ↦
        if j ∈ s then (1 : ℝ) else 0) := by
  let V : Set (Fin d → ℝ) :=
    Set.range fun s : Finset (Fin d) ↦ fun j : Fin d ↦ if j ∈ s then (1 : ℝ) else 0
  have hconvCube : Convex ℝ (unitHypercube d) := by
    rw [unitHypercube_eq_Icc]; exact convex_Icc 0 1
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (convexHull_min ?_ hconvCube)
  · let w : Finset (Fin d) → ℝ := fun s ↦ ∏ j : Fin d, (if j ∈ s then x j else 1 - x j)
    let v : Finset (Fin d) → Fin d → ℝ := fun s j ↦ if j ∈ s then (1 : ℝ) else 0
    have hw_eq : ∀ s : Finset (Fin d), w s = (∏ j ∈ s, x j) * ∏ j ∈ sᶜ, (1 - x j) := fun s ↦ by
      dsimp only [w]
      rw [← Finset.prod_compl_mul_prod s, mul_comm]
      congr 1
      · exact Finset.prod_congr rfl fun j hj ↦ by simp [hj]
      · exact Finset.prod_congr rfl fun j hj ↦ by simp [Finset.mem_compl.mp hj]
    have hw0 : ∀ s ∈ (Finset.univ : Finset (Finset (Fin d))), 0 ≤ w s := fun s _ ↦
      Finset.prod_nonneg fun j _ ↦ by
        split_ifs
        · exact (hx j).1
        · linarith [(hx j).2]
    have hw1 : ∑ s : Finset (Fin d), w s = 1 := by
      simp_rw [hw_eq, ← Fintype.prod_add]
      exact Finset.prod_eq_one fun j _ ↦ add_sub_cancel _ _
    have hx_sum : ∑ s : Finset (Fin d), w s • v s = x := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v]
      let g : Fin d → ℝ := fun a ↦ if a = i then 0 else 1 - x a
      have hterm : ∀ s : Finset (Fin d),
          w s * (if i ∈ s then (1 : ℝ) else 0) = (∏ a ∈ s, x a) * ∏ a ∈ sᶜ, g a := fun s ↦ by
        rw [hw_eq]
        by_cases hi : i ∈ s
        · rw [ite_eq_left hi, mul_one]
          congr 1; exact Finset.prod_congr rfl fun a ha ↦ by
            simp [g, show a ≠ i from fun h ↦ Finset.mem_compl.mp ha (h ▸ hi)]
        · rw [ite_eq_right hi, mul_zero,
            Finset.prod_eq_zero (Finset.mem_compl.mpr hi) (by simp [g]), mul_zero]
      simp_rw [hterm, ← Fintype.prod_add]
      rw [Finset.prod_eq_single i] <;> simp +contextual [g]
    rw [← hx_sum]
    exact (convex_convexHull ℝ V).sum_mem hw0 hw1 fun s _ ↦ subset_convexHull ℝ V ⟨s, rfl⟩
  · rintro _ ⟨s, rfl⟩ j; dsimp; split_ifs <;> norm_num

/-- The unit hypercube $C_d$ is nonempty for every $d \in \mathbb{N}$. -/
theorem unitHypercube_nonempty (d : ℕ) : (unitHypercube d).Nonempty :=
  ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

/-- The unit hypercube $C_d$ is compact. -/
theorem isCompact_unitHypercube (d : ℕ) : IsCompact (unitHypercube d) := by
  rw [unitHypercube_eq_Icc]; exact isCompact_Icc

/-- The unit hypercube $C_d$ is bounded. -/
theorem isBounded_unitHypercube (d : ℕ) : Bornology.IsBounded (unitHypercube d) :=
  (isCompact_unitHypercube d).isBounded

/-- The unit hypercube $C_d$ is convex. -/
theorem convex_unitHypercube (d : ℕ) : Convex ℝ (unitHypercube d) := by
  rw [unitHypercube_eq_Icc]; exact convex_Icc 0 1

/-- Lattice points in the $r$-th dilation of `unitHypercube d` are integer vectors in
$\{0, \dots, r\}^d$. -/
@[grind =]
theorem mem_latticeSet_unitHypercube {d r : ℕ} {z : Fin d → ℤ} :
    z ∈ LatticePolytope.latticeSet (unitHypercube d) r ↔ ∀ j, 0 ≤ z j ∧ z j ≤ (r : ℤ) := by
  rw [LatticePolytope.mem_latticeSet, unitHypercube_eq_Icc,
    LatticePolytope.mem_smul_unitCube_iff (Nat.cast_nonneg r)]
  exact forall_congr' fun _ ↦ ⟨fun ⟨h0, hr⟩ ↦ ⟨by exact_mod_cast h0, by exact_mod_cast hr⟩,
    fun ⟨h0, hr⟩ ↦ ⟨by exact_mod_cast h0, by exact_mod_cast hr⟩⟩

/-- Canonical equivalence between the lattice points of $r C_d$ and `Fin d → Fin (r + 1)`. -/
def latticeSetUnitHypercubeEquiv (d r : ℕ) :
    LatticePolytope.latticeSet (unitHypercube d) r ≃ (Fin d → Fin (r + 1)) where
  toFun z j := ⟨(z.1 j).toNat, by have := (mem_latticeSet_unitHypercube.mp z.2) j; omega⟩
  invFun f := ⟨fun j ↦ (f j : ℤ), mem_latticeSet_unitHypercube.mpr fun j ↦
    ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ (f j).isLt⟩⟩
  left_inv z := Subtype.ext <| funext fun j ↦
    Int.toNat_of_nonneg ((mem_latticeSet_unitHypercube.mp z.2) j).1
  right_inv f := funext fun j ↦ Fin.ext (Int.toNat_natCast (f j).1)

/-- Pointwise evaluation of `latticeSetUnitHypercubeEquiv`. -/
@[simp, grind =]
theorem latticeSetUnitHypercubeEquiv_apply {d r : ℕ}
    (z : LatticePolytope.latticeSet (unitHypercube d) r) (j : Fin d) :
    (latticeSetUnitHypercubeEquiv d r z j : ℕ) = (z.1 j).toNat := rfl

/-- Pointwise evaluation of `latticeSetUnitHypercubeEquiv.symm`. -/
@[simp, grind =]
theorem latticeSetUnitHypercubeEquiv_symm_apply {d r : ℕ}
    (f : Fin d → Fin (r + 1)) (j : Fin d) :
    ((latticeSetUnitHypercubeEquiv d r).symm f).1 j = (f j : ℤ) := rfl

/-- Ehrhart count of the unit hypercube: $|r C_d \cap \mathbb{Z}^d| = (r + 1)^d$. -/
@[simp, grind =]
theorem ehrCount_unitHypercube (d r : ℕ) :
    LatticePolytope.ehrCount (unitHypercube d) r = (r + 1) ^ d := by
  rw [LatticePolytope.ehrCount_def, ← Nat.card_coe_set_eq,
    Nat.card_congr (latticeSetUnitHypercubeEquiv d r)]
  simp

/-- The degree-$1$ lattice points of `unitHypercube d` are the $\{0, 1\}$-vectors in $\mathbb{Z}^d$.
-/
theorem latticeSet_unitHypercube_one (d : ℕ) :
    LatticePolytope.latticeSet (unitHypercube d) 1 =
      {z : Fin d → ℤ | ∀ j, z j = 0 ∨ z j = 1} := by
  ext z
  rw [mem_latticeSet_unitHypercube, Nat.cast_one, Set.mem_ofPred_eq]
  exact forall_congr' fun _ ↦ by omega

/-- The unit hypercube $C_d$ contains $2^d$ integer lattice points. -/
theorem ehrCount_unitHypercube_one (d : ℕ) :
    LatticePolytope.ehrCount (unitHypercube d) 1 = 2 ^ d := by simp

end StandardPolytopes

/-! ### 2. Polytope Cone Semigroup, Graded Coordinate Ring $R_\Sigma$, Normality, and `Proj` -/

section PolytopeConeAndRing

/-- For any convex subset $P \subseteq \mathbb{R}^d$, lattice points in $r P$ and $r' P$ add to a
lattice point in $(r + r') P$. -/
theorem latticeSet_add_mem {d : ℕ} {P : Set (Fin d → ℝ)} (hconv : Convex ℝ P) {r r' : ℕ}
    {v v' : Fin d → ℤ} (hv : v ∈ LatticePolytope.latticeSet P r)
    (hv' : v' ∈ LatticePolytope.latticeSet P r') :
    v + v' ∈ LatticePolytope.latticeSet P (r + r') := by
  rcases hv with ⟨x, hx, hrx⟩
  rcases hv' with ⟨y, hy, hry⟩
  by_cases hrr : r + r' = 0
  · obtain ⟨rfl, rfl⟩ : r = 0 ∧ r' = 0 := by omega
    refine ⟨x, hx, funext fun j ↦ ?_⟩
    have hjx := congrFun hrx j
    have hjy := congrFun hry j
    simp only [Nat.add_zero, Nat.cast_zero, Pi.smul_apply, zero_smul, Pi.add_apply,
      Int.cast_add] at hjx hjy ⊢
    linarith
  · have hpos : (0 : ℝ) < ((r + r' : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrr)
    let S : ℝ := ((r + r' : ℕ) : ℝ)
    have ha : 0 ≤ (r : ℝ) / S := div_nonneg (Nat.cast_nonneg r) hpos.le
    have hb : 0 ≤ (r' : ℝ) / S := div_nonneg (Nat.cast_nonneg r') hpos.le
    have hab : (r : ℝ) / S + (r' : ℝ) / S = 1 := by
      dsimp only [S]; rw [← add_div, div_eq_one_iff_eq hpos.ne']; push_cast; rfl
    refine ⟨((r : ℝ) / S) • x + ((r' : ℝ) / S) • y, hconv hx hy ha hb hab, funext fun j ↦ ?_⟩
    have hjx := congrFun hrx j
    have hjy := congrFun hry j
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Int.cast_add] at hjx hjy ⊢
    change S * ((r : ℝ) / S * x j + (r' : ℝ) / S * y j) = (v j : ℝ) + (v' j : ℝ)
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hpos.ne', ← mul_assoc,
      mul_div_cancel₀ _ hpos.ne', hjx, hjy]

/-- Iterated sum of lattice points across dilations of a nonempty convex subset $P \subseteq
\mathbb{R}^d$. -/
theorem latticeSet_sum_mem {ι : Type*} {d : ℕ} {P : Set (Fin d → ℝ)} (hP : P.Nonempty)
    (hconv : Convex ℝ P) (s : Finset ι) (r : ι → ℕ) (v : ι → Fin d → ℤ)
    (hv : ∀ i ∈ s, v i ∈ LatticePolytope.latticeSet P (r i)) :
    (∑ i ∈ s, v i) ∈ LatticePolytope.latticeSet P (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [LatticePolytope.latticeSet_zero_of_nonempty hP]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact latticeSet_add_mem hconv (hv a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hv i (Finset.mem_insert_of_mem hi))

/-- The additive submonoid $\{(r, v) \in \mathbb{N} \times \mathbb{Z}^d \mid v \in r P \cap
\mathbb{Z}^d\}$ of lattice points in the cone over a nonempty convex subset $P \subseteq
\mathbb{R}^d$. -/
def polytopeConeMonoid {d : ℕ} (P : Set (Fin d → ℝ)) (hP : P.Nonempty)
    (hconv : Convex ℝ P) : AddSubmonoid (ℕ × (Fin d → ℤ)) where
  carrier := {p : ℕ × (Fin d → ℤ) | p.2 ∈ LatticePolytope.latticeSet P p.1}
  zero_mem' := by
    change (0 : Fin d → ℤ) ∈ LatticePolytope.latticeSet P 0
    rw [LatticePolytope.latticeSet_zero_of_nonempty hP]; exact Set.mem_singleton 0
  add_mem' hp hq := latticeSet_add_mem hconv hp hq

/-- Definitional carrier of `polytopeConeMonoid`. -/
theorem polytopeConeMonoid_def {d : ℕ} (P : Set (Fin d → ℝ)) (hP : P.Nonempty)
    (hconv : Convex ℝ P) :
    (polytopeConeMonoid P hP hconv : Set (ℕ × (Fin d → ℤ))) =
      {p : ℕ × (Fin d → ℤ) | p.2 ∈ LatticePolytope.latticeSet P p.1} := rfl

/-- Membership in `polytopeConeMonoid P hP hconv` holds iff `p.2 ∈ latticeSet P p.1`. -/
@[simp, grind =]
theorem mem_polytopeConeMonoid {d : ℕ} {P : Set (Fin d → ℝ)} {hP : P.Nonempty}
    {hconv : Convex ℝ P} {p : ℕ × (Fin d → ℤ)} :
    p ∈ polytopeConeMonoid P hP hconv ↔ p.2 ∈ LatticePolytope.latticeSet P p.1 := Iff.rfl

/-- The toric cone coordinate algebra $R_P = k[x_{v, r} \mid r \ge 0,\; v \in r P \cap
\mathbb{Z}^d]$ of a nonempty convex subset $P \subseteq \mathbb{R}^d$ over a commutative semiring
$k$. -/
abbrev PolytopeRing (k : Type*) [CommSemiring k] {d : ℕ} (P : Set (Fin d → ℝ))
    (hP : P.Nonempty) (hconv : Convex ℝ P) :=
  AddMonoidAlgebra k (polytopeConeMonoid P hP hconv)

/-- The basis monomial $x_{v, r} \in R_P$ corresponding to a dilation $r \in \mathbb{N}$ and a
lattice point $v \in r P \cap \mathbb{Z}^d$. -/
noncomputable def coneMonomial (k : Type*) [CommSemiring k] {d : ℕ} (P : Set (Fin d → ℝ))
    (hP : P.Nonempty) (hconv : Convex ℝ P) (r : ℕ) (v : Fin d → ℤ)
    (hv : v ∈ LatticePolytope.latticeSet P r) : PolytopeRing k P hP hconv :=
  AddMonoidAlgebra.single ⟨(r, v), hv⟩ 1

/-- Definitional unfolding of `coneMonomial`. -/
theorem coneMonomial_def (k : Type*) [CommSemiring k] {d : ℕ} (P : Set (Fin d → ℝ))
    (hP : P.Nonempty) (hconv : Convex ℝ P) (r : ℕ) (v : Fin d → ℤ)
    (hv : v ∈ LatticePolytope.latticeSet P r) :
    coneMonomial k P hP hconv r v hv = AddMonoidAlgebra.single ⟨(r, v), hv⟩ 1 := rfl

/-- The degree-$0$ origin monomial $x_{0, 0}$ is the multiplicative identity $1 \in R_P$. -/
@[simp, grind =]
theorem coneMonomial_zero (k : Type*) [CommSemiring k] {d : ℕ} (P : Set (Fin d → ℝ))
    (hP : P.Nonempty) (hconv : Convex ℝ P)
    (hv : (0 : Fin d → ℤ) ∈ LatticePolytope.latticeSet P 0) :
    coneMonomial k P hP hconv 0 0 hv = 1 := rfl

/-- Semigroup multiplication rule $x_{v, r} \cdot x_{v', r'} = x_{v + v', r + r'}$ in $R_P$. -/
@[simp, grind =]
theorem coneMonomial_mul (k : Type*) [CommSemiring k] {d : ℕ} (P : Set (Fin d → ℝ))
    (hP : P.Nonempty) (hconv : Convex ℝ P) (r r' : ℕ) (v v' : Fin d → ℤ)
    (hv : v ∈ LatticePolytope.latticeSet P r) (hv' : v' ∈ LatticePolytope.latticeSet P r') :
    coneMonomial k P hP hconv r v hv * coneMonomial k P hP hconv r' v' hv' =
      coneMonomial k P hP hconv (r + r') (v + v') (latticeSet_add_mem hconv hv hv') := by
  rw [coneMonomial_def, coneMonomial_def, coneMonomial_def, AddMonoidAlgebra.single_mul_single,
    one_mul]; rfl

/-- Finite product over `Fin m` for `coneMonomial`: $\prod_{i = 1}^m x_{v_i, r_i} =
x_{\sum_i v_i, \sum_i r_i}$. -/
theorem coneMonomial_prod_fin (k : Type*) [CommSemiring k] {d m : ℕ}
    (P : Set (Fin d → ℝ)) (hP : P.Nonempty) (hconv : Convex ℝ P)
    (r : Fin m → ℕ) (v : Fin m → Fin d → ℤ)
    (hv : ∀ i, v i ∈ LatticePolytope.latticeSet P (r i)) :
    (∏ i : Fin m, coneMonomial k P hP hconv (r i) (v i) (hv i)) =
      coneMonomial k P hP hconv (∑ i : Fin m, r i) (∑ i : Fin m, v i)
        (latticeSet_sum_mem hP hconv Finset.univ r v fun i _ ↦ hv i) := by
  induction m with
  | zero => simp [coneMonomial_zero]
  | succ m ih =>
    rw [Fin.prod_univ_succ, ih (fun i ↦ r i.succ) (fun i ↦ v i.succ) (fun i ↦ hv i.succ),
      coneMonomial_mul]
    congr 1 <;> rw [Fin.sum_univ_succ]

/-! #### $\mathbb{N}$-grading, monomial basis, and Hilbert–Ehrhart equality -/

/-- Dilation-degree additive homomorphism $(r, v) \mapsto r$ on `polytopeConeMonoid`. -/
def coneDegHom {d : ℕ} (P : Set (Fin d → ℝ)) (hP : P.Nonempty) (hconv : Convex ℝ P) :
    polytopeConeMonoid P hP hconv →+ ℕ where
  toFun m := m.1.1
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `coneDegHom`. -/
theorem coneDegHom_def {d : ℕ} (P : Set (Fin d → ℝ)) (hP : P.Nonempty) (hconv : Convex ℝ P) :
    (coneDegHom P hP hconv : polytopeConeMonoid P hP hconv → ℕ) = fun m ↦ m.1.1 := rfl

/-- Pointwise evaluation of `coneDegHom`. -/
@[simp, grind =]
theorem coneDegHom_apply {d : ℕ} {P : Set (Fin d → ℝ)} {hP : P.Nonempty} {hconv : Convex ℝ P}
    (m : polytopeConeMonoid P hP hconv) : coneDegHom P hP hconv m = m.1.1 := rfl

/-- The $\mathbb{N}$-grading on `PolytopeRing k P hP hconv`, whose $r$-th graded piece is spanned
by the monomials $x_{v, r}$ for $v \in r P \cap \mathbb{Z}^d$. -/
noncomputable def polytopeGrading (k : Type*) [CommSemiring k] {d : ℕ} (P : Set (Fin d → ℝ))
    (hP : P.Nonempty) (hconv : Convex ℝ P) :
    ℕ → Submodule k (PolytopeRing k P hP hconv) :=
  AddMonoidAlgebra.gradeBy k (coneDegHom P hP hconv)

/-- Definitional unfolding of `polytopeGrading`. -/
theorem polytopeGrading_def (k : Type*) [CommSemiring k] {d : ℕ} (P : Set (Fin d → ℝ))
    (hP : P.Nonempty) (hconv : Convex ℝ P) :
    polytopeGrading k P hP hconv = AddMonoidAlgebra.gradeBy k (coneDegHom P hP hconv) := rfl

/-- Multiplicative graded-monoid instance for `polytopeGrading`. -/
instance instSetLikeGradedMonoidPolytopeGrading (k : Type*) [CommSemiring k] {d : ℕ}
    (P : Set (Fin d → ℝ)) (hP : P.Nonempty) (hconv : Convex ℝ P) :
    SetLike.GradedMonoid (polytopeGrading k P hP hconv) :=
  inferInstanceAs (SetLike.GradedMonoid (AddMonoidAlgebra.gradeBy k (coneDegHom P hP hconv)))

/-- Direct-sum decomposition instance for `polytopeGrading`. -/
noncomputable instance instDirectSumDecompositionPolytopeGrading (k : Type*) [CommSemiring k]
    {d : ℕ} (P : Set (Fin d → ℝ)) (hP : P.Nonempty) (hconv : Convex ℝ P) :
    DirectSum.Decomposition (polytopeGrading k P hP hconv) :=
  inferInstanceAs (DirectSum.Decomposition (AddMonoidAlgebra.gradeBy k (coneDegHom P hP hconv)))

/-- Internal `GradedAlgebra` instance on `PolytopeRing` with respect to `polytopeGrading`. -/
noncomputable instance instGradedAlgebraPolytopeGrading (k : Type*) [CommSemiring k] {d : ℕ}
    (P : Set (Fin d → ℝ)) (hP : P.Nonempty) (hconv : Convex ℝ P) :
    GradedAlgebra (polytopeGrading k P hP hconv) :=
  inferInstanceAs (GradedAlgebra (AddMonoidAlgebra.gradeBy k (coneDegHom P hP hconv)))

/-- Support characterization of `polytopeGrading k P hP hconv r`. -/
@[simp, grind =]
theorem mem_polytopeGrading_iff {k : Type*} [CommSemiring k] {d : ℕ} {P : Set (Fin d → ℝ)}
    {hP : P.Nonempty} {hconv : Convex ℝ P} {r : ℕ} {x : PolytopeRing k P hP hconv} :
    x ∈ polytopeGrading k P hP hconv r ↔ ∀ m ∈ x.coeff.support, m.1.1 = r := Iff.rfl

/-- Every `coneMonomial` at dilation $r$ belongs to the $r$-th graded piece of `polytopeGrading`. -/
theorem coneMonomial_mem_polytopeGrading (k : Type*) [CommSemiring k] {d : ℕ}
    (P : Set (Fin d → ℝ)) (hP : P.Nonempty) (hconv : Convex ℝ P) (r : ℕ) (v : Fin d → ℤ)
    (hv : v ∈ LatticePolytope.latticeSet P r) :
    coneMonomial k P hP hconv r v hv ∈ polytopeGrading k P hP hconv r :=
  AddMonoidAlgebra.single_mem_gradeBy (coneDegHom P hP hconv) ⟨(r, v), hv⟩ 1

private lemma eq_zero_of_coneDegHom_eq_zero {d : ℕ} {P : Set (Fin d → ℝ)} (hP : P.Nonempty)
    {hconv : Convex ℝ P} {m : polytopeConeMonoid P hP hconv} (hm : m.1.1 = 0) :
    m = 0 := by
  rcases m with ⟨⟨r, v⟩, hv⟩
  dsimp at hm; subst hm
  have hv0 : v = 0 := by
    rw [mem_polytopeConeMonoid, LatticePolytope.latticeSet_zero_of_nonempty hP,
      Set.mem_singleton_iff] at hv
    exact hv
  subst hv0; rfl

/-- The degree-$0$ graded piece $R_{P, 0}$ is canonically isomorphic to $k$. -/
noncomputable def polytopeGradingZeroEquiv (k : Type*) [CommSemiring k] {d : ℕ}
    (P : Set (Fin d → ℝ)) (hP : P.Nonempty) (hconv : Convex ℝ P) :
    polytopeGrading k P hP hconv 0 ≃ₗ[k] k where
  toFun x := x.1.coeff 0
  map_add' x y := by simp
  map_smul' c x := by simp
  invFun c := ⟨algebraMap k (PolytopeRing k P hP hconv) c,
    AddMonoidAlgebra.single_mem_gradeBy (coneDegHom P hP hconv) 0 c⟩
  left_inv x := by
    apply Subtype.ext; ext m
    change (AddMonoidAlgebra.single (0 : polytopeConeMonoid P hP hconv) (x.1.coeff 0)).coeff m =
      x.1.coeff m
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with hm0
    · subst hm0; rfl
    · by_contra hne
      exact hm0 (eq_zero_of_coneDegHom_eq_zero hP
        (x.2 m (Finsupp.mem_support_iff.mpr (Ne.symm hne)))).symm
  right_inv c := by
    change (AddMonoidAlgebra.single (0 : polytopeConeMonoid P hP hconv) c).coeff 0 = c; simp

/-- Pointwise evaluation of `polytopeGradingZeroEquiv`. -/
@[simp, grind =]
theorem polytopeGradingZeroEquiv_apply (k : Type*) [CommSemiring k] {d : ℕ}
    (P : Set (Fin d → ℝ)) (hP : P.Nonempty) (hconv : Convex ℝ P)
    (x : polytopeGrading k P hP hconv 0) :
    polytopeGradingZeroEquiv k P hP hconv x = x.1.coeff 0 := rfl

/-- Connectedness of `polytopeGrading`: every element of $R_{P, 0}$ lies in $k \cdot 1$. -/
theorem polytopeGrading_zero_mem_bot (k : Type*) [CommSemiring k] {d : ℕ}
    (P : Set (Fin d → ℝ)) (hP : P.Nonempty) (hconv : Convex ℝ P)
    {x : PolytopeRing k P hP hconv} (hx : x ∈ polytopeGrading k P hP hconv 0) :
    x ∈ (⊥ : Subalgebra k (PolytopeRing k P hP hconv)) :=
  Algebra.mem_bot.mpr ⟨x.coeff 0,
    congrArg Subtype.val ((polytopeGradingZeroEquiv k P hP hconv).left_inv ⟨x, hx⟩)⟩

/-- Inclusion of degree-$r$ lattice points of $P$ into `polytopeConeMonoid P hP hconv`. -/
def coneEmbedDeg {d : ℕ} (P : Set (Fin d → ℝ)) (hP : P.Nonempty) (hconv : Convex ℝ P)
    (r : ℕ) (z : LatticePolytope.latticeSet P r) : polytopeConeMonoid P hP hconv :=
  ⟨(r, z.1), z.2⟩

/-- `coneEmbedDeg` is injective. -/
theorem coneEmbedDeg_injective {d : ℕ} (P : Set (Fin d → ℝ)) (hP : P.Nonempty)
    (hconv : Convex ℝ P) (r : ℕ) :
    Function.Injective (coneEmbedDeg P hP hconv r) :=
  fun _ _ h ↦ Subtype.ext (Prod.mk.inj (Subtype.mk.inj h)).2

/-- Monomial $k$-basis of the $r$-th graded piece `polytopeGrading k P hP hconv r` indexed by the
lattice points $r P \cap \mathbb{Z}^d$. -/
noncomputable def polytopeGradingBasis (k : Type*) [CommSemiring k] {d : ℕ}
    (P : Set (Fin d → ℝ)) (hP : P.Nonempty) (hconv : Convex ℝ P) (r : ℕ) :
    Module.Basis (LatticePolytope.latticeSet P r) k (polytopeGrading k P hP hconv r) :=
  Module.Basis.ofRepr
    { toFun := fun x ↦
        x.1.coeff.comapDomain (coneEmbedDeg P hP hconv r)
          (coneEmbedDeg_injective P hP hconv r).injOn
      map_add' := by intro x y; ext z; simp
      map_smul' := by intro c x; ext z; simp
      invFun := fun f ↦
        ⟨⟨f.mapDomain (coneEmbedDeg P hP hconv r)⟩, by
          classical
          intro m hm
          obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hm)
          rfl⟩
      left_inv := by
        intro x; apply Subtype.ext; apply AddMonoidAlgebra.coeff_injective
        refine Finsupp.mapDomain_comapDomain (coneEmbedDeg P hP hconv r)
          (coneEmbedDeg_injective P hP hconv r) x.1.coeff fun m hm ↦ ?_
        have hmr : m.1.1 = r := x.2 m hm
        exact ⟨⟨m.1.2, hmr ▸ m.2⟩, Subtype.ext (Prod.ext hmr.symm rfl)⟩
      right_inv := by
        intro f
        exact Finsupp.comapDomain_mapDomain (coneEmbedDeg P hP hconv r)
          (coneEmbedDeg_injective P hP hconv r) f }

/-- The `z`-th vector of `polytopeGradingBasis` is `coneMonomial k P hP hconv r z.1 z.2`. -/
@[simp, grind =]
theorem coe_polytopeGradingBasis_apply (k : Type*) [CommSemiring k] {d : ℕ}
    (P : Set (Fin d → ℝ)) (hP : P.Nonempty) (hconv : Convex ℝ P) (r : ℕ)
    (z : LatticePolytope.latticeSet P r) :
    ((polytopeGradingBasis k P hP hconv r z : polytopeGrading k P hP hconv r) :
      PolytopeRing k P hP hconv) =
      coneMonomial k P hP hconv r z.1 z.2 := by
  rw [polytopeGradingBasis, Module.Basis.coe_ofRepr]
  apply AddMonoidAlgebra.coeff_injective
  change (Finsupp.single z (1 : k)).mapDomain (coneEmbedDeg P hP hconv r) = _
  rw [Finsupp.mapDomain_single]; rfl

/-- For a bounded convex subset $P \subseteq \mathbb{R}^d$, the $k$-rank of the $r$-th graded piece
of $R_P$ equals `LatticePolytope.ehrCount P r`. -/
theorem finrank_polytopeGrading (k : Type*) [CommRing k] [StrongRankCondition k] {d : ℕ}
    {P : Set (Fin d → ℝ)} (hP : P.Nonempty) (hconv : Convex ℝ P)
    (hbdd : Bornology.IsBounded P) (r : ℕ) :
    Module.finrank k (polytopeGrading k P hP hconv r) = LatticePolytope.ehrCount P r := by
  have : Finite (LatticePolytope.latticeSet P r) :=
    LatticePolytope.finite_latticeSet_of_isBounded hbdd r
  rw [Module.finrank_eq_nat_card_basis (polytopeGradingBasis k P hP hconv r),
    Nat.card_coe_set_eq, LatticePolytope.ehrCount_def]

/-- For a bounded convex subset $P \subseteq \mathbb{R}^d$, every graded piece
`polytopeGrading k P hP hconv r` is a finite $k$-module. -/
theorem moduleFinite_polytopeGrading (k : Type*) [CommSemiring k] {d : ℕ}
    {P : Set (Fin d → ℝ)} (hP : P.Nonempty) (hconv : Convex ℝ P)
    (hbdd : Bornology.IsBounded P) (r : ℕ) :
    Module.Finite k (polytopeGrading k P hP hconv r) := by
  have : Finite (LatticePolytope.latticeSet P r) :=
    LatticePolytope.finite_latticeSet_of_isBounded hbdd r
  exact Module.Finite.of_basis (polytopeGradingBasis k P hP hconv r)

/-- Over any field $k$, the integer Hilbert series of `polytopeGrading k P hP hconv` for a bounded
nonempty convex subset $P \subseteq \mathbb{R}^d$ has $r$-th coefficient `ehrCount P r`. -/
theorem hilbertSeries_polytopeGrading (k : Type*) [Field k] {d : ℕ}
    {P : Set (Fin d → ℝ)} (hP : P.Nonempty) (hconv : Convex ℝ P)
    (hbdd : Bornology.IsBounded P) :
    GradedAlgebra.hilbertSeries k (polytopeGrading k P hP hconv) =
      PowerSeries.mk fun r ↦ (LatticePolytope.ehrCount P r : ℤ) := by
  ext r
  rw [GradedAlgebra.coeff_hilbertSeries, PowerSeries.coeff_mk,
    finrank_polytopeGrading k hP hconv hbdd r]

/-- Casting the graded Hilbert series of `polytopeGrading` to $\mathbb{R}⟦X⟧$ recovers
`LatticePolytope.ehrhartSeries P`. -/
theorem map_real_hilbertSeries_polytopeGrading (k : Type*) [Field k] {d : ℕ}
    {P : Set (Fin d → ℝ)} (hP : P.Nonempty) (hconv : Convex ℝ P)
    (hbdd : Bornology.IsBounded P) :
    (GradedAlgebra.hilbertSeries k (polytopeGrading k P hP hconv)).map (Int.castRingHom ℝ) =
      LatticePolytope.ehrhartSeries P := by
  ext r; simp [hilbertSeries_polytopeGrading k hP hconv hbdd]

/-! #### Lattice polytope normality and standard examples -/

/-- A subset $P \subseteq \mathbb{R}^d$ is a *normal* lattice polytope if for every $r > 1$, every
lattice point $v \in r P \cap \mathbb{Z}^d$ is a sum $v = \sum_{i = 1}^r w_i$ of $r$ lattice points
$w_i \in P \cap \mathbb{Z}^d$. -/
def IsNormalLatticePolytope {d : ℕ} (P : Set (Fin d → ℝ)) : Prop :=
  ∀ ⦃r : ℕ⦄, 1 < r → ∀ v ∈ LatticePolytope.latticeSet P r,
    ∃ w : Fin r → Fin d → ℤ, (∀ i, w i ∈ LatticePolytope.latticeSet P 1) ∧ v = ∑ i, w i

/-- Definitional unfolding of `IsNormalLatticePolytope`. -/
theorem isNormalLatticePolytope_def {d : ℕ} (P : Set (Fin d → ℝ)) :
    IsNormalLatticePolytope P =
      (∀ ⦃r : ℕ⦄, 1 < r → ∀ v ∈ LatticePolytope.latticeSet P r,
        ∃ w : Fin r → Fin d → ℤ, (∀ i, w i ∈ LatticePolytope.latticeSet P 1) ∧ v = ∑ i, w i) :=
  rfl

/-- Equivalent characterization of `IsNormalLatticePolytope` quantified over all $r \ge 1$. -/
theorem isNormalLatticePolytope_iff_forall_one_le {d : ℕ} {P : Set (Fin d → ℝ)} :
    IsNormalLatticePolytope P ↔
      ∀ ⦃r : ℕ⦄, 1 ≤ r → ∀ v ∈ LatticePolytope.latticeSet P r,
        ∃ w : Fin r → Fin d → ℤ, (∀ i, w i ∈ LatticePolytope.latticeSet P 1) ∧ v = ∑ i, w i := by
  refine ⟨fun h r hr v hv ↦ ?_, fun h r hr ↦ h (Nat.le_of_lt hr)⟩
  rcases eq_or_lt_of_le hr with rfl | hlt
  · exact ⟨fun _ ↦ v, fun _ ↦ hv, by simp⟩
  · exact h hlt v hv

private lemma isNormalLatticePolytope_of_step {d : ℕ} {P : Set (Fin d → ℝ)}
    (hstep : ∀ r ≥ 1, ∀ v ∈ LatticePolytope.latticeSet P (r + 1),
      ∃ u ∈ LatticePolytope.latticeSet P 1, v - u ∈ LatticePolytope.latticeSet P r) :
    IsNormalLatticePolytope P := by
  rw [isNormalLatticePolytope_iff_forall_one_le]
  intro r hr
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  clear hr
  induction m with
  | zero => intro v hv; exact ⟨fun _ ↦ v, fun _ ↦ hv, by simp⟩
  | succ m ih =>
    intro v hv
    obtain ⟨u, hu1, hvu⟩ := hstep (m + 1) (Nat.succ_pos m) v hv
    obtain ⟨w', hw'1, hw'sum⟩ := ih (v - u) hvu
    refine ⟨Fin.cons u w', fun i ↦ Fin.cases hu1 hw'1 i, ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [← hw'sum, add_sub_cancel]

/-- The standard $d$-simplex $\Delta_d$ is normal for every $d \in \mathbb{N}$. -/
theorem isNormalLatticePolytope_stdSimplex (d : ℕ) :
    IsNormalLatticePolytope (stdSimplex d) := by
  refine isNormalLatticePolytope_of_step fun r _ v hv ↦ ?_
  rw [mem_latticeSet_stdSimplex] at hv
  by_cases hv0 : v = 0
  · subst hv0
    exact ⟨0, by rw [mem_latticeSet_stdSimplex]; simp,
      by rw [sub_zero, mem_latticeSet_stdSimplex]; simp⟩
  · obtain ⟨j, hj⟩ : ∃ j : Fin d, v j ≠ 0 := by
      by_contra h; push Not at h; exact hv0 (funext h)
    let u : Fin d → ℤ := Pi.single j 1
    refine ⟨u, ?_, ?_⟩
    · rw [latticeSet_stdSimplex_one]; exact Set.mem_insert_of_mem _ ⟨j, rfl⟩
    · rw [mem_latticeSet_stdSimplex]
      refine ⟨fun i ↦ ?_, ?_⟩
      · by_cases hij : i = j
        · subst hij; simp only [u, Pi.sub_apply, Pi.single_eq_same]; have := hv.1 i; omega
        · simp only [u, Pi.sub_apply, Pi.single_eq_of_ne hij, sub_zero]; exact hv.1 i
      · have hsum : (∑ i : Fin d, (v - u) i) = (∑ i : Fin d, v i) - 1 := by
          simp [u, Finset.sum_sub_distrib]
        rw [hsum]; have := hv.2; push_cast at this; omega

/-- The $d$-dimensional cross-polytope $\Xi_d$ is normal for every $d \in \mathbb{N}$. -/
theorem isNormalLatticePolytope_crossPolytope (d : ℕ) :
    IsNormalLatticePolytope (crossPolytope d) := by
  refine isNormalLatticePolytope_of_step fun r _ v hv ↦ ?_
  rw [mem_latticeSet_crossPolytope] at hv
  by_cases hv0 : v = 0
  · subst hv0
    exact ⟨0, by rw [mem_latticeSet_crossPolytope]; simp,
      by rw [sub_zero, mem_latticeSet_crossPolytope]; simp⟩
  · obtain ⟨j, hj⟩ : ∃ j : Fin d, v j ≠ 0 := by
      by_contra h; push Not at h; exact hv0 (funext h)
    rcases lt_or_gt_of_ne hj with hj_neg | hj_pos
    · let u : Fin d → ℤ := -Pi.single j 1
      refine ⟨u, ?_, ?_⟩
      · rw [latticeSet_crossPolytope_one]; exact Or.inr ⟨j, rfl⟩
      · rw [mem_latticeSet_crossPolytope]
        have hdiff : (∑ i : Fin d, |(v - u) i|) + 1 = ∑ i : Fin d, |v i| := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ (fun i ↦ |v i|) (Finset.mem_univ j)]
          have herase : (∑ i ∈ Finset.univ.erase j, |(v - u) i|) =
              ∑ i ∈ Finset.univ.erase j, |v i| :=
            Finset.sum_congr rfl fun i hi ↦ by
              simp [u, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
          have hj_abs : |(v - u) j| + 1 = |v j| := by
            simp only [u, Pi.sub_apply, Pi.neg_apply, Pi.single_eq_same, sub_neg_eq_add]
            rw [abs_of_nonpos (by omega), abs_of_neg hj_neg]; omega
          linarith
        push_cast at hv; omega
    · let u : Fin d → ℤ := Pi.single j 1
      refine ⟨u, ?_, ?_⟩
      · rw [latticeSet_crossPolytope_one]; exact Or.inl (Or.inr ⟨j, rfl⟩)
      · rw [mem_latticeSet_crossPolytope]
        have hdiff : (∑ i : Fin d, |(v - u) i|) + 1 = ∑ i : Fin d, |v i| := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ (fun i ↦ |v i|) (Finset.mem_univ j)]
          have herase : (∑ i ∈ Finset.univ.erase j, |(v - u) i|) =
              ∑ i ∈ Finset.univ.erase j, |v i| :=
            Finset.sum_congr rfl fun i hi ↦ by
              simp [u, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
          have hj_abs : |(v - u) j| + 1 = |v j| := by
            simp only [u, Pi.sub_apply, Pi.single_eq_same]
            rw [abs_of_nonneg (by omega), abs_of_pos hj_pos]; omega
          linarith
        push_cast at hv; omega

/-- The $d$-dimensional unit hypercube $C_d$ is normal for every $d \in \mathbb{N}$. -/
theorem isNormalLatticePolytope_unitHypercube (d : ℕ) :
    IsNormalLatticePolytope (unitHypercube d) := by
  refine isNormalLatticePolytope_of_step fun r _ v hv ↦ ?_
  rw [mem_latticeSet_unitHypercube] at hv
  let u : Fin d → ℤ := fun j ↦ if 0 < v j then 1 else 0
  refine ⟨u, ?_, ?_⟩
  · rw [latticeSet_unitHypercube_one]; intro j; dsimp [u]; split_ifs <;> simp
  · rw [mem_latticeSet_unitHypercube]
    intro j
    have hj := hv j; push_cast at hj
    change 0 ≤ v j - (if 0 < v j then 1 else 0) ∧ v j - (if 0 < v j then 1 else 0) ≤ (r : ℤ)
    split_ifs <;> omega

/-! #### Free polynomial algebra $S_\Sigma$, evaluation map, and projective toric embedding -/

/-- The free polynomial algebra $S_P = k[x_{v, 1} \mid v \in P \cap \mathbb{Z}^d]$ generated by the
degree-$1$ lattice points of $P \subseteq \mathbb{R}^d$. -/
abbrev FreePolytopeAlgebra (k : Type*) [CommSemiring k] {d : ℕ} (P : Set (Fin d → ℝ)) :=
  MvPolynomial (LatticePolytope.latticeSet P 1) k

/-- Canonical `k`-algebra homomorphism $S_P \to R_P$ sending each degree-$1$ variable
$X_{\langle v, h_v\rangle}$ to the cone monomial $x_{v, 1}$. -/
noncomputable def polytopeEvalHom (k : Type*) [CommSemiring k] {d : ℕ} (P : Set (Fin d → ℝ))
    (hP : P.Nonempty) (hconv : Convex ℝ P) :
    FreePolytopeAlgebra k P →ₐ[k] PolytopeRing k P hP hconv :=
  MvPolynomial.aeval fun z : LatticePolytope.latticeSet P 1 ↦
    coneMonomial k P hP hconv 1 z.1 z.2

/-- Definitional unfolding of `polytopeEvalHom`. -/
theorem polytopeEvalHom_def (k : Type*) [CommSemiring k] {d : ℕ} (P : Set (Fin d → ℝ))
    (hP : P.Nonempty) (hconv : Convex ℝ P) :
    polytopeEvalHom k P hP hconv =
      MvPolynomial.aeval fun z : LatticePolytope.latticeSet P 1 ↦
        coneMonomial k P hP hconv 1 z.1 z.2 := rfl

/-- Evaluation of `polytopeEvalHom` on a degree-$1$ generator `MvPolynomial.X z`. -/
@[simp, grind =]
theorem polytopeEvalHom_X (k : Type*) [CommSemiring k] {d : ℕ} (P : Set (Fin d → ℝ))
    (hP : P.Nonempty) (hconv : Convex ℝ P) (z : LatticePolytope.latticeSet P 1) :
    polytopeEvalHom k P hP hconv (MvPolynomial.X z) =
      coneMonomial k P hP hconv 1 z.1 z.2 :=
  MvPolynomial.aeval_X _ z

/-- `polytopeEvalHom` preserves homogeneous degree: every homogeneous polynomial of degree $n$ in
$S_P$ maps into `polytopeGrading k P hP hconv n`. -/
theorem polytopeEvalHom_mem_polytopeGrading (k : Type*) [CommSemiring k] {d : ℕ}
    (P : Set (Fin d → ℝ)) (hP : P.Nonempty) (hconv : Convex ℝ P) {n : ℕ}
    {f : FreePolytopeAlgebra k P}
    (hf : f ∈ MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet P 1) k n) :
    polytopeEvalHom k P hP hconv f ∈ polytopeGrading k P hP hconv n := by
  classical
  rw [MvPolynomial.mem_homogeneousSubmodule] at hf
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs ↦ ?_
  have hsdeg : s.degree = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (MvPolynomial.mem_support_iff.mp hs)
  rw [polytopeEvalHom_def, MvPolynomial.aeval_monomial]
  have halg : algebraMap k (PolytopeRing k P hP hconv) (f.coeff s) ∈
      polytopeGrading k P hP hconv 0 :=
    AddMonoidAlgebra.single_mem_gradeBy (coneDegHom P hP hconv) 0 _
  have hprod_aux : ∀ t : Finset (LatticePolytope.latticeSet P 1),
      (∏ z ∈ t, coneMonomial k P hP hconv 1 z.1 z.2 ^ s z) ∈
        polytopeGrading k P hP hconv (∑ z ∈ t, s z) := by
    intro t
    induction t using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact SetLike.GradedOne.one_mem (A := polytopeGrading k P hP hconv)
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have ha_pow : coneMonomial k P hP hconv 1 a.1 a.2 ^ s a ∈
          polytopeGrading k P hP hconv (s a) := by
        simpa using SetLike.pow_mem_graded (s a)
          (coneMonomial_mem_polytopeGrading k P hP hconv 1 a.1 a.2)
      exact SetLike.mul_mem_graded ha_pow ih
  have hprod : (s.prod fun z e ↦ coneMonomial k P hP hconv 1 z.1 z.2 ^ e) ∈
      polytopeGrading k P hP hconv n := by
    rw [Finsupp.prod, ← hsdeg, Finsupp.degree_eq_weight_one, Finsupp.weight_apply]
    simpa [Finsupp.sum] using hprod_aux s.support
  simpa using SetLike.mul_mem_graded halg hprod

/-- Bundled graded `k`-algebra homomorphism $S_P \to R_P$. -/
noncomputable def polytopeEvalGradedHom (k : Type*) [CommSemiring k] {d : ℕ}
    (P : Set (Fin d → ℝ)) (hP : P.Nonempty) (hconv : Convex ℝ P) :
    let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet P 1) k) :=
      MvPolynomial.gradedAlgebra
    MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet P 1) k →ₐᵍ[k]
      polytopeGrading k P hP hconv :=
  let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet P 1) k) :=
    MvPolynomial.gradedAlgebra
  { toAlgHom := polytopeEvalHom k P hP hconv
    map_mem := fun hf ↦ polytopeEvalHom_mem_polytopeGrading k P hP hconv hf }

/-- Pointwise evaluation of `polytopeEvalGradedHom` agrees with `polytopeEvalHom`. -/
@[simp, grind =]
theorem polytopeEvalGradedHom_apply (k : Type*) [CommSemiring k] {d : ℕ}
    (P : Set (Fin d → ℝ)) (hP : P.Nonempty) (hconv : Convex ℝ P)
    (f : FreePolytopeAlgebra k P) :
    polytopeEvalGradedHom k P hP hconv f = polytopeEvalHom k P hP hconv f := rfl

/-- If $P$ is a normal lattice polytope, the evaluation map `polytopeEvalHom : S_P → R_P` is
surjective over any commutative semiring $k$. -/
theorem polytopeEvalHom_surjective_of_isNormal (k : Type*) [CommSemiring k] {d : ℕ}
    {P : Set (Fin d → ℝ)} (hP : P.Nonempty) (hconv : Convex ℝ P)
    (hnorm : IsNormalLatticePolytope P) :
    Function.Surjective (polytopeEvalHom k P hP hconv) := by
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    rcases ha with ⟨fa, rfl⟩; rcases hb with ⟨fb, rfl⟩
    exact ⟨fa + fb, map_add _ _ _⟩
  | single m c =>
    rcases m with ⟨⟨r, v⟩, hv⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · have hm0 : (⟨(0, v), hv⟩ : polytopeConeMonoid P hP hconv) = 0 :=
        eq_zero_of_coneDegHom_eq_zero hP rfl
      rw [hm0]
      exact ⟨MvPolynomial.C c, by rw [polytopeEvalHom_def, MvPolynomial.aeval_C]; rfl⟩
    · obtain ⟨w, hw1, rfl⟩ := isNormalLatticePolytope_iff_forall_one_le.mp hnorm hr_pos v hv
      refine ⟨MvPolynomial.C c * ∏ i : Fin r, MvPolynomial.X ⟨w i, hw1 i⟩, ?_⟩
      rw [map_mul, polytopeEvalHom_def, MvPolynomial.aeval_C, ← polytopeEvalHom_def, map_prod]
      simp_rw [polytopeEvalHom_X]
      rw [coneMonomial_prod_fin k P hP hconv (fun _ : Fin r ↦ 1) w hw1]
      have hcard : (∑ _i : Fin r, (1 : ℕ)) = r := by simp
      have hsub : (⟨(∑ _i : Fin r, (1 : ℕ), ∑ i : Fin r, w i),
          latticeSet_sum_mem hP hconv Finset.univ (fun _ ↦ 1) w fun i _ ↦ hw1 i⟩ :
            polytopeConeMonoid P hP hconv) =
          ⟨(r, ∑ i : Fin r, w i), hv⟩ :=
        Subtype.ext (Prod.ext hcard rfl)
      rw [coneMonomial_def, hsub, ← Algebra.smul_def, AddMonoidAlgebra.smul_single, smul_eq_mul,
        mul_one]

/-- If $P$ is a normal lattice polytope, `PolytopeRing k P hP hconv` is generated as a $k$-algebra
by its degree-$1$ piece `polytopeGrading k P hP hconv 1`. -/
theorem adjoin_polytopeGrading_one_eq_top_of_isNormal (k : Type*) [CommSemiring k] {d : ℕ}
    {P : Set (Fin d → ℝ)} (hP : P.Nonempty) (hconv : Convex ℝ P)
    (hnorm : IsNormalLatticePolytope P) :
    Algebra.adjoin k (polytopeGrading k P hP hconv 1 : Set (PolytopeRing k P hP hconv)) = ⊤ := by
  have hpoly : ∀ f : FreePolytopeAlgebra k P,
      polytopeEvalHom k P hP hconv f ∈
        Algebra.adjoin k (polytopeGrading k P hP hconv 1 : Set (PolytopeRing k P hP hconv)) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      rw [polytopeEvalHom_def, MvPolynomial.aeval_C]
      exact Subalgebra.algebraMap_mem _ c
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p z hp =>
      rw [map_mul, polytopeEvalHom_X]
      exact mul_mem hp
        (Algebra.subset_adjoin (coneMonomial_mem_polytopeGrading k P hP hconv 1 z.1 z.2))
  rw [eq_top_iff]
  intro x _
  obtain ⟨f, rfl⟩ := polytopeEvalHom_surjective_of_isNormal k hP hconv hnorm x
  exact hpoly f

/-- Over any field $k$, if $P$ is a normal lattice polytope, `polytopeGrading k P hP hconv` is
standard graded (`GradedAlgebra.IsStandardGraded`). -/
theorem isStandardGraded_polytopeGrading_of_isNormal (k : Type*) [Field k] {d : ℕ}
    {P : Set (Fin d → ℝ)} (hP : P.Nonempty) (hconv : Convex ℝ P)
    (hnorm : IsNormalLatticePolytope P) :
    GradedAlgebra.IsStandardGraded k (polytopeGrading k P hP hconv) :=
  ⟨fun _ hx ↦ polytopeGrading_zero_mem_bot k P hP hconv hx,
    adjoin_polytopeGrading_one_eq_top_of_isNormal k hP hconv hnorm⟩

/-- The projective toric morphism $\nu_P : \mathrm{Proj}\, R_P \longrightarrow
\mathrm{Proj}\, S_P$ induced by `polytopeEvalGradedHom` when $P$ is a normal lattice polytope. -/
noncomputable def toricProjEmbedding (k : Type*) [CommRing k] {d : ℕ}
    {P : Set (Fin d → ℝ)} (hP : P.Nonempty) (hconv : Convex ℝ P)
    (hnorm : IsNormalLatticePolytope P) :
    let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet P 1) k) :=
      MvPolynomial.gradedAlgebra
    AlgebraicGeometry.Proj (polytopeGrading k P hP hconv) ⟶
      AlgebraicGeometry.Proj
        (MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet P 1) k) :=
  let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet P 1) k) :=
    MvPolynomial.gradedAlgebra
  AlgebraicGeometry.Proj.map (polytopeEvalGradedHom k P hP hconv).toGradedRingHom
    (HomogeneousIdeal.irrelevant_le_map_of_surjective
      (polytopeEvalGradedHom k P hP hconv).toGradedRingHom
      (polytopeEvalHom_surjective_of_isNormal k hP hconv hnorm))

/-- Definitional unfolding of `toricProjEmbedding`. -/
theorem toricProjEmbedding_def (k : Type*) [CommRing k] {d : ℕ}
    {P : Set (Fin d → ℝ)} (hP : P.Nonempty) (hconv : Convex ℝ P)
    (hnorm : IsNormalLatticePolytope P) :
    let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet P 1) k) :=
      MvPolynomial.gradedAlgebra
    toricProjEmbedding k hP hconv hnorm =
      AlgebraicGeometry.Proj.map (polytopeEvalGradedHom k P hP hconv).toGradedRingHom
        (HomogeneousIdeal.irrelevant_le_map_of_surjective
          (polytopeEvalGradedHom k P hP hconv).toGradedRingHom
          (polytopeEvalHom_surjective_of_isNormal k hP hconv hnorm)) := rfl

/-- When $P$ is a normal lattice polytope, the projective toric morphism
`toricProjEmbedding : Proj R_P ⟶ Proj S_P` is a closed immersion. -/
theorem isClosedImmersion_toricProjEmbedding (k : Type*) [CommRing k] {d : ℕ}
    {P : Set (Fin d → ℝ)} (hP : P.Nonempty) (hconv : Convex ℝ P)
    (hnorm : IsNormalLatticePolytope P) :
    let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet P 1) k) :=
      MvPolynomial.gradedAlgebra
    AlgebraicGeometry.IsClosedImmersion (toricProjEmbedding k hP hconv hnorm) := by
  let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet P 1) k) :=
    MvPolynomial.gradedAlgebra
  exact AlgebraicGeometry.Proj.isClosedImmersion_map
    (polytopeEvalGradedHom k P hP hconv).toGradedRingHom
    (HomogeneousIdeal.irrelevant_le_map_of_surjective
      (polytopeEvalGradedHom k P hP hconv).toGradedRingHom
      (polytopeEvalHom_surjective_of_isNormal k hP hconv hnorm))
    (polytopeEvalHom_surjective_of_isNormal k hP hconv hnorm)

end PolytopeConeAndRing

end Papers.arxiv_2206_15029
