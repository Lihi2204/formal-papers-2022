module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Min-Max Polarization
   for Certain Classes of Sharp Configurations on the Sphere", arXiv:2203.13756,
   https://arxiv.org/abs/2203.13756, DOI: https://doi.org/10.1007/s00365-023-09661-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SphericalDesign.SharpConfiguration

import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Potentials, Extremal Polarization Quantities, and Sharp Spherical Configurations

Core definitions, extremal attainment lemmas, and concrete intended-domain witnesses for discrete
min-max polarization on the unit sphere $S^d \subset \mathbb{R}^{d+1}$ (`Quadrature.UnitSphere d`),
stated on canonical `Quadrature.IsSphericalDesign`, `Quadrature.pairInnerProducts`, and
`Quadrature.IsSharpConfiguration` carriers under standard Lean axioms:

1. **Chordal distance and inner products on $S^d$**:
   $\|x - y\|^2 = 2 - 2\langle x, y \rangle$, bounds $\langle x, y \rangle \in [-1, 1]$, and
   boundary characterizations $\langle x, y \rangle = 1 \iff x = y$ and
   $\langle x, y \rangle = -1 \iff y = -x$.
2. **Configuration potentials and extremal quantities**:
   `spherePotential` ($p_f(\mathbf{x}, \omega_N)$), `zonalPotential`
   ($p^g(\mathbf{x}, \omega_N)$), `maxSpherePotential` ($Q_f(\omega_N; S^d)$),
   `minSpherePotential` ($P_f(\omega_N; S^d)$), `minMaxSpherePotential`
   ($\mathcal{Q}_f(S^d, N)$), and `dotProductSet`.
3. **Complete monotonicity and sharp configurations**:
   `IsStrictCompletelyMonotoneOnIocFour`, `IsAntipodalConfig`, `IsStronglySharpConfig` (built on
   `Quadrature.IsSharpConfiguration`), and concrete intended-domain witnesses `antipodalPairConfig`
   (antipodal $1$-sharp on $S^d$), `Quadrature.crossPolytopeSphereConfig` (antipodal $2$-sharp on
   $S^d$ for $d \ge 1$), and `equilateralTriangleConfig` (strongly $1$-sharp on $S^1$).

## Main declarations

* `Papers.arxiv_2203_13756.norm_sub_sq_eq_two_sub_two_inner`
* `Papers.arxiv_2203_13756.spherePotential`, `Papers.arxiv_2203_13756.zonalPotential`,
  `Papers.arxiv_2203_13756.maxSpherePotential`, `Papers.arxiv_2203_13756.minSpherePotential`,
  `Papers.arxiv_2203_13756.minMaxSpherePotential`
* `Papers.arxiv_2203_13756.dotProductSet`
* `Papers.arxiv_2203_13756.IsStrictCompletelyMonotoneOnIocFour`,
  `Papers.arxiv_2203_13756.IsAntipodalConfig`,
  `Papers.arxiv_2203_13756.IsStronglySharpConfig`
* `Papers.arxiv_2203_13756.antipodalPairConfig`,
  `Papers.arxiv_2203_13756.equilateralTriangleConfig`

## Source correspondence

* `main.tex` (`arXiv:2203.13756v1`):
  * Equation : `spherePotential`.
  * Equation  (Problem 1.1 ): `maxSpherePotential`.
  * Equation : `minSpherePotential`.
  * Equation  (Problem 1.2 ): `minMaxSpherePotential`.
  * Section 1 (strict complete monotonicity on $(0, 4]$): `IsStrictCompletelyMonotoneOnIocFour`.
  * Section 2, $D(\mathbf{z}, \omega_N)$: `dotProductSet`.
  * Definition 2.1: `Quadrature.IsSharpConfiguration`, `IsStronglySharpConfig`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Metric MvPolynomial Quadrature TauCeti TauCeti.Probability
open scoped RealInnerProductSpace

namespace Papers.arxiv_2203_13756

/-! ### 1. Inner-Product and Chordal Identities on $S^d$ -/

/-- Squared Euclidean chordal distance on $S^d$ expressed via the inner product:
$\|x - y\|^2 = 2 - 2\langle x, y \rangle$. -/
theorem norm_sub_sq_eq_two_sub_two_inner {d : ℕ} (x y : UnitSphere d) :
    ‖(x : EuclideanSpace ℝ (Fin (d + 1))) - (y : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 =
      2 - 2 * ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hy : ‖(y : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  rw [norm_sub_sq_real, hx, hy]
  ring

/-- The inner product of any two points on $S^d$ lies in $[-1, 1]$. -/
theorem inner_unitSphere_mem_Icc {d : ℕ} (x y : UnitSphere d) :
    ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ∈
      Set.Icc (-1) 1 := by
  have hcs := abs_real_inner_le_norm
    (x : EuclideanSpace ℝ (Fin (d + 1))) (y : EuclideanSpace ℝ (Fin (d + 1)))
  rw [mem_sphere_zero_iff_norm.mp x.2, mem_sphere_zero_iff_norm.mp y.2, mul_one] at hcs
  exact abs_le.mp hcs

/-- Squared chordal distance between any two points on $S^d$ lies in $[0, 4]$. -/
theorem norm_sub_sq_mem_Icc {d : ℕ} (x y : UnitSphere d) :
    ‖(x : EuclideanSpace ℝ (Fin (d + 1))) - (y : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 ∈
      Set.Icc 0 4 := by
  rw [norm_sub_sq_eq_two_sub_two_inner]
  have h := inner_unitSphere_mem_Icc x y
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Two points on $S^d$ have inner product $1$ if and only if they are equal. -/
@[scoped simp, scoped grind =]
theorem inner_unitSphere_eq_one_iff {d : ℕ} (x y : UnitSphere d) :
    ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 1 ↔
      x = y := by
  constructor
  · intro h
    have hnorm :
        ‖(x : EuclideanSpace ℝ (Fin (d + 1))) - (y : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = 0 := by
      rw [norm_sub_sq_eq_two_sub_two_inner, h]
      ring
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)))
  · rintro rfl
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x.2, one_pow]

/-- Two points on $S^d$ have inner product $-1$ if and only if they are antipodal. -/
@[scoped simp, scoped grind =]
theorem inner_unitSphere_eq_neg_one_iff {d : ℕ} (x y : UnitSphere d) :
    ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ = -1 ↔
      (y : EuclideanSpace ℝ (Fin (d + 1))) = -(x : EuclideanSpace ℝ (Fin (d + 1))) := by
  constructor
  · intro h
    have hnorm :
        ‖(y : EuclideanSpace ℝ (Fin (d + 1))) + (x : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, mem_sphere_zero_iff_norm.mp x.2, mem_sphere_zero_iff_norm.mp y.2,
        real_inner_comm, h]
      ring
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
  · intro hy
    rw [hy, inner_neg_right, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x.2, one_pow]

/-! ### 2. Configuration Potentials, Extremal Quantities, and Dot-Product Sets -/

/-- Total potential $p_f(\mathbf{x}, \omega_N) = \sum_{i=1}^N f(\|\mathbf{x} - \mathbf{x}_i\|^2)$
induced by a finite point configuration $\omega_N \subset S^d$. -/
def spherePotential {d N : ℕ} (f : ℝ → ℝ) (ω : Fin N → UnitSphere d)
    (x : UnitSphere d) : ℝ :=
  ∑ i : Fin N,
    f (‖(x : EuclideanSpace ℝ (Fin (d + 1))) - (ω i : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2)

/-- Definitional unfolding of `spherePotential`. -/
theorem spherePotential_def {d N : ℕ} (f : ℝ → ℝ) (ω : Fin N → UnitSphere d)
    (x : UnitSphere d) :
    spherePotential f ω x = ∑ i : Fin N,
      f (‖(x : EuclideanSpace ℝ (Fin (d + 1))) - (ω i : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2) := by
  rfl

/-- Zonal potential
$p^g(\mathbf{x}, \omega_N) = \sum_{i=1}^N g(\langle \mathbf{x}, \mathbf{x}_i \rangle)$
induced by a finite point configuration $\omega_N \subset S^d$. -/
def zonalPotential {d N : ℕ} (g : ℝ → ℝ) (ω : Fin N → UnitSphere d)
    (x : UnitSphere d) : ℝ :=
  ∑ i : Fin N, g ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫

/-- Definitional unfolding of `zonalPotential`. -/
theorem zonalPotential_def {d N : ℕ} (g : ℝ → ℝ) (ω : Fin N → UnitSphere d)
    (x : UnitSphere d) :
    zonalPotential g ω x = ∑ i : Fin N,
      g ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  rfl

/-- Rewriting `spherePotential f` as `zonalPotential (fun t ↦ f (2 - 2 * t))`. -/
theorem spherePotential_eq_zonalPotential {d N : ℕ} (f : ℝ → ℝ) (ω : Fin N → UnitSphere d)
    (x : UnitSphere d) :
    spherePotential f ω x = zonalPotential (fun t ↦ f (2 - 2 * t)) ω x := by
  simp only [spherePotential_def, zonalPotential_def, norm_sub_sq_eq_two_sub_two_inner]

/-- Maximum potential $Q_f(\omega_N; S^d) = \sup_{\mathbf{x} \in S^d} p_f(\mathbf{x}, \omega_N)$. -/
def maxSpherePotential {d N : ℕ} (f : ℝ → ℝ) (ω : Fin N → UnitSphere d) : ℝ :=
  sSup (Set.range (spherePotential f ω))

/-- Definitional unfolding of `maxSpherePotential`. -/
theorem maxSpherePotential_def {d N : ℕ} (f : ℝ → ℝ) (ω : Fin N → UnitSphere d) :
    maxSpherePotential f ω = sSup (Set.range (spherePotential f ω)) := by
  rfl

/-- Minimum potential $P_f(\omega_N; S^d) = \inf_{\mathbf{x} \in S^d} p_f(\mathbf{x}, \omega_N)$. -/
def minSpherePotential {d N : ℕ} (f : ℝ → ℝ) (ω : Fin N → UnitSphere d) : ℝ :=
  sInf (Set.range (spherePotential f ω))

/-- Definitional unfolding of `minSpherePotential`. -/
theorem minSpherePotential_def {d N : ℕ} (f : ℝ → ℝ) (ω : Fin N → UnitSphere d) :
    minSpherePotential f ω = sInf (Set.range (spherePotential f ω)) := by
  rfl

/-- Min-max polarization constant
$\mathcal{Q}_f(S^d, N) = \inf_{\omega_N \subset S^d} Q_f(\omega_N; S^d)$. -/
def minMaxSpherePotential (d N : ℕ) (f : ℝ → ℝ) : ℝ :=
  sInf (Set.range fun ω : Fin N → UnitSphere d ↦ maxSpherePotential f ω)

/-- Definitional unfolding of `minMaxSpherePotential`. -/
theorem minMaxSpherePotential_def (d N : ℕ) (f : ℝ → ℝ) :
    minMaxSpherePotential d N f =
      sInf (Set.range fun ω : Fin N → UnitSphere d ↦ maxSpherePotential f ω) := by
  rfl

/-- Continuity of `spherePotential f ω` on $S^d$ whenever $f$ is continuous on $[0, 4]$. -/
theorem continuous_spherePotential {d N : ℕ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 4))
    (ω : Fin N → UnitSphere d) : Continuous (spherePotential f ω) := by
  unfold spherePotential
  have hterm : ∀ i : Fin N, Continuous fun x : UnitSphere d ↦
      f (‖(x : EuclideanSpace ℝ (Fin (d + 1))) - (ω i : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2) := by
    intro i
    have hsq : Continuous fun x : UnitSphere d ↦
        ‖(x : EuclideanSpace ℝ (Fin (d + 1))) - (ω i : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 :=
      ((continuous_subtype_val.sub continuous_const).norm).pow 2
    exact hf.comp_continuous hsq fun x ↦ norm_sub_sq_mem_Icc x (ω i)
  have hind : ∀ s : Finset (Fin N), Continuous fun x : UnitSphere d ↦
      ∑ i ∈ s, f (‖(x : EuclideanSpace ℝ (Fin (d + 1))) -
        (ω i : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert i s hi ih =>
      have hfn : (fun x : UnitSphere d ↦
          ∑ j ∈ insert i s, f (‖(x : EuclideanSpace ℝ (Fin (d + 1))) -
            (ω j : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2)) =
          fun x : UnitSphere d ↦ f (‖(x : EuclideanSpace ℝ (Fin (d + 1))) -
            (ω i : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2) +
            ∑ j ∈ s, f (‖(x : EuclideanSpace ℝ (Fin (d + 1))) -
              (ω j : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2) := by
        ext x; exact Finset.sum_insert hi
      rw [hfn]
      exact (hterm i).add ih
  exact hind Finset.univ

/-- On the compact sphere $S^d$, a continuous potential is bounded above by `maxSpherePotential`. -/
theorem spherePotential_le_maxSpherePotential {d N : ℕ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 4)) (ω : Fin N → UnitSphere d) (x : UnitSphere d) :
    spherePotential f ω x ≤ maxSpherePotential f ω := by
  have hbdd : BddAbove (Set.range (spherePotential f ω)) :=
    (isCompact_range (continuous_spherePotential hf ω)).bddAbove
  exact le_csSup hbdd (Set.mem_range_self x)

/-- On the compact sphere $S^d$, a continuous potential is bounded below by `minSpherePotential`. -/
theorem minSpherePotential_le_spherePotential {d N : ℕ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 4)) (ω : Fin N → UnitSphere d) (x : UnitSphere d) :
    minSpherePotential f ω ≤ spherePotential f ω x := by
  have hbdd : BddBelow (Set.range (spherePotential f ω)) :=
    (isCompact_range (continuous_spherePotential hf ω)).bddBelow
  exact csInf_le hbdd (Set.mem_range_self x)

/-- The canonical antipodal pair $\{\pm e_0\} \subset S^d$ of $N = 2$ points. -/
def antipodalPairConfig (d : ℕ) : Fin 2 → UnitSphere d :=
  ![⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩,
    ⟨-EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩]

/-- Global maximality on $S^d$ is equivalent to attaining `maxSpherePotential f ω` when $f$ is
continuous on $[0, 4]$. -/
theorem isMaxOn_spherePotential_iff_eq_maxSpherePotential {d N : ℕ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 4)) (ω : Fin N → UnitSphere d) (x : UnitSphere d) :
    IsMaxOn (spherePotential f ω) Set.univ x ↔
      spherePotential f ω x = maxSpherePotential f ω := by
  have : Nonempty (UnitSphere d) := ⟨antipodalPairConfig d 0⟩
  constructor
  · intro hmax
    refine le_antisymm (spherePotential_le_maxSpherePotential hf ω x) ?_
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    exact hmax (Set.mem_univ y)
  · intro heq y _
    rw [heq]
    exact spherePotential_le_maxSpherePotential hf ω y

/-- Global minimality on $S^d$ is equivalent to attaining `minSpherePotential f ω` when $f$ is
continuous on $[0, 4]$. -/
theorem isMinOn_spherePotential_iff_eq_minSpherePotential {d N : ℕ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 4)) (ω : Fin N → UnitSphere d) (x : UnitSphere d) :
    IsMinOn (spherePotential f ω) Set.univ x ↔
      spherePotential f ω x = minSpherePotential f ω := by
  have : Nonempty (UnitSphere d) := ⟨antipodalPairConfig d 0⟩
  constructor
  · intro hmin
    refine le_antisymm ?_ (minSpherePotential_le_spherePotential hf ω x)
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    exact hmin (Set.mem_univ y)
  · intro heq y _
    rw [heq]
    exact minSpherePotential_le_spherePotential hf ω y

/-- Set $D(\mathbf{z}, \omega_N) = \{\langle \mathbf{z}, \mathbf{x}_i \rangle : i = 1, \dots, N\}$
of inner products between $\mathbf{z} \in S^d$ and the points of $\omega_N$. -/
def dotProductSet {d N : ℕ} (z : UnitSphere d) (ω : Fin N → UnitSphere d) : Finset ℝ :=
  Finset.univ.image fun i : Fin N ↦
    ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫

/-- Definitional unfolding of `dotProductSet`. -/
theorem dotProductSet_def {d N : ℕ} (z : UnitSphere d) (ω : Fin N → UnitSphere d) :
    dotProductSet z ω = Finset.univ.image fun i : Fin N ↦
      ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  rfl

/-- Membership characterization for `dotProductSet`. -/
@[simp, grind =]
theorem mem_dotProductSet_iff {d N : ℕ} {z : UnitSphere d}
    {ω : Fin N → UnitSphere d} {t : ℝ} :
    t ∈ dotProductSet z ω ↔
      ∃ i : Fin N,
        ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ = t := by
  simp [dotProductSet_def]

/-! ### 3. Strict Complete Monotonicity and Sharp Configurations -/

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is *strictly completely monotone on $(0, 4]$* if
it is completely monotone on $(0, 4]$ and $(-1)^k f^{(k)}(t) > 0$ for all $k \ge 0$ and all
$t \in (0, 4)$. -/
def IsStrictCompletelyMonotoneOnIocFour (f : ℝ → ℝ) : Prop :=
  CompletelyMonotoneOn f (Set.Ioc 0 4) ∧
    ∀ k : ℕ, ∀ t ∈ Set.Ioo (0 : ℝ) 4, 0 < (-1) ^ k * iteratedDeriv k f t

/-- Definitional unfolding of `IsStrictCompletelyMonotoneOnIocFour`. -/
theorem isStrictCompletelyMonotoneOnIocFour_def (f : ℝ → ℝ) :
    IsStrictCompletelyMonotoneOnIocFour f =
      (CompletelyMonotoneOn f (Set.Ioc 0 4) ∧
        ∀ k : ℕ, ∀ t ∈ Set.Ioo (0 : ℝ) 4, 0 < (-1) ^ k * iteratedDeriv k f t) := by
  rfl

/-- Equivalence characterization of `IsStrictCompletelyMonotoneOnIocFour`. -/
@[simp, grind =]
theorem isStrictCompletelyMonotoneOnIocFour_iff (f : ℝ → ℝ) :
    IsStrictCompletelyMonotoneOnIocFour f ↔
      CompletelyMonotoneOn f (Set.Ioc 0 4) ∧
        ∀ k : ℕ, ∀ t ∈ Set.Ioo (0 : ℝ) 4, 0 < (-1) ^ k * iteratedDeriv k f t := by
  rfl

/-- Every strictly completely monotone function on $(0, 4]$ is completely monotone on $(0, 4]$. -/
theorem IsStrictCompletelyMonotoneOnIocFour.completelyMonotoneOn {f : ℝ → ℝ}
    (h : IsStrictCompletelyMonotoneOnIocFour f) : CompletelyMonotoneOn f (Set.Ioc 0 4) :=
  h.1

/-- Strict positivity of $(-1)^k f^{(k)}(t)$ on $(0, 4)$ for
`IsStrictCompletelyMonotoneOnIocFour`. -/
theorem IsStrictCompletelyMonotoneOnIocFour.iteratedDeriv_pos {f : ℝ → ℝ}
    (h : IsStrictCompletelyMonotoneOnIocFour f) (k : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 4) :
    0 < (-1) ^ k * iteratedDeriv k f t :=
  h.2 k t ht

/-- A point configuration $\omega_N \subset S^d$ is *antipodal* (centrally symmetric) if for
every point $\mathbf{x}_i \in \omega_N$, its antipode $-\mathbf{x}_i$ also belongs to $\omega_N$. -/
def IsAntipodalConfig {d N : ℕ} (ω : Fin N → UnitSphere d) : Prop :=
  ∀ i : Fin N, ∃ j : Fin N,
    (ω j : EuclideanSpace ℝ (Fin (d + 1))) = -(ω i : EuclideanSpace ℝ (Fin (d + 1)))

/-- Definitional unfolding of `IsAntipodalConfig`. -/
theorem isAntipodalConfig_def {d N : ℕ} (ω : Fin N → UnitSphere d) :
    IsAntipodalConfig ω = ∀ i : Fin N, ∃ j : Fin N,
      (ω j : EuclideanSpace ℝ (Fin (d + 1))) = -(ω i : EuclideanSpace ℝ (Fin (d + 1))) := by
  rfl

/-- Equivalence characterization of `IsAntipodalConfig`. -/
@[simp, grind =]
theorem isAntipodalConfig_iff {d N : ℕ} (ω : Fin N → UnitSphere d) :
    IsAntipodalConfig ω ↔ ∀ i : Fin N, ∃ j : Fin N,
      (ω j : EuclideanSpace ℝ (Fin (d + 1))) = -(ω i : EuclideanSpace ℝ (Fin (d + 1))) := by
  rfl

/-- Antipode witness for a point in an antipodal configuration. -/
theorem IsAntipodalConfig.exists_neg {d N : ℕ} {ω : Fin N → UnitSphere d}
    (h : IsAntipodalConfig ω) (i : Fin N) :
    ∃ j : Fin N,
      (ω j : EuclideanSpace ℝ (Fin (d + 1))) = -(ω i : EuclideanSpace ℝ (Fin (d + 1))) :=
  h i

/-- An $m$-sharp configuration $\omega_N \subset S^d$ is *strongly $m$-sharp* if it is a spherical
$2m$-design. -/
def IsStronglySharpConfig {d N : ℕ} (m : ℕ) (ω : Fin N → UnitSphere d) : Prop :=
  IsSharpConfiguration d m ω ∧ IsSphericalDesign d (2 * m) ω

/-- Definitional unfolding of `IsStronglySharpConfig`. -/
theorem isStronglySharpConfig_def {d N : ℕ} (m : ℕ) (ω : Fin N → UnitSphere d) :
    IsStronglySharpConfig m ω = (IsSharpConfiguration d m ω ∧ IsSphericalDesign d (2 * m) ω) := by
  rfl

/-- Equivalence characterization of `IsStronglySharpConfig`. -/
@[simp, grind =]
theorem isStronglySharpConfig_iff {d N : ℕ} (m : ℕ) (ω : Fin N → UnitSphere d) :
    IsStronglySharpConfig m ω ↔ IsSharpConfiguration d m ω ∧ IsSphericalDesign d (2 * m) ω := by
  rfl

/-- Underlying $m$-sharpness of a strongly $m$-sharp configuration. -/
theorem IsStronglySharpConfig.isSharpConfiguration {d N m : ℕ} {ω : Fin N → UnitSphere d}
    (h : IsStronglySharpConfig m ω) : IsSharpConfiguration d m ω :=
  h.1

/-- Underlying spherical $(2m)$-design property of a strongly $m$-sharp configuration. -/
theorem IsStronglySharpConfig.isSphericalDesign {d N m : ℕ} {ω : Fin N → UnitSphere d}
    (h : IsStronglySharpConfig m ω) : IsSphericalDesign d (2 * m) ω :=
  h.2

/-- In any nonempty antipodal configuration, $-1$ belongs to `pairInnerProducts ω`. -/
theorem IsAntipodalConfig.neg_one_mem_pairInnerProducts {d N : ℕ} {ω : Fin N → UnitSphere d}
    (hant : IsAntipodalConfig ω) (hN : 1 ≤ N) : -1 ∈ pairInnerProducts ω := by
  let i₀ : Fin N := ⟨0, hN⟩
  obtain ⟨j₀, hj₀⟩ := hant i₀
  have hne : ω j₀ ≠ ω i₀ := by
    intro heq
    have hv : (ω i₀ : EuclideanSpace ℝ (Fin (d + 1))) =
        -(ω i₀ : EuclideanSpace ℝ (Fin (d + 1))) := by
      rw [← hj₀, heq]
    have hzero : (ω i₀ : EuclideanSpace ℝ (Fin (d + 1))) = 0 := by
      have hadd : (ω i₀ : EuclideanSpace ℝ (Fin (d + 1))) +
          (ω i₀ : EuclideanSpace ℝ (Fin (d + 1))) = 0 := eq_neg_iff_add_eq_zero.mp hv
      rw [← two_smul ℝ] at hadd
      exact (smul_eq_zero.mp hadd).resolve_left two_ne_zero
    have hnorm := mem_sphere_zero_iff_norm.mp (ω i₀).2
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  have hij : i₀ ≠ j₀ := fun h ↦ hne (congrArg ω h.symm)
  exact mem_pairInnerProducts_iff.mpr
    ⟨i₀, j₀, hij, hne.symm, (inner_unitSphere_eq_neg_one_iff (ω i₀) (ω j₀)).mpr hj₀⟩

/-- For any point $\omega_i$ in a configuration $\omega$, every inner product in
`dotProductSet (ω i) ω` lies in `insert 1 (pairInnerProducts ω)`. -/
theorem dotProductSet_self_subset_insert_one {d N : ℕ} (ω : Fin N → UnitSphere d) (i : Fin N) :
    dotProductSet (ω i) ω ⊆ insert 1 (pairInnerProducts ω) := by
  intro t ht
  obtain ⟨j, rfl⟩ := mem_dotProductSet_iff.mp ht
  by_cases hij : ω i = ω j
  · rw [Finset.mem_insert]
    exact Or.inl ((inner_unitSphere_eq_one_iff (ω i) (ω j)).mpr hij)
  · rw [Finset.mem_insert]
    refine Or.inr (mem_pairInnerProducts_iff.mpr ⟨i, j, ?_, hij, rfl⟩)
    intro heq
    exact hij (congrArg ω heq)

/-! ### 4. Concrete Intended-Domain Witnesses -/

/-- `antipodalPairConfig d` is antipodal for every $d$. -/
theorem isAntipodalConfig_antipodalPairConfig (d : ℕ) :
    IsAntipodalConfig (antipodalPairConfig d) := by
  intro i
  fin_cases i
  · exact ⟨1, rfl⟩
  · exact ⟨0, by simp [antipodalPairConfig]⟩

/-- The canonical cross-polytope `crossPolytopeSphereConfig d` of $2(d + 1)$ vertices on $S^d$ is
antipodal (and by `Quadrature.isSharpConfiguration_two_crossPolytopeSphereConfig`, antipodal
$2$-sharp for every $d \ge 1$). -/
theorem isAntipodalConfig_crossPolytopeSphereConfig (d : ℕ) :
    IsAntipodalConfig (crossPolytopeSphereConfig d) := by
  intro i
  by_cases hi : i.1 < d + 1
  · refine ⟨⟨i.1 + (d + 1), by omega⟩, ?_⟩
    have hnot : ¬ (i.1 + (d + 1) < d + 1) := by omega
    have hsub : i.1 + (d + 1) - (d + 1) = i.1 := by omega
    have h1 := congrFun (crossPolytopeSphereConfig_def d) i
    have h2 := congrFun (crossPolytopeSphereConfig_def d) ⟨i.1 + (d + 1), by omega⟩
    simp only [hi, ↓reduceDIte] at h1
    simp only [hnot, ↓reduceDIte] at h2
    rw [h1, h2]
    simp [hsub]
  · refine ⟨⟨i.1 - (d + 1), by omega⟩, ?_⟩
    have hlt : i.1 - (d + 1) < d + 1 := by omega
    have h1 := congrFun (crossPolytopeSphereConfig_def d) i
    have h2 := congrFun (crossPolytopeSphereConfig_def d) ⟨i.1 - (d + 1), by omega⟩
    simp only [hi, ↓reduceDIte] at h1
    simp only [hlt, ↓reduceDIte] at h2
    rw [h1, h2]
    simp

private lemma sphereEval_eq_of_totalDegree_le_one {d : ℕ} {P : MvPolynomial (Fin (d + 1)) ℝ}
    (hP : P.totalDegree ≤ 1) (y : UnitSphere d) :
    sphereEval P y = constantCoeff P +
      ∑ j : Fin (d + 1), P.coeff (Finsupp.single j 1) *
        (y : EuclideanSpace ℝ (Fin (d + 1))) j := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, ContinuousMap.coe_sum, Finset.sum_apply]
  have hsub : P.support ⊆
      insert 0 (Finset.univ.image fun j : Fin (d + 1) ↦ Finsupp.single j 1) := by
    intro m hm
    rw [Finset.mem_insert, Finset.mem_image]
    by_cases hm0 : m = 0
    · exact Or.inl hm0
    · right
      have hm_le : ∑ j : Fin (d + 1), m j ≤ 1 := by
        have := (le_totalDegree hm).trans hP
        rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at this
      obtain ⟨j₀, hj₀⟩ : ∃ j : Fin (d + 1), m j ≠ 0 := by
        by_contra! hall; exact hm0 (Finsupp.ext hall)
      have hj₀_le : m j₀ ≤ ∑ j : Fin (d + 1), m j :=
        Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
      have hm_sum1 : ∑ j : Fin (d + 1), m j = 1 := by omega
      have hm_j0 : m j₀ = 1 := by omega
      refine ⟨j₀, Finset.mem_univ j₀, Finsupp.ext fun j ↦ ?_⟩
      by_cases hj : j = j₀
      · subst hj; simp [hm_j0]
      · rw [Finsupp.single_eq_of_ne hj]
        by_contra hne
        have h2 : m j₀ + m j ≤ ∑ i : Fin (d + 1), m i :=
          Finset.add_le_sum (f := fun i ↦ m i) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ j₀) (Finset.mem_univ j) (Ne.symm hj)
        omega
  have hzero_outside : ∀ m ∈ insert (0 : Fin (d + 1) →₀ ℕ)
      (Finset.univ.image fun j : Fin (d + 1) ↦ Finsupp.single j 1),
      m ∉ P.support → sphereEval (monomial m (P.coeff m)) y = 0 := by
    intro m _ hm
    simp [notMem_support_iff.mp hm]
  rw [Finset.sum_subset hsub hzero_outside]
  have hnotmem : (0 : Fin (d + 1) →₀ ℕ) ∉
      Finset.univ.image (fun j : Fin (d + 1) ↦ Finsupp.single j 1) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j hj
    exact absurd (DFunLike.congr_fun hj j) (by simp)
  rw [Finset.sum_insert hnotmem, Finset.sum_image (fun a _ b _ hab ↦ by
    by_contra hne
    exact absurd (DFunLike.congr_fun hab a) (by simp [Finsupp.single_eq_of_ne hne]))]
  simp only [sphereEval_apply, eval_monomial, Finsupp.prod_zero_index, mul_one, constantCoeff_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Finsupp.prod_single_index]

/-- `antipodalPairConfig d` is an antipodal $1$-sharp configuration on $S^d$ for every $d$. -/
theorem isSharpConfiguration_one_antipodalPairConfig (d : ℕ) :
    IsSharpConfiguration d 1 (antipodalPairConfig d) := by
  rw [isSharpConfiguration_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have h0 := congrArg (fun z : UnitSphere d ↦ (z : EuclideanSpace ℝ (Fin (d + 1))) 0) hij
      simp [antipodalPairConfig] at h0
      linarith
    · exfalso
      have h0 := congrArg (fun z : UnitSphere d ↦ (z : EuclideanSpace ℝ (Fin (d + 1))) 0) hij
      simp [antipodalPairConfig] at h0
      linarith
    · rfl
  · rw [isSphericalDesign_iff]
    refine ⟨by omega, fun P hP ↦ ?_⟩
    have hP1 : P.totalDegree ≤ 1 := by simpa using hP
    have hcongr : (fun y : UnitSphere d ↦ sphereEval P y) = fun y : UnitSphere d ↦
        constantCoeff P + ∑ j : Fin (d + 1), P.coeff (Finsupp.single j 1) *
          (y : EuclideanSpace ℝ (Fin (d + 1))) j := by
      ext y; exact sphereEval_eq_of_totalDegree_le_one hP1 y
    rw [hcongr]
    have hint_coord : ∀ j : Fin (d + 1),
        ∫ y : UnitSphere d, (y : EuclideanSpace ℝ (Fin (d + 1))) j ∂(sphereProbMeasure d) = 0 := by
      intro j
      rw [sphereProbMeasure_def]
      have hcoe := integral_coe_uniformSphereMeasure (E := EuclideanSpace ℝ (Fin (d + 1)))
      have hint_vec : Integrable (fun y : UnitSphere d ↦ (y : EuclideanSpace ℝ (Fin (d + 1))))
          (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
        continuous_subtype_val.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hclm := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hint_vec
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v j) hcoe
      simpa using hclm.trans h0
    have hint_ind : ∀ s : Finset (Fin (d + 1)),
        Integrable (fun y : UnitSphere d ↦
          ∑ j ∈ s, P.coeff (Finsupp.single j 1) *
            (y : EuclideanSpace ℝ (Fin (d + 1))) j) (sphereProbMeasure d) ∧
        ∫ y : UnitSphere d,
          (∑ j ∈ s, P.coeff (Finsupp.single j 1) *
            (y : EuclideanSpace ℝ (Fin (d + 1))) j) ∂(sphereProbMeasure d) = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp
      | insert j s hj ih =>
        have hterm_int : Integrable (fun y : UnitSphere d ↦
            P.coeff (Finsupp.single j 1) *
              (y : EuclideanSpace ℝ (Fin (d + 1))) j) (sphereProbMeasure d) :=
          ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
            continuous_subtype_val)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
        have hsum_fn : (fun y : UnitSphere d ↦
            ∑ k ∈ insert j s, P.coeff (Finsupp.single k 1) *
              (y : EuclideanSpace ℝ (Fin (d + 1))) k) =
            fun y : UnitSphere d ↦ P.coeff (Finsupp.single j 1) *
              (y : EuclideanSpace ℝ (Fin (d + 1))) j +
              ∑ k ∈ s, P.coeff (Finsupp.single k 1) *
                (y : EuclideanSpace ℝ (Fin (d + 1))) k := by
          ext y; exact Finset.sum_insert hj
        rw [hsum_fn]
        refine ⟨hterm_int.add ih.1, ?_⟩
        rw [integral_add hterm_int ih.1, ih.2, add_zero, integral_const_mul, hint_coord j,
          mul_zero]
    have hint_const : Integrable (fun _ : UnitSphere d ↦ constantCoeff P) (sphereProbMeasure d) :=
      integrable_const _
    rw [integral_add hint_const (hint_ind Finset.univ).1, integral_const,
      (hint_ind Finset.univ).2]
    simp only [probReal_univ, one_smul, add_zero, Fin.sum_univ_two, Nat.cast_ofNat]
    rw [sphereEval_eq_of_totalDegree_le_one hP1, sphereEval_eq_of_totalDegree_le_one hP1]
    have hneg_coord : ∀ j : Fin (d + 1),
        (antipodalPairConfig d 1 : EuclideanSpace ℝ (Fin (d + 1))) j =
          -(antipodalPairConfig d 0 : EuclideanSpace ℝ (Fin (d + 1))) j := by
      intro j; simp [antipodalPairConfig]
    simp_rw [hneg_coord, mul_neg, Finset.sum_neg_distrib]
    ring
  · have hset : pairInnerProducts (antipodalPairConfig d) = {-1} := by
      ext t
      rw [mem_pairInnerProducts_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨i, j, hij, _, rfl⟩
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · rw [inner_unitSphere_eq_neg_one_iff]; rfl
        · rw [inner_unitSphere_eq_neg_one_iff]; simp [antipodalPairConfig]
        · exact absurd rfl hij
      · rintro rfl
        refine ⟨0, 1, by decide, ?_, ?_⟩
        · intro heq
          have h0 := congrArg (fun z : UnitSphere d ↦ (z : EuclideanSpace ℝ (Fin (d + 1))) 0) heq
          simp [antipodalPairConfig] at h0
          linarith
        · rw [inner_unitSphere_eq_neg_one_iff]; rfl
    rw [hset, Finset.card_singleton]

private def equiVertex (c s : ℝ) (hc : c ^ 2 + s ^ 2 = 1) : UnitSphere 1 :=
  ⟨c • EuclideanSpace.single 0 1 + s • EuclideanSpace.single 1 1, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    have hsum :
        ∑ i : Fin 2, ‖(c • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) i‖ ^ 2 = 1 := by
      rw [Fin.sum_univ_two]
      simpa [Real.norm_eq_abs, sq_abs] using hc
    rw [hsum, Real.sqrt_one]⟩

private lemma norm_sq_half_sqrt_three : (-1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma norm_sq_half_neg_sqrt_three : (-1 / 2 : ℝ) ^ 2 + (-Real.sqrt 3 / 2) ^ 2 = 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- The inscribed equilateral triangle on $S^1 \subset \mathbb{R}^2$ with vertices
$(1, 0)$, $(-1/2, \sqrt{3}/2)$, and $(-1/2, -\sqrt{3}/2)$. -/
def equilateralTriangleConfig : Fin 3 → UnitSphere 1 :=
  ![equiVertex 1 0 (by norm_num),
    equiVertex (-1 / 2) (Real.sqrt 3 / 2) norm_sq_half_sqrt_three,
    equiVertex (-1 / 2) (-Real.sqrt 3 / 2) norm_sq_half_neg_sqrt_three]

private lemma inner_equiVertex {c₁ s₁ c₂ s₂ : ℝ}
    {h₁ : c₁ ^ 2 + s₁ ^ 2 = 1} {h₂ : c₂ ^ 2 + s₂ ^ 2 = 1} :
    ⟪(equiVertex c₁ s₁ h₁ : EuclideanSpace ℝ (Fin 2)),
      (equiVertex c₂ s₂ h₂ : EuclideanSpace ℝ (Fin 2))⟫ = c₁ * c₂ + s₁ * s₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [equiVertex]
  ring

private lemma inner_equilateralTriangleConfig_offDiag {i j : Fin 3} (hij : i ≠ j) :
    ⟪(equilateralTriangleConfig i : EuclideanSpace ℝ (Fin 2)),
      (equilateralTriangleConfig j : EuclideanSpace ℝ (Fin 2))⟫ = -1 / 2 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · dsimp [equilateralTriangleConfig]; rw [inner_equiVertex]; ring
  · dsimp [equilateralTriangleConfig]; rw [inner_equiVertex]; ring
  · dsimp [equilateralTriangleConfig]; rw [inner_equiVertex]; ring
  · exact absurd rfl hij
  · dsimp [equilateralTriangleConfig]; rw [inner_equiVertex]; nlinarith
  · dsimp [equilateralTriangleConfig]; rw [inner_equiVertex]; ring
  · dsimp [equilateralTriangleConfig]; rw [inner_equiVertex]; nlinarith
  · exact absurd rfl hij

/-- `equilateralTriangleConfig` is a strongly $1$-sharp configuration of $N = 3$ points on $S^1$. -/
theorem isStronglySharpConfig_one_equilateralTriangleConfig :
    IsStronglySharpConfig 1 equilateralTriangleConfig := by
  have hinj : Function.Injective equilateralTriangleConfig := by
    intro i j hij
    by_contra hne
    have h1 := (inner_unitSphere_eq_one_iff _ _).mpr hij
    have h2 := inner_equilateralTriangleConfig_offDiag hne
    linarith
  have hdes2 : IsSphericalDesign 1 2 equilateralTriangleConfig := by
    rw [isSphericalDesign_iff_sum_sphericalGegenbauerPoly_eq_zero le_rfl (by omega)]
    intro k hk1 hk2
    have hk_cases : k = 1 ∨ k = 2 := by omega
    have hself : ∀ i : Fin 3,
        ⟪(equilateralTriangleConfig i : EuclideanSpace ℝ (Fin 2)),
          (equilateralTriangleConfig i : EuclideanSpace ℝ (Fin 2))⟫ = 1 :=
      fun i ↦ (inner_unitSphere_eq_one_iff _ _).mpr rfl
    rcases hk_cases with rfl | rfl
    · have hP1 : Polynomial.sphericalGegenbauerPoly ℝ (1 + 1) 1 = Polynomial.X :=
        Polynomial.sphericalGegenbauerPoly_one ℝ (1 + 1)
      rw [hP1]
      simp only [Polynomial.eval_X, Fin.sum_univ_three, hself,
        inner_equilateralTriangleConfig_offDiag (by decide : (0 : Fin 3) ≠ 1),
        inner_equilateralTriangleConfig_offDiag (by decide : (0 : Fin 3) ≠ 2),
        inner_equilateralTriangleConfig_offDiag (by decide : (1 : Fin 3) ≠ 0),
        inner_equilateralTriangleConfig_offDiag (by decide : (1 : Fin 3) ≠ 2),
        inner_equilateralTriangleConfig_offDiag (by decide : (2 : Fin 3) ≠ 0),
        inner_equilateralTriangleConfig_offDiag (by decide : (2 : Fin 3) ≠ 1)]
      ring
    · have hP2 : Polynomial.sphericalGegenbauerPoly ℝ (1 + 1) 2 =
          Polynomial.C 2 * Polynomial.X ^ 2 - 1 :=
        Polynomial.sphericalGegenbauerPoly_two_two ℝ
      rw [hP2]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, Fin.sum_univ_three, hself,
        inner_equilateralTriangleConfig_offDiag (by decide : (0 : Fin 3) ≠ 1),
        inner_equilateralTriangleConfig_offDiag (by decide : (0 : Fin 3) ≠ 2),
        inner_equilateralTriangleConfig_offDiag (by decide : (1 : Fin 3) ≠ 0),
        inner_equilateralTriangleConfig_offDiag (by decide : (1 : Fin 3) ≠ 2),
        inner_equilateralTriangleConfig_offDiag (by decide : (2 : Fin 3) ≠ 0),
        inner_equilateralTriangleConfig_offDiag (by decide : (2 : Fin 3) ≠ 1)]
      ring
  have hpair : pairInnerProducts equilateralTriangleConfig = {-1 / 2} := by
    ext t
    rw [mem_pairInnerProducts_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨i, j, hij, _, rfl⟩
      exact inner_equilateralTriangleConfig_offDiag hij
    · rintro rfl
      exact ⟨0, 1, by decide, hinj.ne (by decide),
        inner_equilateralTriangleConfig_offDiag (by decide)⟩
  rw [isStronglySharpConfig_iff, isSharpConfiguration_iff]
  exact ⟨⟨hinj, hdes2.mono (by omega), by rw [hpair, Finset.card_singleton]⟩, hdes2⟩

end Papers.arxiv_2203_13756

end
