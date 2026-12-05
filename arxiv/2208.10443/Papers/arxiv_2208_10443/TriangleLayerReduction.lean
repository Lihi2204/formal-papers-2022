module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zewen Shen, Kirill Serkh, "Rapid evaluation
   of Newtonian potentials on planar domains", arXiv:2208.10443,
   https://arxiv.org/abs/2208.10443, DOI: https://doi.org/10.1137/22M1526666. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10443.PotentialAlgorithm

import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Triangle Edge Layer-Potential Reduction and `y`-Swept Anti-Laplacian DP

Formalization of the `y`-swept two-term dynamic-programming anti-Laplacian recurrence
(`\label{for:antiy}`, Section 4.1) and the straight-edge boundary layer-potential reduction
(Sections 4.2 and 4.3 of `arXiv:2208.10443v4`): decomposing the boundary Green flux integral on
regular curves and piecewise-regular finite edge partitions into single- and double-layer
potentials, and reducing polynomial anti-Laplacian straight-edge layer potentials directly to
Helsing–Ojala complex Cauchy and logarithmic contour moments. All declarations live in
`namespace Papers.arxiv_2208_10443`.

## Main declarations

* **Section 4.1 — `y`-swept 2-term DP anti-Laplacian recurrence**:
  `antiLaplacianCoeffDPY`, `antiLaplacianCoeffDPY_poisson_eq`,
  `antiLaplacianCoeffDPY_eq_coeff_antiLaplacianY`.
* **Sections 4.2 & 4.3 — Boundary Green flux to layer-potential decomposition**:
  `integral_poissonGreenBoundaryFlux_eq_singleLayerPot_sub_doubleLayerPot`,
  `sum_integral_poissonGreenBoundaryFlux_eq_layerPots`,
  `integral_poissonGreenBoundaryFlux_partition`.
* **Sections 4.2 & 4.3 — Straight-edge polynomial anti-Laplacian Helsing–Ojala reduction**:
  `straightEdge`, `deriv_straightEdge`, `curveSpeed_straightEdge`,
  `outerUnitNormalParam_straightEdge`, `straightEdgeComplexPoly`,
  `eval_straightEdgeComplexPoly`, `natDegree_straightEdgeComplexPoly_le`,
  `doubleLayerPot_straightEdge_antiLaplacianBalanced_eq_re_sum`,
  `singleLayerPot_straightEdge_antiLaplacianBalanced_eq_re_sum`,
  `singleLayerPot_straightEdge_antiLaplacianBalanced_eq_re_sum_cauchy`,
  `straightEdge_antiLaplacianBalanced_witness`.

## Source correspondence

* `test225.tex` (`arXiv:2208.10443v4`):
  - Section 4.1 (`\label{for:antiy}`, lines 790–815): `antiLaplacianCoeffDPY`,
    `antiLaplacianCoeffDPY_poisson_eq`, `antiLaplacianCoeffDPY_eq_coeff_antiLaplacianY`.
  - Section 4.2 (`\label{sec:neareval}`, lines 834–863) and Section 4.3
    (lines 885–925): `integral_poissonGreenBoundaryFlux_eq_singleLayerPot_sub_doubleLayerPot`,
    `sum_integral_poissonGreenBoundaryFlux_eq_layerPots`,
    `integral_poissonGreenBoundaryFlux_partition`, `straightEdge`, `straightEdgeComplexPoly`,
    `doubleLayerPot_straightEdge_antiLaplacianBalanced_eq_re_sum`,
    `singleLayerPot_straightEdge_antiLaplacianBalanced_eq_re_sum`,
    `singleLayerPot_straightEdge_antiLaplacianBalanced_eq_re_sum_cauchy`,
    `straightEdge_antiLaplacianBalanced_witness`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_10443

open MeasureTheory Set
open scoped Polynomial Topology

/-! ### Section 1: `y`-Swept Anti-Laplacian DP Recurrence -/

section AntiLaplacianDPY

/-- Two-term dynamic-programming recurrence computing the `y`-swept anti-Laplacian monomial
coefficients of a bivariate polynomial with coefficient table `c : ℕ → ℕ → ℝ` in $O(1)$ arithmetic
operations per output bidegree `(p, q)`. -/
noncomputable def antiLaplacianCoeffDPY (c : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 0
  | _, 1 => 0
  | p, q + 2 =>
      (c p q - ((p : ℝ) + 2) * ((p : ℝ) + 1) * antiLaplacianCoeffDPY c (p + 2) q) /
        (((q : ℝ) + 2) * ((q : ℝ) + 1))

/-- Definitional vanishing of `antiLaplacianCoeffDPY` at `q = 0`. -/
theorem antiLaplacianCoeffDPY_def_zero (c : ℕ → ℕ → ℝ) (p : ℕ) :
    antiLaplacianCoeffDPY c p 0 = 0 := rfl

@[simp, grind =]
theorem antiLaplacianCoeffDPY_zero (c : ℕ → ℕ → ℝ) (p : ℕ) :
    antiLaplacianCoeffDPY c p 0 = 0 := rfl

@[simp, grind =]
theorem antiLaplacianCoeffDPY_one (c : ℕ → ℕ → ℝ) (p : ℕ) :
    antiLaplacianCoeffDPY c p 1 = 0 := rfl

/-- Constant-time ($O(1)$) recurrence step of `antiLaplacianCoeffDPY` at `(p, q + 2)`. -/
@[simp, grind =]
theorem antiLaplacianCoeffDPY_add_two (c : ℕ → ℕ → ℝ) (p q : ℕ) :
    antiLaplacianCoeffDPY c p (q + 2) =
      (c p q - ((p : ℝ) + 2) * ((p : ℝ) + 1) * antiLaplacianCoeffDPY c (p + 2) q) /
        (((q : ℝ) + 2) * ((q : ℝ) + 1)) := rfl

/-- Exact discrete Poisson equation satisfied by `antiLaplacianCoeffDPY`: for all `m, n : ℕ`,
$(m + 2)(m + 1)\,u(m + 2, n) + (n + 2)(n + 1)\,u(m, n + 2) = c(m, n)$. -/
theorem antiLaplacianCoeffDPY_poisson_eq (c : ℕ → ℕ → ℝ) (m n : ℕ) :
    ((m : ℝ) + 2) * ((m : ℝ) + 1) * antiLaplacianCoeffDPY c (m + 2) n +
        ((n : ℝ) + 2) * ((n : ℝ) + 1) * antiLaplacianCoeffDPY c m (n + 2) =
      c m n := by
  rw [antiLaplacianCoeffDPY_add_two]
  have hn : (((n : ℝ) + 2) * ((n : ℝ) + 1)) ≠ 0 := by positivity
  field_simp [hn]
  ring

private lemma coeff_laplacian_fin_two' (u : MvPolynomial (Fin 2) ℝ) (m n : ℕ) :
    (MvPolynomial.laplacian u).coeff (Finsupp.single 0 m + Finsupp.single 1 n) =
      ((m : ℝ) + 2) * ((m : ℝ) + 1) *
          u.coeff (Finsupp.single 0 (m + 2) + Finsupp.single 1 n) +
        ((n : ℝ) + 2) * ((n : ℝ) + 1) *
          u.coeff (Finsupp.single 0 m + Finsupp.single 1 (n + 2)) := by
  let s : Fin 2 →₀ ℕ := Finsupp.single 0 m + Finsupp.single 1 n
  have hadd : (MvPolynomial.laplacian u).coeff s =
      ((MvPolynomial.pderiv 0) ((MvPolynomial.pderiv 0) u)).coeff s +
        ((MvPolynomial.pderiv 1) ((MvPolynomial.pderiv 1) u)).coeff s := by
    rw [MvPolynomial.laplacian_apply, Fin.sum_univ_two]
    exact congrArg (fun f : (Fin 2 →₀ ℕ) →₀ ℝ ↦ f s)
      (AddMonoidAlgebra.coeff_add
        ((MvPolynomial.pderiv 0) ((MvPolynomial.pderiv 0) u))
        ((MvPolynomial.pderiv 1) ((MvPolynomial.pderiv 1) u)))
  rw [hadd, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
    MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
  have hs0 : s + Finsupp.single (0 : Fin 2) 1 + Finsupp.single (0 : Fin 2) 1 =
      Finsupp.single 0 (m + 2) + Finsupp.single 1 n := by ext i; fin_cases i <;> simp [s]
  have hs1 : s + Finsupp.single (1 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 =
      Finsupp.single 0 m + Finsupp.single 1 (n + 2) := by ext i; fin_cases i <;> simp [s]
  have ha0 : (s + Finsupp.single (0 : Fin 2) (1 : ℕ)) 0 = m + 1 := by simp [s]
  have hb0 : s 0 = m := by simp [s]
  have ha1 : (s + Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = n + 1 := by simp [s]
  have hb1 : s 1 = n := by simp [s]
  rw [hs0, hs1, ha0, hb0, ha1, hb1]; push_cast; ring

private lemma coeff_antiLaplacianMonomY_lt_two {m n p q : ℕ} (hq : q < 2) :
    (MvPolynomial.antiLaplacianMonomY ℝ m n).coeff
      (Finsupp.single 0 p + Finsupp.single 1 q) = 0 := by
  rw [MvPolynomial.antiLaplacianMonomY_def, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
    MvPolynomial.coeff_monomial]
  split_ifs with heq
  · have h1 := congrArg (fun s : Fin 2 →₀ ℕ ↦ s 1) heq
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide)] at h1
    omega
  · simp

private lemma coeff_antiLaplacianY_lt_two (f : MvPolynomial (Fin 2) ℝ) {p q : ℕ} (hq : q < 2) :
    (MvPolynomial.antiLaplacianY f).coeff (Finsupp.single 0 p + Finsupp.single 1 q) = 0 := by
  rw [MvPolynomial.antiLaplacianY_apply, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [MvPolynomial.coeff_smul, coeff_antiLaplacianMonomY_lt_two hq, smul_zero]

private lemma antiLaplacianCoeffDPY_eq_coeff_antiLaplacianY_aux (f : MvPolynomial (Fin 2) ℝ) :
    ∀ q p : ℕ,
      antiLaplacianCoeffDPY (fun m n ↦ f.coeff (Finsupp.single 0 m + Finsupp.single 1 n)) p q =
        (MvPolynomial.antiLaplacianY f).coeff (Finsupp.single 0 p + Finsupp.single 1 q)
  | 0, p => (coeff_antiLaplacianY_lt_two f (by omega)).symm
  | 1, p => (coeff_antiLaplacianY_lt_two f (by omega)).symm
  | q + 2, p => by
      have hlap := coeff_laplacian_fin_two' (MvPolynomial.antiLaplacianY f) p q
      rw [MvPolynomial.laplacian_antiLaplacianY] at hlap
      have ih := antiLaplacianCoeffDPY_eq_coeff_antiLaplacianY_aux f q (p + 2)
      rw [antiLaplacianCoeffDPY_add_two, ih, hlap]
      have hq : (((q : ℝ) + 2) * ((q : ℝ) + 1)) ≠ 0 := by positivity
      field_simp [hq]
      ring

/-- Exact equivalence between `antiLaplacianCoeffDPY` and `MvPolynomial.antiLaplacianY`: for every
bivariate polynomial `f : MvPolynomial (Fin 2) ℝ` and every bidegree `(p, q)`,
`antiLaplacianCoeffDPY` applied to `f`'s monomial coefficients equals the `(p, q)` monomial
coefficient of `MvPolynomial.antiLaplacianY f`. -/
theorem antiLaplacianCoeffDPY_eq_coeff_antiLaplacianY (f : MvPolynomial (Fin 2) ℝ) :
    ∀ p q : ℕ,
      antiLaplacianCoeffDPY (fun m n ↦ f.coeff (Finsupp.single 0 m + Finsupp.single 1 n)) p q =
        (MvPolynomial.antiLaplacianY f).coeff (Finsupp.single 0 p + Finsupp.single 1 q) :=
  fun p q ↦ antiLaplacianCoeffDPY_eq_coeff_antiLaplacianY_aux f q p

end AntiLaplacianDPY

/-! ### Section 2: Boundary Green Flux to Layer-Potential Decomposition -/

section BoundaryFluxDecomposition

/-- Decomposition of a single-curve Poisson Green boundary flux integral into the difference of
the Euclidean 1-D single-layer potential of the outward normal derivative and the Euclidean 1-D
double-layer potential of the boundary trace. -/
theorem integral_poissonGreenBoundaryFlux_eq_singleLayerPot_sub_doubleLayerPot
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {γ_E : ℝ → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hsl : IntervalIntegrable
      (fun t ↦ planarPoissonGreen x (γ_E t) *
        fderiv ℝ φ (γ_E t) (BoundaryElement.outerUnitNormalParam (deriv γ_E) t) *
        BoundaryElement.curveSpeed (deriv γ_E) t)
      volume a b)
    (hdl : IntervalIntegrable
      (fun t ↦ (-BoundaryElement.doubleLayerKernel x (γ_E t)
          (BoundaryElement.outerUnitNormalParam (deriv γ_E) t)) *
        φ (γ_E t) * BoundaryElement.curveSpeed (deriv γ_E) t)
      volume a b) :
    (∫ t in a..b,
        poissonGreenBoundaryFlux (φ ∘ toComplexLinearIsometryEquiv.symm)
          (BoundaryElement.toComplex ∘ γ_E) (BoundaryElement.toComplex x) t) =
      singleLayerPot γ_E
        (fun t ↦ fderiv ℝ φ (γ_E t) (BoundaryElement.outerUnitNormalParam (deriv γ_E) t)) a b x -
        doubleLayerPot γ_E (fun t ↦ φ (γ_E t)) a b x := by
  have hpt :
      (fun t ↦
        poissonGreenBoundaryFlux (φ ∘ toComplexLinearIsometryEquiv.symm)
          (BoundaryElement.toComplex ∘ γ_E) (BoundaryElement.toComplex x) t) =
      fun t ↦
        (planarPoissonGreen x (γ_E t) *
          fderiv ℝ φ (γ_E t) (BoundaryElement.outerUnitNormalParam (deriv γ_E) t) *
          BoundaryElement.curveSpeed (deriv γ_E) t) -
        ((-BoundaryElement.doubleLayerKernel x (γ_E t)
          (BoundaryElement.outerUnitNormalParam (deriv γ_E) t)) *
          φ (γ_E t) * BoundaryElement.curveSpeed (deriv γ_E) t) := by
    funext t
    rw [poissonGreenBoundaryFlux_toComplex_eq]
    ring
  rw [hpt, intervalIntegral.integral_sub hsl hdl, singleLayerPot_def, doubleLayerPot_def]

/-- Piecewise finite edge decomposition of the boundary Green flux into a difference of finite sums
of single-layer and double-layer potentials over edges `i ∈ I`. -/
theorem sum_integral_poissonGreenBoundaryFlux_eq_layerPots
    {ι : Type*} (I : Finset ι) {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {γ_E : ι → ℝ → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    {a b : ι → ℝ}
    (hsl : ∀ i ∈ I, IntervalIntegrable
      (fun t ↦ planarPoissonGreen x (γ_E i t) *
        fderiv ℝ φ (γ_E i t) (BoundaryElement.outerUnitNormalParam (deriv (γ_E i)) t) *
        BoundaryElement.curveSpeed (deriv (γ_E i)) t)
      volume (a i) (b i))
    (hdl : ∀ i ∈ I, IntervalIntegrable
      (fun t ↦ (-BoundaryElement.doubleLayerKernel x (γ_E i t)
          (BoundaryElement.outerUnitNormalParam (deriv (γ_E i)) t)) *
        φ (γ_E i t) * BoundaryElement.curveSpeed (deriv (γ_E i)) t)
      volume (a i) (b i)) :
    (∑ i ∈ I, ∫ t in a i..b i,
        poissonGreenBoundaryFlux (φ ∘ toComplexLinearIsometryEquiv.symm)
          (BoundaryElement.toComplex ∘ γ_E i) (BoundaryElement.toComplex x) t) =
      (∑ i ∈ I, singleLayerPot (γ_E i)
        (fun t ↦ fderiv ℝ φ (γ_E i t) (BoundaryElement.outerUnitNormalParam (deriv (γ_E i)) t))
        (a i) (b i) x) -
        (∑ i ∈ I, doubleLayerPot (γ_E i) (fun t ↦ φ (γ_E i t)) (a i) (b i) x) := by
  have hsum :
      (∑ i ∈ I, ∫ t in a i..b i,
          poissonGreenBoundaryFlux (φ ∘ toComplexLinearIsometryEquiv.symm)
            (BoundaryElement.toComplex ∘ γ_E i) (BoundaryElement.toComplex x) t) =
        ∑ i ∈ I,
          (singleLayerPot (γ_E i)
            (fun t ↦ fderiv ℝ φ (γ_E i t) (BoundaryElement.outerUnitNormalParam (deriv (γ_E i)) t))
            (a i) (b i) x -
          doubleLayerPot (γ_E i) (fun t ↦ φ (γ_E i t)) (a i) (b i) x) :=
    Finset.sum_congr rfl fun i hi ↦
      integral_poissonGreenBoundaryFlux_eq_singleLayerPot_sub_doubleLayerPot
        (hsl i hi) (hdl i hi)
  rw [hsum, Finset.sum_sub_distrib]

/-- Partition decomposition of the boundary Green flux along a closed or open parametrized curve
`γ_E` subdivided at parameter breakpoints `t : Fin (k + 1) → ℝ`: the full flux integral from
`t 0` to `t (Fin.last k)` equals the edge-by-edge sum of `singleLayerPot - doubleLayerPot` over
each subinterval `[t i.castSucc, t i.succ]`. -/
theorem integral_poissonGreenBoundaryFlux_partition
    {k : ℕ} (t : Fin (k + 1) → ℝ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {γ_E : ℝ → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hsl : ∀ i : Fin k, IntervalIntegrable
      (fun s ↦ planarPoissonGreen x (γ_E s) *
        fderiv ℝ φ (γ_E s) (BoundaryElement.outerUnitNormalParam (deriv γ_E) s) *
        BoundaryElement.curveSpeed (deriv γ_E) s)
      volume (t i.castSucc) (t i.succ))
    (hdl : ∀ i : Fin k, IntervalIntegrable
      (fun s ↦ (-BoundaryElement.doubleLayerKernel x (γ_E s)
          (BoundaryElement.outerUnitNormalParam (deriv γ_E) s)) *
        φ (γ_E s) * BoundaryElement.curveSpeed (deriv γ_E) s)
      volume (t i.castSucc) (t i.succ)) :
    (∫ s in (t 0)..(t (Fin.last k)),
        poissonGreenBoundaryFlux (φ ∘ toComplexLinearIsometryEquiv.symm)
          (BoundaryElement.toComplex ∘ γ_E) (BoundaryElement.toComplex x) s) =
      ∑ i : Fin k,
        (singleLayerPot γ_E
          (fun s ↦ fderiv ℝ φ (γ_E s) (BoundaryElement.outerUnitNormalParam (deriv γ_E) s))
          (t i.castSucc) (t i.succ) x -
          doubleLayerPot γ_E (fun s ↦ φ (γ_E s)) (t i.castSucc) (t i.succ) x) := by
  let a : ℕ → ℝ := fun j ↦ if hj : j ≤ k then t ⟨j, Nat.lt_succ_of_le hj⟩ else t (Fin.last k)
  have ha0 : a 0 = t 0 := by simp [a]
  have hak : a k = t (Fin.last k) := by simp [a, Fin.last]
  have hadj : ∀ j < k, IntervalIntegrable
      (fun s ↦
        poissonGreenBoundaryFlux (φ ∘ toComplexLinearIsometryEquiv.symm)
          (BoundaryElement.toComplex ∘ γ_E) (BoundaryElement.toComplex x) s)
      volume (a j) (a (j + 1)) := by
    intro j hj
    have hj1 : j ≤ k := hj.le
    have hj2 : j + 1 ≤ k := hj
    have hpt :
        (fun s ↦
          poissonGreenBoundaryFlux (φ ∘ toComplexLinearIsometryEquiv.symm)
            (BoundaryElement.toComplex ∘ γ_E) (BoundaryElement.toComplex x) s) =
        fun s ↦
          (planarPoissonGreen x (γ_E s) *
            fderiv ℝ φ (γ_E s) (BoundaryElement.outerUnitNormalParam (deriv γ_E) s) *
            BoundaryElement.curveSpeed (deriv γ_E) s) -
          ((-BoundaryElement.doubleLayerKernel x (γ_E s)
            (BoundaryElement.outerUnitNormalParam (deriv γ_E) s)) *
            φ (γ_E s) * BoundaryElement.curveSpeed (deriv γ_E) s) := by
      funext s; rw [poissonGreenBoundaryFlux_toComplex_eq]; ring
    rw [hpt]
    simp only [a, hj1, hj2, ↓reduceDIte]
    exact (hsl ⟨j, hj⟩).sub (hdl ⟨j, hj⟩)
  rw [← ha0, ← hak, ← intervalIntegral.sum_integral_adjacent_intervals hadj,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi1 : (i : ℕ) ≤ k := i.isLt.le
  have hi2 : (i : ℕ) + 1 ≤ k := i.isLt
  simp only [a, hi1, hi2, ↓reduceDIte]
  exact integral_poissonGreenBoundaryFlux_eq_singleLayerPot_sub_doubleLayerPot (hsl i) (hdl i)

end BoundaryFluxDecomposition

/-! ### Section 3: Straight-Edge Polynomial Anti-Laplacian Reduction to Helsing–Ojala Moments -/

section StraightEdgeReduction

/-- Straight-edge affine parametrization $t \mapsto p_0 + t v$ in $\mathbb{R}^2$. -/
def straightEdge (p₀ v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  p₀ + t • v

/-- Definitional expansion of `straightEdge`. -/
theorem straightEdge_def (p₀ v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    straightEdge p₀ v t = p₀ + t • v := rfl

@[simp, grind =]
theorem straightEdge_apply (p₀ v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    straightEdge p₀ v t = p₀ + t • v := rfl

/-- Constant tangent velocity `(straightEdge p₀ v)'(t) = v`. -/
@[simp, grind =]
theorem deriv_straightEdge (p₀ v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    deriv (straightEdge p₀ v) t = v := by
  rw [show straightEdge p₀ v = fun x ↦ p₀ + x • v from rfl]
  have h := ((hasDerivAt_id t).smul_const v).const_add p₀
  simp only [one_smul] at h
  exact h.deriv

/-- Constant arc-length speed `curveSpeed (deriv (straightEdge p₀ v)) t = ‖v‖`. -/
@[grind =]
theorem curveSpeed_straightEdge (p₀ v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    BoundaryElement.curveSpeed (deriv (straightEdge p₀ v)) t = ‖v‖ := by
  rw [BoundaryElement.curveSpeed_def, deriv_straightEdge]

/-- Constant outward unit normal along `straightEdge p₀ v`. -/
@[grind =]
theorem outerUnitNormalParam_straightEdge (p₀ v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    BoundaryElement.outerUnitNormalParam (deriv (straightEdge p₀ v)) t =
      BoundaryElement.outerUnitNormalParam (fun _ ↦ v) 0 := by
  rw [BoundaryElement.outerUnitNormalParam_def, BoundaryElement.outerUnitNormalParam_def,
    deriv_straightEdge]

/-- Complex affine reparametrization lifting a real univariate polynomial `q : ℝ[X]` along
$t \mapsto p_0 + t v$ ($v \ne 0$) to a complex polynomial in $z = \mathrm{toComplex}(p_0 + t v)$. -/
noncomputable def straightEdgeComplexPoly
    (p₀ v : EuclideanSpace ℝ (Fin 2)) (q : ℝ[X]) : ℂ[X] :=
  (q.map (algebraMap ℝ ℂ)).comp
    (Polynomial.C (-(BoundaryElement.toComplex p₀ / BoundaryElement.toComplex v)) +
      Polynomial.C ((BoundaryElement.toComplex v)⁻¹) * Polynomial.X)

/-- Definitional expansion of `straightEdgeComplexPoly`. -/
theorem straightEdgeComplexPoly_def
    (p₀ v : EuclideanSpace ℝ (Fin 2)) (q : ℝ[X]) :
    straightEdgeComplexPoly p₀ v q =
      (q.map (algebraMap ℝ ℂ)).comp
        (Polynomial.C (-(BoundaryElement.toComplex p₀ / BoundaryElement.toComplex v)) +
          Polynomial.C ((BoundaryElement.toComplex v)⁻¹) * Polynomial.X) := rfl

/-- Evaluating `straightEdgeComplexPoly p₀ v q` at `BoundaryElement.toComplex (straightEdge p₀ v t)`
recovers `(q.eval t : ℂ)` whenever `v ≠ 0`. -/
@[grind =]
theorem eval_straightEdgeComplexPoly {p₀ v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (q : ℝ[X]) (t : ℝ) :
    (straightEdgeComplexPoly p₀ v q).eval (BoundaryElement.toComplex (straightEdge p₀ v t)) =
      ((q.eval t : ℝ) : ℂ) := by
  have hw : BoundaryElement.toComplex v ≠ 0 := by
    intro h0
    exact hv (BoundaryElement.toComplex_injective (by rw [h0, BoundaryElement.toComplex_zero]))
  have hz : BoundaryElement.toComplex (straightEdge p₀ v t) =
      BoundaryElement.toComplex p₀ + (t : ℂ) * BoundaryElement.toComplex v := by
    rw [straightEdge_def, BoundaryElement.toComplex_add, BoundaryElement.toComplex_smul,
      Complex.real_smul]
  have hlin :
      (Polynomial.C (-(BoundaryElement.toComplex p₀ / BoundaryElement.toComplex v)) +
        Polynomial.C ((BoundaryElement.toComplex v)⁻¹) * Polynomial.X).eval
          (BoundaryElement.toComplex (straightEdge p₀ v t)) = (t : ℂ) := by
    rw [hz]
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    field_simp [hw]
    ring
  rw [straightEdgeComplexPoly_def, Polynomial.eval_comp, hlin, Polynomial.eval_map,
    ← Complex.coe_algebraMap, Polynomial.eval₂_at_apply]

/-- Degree preservation bound: `(straightEdgeComplexPoly p₀ v q).natDegree ≤ q.natDegree`. -/
theorem natDegree_straightEdgeComplexPoly_le (p₀ v : EuclideanSpace ℝ (Fin 2)) (q : ℝ[X]) :
    (straightEdgeComplexPoly p₀ v q).natDegree ≤ q.natDegree := by
  rw [straightEdgeComplexPoly_def]
  refine (Polynomial.natDegree_comp_le).trans ?_
  have hlin :
      (Polynomial.C (-(BoundaryElement.toComplex p₀ / BoundaryElement.toComplex v)) +
        Polynomial.C ((BoundaryElement.toComplex v)⁻¹) * Polynomial.X).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  exact (Nat.mul_le_mul_left _ hlin).trans (by simp)

private lemma continuousOn_toComplex_straightEdge
    (p₀ v : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    ContinuousOn (BoundaryElement.toComplex ∘ straightEdge p₀ v) (uIcc a b) := by
  have hline : Continuous (straightEdge p₀ v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact (toComplexLinearIsometryEquiv.continuous.comp hline).continuousOn

private lemma deriv_toComplex_straightEdge
    (p₀ v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    deriv (BoundaryElement.toComplex ∘ straightEdge p₀ v) t = BoundaryElement.toComplex v := by
  rw [deriv_toComplex_comp, deriv_straightEdge]

private lemma intervalIntegrable_deriv_toComplex_straightEdge
    (p₀ v : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    IntervalIntegrable (deriv (BoundaryElement.toComplex ∘ straightEdge p₀ v)) volume a b := by
  have hfun : deriv (BoundaryElement.toComplex ∘ straightEdge p₀ v) =
      fun _ ↦ BoundaryElement.toComplex v := funext (deriv_toComplex_straightEdge p₀ v)
  rw [hfun]
  exact intervalIntegrable_const

private lemma poly_eval_eq_sum_range_of_le {P : ℂ[X]} {M : ℕ} (hM : P.natDegree ≤ M) (z : ℂ) :
    P.eval z = ∑ k ∈ Finset.range (M + 1), P.coeff k * z ^ k :=
  Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hM) z

/-- Reduction of the straight-edge double-layer potential of `MvPolynomial.antiLaplacianBalanced f`
(with `f.totalDegree ≤ N`) to the Helsing–Ojala monomial Cauchy contour moments
`monomialCauchyContour` of degree up to `N + 2`. -/
theorem doubleLayerPot_straightEdge_antiLaplacianBalanced_eq_re_sum
    {f : MvPolynomial (Fin 2) ℝ} {N : ℕ} (hf : f.totalDegree ≤ N)
    {p₀ v x : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) {a b : ℝ}
    (hx : ∀ t ∈ uIcc a b, straightEdge p₀ v t ≠ x) :
    doubleLayerPot (straightEdge p₀ v)
        (fun t ↦ evalMvPolyE (MvPolynomial.antiLaplacianBalanced f) (straightEdge p₀ v t))
        a b x =
      ((1 / (2 * Real.pi * Complex.I)) *
        ∑ k ∈ Finset.range (N + 3),
          (straightEdgeComplexPoly p₀ v
            (edgeTracePoly (MvPolynomial.antiLaplacianBalanced f) p₀ v)).coeff k *
            monomialCauchyContour
              (BoundaryElement.toComplex ∘ straightEdge p₀ v) a b
              (BoundaryElement.toComplex x) k).re := by
  let φ := MvPolynomial.antiLaplacianBalanced f
  let q_tr := straightEdgeComplexPoly p₀ v (edgeTracePoly φ p₀ v)
  let γ := BoundaryElement.toComplex ∘ straightEdge p₀ v
  have hγ_cont : ContinuousOn γ (uIcc a b) := continuousOn_toComplex_straightEdge p₀ v a b
  have hγ_int : IntervalIntegrable (deriv γ) volume a b :=
    intervalIntegrable_deriv_toComplex_straightEdge p₀ v a b
  have hxC : ∀ t ∈ uIcc a b, γ t ≠ BoundaryElement.toComplex x := fun t ht heq ↦
    hx t ht (BoundaryElement.toComplex_injective heq)
  have hint : IntervalIntegrable
      (fun t ↦
        (((evalMvPolyE φ (straightEdge p₀ v t) : ℝ) : ℂ) /
            (γ t - BoundaryElement.toComplex x)) *
          BoundaryElement.toComplex (deriv (straightEdge p₀ v) t))
      volume a b := by
    have hcont_num : ContinuousOn (fun t ↦ ((evalMvPolyE φ (straightEdge p₀ v t) : ℝ) : ℂ))
        (uIcc a b) := by
      have hre : Continuous (fun t ↦ evalMvPolyE φ (straightEdge p₀ v t)) :=
        (contDiff_evalMvPolyE (n := 0) φ).continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const))
      exact (Complex.continuous_ofReal.comp hre).continuousOn
    have hcont_den : ContinuousOn (fun t ↦ γ t - BoundaryElement.toComplex x) (uIcc a b) :=
      hγ_cont.sub continuousOn_const
    have hfn :
        (fun t ↦ (((evalMvPolyE φ (straightEdge p₀ v t) : ℝ) : ℂ) /
            (γ t - BoundaryElement.toComplex x)) *
          BoundaryElement.toComplex (deriv (straightEdge p₀ v) t)) =
        fun t ↦ (((evalMvPolyE φ (straightEdge p₀ v t) : ℝ) : ℂ) /
            (γ t - BoundaryElement.toComplex x)) *
          BoundaryElement.toComplex v := by
      funext t; rw [deriv_straightEdge]
    rw [hfn]
    exact ((hcont_num.div hcont_den fun t ht ↦ sub_ne_zero.mpr (hxC t ht)).mul
      continuousOn_const).intervalIntegrable
  rw [doubleLayerPot_eq_re_cauchy hint]
  have hdeg : q_tr.natDegree ≤ N + 2 :=
    (natDegree_straightEdgeComplexPoly_le p₀ v _).trans
      (natDegree_edgeTracePoly_antiLaplacianBalanced_le hf p₀ v)
  have hcongr :
      (∫ t in a..b,
        (((evalMvPolyE φ (straightEdge p₀ v t) : ℝ) : ℂ) /
            (BoundaryElement.toComplex (straightEdge p₀ v t) - BoundaryElement.toComplex x)) *
          BoundaryElement.toComplex (deriv (straightEdge p₀ v) t)) =
      ∫ t in a..b,
        ((∑ k ∈ Finset.range (N + 3), q_tr.coeff k * (γ t) ^ k) /
          (γ t - BoundaryElement.toComplex x)) * deriv γ t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hval : ((evalMvPolyE φ (straightEdge p₀ v t) : ℝ) : ℂ) =
        ∑ k ∈ Finset.range (N + 3), q_tr.coeff k * (γ t) ^ k := by
      have hev : q_tr.eval (γ t) = ((evalMvPolyE φ (straightEdge p₀ v t) : ℝ) : ℂ) := by
        change (straightEdgeComplexPoly p₀ v (edgeTracePoly φ p₀ v)).eval
          (BoundaryElement.toComplex (straightEdge p₀ v t)) = _
        rw [eval_straightEdgeComplexPoly hv, eval_edgeTracePoly, straightEdge_def]
      rw [← hev]
      exact poly_eval_eq_sum_range_of_le hdeg (γ t)
    change (((evalMvPolyE φ (straightEdge p₀ v t) : ℝ) : ℂ) /
        (γ t - BoundaryElement.toComplex x)) *
        BoundaryElement.toComplex (deriv (straightEdge p₀ v) t) = _
    rw [hval, deriv_straightEdge, deriv_toComplex_straightEdge]
  rw [hcongr, polyCauchyContour_eq_sum (N + 2) (fun k ↦ q_tr.coeff k) hγ_cont hγ_int hxC]

/-- Reduction of the straight-edge single-layer potential of the normal derivative of
`MvPolynomial.antiLaplacianBalanced f` (with `f.totalDegree ≤ N`) to the Helsing–Ojala
monomial logarithmic contour moments `monomialLogContour` of degree up to
`N + 1`. -/
theorem singleLayerPot_straightEdge_antiLaplacianBalanced_eq_re_sum
    {f : MvPolynomial (Fin 2) ℝ} {N : ℕ} (hf : f.totalDegree ≤ N)
    {p₀ v x : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) {a b : ℝ}
    (hslit : ∀ t ∈ uIcc a b,
      BoundaryElement.toComplex (straightEdge p₀ v t) - BoundaryElement.toComplex x ∈
        Complex.slitPlane) :
    singleLayerPot (straightEdge p₀ v)
        (fun t ↦ fderiv ℝ (evalMvPolyE (MvPolynomial.antiLaplacianBalanced f))
          (straightEdge p₀ v t) (BoundaryElement.outerUnitNormalParam (fun _ ↦ v) 0))
        a b x =
      (1 / (2 * Real.pi)) *
        (∑ k ∈ Finset.range (N + 2),
          (((‖v‖ : ℝ) : ℂ) / BoundaryElement.toComplex v *
            (straightEdgeComplexPoly p₀ v
              (edgeNormalDerivPoly (MvPolynomial.antiLaplacianBalanced f) p₀ v
                (BoundaryElement.outerUnitNormalParam (fun _ ↦ v) 0))).coeff k) *
            monomialLogContour
              (BoundaryElement.toComplex ∘ straightEdge p₀ v)
              (fun t ↦ Complex.log (BoundaryElement.toComplex (straightEdge p₀ v t) -
                BoundaryElement.toComplex x)) a b k).re := by
  let φ := MvPolynomial.antiLaplacianBalanced f
  let n_v := BoundaryElement.outerUnitNormalParam (fun _ ↦ v) 0
  let q_nd := straightEdgeComplexPoly p₀ v (edgeNormalDerivPoly φ p₀ v n_v)
  let γ := BoundaryElement.toComplex ∘ straightEdge p₀ v
  have hγ' : ∀ t ∈ uIcc a b, deriv (straightEdge p₀ v) t ≠ 0 := fun t _ ↦ by
    rw [deriv_straightEdge]; exact hv
  have hγ_cont : ContinuousOn γ (uIcc a b) := continuousOn_toComplex_straightEdge p₀ v a b
  have hγ_int : IntervalIntegrable (deriv γ) volume a b :=
    intervalIntegrable_deriv_toComplex_straightEdge p₀ v a b
  have hlog_cont : ContinuousOn (fun t ↦ Complex.log (γ t - BoundaryElement.toComplex x))
      (uIcc a b) :=
    ContinuousOn.clog (hγ_cont.sub continuousOn_const) hslit
  have hint : IntervalIntegrable
      (fun t ↦ Complex.log (γ t - BoundaryElement.toComplex x) *
        (((fderiv ℝ (evalMvPolyE φ) (straightEdge p₀ v t) n_v *
          ‖deriv (straightEdge p₀ v) t‖ : ℝ) : ℂ)))
      volume a b := by
    have hnd_cont : ContinuousOn
        (fun t ↦ ((fderiv ℝ (evalMvPolyE φ) (straightEdge p₀ v t) n_v : ℝ) : ℂ)) (uIcc a b) := by
      have hre : Continuous (fun t ↦ fderiv ℝ (evalMvPolyE φ) (straightEdge p₀ v t) n_v) := by
        have hfderiv : Continuous (fderiv ℝ (evalMvPolyE φ)) :=
          (contDiff_evalMvPolyE (n := 1) φ).continuous_fderiv one_ne_zero
        exact (hfderiv.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
          continuous_const
      exact (Complex.continuous_ofReal.comp hre).continuousOn
    have hnorm_eq :
        (fun t ↦ Complex.log (γ t - BoundaryElement.toComplex x) *
          (((fderiv ℝ (evalMvPolyE φ) (straightEdge p₀ v t) n_v *
            ‖deriv (straightEdge p₀ v) t‖ : ℝ) : ℂ))) =
        fun t ↦ Complex.log (γ t - BoundaryElement.toComplex x) *
          (((fderiv ℝ (evalMvPolyE φ) (straightEdge p₀ v t) n_v : ℝ) : ℂ) *
            ((‖v‖ : ℝ) : ℂ)) := by
      funext t; rw [deriv_straightEdge]; push_cast; rfl
    rw [hnorm_eq]
    exact (hlog_cont.mul (hnd_cont.mul continuousOn_const)).intervalIntegrable
  rw [singleLayerPot_eq_re_complexLog hγ' hint]
  have hdeg : q_nd.natDegree ≤ N + 1 :=
    (natDegree_straightEdgeComplexPoly_le p₀ v _).trans
      (natDegree_edgeNormalDerivPoly_antiLaplacianBalanced_le hf p₀ v n_v)
  have hcongr :
      (∫ t in a..b,
        Complex.log (BoundaryElement.toComplex (straightEdge p₀ v t) -
          BoundaryElement.toComplex x) *
          (((fderiv ℝ (evalMvPolyE φ) (straightEdge p₀ v t) n_v *
              ‖deriv (straightEdge p₀ v) t‖ : ℝ) : ℂ) /
            BoundaryElement.toComplex (deriv (straightEdge p₀ v) t)) *
          BoundaryElement.toComplex (deriv (straightEdge p₀ v) t)) =
      ∫ t in a..b,
        Complex.log (γ t - BoundaryElement.toComplex x) *
          (∑ k ∈ Finset.range (N + 2),
            (((‖v‖ : ℝ) : ℂ) / BoundaryElement.toComplex v * q_nd.coeff k) * (γ t) ^ k) *
          deriv γ t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hval : ((fderiv ℝ (evalMvPolyE φ) (straightEdge p₀ v t) n_v : ℝ) : ℂ) =
        ∑ k ∈ Finset.range (N + 2), q_nd.coeff k * (γ t) ^ k := by
      have hev : q_nd.eval (γ t) =
          ((fderiv ℝ (evalMvPolyE φ) (straightEdge p₀ v t) n_v : ℝ) : ℂ) := by
        change (straightEdgeComplexPoly p₀ v (edgeNormalDerivPoly φ p₀ v n_v)).eval
          (BoundaryElement.toComplex (straightEdge p₀ v t)) = _
        rw [eval_straightEdgeComplexPoly hv, eval_edgeNormalDerivPoly, straightEdge_def]
      rw [← hev]
      exact poly_eval_eq_sum_range_of_le hdeg (γ t)
    change Complex.log (γ t - BoundaryElement.toComplex x) *
        (((fderiv ℝ (evalMvPolyE φ) (straightEdge p₀ v t) n_v *
            ‖deriv (straightEdge p₀ v) t‖ : ℝ) : ℂ) /
          BoundaryElement.toComplex (deriv (straightEdge p₀ v) t)) *
        BoundaryElement.toComplex (deriv (straightEdge p₀ v) t) = _
    rw [deriv_straightEdge, deriv_toComplex_straightEdge]
    push_cast
    rw [hval]
    have hsum : (∑ k ∈ Finset.range (N + 2), q_nd.coeff k * (γ t) ^ k) * ((‖v‖ : ℝ) : ℂ) /
          BoundaryElement.toComplex v =
        ∑ k ∈ Finset.range (N + 2),
          (((‖v‖ : ℝ) : ℂ) / BoundaryElement.toComplex v * q_nd.coeff k) * (γ t) ^ k := by
      rw [Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]
  rw [hcongr, polyLogContour_eq_sum (N + 1)
    (fun k ↦ ((‖v‖ : ℝ) : ℂ) / BoundaryElement.toComplex v * q_nd.coeff k)
    hγ_cont hγ_int hslit]
  rfl

/-- Complete algebraic Helsing–Ojala reduction of the straight-edge single-layer potential directly
to endpoint logarithms and `monomialCauchyContour` via
`polyLogContour_eq_sum_cauchy`. -/
theorem singleLayerPot_straightEdge_antiLaplacianBalanced_eq_re_sum_cauchy
    {f : MvPolynomial (Fin 2) ℝ} {N : ℕ} (hf : f.totalDegree ≤ N)
    {p₀ v x : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) {a b : ℝ}
    (hslit : ∀ t ∈ uIcc a b,
      BoundaryElement.toComplex (straightEdge p₀ v t) - BoundaryElement.toComplex x ∈
        Complex.slitPlane) :
    singleLayerPot (straightEdge p₀ v)
        (fun t ↦ fderiv ℝ (evalMvPolyE (MvPolynomial.antiLaplacianBalanced f))
          (straightEdge p₀ v t) (BoundaryElement.outerUnitNormalParam (fun _ ↦ v) 0))
        a b x =
      (1 / (2 * Real.pi)) *
        (∑ k ∈ Finset.range (N + 2),
          (((‖v‖ : ℝ) : ℂ) / BoundaryElement.toComplex v *
            (straightEdgeComplexPoly p₀ v
              (edgeNormalDerivPoly (MvPolynomial.antiLaplacianBalanced f) p₀ v
                (BoundaryElement.outerUnitNormalParam (fun _ ↦ v) 0))).coeff k) *
            ((((BoundaryElement.toComplex (straightEdge p₀ v b)) ^ (k + 1) *
                  Complex.log (BoundaryElement.toComplex (straightEdge p₀ v b) -
                    BoundaryElement.toComplex x) -
                (BoundaryElement.toComplex (straightEdge p₀ v a)) ^ (k + 1) *
                  Complex.log (BoundaryElement.toComplex (straightEdge p₀ v a) -
                    BoundaryElement.toComplex x)) -
              monomialCauchyContour
                (BoundaryElement.toComplex ∘ straightEdge p₀ v) a b
                (BoundaryElement.toComplex x) (k + 1)) / (k + 1 : ℂ))).re := by
  let γ := BoundaryElement.toComplex ∘ straightEdge p₀ v
  have hγ_cont : ContinuousOn γ (uIcc a b) := continuousOn_toComplex_straightEdge p₀ v a b
  have hγ_diff : ∀ t ∈ Ioo (min a b) (max a b), DifferentiableAt ℝ γ t := fun _ _ ↦
    toComplexLinearIsometryEquiv.differentiableAt.comp _
      ((differentiableAt_const _).add (differentiableAt_id.smul_const v))
  have hγ_int : IntervalIntegrable (deriv γ) volume a b :=
    intervalIntegrable_deriv_toComplex_straightEdge p₀ v a b
  rw [singleLayerPot_straightEdge_antiLaplacianBalanced_eq_re_sum hf hv hslit]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change _ * monomialLogContour γ
      (fun t ↦ Complex.log (γ t - BoundaryElement.toComplex x)) a b k = _
  rw [monomialLogContour_complexLog_eq k hγ_cont hγ_diff hγ_int hslit]
  rfl

private lemma intervalIntegrable_straightEdge_singleLayer_aux
    (φ : MvPolynomial (Fin 2) ℝ) (p₀ v x : EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (hx : ∀ t ∈ uIcc a b, straightEdge p₀ v t ≠ x) :
    IntervalIntegrable
      (fun t ↦ planarPoissonGreen x (straightEdge p₀ v t) *
        fderiv ℝ (evalMvPolyE φ) (straightEdge p₀ v t)
          (BoundaryElement.outerUnitNormalParam (deriv (straightEdge p₀ v)) t) *
        BoundaryElement.curveSpeed (deriv (straightEdge p₀ v)) t)
      volume a b := by
  have hline : Continuous (straightEdge p₀ v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hdiff_ne : ∀ t ∈ uIcc a b, ‖x - straightEdge p₀ v t‖ ≠ 0 := fun t ht ↦
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx t ht).symm)
  have hcont_G : ContinuousOn (fun t ↦ planarPoissonGreen x (straightEdge p₀ v t)) (uIcc a b) := by
    have hfn : (fun t ↦ planarPoissonGreen x (straightEdge p₀ v t)) =
        fun t ↦ (1 / (2 * Real.pi)) * Real.log ‖x - straightEdge p₀ v t‖ :=
      funext fun t ↦ planarPoissonGreen_def x _
    rw [hfn]
    exact continuousOn_const.mul
      ((continuousOn_const.sub hline.continuousOn).norm.log hdiff_ne)
  have hcont_nd : ContinuousOn
      (fun t ↦ fderiv ℝ (evalMvPolyE φ) (straightEdge p₀ v t)
        (BoundaryElement.outerUnitNormalParam (deriv (straightEdge p₀ v)) t))
      (uIcc a b) := by
    let n_v := BoundaryElement.outerUnitNormalParam (fun _ ↦ v) 0
    have hfn :
        (fun t ↦ fderiv ℝ (evalMvPolyE φ) (straightEdge p₀ v t)
          (BoundaryElement.outerUnitNormalParam (deriv (straightEdge p₀ v)) t)) =
        fun t ↦ fderiv ℝ (evalMvPolyE φ) (straightEdge p₀ v t) n_v :=
      funext fun t ↦ by rw [outerUnitNormalParam_straightEdge]
    rw [hfn]
    have hfderiv : Continuous (fderiv ℝ (evalMvPolyE φ)) :=
      (contDiff_evalMvPolyE (n := 1) φ).continuous_fderiv one_ne_zero
    exact ((hfderiv.comp hline).clm_apply continuous_const).continuousOn
  have hcont_sp : ContinuousOn
      (fun t ↦ BoundaryElement.curveSpeed (deriv (straightEdge p₀ v)) t) (uIcc a b) := by
    have hfn : (fun t ↦ BoundaryElement.curveSpeed (deriv (straightEdge p₀ v)) t) =
        fun _ ↦ ‖v‖ := funext (curveSpeed_straightEdge p₀ v)
    rw [hfn]
    exact continuousOn_const
  exact ((hcont_G.mul hcont_nd).mul hcont_sp).intervalIntegrable

private lemma intervalIntegrable_straightEdge_doubleLayer_aux
    (φ : MvPolynomial (Fin 2) ℝ) (p₀ v x : EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (hx : ∀ t ∈ uIcc a b, straightEdge p₀ v t ≠ x) :
    IntervalIntegrable
      (fun t ↦ (-BoundaryElement.doubleLayerKernel x (straightEdge p₀ v t)
          (BoundaryElement.outerUnitNormalParam (deriv (straightEdge p₀ v)) t)) *
        evalMvPolyE φ (straightEdge p₀ v t) *
        BoundaryElement.curveSpeed (deriv (straightEdge p₀ v)) t)
      volume a b := by
  have hline : Continuous (straightEdge p₀ v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hdiff_ne : ∀ t ∈ uIcc a b, ‖x - straightEdge p₀ v t‖ ≠ 0 := fun t ht ↦
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx t ht).symm)
  have hcont_K : ContinuousOn
      (fun t ↦ -BoundaryElement.doubleLayerKernel x (straightEdge p₀ v t)
        (BoundaryElement.outerUnitNormalParam (deriv (straightEdge p₀ v)) t))
      (uIcc a b) := by
    let n_v := BoundaryElement.outerUnitNormalParam (fun _ ↦ v) 0
    have hfn :
        (fun t ↦ -BoundaryElement.doubleLayerKernel x (straightEdge p₀ v t)
          (BoundaryElement.outerUnitNormalParam (deriv (straightEdge p₀ v)) t)) =
        fun t ↦ -(1 / (2 * Real.pi) *
          (inner ℝ (x - straightEdge p₀ v t) n_v / ‖x - straightEdge p₀ v t‖ ^ 2)) :=
      funext fun t ↦ by
        rw [outerUnitNormalParam_straightEdge, BoundaryElement.doubleLayerKernel_def]
    rw [hfn]
    have hsub : Continuous (fun t ↦ x - straightEdge p₀ v t) := continuous_const.sub hline
    have hnum : Continuous (fun t ↦ inner ℝ (x - straightEdge p₀ v t) n_v) :=
      hsub.inner continuous_const
    have hden : Continuous (fun t ↦ ‖x - straightEdge p₀ v t‖ ^ 2) := (hsub.norm).pow 2
    exact (continuousOn_const.mul
      (hnum.continuousOn.div hden.continuousOn fun t ht ↦ pow_ne_zero 2 (hdiff_ne t ht))).neg
  have hcont_tr : ContinuousOn (fun t ↦ evalMvPolyE φ (straightEdge p₀ v t)) (uIcc a b) :=
    ((contDiff_evalMvPolyE (n := 0) φ).continuous.comp hline).continuousOn
  have hcont_sp : ContinuousOn
      (fun t ↦ BoundaryElement.curveSpeed (deriv (straightEdge p₀ v)) t) (uIcc a b) := by
    have hfn : (fun t ↦ BoundaryElement.curveSpeed (deriv (straightEdge p₀ v)) t) =
        fun _ ↦ ‖v‖ := funext (curveSpeed_straightEdge p₀ v)
    rw [hfn]
    exact continuousOn_const
  exact ((hcont_K.mul hcont_tr).mul hcont_sp).intervalIntegrable

/-- Joint non-vacuity witness on the bottom edge of the unit reference simplex (`p₀ = 0`,
`v = !₂[1, 0]`, `a = 0`, `b = 1`, `N = 0`, `f = 1`, `x = !₂[1 / 2, 1 / 2]`): simultaneously
verifies every hypothesis and conclusion of
`doubleLayerPot_straightEdge_antiLaplacianBalanced_eq_re_sum`,
`singleLayerPot_straightEdge_antiLaplacianBalanced_eq_re_sum`, and
`integral_poissonGreenBoundaryFlux_eq_singleLayerPot_sub_doubleLayerPot`. -/
theorem straightEdge_antiLaplacianBalanced_witness :
    let p₀ : EuclideanSpace ℝ (Fin 2) := 0
    let v : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let x : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]
    let f : MvPolynomial (Fin 2) ℝ := 1
    let φ := MvPolynomial.antiLaplacianBalanced f
    let n_v := BoundaryElement.outerUnitNormalParam (fun _ ↦ v) 0
    let q_tr := straightEdgeComplexPoly p₀ v (edgeTracePoly φ p₀ v)
    let q_nd := straightEdgeComplexPoly p₀ v (edgeNormalDerivPoly φ p₀ v n_v)
    f.totalDegree ≤ 0 ∧
      v ≠ 0 ∧
      (∀ t ∈ uIcc (0 : ℝ) 1, straightEdge p₀ v t ≠ x) ∧
      (∀ t ∈ uIcc (0 : ℝ) 1,
        BoundaryElement.toComplex (straightEdge p₀ v t) - BoundaryElement.toComplex x ∈
          Complex.slitPlane) ∧
      IntervalIntegrable
        (fun t ↦ planarPoissonGreen x (straightEdge p₀ v t) *
          fderiv ℝ (evalMvPolyE φ) (straightEdge p₀ v t)
            (BoundaryElement.outerUnitNormalParam (deriv (straightEdge p₀ v)) t) *
          BoundaryElement.curveSpeed (deriv (straightEdge p₀ v)) t)
        volume (0 : ℝ) 1 ∧
      IntervalIntegrable
        (fun t ↦ (-BoundaryElement.doubleLayerKernel x (straightEdge p₀ v t)
            (BoundaryElement.outerUnitNormalParam (deriv (straightEdge p₀ v)) t)) *
          evalMvPolyE φ (straightEdge p₀ v t) *
          BoundaryElement.curveSpeed (deriv (straightEdge p₀ v)) t)
        volume (0 : ℝ) 1 ∧
      doubleLayerPot (straightEdge p₀ v)
          (fun t ↦ evalMvPolyE φ (straightEdge p₀ v t)) 0 1 x =
        ((1 / (2 * Real.pi * Complex.I)) *
          ∑ k ∈ Finset.range 3,
            q_tr.coeff k *
              monomialCauchyContour
                (BoundaryElement.toComplex ∘ straightEdge p₀ v) 0 1
                (BoundaryElement.toComplex x) k).re ∧
      singleLayerPot (straightEdge p₀ v)
          (fun t ↦ fderiv ℝ (evalMvPolyE φ) (straightEdge p₀ v t) n_v) 0 1 x =
        (1 / (2 * Real.pi)) *
          (∑ k ∈ Finset.range 2,
            (((‖v‖ : ℝ) : ℂ) / BoundaryElement.toComplex v * q_nd.coeff k) *
              monomialLogContour
                (BoundaryElement.toComplex ∘ straightEdge p₀ v)
                (fun t ↦ Complex.log (BoundaryElement.toComplex (straightEdge p₀ v t) -
                  BoundaryElement.toComplex x)) 0 1 k).re ∧
      (∫ t in (0 : ℝ)..1,
          poissonGreenBoundaryFlux
            (evalMvPolyE φ ∘ toComplexLinearIsometryEquiv.symm)
            (BoundaryElement.toComplex ∘ straightEdge p₀ v) (BoundaryElement.toComplex x) t) =
        singleLayerPot (straightEdge p₀ v)
          (fun t ↦ fderiv ℝ (evalMvPolyE φ) (straightEdge p₀ v t)
            (BoundaryElement.outerUnitNormalParam (deriv (straightEdge p₀ v)) t)) 0 1 x -
          doubleLayerPot (straightEdge p₀ v)
            (fun t ↦ evalMvPolyE φ (straightEdge p₀ v t)) 0 1 x := by
  intro p₀ v x f φ n_v q_tr q_nd
  have hf : f.totalDegree ≤ 0 := by simp [f]
  have hv : v ≠ 0 := by
    intro h0
    have h0' := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
    simp [v] at h0'
  have hslit : ∀ t ∈ uIcc (0 : ℝ) 1,
      BoundaryElement.toComplex (straightEdge p₀ v t) - BoundaryElement.toComplex x ∈
        Complex.slitPlane := by
    intro t _
    rw [Complex.mem_slitPlane_iff]
    right
    simp only [straightEdge_def, p₀, v, x, zero_add, Complex.sub_im,
      BoundaryElement.toComplex_im]
    simp
  have hx : ∀ t ∈ uIcc (0 : ℝ) 1, straightEdge p₀ v t ≠ x := fun t ht heq ↦ by
    have h0 := hslit t ht
    rw [heq, sub_self] at h0
    exact Complex.slitPlane_ne_zero h0 rfl
  have hsl := intervalIntegrable_straightEdge_singleLayer_aux φ p₀ v x 0 1 hx
  have hdl := intervalIntegrable_straightEdge_doubleLayer_aux φ p₀ v x 0 1 hx
  refine ⟨hf, hv, hx, hslit, hsl, hdl, ?_, ?_, ?_⟩
  · exact doubleLayerPot_straightEdge_antiLaplacianBalanced_eq_re_sum hf hv hx
  · exact singleLayerPot_straightEdge_antiLaplacianBalanced_eq_re_sum hf hv hslit
  · exact integral_poissonGreenBoundaryFlux_eq_singleLayerPot_sub_doubleLayerPot hsl hdl

end StraightEdgeReduction

end Papers.arxiv_2208_10443
