module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Fermo, Domenico Mezzanotte, Donatella
   Occorsio, "A product integration rule on equispaced nodes for highly oscillating integrals",
   arXiv:2207.08881, https://arxiv.org/abs/2207.08881. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.DitzianTotikBernstein
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Oscillatory Product Integration Definitions (`arXiv:2207.08881v1`)

Core definitions for the equispaced product integration rules of Luisa Fermo, Domenico Mezzanotte,
and Donatella Occorsio (`arXiv:2207.08881v1`, Sections 1--4):

- Complex Fourier-type oscillatory integral $\int_{-a}^a e^{-\mathrm{i}\omega(x - y)} f(x)\,dx$
  (`complexOscillatoryIntegral`) and its real/imaginary trigonometric kernels
  $\kappa(u) \in \{\sin u, \cos u\}$ (`OscillatoryKernelKind`).
- Target oscillatory integral $\mathcal{I}^\omega(f, y) = \int_{-a}^a \kappa(\omega(y - x))
  f(x)\,dx$, $\ell$-iterated generalized Bernstein basis $\bar{p}_{m, j}^{(\ell)}(x)$
  (`iteratedBernsteinBasis`), semi-discrete generalized-Bernstein product rule
  $\mathcal{I}_{m, \ell}^\omega(f, y)$, semi-discrete remainder
  $\mathcal{R}_{m, \ell}^\omega(f, y)$, and oscillatory modified moments $q_i(y)$.
- Frequency-adapted uniform subdivision $[-a, a] = \bigcup_{h = 1}^N [x_{h - 1}, x_h]$ with
  $N = \lfloor \omega a / \pi \rfloor + 1$, affine reference maps $\gamma_h : [x_{h - 1}, x_h]
  \to [-1, 1]$, symmetric $m$-point Gauss--Legendre nodes/weights on $[-1, 1]$, subinterval
  quadrature errors $\varepsilon_m^{i, h}(y)$, approximate moments $\tilde{q}_{m, i}(y)$, the
  fully discrete product integration rule $\widetilde{\mathcal{I}}_{m, \ell}^\omega(f, y)$, and the
  empirical reference difference $e_{m, \ell}^\omega(f, y)$.

## Main declarations
- `Papers.arxiv_2207_08881.complexOscillatoryIntegral`,
  `Papers.arxiv_2207_08881.OscillatoryKernelKind`,
  `Papers.arxiv_2207_08881.OscillatoryKernelKind.eval`,
  `Papers.arxiv_2207_08881.oscillatoryIntegral`,
  `Papers.arxiv_2207_08881.iteratedBernsteinBasis`,
  `Papers.arxiv_2207_08881.iteratedBernsteinBasis_def`,
  `Papers.arxiv_2207_08881.iteratedBernsteinOp_eq_sum_basis`,
  `Papers.arxiv_2207_08881.iteratedBernsteinMatrix_two_pow`,
  `Papers.arxiv_2207_08881.iteratedBernsteinOp_two_pow`,
  `Papers.arxiv_2207_08881.bernsteinProductRule`,
  `Papers.arxiv_2207_08881.bernsteinProductRemainder`,
  `Papers.arxiv_2207_08881.modifiedMoment`,
  `Papers.arxiv_2207_08881.ditzianTotikWeight_symm`.
- `Papers.arxiv_2207_08881.subintervalCount`,
  `Papers.arxiv_2207_08881.subintervalCount_cast`,
  `Papers.arxiv_2207_08881.lt_subintervalCount_mul_pi`,
  `Papers.arxiv_2207_08881.subintervalStep`,
  `Papers.arxiv_2207_08881.subintervalNode`,
  `Papers.arxiv_2207_08881.subintervalToUnit`,
  `Papers.arxiv_2207_08881.unitToSubinterval`,
  `Papers.arxiv_2207_08881.gaussLegendreSymNode`,
  `Papers.arxiv_2207_08881.strictMono_gaussLegendreSymNode`,
  `Papers.arxiv_2207_08881.eval_shiftedLegendreReal_gaussLegendreSymNode`,
  `Papers.arxiv_2207_08881.gaussLegendreSymWeight`,
  `Papers.arxiv_2207_08881.subintervalGaussError`,
  `Papers.arxiv_2207_08881.approxModifiedMoment`,
  `Papers.arxiv_2207_08881.discreteProductRule`,
  `Papers.arxiv_2207_08881.empiricalQuadError`.

## Source correspondence
- `FMO2022_2.tex` (`arXiv:2207.08881v1`):
  Eq. (1.1) (`FMO2022_2.tex:140`, `complexOscillatoryIntegral`),
  Eq. (2.3) (`FMO2022_2.tex:177`, `iteratedBernsteinBasis`, `iteratedBernsteinBasis_def`),
  Eq. (2.4)–(2.5) (`FMO2022_2.tex:189–195`, `iteratedBernsteinMatrix_two_pow`,
  `iteratedBernsteinOp_two_pow`),
  Eq. (3.1) (`FMO2022_2.tex:208`, `OscillatoryKernelKind`, `oscillatoryIntegral`),
  Section 3 unnumbered decomposition (`FMO2022_2.tex:212`, `bernsteinProductRule`,
  `bernsteinProductRemainder`, `oscillatoryIntegral_eq_rule_add_remainder`),
  Eq. (3.3) (`FMO2022_2.tex:215–216`, `modifiedMoment`),
  Section 2.1 weight $\phi(x) = \sqrt{a^2 - x^2}$ (`FMO2022_2.tex:203`, `ditzianTotikWeight_symm`),
  Section 3.1 partition and Eq. (3.6) (`FMO2022_2.tex:236–248`, `subintervalCount`,
  `subintervalCount_cast`, `lt_subintervalCount_mul_pi`, `subintervalStep`, `subintervalNode`,
  `subintervalToUnit`, `unitToSubinterval`, `gaussLegendreSymNode`,
  `strictMono_gaussLegendreSymNode`, `eval_shiftedLegendreReal_gaussLegendreSymNode`,
  `gaussLegendreSymWeight`, `subintervalGaussError`, `approxModifiedMoment`),
  Eq. (3.7) (`FMO2022_2.tex:256–257`, `discreteProductRule`),
  Section 4 empirical error $e_{m, \ell}^\omega$ (`FMO2022_2.tex:271`, `empiricalQuadError`).

## Formalization Notes
- In Eq. (3.7) (`FMO2022_2.tex:257`), the printed kernel factor reads
  $\kappa(\omega(\gamma_h^{-1}(y - z_k)))$, whereas substituting Eq. (3.6) (`FMO2022_2.tex:246`)
  into Eq. (3.3) (`FMO2022_2.tex:216`) yields $\kappa(\omega(y - \gamma_h^{-1}(z_k)))$.
  `discreteProductRule` uses the consistent argument $\kappa(\omega(y - \gamma_h^{-1}(z_k)))$;
  see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2207_08881

/-- Symmetric-interval Ditzian--Totik weight identity
$\varphi_{-a, a}(x) = \sqrt{a^2 - x^2}$. -/
@[simp, grind =]
theorem ditzianTotikWeight_symm (a x : ℝ) :
    Approximation.ditzianTotikWeight (-a) a x = Real.sqrt (a ^ 2 - x ^ 2) := by
  rw [Approximation.ditzianTotikWeight_def]
  congr 1
  ring

/-- $\ell$-iterated generalized Bernstein basis polynomial on $[-a, a]$,
$\bar{p}_{m, j}^{(\ell)}(x) := \sum_{i = 0}^m \bar{p}_{m, i}(x)\,c_{i, j}^{(m, \ell)}$. -/
noncomputable def iteratedBernsteinBasis (a : ℝ) (m ℓ : ℕ) (j : Fin (m + 1)) (x : ℝ) : ℝ :=
  ∑ i : Fin (m + 1),
    Polynomial.intervalBernstein (-a) a m i x *
      Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j

/-- Definitional unfolding of `iteratedBernsteinBasis`. -/
lemma iteratedBernsteinBasis_def (a : ℝ) (m ℓ : ℕ) (j : Fin (m + 1)) (x : ℝ) :
    iteratedBernsteinBasis a m ℓ j x =
      ∑ i : Fin (m + 1),
        Polynomial.intervalBernstein (-a) a m i x *
          Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j := by rfl

/-- Basis expansion of the $\ell$-iterated generalized Bernstein polynomial on $[-a, a]$
(Equation (2.3)):
$\bar{B}_{m, \ell}(f, x) = \sum_{j = 0}^m \bar{p}_{m, j}^{(\ell)}(x)\,f(t_j)$. -/
theorem iteratedBernsteinOp_eq_sum_basis (a : ℝ) (m ℓ : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    Approximation.iteratedBernsteinOp (-a) a m ℓ f x =
      ∑ j : Fin (m + 1),
        iteratedBernsteinBasis a m ℓ j x * f (Approximation.bernsteinGridNode (-a) a m j) := by
  rw [Approximation.iteratedBernsteinOp_eq_sum_matrix]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm, iteratedBernsteinBasis_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Dyadic matrix recurrence for the iterated Boolean-sum collocation matrices
(Equation (2.4)):
$C_{m, 2^{p + 1}} = C_{m, 2^p} + (I - A)^{2^p} C_{m, 2^p}$. -/
theorem iteratedBernsteinMatrix_two_pow (a : ℝ) (m p : ℕ) :
    Approximation.iteratedBernsteinMatrix (-a) a m (2 ^ (p + 1)) =
      Approximation.iteratedBernsteinMatrix (-a) a m (2 ^ p) +
        (1 - Approximation.bernsteinCollocationMatrix (-a) a m) ^ (2 ^ p) *
          Approximation.iteratedBernsteinMatrix (-a) a m (2 ^ p) :=
  Approximation.iteratedBernsteinMatrix_two_pow (-a) a m p

/-- Dyadic operator recurrence for the iterated generalized Bernstein polynomials
(Equation (2.5)):
$\bar{B}_{m, 2^{p + 1}}(f, x) = 2\bar{B}_{m, 2^p}(f, x) -
\bar{B}_{m, 2^p}(\bar{B}_{m, 2^p}(f), x)$. -/
theorem iteratedBernsteinOp_two_pow (a : ℝ) (m p : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    Approximation.iteratedBernsteinOp (-a) a m (2 ^ (p + 1)) f x =
      2 * Approximation.iteratedBernsteinOp (-a) a m (2 ^ p) f x -
        Approximation.iteratedBernsteinOp (-a) a m (2 ^ p)
          (Approximation.iteratedBernsteinOp (-a) a m (2 ^ p) f) x :=
  Approximation.iteratedBernsteinOp_two_pow (-a) a m p f x

/-- Complex oscillatory integral $\int_{-a}^a e^{-\mathrm{i}\omega(x - y)} f(x)\,dx$. -/
noncomputable def complexOscillatoryIntegral (a ω : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℂ :=
  ∫ x in (-a)..a, Complex.exp (-Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ))) * (f x : ℂ)

/-- Definitional unfolding of `complexOscillatoryIntegral`. -/
lemma complexOscillatoryIntegral_def (a ω : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    complexOscillatoryIntegral a ω f y =
      ∫ x in (-a)..a, Complex.exp (-Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ))) * (f x : ℂ) := by
  rfl

/-- Choice of real or imaginary trigonometric kernel $\kappa(u) \in \{\sin(u), \cos(u)\}$ obtained
by decomposing $e^{-\mathrm{i}\omega(x - y)} = \cos(\omega(y - x)) + \mathrm{i}\sin(\omega(y - x))$.
-/
inductive OscillatoryKernelKind : Type
  /-- Sine oscillatory kernel $\kappa(u) = \sin(u)$. -/
  | sin
  /-- Cosine oscillatory kernel $\kappa(u) = \cos(u)$. -/
  | cos
  deriving DecidableEq, Repr

namespace OscillatoryKernelKind

/-- Evaluation $\kappa(u)$ of the oscillatory kernel at $u \in \mathbb{R}$. -/
noncomputable def eval : OscillatoryKernelKind → ℝ → ℝ
  | .sin, u => Real.sin u
  | .cos, u => Real.cos u

@[simp, grind =]
theorem eval_sin (u : ℝ) : eval .sin u = Real.sin u := by rfl

@[simp, grind =]
theorem eval_cos (u : ℝ) : eval .cos u = Real.cos u := by rfl

/-- Uniform pointwise bound $|\kappa(u)| \le 1$ for all $u \in \mathbb{R}$. -/
theorem abs_eval_le_one (k : OscillatoryKernelKind) (u : ℝ) : |k.eval u| ≤ 1 := by
  cases k
  · exact Real.abs_sin_le_one u
  · exact Real.abs_cos_le_one u

/-- Continuity of $u \mapsto \kappa(u)$ on $\mathbb{R}$. -/
theorem continuous_eval (k : OscillatoryKernelKind) : Continuous k.eval := by
  cases k
  · exact Real.continuous_sin
  · exact Real.continuous_cos

/-- Smoothness $C^\infty$ of $u \mapsto \kappa(u)$ on $\mathbb{R}$. -/
theorem contDiff_eval (k : OscillatoryKernelKind) (n : WithTop ℕ∞) : ContDiff ℝ n k.eval := by
  cases k
  · exact Real.contDiff_sin
  · exact Real.contDiff_cos

end OscillatoryKernelKind

/-- Target oscillatory integral
$\mathcal{I}^\omega(f, y) := \int_{-a}^a \kappa(\omega(y - x))\,f(x)\,dx$. -/
noncomputable def oscillatoryIntegral (k : OscillatoryKernelKind) (a ω : ℝ)
    (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x in (-a)..a, k.eval (ω * (y - x)) * f x

/-- Definitional unfolding of `oscillatoryIntegral`. -/
lemma oscillatoryIntegral_def (k : OscillatoryKernelKind) (a ω : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    oscillatoryIntegral k a ω f y = ∫ x in (-a)..a, k.eval (ω * (y - x)) * f x := by rfl

/-- Semi-discrete generalized-Bernstein product integration rule
$\mathcal{I}_{m, \ell}^\omega(f, y) := \int_{-a}^a \kappa(\omega(y - x))\,
(\bar{B}_{m, \ell} f)(x)\,dx$. -/
noncomputable def bernsteinProductRule (k : OscillatoryKernelKind) (a ω : ℝ) (m ℓ : ℕ)
    (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x in (-a)..a, k.eval (ω * (y - x)) * Approximation.iteratedBernsteinOp (-a) a m ℓ f x

/-- Definitional unfolding of `bernsteinProductRule`. -/
lemma bernsteinProductRule_def (k : OscillatoryKernelKind) (a ω : ℝ) (m ℓ : ℕ)
    (f : ℝ → ℝ) (y : ℝ) :
    bernsteinProductRule k a ω m ℓ f y =
      ∫ x in (-a)..a,
        k.eval (ω * (y - x)) * Approximation.iteratedBernsteinOp (-a) a m ℓ f x := by
  rfl

/-- Semi-discrete quadrature remainder
$\mathcal{R}_{m, \ell}^\omega(f, y) :=
\mathcal{I}^\omega(f, y) - \mathcal{I}_{m, \ell}^\omega(f, y)$. -/
noncomputable def bernsteinProductRemainder (k : OscillatoryKernelKind) (a ω : ℝ) (m ℓ : ℕ)
    (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  oscillatoryIntegral k a ω f y - bernsteinProductRule k a ω m ℓ f y

/-- Definitional unfolding of `bernsteinProductRemainder`. -/
lemma bernsteinProductRemainder_def (k : OscillatoryKernelKind) (a ω : ℝ) (m ℓ : ℕ)
    (f : ℝ → ℝ) (y : ℝ) :
    bernsteinProductRemainder k a ω m ℓ f y =
      oscillatoryIntegral k a ω f y - bernsteinProductRule k a ω m ℓ f y := by rfl

/-- Additive rule-plus-remainder decomposition
$\mathcal{I}^\omega(f, y) = \mathcal{I}_{m, \ell}^\omega(f, y) +
\mathcal{R}_{m, \ell}^\omega(f, y)$. -/
theorem oscillatoryIntegral_eq_rule_add_remainder (k : OscillatoryKernelKind) (a ω : ℝ)
    (m ℓ : ℕ) (f : ℝ → ℝ) (y : ℝ) :
    oscillatoryIntegral k a ω f y =
      bernsteinProductRule k a ω m ℓ f y + bernsteinProductRemainder k a ω m ℓ f y := by
  simp [bernsteinProductRemainder_def]

/-- Oscillatory modified moment
$q_i(y) := \int_{-a}^a \kappa(\omega(y - x))\,\bar{p}_{m, i}(x)\,dx$ against the $i$-th Bernstein
basis polynomial on $[-a, a]$. -/
noncomputable def modifiedMoment (k : OscillatoryKernelKind) (a ω : ℝ) (m : ℕ)
    (i : Fin (m + 1)) (y : ℝ) : ℝ :=
  ∫ x in (-a)..a, k.eval (ω * (y - x)) * Polynomial.intervalBernstein (-a) a m i x

/-- Definitional unfolding of `modifiedMoment`. -/
lemma modifiedMoment_def (k : OscillatoryKernelKind) (a ω : ℝ) (m : ℕ)
    (i : Fin (m + 1)) (y : ℝ) :
    modifiedMoment k a ω m i y =
      ∫ x in (-a)..a, k.eval (ω * (y - x)) * Polynomial.intervalBernstein (-a) a m i x := by rfl

/-- Number of subintervals $N = \lfloor \omega a / \pi \rfloor + 1$ in the frequency-adapted
uniform partition of $[-a, a]$. -/
noncomputable def subintervalCount (a ω : ℝ) : ℕ :=
  Int.toNat ⌊ω * a / Real.pi⌋ + 1

/-- Definitional unfolding of `subintervalCount`. -/
lemma subintervalCount_def (a ω : ℝ) :
    subintervalCount a ω = Int.toNat ⌊ω * a / Real.pi⌋ + 1 := by rfl

/-- `subintervalCount a ω` is always at least `1`. -/
theorem one_le_subintervalCount (a ω : ℝ) : 1 ≤ subintervalCount a ω :=
  Nat.le_add_left 1 _

/-- `subintervalCount a ω` is strictly positive. -/
theorem subintervalCount_pos (a ω : ℝ) : 0 < subintervalCount a ω :=
  Nat.succ_pos _

/-- Integer cast identity `(subintervalCount a ω : ℤ) = ⌊ω * a / Real.pi⌋ + 1` for `0 ≤ a` and
`0 ≤ ω`, confirming that `Int.toNat` does not truncate. -/
theorem subintervalCount_cast {a ω : ℝ} (ha : 0 ≤ a) (hω : 0 ≤ ω) :
    (subintervalCount a ω : ℤ) = ⌊ω * a / Real.pi⌋ + 1 := by
  have hnonneg : (0 : ℤ) ≤ ⌊ω * a / Real.pi⌋ :=
    Int.floor_nonneg.mpr (div_nonneg (mul_nonneg hω ha) Real.pi_pos.le)
  rw [subintervalCount_def, Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg hnonneg]

/-- Frequency-mesh lower bound $\omega a / \pi < N$ for `0 ≤ a` and `0 ≤ ω`. -/
theorem lt_subintervalCount_mul_pi {a ω : ℝ} (ha : 0 ≤ a) (hω : 0 ≤ ω) :
    ω * a / Real.pi < subintervalCount a ω := by
  have hcast : ((subintervalCount a ω : ℕ) : ℝ) = (⌊ω * a / Real.pi⌋ : ℝ) + 1 := by
    exact_mod_cast subintervalCount_cast ha hω
  rw [hcast]
  exact Int.lt_floor_add_one (ω * a / Real.pi)

/-- Uniform subinterval mesh width $\eta = 2a / N$. -/
noncomputable def subintervalStep (a ω : ℝ) : ℝ :=
  2 * a / (subintervalCount a ω : ℝ)

/-- Definitional unfolding of `subintervalStep`. -/
lemma subintervalStep_def (a ω : ℝ) :
    subintervalStep a ω = 2 * a / (subintervalCount a ω : ℝ) := by rfl

/-- Positivity of `subintervalStep a ω` whenever $a > 0$. -/
theorem subintervalStep_pos {a : ℝ} (ha : 0 < a) (ω : ℝ) : 0 < subintervalStep a ω :=
  div_pos (by linarith) (Nat.cast_pos.mpr (subintervalCount_pos a ω))

/-- Partition node $x_h = -a + h \eta$ for $0 \le h \le N$. -/
noncomputable def subintervalNode (a ω : ℝ) (h : ℕ) : ℝ :=
  -a + (h : ℝ) * subintervalStep a ω

/-- Definitional unfolding of `subintervalNode`. -/
lemma subintervalNode_def (a ω : ℝ) (h : ℕ) :
    subintervalNode a ω h = -a + (h : ℝ) * subintervalStep a ω := by rfl

@[simp, grind =]
theorem subintervalNode_zero (a ω : ℝ) : subintervalNode a ω 0 = -a := by
  simp [subintervalNode_def]

@[simp, grind =]
theorem subintervalNode_count (a ω : ℝ) :
    subintervalNode a ω (subintervalCount a ω) = a := by
  have hN : (subintervalCount a ω : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (subintervalCount_pos a ω).ne'
  simp only [subintervalNode_def, subintervalStep_def]
  field_simp [hN]
  ring

/-- Step recurrence $x_{h + 1} - x_h = \eta$ between consecutive partition nodes. -/
theorem subintervalNode_succ_sub (a ω : ℝ) (h : ℕ) :
    subintervalNode a ω (h + 1) - subintervalNode a ω h = subintervalStep a ω := by
  simp only [subintervalNode_def, Nat.cast_add, Nat.cast_one]
  ring

/-- Affine bijection $\gamma_{h + 1}(x) = 2 \frac{x - x_h}{\eta} - 1$ mapping $[x_h, x_{h + 1}]$
onto $[-1, 1]$. -/
noncomputable def subintervalToUnit (a ω : ℝ) (h : ℕ) (x : ℝ) : ℝ :=
  2 * (x - subintervalNode a ω h) / subintervalStep a ω - 1

/-- Definitional unfolding of `subintervalToUnit`. -/
lemma subintervalToUnit_def (a ω : ℝ) (h : ℕ) (x : ℝ) :
    subintervalToUnit a ω h x =
      2 * (x - subintervalNode a ω h) / subintervalStep a ω - 1 := by rfl

/-- Inverse affine map $\gamma_{h + 1}^{-1}(z) = x_h + \frac{\eta}{2}(z + 1)$ mapping $[-1, 1]$
onto $[x_h, x_{h + 1}]$. -/
noncomputable def unitToSubinterval (a ω : ℝ) (h : ℕ) (z : ℝ) : ℝ :=
  subintervalNode a ω h + subintervalStep a ω / 2 * (z + 1)

/-- Definitional unfolding of `unitToSubinterval`. -/
lemma unitToSubinterval_def (a ω : ℝ) (h : ℕ) (z : ℝ) :
    unitToSubinterval a ω h z =
      subintervalNode a ω h + subintervalStep a ω / 2 * (z + 1) := by rfl

/-- Left-inverse identity $\gamma_{h + 1}(\gamma_{h + 1}^{-1}(z)) = z$ for $a \neq 0$. -/
theorem subintervalToUnit_unitToSubinterval {a : ℝ} (ha : a ≠ 0) (ω : ℝ) (h : ℕ) (z : ℝ) :
    subintervalToUnit a ω h (unitToSubinterval a ω h z) = z := by
  have hN : (subintervalCount a ω : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (subintervalCount_pos a ω).ne'
  have hstep : subintervalStep a ω ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero ha) hN
  simp only [subintervalToUnit_def, unitToSubinterval_def]
  field_simp [hstep]
  ring

/-- Right-inverse identity $\gamma_{h + 1}^{-1}(\gamma_{h + 1}(x)) = x$ for $a \neq 0$. -/
theorem unitToSubinterval_subintervalToUnit {a : ℝ} (ha : a ≠ 0) (ω : ℝ) (h : ℕ) (x : ℝ) :
    unitToSubinterval a ω h (subintervalToUnit a ω h x) = x := by
  have hN : (subintervalCount a ω : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (subintervalCount_pos a ω).ne'
  have hstep : subintervalStep a ω ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero ha) hN
  simp only [subintervalToUnit_def, unitToSubinterval_def]
  field_simp [hstep]
  ring

/-- $\gamma_{h + 1}^{-1}$ maps $[-1, 1]$ into $[x_h, x_{h + 1}]$ when $a > 0$. -/
theorem unitToSubinterval_mem_subinterval {a : ℝ} (ha : 0 < a) (ω : ℝ) (h : ℕ)
    {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    unitToSubinterval a ω h z ∈
      Set.Icc (subintervalNode a ω h) (subintervalNode a ω (h + 1)) := by
  have hstep : 0 < subintervalStep a ω := subintervalStep_pos ha ω
  have h1 : 0 ≤ z + 1 := by linarith [hz.1]
  have h2 : z + 1 ≤ 2 := by linarith [hz.2]
  constructor
  · rw [unitToSubinterval_def]
    nlinarith
  · rw [unitToSubinterval_def, subintervalNode_def, subintervalNode_def, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- $\gamma_{h + 1}^{-1}$ maps $[-1, 1]$ into $[-a, a]$ for $0 \le h < N$ and $a > 0$. -/
theorem unitToSubinterval_mem_Icc {a : ℝ} (ha : 0 < a) (ω : ℝ)
    (h : Fin (subintervalCount a ω)) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    unitToSubinterval a ω h.1 z ∈ Set.Icc (-a) a := by
  have hsub := unitToSubinterval_mem_subinterval ha ω h.1 hz
  have hstep : 0 < subintervalStep a ω := subintervalStep_pos ha ω
  refine ⟨?_, ?_⟩
  · have hleft : -a ≤ subintervalNode a ω h.1 := by
      rw [subintervalNode_def]
      have : 0 ≤ (h.1 : ℝ) * subintervalStep a ω := mul_nonneg (Nat.cast_nonneg _) hstep.le
      linarith
    exact hleft.trans hsub.1
  · have hright : subintervalNode a ω (h.1 + 1) ≤ subintervalNode a ω (subintervalCount a ω) := by
      rw [subintervalNode_def, subintervalNode_def]
      have hle : ((h.1 + 1 : ℕ) : ℝ) ≤ (subintervalCount a ω : ℝ) :=
        Nat.cast_le.mpr (Nat.succ_le_of_lt h.2)
      nlinarith
    exact hsub.2.trans (hright.trans_eq (subintervalNode_count a ω))

/-- $j$-th node $z_j \in (-1, 1)$ of the $m$-point Gauss--Legendre rule on $[-1, 1]$, obtained by
affine rescaling from `Quadrature.gaussLegendreUnitRule (m - 1)` on $[0, 1]$. -/
noncomputable def gaussLegendreSymNode (m : ℕ) (j : Fin m) : ℝ :=
  2 * (Quadrature.gaussLegendreUnitRule (m - 1)).nodes ⟨j.1, by omega⟩ - 1

/-- Definitional unfolding of `gaussLegendreSymNode`. -/
lemma gaussLegendreSymNode_def (m : ℕ) (j : Fin m) :
    gaussLegendreSymNode m j =
      2 * (Quadrature.gaussLegendreUnitRule (m - 1)).nodes ⟨j.1, by omega⟩ - 1 := by rfl

/-- $j$-th Christoffel weight $\lambda_j > 0$ of the $m$-point Gauss--Legendre rule on $[-1, 1]$,
rescaled from `Quadrature.gaussLegendreUnitRule (m - 1)` on $[0, 1]$. -/
noncomputable def gaussLegendreSymWeight (m : ℕ) (j : Fin m) : ℝ :=
  2 * (Quadrature.gaussLegendreUnitRule (m - 1)).weights ⟨j.1, by omega⟩

/-- Definitional unfolding of `gaussLegendreSymWeight`. -/
lemma gaussLegendreSymWeight_def (m : ℕ) (j : Fin m) :
    gaussLegendreSymWeight m j =
      2 * (Quadrature.gaussLegendreUnitRule (m - 1)).weights ⟨j.1, by omega⟩ := by rfl

/-- Positivity of the symmetric Gauss--Legendre Christoffel weights $\lambda_j > 0$. -/
theorem gaussLegendreSymWeight_pos (m : ℕ) (j : Fin m) :
    0 < gaussLegendreSymWeight m j := by
  have hpos := Quadrature.isPositive_gaussLegendreUnitRule (m - 1) ⟨j.1, by omega⟩
  rw [gaussLegendreSymWeight]
  linarith

/-- Symmetric Gauss--Legendre nodes lie strictly inside $(-1, 1)$. -/
theorem gaussLegendreSymNode_mem_Ioo (m : ℕ) (j : Fin m) :
    gaussLegendreSymNode m j ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hmem := Quadrature.gaussLegendreUnitNodes_mem_Ioo (m - 1) ⟨j.1, by omega⟩
  rw [gaussLegendreSymNode, Quadrature.gaussLegendreUnitRule_nodes, Set.mem_Ioo]
  constructor <;> linarith [hmem.1, hmem.2]

/-- Strict monotonicity of the symmetric $m$-point Gauss--Legendre nodes on $[-1, 1]$. -/
theorem strictMono_gaussLegendreSymNode (m : ℕ) : StrictMono (gaussLegendreSymNode m) := by
  intro i j hij
  have hlt :
      Quadrature.gaussLegendreUnitNodes (m - 1) ⟨i.1, by omega⟩ <
        Quadrature.gaussLegendreUnitNodes (m - 1) ⟨j.1, by omega⟩ :=
    Quadrature.strictMono_gaussLegendreUnitNodes (m - 1) (Fin.mk_lt_mk.mpr hij)
  rw [gaussLegendreSymNode_def, gaussLegendreSymNode_def, Quadrature.gaussLegendreUnitRule_nodes]
  linarith

/-- Each symmetric $m$-point Gauss--Legendre node $z_j$, rescaled to $[0, 1]$ via
$(z_j + 1) / 2$, is a root of the shifted $m$-th Legendre polynomial for $m \ge 1$. -/
theorem eval_shiftedLegendreReal_gaussLegendreSymNode {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    (Quadrature.shiftedLegendreReal m).eval ((gaussLegendreSymNode m j + 1) / 2) = 0 := by
  have heval :=
    Quadrature.eval_shiftedLegendreReal_gaussLegendreUnitNodes (m - 1) ⟨j.1, by omega⟩
  have hunit :
      (gaussLegendreSymNode m j + 1) / 2 =
        Quadrature.gaussLegendreUnitNodes (m - 1) ⟨j.1, by omega⟩ := by
    rw [gaussLegendreSymNode_def, Quadrature.gaussLegendreUnitRule_nodes]
    ring
  rw [hunit]
  have hpoly :
      Quadrature.shiftedLegendreReal m = Quadrature.shiftedLegendreReal (m - 1 + 1) := by
    rw [Nat.sub_add_cancel hm]
  rw [hpoly]
  exact heval

/-- Subinterval $m$-point Gauss--Legendre quadrature error $\varepsilon_m^{i, h + 1}(y)$ on the
$(h + 1)$-st subinterval $[x_h, x_{h + 1}]$ mapped onto $[-1, 1]$. -/
noncomputable def subintervalGaussError (k : OscillatoryKernelKind) (a ω : ℝ) (m : ℕ)
    (i : Fin (m + 1)) (h : Fin (subintervalCount a ω)) (y : ℝ) : ℝ :=
  (∫ z in (-1 : ℝ)..1,
    Polynomial.intervalBernstein (-a) a m i (unitToSubinterval a ω h.1 z) *
      k.eval (ω * (y - unitToSubinterval a ω h.1 z))) -
  ∑ j : Fin m, gaussLegendreSymWeight m j *
    Polynomial.intervalBernstein (-a) a m i
      (unitToSubinterval a ω h.1 (gaussLegendreSymNode m j)) *
    k.eval (ω * (y - unitToSubinterval a ω h.1 (gaussLegendreSymNode m j)))

/-- Definitional unfolding of `subintervalGaussError`. -/
lemma subintervalGaussError_def (k : OscillatoryKernelKind) (a ω : ℝ) (m : ℕ)
    (i : Fin (m + 1)) (h : Fin (subintervalCount a ω)) (y : ℝ) :
    subintervalGaussError k a ω m i h y =
      (∫ z in (-1 : ℝ)..1,
        Polynomial.intervalBernstein (-a) a m i (unitToSubinterval a ω h.1 z) *
          k.eval (ω * (y - unitToSubinterval a ω h.1 z))) -
      ∑ j : Fin m, gaussLegendreSymWeight m j *
        Polynomial.intervalBernstein (-a) a m i
          (unitToSubinterval a ω h.1 (gaussLegendreSymNode m j)) *
        k.eval (ω * (y - unitToSubinterval a ω h.1 (gaussLegendreSymNode m j))) := by rfl

/-- Composite Gauss--Legendre approximation $\tilde{q}_{m, i}(y)$ to the modified moment $q_i(y)$.
-/
noncomputable def approxModifiedMoment (k : OscillatoryKernelKind) (a ω : ℝ) (m : ℕ)
    (i : Fin (m + 1)) (y : ℝ) : ℝ :=
  (a / (subintervalCount a ω : ℝ)) *
    ∑ h : Fin (subintervalCount a ω),
      ∑ j : Fin m, gaussLegendreSymWeight m j *
        Polynomial.intervalBernstein (-a) a m i
          (unitToSubinterval a ω h.1 (gaussLegendreSymNode m j)) *
        k.eval (ω * (y - unitToSubinterval a ω h.1 (gaussLegendreSymNode m j)))

/-- Definitional unfolding of `approxModifiedMoment`. -/
lemma approxModifiedMoment_def (k : OscillatoryKernelKind) (a ω : ℝ) (m : ℕ)
    (i : Fin (m + 1)) (y : ℝ) :
    approxModifiedMoment k a ω m i y =
      (a / (subintervalCount a ω : ℝ)) *
        ∑ h : Fin (subintervalCount a ω),
          ∑ j : Fin m, gaussLegendreSymWeight m j *
            Polynomial.intervalBernstein (-a) a m i
              (unitToSubinterval a ω h.1 (gaussLegendreSymNode m j)) *
            k.eval (ω * (y - unitToSubinterval a ω h.1 (gaussLegendreSymNode m j))) := by rfl

/-- Fully discrete equispaced product integration rule
$\widetilde{\mathcal{I}}_{m, \ell}^\omega(f, y) := \sum_{j = 0}^m f(t_j)
\sum_{i = 0}^m c_{i, j}^{(m, \ell)} \tilde{q}_{m, i}(y)$. -/
noncomputable def discreteProductRule (k : OscillatoryKernelKind) (a ω : ℝ) (m ℓ : ℕ)
    (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ j : Fin (m + 1), f (Approximation.bernsteinGridNode (-a) a m j) *
    ∑ i : Fin (m + 1),
      Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j *
        approxModifiedMoment k a ω m i y

/-- Definitional unfolding of `discreteProductRule`. -/
lemma discreteProductRule_def (k : OscillatoryKernelKind) (a ω : ℝ) (m ℓ : ℕ)
    (f : ℝ → ℝ) (y : ℝ) :
    discreteProductRule k a ω m ℓ f y =
      ∑ j : Fin (m + 1), f (Approximation.bernsteinGridNode (-a) a m j) *
        ∑ i : Fin (m + 1),
          Approximation.iteratedBernsteinMatrix (-a) a m ℓ i j *
            approxModifiedMoment k a ω m i y := by rfl

/-- Absolute difference $e_{m, \ell}^\omega(f, y) :=
|\widetilde{\mathcal{I}}_{m_{\mathrm{ref}}, \ell}^\omega(f, y) -
\widetilde{\mathcal{I}}_{m, \ell}^\omega(f, y)|$ between a reference degree-$m_{\mathrm{ref}}$
product rule evaluation and the degree-$m$ product rule evaluation. -/
noncomputable def empiricalQuadError (k : OscillatoryKernelKind) (a ω : ℝ) (mRef m ℓ : ℕ)
    (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  |discreteProductRule k a ω mRef ℓ f y - discreteProductRule k a ω m ℓ f y|

/-- Definitional unfolding of `empiricalQuadError`. -/
lemma empiricalQuadError_def (k : OscillatoryKernelKind) (a ω : ℝ) (mRef m ℓ : ℕ)
    (f : ℝ → ℝ) (y : ℝ) :
    empiricalQuadError k a ω mRef m ℓ f y =
      |discreteProductRule k a ω mRef ℓ f y - discreteProductRule k a ω m ℓ f y| := by rfl

end Papers.arxiv_2207_08881
