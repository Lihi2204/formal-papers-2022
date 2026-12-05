module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Rossafi, Abdelkarim Kari, "Fixed
   point theorems in controlled rectangular metric spaces", arXiv:2201.05691,
   https://arxiv.org/abs/2201.05691. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.RectangularMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.RectangularMetricSpace.Controlled
public import PaperLib.Topology.MetricSpace.RectangularMetricSpace.ControlledContraction
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Contractive Fixed-Point Theorems in Controlled Rectangular Metric Spaces

Lean 4 formalization of the main theoretical results of Mohamed Rossafi and Abdelkarim Kari,
*Fixed point theorems in controlled rectangular metric spaces* (`arXiv:2201.05691`, Sections 1–2):

1. **Banach contraction principle** (`banach_contraction_principle`) on nonempty complete metric
   spaces.
2. **Cauchy limit uniqueness** (`cauchy_limit_unique`) in controlled rectangular metric spaces
   $(X, \alpha, d)$ under finite limit conditions on $\alpha(x, x_n)$, $\alpha(x_n, y)$, and
   off-diagonal $\alpha(x_n, x_m)$.
3. **Banach-type contraction theorem** (`banach_controlled_rectangular_fixedPt`) on complete
   controlled rectangular metric spaces, together with a completeness-necessity counterexample
   (`exists_incomplete_controlledRectangularMetric_banach_no_fixedPt`).
4. **Kannan-type contraction theorem** (`kannan_controlled_rectangular_fixedPt`) on complete
   controlled rectangular metric spaces.
5. **Reich-type contraction theorems** (`reich_controlled_rectangular_fixedPt` and
   `reich_controlled_rectangular_fixedPt_supLim`) on complete controlled rectangular metric spaces.
6. **Dass–Gupta / Fisher rational contraction theorems** (`fisher_controlled_rectangular_fixedPt`
   and `fisher_controlled_rectangular_fixedPt_supLim`) on complete controlled rectangular metric
   spaces, together with a counterexample (`exists_additive_fisher_no_fixedPt`) showing why the
   numerator in the rational contraction term must be the product $d(x, Tx)\,d(y, Ty)$ rather
   than the sum $d(x, Tx) + d(y, Ty)$.

## Main declarations

- `Papers.arxiv_2201_05691.banach_contraction_principle`
- `Papers.arxiv_2201_05691.cauchy_limit_unique`
- `Papers.arxiv_2201_05691.banach_controlled_rectangular_fixedPt`
- `Papers.arxiv_2201_05691.exists_incomplete_controlledRectangularMetric_banach_no_fixedPt`
- `Papers.arxiv_2201_05691.kannan_controlled_rectangular_fixedPt`
- `Papers.arxiv_2201_05691.reich_controlled_rectangular_fixedPt`
- `Papers.arxiv_2201_05691.reich_controlled_rectangular_fixedPt_supLim`
- `Papers.arxiv_2201_05691.fisher_controlled_rectangular_fixedPt`
- `Papers.arxiv_2201_05691.fisher_controlled_rectangular_fixedPt_supLim`
- `Papers.arxiv_2201_05691.exists_additive_fisher_no_fixedPt`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2201.05691`):
- Section 1, Theorem 1.1 (lines 57–64): `banach_contraction_principle`.
- Section 1, Definition 1.2 (lines 68–76): `RectangularMetric.IsRectangularMetric`.
- Section 1, Definition 1.3 (lines 78–88): `RectangularMetric.IsExtendedRectangularBMetric`.
- Section 2, Definition 2.1 & Remark 2.2 (lines 109–122):
  `RectangularMetric.IsControlledRectangularMetric`,
  `RectangularMetric.isControlledRectangularMetric_const_iff`.
- Section 2, Definitions 2.4–2.5 (lines 162–172): `RectangularMetric.ConvergesTo`,
  `RectangularMetric.IsCauchySeq`, `RectangularMetric.IsComplete`.
- Section 2, Lemma 2.6 (lines 173–181): `cauchy_limit_unique`.
- Section 2, Theorem 2.7 (lines 192–206): `banach_controlled_rectangular_fixedPt`,
  `exists_incomplete_controlledRectangularMetric_banach_no_fixedPt`.
- Section 2, Theorem 2.8 (lines 449–467): `kannan_controlled_rectangular_fixedPt`.
- Section 2, Theorem 2.9 (lines 538–557): `reich_controlled_rectangular_fixedPt`,
  `reich_controlled_rectangular_fixedPt_supLim`.
- Section 2, Theorem 2.10 (lines 637–656): `fisher_controlled_rectangular_fixedPt`,
  `fisher_controlled_rectangular_fixedPt_supLim`, `exists_additive_fisher_no_fixedPt`.
-/

public section

open Filter Function PaperLib Set
open scoped NNReal Topology

namespace Papers.arxiv_2201_05691

/-! ### Section 1: Banach Contraction Principle -/

/-- **Banach contraction principle** (`main.tex`, Section 1, Theorem 1.1): every contraction
$T : X \to X$ with constant $k \in [0, 1)$ on a nonempty complete metric space $(X, d)$ has a
unique fixed point $x^* \in X$, every Picard orbit $(T^n x_0)$ converges to $x^*$, and
$d(T^n x_0, x^*) \le \frac{k^n}{1 - k} d(x_0, T x_0)$ for all $n \in \mathbb{N}$. -/
theorem banach_contraction_principle {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → X} {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1)
    (hT : ∀ x y : X, dist (T x) (T y) ≤ k * dist x y) :
    ∃ x : X, IsFixedPt T x ∧ (∀ y : X, IsFixedPt T y → y = x) ∧
      (∀ x₀ : X, Tendsto (fun n ↦ T^[n] x₀) atTop (nhds x)) ∧
      (∀ (x₀ : X) (n : ℕ), dist (T^[n] x₀) x ≤ k ^ n / (1 - k) * dist x₀ (T x₀)) := by
  let K : ℝ≥0 := ⟨k, hk₀⟩
  have hK : ContractingWith K T := ⟨hk₁, LipschitzWith.of_dist_le_mul hT⟩
  refine ⟨hK.fixedPoint T, hK.fixedPoint_isFixedPt, fun _ hy ↦ hK.fixedPoint_unique hy,
    fun x₀ ↦ hK.tendsto_iterate_fixedPoint x₀, fun x₀ n ↦ ?_⟩
  have hap := hK.apriori_dist_iterate_fixedPoint_le x₀ n
  calc dist (T^[n] x₀) (hK.fixedPoint T)
      ≤ dist x₀ (T x₀) * k ^ n / (1 - k) := hap
    _ = k ^ n / (1 - k) * dist x₀ (T x₀) := by ring

/-! ### Section 2: Cauchy Limit Uniqueness -/

/-- **Uniqueness of Cauchy limits** (`main.tex`, Section 2, Lemma 2.6): if $(x_n)$ is a Cauchy
sequence in a controlled rectangular metric space $(X, \alpha, d)$ converging to both $x$ and $y$,
and $\alpha(x, x_n)$, $\alpha(x_n, y)$, and off-diagonal $\alpha(x_n, x_m)$ have finite limits,
then $x = y$. -/
theorem cauchy_limit_unique {X : Type*} {α d : X → X → ℝ}
    (hd : RectangularMetric.IsControlledRectangularMetric α d) {u : ℕ → X} {x y : X}
    (hu : RectangularMetric.IsCauchySeq d u) (hx : RectangularMetric.ConvergesTo d u x)
    (hy : RectangularMetric.ConvergesTo d u y)
    (hαx : ∃ L : ℝ, Tendsto (fun n ↦ α x (u n)) atTop (nhds L))
    (hαy : ∃ L : ℝ, Tendsto (fun n ↦ α (u n) y) atTop (nhds L))
    (hαd : ∃ L : ℝ, RectangularMetric.TendstoOffDiag (fun n m ↦ α (u n) (u m)) L) : x = y :=
  hd.convergesTo_unique_of_isCauchySeq hu hx hy hαx hαy hαd

/-! ### Section 2: Banach-Type Contraction in Complete Controlled Rectangular Metric Spaces -/

/-- **Banach-type fixed-point theorem** (`main.tex`, Section 2, Theorem 2.7): on a complete
controlled rectangular metric space $(X, \alpha, d)$, any self-mapping $T$ satisfying
$d(Ty, Tx) > 0 \Rightarrow d(Ty, Tx) \le k\,d(x, y)$ ($0 < k < 1$) and the asymptotic weight
conditions along $x_n = T^n x_0$ has a unique fixed point $z^* \in X$, and $d(T^n y_0, z^*) \to 0$
for every initial point $y_0 \in X$. -/
theorem banach_controlled_rectangular_fixedPt {X : Type*} {α d : X → X → ℝ}
    (hd : RectangularMetric.IsControlledRectangularMetric α d) (hc : RectangularMetric.IsComplete d)
    {T : X → X} (x₀ : X) {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1)
    (hT : ∀ x y : X, 0 < d (T y) (T x) → d (T y) (T x) ≤ k * d x y)
    (h_ratio : RectangularMetric.HasLimSupGeOneLt (fun i m ↦ α ((T^[i + 1]) x₀) ((T^[m]) x₀) *
      ((α ((T^[i + 1]) x₀) ((T^[i + 2]) x₀) + α ((T^[i + 2]) x₀) ((T^[i + 3]) x₀)) /
        (α ((T^[i]) x₀) ((T^[i + 1]) x₀) + α ((T^[i + 1]) x₀) ((T^[i + 2]) x₀)))) (1 / k ^ 2))
    (h_lim_right : ∀ x : X, ∃ L : ℝ, Tendsto (fun n ↦ α ((T^[n]) x₀) x) atTop (nhds L))
    (h_lim_left : ∀ x : X, ∃ L : ℝ, Tendsto (fun n ↦ α x ((T^[n]) x₀)) atTop (nhds L))
    (h_lim_diag : ∃ L : ℝ,
      RectangularMetric.TendstoOffDiag (fun n m ↦ α ((T^[n]) x₀) ((T^[m]) x₀)) L) :
    ∃ z : X, IsFixedPt T z ∧ (∀ w : X, IsFixedPt T w → w = z) ∧
      ∀ y₀ : X, RectangularMetric.ConvergesTo d (fun n ↦ T^[n] y₀) z := by
  rcases hd.existsUnique_fixedPt_of_banach hc x₀ hk₀ hk₁ hT h_ratio h_lim_right h_lim_left
    h_lim_diag with ⟨z, hz, huniq⟩
  exact ⟨z, hz, huniq, fun y₀ ↦ hd.convergesTo_iterate_of_banach hk₀ hk₁ hT hz y₀⟩

/-- Counterexample showing completeness of $(X, d)$ (used in `main.tex`, line 419, though omitted
from the statement of Theorem 2.7 at line 193) cannot be dropped: on $X = (0, 1)$ with Euclidean
distance and $\alpha \equiv 1$, $T(x) = x / 2$ satisfies every non-completeness hypothesis of
Theorem 2.7 with $k = 1 / 2$ and $x_0 = 1 / 2$, yet $T$ has no fixed point in $(0, 1)$. -/
theorem exists_incomplete_controlledRectangularMetric_banach_no_fixedPt :
    ∃ (X : Type) (α d : X → X → ℝ) (T : X → X) (x₀ : X) (k : ℝ),
      RectangularMetric.IsControlledRectangularMetric α d ∧
      0 < k ∧ k < 1 ∧
      (∀ x y : X, 0 < d (T y) (T x) → d (T y) (T x) ≤ k * d x y) ∧
      RectangularMetric.HasLimSupGeOneLt (fun i m ↦ α ((T^[i + 1]) x₀) ((T^[m]) x₀) *
        ((α ((T^[i + 1]) x₀) ((T^[i + 2]) x₀) + α ((T^[i + 2]) x₀) ((T^[i + 3]) x₀)) /
          (α ((T^[i]) x₀) ((T^[i + 1]) x₀) + α ((T^[i + 1]) x₀) ((T^[i + 2]) x₀)))) (1 / k ^ 2) ∧
      (∀ x : X, ∃ L : ℝ, Tendsto (fun n ↦ α ((T^[n]) x₀) x) atTop (nhds L)) ∧
      (∀ x : X, ∃ L : ℝ, Tendsto (fun n ↦ α x ((T^[n]) x₀)) atTop (nhds L)) ∧
      (∃ L : ℝ, RectangularMetric.TendstoOffDiag (fun n m ↦ α ((T^[n]) x₀) ((T^[m]) x₀)) L) ∧
      ∀ z : X, ¬ IsFixedPt T z := by
  let X := Set.Ioo (0 : ℝ) 1
  let α : X → X → ℝ := fun _ _ ↦ 1
  let d : X → X → ℝ := fun x y ↦ dist x.1 y.1
  let T : X → X := fun x ↦ ⟨x.1 / 2, by constructor <;> linarith [x.2.1, x.2.2]⟩
  let x₀ : X := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
  refine ⟨X, α, d, T, x₀, 1 / 2,
    (RectangularMetric.isRectangularMetric_dist.restrict
      (Set.Ioo (0 : ℝ) 1)).isControlledRectangularMetric,
    by norm_num, by norm_num, fun x y _ ↦ ?_, ?_,
    fun _ ↦ ⟨1, tendsto_const_nhds⟩, fun _ ↦ ⟨1, tendsto_const_nhds⟩,
    ⟨1, RectangularMetric.tendstoOffDiag_const 1⟩, fun z hz ↦ ?_⟩
  · dsimp [d, T]
    rw [Real.dist_eq, Real.dist_eq]
    have habs : |y.1 / 2 - x.1 / 2| = (1 / 2) * |x.1 - y.1| := by
      rw [show y.1 / 2 - x.1 / 2 = -(1 / 2) * (x.1 - y.1) by ring, abs_mul,
        abs_of_nonpos (by norm_num : -(1 / 2 : ℝ) ≤ 0)]
      ring
    linarith
  · refine ⟨Eventually.of_forall fun _ ↦ ⟨1, by rintro _ ⟨m, rfl⟩; norm_num [α]⟩,
      1, by norm_num, ?_⟩
    have hconst : (fun i : ℕ ↦ ⨆ m : {m : ℕ // 1 ≤ m}, α ((T^[i + 1]) x₀) ((T^[m.1]) x₀) *
        ((α ((T^[i + 1]) x₀) ((T^[i + 2]) x₀) + α ((T^[i + 2]) x₀) ((T^[i + 3]) x₀)) /
          (α ((T^[i]) x₀) ((T^[i + 1]) x₀) + α ((T^[i + 1]) x₀) ((T^[i + 2]) x₀)))) =
        fun _ ↦ (1 : ℝ) := by
      ext i
      have hterm : (fun m : {m : ℕ // 1 ≤ m} ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := rfl
      simp only [α, one_add_one_eq_two, div_self (by norm_num : (2 : ℝ) ≠ 0), mul_one,
        ciSup_const]
    rw [hconst]
    exact tendsto_const_nhds
  · have hval : z.1 / 2 = z.1 := congrArg Subtype.val hz
    linarith [z.2.1]

/-! ### Section 2: Kannan, Reich, and Fisher Fixed-Point Theorems -/

/-- **Kannan-type fixed-point theorem** (`main.tex`, Section 2, Theorem 2.8): if $(X, \alpha, d)$
is a complete controlled rectangular metric space and $T : X \to X$ satisfies
$d(Tx, Ty) \le k(d(x, Tx) + d(y, Ty))$ with $0 < k < 1/2$ and the asymptotic weight hypotheses
along $x_n = T^n x_0$, then $T$ has a unique fixed point in $X$. -/
theorem kannan_controlled_rectangular_fixedPt {X : Type*} {α d : X → X → ℝ}
    (hd : RectangularMetric.IsControlledRectangularMetric α d) (hc : RectangularMetric.IsComplete d)
    {T : X → X} (x₀ : X) {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1 / 2)
    (hT : ∀ x y : X, d (T x) (T y) ≤ k * (d x (T x) + d y (T y)))
    (h_lim_right : ∀ x : X, ∃ L : ℝ, Tendsto (fun n ↦ α ((T^[n]) x₀) x) atTop (nhds L))
    (h_lim_left : ∀ x : X, ∃ L : ℝ, Tendsto (fun n ↦ α x ((T^[n]) x₀)) atTop (nhds L))
    (h_lim_diag : ∃ L : ℝ,
      RectangularMetric.TendstoOffDiag (fun n m ↦ α ((T^[n]) x₀) ((T^[m]) x₀)) L)
    (h_lim_T : ∀ x : X, ∃ L < 1 / k,
      Tendsto (fun n ↦ α (T ((T^[n]) x₀)) (T x)) atTop (nhds L)) :
    ∃! z : X, IsFixedPt T z :=
  hd.existsUnique_fixedPt_of_kannan hc x₀ hk₀ hk₁ hT h_lim_right h_lim_left h_lim_diag h_lim_T

/-- **Reich-type fixed-point theorem** (`main.tex`, Section 2, Theorem 2.9, direct
$\alpha(x_n, T^2 x_n)$ regime): if $(X, \alpha, d)$ is a complete controlled rectangular metric
space and $T : X \to X$ satisfies $d(Tx, Ty) \le \lambda(d(x, y) + d(x, Tx) + d(y, Ty))$ with
$0 < \lambda < 1/3$ and the asymptotic weight bounds along $x_n = T^n x_0$, then $T$ has a unique
fixed point in $X$. -/
theorem reich_controlled_rectangular_fixedPt {X : Type*} {α d : X → X → ℝ}
    (hd : RectangularMetric.IsControlledRectangularMetric α d) (hc : RectangularMetric.IsComplete d)
    {T : X → X} (x₀ : X) {lam : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam < 1 / 3)
    (hT : ∀ x y : X, d (T x) (T y) ≤ lam * (d x y + d x (T x) + d y (T y)))
    (h_lim_right : ∀ x : X, ∃ L : ℝ, Tendsto (fun n ↦ α ((T^[n]) x₀) x) atTop (nhds L))
    (h_lim_left : ∀ x : X, ∃ L : ℝ, Tendsto (fun n ↦ α x ((T^[n]) x₀)) atTop (nhds L))
    (h_lim_diag : ∃ L : ℝ,
      RectangularMetric.TendstoOffDiag (fun n m ↦ α ((T^[n]) x₀) ((T^[m]) x₀)) L)
    (h_lim_T2 : ∃ L < 1 / lam,
      Tendsto (fun n ↦ α ((T^[n]) x₀) (T (T ((T^[n]) x₀)))) atTop (nhds L))
    (h_lim_T : ∀ x : X, ∃ L < 1 / lam,
      Tendsto (fun n ↦ α (T ((T^[n]) x₀)) (T x)) atTop (nhds L)) :
    ∃! z : X, IsFixedPt T z :=
  hd.existsUnique_fixedPt_of_reich hc x₀ hlam₀ hlam₁ hT h_lim_right h_lim_left h_lim_diag h_lim_T2
    h_lim_T

/-- **Reich-type fixed-point theorem** (`main.tex`, Section 2, Theorem 2.9, ratio-supremum
regime `< 1 / \lambda^2`). -/
theorem reich_controlled_rectangular_fixedPt_supLim {X : Type*} {α d : X → X → ℝ}
    (hd : RectangularMetric.IsControlledRectangularMetric α d) (hc : RectangularMetric.IsComplete d)
    {T : X → X} (x₀ : X) {lam : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam < 1 / 3)
    (hT : ∀ x y : X, d (T x) (T y) ≤ lam * (d x y + d x (T x) + d y (T y)))
    (h_ratio : RectangularMetric.HasSupLimGeOneLt (fun i m ↦ α ((T^[i]) x₀) ((T^[m]) x₀) *
      ((α ((T^[i + 1]) x₀) ((T^[i + 2]) x₀) + α ((T^[i + 2]) x₀) ((T^[i + 3]) x₀)) /
        (α ((T^[i]) x₀) ((T^[i + 1]) x₀) + α ((T^[i + 1]) x₀) ((T^[i + 2]) x₀)))) (1 / lam ^ 2))
    (h_lim_right : ∀ x : X, ∃ L : ℝ, Tendsto (fun n ↦ α ((T^[n]) x₀) x) atTop (nhds L))
    (h_lim_left : ∀ x : X, ∃ L : ℝ, Tendsto (fun n ↦ α x ((T^[n]) x₀)) atTop (nhds L))
    (h_lim_diag : ∃ L : ℝ,
      RectangularMetric.TendstoOffDiag (fun n m ↦ α ((T^[n]) x₀) ((T^[m]) x₀)) L)
    (h_lim_T : ∀ x : X, ∃ L < 1 / lam,
      Tendsto (fun n ↦ α (T ((T^[n]) x₀)) (T x)) atTop (nhds L)) :
    ∃! z : X, IsFixedPt T z :=
  hd.existsUnique_fixedPt_of_reich_supLim hc x₀ hlam₀ hlam₁ hT h_ratio h_lim_right h_lim_left
    h_lim_diag h_lim_T

/-- **Fisher-type rational fixed-point theorem** (`main.tex`, Section 2, Theorem 2.10, off-diagonal
regime `< 1 / (\beta + \lambda)`). -/
theorem fisher_controlled_rectangular_fixedPt {X : Type*} {α d : X → X → ℝ}
    (hd : RectangularMetric.IsControlledRectangularMetric α d) (hc : RectangularMetric.IsComplete d)
    {T : X → X} (x₀ : X) {lam β : ℝ} (hlam₀ : 0 < lam) (hβ₀ : 0 < β) (hsum : lam + β < 1)
    (hT : ∀ x y : X, d (T x) (T y) ≤ lam * d x y + β * (d x (T x) * d y (T y) / (1 + d x y)))
    (h_lim_right : ∀ x : X, ∃ L : ℝ, Tendsto (fun n ↦ α ((T^[n]) x₀) x) atTop (nhds L))
    (h_lim_left : ∀ x : X, ∃ L : ℝ, Tendsto (fun n ↦ α x ((T^[n]) x₀)) atTop (nhds L))
    (h_lim_diag : ∃ L < 1 / (β + lam),
      RectangularMetric.TendstoOffDiag (fun n m ↦ α ((T^[n]) x₀) ((T^[m]) x₀)) L) :
    ∃! z : X, IsFixedPt T z :=
  hd.existsUnique_fixedPt_of_fisher_offDiag hc x₀ hlam₀ hβ₀ hsum hT h_lim_right h_lim_left
    h_lim_diag

/-- **Fisher-type rational fixed-point theorem** (`main.tex`, Section 2, Theorem 2.10,
ratio-supremum regime `< 1 / (\beta + \lambda)^2`). -/
theorem fisher_controlled_rectangular_fixedPt_supLim {X : Type*} {α d : X → X → ℝ}
    (hd : RectangularMetric.IsControlledRectangularMetric α d) (hc : RectangularMetric.IsComplete d)
    {T : X → X} (x₀ : X) {lam β : ℝ} (hlam₀ : 0 < lam) (hβ₀ : 0 < β) (hsum : lam + β < 1)
    (hT : ∀ x y : X, d (T x) (T y) ≤ lam * d x y + β * (d x (T x) * d y (T y) / (1 + d x y)))
    (h_ratio : RectangularMetric.HasSupLimGeOneLt (fun i m ↦ α ((T^[i + 1]) x₀) ((T^[m]) x₀) *
      ((α ((T^[i + 1]) x₀) ((T^[i + 2]) x₀) + α ((T^[i + 2]) x₀) ((T^[i + 3]) x₀)) /
        (α ((T^[i]) x₀) ((T^[i + 1]) x₀) + α ((T^[i + 1]) x₀) ((T^[i + 2]) x₀))))
      (1 / (β + lam) ^ 2))
    (h_lim_right : ∀ x : X, ∃ L : ℝ, Tendsto (fun n ↦ α ((T^[n]) x₀) x) atTop (nhds L))
    (h_lim_left : ∀ x : X, ∃ L : ℝ, Tendsto (fun n ↦ α x ((T^[n]) x₀)) atTop (nhds L))
    (h_lim_diag : ∃ L : ℝ,
      RectangularMetric.TendstoOffDiag (fun n m ↦ α ((T^[n]) x₀) ((T^[m]) x₀)) L) :
    ∃! z : X, IsFixedPt T z :=
  hd.existsUnique_fixedPt_of_fisher_supLim hc x₀ hlam₀ hβ₀ hsum hT h_ratio h_lim_right h_lim_left
    h_lim_diag

/-- Counterexample showing that the additive numerator $d(x, Tx) + d(y, Ty)$ misprinted in
`main.tex`, line 641 (versus the product $d(x, Tx)\,d(y, Ty)$ used throughout the proof at lines
671, 692, 717, 728) does not guarantee a fixed point: on the two-point discrete metric space
$X = \mathrm{Bool}$ with $d(x, y) = 1/4$ ($x \ne y$) and $\alpha \equiv 1$, the involution
$T(x) = \neg x$ satisfies
$d(Tx, Ty) \le \lambda d(x, y) + \beta \frac{d(x, Tx) + d(y, Ty)}{1 + d(x, y)}$ with
$\lambda = 1/4, \beta = 1/2$ ($\lambda + \beta = 3/4 < 1$, since $1/4 \le 21/80$) and has no
fixed point. -/
theorem exists_additive_fisher_no_fixedPt :
    ∃ (X : Type) (α d : X → X → ℝ) (T : X → X) (lam β : ℝ),
      RectangularMetric.IsControlledRectangularMetric α d ∧
      RectangularMetric.IsComplete d ∧
      0 < lam ∧ 0 < β ∧ lam + β < 1 ∧
      (∀ x y : X, d (T x) (T y) ≤ lam * d x y + β * ((d x (T x) + d y (T y)) / (1 + d x y))) ∧
      ∀ z : X, ¬ IsFixedPt T z := by
  let α : Bool → Bool → ℝ := fun _ _ ↦ 1
  let d : Bool → Bool → ℝ := fun x y ↦ if x = y then 0 else 1 / 4
  have hd_rect : RectangularMetric.IsRectangularMetric d := by
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y u v _ _ _ _ _ ↦ ?_⟩
    · dsimp [d]; split_ifs <;> norm_num
    · dsimp [d]; split_ifs with h <;> simp [h]
    · by_cases h : x = y <;> simp [d, h, eq_comm]
    · cases x <;> cases y <;> cases u <;> cases v <;> dsimp [d] <;> norm_num
  have hd_ctrl : RectangularMetric.IsControlledRectangularMetric α d :=
    hd_rect.isControlledRectangularMetric
  have hd_comp : RectangularMetric.IsComplete d := by
    intro u hu
    rcases hu (1 / 4) (by norm_num) with ⟨N, hN⟩
    refine ⟨u N, hd_ctrl.convergesTo_of_eventually_eq ?_⟩
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ by_contra fun hne ↦ ?_⟩
    have hlt := hN n hn N le_rfl
    simp [d, hne] at hlt
  refine ⟨Bool, α, d, Bool.not, 1 / 4, 1 / 2, hd_ctrl, hd_comp,
    by norm_num, by norm_num, by norm_num, fun x y ↦ ?_, fun z hz ↦ ?_⟩
  · cases x <;> cases y <;> dsimp [d] <;> norm_num
  · cases z <;> cases hz

end Papers.arxiv_2201_05691
