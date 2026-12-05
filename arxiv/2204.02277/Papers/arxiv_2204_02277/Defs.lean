module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Dimou, "An Introduction to Complex
   Game Theory", arXiv:2204.02277 (v1), https://arxiv.org/abs/2204.02277, DOI:
   https://doi.org/10.48550/arXiv.2204.02277. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Zonotope
public import PaperLib.Optimization.GameTheory.ZeroSum
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.Ring

/-!
# Core Geometric and Game Definitions for Complex Game Theory (`arXiv:2204.02277v1`)

This module defines the core geometric, optimization, strategy-set, and two-player zero-sum matrix
game objects studied in Sections 2–5 of Nick Dimou, *An Introduction to Complex Game Theory*
(`arXiv:2204.02277v1`), under standard Lean axioms on canonical `Mathlib` and `PaperLib`
carriers:

- **Complex Euclidean real inner product, dual cones, supporting hyperplanes, and complex LCP**:
  `realInner`, `dualCone`, `hyperplane`, `IsSupportingHyperplane`, `IsMinLPOptimal`,
  `IsMaxLPOptimal`, and `IsComplexLCPSolution`.
- **Pure and mixed complex strategy sets**: `argParam`, `mixedStrategySet` ($S^m_\alpha$),
  `purePairStrategy`, `pureStrategyVec` ($d^1, \dots, d^{m^2}$), and `pureStrategySet`
  ($T^m_\alpha = \mathcal{A}(S^m_\alpha)$).
- **Normal-form complex games, two-player zero-sum matrix games, security levels, and equilibria**:
  `ComplexNormalFormGame`, `HasCommonArgument`, `complexPayoff`, `matrixComplexNormalFormGame`,
  `complexGamePayoff`, `IsPureComplexNashEquilibrium`, `IsComplexNashEquilibrium`, `pureLowerValue`
  ($\underline{h}$), `pureUpperValue` ($\overline{h}$), `mixedLowerValue` ($\underline{v}$),
  `mixedUpperValue` ($\overline{v}$), `gameValue` ($v_A$), `IsOptimalStrategyI`, and
  `IsOptimalStrategyII`.
- **Homogenized conic programs**: `onesVec`, `onesMatrix`, `strategyCone` ($\hat{\mathcal{S}}$),
  `sectorCone` ($\tilde{\mathcal{S}}$), `IsPrimalConicFeasible`, `IsPrimalConicOptimal`,
  `IsDualConicFeasible`, and `IsDualConicOptimal`.

Domination, row/column elimination, equalizing linear systems, Step 4 relaxed conic/LCP data, and
symmetric game predicates (Sections 6–9) are defined in `Papers.arxiv_2204_02277.Basic`.

## Main declarations

- `Papers.arxiv_2204_02277.realInner`, `Papers.arxiv_2204_02277.dualCone`,
  `Papers.arxiv_2204_02277.hyperplane`, `Papers.arxiv_2204_02277.IsSupportingHyperplane`,
  `Papers.arxiv_2204_02277.IsMinLPOptimal`, `Papers.arxiv_2204_02277.IsMaxLPOptimal`,
  `Papers.arxiv_2204_02277.IsComplexLCPSolution`
- `Papers.arxiv_2204_02277.argParam`, `Papers.arxiv_2204_02277.mixedStrategySet`,
  `Papers.arxiv_2204_02277.purePairStrategy`, `Papers.arxiv_2204_02277.pureStrategyVec`,
  `Papers.arxiv_2204_02277.pureStrategySet`
- `Papers.arxiv_2204_02277.ComplexNormalFormGame`,
  `Papers.arxiv_2204_02277.matrixComplexNormalFormGame`,
  `Papers.arxiv_2204_02277.complexPayoff`, `Papers.arxiv_2204_02277.complexGamePayoff`,
  `Papers.arxiv_2204_02277.IsPureComplexNashEquilibrium`,
  `Papers.arxiv_2204_02277.IsComplexNashEquilibrium`,
  `Papers.arxiv_2204_02277.pureLowerValue`, `Papers.arxiv_2204_02277.pureUpperValue`,
  `Papers.arxiv_2204_02277.mixedLowerValue`, `Papers.arxiv_2204_02277.mixedUpperValue`,
  `Papers.arxiv_2204_02277.gameValue`
- `Papers.arxiv_2204_02277.strategyCone`, `Papers.arxiv_2204_02277.sectorCone`,
  `Papers.arxiv_2204_02277.IsPrimalConicOptimal`, `Papers.arxiv_2204_02277.IsDualConicOptimal`

## Source correspondence

- `main.tex` lines 87–177: Section 2 definitions (`dualCone`,
  `hyperplane`, `IsSupportingHyperplane`, `IsMinLPOptimal`, `IsMaxLPOptimal`,
  `IsComplexLCPSolution`).
- `main.tex` lines 184–208, 325–446: Sections 3–4 strategy sets,
  normal-form games, security levels, and pure/mixed Nash equilibria.
- `main.tex` lines 500, 536–705: Section 5 all-ones vector/matrix,
  homogenized strategy cones, and primal/dual conic programs $(P^*)$ and $(D^*)$.

## Formalization Notes

- In `main.tex` lines 368 and 422, the intermediate expressions
  $\max_i \min_j (-\mathrm{Re}((d^i)^* A d^j))$ and $\max_z \min_w (-\mathrm{Re}(z^* A w))$ omit an
  outer minus sign and reverse player order relative to the minimax right-hand sides
  $\min_j \max_i \mathrm{Re}((d^i)^* A d^j)$ and $\min_w \max_z \mathrm{Re}(z^* A w)$ used in all
  subsequent results; `pureUpperValue` and `mixedUpperValue` follow the minimax right-hand sides.
- In `main.tex` lines 690 and 700, $(P^*)$ and $(D^*)$ write $A z' - e \in (\hat{\mathcal{T}})^*$
  and $-A^* w' + e \in (\hat{\mathcal{S}})^*$ where $z' \in \mathbb{C}^m$, $w' \in \mathbb{C}^n$,
  and $A \in \mathbb{C}^{m \times n}$ require $A^* z' - e \in \mathbb{C}^n$ and
  $-A w' + e \in \mathbb{C}^m$ (matching $(P1)$ line 540, $(D1)$ line 618, and the block matrix $M$
  in line 1186). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2204_02277

open scoped ComplexConjugate Matrix

/-! ### Section 2: Geometric and optimization definitions -/

/-- Real part $\mathrm{Re}(z^* w) = \sum_i \mathrm{Re}(\overline{z_i}\, w_i)$ of the standard
Hermitian inner product on $\mathbb{C}^m$. -/
def realInner {m : ℕ} (z w : Fin m → ℂ) : ℝ :=
  (star z ⬝ᵥ w).re

theorem realInner_def {m : ℕ} (z w : Fin m → ℂ) :
    realInner z w = (star z ⬝ᵥ w).re := by
  rfl

@[grind =]
theorem realInner_apply {m : ℕ} (z w : Fin m → ℂ) :
    realInner z w = ∑ i, (conj (z i) * w i).re := by
  simp [realInner, dotProduct]

theorem realInner_comm {m : ℕ} (z w : Fin m → ℂ) :
    realInner z w = realInner w z := by
  rw [realInner_apply, realInner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

@[simp]
theorem realInner_zero_left {m : ℕ} (w : Fin m → ℂ) : realInner 0 w = 0 := by
  simp [realInner]

@[simp]
theorem realInner_zero_right {m : ℕ} (z : Fin m → ℂ) : realInner z 0 = 0 := by
  simp [realInner]

theorem realInner_add_left {m : ℕ} (z₁ z₂ w : Fin m → ℂ) :
    realInner (z₁ + z₂) w = realInner z₁ w + realInner z₂ w := by
  simp [realInner, add_dotProduct]

theorem realInner_add_right {m : ℕ} (z w₁ w₂ : Fin m → ℂ) :
    realInner z (w₁ + w₂) = realInner z w₁ + realInner z w₂ := by
  simp [realInner, dotProduct_add]

theorem realInner_neg_left {m : ℕ} (z w : Fin m → ℂ) :
    realInner (-z) w = -realInner z w := by
  simp [realInner]

theorem realInner_neg_right {m : ℕ} (z w : Fin m → ℂ) :
    realInner z (-w) = -realInner z w := by
  simp [realInner]

theorem realInner_sub_left {m : ℕ} (z₁ z₂ w : Fin m → ℂ) :
    realInner (z₁ - z₂) w = realInner z₁ w - realInner z₂ w := by
  simp [realInner, sub_dotProduct]

theorem realInner_sub_right {m : ℕ} (z w₁ w₂ : Fin m → ℂ) :
    realInner z (w₁ - w₂) = realInner z w₁ - realInner z w₂ := by
  simp [realInner, dotProduct_sub]

theorem realInner_smul_left {m : ℕ} (r : ℝ) (z w : Fin m → ℂ) :
    realInner (r • z) w = r * realInner z w := by
  rw [realInner_apply, realInner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Complex.real_smul, Complex.mul_re]
  ring

theorem realInner_smul_right {m : ℕ} (r : ℝ) (z w : Fin m → ℂ) :
    realInner z (r • w) = r * realInner z w := by
  rw [realInner_comm, realInner_smul_left, realInner_comm]

/-- Dual cone $S^* = \{w \in \mathbb{C}^m \mid \forall z \in S,\; 0 \le \mathrm{Re}(z^* w)\}$ of a
subset $S \subseteq \mathbb{C}^m$ with respect to `realInner`. -/
def dualCone {m : ℕ} (S : Set (Fin m → ℂ)) : Set (Fin m → ℂ) :=
  {w | ∀ z ∈ S, 0 ≤ realInner z w}

theorem dualCone_def {m : ℕ} (S : Set (Fin m → ℂ)) :
    dualCone S = {w | ∀ z ∈ S, 0 ≤ realInner z w} := by
  rfl

@[simp, grind =]
theorem mem_dualCone_iff {m : ℕ} {S : Set (Fin m → ℂ)} {w : Fin m → ℂ} :
    w ∈ dualCone S ↔ ∀ z ∈ S, 0 ≤ realInner z w := by
  rfl

/-- Real hyperplane $H(c, a) = \{z \in \mathbb{C}^m \mid \mathrm{Re}(c^* z) = a\}$. -/
def hyperplane {m : ℕ} (c : Fin m → ℂ) (a : ℝ) : Set (Fin m → ℂ) :=
  {z | realInner c z = a}

theorem hyperplane_def {m : ℕ} (c : Fin m → ℂ) (a : ℝ) :
    hyperplane c a = {z | realInner c z = a} := by
  rfl

@[simp, grind =]
theorem mem_hyperplane_iff {m : ℕ} {c : Fin m → ℂ} {a : ℝ} {z : Fin m → ℂ} :
    z ∈ hyperplane c a ↔ realInner c z = a := by
  rfl

/-- Predicate that $H(c, a)$ is a supporting hyperplane of $S \subseteq \mathbb{C}^m$: $H(c, a)$
intersects $\partial S$ (`frontier S`) and bounds $S$ within one of its two closed half-spaces. -/
def IsSupportingHyperplane {m : ℕ} (S : Set (Fin m → ℂ)) (c : Fin m → ℂ) (a : ℝ) : Prop :=
  (frontier S ∩ hyperplane c a).Nonempty ∧
    ((∀ z ∈ S, a ≤ realInner c z) ∨ (∀ z ∈ S, realInner c z ≤ a))

@[simp, grind =]
theorem isSupportingHyperplane_iff {m : ℕ} {S : Set (Fin m → ℂ)} {c : Fin m → ℂ} {a : ℝ} :
    IsSupportingHyperplane S c a ↔
      (frontier S ∩ hyperplane c a).Nonempty ∧
        ((∀ z ∈ S, a ≤ realInner c z) ∨ (∀ z ∈ S, realInner c z ≤ a)) := by
  rfl

/-- Optimal feasible solution $z_0 \in S$ of the complex linear minimization problem
$\min_{z \in S} \mathrm{Re}(c^* z)$. -/
def IsMinLPOptimal {m : ℕ} (S : Set (Fin m → ℂ)) (c z₀ : Fin m → ℂ) : Prop :=
  z₀ ∈ S ∧ ∀ z ∈ S, realInner c z₀ ≤ realInner c z

@[simp, grind =]
theorem isMinLPOptimal_iff {m : ℕ} {S : Set (Fin m → ℂ)} {c z₀ : Fin m → ℂ} :
    IsMinLPOptimal S c z₀ ↔ z₀ ∈ S ∧ ∀ z ∈ S, realInner c z₀ ≤ realInner c z := by
  rfl

/-- Optimal feasible solution $z_0 \in S$ of the complex linear maximization problem
$\max_{z \in S} \mathrm{Re}(c^* z)$. -/
def IsMaxLPOptimal {m : ℕ} (S : Set (Fin m → ℂ)) (c z₀ : Fin m → ℂ) : Prop :=
  z₀ ∈ S ∧ ∀ z ∈ S, realInner c z ≤ realInner c z₀

@[simp, grind =]
theorem isMaxLPOptimal_iff {m : ℕ} {S : Set (Fin m → ℂ)} {c z₀ : Fin m → ℂ} :
    IsMaxLPOptimal S c z₀ ↔ z₀ ∈ S ∧ ∀ z ∈ S, realInner c z ≤ realInner c z₀ := by
  rfl

/-- Solution predicate for the Complex Linear Complementarity Problem $(M, q, \gamma)$:
$|\arg(x_k)| \le \gamma_k$, $|\arg((q + M x)_k)| \le \frac{\pi}{2} - \gamma_k$ for all $k$, and
$\mathrm{Re}(x^* (q + M x)) = 0$. -/
def IsComplexLCPSolution {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ) (q : Fin p → ℂ)
    (γ : Fin p → ℝ) (x : Fin p → ℂ) : Prop :=
  (∀ k, |(x k).arg| ≤ γ k) ∧
    (∀ k, |((q + M *ᵥ x) k).arg| ≤ Real.pi / 2 - γ k) ∧
    realInner x (q + M *ᵥ x) = 0

@[simp, grind =]
theorem isComplexLCPSolution_iff {p : ℕ} {M : Matrix (Fin p) (Fin p) ℂ} {q : Fin p → ℂ}
    {γ : Fin p → ℝ} {x : Fin p → ℂ} :
    IsComplexLCPSolution M q γ x ↔
      (∀ k, |(x k).arg| ≤ γ k) ∧
        (∀ k, |((q + M *ᵥ x) k).arg| ≤ Real.pi / 2 - γ k) ∧
        realInner x (q + M *ᵥ x) = 0 := by
  rfl

/-! ### Sections 3 & 4: Complex strategy sets, pure generators, and game structures -/

/-- Imaginary-part parameter $b(\alpha) = \frac{1}{2} \tan \alpha$ satisfying
$\arg(\frac{1}{2} \pm b(\alpha) i) = \pm \alpha$ for $\alpha \in (0, \frac{\pi}{2})$. -/
noncomputable def argParam (α : ℝ) : ℝ :=
  Real.tan α / 2

theorem argParam_def (α : ℝ) : argParam α = Real.tan α / 2 := by
  rfl

/-- Mixed complex strategy set
$S^m_\alpha = \{z \in \mathbb{C}^m \mid (\forall i, |\arg(z_i)| \le \alpha) \land \sum_i z_i = 1\}$
with uniform strategy argument $\alpha$. -/
def mixedStrategySet (m : ℕ) (α : ℝ) : Set (Fin m → ℂ) :=
  {z | (∀ i, |(z i).arg| ≤ α) ∧ ∑ i, z i = 1}

theorem mixedStrategySet_def (m : ℕ) (α : ℝ) :
    mixedStrategySet m α = {z | (∀ i, |(z i).arg| ≤ α) ∧ ∑ i, z i = 1} := by
  rfl

@[simp, grind =]
theorem mem_mixedStrategySet_iff {m : ℕ} {α : ℝ} {z : Fin m → ℂ} :
    z ∈ mixedStrategySet m α ↔ (∀ i, |(z i).arg| ≤ α) ∧ ∑ i, z i = 1 := by
  rfl

/-- Pure complex strategy generator $(\frac{1}{2} + b(\alpha) i) e^i + (\frac{1}{2} - b(\alpha) i)
e^j$, reducing to the standard basis vector $e^i$ when $i = j$ and to the off-diagonal extreme
point $\eta_{i,j}$ when $i \neq j$. -/
noncomputable def purePairStrategy {m : ℕ} (α : ℝ) (i j : Fin m) : Fin m → ℂ :=
  ((1 / 2 : ℂ) + (argParam α : ℂ) * Complex.I) • (Pi.single i 1 : Fin m → ℂ) +
    ((1 / 2 : ℂ) - (argParam α : ℂ) * Complex.I) • (Pi.single j 1 : Fin m → ℂ)

theorem purePairStrategy_def {m : ℕ} (α : ℝ) (i j : Fin m) :
    purePairStrategy α i j =
      ((1 / 2 : ℂ) + (argParam α : ℂ) * Complex.I) • (Pi.single i 1 : Fin m → ℂ) +
        ((1 / 2 : ℂ) - (argParam α : ℂ) * Complex.I) • (Pi.single j 1 : Fin m → ℂ) := by
  rfl

@[grind =]
theorem purePairStrategy_apply {m : ℕ} (α : ℝ) (i j k : Fin m) :
    purePairStrategy α i j k =
      ((1 / 2 : ℂ) + (argParam α : ℂ) * Complex.I) * (Pi.single i 1 : Fin m → ℂ) k +
        ((1 / 2 : ℂ) - (argParam α : ℂ) * Complex.I) * (Pi.single j 1 : Fin m → ℂ) k := by
  rfl

@[simp]
theorem purePairStrategy_self {m : ℕ} (α : ℝ) (i : Fin m) :
    purePairStrategy α i i = Pi.single i (1 : ℂ) := by
  ext k
  simp only [purePairStrategy_apply, ← add_mul]
  have h1 : ((1 / 2 : ℂ) + (argParam α : ℂ) * Complex.I) +
      ((1 / 2 : ℂ) - (argParam α : ℂ) * Complex.I) = 1 := by ring
  rw [h1, one_mul]

/-- Indexed family $d^0, \dots, d^{m^2 - 1}$ of the $m^2$ pure complex strategy vectors of
$S^m_\alpha$: $d^k = e^k$ for $k < m$, and $d^k = \eta_{q, q.\mathrm{succAbove}(r)}$ for
$k - m = q(m - 1) + r$ when $m \le k < m^2$. -/
noncomputable def pureStrategyVec {m : ℕ} (α : ℝ) (k : Fin (m ^ 2)) : Fin m → ℂ :=
  if hk : k.1 < m then
    Pi.single ⟨k.1, hk⟩ (1 : ℂ)
  else
    have hm2 : 2 ≤ m := by
      rcases m with _ | _ | m'
      · exact False.elim (Nat.not_lt_zero _ k.2)
      · exact False.elim (hk (by simp))
      · omega
    have hm1 : 0 < m - 1 := by omega
    have hsub : k.1 - m < m * (m - 1) := by
      have hk2 : k.1 < m * m := by simpa [sq] using k.2
      have hmul : m * m - m = m * (m - 1) := by
        cases m with
        | zero => simp
        | succ n => simp [Nat.mul_succ, Nat.succ_mul]
      omega
    let q : Fin m := ⟨(k.1 - m) / (m - 1), (Nat.div_lt_iff_lt_mul hm1).2 hsub⟩
    let r : Fin (m - 1) := ⟨(k.1 - m) % (m - 1), Nat.mod_lt _ hm1⟩
    have hq_succ : m - 1 + 1 = m := by omega
    let j : Fin m := Fin.cast hq_succ ((Fin.cast hq_succ.symm q).succAbove r)
    purePairStrategy α q j

theorem pureStrategyVec_of_lt {m : ℕ} (α : ℝ) {k : Fin (m ^ 2)} (hk : k.1 < m) :
    pureStrategyVec α k = Pi.single ⟨k.1, hk⟩ (1 : ℂ) := by
  simp [pureStrategyVec, hk]

theorem pureStrategyVec_eq_purePairStrategy {m : ℕ} (α : ℝ) (k : Fin (m ^ 2)) :
    ∃ i j : Fin m, pureStrategyVec α k = purePairStrategy α i j := by
  by_cases hk : k.1 < m
  · refine ⟨⟨k.1, hk⟩, ⟨k.1, hk⟩, ?_⟩
    rw [pureStrategyVec_of_lt α hk, purePairStrategy_self]
  · simp only [pureStrategyVec, hk, ↓reduceDIte]
    exact ⟨_, _, rfl⟩

theorem exists_pureStrategyVec_eq_purePairStrategy {m : ℕ} (α : ℝ) (i j : Fin m) :
    ∃ k : Fin (m ^ 2), pureStrategyVec α k = purePairStrategy α i j := by
  by_cases hij : i = j
  · subst hij
    have hi2 : i.1 < m ^ 2 := by
      have hm1 : 1 ≤ m := Nat.one_le_of_lt i.2
      nlinarith [i.2]
    refine ⟨⟨i.1, hi2⟩, ?_⟩
    rw [pureStrategyVec_of_lt α i.2, purePairStrategy_self]
  · rcases m with _ | _ | n
    · exact i.elim0
    · exact False.elim (hij (Fin.ext (by omega)))
    · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
      have hk_lt : (n + 2) + (i.1 * (n + 1) + r.1) < (n + 2) ^ 2 := by
        have h1 : i.1 * (n + 1) + r.1 < (n + 2) * (n + 1) := by
          calc i.1 * (n + 1) + r.1 < i.1 * (n + 1) + (n + 1) := by omega
            _ = (i.1 + 1) * (n + 1) := by ring
            _ ≤ (n + 2) * (n + 1) := Nat.mul_le_mul_right (n + 1) i.2
        have h2 : (n + 2) + (n + 2) * (n + 1) = (n + 2) ^ 2 := by ring
        omega
      refine ⟨⟨(n + 2) + (i.1 * (n + 1) + r.1), hk_lt⟩, ?_⟩
      have hnotlt : ¬ (n + 2) + (i.1 * (n + 1) + r.1) < n + 2 := by omega
      have hn1 : 0 < n + 1 := Nat.succ_pos n
      simp only [pureStrategyVec, hnotlt, ↓reduceDIte, Nat.add_sub_cancel]
      have hsub : (n + 2) + (i.1 * (n + 1) + r.1) - (n + 2) = r.1 + (n + 1) * i.1 := by
        have : (n + 2) + (i.1 * (n + 1) + r.1) - (n + 2) = i.1 * (n + 1) + r.1 := by omega
        rw [this]
        ring
      have hdiv : ((n + 2) + (i.1 * (n + 1) + r.1) - (n + 2)) / (n + 1) = i.1 := by
        rw [hsub, Nat.add_mul_div_left _ _ hn1, Nat.div_eq_of_lt r.2, zero_add]
      have hmod : ((n + 2) + (i.1 * (n + 1) + r.1) - (n + 2)) % (n + 1) = r.1 := by
        rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
      have hq_eq : (⟨((n + 2) + (i.1 * (n + 1) + r.1) - (n + 2)) / (n + 1),
          (Nat.div_lt_iff_lt_mul hn1).2 (by nlinarith [r.2, i.2])⟩ : Fin (n + 2)) = i := by
        ext
        exact hdiv
      have hr_eq : (⟨((n + 2) + (i.1 * (n + 1) + r.1) - (n + 2)) % (n + 1),
          Nat.mod_lt _ hn1⟩ : Fin (n + 1)) = r := by
        ext
        exact hmod
      rw [hq_eq, hr_eq]
      change i.succAbove r = j at hr
      simp [hr]

theorem range_pureStrategyVec {m : ℕ} (α : ℝ) :
    Set.range (pureStrategyVec (m := m) α) =
      Set.range (Function.uncurry (purePairStrategy (m := m) α)) := by
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨i, j, h⟩ := pureStrategyVec_eq_purePairStrategy α k
    exact ⟨(i, j), h.symm⟩
  · rintro ⟨⟨i, j⟩, rfl⟩
    exact exists_pureStrategyVec_eq_purePairStrategy α i j

theorem pureStrategyVec_fin2_zero (α : ℝ) :
    pureStrategyVec (m := 2) α ⟨0, by decide⟩ = Pi.single 0 (1 : ℂ) := by
  simp [pureStrategyVec]

theorem pureStrategyVec_fin2_one (α : ℝ) :
    pureStrategyVec (m := 2) α ⟨1, by decide⟩ = Pi.single 1 (1 : ℂ) := by
  simp [pureStrategyVec]

theorem pureStrategyVec_fin2_two (α : ℝ) :
    pureStrategyVec (m := 2) α ⟨2, by decide⟩ = purePairStrategy α 0 1 := by
  simp [pureStrategyVec]

theorem pureStrategyVec_fin2_three (α : ℝ) :
    pureStrategyVec (m := 2) α ⟨3, by decide⟩ = purePairStrategy α 1 0 := by
  simp [pureStrategyVec]

/-- Pure complex strategy set $T^m_\alpha := \mathcal{A}(S^m_\alpha)$, defined as the set of
$\mathbb{R}$-extreme points of $S^m_\alpha$. -/
noncomputable def pureStrategySet (m : ℕ) (α : ℝ) : Set (Fin m → ℂ) :=
  (mixedStrategySet m α).extremePoints ℝ

theorem pureStrategySet_def (m : ℕ) (α : ℝ) :
    pureStrategySet m α = (mixedStrategySet m α).extremePoints ℝ := by
  rfl

@[simp, grind =]
theorem mem_pureStrategySet_iff {m : ℕ} {α : ℝ} {z : Fin m → ℂ} :
    z ∈ pureStrategySet m α ↔ z ∈ (mixedStrategySet m α).extremePoints ℝ := by
  rfl

/-- Finite normal-form complex game $G_{\mathcal{C}} = (\mathrm{Fin}\, k, (S_i)_{i}, (h_i)_{i})$
with $k$ players, strategy-space dimensions $m_i$, strategy sets $S_i \subseteq \mathbb{C}^{m_i}$,
and real payoff functions $h_i$. -/
structure ComplexNormalFormGame (k : ℕ) where
  /-- Dimension $m_i$ of player $i$'s ambient complex vector space $\mathbb{C}^{m_i}$. -/
  dim : Fin k → ℕ
  /-- Strategy set $S_i \subseteq \mathbb{C}^{m_i}$ of player $i$. -/
  strategySet : ∀ i : Fin k, Set (Fin (dim i) → ℂ)
  /-- Real utility function $h_i : \prod_j \mathbb{C}^{m_j} \to \mathbb{R}$ of player $i$. -/
  payoff : Fin k → (∀ j : Fin k, Fin (dim j) → ℂ) → ℝ

/-- A finite complex game with strategy sets $(S^{m_i}_{\alpha_i})_{i \in \mathrm{Fin}\, k}$ has
common argument $\alpha$ if every player shares the same strategy argument $\alpha_i = \alpha$. -/
def HasCommonArgument {k : ℕ} (G : ComplexNormalFormGame k) (αVec : Fin k → ℝ) (α : ℝ) : Prop :=
  (∀ i, G.strategySet i = mixedStrategySet (G.dim i) (αVec i)) ∧ ∀ i, αVec i = α

@[simp, grind =]
theorem hasCommonArgument_iff {k : ℕ} {G : ComplexNormalFormGame k} {αVec : Fin k → ℝ} {α : ℝ} :
    HasCommonArgument G αVec α ↔
      (∀ i, G.strategySet i = mixedStrategySet (G.dim i) (αVec i)) ∧ ∀ i, αVec i = α := by
  rfl

/-- Real bilinear payoff $\mathrm{Re}(z^* A w)$ of player $I$ in a two-player zero-sum complex
matrix game $G_{\mathcal{C}}(A)$. -/
def complexPayoff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (z : Fin m → ℂ) (w : Fin n → ℂ) : ℝ :=
  (star z ⬝ᵥ (A *ᵥ w)).re

theorem complexPayoff_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (z : Fin m → ℂ) (w : Fin n → ℂ) :
    complexPayoff A z w = (star z ⬝ᵥ (A *ᵥ w)).re := by
  rfl

theorem complexPayoff_eq_realInner {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (z : Fin m → ℂ) (w : Fin n → ℂ) :
    complexPayoff A z w = realInner z (A *ᵥ w) := by
  rfl

theorem complexPayoff_eq_realInner_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (z : Fin m → ℂ) (w : Fin n → ℂ) :
    complexPayoff A z w = realInner (Aᴴ *ᵥ z) w := by
  simp only [complexPayoff, realInner, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
    Matrix.dotProduct_mulVec]

/-- Two-player zero-sum complex matrix game $G_{\mathcal{C}}(A)$ packaged as a
`ComplexNormalFormGame 2` with mixed strategy sets $S^m_\alpha$ and $S^n_\beta$ and utilities
$\mathrm{Re}(z^* A w)$ and $-\mathrm{Re}(z^* A w)$. -/
@[expose]
def matrixComplexNormalFormGame {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ) :
    ComplexNormalFormGame 2 where
  dim := Fin.cases m (fun _ ↦ n)
  strategySet := Fin.cases (mixedStrategySet m α) (fun _ ↦ mixedStrategySet n β)
  payoff i p := Fin.cases (complexPayoff A (p 0) (p 1)) (fun _ ↦ -complexPayoff A (p 0) (p 1)) i

@[simp]
theorem matrixComplexNormalFormGame_dim_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ) :
    (matrixComplexNormalFormGame A α β).dim 0 = m := by
  rfl

@[simp]
theorem matrixComplexNormalFormGame_dim_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ) :
    (matrixComplexNormalFormGame A α β).dim 1 = n := by
  rfl

@[simp]
theorem matrixComplexNormalFormGame_strategySet_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (α β : ℝ) :
    (matrixComplexNormalFormGame A α β).strategySet 0 = mixedStrategySet m α := by
  rfl

@[simp]
theorem matrixComplexNormalFormGame_strategySet_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (α β : ℝ) :
    (matrixComplexNormalFormGame A α β).strategySet 1 = mixedStrategySet n β := by
  rfl

@[simp]
theorem matrixComplexNormalFormGame_payoff_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ)
    (p : ∀ j : Fin 2, Fin ((matrixComplexNormalFormGame A α β).dim j) → ℂ) :
    (matrixComplexNormalFormGame A α β).payoff 0 p = complexPayoff A (p 0) (p 1) := by
  rfl

@[simp]
theorem matrixComplexNormalFormGame_payoff_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ)
    (p : ∀ j : Fin 2, Fin ((matrixComplexNormalFormGame A α β).dim j) → ℂ) :
    (matrixComplexNormalFormGame A α β).payoff 1 p = -complexPayoff A (p 0) (p 1) := by
  rfl

/-- Two-player strategic-form utility profile of $G_{\mathcal{C}}(A)$ on
`GameTheory.twoPlayerSpace (Fin m → ℂ) (Fin n → ℂ)`: player $0$ (player $I$) receives
$\mathrm{Re}(z^* A w)$ and player $1$ (player $II$) receives $-\mathrm{Re}(z^* A w)$. -/
def complexGamePayoff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    Fin 2 → (∀ j, GameTheory.twoPlayerSpace (Fin m → ℂ) (Fin n → ℂ) j) → ℝ :=
  GameTheory.zeroSumPayoff (fun z w ↦ -complexPayoff A z w)

theorem complexGamePayoff_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    complexGamePayoff A = GameTheory.zeroSumPayoff (fun z w ↦ -complexPayoff A z w) := by
  rfl

@[simp]
theorem complexGamePayoff_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (p : ∀ j, GameTheory.twoPlayerSpace (Fin m → ℂ) (Fin n → ℂ) j) :
    complexGamePayoff A 0 p = complexPayoff A (p 0) (p 1) := by
  simp only [complexGamePayoff, GameTheory.zeroSumPayoff_zero, neg_neg]

@[simp]
theorem complexGamePayoff_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (p : ∀ j, GameTheory.twoPlayerSpace (Fin m → ℂ) (Fin n → ℂ) j) :
    complexGamePayoff A 1 p = -complexPayoff A (p 0) (p 1) := by
  simp only [complexGamePayoff, GameTheory.zeroSumPayoff_one]

/-- Pure complex Nash equilibrium $(z_0, w_0) \in T^m_\alpha \times T^n_\beta$ of
$G_{\mathcal{C}}(A)$, defined via `GameTheory.IsNashEquilibriumOn` on `pureStrategySet m α` and
`pureStrategySet n β`. -/
def IsPureComplexNashEquilibrium {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ)
    (z₀ : Fin m → ℂ) (w₀ : Fin n → ℂ) : Prop :=
  GameTheory.IsNashEquilibriumOn
    (GameTheory.twoPlayerSet (pureStrategySet m α) (pureStrategySet n β))
    (complexGamePayoff A) (GameTheory.twoPlayerProfile z₀ w₀)

theorem isPureComplexNashEquilibrium_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ)
    (z₀ : Fin m → ℂ) (w₀ : Fin n → ℂ) :
    IsPureComplexNashEquilibrium A α β z₀ w₀ =
      GameTheory.IsNashEquilibriumOn
        (GameTheory.twoPlayerSet (pureStrategySet m α) (pureStrategySet n β))
        (complexGamePayoff A) (GameTheory.twoPlayerProfile z₀ w₀) := by
  rfl

/-- Mixed complex Nash equilibrium $(z_0, w_0) \in S^m_\alpha \times S^n_\beta$ of
$G_{\mathcal{C}}(A)$, defined via `GameTheory.IsNashEquilibriumOn` on `mixedStrategySet m α` and
`mixedStrategySet n β`. -/
def IsComplexNashEquilibrium {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ)
    (z₀ : Fin m → ℂ) (w₀ : Fin n → ℂ) : Prop :=
  GameTheory.IsNashEquilibriumOn
    (GameTheory.twoPlayerSet (mixedStrategySet m α) (mixedStrategySet n β))
    (complexGamePayoff A) (GameTheory.twoPlayerProfile z₀ w₀)

theorem isComplexNashEquilibrium_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ)
    (z₀ : Fin m → ℂ) (w₀ : Fin n → ℂ) :
    IsComplexNashEquilibrium A α β z₀ w₀ =
      GameTheory.IsNashEquilibriumOn
        (GameTheory.twoPlayerSet (mixedStrategySet m α) (mixedStrategySet n β))
        (complexGamePayoff A) (GameTheory.twoPlayerProfile z₀ w₀) := by
  rfl

/-- Lower security level $\underline{h} = \max_{i \in \mathcal{I}} \min_{j \in \mathcal{J}}
\mathrm{Re}((d^i)^* A d^j)$ in pure strategies. -/
noncomputable def pureLowerValue {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ) : ℝ :=
  have : Nonempty (Fin (m ^ 2)) :=
    Fin.pos_iff_nonempty.mp (pow_pos (NeZero.pos m) 2)
  have : Nonempty (Fin (n ^ 2)) :=
    Fin.pos_iff_nonempty.mp (pow_pos (NeZero.pos n) 2)
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m ^ 2) ↦
    Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n ^ 2) ↦
      complexPayoff A (pureStrategyVec α i) (pureStrategyVec β j)

theorem pureLowerValue_def {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ) :
    have : Nonempty (Fin (m ^ 2)) := Fin.pos_iff_nonempty.mp (pow_pos (NeZero.pos m) 2)
    have : Nonempty (Fin (n ^ 2)) := Fin.pos_iff_nonempty.mp (pow_pos (NeZero.pos n) 2)
    pureLowerValue A α β =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m ^ 2) ↦
        Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n ^ 2) ↦
          complexPayoff A (pureStrategyVec α i) (pureStrategyVec β j) := by
  rfl

/-- Upper security level $\overline{h} = \min_{j \in \mathcal{J}} \max_{i \in \mathcal{I}}
\mathrm{Re}((d^i)^* A d^j)$ in pure strategies. -/
noncomputable def pureUpperValue {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ) : ℝ :=
  have : Nonempty (Fin (m ^ 2)) :=
    Fin.pos_iff_nonempty.mp (pow_pos (NeZero.pos m) 2)
  have : Nonempty (Fin (n ^ 2)) :=
    Fin.pos_iff_nonempty.mp (pow_pos (NeZero.pos n) 2)
  Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n ^ 2) ↦
    Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m ^ 2) ↦
      complexPayoff A (pureStrategyVec α i) (pureStrategyVec β j)

theorem pureUpperValue_def {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ) :
    have : Nonempty (Fin (m ^ 2)) := Fin.pos_iff_nonempty.mp (pow_pos (NeZero.pos m) 2)
    have : Nonempty (Fin (n ^ 2)) := Fin.pos_iff_nonempty.mp (pow_pos (NeZero.pos n) 2)
    pureUpperValue A α β =
      Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n ^ 2) ↦
        Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m ^ 2) ↦
          complexPayoff A (pureStrategyVec α i) (pureStrategyVec β j) := by
  rfl

/-- Lower security level $\underline{v} = \sup_{z \in S^m_\alpha} \inf_{w \in S^n_\beta}
\mathrm{Re}(z^* A w)$ of player $I$ in mixed strategies, defined via `GameTheory.maximinValue`. -/
noncomputable def mixedLowerValue {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ) : ℝ :=
  GameTheory.maximinValue (mixedStrategySet n β) (mixedStrategySet m α)
    (fun w z ↦ complexPayoff A z w)

theorem mixedLowerValue_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ) :
    mixedLowerValue A α β =
      GameTheory.maximinValue (mixedStrategySet n β) (mixedStrategySet m α)
        (fun w z ↦ complexPayoff A z w) := by
  rfl

/-- Upper security level $\overline{v} = \inf_{w \in S^n_\beta} \sup_{z \in S^m_\alpha}
\mathrm{Re}(z^* A w)$ of player $II$ in mixed strategies, defined via `GameTheory.minimaxValue`. -/
noncomputable def mixedUpperValue {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ) : ℝ :=
  GameTheory.minimaxValue (mixedStrategySet n β) (mixedStrategySet m α)
    (fun w z ↦ complexPayoff A z w)

theorem mixedUpperValue_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ) :
    mixedUpperValue A α β =
      GameTheory.minimaxValue (mixedStrategySet n β) (mixedStrategySet m α)
        (fun w z ↦ complexPayoff A z w) := by
  rfl

/-- Value $v_A$ of a two-player zero-sum complex game $G_{\mathcal{C}}(A)$ in mixed strategies
(proved equal to `mixedUpperValue A α β` by the Minimax Theorem). -/
noncomputable def gameValue {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ) : ℝ :=
  mixedLowerValue A α β

theorem gameValue_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ) :
    gameValue A α β = mixedLowerValue A α β := by
  rfl

/-- Strategy $z_0 \in S^m_\alpha$ is optimal for player $I$ if it guarantees at least the mixed
security level $\underline{v}$ against every $w \in S^n_\beta$. -/
def IsOptimalStrategyI {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ)
    (z₀ : Fin m → ℂ) : Prop :=
  z₀ ∈ mixedStrategySet m α ∧
    ∀ w ∈ mixedStrategySet n β, mixedLowerValue A α β ≤ complexPayoff A z₀ w

theorem isOptimalStrategyI_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ)
    (z₀ : Fin m → ℂ) :
    IsOptimalStrategyI A α β z₀ =
      (z₀ ∈ mixedStrategySet m α ∧
        ∀ w ∈ mixedStrategySet n β, mixedLowerValue A α β ≤ complexPayoff A z₀ w) := by
  rfl

@[simp, grind =]
theorem isOptimalStrategyI_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ}
    {z₀ : Fin m → ℂ} :
    IsOptimalStrategyI A α β z₀ ↔
      z₀ ∈ mixedStrategySet m α ∧
        ∀ w ∈ mixedStrategySet n β, mixedLowerValue A α β ≤ complexPayoff A z₀ w := by
  rfl

/-- Strategy $w_0 \in S^n_\beta$ is optimal for player $II$ if it caps player $I$'s payoff at most
at $\overline{v}$ against every $z \in S^m_\alpha$. -/
def IsOptimalStrategyII {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ)
    (w₀ : Fin n → ℂ) : Prop :=
  w₀ ∈ mixedStrategySet n β ∧
    ∀ z ∈ mixedStrategySet m α, complexPayoff A z w₀ ≤ mixedUpperValue A α β

theorem isOptimalStrategyII_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ)
    (w₀ : Fin n → ℂ) :
    IsOptimalStrategyII A α β w₀ =
      (w₀ ∈ mixedStrategySet n β ∧
        ∀ z ∈ mixedStrategySet m α, complexPayoff A z w₀ ≤ mixedUpperValue A α β) := by
  rfl

@[simp, grind =]
theorem isOptimalStrategyII_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ}
    {w₀ : Fin n → ℂ} :
    IsOptimalStrategyII A α β w₀ ↔
      w₀ ∈ mixedStrategySet n β ∧
        ∀ z ∈ mixedStrategySet m α, complexPayoff A z w₀ ≤ mixedUpperValue A α β := by
  rfl

/-- All-ones vector $e = (1, \dots, 1)^T \in \mathbb{C}^m$. -/
def onesVec (m : ℕ) : Fin m → ℂ :=
  fun _ ↦ 1

theorem onesVec_def (m : ℕ) : onesVec m = fun _ ↦ 1 := by
  rfl

@[simp, grind =]
theorem onesVec_apply (m : ℕ) (i : Fin m) : onesVec m i = 1 := by
  rfl

/-- All-ones matrix $E \in \mathbb{C}^{m \times n}$ with $E_{ij} = 1$ for all $i, j$. -/
def onesMatrix (m n : ℕ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun _ _ ↦ 1

theorem onesMatrix_def (m n : ℕ) : onesMatrix m n = Matrix.of fun _ _ ↦ 1 := by
  rfl

@[simp, grind =]
theorem onesMatrix_apply (m n : ℕ) (i : Fin m) (j : Fin n) : onesMatrix m n i j = 1 := by
  rfl

/-- Closed convex strategy cone $\hat{\mathcal{S}} = \{z \in \mathbb{C}^m \mid (\forall i,
|\arg(z_i)| \le \alpha) \land \sum_i \mathrm{Im}(z_i) = 0\}$ from Section 5. -/
def strategyCone (m : ℕ) (α : ℝ) : Set (Fin m → ℂ) :=
  {z | (∀ i, |(z i).arg| ≤ α) ∧ ∑ i, (z i).im = 0}

theorem strategyCone_def (m : ℕ) (α : ℝ) :
    strategyCone m α = {z | (∀ i, |(z i).arg| ≤ α) ∧ ∑ i, (z i).im = 0} := by
  rfl

@[simp, grind =]
theorem mem_strategyCone_iff {m : ℕ} {α : ℝ} {z : Fin m → ℂ} :
    z ∈ strategyCone m α ↔ (∀ i, |(z i).arg| ≤ α) ∧ ∑ i, (z i).im = 0 := by
  rfl

/-- Full sector cone $\tilde{\mathcal{S}} = \{z \in \mathbb{C}^m \mid \forall i,
|\arg(z_i)| \le \alpha\}$ from Section 8. -/
def sectorCone (m : ℕ) (α : ℝ) : Set (Fin m → ℂ) :=
  {z | ∀ i, |(z i).arg| ≤ α}

theorem sectorCone_def (m : ℕ) (α : ℝ) :
    sectorCone m α = {z | ∀ i, |(z i).arg| ≤ α} := by
  rfl

@[simp, grind =]
theorem mem_sectorCone_iff {m : ℕ} {α : ℝ} {z : Fin m → ℂ} :
    z ∈ sectorCone m α ↔ ∀ i, |(z i).arg| ≤ α := by
  rfl

/-- Primal conic feasibility for problem $(P^*)$ (`main.tex` lines 687–693, with $A^* z' - e \in
(\hat{\mathcal{T}})^*$ in $\mathbb{C}^n$): $z' \in \hat{\mathcal{S}}$ and
$A^* z' - e \in (\hat{\mathcal{T}})^*$. -/
def IsPrimalConicFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ)
    (z' : Fin m → ℂ) : Prop :=
  z' ∈ strategyCone m α ∧ (Aᴴ *ᵥ z' - onesVec n) ∈ dualCone (strategyCone n β)

@[simp, grind =]
theorem isPrimalConicFeasible_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ}
    {z' : Fin m → ℂ} :
    IsPrimalConicFeasible A α β z' ↔
      z' ∈ strategyCone m α ∧ (Aᴴ *ᵥ z' - onesVec n) ∈ dualCone (strategyCone n β) := by
  rfl

/-- Optimal feasible solution $z'$ of problem $(P^*)$: feasible for $(P^*)$ and minimizing
$\mathrm{Re}(e^* z')$. -/
def IsPrimalConicOptimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ)
    (z' : Fin m → ℂ) : Prop :=
  IsPrimalConicFeasible A α β z' ∧
    ∀ z'' : Fin m → ℂ, IsPrimalConicFeasible A α β z'' →
      realInner (onesVec m) z' ≤ realInner (onesVec m) z''

@[simp, grind =]
theorem isPrimalConicOptimal_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ}
    {z' : Fin m → ℂ} :
    IsPrimalConicOptimal A α β z' ↔
      IsPrimalConicFeasible A α β z' ∧
        ∀ z'' : Fin m → ℂ, IsPrimalConicFeasible A α β z'' →
          realInner (onesVec m) z' ≤ realInner (onesVec m) z'' := by
  rfl

/-- Dual conic feasibility for problem $(D^*)$ (`main.tex` lines 697–703, with
$-A w' + e \in (\hat{\mathcal{S}})^*$ in $\mathbb{C}^m$): $w' \in \hat{\mathcal{T}}$ and
$-(A w') + e \in (\hat{\mathcal{S}})^*$. -/
def IsDualConicFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ)
    (w' : Fin n → ℂ) : Prop :=
  w' ∈ strategyCone n β ∧ (-(A *ᵥ w') + onesVec m) ∈ dualCone (strategyCone m α)

@[simp, grind =]
theorem isDualConicFeasible_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ}
    {w' : Fin n → ℂ} :
    IsDualConicFeasible A α β w' ↔
      w' ∈ strategyCone n β ∧ (-(A *ᵥ w') + onesVec m) ∈ dualCone (strategyCone m α) := by
  rfl

/-- Optimal feasible solution $w'$ of problem $(D^*)$: feasible for $(D^*)$ and maximizing
$\mathrm{Re}(e^* w')$. -/
def IsDualConicOptimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ)
    (w' : Fin n → ℂ) : Prop :=
  IsDualConicFeasible A α β w' ∧
    ∀ w'' : Fin n → ℂ, IsDualConicFeasible A α β w'' →
      realInner (onesVec n) w'' ≤ realInner (onesVec n) w'

@[simp, grind =]
theorem isDualConicOptimal_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ}
    {w' : Fin n → ℂ} :
    IsDualConicOptimal A α β w' ↔
      IsDualConicFeasible A α β w' ∧
        ∀ w'' : Fin n → ℂ, IsDualConicFeasible A α β w'' →
          realInner (onesVec n) w'' ≤ realInner (onesVec n) w' := by
  rfl

end Papers.arxiv_2204_02277
