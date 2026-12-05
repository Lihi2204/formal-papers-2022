module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andres Gomez, Weijun Xie, "A note on
   quadratic constraints with indicator variables: Convex hull description and perspective
   relaxation", arXiv:2209.01433, https://arxiv.org/abs/2209.01433. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Operations

import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Core Set Definitions for Separable Quadratic Constraints with Indicator Variables

Defines the canonical geometric sets and optimization feasible regions studied by Gómez and Xie
(`arXiv:2209.01433`), together with complete membership and compactness APIs.

## Main declarations

- **Binary indicator domains and vector operations**:
  `binaryCube`, `unitCube`, `onesVec`, `hadamardProd`, `cardLeBinarySet`, `cardEqBinarySet`.
- **Extended division (`main.tex` line 42)**:
  `extDiv` ($0/0 = 0$, $a/0 = +\infty$ for $a > 0$, $a/0 = -\infty$ for $a < 0$),
  `sum_extDiv_sq_le_coe_iff`.
- **Mixed-integer quadratic set and relaxations**:
  `indicatorQuadSet` ($X$), `indicatorQuadSet_eq_bigM` (`\eqref{eq:bigM}`),
  `polyBaseSet` ($P_0(\bm{\alpha})$), `polyHullSet` ($P(\bm{\alpha})$),
  `natRelaxSet` ($C(\bm{\alpha})$), `interNatRelaxSet` ($\bar C$),
  `perspRelaxSet` ($R_{\mathrm{persp}}$).
- **Robust counterpart sets and top-$k$ sum**:
  `discreteUncertaintySet` (`\eqref{eq:uncertaintySet}`), `perspApproxInnerSet`
  (`\eqref{eq:approximation}`), `robustSocpFeasibleSet` (`\eqref{eq:robustSocp}`),
  `robustSocpObj`, `IsDescRatioPerm`, `largestKSum`.

## Source correspondence

- `main.tex` (`arXiv:2209.01433`):
  Section 1 (`\eqref{eq:bigM}`, `\eqref{eq:uncertaintySet}`, $R_{\mathrm{persp}}$),
  Section 3 (Definition 1: $P_0(\bm{\alpha}), P(\bm{\alpha})$),
  Section 4 ($C(\bm{\alpha}), \bar C$),
  Section 5 (`\eqref{eq:approximation}`, `\eqref{eq:robustSocp}`, $s(\bm{y})$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_01433

open scoped InnerProductSpace BigOperators

/-- Shorthand for the canonical $n$-dimensional Euclidean space $\mathbb{R}^n$. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-! ### Binary domains, Hadamard product, and cardinality slices -/

/-- The binary hypercube $\{0, 1\}^n \subseteq \mathbb{R}^n$. -/
def binaryCube (n : ℕ) : Set (Euc n) :=
  {z | ∀ i : Fin n, z i = 0 ∨ z i = 1}

lemma binaryCube_def (n : ℕ) :
    binaryCube n = {z : Euc n | ∀ i : Fin n, z i = 0 ∨ z i = 1} := by rfl

@[simp, grind =]
lemma mem_binaryCube_iff {n : ℕ} {z : Euc n} :
    z ∈ binaryCube n ↔ ∀ i : Fin n, z i = 0 ∨ z i = 1 := by rfl

/-- The continuous hypercube $[0, 1]^n \subseteq \mathbb{R}^n$. -/
def unitCube (n : ℕ) : Set (Euc n) :=
  {z | ∀ i : Fin n, z i ∈ Set.Icc (0 : ℝ) 1}

lemma unitCube_def (n : ℕ) :
    unitCube n = {z : Euc n | ∀ i : Fin n, z i ∈ Set.Icc (0 : ℝ) 1} := by rfl

@[simp, grind =]
lemma mem_unitCube_iff {n : ℕ} {z : Euc n} :
    z ∈ unitCube n ↔ ∀ i : Fin n, 0 ≤ z i ∧ z i ≤ 1 := by rfl

/-- The all-ones vector $\mathbf{e} \in \mathbb{R}^n$. -/
noncomputable def onesVec (n : ℕ) : Euc n :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))

lemma onesVec_def (n : ℕ) : onesVec n = WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) := by rfl

@[simp, grind =]
lemma onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 := by rfl

/-- Entrywise (Hadamard) product $\bm{x} \circ \bm{y}$ on $\mathbb{R}^n$. -/
noncomputable def hadamardProd {n : ℕ} (x y : Euc n) : Euc n :=
  WithLp.toLp 2 (fun i : Fin n ↦ x i * y i)

lemma hadamardProd_def {n : ℕ} (x y : Euc n) :
    hadamardProd x y = WithLp.toLp 2 (fun i : Fin n ↦ x i * y i) := by rfl

@[simp, grind =]
lemma hadamardProd_apply {n : ℕ} (x y : Euc n) (i : Fin n) :
    hadamardProd x y i = x i * y i := by rfl

@[simp]
lemma hadamardProd_eq_zero_iff {n : ℕ} {x y : Euc n} :
    hadamardProd x y = 0 ↔ ∀ i : Fin n, x i * y i = 0 := by
  constructor
  · intro h i
    have hi := congrArg (fun v : Euc n ↦ v i) h
    simpa [hadamardProd_apply] using hi
  · intro h
    ext i
    simpa [hadamardProd_apply] using h i

/-- Binary vectors with $\ell_1$-norm at most $k$:
$\{\bm{z} \in \{0,1\}^n : \|\bm{z}\|_1 \le k\}$. -/
def cardLeBinarySet (n k : ℕ) : Set (Euc n) :=
  {z ∈ binaryCube n | ∑ i : Fin n, |z i| ≤ (k : ℝ)}

lemma cardLeBinarySet_def (n k : ℕ) :
    cardLeBinarySet n k = {z ∈ binaryCube n | ∑ i : Fin n, |z i| ≤ (k : ℝ)} := by rfl

@[simp, grind =]
lemma mem_cardLeBinarySet_iff {n k : ℕ} {z : Euc n} :
    z ∈ cardLeBinarySet n k ↔ z ∈ binaryCube n ∧ ∑ i : Fin n, |z i| ≤ (k : ℝ) := by rfl

/-- Binary vectors with exact $\ell_1$-norm $k$:
$\{\bm{z} \in \{0,1\}^n : \|\bm{z}\|_1 = k\}$. -/
def cardEqBinarySet (n k : ℕ) : Set (Euc n) :=
  {z ∈ binaryCube n | ∑ i : Fin n, |z i| = (k : ℝ)}

lemma cardEqBinarySet_def (n k : ℕ) :
    cardEqBinarySet n k = {z ∈ binaryCube n | ∑ i : Fin n, |z i| = (k : ℝ)} := by rfl

@[simp, grind =]
lemma mem_cardEqBinarySet_iff {n k : ℕ} {z : Euc n} :
    z ∈ cardEqBinarySet n k ↔ z ∈ binaryCube n ∧ ∑ i : Fin n, |z i| = (k : ℝ) := by rfl

/-- Every binary vector lies in the unit hypercube $[0, 1]^n$. -/
theorem binaryCube_subset_unitCube (n : ℕ) : binaryCube n ⊆ unitCube n := by
  intro z hz
  rw [mem_unitCube_iff]
  intro i
  rcases hz i with h | h <;> simp [h]

/-- Coordinate identities $0 \le z_i \le 1$, $|z_i| = z_i$, $z_i^2 = z_i$, and $\sqrt{z_i} = z_i$
for binary vectors $z \in \{0, 1\}^n$. -/
theorem binary_coord_props {n : ℕ} {z : Euc n} (hz : z ∈ binaryCube n) (i : Fin n) :
    0 ≤ z i ∧ z i ≤ 1 ∧ |z i| = z i ∧ (z i) ^ 2 = z i ∧ Real.sqrt (z i) = z i := by
  rcases hz i with h | h <;> simp [h]

/-- The binary hypercube $\{0, 1\}^n$ is finite. -/
theorem finite_binaryCube (n : ℕ) : (binaryCube n).Finite := by
  let f : (Fin n → Bool) → Euc n := fun b ↦ WithLp.toLp 2 (fun i ↦ if b i then (1 : ℝ) else 0)
  refine (Set.finite_univ.image f).subset ?_
  intro z hz
  refine ⟨fun i ↦ decide (z i = 1), Set.mem_univ _, ?_⟩
  ext i
  rcases hz i with h | h <;> simp [f, h]

/-- Convexity of the unit hypercube $[0, 1]^n$. -/
theorem convex_unitCube (n : ℕ) : Convex ℝ (unitCube n) := by
  intro x hx y hy a b ha hb hab
  rw [mem_unitCube_iff] at hx hy ⊢
  intro i
  have h1 : 0 ≤ a * x i + b * y i := add_nonneg (mul_nonneg ha (hx i).1) (mul_nonneg hb (hy i).1)
  have h2 : a * x i + b * y i ≤ 1 := by
    calc a * x i + b * y i ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha)
            (mul_le_mul_of_nonneg_left (hy i).2 hb)
      _ = 1 := by linarith
  exact ⟨h1, h2⟩

/-- For any binary set $Z \subseteq \{0, 1\}^n$, its convex hull lies in $[0, 1]^n$. -/
theorem convexHull_subset_unitCube {n : ℕ} {Z : Set (Euc n)} (hZ : Z ⊆ binaryCube n) :
    convexHull ℝ Z ⊆ unitCube n :=
  convexHull_min (hZ.trans (binaryCube_subset_unitCube n)) (convex_unitCube n)

/-- For any binary set $Z \subseteq \{0, 1\}^n$, $\mathrm{conv}(Z)$ is compact. -/
theorem isCompact_convexHull_of_subset_binaryCube {n : ℕ} {Z : Set (Euc n)}
    (hZ : Z ⊆ binaryCube n) : IsCompact (convexHull ℝ Z) :=
  ((finite_binaryCube n).subset hZ).isCompact.convexHull

/-! ### Extended division convention (`main.tex` line 42) -/

/-- Extended division $a / b \in [-\infty, +\infty]$ matching the convention of `main.tex` line 42:
$0 / 0 = 0$, $a / 0 = +\infty$ if $a > 0$, $a / 0 = -\infty$ if $a < 0$, and the real quotient
$a / b$ when $b \neq 0$. -/
noncomputable def extDiv (a b : ℝ) : EReal :=
  if b = 0 then
    if a = 0 then 0 else if 0 < a then ⊤ else ⊥
  else
    ((a / b : ℝ) : EReal)

lemma extDiv_def (a b : ℝ) :
    extDiv a b =
      if b = 0 then (if a = 0 then 0 else if 0 < a then ⊤ else ⊥)
      else ((a / b : ℝ) : EReal) := by rfl

@[simp, grind =]
lemma extDiv_of_ne_zero (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    extDiv a b = ((a / b : ℝ) : EReal) := by
  simp [extDiv, hb]

@[simp, grind =]
lemma extDiv_zero_left (b : ℝ) : extDiv 0 b = 0 := by
  by_cases hb : b = 0 <;> simp [extDiv, hb]

@[simp, grind =]
lemma extDiv_of_pos_zero {a : ℝ} (ha : 0 < a) : extDiv a 0 = ⊤ := by
  simp [extDiv, ne_of_gt ha, ha]

@[simp, grind =]
lemma extDiv_of_neg_zero {a : ℝ} (ha : a < 0) : extDiv a 0 = ⊥ := by
  simp [extDiv, ne_of_lt ha, not_lt.mpr ha.le]

lemma extDiv_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (0 : EReal) ≤ extDiv a b := by
  by_cases hb0 : b = 0
  · subst hb0
    rcases ha.eq_or_lt with rfl | hpos
    · simp
    · simp [hpos]
  · have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    rw [extDiv_of_ne_zero a hb0]
    exact EReal.coe_nonneg.mpr (div_nonneg ha hbp.le)

private lemma coe_finset_sum_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

/-- Characterization of finite upper bounds on sums of nonnegative extended ratios
$\sum_{i=1}^n u_i^2 / z_i \le B$ when $z_i \ge 0$. -/
theorem sum_extDiv_sq_le_coe_iff {n : ℕ} {u z : Fin n → ℝ} (hz : ∀ i, 0 ≤ z i) (B : ℝ) :
    (∑ i : Fin n, extDiv ((u i) ^ 2) (z i)) ≤ (B : EReal) ↔
      (∀ i : Fin n, z i = 0 → u i = 0) ∧ (∑ i : Fin n, (u i) ^ 2 / z i) ≤ B := by
  constructor
  · intro hle
    have hzero : ∀ i : Fin n, z i = 0 → u i = 0 := by
      intro i hzi
      by_contra hui
      have hupos : 0 < (u i) ^ 2 := sq_pos_of_ne_zero hui
      have hterm : extDiv ((u i) ^ 2) (z i) = ⊤ := by simp [hzi, hupos]
      have htop_le : (⊤ : EReal) ≤ ∑ j : Fin n, extDiv ((u j) ^ 2) (z j) := by
        rw [← hterm]
        exact Finset.single_le_sum (fun j _ ↦ extDiv_nonneg (sq_nonneg _) (hz j))
          (Finset.mem_univ i)
      exact EReal.coe_ne_top B (top_unique (htop_le.trans hle))
    have hsum_eq : (∑ i : Fin n, extDiv ((u i) ^ 2) (z i)) =
        ((∑ i : Fin n, (u i) ^ 2 / z i : ℝ) : EReal) := by
      rw [coe_finset_sum_ereal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hzi : z i = 0
      · simp [hzi, hzero i hzi]
      · simp [hzi]
    rw [hsum_eq, EReal.coe_le_coe_iff] at hle
    exact ⟨hzero, hle⟩
  · rintro ⟨hzero, hle⟩
    have hsum_eq : (∑ i : Fin n, extDiv ((u i) ^ 2) (z i)) =
        ((∑ i : Fin n, (u i) ^ 2 / z i : ℝ) : EReal) := by
      rw [coe_finset_sum_ereal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hzi : z i = 0
      · simp [hzi, hzero i hzi]
      · simp [hzi]
    rw [hsum_eq, EReal.coe_le_coe_iff]
    exact hle

/-! ### Mixed-integer quadratic set $X$, polyhedral family $P(\alpha)$, and relaxations -/

/-- Euclidean squared norm expansion `‖x‖ ^ 2 = ∑ i, (x i) ^ 2` on `Euc n`. -/
theorem norm_sq_eq_sum {n : ℕ} (x : Euc n) : ‖x‖ ^ 2 = ∑ i : Fin n, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

/-- Inner product expansion `⟪x, y⟫_ℝ = ∑ i, x i * y i` on `Euc n`. -/
theorem inner_eq_sum {n : ℕ} (x y : Euc n) : ⟪x, y⟫_ℝ = ∑ i : Fin n, x i * y i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (y i) (x i)

/-- The mixed-integer quadratic set with indicator variables (`main.tex` line 35):
$X(Z) = \{(\bm{x}, \bm{z}) \in \mathbb{R}^n \times Z :
  \|\bm{x}\|_2^2 \le 1,\; \bm{x} \circ (\mathbf{e} - \bm{z}) = 0\}$. -/
def indicatorQuadSet {n : ℕ} (Z : Set (Euc n)) : Set (Euc n × Euc n) :=
  {p | p.2 ∈ Z ∧ ‖p.1‖ ^ 2 ≤ 1 ∧ hadamardProd p.1 (onesVec n - p.2) = 0}

lemma indicatorQuadSet_def {n : ℕ} (Z : Set (Euc n)) :
    indicatorQuadSet Z =
      {p : Euc n × Euc n | p.2 ∈ Z ∧ ‖p.1‖ ^ 2 ≤ 1 ∧ hadamardProd p.1 (onesVec n - p.2) = 0} :=
  by rfl

@[simp, grind =]
lemma mem_indicatorQuadSet_iff {n : ℕ} {Z : Set (Euc n)} {x z : Euc n} :
    (x, z) ∈ indicatorQuadSet Z ↔
      z ∈ Z ∧ ‖x‖ ^ 2 ≤ 1 ∧ ∀ i : Fin n, x i * (1 - z i) = 0 := by
  simp [indicatorQuadSet]

/-- Big-M characterization (`main.tex` `\eqref{eq:bigM}`, lines 38–41): for $Z \subseteq \{0,1\}^n$,
the complementarity condition $\bm{x} \circ (\mathbf{e} - \bm{z}) = 0$ on $\|\bm{x}\|_2^2 \le 1$ is
equivalent to $|x_i| \le z_i$ for all $i = 1, \dots, n$. -/
theorem indicatorQuadSet_eq_bigM {n : ℕ} {Z : Set (Euc n)} (hZ : Z ⊆ binaryCube n) :
    indicatorQuadSet Z =
      {p : Euc n × Euc n | p.2 ∈ Z ∧ ‖p.1‖ ^ 2 ≤ 1 ∧ ∀ i : Fin n, |p.1 i| ≤ p.2 i} := by
  ext ⟨x, z⟩
  simp only [mem_indicatorQuadSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hz, hnorm, hcomp⟩ ↦ ⟨hz, hnorm, fun i ↦ ?_⟩,
    fun ⟨hz, hnorm, hbigM⟩ ↦ ⟨hz, hnorm, fun i ↦ ?_⟩⟩
  · rcases hZ hz i with hz0 | hz1
    · have hx0 : x i = 0 := by
        have hc := hcomp i
        rw [hz0] at hc
        linarith
      simp [hx0, hz0]
    · have hxi_sq : (x i) ^ 2 ≤ 1 := by
        have hle : (x i) ^ 2 ≤ ∑ j : Fin n, (x j) ^ 2 :=
          Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
        linarith [norm_sq_eq_sum x]
      rw [hz1]
      exact abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hxi_sq)
  · rcases hZ hz i with hz0 | hz1
    · have hx0 : x i = 0 := abs_nonpos_iff.mp (hz0 ▸ hbigM i)
      simp [hx0]
    · simp [hz1]

/-- For $Z \subseteq \{0, 1\}^n$, $X(Z)$ is non-empty if and only if $Z$ is non-empty. -/
theorem indicatorQuadSet_nonempty_iff {n : ℕ} {Z : Set (Euc n)} :
    (indicatorQuadSet Z).Nonempty ↔ Z.Nonempty := by
  constructor
  · rintro ⟨⟨x, z⟩, hz, -, -⟩
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨(0, z), by simp [hz]⟩

/-- For $Z \subseteq \{0, 1\}^n$, $X(Z)$ is compact. -/
theorem isCompact_indicatorQuadSet {n : ℕ} {Z : Set (Euc n)} (hZ : Z ⊆ binaryCube n) :
    IsCompact (indicatorQuadSet Z) := by
  have hZ_compact : IsCompact Z := ((finite_binaryCube n).subset hZ).isCompact
  have hsub : indicatorQuadSet Z ⊆ Metric.closedBall (0 : Euc n) 1 ×ˢ Z := by
    rintro ⟨x, z⟩ ⟨hz, hnorm, -⟩
    refine ⟨Metric.mem_closedBall.mpr ?_, hz⟩
    rw [dist_zero_right]
    nlinarith [norm_nonneg x]
  refine (isCompact_closedBall (0 : Euc n) 1 |>.prod hZ_compact).of_isClosed_subset ?_ hsub
  have hclosed_Z : IsClosed {p : Euc n × Euc n | p.2 ∈ Z} :=
    hZ_compact.isClosed.preimage continuous_snd
  have hclosed_ball : IsClosed {p : Euc n × Euc n | ‖p.1‖ ^ 2 ≤ 1} :=
    isClosed_le (continuous_fst.norm.pow 2) continuous_const
  have hclosed_comp : IsClosed {p : Euc n × Euc n | ∀ i : Fin n, p.1 i * (1 - p.2 i) = 0} := by
    have h_eq : {p : Euc n × Euc n | ∀ i : Fin n, p.1 i * (1 - p.2 i) = 0} =
        ⋂ i : Fin n, {p : Euc n × Euc n | p.1 i * (1 - p.2 i) = 0} := by
      ext p; simp
    rw [h_eq]
    refine isClosed_iInter fun i ↦ isClosed_eq ?_ continuous_const
    have hproj1 : Continuous (fun p : Euc n × Euc n ↦ p.1 i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp continuous_fst
    have hproj2 : Continuous (fun p : Euc n × Euc n ↦ p.2 i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp continuous_snd
    exact hproj1.mul (continuous_const.sub hproj2)
  have heq_set : indicatorQuadSet Z =
      ({p : Euc n × Euc n | p.2 ∈ Z} ∩ {p : Euc n × Euc n | ‖p.1‖ ^ 2 ≤ 1}) ∩
        {p : Euc n × Euc n | ∀ i : Fin n, p.1 i * (1 - p.2 i) = 0} := by
    ext ⟨x, z⟩
    simp [mem_indicatorQuadSet_iff, and_assoc]
  rw [heq_set]
  exact (hclosed_Z.inter hclosed_ball).inter hclosed_comp

/-- The base set $P_0(\bm{\alpha})$ of Definition 1 (`main.tex` line 149):
$P_0(\bm{\alpha}) = \{(\bm{x}, \bm{z}) \in \mathbb{R}^n \times Z :
  \sum_{i=1}^n |\alpha_i x_i| \le \sqrt{\sum_{i=1}^n \alpha_i^2 z_i}\}$. -/
def polyBaseSet {n : ℕ} (Z : Set (Euc n)) (α : Euc n) : Set (Euc n × Euc n) :=
  {p | p.2 ∈ Z ∧ ∑ i : Fin n, |α i * p.1 i| ≤ Real.sqrt (∑ i : Fin n, (α i) ^ 2 * p.2 i)}

lemma polyBaseSet_def {n : ℕ} (Z : Set (Euc n)) (α : Euc n) :
    polyBaseSet Z α =
      {p : Euc n × Euc n |
        p.2 ∈ Z ∧ ∑ i : Fin n, |α i * p.1 i| ≤ Real.sqrt (∑ i : Fin n, (α i) ^ 2 * p.2 i)} :=
  by rfl

@[simp, grind =]
lemma mem_polyBaseSet_iff {n : ℕ} {Z : Set (Euc n)} {α x z : Euc n} :
    (x, z) ∈ polyBaseSet Z α ↔
      z ∈ Z ∧ ∑ i : Fin n, |α i * x i| ≤ Real.sqrt (∑ i : Fin n, (α i) ^ 2 * z i) := by rfl

/-- The polyhedral hull $P(\bm{\alpha}) = \mathrm{conv}(P_0(\bm{\alpha}))$ of Definition 1
(`main.tex` line 150). -/
def polyHullSet {n : ℕ} (Z : Set (Euc n)) (α : Euc n) : Set (Euc n × Euc n) :=
  convexHull ℝ (polyBaseSet Z α)

lemma polyHullSet_def {n : ℕ} (Z : Set (Euc n)) (α : Euc n) :
    polyHullSet Z α = convexHull ℝ (polyBaseSet Z α) := by rfl

/-- The natural continuous relaxation $C(\bm{\alpha})$ (`main.tex` line 268):
$C(\bm{\alpha}) = \{(\bm{x}, \bm{z}) \in \mathbb{R}^n \times \mathrm{conv}(Z) :
  \sum_{i=1}^n |\alpha_i x_i| \le \sqrt{\sum_{i=1}^n \alpha_i^2 z_i}\}$. -/
def natRelaxSet {n : ℕ} (Z : Set (Euc n)) (α : Euc n) : Set (Euc n × Euc n) :=
  {p | p.2 ∈ convexHull ℝ Z ∧
    ∑ i : Fin n, |α i * p.1 i| ≤ Real.sqrt (∑ i : Fin n, (α i) ^ 2 * p.2 i)}

lemma natRelaxSet_def {n : ℕ} (Z : Set (Euc n)) (α : Euc n) :
    natRelaxSet Z α =
      {p : Euc n × Euc n | p.2 ∈ convexHull ℝ Z ∧
        ∑ i : Fin n, |α i * p.1 i| ≤ Real.sqrt (∑ i : Fin n, (α i) ^ 2 * p.2 i)} := by rfl

@[simp, grind =]
lemma mem_natRelaxSet_iff {n : ℕ} {Z : Set (Euc n)} {α x z : Euc n} :
    (x, z) ∈ natRelaxSet Z α ↔
      z ∈ convexHull ℝ Z ∧
      ∑ i : Fin n, |α i * x i| ≤ Real.sqrt (∑ i : Fin n, (α i) ^ 2 * z i) := by rfl

/-- The intersection $\bar C = \bigcap_{\bm{\alpha} \in \mathbb{R}^n} C(\bm{\alpha})$
(`main.tex` line 295). -/
def interNatRelaxSet {n : ℕ} (Z : Set (Euc n)) : Set (Euc n × Euc n) :=
  ⋂ α : Euc n, natRelaxSet Z α

lemma interNatRelaxSet_def {n : ℕ} (Z : Set (Euc n)) :
    interNatRelaxSet Z = ⋂ α : Euc n, natRelaxSet Z α := by rfl

@[simp, grind =]
lemma mem_interNatRelaxSet_iff {n : ℕ} {Z : Set (Euc n)} {p : Euc n × Euc n} :
    p ∈ interNatRelaxSet Z ↔ ∀ α : Euc n, p ∈ natRelaxSet Z α := by
  simp [interNatRelaxSet]

/-- The perspective relaxation $R_{\mathrm{persp}}$ (`main.tex` line 82) under the paper's extended
division convention (`extDiv`):
$R_{\mathrm{persp}} = \{(\bm{x}, \bm{z}) \in \mathbb{R}^n \times \mathrm{conv}(Z) :
  \sum_{i=1}^n x_i^2 / z_i \le 1\}$. -/
def perspRelaxSet {n : ℕ} (Z : Set (Euc n)) : Set (Euc n × Euc n) :=
  {p | p.2 ∈ convexHull ℝ Z ∧
    (∑ i : Fin n, extDiv ((p.1 i) ^ 2) (p.2 i)) ≤ (1 : EReal)}

lemma perspRelaxSet_def {n : ℕ} (Z : Set (Euc n)) :
    perspRelaxSet Z =
      {p : Euc n × Euc n | p.2 ∈ convexHull ℝ Z ∧
        (∑ i : Fin n, extDiv ((p.1 i) ^ 2) (p.2 i)) ≤ (1 : EReal)} := by rfl

@[simp, grind =]
lemma mem_perspRelaxSet_iff {n : ℕ} {Z : Set (Euc n)} {x z : Euc n} :
    (x, z) ∈ perspRelaxSet Z ↔
      z ∈ convexHull ℝ Z ∧ (∑ i : Fin n, extDiv ((x i) ^ 2) (z i)) ≤ (1 : EReal) := by rfl

/-! ### Robust optimization counterparts and top-$k$ sum -/

/-- Discrete cardinality-constrained ellipsoidal uncertainty set $\mathcal{U}$ (`main.tex`
`\eqref{eq:uncertaintySet}`, line 73). -/
def discreteUncertaintySet {n : ℕ} (aTilde d : Euc n) (b : ℝ) (k : ℕ) : Set (Euc n) :=
  {a | ∃ x z : Euc n, z ∈ binaryCube n ∧ a = aTilde + x ∧
    ∑ i : Fin n, (d i * x i) ^ 2 ≤ b ∧ ∑ i : Fin n, |z i| ≤ (k : ℝ) ∧
    hadamardProd x (onesVec n - z) = 0}

lemma discreteUncertaintySet_def {n : ℕ} (aTilde d : Euc n) (b : ℝ) (k : ℕ) :
    discreteUncertaintySet aTilde d b k =
      {a : Euc n | ∃ x z : Euc n, z ∈ binaryCube n ∧ a = aTilde + x ∧
        ∑ i : Fin n, (d i * x i) ^ 2 ≤ b ∧ ∑ i : Fin n, |z i| ≤ (k : ℝ) ∧
        hadamardProd x (onesVec n - z) = 0} := by rfl

@[simp, grind =]
lemma mem_discreteUncertaintySet_iff {n : ℕ} {aTilde d : Euc n} {b : ℝ} {k : ℕ} {a : Euc n} :
    a ∈ discreteUncertaintySet aTilde d b k ↔
      ∃ x z : Euc n, z ∈ binaryCube n ∧ a = aTilde + x ∧
        ∑ i : Fin n, (d i * x i) ^ 2 ≤ b ∧ ∑ i : Fin n, |z i| ≤ (k : ℝ) ∧
        hadamardProd x (onesVec n - z) = 0 := by rfl

/-- Inner perspective-relaxation feasible set of `\eqref{eq:approximation}` (`main.tex` line 345):
$\{(\bm{x}, \bm{z}) \in \mathbb{R}^n \times [0,1]^n :
  \sum_{i=1}^n (d_i x_i)^2 / z_i \le b,\; \sum_{i=1}^n z_i \le k\}$. -/
def perspApproxInnerSet {n : ℕ} (d : Euc n) (b : ℝ) (k : ℕ) : Set (Euc n × Euc n) :=
  {p | p.2 ∈ unitCube n ∧
    (∑ i : Fin n, extDiv ((d i * p.1 i) ^ 2) (p.2 i)) ≤ (b : EReal) ∧
    ∑ i : Fin n, p.2 i ≤ (k : ℝ)}

lemma perspApproxInnerSet_def {n : ℕ} (d : Euc n) (b : ℝ) (k : ℕ) :
    perspApproxInnerSet d b k =
      {p : Euc n × Euc n | p.2 ∈ unitCube n ∧
        (∑ i : Fin n, extDiv ((d i * p.1 i) ^ 2) (p.2 i)) ≤ (b : EReal) ∧
        ∑ i : Fin n, p.2 i ≤ (k : ℝ)} := by rfl

@[simp, grind =]
lemma mem_perspApproxInnerSet_iff {n : ℕ} {d : Euc n} {b : ℝ} {k : ℕ} {x z : Euc n} :
    (x, z) ∈ perspApproxInnerSet d b k ↔
      z ∈ unitCube n ∧ (∑ i : Fin n, extDiv ((d i * x i) ^ 2) (z i)) ≤ (b : EReal) ∧
        ∑ i : Fin n, z i ≤ (k : ℝ) := by rfl

/-- Feasible region of the rotated-cone SOCP reformulation `\eqref{eq:robustSocp}` (`main.tex`
lines 355–362), representing tuples $(\bm{y}, \bm{t}, \lambda, \mu) \in
Y \times \mathbb{R}_+^n \times \mathbb{R}_+ \times \mathbb{R}_+$ satisfying
$(y_i / d_i)^2 \le 4(t_i + \mu)\lambda$ for all $i = 1, \dots, n$. -/
def robustSocpFeasibleSet {n : ℕ} (Y : Set (Euc n)) (d : Euc n) :
    Set (Euc n × Euc n × ℝ × ℝ) :=
  {q | q.1 ∈ Y ∧ (∀ i : Fin n, 0 ≤ q.2.1 i) ∧ 0 ≤ q.2.2.1 ∧ 0 ≤ q.2.2.2 ∧
    ∀ i : Fin n, (q.1 i / d i) ^ 2 ≤ 4 * (q.2.1 i + q.2.2.2) * q.2.2.1}

lemma robustSocpFeasibleSet_def {n : ℕ} (Y : Set (Euc n)) (d : Euc n) :
    robustSocpFeasibleSet Y d =
      {q : Euc n × Euc n × ℝ × ℝ |
        q.1 ∈ Y ∧ (∀ i : Fin n, 0 ≤ q.2.1 i) ∧ 0 ≤ q.2.2.1 ∧ 0 ≤ q.2.2.2 ∧
        ∀ i : Fin n, (q.1 i / d i) ^ 2 ≤ 4 * (q.2.1 i + q.2.2.2) * q.2.2.1} := by rfl

@[simp, grind =]
lemma mem_robustSocpFeasibleSet_iff {n : ℕ} {Y : Set (Euc n)} {d y t : Euc n} {lam mu : ℝ} :
    (y, t, lam, mu) ∈ robustSocpFeasibleSet Y d ↔
      y ∈ Y ∧ (∀ i : Fin n, 0 ≤ t i) ∧ 0 ≤ lam ∧ 0 ≤ mu ∧
        ∀ i : Fin n, (y i / d i) ^ 2 ≤ 4 * (t i + mu) * lam := by rfl

/-- Objective function $\tilde{\bm{a}}'\bm{y} + \lambda b + \mu k + \sum_{i=1}^n t_i$ of the
SOCP `\eqref{eq:robustSocp}` (`main.tex` line 357). -/
noncomputable def robustSocpObj {n : ℕ} (aTilde : Euc n) (b : ℝ) (k : ℕ)
    (q : Euc n × Euc n × ℝ × ℝ) : ℝ :=
  ⟪aTilde, q.1⟫_ℝ + q.2.2.1 * b + q.2.2.2 * (k : ℝ) + ∑ i : Fin n, q.2.1 i

lemma robustSocpObj_def {n : ℕ} (aTilde : Euc n) (b : ℝ) (k : ℕ)
    (q : Euc n × Euc n × ℝ × ℝ) :
    robustSocpObj aTilde b k q =
      ⟪aTilde, q.1⟫_ℝ + q.2.2.1 * b + q.2.2.2 * (k : ℝ) + ∑ i : Fin n, q.2.1 i := by rfl

@[simp, grind =]
lemma robustSocpObj_apply {n : ℕ} (aTilde : Euc n) (b : ℝ) (k : ℕ)
    (y t : Euc n) (lam mu : ℝ) :
    robustSocpObj aTilde b k (y, t, lam, mu) =
      ⟪aTilde, y⟫_ℝ + lam * b + mu * (k : ℝ) + ∑ i : Fin n, t i := by rfl

/-- Predicate stating that $\sigma \in \mathfrak{S}_n$ sorts $(y_{\sigma(i)} / d_{\sigma(i)})^2$ in
nonincreasing order (`main.tex` lines 351–352). -/
def IsDescRatioPerm {n : ℕ} (d y : Euc n) (σ : Equiv.Perm (Fin n)) : Prop :=
  Antitone (fun i : Fin n ↦ (y (σ i) / d (σ i)) ^ 2)

lemma isDescRatioPerm_def {n : ℕ} (d y : Euc n) (σ : Equiv.Perm (Fin n)) :
    IsDescRatioPerm d y σ = Antitone (fun i : Fin n ↦ (y (σ i) / d (σ i)) ^ 2) := by rfl

@[simp, grind =]
lemma isDescRatioPerm_iff {n : ℕ} {d y : Euc n} {σ : Equiv.Perm (Fin n)} :
    IsDescRatioPerm d y σ ↔ Antitone (fun i : Fin n ↦ (y (σ i) / d (σ i)) ^ 2) := by rfl

/-- Sum $s(\bm{y}) = \sum_{i=1}^k (y_{(i)} / d_{(i)})^2$ of the $k$ largest values of
$(y_i / d_i)^2$ (`main.tex` line 352), defined canonically as the maximum over all $k$-element
subsets (or size-$\min(k, n)$ subsets) of `Fin n` and shown in `RobustCounterpart.lean` to equal
$\sum_{i < k} (y_{\sigma(i)} / d_{\sigma(i)})^2$ for every permutation $\sigma$ satisfying
`IsDescRatioPerm d y σ`. -/
noncomputable def largestKSum {n : ℕ} (d y : Euc n) (k : ℕ) : ℝ :=
  ((Finset.univ.powersetCard (min k n)).image
    (fun S : Finset (Fin n) ↦ ∑ i ∈ S, (y i / d i) ^ 2)).max'
    (by
      rw [Finset.image_nonempty, Finset.powersetCard_nonempty]
      exact Nat.min_le_right k n |>.trans (by simp))

lemma largestKSum_def {n : ℕ} (d y : Euc n) (k : ℕ) :
    largestKSum d y k =
      ((Finset.univ.powersetCard (min k n)).image
        (fun S : Finset (Fin n) ↦ ∑ i ∈ S, (y i / d i) ^ 2)).max'
        (by
          rw [Finset.image_nonempty, Finset.powersetCard_nonempty]
          exact Nat.min_le_right k n |>.trans (by simp)) := by rfl

end Papers.arxiv_2209_01433
