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

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2209_01433.Defs

/-!
# Continuous Variable Projections and Section 1 Application Reformulations

Formalizes the Section 1 application reformulations (ellipsoidal scaling, Sparse PCA constraint
set `\eqref{eq:sparsePCA}`, and PSD-plus-diagonal conic quadratic lifting
`\eqref{eq:quadConstr}` ↔ `\eqref{eq:quadReformulation}`) together with the continuous variable
projection lemmas reducing linear optimization over `indicatorQuadSet`, `polyBaseSet`, and
`natRelaxSet` to the reduced objective `discreteObj`.

## Main declarations

- **Linear and reduced discrete objectives**: `linObj`, `discreteObj`.
- **Fixed-$z$ continuous projection over $X(Z)$** (`\eqref{eq:optDiagFixed}`,
  `\eqref{eq:discrete}`): `optContinuousVec`, `optContinuousVec_mem_and_obj_binary`,
  `discreteObj_le_linObj_of_mem_indicatorQuadSet`, `isLeast_linObj_fiber`,
  `isLeast_linObj_indicatorQuadSet_iff`.
- **Fixed-$z$ continuous projection over $P_0(\bm{a})$ and $C(\bm{a})$ (`\eqref{eq:optIneq}`)**:
  `optPolyVec`, `optPolyVec_abs_sum_and_obj`, `discreteObj_le_linObj_of_abs_sum_le`.
- **Section 1 application reformulations (`main.tex` lines 38–64)**:
  `ellipsoidScale_mem_indicatorQuadSet_iff`, `sparsePCAFeasibleSet`,
  `sparsePCAFeasibleSet_eq_indicatorQuadSet`, `quadIndicatorSet`, `quadConicLiftSet`,
  `mem_quadIndicatorSet_iff_exists_quadConicLiftSet`.

## Source correspondence

- `main.tex` (`arXiv:2209.01433`):
  Section 1 (`\eqref{eq:sparsePCA}`, `\eqref{eq:quadConstr}`, `\eqref{eq:quadReformulation}`),
  Section 2 (`\eqref{eq:optDiag}`, `\eqref{eq:optDiagFixed}`, `\eqref{eq:discrete}`),
  Section 3 (`\eqref{eq:hull_diag_int}`, `\eqref{eq:optIneq}`),
  Section 4.2 (`\eqref{eq:opt_relax}`, `\eqref{eq:convex}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_01433

open scoped InnerProductSpace BigOperators

/-! ### Linear objective, discrete reduced objective, and fixed-$z$ projections -/

/-- The joint linear objective $\bm{a}'\bm{x} + \bm{c}'\bm{z}$ of Problem `\eqref{eq:optDiag}`. -/
noncomputable def linObj {n : ℕ} (a c : Euc n) (p : Euc n × Euc n) : ℝ :=
  ⟪a, p.1⟫_ℝ + ⟪c, p.2⟫_ℝ

lemma linObj_def {n : ℕ} (a c : Euc n) (p : Euc n × Euc n) :
    linObj a c p = ⟪a, p.1⟫_ℝ + ⟪c, p.2⟫_ℝ := by rfl

@[simp, grind =]
lemma linObj_apply {n : ℕ} (a c x z : Euc n) :
    linObj a c (x, z) = ⟪a, x⟫_ℝ + ⟪c, z⟫_ℝ := by rfl

/-- The reduced objective $\sum_{i=1}^n c_i z_i - \sqrt{\sum_{i=1}^n a_i^2 z_i}$ of Problem
`\eqref{eq:discrete}` (`main.tex` line 127) and `\eqref{eq:convex}` (`main.tex` line 287). -/
noncomputable def discreteObj {n : ℕ} (a c z : Euc n) : ℝ :=
  ∑ i : Fin n, c i * z i - Real.sqrt (∑ i : Fin n, (a i) ^ 2 * z i)

lemma discreteObj_def {n : ℕ} (a c z : Euc n) :
    discreteObj a c z = ∑ i : Fin n, c i * z i - Real.sqrt (∑ i : Fin n, (a i) ^ 2 * z i) :=
  by rfl

/-- Explicit optimal continuous vector $\bm{x}^*(a, z)$ attaining the minimum in
`\eqref{eq:optDiagFixed}` for any binary $z \in \{0, 1\}^n$. -/
noncomputable def optContinuousVec {n : ℕ} (a z : Euc n) : Euc n :=
  let s := Real.sqrt (∑ i : Fin n, (a i) ^ 2 * z i)
  if s = 0 then 0 else WithLp.toLp 2 (fun i : Fin n ↦ -(a i * z i) / s)

lemma optContinuousVec_def {n : ℕ} (a z : Euc n) :
    optContinuousVec a z =
      let s := Real.sqrt (∑ i : Fin n, (a i) ^ 2 * z i)
      if s = 0 then 0 else WithLp.toLp 2 (fun i : Fin n ↦ -(a i * z i) / s) := by rfl

/-- Properties of `optContinuousVec a z` when $z \in Z \subseteq \{0, 1\}^n$: it is feasible for
`indicatorQuadSet Z` and achieves objective value `discreteObj a c z`. -/
theorem optContinuousVec_mem_and_obj_binary {n : ℕ} {Z : Set (Euc n)} (hZ : Z ⊆ binaryCube n)
    (a c : Euc n) {z : Euc n} (hz : z ∈ Z) :
    (optContinuousVec a z, z) ∈ indicatorQuadSet Z ∧
      linObj a c (optContinuousVec a z, z) = discreteObj a c z := by
  set Ssq := ∑ i : Fin n, (a i) ^ 2 * z i with hSsq_def
  have hSsq_nonneg : 0 ≤ Ssq :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (binary_coord_props (hZ hz) i).1
  set s := Real.sqrt Ssq with hs_def
  by_cases hs : s = 0
  · have hx : optContinuousVec a z = 0 := by
      rw [optContinuousVec, ← hSsq_def, ← hs_def, ite_eq_left hs]
    refine ⟨by simp [hx, hz], ?_⟩
    rw [hx, linObj_apply, inner_zero_right, zero_add, inner_eq_sum, discreteObj, ← hSsq_def,
      ← hs_def, hs, sub_zero]
  · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs)
    have hx_apply : ∀ i : Fin n, optContinuousVec a z i = -(a i * z i) / s := fun i ↦ by
      rw [optContinuousVec, ← hSsq_def, ← hs_def, ite_eq_right hs]
    have hsq_sum : ∑ i : Fin n, (optContinuousVec a z i) ^ 2 = 1 := by
      have h1 : ∀ i : Fin n, (optContinuousVec a z i) ^ 2 = ((a i) ^ 2 * z i) / s ^ 2 := by
        intro i
        rw [hx_apply i, div_pow, neg_sq, mul_pow, (binary_coord_props (hZ hz) i).2.2.2.1]
      simp_rw [h1, ← Finset.sum_div, ← hSsq_def]
      rw [hs_def, Real.sq_sqrt hSsq_nonneg, div_self (ne_of_gt (Real.sqrt_pos.mp hs_pos))]
    refine ⟨?_, ?_⟩
    · rw [mem_indicatorQuadSet_iff]
      refine ⟨hz, by rw [norm_sq_eq_sum, hsq_sum], fun i ↦ ?_⟩
      rw [hx_apply i]
      rcases mem_binaryCube_iff.mp (hZ hz) i with h | h <;> simp [h]
    · rw [linObj_apply, inner_eq_sum, inner_eq_sum, discreteObj]
      have hax : ∑ i : Fin n, a i * optContinuousVec a z i = -s := by
        have hterm : ∀ i : Fin n, a i * optContinuousVec a z i = -((a i) ^ 2 * z i) / s := by
          intro i
          rw [hx_apply i]
          ring
        simp_rw [hterm, neg_div, Finset.sum_neg_distrib, ← Finset.sum_div, ← hSsq_def]
        have hs2 : Ssq = s ^ 2 := by rw [hs_def, Real.sq_sqrt hSsq_nonneg]
        rw [hs2, sq, mul_div_cancel_right₀ s hs]
      rw [hax, ← hSsq_def, ← hs_def]
      ring

/-- Lower bound for any $(\bm{x}, \bm{z}) \in X(Z)$ ($Z \subseteq \{0, 1\}^n$):
$\bm{a}'\bm{x} + \bm{c}'\bm{z} \ge \mathrm{discreteObj}(\bm{a}, \bm{c}, \bm{z})$. -/
theorem discreteObj_le_linObj_of_mem_indicatorQuadSet {n : ℕ} {Z : Set (Euc n)}
    (hZ : Z ⊆ binaryCube n) (a c : Euc n) {x z : Euc n} (hxz : (x, z) ∈ indicatorQuadSet Z) :
    discreteObj a c z ≤ linObj a c (x, z) := by
  rcases mem_indicatorQuadSet_iff.mp hxz with ⟨hz, hnorm, hcomp⟩
  rw [linObj_apply, inner_eq_sum, inner_eq_sum, discreteObj]
  suffices hcs : -(Real.sqrt (∑ i : Fin n, (a i) ^ 2 * z i)) ≤ ∑ i : Fin n, a i * x i by linarith
  have hrewrite : ∑ i : Fin n, a i * x i = ∑ i : Fin n, (a i * Real.sqrt (z i)) * x i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases mem_binaryCube_iff.mp (hZ hz) i with hz0 | hz1
    · have hx0 : x i = 0 := by
        have hc := hcomp i
        rw [hz0] at hc
        linarith
      simp [hx0]
    · simp [hz1]
  rw [hrewrite]
  have habs : |∑ i : Fin n, (a i * Real.sqrt (z i)) * x i| ≤
      Real.sqrt (∑ i : Fin n, (a i) ^ 2 * z i) := by
    calc |∑ i : Fin n, (a i * Real.sqrt (z i)) * x i|
        ≤ ∑ i : Fin n, |(a i * Real.sqrt (z i)) * x i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |a i * Real.sqrt (z i)| * |x i| := by simp_rw [abs_mul]
      _ ≤ Real.sqrt (∑ i : Fin n, |a i * Real.sqrt (z i)| ^ 2) *
            Real.sqrt (∑ i : Fin n, |x i| ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
      _ = Real.sqrt (∑ i : Fin n, (a i) ^ 2 * z i) * Real.sqrt (∑ i : Fin n, (x i) ^ 2) := by
          congr 2
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [sq_abs, mul_pow, Real.sq_sqrt (binary_coord_props (hZ hz) i).1]
          · refine Finset.sum_congr rfl fun i _ ↦ sq_abs (x i)
      _ ≤ Real.sqrt (∑ i : Fin n, (a i) ^ 2 * z i) * 1 := by
          gcongr
          rw [← norm_sq_eq_sum]
          exact Real.sqrt_le_one.mpr hnorm
      _ = Real.sqrt (∑ i : Fin n, (a i) ^ 2 * z i) := mul_one _
  exact neg_le_of_abs_le habs

/-- Fixed-$\bm{z}$ continuous subproblem `\eqref{eq:optDiagFixed}` (`main.tex` lines 109–122):
for any fixed $\bm{z} \in Z \subseteq \{0, 1\}^n$, the minimum of $\bm{a}'\bm{x} + \bm{c}'\bm{z}$
over $\{\bm{x} : (\bm{x}, \bm{z}) \in X(Z)\}$ is attained and equals `discreteObj a c z`. -/
theorem isLeast_linObj_fiber {n : ℕ} {Z : Set (Euc n)} (hZ : Z ⊆ binaryCube n)
    (a c : Euc n) {z : Euc n} (hz : z ∈ Z) :
    IsLeast ((fun x : Euc n ↦ linObj a c (x, z)) '' {x : Euc n | (x, z) ∈ indicatorQuadSet Z})
      (discreteObj a c z) := by
  refine ⟨⟨optContinuousVec a z, (optContinuousVec_mem_and_obj_binary hZ a c hz).1,
    (optContinuousVec_mem_and_obj_binary hZ a c hz).2⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact discreteObj_le_linObj_of_mem_indicatorQuadSet hZ a c hx

/-- Equivalence of Problem `\eqref{eq:optDiag}` and Problem `\eqref{eq:discrete}` (`main.tex`
lines 125–128): $v$ is the minimum objective value of `\eqref{eq:optDiag}` over $X(Z)$ if and only
if $v$ is the minimum objective value of `\eqref{eq:discrete}` over $Z$. -/
theorem isLeast_linObj_indicatorQuadSet_iff {n : ℕ} {Z : Set (Euc n)} (hZ : Z ⊆ binaryCube n)
    (a c : Euc n) (v : ℝ) :
    IsLeast (linObj a c '' indicatorQuadSet Z) v ↔ IsLeast (discreteObj a c '' Z) v := by
  constructor
  · rintro ⟨⟨⟨x, z⟩, hxz, rfl⟩, hlb⟩
    have hz : z ∈ Z := (mem_indicatorQuadSet_iff.mp hxz).1
    have hle1 : discreteObj a c z ≤ linObj a c (x, z) :=
      discreteObj_le_linObj_of_mem_indicatorQuadSet hZ a c hxz
    have hle2 : linObj a c (x, z) ≤ discreteObj a c z :=
      hlb ⟨(optContinuousVec a z, z), (optContinuousVec_mem_and_obj_binary hZ a c hz).1,
        (optContinuousVec_mem_and_obj_binary hZ a c hz).2⟩
    have heq : linObj a c (x, z) = discreteObj a c z := le_antisymm hle2 hle1
    refine ⟨⟨z, hz, heq.symm⟩, ?_⟩
    rintro _ ⟨z', hz', rfl⟩
    exact hlb ⟨(optContinuousVec a z', z'), (optContinuousVec_mem_and_obj_binary hZ a c hz').1,
      (optContinuousVec_mem_and_obj_binary hZ a c hz').2⟩
  · rintro ⟨⟨z, hz, rfl⟩, hlb⟩
    refine ⟨⟨(optContinuousVec a z, z), (optContinuousVec_mem_and_obj_binary hZ a c hz).1,
      (optContinuousVec_mem_and_obj_binary hZ a c hz).2⟩, ?_⟩
    rintro _ ⟨⟨x', z'⟩, hxz', rfl⟩
    exact (hlb ⟨z', (mem_indicatorQuadSet_iff.mp hxz').1, rfl⟩).trans
      (discreteObj_le_linObj_of_mem_indicatorQuadSet hZ a c hxz')

/-- Lower bound `\eqref{eq:optIneq}` (`main.tex` lines 191–193 and 285): whenever
$\sum_{i=1}^n |a_i x_i| \le \sqrt{\sum_{i=1}^n a_i^2 z_i}$, one has
$\mathrm{discreteObj}(\bm{a}, \bm{c}, \bm{z}) \le \bm{a}'\bm{x} + \bm{c}'\bm{z}$. -/
theorem discreteObj_le_linObj_of_abs_sum_le {n : ℕ} (a c : Euc n) {x z : Euc n}
    (hle : ∑ i : Fin n, |a i * x i| ≤ Real.sqrt (∑ i : Fin n, (a i) ^ 2 * z i)) :
    discreteObj a c z ≤ linObj a c (x, z) := by
  rw [linObj_apply, inner_eq_sum, inner_eq_sum, discreteObj]
  have hneg : -(∑ i : Fin n, |a i * x i|) ≤ ∑ i : Fin n, a i * x i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ ↦ neg_abs_le (a i * x i)
  linarith

/-- Optimal continuous vector for $P_0(\bm{a})$ and $C(\bm{a})$ at any $z \in [0, 1]^n$
(`main.tex` lines 194–195 and 285). -/
noncomputable def optPolyVec {n : ℕ} (a z : Euc n) : Euc n :=
  let s := Real.sqrt (∑ i : Fin n, (a i) ^ 2 * z i)
  if h : ∃ i : Fin n, a i ≠ 0 ∧ 0 < z i then
    let i0 := Classical.choose h
    WithLp.toLp 2 (fun i : Fin n ↦ if i = i0 then -(s / a i0) else 0)
  else
    0

/-- For any $z \in [0, 1]^n$, `optPolyVec a z` satisfies equality in `\eqref{eq:optIneq}`:
$\sum_{i=1}^n |a_i (\mathrm{optPolyVec}\,a\,z)_i| \le \sqrt{\sum_{i=1}^n a_i^2 z_i}$ and
$\mathrm{linObj}\,a\,c\,(\mathrm{optPolyVec}\,a\,z, z) = \mathrm{discreteObj}\,a\,c\,z$. -/
theorem optPolyVec_abs_sum_and_obj {n : ℕ} (a c : Euc n) {z : Euc n} (hz : z ∈ unitCube n) :
    ∑ i : Fin n, |a i * optPolyVec a z i| ≤ Real.sqrt (∑ i : Fin n, (a i) ^ 2 * z i) ∧
      linObj a c (optPolyVec a z, z) = discreteObj a c z := by
  classical
  set s := Real.sqrt (∑ i : Fin n, (a i) ^ 2 * z i) with hs_def
  by_cases h : ∃ i : Fin n, a i ≠ 0 ∧ 0 < z i
  · set i0 := Classical.choose h with hi0_def
    have hi0 : a i0 ≠ 0 ∧ 0 < z i0 := Classical.choose_spec h
    have hx_apply : ∀ i : Fin n,
        optPolyVec a z i = if i = i0 then -(s / a i0) else 0 := fun i ↦ by
      simp [optPolyVec, h, ← hs_def, ← hi0_def]
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    refine ⟨?_, ?_⟩
    · have hsum : ∑ i : Fin n, |a i * optPolyVec a z i| = s := by
        have hterm : ∀ i : Fin n, |a i * optPolyVec a z i| = if i = i0 then s else 0 := by
          intro i
          rw [hx_apply i]
          by_cases hi : i = i0
          · subst hi
            simp only [↓reduceIte, mul_neg, abs_neg]
            rw [mul_div_cancel₀ _ hi0.1, abs_of_nonneg hs_nonneg]
          · simp [hi]
        simp_rw [hterm]
        simp
      exact hsum.le
    · rw [linObj_apply, inner_eq_sum, inner_eq_sum, discreteObj, ← hs_def]
      have hax : ∑ i : Fin n, a i * optPolyVec a z i = -s := by
        have hterm : ∀ i : Fin n, a i * optPolyVec a z i = if i = i0 then -s else 0 := by
          intro i
          rw [hx_apply i]
          by_cases hi : i = i0
          · subst hi
            simp only [↓reduceIte, mul_neg]
            rw [mul_div_cancel₀ _ hi0.1]
          · simp [hi]
        simp_rw [hterm]
        simp
      linarith
  · have hx : optPolyVec a z = 0 := by simp [optPolyVec, h]
    have hsum_zero : ∑ i : Fin n, (a i) ^ 2 * z i = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hai : a i = 0
      · simp [hai]
      · have hzi_le : z i ≤ 0 := by
          by_contra hpos
          exact h ⟨i, hai, lt_of_not_ge hpos⟩
        have hzi0 : z i = 0 := le_antisymm hzi_le ((mem_unitCube_iff.mp hz) i).1
        simp [hzi0]
    refine ⟨?_, ?_⟩
    · simp only [hx, PiLp.zero_apply, mul_zero, abs_zero, Finset.sum_const_zero]
      positivity
    · rw [hx, linObj_apply, inner_zero_right, zero_add, inner_eq_sum, discreteObj, hsum_zero,
        Real.sqrt_zero, sub_zero]

/-! ### Section 1 application reformulations -/

/-- Ellipsoidal scaling (`main.tex` line 38): for $b > 0$ and $d_i \ne 0$, the separable quadratic
system $\sum_{i=1}^n (d_i x_i)^2 \le b$, $\bm{x} \circ (\mathbf{e} - \bm{z}) = 0$, $\bm{z} \in Z$ is
equivalent to $(\bar{\bm{x}}, \bm{z}) \in X(Z)$ under $\bar x_i = (d_i / \sqrt{b}) x_i$. -/
theorem ellipsoidScale_mem_indicatorQuadSet_iff {n : ℕ} {Z : Set (Euc n)} {d x z : Euc n}
    {b : ℝ} (hb : 0 < b) (hd : ∀ i : Fin n, d i ≠ 0) :
    (WithLp.toLp 2 (fun i : Fin n ↦ (d i / Real.sqrt b) * x i), z) ∈ indicatorQuadSet Z ↔
      z ∈ Z ∧ ∑ i : Fin n, (d i * x i) ^ 2 ≤ b ∧ hadamardProd x (onesVec n - z) = 0 := by
  have hsb : Real.sqrt b ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hb)
  rw [mem_indicatorQuadSet_iff, norm_sq_eq_sum, hadamardProd_eq_zero_iff]
  have hsum : (∑ i : Fin n, ((d i / Real.sqrt b) * x i) ^ 2) =
      (∑ i : Fin n, (d i * x i) ^ 2) / b := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : ((d i / Real.sqrt b) * x i) ^ 2 = (d i * x i) ^ 2 / (Real.sqrt b) ^ 2 := by ring
    rw [h1, Real.sq_sqrt hb.le]
  rw [hsum, div_le_one hb]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have hnz : d i / Real.sqrt b ≠ 0 := div_ne_zero (hd i) hsb
  constructor
  · intro h
    have h' : (d i / Real.sqrt b) * (x i * (1 - z i)) = 0 := by
      simpa [mul_assoc] using h
    have h0 : x i * (1 - z i) = 0 := (mul_eq_zero.mp h').resolve_left hnz
    simpa [onesVec_apply] using h0
  · intro h
    have h1 : x i * (1 - z i) = 0 := by simpa [onesVec_apply] using h
    have h' : (d i / Real.sqrt b) * (x i * (1 - z i)) = 0 := by rw [h1, mul_zero]
    simpa [mul_assoc] using h'

/-- Feasible region of the Sparse PCA formulation (`main.tex` `\eqref{eq:sparsePCA_constr}`,
lines 48–54), shown to equal `indicatorQuadSet (cardLeBinarySet n k)`. -/
def sparsePCAFeasibleSet (n k : ℕ) : Set (Euc n × Euc n) :=
  {p | p.2 ∈ binaryCube n ∧ ‖p.1‖ ^ 2 ≤ 1 ∧ ∑ i : Fin n, |p.2 i| ≤ (k : ℝ) ∧
    hadamardProd p.1 (onesVec n - p.2) = 0}

lemma sparsePCAFeasibleSet_def (n k : ℕ) :
    sparsePCAFeasibleSet n k =
      {p : Euc n × Euc n | p.2 ∈ binaryCube n ∧ ‖p.1‖ ^ 2 ≤ 1 ∧
        ∑ i : Fin n, |p.2 i| ≤ (k : ℝ) ∧ hadamardProd p.1 (onesVec n - p.2) = 0} := by rfl

/-- Exact identification of the Sparse PCA constraint region `\eqref{eq:sparsePCA_constr}` with
`indicatorQuadSet (cardLeBinarySet n k)` (`main.tex` line 54). -/
@[simp]
theorem sparsePCAFeasibleSet_eq_indicatorQuadSet (n k : ℕ) :
    sparsePCAFeasibleSet n k = indicatorQuadSet (cardLeBinarySet n k) := by
  ext ⟨x, z⟩
  simp [sparsePCAFeasibleSet, mem_indicatorQuadSet_iff, mem_cardLeBinarySet_iff,
    hadamardProd_eq_zero_iff, onesVec_apply, and_left_comm, and_assoc]

/-- Non-separable convex quadratic indicator system `\eqref{eq:quadConstr}` (`main.tex` line 57):
$\bm{y}' \bm{\Sigma} \bm{y} \le b$, $\bm{y} \circ (\mathbf{e} - \bm{z}) = 0$, $\bm{z} \in Z$. -/
def quadIndicatorSet {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ) (b : ℝ) (Z : Set (Euc n)) :
    Set (Euc n × Euc n) :=
  {p | p.2 ∈ Z ∧ dotProduct p.1.ofLp (Sigma.mulVec p.1.ofLp) ≤ b ∧
    hadamardProd p.1 (onesVec n - p.2) = 0}

lemma quadIndicatorSet_def {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ) (b : ℝ) (Z : Set (Euc n)) :
    quadIndicatorSet Sigma b Z =
      {p : Euc n × Euc n | p.2 ∈ Z ∧ dotProduct p.1.ofLp (Sigma.mulVec p.1.ofLp) ≤ b ∧
        hadamardProd p.1 (onesVec n - p.2) = 0} := by rfl

@[simp, grind =]
lemma mem_quadIndicatorSet_iff {n : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ} {b : ℝ}
    {Z : Set (Euc n)} {y z : Euc n} :
    (y, z) ∈ quadIndicatorSet Sigma b Z ↔
      z ∈ Z ∧ dotProduct y.ofLp (Sigma.mulVec y.ofLp) ≤ b ∧
        hadamardProd y (onesVec n - z) = 0 := by rfl

/-- Lifted separable-indicator + SOCP system `\eqref{eq:quadReformulation}` (`main.tex` lines
60–62) associated with a decomposition $\bm{\Sigma} = \mathrm{diag}(\bm{d}) + \bm{R}$. -/
def quadConicLiftSet {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (b : ℝ)
    (Z : Set (Euc n)) : Set (Euc n × Euc n × ℝ × Euc n × ℝ) :=
  {q | let y := q.1; let z := q.2.1; let x0 := q.2.2.1; let x := q.2.2.2.1; let z0 := q.2.2.2.2
    x0 ^ 2 + ∑ i : Fin n, (x i) ^ 2 ≤ 1 ∧
    hadamardProd x (onesVec n - z) = 0 ∧ x0 * (1 - z0) = 0 ∧ z ∈ Z ∧
    z0 = 1 ∧ Real.sqrt (dotProduct y.ofLp (R.mulVec y.ofLp) / b) ≤ x0 ∧
    ∀ i : Fin n, Real.sqrt (d i / b) * |y i| ≤ x i}

lemma quadConicLiftSet_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (b : ℝ)
    (Z : Set (Euc n)) :
    quadConicLiftSet R d b Z =
      {q : Euc n × Euc n × ℝ × Euc n × ℝ |
        q.2.2.1 ^ 2 + ∑ i : Fin n, (q.2.2.2.1 i) ^ 2 ≤ 1 ∧
        hadamardProd q.2.2.2.1 (onesVec n - q.2.1) = 0 ∧
        q.2.2.1 * (1 - q.2.2.2.2) = 0 ∧ q.2.1 ∈ Z ∧ q.2.2.2.2 = 1 ∧
        Real.sqrt (dotProduct q.1.ofLp (R.mulVec q.1.ofLp) / b) ≤ q.2.2.1 ∧
        ∀ i : Fin n, Real.sqrt (d i / b) * |q.1 i| ≤ q.2.2.2.1 i} := by rfl

@[simp, grind =]
lemma mem_quadConicLiftSet_iff {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} {b : ℝ}
    {Z : Set (Euc n)} {y z : Euc n} {x0 : ℝ} {x : Euc n} {z0 : ℝ} :
    (y, z, x0, x, z0) ∈ quadConicLiftSet R d b Z ↔
      x0 ^ 2 + ∑ i : Fin n, (x i) ^ 2 ≤ 1 ∧
      hadamardProd x (onesVec n - z) = 0 ∧ x0 * (1 - z0) = 0 ∧ z ∈ Z ∧
      z0 = 1 ∧ Real.sqrt (dotProduct y.ofLp (R.mulVec y.ofLp) / b) ≤ x0 ∧
      ∀ i : Fin n, Real.sqrt (d i / b) * |y i| ≤ x i := by rfl

/-- Exact projection equivalence between `\eqref{eq:quadConstr}` and `\eqref{eq:quadReformulation}`
(`main.tex` lines 58–64): when $\bm{R} \succeq 0$, $d_i > 0$, $b > 0$, and $Z \subseteq \{0,1\}^n$,
$(\bm{y}, \bm{z})$ satisfies `\eqref{eq:quadConstr}` for $\bm{\Sigma} = \mathrm{diag}(\bm{d}) +
\bm{R}$ if and only if it lifts to `\eqref{eq:quadReformulation}`. -/
theorem mem_quadIndicatorSet_iff_exists_quadConicLiftSet {n : ℕ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosSemidef) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    {b : ℝ} (hb : 0 < b) {Z : Set (Euc n)} (hZ : Z ⊆ binaryCube n) (y z : Euc n) :
    (y, z) ∈ quadIndicatorSet (Matrix.diagonal d + R) b Z ↔
      ∃ (x0 : ℝ) (x : Euc n) (z0 : ℝ), (y, z, x0, x, z0) ∈ quadConicLiftSet R d b Z := by
  have hRy_nonneg : 0 ≤ dotProduct y.ofLp (R.mulVec y.ofLp) := by
    simpa using hR.dotProduct_mulVec_nonneg y.ofLp
  have hdecomp : dotProduct y.ofLp ((Matrix.diagonal d + R).mulVec y.ofLp) =
      (∑ i : Fin n, d i * (y i) ^ 2) + dotProduct y.ofLp (R.mulVec y.ofLp) := by
    rw [Matrix.add_mulVec, dotProduct_add]
    congr 1
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change y i * (d i * y i) = d i * (y i) ^ 2
    ring
  constructor
  · rw [mem_quadIndicatorSet_iff]
    rintro ⟨hz, hquad, hcomp⟩
    let x0 : ℝ := Real.sqrt (dotProduct y.ofLp (R.mulVec y.ofLp) / b)
    let x : Euc n := WithLp.toLp 2 (fun i : Fin n ↦ Real.sqrt (d i / b) * |y i|)
    refine ⟨x0, x, 1, ?_⟩
    rw [mem_quadConicLiftSet_iff]
    refine ⟨?_, ?_, by simp, hz, rfl, le_rfl, fun _ ↦ le_rfl⟩
    · have hx0_sq : x0 ^ 2 = dotProduct y.ofLp (R.mulVec y.ofLp) / b :=
        Real.sq_sqrt (div_nonneg hRy_nonneg hb.le)
      have hx_sq : ∑ i : Fin n, (x i) ^ 2 = (∑ i : Fin n, d i * (y i) ^ 2) / b := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change (Real.sqrt (d i / b) * |y i|) ^ 2 = d i * (y i) ^ 2 / b
        rw [mul_pow, Real.sq_sqrt (div_nonneg (hd i).le hb.le), sq_abs, div_mul_eq_mul_div]
      rw [hx0_sq, hx_sq, ← add_div, div_le_one hb]
      linarith [hdecomp]
    · rw [hadamardProd_eq_zero_iff] at hcomp ⊢
      intro i
      change (Real.sqrt (d i / b) * |y i|) * (onesVec n - z) i = 0
      rcases mem_binaryCube_iff.mp (hZ hz) i with hz0 | hz1
      · have hy0 : y i = 0 := by
          have hc : y i * (1 - z i) = 0 := by simpa [onesVec_apply] using hcomp i
          rw [hz0] at hc
          linarith
        simp [hy0]
      · simp [onesVec_apply, hz1]
  · rintro ⟨x0, x, z0, hmem⟩
    rw [mem_quadConicLiftSet_iff] at hmem
    rcases hmem with ⟨hsum, hcomp_x, -, hz, rfl, hx0_le, hx_le⟩
    rw [mem_quadIndicatorSet_iff]
    refine ⟨hz, ?_, ?_⟩
    · have hx0_sq : dotProduct y.ofLp (R.mulVec y.ofLp) / b ≤ x0 ^ 2 := by
        have h1 := mul_self_le_mul_self (Real.sqrt_nonneg _) hx0_le
        rwa [← sq, ← sq, Real.sq_sqrt (div_nonneg hRy_nonneg hb.le)] at h1
      have hx_sq : ∀ i : Fin n, d i * (y i) ^ 2 / b ≤ (x i) ^ 2 := fun i ↦ by
        have hnn : 0 ≤ Real.sqrt (d i / b) * |y i| := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
        have h1 := mul_self_le_mul_self hnn (hx_le i)
        rw [← sq, ← sq, mul_pow, Real.sq_sqrt (div_nonneg (hd i).le hb.le), sq_abs,
          div_mul_eq_mul_div] at h1
        exact h1
      have htot : (dotProduct y.ofLp (R.mulVec y.ofLp) + ∑ i : Fin n, d i * (y i) ^ 2) / b ≤ 1 := by
        rw [add_div, Finset.sum_div]
        exact (add_le_add hx0_sq (Finset.sum_le_sum fun i _ ↦ hx_sq i)).trans hsum
      have hle := (div_le_one hb).mp htot
      linarith [hdecomp]
    · rw [hadamardProd_eq_zero_iff] at hcomp_x ⊢
      intro i
      rcases mem_binaryCube_iff.mp (hZ hz) i with hz0 | hz1
      · have hxi0 : x i = 0 := by
          have hc : x i * (1 - z i) = 0 := by simpa [onesVec_apply] using hcomp_x i
          rw [hz0] at hc
          linarith
        have hle0 : Real.sqrt (d i / b) * |y i| ≤ 0 := hxi0 ▸ hx_le i
        have hspos : 0 < Real.sqrt (d i / b) := Real.sqrt_pos.mpr (div_pos (hd i) hb)
        have habs0 : |y i| ≤ 0 := nonpos_of_mul_nonpos_right hle0 hspos
        have hy0 : y i = 0 := abs_nonpos_iff.mp habs0
        simp [hy0]
      · simp [onesVec_apply, hz1]

end Papers.arxiv_2209_01433
