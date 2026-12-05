module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Ghodousian, Sara Zal, "Comparison of
   solutions resulted from direct problems formulated as FRE", arXiv:2207.12183,
   https://arxiv.org/abs/2207.12183. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ManyValued.UnitCopula
public import Papers.arxiv_2207_12183.DirectProblem

/-!
# Comparison Bounds, Convex Max-Drastic Interpolation, and Impossibility Regimes for Direct FRE

This module formalizes Section 3 of Ghodousian and Zal (2022), comparing direct solutions of fuzzy
relational equations $x \circ A = b$ against the similarity-difference benchmark
$b_j = \max_i (1 - |x_i - a_{ij}|)$ on the unit interval $[0, 1]$. It establishes upper bounds for
arbitrary $\max$-$T$ compositions, necessary and sufficient conditions for $\max$-$\min$ exactness,
pairwise drastic-vs-similarity inequalities, two-support bracketing between $\max$-$\min$ and
drastic-$\min$, the repaired convex combination aggregation between $\max$ and $S_{\mathrm{D}}$
with exact column interpolation, single-support $(S, T)$ upper bounds, strict under-approximation
impossibility conditions, and concrete intended-domain witnesses.

## Main declarations

- `Papers.arxiv_2207_12183.freMaxCol_godel_le_diffMaxCol`,
  `Papers.arxiv_2207_12183.lemma1_freMaxCol_le`,
  `Papers.arxiv_2207_12183.freMaxCol_godel_lt_diffMaxCol_of_forall_max_lt_one`,
  `Papers.arxiv_2207_12183.corollary1_freMaxCol_lt_of_gt`: upper bounds of $\max$-$T$ direct
  compositions by $\max$-$\min$ and by the similarity-difference vector, together with strict gap
  conditions.
- `Papers.arxiv_2207_12183.lemma2_partA_eq_of_max_eq_one`,
  `Papers.arxiv_2207_12183.exists_max_eq_one_of_freMaxCol_godel_eq_diffMaxCol`,
  `Papers.arxiv_2207_12183.lemma2_partB_exists_max_eq_one`,
  `Papers.arxiv_2207_12183.freMaxSolve_godel_ne_diffMaxSolve_of_exists_forall_max_lt_one`:
  sufficient and necessary conditions for exact equality between $\max$-$\min$ and
  similarity-difference solutions.
- `Papers.arxiv_2207_12183.lemma3_partA_drastic_le_max`,
  `Papers.arxiv_2207_12183.lemma3_partB_max_le_drastic`,
  `Papers.arxiv_2207_12183.diffMaxCol_le_freCol_drastic_of_two_ne_zero`,
  `Papers.arxiv_2207_12183.theorem1_freMaxCol_le_diffMaxCol_le_drastic`: pairwise and columnwise
  bracketing between $\max$-$\min$ and drastic-$\min$ compositions.
- `Papers.arxiv_2207_12183.convexMaxDrastic`, `Papers.arxiv_2207_12183.convexMaxDrasticAgg`,
  `Papers.arxiv_2207_12183.interpWeight`, `Papers.arxiv_2207_12183.interpWeightCol`,
  `Papers.arxiv_2207_12183.repaired_theorem2_exact_interpolation`,
  `Papers.arxiv_2207_12183.exists_convexMaxDrasticAgg_eq_diffMaxCol`,
  `Papers.arxiv_2207_12183.eq_interpWeightCol_of_convexMaxDrasticAgg_eq`,
  `Papers.arxiv_2207_12183.not_isSNorm_convexMaxDrastic`: convex combination of $\max$ and
  $S_{\mathrm{D}}$, its dual semi-copula and $n$-ary aggregation laws, failure of associativity for
  $\lambda \in (0, 1)$, and exact (unique when $\max_i \min < 1$) column interpolation.
- `Papers.arxiv_2207_12183.theorem3_freCol_le_diffMaxCol`,
  `Papers.arxiv_2207_12183.theorem3_optimal_drastic_godel`,
  `Papers.arxiv_2207_12183.freCol_lt_diffMaxCol_of_exists_max_lt_one_of_min_eq_zero`,
  `Papers.arxiv_2207_12183.corollary2_freCol_lt_diffMaxCol`: general $(S, T)$ upper bounds under at
  most one nonzero $\min$ entry per column, optimality of $(S_{\mathrm{D}}, \min)$, strict
  impossibility when all $\min$ entries vanish while some $\max$ entry is $< 1$, and Section 3
  summary regimes.

## Source correspondence

All references refer to Section 3 of `main.tex` (`arXiv:2207.12183`):

- **Lemma 1**: `Papers.arxiv_2207_12183.lemma1_freMaxCol_le`,
  `Papers.arxiv_2207_12183.freMaxCol_godel_le_diffMaxCol`.
- **Corollary 1**: `Papers.arxiv_2207_12183.corollary1_freMaxCol_lt_of_gt`,
  `Papers.arxiv_2207_12183.freMaxCol_godel_lt_diffMaxCol_of_forall_max_lt_one`.
- **Lemma 2(a) & (b)**: `Papers.arxiv_2207_12183.lemma2_partA_eq_of_max_eq_one`,
  `Papers.arxiv_2207_12183.lemma2_partB_exists_max_eq_one`,
  `Papers.arxiv_2207_12183.exists_max_eq_one_of_freMaxCol_godel_eq_diffMaxCol`,
  `Papers.arxiv_2207_12183.freMaxSolve_godel_ne_diffMaxSolve_of_exists_forall_max_lt_one`.
- **Lemma 3(a) & (b)**: `Papers.arxiv_2207_12183.lemma3_partA_drastic_le_max`,
  `Papers.arxiv_2207_12183.lemma3_partB_max_le_drastic`.
- **Theorem 1**: `Papers.arxiv_2207_12183.theorem1_freMaxCol_le_diffMaxCol_le_drastic`,
  `Papers.arxiv_2207_12183.diffMaxCol_le_freCol_drastic_of_two_ne_zero`.
- **Theorem 2 (repaired)**: `Papers.arxiv_2207_12183.convexMaxDrastic`,
  `Papers.arxiv_2207_12183.convexMaxDrasticAgg`, `Papers.arxiv_2207_12183.interpWeight`,
  `Papers.arxiv_2207_12183.interpWeightCol`,
  `Papers.arxiv_2207_12183.repaired_theorem2_exact_interpolation`,
  `Papers.arxiv_2207_12183.exists_convexMaxDrasticAgg_eq_diffMaxCol`,
  `Papers.arxiv_2207_12183.eq_interpWeightCol_of_convexMaxDrasticAgg_eq`,
  `Papers.arxiv_2207_12183.not_isSNorm_convexMaxDrastic`.
- **Theorem 3**: `Papers.arxiv_2207_12183.theorem3_freCol_le_diffMaxCol`,
  `Papers.arxiv_2207_12183.theorem3_optimal_drastic_godel`.
- **Corollary 2**: `Papers.arxiv_2207_12183.corollary2_freCol_lt_diffMaxCol`,
  `Papers.arxiv_2207_12183.freCol_lt_diffMaxCol_of_exists_max_lt_one_of_min_eq_zero`.
- **Section 3 summary classification**:
  `Papers.arxiv_2207_12183.freMaxSolve_godel_eq_diffMaxSolve_of_max_eq_one`,
  `Papers.arxiv_2207_12183.repaired_theorem2_solve_eq_diffMaxSolve`,
  `Papers.arxiv_2207_12183.freMaxSolve_lt_diffMaxSolve_of_forall_gt`,
  `Papers.arxiv_2207_12183.freSolve_lt_diffMaxSolve_of_forall_max_lt_one_of_min_eq_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2207_12183

open unitInterval

section Lemma1AndCorollary1

private lemma coe_max_eq (u v : unitInterval) :
    ((max u v : unitInterval) : ℝ) = max (u : ℝ) (v : ℝ) := by
  rcases le_total u v with huv | hvu
  · rw [max_eq_right huv, max_eq_right (Subtype.coe_le_coe.mpr huv)]
  · rw [max_eq_left hvu, max_eq_left (Subtype.coe_le_coe.mpr hvu)]

private lemma coe_min_eq (u v : unitInterval) :
    ((min u v : unitInterval) : ℝ) = min (u : ℝ) (v : ℝ) := by
  rcases le_total u v with huv | hvu
  · rw [min_eq_left huv, min_eq_left (Subtype.coe_le_coe.mpr huv)]
  · rw [min_eq_right hvu, min_eq_right (Subtype.coe_le_coe.mpr hvu)]

/-- Columnwise domination of the $\max$-$\min$ (Gödel) direct composition by the
similarity-difference vector $\max_i (1 - |x_i - a_{ij}|)$. -/
theorem freMaxCol_godel_le_diffMaxCol {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m) :
    freMaxCol TNorm.godel x A j ≤ diffMaxCol x A j := by
  rw [freMaxCol_apply, diffMaxCol_apply]
  refine Finset.sup_mono_fun fun i _ ↦ ?_
  rw [TNorm.godel_apply]
  exact min_le_lukasiewiczBiResid (x i) (A i j)

/-- For any triangular norm $T$, the $\max$-$T$ direct composition is bounded above by the
$\max$-$\min$ direct composition, which in turn is bounded above by the similarity-difference
composition. -/
theorem lemma1_freMaxCol_le (T : TNorm) {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m) :
    freMaxCol T x A j ≤ freMaxCol TNorm.godel x A j ∧
      freMaxCol TNorm.godel x A j ≤ diffMaxCol x A j :=
  ⟨freMaxCol_le_freMaxCol_godel T x A j, freMaxCol_godel_le_diffMaxCol x A j⟩

/-- On a nonempty row index set `Fin n`, if $\max(x_i, a_{ij_0}) < 1$ for every row $i$, then the
$\max$-$\min$ direct composition at column $j_0$ is strictly less than the similarity-difference
value at column $j_0$. -/
theorem freMaxCol_godel_lt_diffMaxCol_of_forall_max_lt_one {n m : ℕ} [NeZero n]
    (x : Fin n → unitInterval) (A : Matrix (Fin n) (Fin m) unitInterval) (j₀ : Fin m)
    (hmax : ∀ i : Fin n, max (x i) (A i j₀) < 1) :
    freMaxCol TNorm.godel x A j₀ < diffMaxCol x A j₀ := by
  rw [freMaxCol_apply]
  have hlt_pt : ∀ i : Fin n, TNorm.godel (x i) (A i j₀) < diffMaxCol x A j₀ := fun i ↦ by
    rw [TNorm.godel_apply]
    refine (min_lt_lukasiewiczBiResid_iff_max_lt_one.mpr (hmax i)).trans_le ?_
    rw [diffMaxCol_apply]
    exact Finset.le_sup (f := fun k ↦ lukasiewiczBiResid (x k) (A k j₀)) (Finset.mem_univ i)
  have hpos : (⊥ : unitInterval) < diffMaxCol x A j₀ :=
    (bot_le : (⊥ : unitInterval) ≤ TNorm.godel (x 0) (A 0 j₀)).trans_lt (hlt_pt 0)
  exact (Finset.sup_lt_iff hpos).mpr fun i _ ↦ hlt_pt i

/-- Under the strict inequality $\min(x_i, a_{ij_0}) > 2\max(x_i, a_{ij_0}) - 1$ for every row
$i$ (with $n \neq 0$), every $\max$-$T$ direct composition at column $j_0$ is bounded above by the
$\max$-$\min$ value, which is strictly below the similarity-difference value. -/
theorem corollary1_freMaxCol_lt_of_gt (T : TNorm) {n m : ℕ} [NeZero n]
    (x : Fin n → unitInterval) (A : Matrix (Fin n) (Fin m) unitInterval) (j₀ : Fin m)
    (h : ∀ i : Fin n, 2 * (max (x i) (A i j₀) : ℝ) - 1 < (min (x i) (A i j₀) : ℝ)) :
    freMaxCol T x A j₀ ≤ freMaxCol TNorm.godel x A j₀ ∧
      freMaxCol TNorm.godel x A j₀ < diffMaxCol x A j₀ := by
  have hmax : ∀ i : Fin n, max (x i) (A i j₀) < 1 := fun i ↦ by
    have hi := h i
    have hle : (min (x i) (A i j₀) : ℝ) ≤ (max (x i) (A i j₀) : ℝ) := by
      rw [← coe_min_eq, ← coe_max_eq, Subtype.coe_le_coe]
      exact min_le_max
    rw [← Subtype.coe_lt_coe, coe_max_eq, Set.Icc.coe_one]
    linarith
  exact ⟨freMaxCol_le_freMaxCol_godel T x A j₀,
    freMaxCol_godel_lt_diffMaxCol_of_forall_max_lt_one x A j₀ hmax⟩

end Lemma1AndCorollary1

section Lemma2

/-- Sufficient condition for exactness of $\max$-$\min$ composition: if $\max(x_i, a_{ij}) = 1$
for all $i, j$, then `freMaxCol TNorm.godel x A j = diffMaxCol x A j` for every column $j$. -/
theorem lemma2_partA_eq_of_max_eq_one {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) (h : ∀ i : Fin n, ∀ j : Fin m, max (x i) (A i j) = 1)
    (j : Fin m) :
    freMaxCol TNorm.godel x A j = diffMaxCol x A j := by
  rw [freMaxCol_apply, diffMaxCol_apply]
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  rw [TNorm.godel_apply]
  exact min_eq_lukasiewiczBiResid_iff_max_eq_one.mpr (h i j)

/-- Single-column necessary condition for exactness of $\max$-$\min$ composition on a nonempty row
index set: if `freMaxCol TNorm.godel x A j = diffMaxCol x A j`, then some row $i$ satisfies
$\max(x_i, a_{ij}) = 1$. -/
theorem exists_max_eq_one_of_freMaxCol_godel_eq_diffMaxCol {n m : ℕ} [NeZero n]
    (x : Fin n → unitInterval) (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m)
    (heq : freMaxCol TNorm.godel x A j = diffMaxCol x A j) :
    ∃ i : Fin n, max (x i) (A i j) = 1 := by
  by_contra hall
  push Not at hall
  have hlt : ∀ i : Fin n, max (x i) (A i j) < 1 := fun i ↦
    lt_of_le_of_ne (unitInterval.le_one _) (hall i)
  exact (freMaxCol_godel_lt_diffMaxCol_of_forall_max_lt_one x A j hlt).ne heq

/-- Necessary condition across all columns for exactness of $\max$-$\min$ composition on a nonempty
row index set: equality for all $j$ implies each column $j$ has a row $i$ with
$\max(x_i, a_{ij}) = 1$. -/
theorem lemma2_partB_exists_max_eq_one {n m : ℕ} [NeZero n] (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval)
    (heq : ∀ j : Fin m, freMaxCol TNorm.godel x A j = diffMaxCol x A j) (j : Fin m) :
    ∃ i : Fin n, max (x i) (A i j) = 1 :=
  exists_max_eq_one_of_freMaxCol_godel_eq_diffMaxCol x A j (heq j)

/-- Contrapositive form of the necessary condition: if some column $j$ satisfies
$\max(x_i, a_{ij}) < 1$ for every row $i$, then the $\max$-$\min$ solution vector differs from the
similarity-difference solution vector. -/
theorem freMaxSolve_godel_ne_diffMaxSolve_of_exists_forall_max_lt_one {n m : ℕ} [NeZero n]
    (x : Fin n → unitInterval) (A : Matrix (Fin n) (Fin m) unitInterval)
    (h : ∃ j : Fin m, ∀ i : Fin n, max (x i) (A i j) < 1) :
    freMaxSolve TNorm.godel x A ≠ diffMaxSolve x A := by
  rcases h with ⟨j, hj⟩
  intro heq
  have hcol := congrFun heq j
  rw [freMaxSolve_apply, diffMaxSolve_apply] at hcol
  exact (freMaxCol_godel_lt_diffMaxCol_of_forall_max_lt_one x A j hj).ne hcol

end Lemma2

section Lemma3AndTheorem1

/-- When at least one (specifically the first) of two $\min$ terms vanishes, the drastic s-norm of
the two $\min$ terms is bounded above by the maximum of the two corresponding Łukasiewicz
bi-residua. -/
theorem lemma3_partA_drastic_le_max {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) (i₁ i₂ : Fin n) (j : Fin m)
    (h : (min (x i₁) (A i₁ j) = 0 ∧ min (x i₂) (A i₂ j) = 0) ∨
      (min (x i₁) (A i₁ j) = 0 ∧ min (x i₂) (A i₂ j) ≠ 0)) :
    SNorm.drastic (min (x i₁) (A i₁ j)) (min (x i₂) (A i₂ j)) ≤
      max (lukasiewiczBiResid (x i₁) (A i₁ j)) (lukasiewiczBiResid (x i₂) (A i₂ j)) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
  · rw [h1, h2, SNorm.drastic.zero_left]
    exact unitInterval.nonneg'
  · rw [h1, SNorm.drastic.zero_left]
    exact (min_le_lukasiewiczBiResid (x i₂) (A i₂ j)).trans (le_max_right _ _)

/-- When both $\min$ terms are nonzero, the maximum of the two corresponding Łukasiewicz
bi-residua is bounded above by the drastic s-norm of the two $\min$ terms (which saturates to
`1`). -/
theorem lemma3_partB_max_le_drastic {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) (i₁ i₂ : Fin n) (j : Fin m)
    (h1 : min (x i₁) (A i₁ j) ≠ 0) (h2 : min (x i₂) (A i₂ j) ≠ 0) :
    max (lukasiewiczBiResid (x i₁) (A i₁ j)) (lukasiewiczBiResid (x i₂) (A i₂ j)) ≤
      SNorm.drastic (min (x i₁) (A i₁ j)) (min (x i₂) (A i₂ j)) := by
  classical
  have hmin : min (min (x i₁) (A i₁ j)) (min (x i₂) (A i₂ j)) ≠ 0 :=
    mt unitInterval.min_eq_zero_iff.mp (not_or.mpr ⟨h1, h2⟩)
  simp only [SNorm.drastic_apply, hmin, ↓reduceIte]
  exact unitInterval.le_one'

/-- If column $j$ has at least two distinct rows where $\min(x_i, a_{ij}) \neq 0$, then the
drastic-$\min$ direct composition at column $j$ saturates to `1`. -/
lemma freCol_drastic_godel_eq_one_of_two_ne_zero {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m)
    (htwo : ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ min (x i₁) (A i₁ j) ≠ 0 ∧ min (x i₂) (A i₂ j) ≠ 0) :
    freCol SNorm.drastic TNorm.godel x A j = 1 := by
  rcases htwo with ⟨i₁, i₂, hne, h1, h2⟩
  rw [freCol_apply]
  refine snormFold_drastic_eq_one_of_two_ne_zero
    ⟨i₁, Finset.mem_univ i₁, i₂, Finset.mem_univ i₂, hne, ?_, ?_⟩
  · rw [TNorm.godel_apply]; exact h1
  · rw [TNorm.godel_apply]; exact h2

/-- Single-column upper bound by the drastic-$\min$ composition when column $j$ has at least two
distinct rows with $\min(x_i, a_{ij}) \neq 0$. -/
theorem diffMaxCol_le_freCol_drastic_of_two_ne_zero {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m)
    (htwo : ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ min (x i₁) (A i₁ j) ≠ 0 ∧ min (x i₂) (A i₂ j) ≠ 0) :
    diffMaxCol x A j ≤ freCol SNorm.drastic TNorm.godel x A j := by
  rw [freCol_drastic_godel_eq_one_of_two_ne_zero x A j htwo]
  exact unitInterval.le_one'

/-- Two-support bracketing theorem: if every column $j$ contains at least two distinct rows with
nonzero $\min(x_i, a_{ij})$, then `diffMaxCol x A j` lies between `freMaxCol TNorm.godel x A j`
and `freCol SNorm.drastic TNorm.godel x A j` for every $j$. -/
theorem theorem1_freMaxCol_le_diffMaxCol_le_drastic {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval)
    (htwo : ∀ j : Fin m,
      ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ min (x i₁) (A i₁ j) ≠ 0 ∧ min (x i₂) (A i₂ j) ≠ 0)
    (j : Fin m) :
    freMaxCol TNorm.godel x A j ≤ diffMaxCol x A j ∧
      diffMaxCol x A j ≤ freCol SNorm.drastic TNorm.godel x A j :=
  ⟨freMaxCol_godel_le_diffMaxCol x A j, diffMaxCol_le_freCol_drastic_of_two_ne_zero x A j (htwo j)⟩

end Lemma3AndTheorem1

section ConvexMaxDrasticAndRepairedTheorem2

/-- Convex combination $\lambda \max(a, b) + (1 - \lambda) S_{\mathrm{D}}(a, b)$ on `unitInterval`,
constructed via `Set.Icc.convexComb`. -/
noncomputable def convexMaxDrastic (lam a b : unitInterval) : unitInterval :=
  Set.Icc.convexComb (SNorm.drastic a b) (max a b) lam

/-- Definitional unfolding of `convexMaxDrastic`. -/
lemma convexMaxDrastic_def (lam a b : unitInterval) :
    convexMaxDrastic lam a b = Set.Icc.convexComb (SNorm.drastic a b) (max a b) lam := rfl

/-- Real-valued evaluation formula for `convexMaxDrastic`:
$\lambda \max(a, b) + (1 - \lambda) S_{\mathrm{D}}(a, b)$. -/
@[simp, grind =]
lemma coe_convexMaxDrastic (lam a b : unitInterval) :
    (convexMaxDrastic lam a b : ℝ) =
      (lam : ℝ) * max (a : ℝ) (b : ℝ) + (1 - (lam : ℝ)) * (SNorm.drastic a b : ℝ) := by
  rw [convexMaxDrastic_def, Set.Icc.coe_convexComb, coe_max_eq, add_comm]

/-- Commutativity of `convexMaxDrastic`. -/
lemma convexMaxDrastic_comm (lam a b : unitInterval) :
    convexMaxDrastic lam a b = convexMaxDrastic lam b a := by
  rw [convexMaxDrastic_def, convexMaxDrastic_def, SNorm.drastic.comm, max_comm]

/-- Joint monotonicity of `convexMaxDrastic` in both data arguments. -/
lemma convexMaxDrastic_mono (lam : unitInterval) {a₁ a₂ b₁ b₂ : unitInterval}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    convexMaxDrastic lam a₁ b₁ ≤ convexMaxDrastic lam a₂ b₂ := by
  rw [← Subtype.coe_le_coe, coe_convexMaxDrastic, coe_convexMaxDrastic]
  have hmax : max (a₁ : ℝ) (b₁ : ℝ) ≤ max (a₂ : ℝ) (b₂ : ℝ) := max_le_max ha hb
  have hd : (SNorm.drastic a₁ b₁ : ℝ) ≤ (SNorm.drastic a₂ b₂ : ℝ) := SNorm.drastic.mono ha hb
  exact add_le_add (mul_le_mul_of_nonneg_left hmax lam.2.1)
    (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr lam.2.2))

/-- Left zero-neutrality of `convexMaxDrastic`: $0$ is a left identity. -/
@[simp, grind =]
lemma convexMaxDrastic_zero_left (lam a : unitInterval) :
    convexMaxDrastic lam 0 a = a := by
  rw [convexMaxDrastic_def, SNorm.drastic.zero_left, max_eq_right nonneg', Set.Icc.convexComb_eq]

/-- Right zero-neutrality of `convexMaxDrastic`: $0$ is a right identity. -/
@[simp, grind =]
lemma convexMaxDrastic_zero_right (lam a : unitInterval) :
    convexMaxDrastic lam a 0 = a := by
  rw [convexMaxDrastic_comm, convexMaxDrastic_zero_left]

/-- Left absorption at `1` for `convexMaxDrastic`. -/
@[simp, grind =]
lemma convexMaxDrastic_one_left (lam a : unitInterval) :
    convexMaxDrastic lam 1 a = 1 := by
  rw [convexMaxDrastic_def, SNorm.drastic.one_left, max_eq_left le_one', Set.Icc.convexComb_eq]

/-- Right absorption at `1` for `convexMaxDrastic`. -/
@[simp, grind =]
lemma convexMaxDrastic_one_right (lam a : unitInterval) :
    convexMaxDrastic lam a 1 = 1 := by
  rw [convexMaxDrastic_comm, convexMaxDrastic_one_left]

/-- For every $\lambda \in [0, 1]$, `convexMaxDrastic lam` is a binary aggregation function. -/
theorem isBinaryAggregation_convexMaxDrastic (lam : unitInterval) :
    IsBinaryAggregation (convexMaxDrastic lam) :=
  ⟨convexMaxDrastic_zero_left lam 0, convexMaxDrastic_one_left lam 1,
    fun _ _ _ _ ha hb ↦ convexMaxDrastic_mono lam ha hb⟩

/-- For every $\lambda \in [0, 1]$, `convexMaxDrastic lam` is a dual semi-copula. -/
theorem isDualSemiCopula_convexMaxDrastic (lam : unitInterval) :
    IsDualSemiCopula (convexMaxDrastic lam) :=
  ⟨isBinaryAggregation_convexMaxDrastic lam,
    ⟨convexMaxDrastic_zero_left lam, convexMaxDrastic_zero_right lam⟩⟩

/-- For every $\lambda \in [0, 1]$, `convexMaxDrastic lam` is a disjunctive binary aggregation
function. -/
theorem isDisjunctiveAggregation_convexMaxDrastic (lam : unitInterval) :
    IsDisjunctiveAggregation (convexMaxDrastic lam) :=
  (isDualSemiCopula_convexMaxDrastic lam).isDisjunctiveAggregation

/-- Lower bound of `convexMaxDrastic`: $\max(a, b) \le \mathrm{convexMaxDrastic}(\lambda, a, b)$. -/
theorem max_le_convexMaxDrastic (lam a b : unitInterval) :
    max a b ≤ convexMaxDrastic lam a b :=
  (isDisjunctiveAggregation_convexMaxDrastic lam).2 a b

/-- Upper bound of `convexMaxDrastic`: $\mathrm{convexMaxDrastic}(\lambda, a, b) \le
S_{\mathrm{D}}(a, b)$. -/
theorem convexMaxDrastic_le_drastic (lam a b : unitInterval) :
    convexMaxDrastic lam a b ≤ SNorm.drastic a b := by
  rw [convexMaxDrastic_def, ← Set.Icc.convexComb_symm]
  exact Set.Icc.convexComb_le (SNorm.drastic.max_le a b) (σ lam)

/-- At $\lambda = 1$, `convexMaxDrastic` reduces to the Gödel s-norm ($\max$). -/
lemma convexMaxDrastic_one_eq_godel (a b : unitInterval) :
    convexMaxDrastic 1 a b = SNorm.godel a b := by
  rw [convexMaxDrastic_def, Set.Icc.convexComb_one, SNorm.godel_apply]

/-- At $\lambda = 0$, `convexMaxDrastic` reduces to the drastic s-norm $S_{\mathrm{D}}$. -/
lemma convexMaxDrastic_zero_eq_drastic (a b : unitInterval) :
    convexMaxDrastic 0 a b = SNorm.drastic a b := by
  rw [convexMaxDrastic_def, Set.Icc.convexComb_zero]

/-- For every interior parameter $0 < \lambda < 1$, `convexMaxDrastic lam` fails associativity and
therefore is not a triangular conorm (`IsSNorm`). -/
theorem not_isSNorm_convexMaxDrastic {lam : unitInterval} (hpos : 0 < lam) (hlt : lam < 1) :
    ¬ IsSNorm (convexMaxDrastic lam) := by
  classical
  intro hsn
  have hassoc := hsn.1 quarterUnitInterval quarterUnitInterval halfUnitInterval
  have hq_ne : quarterUnitInterval ≠ 0 := by norm_num [Subtype.ext_iff]
  have hmin_qq : min quarterUnitInterval quarterUnitInterval ≠ 0 := by
    rw [min_self]; exact hq_ne
  have hmin_qh : min quarterUnitInterval halfUnitInterval ≠ 0 :=
    mt unitInterval.min_eq_zero_iff.mp (not_or.mpr ⟨hq_ne, halfUnitInterval_ne_zero⟩)
  have hqq : convexMaxDrastic lam quarterUnitInterval quarterUnitInterval =
      ⟨1 - 3 / 4 * (lam : ℝ), by nlinarith [lam.2.1, lam.2.2],
        by nlinarith [lam.2.1, lam.2.2]⟩ := by
    apply Subtype.ext
    rw [coe_convexMaxDrastic]
    simp only [SNorm.drastic_apply, hmin_qq, ↓reduceIte]
    norm_num [coe_quarterUnitInterval]
    ring
  have hqh : convexMaxDrastic lam quarterUnitInterval halfUnitInterval =
      ⟨1 - 1 / 2 * (lam : ℝ), by nlinarith [lam.2.1, lam.2.2],
        by nlinarith [lam.2.1, lam.2.2]⟩ := by
    apply Subtype.ext
    rw [coe_convexMaxDrastic]
    simp only [SNorm.drastic_apply, hmin_qh, ↓reduceIte]
    norm_num [coe_quarterUnitInterval, coe_halfUnitInterval]
    ring
  have hqq_ne : convexMaxDrastic lam quarterUnitInterval quarterUnitInterval ≠ 0 := by
    intro h0
    have hv := congrArg Subtype.val h0
    rw [hqq, Set.Icc.coe_zero] at hv
    have hlam : (lam : ℝ) ≤ 1 := lam.2.2
    linarith
  have hqh_ne : convexMaxDrastic lam quarterUnitInterval halfUnitInterval ≠ 0 := by
    intro h0
    have hv := congrArg Subtype.val h0
    rw [hqh, Set.Icc.coe_zero] at hv
    have hlam : (lam : ℝ) ≤ 1 := lam.2.2
    linarith
  have hmin_lhs : min (convexMaxDrastic lam quarterUnitInterval quarterUnitInterval)
      halfUnitInterval ≠ 0 :=
    mt unitInterval.min_eq_zero_iff.mp (not_or.mpr ⟨hqq_ne, halfUnitInterval_ne_zero⟩)
  have hmin_rhs : min quarterUnitInterval
      (convexMaxDrastic lam quarterUnitInterval halfUnitInterval) ≠ 0 :=
    mt unitInterval.min_eq_zero_iff.mp (not_or.mpr ⟨hq_ne, hqh_ne⟩)
  have hsd_lhs : SNorm.drastic (convexMaxDrastic lam quarterUnitInterval quarterUnitInterval)
      halfUnitInterval = 1 := by
    simp only [SNorm.drastic_apply, hmin_lhs, ↓reduceIte]
  have hsd_rhs : SNorm.drastic quarterUnitInterval
      (convexMaxDrastic lam quarterUnitInterval halfUnitInterval) = 1 := by
    simp only [SNorm.drastic_apply, hmin_rhs, ↓reduceIte]
  have hlhs : (convexMaxDrastic lam (convexMaxDrastic lam quarterUnitInterval quarterUnitInterval)
      halfUnitInterval : ℝ) =
      (lam : ℝ) * max (1 - 3 / 4 * (lam : ℝ)) (1 / 2) + (1 - (lam : ℝ)) * 1 := by
    rw [coe_convexMaxDrastic, hsd_lhs, hqq]
    simp only [coe_halfUnitInterval, Set.Icc.coe_one]
  have hrhs : (convexMaxDrastic lam quarterUnitInterval
      (convexMaxDrastic lam quarterUnitInterval halfUnitInterval) : ℝ) =
      (lam : ℝ) * max (1 / 4 : ℝ) (1 - 1 / 2 * (lam : ℝ)) + (1 - (lam : ℝ)) * 1 := by
    rw [coe_convexMaxDrastic, hsd_rhs, hqh]
    simp only [coe_quarterUnitInterval, Set.Icc.coe_one]
  have hval := congrArg Subtype.val hassoc
  rw [hlhs, hrhs] at hval
  have hlam0 : (0 : ℝ) < lam := hpos
  have hlam1 : (lam : ℝ) < 1 := hlt
  have hmax_lhs : max (1 - 3 / 4 * (lam : ℝ)) (1 / 2) < 1 - 1 / 2 * (lam : ℝ) :=
    max_lt (by linarith) (by linarith)
  have hmax_rhs : max (1 / 4 : ℝ) (1 - 1 / 2 * (lam : ℝ)) = 1 - 1 / 2 * (lam : ℝ) :=
    max_eq_right (by linarith)
  rw [hmax_rhs] at hval
  nlinarith

/-- The $n$-ary convex combination aggregation
$\lambda \max_{i=1}^n v_i + (1 - \lambda) \mathop{S_{\mathrm{D}}}_{i=1}^n v_i$ on `Fin n → [0, 1]`,
constructed via `Set.Icc.convexComb`. -/
noncomputable def convexMaxDrasticAgg (lam : unitInterval) {n : ℕ} (v : Fin n → unitInterval) :
    unitInterval :=
  Set.Icc.convexComb (snormFold SNorm.drastic Finset.univ v) (Finset.univ.sup v) lam

/-- Definitional unfolding of `convexMaxDrasticAgg`. -/
lemma convexMaxDrasticAgg_def (lam : unitInterval) {n : ℕ} (v : Fin n → unitInterval) :
    convexMaxDrasticAgg lam v =
      Set.Icc.convexComb (snormFold SNorm.drastic Finset.univ v) (Finset.univ.sup v) lam := rfl

/-- Real-valued evaluation formula for `convexMaxDrasticAgg`. -/
@[simp, grind =]
lemma coe_convexMaxDrasticAgg (lam : unitInterval) {n : ℕ} (v : Fin n → unitInterval) :
    (convexMaxDrasticAgg lam v : ℝ) =
      (lam : ℝ) * ((Finset.univ.sup v : unitInterval) : ℝ) +
        (1 - (lam : ℝ)) * (snormFold SNorm.drastic Finset.univ v : ℝ) := by
  rw [convexMaxDrasticAgg_def, Set.Icc.coe_convexComb, add_comm]

/-- On `Fin 2`, the $n$-ary aggregation `convexMaxDrasticAgg` reduces to the binary operation
`convexMaxDrastic`. -/
lemma convexMaxDrasticAgg_fin_two (lam : unitInterval) (v : Fin 2 → unitInterval) :
    convexMaxDrasticAgg lam v = convexMaxDrastic lam (v 0) (v 1) := by
  have huniv : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by
    ext i
    fin_cases i <;> simp
  have hsup : Finset.univ.sup v = max (v 0) (v 1) := by
    rw [huniv, Finset.sup_insert, Finset.sup_singleton]
  have hfold : snormFold SNorm.drastic Finset.univ v = SNorm.drastic (v 0) (v 1) := by
    rw [huniv, snormFold_insert SNorm.drastic (by decide), snormFold_singleton]
  rw [convexMaxDrasticAgg_def, convexMaxDrastic_def, hsup, hfold]

/-- For every $\lambda \in [0, 1]$ and $n \neq 0$, `convexMaxDrasticAgg lam` is an $n$-ary
aggregation function on `[0, 1]`. -/
theorem isAggregation_convexMaxDrasticAgg (lam : unitInterval) {n : ℕ} [NeZero n] :
    IsAggregation (convexMaxDrasticAgg lam (n := n)) := by
  refine ⟨?_, ?_, fun u v huv ↦ ?_⟩
  · have hsup : Finset.univ.sup (fun _ : Fin n ↦ (0 : unitInterval)) = 0 :=
      le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl) nonneg'
    have hfold : snormFold SNorm.drastic Finset.univ (fun _ : Fin n ↦ (0 : unitInterval)) = 0 :=
      (snormFold_eq_zero_iff SNorm.drastic Finset.univ _).mpr fun _ _ ↦ rfl
    rw [convexMaxDrasticAgg_def, hsup, hfold, Set.Icc.convexComb_eq]
  · have hsup : Finset.univ.sup (fun _ : Fin n ↦ (1 : unitInterval)) = 1 :=
      le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl)
        (Finset.le_sup (f := fun _ : Fin n ↦ (1 : unitInterval)) (Finset.mem_univ (0 : Fin n)))
    have hfold : snormFold SNorm.drastic Finset.univ (fun _ : Fin n ↦ (1 : unitInterval)) = 1 :=
      le_antisymm le_one'
        (le_snormFold_of_mem SNorm.drastic (v := fun _ : Fin n ↦ (1 : unitInterval))
          (Finset.mem_univ (0 : Fin n)))
    rw [convexMaxDrasticAgg_def, hsup, hfold, Set.Icc.convexComb_eq]
  · rw [← Subtype.coe_le_coe, coe_convexMaxDrasticAgg, coe_convexMaxDrasticAgg]
    have hsup : ((Finset.univ.sup u : unitInterval) : ℝ) ≤
        ((Finset.univ.sup v : unitInterval) : ℝ) :=
      Finset.sup_mono_fun fun i _ ↦ huv i
    have hfold : (snormFold SNorm.drastic Finset.univ u : ℝ) ≤
        (snormFold SNorm.drastic Finset.univ v : ℝ) :=
      snormFold_mono SNorm.drastic Finset.univ fun i _ ↦ huv i
    exact add_le_add (mul_le_mul_of_nonneg_left hsup lam.2.1)
      (mul_le_mul_of_nonneg_left hfold (sub_nonneg.mpr lam.2.2))

/-- Lower bound of `convexMaxDrasticAgg`: the supremum of `v` is bounded above by
`convexMaxDrasticAgg lam v`. -/
theorem max_le_convexMaxDrasticAgg (lam : unitInterval) {n : ℕ} (v : Fin n → unitInterval) :
    Finset.univ.sup v ≤ convexMaxDrasticAgg lam v := by
  rw [convexMaxDrasticAgg_def, ← Set.Icc.convexComb_symm]
  exact Set.Icc.le_convexComb (sup_le_snormFold SNorm.drastic Finset.univ v) (σ lam)

/-- Upper bound of `convexMaxDrasticAgg`: `convexMaxDrasticAgg lam v` is bounded above by the
drastic s-norm fold of `v`. -/
theorem convexMaxDrasticAgg_le_drastic (lam : unitInterval) {n : ℕ} (v : Fin n → unitInterval) :
    convexMaxDrasticAgg lam v ≤ snormFold SNorm.drastic Finset.univ v := by
  rw [convexMaxDrasticAgg_def, ← Set.Icc.convexComb_symm]
  exact Set.Icc.convexComb_le (sup_le_snormFold SNorm.drastic Finset.univ v) (σ lam)

/-- At $\lambda = 1$, `convexMaxDrasticAgg` reduces to `Finset.univ.sup`. -/
@[simp, grind =]
lemma convexMaxDrasticAgg_one {n : ℕ} (v : Fin n → unitInterval) :
    convexMaxDrasticAgg 1 v = Finset.univ.sup v := by
  rw [convexMaxDrasticAgg_def, Set.Icc.convexComb_one]

/-- At $\lambda = 0$, `convexMaxDrasticAgg` reduces to `snormFold SNorm.drastic Finset.univ`. -/
lemma convexMaxDrasticAgg_zero {n : ℕ} (v : Fin n → unitInterval) :
    convexMaxDrasticAgg 0 v = snormFold SNorm.drastic Finset.univ v := by
  rw [convexMaxDrasticAgg_def, Set.Icc.convexComb_zero]

/-- Interpolation weight $\frac{c - b}{c - a} \in [0, 1]$ solving $\lambda a + (1 - \lambda) c = b$
when $a \le b \le c$ and $a < c$, defaulting to `0` otherwise. -/
noncomputable def interpWeight (a b c : unitInterval) : unitInterval := by
  classical
  exact if h : a ≤ b ∧ b ≤ c ∧ a < c then
    ⟨((c : ℝ) - (b : ℝ)) / ((c : ℝ) - (a : ℝ)),
      div_nonneg (sub_nonneg.mpr h.2.1) (sub_nonneg.mpr h.2.2.le),
      div_le_one_of_le₀ (sub_le_sub_left (Subtype.coe_le_coe.mpr h.1) (c : ℝ))
        (sub_nonneg.mpr h.2.2.le)⟩
  else 0

/-- Definitional unfolding of `interpWeight`. -/
lemma interpWeight_def (a b c : unitInterval) :
    interpWeight a b c =
      (by classical
       exact if h : a ≤ b ∧ b ≤ c ∧ a < c then
         ⟨((c : ℝ) - (b : ℝ)) / ((c : ℝ) - (a : ℝ)),
           div_nonneg (sub_nonneg.mpr h.2.1) (sub_nonneg.mpr h.2.2.le),
           div_le_one_of_le₀ (sub_le_sub_left (Subtype.coe_le_coe.mpr h.1) (c : ℝ))
             (sub_nonneg.mpr h.2.2.le)⟩
       else 0) := rfl

/-- Real-valued formula for `interpWeight a b c` when $a \le b \le c$ and $a < c$. -/
lemma coe_interpWeight_of_lt {a b c : unitInterval} (hab : a ≤ b) (hbc : b ≤ c) (hac : a < c) :
    (interpWeight a b c : ℝ) = ((c : ℝ) - (b : ℝ)) / ((c : ℝ) - (a : ℝ)) := by
  classical
  rw [interpWeight_def]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hab, hbc, hac⟩)

/-- When $a < c$ fails, `interpWeight a b c` defaults to `0`. -/
lemma interpWeight_eq_zero_of_not_lt {a b c : unitInterval} (hac : ¬ a < c) :
    interpWeight a b c = 0 := by
  classical
  rw [interpWeight_def]
  split_ifs with h
  · exact False.elim (hac h.2.2)
  · rfl

/-- Exact interpolation identity: for all $a \le b \le c$ in `[0, 1]`, the convex combination of
$c$ and $a$ at weight `interpWeight a b c` recovers $b$. -/
theorem convexComb_interpWeight_eq {a b c : unitInterval} (hab : a ≤ b) (hbc : b ≤ c) :
    Set.Icc.convexComb c a (interpWeight a b c) = b := by
  by_cases hac : a < c
  · apply Subtype.ext
    rw [Set.Icc.coe_convexComb, coe_interpWeight_of_lt hab hbc hac]
    have hne : (c : ℝ) - (a : ℝ) ≠ 0 := sub_ne_zero.mpr (Subtype.coe_lt_coe.mpr hac).ne'
    field_simp
    ring
  · have heq_ac : a = c := le_antisymm (hab.trans hbc) (not_lt.mp hac)
    have heq_bc : b = c := le_antisymm hbc (heq_ac ▸ hab)
    rw [interpWeight_eq_zero_of_not_lt hac, Set.Icc.convexComb_zero, heq_bc]

/-- Canonical columnwise interpolation parameter $\lambda_j \in [0, 1]$ matching
`convexMaxDrasticAgg` on column $j$ to `diffMaxCol x A j`. -/
noncomputable def interpWeightCol {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m) : unitInterval :=
  interpWeight (freMaxCol TNorm.godel x A j) (diffMaxCol x A j)
    (freCol SNorm.drastic TNorm.godel x A j)

/-- Function-level definitional unfolding of `interpWeightCol`. -/
lemma interpWeightCol_def {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) :
    interpWeightCol x A = fun j ↦
      interpWeight (freMaxCol TNorm.godel x A j) (diffMaxCol x A j)
        (freCol SNorm.drastic TNorm.godel x A j) := rfl

/-- Pointwise evaluation of `interpWeightCol`. -/
@[simp, grind =]
lemma interpWeightCol_apply {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m) :
    interpWeightCol x A j =
      interpWeight (freMaxCol TNorm.godel x A j) (diffMaxCol x A j)
        (freCol SNorm.drastic TNorm.godel x A j) := rfl

private lemma convexMaxDrasticAgg_min_eq_convexComb (lam : unitInterval) {n m : ℕ}
    (x : Fin n → unitInterval) (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m) :
    convexMaxDrasticAgg lam (fun i ↦ min (x i) (A i j)) =
      Set.Icc.convexComb (freCol SNorm.drastic TNorm.godel x A j)
        (freMaxCol TNorm.godel x A j) lam := by
  have h1 : snormFold SNorm.drastic Finset.univ (fun i ↦ min (x i) (A i j)) =
      freCol SNorm.drastic TNorm.godel x A j := by
    rw [freCol_apply]
    exact snormFold_congr SNorm.drastic fun i _ ↦ (TNorm.godel_apply (x i) (A i j)).symm
  have h2 : Finset.univ.sup (fun i ↦ min (x i) (A i j)) = freMaxCol TNorm.godel x A j := by
    rw [freMaxCol_apply]
    exact Finset.sup_congr rfl fun i _ ↦ (TNorm.godel_apply (x i) (A i j)).symm
  rw [convexMaxDrasticAgg_def, h1, h2]

/-- Single-column exact interpolation: if column $j$ has at least two distinct rows with nonzero
$\min(x_i, a_{ij})$, then `convexMaxDrasticAgg` with weight `interpWeightCol x A j` equals
`diffMaxCol x A j`. -/
theorem convexMaxDrasticAgg_interpWeightCol_eq_diffMaxCol {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m)
    (htwo : ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ min (x i₁) (A i₁ j) ≠ 0 ∧ min (x i₂) (A i₂ j) ≠ 0) :
    convexMaxDrasticAgg (interpWeightCol x A j) (fun i ↦ min (x i) (A i j)) =
      diffMaxCol x A j := by
  rw [convexMaxDrasticAgg_min_eq_convexComb, interpWeightCol_apply]
  exact convexComb_interpWeight_eq (freMaxCol_godel_le_diffMaxCol x A j)
    (diffMaxCol_le_freCol_drastic_of_two_ne_zero x A j htwo)

/-- Repaired exact interpolation theorem: if every column $j$ has at least two distinct rows with
nonzero $\min(x_i, a_{ij})$, then for every $j$ the $n$-ary convex max-drastic aggregation at
`interpWeightCol x A j` recovers `diffMaxCol x A j` identically. -/
theorem repaired_theorem2_exact_interpolation {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval)
    (htwo : ∀ j : Fin m,
      ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ min (x i₁) (A i₁ j) ≠ 0 ∧ min (x i₂) (A i₂ j) ≠ 0)
    (j : Fin m) :
    convexMaxDrasticAgg (interpWeightCol x A j) (fun i ↦ min (x i) (A i j)) =
      diffMaxCol x A j :=
  convexMaxDrasticAgg_interpWeightCol_eq_diffMaxCol x A j (htwo j)

/-- Existence of an interpolating weight $\lambda \in [0, 1]$ for `convexMaxDrasticAgg` on any
column $j$ with at least two nonzero $\min$ entries. -/
theorem exists_convexMaxDrasticAgg_eq_diffMaxCol {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m)
    (htwo : ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ min (x i₁) (A i₁ j) ≠ 0 ∧ min (x i₂) (A i₂ j) ≠ 0) :
    ∃ lam : unitInterval,
      convexMaxDrasticAgg lam (fun i ↦ min (x i) (A i j)) = diffMaxCol x A j :=
  ⟨interpWeightCol x A j, convexMaxDrasticAgg_interpWeightCol_eq_diffMaxCol x A j htwo⟩

/-- Uniqueness of the interpolating weight: when column $j$ has at least two nonzero $\min$ entries
and `freMaxCol TNorm.godel x A j < 1`, any weight $\lambda \in [0, 1]$ matching `diffMaxCol x A j`
must equal `interpWeightCol x A j`. -/
theorem eq_interpWeightCol_of_convexMaxDrasticAgg_eq {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m) (lam : unitInterval)
    (htwo : ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ min (x i₁) (A i₁ j) ≠ 0 ∧ min (x i₂) (A i₂ j) ≠ 0)
    (hlt : freMaxCol TNorm.godel x A j < 1)
    (heq : convexMaxDrasticAgg lam (fun i ↦ min (x i) (A i j)) = diffMaxCol x A j) :
    lam = interpWeightCol x A j := by
  have h1 := convexMaxDrasticAgg_interpWeightCol_eq_diffMaxCol x A j htwo
  rw [convexMaxDrasticAgg_min_eq_convexComb] at heq h1
  have hfc : freCol SNorm.drastic TNorm.godel x A j = 1 :=
    freCol_drastic_godel_eq_one_of_two_ne_zero x A j htwo
  rw [hfc] at heq h1
  have hv := congrArg Subtype.val (heq.trans h1.symm)
  rw [Set.Icc.coe_convexComb, Set.Icc.coe_convexComb, Set.Icc.coe_one] at hv
  have hne : (freMaxCol TNorm.godel x A j : ℝ) - 1 ≠ 0 := by
    have hlt' : (freMaxCol TNorm.godel x A j : ℝ) < 1 := hlt
    linarith
  apply Subtype.ext
  have hmul : ((lam : ℝ) - (interpWeightCol x A j : ℝ)) *
      ((freMaxCol TNorm.godel x A j : ℝ) - 1) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne)

end ConvexMaxDrasticAndRepairedTheorem2

section Theorem3AndCorollary2

private lemma freCol_drastic_godel_le_diffMaxCol_of_subsingleton {n m : ℕ}
    (x : Fin n → unitInterval) (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m)
    (hsub : ∀ i₁ i₂ : Fin n, min (x i₁) (A i₁ j) ≠ 0 → min (x i₂) (A i₂ j) ≠ 0 → i₁ = i₂) :
    freCol SNorm.drastic TNorm.godel x A j ≤ diffMaxCol x A j := by
  have hfold : freCol SNorm.drastic TNorm.godel x A j = freMaxCol TNorm.godel x A j := by
    rw [freCol_apply, freMaxCol_apply]
    refine snormFold_eq_sup_of_subsingleton SNorm.drastic fun i₁ _ i₂ _ h1 h2 ↦ ?_
    rw [TNorm.godel_apply] at h1 h2
    exact hsub i₁ i₂ h1 h2
  rw [hfold]
  exact freMaxCol_godel_le_diffMaxCol x A j

/-- Optimality of the $(S_{\mathrm{D}}, \min)$ composition under the at-most-one-nonzero-min
hypothesis: for any s-norm $S$ and t-norm $T$, `freCol S T x A j` is bounded above by
`freCol SNorm.drastic TNorm.godel x A j`, which in turn is bounded above by `diffMaxCol x A j`. -/
theorem theorem3_optimal_drastic_godel {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval)
    (hsub : ∀ j : Fin m, ∀ i₁ i₂ : Fin n,
      min (x i₁) (A i₁ j) ≠ 0 → min (x i₂) (A i₂ j) ≠ 0 → i₁ = i₂)
    (S : SNorm) (T : TNorm) (j : Fin m) :
    freCol S T x A j ≤ freCol SNorm.drastic TNorm.godel x A j ∧
      freCol SNorm.drastic TNorm.godel x A j ≤ diffMaxCol x A j :=
  ⟨freCol_le_freCol_drastic_godel S T x A j,
    freCol_drastic_godel_le_diffMaxCol_of_subsingleton x A j (hsub j)⟩

/-- General upper bound when every column has at most one nonzero $\min(x_i, a_{ij})$ entry: for
every s-norm $S$ and t-norm $T$, `freCol S T x A j ≤ diffMaxCol x A j`. -/
theorem theorem3_freCol_le_diffMaxCol {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval)
    (hsub : ∀ j : Fin m, ∀ i₁ i₂ : Fin n,
      min (x i₁) (A i₁ j) ≠ 0 → min (x i₂) (A i₂ j) ≠ 0 → i₁ = i₂)
    (S : SNorm) (T : TNorm) (j : Fin m) :
    freCol S T x A j ≤ diffMaxCol x A j :=
  (theorem3_optimal_drastic_godel x A hsub S T j).1.trans
    (theorem3_optimal_drastic_godel x A hsub S T j).2

/-- Sharp single-column impossibility bound: if column $j$ satisfies $\min(x_i, a_{ij}) = 0$ for
all rows $i$ while at least one row $i_0$ satisfies $\max(x_{i_0}, a_{i_0 j}) < 1$, then
`freCol S T x A j < diffMaxCol x A j` for every s-norm $S$ and t-norm $T$. -/
theorem freCol_lt_diffMaxCol_of_exists_max_lt_one_of_min_eq_zero {n m : ℕ}
    (x : Fin n → unitInterval) (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m)
    (hex : ∃ i : Fin n, max (x i) (A i j) < 1) (hmin : ∀ i : Fin n, min (x i) (A i j) = 0)
    (S : SNorm) (T : TNorm) :
    freCol S T x A j < diffMaxCol x A j := by
  have hcol0 : freCol S T x A j = 0 := by
    rw [freCol_apply]
    refine (snormFold_eq_zero_iff S Finset.univ _).mpr fun i _ ↦ ?_
    exact le_antisymm ((T.le_min (x i) (A i j)).trans_eq (hmin i)) nonneg'
  rcases hex with ⟨i₀, hi₀⟩
  have hpos : (0 : unitInterval) < diffMaxCol x A j := by
    have hlt := min_lt_lukasiewiczBiResid_iff_max_lt_one.mpr hi₀
    rw [hmin i₀] at hlt
    refine hlt.trans_le ?_
    rw [diffMaxCol_apply]
    exact Finset.le_sup (f := fun k ↦ lukasiewiczBiResid (x k) (A k j)) (Finset.mem_univ i₀)
  rw [hcol0]
  exact hpos

/-- Impossibility of matching the similarity-difference benchmark: if every column $j'$ has some
row $i$ with $\max(x_i, a_{ij'}) < 1$ and column $j$ has $\min(x_i, a_{ij}) = 0$ for all $i$,
then `freCol S T x A j < diffMaxCol x A j` for every s-norm $S$ and t-norm $T$. -/
theorem corollary2_freCol_lt_diffMaxCol {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval) (j : Fin m)
    (hmax : ∀ j' : Fin m, ∃ i : Fin n, max (x i) (A i j') < 1)
    (hmin : ∀ i : Fin n, min (x i) (A i j) = 0) (S : SNorm) (T : TNorm) :
    freCol S T x A j < diffMaxCol x A j :=
  freCol_lt_diffMaxCol_of_exists_max_lt_one_of_min_eq_zero x A j (hmax j) hmin S T

end Theorem3AndCorollary2

section SummaryCases

/-- Summary case 1 (vector form): when $\max(x_i, a_{ij}) = 1$ for all $i, j$, the $\max$-$\min$
direct solution `freMaxSolve TNorm.godel x A` equals `diffMaxSolve x A`. -/
theorem freMaxSolve_godel_eq_diffMaxSolve_of_max_eq_one {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval)
    (h : ∀ i : Fin n, ∀ j : Fin m, max (x i) (A i j) = 1) :
    freMaxSolve TNorm.godel x A = diffMaxSolve x A :=
  funext fun j ↦ lemma2_partA_eq_of_max_eq_one x A h j

/-- Summary case 2 (vector form): when every column has at least two nonzero $\min$ entries, the
columnwise `convexMaxDrasticAgg` solution with weights `interpWeightCol x A` equals
`diffMaxSolve x A`. -/
theorem repaired_theorem2_solve_eq_diffMaxSolve {n m : ℕ} (x : Fin n → unitInterval)
    (A : Matrix (Fin n) (Fin m) unitInterval)
    (htwo : ∀ j : Fin m,
      ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ min (x i₁) (A i₁ j) ≠ 0 ∧ min (x i₂) (A i₂ j) ≠ 0) :
    (fun j ↦ convexMaxDrasticAgg (interpWeightCol x A j) (fun i ↦ min (x i) (A i j))) =
      diffMaxSolve x A :=
  funext fun j ↦ repaired_theorem2_exact_interpolation x A htwo j

/-- Summary case 3b: under the strict inequality $\min(x_i, a_{ij}) > 2\max(x_i, a_{ij}) - 1$ for
all $i, j$ (with $n \neq 0$), every $\max$-$T$ direct composition is strictly below `diffMaxCol`
at every column $j$, and `freMaxSolve T x A ≠ diffMaxSolve x A` whenever $m \neq 0$. -/
theorem freMaxSolve_lt_diffMaxSolve_of_forall_gt {n m : ℕ} [NeZero n] (T : TNorm)
    (x : Fin n → unitInterval) (A : Matrix (Fin n) (Fin m) unitInterval)
    (h : ∀ (j : Fin m) (i : Fin n),
      2 * (max (x i) (A i j) : ℝ) - 1 < (min (x i) (A i j) : ℝ)) :
    (∀ j : Fin m, freMaxCol T x A j < diffMaxCol x A j) ∧
      ([NeZero m] → freMaxSolve T x A ≠ diffMaxSolve x A) := by
  have hcol : ∀ j : Fin m, freMaxCol T x A j < diffMaxCol x A j := fun j ↦
    (corollary1_freMaxCol_lt_of_gt T x A j (h j)).1.trans_lt
      (corollary1_freMaxCol_lt_of_gt T x A j (h j)).2
  refine ⟨hcol, fun {_} heq ↦ (hcol 0).ne ?_⟩
  simpa [freMaxSolve_apply, diffMaxSolve_apply] using congrFun heq 0

/-- Summary case 3c: if every column has a row with $\max(x_i, a_{ij}) < 1$ and all
$\min(x_i, a_{ij})$ vanish, then every $(S, T)$ composition is strictly bounded below `diffMaxCol`
via the optimal drastic-$\min$ bound `freCol SNorm.drastic TNorm.godel x A j = 0`, and
`freSolve S T x A ≠ diffMaxSolve x A` whenever $m \neq 0$. -/
theorem freSolve_lt_diffMaxSolve_of_forall_max_lt_one_of_min_eq_zero {n m : ℕ}
    (x : Fin n → unitInterval) (A : Matrix (Fin n) (Fin m) unitInterval)
    (hmax : ∀ j : Fin m, ∃ i : Fin n, max (x i) (A i j) < 1)
    (hmin : ∀ (j : Fin m) (i : Fin n), min (x i) (A i j) = 0) :
    (∀ (S : SNorm) (T : TNorm) (j : Fin m),
      freCol S T x A j ≤ freCol SNorm.drastic TNorm.godel x A j ∧
        freCol SNorm.drastic TNorm.godel x A j < diffMaxCol x A j) ∧
      (∀ (S : SNorm) (T : TNorm), [NeZero m] → freSolve S T x A ≠ diffMaxSolve x A) := by
  refine ⟨fun S T j ↦ ⟨freCol_le_freCol_drastic_godel S T x A j,
    corollary2_freCol_lt_diffMaxCol x A j hmax (hmin j) SNorm.drastic TNorm.godel⟩,
    fun S T {_} heq ↦ ?_⟩
  have hlt := corollary2_freCol_lt_diffMaxCol x A 0 hmax (hmin 0) S T
  exact hlt.ne (by simpa [freSolve_apply, diffMaxSolve_apply] using congrFun heq 0)

end SummaryCases

section ConcreteWitnesses

/-- Intended-domain vector `(1, 1/2)` on `Fin 2` for the sufficient $\max = 1$ exactness witness. -/
noncomputable def witnessLemma2Vec : Fin 2 → unitInterval :=
  fun i ↦ if i = 0 then 1 else halfUnitInterval

/-- Evaluation of `witnessLemma2Vec`. -/
@[simp, grind =]
lemma witnessLemma2Vec_apply (i : Fin 2) :
    witnessLemma2Vec i = if i = 0 then 1 else halfUnitInterval := rfl

/-- Intended-domain `2 × 1` matrix with entries `(1/4, 1)` for the sufficient $\max = 1$ exactness
witness. -/
noncomputable def witnessLemma2Mat : Matrix (Fin 2) (Fin 1) unitInterval :=
  Matrix.of fun i _ ↦ if i = 0 then quarterUnitInterval else 1

/-- Entrywise evaluation of `witnessLemma2Mat`. -/
@[simp, grind =]
lemma witnessLemma2Mat_apply (i : Fin 2) (j : Fin 1) :
    witnessLemma2Mat i j = if i = 0 then quarterUnitInterval else 1 := rfl

/-- Intended-domain `Fin 2 × Fin 1` witness for the sufficient exactness condition: every pair
satisfies $\max(x_i, a_{ij}) = 1$ with non-constant interior entries `1/4` and `1/2`, and
`freMaxCol TNorm.godel` equals `diffMaxCol` (both equal to `1/2`). -/
theorem witness_lemma2_partA_fin2_fin1 :
    (∀ (i : Fin 2) (j : Fin 1), max (witnessLemma2Vec i) (witnessLemma2Mat i j) = 1) ∧
      freMaxCol TNorm.godel witnessLemma2Vec witnessLemma2Mat 0 = diffMaxCol witnessLemma2Vec
        witnessLemma2Mat 0 ∧
      freMaxCol TNorm.godel witnessLemma2Vec witnessLemma2Mat 0 = halfUnitInterval := by
  have hmax : ∀ (i : Fin 2) (j : Fin 1),
      max (witnessLemma2Vec i) (witnessLemma2Mat i j) = 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [le_one']
  have heq := lemma2_partA_eq_of_max_eq_one witnessLemma2Vec witnessLemma2Mat hmax 0
  have huniv : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by
    ext i
    fin_cases i <;> simp
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hval : freMaxCol TNorm.godel witnessLemma2Vec witnessLemma2Mat 0 = halfUnitInterval := by
    rw [freMaxCol_apply, huniv, Finset.sup_insert, Finset.sup_singleton]
    simp only [TNorm.godel_apply, witnessLemma2Vec_apply, witnessLemma2Mat_apply, ↓reduceIte,
      h10, min_eq_right le_one', min_eq_left le_one']
    change max quarterUnitInterval halfUnitInterval = halfUnitInterval
    rw [max_eq_right]
    rw [← Subtype.coe_le_coe, coe_quarterUnitInterval, coe_halfUnitInterval]
    norm_num
  exact ⟨hmax, heq, hval⟩

/-- Intended-domain vector `(1/2, 0)` on `Fin 2` for the single-support upper bound witness. -/
noncomputable def witnessThm3Vec : Fin 2 → unitInterval :=
  fun i ↦ if i = 0 then halfUnitInterval else 0

/-- Evaluation of `witnessThm3Vec`. -/
@[simp, grind =]
lemma witnessThm3Vec_apply (i : Fin 2) :
    witnessThm3Vec i = if i = 0 then halfUnitInterval else 0 := rfl

/-- Intended-domain `2 × 1` matrix with entries `(3/4, 1)` for the single-support upper bound
witness. -/
noncomputable def witnessThm3Mat : Matrix (Fin 2) (Fin 1) unitInterval :=
  Matrix.of fun i _ ↦ if i = 0 then threeQuartersUnitInterval else 1

/-- Entrywise evaluation of `witnessThm3Mat`. -/
@[simp, grind =]
lemma witnessThm3Mat_apply (i : Fin 2) (j : Fin 1) :
    witnessThm3Mat i j = if i = 0 then threeQuartersUnitInterval else 1 := rfl

/-- Intended-domain `Fin 2 × Fin 1` witness for the single-support upper bound with an explicit
nonzero $\min$ entry (`min (x 0) (A 0 0) = 1/2 ≠ 0`): at most one row has nonzero $\min$, and for
every $(S, T)$, `freCol S T` is bounded above by `freCol SNorm.drastic TNorm.godel = 1/2 ≤ 3/4 =
diffMaxCol`. -/
theorem witness_theorem3_nonzero_min_fin2_fin1 :
    (min (witnessThm3Vec 0) (witnessThm3Mat 0 0) ≠ 0) ∧
      (∀ (j : Fin 1) (i₁ i₂ : Fin 2),
        min (witnessThm3Vec i₁) (witnessThm3Mat i₁ j) ≠ 0 →
        min (witnessThm3Vec i₂) (witnessThm3Mat i₂ j) ≠ 0 → i₁ = i₂) ∧
      (∀ (S : SNorm) (T : TNorm),
        freCol S T witnessThm3Vec witnessThm3Mat 0 ≤
          freCol SNorm.drastic TNorm.godel witnessThm3Vec witnessThm3Mat 0 ∧
        freCol SNorm.drastic TNorm.godel witnessThm3Vec witnessThm3Mat 0 ≤
          diffMaxCol witnessThm3Vec witnessThm3Mat 0) ∧
      freCol SNorm.drastic TNorm.godel witnessThm3Vec witnessThm3Mat 0 = halfUnitInterval ∧
      diffMaxCol witnessThm3Vec witnessThm3Mat 0 = threeQuartersUnitInterval := by
  have hle_hq : halfUnitInterval ≤ threeQuartersUnitInterval := by
    rw [← Subtype.coe_le_coe, coe_halfUnitInterval, coe_threeQuartersUnitInterval]
    norm_num
  have hmin0 : min (witnessThm3Vec 0) (witnessThm3Mat 0 0) ≠ 0 := by
    simp only [witnessThm3Vec_apply, witnessThm3Mat_apply, ↓reduceIte, min_eq_left hle_hq]
    exact halfUnitInterval_ne_zero
  have hsub : ∀ (j : Fin 1) (i₁ i₂ : Fin 2),
      min (witnessThm3Vec i₁) (witnessThm3Mat i₁ j) ≠ 0 →
      min (witnessThm3Vec i₂) (witnessThm3Mat i₂ j) ≠ 0 → i₁ = i₂ := by
    intro j i₁ i₂ h1 h2
    fin_cases j
    fin_cases i₁ <;> fin_cases i₂
    · rfl
    · exfalso; apply h2; simp
    · exfalso; apply h1; simp
    · rfl
  have huniv : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by
    ext i
    fin_cases i <;> simp
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hfold : freCol SNorm.drastic TNorm.godel witnessThm3Vec witnessThm3Mat 0 =
      halfUnitInterval := by
    rw [freCol_apply, huniv, snormFold_insert SNorm.drastic (by decide), snormFold_singleton]
    simp only [TNorm.godel_apply, witnessThm3Vec_apply, witnessThm3Mat_apply, ↓reduceIte, h10,
      min_eq_left nonneg', SNorm.drastic.zero_right, min_eq_left hle_hq]
  have hdiff : diffMaxCol witnessThm3Vec witnessThm3Mat 0 = threeQuartersUnitInterval := by
    rw [diffMaxCol_apply, huniv, Finset.sup_insert, Finset.sup_singleton]
    have h0 : lukasiewiczBiResid (witnessThm3Vec 0) (witnessThm3Mat 0 0) =
        threeQuartersUnitInterval := by
      apply Subtype.ext
      simp only [witnessThm3Vec_apply, witnessThm3Mat_apply, ↓reduceIte,
        coe_lukasiewiczBiResid, coe_halfUnitInterval, coe_threeQuartersUnitInterval]
      norm_num
    have h1 : lukasiewiczBiResid (witnessThm3Vec 1) (witnessThm3Mat 1 0) = 0 := by
      simp [lukasiewiczBiResid_zero_one]
    change max (lukasiewiczBiResid (witnessThm3Vec 0) (witnessThm3Mat 0 0))
        (lukasiewiczBiResid (witnessThm3Vec 1) (witnessThm3Mat 1 0)) = threeQuartersUnitInterval
    rw [h0, h1, max_eq_left nonneg']
  exact ⟨hmin0, hsub, fun S T ↦ theorem3_optimal_drastic_godel _ _ hsub S T 0, hfold, hdiff⟩

/-- Intended-domain vector `(0, 1/2)` on `Fin 2` for the strict under-approximation witness. -/
noncomputable def witnessCor2Vec : Fin 2 → unitInterval :=
  fun i ↦ if i = 0 then 0 else halfUnitInterval

/-- Evaluation of `witnessCor2Vec`. -/
@[simp, grind =]
lemma witnessCor2Vec_apply (i : Fin 2) :
    witnessCor2Vec i = if i = 0 then 0 else halfUnitInterval := rfl

/-- Intended-domain `2 × 1` matrix with entries `(3/4, 0)` for the strict under-approximation
witness. -/
noncomputable def witnessCor2Mat : Matrix (Fin 2) (Fin 1) unitInterval :=
  Matrix.of fun i _ ↦ if i = 0 then threeQuartersUnitInterval else 0

/-- Entrywise evaluation of `witnessCor2Mat`. -/
@[simp, grind =]
lemma witnessCor2Mat_apply (i : Fin 2) (j : Fin 1) :
    witnessCor2Mat i j = if i = 0 then threeQuartersUnitInterval else 0 := rfl

/-- Intended-domain `Fin 2 × Fin 1` witness for the strict under-approximation regime: every $\min$
entry vanishes while every $\max$ entry is $< 1$, yielding `freCol S T = 0 < 1/2 = diffMaxCol`. -/
theorem witness_corollary2_fin2_fin1 :
    (∀ j : Fin 1, ∃ i : Fin 2, max (witnessCor2Vec i) (witnessCor2Mat i j) < 1) ∧
      (∀ i : Fin 2, min (witnessCor2Vec i) (witnessCor2Mat i 0) = 0) ∧
      (∀ (S : SNorm) (T : TNorm), freCol S T witnessCor2Vec witnessCor2Mat 0 <
        diffMaxCol witnessCor2Vec witnessCor2Mat 0) ∧
      diffMaxCol witnessCor2Vec witnessCor2Mat 0 = halfUnitInterval := by
  have hmax : ∀ j : Fin 1, ∃ i : Fin 2, max (witnessCor2Vec i) (witnessCor2Mat i j) < 1 := by
    intro j
    fin_cases j
    refine ⟨0, ?_⟩
    rw [← Subtype.coe_lt_coe, coe_max_eq, Set.Icc.coe_one]
    simp only [witnessCor2Vec_apply, witnessCor2Mat_apply, ↓reduceIte, Set.Icc.coe_zero,
      coe_threeQuartersUnitInterval]
    norm_num
  have hmin : ∀ i : Fin 2, min (witnessCor2Vec i) (witnessCor2Mat i 0) = 0 := by
    intro i
    fin_cases i <;> simp
  have huniv : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by
    ext i
    fin_cases i <;> simp
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hdiff : diffMaxCol witnessCor2Vec witnessCor2Mat 0 = halfUnitInterval := by
    rw [diffMaxCol_apply, huniv, Finset.sup_insert, Finset.sup_singleton]
    have h0 : lukasiewiczBiResid (witnessCor2Vec 0) (witnessCor2Mat 0 0) =
        quarterUnitInterval := by
      apply Subtype.ext
      simp only [witnessCor2Vec_apply, witnessCor2Mat_apply, ↓reduceIte,
        coe_lukasiewiczBiResid, Set.Icc.coe_zero, coe_threeQuartersUnitInterval,
        coe_quarterUnitInterval]
      norm_num
    have h1 : lukasiewiczBiResid (witnessCor2Vec 1) (witnessCor2Mat 1 0) = halfUnitInterval := by
      apply Subtype.ext
      simp only [witnessCor2Vec_apply, witnessCor2Mat_apply, h10, ↓reduceIte,
        coe_lukasiewiczBiResid, Set.Icc.coe_zero, coe_halfUnitInterval]
      norm_num
    change max (lukasiewiczBiResid (witnessCor2Vec 0) (witnessCor2Mat 0 0))
        (lukasiewiczBiResid (witnessCor2Vec 1) (witnessCor2Mat 1 0)) = halfUnitInterval
    rw [h0, h1, max_eq_right]
    rw [← Subtype.coe_le_coe, coe_quarterUnitInterval, coe_halfUnitInterval]
    norm_num
  exact ⟨hmax, hmin, fun S T ↦ corollary2_freCol_lt_diffMaxCol _ _ 0 hmax hmin S T, hdiff⟩

/-- Intended-domain vector `(1/4, 1/2)` on `Fin 2` for the repaired exact interpolation
witness. -/
noncomputable def witnessThm2Vec : Fin 2 → unitInterval :=
  fun i ↦ if i = 0 then quarterUnitInterval else halfUnitInterval

/-- Evaluation of `witnessThm2Vec`. -/
@[simp, grind =]
lemma witnessThm2Vec_apply (i : Fin 2) :
    witnessThm2Vec i = if i = 0 then quarterUnitInterval else halfUnitInterval := rfl

/-- Intended-domain `2 × 1` matrix with entries `(1/2, 3/4)` for the repaired exact interpolation
witness. -/
noncomputable def witnessThm2Mat : Matrix (Fin 2) (Fin 1) unitInterval :=
  Matrix.of fun i _ ↦ if i = 0 then halfUnitInterval else threeQuartersUnitInterval

/-- Entrywise evaluation of `witnessThm2Mat`. -/
@[simp, grind =]
lemma witnessThm2Mat_apply (i : Fin 2) (j : Fin 1) :
    witnessThm2Mat i j = if i = 0 then halfUnitInterval else threeQuartersUnitInterval := rfl

/-- Intended-domain `Fin 2 × Fin 1` witness for the repaired exact interpolation theorem: both rows
have nonzero $\min$ entries (`1/4` and `1/2`), `freMaxCol TNorm.godel = 1/2 < 1`, the unique
interpolating weight `interpWeightCol` equals `1/2`, `convexMaxDrastic halfUnitInterval` fails
`IsSNorm`, and `convexMaxDrasticAgg halfUnitInterval` recovers `diffMaxCol = 3/4`. -/
theorem witness_repaired_theorem2_fin2_fin1 :
    (∀ j : Fin 1, ∃ i₁ i₂ : Fin 2, i₁ ≠ i₂ ∧
      min (witnessThm2Vec i₁) (witnessThm2Mat i₁ j) ≠ 0 ∧
      min (witnessThm2Vec i₂) (witnessThm2Mat i₂ j) ≠ 0) ∧
      freMaxCol TNorm.godel witnessThm2Vec witnessThm2Mat 0 < 1 ∧
      interpWeightCol witnessThm2Vec witnessThm2Mat 0 = halfUnitInterval ∧
      ¬ IsSNorm (convexMaxDrastic halfUnitInterval) ∧
      convexMaxDrasticAgg (interpWeightCol witnessThm2Vec witnessThm2Mat 0)
        (fun i ↦ min (witnessThm2Vec i) (witnessThm2Mat i 0)) =
        diffMaxCol witnessThm2Vec witnessThm2Mat 0 := by
  have hle_qh : quarterUnitInterval ≤ halfUnitInterval := by
    rw [← Subtype.coe_le_coe, coe_quarterUnitInterval, coe_halfUnitInterval]
    norm_num
  have hle_ht : halfUnitInterval ≤ threeQuartersUnitInterval := by
    rw [← Subtype.coe_le_coe, coe_halfUnitInterval, coe_threeQuartersUnitInterval]
    norm_num
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hmin0 : min (witnessThm2Vec 0) (witnessThm2Mat 0 0) ≠ 0 := by
    simp only [witnessThm2Vec_apply, witnessThm2Mat_apply, ↓reduceIte, min_eq_left hle_qh]
    norm_num [Subtype.ext_iff]
  have hmin1 : min (witnessThm2Vec 1) (witnessThm2Mat 1 0) ≠ 0 := by
    simp only [witnessThm2Vec_apply, witnessThm2Mat_apply, h10, ↓reduceIte, min_eq_left hle_ht]
    exact halfUnitInterval_ne_zero
  have htwo : ∀ j : Fin 1, ∃ i₁ i₂ : Fin 2, i₁ ≠ i₂ ∧
      min (witnessThm2Vec i₁) (witnessThm2Mat i₁ j) ≠ 0 ∧
      min (witnessThm2Vec i₂) (witnessThm2Mat i₂ j) ≠ 0 := fun j ↦ by
    fin_cases j
    exact ⟨0, 1, by decide, hmin0, hmin1⟩
  have huniv : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by
    ext i
    fin_cases i <;> simp
  have hfmax : freMaxCol TNorm.godel witnessThm2Vec witnessThm2Mat 0 = halfUnitInterval := by
    rw [freMaxCol_apply, huniv, Finset.sup_insert, Finset.sup_singleton]
    simp only [TNorm.godel_apply, witnessThm2Vec_apply, witnessThm2Mat_apply, ↓reduceIte, h10,
      min_eq_left hle_qh, min_eq_left hle_ht]
    exact max_eq_right hle_qh
  have hlt : freMaxCol TNorm.godel witnessThm2Vec witnessThm2Mat 0 < 1 := by
    rw [hfmax]
    exact halfUnitInterval_lt_one
  have hdiff : diffMaxCol witnessThm2Vec witnessThm2Mat 0 = threeQuartersUnitInterval := by
    rw [diffMaxCol_apply, huniv, Finset.sup_insert, Finset.sup_singleton]
    have h0 : lukasiewiczBiResid (witnessThm2Vec 0) (witnessThm2Mat 0 0) =
        threeQuartersUnitInterval := by
      apply Subtype.ext
      simp only [witnessThm2Vec_apply, witnessThm2Mat_apply, ↓reduceIte,
        coe_lukasiewiczBiResid, coe_quarterUnitInterval, coe_halfUnitInterval]
      norm_num
    have h1 : lukasiewiczBiResid (witnessThm2Vec 1) (witnessThm2Mat 1 0) =
        threeQuartersUnitInterval := by
      apply Subtype.ext
      simp only [witnessThm2Vec_apply, witnessThm2Mat_apply, h10, ↓reduceIte,
        coe_lukasiewiczBiResid, coe_halfUnitInterval, coe_threeQuartersUnitInterval]
      norm_num
    change max (lukasiewiczBiResid (witnessThm2Vec 0) (witnessThm2Mat 0 0))
        (lukasiewiczBiResid (witnessThm2Vec 1) (witnessThm2Mat 1 0)) = threeQuartersUnitInterval
    rw [h0, h1, max_self]
  have hw : interpWeightCol witnessThm2Vec witnessThm2Mat 0 = halfUnitInterval := by
    symm
    refine eq_interpWeightCol_of_convexMaxDrasticAgg_eq witnessThm2Vec witnessThm2Mat 0
      halfUnitInterval (htwo 0) hlt ?_
    rw [convexMaxDrasticAgg_min_eq_convexComb,
      freCol_drastic_godel_eq_one_of_two_ne_zero witnessThm2Vec witnessThm2Mat 0 (htwo 0), hfmax,
      hdiff]
    apply Subtype.ext
    rw [Set.Icc.coe_convexComb, Set.Icc.coe_one, coe_halfUnitInterval,
      coe_threeQuartersUnitInterval]
    norm_num
  exact ⟨htwo, hlt, hw,
    not_isSNorm_convexMaxDrastic zero_lt_halfUnitInterval halfUnitInterval_lt_one,
    repaired_theorem2_exact_interpolation witnessThm2Vec witnessThm2Mat htwo 0⟩

/-- Asymmetric `Fin 2 × Fin 1` witness distinguishing the repaired weight `(c - b)/(c - a) = 1/3`
from the swapped ratio `(b - a)/(c - a) = 2/3`: here `freMaxCol TNorm.godel = 1/4`,
`diffMaxCol = 3/4`, `freCol SNorm.drastic TNorm.godel = 1`, `interpWeightCol = 1/3`, and weight
`2/3` produces `1/2 ≠ 3/4`. -/
theorem witness_theorem2_weight_swap_fin2_fin1 :
    let x : Fin 2 → unitInterval := fun _ ↦ quarterUnitInterval
    let A : Matrix (Fin 2) (Fin 1) unitInterval := Matrix.of fun _ _ ↦ halfUnitInterval
    let swapLam : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
    let thirdLam : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
    interpWeightCol x A 0 = thirdLam ∧
      convexMaxDrasticAgg thirdLam (fun i ↦ min (x i) (A i 0)) = diffMaxCol x A 0 ∧
      convexMaxDrasticAgg swapLam (fun i ↦ min (x i) (A i 0)) ≠ diffMaxCol x A 0 := by
  intro x A swapLam thirdLam
  have hle_qh : quarterUnitInterval ≤ halfUnitInterval := by
    rw [← Subtype.coe_le_coe, coe_quarterUnitInterval, coe_halfUnitInterval]
    norm_num
  have hmin : ∀ i : Fin 2, min (x i) (A i 0) = quarterUnitInterval := fun _ ↦
    min_eq_left hle_qh
  have hmin_ne : quarterUnitInterval ≠ 0 := by norm_num [Subtype.ext_iff]
  have htwo : ∃ i₁ i₂ : Fin 2, i₁ ≠ i₂ ∧ min (x i₁) (A i₁ 0) ≠ 0 ∧ min (x i₂) (A i₂ 0) ≠ 0 :=
    ⟨0, 1, by decide, by rw [hmin 0]; exact hmin_ne, by rw [hmin 1]; exact hmin_ne⟩
  have huniv : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by
    ext i
    fin_cases i <;> simp
  have hfmax : freMaxCol TNorm.godel x A 0 = quarterUnitInterval := by
    rw [freMaxCol_apply, huniv, Finset.sup_insert, Finset.sup_singleton]
    simp only [TNorm.godel_apply, hmin 0, hmin 1, max_self]
  have hdiff : diffMaxCol x A 0 = threeQuartersUnitInterval := by
    have hpt : ∀ i : Fin 2, lukasiewiczBiResid (x i) (A i 0) = threeQuartersUnitInterval :=
      fun _ ↦ Subtype.ext (by
        simp only [x, A, Matrix.of_apply, coe_lukasiewiczBiResid, coe_quarterUnitInterval,
          coe_halfUnitInterval, coe_threeQuartersUnitInterval]
        norm_num)
    rw [diffMaxCol_apply, huniv, Finset.sup_insert, Finset.sup_singleton, hpt 0, hpt 1, max_self]
  have hfc : freCol SNorm.drastic TNorm.godel x A 0 = 1 :=
    freCol_drastic_godel_eq_one_of_two_ne_zero x A 0 htwo
  have hlt : freMaxCol TNorm.godel x A 0 < 1 := by
    rw [hfmax, ← Subtype.coe_lt_coe, coe_quarterUnitInterval, Set.Icc.coe_one]
    norm_num
  have hthird : convexMaxDrasticAgg thirdLam (fun i ↦ min (x i) (A i 0)) = diffMaxCol x A 0 := by
    rw [convexMaxDrasticAgg_min_eq_convexComb, hfc, hfmax, hdiff]
    apply Subtype.ext
    rw [Set.Icc.coe_convexComb, Set.Icc.coe_one, coe_quarterUnitInterval,
      coe_threeQuartersUnitInterval]
    norm_num [thirdLam]
  have hw : interpWeightCol x A 0 = thirdLam :=
    (eq_interpWeightCol_of_convexMaxDrasticAgg_eq x A 0 thirdLam htwo hlt hthird).symm
  have hswap : convexMaxDrasticAgg swapLam (fun i ↦ min (x i) (A i 0)) ≠ diffMaxCol x A 0 := by
    intro heq
    have hv := congrArg Subtype.val heq
    rw [convexMaxDrasticAgg_min_eq_convexComb, hfc, hfmax, hdiff, Set.Icc.coe_convexComb,
      Set.Icc.coe_one, coe_quarterUnitInterval, coe_threeQuartersUnitInterval] at hv
    norm_num [swapLam] at hv
  exact ⟨hw, hthird, hswap⟩

end ConcreteWitnesses

end Papers.arxiv_2207_12183
