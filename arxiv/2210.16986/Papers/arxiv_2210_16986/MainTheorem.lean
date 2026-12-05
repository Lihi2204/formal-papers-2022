module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhou, Feng Qi, Zhigang Hua, Daohong
   Jian, Ziqi Liu, Hua Wu, Xingwen Zhang, Shuang Yang, "A Practical Distributed ADMM Solver for
   Billion-Scale Generalized Assignment Problems", arXiv:2210.16986,
   https://arxiv.org/abs/2210.16986. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16986.BregmanDecomposition
public import Papers.arxiv_2210_16986.ObjectivesAndRounding
public import Papers.arxiv_2210_16986.SimplexQP

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Distributed Bregman ADMM Theorems and Joint Non-Vacuity Witnesses

Connects the full pipeline of Jun Zhou, Feng Qi, Zhigang Hua, Daohong Jian, Ziqi Liu, Hua Wu,
Xingwen Zhang, and Shuang Yang, *"A Practical Distributed ADMM Solver for Billion-Scale
Generalized Assignment Problems"* (`arXiv:2210.16986`): Bregman decomposition (Section 3.2),
parallel per-item accelerated simplex QP solving (Section 3.3), concrete quadratic and
logarithmic Bregman generators (Section 4.1), randomized rounding (Section 3.4), and financial
marketing PSI (Section 5.1).

## Main results

* `Papers.arxiv_2210_16986.bregmanStep1_quadSurrogate_exact_solution`: for any item-separable
  quadratic surrogate `g(X) = ∑ i, ∑ j, a_{ij} x_{ij}^2` (`a_{ij} ≥ 0`, `β > 0`) on the
  simplex-constrained continuous relaxation, solving each item independently via `solveSimplexQP`
  produces the unique global minimizer of the full Bregman-regularized Step 1 objective
  (Eq. `ADMMS1c`, `main.tex:400–402`).
* `Papers.arxiv_2210_16986.bregman_quadObj_generator_convex`,
  `Papers.arxiv_2210_16986.bregman_logObj_generator_convex`: convexity of the total Bregman
  generator `Ω = Ω₁ + Ω₂` for both Section 4.1 objectives under the repaired parameter bounds.
* `Papers.arxiv_2210_16986.endToEnd_badmm_nonvacuous`: unconditional non-degenerate
  intended-domain witness on `I = Fin 3`, `J = Fin 2`, `S = Fin 3` inhabiting all main theorems.
-/

public section

namespace Papers.arxiv_2210_16986

open scoped Matrix

/-- Per-item parallel Bregman Step 1 update matrix produced by running Section 3.3's exact
sub-simplex QP solver `solveSimplexQP` independently on each item `i : I`
(`main.tex:442–505`). -/
noncomputable def parallelSimplexStep1Update {I J S : Type*}
    [Fintype I] [Fintype J] [Fintype S]
    (a : Matrix I J ℝ) (gradF gradG : Matrix I J ℝ → Matrix I J ℝ)
    (C : MergedConstraints I J S) (ρ β : ℝ) (Xt : Matrix I J ℝ) : Matrix I J ℝ :=
  let B := bregmanLinearCoeff gradF gradG C ρ Xt
  Matrix.of fun i j ↦
    solveSimplexQP (fun k ↦ a i k + β) (fun k ↦ B i k - 2 * β * Xt i k) j

/-- Row-wise formula for `parallelSimplexStep1Update`. -/
theorem parallelSimplexStep1Update_row {I J S : Type*}
    [Fintype I] [Fintype J] [Fintype S]
    (a : Matrix I J ℝ) (gradF gradG : Matrix I J ℝ → Matrix I J ℝ)
    (C : MergedConstraints I J S) (ρ β : ℝ) (Xt : Matrix I J ℝ) (i : I) :
    parallelSimplexStep1Update a gradF gradG C ρ β Xt i =
      solveSimplexQP (fun k ↦ a i k + β)
        (fun k ↦ bregmanLinearCoeff gradF gradG C ρ Xt i k - 2 * β * Xt i k) := by
  rfl

/-- End-to-end exactness of the distributed Bregman ADMM Step 1 solver (Sections 3.2–3.3,
Eqs. `ADMMS1c`, `ADMMS1z`, `ADMMS1y`, `ADMMS1g`–`ADMMS1m`): for any separable quadratic surrogate
`g(X) = ∑ i, ∑ j, a_{ij} x_{ij}^2` with `a_{ij} ≥ 0` and `β > 0`, on the simplex-constrained
continuous relaxation (`h_i(x_i) = ∑ j, x_{ij} - 1 ≤ 0`, `0 ≤ x_{ij} ≤ 1`), the parallel row-wise
update `X* = parallelSimplexStep1Update a gradF gradG C ρ β Xt` is feasible and is the unique
global minimizer of the full Bregman-regularized Step 1 objective `bregmanStep1Obj` (Eq. `ADMMS1c`).
-/
theorem bregmanStep1_quadSurrogate_exact_solution {I J S : Type*}
    [Fintype I] [Fintype J] [Fintype S]
    (f : Matrix I J ℝ → ℝ) (a : Matrix I J ℝ)
    (ha : ∀ i j, 0 ≤ a i j)
    (gradF gradG : Matrix I J ℝ → Matrix I J ℝ)
    (C : MergedConstraints I J S) (ρ : ℝ) {β : ℝ} (hβ : 0 < β) (Xt : Matrix I J ℝ) :
    let g : Matrix I J ℝ → ℝ := fun X ↦ ∑ i : I, ∑ j : J, a i j * (X i j) ^ 2
    let h : I → (J → ℝ) → ℝ := fun _ x ↦ ∑ j : J, x j - 1
    let Xstar := parallelSimplexStep1Update a gradF gradG C ρ β Xt
    ((∀ i, Xstar i ∈ subSimplex J) ∧
      (∀ i, h i (Xstar i) ≤ 0) ∧
      MatrixSatisfiesMode .continuous Xstar) ∧
    (∀ X, bregmanStep1Obj f g gradF gradG h .continuous C ρ β Xt Xstar ≤
      bregmanStep1Obj f g gradF gradG h .continuous C ρ β Xt X) ∧
    (∀ X, bregmanStep1Obj f g gradF gradG h .continuous C ρ β Xt X ≤
      bregmanStep1Obj f g gradF gradG h .continuous C ρ β Xt Xstar → X = Xstar) := by
  intro g h Xstar
  set B := bregmanLinearCoeff gradF gradG C ρ Xt
  have hγ : ∀ i j, 0 < a i j + β := fun i j ↦ add_pos_of_nonneg_of_pos (ha i j) hβ
  have hrow_eq_solve : ∀ i : I,
      Xstar i = solveSimplexQP (fun k ↦ a i k + β) (fun k ↦ B i k - 2 * β * Xt i k) := fun i ↦
    parallelSimplexStep1Update_row a gradF gradG C ρ β Xt i
  have hrow_mem : ∀ i : I, Xstar i ∈ subSimplex J := fun i ↦ by
    rw [hrow_eq_solve i]
    exact solveSimplexQP_mem_subSimplex (hγ i)
  have hloc_star : ∀ i : I, h i (Xstar i) ≤ 0 := fun i ↦ by
    have hsum := (mem_subSimplex_iff.mp (hrow_mem i)).2
    change ∑ j : J, Xstar i j - 1 ≤ 0
    linarith
  have hmode_star : MatrixSatisfiesMode .continuous Xstar :=
    matrixSatisfiesMode_iff.mpr fun i j ↦
      AssignmentMode.satisfies_continuous_iff.mpr
        ⟨(mem_subSimplex_iff.mp (hrow_mem i)).1 j, mem_subSimplex_le_one (hrow_mem i) j⟩
  -- Rewrite `decomposedStep1SmoothObj` as the sum over items of `itemSubproblemObj`.
  have hdecomp_sum : ∀ X : Matrix I J ℝ,
      decomposedStep1SmoothObj g gradF gradG C ρ β Xt X =
        ∑ i : I, itemSubproblemObj (fun j ↦ a i j) (fun j ↦ B i j) β (Xt i) (X i) := by
    intro X
    rw [decomposedStep1SmoothObj_eq_linearCoeff, hadamardSum_eq_sum_mul,
      trace_transpose_mul_self_eq_sum_sq, Finset.mul_sum]
    simp only [itemSubproblemObj_eq_sum, g, B, Matrix.sub_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
  have hrow_min : ∀ (i : I) (x : J → ℝ), x ∈ subSimplex J →
      itemSubproblemObj (fun j ↦ a i j) (fun j ↦ B i j) β (Xt i) (Xstar i) ≤
        itemSubproblemObj (fun j ↦ a i j) (fun j ↦ B i j) β (Xt i) x := by
    intro i x hx
    rw [itemSubproblemObj_eq_simplexQPObj_add_const, itemSubproblemObj_eq_simplexQPObj_add_const,
      hrow_eq_solve i]
    have hmin : simplexQPObj (fun k ↦ a i k + β) (fun k ↦ B i k - 2 * β * Xt i k)
        (solveSimplexQP (fun k ↦ a i k + β) (fun k ↦ B i k - 2 * β * Xt i k)) ≤
        simplexQPObj (fun k ↦ a i k + β) (fun k ↦ B i k - 2 * β * Xt i k) x :=
      solveSimplexQP_isMinOn (γ := fun k ↦ a i k + β)
        (η := fun k ↦ B i k - 2 * β * Xt i k) (hγ i) hx
    linarith
  have hrow_uniq : ∀ (i : I) (x : J → ℝ), x ∈ subSimplex J →
      itemSubproblemObj (fun j ↦ a i j) (fun j ↦ B i j) β (Xt i) x ≤
        itemSubproblemObj (fun j ↦ a i j) (fun j ↦ B i j) β (Xt i) (Xstar i) →
      x = Xstar i := by
    intro i x hx hle
    rw [itemSubproblemObj_eq_simplexQPObj_add_const,
      itemSubproblemObj_eq_simplexQPObj_add_const] at hle
    rw [hrow_eq_solve i] at hle ⊢
    exact solveSimplexQP_unique (hγ i) hx (by linarith)
  have hdecomp_star :
      decomposedStep1Obj g gradF gradG h .continuous C ρ β Xt Xstar =
        (decomposedStep1SmoothObj g gradF gradG C ρ β Xt Xstar : EReal) :=
    decomposedStep1Obj_eq_coe_of_valid g gradF gradG h .continuous C ρ β Xt Xstar
      hloc_star hmode_star
  have hmin_decomp : ∀ X,
      decomposedStep1Obj g gradF gradG h .continuous C ρ β Xt Xstar ≤
        decomposedStep1Obj g gradF gradG h .continuous C ρ β Xt X := by
    intro X
    by_cases hX : (∀ i, h i (X i) ≤ 0) ∧ MatrixSatisfiesMode .continuous X
    · rw [hdecomp_star,
        decomposedStep1Obj_eq_coe_of_valid g gradF gradG h .continuous C ρ β Xt X hX.1 hX.2,
        EReal.coe_le_coe_iff, hdecomp_sum, hdecomp_sum]
      refine Finset.sum_le_sum fun i _ ↦ hrow_min i (X i) ?_
      refine mem_subSimplex_iff.mpr ⟨fun j ↦
        (AssignmentMode.satisfies_continuous_iff.mp (matrixSatisfiesMode_iff.mp hX.2 i j)).1, ?_⟩
      have hi := hX.1 i
      change ∑ j : J, X i j - 1 ≤ 0 at hi
      linarith
    · rw [decomposedStep1Obj_eq_top_of_invalid g gradF gradG h .continuous C ρ β Xt X hX]
      exact le_top
  refine ⟨⟨hrow_mem, hloc_star, hmode_star⟩,
    (bregmanStep1_isMin_iff_decomposed f g gradF gradG h .continuous C ρ β Xt Xstar).mpr
      hmin_decomp,
    fun X hle ↦ ?_⟩
  rw [bregmanStep1Obj_eq_decomposed_add_const, bregmanStep1Obj_eq_decomposed_add_const] at hle
  have hle_decomp :
      decomposedStep1Obj g gradF gradG h .continuous C ρ β Xt X ≤
        decomposedStep1Obj g gradF gradG h .continuous C ρ β Xt Xstar := by
    have hcancel : ∀ a b : EReal, ∀ c : ℝ, a + (c : EReal) ≤ b + (c : EReal) → a ≤ b := by
      intro a b c hab
      induction a <;> induction b <;> simp [← EReal.coe_add] at hab ⊢
      linarith
    exact hcancel _ _ _ hle
  have hXfeas : (∀ i, h i (X i) ≤ 0) ∧ MatrixSatisfiesMode .continuous X := by
    by_contra hnf
    rw [decomposedStep1Obj_eq_top_of_invalid g gradF gradG h .continuous C ρ β Xt X hnf,
      hdecomp_star] at hle_decomp
    exact EReal.coe_ne_top _ (top_le_iff.mp hle_decomp)
  have hXrow : ∀ i : I, X i ∈ subSimplex J := fun i ↦
    mem_subSimplex_iff.mpr ⟨fun j ↦
      (AssignmentMode.satisfies_continuous_iff.mp (matrixSatisfiesMode_iff.mp hXfeas.2 i j)).1,
      by have hi := hXfeas.1 i; change ∑ j : J, X i j - 1 ≤ 0 at hi; linarith⟩
  rw [decomposedStep1Obj_eq_coe_of_valid g gradF gradG h .continuous C ρ β Xt X hXfeas.1 hXfeas.2,
    hdecomp_star, EReal.coe_le_coe_iff, hdecomp_sum, hdecomp_sum] at hle_decomp
  have hsum_eq :
      ∑ i : I, itemSubproblemObj (fun j ↦ a i j) (fun j ↦ B i j) β (Xt i) (Xstar i) =
        ∑ i : I, itemSubproblemObj (fun j ↦ a i j) (fun j ↦ B i j) β (Xt i) (X i) :=
    le_antisymm (Finset.sum_le_sum fun i _ ↦ hrow_min i (X i) (hXrow i)) hle_decomp
  ext i j
  have hi_eq := (Finset.sum_eq_sum_iff_of_le
    (fun k _ ↦ hrow_min k (X k) (hXrow k))).mp hsum_eq i (Finset.mem_univ i)
  have hrow_eq : X i = Xstar i := hrow_uniq i (X i) (hXrow i) (le_of_eq hi_eq.symm)
  exact congr_fun hrow_eq j

/-- Total Bregman generator `Ω = Ω₁ + Ω₂` is convex on `Matrix I J ℝ` for the Section 4.1.1
quadratic objective under the repaired bounds `c ≥ |I|`, `|w_{s,i}| ≤ 1`, `ρ ≥ 0`, and
`β ≥ (ρ / 2) |I| |S|`. -/
theorem bregman_quadObj_generator_convex {I J S : Type*}
    [Fintype I] [Fintype J] [Fintype S]
    (C : MergedConstraints I J S) {c ρ β : ℝ}
    (hc : (Fintype.card I : ℝ) ≤ c) (hρ : 0 ≤ ρ)
    (hw : ∀ s i, |C.coeff s i| ≤ 1)
    (hβ : (ρ / 2) * (Fintype.card I : ℝ) * (Fintype.card S : ℝ) ≤ β)
    (ω : J → I → ℝ) (α : J → ℝ) :
    ConvexOn ℝ Set.univ (fun X ↦ quadOmega1 c ω α X + omega2 C ρ β X) :=
  (quadOmega1_convexOn hc ω α).add (omega2_convexOn_of_abs_le_one C hρ hw hβ)

/-- Total Bregman generator `Ω = Ω₁ + Ω₂` is convex on `[0, 1]^{I × J}` for the Section 4.1.2
logarithmic objective under the repaired bounds `c ≥ |I|`, `ω_{j,i} ≥ 0`, `α_j > 0`,
`|w_{s,i}| ≤ 1`, `ρ ≥ 0`, and `β ≥ (ρ / 2) |I| |S|`. -/
theorem bregman_logObj_generator_convex {I J S : Type*}
    [Fintype I] [Fintype J] [Fintype S]
    (C : MergedConstraints I J S) {c ρ β : ℝ}
    (hc : (Fintype.card I : ℝ) ≤ c) (hρ : 0 ≤ ρ)
    (hw : ∀ s i, |C.coeff s i| ≤ 1)
    (hβ : (ρ / 2) * (Fintype.card I : ℝ) * (Fintype.card S : ℝ) ≤ β)
    {ω : J → I → ℝ} {α : J → ℝ} (hω : ∀ j i, 0 ≤ ω j i) (hα : ∀ j, 0 < α j) :
    ConvexOn ℝ (unitBox I J) (fun X ↦ logOmega1 c ω α X + omega2 C ρ β X) :=
  (logOmega1_convexOn_unitBox hc hω hα).add
    ((omega2_convexOn_of_abs_le_one C hρ hw hβ).subset (Set.subset_univ _) (convex_unitBox I J))

/-- Unconditional non-degenerate intended-domain witness on `I = Fin 3`, `J = Fin 2`, `S = Fin 3`
(`M = 2`, `N = 1`) jointly inhabiting the Bregman convexity bounds for both Section 4.1 objectives,
the parallel simplex QP Step 1 solution, randomized rounding unbiasedness, and zero-PSI target
matching. -/
theorem endToEnd_badmm_nonvacuous :
    ∃ (C : MergedConstraints (Fin 3) (Fin 2) (Fin 3))
      (a : Matrix (Fin 3) (Fin 2) ℝ)
      (ω : Fin 2 → Fin 3 → ℝ) (α : Fin 2 → ℝ) (ρ β : ℝ)
      (Xt Xstar : Matrix (Fin 3) (Fin 2) ℝ)
      (hXstar : ∀ i, Xstar i ∈ subSimplex (Fin 2)),
      0 < ρ ∧ 0 < β ∧ (∀ i j, 0 ≤ a i j) ∧
      ConvexOn ℝ Set.univ (fun X ↦ quadOmega1 3 ω α X + omega2 C ρ β X) ∧
      ConvexOn ℝ (unitBox (Fin 3) (Fin 2)) (fun X ↦ logOmega1 3 ω α X + omega2 C ρ β X) ∧
      (let g : Matrix (Fin 3) (Fin 2) ℝ → ℝ := fun X ↦ ∑ i, ∑ j, a i j * (X i j) ^ 2
       let h : Fin 3 → (Fin 2 → ℝ) → ℝ := fun _ x ↦ ∑ j, x j - 1
       ∀ X, bregmanStep1Obj (quadObj ω α) g (fun _ ↦ 0) (fun _ ↦ 0) h .continuous C ρ β Xt Xstar ≤
         bregmanStep1Obj (quadObj ω α) g (fun _ ↦ 0) (fun _ ↦ 0) h .continuous C ρ β Xt X) ∧
      (∀ j,
        let grp : Fin 3 → Fin 2 := fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩
        let M1 : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
        let Xunif : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 3 : ℝ)
        marketingPSI grp M1 (fun _ ↦ 1)
          (fun j' k ↦ marketingGroupShare grp M1 (fun _ ↦ 1) Xunif j' k) Xunif = 0 ∧
        ∑ i : Fin 3, C.coeff 0 i *
          (∑ o : Option (Fin 2), (rowRoundingPMF (hXstar i) o).toReal * optionToBinaryVec o j) =
          (Xstarᵀ *ᵥ C.coeff 0) j) := by
  let C : MergedConstraints (Fin 3) (Fin 2) (Fin 3) := {
    coeff := fun s i ↦ if s.val = 0 then (if i.val = 0 then 1 / 2 else 1) else -1 / 2
    target := fun _ _ ↦ 1
    dual := fun _ _ ↦ 0
  }
  let a : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 2
  let ω : Fin 2 → Fin 3 → ℝ := fun j i ↦ if j.val = 0 then (i.val + 1) / 4 else 1 / 2
  let α : Fin 2 → ℝ := fun _ ↦ 1
  let ρ : ℝ := 1 / 2
  let β : ℝ := 9 / 4
  let Xt : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 4
  have hρ : 0 < ρ := by norm_num [ρ]
  have hβ : 0 < β := by norm_num [β]
  have ha : ∀ i j, 0 ≤ a i j := fun _ _ ↦ by simp [a]
  have hw : ∀ s i, |C.coeff s i| ≤ 1 := fun s i ↦ by
    fin_cases s <;> fin_cases i <;> simp [C] <;> norm_num
  have hω : ∀ j i, 0 ≤ ω j i := fun j i ↦ by
    fin_cases j <;> fin_cases i <;> simp [ω] <;> norm_num
  have hα : ∀ j, 0 < α j := fun _ ↦ by norm_num [α]
  have hβ_ge3 : (ρ / 2) * (Fintype.card (Fin 3) : ℝ) * (Fintype.card (Fin 3) : ℝ) ≤ β := by
    norm_num [ρ, β]
  have hquad_conv :
      ConvexOn ℝ Set.univ (fun X ↦ quadOmega1 3 ω α X + omega2 C ρ β X) :=
    bregman_quadObj_generator_convex C (by norm_num) (le_of_lt hρ) hw hβ_ge3 ω α
  have hlog_conv :
      ConvexOn ℝ (unitBox (Fin 3) (Fin 2)) (fun X ↦ logOmega1 3 ω α X + omega2 C ρ β X) :=
    bregman_logObj_generator_convex C (by norm_num) (le_of_lt hρ) hw hβ_ge3 hω hα
  let Xstar : Matrix (Fin 3) (Fin 2) ℝ :=
    parallelSimplexStep1Update a (fun _ ↦ 0) (fun _ ↦ 0) C ρ β Xt
  have hstep1 :=
    bregmanStep1_quadSurrogate_exact_solution (quadObj ω α) a ha (fun _ ↦ 0) (fun _ ↦ 0) C ρ hβ Xt
  have hXstar : ∀ i : Fin 3, Xstar i ∈ subSimplex (Fin 2) := hstep1.1.1
  have hmin_star := hstep1.2.1
  let grp : Fin 3 → Fin 2 := fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩
  let M1 : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let Xunif : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 3 : ℝ)
  have hshare_pos : ∀ j k, 0 < marketingGroupShare grp M1 (fun _ ↦ 1) Xunif j k := by
    intro j k
    rw [marketingGroupShare_eq, div_one]
    have hmem : ∃ i : Fin 3, grp i = k := by
      fin_cases k
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    rcases hmem with ⟨i₀, hi₀⟩
    exact Finset.sum_pos' (fun i _ ↦ by simp [M1, Xunif])
      ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩, by simp [M1, Xunif]⟩
  have hpsi0 :
      marketingPSI grp M1 (fun _ ↦ 1)
        (fun j' k ↦ marketingGroupShare grp M1 (fun _ ↦ 1) Xunif j' k) Xunif = 0 :=
    (marketingPSI_eq_zero_iff _ _ _ _ _ hshare_pos hshare_pos).mpr (fun _ _ ↦ rfl)
  refine ⟨C, a, ω, α, ρ, β, Xt, Xstar, hXstar, hρ, hβ, ha, hquad_conv, hlog_conv, hmin_star,
    fun j ↦ ⟨hpsi0, ?_⟩⟩
  exact rounding_preserves_linear_constraints_in_expectation hXstar (C.coeff 0) j

end Papers.arxiv_2210_16986
