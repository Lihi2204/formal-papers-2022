module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ibrahim Ekren, Xin Zhang,
   "A PDE approach for regret bounds under partial monitoring", arXiv:2209.01256,
   https://arxiv.org/abs/2209.01256. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01256.WassersteinExpansion
public import Papers.arxiv_2209_01256.TaylorRemainder
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# First-Order Minimax Identity, Balanced Strategies, and Wasserstein PDE Operators

This module formalizes the first-order minimax identity, balanced adversary
strategies (`\label{rmk:balanced}`(i)), the Wasserstein PDE operators (`\label{eq:originalPDE}`,
Remark 3.1(iii)), and the positive semidefinite diffusion covariances
and Hamilton–Jacobi–Bellman trace representation (`\label{eq:wpde3}`, Remark 4.2) of Bayraktar,
Ekren, and Zhang, *A PDE approach for regret bounds under partial monitoring* (`arXiv:2209.01256`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_01256.firstOrderForm`,
  `Papers.arxiv_2209_01256.firstOrderForm_eq_minimax`: first-order minimax bilinear form.
- `Papers.arxiv_2209_01256.IsBalancedAdv`,
  `Papers.arxiv_2209_01256.balanced_firstOrder_vanishes`,
  `Papers.arxiv_2209_01256.sup_firstOrderForm_pos_of_ne`,
  `Papers.arxiv_2209_01256.minimax_firstOrder_eq_zero`: balanced strategies
  (`\label{rmk:balanced}`(i)) and characterization of the optimal forecaster law $b = D_m u$.
- `Papers.arxiv_2209_01256.stepSecondMoment`,
  `Papers.arxiv_2209_01256.trace_mul_stepSecondMoment`,
  `Papers.arxiv_2209_01256.pdeGeneratorAt`,
  `Papers.arxiv_2209_01256.pdeOperator`,
  `Papers.arxiv_2209_01256.pdeUpperOperator`,
  `Papers.arxiv_2209_01256.pdeOperator_le_pdeUpperOperator`,
  `lipschitz_pdeUpperOperator`: Wasserstein PDE operators and Lipschitz continuity (Remark
  3.1(iii)).
- `Papers.arxiv_2209_01256.sigmaMat`,
  `Papers.arxiv_2209_01256.sigmaTildeMat`,
  `Papers.arxiv_2209_01256.sigmaMat_posSemidef`,
  `Papers.arxiv_2209_01256.sigmaTildeMat_posSemidef`,
  `Papers.arxiv_2209_01256.wassersteinHessian`,
  `Papers.arxiv_2209_01256.pdeGeneratorAt_eq_trace_wpde3`: positive semidefinite diffusion
  matrices and Hamilton–Jacobi–Bellman trace equation (`\label{eq:wpde3}`, Remark 4.2).

## Source correspondence

- Sec. 3, Eq. `\label{eq:minimax}` & Rmk. `\label{rmk:balanced}`(i): `firstOrderForm`,
  `firstOrderForm_eq_minimax`, `IsBalancedAdv`, `balanced_firstOrder_vanishes`,
  `sup_firstOrderForm_pos_of_ne`, `minimax_firstOrder_eq_zero`.
- Sec. 3, Eqs. `\label{eq:originalPDE}`, `\label{eq:originalPDEu}` &
  Rmk. `\label{rmk:balanced}`(iii): `stepSecondMoment`, `trace_mul_stepSecondMoment`,
  `pdeGeneratorAt`, `pdeOperator`, `pdeUpperOperator`, `pdeOperator_le_pdeUpperOperator`,
  `lipschitz_pdeUpperOperator`.
- Sec. 4, Rmk. 4.2 (Eqs. `\label{eq:originalPDE2}`): `sigmaMat`,
  `sigmaTildeMat`, `sigmaMat_posSemidef`, `sigmaTildeMat_posSemidef`, `wassersteinHessian`,
  `pdeGeneratorAt_eq_trace_wpde3`.

## Formalization Notes

None (note that Remark 4.2 Eq. `\label{eq:wpde3}` is formalized directly with the exact
$\hat{a}(i)$ and $\hat{a}(-i)$ weights of Eq. `\label{eq:originalPDEu}`, avoiding the typo
in intermediate display Eq. `\label{eq:originalPDE2}`; see `Errata.lean`).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace BigOperators Matrix.Norms.Frobenius

namespace Papers.arxiv_2209_01256

private abbrev E (K : ℕ) : Type := EuclideanSpace ℝ (Fin K)
private abbrev Mat (K : ℕ) : Type := Matrix (Fin K) (Fin K) ℝ

/-! ### Section 1: First-Order Minimax Identity and Balanced Strategies -/

section FirstOrderMinimax

/-- First-order scaling coefficient $\sum_{i=1}^K b(i) (\hat{a}(-i)\mathcal{V}_{a,-i} -
\hat{a}(i)\mathcal{V}_{a,i})^\top u_{\text{grad}}$ in Eq. `\label{eq:wpdeup}`. -/
def firstOrderForm {K : ℕ} (u_grad : EuclideanSpace ℝ (Fin K))
    (a : AdvDist K) (b : ForecasterDist K) : ℝ :=
  ∑ i : Fin K, b.1 i *
    (hatAdv a (i, false) * ⟪advMeanShiftNeg a i, u_grad⟫_ℝ -
      hatAdv a (i, true) * ⟪advMeanShiftPos a i, u_grad⟫_ℝ)

/-- Unfolding formula for `firstOrderForm`. -/
lemma firstOrderForm_def {K : ℕ} (u_grad : EuclideanSpace ℝ (Fin K))
    (a : AdvDist K) (b : ForecasterDist K) :
    firstOrderForm u_grad a b = ∑ i : Fin K, b.1 i *
      (hatAdv a (i, false) * ⟪advMeanShiftNeg a i, u_grad⟫_ℝ -
        hatAdv a (i, true) * ⟪advMeanShiftPos a i, u_grad⟫_ℝ) := rfl

private lemma inner_subsetVec_eq_sum {K : ℕ} (j : Finset (Fin K)) (u : E K) :
    ⟪subsetVec K j, u⟫_ℝ = ∑ k ∈ j, u k := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, subsetVec_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]

/-- Equation `\label{eq:minimax}`: whenever $\sum_{i=1}^K u_{\text{grad}}(i) = 1$,
$\sum_i b(i) (\hat{a}(-i)\mathcal{V}_{a,-i} - \hat{a}(i)\mathcal{V}_{a,i})^\top u_{\text{grad}}
= \sum_{i=1}^K (u_{\text{grad}}(i) - b(i)) \hat{a}(i)$. -/
theorem firstOrderForm_eq_minimax {K : ℕ} {u_grad : EuclideanSpace ℝ (Fin K)}
    (hsum : ∑ i : Fin K, u_grad i = 1) (a : AdvDist K) (b : ForecasterDist K) :
    firstOrderForm u_grad a b = ∑ i : Fin K, (u_grad i - b.1 i) * hatAdv a (i, true) := by
  rw [firstOrderForm_def]
  have hterm : ∀ i : Fin K,
      hatAdv a (i, false) * ⟪advMeanShiftNeg a i, u_grad⟫_ℝ -
        hatAdv a (i, true) * ⟪advMeanShiftPos a i, u_grad⟫_ℝ =
      (∑ j : Finset (Fin K), a.1 j * ∑ k ∈ j, u_grad k) - hatAdv a (i, true) := by
    intro i
    have hneg : hatAdv a (i, false) • advMeanShiftNeg a i =
        ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∉ j), a.1 j • subsetVec K j := by
      by_cases hy0 : hatAdv a (i, false) = 0
      · rw [hy0, zero_smul]
        symm
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have ha0 : a.1 j = 0 := by
          rw [hatAdv_false] at hy0
          exact le_antisymm ((Finset.single_le_sum (fun k _ ↦ a.2.1 k)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)).trans_eq hy0) (a.2.1 j)
        simp [ha0]
      · exact hatAdv_smul_advMeanShiftNeg a i
          (lt_of_le_of_ne (hatAdv_nonneg a (i, false)) (Ne.symm hy0))
    have hpos : hatAdv a (i, true) • advMeanShiftPos a i =
        ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j),
          a.1 j • subsetVec K (Finset.univ \ j) := by
      by_cases hy0 : hatAdv a (i, true) = 0
      · rw [hy0, zero_smul]
        symm
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have ha0 : a.1 j = 0 := by
          rw [hatAdv_true] at hy0
          exact le_antisymm ((Finset.single_le_sum (fun k _ ↦ a.2.1 k)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)).trans_eq hy0) (a.2.1 j)
        simp [ha0]
      · exact hatAdv_smul_advMeanShiftPos a i
          (lt_of_le_of_ne (hatAdv_nonneg a (i, true)) (Ne.symm hy0))
    rw [← real_inner_smul_left, ← real_inner_smul_left, hneg, hpos, sum_inner, sum_inner]
    simp_rw [real_inner_smul_left, inner_subsetVec_eq_sum]
    have hcompl : ∀ j : Finset (Fin K),
        ∑ k ∈ Finset.univ \ j, u_grad k =
          1 - ∑ k ∈ j, u_grad k := by
      intro j
      have hpart := Finset.sum_sdiff (Finset.subset_univ j) (f := fun k ↦ u_grad k)
      linarith
    have hpos_rew : (∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j),
        a.1 j * ∑ k ∈ Finset.univ \ j, u_grad k) =
        hatAdv a (i, true) -
          ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j),
            a.1 j * ∑ k ∈ j, u_grad k := by
      simp_rw [hcompl, mul_sub, mul_one]
      rw [Finset.sum_sub_distrib, ← hatAdv_true]
    rw [hpos_rew]
    have htot := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun j : Finset (Fin K) ↦ i ∈ j) (f := fun j ↦ a.1 j * ∑ k ∈ j, u_grad k)
    linarith
  simp_rw [hterm, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, b.2.2, one_mul]
  have hswap : (∑ j : Finset (Fin K), a.1 j * ∑ k ∈ j, u_grad k) =
      ∑ k : Fin K, u_grad k * hatAdv a (k, true) := by
    simp_rw [Finset.mul_sum]
    have hsum_j : ∀ j : Finset (Fin K),
        (∑ k ∈ j, a.1 j * u_grad k) = ∑ k : Fin K, if k ∈ j then a.1 j * u_grad k else 0 := by
      intro j; rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp_rw [hsum_j]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hatAdv_true, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Remark 3.1(i): an adversary strategy $a \in \mathcal{P}(\{0,1\}^K)$
is *balanced* if $\hat{a}(i) = \sum_{j : i \in j} a(j)$ is independent of $i \in [K]$. -/
def IsBalancedAdv {K : ℕ} (a : AdvDist K) : Prop :=
  ∃ c : ℝ, ∀ i : Fin K, hatAdv a (i, true) = c

/-- Unfolding formula for `IsBalancedAdv`. -/
lemma isBalancedAdv_def {K : ℕ} (a : AdvDist K) :
    IsBalancedAdv a = ∃ c : ℝ, ∀ i : Fin K, hatAdv a (i, true) = c := rfl

/-- Characterization of `IsBalancedAdv`. -/
@[simp, grind =]
lemma isBalancedAdv_iff {K : ℕ} (a : AdvDist K) :
    IsBalancedAdv a ↔ ∃ c : ℝ, ∀ i : Fin K, hatAdv a (i, true) = c := Iff.rfl

/-- Remark 3.1(i): for any balanced adversary strategy $a$, the first-order term vanishes
identically for every forecaster strategy $b \in \mathcal{P}([K])$. -/
theorem balanced_firstOrder_vanishes {K : ℕ} {u_grad : EuclideanSpace ℝ (Fin K)}
    (hsum : ∑ i : Fin K, u_grad i = 1) {a : AdvDist K} (ha : IsBalancedAdv a)
    (b : ForecasterDist K) :
    firstOrderForm u_grad a b = 0 := by
  obtain ⟨c, hc⟩ := ha
  rw [firstOrderForm_eq_minimax hsum]
  simp_rw [hc, ← Finset.sum_mul, Finset.sum_sub_distrib, hsum, b.2.2, sub_self, zero_mul]

/-- When $b = u_{\text{grad}}$, the first-order form vanishes for every $a$. -/
theorem firstOrderForm_self_eq_zero {K : ℕ} (a : AdvDist K) (b : ForecasterDist K) :
    firstOrderForm (WithLp.toLp 2 b.1) a b = 0 := by
  rw [firstOrderForm_eq_minimax b.2.2]
  simp

/-- If $b \neq u_{\text{grad}}$ on the simplex, there exists a pure adversary strategy
$a = \delta_{\{i_0\}}$ giving a strictly positive first-order coefficient, causing the $\sqrt{T}$
term in `\label{eq:wpdeup}` to explode as $T \to \infty$. -/
theorem sup_firstOrderForm_pos_of_ne {K : ℕ} {u_grad : EuclideanSpace ℝ (Fin K)}
    (hsum : ∑ i : Fin K, u_grad i = 1) {b : ForecasterDist K}
    (hne : ∃ i : Fin K, b.1 i ≠ u_grad i) :
    ∃ a : AdvDist K, 0 < firstOrderForm u_grad a b := by
  have hex : ∃ i₀ : Fin K, b.1 i₀ < u_grad i₀ := by
    by_contra hall
    push Not at hall
    have heq : ∀ i ∈ (Finset.univ : Finset (Fin K)), u_grad i = b.1 i :=
      (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hall i).mp (hsum.trans b.2.2.symm)
    obtain ⟨i, hi⟩ := hne
    exact hi (heq i (Finset.mem_univ i)).symm
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨diracAdv {i₀}, ?_⟩
  rw [firstOrderForm_eq_minimax hsum]
  have hdirac : ∀ i : Fin K, hatAdv (diracAdv ({i₀} : Finset (Fin K))) (i, true) =
      if i = i₀ then 1 else 0 := by
    intro i
    rw [hatAdv_diracAdv, signalOf_def]
    by_cases h : i = i₀
    · subst h; simp
    · simp [h]
  simp_rw [hdirac]
  rw [Finset.sum_eq_single i₀]
  · simp [sub_pos.mpr hi₀]
  · intro i _ hi; simp [hi]
  · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim

/-- Equation `\label{eq:minimax}`: for any simplex vector $u_{\text{grad}}$, the minimax value
of the first-order term is $0$, attained uniquely at $b = u_{\text{grad}}$. -/
theorem minimax_firstOrder_eq_zero {K : ℕ} (u_b : ForecasterDist K) :
    (⨅ b : ForecasterDist K, ⨆ a : AdvDist K, firstOrderForm (WithLp.toLp 2 u_b.1) a b) = 0 := by
  have : Nonempty (ForecasterDist K) := ⟨u_b⟩
  have hsup_nonneg : ∀ b : ForecasterDist K,
      0 ≤ ⨆ a : AdvDist K, firstOrderForm (WithLp.toLp 2 u_b.1) a b := by
    intro b
    have hbdd :
        BddAbove (Set.range fun a : AdvDist K ↦ firstOrderForm (WithLp.toLp 2 u_b.1) a b) := by
      refine ⟨∑ i : Fin K, |u_b.1 i - b.1 i|, ?_⟩
      rintro _ ⟨a, rfl⟩
      dsimp only
      rw [firstOrderForm_eq_minimax u_b.2.2]
      refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ ?_))
      rw [abs_mul, abs_of_nonneg (hatAdv_nonneg a (i, true))]
      exact mul_le_of_le_one_right (abs_nonneg _) (hatAdv_le_one a (i, true))
    by_cases hne : ∃ i : Fin K, b.1 i ≠ (WithLp.toLp 2 u_b.1) i
    · obtain ⟨a, ha⟩ := sup_firstOrderForm_pos_of_ne u_b.2.2 hne
      exact ha.le.trans (le_ciSup hbdd a)
    · push Not at hne
      have hb : b = u_b := Subtype.ext (funext hne)
      subst hb
      have hconst : (fun a : AdvDist K ↦ firstOrderForm (WithLp.toLp 2 b.1) a b) = fun _ ↦ 0 :=
        funext fun a ↦ firstOrderForm_self_eq_zero a b
      rw [hconst, ciSup_const]
  have hsup_ub : (⨆ a : AdvDist K, firstOrderForm (WithLp.toLp 2 u_b.1) a u_b) = 0 := by
    have hconst : (fun a : AdvDist K ↦ firstOrderForm (WithLp.toLp 2 u_b.1) a u_b) = fun _ ↦ 0 :=
      funext fun a ↦ firstOrderForm_self_eq_zero a u_b
    rw [hconst, ciSup_const]
  refine le_antisymm ?_ (le_ciInf hsup_nonneg)
  calc (⨅ b : ForecasterDist K, ⨆ a : AdvDist K, firstOrderForm (WithLp.toLp 2 u_b.1) a b)
      ≤ ⨆ a : AdvDist K, firstOrderForm (WithLp.toLp 2 u_b.1) a u_b :=
        ciInf_le ⟨0, by rintro _ ⟨b, rfl⟩; exact hsup_nonneg b⟩ u_b
    _ = 0 := hsup_ub

end FirstOrderMinimax

/-! ### Section 2: Second-Moment Matrix and Wasserstein PDE Operators -/

section WassersteinPDEOperators

/-- The second-moment matrix
$M(i, a) := \sum_{j \subset [K]} a(j) (\mathbf{1}_{i \in j} e_{j^c} e_{j^c}^\top +
\mathbf{1}_{i \notin j} e_j e_j^\top) \in \mathcal{S}_K$
appearing in Eqs. `\label{eq:simplepde}`, and Lemma 5.1. -/
def stepSecondMoment {K : ℕ} (i : Fin K) (a : AdvDist K) : Matrix (Fin K) (Fin K) ℝ :=
  ∑ j : Finset (Fin K), a.1 j •
    (if i ∈ j then
      Matrix.vecMulVec (subsetVec K (Finset.univ \ j)).ofLp
        (subsetVec K (Finset.univ \ j)).ofLp
    else
      Matrix.vecMulVec (subsetVec K j).ofLp (subsetVec K j).ofLp)

/-- Unfolding formula for `stepSecondMoment`. -/
lemma stepSecondMoment_def {K : ℕ} (i : Fin K) (a : AdvDist K) :
    stepSecondMoment i a = ∑ j : Finset (Fin K), a.1 j •
      (if i ∈ j then
        Matrix.vecMulVec (subsetVec K (Finset.univ \ j)).ofLp
          (subsetVec K (Finset.univ \ j)).ofLp
      else
        Matrix.vecMulVec (subsetVec K j).ofLp (subsetVec K j).ofLp) := rfl

/-- Entry formula for `stepSecondMoment`. -/
@[simp, grind =]
lemma stepSecondMoment_apply {K : ℕ} (i : Fin K) (a : AdvDist K) (p q : Fin K) :
    stepSecondMoment i a p q = ∑ j : Finset (Fin K), a.1 j *
      (if i ∈ j then
        (if p ∈ Finset.univ \ j then (1 : ℝ) else 0) * (if q ∈ Finset.univ \ j then 1 else 0)
      else
        (if p ∈ j then (1 : ℝ) else 0) * (if q ∈ j then 1 else 0)) := by
  rw [stepSecondMoment_def, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  by_cases hi : i ∈ j <;> simp [hi, Matrix.vecMulVec_apply, subsetVec_apply]

private lemma trace_mul_vecMulVec {K : ℕ} (H : Mat K) (v : E K) :
    Matrix.trace (H * Matrix.vecMulVec v.ofLp v.ofLp) =
      dotProduct v.ofLp (H.mulVec v.ofLp) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

/-- Trace identity $\mathrm{Tr}(H M(i, a)) = \sum_j a(j) (\mathbf{1}_{i \in j} e_{j^c}^\top H
e_{j^c} + \mathbf{1}_{i \notin j} e_j^\top H e_j)$. -/
theorem trace_mul_stepSecondMoment {K : ℕ} (H : Matrix (Fin K) (Fin K) ℝ)
    (i : Fin K) (a : AdvDist K) :
    Matrix.trace (H * stepSecondMoment i a) =
      ∑ j : Finset (Fin K), a.1 j *
        (if i ∈ j then
          dotProduct (subsetVec K (Finset.univ \ j)).ofLp
            (H.mulVec (subsetVec K (Finset.univ \ j)).ofLp)
        else
          dotProduct (subsetVec K j).ofLp (H.mulVec (subsetVec K j).ofLp)) := by
  have htr_sum : ∀ (f : Finset (Fin K) → Mat K),
      Matrix.trace (∑ j : Finset (Fin K), f j) = ∑ j : Finset (Fin K), Matrix.trace (f j) :=
    fun f ↦ by
      simp only [Matrix.trace, Matrix.diag, Matrix.sum_apply]
      rw [Finset.sum_comm]
  have htr_smul : ∀ (c : ℝ) (M : Mat K), Matrix.trace (c • M) = c * Matrix.trace M := fun c M ↦ by
    simp only [Matrix.trace, Matrix.diag, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [stepSecondMoment_def, Matrix.mul_sum, htr_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_smul, htr_smul]
  congr 1
  split_ifs <;> exact trace_mul_vecMulVec H _

/-- Generator term at action $i \in [K]$ and adversary law $a \in \mathcal{P}(\{0,1\}^K)$ in Eqs.
`\label{eq:originalPDE}` and `\label{eq:originalPDEu}`. -/
def pdeGeneratorAt {K : ℕ} (D2mm : Matrix (Fin K) (Fin K) ℝ)
    (DxDm : Matrix (Fin K) (Fin K) ℝ) (a : AdvDist K) (i : Fin K) : ℝ :=
  (1 / 2 : ℝ) *
    (hatAdv a (i, true) * dotProduct (advMeanShiftPos a i).ofLp
        (D2mm.mulVec (advMeanShiftPos a i).ofLp) +
      hatAdv a (i, false) * dotProduct (advMeanShiftNeg a i).ofLp
        (D2mm.mulVec (advMeanShiftNeg a i).ofLp)) +
  (1 / 2 : ℝ) * Matrix.trace (DxDm * stepSecondMoment i a)

/-- Unfolding formula for `pdeGeneratorAt`. -/
lemma pdeGeneratorAt_def {K : ℕ} (D2mm : Matrix (Fin K) (Fin K) ℝ)
    (DxDm : Matrix (Fin K) (Fin K) ℝ) (a : AdvDist K) (i : Fin K) :
    pdeGeneratorAt D2mm DxDm a i =
      (1 / 2 : ℝ) *
        (hatAdv a (i, true) * dotProduct (advMeanShiftPos a i).ofLp
            (D2mm.mulVec (advMeanShiftPos a i).ofLp) +
          hatAdv a (i, false) * dotProduct (advMeanShiftNeg a i).ofLp
            (D2mm.mulVec (advMeanShiftNeg a i).ofLp)) +
      (1 / 2 : ℝ) * Matrix.trace (DxDm * stepSecondMoment i a) := rfl

private lemma dotProduct_sum_smul_left {ι : Type*} {K : ℕ}
    (s : Finset ι) (w : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin K)) (x : Fin K → ℝ) :
    dotProduct (∑ j ∈ s, w j • v j).ofLp x =
      ∑ j ∈ s, w j * dotProduct (v j).ofLp x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dotProduct]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, WithLp.ofLp_add, WithLp.ofLp_smul,
      add_dotProduct, smul_dotProduct, smul_eq_mul, ih]

private lemma dotProduct_mulVec_sum_smul {ι : Type*} {K : ℕ}
    (M : Mat K) (s : Finset ι) (w : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin K))
    (x : Fin K → ℝ) :
    dotProduct x (M.mulVec (∑ j ∈ s, w j • v j).ofLp) =
      ∑ j ∈ s, w j * dotProduct x (M.mulVec (v j).ofLp) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dotProduct, Matrix.mulVec]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, WithLp.ofLp_add, WithLp.ofLp_smul,
      Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, ih]

private lemma dotProduct_advMeanShiftPos {K : ℕ} (M : Mat K) (a : AdvDist K) (i : Fin K) :
    hatAdv a (i, true) * dotProduct (advMeanShiftPos a i).ofLp
      (M.mulVec (advMeanShiftPos a i).ofLp) =
      hatAdv a (i, true) *
        ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j),
          ∑ k ∈ Finset.univ.filter (fun k : Finset (Fin K) ↦ i ∈ k),
            (a.1 j / hatAdv a (i, true)) * (a.1 k / hatAdv a (i, true)) *
            dotProduct (subsetVec K (Finset.univ \ j)).ofLp
              (M.mulVec (subsetVec K (Finset.univ \ k)).ofLp) := by
  by_cases hy0 : hatAdv a (i, true) = 0
  · simp [hy0]
  · congr 1
    rw [advMeanShiftPos_def]
    simp only [Finset.compl_eq_univ_sdiff]
    rw [dotProduct_sum_smul_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dotProduct_mulVec_sum_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma dotProduct_advMeanShiftNeg {K : ℕ} (M : Mat K) (a : AdvDist K) (i : Fin K) :
    hatAdv a (i, false) * dotProduct (advMeanShiftNeg a i).ofLp
      (M.mulVec (advMeanShiftNeg a i).ofLp) =
      hatAdv a (i, false) *
        ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∉ j),
          ∑ k ∈ Finset.univ.filter (fun k : Finset (Fin K) ↦ i ∉ k),
            (a.1 j / hatAdv a (i, false)) * (a.1 k / hatAdv a (i, false)) *
            dotProduct (subsetVec K j).ofLp (M.mulVec (subsetVec K k).ofLp) := by
  by_cases hy0 : hatAdv a (i, false) = 0
  · simp [hy0]
  · congr 1
    rw [advMeanShiftNeg_def, dotProduct_sum_smul_left (ι := Finset (Fin K))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dotProduct_mulVec_sum_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact identity matching `pdeGeneratorAt` with the sum of the two weighted second-order
Wasserstein expansion limits in Proposition 3.2. -/
theorem pdeGeneratorAt_eq_secondOrder_sum {K : ℕ} (D2mm : Matrix (Fin K) (Fin K) ℝ)
    (DxDm : Matrix (Fin K) (Fin K) ℝ) (a : AdvDist K) (i : Fin K) :
    pdeGeneratorAt D2mm DxDm a i =
      hatAdv a (i, true) *
        ((1 / 2 : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j),
            (a.1 j / hatAdv a (i, true)) *
              dotProduct (subsetVec K (Finset.univ \ j)).ofLp
                (DxDm.mulVec (subsetVec K (Finset.univ \ j)).ofLp) +
          (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j),
            ∑ k ∈ Finset.univ.filter (fun k : Finset (Fin K) ↦ i ∈ k),
              (a.1 j / hatAdv a (i, true)) * (a.1 k / hatAdv a (i, true)) *
              dotProduct (subsetVec K (Finset.univ \ j)).ofLp
                (D2mm.mulVec (subsetVec K (Finset.univ \ k)).ofLp)) +
      hatAdv a (i, false) *
        ((1 / 2 : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∉ j),
            (a.1 j / hatAdv a (i, false)) *
              dotProduct (subsetVec K j).ofLp (DxDm.mulVec (subsetVec K j).ofLp) +
          (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∉ j),
            ∑ k ∈ Finset.univ.filter (fun k : Finset (Fin K) ↦ i ∉ k),
              (a.1 j / hatAdv a (i, false)) * (a.1 k / hatAdv a (i, false)) *
              dotProduct (subsetVec K j).ofLp (D2mm.mulVec (subsetVec K k).ofLp)) := by
  rw [pdeGeneratorAt_def, trace_mul_stepSecondMoment, dotProduct_advMeanShiftPos,
    dotProduct_advMeanShiftNeg]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun j : Finset (Fin K) ↦ i ∈ j)
    (f := fun j ↦ a.1 j * (if i ∈ j then
      dotProduct (subsetVec K (Finset.univ \ j)).ofLp
        (DxDm.mulVec (subsetVec K (Finset.univ \ j)).ofLp)
    else dotProduct (subsetVec K j).ofLp (DxDm.mulVec (subsetVec K j).ofLp)))).symm
  have hpos_tr : hatAdv a (i, true) *
      ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j),
        (a.1 j / hatAdv a (i, true)) *
          dotProduct (subsetVec K (Finset.univ \ j)).ofLp
            (DxDm.mulVec (subsetVec K (Finset.univ \ j)).ofLp) =
      ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j),
        a.1 j * (if i ∈ j then
          dotProduct (subsetVec K (Finset.univ \ j)).ofLp
            (DxDm.mulVec (subsetVec K (Finset.univ \ j)).ofLp)
        else dotProduct (subsetVec K j).ofLp (DxDm.mulVec (subsetVec K j).ofLp)) := by
    by_cases hy0 : hatAdv a (i, true) = 0
    · rw [hy0, zero_mul]
      symm; refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have ha0 : a.1 j = 0 := by
        rw [hatAdv_true] at hy0
        exact le_antisymm ((Finset.single_le_sum (fun k _ ↦ a.2.1 k)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)).trans_eq hy0) (a.2.1 j)
      simp [ha0]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [hj, ↓reduceIte]
      rw [← mul_assoc, mul_div_cancel₀ _ hy0]
  have hneg_tr : hatAdv a (i, false) *
      ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∉ j),
        (a.1 j / hatAdv a (i, false)) *
          dotProduct (subsetVec K j).ofLp (DxDm.mulVec (subsetVec K j).ofLp) =
      ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∉ j),
        a.1 j * (if i ∈ j then
          dotProduct (subsetVec K (Finset.univ \ j)).ofLp
            (DxDm.mulVec (subsetVec K (Finset.univ \ j)).ofLp)
        else dotProduct (subsetVec K j).ofLp (DxDm.mulVec (subsetVec K j).ofLp)) := by
    by_cases hy0 : hatAdv a (i, false) = 0
    · rw [hy0, zero_mul]
      symm; refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have ha0 : a.1 j = 0 := by
        rw [hatAdv_false] at hy0
        exact le_antisymm ((Finset.single_le_sum (fun k _ ↦ a.2.1 k)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)).trans_eq hy0) (a.2.1 j)
      simp [ha0]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [hj, ↓reduceIte]
      rw [← mul_assoc, mul_div_cancel₀ _ hy0]
  linarith [hsplit, hpos_tr, hneg_tr]

/-- Nonlinear Hamiltonian of the limiting Wasserstein PDE `\label{eq:originalPDE}`:
$\sup_{a \in \mathcal{P}(\{0,1\}^K)} \sum_{i=1}^K u_i(t, m) \,
\mathcal{G}(D^2_{mm} u, D_x D_m u; a, i)$. -/
def pdeOperator {K : ℕ} (u_grad : EuclideanSpace ℝ (Fin K))
    (D2mm : Matrix (Fin K) (Fin K) ℝ) (DxDm : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  ⨆ a : AdvDist K, ∑ i : Fin K, u_grad i * pdeGeneratorAt D2mm DxDm a i

/-- Unfolding formula for `pdeOperator`. -/
lemma pdeOperator_def {K : ℕ} (u_grad : EuclideanSpace ℝ (Fin K))
    (D2mm : Matrix (Fin K) (Fin K) ℝ) (DxDm : Matrix (Fin K) (Fin K) ℝ) :
    pdeOperator u_grad D2mm DxDm =
      ⨆ a : AdvDist K, ∑ i : Fin K, u_grad i * pdeGeneratorAt D2mm DxDm a i := rfl

/-- Upper-bounding Hamiltonian of Eq. `\label{eq:originalPDEu}` (Remark 3.1(iii)):
$\sup_{i \in [K], a \in \mathcal{P}(\{0,1\}^K)} \mathcal{G}(D^2_{mm} u, D_x D_m u; a, i)$. -/
def pdeUpperOperator {K : ℕ} (D2mm : Matrix (Fin K) (Fin K) ℝ)
    (DxDm : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  ⨆ p : Fin K × AdvDist K, pdeGeneratorAt D2mm DxDm p.2 p.1

/-- Unfolding formula for `pdeUpperOperator`. -/
lemma pdeUpperOperator_def {K : ℕ} (D2mm : Matrix (Fin K) (Fin K) ℝ)
    (DxDm : Matrix (Fin K) (Fin K) ℝ) :
    pdeUpperOperator D2mm DxDm =
      ⨆ p : Fin K × AdvDist K, pdeGeneratorAt D2mm DxDm p.2 p.1 := rfl

private lemma abs_dotProduct_mulVec_le_frobenius {K : ℕ} (u v : E K) (M : Mat K) :
    |dotProduct u.ofLp (M.mulVec v.ofLp)| ≤ (K : ℝ) ^ 2 * ‖u‖ * ‖v‖ * ‖M‖ := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  calc |∑ i : Fin K, ∑ j : Fin K, u i * (M i j * v j)|
      ≤ ∑ i : Fin K, ∑ j : Fin K, |u i * (M i j * v j)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin K, ∑ _j : Fin K, ‖u‖ * (‖M‖ * ‖v‖) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul]
        have hu : |u i| ≤ ‖u‖ :=
          (Real.norm_eq_abs (u i)).symm.trans_le (PiLp.norm_apply_le u i)
        have hv : |v j| ≤ ‖v‖ :=
          (Real.norm_eq_abs (v j)).symm.trans_le (PiLp.norm_apply_le v j)
        have hM : |M i j| ≤ ‖M‖ := by
          have hi : ‖M i j‖ ^ 2 ≤ ∑ j' : Fin K, ‖M i j'‖ ^ 2 :=
            Finset.single_le_sum (f := fun j' : Fin K ↦ ‖M i j'‖ ^ 2)
              (fun j' _ ↦ sq_nonneg _) (Finset.mem_univ j)
          have hsq : ‖M i j‖ ^ 2 ≤ ∑ i' : Fin K, ∑ j' : Fin K, ‖M i' j'‖ ^ 2 :=
            hi.trans (Finset.single_le_sum (f := fun i' : Fin K ↦ ∑ j' : Fin K, ‖M i' j'‖ ^ 2)
              (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg _) (Finset.mem_univ i))
          calc |M i j| = ‖M i j‖ := (Real.norm_eq_abs _).symm
            _ = (‖M i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_mul (norm_nonneg _)]; norm_num
            _ ≤ (∑ i' : Fin K, ∑ j' : Fin K, ‖M i' j'‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
                refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
                simpa only [Real.rpow_two] using hsq
            _ = ‖M‖ := (Matrix.frobenius_norm_def M).symm
        exact mul_le_mul hu (mul_le_mul hM hv (abs_nonneg _) (norm_nonneg M))
          (by positivity) (norm_nonneg u)
    _ = (K : ℝ) ^ 2 * ‖u‖ * ‖v‖ * ‖M‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma norm_advMeanShiftPos_le {K : ℕ} (a : AdvDist K) (i : Fin K) :
    ‖advMeanShiftPos a i‖ ≤ √(K : ℝ) := by
  by_cases hy0 : hatAdv a (i, true) = 0
  · rw [advMeanShiftPos_def, hy0]; simp
  · have hy : 0 < hatAdv a (i, true) := lt_of_le_of_ne (hatAdv_nonneg a (i, true)) (Ne.symm hy0)
    rw [advMeanShiftPos_def]
    calc ‖∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j),
            (a.1 j / hatAdv a (i, true)) • subsetVec K (Finset.univ \ j)‖
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j),
            ‖(a.1 j / hatAdv a (i, true)) • subsetVec K (Finset.univ \ j)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j),
            (a.1 j / hatAdv a (i, true)) * √(K : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (a.2.1 j) hy.le)]
          exact mul_le_mul_of_nonneg_left (norm_subsetVec_le K _) (div_nonneg (a.2.1 j) hy.le)
      _ = √(K : ℝ) := by
          rw [← Finset.sum_mul, ← Finset.sum_div, ← hatAdv_true, div_self hy.ne', one_mul]

private lemma norm_advMeanShiftNeg_le {K : ℕ} (a : AdvDist K) (i : Fin K) :
    ‖advMeanShiftNeg a i‖ ≤ √(K : ℝ) := by
  by_cases hy0 : hatAdv a (i, false) = 0
  · rw [advMeanShiftNeg_def, hy0]; simp
  · have hy : 0 < hatAdv a (i, false) := lt_of_le_of_ne (hatAdv_nonneg a (i, false)) (Ne.symm hy0)
    rw [advMeanShiftNeg_def]
    calc ‖∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∉ j),
            (a.1 j / hatAdv a (i, false)) • subsetVec K j‖
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∉ j),
            ‖(a.1 j / hatAdv a (i, false)) • subsetVec K j‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∉ j),
            (a.1 j / hatAdv a (i, false)) * √(K : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (a.2.1 j) hy.le)]
          exact mul_le_mul_of_nonneg_left (norm_subsetVec_le K _) (div_nonneg (a.2.1 j) hy.le)
      _ = √(K : ℝ) := by
          rw [← Finset.sum_mul, ← Finset.sum_div, ← hatAdv_false, div_self hy.ne', one_mul]

private lemma abs_pdeGeneratorAt_le {K : ℕ} (D2mm DxDm : Mat K) (a : AdvDist K) (i : Fin K) :
    |pdeGeneratorAt D2mm DxDm a i| ≤ (K : ℝ) ^ 3 * (‖D2mm‖ + ‖DxDm‖) := by
  rw [pdeGeneratorAt_def, trace_mul_stepSecondMoment]
  let qpos := dotProduct (advMeanShiftPos a i).ofLp (D2mm.mulVec (advMeanShiftPos a i).ofLp)
  let qneg := dotProduct (advMeanShiftNeg a i).ofLp (D2mm.mulVec (advMeanShiftNeg a i).ofLp)
  let qtr := ∑ j : Finset (Fin K), a.1 j * (if i ∈ j then
    dotProduct (subsetVec K (Finset.univ \ j)).ofLp
      (DxDm.mulVec (subsetVec K (Finset.univ \ j)).ofLp)
  else dotProduct (subsetVec K j).ofLp (DxDm.mulVec (subsetVec K j).ofLp))
  have h1 : |hatAdv a (i, true) * qpos| ≤ hatAdv a (i, true) * ((K : ℝ) ^ 3 * ‖D2mm‖) := by
    rw [abs_mul, abs_of_nonneg (hatAdv_nonneg a (i, true))]
    refine mul_le_mul_of_nonneg_left ?_ (hatAdv_nonneg a (i, true))
    calc |qpos| ≤ (K : ℝ) ^ 2 * ‖advMeanShiftPos a i‖ * ‖advMeanShiftPos a i‖ * ‖D2mm‖ :=
          abs_dotProduct_mulVec_le_frobenius _ _ D2mm
      _ ≤ (K : ℝ) ^ 2 * √(K : ℝ) * √(K : ℝ) * ‖D2mm‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg D2mm)
          rw [mul_assoc ((K : ℝ) ^ 2), mul_assoc ((K : ℝ) ^ 2)]
          exact mul_le_mul_of_nonneg_left
            (mul_self_le_mul_self (norm_nonneg _) (norm_advMeanShiftPos_le a i)) (by positivity)
      _ = (K : ℝ) ^ 3 * ‖D2mm‖ := by
          calc (K : ℝ) ^ 2 * √(K : ℝ) * √(K : ℝ) * ‖D2mm‖
              = (K : ℝ) ^ 2 * (√(K : ℝ) * √(K : ℝ)) * ‖D2mm‖ := by ring
            _ = (K : ℝ) ^ 2 * (K : ℝ) * ‖D2mm‖ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg K)]
            _ = (K : ℝ) ^ 3 * ‖D2mm‖ := by ring
  have h2 : |hatAdv a (i, false) * qneg| ≤ hatAdv a (i, false) * ((K : ℝ) ^ 3 * ‖D2mm‖) := by
    rw [abs_mul, abs_of_nonneg (hatAdv_nonneg a (i, false))]
    refine mul_le_mul_of_nonneg_left ?_ (hatAdv_nonneg a (i, false))
    calc |qneg| ≤ (K : ℝ) ^ 2 * ‖advMeanShiftNeg a i‖ * ‖advMeanShiftNeg a i‖ * ‖D2mm‖ :=
          abs_dotProduct_mulVec_le_frobenius _ _ D2mm
      _ ≤ (K : ℝ) ^ 2 * √(K : ℝ) * √(K : ℝ) * ‖D2mm‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg D2mm)
          rw [mul_assoc ((K : ℝ) ^ 2), mul_assoc ((K : ℝ) ^ 2)]
          exact mul_le_mul_of_nonneg_left
            (mul_self_le_mul_self (norm_nonneg _) (norm_advMeanShiftNeg_le a i)) (by positivity)
      _ = (K : ℝ) ^ 3 * ‖D2mm‖ := by
          calc (K : ℝ) ^ 2 * √(K : ℝ) * √(K : ℝ) * ‖D2mm‖
              = (K : ℝ) ^ 2 * (√(K : ℝ) * √(K : ℝ)) * ‖D2mm‖ := by ring
            _ = (K : ℝ) ^ 2 * (K : ℝ) * ‖D2mm‖ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg K)]
            _ = (K : ℝ) ^ 3 * ‖D2mm‖ := by ring
  have h3 : |qtr| ≤ (K : ℝ) ^ 3 * ‖DxDm‖ := by
    calc |qtr| ≤ ∑ j : Finset (Fin K), |a.1 j * (if i ∈ j then
            dotProduct (subsetVec K (Finset.univ \ j)).ofLp
              (DxDm.mulVec (subsetVec K (Finset.univ \ j)).ofLp)
          else dotProduct (subsetVec K j).ofLp (DxDm.mulVec (subsetVec K j).ofLp))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Finset (Fin K), a.1 j * ((K : ℝ) ^ 3 * ‖DxDm‖) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (a.2.1 j)]
          refine mul_le_mul_of_nonneg_left ?_ (a.2.1 j)
          split_ifs
          · calc |dotProduct (subsetVec K (Finset.univ \ j)).ofLp
                    (DxDm.mulVec (subsetVec K (Finset.univ \ j)).ofLp)|
                ≤ (K : ℝ) ^ 2 * ‖subsetVec K (Finset.univ \ j)‖ *
                    ‖subsetVec K (Finset.univ \ j)‖ * ‖DxDm‖ :=
                  abs_dotProduct_mulVec_le_frobenius _ _ DxDm
              _ ≤ (K : ℝ) ^ 2 * √(K : ℝ) * √(K : ℝ) * ‖DxDm‖ := by
                  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg DxDm)
                  rw [mul_assoc ((K : ℝ) ^ 2), mul_assoc ((K : ℝ) ^ 2)]
                  exact mul_le_mul_of_nonneg_left
                    (mul_self_le_mul_self (norm_nonneg _) (norm_subsetVec_le K _)) (by positivity)
              _ = (K : ℝ) ^ 3 * ‖DxDm‖ := by
                  calc (K : ℝ) ^ 2 * √(K : ℝ) * √(K : ℝ) * ‖DxDm‖
                      = (K : ℝ) ^ 2 * (√(K : ℝ) * √(K : ℝ)) * ‖DxDm‖ := by ring
                    _ = (K : ℝ) ^ 2 * (K : ℝ) * ‖DxDm‖ := by
                        rw [Real.mul_self_sqrt (Nat.cast_nonneg K)]
                    _ = (K : ℝ) ^ 3 * ‖DxDm‖ := by ring
          · calc |dotProduct (subsetVec K j).ofLp (DxDm.mulVec (subsetVec K j).ofLp)|
                ≤ (K : ℝ) ^ 2 * ‖subsetVec K j‖ * ‖subsetVec K j‖ * ‖DxDm‖ :=
                  abs_dotProduct_mulVec_le_frobenius _ _ DxDm
              _ ≤ (K : ℝ) ^ 2 * √(K : ℝ) * √(K : ℝ) * ‖DxDm‖ := by
                  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg DxDm)
                  rw [mul_assoc ((K : ℝ) ^ 2), mul_assoc ((K : ℝ) ^ 2)]
                  exact mul_le_mul_of_nonneg_left
                    (mul_self_le_mul_self (norm_nonneg _) (norm_subsetVec_le K _)) (by positivity)
              _ = (K : ℝ) ^ 3 * ‖DxDm‖ := by
                  calc (K : ℝ) ^ 2 * √(K : ℝ) * √(K : ℝ) * ‖DxDm‖
                      = (K : ℝ) ^ 2 * (√(K : ℝ) * √(K : ℝ)) * ‖DxDm‖ := by ring
                    _ = (K : ℝ) ^ 2 * (K : ℝ) * ‖DxDm‖ := by
                        rw [Real.mul_self_sqrt (Nat.cast_nonneg K)]
                    _ = (K : ℝ) ^ 3 * ‖DxDm‖ := by ring
      _ = (K : ℝ) ^ 3 * ‖DxDm‖ := by rw [← Finset.sum_mul, a.2.2, one_mul]
  have h12 : |(1 / 2 : ℝ) * (hatAdv a (i, true) * qpos + hatAdv a (i, false) * qneg)| ≤
      (1 / 2 : ℝ) * ((K : ℝ) ^ 3 * ‖D2mm‖) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc |hatAdv a (i, true) * qpos + hatAdv a (i, false) * qneg|
        ≤ |hatAdv a (i, true) * qpos| + |hatAdv a (i, false) * qneg| := abs_add_le _ _
      _ ≤ hatAdv a (i, true) * ((K : ℝ) ^ 3 * ‖D2mm‖) +
            hatAdv a (i, false) * ((K : ℝ) ^ 3 * ‖D2mm‖) := add_le_add h1 h2
      _ = (K : ℝ) ^ 3 * ‖D2mm‖ := by
          rw [← add_mul, hatAdv_true_add_false a i, one_mul]
  calc |(1 / 2 : ℝ) * (hatAdv a (i, true) * qpos + hatAdv a (i, false) * qneg) + (1 / 2 : ℝ) * qtr|
      ≤ |(1 / 2 : ℝ) * (hatAdv a (i, true) * qpos + hatAdv a (i, false) * qneg)| +
          |(1 / 2 : ℝ) * qtr| := abs_add_le _ _
    _ ≤ (1 / 2 : ℝ) * ((K : ℝ) ^ 3 * ‖D2mm‖) + (1 / 2 : ℝ) * ((K : ℝ) ^ 3 * ‖DxDm‖) := by
        refine add_le_add h12 ?_
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ ≤ (K : ℝ) ^ 3 * (‖D2mm‖ + ‖DxDm‖) := by
        have hnn1 : 0 ≤ (K : ℝ) ^ 3 * ‖D2mm‖ := by positivity
        have hnn2 : 0 ≤ (K : ℝ) ^ 3 * ‖DxDm‖ := by positivity
        linarith

private lemma bddAbove_pdeUpperOperator {K : ℕ} (D2mm DxDm : Mat K) :
    BddAbove (Set.range fun p : Fin K × AdvDist K ↦ pdeGeneratorAt D2mm DxDm p.2 p.1) :=
  ⟨(K : ℝ) ^ 3 * (‖D2mm‖ + ‖DxDm‖), by
    rintro _ ⟨p, rfl⟩; exact (le_abs_self _).trans (abs_pdeGeneratorAt_le D2mm DxDm p.2 p.1)⟩

/-- Remark 3.1(iii): whenever $u_{\text{grad}}$ lies in the $K$-simplex,
`pdeOperator u_grad D2mm DxDm ≤ pdeUpperOperator D2mm DxDm`, so every supersolution of
`\label{eq:originalPDEu}` is a supersolution of `\label{eq:originalPDE}`. -/
theorem pdeOperator_le_pdeUpperOperator {K : ℕ} (hK : 0 < K)
    {u_grad : EuclideanSpace ℝ (Fin K)} (hnonneg : ∀ i : Fin K, 0 ≤ u_grad i)
    (hsum : ∑ i : Fin K, u_grad i = 1)
    (D2mm : Matrix (Fin K) (Fin K) ℝ) (DxDm : Matrix (Fin K) (Fin K) ℝ) :
    pdeOperator u_grad D2mm DxDm ≤ pdeUpperOperator D2mm DxDm := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  rw [pdeOperator_def, pdeUpperOperator_def]
  refine ciSup_le fun a ↦ ?_
  calc ∑ i : Fin K, u_grad i * pdeGeneratorAt D2mm DxDm a i
      ≤ ∑ i : Fin K, u_grad i * (⨆ p : Fin K × AdvDist K, pdeGeneratorAt D2mm DxDm p.2 p.1) :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_pdeUpperOperator D2mm DxDm) (i, a))
            (hnonneg i)
    _ = ⨆ p : Fin K × AdvDist K, pdeGeneratorAt D2mm DxDm p.2 p.1 := by
        rw [← Finset.sum_mul, hsum, one_mul]

/-- Remark 3.1(iii): `pdeUpperOperator` is globally Lipschitz continuous in
$(D^2_{mm} u, D_x D_m u)$ with Lipschitz constant $K^3$. -/
theorem lipschitz_pdeUpperOperator {K : ℕ} (hK : 0 < K)
    (D2mm₁ D2mm₂ DxDm₁ DxDm₂ : Matrix (Fin K) (Fin K) ℝ) :
    |pdeUpperOperator D2mm₁ DxDm₁ - pdeUpperOperator D2mm₂ DxDm₂| ≤
      (K : ℝ) ^ 3 * (‖D2mm₁ - D2mm₂‖ + ‖DxDm₁ - DxDm₂‖) := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  have htr_sub : ∀ (M₁ M₂ : Mat K), Matrix.trace (M₁ - M₂) = Matrix.trace M₁ - Matrix.trace M₂ :=
    fun M₁ M₂ ↦ by simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, Finset.sum_sub_distrib]
  have hdiff_gen : ∀ (A₁ A₂ B₁ B₂ : Mat K) (p : Fin K × AdvDist K),
      pdeGeneratorAt A₁ B₁ p.2 p.1 - pdeGeneratorAt A₂ B₂ p.2 p.1 =
        pdeGeneratorAt (A₁ - A₂) (B₁ - B₂) p.2 p.1 := by
    intro A₁ A₂ B₁ B₂ ⟨i, a⟩
    simp only [pdeGeneratorAt_def, Matrix.sub_mulVec, dotProduct_sub, Matrix.sub_mul, htr_sub]
    ring
  have h1 : pdeUpperOperator D2mm₁ DxDm₁ - pdeUpperOperator D2mm₂ DxDm₂ ≤
      (K : ℝ) ^ 3 * (‖D2mm₁ - D2mm₂‖ + ‖DxDm₁ - DxDm₂‖) := by
    rw [pdeUpperOperator_def, sub_le_iff_le_add]
    refine ciSup_le fun p ↦ ?_
    have hstep := (le_abs_self _).trans
      (abs_pdeGeneratorAt_le (D2mm₁ - D2mm₂) (DxDm₁ - DxDm₂) p.2 p.1)
    rw [← hdiff_gen] at hstep
    have hci := le_ciSup (bddAbove_pdeUpperOperator D2mm₂ DxDm₂) p
    rw [← pdeUpperOperator_def] at hci
    linarith
  have h2 : pdeUpperOperator D2mm₂ DxDm₂ - pdeUpperOperator D2mm₁ DxDm₁ ≤
      (K : ℝ) ^ 3 * (‖D2mm₁ - D2mm₂‖ + ‖DxDm₁ - DxDm₂‖) := by
    rw [pdeUpperOperator_def, sub_le_iff_le_add]
    refine ciSup_le fun p ↦ ?_
    have hstep := (le_abs_self _).trans
      (abs_pdeGeneratorAt_le (D2mm₂ - D2mm₁) (DxDm₂ - DxDm₁) p.2 p.1)
    rw [← hdiff_gen, norm_sub_rev D2mm₂ D2mm₁, norm_sub_rev DxDm₂ DxDm₁] at hstep
    have hci := le_ciSup (bddAbove_pdeUpperOperator D2mm₁ DxDm₁) p
    rw [← pdeUpperOperator_def] at hci
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

end WassersteinPDEOperators

/-! ### Section 3: Remark 4.2 Positive Semidefinite Matrices and HJB Trace Form -/

section Remark42HJB

/-- Rank-two positive semidefinite matrix
$\Sigma(i, a) := \hat{a}(i) \mathcal{V}_{a, i} \mathcal{V}_{a, i}^\top +
\hat{a}(-i) \mathcal{V}_{a, -i} \mathcal{V}_{a, -i}^\top$ (Remark 4.2). -/
def sigmaMat {K : ℕ} (i : Fin K) (a : AdvDist K) : Matrix (Fin K) (Fin K) ℝ :=
  hatAdv a (i, true) •
    Matrix.vecMulVec (advMeanShiftPos a i).ofLp (advMeanShiftPos a i).ofLp +
  hatAdv a (i, false) •
    Matrix.vecMulVec (advMeanShiftNeg a i).ofLp (advMeanShiftNeg a i).ofLp

/-- Unfolding formula for `sigmaMat`. -/
lemma sigmaMat_def {K : ℕ} (i : Fin K) (a : AdvDist K) :
    sigmaMat i a =
      hatAdv a (i, true) •
        Matrix.vecMulVec (advMeanShiftPos a i).ofLp (advMeanShiftPos a i).ofLp +
      hatAdv a (i, false) •
        Matrix.vecMulVec (advMeanShiftNeg a i).ofLp (advMeanShiftNeg a i).ofLp := rfl

/-- Conditional variance covariance matrix
$\tilde{\Sigma}(i, a) := M(i, a) - \Sigma(i, a)$ (Remark 4.2). -/
def sigmaTildeMat {K : ℕ} (i : Fin K) (a : AdvDist K) : Matrix (Fin K) (Fin K) ℝ :=
  stepSecondMoment i a - sigmaMat i a

/-- Unfolding formula for `sigmaTildeMat`. -/
lemma sigmaTildeMat_def {K : ℕ} (i : Fin K) (a : AdvDist K) :
    sigmaTildeMat i a = stepSecondMoment i a - sigmaMat i a := rfl

private lemma isSymm_vecMulVec_self {K : ℕ} (v : Fin K → ℝ) :
    (Matrix.vecMulVec v v).IsSymm := by
  ext p q; simp [Matrix.vecMulVec_apply, mul_comm]

private lemma star_mulVec_vecMulVec_self {K : ℕ} (v x : Fin K → ℝ) :
    star x ⬝ᵥ (Matrix.vecMulVec v v).mulVec x = (dotProduct v x) ^ 2 := by
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply,
    Finset.mul_sum, sq]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

/-- Remark 4.2: $\Sigma(i, a)$ is positive semidefinite for all $i \in [K]$ and
$a \in \mathcal{P}(\{0,1\}^K)$. -/
theorem sigmaMat_posSemidef {K : ℕ} (i : Fin K) (a : AdvDist K) :
    (sigmaMat i a).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [sigmaMat_def]
    exact ((isSymm_vecMulVec_self _).smul _).add ((isSymm_vecMulVec_self _).smul _)
  · rw [sigmaMat_def, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
      Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      star_mulVec_vecMulVec_self, star_mulVec_vecMulVec_self]
    exact add_nonneg (mul_nonneg (hatAdv_nonneg a (i, true)) (sq_nonneg _))
      (mul_nonneg (hatAdv_nonneg a (i, false)) (sq_nonneg _))

/-- Remark 4.2: $\tilde{\Sigma}(i, a)$ is positive semidefinite for all $i \in [K]$ and
$a \in \mathcal{P}(\{0,1\}^K)$ by the conditional second-moment inequality. -/
theorem sigmaTildeMat_posSemidef {K : ℕ} (i : Fin K) (a : AdvDist K) :
    (sigmaTildeMat i a).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [sigmaTildeMat_def, stepSecondMoment_def]
    refine Matrix.IsSymm.sub ?_ (sigmaMat_posSemidef i a).1
    induction (Finset.univ : Finset (Finset (Fin K))) using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      ext p q
      simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      refine Matrix.IsSymm.add ?_ ih
      by_cases hi : i ∈ j
      · simp only [hi, ↓reduceIte]
        exact (isSymm_vecMulVec_self _).smul _
      · simp only [hi, ↓reduceIte]
        exact (isSymm_vecMulVec_self _).smul _
  · rw [sigmaTildeMat_def, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg,
      sigmaMat_def, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
      Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      star_mulVec_vecMulVec_self, star_mulVec_vecMulVec_self,
      stepSecondMoment_def, Matrix.sum_mulVec, dotProduct_sum]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun j : Finset (Fin K) ↦ i ∈ j)
      (f := fun j ↦ star x ⬝ᵥ (a.1 j •
        (if i ∈ j then Matrix.vecMulVec (subsetVec K (Finset.univ \ j)).ofLp
          (subsetVec K (Finset.univ \ j)).ofLp
        else Matrix.vecMulVec (subsetVec K j).ofLp (subsetVec K j).ofLp)).mulVec x)).symm
    rw [hsplit]
    have hpos_var : hatAdv a (i, true) *
        (dotProduct (advMeanShiftPos a i).ofLp x) ^ 2 ≤
        ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j),
          star x ⬝ᵥ (a.1 j • (if i ∈ j then
            Matrix.vecMulVec (subsetVec K (Finset.univ \ j)).ofLp
              (subsetVec K (Finset.univ \ j)).ofLp
          else Matrix.vecMulVec (subsetVec K j).ofLp (subsetVec K j).ofLp)).mulVec x := by
      by_cases hy0 : hatAdv a (i, true) = 0
      · rw [hy0, zero_mul]
        refine Finset.sum_nonneg fun j hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [hj, ↓reduceIte]
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, star_mulVec_vecMulVec_self]
        exact mul_nonneg (a.2.1 j) (sq_nonneg _)
      · let S := Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j)
        let μ := dotProduct (advMeanShiftPos a i).ofLp x
        have hy : 0 < hatAdv a (i, true) :=
          lt_of_le_of_ne (hatAdv_nonneg a (i, true)) (Ne.symm hy0)
        have hmean : ∑ j ∈ S, a.1 j * dotProduct (subsetVec K (Finset.univ \ j)).ofLp x =
            hatAdv a (i, true) * μ := by
          dsimp only [μ]
          rw [← smul_eq_mul, ← smul_dotProduct, ← WithLp.ofLp_smul,
            hatAdv_smul_advMeanShiftPos a i hy]
          simp only [Finset.compl_eq_univ_sdiff]
          rw [dotProduct_sum_smul_left]
        have hsum_w : ∑ j ∈ S, a.1 j = hatAdv a (i, true) := (hatAdv_true a i).symm
        have hsq_nonneg : 0 ≤ ∑ j ∈ S, a.1 j *
            (dotProduct (subsetVec K (Finset.univ \ j)).ofLp x - μ) ^ 2 :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (a.2.1 j) (sq_nonneg _)
        have hexp : ∑ j ∈ S, a.1 j *
            (dotProduct (subsetVec K (Finset.univ \ j)).ofLp x - μ) ^ 2 =
            (∑ j ∈ S, a.1 j * (dotProduct (subsetVec K (Finset.univ \ j)).ofLp x) ^ 2) -
              hatAdv a (i, true) * μ ^ 2 := by
          have hterm : ∀ j ∈ S, a.1 j *
              (dotProduct (subsetVec K (Finset.univ \ j)).ofLp x - μ) ^ 2 =
              a.1 j * (dotProduct (subsetVec K (Finset.univ \ j)).ofLp x) ^ 2 -
                2 * μ * (a.1 j * dotProduct (subsetVec K (Finset.univ \ j)).ofLp x) +
                a.1 j * μ ^ 2 := fun j _ ↦ by ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.sum_mul, hmean, hsum_w]
          ring
        have hrew : (∑ j ∈ S, star x ⬝ᵥ (a.1 j • (if i ∈ j then
            Matrix.vecMulVec (subsetVec K (Finset.univ \ j)).ofLp
              (subsetVec K (Finset.univ \ j)).ofLp
          else Matrix.vecMulVec (subsetVec K j).ofLp (subsetVec K j).ofLp)).mulVec x) =
            ∑ j ∈ S, a.1 j * (dotProduct (subsetVec K (Finset.univ \ j)).ofLp x) ^ 2 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [hj, ↓reduceIte]
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, star_mulVec_vecMulVec_self]
        rw [hrew]; dsimp only [μ] at hsq_nonneg hexp; linarith
    have hneg_var : hatAdv a (i, false) *
        (dotProduct (advMeanShiftNeg a i).ofLp x) ^ 2 ≤
        ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∉ j),
          star x ⬝ᵥ (a.1 j • (if i ∈ j then
            Matrix.vecMulVec (subsetVec K (Finset.univ \ j)).ofLp
              (subsetVec K (Finset.univ \ j)).ofLp
          else Matrix.vecMulVec (subsetVec K j).ofLp (subsetVec K j).ofLp)).mulVec x := by
      by_cases hy0 : hatAdv a (i, false) = 0
      · rw [hy0, zero_mul]
        refine Finset.sum_nonneg fun j hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [hj, ↓reduceIte]
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, star_mulVec_vecMulVec_self]
        exact mul_nonneg (a.2.1 j) (sq_nonneg _)
      · let S := Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∉ j)
        let μ := dotProduct (advMeanShiftNeg a i).ofLp x
        have hy : 0 < hatAdv a (i, false) :=
          lt_of_le_of_ne (hatAdv_nonneg a (i, false)) (Ne.symm hy0)
        have hmean : ∑ j ∈ S, a.1 j * dotProduct (subsetVec K j).ofLp x =
            hatAdv a (i, false) * μ := by
          dsimp only [μ]
          rw [← smul_eq_mul, ← smul_dotProduct, ← WithLp.ofLp_smul,
            hatAdv_smul_advMeanShiftNeg a i hy,
            dotProduct_sum_smul_left (ι := Finset (Fin K))]
        have hsum_w : ∑ j ∈ S, a.1 j = hatAdv a (i, false) := (hatAdv_false a i).symm
        have hsq_nonneg : 0 ≤ ∑ j ∈ S, a.1 j *
            (dotProduct (subsetVec K j).ofLp x - μ) ^ 2 :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (a.2.1 j) (sq_nonneg _)
        have hexp : ∑ j ∈ S, a.1 j *
            (dotProduct (subsetVec K j).ofLp x - μ) ^ 2 =
            (∑ j ∈ S, a.1 j * (dotProduct (subsetVec K j).ofLp x) ^ 2) -
              hatAdv a (i, false) * μ ^ 2 := by
          have hterm : ∀ j ∈ S, a.1 j *
              (dotProduct (subsetVec K j).ofLp x - μ) ^ 2 =
              a.1 j * (dotProduct (subsetVec K j).ofLp x) ^ 2 -
                2 * μ * (a.1 j * dotProduct (subsetVec K j).ofLp x) +
                a.1 j * μ ^ 2 := fun j _ ↦ by ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.sum_mul, hmean, hsum_w]
          ring
        have hrew : (∑ j ∈ S, star x ⬝ᵥ (a.1 j • (if i ∈ j then
            Matrix.vecMulVec (subsetVec K (Finset.univ \ j)).ofLp
              (subsetVec K (Finset.univ \ j)).ofLp
          else Matrix.vecMulVec (subsetVec K j).ofLp (subsetVec K j).ofLp)).mulVec x) =
            ∑ j ∈ S, a.1 j * (dotProduct (subsetVec K j).ofLp x) ^ 2 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [hj, ↓reduceIte]
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, star_mulVec_vecMulVec_self]
        rw [hrew]; dsimp only [μ] at hsq_nonneg hexp; linarith
    exact add_le_add hpos_var hneg_var

/-- The Wasserstein Hessian $\mathcal{H} u(t, m) := \int D_x D_m u(t, m, x)\,dm(x) +
\iint D^2_{mm} u(t, m, x, y)\,dm(x)\,dm(y)$ (Remark 4.2, line 765). -/
def wassersteinHessian {K : ℕ} (DxDm : Matrix (Fin K) (Fin K) ℝ)
    (D2mm : Matrix (Fin K) (Fin K) ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  DxDm + D2mm

/-- Unfolding formula for `wassersteinHessian`. -/
lemma wassersteinHessian_def {K : ℕ} (DxDm : Matrix (Fin K) (Fin K) ℝ)
    (D2mm : Matrix (Fin K) (Fin K) ℝ) :
    wassersteinHessian DxDm D2mm = DxDm + D2mm := rfl

/-- Entry formula for `wassersteinHessian`. -/
@[simp, grind =]
lemma wassersteinHessian_apply {K : ℕ} (DxDm : Matrix (Fin K) (Fin K) ℝ)
    (D2mm : Matrix (Fin K) (Fin K) ℝ) (p q : Fin K) :
    wassersteinHessian DxDm D2mm p q = DxDm p q + D2mm p q := rfl

/-- Remark 4.2, Eq. `\label{eq:wpde3}`: Hamilton–Jacobi–Bellman trace representation
$\mathcal{G}(D^2_{mm} u, D_x D_m u; a, i) =
\frac{1}{2}\mathrm{Tr}(\mathcal{H} u \cdot \Sigma(i, a) + D_x D_m u \cdot \tilde{\Sigma}(i, a))$. -/
theorem pdeGeneratorAt_eq_trace_wpde3 {K : ℕ} (D2mm : Matrix (Fin K) (Fin K) ℝ)
    (DxDm : Matrix (Fin K) (Fin K) ℝ) (a : AdvDist K) (i : Fin K) :
    pdeGeneratorAt D2mm DxDm a i =
      (1 / 2 : ℝ) * Matrix.trace
        (wassersteinHessian DxDm D2mm * sigmaMat i a + DxDm * sigmaTildeMat i a) := by
  have htr_add : ∀ (M₁ M₂ : Mat K), Matrix.trace (M₁ + M₂) = Matrix.trace M₁ + Matrix.trace M₂ :=
    fun M₁ M₂ ↦ by simp only [Matrix.trace, Matrix.diag, Matrix.add_apply, Finset.sum_add_distrib]
  have htr_sub : ∀ (M₁ M₂ : Mat K), Matrix.trace (M₁ - M₂) = Matrix.trace M₁ - Matrix.trace M₂ :=
    fun M₁ M₂ ↦ by simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, Finset.sum_sub_distrib]
  have htr_smul : ∀ (c : ℝ) (M : Mat K), Matrix.trace (c • M) = c * Matrix.trace M := fun c M ↦ by
    simp only [Matrix.trace, Matrix.diag, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [wassersteinHessian_def, sigmaTildeMat_def, Matrix.add_mul, Matrix.mul_sub,
    htr_add, htr_add, htr_sub, pdeGeneratorAt_def]
  have htr_sigma : Matrix.trace (D2mm * sigmaMat i a) =
      hatAdv a (i, true) * dotProduct (advMeanShiftPos a i).ofLp
        (D2mm.mulVec (advMeanShiftPos a i).ofLp) +
      hatAdv a (i, false) * dotProduct (advMeanShiftNeg a i).ofLp
        (D2mm.mulVec (advMeanShiftNeg a i).ofLp) := by
    rw [sigmaMat_def, Matrix.mul_add, htr_add, Matrix.mul_smul, Matrix.mul_smul,
      htr_smul, htr_smul, trace_mul_vecMulVec, trace_mul_vecMulVec]
  rw [htr_sigma]
  ring

end Remark42HJB

end Papers.arxiv_2209_01256
