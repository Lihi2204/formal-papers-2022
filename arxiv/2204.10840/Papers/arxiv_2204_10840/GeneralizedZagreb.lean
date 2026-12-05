module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saylé C. Sigarreta, Saylí M. Sigarreta,
   Hugo Cruz-Suárez, "Probabilistic Methods in the Study of Topological Indices on Random Spider
   Trees", arXiv:2204.10840v1, https://arxiv.org/abs/2204.10840v1. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10840.Leaves
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Generalized Zagreb Index on Random Spider Trees

Exact moment generating function derivatives, moment asymptotics, convergence in probability,
and $L^r$ convergence ($r > 0$) for the generalized Zagreb index $Z_n^g$ of a random spider tree,
proving Proposition 4 (`\label{t1}`), Corollary 1 (`\label{c3}`), Theorem 1 (`\label{h}`),
Theorem 2 (`\label{s7}`), and Corollary 2 (`\label{f}`) in Section 3.1 (`\label{pa}`) of
`arXiv:2204.10840` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_10840.generalizedZagrebRV`: random variable
  $Z_n^g = L_n^\alpha + (1 - 2^\alpha) L_n + 2^\alpha (n + 2)$.
* `Papers.arxiv_2204_10840.rstMgfChangeVar`,
  `Papers.arxiv_2204_10840.rstMgfTransformed`: exponential change of variables
  $u(t) = 1 - p + p e^t$ and transformed MGF $\widetilde{M}_{L_n}(u)$.
* `Papers.arxiv_2204_10840.mgf_iteratedDeriv_chain`: Proposition 4 (`\label{t1}`) expressing
  $\frac{d^\alpha M_{L_n}}{dt^\alpha}(t)$ via Stirling numbers of the second kind.
* `Papers.arxiv_2204_10840.mgf_iteratedDeriv_zero`: Corollary 1 (`\label{c3}`) specializing
  Proposition 4 at $t = 0$.
* `Papers.arxiv_2204_10840.mgf_iteratedDeriv_zero_asymptotic`: Theorem 1 (`\label{h}`) giving the
  two-term asymptotic expansion of $\frac{d^\alpha M_{L_n}}{dt^\alpha}(0)$.
* `Papers.arxiv_2204_10840.generalizedZagreb_mean_asymptotic`,
  `Papers.arxiv_2204_10840.generalizedZagreb_secondMoment_asymptotic`,
  `Papers.arxiv_2204_10840.generalizedZagreb_variance_asymptotic`: asymptotic mean, second
  moment, and variance of $Z_n^g$ for $\alpha \ge 3$.
* `Papers.arxiv_2204_10840.generalizedZagreb_tendstoInMeasure`: Theorem 2 (`\label{s7}`),
  $Z_n^g / n^\alpha \xrightarrow{P} p^\alpha$ as $n \to \infty$.
* `Papers.arxiv_2204_10840.generalizedZagreb_tendsto_Lp`: Corollary 2 (`\label{f}`),
  $Z_n^g / n^\alpha \xrightarrow{L^r} p^\alpha$ as $n \to \infty$ for every $r > 0$.

## Source correspondence

* Section 3.1 (`\label{pa}`), Eq. `\eqref{j}`, Proposition 4 (`\label{t1}`), Corollary 1
  (`\label{c3}`), Theorem 1 (`\label{h}`), Theorem 2 (`\label{s7}`), and Corollary 2 (`\label{f}`).
-/

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped Topology ENNReal

namespace Papers.arxiv_2204_10840

public section

/-! ### Generalized Zagreb Random Variable & Exponential MGF Substitution -/

/-- Random variable $Z_n^g(\omega) = L_n(\omega)^\alpha + (1 - 2^\alpha) L_n(\omega) +
2^\alpha (n + 2)$ representing the generalized Zagreb index at stage $n \ge 1$ (`\eqref{j}`). -/
noncomputable def generalizedZagrebRV {Ω : Type*} (L : ℕ → Ω → ℕ) (α : ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  (leafReal L n ω) ^ α + (1 - (2 : ℝ) ^ α) * leafReal L n ω + (2 : ℝ) ^ α * ((n : ℝ) + 2)

theorem generalizedZagrebRV_def {Ω : Type*} (L : ℕ → Ω → ℕ) (α : ℝ) (n : ℕ) :
    generalizedZagrebRV L α n = fun ω ↦
      (leafReal L n ω) ^ α + (1 - (2 : ℝ) ^ α) * leafReal L n ω + (2 : ℝ) ^ α * ((n : ℝ) + 2) := by
  unfold generalizedZagrebRV; rfl

@[simp]
theorem generalizedZagrebRV_apply {Ω : Type*} (L : ℕ → Ω → ℕ) (α : ℝ) (n : ℕ) (ω : Ω) :
    generalizedZagrebRV L α n ω =
      (leafReal L n ω) ^ α + (1 - (2 : ℝ) ^ α) * leafReal L n ω + (2 : ℝ) ^ α * ((n : ℝ) + 2) := by
  unfold generalizedZagrebRV; rfl

/-- Connection between any spider tree configuration `c` with `L n ω` leaves and the random
variable `generalizedZagrebRV L α n ω`. -/
theorem generalizedZagrebIndex_spiderGraph_eq_generalizedZagrebRV {Ω : Type*}
    {L : ℕ → Ω → ℕ} {n : ℕ} {ω : Ω} (c : SpiderLegConfig n (L n ω)) (α : ℝ) :
    generalizedZagrebIndex c.graph α = generalizedZagrebRV L α n ω := by
  rw [c.generalizedZagrebIndex_eq α, generalizedZagrebRV_apply, leafReal_apply]

/-- Change-of-variables map $u(t) = 1 - p + p e^t$ from the proof of Proposition 4
(`\label{t1}`). -/
noncomputable def rstMgfChangeVar (p : unitInterval) (t : ℝ) : ℝ :=
  1 - (p : ℝ) + (p : ℝ) * Real.exp t

theorem rstMgfChangeVar_def (p : unitInterval) :
    rstMgfChangeVar p = fun t ↦ 1 - (p : ℝ) + (p : ℝ) * Real.exp t := by
  unfold rstMgfChangeVar; rfl

@[simp]
theorem rstMgfChangeVar_apply (p : unitInterval) (t : ℝ) :
    rstMgfChangeVar p t = 1 - (p : ℝ) + (p : ℝ) * Real.exp t := by
  unfold rstMgfChangeVar; rfl

theorem rstMgfChangeVar_zero (p : unitInterval) : rstMgfChangeVar p 0 = 1 := by
  simp

/-- Transformed moment generating function $\widetilde{M}_{L_n}(u) = u^{n-1} ((u + p - 1)/p)^3$
such that $M_{L_n}(t) = \widetilde{M}_{L_n}(u(t))$. -/
noncomputable def rstMgfTransformed (n : ℕ) (p : unitInterval) (u : ℝ) : ℝ :=
  u ^ (n - 1) * ((u + (p : ℝ) - 1) / (p : ℝ)) ^ 3

theorem rstMgfTransformed_def (n : ℕ) (p : unitInterval) :
    rstMgfTransformed n p = fun u ↦ u ^ (n - 1) * ((u + (p : ℝ) - 1) / (p : ℝ)) ^ 3 := by
  unfold rstMgfTransformed; rfl

@[simp]
theorem rstMgfTransformed_apply (n : ℕ) (p : unitInterval) (u : ℝ) :
    rstMgfTransformed n p u = u ^ (n - 1) * ((u + (p : ℝ) - 1) / (p : ℝ)) ^ 3 := by
  unfold rstMgfTransformed; rfl

/-- Composition identity $M_{L_n}(t) = \widetilde{M}_{L_n}(u(t))$ for $n \ge 1$ and $0 < p < 1$. -/
theorem mgf_leafReal_eq_rstMgfTransformed_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {L : ℕ → Ω → ℕ}
    (hL : IsRSTLeafProcess P p L) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    mgf (leafReal L n) P t = rstMgfTransformed n p (rstMgfChangeVar p t) := by
  have hp0 : (p : ℝ) ≠ 0 := hL.p_pos.ne'
  rw [rst_mgf_leaves hL hn t, rstMgfTransformed_apply, rstMgfChangeVar_apply]
  have hsub : (1 - (p : ℝ) + (p : ℝ) * Real.exp t + (p : ℝ) - 1) / (p : ℝ) = Real.exp t := by
    have hnum : 1 - (p : ℝ) + (p : ℝ) * Real.exp t + (p : ℝ) - 1 = (p : ℝ) * Real.exp t := by ring
    rw [hnum, mul_div_cancel_left₀ _ hp0]
  rw [hsub, ← Real.exp_nat_mul]
  ring_nf

/-! ### Stirling Number Recurrences ($C_{\alpha, i}$) -/

private lemma stirlingSecond_self_eq_one (α : ℕ) : Nat.stirlingSecond α α = 1 :=
  Nat.stirlingSecond_self α

/-- Boundary identity $C_{\alpha, 1} = 1$ for $\alpha \ge 1$. -/
theorem stirlingSecond_one_eq_one {α : ℕ} (hα : 1 ≤ α) : Nat.stirlingSecond α 1 = 1 := by
  cases α with
  | zero => omega
  | succ m => exact Nat.stirlingSecond_one_right m

/-- Recurrence $C_{\alpha, i} = C_{\alpha - 1, i - 1} + i C_{\alpha - 1, i}$ for $\alpha \ge 1$ and
$i \ge 1$. -/
theorem stirlingSecond_recurrence {α i : ℕ} (hα : 1 ≤ α) (hi : 1 ≤ i) :
    Nat.stirlingSecond α i =
      Nat.stirlingSecond (α - 1) (i - 1) + i * Nat.stirlingSecond (α - 1) i := by
  cases α with
  | zero => omega
  | succ m =>
    rw [Nat.stirlingSecond_succ_left m i (by omega)]
    simp only [Nat.succ_sub_one]
    ring

/-- Subdiagonal identity $C_{\alpha, \alpha - 1} = \frac{\alpha(\alpha - 1)}{2}$ in $\mathbb{R}$ for
$\alpha \ge 1$. -/
theorem stirlingSecond_sub_one_cast {α : ℕ} (hα : 1 ≤ α) :
    (Nat.stirlingSecond α (α - 1) : ℝ) = (α : ℝ) * ((α : ℝ) - 1) / 2 := by
  induction α, hα using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h1 : 1 ≤ m + 1 := by omega
    simp only [Nat.add_sub_cancel]
    rw [stirlingSecond_recurrence h1 hm]
    simp only [Nat.succ_sub_one, stirlingSecond_self_eq_one]
    push_cast [hm]
    rw [ih]
    ring

/-! ### Proposition 4 (`\label{t1}`) & Corollary 1 (`\label{c3}`) -/

private lemma contDiff_rstMgfChangeVar (p : unitInterval) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (rstMgfChangeVar p) := by
  rw [rstMgfChangeVar_def]
  exact contDiff_const.add (contDiff_const.mul Real.contDiff_exp)

private lemma deriv_rstMgfChangeVar (p : unitInterval) (t : ℝ) :
    deriv (rstMgfChangeVar p) t = (p : ℝ) * Real.exp t := by
  rw [rstMgfChangeVar_def]
  exact (((Real.hasDerivAt_exp t).const_mul (p : ℝ)).const_add (1 - (p : ℝ))).deriv

private lemma contDiff_rstMgfTransformed (n : ℕ) (p : unitInterval) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (rstMgfTransformed n p) := by
  rw [rstMgfTransformed_def]
  refine (contDiff_id.pow (n - 1)).mul ?_
  exact (((contDiff_id.add contDiff_const).sub contDiff_const).div_const (p : ℝ)).pow 3

private lemma iteratedDeriv_comp_rstMgfChangeVar (p : unitInterval) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) {α : ℕ} (hα : 1 ≤ α) (t : ℝ) :
    iteratedDeriv α (fun s ↦ g (rstMgfChangeVar p s)) t =
      ∑ i ∈ Finset.Icc 1 α,
        (Nat.stirlingSecond α i : ℝ) * (p : ℝ) ^ i * Real.exp ((i : ℝ) * t) *
          iteratedDeriv i g (rstMgfChangeVar p t) := by
  induction α, hα using Nat.le_induction generalizing t with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, stirlingSecond_self_eq_one, Nat.cast_one,
      pow_one, one_mul, iteratedDeriv_one]
    have hg_diff : DifferentiableAt ℝ g (rstMgfChangeVar p t) :=
      (hg.differentiable (by decide)).differentiableAt
    have hu_diff : DifferentiableAt ℝ (rstMgfChangeVar p) t :=
      ((contDiff_rstMgfChangeVar p).differentiable (by decide)).differentiableAt
    have hcomp : (fun s ↦ g (rstMgfChangeVar p s)) = g ∘ rstMgfChangeVar p := rfl
    rw [hcomp, deriv_comp t hg_diff hu_diff, deriv_rstMgfChangeVar]
    ring
  | succ m hm ih =>
    have hfun : iteratedDeriv m (fun s ↦ g (rstMgfChangeVar p s)) =
        fun s ↦ ∑ i ∈ Finset.Icc 1 m,
          (Nat.stirlingSecond m i : ℝ) * (p : ℝ) ^ i * Real.exp ((i : ℝ) * s) *
            iteratedDeriv i g (rstMgfChangeVar p s) :=
      funext ih
    rw [iteratedDeriv_succ, hfun]
    let term : ℕ → ℝ → ℝ := fun i s ↦
      (Nat.stirlingSecond m i : ℝ) * (p : ℝ) ^ i * Real.exp ((i : ℝ) * s) *
        iteratedDeriv i g (rstMgfChangeVar p s)
    have hterm_deriv (i : ℕ) :
        HasDerivAt (term i)
          ((i : ℝ) * (Nat.stirlingSecond m i : ℝ) * (p : ℝ) ^ i * Real.exp ((i : ℝ) * t) *
            iteratedDeriv i g (rstMgfChangeVar p t) +
           (Nat.stirlingSecond m i : ℝ) * (p : ℝ) ^ (i + 1) *
            Real.exp (((i + 1 : ℕ) : ℝ) * t) *
            iteratedDeriv (i + 1) g (rstMgfChangeVar p t)) t := by
      have hexp : HasDerivAt (fun s ↦ Real.exp ((i : ℝ) * s))
          ((i : ℝ) * Real.exp ((i : ℝ) * t)) t := by
        have hlin : HasDerivAt (fun s ↦ (i : ℝ) * s) (i : ℝ) t := by
          simpa using (hasDerivAt_id t).const_mul (i : ℝ)
        exact ((Real.hasDerivAt_exp ((i : ℝ) * t)).comp t hlin).congr_deriv (by ring)
      have hcomp : HasDerivAt (fun s ↦ iteratedDeriv i g (rstMgfChangeVar p s))
          (iteratedDeriv (i + 1) g (rstMgfChangeVar p t) * ((p : ℝ) * Real.exp t)) t := by
        have hd1 : HasDerivAt (iteratedDeriv i g)
            (iteratedDeriv (i + 1) g (rstMgfChangeVar p t)) (rstMgfChangeVar p t) := by
          rw [iteratedDeriv_succ]
          exact ((ContDiff.differentiable_iteratedDeriv i hg
            (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top i))).differentiableAt).hasDerivAt
        have hd2 : HasDerivAt (rstMgfChangeVar p) ((p : ℝ) * Real.exp t) t := by
          rw [← deriv_rstMgfChangeVar]
          exact (((contDiff_rstMgfChangeVar p).differentiable
            (by decide)).differentiableAt).hasDerivAt
        exact hd1.comp t hd2
      have hprod := (hexp.const_mul ((Nat.stirlingSecond m i : ℝ) * (p : ℝ) ^ i)).mul hcomp
      refine hprod.congr_deriv ?_
      have hexp_add : Real.exp ((i : ℝ) * t) * Real.exp t =
          Real.exp (((i + 1 : ℕ) : ℝ) * t) := by
        rw [← Real.exp_add]
        push_cast
        ring_nf
      calc (Nat.stirlingSecond m i : ℝ) * (p : ℝ) ^ i * ((i : ℝ) * Real.exp ((i : ℝ) * t)) *
              iteratedDeriv i g (rstMgfChangeVar p t) +
            (Nat.stirlingSecond m i : ℝ) * (p : ℝ) ^ i * Real.exp ((i : ℝ) * t) *
              (iteratedDeriv (i + 1) g (rstMgfChangeVar p t) * ((p : ℝ) * Real.exp t))
          = (i : ℝ) * (Nat.stirlingSecond m i : ℝ) * (p : ℝ) ^ i * Real.exp ((i : ℝ) * t) *
              iteratedDeriv i g (rstMgfChangeVar p t) +
            (Nat.stirlingSecond m i : ℝ) * (p : ℝ) ^ (i + 1) *
              (Real.exp ((i : ℝ) * t) * Real.exp t) *
              iteratedDeriv (i + 1) g (rstMgfChangeVar p t) := by
                rw [pow_succ]; ring
        _ = _ := by rw [hexp_add]
    have hsum_deriv :
        deriv (fun s ↦ ∑ i ∈ Finset.Icc 1 m, term i s) t =
          ∑ i ∈ Finset.Icc 1 m,
            ((i : ℝ) * (Nat.stirlingSecond m i : ℝ) * (p : ℝ) ^ i * Real.exp ((i : ℝ) * t) *
              iteratedDeriv i g (rstMgfChangeVar p t) +
             (Nat.stirlingSecond m i : ℝ) * (p : ℝ) ^ (i + 1) *
              Real.exp (((i + 1 : ℕ) : ℝ) * t) *
              iteratedDeriv (i + 1) g (rstMgfChangeVar p t)) := by
      have hsum_fn : (fun s ↦ ∑ i ∈ Finset.Icc 1 m, term i s) = ∑ i ∈ Finset.Icc 1 m, term i := by
        ext s; simp
      rw [hsum_fn]
      exact (HasDerivAt.sum fun i _ ↦ hterm_deriv i).deriv
    rw [hsum_deriv, Finset.sum_add_distrib]
    let A : ℕ → ℝ := fun i ↦
      (Nat.stirlingSecond m i : ℝ) * (p : ℝ) ^ i * Real.exp ((i : ℝ) * t) *
        iteratedDeriv i g (rstMgfChangeVar p t)
    have hshift :
        (∑ i ∈ Finset.Icc 1 m,
          (Nat.stirlingSecond m i : ℝ) * (p : ℝ) ^ (i + 1) *
            Real.exp (((i + 1 : ℕ) : ℝ) * t) *
            iteratedDeriv (i + 1) g (rstMgfChangeVar p t)) =
          ∑ j ∈ Finset.Icc 2 (m + 1),
            (Nat.stirlingSecond m (j - 1) : ℝ) * (p : ℝ) ^ j * Real.exp ((j : ℝ) * t) *
              iteratedDeriv j g (rstMgfChangeVar p t) := by
      refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_Icc] at hi ⊢
        omega
      · intro i₁ _ i₂ _ h
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        refine ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i _
        simp only [Nat.add_sub_cancel]
    rw [hshift]
    have hsplit1 :
        (∑ i ∈ Finset.Icc 1 m, (i : ℝ) * A i) =
          1 * A 1 + ∑ i ∈ Finset.Icc 2 m, (i : ℝ) * A i := by
      have h1_mem : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm⟩
      rw [← Finset.add_sum_erase (Finset.Icc 1 m) (fun i ↦ (i : ℝ) * A i) h1_mem]
      have herase : (Finset.Icc 1 m).erase 1 = Finset.Icc 2 m := by
        ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      rw [herase, Nat.cast_one]
    have hsplit2 :
        (∑ j ∈ Finset.Icc 2 (m + 1),
          (Nat.stirlingSecond m (j - 1) : ℝ) * (p : ℝ) ^ j * Real.exp ((j : ℝ) * t) *
            iteratedDeriv j g (rstMgfChangeVar p t)) =
          (∑ j ∈ Finset.Icc 2 m,
            (Nat.stirlingSecond m (j - 1) : ℝ) * (p : ℝ) ^ j * Real.exp ((j : ℝ) * t) *
              iteratedDeriv j g (rstMgfChangeVar p t)) +
          (Nat.stirlingSecond m m : ℝ) * (p : ℝ) ^ (m + 1) *
            Real.exp (((m + 1 : ℕ) : ℝ) * t) *
            iteratedDeriv (m + 1) g (rstMgfChangeVar p t) := by
      have hm1_mem : m + 1 ∈ Finset.Icc 2 (m + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      rw [← Finset.add_sum_erase (Finset.Icc 2 (m + 1)) _ hm1_mem, add_comm]
      have herase : (Finset.Icc 2 (m + 1)).erase (m + 1) = Finset.Icc 2 m := by
        ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      rw [herase, Nat.add_sub_cancel]
    have hsplit_rhs :
        (∑ i ∈ Finset.Icc 1 (m + 1),
          (Nat.stirlingSecond (m + 1) i : ℝ) * (p : ℝ) ^ i * Real.exp ((i : ℝ) * t) *
            iteratedDeriv i g (rstMgfChangeVar p t)) =
          (Nat.stirlingSecond (m + 1) 1 : ℝ) * (p : ℝ) ^ 1 * Real.exp ((1 : ℕ) * t) *
              iteratedDeriv 1 g (rstMgfChangeVar p t) +
            (∑ i ∈ Finset.Icc 2 m,
              (Nat.stirlingSecond (m + 1) i : ℝ) * (p : ℝ) ^ i * Real.exp ((i : ℝ) * t) *
                iteratedDeriv i g (rstMgfChangeVar p t)) +
            (Nat.stirlingSecond (m + 1) (m + 1) : ℝ) * (p : ℝ) ^ (m + 1) *
              Real.exp (((m + 1 : ℕ) : ℝ) * t) *
              iteratedDeriv (m + 1) g (rstMgfChangeVar p t) := by
      have h1_mem : 1 ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      rw [← Finset.add_sum_erase (Finset.Icc 1 (m + 1)) _ h1_mem]
      have herase1 : (Finset.Icc 1 (m + 1)).erase 1 = Finset.Icc 2 (m + 1) := by
        ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      rw [herase1]
      have hm1_mem : m + 1 ∈ Finset.Icc 2 (m + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      rw [← Finset.add_sum_erase (Finset.Icc 2 (m + 1)) _ hm1_mem]
      have herase2 : (Finset.Icc 2 (m + 1)).erase (m + 1) = Finset.Icc 2 m := by
        ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      rw [herase2]
      ring
    have hA_fold :
        (∑ x ∈ Finset.Icc 1 m,
          (x : ℝ) * (Nat.stirlingSecond m x : ℝ) * (p : ℝ) ^ x * Real.exp ((x : ℝ) * t) *
            iteratedDeriv x g (rstMgfChangeVar p t)) =
          ∑ i ∈ Finset.Icc 1 m, (i : ℝ) * A i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [A]; ring
    rw [hA_fold, hsplit1, hsplit2, hsplit_rhs]
    have hmid :
        (∑ i ∈ Finset.Icc 2 m, (i : ℝ) * A i) +
          (∑ j ∈ Finset.Icc 2 m,
            (Nat.stirlingSecond m (j - 1) : ℝ) * (p : ℝ) ^ j * Real.exp ((j : ℝ) * t) *
              iteratedDeriv j g (rstMgfChangeVar p t)) =
          ∑ i ∈ Finset.Icc 2 m,
            (Nat.stirlingSecond (m + 1) i : ℝ) * (p : ℝ) ^ i * Real.exp ((i : ℝ) * t) *
              iteratedDeriv i g (rstMgfChangeVar p t) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := by rw [Finset.mem_Icc] at hi; omega
      rw [stirlingSecond_recurrence (by omega : 1 ≤ m + 1) hi1]
      simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_mul, A]
      ring
    have h1_term : 1 * A 1 =
        (Nat.stirlingSecond (m + 1) 1 : ℝ) * (p : ℝ) ^ 1 * Real.exp ((1 : ℕ) * t) *
          iteratedDeriv 1 g (rstMgfChangeVar p t) := by
      simp only [A, stirlingSecond_one_eq_one hm, stirlingSecond_one_eq_one (by omega : 1 ≤ m + 1),
        Nat.cast_one, one_mul]
    have htop_term :
        (Nat.stirlingSecond m m : ℝ) * (p : ℝ) ^ (m + 1) *
            Real.exp (((m + 1 : ℕ) : ℝ) * t) *
            iteratedDeriv (m + 1) g (rstMgfChangeVar p t) =
          (Nat.stirlingSecond (m + 1) (m + 1) : ℝ) * (p : ℝ) ^ (m + 1) *
            Real.exp (((m + 1 : ℕ) : ℝ) * t) *
            iteratedDeriv (m + 1) g (rstMgfChangeVar p t) := by
      simp only [stirlingSecond_self_eq_one]
    rw [h1_term, htop_term, ← hmid]
    ring

/-- **Proposition 4 (`\label{t1}`)**: For $\alpha \ge 1$, $n \ge 1$, $0 < p < 1$, and
$t \in \mathbb{R}$,
$\frac{d^\alpha M_{L_n}}{dt^\alpha}(t) =
  \sum_{i=1}^{\alpha} C_{\alpha, i} p^i e^{it} \frac{d^i M_{L_n}}{du^i}(u(t))$. -/
theorem mgf_iteratedDeriv_chain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {L : ℕ → Ω → ℕ}
    (hL : IsRSTLeafProcess P p L) {n : ℕ} (hn : 1 ≤ n) {α : ℕ} (hα : 1 ≤ α) (t : ℝ) :
    iteratedDeriv α (mgf (leafReal L n) P) t =
      ∑ i ∈ Finset.Icc 1 α,
        (Nat.stirlingSecond α i : ℝ) * (p : ℝ) ^ i * Real.exp ((i : ℝ) * t) *
          iteratedDeriv i (rstMgfTransformed n p) (rstMgfChangeVar p t) := by
  have hfun : mgf (leafReal L n) P = fun s ↦ rstMgfTransformed n p (rstMgfChangeVar p s) :=
    funext (mgf_leafReal_eq_rstMgfTransformed_comp hL hn)
  rw [hfun]
  exact iteratedDeriv_comp_rstMgfChangeVar p (contDiff_rstMgfTransformed n p) hα t

/-- **Corollary 1 (`\label{c3}`)**: At $t = 0$, for $\alpha \ge 1$, $n \ge 1$, and $0 < p < 1$,
$\frac{d^\alpha M_{L_n}}{dt^\alpha}(0) =
  \sum_{i=1}^{\alpha} C_{\alpha, i} p^i \frac{d^i M_{L_n}}{du^i}(1)$. -/
theorem mgf_iteratedDeriv_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {L : ℕ → Ω → ℕ}
    (hL : IsRSTLeafProcess P p L) {n : ℕ} (hn : 1 ≤ n) {α : ℕ} (hα : 1 ≤ α) :
    iteratedDeriv α (mgf (leafReal L n) P) 0 =
      ∑ i ∈ Finset.Icc 1 α,
        (Nat.stirlingSecond α i : ℝ) * (p : ℝ) ^ i *
          iteratedDeriv i (rstMgfTransformed n p) 1 := by
  rw [mgf_iteratedDeriv_chain hL hn hα 0]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-! ### Exact $u$-Derivatives and Asymptotics (Theorem 1, `\label{h}`) -/

/-- Exact formula for $\frac{d^i \widetilde{M}_{L_n}}{du^i}(1)$ via falling factorials for
$n \ge 1$ and $p \ne 0$. -/
theorem iteratedDeriv_rstMgfTransformed_one {n : ℕ} (hn : 1 ≤ n) (p : unitInterval)
    (hp0 : (p : ℝ) ≠ 0) (i : ℕ) :
    iteratedDeriv i (rstMgfTransformed n p) 1 =
      (1 / (p : ℝ) ^ 3) *
        (((n - 1 : ℕ).descFactorial i : ℝ) * ((p : ℝ) - 1) ^ 3 +
         (n.descFactorial i : ℝ) * (3 * ((p : ℝ) - 1) ^ 2) +
         ((n + 1).descFactorial i : ℝ) * (3 * ((p : ℝ) - 1)) +
         ((n + 2).descFactorial i : ℝ)) := by
  have hexpand : rstMgfTransformed n p =
      (fun u : ℝ ↦ (1 / (p : ℝ) ^ 3) *
        (((p : ℝ) - 1) ^ 3 * u ^ (n - 1) +
         3 * ((p : ℝ) - 1) ^ 2 * u ^ n +
         3 * ((p : ℝ) - 1) * u ^ (n + 1) +
         u ^ (n + 2))) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
    ext u
    rw [rstMgfTransformed_apply]
    simp only [Nat.add_sub_cancel]
    have h1 : u ^ (m + 1) = u ^ m * u := pow_succ u m
    have h2 : u ^ (m + 1 + 1) = u ^ m * u ^ 2 := by
      rw [show m + 1 + 1 = m + 2 by omega, pow_add]
    have h3 : u ^ (m + 1 + 2) = u ^ m * u ^ 3 := by
      rw [show m + 1 + 2 = m + 3 by omega, pow_add]
    rw [h1, h2, h3]
    field_simp [hp0]
    ring
  rw [hexpand, iteratedDeriv_const_mul_field (1 / (p : ℝ) ^ 3)]
  have hp_sm : ∀ m : ℕ, ContDiffAt ℝ i (fun u : ℝ ↦ u ^ m) 1 := fun m ↦
    (contDiff_id.pow m).contDiffAt
  have h1 : ContDiffAt ℝ i (fun u : ℝ ↦ ((p : ℝ) - 1) ^ 3 * u ^ (n - 1)) 1 :=
    contDiffAt_const.mul (hp_sm (n - 1))
  have h2 : ContDiffAt ℝ i (fun u : ℝ ↦ 3 * ((p : ℝ) - 1) ^ 2 * u ^ n) 1 :=
    contDiffAt_const.mul (hp_sm n)
  have h3 : ContDiffAt ℝ i (fun u : ℝ ↦ 3 * ((p : ℝ) - 1) * u ^ (n + 1)) 1 :=
    contDiffAt_const.mul (hp_sm (n + 1))
  have h4 : ContDiffAt ℝ i (fun u : ℝ ↦ u ^ (n + 2)) 1 := hp_sm (n + 2)
  have h12 : ContDiffAt ℝ i
      ((fun u : ℝ ↦ ((p : ℝ) - 1) ^ 3 * u ^ (n - 1)) +
       (fun u : ℝ ↦ 3 * ((p : ℝ) - 1) ^ 2 * u ^ n)) 1 := h1.add h2
  have h123 : ContDiffAt ℝ i
      (((fun u : ℝ ↦ ((p : ℝ) - 1) ^ 3 * u ^ (n - 1)) +
        (fun u : ℝ ↦ 3 * ((p : ℝ) - 1) ^ 2 * u ^ n)) +
       (fun u : ℝ ↦ 3 * ((p : ℝ) - 1) * u ^ (n + 1))) 1 := h12.add h3
  have hsum_eq :
      (fun u : ℝ ↦ ((p : ℝ) - 1) ^ 3 * u ^ (n - 1) +
        3 * ((p : ℝ) - 1) ^ 2 * u ^ n +
        3 * ((p : ℝ) - 1) * u ^ (n + 1) +
        u ^ (n + 2)) =
      ((fun u : ℝ ↦ ((p : ℝ) - 1) ^ 3 * u ^ (n - 1)) +
       (fun u : ℝ ↦ 3 * ((p : ℝ) - 1) ^ 2 * u ^ n) +
       (fun u : ℝ ↦ 3 * ((p : ℝ) - 1) * u ^ (n + 1)) +
       (fun u : ℝ ↦ u ^ (n + 2))) := rfl
  rw [hsum_eq,
    iteratedDeriv_add h123 h4,
    iteratedDeriv_add h12 h3,
    iteratedDeriv_add h1 h2,
    iteratedDeriv_const_mul_field (((p : ℝ) - 1) ^ 3),
    iteratedDeriv_const_mul_field (3 * ((p : ℝ) - 1) ^ 2),
    iteratedDeriv_const_mul_field (3 * ((p : ℝ) - 1))]
  simp only [iteratedDeriv_pow, one_pow, mul_one]
  ring

private lemma isBigO_rpow_of_le {a b : ℤ} (hab : a ≤ b) :
    (fun n : ℕ ↦ (n : ℝ) ^ a) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ b) := by
  rw [isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Real.norm_eq_abs, abs_of_pos (zpow_pos hn_pos a),
    Real.norm_eq_abs, abs_of_pos (zpow_pos hn_pos b), one_mul]
  exact zpow_le_zpow_right₀ hn_ge1 hab

private lemma isBigO_mul_rpow {f g : ℕ → ℝ} {a b c : ℤ}
    (hf : f =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ a))
    (hg : g =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ b))
    (habc : a + b ≤ c) :
    (fun n : ℕ ↦ f n * g n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ c) := by
  have hmul : (fun n : ℕ ↦ f n * g n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ a * (n : ℝ) ^ b) :=
    hf.mul hg
  refine hmul.trans ((IsBigO.of_bound 1 ?_).trans (isBigO_rpow_of_le habc))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← zpow_add₀ hn0, one_mul]

private lemma isBigO_const_mul_rpow (c : ℝ) (a : ℤ) :
    (fun n : ℕ ↦ c * (n : ℝ) ^ a) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ a) :=
  (isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ a) atTop).const_mul_left c

private lemma isBigO_natCast_add_const (c : ℝ) :
    (fun n : ℕ ↦ (n : ℝ) + c) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℤ)) := by
  have h1 : (fun n : ℕ ↦ (n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℤ)) := by
    simp only [zpow_one]; exact isBigO_refl _ _
  have h2 : (fun _ : ℕ ↦ c) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℤ)) := by
    simpa only [zpow_zero, mul_one] using (isBigO_const_mul_rpow c 0).trans
      (isBigO_rpow_of_le (by norm_num : (0 : ℤ) ≤ 1))
  exact h1.add h2

private lemma descFactorial_shift_asymptotic (k : ℤ) (i : ℕ) :
    (fun n : ℕ ↦ (((n + k).toNat.descFactorial i : ℕ) : ℝ) -
      ((n : ℝ) ^ i + ((i : ℝ) * (2 * (k : ℝ) + 1 - (i : ℝ)) / 2) *
        (n : ℝ) ^ ((i : ℤ) - 1))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((i : ℤ) - 2)) := by
  induction i with
  | zero =>
    refine IsBigO.of_bound 0 ?_
    filter_upwards with n
    simp only [Nat.descFactorial_zero, Nat.cast_one, pow_zero, Nat.cast_zero, zero_mul]
    norm_num
  | succ m ih =>
    let coeff : ℕ → ℝ := fun j ↦ (j : ℝ) * (2 * (k : ℝ) + 1 - (j : ℝ)) / 2
    let rem : ℕ → ℝ := fun n ↦
      (((n + k).toNat.descFactorial m : ℕ) : ℝ) -
        ((n : ℝ) ^ m + coeff m * (n : ℝ) ^ ((m : ℤ) - 1))
    have hrem : rem =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ ((m : ℤ) - 2)) := ih
    have hlin : (fun n : ℕ ↦ (n : ℝ) + ((k : ℝ) - (m : ℝ))) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℤ)) := isBigO_natCast_add_const ((k : ℝ) - (m : ℝ))
    have hterm1 : (fun n : ℕ ↦ rem n * ((n : ℝ) + ((k : ℝ) - (m : ℝ)))) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (((m + 1 : ℕ) : ℤ) - 2)) :=
      isBigO_mul_rpow hrem hlin (by omega)
    have hterm2 : (fun n : ℕ ↦ coeff m * ((k : ℝ) - (m : ℝ)) * (n : ℝ) ^ ((m : ℤ) - 1)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (((m + 1 : ℕ) : ℤ) - 2)) :=
      (isBigO_const_mul_rpow _ _).trans (isBigO_rpow_of_le (by omega))
    have hcomb := hterm1.add hterm2
    refine hcomb.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (k.natAbs + m + 1)] with n hn
    have hk_bound : -(k.natAbs : ℤ) ≤ k := by
      cases k with
      | ofNat m₀ => simp
      | negSucc m₀ => simp; omega
    have hnk_nonneg : 0 ≤ (n : ℤ) + k := by omega
    have hmn_le : m ≤ ((n : ℤ) + k).toNat := by omega
    have hdesc : ((((n : ℤ) + k).toNat.descFactorial (m + 1) : ℕ) : ℝ) =
        ((((n : ℤ) + k).toNat.descFactorial m : ℕ) : ℝ) * ((n : ℝ) + ((k : ℝ) - (m : ℝ))) := by
      rw [Nat.descFactorial_succ, mul_comm, Nat.cast_mul, Nat.cast_sub hmn_le]
      have htoNat : ((((n : ℤ) + k).toNat : ℕ) : ℝ) = (n : ℝ) + (k : ℝ) := by
        have h1 : ((((n : ℤ) + k).toNat : ℕ) : ℤ) = (n : ℤ) + k := Int.toNat_of_nonneg hnk_nonneg
        exact_mod_cast h1
      rw [htoNat]
      ring
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow1 : (n : ℝ) ^ (m + 1) = (n : ℝ) ^ m * (n : ℝ) := pow_succ (n : ℝ) m
    have hpow2 : (n : ℝ) ^ (((m + 1 : ℕ) : ℤ) - 1) = (n : ℝ) ^ ((m : ℤ) - 1) * (n : ℝ) := by
      have hexp : ((m + 1 : ℕ) : ℤ) - 1 = ((m : ℤ) - 1) + 1 := by push_cast; ring
      rw [hexp, zpow_add₀ hn0, zpow_one]
    have hpow3 : (n : ℝ) ^ m = (n : ℝ) ^ ((m : ℤ) - 1) * (n : ℝ) := by
      calc (n : ℝ) ^ m = (n : ℝ) ^ (m : ℤ) := (zpow_natCast (n : ℝ) m).symm
        _ = (n : ℝ) ^ (((m : ℤ) - 1) + 1) := by congr 1; ring
        _ = (n : ℝ) ^ ((m : ℤ) - 1) * (n : ℝ) := by rw [zpow_add₀ hn0, zpow_one]
    have hcoeff_rel : coeff (m + 1) = coeff m + ((k : ℝ) - (m : ℝ)) := by
      dsimp [coeff]; push_cast; ring
    change rem n * ((n : ℝ) + ((k : ℝ) - (m : ℝ))) +
        coeff m * ((k : ℝ) - (m : ℝ)) * (n : ℝ) ^ ((m : ℤ) - 1) =
      (((n + k).toNat.descFactorial (m + 1) : ℕ) : ℝ) -
        ((n : ℝ) ^ (m + 1) + coeff (m + 1) * (n : ℝ) ^ (((m + 1 : ℕ) : ℤ) - 1))
    rw [hdesc, hpow1, hpow2, hcoeff_rel]
    dsimp [rem]
    calc ((((n + k).toNat.descFactorial m : ℕ) : ℝ) -
            ((n : ℝ) ^ m + coeff m * (n : ℝ) ^ ((m : ℤ) - 1))) *
          ((n : ℝ) + ((k : ℝ) - (m : ℝ))) +
        coeff m * ((k : ℝ) - (m : ℝ)) * (n : ℝ) ^ ((m : ℤ) - 1)
      = (((n + k).toNat.descFactorial m : ℕ) : ℝ) * ((n : ℝ) + ((k : ℝ) - (m : ℝ))) -
          ((n : ℝ) ^ m * (n : ℝ) +
           ((k : ℝ) - (m : ℝ)) * (n : ℝ) ^ m +
           coeff m * ((n : ℝ) ^ ((m : ℤ) - 1) * (n : ℝ))) := by ring
      _ = (((n + k).toNat.descFactorial m : ℕ) : ℝ) * ((n : ℝ) + ((k : ℝ) - (m : ℝ))) -
          ((n : ℝ) ^ m * (n : ℝ) +
           (coeff m + ((k : ℝ) - (m : ℝ))) * ((n : ℝ) ^ ((m : ℤ) - 1) * (n : ℝ))) := by
             rw [hpow3]; ring

private lemma iteratedDeriv_rstMgfTransformed_one_asymptotic {p : unitInterval}
    (hp0 : (p : ℝ) ≠ 0) (i : ℕ) :
    (fun n : ℕ ↦ iteratedDeriv i (rstMgfTransformed n p) 1 -
      ((n : ℝ) ^ i - ((i : ℝ) * ((i : ℝ) * (p : ℝ) + (p : ℝ) - 6) / (2 * (p : ℝ))) *
        (n : ℝ) ^ ((i : ℤ) - 1))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((i : ℤ) - 2)) := by
  let b_m1 : ℝ := ((p : ℝ) - 1) ^ 3
  let b_0 : ℝ := 3 * ((p : ℝ) - 1) ^ 2
  let b_1 : ℝ := 3 * ((p : ℝ) - 1)
  let b_2 : ℝ := 1
  have hm1 := (descFactorial_shift_asymptotic (-1) i).const_mul_left (b_m1 / (p : ℝ) ^ 3)
  have h0 := (descFactorial_shift_asymptotic 0 i).const_mul_left (b_0 / (p : ℝ) ^ 3)
  have h1 := (descFactorial_shift_asymptotic 1 i).const_mul_left (b_1 / (p : ℝ) ^ 3)
  have h2 := (descFactorial_shift_asymptotic 2 i).const_mul_left (b_2 / (p : ℝ) ^ 3)
  have hsum := ((hm1.add h0).add h1).add h2
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [iteratedDeriv_rstMgfTransformed_one hn p hp0 i]
  have hm1_nat : ((n : ℤ) + (-1 : ℤ)).toNat = n - 1 := by omega
  have h0_nat : ((n : ℤ) + (0 : ℤ)).toNat = n := by omega
  have h1_nat : ((n : ℤ) + (1 : ℤ)).toNat = n + 1 := by omega
  have h2_nat : ((n : ℤ) + (2 : ℤ)).toNat = n + 2 := by omega
  rw [hm1_nat, h0_nat, h1_nat, h2_nat]
  dsimp [b_m1, b_0, b_1, b_2]
  field_simp [hp0]
  ring

/-- **Theorem 1 (`\label{h}`)**: For $p \in (0, 1)$ and $\alpha \ge 1$,
$\frac{d^\alpha M_{L_n}}{dt^\alpha}(0) =
  p^\alpha n^\alpha + \frac{\alpha}{2}(\alpha(1 - p) - p + 5) p^{\alpha - 1} n^{\alpha - 1} +
  O(n^{\alpha - 2})$. -/
theorem mgf_iteratedDeriv_zero_asymptotic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {L : ℕ → Ω → ℕ}
    (hL : IsRSTLeafProcess P p L) {α : ℕ} (hα : 1 ≤ α) :
    (fun n : ℕ ↦ iteratedDeriv α (mgf (leafReal L n) P) 0 -
      ((p : ℝ) ^ α * (n : ℝ) ^ α +
        ((α : ℝ) / 2) * ((α : ℝ) * (1 - (p : ℝ)) - (p : ℝ) + 5) *
          (p : ℝ) ^ (α - 1) * (n : ℝ) ^ (α - 1))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((α : ℤ) - 2)) := by
  have hp0 : (p : ℝ) ≠ 0 := hL.p_pos.ne'
  have htop := (iteratedDeriv_rstMgfTransformed_one_asymptotic hp0 α).const_mul_left
    ((Nat.stirlingSecond α α : ℝ) * (p : ℝ) ^ α)
  have hsub1 : (fun n : ℕ ↦
      (Nat.stirlingSecond α (α - 1) : ℝ) * (p : ℝ) ^ (α - 1) *
        iteratedDeriv (α - 1) (rstMgfTransformed n p) 1 -
      ((α : ℝ) * ((α : ℝ) - 1) / 2) * (p : ℝ) ^ (α - 1) * (n : ℝ) ^ (α - 1)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((α : ℤ) - 2)) := by
    rcases eq_or_lt_of_le hα with rfl | hα2
    · have h0 : (fun n : ℕ ↦
          (Nat.stirlingSecond 1 (1 - 1) : ℝ) * (p : ℝ) ^ (1 - 1) *
            iteratedDeriv (1 - 1) (rstMgfTransformed n p) 1 -
          ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) / 2 * (p : ℝ) ^ (1 - 1) * (n : ℝ) ^ (1 - 1)) =
          fun _ ↦ 0 := by
        ext n; simp
      rw [h0]
      exact isBigO_zero _ _
    · have hm1_asymp := ((iteratedDeriv_rstMgfTransformed_one_asymptotic hp0 (α - 1)).const_mul_left
        ((Nat.stirlingSecond α (α - 1) : ℝ) * (p : ℝ) ^ (α - 1))).trans
        (isBigO_rpow_of_le (by omega : ((α - 1 : ℕ) : ℤ) - 2 ≤ (α : ℤ) - 2))
      have hm1_sub : (fun n : ℕ ↦
          (Nat.stirlingSecond α (α - 1) : ℝ) * (p : ℝ) ^ (α - 1) *
            (((α - 1 : ℕ) : ℝ) * (((α - 1 : ℕ) : ℝ) * (p : ℝ) + (p : ℝ) - 6) /
              (2 * (p : ℝ))) * (n : ℝ) ^ (((α - 1 : ℕ) : ℤ) - 1)) =O[atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ ((α : ℤ) - 2)) := by
        have hexp : (((α - 1 : ℕ) : ℤ) - 1) = (α : ℤ) - 2 := by push_cast [hα]; ring
        refine (isBigO_const_mul_rpow _ (((α - 1 : ℕ) : ℤ) - 1)).congr' EventuallyEq.rfl ?_
        filter_upwards with n
        rw [hexp]
      refine (hm1_asymp.sub hm1_sub).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop 1] with n _
      rw [stirlingSecond_sub_one_cast hα]
      field_simp [hp0]
      ring
  have hlow_term (i : ℕ) (hi : i + 2 ≤ α) :
      (fun n : ℕ ↦
        (Nat.stirlingSecond α i : ℝ) * (p : ℝ) ^ i *
          iteratedDeriv i (rstMgfTransformed n p) 1) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ ((α : ℤ) - 2)) := by
    have hi_asymp := (iteratedDeriv_rstMgfTransformed_one_asymptotic hp0 i).const_mul_left
      ((Nat.stirlingSecond α i : ℝ) * (p : ℝ) ^ i)
    have hi_lead : (fun n : ℕ ↦
        (Nat.stirlingSecond α i : ℝ) * (p : ℝ) ^ i *
          ((n : ℝ) ^ i - ((i : ℝ) * ((i : ℝ) * (p : ℝ) + (p : ℝ) - 6) / (2 * (p : ℝ))) *
            (n : ℝ) ^ ((i : ℤ) - 1))) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ ((α : ℤ) - 2)) := by
      have ha : (fun n : ℕ ↦ (Nat.stirlingSecond α i : ℝ) * (p : ℝ) ^ i * (n : ℝ) ^ i) =O[atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ ((α : ℤ) - 2)) := by
        have hcast : ∀ n : ℕ, (n : ℝ) ^ i = (n : ℝ) ^ (i : ℤ) := fun n ↦ (zpow_natCast _ _).symm
        simp_rw [hcast]
        exact (isBigO_const_mul_rpow _ _).trans (isBigO_rpow_of_le (by omega))
      have hb : (fun n : ℕ ↦
          -((Nat.stirlingSecond α i : ℝ) * (p : ℝ) ^ i *
            (((i : ℝ) * ((i : ℝ) * (p : ℝ) + (p : ℝ) - 6) / (2 * (p : ℝ))) *
              (n : ℝ) ^ ((i : ℤ) - 1)))) =O[atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ ((α : ℤ) - 2)) := by
        have heq : (fun n : ℕ ↦
            -((Nat.stirlingSecond α i : ℝ) * (p : ℝ) ^ i *
              (((i : ℝ) * ((i : ℝ) * (p : ℝ) + (p : ℝ) - 6) / (2 * (p : ℝ))) *
                (n : ℝ) ^ ((i : ℤ) - 1)))) =
            (fun n : ℕ ↦ (-((Nat.stirlingSecond α i : ℝ) * (p : ℝ) ^ i *
              ((i : ℝ) * ((i : ℝ) * (p : ℝ) + (p : ℝ) - 6) / (2 * (p : ℝ))))) *
              (n : ℝ) ^ ((i : ℤ) - 1)) := by ext n; ring
        rw [heq]
        exact (isBigO_const_mul_rpow _ _).trans (isBigO_rpow_of_le (by omega))
      refine (ha.add hb).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop 1] with n _
      ring
    refine (hi_asymp.trans (isBigO_rpow_of_le (by omega))).add hi_lead |>.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n _
    ring
  have hlow_aux (d : ℕ) (hd : d + 2 ≤ α) :
      (fun n : ℕ ↦ ∑ i ∈ Finset.Icc 1 d,
        (Nat.stirlingSecond α i : ℝ) * (p : ℝ) ^ i *
          iteratedDeriv i (rstMgfTransformed n p) 1) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ ((α : ℤ) - 2)) := by
    induction d with
    | zero =>
      have hemp : Finset.Icc 1 0 = ∅ := by ext k; simp
      rw [hemp]
      simp only [Finset.sum_empty]
      exact isBigO_zero _ _
    | succ d ihd =>
      have hsplit : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit]
      have hnotmem : d + 1 ∉ Finset.Icc 1 d := by simp
      simp_rw [Finset.sum_insert hnotmem]
      exact (hlow_term (d + 1) hd).add (ihd (by omega))
  have hlow_sum :
      (fun n : ℕ ↦ ∑ i ∈ Finset.Icc 1 (α - 2),
        (Nat.stirlingSecond α i : ℝ) * (p : ℝ) ^ i *
          iteratedDeriv i (rstMgfTransformed n p) 1) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ ((α : ℤ) - 2)) := by
    by_cases hα3 : 3 ≤ α
    · exact hlow_aux (α - 2) (by omega)
    · have hemp : Finset.Icc 1 (α - 2) = ∅ := by
        ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hemp]
      simp only [Finset.sum_empty]
      exact isBigO_zero _ _
  have hall := (htop.add hsub1).add hlow_sum
  refine hall.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [mgf_iteratedDeriv_zero hL hn hα]
  have hp_pow : (p : ℝ) ^ α = (p : ℝ) * (p : ℝ) ^ (α - 1) := by
    have : α = (α - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hn_pow : (n : ℝ) ^ ((α : ℤ) - 1) = (n : ℝ) ^ (α - 1) := by
    have : (α : ℤ) - 1 = ((α - 1 : ℕ) : ℤ) := by push_cast [hα]; ring
    rw [this, zpow_natCast]
  rcases eq_or_lt_of_le hα with rfl | hα2
  · have hst0 : Nat.stirlingSecond 1 0 = 0 := by simp
    have hemp : Finset.Icc 1 0 = ∅ := by ext k; simp
    have h11 : (1 : ℤ) - 1 = 0 := by norm_num
    simp only [Finset.Icc_self, Finset.sum_singleton, stirlingSecond_self_eq_one, Nat.cast_one,
      pow_one, one_mul, Nat.sub_self, hst0, Nat.cast_zero, zero_mul, hemp,
      Finset.sum_empty]
    rw [h11, zpow_zero]
    field_simp [hp0]
    ring
  · have hsum_split :
        (∑ i ∈ Finset.Icc 1 α,
          (Nat.stirlingSecond α i : ℝ) * (p : ℝ) ^ i *
            iteratedDeriv i (rstMgfTransformed n p) 1) =
          (Nat.stirlingSecond α α : ℝ) * (p : ℝ) ^ α *
              iteratedDeriv α (rstMgfTransformed n p) 1 +
            (Nat.stirlingSecond α (α - 1) : ℝ) * (p : ℝ) ^ (α - 1) *
              iteratedDeriv (α - 1) (rstMgfTransformed n p) 1 +
            ∑ i ∈ Finset.Icc 1 (α - 2),
              (Nat.stirlingSecond α i : ℝ) * (p : ℝ) ^ i *
                iteratedDeriv i (rstMgfTransformed n p) 1 := by
      have hα_mem : α ∈ Finset.Icc 1 α := Finset.mem_Icc.mpr ⟨hα, le_rfl⟩
      rw [← Finset.add_sum_erase (Finset.Icc 1 α) _ hα_mem]
      have he1 : (Finset.Icc 1 α).erase α = Finset.Icc 1 (α - 1) := by
        ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      rw [he1]
      have hm1_mem : α - 1 ∈ Finset.Icc 1 (α - 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      rw [← Finset.add_sum_erase (Finset.Icc 1 (α - 1)) _ hm1_mem]
      have he2 : (Finset.Icc 1 (α - 1)).erase (α - 1) = Finset.Icc 1 (α - 2) := by
        ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      rw [he2, add_assoc]
    rw [hsum_split, stirlingSecond_self_eq_one, hn_pow, hp_pow]
    simp only [Nat.cast_one, one_mul]
    field_simp [hp0]
    ring

/-! ### Moments and Variance of $Z_n^g$ for $\alpha \ge 3$ -/

private lemma zero_mem_interior_integrableExpSet_leafReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : unitInterval} {L : ℕ → Ω → ℕ}
    (hL : IsRSTLeafProcess P p L) {n : ℕ} (hn : 1 ≤ n) :
    (0 : ℝ) ∈ interior (integrableExpSet (leafReal L n) P) := by
  have huniv : integrableExpSet (leafReal L n) P = Set.univ := by
    ext t
    simp only [Set.mem_univ, iff_true]
    change Integrable (fun ω ↦ Real.exp (t * leafReal L n ω)) P
    have hfun : (fun ω ↦ Real.exp (t * leafReal L n ω)) =
        fun ω ↦ Real.exp (t * (L n ω : ℝ)) := by
      ext ω; rw [leafReal_apply]
    rw [hfun]
    refine Integrable.of_bound ?_ (Real.exp (|t| * ((n : ℝ) + 2))) (ae_of_all _ fun ω ↦ ?_)
    · exact ((measurable_from_top.comp (hL.measurable n hn)).const_mul t).exp.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have hle : (L n ω : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast (hL.bounds n hn ω).2
      have h0 : (0 : ℝ) ≤ (L n ω : ℝ) := Nat.cast_nonneg _
      calc t * (L n ω : ℝ) ≤ |t * (L n ω : ℝ)| := le_abs_self _
        _ = |t| * |(L n ω : ℝ)| := abs_mul _ _
        _ = |t| * (L n ω : ℝ) := by rw [abs_of_nonneg h0]
        _ ≤ |t| * ((n : ℝ) + 2) := mul_le_mul_of_nonneg_left hle (abs_nonneg t)
  rw [huniv, interior_univ]
  exact Set.mem_univ 0

private lemma integral_leafReal_pow_eq_iteratedDeriv_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : unitInterval} {L : ℕ → Ω → ℕ}
    (hL : IsRSTLeafProcess P p L) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    P[fun ω ↦ leafReal L n ω ^ k] = iteratedDeriv k (mgf (leafReal L n) P) 0 := by
  rw [iteratedDeriv_mgf_zero (zero_mem_interior_integrableExpSet_leafReal hL hn) k]
  rfl

private lemma integral_leafReal_pow_isBigO {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : unitInterval} {L : ℕ → Ω → ℕ}
    (hL : IsRSTLeafProcess P p L) {k : ℕ} (hk : 1 ≤ k) :
    (fun n : ℕ ↦ P[fun ω ↦ leafReal L n ω ^ k]) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (k : ℤ)) := by
  have hasymp := mgf_iteratedDeriv_zero_asymptotic hL hk
  have hlead : (fun n : ℕ ↦
      (p : ℝ) ^ k * (n : ℝ) ^ k +
        ((k : ℝ) / 2) * ((k : ℝ) * (1 - (p : ℝ)) - (p : ℝ) + 5) *
          (p : ℝ) ^ (k - 1) * (n : ℝ) ^ (k - 1)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (k : ℤ)) := by
    have h1 : (fun n : ℕ ↦ (p : ℝ) ^ k * (n : ℝ) ^ k) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (k : ℤ)) := by
      have hcast : ∀ n : ℕ, (n : ℝ) ^ k = (n : ℝ) ^ (k : ℤ) := fun n ↦ (zpow_natCast _ _).symm
      simp_rw [hcast]
      exact isBigO_const_mul_rpow _ _
    have h2 : (fun n : ℕ ↦
        ((k : ℝ) / 2) * ((k : ℝ) * (1 - (p : ℝ)) - (p : ℝ) + 5) *
          (p : ℝ) ^ (k - 1) * (n : ℝ) ^ (k - 1)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (k : ℤ)) := by
      have hcast : ∀ n : ℕ, (n : ℝ) ^ (k - 1) = (n : ℝ) ^ ((k - 1 : ℕ) : ℤ) := fun n ↦
        (zpow_natCast _ _).symm
      simp_rw [hcast]
      exact (isBigO_const_mul_rpow _ _).trans (isBigO_rpow_of_le (by omega))
    exact h1.add h2
  refine ((hasymp.trans (isBigO_rpow_of_le (by omega))).add hlead).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [← integral_leafReal_pow_eq_iteratedDeriv_zero hL hn k]
  ring

private lemma memLp_generalizedZagrebRV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : unitInterval} {L : ℕ → Ω → ℕ}
    (hL : IsRSTLeafProcess P p L) (α : ℕ) {n : ℕ} (hn : 1 ≤ n) (q : ℝ≥0∞) :
    MemLp (generalizedZagrebRV L (α : ℝ) n) q P := by
  have heq : generalizedZagrebRV L (α : ℝ) n =
      (fun ω ↦ leafReal L n ω ^ α) + (fun ω ↦ (1 - (2 : ℝ) ^ α) * leafReal L n ω) +
        (fun _ ↦ (2 : ℝ) ^ α * ((n : ℝ) + 2)) := by
    ext ω
    simp only [Pi.add_apply, generalizedZagrebRV_apply, Real.rpow_natCast]
  rw [heq]
  have h1 : MemLp (fun ω ↦ leafReal L n ω ^ α) q P := hL.memLp_leafReal_pow hn α q
  have h2 : MemLp (fun ω ↦ (1 - (2 : ℝ) ^ α) * leafReal L n ω) q P := by
    simpa only [pow_one] using (hL.memLp_leafReal_pow hn 1 q).const_mul (1 - (2 : ℝ) ^ α)
  exact (h1.add h2).add (memLp_const _)

/-- **Asymptotic mean of $Z_n^g$** (Section 3.1, p. 6): for $\alpha \ge 3$ and $0 < p < 1$,
$\mathbb{E}[Z_n^g] =
  p^\alpha n^\alpha + \frac{\alpha}{2}(\alpha(1 - p) - p + 5) p^{\alpha - 1} n^{\alpha - 1} +
  O(n^{\alpha - 2})$. -/
theorem generalizedZagreb_mean_asymptotic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : unitInterval} {L : ℕ → Ω → ℕ}
    (hL : IsRSTLeafProcess P p L) {α : ℕ} (hα : 3 ≤ α) :
    (fun n : ℕ ↦ P[generalizedZagrebRV L (α : ℝ) n] -
      ((p : ℝ) ^ α * (n : ℝ) ^ α +
        ((α : ℝ) / 2) * ((α : ℝ) * (1 - (p : ℝ)) - (p : ℝ) + 5) *
          (p : ℝ) ^ (α - 1) * (n : ℝ) ^ (α - 1))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((α : ℤ) - 2)) := by
  have hasymp := mgf_iteratedDeriv_zero_asymptotic hL (by omega : 1 ≤ α)
  have hlin1 : (fun n : ℕ ↦ (1 - (2 : ℝ) ^ α) * P[leafReal L n]) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((α : ℤ) - 2)) := by
    have hL1 : (fun n : ℕ ↦ P[fun ω ↦ leafReal L n ω ^ 1]) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ ((α : ℤ) - 2)) :=
      (integral_leafReal_pow_isBigO hL le_rfl).trans (isBigO_rpow_of_le (by omega))
    simpa only [pow_one] using hL1.const_mul_left (1 - (2 : ℝ) ^ α)
  have hlin2 : (fun n : ℕ ↦ (2 : ℝ) ^ α * ((n : ℝ) + 2)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((α : ℤ) - 2)) :=
    ((isBigO_natCast_add_const 2).const_mul_left ((2 : ℝ) ^ α)).trans
      (isBigO_rpow_of_le (by omega))
  refine ((hasymp.add hlin1).add hlin2).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hmean_eq : P[generalizedZagrebRV L (α : ℝ) n] =
      P[fun ω ↦ leafReal L n ω ^ α] + (1 - (2 : ℝ) ^ α) * P[leafReal L n] +
        (2 : ℝ) ^ α * ((n : ℝ) + 2) := by
    have heq : generalizedZagrebRV L (α : ℝ) n =
        fun ω ↦ (leafReal L n ω ^ α + (1 - (2 : ℝ) ^ α) * leafReal L n ω) +
          (2 : ℝ) ^ α * ((n : ℝ) + 2) := by
      ext ω; simp only [generalizedZagrebRV_apply, Real.rpow_natCast]
    have h1 : Integrable (fun ω ↦ leafReal L n ω ^ α) P := hL.integrable_leafReal_pow hn α
    have h2 : Integrable (leafReal L n) P := by simpa using hL.integrable_leafReal_pow hn 1
    have hint12 : Integrable
        (fun ω ↦ leafReal L n ω ^ α + (1 - (2 : ℝ) ^ α) * leafReal L n ω) P :=
      h1.add (h2.const_mul _)
    rw [heq, integral_add hint12 (integrable_const _),
      integral_add h1 (h2.const_mul _), integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [hmean_eq, ← integral_leafReal_pow_eq_iteratedDeriv_zero hL hn α]
  ring

/-- **Asymptotic second moment of $Z_n^g$** (Section 3.1, p. 6): for $\alpha \ge 3$ and
$0 < p < 1$,
$\mathbb{E}[(Z_n^g)^2] =
  p^{2\alpha} n^{2\alpha} + \alpha(2\alpha(1 - p) - p + 5) p^{2\alpha - 1} n^{2\alpha - 1} +
  O(n^{2\alpha - 2})$. -/
theorem generalizedZagreb_secondMoment_asymptotic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : unitInterval} {L : ℕ → Ω → ℕ}
    (hL : IsRSTLeafProcess P p L) {α : ℕ} (hα : 3 ≤ α) :
    (fun n : ℕ ↦ P[fun ω ↦ (generalizedZagrebRV L (α : ℝ) n ω) ^ 2] -
      ((p : ℝ) ^ (2 * α) * (n : ℝ) ^ (2 * α) +
        (α : ℝ) * (2 * (α : ℝ) * (1 - (p : ℝ)) - (p : ℝ) + 5) *
          (p : ℝ) ^ (2 * α - 1) * (n : ℝ) ^ (2 * α - 1))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((2 * α : ℤ) - 2)) := by
  have hasymp2 := mgf_iteratedDeriv_zero_asymptotic hL (by omega : 1 ≤ 2 * α)
  let c : ℝ := 1 - (2 : ℝ) ^ α
  let d : ℝ := (2 : ℝ) ^ α
  have ht1 : (fun n : ℕ ↦ (2 * c) * P[fun ω ↦ leafReal L n ω ^ (α + 1)]) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((2 * α : ℤ) - 2)) :=
    ((integral_leafReal_pow_isBigO hL (by omega : 1 ≤ α + 1)).const_mul_left (2 * c)).trans
      (isBigO_rpow_of_le (by omega))
  have ht2 : (fun n : ℕ ↦ (2 * d * ((n : ℝ) + 2)) * P[fun ω ↦ leafReal L n ω ^ α]) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((2 * α : ℤ) - 2)) := by
    have hfac : (fun n : ℕ ↦ 2 * d * ((n : ℝ) + 2)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℤ)) :=
      (isBigO_natCast_add_const 2).const_mul_left (2 * d)
    exact isBigO_mul_rpow hfac (integral_leafReal_pow_isBigO hL (by omega : 1 ≤ α)) (by omega)
  have ht3 : (fun n : ℕ ↦ c ^ 2 * P[fun ω ↦ leafReal L n ω ^ 2]) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((2 * α : ℤ) - 2)) :=
    ((integral_leafReal_pow_isBigO hL (by omega : 1 ≤ 2)).const_mul_left (c ^ 2)).trans
      (isBigO_rpow_of_le (by omega))
  have ht4 : (fun n : ℕ ↦ (2 * c * d * ((n : ℝ) + 2)) * P[fun ω ↦ leafReal L n ω ^ 1]) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((2 * α : ℤ) - 2)) := by
    have hfac : (fun n : ℕ ↦ 2 * c * d * ((n : ℝ) + 2)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℤ)) :=
      (isBigO_natCast_add_const 2).const_mul_left (2 * c * d)
    exact isBigO_mul_rpow hfac (integral_leafReal_pow_isBigO hL le_rfl) (by omega)
  have ht5 : (fun n : ℕ ↦ d ^ 2 * ((n : ℝ) + 2) ^ 2) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((2 * α : ℤ) - 2)) := by
    have hsq : (fun n : ℕ ↦ ((n : ℝ) + 2) * ((n : ℝ) + 2)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ ((2 * α : ℤ) - 2)) :=
      isBigO_mul_rpow (isBigO_natCast_add_const 2) (isBigO_natCast_add_const 2) (by omega)
    refine (hsq.const_mul_left (d ^ 2)).congr' ?_ EventuallyEq.rfl
    filter_upwards with n
    ring
  refine (((((hasymp2.add ht1).add ht2).add ht3).add ht4).add ht5).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsq_expand : (fun ω ↦ (generalizedZagrebRV L (α : ℝ) n ω) ^ 2) =
      fun ω ↦
        ((((leafReal L n ω ^ (2 * α) + (2 * c) * leafReal L n ω ^ (α + 1)) +
          (2 * d * ((n : ℝ) + 2)) * leafReal L n ω ^ α) +
          c ^ 2 * leafReal L n ω ^ 2) +
          (2 * c * d * ((n : ℝ) + 2)) * leafReal L n ω ^ 1) +
          d ^ 2 * ((n : ℝ) + 2) ^ 2 := by
    ext ω
    simp only [generalizedZagrebRV_apply, Real.rpow_natCast, c, d]
    have hp2a : leafReal L n ω ^ (2 * α) = (leafReal L n ω ^ α) ^ 2 := by
      rw [← pow_mul]; congr 1; ring
    have hpa1 : leafReal L n ω ^ (α + 1) = leafReal L n ω ^ α * leafReal L n ω := pow_succ _ _
    rw [hp2a, hpa1]
    ring
  have hi2a : Integrable (fun ω ↦ leafReal L n ω ^ (2 * α)) P := hL.integrable_leafReal_pow hn _
  have hia1 : Integrable (fun ω ↦ leafReal L n ω ^ (α + 1)) P := hL.integrable_leafReal_pow hn _
  have hia : Integrable (fun ω ↦ leafReal L n ω ^ α) P := hL.integrable_leafReal_pow hn _
  have hi2 : Integrable (fun ω ↦ leafReal L n ω ^ 2) P := hL.integrable_leafReal_pow hn _
  have hi1 : Integrable (fun ω ↦ leafReal L n ω ^ 1) P := hL.integrable_leafReal_pow hn _
  have hs1 : Integrable (fun ω ↦ leafReal L n ω ^ (2 * α) +
      (2 * c) * leafReal L n ω ^ (α + 1)) P := hi2a.add (hia1.const_mul _)
  have hs2 : Integrable (fun ω ↦ (leafReal L n ω ^ (2 * α) +
      (2 * c) * leafReal L n ω ^ (α + 1)) +
      (2 * d * ((n : ℝ) + 2)) * leafReal L n ω ^ α) P := hs1.add (hia.const_mul _)
  have hs3 : Integrable (fun ω ↦ ((leafReal L n ω ^ (2 * α) +
      (2 * c) * leafReal L n ω ^ (α + 1)) +
      (2 * d * ((n : ℝ) + 2)) * leafReal L n ω ^ α) +
      c ^ 2 * leafReal L n ω ^ 2) P := hs2.add (hi2.const_mul _)
  have hs4 : Integrable (fun ω ↦ (((leafReal L n ω ^ (2 * α) +
      (2 * c) * leafReal L n ω ^ (α + 1)) +
      (2 * d * ((n : ℝ) + 2)) * leafReal L n ω ^ α) +
      c ^ 2 * leafReal L n ω ^ 2) +
      (2 * c * d * ((n : ℝ) + 2)) * leafReal L n ω ^ 1) P := hs3.add (hi1.const_mul _)
  rw [hsq_expand,
    integral_add hs4 (integrable_const _),
    integral_add hs3 (hi1.const_mul _),
    integral_add hs2 (hi2.const_mul _),
    integral_add hs1 (hia.const_mul _),
    integral_add hi2a (hia1.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul,
    ← integral_leafReal_pow_eq_iteratedDeriv_zero hL hn (2 * α)]
  have hcoeff_eq : (((2 * α : ℕ) : ℝ) / 2) = (α : ℝ) := by push_cast; ring
  have hinner_eq : ((2 * α : ℕ) : ℝ) * (1 - (p : ℝ)) - (p : ℝ) + 5 =
      2 * (α : ℝ) * (1 - (p : ℝ)) - (p : ℝ) + 5 := by push_cast; ring
  rw [hcoeff_eq, hinner_eq]
  ring

/-- **Asymptotic variance of $Z_n^g$** (Section 3.1, p. 6): for $\alpha \ge 3$ and $0 < p < 1$,
$\mathbb{V}[Z_n^g] = \alpha^2 (1 - p) p^{2\alpha - 1} n^{2\alpha - 1} + O(n^{2\alpha - 2})$. -/
theorem generalizedZagreb_variance_asymptotic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : unitInterval} {L : ℕ → Ω → ℕ}
    (hL : IsRSTLeafProcess P p L) {α : ℕ} (hα : 3 ≤ α) :
    (fun n : ℕ ↦ Var[generalizedZagrebRV L (α : ℝ) n; P] -
      ((α : ℝ) ^ 2 * (1 - (p : ℝ)) * (p : ℝ) ^ (2 * α - 1) * (n : ℝ) ^ (2 * α - 1))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((2 * α : ℤ) - 2)) := by
  let a1 : ℝ := (p : ℝ) ^ α
  let b1 : ℝ := ((α : ℝ) / 2) * ((α : ℝ) * (1 - (p : ℝ)) - (p : ℝ) + 5) * (p : ℝ) ^ (α - 1)
  let μ1 : ℕ → ℝ := fun n ↦ a1 * (n : ℝ) ^ α + b1 * (n : ℝ) ^ (α - 1)
  let R1 : ℕ → ℝ := fun n ↦ P[generalizedZagrebRV L (α : ℝ) n] - μ1 n
  have hR1 : R1 =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ ((α : ℤ) - 2)) :=
    generalizedZagreb_mean_asymptotic hL hα
  have hμ1 : μ1 =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (α : ℤ)) := by
    have ha : (fun n : ℕ ↦ a1 * (n : ℝ) ^ α) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (α : ℤ)) := by
      have hcast : ∀ n : ℕ, (n : ℝ) ^ α = (n : ℝ) ^ (α : ℤ) := fun n ↦ (zpow_natCast _ _).symm
      simp_rw [hcast]
      exact isBigO_const_mul_rpow _ _
    have hb : (fun n : ℕ ↦ b1 * (n : ℝ) ^ (α - 1)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (α : ℤ)) := by
      have hcast : ∀ n : ℕ, (n : ℝ) ^ (α - 1) = (n : ℝ) ^ ((α - 1 : ℕ) : ℤ) := fun n ↦
        (zpow_natCast _ _).symm
      simp_rw [hcast]
      exact (isBigO_const_mul_rpow _ _).trans (isBigO_rpow_of_le (by omega))
    exact ha.add hb
  have h2m := generalizedZagreb_secondMoment_asymptotic hL hα
  have hcross : (fun n : ℕ ↦ -(2 * μ1 n * R1 n)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((2 * α : ℤ) - 2)) := by
    have hmul := (isBigO_mul_rpow hμ1 hR1
      (by omega : (α : ℤ) + ((α : ℤ) - 2) ≤ (2 * α : ℤ) - 2)).const_mul_left (-2)
    refine hmul.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n _
    ring
  have hR1sq : (fun n : ℕ ↦ -(R1 n ^ 2)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((2 * α : ℤ) - 2)) := by
    have hmul := (isBigO_mul_rpow hR1 hR1
      (by omega : ((α : ℤ) - 2) + ((α : ℤ) - 2) ≤ (2 * α : ℤ) - 2)).neg_left
    refine hmul.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n _
    ring
  have hb1sq : (fun n : ℕ ↦ -(b1 ^ 2 * ((n : ℝ) ^ (α - 1)) ^ 2)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((2 * α : ℤ) - 2)) := by
    have hcast : ∀ n : ℕ, ((n : ℝ) ^ (α - 1)) ^ 2 = (n : ℝ) ^ ((2 * α : ℤ) - 2) := fun n ↦ by
      rw [← pow_mul, ← zpow_natCast]
      congr 1
      push_cast [show 1 ≤ α by omega]
      ring
    simp_rw [hcast]
    have heq : (fun n : ℕ ↦ -(b1 ^ 2 * (n : ℝ) ^ ((2 * α : ℤ) - 2))) =
        (fun n : ℕ ↦ (-b1 ^ 2) * (n : ℝ) ^ ((2 * α : ℤ) - 2)) := by ext n; ring
    rw [heq]
    exact isBigO_const_mul_rpow _ _
  refine (((h2m.add hcross).add hR1sq).add hb1sq).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [variance_eq_sub (memLp_generalizedZagrebRV hL α hn 2)]
  have hmean_decomp : P[generalizedZagrebRV L (α : ℝ) n] = μ1 n + R1 n := by
    dsimp [R1]; ring
  have hpi_sq : P[(generalizedZagrebRV L (α : ℝ) n) ^ 2] =
      P[fun ω ↦ (generalizedZagrebRV L (α : ℝ) n ω) ^ 2] := rfl
  rw [hpi_sq, hmean_decomp]
  have hp_2a : (p : ℝ) ^ (2 * α) = (p : ℝ) ^ α * (p : ℝ) ^ α := by
    rw [← pow_add]; congr 1; ring
  have hp_2a1 : (p : ℝ) ^ (2 * α - 1) = (p : ℝ) ^ α * (p : ℝ) ^ (α - 1) := by
    rw [← pow_add]; congr 1; omega
  have hn_2a : (n : ℝ) ^ (2 * α) = (n : ℝ) ^ α * (n : ℝ) ^ α := by
    rw [← pow_add]; congr 1; ring
  have hn_2a1 : (n : ℝ) ^ (2 * α - 1) = (n : ℝ) ^ α * (n : ℝ) ^ (α - 1) := by
    rw [← pow_add]; congr 1; omega
  dsimp [μ1, a1, b1]
  rw [hp_2a, hp_2a1, hn_2a, hn_2a1]
  ring

/-! ### Convergence in Probability and $L^r$ (Theorem 2 `\label{s7}` & Corollary 2 `\label{f}`) -/

/-- **Theorem 2 (`\label{s7}`)**: For $\alpha \ge 3$ and $0 < p < 1$,
$\frac{Z_n^g}{n^\alpha} \xrightarrow{P} p^\alpha$ as $n \to \infty$. -/
theorem generalizedZagreb_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : unitInterval} {L : ℕ → Ω → ℕ}
    (hL : IsRSTLeafProcess P p L) {α : ℕ} (hα : 3 ≤ α) :
    TendstoInMeasure P (fun n ω ↦ generalizedZagrebRV L (α : ℝ) n ω / (n : ℝ) ^ α) atTop
      (fun _ ↦ (p : ℝ) ^ α) := by
  let Y : ℕ → Ω → ℝ := fun n ω ↦ generalizedZagrebRV L (α : ℝ) n ω / (n : ℝ) ^ α
  have hinv_tendsto : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hmean_tendsto : Tendsto (fun n : ℕ ↦ P[Y n]) atTop (𝓝 ((p : ℝ) ^ α)) := by
    have hdiff_isBigO : (fun n : ℕ ↦ P[Y n] - (p : ℝ) ^ α) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℤ)) := by
      have hm := generalizedZagreb_mean_asymptotic hL hα
      have hsub1 : (fun n : ℕ ↦
          ((α : ℝ) / 2) * ((α : ℝ) * (1 - (p : ℝ)) - (p : ℝ) + 5) *
            (p : ℝ) ^ (α - 1) * (n : ℝ) ^ (α - 1)) =O[atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ ((α : ℤ) - 1)) := by
        have hcast : ∀ n : ℕ, (n : ℝ) ^ (α - 1) = (n : ℝ) ^ ((α : ℤ) - 1) := fun n ↦ by
          have : (α : ℤ) - 1 = ((α - 1 : ℕ) : ℤ) := by push_cast [show 1 ≤ α by omega]; ring
          rw [this, zpow_natCast]
        simp_rw [hcast]
        exact isBigO_const_mul_rpow _ _
      have hnum : (fun n : ℕ ↦ P[generalizedZagrebRV L (α : ℝ) n] -
          (p : ℝ) ^ α * (n : ℝ) ^ α) =O[atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ ((α : ℤ) - 1)) := by
        refine ((hm.trans (isBigO_rpow_of_le (by omega))).add hsub1).congr' ?_ EventuallyEq.rfl
        filter_upwards [eventually_ge_atTop 1] with n _
        ring
      have hden : (fun n : ℕ ↦ ((n : ℝ) ^ α)⁻¹) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(α : ℤ))) := by
        refine IsBigO.of_bound 1 ?_
        filter_upwards [eventually_ge_atTop 1] with n _
        rw [← zpow_natCast, ← zpow_neg, one_mul]
      have hprod := isBigO_mul_rpow hnum hden
        (by omega : ((α : ℤ) - 1) + -(α : ℤ) ≤ (-1 : ℤ))
      refine hprod.congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hna0 : (n : ℝ) ^ α ≠ 0 := pow_ne_zero α (Nat.cast_ne_zero.mpr (by omega))
      dsimp [Y]
      rw [integral_div, div_eq_mul_inv, sub_mul, mul_assoc, mul_inv_cancel₀ hna0, mul_one]
    have h0 : Tendsto (fun n : ℕ ↦ P[Y n] - (p : ℝ) ^ α) atTop (𝓝 0) :=
      hdiff_isBigO.trans_tendsto (by simpa only [zpow_neg_one] using hinv_tendsto)
    have hadd := h0.add (tendsto_const_nhds (x := (p : ℝ) ^ α))
    simpa only [sub_add_cancel, zero_add] using hadd
  have hvar_tendsto : Tendsto (fun n : ℕ ↦ Var[Y n; P]) atTop (𝓝 0) := by
    have hvar_isBigO : (fun n : ℕ ↦ Var[Y n; P]) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℤ)) := by
      have hv := generalizedZagreb_variance_asymptotic hL hα
      have hlead : (fun n : ℕ ↦
          (α : ℝ) ^ 2 * (1 - (p : ℝ)) * (p : ℝ) ^ (2 * α - 1) * (n : ℝ) ^ (2 * α - 1)) =O[atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ ((2 * α : ℤ) - 1)) := by
        have hcast : ∀ n : ℕ, (n : ℝ) ^ (2 * α - 1) = (n : ℝ) ^ ((2 * α : ℤ) - 1) := fun n ↦ by
          have : (2 * α : ℤ) - 1 = ((2 * α - 1 : ℕ) : ℤ) := by
            push_cast [show 1 ≤ 2 * α by omega]; ring
          rw [this, zpow_natCast]
        simp_rw [hcast]
        exact isBigO_const_mul_rpow _ _
      have hnum : (fun n : ℕ ↦ Var[generalizedZagrebRV L (α : ℝ) n; P]) =O[atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ ((2 * α : ℤ) - 1)) := by
        refine ((hv.trans (isBigO_rpow_of_le (by omega))).add hlead).congr' ?_ EventuallyEq.rfl
        filter_upwards [eventually_ge_atTop 1] with n _
        ring
      have hden : (fun n : ℕ ↦ (((n : ℝ) ^ α)⁻¹) ^ 2) =O[atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ (-(2 * (α : ℤ)))) := by
        refine IsBigO.of_bound 1 ?_
        filter_upwards [eventually_ge_atTop 1] with n _
        have hpow_eq : (((n : ℝ) ^ α)⁻¹) ^ 2 = (n : ℝ) ^ (-(2 * (α : ℤ))) := by
          rw [inv_pow, ← pow_mul, mul_comm α 2, ← zpow_natCast, ← zpow_neg]
          push_cast
          rfl
        rw [hpow_eq, one_mul]
      have hprod := isBigO_mul_rpow hnum hden
        (by omega : ((2 * α : ℤ) - 1) + -(2 * (α : ℤ)) ≤ (-1 : ℤ))
      refine hprod.congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop 1] with n _
      dsimp [Y]
      simp_rw [div_eq_mul_inv, mul_comm _ (((n : ℝ) ^ α)⁻¹)]
      rw [variance_const_mul, mul_comm]
    exact hvar_isBigO.trans_tendsto (by simpa only [zpow_neg_one] using hinv_tendsto)
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  have hε2 : 0 < ε / 2 := half_pos hε
  have hmean_small : ∀ᶠ n : ℕ in atTop, |P[Y n] - (p : ℝ) ^ α| < ε / 2 := by
    have h1 := (Metric.tendsto_atTop.mp hmean_tendsto) (ε / 2) hε2
    filter_upwards [eventually_atTop.mpr h1] with n hn
    simpa [Real.dist_eq] using hn
  have hvar_small : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (Var[Y n; P] / (ε / 2) ^ 2) ≤ δ := by
    have hdiv : Tendsto (fun n : ℕ ↦ Var[Y n; P] / (ε / 2) ^ 2) atTop (𝓝 0) := by
      simpa using hvar_tendsto.div_const ((ε / 2) ^ 2)
    have henn := ENNReal.tendsto_ofReal hdiv
    rw [ENNReal.ofReal_zero] at henn
    exact eventually_atTop.mpr ((ENNReal.tendsto_atTop_zero.mp henn) δ hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hmean_small.and (hvar_small.and (eventually_ge_atTop 1)))
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hmn, hvr, hn1⟩
  have hY_memLp : MemLp (Y n) 2 P := by
    dsimp [Y]
    simp_rw [div_eq_mul_inv, mul_comm _ (((n : ℝ) ^ α)⁻¹)]
    exact (memLp_generalizedZagrebRV hL α hn1 2).const_mul _
  have hsub : {ω | ε ≤ ‖Y n ω - (p : ℝ) ^ α‖} ⊆ {ω | ε / 2 ≤ |Y n ω - P[Y n]|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω
    rw [Set.mem_ofPred_eq]
    have htri : |Y n ω - (p : ℝ) ^ α| ≤ |Y n ω - P[Y n]| + |P[Y n] - (p : ℝ) ^ α| := by
      simpa [sub_add_sub_cancel] using abs_add_le (Y n ω - P[Y n]) (P[Y n] - (p : ℝ) ^ α)
    linarith
  exact (measure_mono hsub).trans ((meas_ge_le_variance_div_sq hY_memLp hε2).trans hvr)

/-- **Corollary 2 (`\label{f}`)**: For $\alpha \ge 3$, $0 < p < 1$, and every $r > 0$,
$\frac{Z_n^g}{n^\alpha} \xrightarrow{L^r} p^\alpha$ as $n \to \infty$. -/
theorem generalizedZagreb_tendsto_Lp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : unitInterval} {L : ℕ → Ω → ℕ}
    (hL : IsRSTLeafProcess P p L) {α : ℕ} (hα : 3 ≤ α) {r : ℝ} (hr : 0 < r) :
    Tendsto
      (fun n ↦ eLpNorm (fun ω ↦ generalizedZagrebRV L (α : ℝ) n ω / (n : ℝ) ^ α - (p : ℝ) ^ α)
        (ENNReal.ofReal r) P)
      atTop (𝓝 0) := by
  let M : ℝ := (3 : ℝ) ^ α + 3 * (2 : ℝ) ^ α + (p : ℝ) ^ α
  have hmeas (n : ℕ) :
      AEStronglyMeasurable (fun ω ↦ generalizedZagrebRV L (α : ℝ) n ω / (n : ℝ) ^ α) P := by
    by_cases hn : 1 ≤ n
    · simp_rw [div_eq_mul_inv]
      exact (memLp_generalizedZagrebRV hL α hn 1).aestronglyMeasurable.mul_const _
    · have hn0 : n = 0 := by omega
      subst hn0
      simp only [Nat.cast_zero, zero_pow (by omega : α ≠ 0), div_zero]
      exact aestronglyMeasurable_const
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ ω : Ω,
      |generalizedZagrebRV L (α : ℝ) n ω / (n : ℝ) ^ α - (p : ℝ) ^ α| ≤ M := by
    filter_upwards [eventually_ge_atTop 1] with n hn ω
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hna_pos : (0 : ℝ) < (n : ℝ) ^ α := pow_pos hn_pos α
    have hL_lo : (0 : ℝ) ≤ leafReal L n ω := by
      rw [leafReal_apply]; exact Nat.cast_nonneg _
    have hL_hi : leafReal L n ω ≤ (n : ℝ) + 2 := by
      rw [leafReal_apply]; exact_mod_cast (hL.bounds n hn ω).2
    have hn2_le_3n : (n : ℝ) + 2 ≤ 3 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hn_le_na : (n : ℝ) ≤ (n : ℝ) ^ α := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      simpa using pow_le_pow_right₀ h1 (by omega : 1 ≤ α)
    have hZ_nonneg : 0 ≤ generalizedZagrebRV L (α : ℝ) n ω := by
      rw [generalizedZagrebRV_apply, Real.rpow_natCast, Real.rpow_natCast]
      have hrem : (1 - (2 : ℝ) ^ α) * leafReal L n ω + (2 : ℝ) ^ α * ((n : ℝ) + 2) =
          leafReal L n ω + (2 : ℝ) ^ α * (((n : ℝ) + 2) - leafReal L n ω) := by ring
      rw [add_assoc, hrem]
      have h1 : 0 ≤ leafReal L n ω ^ α := pow_nonneg hL_lo α
      have h2 : 0 ≤ (2 : ℝ) ^ α * (((n : ℝ) + 2) - leafReal L n ω) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hL_hi)
      linarith
    have hZ_le : generalizedZagrebRV L (α : ℝ) n ω ≤
        ((3 : ℝ) ^ α + 3 * (2 : ℝ) ^ α) * (n : ℝ) ^ α := by
      rw [generalizedZagrebRV_apply, Real.rpow_natCast, Real.rpow_natCast]
      have hp1 : leafReal L n ω ^ α ≤ (3 : ℝ) ^ α * (n : ℝ) ^ α := by
        calc leafReal L n ω ^ α ≤ (3 * (n : ℝ)) ^ α :=
              pow_le_pow_left₀ hL_lo (hL_hi.trans hn2_le_3n) α
          _ = (3 : ℝ) ^ α * (n : ℝ) ^ α := mul_pow 3 (n : ℝ) α
      have hp2 : (1 - (2 : ℝ) ^ α) * leafReal L n ω ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ α := one_le_pow₀ (by norm_num)
          linarith) hL_lo
      have hp3 : (2 : ℝ) ^ α * ((n : ℝ) + 2) ≤ (3 * (2 : ℝ) ^ α) * (n : ℝ) ^ α := by
        calc (2 : ℝ) ^ α * ((n : ℝ) + 2) ≤ (2 : ℝ) ^ α * (3 * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hn2_le_3n (by positivity)
          _ ≤ (2 : ℝ) ^ α * (3 * (n : ℝ) ^ α) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn_le_na (by norm_num))
                (by positivity)
          _ = (3 * (2 : ℝ) ^ α) * (n : ℝ) ^ α := by ring
      linarith
    have hdiv_nonneg : 0 ≤ generalizedZagrebRV L (α : ℝ) n ω / (n : ℝ) ^ α :=
      div_nonneg hZ_nonneg hna_pos.le
    have hdiv_le : generalizedZagrebRV L (α : ℝ) n ω / (n : ℝ) ^ α ≤
        (3 : ℝ) ^ α + 3 * (2 : ℝ) ^ α := by
      rw [div_le_iff₀ hna_pos]
      exact hZ_le
    rw [abs_le]
    constructor
    · have hp_nonneg : 0 ≤ (p : ℝ) ^ α := pow_nonneg hL.p_pos.le α
      dsimp [M]; linarith
    · dsimp [M]; linarith [pow_nonneg hL.p_pos.le α]
  exact tendsto_eLpNorm_zero_of_tendstoInMeasure_of_bound hr hmeas hbound
    (generalizedZagreb_tendstoInMeasure hL hα)

/-! ### Canonical Instantiation on `(rstMeasure p, rstLeafCount)` -/

/-- Canonical Proposition 4 (`\label{t1}`) on `(rstMeasure p, rstLeafCount)`. -/
theorem canonical_mgf_iteratedDeriv_chain {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {n : ℕ} (hn : 1 ≤ n) {α : ℕ} (hα : 1 ≤ α) (t : ℝ) :
    iteratedDeriv α (mgf (leafReal rstLeafCount n) (rstMeasure p)) t =
      ∑ i ∈ Finset.Icc 1 α,
        (Nat.stirlingSecond α i : ℝ) * (p : ℝ) ^ i * Real.exp ((i : ℝ) * t) *
          iteratedDeriv i (rstMgfTransformed n p) (rstMgfChangeVar p t) :=
  mgf_iteratedDeriv_chain (isRSTLeafProcess_canonical hp0 hp1) hn hα t

/-- Canonical Corollary 1 (`\label{c3}`) on `(rstMeasure p, rstLeafCount)`. -/
theorem canonical_mgf_iteratedDeriv_zero {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {n : ℕ} (hn : 1 ≤ n) {α : ℕ} (hα : 1 ≤ α) :
    iteratedDeriv α (mgf (leafReal rstLeafCount n) (rstMeasure p)) 0 =
      ∑ i ∈ Finset.Icc 1 α,
        (Nat.stirlingSecond α i : ℝ) * (p : ℝ) ^ i *
          iteratedDeriv i (rstMgfTransformed n p) 1 :=
  mgf_iteratedDeriv_zero (isRSTLeafProcess_canonical hp0 hp1) hn hα

/-- Canonical Theorem 1 (`\label{h}`) on `(rstMeasure p, rstLeafCount)`. -/
theorem canonical_mgf_iteratedDeriv_zero_asymptotic {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {α : ℕ} (hα : 1 ≤ α) :
    (fun n : ℕ ↦ iteratedDeriv α (mgf (leafReal rstLeafCount n) (rstMeasure p)) 0 -
      ((p : ℝ) ^ α * (n : ℝ) ^ α +
        ((α : ℝ) / 2) * ((α : ℝ) * (1 - (p : ℝ)) - (p : ℝ) + 5) *
          (p : ℝ) ^ (α - 1) * (n : ℝ) ^ (α - 1))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((α : ℤ) - 2)) :=
  mgf_iteratedDeriv_zero_asymptotic (isRSTLeafProcess_canonical hp0 hp1) hα

/-- Canonical Theorem 2 (`\label{s7}`) on `(rstMeasure p, rstLeafCount)`. -/
theorem canonical_generalizedZagreb_tendstoInMeasure {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {α : ℕ} (hα : 3 ≤ α) :
    TendstoInMeasure (rstMeasure p)
      (fun n ω ↦ generalizedZagrebRV rstLeafCount (α : ℝ) n ω / (n : ℝ) ^ α) atTop
      (fun _ ↦ (p : ℝ) ^ α) :=
  generalizedZagreb_tendstoInMeasure (isRSTLeafProcess_canonical hp0 hp1) hα

/-- Canonical Corollary 2 (`\label{f}`) on `(rstMeasure p, rstLeafCount)`. -/
theorem canonical_generalizedZagreb_tendsto_Lp {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {α : ℕ} (hα : 3 ≤ α) {r : ℝ} (hr : 0 < r) :
    Tendsto
      (fun n ↦ eLpNorm
        (fun ω ↦ generalizedZagrebRV rstLeafCount (α : ℝ) n ω / (n : ℝ) ^ α - (p : ℝ) ^ α)
        (ENNReal.ofReal r) (rstMeasure p))
      atTop (𝓝 0) :=
  generalizedZagreb_tendsto_Lp (isRSTLeafProcess_canonical hp0 hp1) hα hr

end

end Papers.arxiv_2204_10840
