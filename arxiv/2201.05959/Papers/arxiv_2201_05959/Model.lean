module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Vasal, Randall Berry, "Master
   Equation for Discrete-Time Stackelberg Mean Field Games with single leader", arXiv:2201.05959
   (v1), https://arxiv.org/abs/2201.05959. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import TauCeti.Probability.ProbabilityMassFunction.Finite
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete-Time Stackelberg Mean-Field Game Model and Empirical Population Law

This module formalizes the foundational probabilistic model, controlled Markov transition kernels,
and finite-to-mean-field empirical population moments for discrete-time Stackelberg mean-field
games with a single leader from Deepanshu Vasal and Randall Berry, *"Master Equation for
Discrete-Time Stackelberg Mean Field Games with single leader"* (`arXiv:2201.05959v1`).

All discrete probability distributions are represented directly on `PMF`, using
`ProbabilityTheory.IsProbDist` and `ProbabilityTheory.IsProbDist.toPMF` from
`PaperLib.Probability.ProbabilityMassFunction.Basic` together with `PMF.sum_toReal_eq_one` from
`TauCeti.Probability.ProbabilityMassFunction.Finite`.

## Main declarations

- `Papers.arxiv_2201_05959.mkPMF`, `Papers.arxiv_2201_05959.pmfExpect`: construction of `PMF S`
  from real simplex weights on a finite type `S`, and finite real expectation
  $\mathbb{E}_{s \sim p}[f(s)] = \sum_{s \in S} p(s) f(s)$ with Dirac (`PMF.pure`), Kleisli bind
  (`PMF.bind`), and finite-action maximization lemmas (`exists_max_pmfExpect_le`,
  `pure_mem_argmax`).
- `Papers.arxiv_2201_05959.empiricalDist`, `Papers.arxiv_2201_05959.iidProdDist`: empirical
  follower population distribution $\frac{1}{N} \sum_{i=1}^N \mathbbm{1}\{x_t^{f,i} = x\}$ for $N$
  followers and $N$-fold product law, together with unbiasedness (`expect_empiricalDist_eq`),
  exact variance (`variance_empiricalDist_eq`), and $N \to \infty$ mean-square convergence
  (`tendsto_variance_empiricalDist_zero`).
- `Papers.arxiv_2201_05959.MeanFieldState`, `Papers.arxiv_2201_05959.LeaderBelief`,
  `Papers.arxiv_2201_05959.LeaderKernel`, `Papers.arxiv_2201_05959.FollowerKernel`,
  `Papers.arxiv_2201_05959.GeneralFollowerKernel`: canonical `PMF`-valued state, belief, and
  controlled Markov transition kernel types.
- `Papers.arxiv_2201_05959.finitePopTransitionWeight`,
  `Papers.arxiv_2201_05959.finitePopTransitionDist`: conditional joint transition law for the
  leader and $N$ followers, with normalization (`sum_finitePopTransitionWeight_eq_one`) and exact
  leader and $i$-th follower marginals (`sum_finitePopTransitionWeight_followers`,
  `sum_finitePopTransitionWeight_ith_follower`).
- `Papers.arxiv_2201_05959.StackelbergMFG`: finite-horizon discrete-time Stackelberg mean-field
  game structure with private leader and follower states.

## Source correspondence

- Section I-A (`Notation`, `Main2.tex` lines 271–275): `PMF`, `mkPMF`, `pmfExpect`,
  `exists_max_pmfExpect_le`, `pure_mem_argmax`.
- Section II (`Main2.tex` lines 277–296, eqs. (1)–(2)):
  `MeanFieldState`, `LeaderBelief`, `LeaderKernel`, `FollowerKernel`, `GeneralFollowerKernel`,
  `empiricalDist`, `iidProdDist`, `expect_empiricalDist_eq`, `variance_empiricalDist_eq`,
  `tendsto_variance_empiricalDist_zero`, `finitePopTransitionWeight`,
  `sum_finitePopTransitionWeight_eq_one`, `finitePopTransitionDist`,
  `sum_finitePopTransitionWeight_followers`, `sum_finitePopTransitionWeight_ith_follower`,
  `StackelbergMFG`.

## Formalization notes

1. **Follower transition kernel conditioning**: Section II eq. (1) (`Main2.tex` line 283) writes
   $x_{t-1}^l$ in the follower transition kernel (`GeneralFollowerKernel`, formalized in
   `finitePopTransitionWeight` and `finitePopTransitionDist`), whereas the mean-field law $\Lambda$
   (line 338), common-agent update $\phi$ (line 378), Section V (line 523), Claim 1 (lines
   1071–1085), and Lemma 4 (lines 1357–1368) omit $x_{t-1}^l$. `StackelbergMFG` uses
   `FollowerKernel` (without $x_{t-1}^l$); see
   `not_condIndep_of_leaderStateDependent_followerKernel` in `Counterexample.lean`.
2. **Discount factor bounds**: `Main2.tex` line 295 writes $\delta \le 1$; under the standard
   dynamic-programming convention for a discount factor, `StackelbergMFG` requires
   `0 ≤ discount` and `discount ≤ 1`, which is needed for Bellman monotonicity when $T \ge 2$.

See `README.md` (`## Formalization Notes`) for full details.
-/

public section

namespace Papers.arxiv_2201_05959

open ProbabilityTheory
open scoped BigOperators ENNReal

/-! ### 1. Finite `PMF` Real-Weight Construction and Expectation Helpers -/

section PMFGeneral

/-- Two probability mass functions on a type `X` are equal if their real point masses agree
everywhere. -/
theorem pmf_ext_toReal {X : Type*} {p q : PMF X} (h : ∀ s, (p s).toReal = (q s).toReal) :
    p = q := by
  ext s
  rw [← ENNReal.ofReal_toReal (p.apply_ne_top s), ← ENNReal.ofReal_toReal (q.apply_ne_top s), h s]

/-- Every real point mass `(p s).toReal` of a `PMF X` is at most `1`. -/
theorem toReal_pmf_le_one {X : Type*} (p : PMF X) (s : X) : (p s).toReal ≤ 1 := by
  simpa using
    ENNReal.toReal_mono ENNReal.one_ne_top (le_trans (le_tsum (p : X → ℝ≥0∞) s) p.tsum_coe.le)

/-- Any type supporting a probability mass function is nonempty. -/
theorem nonempty_of_pmf {X : Type*} (p : PMF X) : Nonempty X :=
  ⟨p.support_nonempty.some⟩

/-- Real point mass of a Dirac distribution `PMF.pure s₀` at `s`. -/
theorem toReal_pure_apply {X : Type*} [DecidableEq X] (s₀ s : X) :
    ((PMF.pure s₀) s).toReal = if s = s₀ then 1 else 0 := by
  rw [PMF.pure_apply]
  split_ifs <;> simp

/-- Every probability mass function on `Unit` assigns real mass `1` to every element. -/
theorem toReal_pmf_unit (π : PMF Unit) (u : Unit) : (π u).toReal = 1 := by
  have hsum := PMF.sum_toReal_eq_one π
  cases u
  simpa using hsum

/-- `PMF Unit` has a unique inhabitant `PMF.pure ()`. -/
theorem pmf_unit_eq_pure (π : PMF Unit) : π = PMF.pure () := by
  apply pmf_ext_toReal
  intro u
  cases u
  rw [toReal_pmf_unit, toReal_pure_apply]
  simp

/-- Any two probability mass functions on `Unit` are equal. -/
theorem pmf_unit_eq (π₁ π₂ : PMF Unit) : π₁ = π₂ :=
  (pmf_unit_eq_pure π₁).trans (pmf_unit_eq_pure π₂).symm

end PMFGeneral

section PMFHelpers

variable {S S' A : Type*} [Fintype S] [Fintype S'] [Fintype A]

/-- Constructs a `PMF S` on a finite type `S` from nonnegative real weights summing to `1`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mkPMF (w : S → ℝ) (hw_nonneg : ∀ s, 0 ≤ w s) (hw_sum : ∑ s, w s = 1) : PMF S :=
  (isProbDist_iff.mpr ⟨hw_nonneg, hw_sum⟩).toPMF

theorem mkPMF_def (w : S → ℝ) (hw_nonneg : ∀ s, 0 ≤ w s) (hw_sum : ∑ s, w s = 1) :
    mkPMF w hw_nonneg hw_sum = (isProbDist_iff.mpr ⟨hw_nonneg, hw_sum⟩).toPMF :=
  rfl

@[simp]
theorem toReal_mkPMF_apply (w : S → ℝ) (hw_nonneg : ∀ s, 0 ≤ w s) (hw_sum : ∑ s, w s = 1)
    (s : S) : ((mkPMF w hw_nonneg hw_sum) s).toReal = w s :=
  (isProbDist_iff.mpr ⟨hw_nonneg, hw_sum⟩).toReal_toPMF_apply s

theorem mkPMF_apply (w : S → ℝ) (hw_nonneg : ∀ s, 0 ≤ w s) (hw_sum : ∑ s, w s = 1) (s : S) :
    mkPMF w hw_nonneg hw_sum s = ENNReal.ofReal (w s) :=
  rfl

/-- Real point mass of a Kleisli bind `p.bind K` on a finite domain `S`. -/
theorem toReal_bind_apply {Y : Type*} (p : PMF S) (K : S → PMF Y) (y : Y) :
    ((p.bind K) y).toReal = ∑ s : S, (p s).toReal * (K s y).toReal := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun s _ ↦ ENNReal.mul_ne_top (p.apply_ne_top s) ((K s).apply_ne_top y)]
  simp [ENNReal.toReal_mul]

/-- Expected value $\mathbb{E}_{s \sim p}[f(s)] = \sum_{s \in S} p(s) f(s)$ of a real-valued
function `f : S → ℝ` under `p : PMF S`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def pmfExpect (p : PMF S) (f : S → ℝ) : ℝ :=
  ∑ s : S, (p s).toReal * f s

theorem pmfExpect_def (p : PMF S) (f : S → ℝ) :
    pmfExpect p f = ∑ s : S, (p s).toReal * f s :=
  rfl

@[simp]
theorem pmfExpect_const (p : PMF S) (c : ℝ) :
    pmfExpect p (fun _ ↦ c) = c := by
  simp [pmfExpect, ← Finset.sum_mul]

theorem pmfExpect_add (p : PMF S) (f g : S → ℝ) :
    pmfExpect p (fun s ↦ f s + g s) = pmfExpect p f + pmfExpect p g := by
  simp only [pmfExpect, mul_add, Finset.sum_add_distrib]

theorem pmfExpect_sub (p : PMF S) (f g : S → ℝ) :
    pmfExpect p (fun s ↦ f s - g s) = pmfExpect p f - pmfExpect p g := by
  simp only [pmfExpect, mul_sub, Finset.sum_sub_distrib]

theorem pmfExpect_smul (p : PMF S) (c : ℝ) (f : S → ℝ) :
    pmfExpect p (fun s ↦ c * f s) = c * pmfExpect p f := by
  simp only [pmfExpect, Finset.mul_sum]
  congr 1
  ext s
  ring

theorem pmfExpect_mono {p : PMF S} {f g : S → ℝ} (h : ∀ s, f s ≤ g s) :
    pmfExpect p f ≤ pmfExpect p g :=
  Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (h s) ENNReal.toReal_nonneg

theorem pmfExpect_nonneg {p : PMF S} {f : S → ℝ} (h : ∀ s, 0 ≤ f s) :
    0 ≤ pmfExpect p f :=
  Finset.sum_nonneg fun s _ ↦ mul_nonneg ENNReal.toReal_nonneg (h s)

theorem pmfExpect_le_of_forall_le {p : PMF S} {f : S → ℝ} {c : ℝ} (h : ∀ s, f s ≤ c) :
    pmfExpect p f ≤ c := by
  calc
    pmfExpect p f ≤ pmfExpect p (fun _ ↦ c) := pmfExpect_mono h
    _ = c := pmfExpect_const p c

theorem le_pmfExpect_of_forall_le {p : PMF S} {f : S → ℝ} {c : ℝ} (h : ∀ s, c ≤ f s) :
    c ≤ pmfExpect p f := by
  calc
    c = pmfExpect p (fun _ ↦ c) := (pmfExpect_const p c).symm
    _ ≤ pmfExpect p f := pmfExpect_mono h

@[simp]
theorem pmfExpect_pure (s₀ : S) (f : S → ℝ) :
    pmfExpect (PMF.pure s₀) f = f s₀ := by
  classical
  simp_rw [pmfExpect, toReal_pure_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem pmfExpect_bind (p : PMF S) (K : S → PMF S') (f : S' → ℝ) :
    pmfExpect (p.bind K) f = pmfExpect p (fun s ↦ pmfExpect (K s) f) := by
  simp only [pmfExpect, toReal_bind_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  ext s
  rw [Finset.mul_sum]
  congr 1
  ext s'
  ring

/-- On any finite nonempty action type `A`, there exists a pure action `astar : A` whose payoff
`f astar` upper-bounds `pmfExpect p f` for every mixed action distribution `p : PMF A`. -/
theorem exists_max_pmfExpect_le [Nonempty A] (f : A → ℝ) :
    ∃ astar : A, ∀ p : PMF A, pmfExpect p f ≤ f astar := by
  obtain ⟨astar, _, hmax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨astar, fun p ↦ pmfExpect_le_of_forall_le fun a ↦ hmax a (Finset.mem_univ a)⟩

/-- A Dirac point mass `PMF.pure astar` concentrated at a maximizing action `astar` achieves the
maximum of `pmfExpect p f` over all `p : PMF A`. -/
theorem pure_mem_argmax {f : A → ℝ} {astar : A}
    (hmax : ∀ a : A, f a ≤ f astar) (p : PMF A) :
    pmfExpect p f ≤ pmfExpect (PMF.pure astar) f := by
  rw [pmfExpect_pure]
  exact pmfExpect_le_of_forall_le hmax

end PMFHelpers

/-! ### 2. Empirical Mean-Field Distribution and $N$-Follower Product Law -/

section EmpiricalMeanField

variable {Xf : Type*} [Fintype Xf]

/-- Empirical population distribution
$\hat{z}_N(s) = \frac{1}{N} \sum_{i=1}^N \mathbbm{1}\{x_i = s\}$ of $N > 0$ follower states
`x : Fin N → Xf` as a `PMF Xf`. -/
@[nolint defsWithUnderscore]
noncomputable def empiricalDist [DecidableEq Xf] {N : ℕ} (hN : 0 < N)
    (x : Fin N → Xf) : PMF Xf :=
  mkPMF (fun s ↦ (∑ i : Fin N, if x i = s then (1 : ℝ) else 0) / (N : ℝ))
    (fun _ ↦
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) (Nat.cast_nonneg N))
    (by
      simp_rw [← Finset.sum_div]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact div_self (Nat.cast_ne_zero.mpr hN.ne'))

theorem empiricalDist_def [DecidableEq Xf] {N : ℕ} (hN : 0 < N)
    (x : Fin N → Xf) (s : Xf) :
    ((empiricalDist hN x) s).toReal =
      (∑ i : Fin N, if x i = s then (1 : ℝ) else 0) / (N : ℝ) :=
  toReal_mkPMF_apply _ _ _ s

@[simp]
theorem toReal_empiricalDist_apply [DecidableEq Xf] {N : ℕ} (hN : 0 < N)
    (x : Fin N → Xf) (s : Xf) :
    ((empiricalDist hN x) s).toReal =
      (∑ i : Fin N, if x i = s then (1 : ℝ) else 0) / (N : ℝ) :=
  toReal_mkPMF_apply _ _ _ s

/-- Every $N$-fold product probability weight $\prod_{i=1}^N z(x_i)$ is nonnegative. -/
theorem iidProdWeight_nonneg {Y : Type*} (N : ℕ) (z : PMF Y) (x : Fin N → Y) :
    0 ≤ ∏ i : Fin N, (z (x i)).toReal :=
  Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- The $N$-fold product probability weights $\prod_{i=1}^N z(x_i)$ sum to `1` over `Fin N → Xf`. -/
theorem sum_iidProdWeight_eq_one (N : ℕ) (z : PMF Xf) :
    (∑ x : Fin N → Xf, ∏ i : Fin N, (z (x i)).toReal) = 1 := by
  simpa [Fintype.piFinset_univ] using
    (Fintype.prod_sum (fun (_ : Fin N) (s : Xf) ↦ (z s).toReal)).symm

/-- The $N$-fold product probability mass function on `Fin N → Xf` with independent identical
marginals `z : PMF Xf`. -/
@[nolint defsWithUnderscore]
noncomputable def iidProdDist (N : ℕ) (z : PMF Xf) : PMF (Fin N → Xf) :=
  mkPMF (fun x ↦ ∏ i : Fin N, (z (x i)).toReal)
    (iidProdWeight_nonneg N z) (sum_iidProdWeight_eq_one N z)

theorem iidProdDist_def (N : ℕ) (z : PMF Xf) (x : Fin N → Xf) :
    ((iidProdDist N z) x).toReal = ∏ i : Fin N, (z (x i)).toReal :=
  toReal_mkPMF_apply _ _ _ x

@[simp]
theorem toReal_iidProdDist_apply (N : ℕ) (z : PMF Xf) (x : Fin N → Xf) :
    ((iidProdDist N z) x).toReal = ∏ i : Fin N, (z (x i)).toReal :=
  toReal_mkPMF_apply _ _ _ x

/-- Single-coordinate marginal expectation under an $N$-fold product of independent probability
mass functions `p : Fin N → PMF Xf`. -/
theorem sum_prod_mul_coord {N : ℕ} (p : Fin N → PMF Xf) (j : Fin N) (g : Xf → ℝ) :
    (∑ x : Fin N → Xf, (∏ i : Fin N, (p i (x i)).toReal) * g (x j)) = pmfExpect (p j) g := by
  classical
  let F : Fin N → Xf → ℝ := fun i s ↦ (p i s).toReal * if i = j then g s else 1
  have hprod :
      ∀ x : Fin N → Xf,
        (∏ i : Fin N, F i (x i)) = (∏ i : Fin N, (p i (x i)).toReal) * g (x j) := by
    intro x
    simp only [F, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  have hsum : (∏ i : Fin N, ∑ s : Xf, F i s) = pmfExpect (p j) g := by
    have hF : ∀ i : Fin N, (∑ s : Xf, F i s) = if i = j then pmfExpect (p j) g else 1 := by
      intro i
      by_cases hij : i = j
      · subst hij
        simp [F, pmfExpect]
      · simp [F, hij]
    simp_rw [hF, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  calc
    (∑ x : Fin N → Xf, (∏ i : Fin N, (p i (x i)).toReal) * g (x j)) =
        ∑ x : Fin N → Xf, ∏ i : Fin N, F i (x i) := by simp_rw [hprod]
    _ = ∏ i : Fin N, ∑ s : Xf, F i s := by
      simpa [Fintype.piFinset_univ] using (Fintype.prod_sum F).symm
    _ = pmfExpect (p j) g := hsum

/-- Two-coordinate expectation under an $N$-fold product of independent probability mass functions
for distinct indices `j ≠ k`. -/
theorem sum_prod_mul_pair_of_ne {N : ℕ} (p : Fin N → PMF Xf) {j k : Fin N} (hjk : j ≠ k)
    (g h : Xf → ℝ) :
    (∑ x : Fin N → Xf, (∏ i : Fin N, (p i (x i)).toReal) * (g (x j) * h (x k))) =
      pmfExpect (p j) g * pmfExpect (p k) h := by
  classical
  let F : Fin N → Xf → ℝ := fun i s ↦
    (p i s).toReal * (if i = j then g s else 1) * (if i = k then h s else 1)
  have hprod :
      ∀ x : Fin N → Xf,
        (∏ i : Fin N, F i (x i)) =
          (∏ i : Fin N, (p i (x i)).toReal) * (g (x j) * h (x k)) := by
    intro x
    simp only [F, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true,
      mul_assoc]
  have hsum : (∏ i : Fin N, ∑ s : Xf, F i s) = pmfExpect (p j) g * pmfExpect (p k) h := by
    have hF :
        ∀ i : Fin N,
          (∑ s : Xf, F i s) =
            (if i = j then pmfExpect (p j) g else 1) *
              (if i = k then pmfExpect (p k) h else 1) := by
      intro i
      by_cases hij : i = j
      · subst hij
        simp [F, hjk, pmfExpect]
      · by_cases hik : i = k
        · subst hik
          simp [F, hij, pmfExpect]
        · simp [F, hij, hik]
    simp_rw [hF, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  calc
    (∑ x : Fin N → Xf, (∏ i : Fin N, (p i (x i)).toReal) * (g (x j) * h (x k))) =
        ∑ x : Fin N → Xf, ∏ i : Fin N, F i (x i) := by simp_rw [hprod]
    _ = ∏ i : Fin N, ∑ s : Xf, F i s := by
      simpa [Fintype.piFinset_univ] using (Fintype.prod_sum F).symm
    _ = pmfExpect (p j) g * pmfExpect (p k) h := hsum

/-- Expected value of the empirical follower distribution $\hat{z}_N(s)$ under $N$ independent
identically distributed draws from `z : PMF Xf` equals `(z s).toReal`. -/
theorem expect_empiricalDist_eq [DecidableEq Xf] {N : ℕ} (hN : 0 < N)
    (z : PMF Xf) (s : Xf) :
    pmfExpect (iidProdDist N z) (fun x ↦ ((empiricalDist hN x) s).toReal) = (z s).toReal := by
  simp only [pmfExpect, toReal_iidProdDist_apply, toReal_empiricalDist_apply]
  simp_rw [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcoord :
      ∀ i : Fin N,
        (∑ x : Fin N → Xf,
          (∏ j : Fin N, (z (x j)).toReal) * (if x i = s then (1 : ℝ) else 0)) = (z s).toReal := by
    intro i
    have h1 := sum_prod_mul_coord (fun _ : Fin N ↦ z) i (fun y ↦ if y = s then (1 : ℝ) else 0)
    simpa [pmfExpect] using h1
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ (z s).toReal (Nat.cast_ne_zero.mpr hN.ne')

/-- Exact variance of the empirical follower distribution $\hat{z}_N(s)$ under $N$ independent
identically distributed draws from `z : PMF Xf`, equal to $\frac{z(s)(1 - z(s))}{N}$. -/
theorem variance_empiricalDist_eq [DecidableEq Xf] {N : ℕ} (hN : 0 < N)
    (z : PMF Xf) (s : Xf) :
    pmfExpect (iidProdDist N z) (fun x ↦ (((empiricalDist hN x) s).toReal - (z s).toReal) ^ 2) =
      (z s).toReal * (1 - (z s).toReal) / (N : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let g : Xf → ℝ := fun y ↦ (if y = s then (1 : ℝ) else 0) - (z s).toReal
  have h_emp_sub :
      ∀ x : Fin N → Xf,
        ((empiricalDist hN x) s).toReal - (z s).toReal = (∑ i : Fin N, g (x i)) / (N : ℝ) := by
    intro x
    simp only [toReal_empiricalDist_apply, g, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sub_div, mul_div_cancel_left₀ (z s).toReal hN_ne]
  have hg_expect : pmfExpect z g = 0 := by
    simp [g, pmfExpect, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hg_sq_expect :
      pmfExpect z (fun y ↦ g y * g y) = (z s).toReal * (1 - (z s).toReal) := by
    have hsq : ∀ y : Xf,
        g y * g y =
          (if y = s then (1 : ℝ) else 0) * (1 - 2 * (z s).toReal) + (z s).toReal ^ 2 := by
      intro y
      dsimp [g]
      split_ifs <;> ring
    simp_rw [hsq]
    rw [pmfExpect_add, pmfExpect_const]
    have hind :
        pmfExpect z (fun y ↦ (if y = s then (1 : ℝ) else 0) * (1 - 2 * (z s).toReal)) =
          (z s).toReal * (1 - 2 * (z s).toReal) := by
      simp [pmfExpect]
    rw [hind]
    ring
  have h_pair :
      ∀ i j : Fin N,
        (∑ x : Fin N → Xf, (∏ k : Fin N, (z (x k)).toReal) * (g (x i) * g (x j))) =
          if i = j then (z s).toReal * (1 - (z s).toReal) else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have h1 := sum_prod_mul_coord (fun _ : Fin N ↦ z) i (fun y ↦ g y * g y)
      simpa [hg_sq_expect] using h1
    · have h2 := sum_prod_mul_pair_of_ne (fun _ : Fin N ↦ z) hij g g
      simpa [hij, hg_expect] using h2
  simp only [pmfExpect, toReal_iidProdDist_apply]
  have h_expand :
      ∀ x : Fin N → Xf,
        (∏ k : Fin N, (z (x k)).toReal) * (((empiricalDist hN x) s).toReal - (z s).toReal) ^ 2 =
          (∑ i : Fin N, ∑ j : Fin N,
            (∏ k : Fin N, (z (x k)).toReal) * (g (x i) * g (x j))) / ((N : ℝ) ^ 2) := by
    intro x
    rw [h_emp_sub x, div_pow, ← mul_div_assoc]
    congr 1
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    congr 1
    ext i
    rw [Finset.mul_sum]
  simp_rw [h_expand, ← Finset.sum_div]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 1
    arg 2
    ext i
    rw [Finset.sum_comm]
  simp_rw [h_pair, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sq, mul_div_mul_left _ _ hN_ne]

/-- As the number of followers $N \to \infty$, the mean-square error
$\mathbb{E}[(\hat{z}_{N+1}(s) - z(s))^2]$ of `empiricalDist` under `iidProdDist (N + 1) z`
converges to `0`. -/
theorem tendsto_variance_empiricalDist_zero [DecidableEq Xf] (z : PMF Xf) (s : Xf) :
    Filter.Tendsto
      (fun N : ℕ ↦
        pmfExpect (iidProdDist (N + 1) z)
          (fun x ↦ (((empiricalDist (Nat.succ_pos N) x) s).toReal - (z s).toReal) ^ 2))
      Filter.atTop (nhds 0) := by
  simp_rw [variance_empiricalDist_eq (Nat.succ_pos _) z s]
  exact (Filter.tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_const_div_atTop_nhds_zero_nat ((z s).toReal * (1 - (z s).toReal)))

end EmpiricalMeanField

/-! ### 3. Controlled Markov Kernels, $N$-Follower Product Law, and `StackelbergMFG` -/

/-- Space of mean-field population states $\mathcal{Z} = \mathcal{P}(\mathcal{X}^f)$, represented on
canonical `PMF Xf`. -/
@[nolint defsWithUnderscore]
abbrev MeanFieldState (Xf : Type*) := PMF Xf

/-- Space of common beliefs $\mathcal{P}(\mathcal{X}^l)$ on the leader's private state, represented
on canonical `PMF Xl`. -/
@[nolint defsWithUnderscore]
abbrev LeaderBelief (Xl : Type*) := PMF Xl

/-- Controlled Markov transition kernel $Q^l(\cdot \mid z_t, x_t^l, a_t^l)$ for the leader's
private state. -/
@[nolint defsWithUnderscore]
abbrev LeaderKernel (Xl Xf Al : Type*) :=
  MeanFieldState Xf → Xl → Al → PMF Xl

/-- Controlled Markov transition kernel $Q^f(\cdot \mid z_t, x_t^f, a_t^l, a_t^f)$ for a follower's
private state. -/
@[nolint defsWithUnderscore]
abbrev FollowerKernel (Xf Al Af : Type*) :=
  MeanFieldState Xf → Xf → Al → Af → PMF Xf

/-- General leader-state-dependent follower transition kernel
$Q(\cdot \mid z_{t-1}, x_{t-1}^l, x_{t-1}^{f,i}, a_{t-1}^l, a_{t-1}^{f,i})$ for $N$-follower
conditional product transitions. -/
@[nolint defsWithUnderscore]
abbrev GeneralFollowerKernel (Xl Xf Al Af : Type*) :=
  MeanFieldState Xf → Xl → Xf → Al → Af → PMF Xf

section FinitePopTransitionWeight

variable {Xl Xf Al Af : Type*} {N : ℕ}

/-- Conditional joint transition probability weight
$Q(x_t^l \mid z_{t-1}, a_{t-1}^l, x_{t-1}^l) \prod_{i=1}^N Q(x_t^{f,i} \mid z_{t-1}, a_{t-1},
x_{t-1}^l, x_{t-1}^{f,i})$ for the leader and $N$ followers. -/
@[expose, nolint defsWithUnderscore]
noncomputable def finitePopTransitionWeight
    (Ql : LeaderKernel Xl Xf Al) (Qf : GeneralFollowerKernel Xl Xf Al Af)
    (z : MeanFieldState Xf) (al : Al) (af : Fin N → Af)
    (xl_prev : Xl) (xf_prev : Fin N → Xf)
    (xl_next : Xl) (xf_next : Fin N → Xf) : ℝ :=
  (Ql z xl_prev al xl_next).toReal *
    ∏ i : Fin N, (Qf z xl_prev (xf_prev i) al (af i) (xf_next i)).toReal

theorem finitePopTransitionWeight_def
    (Ql : LeaderKernel Xl Xf Al) (Qf : GeneralFollowerKernel Xl Xf Al Af)
    (z : MeanFieldState Xf) (al : Al) (af : Fin N → Af)
    (xl_prev : Xl) (xf_prev : Fin N → Xf)
    (xl_next : Xl) (xf_next : Fin N → Xf) :
    finitePopTransitionWeight Ql Qf z al af xl_prev xf_prev xl_next xf_next =
      (Ql z xl_prev al xl_next).toReal *
        ∏ i : Fin N, (Qf z xl_prev (xf_prev i) al (af i) (xf_next i)).toReal :=
  rfl

theorem finitePopTransitionWeight_nonneg
    (Ql : LeaderKernel Xl Xf Al) (Qf : GeneralFollowerKernel Xl Xf Al Af)
    (z : MeanFieldState Xf) (al : Al) (af : Fin N → Af)
    (xl_prev : Xl) (xf_prev : Fin N → Xf)
    (xl_next : Xl) (xf_next : Fin N → Xf) :
    0 ≤ finitePopTransitionWeight Ql Qf z al af xl_prev xf_prev xl_next xf_next :=
  mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

/-- Summing `finitePopTransitionWeight` over all follower next-state profiles `xf_next` recovers
the leader's marginal transition probability `(Ql z xl_prev al xl_next).toReal`. -/
theorem sum_finitePopTransitionWeight_followers [Fintype Xf]
    (Ql : LeaderKernel Xl Xf Al) (Qf : GeneralFollowerKernel Xl Xf Al Af)
    (z : MeanFieldState Xf) (al : Al) (af : Fin N → Af)
    (xl_prev : Xl) (xf_prev : Fin N → Xf) (xl_next : Xl) :
    (∑ xf_next : Fin N → Xf,
      finitePopTransitionWeight Ql Qf z al af xl_prev xf_prev xl_next xf_next) =
        (Ql z xl_prev al xl_next).toReal := by
  simp only [finitePopTransitionWeight, ← Finset.mul_sum]
  have hprod :
      (∑ xf_next : Fin N → Xf,
        ∏ i : Fin N, (Qf z xl_prev (xf_prev i) al (af i) (xf_next i)).toReal) = 1 := by
    simpa [Fintype.piFinset_univ] using
      (Fintype.prod_sum
        (fun (i : Fin N) (s : Xf) ↦ (Qf z xl_prev (xf_prev i) al (af i) s).toReal)).symm
  rw [hprod, mul_one]

end FinitePopTransitionWeight

section FinitePopTransition

variable {Xl Xf Al Af : Type*} [Fintype Xl] [Fintype Xf] {N : ℕ}

/-- The $N$-follower conditional product transition weights sum to `1` over all joint next states
`Xl × (Fin N → Xf)`. -/
theorem sum_finitePopTransitionWeight_eq_one
    (Ql : LeaderKernel Xl Xf Al) (Qf : GeneralFollowerKernel Xl Xf Al Af)
    (z : MeanFieldState Xf) (al : Al) (af : Fin N → Af)
    (xl_prev : Xl) (xf_prev : Fin N → Xf) :
    (∑ p : Xl × (Fin N → Xf),
      finitePopTransitionWeight Ql Qf z al af xl_prev xf_prev p.1 p.2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_finitePopTransitionWeight_followers, PMF.sum_toReal_eq_one]

/-- Conditional joint transition distribution on `Xl × (Fin N → Xf)` for the leader and $N$
conditionally independent followers. -/
@[nolint defsWithUnderscore]
noncomputable def finitePopTransitionDist
    (Ql : LeaderKernel Xl Xf Al) (Qf : GeneralFollowerKernel Xl Xf Al Af)
    (z : MeanFieldState Xf) (al : Al) (af : Fin N → Af)
    (xl_prev : Xl) (xf_prev : Fin N → Xf) : PMF (Xl × (Fin N → Xf)) :=
  mkPMF (fun p ↦ finitePopTransitionWeight Ql Qf z al af xl_prev xf_prev p.1 p.2)
    (fun p ↦ finitePopTransitionWeight_nonneg Ql Qf z al af xl_prev xf_prev p.1 p.2)
    (sum_finitePopTransitionWeight_eq_one Ql Qf z al af xl_prev xf_prev)

theorem finitePopTransitionDist_def
    (Ql : LeaderKernel Xl Xf Al) (Qf : GeneralFollowerKernel Xl Xf Al Af)
    (z : MeanFieldState Xf) (al : Al) (af : Fin N → Af)
    (xl_prev : Xl) (xf_prev : Fin N → Xf) (p : Xl × (Fin N → Xf)) :
    ((finitePopTransitionDist Ql Qf z al af xl_prev xf_prev) p).toReal =
      finitePopTransitionWeight Ql Qf z al af xl_prev xf_prev p.1 p.2 :=
  toReal_mkPMF_apply _ _ _ p

@[simp]
theorem toReal_finitePopTransitionDist_apply
    (Ql : LeaderKernel Xl Xf Al) (Qf : GeneralFollowerKernel Xl Xf Al Af)
    (z : MeanFieldState Xf) (al : Al) (af : Fin N → Af)
    (xl_prev : Xl) (xf_prev : Fin N → Xf) (p : Xl × (Fin N → Xf)) :
    ((finitePopTransitionDist Ql Qf z al af xl_prev xf_prev) p).toReal =
      (Ql z xl_prev al p.1).toReal *
        ∏ i : Fin N, (Qf z xl_prev (xf_prev i) al (af i) (p.2 i)).toReal :=
  toReal_mkPMF_apply _ _ _ p

/-- Marginalizing `finitePopTransitionWeight` over the leader's next state and all followers other
than `i` recovers follower `i`'s individual transition probability. -/
theorem sum_finitePopTransitionWeight_ith_follower [DecidableEq Xf]
    (Ql : LeaderKernel Xl Xf Al) (Qf : GeneralFollowerKernel Xl Xf Al Af)
    (z : MeanFieldState Xf) (al : Al) (af : Fin N → Af)
    (xl_prev : Xl) (xf_prev : Fin N → Xf) (i : Fin N) (s : Xf) :
    (∑ xl_next : Xl, ∑ xf_next : Fin N → Xf,
      finitePopTransitionWeight Ql Qf z al af xl_prev xf_prev xl_next xf_next *
        (if xf_next i = s then (1 : ℝ) else 0)) =
      (Qf z xl_prev (xf_prev i) al (af i) s).toReal := by
  simp only [finitePopTransitionWeight, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
    PMF.sum_toReal_eq_one, one_mul]
  have h1 :=
    sum_prod_mul_coord (fun j : Fin N ↦ Qf z xl_prev (xf_prev j) al (af j)) i
      (fun y ↦ if y = s then (1 : ℝ) else 0)
  simpa [pmfExpect] using h1

end FinitePopTransition

/-- A finite-horizon discrete-time Stackelberg mean-field game with a single leader and a continuum
of followers over horizon `T`, with private state spaces `Xl`, `Xf` and action spaces `Al`, `Af`. -/
structure StackelbergMFG (T : ℕ) (Xl Xf Al Af : Type*) where
  /-- Initial prior belief distribution $Q(x_1^l) \in \mathcal{P}(\mathcal{X}^l)$ on the leader's
  private state. -/
  initLeaderBelief : LeaderBelief Xl
  /-- Initial mean-field population distribution $z_1 \in \mathcal{P}(\mathcal{X}^f)$ of the
  followers. -/
  initMeanField : MeanFieldState Xf
  /-- Stage-indexed controlled Markov transition kernels $Q_t^l$ for the leader's private state. -/
  leaderKernel : Fin T → LeaderKernel Xl Xf Al
  /-- Stage-indexed controlled Markov transition kernels $Q_t^f$ for a follower's private state. -/
  followerKernel : Fin T → FollowerKernel Xf Al Af
  /-- Stage-indexed leader instantaneous reward $R_t^l(z_t, x_t^l, a_t^l)$. -/
  leaderReward : Fin T → MeanFieldState Xf → Xl → Al → ℝ
  /-- Stage-indexed follower instantaneous reward $R_t^f(z_t, x_t^l, x_t^f, a_t^l, a_t^f)$. -/
  followerReward : Fin T → MeanFieldState Xf → Xl → Xf → Al → Af → ℝ
  /-- Discount factor $\delta \in [0, 1]$ applied to future stage rewards. -/
  discount : ℝ
  /-- Nonnegativity of the discount factor: $0 \le \delta$. -/
  discount_nonneg : 0 ≤ discount
  /-- Upper bound on the discount factor: $\delta \le 1$. -/
  discount_le_one : discount ≤ 1

attribute [nolint defsWithUnderscore]
  StackelbergMFG.initLeaderBelief StackelbergMFG.initMeanField
  StackelbergMFG.leaderKernel StackelbergMFG.followerKernel
  StackelbergMFG.leaderReward StackelbergMFG.followerReward StackelbergMFG.discount

namespace StackelbergMFG

variable {T : ℕ} {Xl Xf Al Af : Type*}

/-- Constructs a time-homogeneous finite-horizon Stackelberg mean-field game whose transition
kernels and instantaneous rewards do not depend on the stage index `t : Fin T`. -/
@[nolint defsWithUnderscore]
def stationary
    (initLeaderBelief : LeaderBelief Xl) (initMeanField : MeanFieldState Xf)
    (Ql : LeaderKernel Xl Xf Al) (Qf : FollowerKernel Xf Al Af)
    (Rl : MeanFieldState Xf → Xl → Al → ℝ)
    (Rf : MeanFieldState Xf → Xl → Xf → Al → Af → ℝ)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    StackelbergMFG T Xl Xf Al Af where
  initLeaderBelief := initLeaderBelief
  initMeanField := initMeanField
  leaderKernel _ := Ql
  followerKernel _ := Qf
  leaderReward _ := Rl
  followerReward _ := Rf
  discount := δ
  discount_nonneg := hδ0
  discount_le_one := hδ1

@[simp]
theorem discount_pow_nonneg (G : StackelbergMFG T Xl Xf Al Af) (n : ℕ) :
    0 ≤ G.discount ^ n :=
  pow_nonneg G.discount_nonneg n

end StackelbergMFG

end Papers.arxiv_2201_05959

end
