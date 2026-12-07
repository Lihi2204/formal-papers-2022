module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue Gong, Desmond J. Higham, Konstantinos
   Zygalakis, "Generative Hypergraph Models and Spectral Embedding", arXiv:2207.13895 (v2),
   https://arxiv.org/abs/2207.13895. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2207_13895.Defs
public import Papers.arxiv_2207_13895.GenerativeModel
public import Papers.arxiv_2207_13895.LaplacianDefs
public import Papers.arxiv_2207_13895.PeriodicEmbedding
public import Papers.arxiv_2207_13895.SpectralEmbedding

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Hypergraph Model Comparison and Maximum Likelihood over Decay Parameter

Formalizes Subsection 5.1 and Algorithm 3 (,
lines 484–508 of `main.tex`) of Gong, Higham, and Zygalakis
(`arXiv:2207.13895v2`):

- First derivative w.r.t. the decay parameter `γ` (`hasDerivAt_hypergraphLogLikelihood`,
  `deriv_hypergraphLogLikelihood`) and first-order optimality characterization
  (`hasDerivAt_hypergraphLogLikelihood_zero_iff`, `deriv_hypergraphLogLikelihood_eq_zero_iff`).
- Global concavity (`concaveOn_hypergraphLogLikelihood`) and strict concavity under non-vanishing
  weighted incoherence (`strictConcaveOn_hypergraphLogLikelihood`) on `ℝ`, together with global
  maximality at stationary points (`isMaxOn_hypergraphLogLikelihood_of_hasDerivAt_zero`,
  `maxLogLikelihood_eq_of_hasDerivAt_zero`), uniqueness of critical points
  (`eq_of_hasDerivAt_zero`), and interior existence of a unique positive stationary MLE
  (`exists_pos_hasDerivAt_hypergraphLogLikelihood_zero`).
- Profile maximum log-likelihood `maxLogLikelihood` and profile maximum likelihood `maxLikelihood`
  over `γ > 0` (`maxLikelihood_eq_exp_maxLogLikelihood`), boundedness, non-positivity, positive
  weight-scaling invariance (`maxLogLikelihood_smul_weights`), and compatibility with Theorem 5.1
  (`totalIncoherence_le_imp_maxLogLikelihood_ge`).
- Algorithm 3 (`linearModelMaxLogLikelihood`, `periodicModelMaxLogLikelihood`,
  `prefersLinearModel`, `prefersPeriodicModel`), equivalence with profile likelihood comparison
  (`prefersLinearModel_iff_maxLikelihood`, `prefersPeriodicModel_iff_maxLikelihood`), positive
  weight-scaling invariance (`linearModelMaxLogLikelihood_smul_weights`,
  `periodicModelMaxLogLikelihood_smul_weights`), and non-positivity and lower-bound properties.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_13895

open scoped BigOperators

/-! ### 1. Derivative and Concavity of the Hypergraph Log-Likelihood in `γ` -/

section LogLikelihoodCalculus

private lemma log_one_sub_edgeProb {V α : Type*} (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) (R : Finset V) :
    Real.log (1 - edgeProb γ c I x R) =
      γ * (c R.card * I x R) - Real.log (1 + Real.exp (γ * (c R.card * I x R))) := by
  rw [one_sub_edgeProb]
  have hpos : 0 < 1 + Real.exp (γ * c R.card * I x R) := by positivity
  rw [Real.log_div (Real.exp_ne_zero _) hpos.ne', Real.log_exp, mul_assoc]

private lemma hasDerivAt_log_one_add_exp_mul (a γ : ℝ) :
    HasDerivAt (fun γ' ↦ Real.log (1 + Real.exp (γ' * a)))
      (a * Real.exp (γ * a) / (1 + Real.exp (γ * a))) γ := by
  have h1 : HasDerivAt (fun γ' ↦ γ' * a) a γ := by
    simpa using (hasDerivAt_id γ).mul_const a
  have h2 : HasDerivAt (fun γ' ↦ 1 + Real.exp (γ' * a)) (Real.exp (γ * a) * a) γ :=
    h1.exp.const_add 1
  have hpos : 1 + Real.exp (γ * a) ≠ 0 := by positivity
  convert h2.log hpos using 1
  ring

private lemma hasDerivAt_log_one_sub_edgeProb {V α : Type*} (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) (R : Finset V) :
    HasDerivAt (fun γ' ↦ Real.log (1 - edgeProb γ' c I x R))
      (c R.card * I x R * edgeProb γ c I x R) γ := by
  simp_rw [log_one_sub_edgeProb]
  set a : ℝ := c R.card * I x R
  have hlin : HasDerivAt (fun γ' ↦ γ' * a) a γ := by
    simpa using (hasDerivAt_id γ).mul_const a
  have hlog := hasDerivAt_log_one_add_exp_mul a γ
  convert hlin.sub hlog using 1
  rw [edgeProb_def]
  have hpos : 1 + Real.exp (γ * c R.card * I x R) ≠ 0 := by positivity
  rw [show γ * a = γ * c R.card * I x R by ring]
  field_simp [hpos]
  ring

/-- Derivative of the null-hypergraph log-likelihood `nullLogLikelihood T γ c I x` with respect
to the decay parameter `γ`. -/
theorem hasDerivAt_nullLogLikelihood {V α : Type*} [Fintype V] (T : ℕ) (γ : ℝ)
    (c : ℕ → ℝ) (I : (V → α) → Finset V → ℝ) (x : V → α) :
    HasDerivAt (fun γ' ↦ nullLogLikelihood T γ' c I x)
      (∑ R ∈ candidateEdges V T, c R.card * I x R * edgeProb γ c I x R) γ := by
  simp_rw [nullLogLikelihood_def]
  exact HasDerivAt.fun_sum fun R _ ↦ hasDerivAt_log_one_sub_edgeProb γ c I x R

/-- Under `HasEdgeCardRange G T`, the derivative of `γ ↦ hypergraphLogLikelihood G T γ c I x`
equals `-totalIncoherence G T c I x +
  ∑ R ∈ candidateEdges V T, c R.card * I x R * edgeProb γ c I x R`. -/
theorem hasDerivAt_hypergraphLogLikelihood {V α : Type*} [Fintype V] [DecidableEq V]
    {G : Hypergraph V} {T : ℕ} (hT : HasEdgeCardRange G T) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) :
    HasDerivAt (fun γ' ↦ hypergraphLogLikelihood G T γ' c I x)
      (-totalIncoherence G T c I x +
        ∑ R ∈ candidateEdges V T, c R.card * I x R * edgeProb γ c I x R) γ := by
  simp_rw [hypergraphLogLikelihood_eq_neg_gamma_mul_incoherence_add_null hT]
  have hlin : HasDerivAt (fun γ' ↦ -γ' * totalIncoherence G T c I x)
      (-totalIncoherence G T c I x) γ := by
    have h := (hasDerivAt_id γ).mul_const (-totalIncoherence G T c I x)
    convert h using 1
    · ext γ'; simp only [id_eq]; ring
    · simp
  exact hlin.add (hasDerivAt_nullLogLikelihood T γ c I x)

/-- Explicit `deriv` formula for `γ ↦ hypergraphLogLikelihood G T γ c I x` under
`HasEdgeCardRange G T`. -/
theorem deriv_hypergraphLogLikelihood {V α : Type*} [Fintype V] [DecidableEq V]
    {G : Hypergraph V} {T : ℕ} (hT : HasEdgeCardRange G T) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) :
    deriv (fun γ' ↦ hypergraphLogLikelihood G T γ' c I x) γ =
      -totalIncoherence G T c I x +
        ∑ R ∈ candidateEdges V T, c R.card * I x R * edgeProb γ c I x R :=
  (hasDerivAt_hypergraphLogLikelihood hT γ c I x).deriv

/-- Under `HasEdgeCardRange G T`, the derivative of `hypergraphLogLikelihood` w.r.t. `γ` vanishes
iff the expected weighted incoherence matches the observed `totalIncoherence`. -/
theorem hasDerivAt_hypergraphLogLikelihood_zero_iff {V α : Type*} [Fintype V] [DecidableEq V]
    {G : Hypergraph V} {T : ℕ} (hT : HasEdgeCardRange G T) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) :
    HasDerivAt (fun γ' ↦ hypergraphLogLikelihood G T γ' c I x) 0 γ ↔
      ∑ R ∈ candidateEdges V T, c R.card * I x R * edgeProb γ c I x R =
        totalIncoherence G T c I x := by
  have hd := hasDerivAt_hypergraphLogLikelihood hT γ c I x
  refine ⟨fun h0 ↦ ?_, fun heq ↦ ?_⟩
  · have huniq := hd.unique h0
    linarith
  · convert hd using 1
    linarith

/-- `deriv` form of the first-order optimality condition for
`γ ↦ hypergraphLogLikelihood G T γ c I x` under `HasEdgeCardRange G T`. -/
theorem deriv_hypergraphLogLikelihood_eq_zero_iff {V α : Type*} [Fintype V] [DecidableEq V]
    {G : Hypergraph V} {T : ℕ} (hT : HasEdgeCardRange G T) (γ : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) :
    deriv (fun γ' ↦ hypergraphLogLikelihood G T γ' c I x) γ = 0 ↔
      ∑ R ∈ candidateEdges V T, c R.card * I x R * edgeProb γ c I x R =
        totalIncoherence G T c I x := by
  rw [deriv_hypergraphLogLikelihood hT]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma hasDerivAt_neg_log_one_add_exp (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -Real.log (1 + Real.exp s))
      (-(Real.exp t / (1 + Real.exp t))) t := by
  have hpos : 1 + Real.exp t ≠ 0 := by positivity
  exact ((Real.hasDerivAt_exp t).const_add 1).log hpos |>.neg

private lemma deriv_neg_log_one_add_exp :
    deriv (fun s : ℝ ↦ -Real.log (1 + Real.exp s)) =
      fun t : ℝ ↦ -(Real.exp t / (1 + Real.exp t)) :=
  funext fun t ↦ (hasDerivAt_neg_log_one_add_exp t).deriv

private lemma hasDerivAt_deriv_neg_log_one_add_exp (t : ℝ) :
    HasDerivAt (deriv (fun s : ℝ ↦ -Real.log (1 + Real.exp s)))
      (-(Real.exp t / (1 + Real.exp t) ^ 2)) t := by
  rw [deriv_neg_log_one_add_exp]
  have hpos : 1 + Real.exp t ≠ 0 := by positivity
  have hdiv := (Real.hasDerivAt_exp t).div ((Real.hasDerivAt_exp t).const_add 1) hpos
  convert hdiv.neg using 1
  field_simp [hpos]
  ring

private lemma concaveOn_neg_log_one_add_exp :
    ConcaveOn ℝ Set.univ (fun t : ℝ ↦ -Real.log (1 + Real.exp t)) := by
  refine concaveOn_univ_of_deriv2_nonpos
    (fun t ↦ (hasDerivAt_neg_log_one_add_exp t).differentiableAt)
    (fun t ↦ (hasDerivAt_deriv_neg_log_one_add_exp t).differentiableAt) fun t ↦ ?_
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
    (hasDerivAt_deriv_neg_log_one_add_exp t).deriv]
  exact neg_nonpos.mpr (by positivity)

private lemma strictConcaveOn_neg_log_one_add_exp :
    StrictConcaveOn ℝ Set.univ (fun t : ℝ ↦ -Real.log (1 + Real.exp t)) := by
  refine strictConcaveOn_univ_of_deriv2_neg
    (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_neg_log_one_add_exp t).continuousAt) fun t ↦ ?_
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
    (hasDerivAt_deriv_neg_log_one_add_exp t).deriv]
  exact neg_lt_zero.mpr (by positivity)

private lemma concaveOn_univ_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ConcaveOn ℝ Set.univ (f i)) :
    ConcaveOn ℝ Set.univ (fun γ ↦ ∑ i ∈ s, f i γ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using concaveOn_const (0 : ℝ) convex_univ
  | @insert i s hi ih =>
    have hsum : (fun γ ↦ ∑ j ∈ insert i s, f j γ) =
        f i + fun γ ↦ ∑ j ∈ s, f j γ := by
      ext γ; simp [Finset.sum_insert hi]
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma strictConcaveOn_univ_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ConcaveOn ℝ Set.univ (f i))
    (hs : ∃ i₀ ∈ s, StrictConcaveOn ℝ Set.univ (f i₀)) :
    StrictConcaveOn ℝ Set.univ (fun γ ↦ ∑ i ∈ s, f i γ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rcases hs with ⟨_, hmem, _⟩
    simp at hmem
  | @insert i s hi ih =>
    have hsum : (fun γ ↦ ∑ j ∈ insert i s, f j γ) =
        f i + fun γ ↦ ∑ j ∈ s, f j γ := by
      ext γ; simp [Finset.sum_insert hi]
    rw [hsum]
    rcases hs with ⟨i₀, hi₀, hstrict₀⟩
    rcases Finset.mem_insert.mp hi₀ with rfl | hi₀s
    · exact hstrict₀.add_concaveOn
        (concaveOn_univ_sum s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    · exact (hf i (Finset.mem_insert_self i s)).add_strictConcaveOn
        (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) ⟨i₀, hi₀s, hstrict₀⟩)

private lemma concaveOn_linear_mul (a : ℝ) :
    ConcaveOn ℝ Set.univ (fun γ : ℝ ↦ a * γ) :=
  (LinearMap.mul ℝ ℝ a).concaveOn convex_univ

private lemma strictConcaveOn_neg_log_one_add_exp_mul {a : ℝ} (ha : a ≠ 0) :
    StrictConcaveOn ℝ Set.univ (fun γ : ℝ ↦ -Real.log (1 + Real.exp (a * γ))) := by
  refine ⟨convex_univ, fun x _ y _ hxy u v hu hv huv ↦ ?_⟩
  have hax : a * x ≠ a * y := fun h ↦ hxy (mul_left_cancel₀ ha h)
  simpa [smul_eq_mul, mul_add, mul_left_comm, mul_assoc] using
    strictConcaveOn_neg_log_one_add_exp.2 (Set.mem_univ (a * x)) (Set.mem_univ (a * y))
      hax hu hv huv

private lemma hypergraphLogLikelihood_eq_linear_add_null_expanded {V α : Type*}
    [Fintype V] [DecidableEq V] (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) :
    (fun γ ↦ hypergraphLogLikelihood G T γ c I x) =
      (fun γ ↦ ∑ R ∈ candidateEdges V T with R ∈ G.edgeFinset, -(c R.card * I x R) * γ) +
        fun γ ↦ ∑ R ∈ candidateEdges V T,
          ((c R.card * I x R) * γ + -Real.log (1 + Real.exp ((c R.card * I x R) * γ))) := by
  ext γ
  simp only [Pi.add_apply, hypergraphLogLikelihood_def, nullLogLikelihood_def]
  congr 1
  · refine Finset.sum_congr rfl fun R _ ↦ ?_
    rw [logOdds_edgeProb]; ring
  · refine Finset.sum_congr rfl fun R _ ↦ ?_
    rw [log_one_sub_edgeProb, mul_comm γ (c R.card * I x R)]; ring

/-- `γ ↦ hypergraphLogLikelihood G T γ c I x` is concave on all of `ℝ` (and in particular on
`γ > 0`), for arbitrary `G`, `T`, `c`, `I`, and `x`. -/
theorem concaveOn_hypergraphLogLikelihood {V α : Type*} [Fintype V] [DecidableEq V]
    (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) (I : (V → α) → Finset V → ℝ) (x : V → α) :
    ConcaveOn ℝ Set.univ (fun γ ↦ hypergraphLogLikelihood G T γ c I x) := by
  rw [hypergraphLogLikelihood_eq_linear_add_null_expanded]
  refine (concaveOn_univ_sum _ _ fun R _ ↦ concaveOn_linear_mul _).add
    (concaveOn_univ_sum _ _ fun R _ ↦ (concaveOn_linear_mul _).add ?_)
  simpa [Function.comp_def] using
    concaveOn_neg_log_one_add_exp.comp_linearMap (LinearMap.mul ℝ ℝ (c R.card * I x R))

/-- When at least one candidate subset `R ∈ candidateEdges V T` has nonzero weighted incoherence
`c_{|R|} I(x, R) ≠ 0`, `γ ↦ hypergraphLogLikelihood G T γ c I x` is strictly concave on `ℝ`. -/
theorem strictConcaveOn_hypergraphLogLikelihood {V α : Type*} [Fintype V] [DecidableEq V]
    (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) (I : (V → α) → Finset V → ℝ) (x : V → α)
    (hne : ∃ R ∈ candidateEdges V T, c R.card * I x R ≠ 0) :
    StrictConcaveOn ℝ Set.univ (fun γ ↦ hypergraphLogLikelihood G T γ c I x) := by
  rw [hypergraphLogLikelihood_eq_linear_add_null_expanded]
  refine (concaveOn_univ_sum _ _ fun R _ ↦ concaveOn_linear_mul _).add_strictConcaveOn
    (strictConcaveOn_univ_sum _ _ (fun R _ ↦ (concaveOn_linear_mul _).add ?_) ?_)
  · simpa [Function.comp_def] using
      concaveOn_neg_log_one_add_exp.comp_linearMap (LinearMap.mul ℝ ℝ (c R.card * I x R))
  · obtain ⟨R₀, hR₀, ha₀⟩ := hne
    exact ⟨R₀, hR₀, (concaveOn_linear_mul _).add_strictConcaveOn
      (strictConcaveOn_neg_log_one_add_exp_mul ha₀)⟩

/-- Any stationary point `γ₀` of `γ ↦ hypergraphLogLikelihood G T γ c I x` is a global
maximizer over `ℝ`. -/
theorem isMaxOn_hypergraphLogLikelihood_of_hasDerivAt_zero {V α : Type*} [Fintype V]
    [DecidableEq V] (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) {γ₀ : ℝ}
    (hderiv : HasDerivAt (fun γ' ↦ hypergraphLogLikelihood G T γ' c I x) 0 γ₀) :
    IsMaxOn (fun γ' ↦ hypergraphLogLikelihood G T γ' c I x) Set.univ γ₀ := by
  have hconc := concaveOn_hypergraphLogLikelihood G T c I x
  intro γ _
  change hypergraphLogLikelihood G T γ c I x ≤ hypergraphLogLikelihood G T γ₀ c I x
  rcases lt_trichotomy γ γ₀ with hlt | rfl | hgt
  · have hsl := hconc.le_slope_of_hasDerivAt (Set.mem_univ γ) (Set.mem_univ γ₀) hlt hderiv
    rw [slope_def_field, div_nonneg_iff] at hsl
    rcases hsl with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith
  · exact le_rfl
  · have hsl := hconc.slope_le_of_hasDerivAt (Set.mem_univ γ₀) (Set.mem_univ γ) hgt hderiv
    rw [slope_def_field, div_nonpos_iff] at hsl
    rcases hsl with ⟨_, hden⟩ | ⟨hnum, _⟩
    · linarith
    · linarith

/-- Under the strict-concavity condition `∃ R ∈ candidateEdges V T, c R.card * I x R ≠ 0`,
`γ ↦ hypergraphLogLikelihood G T γ c I x` has at most one critical point on `ℝ`. -/
theorem eq_of_hasDerivAt_zero {V α : Type*} [Fintype V] [DecidableEq V]
    (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α)
    (hne : ∃ R ∈ candidateEdges V T, c R.card * I x R ≠ 0) {γ₁ γ₂ : ℝ}
    (h₁ : HasDerivAt (fun γ' ↦ hypergraphLogLikelihood G T γ' c I x) 0 γ₁)
    (h₂ : HasDerivAt (fun γ' ↦ hypergraphLogLikelihood G T γ' c I x) 0 γ₂) :
    γ₁ = γ₂ := by
  by_contra hneγ
  have hstrict := strictConcaveOn_hypergraphLogLikelihood G T c I x hne
  have hmax₁ := isMaxOn_hypergraphLogLikelihood_of_hasDerivAt_zero G T c I x h₁
  have hmax₂ := isMaxOn_hypergraphLogLikelihood_of_hasDerivAt_zero G T c I x h₂
  have heq : hypergraphLogLikelihood G T γ₁ c I x = hypergraphLogLikelihood G T γ₂ c I x :=
    le_antisymm (hmax₂ (Set.mem_univ γ₁)) (hmax₁ (Set.mem_univ γ₂))
  have hmid := hstrict.2 (Set.mem_univ γ₁) (Set.mem_univ γ₂) hneγ
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle : hypergraphLogLikelihood G T ((1 / 2 : ℝ) • γ₁ + (1 / 2 : ℝ) • γ₂) c I x ≤
      hypergraphLogLikelihood G T γ₁ c I x := hmax₁ (Set.mem_univ _)
  simp only [smul_eq_mul] at hmid hle
  linarith

private lemma edgeProb_zero_decay {V α : Type*} (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) (R : Finset V) :
    edgeProb 0 c I x R = 1 / 2 := by
  rw [edgeProb_def]
  norm_num

private lemma mul_edgeProb_le_one_div {V α : Type*} {γ : ℝ} (hγ : 0 < γ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) (R : Finset V) :
    c R.card * I x R * edgeProb γ c I x R ≤ 1 / γ := by
  set a : ℝ := c R.card * I x R
  rw [edgeProb_def, show γ * c R.card * I x R = γ * a by ring, ← div_eq_mul_inv]
  have hpos : 0 < 1 + Real.exp (γ * a) := by positivity
  rw [div_le_div_iff₀ hpos hγ]
  have hexp := Real.add_one_le_exp (γ * a)
  linarith

/-- Under `HasEdgeCardRange G T`, if the observed `totalIncoherence` is strictly positive and
strictly less than the expected weighted incoherence at `γ = 0` (where `edgeProb 0 = 1 / 2`), then
there exists a unique positive stationary point `γ₀ > 0` of
`γ ↦ hypergraphLogLikelihood G T γ c I x` (which therefore attains `maxLogLikelihood`). -/
theorem exists_pos_hasDerivAt_hypergraphLogLikelihood_zero {V α : Type*} [Fintype V]
    [DecidableEq V] {G : Hypergraph V} {T : ℕ} (hT : HasEdgeCardRange G T) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α)
    (hE_pos : 0 < totalIncoherence G T c I x)
    (hlt : totalIncoherence G T c I x < (1 / 2 : ℝ) * ∑ R ∈ candidateEdges V T, c R.card * I x R) :
    ∃! γ₀ : ℝ, 0 < γ₀ ∧ HasDerivAt (fun γ' ↦ hypergraphLogLikelihood G T γ' c I x) 0 γ₀ := by
  let g : ℝ → ℝ := fun γ ↦
    -totalIncoherence G T c I x +
      ∑ R ∈ candidateEdges V T, c R.card * I x R * edgeProb γ c I x R
  have hderiv : ∀ γ, HasDerivAt (fun γ' ↦ hypergraphLogLikelihood G T γ' c I x) (g γ) γ :=
    fun γ ↦ hasDerivAt_hypergraphLogLikelihood hT γ c I x
  have hcont : Continuous g := by
    dsimp only [g]
    simp_rw [edgeProb_def]
    fun_prop (disch := intro γ; positivity)
  have hg0 : 0 < g 0 := by
    have hsum : ∑ R ∈ candidateEdges V T, c R.card * I x R * edgeProb 0 c I x R =
        (1 / 2 : ℝ) * ∑ R ∈ candidateEdges V T, c R.card * I x R := by
      simp_rw [edgeProb_zero_decay, ← Finset.sum_mul, mul_comm _ (1 / 2 : ℝ)]
    change 0 < -totalIncoherence G T c I x +
      ∑ R ∈ candidateEdges V T, c R.card * I x R * edgeProb 0 c I x R
    linarith
  set N : ℝ := ((candidateEdges V T).card : ℝ)
  set B : ℝ := (N + 1) / totalIncoherence G T c I x
  have hN_nonneg : 0 ≤ N := Nat.cast_nonneg _
  have hB_pos : 0 < B := div_pos (by linarith) hE_pos
  have hgB : g B < 0 := by
    have hsum_le : ∑ R ∈ candidateEdges V T, c R.card * I x R * edgeProb B c I x R ≤ N / B := by
      calc
        ∑ R ∈ candidateEdges V T, c R.card * I x R * edgeProb B c I x R
          ≤ ∑ _R ∈ candidateEdges V T, (1 / B) :=
            Finset.sum_le_sum fun R _ ↦ mul_edgeProb_le_one_div hB_pos c I x R
        _ = N / B := by simp [N, div_eq_mul_inv]
    have hNB : N / B < totalIncoherence G T c I x := by
      rw [div_lt_iff₀ hB_pos]
      have hmul : totalIncoherence G T c I x * B = N + 1 := by
        dsimp [B]
        exact mul_div_cancel₀ _ hE_pos.ne'
      linarith
    change -totalIncoherence G T c I x +
      ∑ R ∈ candidateEdges V T, c R.card * I x R * edgeProb B c I x R < 0
    linarith
  have hmem : (0 : ℝ) ∈ Set.Ioo (g B) (g 0) := ⟨hgB, hg0⟩
  obtain ⟨γ₀, hγ₀_mem, hγ₀_eq⟩ :=
    intermediate_value_Ioo' hB_pos.le hcont.continuousOn hmem
  have hγ₀_deriv : HasDerivAt (fun γ' ↦ hypergraphLogLikelihood G T γ' c I x) 0 γ₀ := by
    simpa [hγ₀_eq] using hderiv γ₀
  have hne : ∃ R ∈ candidateEdges V T, c R.card * I x R ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : totalIncoherence G T c I x = 0 := by
      rw [totalIncoherence_def]
      refine Finset.sum_eq_zero fun R hR ↦ ?_
      have hR0 := hall R hR
      calc
        c R.card * edgeIndicator G R * I x R = (c R.card * I x R) * edgeIndicator G R := by ring
        _ = 0 := by rw [hR0, zero_mul]
    linarith
  refine ⟨γ₀, ⟨hγ₀_mem.1, hγ₀_deriv⟩, fun γ₁ ⟨_, hγ₁_deriv⟩ ↦ ?_⟩
  exact eq_of_hasDerivAt_zero G T c I x hne hγ₁_deriv hγ₀_deriv

end LogLikelihoodCalculus

/-! ### 2. Profile Maximum Log-Likelihood over `γ > 0` -/

section MaxLogLikelihood

variable {V α : Type*} [Fintype V] [DecidableEq V]

/-- Profile maximum hypergraph log-likelihood over `γ > 0`:
`\sup_{\gamma > 0} \ln L(G \mid \mathbf{x}, \gamma)`. -/
noncomputable def maxLogLikelihood (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) : ℝ :=
  sSup (Set.range fun γ : Set.Ioi (0 : ℝ) ↦ hypergraphLogLikelihood G T γ.1 c I x)

/-- Unfolding lemma for `maxLogLikelihood`. -/
lemma maxLogLikelihood_def (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) :
    maxLogLikelihood G T c I x =
      sSup (Set.range fun γ : Set.Ioi (0 : ℝ) ↦ hypergraphLogLikelihood G T γ.1 c I x) := by
  unfold maxLogLikelihood; rfl

/-- The set of hypergraph log-likelihood values over `γ > 0` is bounded above (by `0`). -/
theorem bddAbove_range_hypergraphLogLikelihood (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) :
    BddAbove (Set.range fun γ : Set.Ioi (0 : ℝ) ↦ hypergraphLogLikelihood G T γ.1 c I x) :=
  ⟨0, by rintro _ ⟨γ, rfl⟩; exact hypergraphLogLikelihood_nonpos G T γ.1 c I x⟩

/-- For every `γ > 0`, `hypergraphLogLikelihood G T γ c I x ≤ maxLogLikelihood G T c I x`. -/
theorem hypergraphLogLikelihood_le_maxLogLikelihood (G : Hypergraph V) (T : ℕ) {γ : ℝ}
    (hγ : 0 < γ) (c : ℕ → ℝ) (I : (V → α) → Finset V → ℝ) (x : V → α) :
    hypergraphLogLikelihood G T γ c I x ≤ maxLogLikelihood G T c I x := by
  rw [maxLogLikelihood_def]
  exact le_csSup (bddAbove_range_hypergraphLogLikelihood G T c I x) ⟨⟨γ, hγ⟩, rfl⟩

/-- `maxLogLikelihood G T c I x` is non-positive. -/
theorem maxLogLikelihood_nonpos (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) :
    maxLogLikelihood G T c I x ≤ 0 := by
  rw [maxLogLikelihood_def]
  refine csSup_le ⟨hypergraphLogLikelihood G T 1 c I x, ⟨⟨1, zero_lt_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨γ, rfl⟩
  exact hypergraphLogLikelihood_nonpos G T γ.1 c I x

/-- Any positive stationary point `γ₀ > 0` of `γ ↦ hypergraphLogLikelihood G T γ c I x` attains
`maxLogLikelihood G T c I x`. -/
theorem maxLogLikelihood_eq_of_hasDerivAt_zero (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hderiv : HasDerivAt (fun γ' ↦ hypergraphLogLikelihood G T γ' c I x) 0 γ₀) :
    maxLogLikelihood G T c I x = hypergraphLogLikelihood G T γ₀ c I x := by
  refine le_antisymm ?_ (hypergraphLogLikelihood_le_maxLogLikelihood G T hγ₀ c I x)
  rw [maxLogLikelihood_def]
  refine csSup_le ⟨hypergraphLogLikelihood G T 1 c I x, ⟨⟨1, zero_lt_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨γ, rfl⟩
  exact isMaxOn_hypergraphLogLikelihood_of_hasDerivAt_zero G T c I x hderiv (Set.mem_univ γ.1)

/-- Scaling the hyperedge weights `c` by `s : ℝ` shifts `s` into the decay parameter `γ`. -/
theorem hypergraphLogLikelihood_smul_weights (G : Hypergraph V) (T : ℕ) (γ s : ℝ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) :
    hypergraphLogLikelihood G T γ (fun t ↦ s * c t) I x =
      hypergraphLogLikelihood G T (γ * s) c I x := by
  have hedge : ∀ R : Finset V, edgeProb γ (fun t ↦ s * c t) I x R = edgeProb (γ * s) c I x R :=
    fun R ↦ by simp only [edgeProb_def]; ring_nf
  simp only [hypergraphLogLikelihood_def, nullLogLikelihood_def, hedge]

/-- Scaling all hyperedge weights `c` by a positive constant `α > 0` leaves
`maxLogLikelihood G T c I x` unchanged (rescaling `γ ↦ γ / α`). -/
theorem maxLogLikelihood_smul_weights {β : Type*}
    (G : Hypergraph V) (T : ℕ) {α : ℝ} (hα : 0 < α) (c : ℕ → ℝ)
    (I : (V → β) → Finset V → ℝ) (x : V → β) :
    maxLogLikelihood G T (fun t ↦ α * c t) I x = maxLogLikelihood G T c I x := by
  rw [maxLogLikelihood_def, maxLogLikelihood_def]
  congr 1
  ext y
  simp only [Set.mem_range, Subtype.exists, Set.mem_Ioi]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨γ * α, mul_pos hγ hα, (hypergraphLogLikelihood_smul_weights G T γ α c I x).symm⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨γ / α, div_pos hγ hα, by
      rw [hypergraphLogLikelihood_smul_weights, div_mul_cancel₀ _ hα.ne']⟩

/-- Profile maximum hypergraph likelihood over `γ > 0`:
`\sup_{\gamma > 0} L(G \mid \mathbf{x}, \gamma)` (`Algorithm 3`). -/
noncomputable def maxLikelihood (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) : ℝ :=
  sSup (Set.range fun γ : Set.Ioi (0 : ℝ) ↦ hypergraphLikelihood G T γ.1 c I x)

/-- Unfolding lemma for `maxLikelihood`. -/
lemma maxLikelihood_def (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) :
    maxLikelihood G T c I x =
      sSup (Set.range fun γ : Set.Ioi (0 : ℝ) ↦ hypergraphLikelihood G T γ.1 c I x) := by
  unfold maxLikelihood; rfl

/-- The profile maximum hypergraph likelihood equals the exponential of the profile maximum
log-likelihood: `maxLikelihood G T c I x = Real.exp (maxLogLikelihood G T c I x)`. -/
theorem maxLikelihood_eq_exp_maxLogLikelihood (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (I : (V → α) → Finset V → ℝ) (x : V → α) :
    maxLikelihood G T c I x = Real.exp (maxLogLikelihood G T c I x) := by
  rw [maxLikelihood_def, maxLogLikelihood_def]
  have hne : (Set.range fun γ : Set.Ioi (0 : ℝ) ↦
      hypergraphLogLikelihood G T γ.1 c I x).Nonempty :=
    ⟨hypergraphLogLikelihood G T 1 c I x, ⟨1, zero_lt_one⟩, rfl⟩
  have hbdd := bddAbove_range_hypergraphLogLikelihood G T c I x
  have hmap := Real.exp_monotone.map_csSup_of_continuousAt
    Real.continuous_exp.continuousAt hne hbdd
  rw [hmap]
  congr 1
  ext y
  simp only [Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨γ, rfl⟩
    refine ⟨hypergraphLogLikelihood G T γ.1 c I x, ⟨γ, rfl⟩, ?_⟩
    rw [← real_log_hypergraphLikelihood, Real.exp_log (hypergraphLikelihood_pos G T γ.1 c I x)]
  · rintro ⟨_, ⟨γ, rfl⟩, rfl⟩
    refine ⟨γ, ?_⟩
    rw [← real_log_hypergraphLikelihood, Real.exp_log (hypergraphLikelihood_pos G T γ.1 c I x)]

/-- Congruence of `maxLogLikelihood` under embeddings with identical incoherence values on
`candidateEdges V T`. -/
theorem maxLogLikelihood_congr_incoherence {β₁ β₂ : Type*}
    (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    {I₁ : (V → β₁) → Finset V → ℝ} {I₂ : (V → β₂) → Finset V → ℝ}
    {x₁ : V → β₁} {x₂ : V → β₂} (hI : ∀ R ∈ candidateEdges V T, I₁ x₁ R = I₂ x₂ R) :
    maxLogLikelihood G T c I₁ x₁ = maxLogLikelihood G T c I₂ x₂ := by
  have hlog : ∀ γ : ℝ, hypergraphLogLikelihood G T γ c I₁ x₁ =
      hypergraphLogLikelihood G T γ c I₂ x₂ := fun γ ↦ by
    have hedge : ∀ R ∈ candidateEdges V T, edgeProb γ c I₁ x₁ R = edgeProb γ c I₂ x₂ R :=
      fun R hR ↦ by simp only [edgeProb_def, hI R hR]
    simp only [hypergraphLogLikelihood_def, nullLogLikelihood_def]
    congr 1
    · refine Finset.sum_congr rfl fun R hR ↦ ?_
      rw [hedge R (Finset.mem_filter.mp hR).1]
    · refine Finset.sum_congr rfl fun R hR ↦ ?_
      rw [hedge R hR]
  simp only [maxLogLikelihood_def, hlog]

/-- Under `HasEdgeCardRange G T`, smaller total incoherence on `permConstraintSet ν` implies
larger or equal profile maximum log-likelihood over `γ > 0`. -/
theorem totalIncoherence_le_imp_maxLogLikelihood_ge {G : Hypergraph V} {T : ℕ}
    (hT : HasEdgeCardRange G T) (c : ℕ → ℝ) {I : (V → α) → Finset V → ℝ} {ν x₁ x₂ : V → α}
    (hI : ∀ (σ : Equiv.Perm V) (R : Finset V), I (ν ∘ σ) R = I ν (R.map σ.toEmbedding))
    (hx₁ : x₁ ∈ permConstraintSet ν) (hx₂ : x₂ ∈ permConstraintSet ν)
    (hle : totalIncoherence G T c I x₁ ≤ totalIncoherence G T c I x₂) :
    maxLogLikelihood G T c I x₂ ≤ maxLogLikelihood G T c I x₁ := by
  rw [maxLogLikelihood_def, maxLogLikelihood_def]
  refine csSup_le ⟨hypergraphLogLikelihood G T 1 c I x₂, ⟨⟨1, zero_lt_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨⟨γ, hγ⟩, rfl⟩
  exact le_csSup_of_le (bddAbove_range_hypergraphLogLikelihood G T c I x₁)
    ⟨⟨γ, hγ⟩, rfl⟩ ((totalIncoherence_le_iff_logLikelihood_ge hT hγ c hI hx₁ hx₂).mp hle)

end MaxLogLikelihood

/-! ### 3. Algorithm 3: Model Comparison -/

section Algorithm3

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Maximum log-likelihood over `γ > 0` of the 1D linear spectral embedding model
(`Algorithm 3`, ). -/
noncomputable def linearModelMaxLogLikelihood (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (hcard : 2 ≤ Fintype.card V) : ℝ :=
  maxLogLikelihood G T c linearIncoherence (linearSpectralEmbedding G T c hcard)

/-- Unfolding lemma for `linearModelMaxLogLikelihood`. -/
lemma linearModelMaxLogLikelihood_def (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (hcard : 2 ≤ Fintype.card V) :
    linearModelMaxLogLikelihood G T c hcard =
      maxLogLikelihood G T c linearIncoherence (linearSpectralEmbedding G T c hcard) := by
  unfold linearModelMaxLogLikelihood; rfl

/-- Maximum log-likelihood over `γ > 0` of the 1D periodic spectral embedding model
(`Algorithm 3`, ). -/
noncomputable def periodicModelMaxLogLikelihood (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (h3 : 3 ≤ Fintype.card V) : ℝ :=
  maxLogLikelihood G T c periodicIncoherence (periodicSpectralEmbedding G T c h3)

/-- Unfolding lemma for `periodicModelMaxLogLikelihood`. -/
lemma periodicModelMaxLogLikelihood_def (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (h3 : 3 ≤ Fintype.card V) :
    periodicModelMaxLogLikelihood G T c h3 =
      maxLogLikelihood G T c periodicIncoherence (periodicSpectralEmbedding G T c h3) := by
  unfold periodicModelMaxLogLikelihood; rfl

/-- Model comparison predicate (`Algorithm 3`, ): the linear
spectral embedding model achieves strictly greater maximum log-likelihood over `γ > 0` than the
periodic spectral embedding model. -/
def prefersLinearModel (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) (h3 : 3 ≤ Fintype.card V) : Prop :=
  periodicModelMaxLogLikelihood G T c h3 <
    linearModelMaxLogLikelihood G T c (Nat.le_of_succ_le h3)

/-- Unfolding lemma for `prefersLinearModel`. -/
lemma prefersLinearModel_def (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) (h3 : 3 ≤ Fintype.card V) :
    prefersLinearModel G T c h3 ↔
      periodicModelMaxLogLikelihood G T c h3 <
        linearModelMaxLogLikelihood G T c (Nat.le_of_succ_le h3) := by
  unfold prefersLinearModel; rfl

/-- Symmetric model comparison predicate (`Algorithm 3`, ): the
periodic spectral embedding model achieves strictly greater maximum log-likelihood over `γ > 0`
than the linear spectral embedding model. -/
def prefersPeriodicModel (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) (h3 : 3 ≤ Fintype.card V) :
    Prop :=
  linearModelMaxLogLikelihood G T c (Nat.le_of_succ_le h3) <
    periodicModelMaxLogLikelihood G T c h3

/-- Unfolding lemma for `prefersPeriodicModel`. -/
lemma prefersPeriodicModel_def (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) (h3 : 3 ≤ Fintype.card V) :
    prefersPeriodicModel G T c h3 ↔
      linearModelMaxLogLikelihood G T c (Nat.le_of_succ_le h3) <
        periodicModelMaxLogLikelihood G T c h3 := by
  unfold prefersPeriodicModel; rfl

/-- `linearModelMaxLogLikelihood` is non-positive. -/
theorem linearModelMaxLogLikelihood_nonpos (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (hcard : 2 ≤ Fintype.card V) :
    linearModelMaxLogLikelihood G T c hcard ≤ 0 := by
  rw [linearModelMaxLogLikelihood_def]
  exact maxLogLikelihood_nonpos G T c linearIncoherence (linearSpectralEmbedding G T c hcard)

/-- `periodicModelMaxLogLikelihood` is non-positive. -/
theorem periodicModelMaxLogLikelihood_nonpos (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (h3 : 3 ≤ Fintype.card V) :
    periodicModelMaxLogLikelihood G T c h3 ≤ 0 := by
  rw [periodicModelMaxLogLikelihood_def]
  exact maxLogLikelihood_nonpos G T c periodicIncoherence (periodicSpectralEmbedding G T c h3)

/-- For every `γ > 0`, the linear spectral embedding log-likelihood is bounded above by
`linearModelMaxLogLikelihood`. -/
theorem hypergraphLogLikelihood_linearSpectralEmbedding_le (G : Hypergraph V) (T : ℕ)
    {γ : ℝ} (hγ : 0 < γ) (c : ℕ → ℝ) (hcard : 2 ≤ Fintype.card V) :
    hypergraphLogLikelihood G T γ c linearIncoherence (linearSpectralEmbedding G T c hcard) ≤
      linearModelMaxLogLikelihood G T c hcard := by
  rw [linearModelMaxLogLikelihood_def]
  exact hypergraphLogLikelihood_le_maxLogLikelihood G T hγ c linearIncoherence
    (linearSpectralEmbedding G T c hcard)

/-- For every `γ > 0`, the periodic spectral embedding log-likelihood is bounded above by
`periodicModelMaxLogLikelihood`. -/
theorem hypergraphLogLikelihood_periodicSpectralEmbedding_le (G : Hypergraph V) (T : ℕ)
    {γ : ℝ} (hγ : 0 < γ) (c : ℕ → ℝ) (h3 : 3 ≤ Fintype.card V) :
    hypergraphLogLikelihood G T γ c periodicIncoherence (periodicSpectralEmbedding G T c h3) ≤
      periodicModelMaxLogLikelihood G T c h3 := by
  rw [periodicModelMaxLogLikelihood_def]
  exact hypergraphLogLikelihood_le_maxLogLikelihood G T hγ c periodicIncoherence
    (periodicSpectralEmbedding G T c h3)

/-- If for some `γ > 0` the linear spectral embedding achieves strictly higher log-likelihood than
`periodicModelMaxLogLikelihood`, then `prefersLinearModel` holds. -/
theorem prefersLinearModel_of_periodicMax_lt_logLikelihood (G : Hypergraph V) (T : ℕ)
    {γ : ℝ} (hγ : 0 < γ) (c : ℕ → ℝ) (h3 : 3 ≤ Fintype.card V)
    (hlt : periodicModelMaxLogLikelihood G T c h3 <
      hypergraphLogLikelihood G T γ c linearIncoherence
        (linearSpectralEmbedding G T c (Nat.le_of_succ_le h3))) :
    prefersLinearModel G T c h3 :=
  lt_of_lt_of_le hlt (hypergraphLogLikelihood_linearSpectralEmbedding_le G T hγ c _)

/-- If for some `γ > 0` the periodic spectral embedding achieves strictly higher log-likelihood than
`linearModelMaxLogLikelihood`, then `prefersPeriodicModel` holds. -/
theorem prefersPeriodicModel_of_linearMax_lt_logLikelihood (G : Hypergraph V) (T : ℕ)
    {γ : ℝ} (hγ : 0 < γ) (c : ℕ → ℝ) (h3 : 3 ≤ Fintype.card V)
    (hlt : linearModelMaxLogLikelihood G T c (Nat.le_of_succ_le h3) <
      hypergraphLogLikelihood G T γ c periodicIncoherence
        (periodicSpectralEmbedding G T c h3)) :
    prefersPeriodicModel G T c h3 :=
  lt_of_lt_of_le hlt (hypergraphLogLikelihood_periodicSpectralEmbedding_le G T hγ c h3)

/-- `prefersLinearModel` and `prefersPeriodicModel` are mutually exclusive. -/
theorem not_prefersLinearModel_and_prefersPeriodicModel (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (h3 : 3 ≤ Fintype.card V) :
    ¬ (prefersLinearModel G T c h3 ∧ prefersPeriodicModel G T c h3) := by
  rw [prefersLinearModel_def, prefersPeriodicModel_def]
  rintro ⟨h1, h2⟩
  exact lt_asymm h1 h2

/-- Trichotomy for Algorithm 3: either the linear model is
preferred, the periodic model is preferred, or the two profile maximum log-likelihoods tie. -/
theorem prefersLinearModel_or_prefersPeriodicModel_or_eq (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (h3 : 3 ≤ Fintype.card V) :
    prefersLinearModel G T c h3 ∨ prefersPeriodicModel G T c h3 ∨
      linearModelMaxLogLikelihood G T c (Nat.le_of_succ_le h3) =
        periodicModelMaxLogLikelihood G T c h3 := by
  rw [prefersLinearModel_def, prefersPeriodicModel_def]
  rcases lt_trichotomy (periodicModelMaxLogLikelihood G T c h3)
    (linearModelMaxLogLikelihood G T c (Nat.le_of_succ_le h3)) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h.symm)
  · exact Or.inr (Or.inl h)

/-- `prefersLinearModel` is equivalent to strict comparison of the profile maximum likelihoods
`maxLikelihood` over `γ > 0`. -/
theorem prefersLinearModel_iff_maxLikelihood (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (h3 : 3 ≤ Fintype.card V) :
    prefersLinearModel G T c h3 ↔
      maxLikelihood G T c periodicIncoherence (periodicSpectralEmbedding G T c h3) <
        maxLikelihood G T c linearIncoherence
          (linearSpectralEmbedding G T c (Nat.le_of_succ_le h3)) := by
  rw [prefersLinearModel_def, periodicModelMaxLogLikelihood_def, linearModelMaxLogLikelihood_def,
    maxLikelihood_eq_exp_maxLogLikelihood, maxLikelihood_eq_exp_maxLogLikelihood, Real.exp_lt_exp]

/-- `prefersPeriodicModel` is equivalent to strict comparison of the profile maximum likelihoods
`maxLikelihood` over `γ > 0`. -/
theorem prefersPeriodicModel_iff_maxLikelihood (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (h3 : 3 ≤ Fintype.card V) :
    prefersPeriodicModel G T c h3 ↔
      maxLikelihood G T c linearIncoherence
          (linearSpectralEmbedding G T c (Nat.le_of_succ_le h3)) <
        maxLikelihood G T c periodicIncoherence (periodicSpectralEmbedding G T c h3) := by
  rw [prefersPeriodicModel_def, linearModelMaxLogLikelihood_def, periodicModelMaxLogLikelihood_def,
    maxLikelihood_eq_exp_maxLogLikelihood, maxLikelihood_eq_exp_maxLogLikelihood, Real.exp_lt_exp]

/-- Under `SpectralConnectedAssump G T c`, scaling hyperedge weights `c` by `α > 0` leaves
`linearModelMaxLogLikelihood G T c hassump.two_le_card` invariant. -/
theorem linearModelMaxLogLikelihood_smul_weights {G : Hypergraph V} {T : ℕ} {c : ℕ → ℝ}
    (hassump : SpectralConnectedAssump G T c) {α : ℝ} (hα : 0 < α) :
    linearModelMaxLogLikelihood G T (fun t ↦ α * c t) hassump.two_le_card =
      linearModelMaxLogLikelihood G T c hassump.two_le_card := by
  rw [linearModelMaxLogLikelihood_def, linearModelMaxLogLikelihood_def]
  rcases linearSpectralEmbedding_smul_weights hassump hα with heq | hneg
  · rw [heq, maxLogLikelihood_smul_weights G T hα c]
  · rw [hneg]
    calc
      maxLogLikelihood G T (fun t ↦ α * c t) linearIncoherence
          (-linearSpectralEmbedding G T c hassump.two_le_card)
        = maxLogLikelihood G T (fun t ↦ α * c t) linearIncoherence
            (linearSpectralEmbedding G T c hassump.two_le_card) :=
          maxLogLikelihood_congr_incoherence G T (fun t ↦ α * c t)
            fun R _ ↦ linearIncoherence_neg _ R
      _ = maxLogLikelihood G T c linearIncoherence
            (linearSpectralEmbedding G T c hassump.two_le_card) :=
          maxLogLikelihood_smul_weights G T hα c linearIncoherence _

/-- Under `SpectralConnectedAssump G T c`, simplicity of `λ₃`, and non-vanishing of
`v^{[2]}_i + i v^{[3]}_i`, scaling hyperedge weights `c` by `α > 0` leaves
`periodicModelMaxLogLikelihood G T c h3` invariant. -/
theorem periodicModelMaxLogLikelihood_smul_weights {G : Hypergraph V} {T : ℕ} {c : ℕ → ℝ}
    (hassump : SpectralConnectedAssump G T c) (h3 : 3 ≤ Fintype.card V)
    (h3_simple : ∀ h4 : 4 ≤ Fintype.card V,
      (isHermitian_hypergraphLaplacian G T c).eigenvaluesInc ⟨2, h3⟩ <
        (isHermitian_hypergraphLaplacian G T c).eigenvaluesInc ⟨3, h4⟩)
    (hnz : ∀ i : V,
      (fiedlerVector G T c (Nat.le_of_succ_le h3) i : ℂ) +
        (thirdEigenvector G T c h3 i : ℂ) * Complex.I ≠ 0)
    {α : ℝ} (hα : 0 < α) :
    periodicModelMaxLogLikelihood G T (fun t ↦ α * c t) h3 =
      periodicModelMaxLogLikelihood G T c h3 := by
  rw [periodicModelMaxLogLikelihood_def, periodicModelMaxLogLikelihood_def]
  rw [maxLogLikelihood_congr_incoherence G T (fun t ↦ α * c t)
    fun R _ ↦ periodicIncoherence_periodicSpectralEmbedding_smul_weights
      hassump h3 h3_simple hα hnz R]
  exact maxLogLikelihood_smul_weights G T hα c periodicIncoherence _

end Algorithm3

end Papers.arxiv_2207_13895
