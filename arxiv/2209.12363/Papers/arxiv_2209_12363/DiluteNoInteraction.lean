module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram de Piro, "Equilibria in
   Electrochemistry and Maximal Rates of Reaction", arXiv:2209.12363,
   https://arxiv.org/abs/2209.12363. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Papers.arxiv_2209_12363.Defs
public import Papers.arxiv_2209_12363.IdealThermo
public import Papers.arxiv_2209_12363.Paths
public import Papers.arxiv_2209_12363.IdealErrorAndRates
public import Papers.arxiv_2209_12363.DiluteSolutions

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dilute Solutions with No Solvent Interaction (Henry/Raoult Case)

Formalization of Section `\label{nointeraction}` (`main.tex` lines 2869–3098) of Tristram de
Piro, *Equilibria in Electrochemistry and Maximal Rates of Reaction* (`arXiv:2209.12363`) under
standard Lean axioms: fixed-solvent dynamic equilibrium paths, unapproximated ideal relations,
and Henry/Raoult $\varepsilon(T)$
results for $W$ (`\label{henrys5nointeraction}`–`\label{henrys9nointeraction}`), together with
shared fixed-solvent two-variable and maximal-rate helpers.
-/

@[expose] public section

namespace Papers.arxiv_2209_12363

open Filter MeasureTheory Set
open Real (exp log cos sin sqrt)
open Function (uncurry)
open scoped Topology

-- ## Section 1: Fixed-Solvent Paths (\label{henrys2nointeraction}–\label{henrys2})

section FixedSolventPaths
variable {ι : Type*}

private lemma derivWithin_const_Icc {g : ℝ → ℝ} {c : ℝ}
    (hconst : ∀ s ∈ Icc (0 : ℝ) 1, g s = c) (t) (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin g (Icc 0 1) t = 0 := by rw [derivWithin_congr hconst (hconst t ht)]; exact
      (hasDerivWithinAt_const t (Icc 0 1) c).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

private lemma isOpen_pos_ray [Finite ι] (m₀ ν : ι → ℝ) :
    IsOpen {x : ℝ | ∀ i, 0 < m₀ i + x * ν i} := by
  rw [show {x : ℝ | ∀ i, 0 < m₀ i + x * ν i} = ⋂ i : ι, {x : ℝ | 0 < m₀ i + x * ν i} by ext; simp]
  exact isOpen_iInter_of_finite fun _ ↦ isOpen_lt continuous_const (by fun_prop)

private lemma convex_pos_ray (m₀ ν : ι → ℝ) : Convex ℝ {x : ℝ | ∀ i, 0 < m₀ i + x * ν i} :=
  fun x hx y hy u v hu hv huv i ↦ by
    rw [show m₀ i + (u • x + v • y) * ν i = u * (m₀ i + x * ν i) + v * (m₀ i + y * ν i) by
      simp only [smul_eq_mul]; linear_combination -(m₀ i) * huv]
    exact (eq_or_lt_of_le hu).elim (fun h ↦ by subst h; simp_all [hy i])
      fun hu0 ↦ add_pos_of_pos_of_nonneg (mul_pos hu0 (hx i)) (mul_nonneg hv (hy i).le)

private lemma strictMonoOn_pos_deriv {S : Set ℝ} (hS : Convex ℝ S) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ S, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ S, 0 < f' x) : StrictMonoOn f S :=
  fun _ ha _ hb hab ↦ by
    have hIcc := hS.ordConnected.out ha hb
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hab (fun x hx ↦
      (hf x (hIcc hx)).continuousAt.continuousWithinAt) fun x hx ↦ hf x
      (hIcc (Ioo_subset_Icc_self hx))
    have hcp := hpos c (hIcc (Ioo_subset_Icc_self hc))
    rw [hslope, lt_div_iff₀ (sub_pos.mpr hab)] at hcp; linarith

private lemma log_activityQuotient_solvent [Fintype ι] {n₀ : ℝ} (hn₀ : 0 < n₀)
    {n : ι → ℝ} (hn : ∀ i, 0 < n i) (ν : ι → ℝ) : log (activityQuotient (solventMoleFraction n₀ n)
      ν) = (∑ i : ι, ν i * log (n i)) - (∑ i : ι, ν i) * log (n₀ + ∑ i : ι, n i) := by
  rw [log_activityQuotient (solventMoleFraction_pos hn₀ hn) ν]
  have hN : n₀ + ∑ i : ι, n i ≠ 0 :=
    (add_pos_of_pos_of_nonneg hn₀ (Finset.sum_nonneg fun j _ ↦ (hn j).le)).ne'
  have ht (i) := Real.log_div (hn i).ne' hN
  simp_rw [solventMoleFraction_def, moleCount_def, ht, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul]

/-- Unconditional Cauchy–Schwarz strict positivity for fixed solvent $n_0 > 0$ and $\nu \neq 0$. -/
theorem noInteraction_sum_sq_div_sub_sq_sum_div_pos [Fintype ι] {n₀ : ℝ} (hn₀ : 0 < n₀)
    {n : ι → ℝ} (hn : ∀ i, 0 < n i) {ν : ι → ℝ} (hν : ν ≠ 0) :
    0 < (∑ i : ι, ν i ^ 2 / n i) - (∑ i : ι, ν i) ^ 2 / (n₀ + ∑ i : ι, n i) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hν; have : Nonempty ι := ⟨i₀⟩
  have hsum_pos : 0 < ∑ i : ι, n i := Finset.sum_pos (fun i _ ↦ hn i) Finset.univ_nonempty
  by_cases hlam : ∑ i : ι, ν i = 0
  · rw [hlam, zero_pow two_ne_zero, zero_div, sub_zero]
    exact lt_of_lt_of_le (div_pos (sq_pos_of_ne_zero hi₀) (hn i₀))
      (Finset.single_le_sum (fun i _ ↦ div_nonneg (sq_nonneg _) (hn i).le) (Finset.mem_univ i₀))
  · have hlt : (∑ i : ι, ν i) ^ 2 / (n₀ + ∑ i : ι, n i) < (∑ i : ι, ν i) ^ 2 / (∑ i : ι, n i) :=
      div_lt_div_of_pos_left (sq_pos_of_ne_zero hlam) hsum_pos (by linarith)
    linarith [sum_sq_div_sub_sq_sum_div_nonneg hn ν]

/-- Explicit log-derivative of $W(\xi) = \prod_i x_i(\xi)^{\nu_i}$ at fixed solvent $n_0 > 0$. -/
theorem noInteraction_hasDerivAt_log_W [Fintype ι] {n₀ : ℝ} (hn₀ : 0 < n₀) (m₀ ν : ι → ℝ) {x : ℝ}
    (hpos : ∀ i, 0 < m₀ i + x * ν i) : HasDerivAt (fun t ↦ log (activityQuotient
      (solventMoleFraction n₀ (fun i ↦ m₀ i + t * ν i)) ν)) ((∑ i : ι, ν i ^ 2 / (m₀ i +
        x * ν i)) - (∑ i : ι, ν i) ^ 2 / (n₀ + ∑ i : ι, (m₀ i + x * ν i))) x := by
  by_cases hne : Nonempty ι
  · have hN : n₀ + ∑ i : ι, (m₀ i + x * ν i) ≠ 0 :=
      (add_pos_of_pos_of_nonneg hn₀ (Finset.sum_nonneg fun i _ ↦ (hpos i).le)).ne'
    have hlog_sum : HasDerivAt (fun t ↦ ∑ i : ι, ν i * log (m₀ i + t * ν i)) (∑ i : ι, ν i ^ 2 /
        (m₀ i + x * ν i)) x := HasDerivAt.fun_sum fun i _ ↦ by simpa [sq, mul_div_assoc] using
      ((((hasDerivAt_id x).mul_const (ν i)).const_add (m₀ i)).log (hpos i).ne').const_mul (ν i)
    have hsum : HasDerivAt (fun t ↦ n₀ + ∑ i : ι, (m₀ i + t * ν i)) (∑ i : ι, ν i) x :=
      (HasDerivAt.fun_sum fun i _ ↦ by
        simpa using ((hasDerivAt_id x).mul_const (ν i)).const_add (m₀ i)).const_add n₀
    refine HasDerivAt.congr_of_eventuallyEq ?_ (Filter.Eventually.mono ((isOpen_pos_ray m₀
      ν).mem_nhds hpos) fun t ht ↦ log_activityQuotient_solvent hn₀ ht ν)
    convert hlog_sum.sub ((hsum.log hN).const_mul (∑ i : ι, ν i)) using 1; ring
  · have := not_nonempty_iff.mp hne; simpa [activityQuotient_def] using hasDerivAt_const x 0

/-- Explicit derivative of $W(\xi) = \prod_i x_i(\xi)^{\nu_i}$ at fixed solvent $n_0 > 0$. -/
theorem noInteraction_hasDerivAt_W [Fintype ι] {n₀ : ℝ} (hn₀ : 0 < n₀) (m₀ ν : ι → ℝ) {x : ℝ}
    (hpos : ∀ i, 0 < m₀ i + x * ν i) : HasDerivAt (fun t ↦ activityQuotient (solventMoleFraction n₀
      (fun i ↦ m₀ i + t * ν i)) ν) (activityQuotient (solventMoleFraction n₀ (fun i ↦ m₀ i + x *
      ν i)) ν * ((∑ i : ι, ν i ^ 2 / (m₀ i + x * ν i)) - (∑ i : ι, ν i) ^ 2 / (n₀ + ∑ i : ι,
      (m₀ i + x * ν i)))) x := by
  by_cases hne : Nonempty ι
  · refine HasDerivAt.congr_of_eventuallyEq ?_ (Filter.Eventually.mono ((isOpen_pos_ray m₀
      ν).mem_nhds hpos) fun t ht ↦
        (Real.exp_log (activityQuotient_pos (solventMoleFraction_pos hn₀ ht) ν)).symm)
    have hexp := (noInteraction_hasDerivAt_log_W hn₀ m₀ ν hpos).exp
    rwa [Real.exp_log (activityQuotient_pos (solventMoleFraction_pos hn₀ hpos) ν)] at hexp
  · have := not_nonempty_iff.mp hne; simpa [activityQuotient_def] using hasDerivAt_const x 1

/-- Along a fixed-solvent dynamic equilibrium path, all solute amounts stay constant on `[0, 1]`. -/
theorem IsSolventDynamicEquilibriumPath.const_mole [Fintype ι] {includeSolvent : Bool}
    {ν : ι → ℝ} {Q : ℝ → ℝ → ℝ} {γ : ℝ → ℝ × ℝ × ℝ × (ι → ℝ)}
    (hγ : IsSolventDynamicEquilibriumPath includeSolvent ν Q γ) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, (γ t).2.2.2 i = (γ 0).2.2.2 i := fun t ht i ↦ by
  have hd : DifferentiableOn ℝ (fun s ↦ (γ s).2.2.2 i) (Icc 0 1) := fun s hs ↦
    (differentiableWithinAt_pi.mp (((hγ.1.1 s hs).snd).snd).snd) i
  refine (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero hd (fun s hs ↦ ?_) ht
    (left_mem_Icc.mpr zero_le_one)
  rw [((hd s hs).hasDerivWithinAt).hasFDerivWithinAt.fderivWithin
    (uniqueDiffOn_Icc zero_lt_one s hs), hγ.2 s hs i]; ext; simp

private lemma solvent_quotient_pos [Fintype ι] (includeSolvent : Bool) {n₀ : ℝ} (hn₀ : 0 < n₀)
    {m : ι → ℝ} (hm : ∀ i, 0 < m i) (ν : ι → ℝ) : 0 < (if includeSolvent then
      solventSelfFraction n₀ m else 1) * activityQuotient (solventMoleFraction n₀ m) ν := by
  classical
  have hact : 0 < activityQuotient (solventMoleFraction n₀ m) ν :=
    if hne : Nonempty ι then activityQuotient_pos (solventMoleFraction_pos hn₀ hm) ν
    else by have := not_nonempty_iff.mp hne; simp [activityQuotient_def]
  cases includeSolvent <;> [simpa using hact; exact mul_pos (solventSelfFraction_pos hn₀ hm) hact]

/-- Along a fixed-solvent dynamic eq. path, `(T(t), P(t))` lies in a positive `levelSetC Q f`. -/
theorem IsSolventDynamicEquilibriumPath.exists_levelSetC [Fintype ι] {includeSolvent : Bool}
    {ν : ι → ℝ} {Q : ℝ → ℝ → ℝ} {γ : ℝ → ℝ × ℝ × ℝ × (ι → ℝ)}
    (hγ : IsSolventDynamicEquilibriumPath includeSolvent ν Q γ) :
    ∃ f > 0, ∀ t ∈ Icc (0 : ℝ) 1, ((γ t).1, (γ t).2.1) ∈ levelSetC Q f := by
  have h0 := left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  refine ⟨(if includeSolvent then solventSelfFraction (γ 0).2.2.1 (γ 0).2.2.2 else 1) *
    activityQuotient (solventMoleFraction (γ 0).2.2.1 (γ 0).2.2.2) ν, solvent_quotient_pos
    includeSolvent (hγ.1.2.1 0 h0).2.2.1 (hγ.1.2.1 0 h0).2.2.2 ν, fun t ht ↦ ?_⟩
  rw [mem_levelSetC, hγ.1.2.2.2.2 t ht, hγ.1.2.2.1 t ht,
    show (γ t).2.2.2 = (γ 0).2.2.2 from funext fun i ↦ hγ.const_mole t ht i]

/-- On a fixed-solvent feasible path, `levelSetC Q f` containment iff `dQ/dt = 0` on `[0, 1]`. -/
theorem IsSolventFeasiblePath.mem_levelSetC_iff_derivWithin_Q_eq_zero [Fintype ι]
    {includeSolvent : Bool} {ν : ι → ℝ} {Q : ℝ → ℝ → ℝ} {γ : ℝ → ℝ × ℝ × ℝ × (ι → ℝ)}
    (hγ : IsSolventFeasiblePath includeSolvent ν Q γ) :
    (∃ f > 0, ∀ t ∈ Icc (0 : ℝ) 1, ((γ t).1, (γ t).2.1) ∈ levelSetC Q f) ↔
      ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (fun s ↦ Q (γ s).1 (γ s).2.1) (Icc 0 1) t = 0 := by
  classical
  refine ⟨fun ⟨_, _, hf⟩ ↦ derivWithin_const_Icc fun s hs ↦ mem_levelSetC.mp (hf s hs),
    fun hderiv ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦ (if includeSolvent then solventSelfFraction (γ s).2.2.1
    (γ s).2.2.2 else 1) * activityQuotient (solventMoleFraction (γ s).2.2.1 (γ s).2.2.2) ν
  have hg_diff : DifferentiableOn ℝ g (Icc 0 1) := fun s hs ↦ by
    have hn₀_d := (hγ.1 s hs).snd.snd.fst
    have hden_pos : 0 < (γ s).2.2.1 + moleCount (γ s).2.2.2 := moleCount_def (γ s).2.2.2 ▸
      add_pos_of_pos_of_nonneg (hγ.2.1 s hs).2.2.1
        (Finset.sum_nonneg fun j _ ↦ ((hγ.2.1 s hs).2.2.2 j).le)
    have hden_d : DifferentiableWithinAt ℝ (fun u ↦ (γ u).2.2.1 + moleCount (γ u).2.2.2) (Icc 0 1)
        s := by simp_rw [moleCount_def]; exact hn₀_d.add (DifferentiableWithinAt.fun_sum fun j _ ↦
      (differentiableWithinAt_pi.mp (hγ.1 s hs).snd.snd.snd) j)
    have hself_d : DifferentiableWithinAt ℝ (fun u ↦ if includeSolvent then solventSelfFraction
        (γ u).2.2.1 (γ u).2.2.2 else 1) (Icc 0 1) s := by cases includeSolvent with
      | false => exact differentiableWithinAt_const 1
      | true => simp only [solventSelfFraction_def]; exact hn₀_d.div hden_d hden_pos.ne'
    have hact_d : DifferentiableWithinAt ℝ (fun u ↦ activityQuotient (solventMoleFraction
        (γ u).2.2.1 (γ u).2.2.2) ν) (Icc 0 1) s := if hne : Nonempty ι then by
      refine DifferentiableWithinAt.fun_finsetProd fun i _ ↦ DifferentiableWithinAt.rpow_const ?_
        (Or.inl (solventMoleFraction_pos (hγ.2.1 s hs).2.2.1 (hγ.2.1 s hs).2.2.2 i).ne')
      simp only [solventMoleFraction_def]
      exact ((differentiableWithinAt_pi.mp (hγ.1 s hs).snd.snd.snd) i).div hden_d hden_pos.ne'
    else by
      have := not_nonempty_iff.mp hne; simp [activityQuotient_def, differentiableWithinAt_const]
    exact hself_d.mul hact_d
  have h0 := left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  refine ⟨g 0, solvent_quotient_pos includeSolvent (hγ.2.1 0 h0).2.2.1 (hγ.2.1 0 h0).2.2.2 ν,
    fun t ht ↦ ?_⟩; rw [mem_levelSetC, hγ.2.2.2.2 t ht]
  refine (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero hg_diff (fun s hs ↦ ?_) ht h0
  rw [(hg_diff s hs).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one s
    hs), derivWithin_congr (fun u hu ↦ (hγ.2.2.2.2 u hu).symm) (hγ.2.2.2.2 s hs).symm, hderiv s hs]
  ext; simp

/-- `Lemma \label{henrys2nointeraction}`: unconditional 3-way iff for $W$ with fixed $n_0 > 0$. -/
theorem noInteraction_isDynamicEqPath_iff_W [Fintype ι] {ν : ι → ℝ} {W : ℝ → ℝ → ℝ}
    {γ : ℝ → ℝ × ℝ × ℝ × (ι → ℝ)} (hγ : IsSolventFeasiblePath false ν W γ) :
    (IsSolventDynamicEquilibriumPath false ν W γ ↔ ∃ f > 0, ∀ t ∈ Icc (0 : ℝ) 1, ((γ t).1,
      (γ t).2.1) ∈ levelSetC W f) ∧ ((∃ f > 0, ∀ t ∈ Icc (0 : ℝ) 1, ((γ t).1, (γ t).2.1) ∈
      levelSetC W f) ↔ ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (fun s ↦ W (γ s).1 (γ s).2.1)
      (Icc 0 1) t = 0) := by
  refine ⟨⟨fun hdyn ↦ hdyn.exists_levelSetC, fun ⟨f, _, hf⟩ ↦ ?_⟩,
    hγ.mem_levelSetC_iff_derivWithin_Q_eq_zero⟩
  rw [isSolventDynamicEquilibriumPath_def]; refine ⟨hγ, fun t ht i ↦ ?_⟩
  by_cases hν : ν = 0
  · obtain ⟨ξ', hξ'⟩ := hγ.2.2.2.1 t ht; rw [hξ' i, hν, Pi.zero_apply, zero_mul]
  · obtain ⟨ξ, hξ0, _, hξ_eq⟩ := hγ.exists_extent
    have h0 := left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
    let n₀ := (γ 0).2.2.1; have hn₀ : 0 < n₀ := (hγ.2.1 0 h0).2.2.1; let m₀ := (γ 0).2.2.2
    let g : ℝ → ℝ :=
      fun x ↦ log (activityQuotient (solventMoleFraction n₀ (fun j ↦ m₀ j + x * ν j)) ν)
    have hg_mono : StrictMonoOn g {x : ℝ | ∀ j, 0 < m₀ j + x * ν j} := strictMonoOn_pos_deriv
      (convex_pos_ray m₀ ν) (fun _ hx ↦ noInteraction_hasDerivAt_log_W hn₀ m₀ ν hx)
      fun _ hx ↦ noInteraction_sum_sq_div_sub_sq_sum_div_pos hn₀ hx hν
    have hm_pos u (hu : u ∈ Icc (0 : ℝ) 1) (j : ι) : 0 < m₀ j + ξ u * ν j := by
      simpa [m₀, hξ_eq u hu j] using (hγ.2.1 u hu).2.2.2 j
    have ha u (hu : u ∈ Icc (0 : ℝ) 1) : g (ξ u) = log f := by
      have hq := mem_levelSetC.mp (hf u hu); rw [hγ.2.2.2.2 u hu, hγ.2.2.1 u hu] at hq
      simpa [g, n₀, m₀, funext fun j ↦ (hξ_eq u hu j).symm] using congrArg log hq
    have h0_mem : ∀ j, 0 < m₀ j + (0 : ℝ) * ν j := fun j ↦ by simpa [hξ0] using hm_pos 0 h0 j
    refine derivWithin_const_Icc (c := m₀ i) (fun s hs ↦ ?_) t ht
    rw [hξ_eq s hs i, hg_mono.injOn (hm_pos s hs) h0_mem (by rw [ha s hs, ← hξ0, ha 0 h0]),
      zero_mul, add_zero]

/-- `Lemma \label{henrys1}`: unconditional 3-way eq. when $a_0 > 0$ is constant and $Q = a_0 W$. -/
theorem noInteraction_isDynamicEqPath_iff_const_a₀ [Fintype ι] {ν : ι → ℝ} {a₀ : ℝ}
    (ha₀ : 0 < a₀) {Q W : ℝ → ℝ → ℝ} (hQ : ∀ T P, Q T P = a₀ * W T P) {γ : ℝ → ℝ × ℝ × ℝ ×
    (ι → ℝ)} (hγ : IsSolventFeasiblePath false ν W γ) : (IsSolventDynamicEquilibriumPath false ν
      W γ ↔ ∃ c > 0, ∀ t ∈ Icc (0 : ℝ) 1, ((γ t).1, (γ t).2.1) ∈ levelSetC Q c) ∧ ((∃ c > 0, ∀ t ∈
      Icc (0 : ℝ) 1, ((γ t).1, (γ t).2.1) ∈ levelSetC Q c) ↔ ∀ t ∈ Icc (0 : ℝ) 1, derivWithin
      (fun s ↦ Q (γ s).1 (γ s).2.1) (Icc 0 1) t = 0) := by
  have hiff := noInteraction_isDynamicEqPath_iff_W hγ
  have hC : (∃ c > 0, ∀ t ∈ Icc (0 : ℝ) 1, ((γ t).1, (γ t).2.1) ∈ levelSetC Q c) ↔ ∃ f > 0, ∀ t ∈
      Icc (0 : ℝ) 1, ((γ t).1, (γ t).2.1) ∈ levelSetC W f :=
    ⟨fun ⟨c, hc, hm⟩ ↦ ⟨c / a₀, div_pos hc ha₀, fun t ht ↦ by
      rw [mem_levelSetC, ← mem_levelSetC.mp (hm t ht), hQ, mul_div_cancel_left₀ _ ha₀.ne']⟩,
     fun ⟨f, hf, hm⟩ ↦ ⟨a₀ * f, mul_pos ha₀ hf, fun t ht ↦ by
      rw [mem_levelSetC, hQ, mem_levelSetC.mp (hm t ht)]⟩⟩
  have hD : (∀ t ∈ Icc (0 : ℝ) 1, derivWithin (fun s ↦ Q (γ s).1 (γ s).2.1) (Icc 0 1) t = 0) ↔
      ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (fun s ↦ W (γ s).1 (γ s).2.1) (Icc 0 1) t = 0 := by
    simp_rw [show (fun s ↦ Q (γ s).1 (γ s).2.1) = fun s ↦ a₀ * W (γ s).1 (γ s).2.1 from
      funext fun s ↦ hQ _ _, derivWithin_const_mul_field a₀, mul_eq_zero, or_iff_right ha₀.ne']
  exact ⟨hiff.1.trans hC.symm, hC.trans (hiff.2.trans hD.symm)⟩

/-- `Lemma \label{henrys2}`: unconditional 3-way eq. for $Q = x_0 W$ (`includeSolvent = true`). -/
theorem noInteraction_isDynamicEqPath_iff_Q [Fintype ι] {ν : ι → ℝ} {Q : ℝ → ℝ → ℝ}
    {γ : ℝ → ℝ × ℝ × ℝ × (ι → ℝ)} (hγ : IsSolventFeasiblePath true ν Q γ) :
    (IsSolventDynamicEquilibriumPath true ν Q γ ↔ ∃ f > 0, ∀ t ∈ Icc (0 : ℝ) 1, ((γ t).1,
      (γ t).2.1) ∈ levelSetC Q f) ∧ ((∃ f > 0, ∀ t ∈ Icc (0 : ℝ) 1, ((γ t).1, (γ t).2.1) ∈
      levelSetC Q f) ↔ ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (fun s ↦ Q (γ s).1 (γ s).2.1) (Icc 0 1)
      t = 0) := by
  refine ⟨⟨fun hdyn ↦ hdyn.exists_levelSetC, fun ⟨f, _, hf⟩ ↦ ?_⟩,
    hγ.mem_levelSetC_iff_derivWithin_Q_eq_zero⟩
  rw [isSolventDynamicEquilibriumPath_def]; refine ⟨hγ, fun t ht i ↦ ?_⟩
  obtain ⟨ξ, hξ0, hξ_diff, hξ_eq⟩ := hγ.exists_extent
  have h0 := left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have hconst_m := const_extent_of_const_solvent_Q (hγ.2.1 0 h0).2.2.1 (γ 0).2.2.2 ν
    hξ_diff.continuousOn (fun s hs j ↦ by simpa [hξ_eq s hs j] using (hγ.2.1 s hs).2.2.2 j)
    fun s hs ↦ by
      have hsq u (hu : u ∈ Icc (0 : ℝ) 1) : solventSelfFraction (γ u).2.2.1 (γ u).2.2.2 *
          activityQuotient (solventMoleFraction (γ u).2.2.1 (γ u).2.2.2) ν = f := by
        simpa [mem_levelSetC.mp (hf u hu)] using (hγ.2.2.2.2 u hu).symm
      have hm u (hu : u ∈ Icc (0 : ℝ) 1) : (fun j ↦ (γ 0).2.2.2 j + ξ u * ν j) = (γ u).2.2.2 :=
        funext fun j ↦ (hξ_eq u hu j).symm
      conv_lhs => rw [hm s hs, ← hγ.2.2.1 s hs, hsq s hs]
      conv_rhs => rw [hm 0 h0, hsq 0 h0]
  refine derivWithin_const_Icc (c := (γ 0).2.2.2 i) (fun s hs ↦ ?_) t ht
  rw [hξ_eq s hs i, hconst_m s hs i, hξ0, zero_mul, add_zero]
end FixedSolventPaths

-- ## Section 2: Unapproximated Dilute Results

section UnapproximatedDilute
/-- `Lemma \label{henrys4nointeraction}`: standard-cell Nernst & eq. equivalences ($a_0 = 1$). -/
theorem noInteraction_ideal_standardCell_equiv {dG_chem W E : ℝ → ℝ → ℝ} {dG₀ E₀ : ℝ → ℝ}
    {R F T P P₀ : ℝ} (hR : R ≠ 0) (hT : T ≠ 0) (hF : F ≠ 0) (hW_pos : 0 < W T P)
    (hW₀ : W T P₀ = 1) (hGibbs : ∀ P', dG_chem T P' = dG₀ T + R * T * log (W T P'))
    (hEl_P : dG_chem T P + 2 * E T P * F = 0) (hEl_P₀ : dG_chem T P₀ + 2 * E₀ T * F = 0) :
    (E T P - E₀ T = -(R * T * log (W T P)) / (2 * F)) ∧ (IsChemicalEquilibrium dG_chem T P₀ ↔
      dG₀ T = 0) ∧ (IsChemicalEquilibrium dG_chem T P₀ ∧ IsChemicalEquilibrium dG_chem T P →
      W T P = 1 ∧ E T P = E₀ T) ∧ (W T P = 1 ∧ IsChemicalEquilibrium dG_chem T P₀ →
      IsChemicalEquilibrium dG_chem T P) ∧ (IsChemicalEquilibrium dG_chem T P → dG₀ T = 2 * F *
      (E T P - E₀ T)) := by
  have hG₀ : dG_chem T P₀ = dG₀ T := by simp [hGibbs P₀, hW₀]
  obtain ⟨h1, h2, h3⟩ := equivalences_standardCell hR hT hF hW_pos hW₀ hGibbs hEl_P hEl_P₀
  exact ⟨nernst_standardCell hF hEl_P hEl_P₀ (hGibbs P) hG₀, h1, h2, h3,
    fun hChem ↦ stdGibbsChange_eq_nernst_diff hF hEl_P hEl_P₀ (hGibbs P) hG₀ hChem⟩

/-- `Lemma \label{henrys4nointeraction}` ($\varepsilon = 0$): $W \equiv 1$ & dynamic eq. paths. -/
theorem noInteraction_ideal_eqlines_eps_zero {ι : Type*} [Fintype ι] {ν : ι → ℝ}
    {dGdξ W : ℝ → ℝ → ℝ} {dG₀ : ℝ → ℝ} {R P₀ : ℝ} (hR : R ≠ 0) (hP₀ : 0 < P₀)
    (hP_indep : ∀ T > 0, ∀ P > 0, dGdξ T P = dGdξ T P₀) (hW₀ : ∀ T > 0, W T P₀ = 1)
    (hW_pos : ∀ T > 0, ∀ P > 0, 0 < W T P) (hGibbs : ∀ T > 0, ∀ P > 0, dGdξ T P = dG₀ T + R * T *
      log (W T P)) : (∀ T > 0, ∀ P > 0, W T P = 1) ∧ (∀ γ : ℝ → ℝ × ℝ × ℝ × (ι → ℝ),
      IsSolventFeasiblePath false ν W γ → IsSolventDynamicEquilibriumPath false ν W γ) := by
  have hW1 : ∀ T > 0, ∀ P > 0, W T P = 1 := fun T hT P hP ↦ by
    have h1 := hP_indep T hT P hP
    rw [hGibbs T hT P hP, hGibbs T hT P₀ hP₀, hW₀ T hT, Real.log_one, mul_zero, add_zero] at h1
    rcases Real.log_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_left
      (mul_ne_zero hR hT.ne')) with h | h | h <;> first | exact h | linarith [hW_pos T hT P hP]
  exact ⟨hW1, fun γ hγ ↦ (noInteraction_isDynamicEqPath_iff_W hγ).1.mpr
    ⟨1, one_pos, fun t ht ↦ mem_levelSetC.mpr (hW1 _ (hγ.2.1 t ht).1 _ (hγ.2.1 t ht).2.1)⟩⟩

/-- `Lemma \label{henrys4}` ($a_0 = x_0$): Nernst, $\Delta G^\circ$, & eq. for $Q = x_0 W$. -/
theorem noInteraction_Q_ideal_standardCell {dG_chem Q x₀ E : ℝ → ℝ → ℝ} {dG₀ E₀ : ℝ → ℝ}
    {R F T P P₀ : ℝ} (hR : R ≠ 0) (hT : T ≠ 0) (hF : F ≠ 0) (hQ_pos : 0 < Q T P)
    (hx₀_pos : 0 < x₀ T P) (hx₀₀_pos : 0 < x₀ T P₀) (hQ₀ : Q T P₀ = 1) (hGibbs : ∀ P',
      dG_chem T P' = dG₀ T + R * T * log (Q T P' / x₀ T P')) (hEl_P : dG_chem T P + 2 * E T P * F
      = 0) (hEl_P₀ : dG_chem T P₀ + 2 * E₀ T * F = 0) : (E T P - E₀ T = -(R * T * log (Q T P)) /
      (2 * F) + R * T * log (x₀ T P / x₀ T P₀) / (2 * F)) ∧ (IsChemicalEquilibrium dG_chem T P →
      dG₀ T = 2 * F * (E T P - E₀ T) + R * T * log (x₀ T P₀)) ∧ (IsChemicalEquilibrium dG_chem T P₀
      ↔ dG₀ T = R * T * log (x₀ T P₀)) ∧ (IsChemicalEquilibrium dG_chem T P₀ ∧
      IsChemicalEquilibrium dG_chem T P → Q T P = x₀ T P / x₀ T P₀ ∧ E T P = E₀ T) ∧ (Q T P =
      x₀ T P / x₀ T P₀ ∧ IsChemicalEquilibrium dG_chem T P₀ → IsChemicalEquilibrium dG_chem T P) ∧
    (IsChemicalEquilibrium dG_chem T P ↔ Q T P = x₀ T P * exp (-dG₀ T / (R * T))) := by
  have hRT := mul_ne_zero hR hT; have h2F := mul_ne_zero two_ne_zero hF
  have hG₀ : dG_chem T P₀ = dG₀ T - R * T * log (x₀ T P₀) := by
    rw [hGibbs P₀, hQ₀, one_div, Real.log_inv]; ring
  have hGP : dG_chem T P = dG₀ T + R * T * log (Q T P) - R * T * log (x₀ T P) := by
    rw [hGibbs P, Real.log_div hQ_pos.ne' hx₀_pos.ne']; ring
  have hnernst : E T P - E₀ T = -(R * T * log (Q T P)) / (2 * F) + R * T * log (x₀ T P /
      x₀ T P₀) / (2 * F) := by
    rw [← add_div, Real.log_div hx₀_pos.ne' hx₀₀_pos.ne']; exact eq_div_of_mul_eq h2F (by linarith)
  refine ⟨hnernst, fun hChem ↦ ?_, by rw [isChemicalEquilibrium_def, hG₀, sub_eq_zero], ?_, ?_, ?_⟩
  · rw [isChemicalEquilibrium_def] at hChem; rw [hnernst, Real.log_div hx₀_pos.ne' hx₀₀_pos.ne']
    field_simp [h2F]; linarith [hGP]
  · rintro ⟨hP₀, hP⟩; rw [isChemicalEquilibrium_def, hG₀] at hP₀
    rw [isChemicalEquilibrium_def, hGP] at hP; have hQeq : Q T P = x₀ T P / x₀ T P₀ := by
      rw [← Real.exp_log hQ_pos, ← Real.exp_log (div_pos hx₀_pos hx₀₀_pos), Real.log_div
        hx₀_pos.ne' hx₀₀_pos.ne']; exact congrArg exp ((mul_left_inj' hRT).mp (by linarith))
    rw [hQeq, Real.log_div hx₀_pos.ne' hx₀₀_pos.ne', neg_div, neg_add_cancel] at hnernst
    exact ⟨hQeq, by linarith⟩
  · rintro ⟨hQeq, hP₀⟩; rw [isChemicalEquilibrium_def, hG₀] at hP₀
    rw [isChemicalEquilibrium_def, hGibbs P, hQeq, show (x₀ T P / x₀ T P₀) / x₀ T P =
      (x₀ T P₀)⁻¹ by field_simp [hx₀_pos.ne', hx₀₀_pos.ne'], Real.log_inv]; linarith
  · rw [isChemicalEquilibrium_def, hGP]; refine ⟨fun h ↦ ?_, fun h ↦ by
      rw [h, Real.log_mul hx₀_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; field_simp [hRT]; ring⟩
    rw [← Real.exp_log hQ_pos, ← Real.exp_log hx₀_pos, ← Real.exp_add]; congr 1
    exact (mul_right_inj' hRT).mp (by field_simp [hRT]; linarith)

/-- `Lemma \label{henrys4}` (van 't Hoff & Gibbs–Helmholtz on $D_c$ & eq. paths for $Q = x_0 W$). -/
theorem noInteraction_Q_ideal_vantHoff {dGdξ Q x₀ : ℝ → ℝ → ℝ} {dG₀ dS₀ dH₀ P_eq : ℝ → ℝ}
    {c R T₁ P₀ T₂ P : ℝ} (hR : R ≠ 0) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) (hQ₁ : 0 < Q T₁ P₀)
    (hQ₂ : 0 < Q T₂ P) (hx₁ : 0 < x₀ T₁ P₀) (hx₂ : 0 < x₀ T₂ P) (hQ_eq₁ : 0 < Q T₁ (P_eq T₁))
    (hQ_eq₂ : 0 < Q T₂ (P_eq T₂)) (hx_eq₁ : 0 < x₀ T₁ (P_eq T₁)) (hx_eq₂ : 0 < x₀ T₂ (P_eq T₂))
    (hT_ne : ∀ T ∈ uIcc T₁ T₂, T ≠ 0) (hdG : ∀ T ∈ uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T)
    (hH : ∀ T ∈ uIcc T₁ T₂, dH₀ T = dG₀ T + T * dS₀ T) (hH_cont : ContinuousOn dH₀ (uIcc T₁ T₂))
    (hEq₁ : dG₀ T₁ + R * T₁ * log (Q T₁ (P_eq T₁) / x₀ T₁ (P_eq T₁)) = 0) (hEq₂ : dG₀ T₂ + R * T₂ *
      log (Q T₂ (P_eq T₂) / x₀ T₂ (P_eq T₂)) = 0) (hD₁ : (T₁, P₀) ∈ levelSetD dGdξ c) (hD₂ :
      (T₂, P) ∈ levelSetD dGdξ c) (hQ₀ : Q T₁ P₀ = 1) (hGibbs₁ : dGdξ T₁ P₀ = dG₀ T₁ + R * T₁ *
      log (Q T₁ P₀ / x₀ T₁ P₀)) (hGibbs₂ : dGdξ T₂ P = dG₀ T₂ + R * T₂ * log (Q T₂ P / x₀ T₂ P)) :
    (log (Q T₂ (P_eq T₂) / Q T₁ (P_eq T₁)) = (1 / R) * (∫ T in T₁..T₂, dH₀ T / T ^ 2) +
      log (x₀ T₂ (P_eq T₂) / x₀ T₁ (P_eq T₁))) ∧ (c = dG₀ T₁ - R * T₁ * log (x₀ T₁ P₀)) ∧
    (Q T₂ P = exp ((dG₀ T₁ - dG₀ T₂) / (R * T₂)) * x₀ T₁ P₀ ^ (-T₁ / T₂) * x₀ T₂ P) ∧
    (log (Q T₂ P / Q T₁ P₀) = (1 / R) * (∫ T in T₁..T₂, (dH₀ T - c) / T ^ 2) +
      log (x₀ T₂ P / x₀ T₁ P₀)) ∧ ((dG₀ T₂ - dG₀ T₁) / T₂ =
      -(∫ T in T₁..T₂, (dH₀ T - c) / T ^ 2) + R * (1 - T₁ / T₂) * log (x₀ T₁ P₀)) := by
  have hvh := vantHoff_integral (Q := fun T ↦ Q T (P_eq T) / x₀ T (P_eq T)) hR hT₁ hT₂
    (div_pos hQ_eq₁ hx_eq₁) (div_pos hQ_eq₂ hx_eq₂) hT_ne hdG hH hH_cont hEq₁ hEq₂
  rw [Real.log_div (div_pos hQ_eq₂ hx_eq₂).ne' (div_pos hQ_eq₁ hx_eq₁).ne',
    Real.log_div hQ_eq₂.ne' hx_eq₂.ne', Real.log_div hQ_eq₁.ne' hx_eq₁.ne'] at hvh
  let ε : ℝ → ℝ → ℝ := fun T P' ↦ -(R * T * log (x₀ T P'))
  have hG₁ : dGdξ T₁ P₀ = dG₀ T₁ + R * T₁ * log (Q T₁ P₀) + ε T₁ P₀ := by
    rw [hGibbs₁, Real.log_div hQ₁.ne' hx₁.ne']; dsimp [ε]; ring
  have hG₂ : dGdξ T₂ P = dG₀ T₂ + R * T₂ * log (Q T₂ P) + ε T₂ P := by
    rw [hGibbs₂, Real.log_div hQ₂.ne' hx₂.ne']; dsimp [ε]; ring
  have hc : c = dG₀ T₁ - R * T₁ * log (x₀ T₁ P₀) := by
    simpa [ε, sub_eq_add_neg] using levelSetD_stdGibbsChange_eq hD₁ hQ₀ hG₁
  have hlogQ := levelSetD_vantHoff_integral_with_error hR hT₁ hT₂ hQ₂ hT_ne hdG hH hH_cont
    hD₁ hD₂ hQ₀ hG₁ hG₂
  refine ⟨by rw [Real.log_div hQ_eq₂.ne' hQ_eq₁.ne', Real.log_div hx_eq₂.ne' hx_eq₁.ne']; linarith,
    hc, ?_, ?_, ?_⟩
  · rw [levelSetD_activityQuotient_eq hR hT₂ hQ₂ hD₁ hD₂ hQ₀ hG₁ hG₂, ← Real.exp_log hx₂,
      Real.rpow_def_of_pos hx₁, ← Real.exp_add, ← Real.exp_add]
    congr 1; dsimp [ε]; field_simp [hR, hT₂]; ring
  · rw [Real.log_div hQ₂.ne' hQ₁.ne', hQ₀, Real.log_one, sub_zero, hlogQ,
      Real.log_div hx₂.ne' hx₁.ne']; dsimp [ε]; field_simp [hR, hT₁, hT₂]; ring
  · have hI : R * T₂ * ((1 / R) * (∫ T in T₁..T₂, (dH₀ T - c) / T ^ 2) - (ε T₂ P / (R * T₂) -
        ε T₁ P₀ / (R * T₁))) + ε T₂ P = T₂ * (∫ T in T₁..T₂, (dH₀ T - c) / T ^ 2) - R * T₂ *
        log (x₀ T₁ P₀) := by dsimp [ε]; field_simp [hR, hT₁, hT₂]; ring
    have hd2 := mem_levelSetD.mp hD₂; rw [hG₂, hlogQ, add_assoc, hI] at hd2
    (conv_rhs at hd2 => rw [hc]); field_simp [hT₂]; linarith

/-- `Lemma \label{henrys4}` (equilibrium lines for $Q = x_0 W$). -/
theorem noInteraction_Q_ideal_eqlines {dGdξ Q x₀ : ℝ → ℝ → ℝ} {dG₀ dS₀ : ℝ → ℝ}
    {lam eps β sig dH₀ R P₀ T₁ : ℝ} (hR : R ≠ 0) (hP₀ : 0 < P₀) (hT₁ : 0 < T₁)
    (hQ₀ : ∀ T > 0, Q T P₀ = 1) (hQ_pos : ∀ T > 0, ∀ P > 0, 0 < Q T P) (hx_pos : ∀ T > 0, ∀ P > 0,
      0 < x₀ T P) (hGibbs : ∀ T > 0, ∀ P > 0, dGdξ T P = dG₀ T + R * T * log (Q T P / x₀ T P)) :
    ((∀ T > 0, ∀ P > 0, dGdξ T P = lam + eps * log P + β * T + sig * log T) →
      (∀ T₂ > 0, ∀ P' > 0, Q T₂ P' =
        exp (eps * log (P' / P₀) / (R * T₂)) * x₀ T₂ P' / x₀ T₂ P₀) ∧
      ((∀ T > 0, HasDerivAt dG₀ (-dS₀ T) T) → (∀ T > 0, dH₀ = dG₀ T + T * dS₀ T) → ∀ c₀ > 0,
        (∀ T > 0, x₀ T P₀ = c₀) →
        sig = 0 ∧ lam + eps * log P₀ = dH₀ ∧ β = (dG₀ T₁ - dH₀) / T₁ - R * log c₀)) ∧
    ((∀ P > 0, dGdξ T₁ P = lam + β * T₁ + sig * log T₁) →
      ∀ P' > 0, Q T₁ P' = x₀ T₁ P' / x₀ T₁ P₀) := by
  refine ⟨fun hForm ↦ ⟨fun T₂ hT₂ P' hP' ↦ ?_, fun hdG hH c₀ hc₀_pos hc₀ ↦ ?_⟩,
    fun hForm P' hP' ↦ ?_⟩
  · have h1 : dGdξ T₂ P' - dGdξ T₂ P₀ = eps * (log P' - log P₀) := by
      linarith [hForm T₂ hT₂ P' hP', hForm T₂ hT₂ P₀ hP₀]
    have hx' := hx_pos T₂ hT₂ P' hP'
    have hx₀ := hx_pos T₂ hT₂ P₀ hP₀
    have hq' := hQ_pos T₂ hT₂ P' hP'
    rw [hGibbs T₂ hT₂ P' hP', hGibbs T₂ hT₂ P₀ hP₀, hQ₀ T₂ hT₂] at h1
    have hlog : log (Q T₂ P' * x₀ T₂ P₀ / x₀ T₂ P') = eps * log (P' / P₀) / (R * T₂) := by
      have hsub : log (Q T₂ P' / x₀ T₂ P') - log (1 / x₀ T₂ P₀) =
          eps * log (P' / P₀) / (R * T₂) := by
        rw [Real.log_div hP'.ne' hP₀.ne']
        exact eq_div_of_mul_eq (mul_ne_zero hR hT₂.ne') (by linarith)
      rw [Real.log_div (mul_pos hq' hx₀).ne' hx'.ne', Real.log_mul hq'.ne' hx₀.ne']
      rw [Real.log_div hq'.ne' hx'.ne', Real.log_div one_ne_zero hx₀.ne', Real.log_one,
        zero_sub] at hsub
      linarith
    have hexp := congrArg exp hlog
    rw [Real.exp_log (div_pos (mul_pos hq' hx₀) hx')] at hexp
    exact eq_div_of_mul_eq hx₀.ne' ((div_eq_iff hx'.ne').mp hexp)
  · exact (diluteNoInteract_eqlines_eps_ne_zero hR hP₀ hT₁ hForm hQ₀ hQ_pos hx_pos hGibbs hdG
      hH).2 c₀ hc₀_pos hc₀
  · exact (diluteNoInteract_eqlines_eps_eq_zero (c := 0) hR hP₀ hT₁ hP' hForm (hQ₀ T₁ hT₁)
      (hQ_pos T₁ hT₁ P' hP') (hx_pos T₁ hT₁ P₀ hP₀) (hx_pos T₁ hT₁ P' hP')
      (fun P hP ↦ hGibbs T₁ hT₁ P hP)).1
end UnapproximatedDilute

-- ## Section 3: Henry's Law Solutes with Temperature-Only Error
-- (`\label{henrys5nointeraction}`–`\label{henrys9nointeraction}`)

section HenrysNoInteraction
/-- Shared `(c + 1)`-species Gibbs extent derivative with non-reacting solvent (`ν₀ = 0`). -/
theorem noInteraction_extentDeriv_eq_twoVar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ℝ × ℝ × (Option ι → ℝ) → ℝ) (ν : ι → ℝ) (P₀ T P : ℝ) (n₀ : Option ι → ℝ) (μ₀ a : ι → ℝ)
    (γ₂ : ι → ℝ → ℝ → ℝ) (R ξ : ℝ) (hG : DifferentiableAt ℝ (fun m : Option ι → ℝ ↦ G (T, P, m))
      (fun k ↦ n₀ k + ξ * Option.elim' 0 ν k)) (hG₀ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
      (fun m : Option ι → ℝ ↦ G (T, P₀, m)) (fun k ↦ n₀ k + t * Option.elim' 0 ν k))
    (hμ : ∀ i : ι, chemPotential G (some i) (T, P, fun k ↦ n₀ k + ξ * Option.elim' 0 ν k) =
      idealChemPotential (μ₀ i) R T (a i) + γ₂ i T P) (hμ₀ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i : ι,
      chemPotential G (some i) (T, P₀, fun k ↦ n₀ k + t * Option.elim' 0 ν k) = μ₀ i) (ha : ∀ i,
      0 < a i) : extentDeriv G (Option.elim' 0 ν) T P n₀ ξ = stdGibbsChange G (Option.elim' 0 ν)
      P₀ T n₀ + R * T * log (activityQuotient a ν) + ∑ i : ι, ν i * γ₂ i T P := by
  have hdG0 : stdGibbsChange G (Option.elim' 0 ν) P₀ T n₀ = ∑ i : ι, ν i * μ₀ i := by
    rw [stdGibbsChange_def, intervalIntegral.integral_congr (g := fun _ ↦ ∑ i : ι, ν i * μ₀ i)
      fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        rw [extentDeriv_eq_sum_chemPotential G _ T P₀ n₀ t (hG₀ t ht), Fintype.sum_option]
        simp [hμ₀ t ht]]; simp
  rw [hdG0, extentDeriv_eq_sum_chemPotential G (Option.elim' 0 ν) T P n₀ ξ hG, Fintype.sum_option]
  simp only [Option.elim'_none, zero_mul, zero_add, Option.elim'_some]; simp_rw [hμ]
  exact sum_mul_idealChemPotential_add_error ν μ₀ (fun i ↦ γ₂ i T P) a R T ha

/-- `Lemma \label{henrys5nointeraction}`: $(\partial G/\partial\xi)_{T,P}$ with $\varepsilon(T)$. -/
theorem henrysNoInt_extentDeriv_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ℝ × ℝ × (Option ι → ℝ) → ℝ) (ν : ι → ℝ) (P₀ T P : ℝ) (n₀ : Option ι → ℝ) (μ₀ a : ι → ℝ)
    (κ : ι → ℝ → ℝ) (R ξ : ℝ) (hG : DifferentiableAt ℝ (fun m : Option ι → ℝ ↦ G (T, P, m))
      (fun k ↦ n₀ k + ξ * Option.elim' 0 ν k)) (hG₀ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
      (fun m : Option ι → ℝ ↦ G (T, P₀, m)) (fun k ↦ n₀ k + t * Option.elim' 0 ν k)) (hμ : ∀ i :
      ι, chemPotential G (some i) (T, P, fun k ↦ n₀ k + ξ * Option.elim' 0 ν k) =
      idealChemPotential (μ₀ i) R T (a i) + κ i T) (hμ₀ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i : ι,
      chemPotential G (some i) (T, P₀, fun k ↦ n₀ k + t * Option.elim' 0 ν k) = μ₀ i) (ha : ∀ i,
      0 < a i) : extentDeriv G (Option.elim' 0 ν) T P n₀ ξ = stdGibbsChange G (Option.elim' 0 ν)
      P₀ T n₀ + R * T * log (activityQuotient a ν) + ∑ i : ι, ν i * κ i T :=
  noInteraction_extentDeriv_eq_twoVar G ν P₀ T P n₀ μ₀ a (fun i t _ ↦ κ i t) R ξ hG hG₀ hμ hμ₀ ha

/-- `Lemma \label{henrys6nointeraction}`: eq. equivalences for $W$ with $\varepsilon(T)$. -/
theorem henrysNoInt_equivalences {ι : Type*} [Fintype ι] {dGdξ W E : ℝ → ℝ → ℝ}
    {dG₀ E₀ ε : ℝ → ℝ} {ν μ₀ a : ι → ℝ} {κ : ι → ℝ → ℝ} {R F T P P₀ : ℝ} (hR : R ≠ 0)
    (hT : T ≠ 0) (hF : F ≠ 0) (hW_pos : 0 < W T P) (ha : ∀ i, 0 < a i) (hε : ε T = ∑ i : ι,
      ν i * κ i T) (hW₀ : W T P₀ = exp (-ε T / (R * T))) (hμ₀ : ∀ i, idealChemPotential (μ₀ i) R T
      (a i) + κ i T = μ₀ i) (hGibbs : ∀ P', dGdξ T P' = dG₀ T + R * T * log (W T P') + ε T)
    (hEl_P : dGdξ T P + 2 * E T P * F = 0) (hEl_P₀ : dGdξ T P₀ + 2 * E₀ T * F = 0) :
    activityQuotient a ν = exp (-ε T / (R * T)) ∧ (IsChemicalEquilibrium dGdξ T P₀ ↔ dG₀ T = 0) ∧
    (IsChemicalEquilibrium dGdξ T P₀ ∧ IsChemicalEquilibrium dGdξ T P → W T P = exp (-ε T /
      (R * T)) ∧ E T P = E₀ T) ∧ (W T P = exp (-ε T / (R * T)) ∧ IsChemicalEquilibrium dGdξ T P₀ →
      IsChemicalEquilibrium dGdξ T P) ∧ (IsChemicalEquilibrium dGdξ T P ↔ W T P = exp ((-dG₀ T -
      ε T) / (R * T))) := ⟨hε ▸ activityQuotient_at_stdPressure_with_error hR hT ha hμ₀,
  idealError_equivalences_twoVar (ε₂ := fun t _ ↦ ε t) hR hT hF two_ne_zero hW_pos hW₀ hGibbs
    hEl_P hEl_P₀⟩

/-- `Lemma \label{henrys7nointeraction}`: van 't Hoff & Gibbs–Helmholtz on eq. paths & $D_c$. -/
theorem henrysNoInt_vantHoff_and_levelSetD {dGdξ W : ℝ → ℝ → ℝ} {dG₀ dS₀ dH₀ ε P_eq : ℝ → ℝ}
    {c R T₁ P₀ T₂ P : ℝ} (hR : R ≠ 0) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) (hW_eq₁ : 0 < W T₁ (P_eq T₁))
    (hW_eq₂ : 0 < W T₂ (P_eq T₂)) (hW₂ : 0 < W T₂ P) (hT_ne : ∀ T ∈ uIcc T₁ T₂, T ≠ 0) (hdG :
      ∀ T ∈ uIcc T₁ T₂, HasDerivAt dG₀ (-dS₀ T) T) (hH : ∀ T ∈ uIcc T₁ T₂, dH₀ T = dG₀ T +
      T * dS₀ T) (hH_cont : ContinuousOn dH₀ (uIcc T₁ T₂)) (hEq₁ : dG₀ T₁ + R * T₁ *
      log (W T₁ (P_eq T₁)) + ε T₁ = 0) (hEq₂ : dG₀ T₂ + R * T₂ * log (W T₂ (P_eq T₂)) + ε T₂ = 0)
    (hD₁ : (T₁, P₀) ∈ levelSetD dGdξ c) (hD₂ : (T₂, P) ∈ levelSetD dGdξ c) (hW₀ : W T₁ P₀ =
      exp (-ε T₁ / (R * T₁))) (hGibbs₁ : dGdξ T₁ P₀ = dG₀ T₁ + R * T₁ * log (W T₁ P₀) + ε T₁)
    (hGibbs₂ : dGdξ T₂ P = dG₀ T₂ + R * T₂ * log (W T₂ P) + ε T₂) : (log (W T₂ (P_eq T₂) /
      W T₁ (P_eq T₁)) = (1 / R) * (∫ T in T₁..T₂, dH₀ T / T ^ 2) + (1 / R) * (ε T₁ / T₁ - ε T₂ /
      T₂) ∧ dG₀ T₂ / T₂ - dG₀ T₁ / T₁ = -∫ T in T₁..T₂, dH₀ T / T ^ 2) ∧ (W T₂ P = exp ((dG₀ T₁ -
      dG₀ T₂ - ε T₂) / (R * T₂)) ∧ c = dG₀ T₁ ∧ log (W T₂ P / W T₁ P₀) = (1 / R) * (∫ T in T₁..T₂,
      (dH₀ T - c) / T ^ 2) - (ε T₂ / (R * T₂) - ε T₁ / (R * T₁)) ∧ (dG₀ T₂ - dG₀ T₁) / T₂ =
      -∫ T in T₁..T₂, (dH₀ T - c) / T ^ 2) := ⟨idealError_vantHoff_eqPath_twoVar
  (ε₂ := fun t _ ↦ ε t) hR hT₁ hT₂ hW_eq₁ hW_eq₂ hT_ne hdG hH hH_cont hEq₁ hEq₂,
  idealError_levelSetD_Q_eq_twoVar (ε₂ := fun t _ ↦ ε t) hR hT₁ hT₂ hW₂ hD₁ hD₂ hW₀ hGibbs₁
    hGibbs₂, idealError_levelSetD_const_eq_twoVar (ε₂ := fun t _ ↦ ε t) hR hT₁ hD₁ hW₀ hGibbs₁,
  idealError_levelSetD_log_ratio_integral_twoVar (ε₂ := fun t _ ↦ ε t) hR hT₁ hT₂ hW₂ hT_ne hdG
    hH hH_cont hD₁ hD₂ hW₀ hGibbs₁ hGibbs₂⟩

/-- `Lemma \label{henrys8nointeraction}` ($\varepsilon \neq 0$, dynamic-path exponent). -/
theorem henrysNoInt_eqlines_eps_ne_zero {dGdξ W : ℝ → ℝ → ℝ} {dG₀ dS₀ ε : ℝ → ℝ}
    {lam eps β sig dH₀ R P₀ T₁ : ℝ} (hR : R ≠ 0) (hP₀ : 0 < P₀) (hT₁ : 0 < T₁) (hForm : ∀ T > 0,
      ∀ P > 0, dGdξ T P = lam + eps * log P + β * T + sig * log T) (hW₀ : ∀ T > 0, W T P₀ =
      exp (-ε T / (R * T))) (hW_pos : ∀ T > 0, ∀ P > 0, 0 < W T P) (hGibbs : ∀ T > 0, ∀ P > 0,
      dGdξ T P = dG₀ T + R * T * log (W T P) + ε T) (hdG : ∀ T > 0, HasDerivAt dG₀ (-dS₀ T) T)
    (hH : ∀ T > 0, dH₀ = dG₀ T + T * dS₀ T) : sig = 0 ∧ lam + eps * log P₀ = dH₀ ∧ β = (dG₀ T₁ -
      dH₀) / T₁ ∧ (∀ T₂ > 0, ∀ P' > 0, W T₂ P' = exp ((eps * log (P' / P₀) - ε T₂) / (R * T₂))) ∧
    (∀ P' > 0, ∀ c : ℝ, (W T₁ P' = c ↔ (P' / P₀) ^ (eps / (R * T₁)) = c * exp (ε T₁ / (R * T₁)))
      ∧ (dGdξ T₁ P' = c ↔ lam + eps * log P' + β * T₁ = c)) := by
  obtain ⟨hsig, hlam, hβ, hW⟩ := idealError_eqlines_eps_ne_zero_twoVar (ε₂ := fun t _ ↦ ε t) hR hP₀
    hT₁ hForm hW₀ hW_pos hGibbs hdG hH
  exact ⟨hsig, hlam, hβ, hW, fun P' hP' c ↦ idealError_eqlines_eps_ne_zero_paths_twoVar
    (ε₂ := fun t _ ↦ ε t) hP₀ hP' (hW T₁ hT₁ P' hP') (by simp [hForm T₁ hT₁ P' hP', hsig])⟩

/-- `Lemma \label{henrys8nointeraction}` ($\varepsilon = 0$, quasi-chemical path). -/
theorem henrysNoInt_eqlines_eps_eq_zero {dGdξ W : ℝ → ℝ → ℝ} {dG₀ ε : ℝ → ℝ}
    {lam β sig R P₀ T₁ P' c : ℝ} (hR : R ≠ 0) (hP₀ : 0 < P₀) (hT₁ : 0 < T₁) (hP' : 0 < P')
    (hForm : ∀ P > 0, dGdξ T₁ P = lam + β * T₁ + sig * log T₁) (hW₀ : W T₁ P₀ = exp (-ε T₁ /
      (R * T₁))) (hW_pos : 0 < W T₁ P') (hGibbs : ∀ P > 0, dGdξ T₁ P = dG₀ T₁ + R * T₁ *
      log (W T₁ P) + ε T₁) : W T₁ P' = exp (-ε T₁ / (R * T₁)) ∧ (W T₁ P' = c ↔ exp (-ε T₁ /
      (R * T₁)) = c) ∧ (dGdξ T₁ P' = c ↔ lam + β * T₁ + sig * log T₁ = c) :=
  idealError_eqlines_eps_eq_zero_twoVar (ε₂ := fun t _ ↦ ε t) hR hP₀ hT₁ hP' hForm hW₀ hW_pos hGibbs

/-- `Lemma \label{henrys9nointeraction}` ($\varepsilon \neq 0$): $\nabla W$ and $dP/dT$. -/
theorem henrysNoInt_grad_W_eps_ne_zero {W_fn : ℝ → ℝ → ℝ} {ε : ℝ → ℝ} {eps R P₀ T P ε' : ℝ}
    (hR : R ≠ 0) (hP₀ : 0 < P₀) (hT : 0 < T) (hP : 0 < P) (hW : ∀ T' > 0, ∀ P' > 0, W_fn T' P' =
      (P' / P₀) ^ (eps / (R * T')) * exp (-ε T' / (R * T'))) (hε : HasDerivAt ε ε' T) :
    partialFst (uncurry W_fn) (T, P) = ((-T * ε' - eps * log (P / P₀) + ε T) / (R * T ^ 2)) *
        ((P / P₀) ^ (eps / (R * T)) * exp (-ε T / (R * T))) ∧ partialSnd (uncurry W_fn) (T, P) =
      (eps / (R * T * P)) * ((P / P₀) ^ (eps / (R * T)) * exp (-ε T / (R * T))) ∧
    partialSnd (uncurry W_fn) (T, P) / partialFst (uncurry W_fn) (T, P) =
      (eps * T) / (-eps * P * log (P / P₀) + P * ε T - P * T * ε') := by
  have hc := hasDerivAt_const P (ε T)
  obtain ⟨h1, h2⟩ := grad_Q_twoVar_eps_ne_zero (ε₂ := fun t _ ↦ ε t) hR hP₀ hT hP hW hε hc
  refine ⟨h1, by rw [h2]; simp only [sub_zero]; field_simp [hR, hT.ne', hP.ne'], ?_⟩
  rw [grad_Q_twoVar_ratio_eq (ε₂ := fun t _ ↦ ε t) hR hP₀ hT hP hW hε hc]
  simp only [sub_zero]; field_simp [hP.ne']; ring

/-- `Lemma \label{henrys9nointeraction}` ($\varepsilon = 0$): $\nabla W$ and $dP/dT = 0$. -/
theorem henrysNoInt_grad_W_eps_eq_zero {W_fn : ℝ → ℝ → ℝ} {ε : ℝ → ℝ} {R T P ε' : ℝ}
    (hR : R ≠ 0) (hT : 0 < T) (hW : ∀ T' > 0, ∀ P' : ℝ, W_fn T' P' = exp (-ε T' / (R * T')))
    (hε : HasDerivAt ε ε' T) : partialFst (uncurry W_fn) (T, P) = ((-T * ε' + ε T) /
      (R * T ^ 2)) * exp (-ε T / (R * T)) ∧ partialSnd (uncurry W_fn) (T, P) = 0 ∧
      partialSnd (uncurry W_fn) (T, P) / partialFst (uncurry W_fn) (T, P) = 0 := by
  obtain ⟨h1, h2⟩ := grad_Q_twoVar_eps_eq_zero (ε₂ := fun t _ ↦ ε t) hR hT hW hε
    (hasDerivAt_const P (ε T)); simp only [neg_zero, zero_div, zero_mul] at h2
  exact ⟨h1, h2, by simp [h2]⟩

/-- When $\varepsilon = 0$ and $W$ is $P$-independent, $\nabla W$ trajectories have const $P$. -/
theorem henrysNoInt_integralCurve_const_P_of_eps_zero {W_fn : ℝ → ℝ → ℝ} {ε T P : ℝ → ℝ}
    {R a b : ℝ} (hT_pos : ∀ t ∈ Ioo a b, 0 < T t) (hW : ∀ T' > 0, ∀ P' : ℝ, W_fn T' P' =
      exp (-ε T' / (R * T'))) (hP_d : ∀ t ∈ Ioo a b, HasDerivAt P (partialSnd (uncurry W_fn)
      (T t, P t)) t) : ∀ t₁ ∈ Ioo a b, ∀ t₂ ∈ Ioo a b, P t₁ = P t₂ := by
  have hP0 t (ht : t ∈ Ioo a b) : HasDerivAt P 0 t := by
    have hd : partialSnd (uncurry W_fn) (T t, P t) = 0 := by
      rw [partialSnd_def, show (fun p : ℝ ↦ (uncurry W_fn) (T t, p)) = fun _ ↦
        exp (-ε (T t) / (R * T t)) from funext fun p ↦ hW (T t) (hT_pos t ht) p]; simp
    simpa [hd] using hP_d t ht
  exact fun t₁ ht₁ t₂ ht₂ ↦ isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo a b).isPreconnected
    (fun t ht ↦ (hP0 t ht).differentiableAt.differentiableWithinAt) (fun t ht ↦ (hP0 t ht).deriv)
    ht₁ ht₂

/-- Fixed-solvent extent rate along a path with velocity $\lambda (\cos\theta, \sin\theta)$
(`Lemma \label{henrys9nointeraction}` and `Lemma \label{fugacity9nointeraction}`). -/
theorem noInteraction_extentRate_eq_grad_dot_div {ι : Type*} [Fintype ι] {ν : ι → ℝ}
    {W : ℝ → ℝ → ℝ} {γ : ℝ → ℝ × ℝ × ℝ × (ι → ℝ)} {Ω : Set (ℝ × ℝ)} {ξ : ℝ → ℝ}
    {ξ' lam θ : ℝ} (hγ : IsSolventFeasiblePath false ν W γ) (hΩ : IsOpen Ω)
    (hW_cd : ContDiffOn ℝ 1 (uncurry W) Ω) (hp₀ : ((γ 0).1, (γ 0).2.1) ∈ Ω)
    (hT' : HasDerivWithinAt (fun t ↦ (γ t).1) (lam * cos θ) (Icc 0 1) 0) (hP' : HasDerivWithinAt
      (fun t ↦ (γ t).2.1) (lam * sin θ) (Icc 0 1) 0) (hξ0 : ξ 0 = 0) (hξ_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ i, (γ t).2.2.2 i = (γ 0).2.2.2 i + ξ t * ν i) (hξ' : HasDerivWithinAt ξ ξ' (Icc 0 1) 0)
    (hν : ν ≠ 0) : ξ' = lam * (partialFst (uncurry W) ((γ 0).1, (γ 0).2.1) * cos θ +
        partialSnd (uncurry W) ((γ 0).1, (γ 0).2.1) * sin θ) / (W (γ 0).1 (γ 0).2.1 *
      ((∑ i : ι, ν i ^ 2 / (γ 0).2.2.2 i) - (∑ i : ι, ν i) ^ 2 /
        ((γ 0).2.2.1 + ∑ i : ι, (γ 0).2.2.2 i))) := by
  have : Nonempty ι := let ⟨i₀, _⟩ := Function.ne_iff.mp hν; ⟨i₀⟩
  have h0 := left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have hn₀ := (hγ.2.1 0 h0).2.2.1; have hm₀ := (hγ.2.1 0 h0).2.2.2
  have hW₀ : W (γ 0).1 (γ 0).2.1 = activityQuotient (solventMoleFraction (γ 0).2.2.1
    (γ 0).2.2.2) ν := by simpa using hγ.2.2.2.2 0 h0
  have hLHS : HasDerivWithinAt (fun t ↦ W (γ t).1 (γ t).2.1) (lam * (partialFst (uncurry W)
      ((γ 0).1, (γ 0).2.1) * cos θ + partialSnd (uncurry W) ((γ 0).1, (γ 0).2.1) * sin θ))
      (Icc 0 1) 0 := by
    have hf := ((hW_cd.hasFDerivAt_of_partial_real hΩ hp₀).hasFDerivWithinAt.comp 0
      (hT'.prodMk hP') (mapsTo_univ _ _)).hasDerivWithinAt
    exact hf.congr_deriv (by simp [smul_eq_mul]; ring)
  have hRHS : HasDerivWithinAt (fun t ↦ W (γ t).1 (γ t).2.1) (W (γ 0).1 (γ 0).2.1 * ((∑ i : ι,
      ν i ^ 2 / (γ 0).2.2.2 i) - (∑ i : ι, ν i) ^ 2 / ((γ 0).2.2.1 + ∑ i : ι, (γ 0).2.2.2 i)) *
      ξ') (Icc 0 1) 0 := (((noInteraction_hasDerivAt_W hn₀ (γ 0).2.2.2 ν (by simpa using
    hm₀)).comp_hasDerivWithinAt_of_eq 0 hξ' hξ0.symm).congr (fun t ht ↦ by
      dsimp only [Function.comp_def]
      rw [show (fun i ↦ (γ 0).2.2.2 i + ξ t * ν i) = (γ t).2.2.2 from funext fun i ↦
        (hξ_eq t ht i).symm, ← hγ.2.2.1 t ht]; simpa using hγ.2.2.2.2 t ht)
    (by simp [hξ0, hW₀])).congr_deriv (by simp [hW₀])
  have hud := uniqueDiffOn_Icc zero_lt_one 0 h0
  exact eq_div_of_mul_eq (mul_pos (hW₀ ▸ activityQuotient_pos (solventMoleFraction_pos hn₀ hm₀) ν)
    (noInteraction_sum_sq_div_sub_sq_sum_div_pos hn₀ hm₀ hν)).ne'
    (by linarith [(hLHS.derivWithin hud).symm.trans (hRHS.derivWithin hud)])

/-- Fixed-solvent maximal reaction rate bound and parallel-gradient optimality
(`Lemma \label{henrys9nointeraction}` and `Lemma \label{fugacity9nointeraction}`). -/
theorem noInteraction_maximal_reaction_direction_parallel {ι : Type*} [Fintype ι] {ν : ι → ℝ}
    {W : ℝ → ℝ → ℝ} {γ : ℝ → ℝ × ℝ × ℝ × (ι → ℝ)} {Ω : Set (ℝ × ℝ)} {ξ : ℝ → ℝ} {ξ' lam θ : ℝ}
    (hγ : IsSolventFeasiblePath false ν W γ) (hΩ : IsOpen Ω) (hW_cd : ContDiffOn ℝ 1 (uncurry W)
      Ω) (hp₀ : ((γ 0).1, (γ 0).2.1) ∈ Ω) (hlam : 0 < lam) (hT' : HasDerivWithinAt (fun t ↦
      (γ t).1) (lam * cos θ) (Icc 0 1) 0) (hP' : HasDerivWithinAt (fun t ↦ (γ t).2.1) (lam * sin θ)
      (Icc 0 1) 0) (hξ0 : ξ 0 = 0) (hξ_eq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, (γ t).2.2.2 i =
      (γ 0).2.2.2 i + ξ t * ν i) (hξ' : HasDerivWithinAt ξ ξ' (Icc 0 1) 0) (hν : ν ≠ 0) (hg_ne :
      (partialFst (uncurry W) ((γ 0).1, (γ 0).2.1), partialSnd (uncurry W) ((γ 0).1, (γ 0).2.1)) ≠
      0) : let g : ℝ × ℝ := (partialFst (uncurry W) ((γ 0).1, (γ 0).2.1),
      partialSnd (uncurry W) ((γ 0).1, (γ 0).2.1))
    let S : ℝ := (∑ i : ι, ν i ^ 2 / (γ 0).2.2.2 i) -
      (∑ i : ι, ν i) ^ 2 / ((γ 0).2.2.1 + ∑ i : ι, (γ 0).2.2.2 i)
    |ξ'| ≤ lam * sqrt (g.1 ^ 2 + g.2 ^ 2) / (W (γ 0).1 (γ 0).2.1 * S) ∧ (|ξ'| = lam *
      sqrt (g.1 ^ 2 + g.2 ^ 2) / (W (γ 0).1 (γ 0).2.1 * S) ↔ (cos θ, sin θ) =
      (sqrt (g.1 ^ 2 + g.2 ^ 2))⁻¹ • g ∨ (cos θ, sin θ) = -((sqrt (g.1 ^ 2 + g.2 ^ 2))⁻¹ • g)) := by
  intro g S; have : Nonempty ι := let ⟨i₀, _⟩ := Function.ne_iff.mp hν; ⟨i₀⟩
  have h0 := left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have hn₀ := (hγ.2.1 0 h0).2.2.1; have hm₀ := (hγ.2.1 0 h0).2.2.2
  have hW₀ : W (γ 0).1 (γ 0).2.1 = activityQuotient (solventMoleFraction (γ 0).2.2.1
    (γ 0).2.2.2) ν := by simpa using hγ.2.2.2.2 0 h0
  have hWS := mul_pos (hW₀ ▸ activityQuotient_pos (solventMoleFraction_pos hn₀ hm₀) ν)
    (noInteraction_sum_sq_div_sub_sq_sum_div_pos hn₀ hm₀ hν)
  rw [show |ξ'| = lam * |g.1 * cos θ + g.2 * sin θ| / (W (γ 0).1 (γ 0).2.1 * S) by
    rw [noInteraction_extentRate_eq_grad_dot_div hγ hΩ hW_cd hp₀ hT' hP' hξ0 hξ_eq hξ' hν,
      abs_div, abs_mul, abs_of_pos hlam, abs_of_pos hWS]]
  refine ⟨div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (inner_unit_abs_le_norm g θ) hlam.le) hWS.le, ?_⟩
  simp_rw [div_eq_mul_inv]; exact (mul_left_inj' (inv_ne_zero hWS.ne')).trans
    ((mul_right_inj' hlam.ne').trans (inner_unit_abs_eq_norm_iff hg_ne θ))
end HenrysNoInteraction

end Papers.arxiv_2209_12363
