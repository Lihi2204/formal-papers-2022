module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. U. Jamilov, "A family of non-Volterra
   quadratic operators corresponding to permutations", arXiv:2210.05107,
   https://arxiv.org/abs/2210.05107v2, DOI: https://doi.org/10.46298/cm.10135. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.QuadraticStochastic.Hyperbolic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Papers.arxiv_2210_05107.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Basic Dynamics, Invariant Sets, Fixed Points, and Lyapunov Functions

This module formalizes Section 3 Propositions 3.2 and 3.3 and Corollary 3.4 of U. U. Jamilov,
*A family of non-Volterra quadratic operators corresponding to permutations* (`arXiv:2210.05107`,
*Communications in Mathematics* 31 (2023), Issue 1, pp. 31–44), using standard Lean axioms.

## Main results

- **Proposition 3.2** (`fMap_iterate`, `prop_f_i`, `prop_f_i_Icc`, `prop_f_ii`,
  `prop_f_ii_spectral_repelling`, `prop_f_ii_spectral_attracting`, `prop_f_iii`,
  `prop_f_iii_minimalPeriod`, `prop_f_iv`): explicit iteration formula, fixed points, repelling
  and attracting character (both via one-dimensional derivative and via canonical Devaney spectral
  definitions in `PaperLib.Dynamics.QuadraticStochastic.Hyperbolic`), absence of non-fixed
  periodic points, and asymptotic convergence of `fMap x = 2 x^2 - 2 x + 1`.
- **Proposition 3.3** (`prop_proper_i_gammaBeta`, `prop_proper_i_M_mu`, `prop_proper_i_M_nu`,
  `prop_proper_ii`, `prop_proper_ii_alpha_one`, `prop_proper_ii_counterexample_alpha_one`,
  `prop_proper_iii_upperSimplex`, `prop_proper_iv_upperSimplex`,
  `prop_proper_iii_counterexample_fullSimplex`, `prop_proper_iv_counterexample_fullSimplex`):
  invariant subsets, sharp fixed-point classification for $\alpha \in [0, 1)$ and $\alpha = 1$
  together with a counterexample at $\alpha = 1$, and sharp Lyapunov properties on the
  forward-invariant half-simplex `upperSimplex` together with full-simplex and interior
  counterexamples.
- **Corollary 3.4** (`cor_lyapunov_fixedComb_upperSimplex`, `cor_lyapunov_cycleComb_upperSimplex`,
  `cor_lyapunov_combinations_counterexample_fullSimplex`): nonnegative linear combinations of the
  fixed-coordinate and cycle-sum functionals as Lyapunov functions on `upperSimplex`, together
  with full-simplex and interior counterexamples.
-/

public section

namespace Papers.arxiv_2210_05107

open Filter Dynamics
open scoped Topology BigOperators

/-! ### 1. Dynamics of the One-Dimensional Map `fMap` (Proposition 3.2) -/

section MapF

/-- Closed-form iteration formula for `fMap`:
$f^k(x) = \frac{1 + (2x - 1)^{2^k}}{2}$ for all $x \in \mathbb{R}$ and $k \in \mathbb{N}$. -/
theorem fMap_iterate (x : ℝ) (k : ℕ) :
    fMap^[k] x = (1 + (2 * x - 1) ^ (2 ^ k)) / 2 := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, fMap_apply]
    have hpow : (2 * x - 1) ^ (2 ^ (k + 1)) = ((2 * x - 1) ^ (2 ^ k)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hpow]
    ring

/-- Fixed points of `fMap` on $\mathbb{R}$: $\mathrm{Fix}(f) = \{1, 1/2\}$. -/
theorem prop_f_i : {x : ℝ | Function.IsFixedPt fMap x} = {1, 1 / 2} := by
  ext x
  simp only [Set.mem_ofPred_eq, Function.IsFixedPt, fMap_apply, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · intro h
    have hfac : (x - 1) * (2 * x - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

/-- Fixed points of `fMap` on $[0, 1]$: $\mathrm{Fix}(f) \cap [0, 1] = \{1, 1/2\}$. -/
theorem prop_f_i_Icc :
    {x ∈ Set.Icc (0 : ℝ) 1 | Function.IsFixedPt fMap x} = {1, 1 / 2} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hfix⟩
    have hmem : x ∈ ({1, 1 / 2} : Set ℝ) := by
      rw [← prop_f_i]
      exact hfix
    simpa using hmem
  · rintro (rfl | rfl)
    · refine ⟨by norm_num, ?_⟩
      simp [Function.IsFixedPt, fMap_apply]
    · refine ⟨by norm_num, ?_⟩
      simp only [Function.IsFixedPt, fMap_apply]
      norm_num

/-- Derivative of `fMap` at any real point $x$: $f'(x) = 4x - 2$. -/
theorem hasDerivAt_fMap (x : ℝ) : HasDerivAt fMap (4 * x - 2) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (2 * (2 * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul 2
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) (2 * 1) x :=
    (hasDerivAt_id x).const_mul 2
  have h3 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2 - 2 * t + 1)
      (2 * (2 * x ^ (2 - 1)) - 2 * 1 + 0) x :=
    (h1.sub h2).add (hasDerivAt_const x (1 : ℝ))
  have hfun : (fun t : ℝ ↦ 2 * t ^ 2 - 2 * t + 1) = fMap := by
    ext t
    rw [fMap_apply]
  rw [hfun] at h3
  convert h3 using 1
  ring

/-- Pointwise formula `deriv fMap x = 4 * x - 2`. -/
theorem deriv_fMap (x : ℝ) : deriv fMap x = 4 * x - 2 :=
  (hasDerivAt_fMap x).deriv

private lemma hasFDerivAt_fMap_finOne (a : ℝ) :
    HasFDerivAt (fun v : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ fMap (v 0))
      (Matrix.mulVecLin ((4 * a - 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).toContinuousLinearMap
      (fun _ : Fin 1 ↦ a) := by
  have hproj :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).hasFDerivAt
      (x := fun _ : Fin 1 ↦ a)
  have hcomp := (hasDerivAt_fMap a).hasFDerivAt.comp (fun _ : Fin 1 ↦ a) hproj
  have hpi := hasFDerivAt_pi.mpr fun _ : Fin 1 ↦ hcomp
  have hmap :
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        (ContinuousLinearMap.toSpanSingleton ℝ (4 * a - 2)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1))) =
      (Matrix.mulVecLin ((4 * a - 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).toContinuousLinearMap := by
    ext v i
    fin_cases i
    simp [mul_comm]
  rw [← hmap]
  exact hpi

/-- In the canonical Devaney spectral framework on `Fin 1 → ℝ`, the fixed point `1` of `fMap` is
spectrally repelling. -/
theorem prop_f_ii_spectral_repelling :
    IsSpectralRepellingFixedPt (fun v : Fin 1 → ℝ ↦ fun _ ↦ fMap (v 0)) (fun _ ↦ 1) := by
  refine isSpectralRepellingFixedPt_of_hasFDerivAt
    (J := (4 * (1 : ℝ) - 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ?_ (hasFDerivAt_fMap_finOne 1) ?_
  · ext i
    simp [fMap_apply]
  · intro μ hμ
    rw [spectrum_smul_one_map_ofRealHom] at hμ
    rcases Set.mem_singleton_iff.mp hμ with rfl
    norm_num

/-- In the canonical Devaney spectral framework on `Fin 1 → ℝ`, the fixed point `1 / 2` of `fMap`
is spectrally attracting. -/
theorem prop_f_ii_spectral_attracting :
    IsSpectralAttractingFixedPt (fun v : Fin 1 → ℝ ↦ fun _ ↦ fMap (v 0)) (fun _ ↦ 1 / 2) := by
  refine isSpectralAttractingFixedPt_of_hasFDerivAt
    (J := (4 * (1 / 2 : ℝ) - 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ?_
    (hasFDerivAt_fMap_finOne (1 / 2)) ?_
  · ext i
    simp only [fMap_apply]
    norm_num
  · intro μ hμ
    rw [spectrum_smul_one_map_ofRealHom] at hμ
    rcases Set.mem_singleton_iff.mp hμ with rfl
    norm_num

/-- Derivative and Devaney spectral classification of the fixed points `1` (repelling) and `1 / 2`
(attracting) of `fMap`. -/
theorem prop_f_ii :
    (deriv fMap 1 = 2 ∧ 1 < |deriv fMap 1|) ∧
    (deriv fMap (1 / 2) = 0 ∧ |deriv fMap (1 / 2)| < 1) ∧
    IsSpectralRepellingFixedPt (fun v : Fin 1 → ℝ ↦ fun _ ↦ fMap (v 0)) (fun _ ↦ 1) ∧
    IsSpectralAttractingFixedPt (fun v : Fin 1 → ℝ ↦ fun _ ↦ fMap (v 0)) (fun _ ↦ 1 / 2) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, prop_f_ii_spectral_repelling, prop_f_ii_spectral_attracting⟩
  · rw [deriv_fMap]; norm_num
  · rw [deriv_fMap]; norm_num
  · rw [deriv_fMap]; norm_num
  · rw [deriv_fMap]; norm_num

/-- Absence of non-fixed periodic points of `fMap`: for any $k \ge 2$ and any $x \in \mathbb{R}$,
every $k$-periodic point of `fMap` is already a fixed point. -/
theorem prop_f_iii {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hper : Function.IsPeriodicPt fMap k x) :
    Function.IsFixedPt fMap x := by
  have heq : (1 + (2 * x - 1) ^ (2 ^ k)) / 2 = x := by
    rw [← fMap_iterate]
    exact hper
  set u : ℝ := 2 * x - 1
  have hu : u ^ (2 ^ k) = u := by linarith
  have heven : Even (2 ^ k) := by
    refine ⟨2 ^ (k - 1), ?_⟩
    have h1 : k = k - 1 + 1 := (Nat.sub_add_cancel (by omega)).symm
    conv_lhs => rw [h1, pow_succ]
    ring
  have hunonneg : 0 ≤ u := by
    rw [← hu]
    exact heven.pow_nonneg u
  have hpow_ge : 2 ≤ 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hu01 : u = 0 ∨ u = 1 := by
    rcases hunonneg.eq_or_lt with h0 | hpos
    · exact Or.inl h0.symm
    · right
      have hne : 2 ^ k - 1 ≠ 0 := by omega
      have hpow1 : u ^ (2 ^ k - 1) = 1 := by
        have hmul : u * u ^ (2 ^ k - 1) = u * 1 := by
          rw [mul_one, ← pow_succ', Nat.sub_add_cancel (by omega), hu]
        exact mul_left_cancel₀ hpos.ne' hmul
      rcases lt_trichotomy u 1 with hlt | heq1 | hgt
      · exfalso
        have : u ^ (2 ^ k - 1) < 1 := pow_lt_one₀ hunonneg hlt hne
        linarith
      · exact heq1
      · exfalso
        have : 1 < u ^ (2 ^ k - 1) := one_lt_pow₀ hgt hne
        linarith
  rcases hu01 with h0 | h1
  · have hx : x = 1 / 2 := by linarith
    rw [hx]
    simp only [Function.IsFixedPt, fMap_apply]
    norm_num
  · have hx : x = 1 := by linarith
    rw [hx]
    simp [Function.IsFixedPt, fMap_apply]

/-- Equivalently, no real point has minimal period $\ge 2$ under `fMap`. -/
theorem prop_f_iii_minimalPeriod (x : ℝ) : ¬ (2 ≤ Function.minimalPeriod fMap x) := by
  intro hge
  have hfix : Function.IsFixedPt fMap x :=
    prop_f_iii hge (Function.isPeriodicPt_minimalPeriod fMap x)
  rw [Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix] at hge
  omega

/-- Convergence of iterates of `fMap` on $(0, 1)$ to $1/2$, together with boundary values
$f(0) = f(1) = 1$. -/
theorem prop_f_iv :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun k : ℕ ↦ fMap^[k] x) atTop (𝓝 (1 / 2))) ∧
    fMap 0 = 1 ∧ fMap 1 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have habs : |2 * x - 1| < 1 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hpow : Tendsto (fun m : ℕ ↦ (2 * x - 1) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
    have h2k : Tendsto (fun k : ℕ ↦ 2 ^ k) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦
        ⟨b, fun k hk ↦ le_trans hk (le_of_lt Nat.lt_two_pow_self)⟩
    have hsub : Tendsto (fun k : ℕ ↦ (2 * x - 1) ^ (2 ^ k)) atTop (𝓝 0) :=
      hpow.comp h2k
    have hlim : Tendsto (fun k : ℕ ↦ (1 + (2 * x - 1) ^ (2 ^ k)) / 2) atTop
        (𝓝 ((1 + 0) / 2)) :=
      (tendsto_const_nhds.add hsub).div_const 2
    have heq : (fun k : ℕ ↦ fMap^[k] x) = fun k : ℕ ↦ (1 + (2 * x - 1) ^ (2 ^ k)) / 2 := by
      ext k
      exact fMap_iterate x k
    rw [heq]
    simpa using hlim
  · simp [fMap_apply]
  · simp [fMap_apply]

end MapF

/-! ### 2. Invariant Sets, Fixed Points, and Lyapunov Functions (Proposition 3.3) -/

section PropProper

/-- Forward invariance of the zero face $\Gamma_\beta$ for any subset $\beta$ of fixed points of
$\pi$. -/
theorem prop_proper_i_gammaBeta {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {β : Set (Fin n)} (hβ : ∀ i ∈ β, i ∉ π.support) :
    Set.MapsTo (convexPermQSO π α hα) (invariantZeroFace β) (invariantZeroFace β) := by
  intro x hx
  rw [mem_invariantZeroFace_iff] at hx ⊢
  refine ⟨(convexPermQSO π α hα).apply_mem_simplex hx.1, ?_⟩
  intro i hi
  rw [convexPermQSO_apply_castSucc_of_notMem_support π hα x (hβ i hi), hx.2 i hi, mul_zero]

/-- Forward invariance of the cycle-sum level set $M_{\mu, \tau}$ for any cycle factor
$\tau \in \mathrm{cycles}(\pi)$ and any $\mu \in \mathbb{R}$. -/
theorem prop_proper_i_M_mu {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ π.cycleFactorsFinset)
    (μ : ℝ) :
    Set.MapsTo (convexPermQSO π α hα) (invariantCycleLevel τ μ) (invariantCycleLevel τ μ) := by
  intro x hx
  rw [mem_invariantCycleLevel_iff] at hx ⊢
  refine ⟨(convexPermQSO π α hα).apply_mem_simplex hx.1, ?_, ?_⟩
  · rw [cycleSum_convexPermQSO π hα hτ x, hx.2.1, hx.2.2]
    ring
  · rw [convexPermQSO_apply_last_eq_fMap π hα hx.1, hx.2.2, fMap_apply]
    norm_num

/-- Forward invariance of the cycle-ratio set $M_{\nu, \tau_1, \tau_2}$ for any cycle factors
$\tau_1, \tau_2 \in \mathrm{cycles}(\pi)$ and any $\nu \in \mathbb{R}$. -/
theorem prop_proper_i_M_nu {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {τ₁ τ₂ : Equiv.Perm (Fin n)}
    (hτ₁ : τ₁ ∈ π.cycleFactorsFinset) (hτ₂ : τ₂ ∈ π.cycleFactorsFinset) (ν : ℝ) :
    Set.MapsTo (convexPermQSO π α hα) (invariantCycleRatio τ₁ τ₂ ν)
      (invariantCycleRatio τ₁ τ₂ ν) := by
  intro x hx
  rw [mem_invariantCycleRatio_iff] at hx ⊢
  refine ⟨(convexPermQSO π α hα).apply_mem_simplex hx.1, ?_⟩
  rw [cycleSum_convexPermQSO π hα hτ₁ x, cycleSum_convexPermQSO π hα hτ₂ x, hx.2]
  ring

private lemma isFixedPt_convexPermQSO_lastVertex {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Function.IsFixedPt (convexPermQSO π α hα) (lastVertex n) := by
  ext j
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · rw [convexPermQSO_apply_last_eq_fMap π hα (lastVertex_mem_simplex n), lastVertex_last,
      fMap_apply]
    norm_num
  · rw [convexPermQSO_apply_castSucc π hα, lastVertex_castSucc, lastVertex_castSucc]
    ring

private lemma coord_eq_of_zpow_cycle {n : ℕ} {π τ : Equiv.Perm (Fin n)}
    (hτ : τ ∈ π.cycleFactorsFinset) {x : Fin (n + 1) → ℝ}
    (hinv : ∀ k : Fin n, x (Fin.castSucc (π k)) = x (Fin.castSucc k)) :
    ∀ (z : ℤ) (k : Fin n), k ∈ τ.support →
      (τ ^ z) k ∈ τ.support ∧ x (Fin.castSucc ((τ ^ z) k)) = x (Fin.castSucc k) := by
  have hagree : ∀ a ∈ τ.support, τ a = π a := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hτ).2
  have hstep : ∀ a ∈ τ.support, τ a ∈ τ.support ∧ x (Fin.castSucc (τ a)) = x (Fin.castSucc a) := by
    intro a ha
    refine ⟨Equiv.Perm.apply_mem_support.mpr ha, ?_⟩
    rw [hagree a ha, hinv a]
  have hstep_inv :
      ∀ a ∈ τ.support, τ⁻¹ a ∈ τ.support ∧ x (Fin.castSucc (τ⁻¹ a)) = x (Fin.castSucc a) := by
    intro a ha
    have hτinv : τ (τ⁻¹ a) = a := by
      change (τ * τ⁻¹) a = a
      simp
    have hmem : τ⁻¹ a ∈ τ.support := by
      rw [← Equiv.Perm.apply_mem_support, hτinv]
      exact ha
    refine ⟨hmem, ?_⟩
    have h1 := (hstep (τ⁻¹ a) hmem).2
    rw [hτinv] at h1
    exact h1.symm
  intro z
  refine Int.induction_on z ?_ ?_ ?_
  · intro k hk
    simp [hk]
  · intro m ih k hk
    obtain ⟨hmem, heq⟩ := ih k hk
    obtain ⟨hmem', heq'⟩ := hstep ((τ ^ (m : ℤ)) k) hmem
    have hpow' : (τ ^ (1 + (m : ℤ))) k = τ ((τ ^ (m : ℤ)) k) := by
      rw [zpow_one_add, Equiv.Perm.coe_mul, Function.comp_apply]
    rw [add_comm (m : ℤ) 1, hpow']
    exact ⟨hmem', heq'.trans heq⟩
  · intro m ih k hk
    obtain ⟨hmem, heq⟩ := ih k hk
    obtain ⟨hmem', heq'⟩ := hstep_inv ((τ ^ (-(m : ℤ))) k) hmem
    have hpow : (τ ^ (-(m : ℤ) - 1)) k = τ⁻¹ ((τ ^ (-(m : ℤ))) k) := by
      have : (-(m : ℤ) - 1) = -1 + (-(m : ℤ)) := by ring
      rw [this, zpow_add, zpow_neg_one, Equiv.Perm.coe_mul, Function.comp_apply]
    rw [hpow]
    exact ⟨hmem', heq'.trans heq⟩

/-- Fixed-point classification of `convexPermQSO π α hα` for $\alpha \in [0, 1)$:
$\mathrm{Fix}(V_\alpha) = X \cup \{\mathbf{e}_m\}$. -/
theorem prop_proper_ii {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hα1 : α < 1) :
    {x ∈ simplex (Fin (n + 1)) | Function.IsFixedPt (convexPermQSO π α hα) x} =
      fixedManifold π ∪ {lastVertex n} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_union, mem_fixedManifold_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hfix⟩
    have hlast_fix : Function.IsFixedPt fMap (x (Fin.last n)) := by
      have h := congrFun hfix (Fin.last n)
      rwa [convexPermQSO_apply_last_eq_fMap π hα hx] at h
    have hlast_cases : x (Fin.last n) = 1 ∨ x (Fin.last n) = 1 / 2 := by
      have hmem : x (Fin.last n) ∈ ({1, 1 / 2} : Set ℝ) := by
        rw [← prop_f_i]
        exact hlast_fix
      simpa using hmem
    rcases hlast_cases with h1 | hhalf
    · right
      exact (eq_lastVertex_iff_last_eq_one hx).mpr h1
    · left
      refine ⟨hx, ?_, hhalf⟩
      have hinv : ∀ k : Fin n, x (Fin.castSucc (π k)) = x (Fin.castSucc k) := by
        intro k
        have hk := congrFun hfix (Fin.castSucc k)
        rw [convexPermQSO_apply_castSucc π hα, hhalf] at hk
        have hfac : (1 - α) * (x (Fin.castSucc (π k)) - x (Fin.castSucc k)) = 0 := by linarith
        have hne : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα1)
        have hdiff : x (Fin.castSucc (π k)) - x (Fin.castSucc k) = 0 :=
          (mul_eq_zero.mp hfac).resolve_left hne
        linarith
      intro τ hτ k hk l hl
      have hcyc : τ.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hτ).1
      obtain ⟨z, hz⟩ := hcyc.sameCycle (Equiv.Perm.mem_support.mp hk)
        (Equiv.Perm.mem_support.mp hl)
      have heq := (coord_eq_of_zpow_cycle hτ hinv z k hk).2
      rw [hz] at heq
      exact heq.symm
  · rintro (⟨hx, hconst, hhalf⟩ | rfl)
    · refine ⟨hx, ?_⟩
      ext j
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · rw [convexPermQSO_apply_last_eq_fMap π hα hx, hhalf, fMap_apply]
        norm_num
      · rw [convexPermQSO_apply_castSucc π hα, hhalf]
        have hpi : x (Fin.castSucc (π k)) = x (Fin.castSucc k) := by
          by_cases hk : k ∈ π.support
          · obtain ⟨τ, hτ, hkτ⟩ :=
              Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hk
            have hagree : τ k = π k :=
              (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hτ).2 k hkτ
            have hπk : π k ∈ τ.support := by
              rw [← hagree]
              exact Equiv.Perm.apply_mem_support.mpr hkτ
            exact (hconst τ hτ k hkτ (π k) hπk).symm
          · rw [Equiv.Perm.notMem_support.mp hk]
        rw [hpi]
        ring
    · exact ⟨lastVertex_mem_simplex n, isFixedPt_convexPermQSO_lastVertex π hα⟩

/-- Complete fixed-point classification of `convexPermQSO π 1` at $\alpha = 1$:
$\mathrm{Fix}(V_1) = \{x \in S^n : x_m = 1/2\} \cup \{\mathbf{e}_m\}$. -/
theorem prop_proper_ii_alpha_one {n : ℕ} (π : Equiv.Perm (Fin n))
    (h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.mpr zero_le_one) :
    {x ∈ simplex (Fin (n + 1)) | Function.IsFixedPt (convexPermQSO π 1 h1) x} =
      {x ∈ simplex (Fin (n + 1)) | x (Fin.last n) = 1 / 2} ∪ {lastVertex n} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hfix⟩
    have hlast_fix : Function.IsFixedPt fMap (x (Fin.last n)) := by
      have h := congrFun hfix (Fin.last n)
      rwa [convexPermQSO_apply_last_eq_fMap π h1 hx] at h
    have hlast_cases : x (Fin.last n) = 1 ∨ x (Fin.last n) = 1 / 2 := by
      have hmem : x (Fin.last n) ∈ ({1, 1 / 2} : Set ℝ) := by
        rw [← prop_f_i]
        exact hlast_fix
      simpa using hmem
    rcases hlast_cases with heq1 | hhalf
    · right
      exact (eq_lastVertex_iff_last_eq_one hx).mpr heq1
    · left
      exact ⟨hx, hhalf⟩
  · rintro (⟨hx, hhalf⟩ | rfl)
    · refine ⟨hx, ?_⟩
      ext j
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · rw [convexPermQSO_apply_last_eq_fMap π h1 hx, hhalf, fMap_apply]
        norm_num
      · rw [convexPermQSO_apply_castSucc π h1, hhalf]
        ring
    · exact ⟨lastVertex_mem_simplex n, isFixedPt_convexPermQSO_lastVertex π h1⟩

/-- Counterexample showing that the fixed-point description $\mathrm{Fix}(V_\alpha) =
X \cup \{\mathbf{e}_m\}$ fails at $\alpha = 1$: on $S^2$ (`Fin 3`) with $\pi = (0\ 1)$, the
interior point $(1/3, 1/6, 1/2)$ is a fixed point of $V_1$ outside $X \cup \{\mathbf{e}_3\}$. -/
theorem prop_proper_ii_counterexample_alpha_one
    (h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.mpr zero_le_one) :
    let π : Equiv.Perm (Fin 2) := Equiv.swap (0 : Fin 2) 1
    let x : Fin 3 → ℝ := ![(1 / 3 : ℝ), 1 / 6, 1 / 2]
    π ≠ 1 ∧
    x ∈ simplexInterior (Fin 3) ∧
    Function.IsFixedPt (convexPermQSO π 1 h1) x ∧
    x ∉ fixedManifold π ∪ {lastVertex 2} ∧
    {y ∈ simplex (Fin 3) | Function.IsFixedPt (convexPermQSO π 1 h1) y} ≠
      fixedManifold π ∪ {lastVertex 2} := by
  intro π x
  have hπne : π ≠ 1 := by
    intro h
    have h0 : π 0 = (1 : Equiv.Perm (Fin 2)) 0 := congrFun (congrArg DFunLike.coe h) 0
    simp [π] at h0
  have hx_mem : x ∈ simplex (Fin 3) := by
    rw [mem_simplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [x]
    · rw [Fin.sum_univ_three]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
  have hx_int : x ∈ simplexInterior (Fin 3) := by
    rw [mem_simplexInterior_iff]
    refine ⟨hx_mem, fun i ↦ ?_⟩
    fin_cases i <;> simp [x]
  have hx_fix : Function.IsFixedPt (convexPermQSO π 1 h1) x := by
    have hmem : x ∈ {y ∈ simplex (Fin 3) | y (Fin.last 2) = 1 / 2} ∪ {lastVertex 2} := by
      left
      refine ⟨hx_mem, ?_⟩
      simp [x]
    rw [← prop_proper_ii_alpha_one π h1] at hmem
    exact hmem.2
  have hx_not_mem : x ∉ fixedManifold π ∪ {lastVertex 2} := by
    rintro (hX | hV)
    · rw [mem_fixedManifold_iff] at hX
      have hcyc : π.IsCycle := Equiv.Perm.isCycle_swap (by decide : (0 : Fin 2) ≠ 1)
      have hπfac : π ∈ π.cycleFactorsFinset := by
        rw [hcyc.cycleFactorsFinset_eq_singleton]
        exact Finset.mem_singleton_self π
      have h0supp : (0 : Fin 2) ∈ π.support := by
        rw [Equiv.Perm.mem_support]
        decide
      have h1supp : (1 : Fin 2) ∈ π.support := by
        rw [Equiv.Perm.mem_support]
        decide
      have heq := hX.2.1 π hπfac 0 h0supp 1 h1supp
      simp [x] at heq
    · rw [Set.mem_singleton_iff] at hV
      have h2 := congrFun hV (Fin.last 2)
      rw [lastVertex_last] at h2
      simp [x] at h2
  refine ⟨hπne, hx_int, hx_fix, hx_not_mem, ?_⟩
  intro hEq
  apply hx_not_mem
  rw [← hEq]
  exact ⟨hx_mem, hx_fix⟩

/-- For every cycle factor $\tau \in \mathrm{cycles}(\pi)$, the cycle sum $\varphi_\tau$ is a
Lyapunov function (monotone nondecreasing) on `upperSimplex n`, and hence along every simplex
trajectory starting from step $t \ge 1$. -/
theorem prop_proper_iii_upperSimplex {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ π.cycleFactorsFinset) :
    IsLyapunovOn (convexPermQSO π α hα) (upperSimplex n) (cycleSum τ) ∧
    (∀ x ∈ upperSimplex n, cycleSum τ x ≤ cycleSum τ (convexPermQSO π α hα x)) ∧
    (∀ x ∈ simplex (Fin (n + 1)), ∀ t : ℕ, 1 ≤ t →
      cycleSum τ ((convexPermQSO π α hα)^[t] x) ≤
        cycleSum τ ((convexPermQSO π α hα)^[t + 1] x)) := by
  have hmono : ∀ x ∈ upperSimplex n, cycleSum τ x ≤ cycleSum τ (convexPermQSO π α hα x) := by
    intro x hx
    rw [mem_upperSimplex_iff] at hx
    rw [cycleSum_convexPermQSO π hα hτ x]
    have hnonneg : 0 ≤ cycleSum τ x := by
      rw [cycleSum_def]
      exact Finset.sum_nonneg fun k _ ↦ nonneg_of_mem_simplex hx.1 (Fin.castSucc k)
    nlinarith [hx.2]
  refine ⟨isLyapunovOn_iff.mpr ⟨(continuous_cycleSum τ).continuousOn, Or.inl hmono⟩, hmono, ?_⟩
  intro x hx t ht
  rw [Function.iterate_succ_apply']
  exact hmono _ (convexPermQSO_iterate_mem_upperSimplex π hα hx ht)

/-- For every fixed coordinate $k \notin \mathrm{supp}(\pi)$, $\phi_k(x) = x_k$ is a Lyapunov
function (monotone nondecreasing) on `upperSimplex n`, and hence along every simplex trajectory
starting from step $t \ge 1$. -/
theorem prop_proper_iv_upperSimplex {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {k : Fin n} (hk : k ∉ π.support) :
    IsLyapunovOn (convexPermQSO π α hα) (upperSimplex n) (fixedCoord k) ∧
    (∀ x ∈ upperSimplex n, fixedCoord k x ≤ fixedCoord k (convexPermQSO π α hα x)) ∧
    (∀ x ∈ simplex (Fin (n + 1)), ∀ t : ℕ, 1 ≤ t →
      fixedCoord k ((convexPermQSO π α hα)^[t] x) ≤
        fixedCoord k ((convexPermQSO π α hα)^[t + 1] x)) := by
  have hmono : ∀ x ∈ upperSimplex n, fixedCoord k x ≤ fixedCoord k (convexPermQSO π α hα x) := by
    intro x hx
    rw [mem_upperSimplex_iff] at hx
    rw [fixedCoord_apply, fixedCoord_apply,
      convexPermQSO_apply_castSucc_of_notMem_support π hα x hk]
    have hnonneg : 0 ≤ x (Fin.castSucc k) := nonneg_of_mem_simplex hx.1 (Fin.castSucc k)
    nlinarith [hx.2]
  refine ⟨isLyapunovOn_iff.mpr ⟨(continuous_fixedCoord k).continuousOn, Or.inl hmono⟩, hmono, ?_⟩
  intro x hx t ht
  rw [Function.iterate_succ_apply']
  exact hmono _ (convexPermQSO_iterate_mem_upperSimplex π hα hx ht)

private lemma witness_x1_mem_simplexInterior :
    (![(1 / 4 : ℝ), 1 / 4, 1 / 4, 1 / 4] : Fin 4 → ℝ) ∈ simplexInterior (Fin 4) := by
  rw [mem_simplexInterior_iff, mem_simplex_iff]
  refine ⟨⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_⟩
  · fin_cases i <;> norm_num
  · rw [Fin.sum_univ_four]
    norm_num
  · fin_cases i <;> norm_num

private lemma witness_x2_mem_simplexInterior :
    (![(1 / 12 : ℝ), 1 / 12, 1 / 12, 3 / 4] : Fin 4 → ℝ) ∈ simplexInterior (Fin 4) := by
  rw [mem_simplexInterior_iff, mem_simplex_iff]
  refine ⟨⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_⟩
  · fin_cases i <;> norm_num
  · rw [Fin.sum_univ_four]
    norm_num
  · fin_cases i <;> norm_num

private lemma swap01_fin3_mem_cycleFactorsFinset :
    (Equiv.swap (0 : Fin 3) 1) ∈ (Equiv.swap (0 : Fin 3) 1).cycleFactorsFinset := by
  have hcyc : (Equiv.swap (0 : Fin 3) 1).IsCycle :=
    Equiv.Perm.isCycle_swap (by decide : (0 : Fin 3) ≠ 1)
  rw [hcyc.cycleFactorsFinset_eq_singleton]
  exact Finset.mem_singleton_self _

private lemma swap01_fin3_support :
    (Equiv.swap (0 : Fin 3) 1).support = {0, 1} := by
  ext i
  fin_cases i <;> simp

private lemma two_notMem_swap01_fin3_support :
    (2 : Fin 3) ∉ (Equiv.swap (0 : Fin 3) 1).support := by
  rw [swap01_fin3_support]
  decide

private lemma swap01_fin3_ne_one : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by
  intro h
  have h0 : Equiv.swap (0 : Fin 3) 1 0 = (1 : Equiv.Perm (Fin 3)) 0 :=
    congrFun (congrArg DFunLike.coe h) 0
  simp at h0

/-- Counterexample showing that the cycle sum $\varphi_\pi$ is not a global Lyapunov function on
the full simplex: on $S^3$ (`Fin 4`) with $\pi = (0\ 1) \neq 1$ and any $\alpha \in [0, 1]$,
$\varphi_\pi$ is neither a Lyapunov function on `simplex (Fin 4)` nor even on
`simplexInterior (Fin 4)`. -/
theorem prop_proper_iii_counterexample_fullSimplex {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    let π : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
    π ≠ 1 ∧
    π ∈ π.cycleFactorsFinset ∧
    ¬ IsLyapunovOn (convexPermQSO π α hα) (simplexInterior (Fin 4)) (cycleSum π) ∧
    ¬ IsLyapunov (convexPermQSO π α hα) (cycleSum π) := by
  intro π
  have hπfac : π ∈ π.cycleFactorsFinset := swap01_fin3_mem_cycleFactorsFinset
  let x₁ : Fin 4 → ℝ := ![(1 / 4 : ℝ), 1 / 4, 1 / 4, 1 / 4]
  let x₂ : Fin 4 → ℝ := ![(1 / 12 : ℝ), 1 / 12, 1 / 12, 3 / 4]
  have hx₁_int : x₁ ∈ simplexInterior (Fin 4) := witness_x1_mem_simplexInterior
  have hx₂_int : x₂ ∈ simplexInterior (Fin 4) := witness_x2_mem_simplexInterior
  have hdec : cycleSum π (convexPermQSO π α hα x₁) < cycleSum π x₁ := by
    rw [cycleSum_convexPermQSO π hα hπfac x₁, cycleSum_def, swap01_fin3_support]
    simp only [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), x₁, Fin.last, Fin.castSucc]
    norm_num
  have hinc : cycleSum π x₂ < cycleSum π (convexPermQSO π α hα x₂) := by
    rw [cycleSum_convexPermQSO π hα hπfac x₂, cycleSum_def, swap01_fin3_support]
    simp only [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), x₂, Fin.last, Fin.castSucc]
    norm_num
  have hnot_int : ¬ IsLyapunovOn (convexPermQSO π α hα) (simplexInterior (Fin 4)) (cycleSum π) := by
    intro hL
    rcases (isLyapunovOn_iff.mp hL).2 with hge | hle
    · linarith [hge x₁ hx₁_int]
    · linarith [hle x₂ hx₂_int]
  have hnot_full : ¬ IsLyapunov (convexPermQSO π α hα) (cycleSum π) := by
    intro hL
    rcases (isLyapunov_iff.mp hL).2 with hge | hle
    · linarith [hge x₁ (mem_simplexInterior_iff.mp hx₁_int).1]
    · linarith [hle x₂ (mem_simplexInterior_iff.mp hx₂_int).1]
  exact ⟨swap01_fin3_ne_one, hπfac, hnot_int, hnot_full⟩

/-- Counterexample showing that a fixed-coordinate functional $\phi_k$ is not a global Lyapunov
function on the full simplex: on $S^3$ (`Fin 4`) with $\pi = (0\ 1) \neq 1$, fixed index
$2 \notin \mathrm{supp}(\pi)$, and any $\alpha \in [0, 1]$, $\phi_2(x) = x_2$ is neither a Lyapunov
function on `simplex (Fin 4)` nor even on `simplexInterior (Fin 4)`. -/
theorem prop_proper_iv_counterexample_fullSimplex {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    let π : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
    π ≠ 1 ∧
    (2 : Fin 3) ∉ π.support ∧
    ¬ IsLyapunovOn (convexPermQSO π α hα) (simplexInterior (Fin 4)) (fixedCoord (2 : Fin 3)) ∧
    ¬ IsLyapunov (convexPermQSO π α hα) (fixedCoord (2 : Fin 3)) := by
  intro π
  have h2 : (2 : Fin 3) ∉ π.support := two_notMem_swap01_fin3_support
  let x₁ : Fin 4 → ℝ := ![(1 / 4 : ℝ), 1 / 4, 1 / 4, 1 / 4]
  let x₂ : Fin 4 → ℝ := ![(1 / 12 : ℝ), 1 / 12, 1 / 12, 3 / 4]
  have hx₁_int : x₁ ∈ simplexInterior (Fin 4) := witness_x1_mem_simplexInterior
  have hx₂_int : x₂ ∈ simplexInterior (Fin 4) := witness_x2_mem_simplexInterior
  have hdec : fixedCoord (2 : Fin 3) (convexPermQSO π α hα x₁) < fixedCoord (2 : Fin 3) x₁ := by
    rw [fixedCoord_apply, fixedCoord_apply,
      convexPermQSO_apply_castSucc_of_notMem_support π hα x₁ h2]
    simp only [x₁, Fin.last, Fin.castSucc]
    norm_num
  have hinc : fixedCoord (2 : Fin 3) x₂ < fixedCoord (2 : Fin 3) (convexPermQSO π α hα x₂) := by
    rw [fixedCoord_apply, fixedCoord_apply,
      convexPermQSO_apply_castSucc_of_notMem_support π hα x₂ h2]
    simp only [x₂, Fin.last, Fin.castSucc]
    norm_num
  have hnot_int :
      ¬ IsLyapunovOn (convexPermQSO π α hα) (simplexInterior (Fin 4)) (fixedCoord (2 : Fin 3)) := by
    intro hL
    rcases (isLyapunovOn_iff.mp hL).2 with hge | hle
    · linarith [hge x₁ hx₁_int]
    · linarith [hle x₂ hx₂_int]
  have hnot_full : ¬ IsLyapunov (convexPermQSO π α hα) (fixedCoord (2 : Fin 3)) := by
    intro hL
    rcases (isLyapunov_iff.mp hL).2 with hge | hle
    · linarith [hge x₁ (mem_simplexInterior_iff.mp hx₁_int).1]
    · linarith [hle x₂ (mem_simplexInterior_iff.mp hx₂_int).1]
  exact ⟨swap01_fin3_ne_one, h2, hnot_int, hnot_full⟩

end PropProper

/-! ### 3. Linear Combinations of Lyapunov Functions (Corollary 3.4) -/

section CorLyapunov

private lemma continuous_sum_of_continuous {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuous_const
  | @insert a t ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a t)
    have hft : Continuous (fun x ↦ ∑ i ∈ t, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [heq]
    exact hfa.add hft

/-- Any nonnegative linear combination of the fixed-coordinate functionals $\phi_k$ over
$k \notin \mathrm{supp}(\pi)$ is a Lyapunov function (monotone nondecreasing) on
`upperSimplex n`, and along every simplex trajectory from step $t \ge 1$. -/
theorem cor_lyapunov_fixedComb_upperSimplex {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (γ : Fin n → ℝ) (hγ : ∀ k ∉ π.support, 0 ≤ γ k) :
    let φ : (Fin (n + 1) → ℝ) → ℝ :=
      fun x ↦ ∑ k ∈ Finset.univ \ π.support, γ k * fixedCoord k x
    IsLyapunovOn (convexPermQSO π α hα) (upperSimplex n) φ ∧
    (∀ x ∈ upperSimplex n, φ x ≤ φ (convexPermQSO π α hα x)) ∧
    (∀ x ∈ simplex (Fin (n + 1)), ∀ t : ℕ, 1 ≤ t →
      φ ((convexPermQSO π α hα)^[t] x) ≤ φ ((convexPermQSO π α hα)^[t + 1] x)) := by
  intro φ
  have hcont : Continuous φ :=
    continuous_sum_of_continuous _ _ fun k _ ↦ continuous_const.mul (continuous_fixedCoord k)
  have hmono : ∀ x ∈ upperSimplex n, φ x ≤ φ (convexPermQSO π α hα x) := by
    intro x hx
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk' : k ∉ π.support := (Finset.mem_sdiff.mp hk).2
    exact mul_le_mul_of_nonneg_left
      ((prop_proper_iv_upperSimplex π hα hk').2.1 x hx) (hγ k hk')
  refine ⟨isLyapunovOn_iff.mpr ⟨hcont.continuousOn, Or.inl hmono⟩, hmono, ?_⟩
  intro x hx t ht
  rw [Function.iterate_succ_apply']
  exact hmono _ (convexPermQSO_iterate_mem_upperSimplex π hα hx ht)

/-- Any nonnegative linear combination of the cycle-sum functionals $\varphi_\tau$ over
$\tau \in \mathrm{cycles}(\pi)$ is a Lyapunov function (monotone nondecreasing) on
`upperSimplex n`, and along every simplex trajectory from step $t \ge 1$. -/
theorem cor_lyapunov_cycleComb_upperSimplex {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (β : Equiv.Perm (Fin n) → ℝ)
    (hβ : ∀ τ ∈ π.cycleFactorsFinset, 0 ≤ β τ) :
    let ψ : (Fin (n + 1) → ℝ) → ℝ :=
      fun x ↦ ∑ τ ∈ π.cycleFactorsFinset, β τ * cycleSum τ x
    IsLyapunovOn (convexPermQSO π α hα) (upperSimplex n) ψ ∧
    (∀ x ∈ upperSimplex n, ψ x ≤ ψ (convexPermQSO π α hα x)) ∧
    (∀ x ∈ simplex (Fin (n + 1)), ∀ t : ℕ, 1 ≤ t →
      ψ ((convexPermQSO π α hα)^[t] x) ≤ ψ ((convexPermQSO π α hα)^[t + 1] x)) := by
  intro ψ
  have hcont : Continuous ψ :=
    continuous_sum_of_continuous _ _ fun τ _ ↦ continuous_const.mul (continuous_cycleSum τ)
  have hmono : ∀ x ∈ upperSimplex n, ψ x ≤ ψ (convexPermQSO π α hα x) := by
    intro x hx
    refine Finset.sum_le_sum fun τ hτ ↦ ?_
    exact mul_le_mul_of_nonneg_left
      ((prop_proper_iii_upperSimplex π hα hτ).2.1 x hx) (hβ τ hτ)
  refine ⟨isLyapunovOn_iff.mpr ⟨hcont.continuousOn, Or.inl hmono⟩, hmono, ?_⟩
  intro x hx t ht
  rw [Function.iterate_succ_apply']
  exact hmono _ (convexPermQSO_iterate_mem_upperSimplex π hα hx ht)

/-- Counterexample showing that nonnegative linear combinations of $\phi_k$ and $\varphi_\tau$
are not global Lyapunov functions on the full simplex: on $S^3$ (`Fin 4`) with
$\pi = (0\ 1) \neq 1$, unit weights $\gamma \equiv 1$ and $\beta \equiv 1$, and any
$\alpha \in [0, 1]$, neither combination is a Lyapunov function on `simplex (Fin 4)` or even on
`simplexInterior (Fin 4)`. -/
theorem cor_lyapunov_combinations_counterexample_fullSimplex {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    let π : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
    let φ : (Fin 4 → ℝ) → ℝ :=
      fun x ↦ ∑ k ∈ Finset.univ \ π.support, (1 : ℝ) * fixedCoord k x
    let ψ : (Fin 4 → ℝ) → ℝ :=
      fun x ↦ ∑ τ ∈ π.cycleFactorsFinset, (1 : ℝ) * cycleSum τ x
    π ≠ 1 ∧
    ¬ IsLyapunovOn (convexPermQSO π α hα) (simplexInterior (Fin 4)) φ ∧
    ¬ IsLyapunov (convexPermQSO π α hα) φ ∧
    ¬ IsLyapunovOn (convexPermQSO π α hα) (simplexInterior (Fin 4)) ψ ∧
    ¬ IsLyapunov (convexPermQSO π α hα) ψ := by
  intro π φ ψ
  have hsdiff : (Finset.univ : Finset (Fin 3)) \ π.support = {2} := by
    rw [swap01_fin3_support]
    ext i
    fin_cases i <;> decide
  have hφ : φ = fixedCoord (2 : Fin 3) := by
    ext x
    simp [φ, hsdiff]
  have hcyc : π.cycleFactorsFinset = {π} :=
    (Equiv.Perm.isCycle_swap (by decide : (0 : Fin 3) ≠ 1)).cycleFactorsFinset_eq_singleton
  have hψ : ψ = cycleSum π := by
    ext x
    simp [ψ, hcyc]
  have hiii := prop_proper_iii_counterexample_fullSimplex hα
  have hiv := prop_proper_iv_counterexample_fullSimplex hα
  rw [hφ, hψ]
  exact ⟨swap01_fin3_ne_one, hiv.2.2.1, hiv.2.2.2, hiii.2.2.1, hiii.2.2.2⟩

end CorLyapunov

end Papers.arxiv_2210_05107
