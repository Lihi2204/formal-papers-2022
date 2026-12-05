module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinying Li, Yun Shang, "Improvement of
   quantum walk-based search algorithms in single marked vertex graphs", arXiv:2209.04162,
   https://arxiv.org/abs/2209.04162. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.MarkovChain.HittingTime
public import Papers.arxiv_2209_04162.QuantumWalk

import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hitting Time, Interpolated Hitting Time, and Spectral Gap Bounds

This module formalizes the spectral and probabilistic hitting-time theory used in
Sections 2.1, 3.1, and 3.2 of `arXiv:2209.04162`:

* Spectral hitting time `HT(P, {g})` (`eq:ht`, `main.tex:158`), maximum single-vertex hitting
  time `HT = max_{x ∈ V} HT(P, {x})` (`main.tex:159`), and interpolated hitting time `HT(s)`
  (`eq:16`, `main.tex:445`).
* Equivalence between the spectral definition `HT(P, {g})` and the classical expected hitting
  time from the unmarked stationary distribution `π̄` (`Cslib.Probability.MarkovChain.hittingTime`),
  yielding `HT(P, {g}) ≥ 1` on every nontrivial state space.
* **Krovi et al. Theorem 17 (`main.tex:456`)**: Exact closed-form identity
  `HT(s) = (π_g / (1 - s (1 - π_g)))² · HT(P, {g})`, hence `HT(s) ≤ HT(P, {g}) ≤ HT`.
* Equation (16) trigonometric lower bound
  `HT(s) ≥ 2 ∑_{λ_k(s) < 1} |⟨v_k(s) | π̄⟩|² / φ_k(s)²` (`main.tex:446`).
* **Kemeny constant and interpolated spectral gap bound**: For every irreducible reversible
  positive semidefinite chain `P`, every marked vertex `g`, and every `s ∈ [0, 1]`,
  every non-`1` eigenvalue `λ_k(s)` of `D(s)` satisfies `1 - λ_k(s) ≥ 1 / (2 · HT)`.
-/

public section

namespace Papers.arxiv_2209_04162

open Cslib.Probability Cslib.Probability.MarkovChain Cslib.Quantum Matrix
open Finset BigOperators
open scoped ENNReal

section HittingTimeDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **spectral hitting time** `HT(P, {g}) = ∑_{λ_k' < 1} |⟨v_k' | π̄⟩|² / (1 - λ_k')`
for a single marked vertex `g` (`eq:ht`, `main.tex:158`). -/
noncomputable def spectralHittingTime (P : MarkovChain V) (π : PMF V) (g : V) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : V ↦ discEigenvalue (absorbingChain P {g}) k < 1),
    ‖inner ℂ (discEigenvector (absorbingChain P {g}) k) (unmarkedStationary π g)‖ ^ 2 /
      (1 - discEigenvalue (absorbingChain P {g}) k)

/-- The **interpolated hitting time** `HT(s) = ∑_{λ_k(s) < 1} |⟨v_k(s) | π̄⟩|² / (1 - λ_k(s))`
for a single marked vertex `g` and `s ∈ [0, 1]` (`eq:16`, `main.tex:445`). -/
noncomputable def interpHittingTime (P : MarkovChain V) (π : PMF V) (g : V)
    (s : Set.Icc (0 : ℝ) 1) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : V ↦ discEigenvalue (interpolatedChain P {g} s) k < 1),
    ‖inner ℂ (discEigenvector (interpolatedChain P {g} s) k) (unmarkedStationary π g)‖ ^ 2 /
      (1 - discEigenvalue (interpolatedChain P {g} s) k)

/-- The **maximum single-vertex hitting time** `HT = max_{x ∈ V} HT(P, {x})` (`main.tex:159`),
defined as `0` if `V` is empty and the Finset maximum otherwise. -/
noncomputable def maxHittingTime (P : MarkovChain V) (π : PMF V) : ℝ :=
  if h : (Finset.univ : Finset V).Nonempty then
    Finset.sup' Finset.univ h (fun x ↦ spectralHittingTime P π x)
  else
    0

/-- `spectralHittingTime P π g ≤ maxHittingTime P π` for every vertex `g`. -/
theorem spectralHittingTime_le_maxHittingTime (P : MarkovChain V) (π : PMF V) (g : V) :
    spectralHittingTime P π g ≤ maxHittingTime P π := by
  unfold maxHittingTime
  have hne : (Finset.univ : Finset V).Nonempty := ⟨g, Finset.mem_univ g⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun x ↦ spectralHittingTime P π x) (Finset.mem_univ g)

/-- `spectralHittingTime` is nonnegative. -/
theorem spectralHittingTime_nonneg (P : MarkovChain V) (π : PMF V) (g : V) :
    0 ≤ spectralHittingTime P π g := by
  unfold spectralHittingTime
  refine Finset.sum_nonneg fun k hk ↦ ?_
  have hlt : discEigenvalue (absorbingChain P {g}) k < 1 := (Finset.mem_filter.mp hk).2
  exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr hlt.le)

/-- `interpHittingTime` is nonnegative. -/
theorem interpHittingTime_nonneg (P : MarkovChain V) (π : PMF V) (g : V)
    (s : Set.Icc (0 : ℝ) 1) : 0 ≤ interpHittingTime P π g s := by
  unfold interpHittingTime
  refine Finset.sum_nonneg fun k hk ↦ ?_
  have hlt : discEigenvalue (interpolatedChain P {g} s) k < 1 := (Finset.mem_filter.mp hk).2
  exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr hlt.le)

/-- At `s = 1`, `interpHittingTime` equals `spectralHittingTime`. -/
theorem interpHittingTime_one (P : MarkovChain V) (π : PMF V) (g : V) :
    interpHittingTime P π g ⟨1, zero_le_one, le_rfl⟩ = spectralHittingTime P π g := by
  unfold interpHittingTime spectralHittingTime
  rw [interpolatedChain_one]

/-- **Equation (16) lower bound (`main.tex:446`)**:
`HT(s) ≥ 2 ∑_{λ_k(s) < 1} |⟨v_k(s) | π̄⟩|² / φ_k(s)²`, using `1 - cos φ ≤ φ² / 2`. -/
theorem two_mul_sum_div_eigenphase_sq_le_interpHittingTime (P : MarkovChain V) (π : PMF V)
    (g : V) (s : Set.Icc (0 : ℝ) 1) :
    2 * ∑ k ∈ Finset.univ.filter (fun k : V ↦ discEigenvalue (interpolatedChain P {g} s) k < 1),
      ‖inner ℂ (discEigenvector (interpolatedChain P {g} s) k) (unmarkedStationary π g)‖ ^ 2 /
        discEigenphase (interpolatedChain P {g} s) k ^ 2 ≤
      interpHittingTime P π g s := by
  unfold interpHittingTime
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hlt : discEigenvalue (interpolatedChain P {g} s) k < 1 := (Finset.mem_filter.mp hk).2
  set Q := interpolatedChain P {g} s
  set φ := discEigenphase Q k
  have hcos : Real.cos φ = discEigenvalue Q k := cos_discEigenphase Q k
  have h1mcos_pos : 0 < 1 - Real.cos φ := by linarith
  have hbound : 1 - Real.cos φ ≤ φ ^ 2 / 2 := by
    have h := Real.one_sub_sq_div_two_le_cos (x := φ)
    linarith
  have hφ2_pos : 0 < φ ^ 2 := by linarith
  have hterm : 2 * (‖inner ℂ (discEigenvector Q k) (unmarkedStationary π g)‖ ^ 2 / φ ^ 2) =
      ‖inner ℂ (discEigenvector Q k) (unmarkedStationary π g)‖ ^ 2 / (φ ^ 2 / 2) := by
    field_simp [hφ2_pos.ne']
  rw [hterm, ← hcos]
  exact div_le_div_of_nonneg_left (sq_nonneg _) h1mcos_pos hbound

end HittingTimeDefs

section ClassicalEquivalenceAndKrovi17

variable {V : Type*}

/-- For a nontrivial irreducible Markov chain, `0 < π_g < 1` for every vertex `g`. -/
theorem IsIrreducible.stationary_lt_one [Finite V] [Nontrivial V] {P : MarkovChain V} {π : PMF V}
    (hirr : IsIrreducible P) (hstat : P.IsStationary π) (g : V) : (π g).toReal < 1 := by
  let := Fintype.ofFinite V
  classical
  obtain ⟨y, hyg⟩ := exists_ne g
  have hypos : 0 < (π y).toReal := hirr.stationary_pos hstat y
  have hsum := Cslib.Probability.PMF.sum_toReal π
  have hle : (π g).toReal + (π y).toReal ≤ ∑ x : V, (π x).toReal := by
    have hpair : ({g, y} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : V ↦ (π x).toReal) hpair
      (fun _ _ _ ↦ ENNReal.toReal_nonneg)
    rwa [Finset.sum_pair hyg.symm] at h1
  linarith

/-- Entrywise values of `D(P')` for `P' = absorbingChain P {g}`:
`(D(P'))_{g, y} = δ_{g, y}`, `(D(P'))_{x, g} = 0` for `x ≠ g`, and `(D(P'))_{x, y} = D(P)_{x, y}`
for `x ≠ g, y ≠ g`. -/
private theorem discriminantMatrix_absorbing_apply [DecidableEq V] (P : MarkovChain V) (g x y : V) :
    discriminantMatrix (absorbingChain P {g}) x y =
      if x = g then (if y = g then 1 else 0)
      else (if y = g then 0 else discriminantMatrix P x y) := by
  rw [discriminantMatrix_apply]
  by_cases hxg : x = g
  · subst hxg
    rw [absorbingChain_apply_of_mem P (Finset.mem_singleton_self x)]
    by_cases hyg : y = x
    · subst hyg; simp
    · simp [PMF.pure_apply_of_ne _ _ hyg, hyg]
  · rw [absorbingChain_apply_of_not_mem P (by simp [hxg])]
    by_cases hyg : y = g
    · subst hyg
      rw [absorbingChain_apply_of_mem P (Finset.mem_singleton_self y),
        PMF.pure_apply_of_ne _ _ hxg]
      simp [hxg]
    · rw [absorbingChain_apply_of_not_mem P (by simp [hyg])]
      simp [hxg, hyg, discriminantMatrix_apply]

/-- For an irreducible chain `P` on a finite state space `V`, every single-vertex hitting time
`P.hittingTime g x` is finite. -/
theorem IsIrreducible.hittingTime_ne_top [Fintype V] [DecidableEq V] {P : MarkovChain V}
    (hirr : IsIrreducible P) (g x : V) : P.hittingTime g x ≠ ⊤ :=
  MarkovChain.hittingTime_ne_top (S := Set.univ) (fun _ _ _ _ ↦ Set.mem_univ _)
    (fun y _ ↦ hirr.reachable y g) (Set.mem_univ x)

/-- Real-valued hitting-time recursion for `x ≠ g`:
`h(x) = 1 + ∑_y P(x, y) h(y)`. -/
theorem hittingTime_toReal_eq_of_ne [Fintype V] [DecidableEq V] {P : MarkovChain V}
    (hirr : IsIrreducible P) {g x : V} (hxg : x ≠ g) :
    (P.hittingTime g x).toReal = 1 + ∑ y : V, (P x y).toReal * (P.hittingTime g y).toReal := by
  have hrec := P.hittingTime_eq_of_ne hxg
  have hfin_sum : ∑ y : V, P x y * P.hittingTime g y ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun y _ ↦
      ENNReal.mul_ne_top ((P x).apply_ne_top y) (hirr.hittingTime_ne_top g y)
  have h := congrArg ENNReal.toReal hrec
  rw [ENNReal.toReal_add ENNReal.one_ne_top hfin_sum, ENNReal.toReal_one,
    ENNReal.toReal_sum (fun y _ ↦
      ENNReal.mul_ne_top ((P x).apply_ne_top y) (hirr.hittingTime_ne_top g y))] at h
  simpa only [ENNReal.toReal_mul] using h

/-- For `x ≠ g`, `(P.hittingTime g x).toReal ≥ 1`. -/
theorem one_le_hittingTime_toReal_of_ne [Fintype V] [DecidableEq V] {P : MarkovChain V}
    (hirr : IsIrreducible P) {g x : V} (hxg : x ≠ g) : 1 ≤ (P.hittingTime g x).toReal := by
  rw [hittingTime_toReal_eq_of_ne hirr hxg]
  have hsum : 0 ≤ ∑ y : V, (P x y).toReal * (P.hittingTime g y).toReal :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  linarith

/-- Key linear equation for the absorbing discriminant matrix:
with `u_0(x) = √π_x · h(x)`, `(I - D(P')) u_0 = √π · 1_{V \ {g}}`. -/
private theorem sub_discriminant_absorbing_mulVec_hitting [Fintype V] [DecidableEq V]
    {P : MarkovChain V} {π : PMF V} (hirr : IsIrreducible P) (hrev : P.IsReversible π)
    (g x : V) :
    Real.sqrt (π x).toReal * (P.hittingTime g x).toReal -
      (discriminantMatrix (absorbingChain P {g}) *ᵥ
        fun y ↦ Real.sqrt (π y).toReal * (P.hittingTime g y).toReal) x =
      if x = g then 0 else Real.sqrt (π x).toReal := by
  rw [Matrix.mulVec, dotProduct]
  by_cases hxg : x = g
  · subst hxg
    have hterm : ∀ y : V,
        discriminantMatrix (absorbingChain P {x}) x y *
          (Real.sqrt (π y).toReal * (P.hittingTime x y).toReal) = 0 := by
      intro y
      rw [discriminantMatrix_absorbing_apply]
      by_cases hy : y = x
      · subst hy; simp [MarkovChain.hittingTime_self]
      · simp [hy]
    simp_rw [hterm]
    simp [MarkovChain.hittingTime_self]
  · simp only [hxg, ↓reduceIte]
    have hterm : ∀ y : V,
        discriminantMatrix (absorbingChain P {g}) x y *
          (Real.sqrt (π y).toReal * (P.hittingTime g y).toReal) =
        Real.sqrt (π x).toReal * ((P x y).toReal * (P.hittingTime g y).toReal) := by
      intro y
      rw [discriminantMatrix_absorbing_apply]
      simp only [hxg, ↓reduceIte]
      by_cases hyg : y = g
      · subst hyg
        simp [MarkovChain.hittingTime_self]
      · simp only [hyg, ↓reduceIte]
        rw [← mul_assoc, discriminantMatrix_mul_sqrt_eq hrev x y, mul_assoc]
    simp_rw [hterm, ← Finset.mul_sum]
    have hrec := hittingTime_toReal_eq_of_ne hirr hxg
    rw [hrec]
    ring

/-- Complexified discriminant matrix is Hermitian (self-adjoint). -/
private theorem discriminantMatrix_map_conjTranspose (P : MarkovChain V) :
    ((discriminantMatrix P).map Complex.ofReal).conjTranspose =
      (discriminantMatrix P).map Complex.ofReal := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def, Complex.conj_ofReal]
  have h := congrFun (congrFun (discriminantMatrix_isHermitian P) i) j
  simp only [Matrix.conjTranspose_apply, star_trivial] at h
  exact congrArg Complex.ofReal h

/-- **Exact equivalence between spectral and classical hitting time (`eq:ht`, `main.tex:158`)**:
`HT(P, {g}) = (1 / (1 - π_g)) ∑_{x ≠ g} π_x · E_x[τ_g]`. -/
theorem spectralHittingTime_eq_classical [Fintype V] [DecidableEq V] [Nontrivial V]
    {P : MarkovChain V} {π : PMF V} (hirr : IsIrreducible P) (hrev : P.IsReversible π) (g : V) :
    spectralHittingTime P π g =
      (1 - (π g).toReal)⁻¹ * ∑ x : V, (π x).toReal * (P.hittingTime g x).toReal := by
  have hglt : (π g).toReal < 1 := hirr.stationary_lt_one hrev.isStationary g
  have h1g : 0 < 1 - (π g).toReal := sub_pos.mpr hglt
  set P' := absorbingChain P {g}
  let u : EuclideanSpace ℂ V := WithLp.toLp 2 fun x ↦
    (Real.sqrt ((π x).toReal / (1 - (π g).toReal)) * (P.hittingTime g x).toReal : ℂ)
  -- Verify `(I - D(P')) u = |π̄⟩`.
  have heq : u - applyMatrix ((discriminantMatrix P').map Complex.ofReal) u =
      unmarkedStationary π g := by
    ext x
    simp only [PiLp.sub_apply, applyMatrix_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      unmarkedStationary_apply]
    have hreal := sub_discriminant_absorbing_mulVec_hitting hirr hrev g x
    rw [Matrix.mulVec, dotProduct] at hreal
    have hdiv : ∀ y : V, Real.sqrt ((π y).toReal / (1 - (π g).toReal)) =
        Real.sqrt (π y).toReal / Real.sqrt (1 - (π g).toReal) := fun y ↦
      Real.sqrt_div ENNReal.toReal_nonneg _
    have hscaled :
        Real.sqrt ((π x).toReal / (1 - (π g).toReal)) * (P.hittingTime g x).toReal -
          ∑ y : V, discriminantMatrix P' x y *
            (Real.sqrt ((π y).toReal / (1 - (π g).toReal)) * (P.hittingTime g y).toReal) =
          if x = g then 0 else Real.sqrt ((π x).toReal / (1 - (π g).toReal)) := by
      simp_rw [hdiv]
      have hlhs :
          Real.sqrt (π x).toReal / Real.sqrt (1 - (π g).toReal) * (P.hittingTime g x).toReal -
            ∑ y : V, discriminantMatrix P' x y *
              (Real.sqrt (π y).toReal / Real.sqrt (1 - (π g).toReal) *
                (P.hittingTime g y).toReal) =
          (Real.sqrt (π x).toReal * (P.hittingTime g x).toReal -
            ∑ y : V, discriminantMatrix P' x y *
              (Real.sqrt (π y).toReal * (P.hittingTime g y).toReal)) /
            Real.sqrt (1 - (π g).toReal) := by
        rw [sub_div, Finset.sum_div]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun y _ ↦ by ring
      rw [hlhs, hreal]
      by_cases hxg : x = g <;> simp [hxg]
    change (Real.sqrt ((π x).toReal / (1 - (π g).toReal)) * (P.hittingTime g x).toReal : ℂ) -
        ∑ y : V, (discriminantMatrix P' x y : ℂ) *
          (Real.sqrt ((π y).toReal / (1 - (π g).toReal)) * (P.hittingTime g y).toReal : ℂ) = _
    have hc : ((Real.sqrt ((π x).toReal / (1 - (π g).toReal)) * (P.hittingTime g x).toReal -
          ∑ y : V, discriminantMatrix P' x y *
            (Real.sqrt ((π y).toReal / (1 - (π g).toReal)) *
              (P.hittingTime g y).toReal) : ℝ) : ℂ) =
        if x = g then 0 else (Real.sqrt ((π x).toReal / (1 - (π g).toReal)) : ℂ) := by
      rw [hscaled]
      split_ifs <;> simp
    simpa only [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul] using hc
  -- Project onto each eigenvector `|v_k'⟩` of `D(P')`.
  have hproj : ∀ k : V, inner ℂ (discEigenvector P' k) (unmarkedStationary π g) =
      ((1 - discEigenvalue P' k : ℝ) : ℂ) * inner ℂ (discEigenvector P' k) u := by
    intro k
    rw [← heq, inner_sub_right, inner_applyMatrix, discriminantMatrix_map_conjTranspose,
      applyMatrix_discriminant_eigenvector, inner_smul_left]
    simp only [Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  -- Compute `⟨π̄, u⟩` in two ways: via coordinates and via the eigenbasis of `D(P')`.
  have hinner_coord : inner ℂ (unmarkedStationary π g) u =
      ((1 - (π g).toReal)⁻¹ * ∑ x : V, (π x).toReal * (P.hittingTime g x).toReal : ℝ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.ofReal_mul,
      Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change (Real.sqrt ((π x).toReal / (1 - (π g).toReal)) : ℂ) *
        ((P.hittingTime g x).toReal : ℂ) *
        star ((unmarkedStationary π g).ofLp x) = _
    rw [unmarkedStationary_apply]
    by_cases hxg : x = g
    · subst hxg
      simp [MarkovChain.hittingTime_self]
    · simp only [hxg, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      have hsq : Real.sqrt ((π x).toReal / (1 - (π g).toReal)) *
          Real.sqrt ((π x).toReal / (1 - (π g).toReal)) = (π x).toReal / (1 - (π g).toReal) :=
        Real.mul_self_sqrt (div_nonneg ENNReal.toReal_nonneg h1g.le)
      calc Real.sqrt ((π x).toReal / (1 - (π g).toReal)) * (P.hittingTime g x).toReal *
            Real.sqrt ((π x).toReal / (1 - (π g).toReal))
          = (Real.sqrt ((π x).toReal / (1 - (π g).toReal)) *
              Real.sqrt ((π x).toReal / (1 - (π g).toReal))) * (P.hittingTime g x).toReal := by ring
        _ = (π x).toReal / (1 - (π g).toReal) * (P.hittingTime g x).toReal := by rw [hsq]
        _ = (1 - (π g).toReal)⁻¹ * ((π x).toReal * (P.hittingTime g x).toReal) := by
              rw [div_eq_mul_inv]; ring
  have hinner_spec : inner ℂ (unmarkedStationary π g) u =
      (spectralHittingTime P π g : ℂ) := by
    have hexp : unmarkedStationary π g =
        ∑ k : V, inner ℂ (discEigenvector P' k) (unmarkedStationary π g) • discEigenvector P' k :=
      eq_sum_inner_discEigenvector P' (unmarkedStationary π g)
    conv_lhs => rw [hexp]
    rw [sum_inner]
    unfold spectralHittingTime
    rw [Complex.ofReal_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_left]
    change (starRingEnd ℂ) (inner ℂ (discEigenvector P' k) (unmarkedStationary π g)) *
        inner ℂ (discEigenvector P' k) u =
      if discEigenvalue P' k < 1 then
        ((‖inner ℂ (discEigenvector P' k) (unmarkedStationary π g)‖ ^ 2 /
          (1 - discEigenvalue P' k) : ℝ) : ℂ)
      else 0
    by_cases hlt : discEigenvalue P' k < 1
    · simp only [hlt, ↓reduceIte]
      have hne : (1 - discEigenvalue P' k : ℝ) ≠ 0 := (sub_pos.mpr hlt).ne'
      have hneC : ((1 - discEigenvalue P' k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
      have hu_k : inner ℂ (discEigenvector P' k) u =
          inner ℂ (discEigenvector P' k) (unmarkedStationary π g) /
            ((1 - discEigenvalue P' k : ℝ) : ℂ) := by
        rw [hproj k, mul_div_cancel_left₀ _ hneC]
      rw [hu_k, Complex.ofReal_div, Complex.ofReal_pow, ← mul_div_assoc]
      congr 1
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    · simp only [hlt, ↓reduceIte]
      have hle := (abs_le.mp (abs_discEigenvalue_le_one P' k)).2
      have h1 : discEigenvalue P' k = 1 := le_antisymm hle (le_of_not_gt hlt)
      have h0 : inner ℂ (discEigenvector P' k) (unmarkedStationary π g) = 0 := by
        rw [hproj k, h1, sub_self, Complex.ofReal_zero, zero_mul]
      rw [h0, map_zero, zero_mul]
  exact Complex.ofReal_injective (hinner_spec.symm.trans hinner_coord)

/-- On any nontrivial state space, `HT(P, {g}) ≥ 1` and hence `HT ≥ 1`. -/
theorem one_le_spectralHittingTime [Fintype V] [DecidableEq V] [Nontrivial V]
    {P : MarkovChain V} {π : PMF V} (hirr : IsIrreducible P) (hrev : P.IsReversible π) (g : V) :
    1 ≤ spectralHittingTime P π g := by
  rw [spectralHittingTime_eq_classical hirr hrev g]
  have hglt : (π g).toReal < 1 := hirr.stationary_lt_one hrev.isStationary g
  have h1g : 0 < 1 - (π g).toReal := sub_pos.mpr hglt
  have hsum : 1 - (π g).toReal ≤ ∑ x : V, (π x).toReal * (P.hittingTime g x).toReal := by
    have hsplit : 1 - (π g).toReal = ∑ x ∈ Finset.univ.erase g, (π x).toReal := by
      have htot := Cslib.Probability.PMF.sum_toReal π
      have herase := Finset.add_sum_erase Finset.univ (fun x ↦ (π x).toReal) (Finset.mem_univ g)
      linarith
    rw [hsplit, ← Finset.add_sum_erase _ _ (Finset.mem_univ g),
      MarkovChain.hittingTime_self, ENNReal.toReal_zero, mul_zero, zero_add]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have hxg : x ≠ g := Finset.ne_of_mem_erase hx
    have hge1 := one_le_hittingTime_toReal_of_ne hirr hxg
    nlinarith [ENNReal.toReal_nonneg (a := π x)]
  rw [inv_mul_eq_div, one_le_div h1g]
  exact hsum

/-- On any nontrivial state space, `1 ≤ maxHittingTime P π`. -/
theorem one_le_maxHittingTime [Fintype V] [DecidableEq V] [Nontrivial V]
    {P : MarkovChain V} {π : PMF V} (hirr : IsIrreducible P) (hrev : P.IsReversible π) :
    1 ≤ maxHittingTime P π := by
  obtain ⟨g⟩ := (inferInstance : Nonempty V)
  exact le_trans (one_le_spectralHittingTime hirr hrev g)
    (spectralHittingTime_le_maxHittingTime P π g)

/-- **Krovi et al. Theorem 17 (Exact Closed Form, `main.tex:456`)**:
For every irreducible reversible Markov chain `P`, single marked vertex `g`, and `s ∈ [0, 1]`,
`HT(s) = (π_g / (1 - s (1 - π_g)))² · HT(P, {g})`. -/
theorem interpHittingTime_eq_exact [Fintype V] [DecidableEq V] [Nontrivial V]
    {P : MarkovChain V} {π : PMF V} (hirr : IsIrreducible P) (hrev : P.IsReversible π)
    (g : V) (s : Set.Icc (0 : ℝ) 1) :
    interpHittingTime P π g s =
      ((π g).toReal / (1 - s.1 * (1 - (π g).toReal))) ^ 2 * spectralHittingTime P π g := by
  by_cases hs1 : s.1 = 1
  · have hseq : s = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext hs1
    subst hseq
    rw [interpHittingTime_one]
    have hgpos : 0 < (π g).toReal := hirr.stationary_pos hrev.isStationary g
    have hratio : (π g).toReal / (1 - (1 : ℝ) * (1 - (π g).toReal)) = 1 := by
      have : 1 - (1 : ℝ) * (1 - (π g).toReal) = (π g).toReal := by ring
      rw [this, div_self hgpos.ne']
    rw [hratio, one_pow, one_mul]
  · have hslt : s.1 < 1 := lt_of_le_of_ne s.2.2 hs1
    have hgpos : 0 < (π g).toReal := hirr.stationary_pos hrev.isStationary g
    have hglt : (π g).toReal < 1 := hirr.stationary_lt_one hrev.isStationary g
    have h1g : 0 < 1 - (π g).toReal := sub_pos.mpr hglt
    have h1s : 0 < 1 - s.1 := sub_pos.mpr hslt
    have hpos : 0 < interpNorm π {g} s := interpNorm_pos (Or.inl hslt)
    have hZ : interpNorm π {g} s = 1 - s.1 * (1 - (π g).toReal) := interpNorm_singleton π g s
    have hZpos : 0 < 1 - s.1 * (1 - (π g).toReal) := hZ ▸ hpos
    set Ps := interpolatedChain P {g} s
    set πs := interpolatedStationary π {g} s hpos
    have hrevs : Ps.IsReversible πs := isReversible_interpolatedChain hrev {g} s hpos
    have hstats : Ps.IsStationary πs := hrevs.isStationary
    set θ := interpAngle π g s
    have hsin : Real.sin θ = Real.sqrt ((π g).toReal / (1 - s.1 * (1 - (π g).toReal))) :=
      sin_interpAngle hgpos s
    have hcos : Real.cos θ =
        Real.sqrt ((1 - s.1) * (1 - (π g).toReal) / (1 - s.1 * (1 - (π g).toReal))) :=
      cos_interpAngle hgpos s
    have hcos_pos : 0 < Real.cos θ := by
      rw [hcos]; exact Real.sqrt_pos.mpr (div_pos (mul_pos h1s h1g) hZpos)
    have hsin_sq : Real.sin θ ^ 2 = (π g).toReal / (1 - s.1 * (1 - (π g).toReal)) := by
      rw [hsin, Real.sq_sqrt (div_nonneg hgpos.le hZpos.le)]
    -- Orthogonal projection of `|π̄⟩` off `|π(s)⟩`: `q = |π̄⟩ - cos θ |π(s)⟩`.
    let q : EuclideanSpace ℂ V :=
      unmarkedStationary π g - (Real.cos θ : ℂ) • quantumStationary πs
    have hq_exp : q = ((Real.sin θ ^ 2 : ℝ) : ℂ) • unmarkedStationary π g -
        ((Real.sin θ * Real.cos θ : ℝ) : ℂ) • ket g := by
      dsimp [q]
      rw [quantumStationary_interpolated_eq_cos_sin hgpos hglt s hpos]
      ext x
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, Complex.real_smul, smul_eq_mul,
        Complex.ofReal_pow, Complex.ofReal_mul]
      change (unmarkedStationary π g).ofLp x -
          (Real.cos θ : ℂ) * ((Real.cos θ : ℂ) * (unmarkedStationary π g).ofLp x +
            (Real.sin θ : ℂ) * (ket g).ofLp x) =
        (Real.sin θ : ℂ) ^ 2 * (unmarkedStationary π g).ofLp x -
          ((Real.sin θ : ℂ) * (Real.cos θ : ℂ)) * (ket g).ofLp x
      have hsc : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.sin_sq_add_cos_sq θ
      linear_combination -(unmarkedStationary π g).ofLp x * hsc
    -- Explicit solution `w(x) = √(π(s)_x) · (sin² θ / cos θ) · h(x)` to `(I - D(s)) w = q`.
    let c : ℝ := Real.sin θ ^ 2 / Real.cos θ
    let w : EuclideanSpace ℂ V :=
      WithLp.toLp 2 fun x ↦ (Real.sqrt (πs x).toReal * (c * (P.hittingTime g x).toReal) : ℂ)
    -- Step 1: Verify `((I - P(s)) h)(x) = 1` for `x ≠ g` and `-(cos² θ / sin² θ)` for `x = g`.
    have hPh_ne : ∀ x : V, x ≠ g →
        (P.hittingTime g x).toReal -
          ∑ y : V, (Ps x y).toReal * (P.hittingTime g y).toReal = 1 := by
      intro x hxg
      have hsame : ∀ y : V, (Ps x y).toReal = (P x y).toReal := fun y ↦ by
        rw [interpolatedChain_apply_of_not_mem P s (by simp [hxg])]
      simp_rw [hsame]
      linarith [hittingTime_toReal_eq_of_ne hirr hxg]
    have hPh_g :
        (P.hittingTime g g).toReal -
          ∑ y : V, (Ps g y).toReal * (P.hittingTime g y).toReal =
          -(Real.cos θ ^ 2 / Real.sin θ ^ 2) := by
      have hstat_sum : ∑ x : V, (πs x).toReal *
          ((P.hittingTime g x).toReal -
            ∑ y : V, (Ps x y).toReal * (P.hittingTime g y).toReal) = 0 := by
        have hstep := hstats.sum_mul_stepOp (fun x ↦ (P.hittingTime g x).toReal)
        simp only [stepOp_apply] at hstep
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        linarith
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g)] at hstat_sum
      have herase : ∑ x ∈ Finset.univ.erase g, (πs x).toReal *
          ((P.hittingTime g x).toReal -
            ∑ y : V, (Ps x y).toReal * (P.hittingTime g y).toReal) =
          1 - (πs g).toReal := by
        have h1 : ∑ x ∈ Finset.univ.erase g, (πs x).toReal *
            ((P.hittingTime g x).toReal -
              ∑ y : V, (Ps x y).toReal * (P.hittingTime g y).toReal) =
            ∑ x ∈ Finset.univ.erase g, (πs x).toReal := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [hPh_ne x (Finset.ne_of_mem_erase hx), mul_one]
        rw [h1]
        have htot := Cslib.Probability.PMF.sum_toReal πs
        have hsp := Finset.add_sum_erase Finset.univ (fun x ↦ (πs x).toReal) (Finset.mem_univ g)
        linarith
      have hπsg : (πs g).toReal = Real.sin θ ^ 2 := by
        rw [interpolatedStationary_apply_of_mem π s hpos (Finset.mem_singleton_self g), hZ, hsin_sq]
      have h1mπsg : 1 - (πs g).toReal = Real.cos θ ^ 2 := by
        rw [hπsg]; linarith [Real.sin_sq_add_cos_sq θ]
      have hsin_sq_pos : 0 < Real.sin θ ^ 2 := by rw [hsin_sq]; exact div_pos hgpos hZpos
      rw [herase, h1mπsg, hπsg] at hstat_sum
      rw [← neg_div, eq_div_iff hsin_sq_pos.ne']
      linarith
    -- Step 2: Verify `(I - D(s)) w = q`.
    have heq : w - applyMatrix ((discriminantMatrix Ps).map Complex.ofReal) w = q := by
      rw [hq_exp]
      ext x
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, applyMatrix_apply,
        Matrix.mulVec, dotProduct, Matrix.map_apply, unmarkedStationary_apply, ket_apply]
      have hDmul : ∑ y : V, discriminantMatrix Ps x y *
          (Real.sqrt (πs y).toReal * (c * (P.hittingTime g y).toReal)) =
          Real.sqrt (πs x).toReal * c *
            ∑ y : V, (Ps x y).toReal * (P.hittingTime g y).toReal := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hsim := discriminantMatrix_mul_sqrt_eq hrevs x y
        calc discriminantMatrix Ps x y *
              (Real.sqrt (πs y).toReal * (c * (P.hittingTime g y).toReal))
            = (discriminantMatrix Ps x y * Real.sqrt (πs y).toReal) *
                (c * (P.hittingTime g y).toReal) := by ring
          _ = (Real.sqrt (πs x).toReal * (Ps x y).toReal) *
                (c * (P.hittingTime g y).toReal) := by rw [hsim]
          _ = Real.sqrt (πs x).toReal * c * ((Ps x y).toReal * (P.hittingTime g y).toReal) := by
                ring
      have hreal_lhs :
          Real.sqrt (πs x).toReal * (c * (P.hittingTime g x).toReal) -
            ∑ y : V, discriminantMatrix Ps x y *
              (Real.sqrt (πs y).toReal * (c * (P.hittingTime g y).toReal)) =
          Real.sqrt (πs x).toReal * c *
            ((P.hittingTime g x).toReal -
              ∑ y : V, (Ps x y).toReal * (P.hittingTime g y).toReal) := by
        rw [hDmul]; ring
      change (Real.sqrt (πs x).toReal * (c * (P.hittingTime g x).toReal) : ℂ) -
          ∑ y : V, (discriminantMatrix Ps x y : ℂ) *
            (Real.sqrt (πs y).toReal * (c * (P.hittingTime g y).toReal) : ℂ) = _
      have hcast :
          (Real.sqrt (πs x).toReal * (c * (P.hittingTime g x).toReal) : ℂ) -
            ∑ y : V, (discriminantMatrix Ps x y : ℂ) *
              (Real.sqrt (πs y).toReal * (c * (P.hittingTime g y).toReal) : ℂ) =
          ((Real.sqrt (πs x).toReal * c *
            ((P.hittingTime g x).toReal -
              ∑ y : V, (Ps x y).toReal * (P.hittingTime g y).toReal) : ℝ) : ℂ) := by
        rw [← hreal_lhs]
        push_cast
        rfl
      rw [hcast]
      by_cases hxg : x = g
      · subst hxg
        rw [hPh_g]
        simp only [↓reduceIte, mul_zero, mul_one, zero_sub]
        have hπsg : Real.sqrt (πs x).toReal = Real.sin θ := by
          rw [interpolatedStationary_apply_of_mem π s hpos (Finset.mem_singleton_self x), hZ, hsin]
        rw [hπsg]
        have hsin_pos : 0 < Real.sin θ := by
          rw [hsin]; exact Real.sqrt_pos.mpr (div_pos hgpos hZpos)
        have hval : Real.sin θ * c * -(Real.cos θ ^ 2 / Real.sin θ ^ 2) =
            -(Real.sin θ * Real.cos θ) := by
          dsimp [c]
          field_simp [hcos_pos.ne', hsin_pos.ne']
        rw [hval, Complex.ofReal_neg]
      · rw [hPh_ne x hxg, mul_one]
        simp only [hxg, ↓reduceIte, mul_zero, sub_zero]
        have hπsx : Real.sqrt (πs x).toReal =
            Real.cos θ * Real.sqrt ((π x).toReal / (1 - (π g).toReal)) := by
          rw [interpolatedStationary_apply_of_not_mem π s hpos (by simp [hxg]), hZ, hcos,
            ← Real.sqrt_mul (div_nonneg (mul_nonneg h1s.le h1g.le) hZpos.le)]
          congr 1
          field_simp [h1g.ne', hZpos.ne']
        rw [hπsx]
        have hval : Real.cos θ * Real.sqrt ((π x).toReal / (1 - (π g).toReal)) * c =
            Real.sin θ ^ 2 * Real.sqrt ((π x).toReal / (1 - (π g).toReal)) := by
          dsimp [c]
          field_simp [hcos_pos.ne']
        rw [hval, Complex.ofReal_mul]
    -- Step 3: Project `(I - D(s)) w = q` onto each eigenvector `|v_k(s)⟩`.
    have hproj : ∀ k : V, inner ℂ (discEigenvector Ps k) q =
        ((1 - discEigenvalue Ps k : ℝ) : ℂ) * inner ℂ (discEigenvector Ps k) w := by
      intro k
      rw [← heq, inner_sub_right, inner_applyMatrix, discriminantMatrix_map_conjTranspose,
        applyMatrix_discriminant_eigenvector, inner_smul_left]
      simp only [Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    -- Step 4: For `λ_k(s) < 1`, `⟨v_k(s) | π(s)⟩ = 0`, so `⟨v_k(s) | q⟩ = ⟨v_k(s) | π̄⟩`.
    have horth_πs : ∀ k : V, discEigenvalue Ps k < 1 →
        inner ℂ (discEigenvector Ps k) (quantumStationary πs) = 0 := by
      intro k hlt
      have h1 : inner ℂ (discEigenvector Ps k)
          (applyMatrix ((discriminantMatrix Ps).map Complex.ofReal) (quantumStationary πs)) =
          inner ℂ (discEigenvector Ps k) (quantumStationary πs) := by
        congr 1
        ext x
        rw [applyMatrix_apply]
        exact congrFun (discriminantMatrix_complex_mulVec_quantumStationary hrevs) x
      rw [inner_applyMatrix, discriminantMatrix_map_conjTranspose,
        applyMatrix_discriminant_eigenvector, inner_smul_left, Complex.conj_ofReal] at h1
      have hdiff : ((discEigenvalue Ps k - 1 : ℝ) : ℂ) *
          inner ℂ (discEigenvector Ps k) (quantumStationary πs) = 0 := by
        push_cast
        linear_combination h1
      have hne : ((discEigenvalue Ps k - 1 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hlt.ne)
      exact (mul_eq_zero.mp hdiff).resolve_left hne
    -- Step 5: Compute `⟨q, w⟩` spectrally (= `HT(s)`) and in coordinates (= `sin⁴ θ · HT(P, {g})`).
    have hspec : inner ℂ q w = (interpHittingTime P π g s : ℂ) := by
      have hexp : q = ∑ k : V, inner ℂ (discEigenvector Ps k) q • discEigenvector Ps k :=
        eq_sum_inner_discEigenvector Ps q
      conv_lhs => rw [hexp]
      rw [sum_inner]
      unfold interpHittingTime
      rw [Complex.ofReal_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_left]
      change (starRingEnd ℂ) (inner ℂ (discEigenvector Ps k) q) *
          inner ℂ (discEigenvector Ps k) w =
        if discEigenvalue Ps k < 1 then
          ((‖inner ℂ (discEigenvector Ps k) (unmarkedStationary π g)‖ ^ 2 /
            (1 - discEigenvalue Ps k) : ℝ) : ℂ)
        else 0
      by_cases hlt : discEigenvalue Ps k < 1
      · simp only [hlt, ↓reduceIte]
        have hq_eq : inner ℂ (discEigenvector Ps k) q =
            inner ℂ (discEigenvector Ps k) (unmarkedStationary π g) := by
          dsimp [q]
          rw [inner_sub_right, ← Complex.coe_smul, inner_smul_right, horth_πs k hlt, mul_zero,
            sub_zero]
        have hne : ((1 - discEigenvalue Ps k : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (sub_pos.mpr hlt).ne'
        have hw_k : inner ℂ (discEigenvector Ps k) w =
            inner ℂ (discEigenvector Ps k) q / ((1 - discEigenvalue Ps k : ℝ) : ℂ) := by
          rw [hproj k, mul_div_cancel_left₀ _ hne]
        rw [hw_k, hq_eq, Complex.ofReal_div, Complex.ofReal_pow, ← mul_div_assoc]
        congr 1
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      · simp only [hlt, ↓reduceIte]
        have hle := (abs_le.mp (abs_discEigenvalue_le_one Ps k)).2
        have h1 : discEigenvalue Ps k = 1 := le_antisymm hle (le_of_not_gt hlt)
        have h0 : inner ℂ (discEigenvector Ps k) q = 0 := by
          rw [hproj k, h1, sub_self, Complex.ofReal_zero, zero_mul]
        rw [h0, map_zero, zero_mul]
    have hcoord : inner ℂ q w =
        (((π g).toReal / (1 - s.1 * (1 - (π g).toReal))) ^ 2 * spectralHittingTime P π g : ℝ) := by
      rw [spectralHittingTime_eq_classical hirr hrev g, hq_exp,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      conv_rhs =>
        rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sum,
          Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change (Real.sqrt (πs x).toReal : ℂ) * ((c : ℂ) * ((P.hittingTime g x).toReal : ℂ)) *
          star ((((Real.sin θ ^ 2 : ℝ) : ℂ) * (unmarkedStationary π g).ofLp x) -
            (((Real.sin θ * Real.cos θ : ℝ) : ℂ) * (ket g).ofLp x)) = _
      rw [unmarkedStationary_apply, ket_apply]
      by_cases hxg : x = g
      · subst hxg
        simp [MarkovChain.hittingTime_self]
      · simp only [hxg, ↓reduceIte, mul_zero, sub_zero, Complex.star_def, map_mul,
          Complex.conj_ofReal]
        have hπsx : Real.sqrt (πs x).toReal =
            Real.cos θ * Real.sqrt ((π x).toReal / (1 - (π g).toReal)) := by
          rw [interpolatedStationary_apply_of_not_mem π s hpos (by simp [hxg]), hZ, hcos,
            ← Real.sqrt_mul (div_nonneg (mul_nonneg h1s.le h1g.le) hZpos.le)]
          congr 1
          field_simp [h1g.ne', hZpos.ne']
        rw [hπsx, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1
        have hsq : Real.sqrt ((π x).toReal / (1 - (π g).toReal)) *
            Real.sqrt ((π x).toReal / (1 - (π g).toReal)) = (π x).toReal / (1 - (π g).toReal) :=
          Real.mul_self_sqrt (div_nonneg ENNReal.toReal_nonneg h1g.le)
        rw [← hsin_sq]
        dsimp [c]
        have h1 : Real.cos θ * Real.sqrt ((π x).toReal / (1 - (π g).toReal)) *
            (Real.sin θ ^ 2 / Real.cos θ * (P.hittingTime g x).toReal) *
            (Real.sin θ ^ 2 * Real.sqrt ((π x).toReal / (1 - (π g).toReal))) =
            (Real.sin θ ^ 2) ^ 2 *
              (Real.sqrt ((π x).toReal / (1 - (π g).toReal)) *
                Real.sqrt ((π x).toReal / (1 - (π g).toReal))) *
              (P.hittingTime g x).toReal := by
          field_simp [hcos_pos.ne']
        rw [h1, hsq, div_eq_mul_inv]
        ring
    exact Complex.ofReal_injective (hspec.symm.trans hcoord)

/-- **Krovi et al. Theorem 17 (Monotonicity bound, `main.tex:456`)**:
`HT(s) ≤ HT(P, {g}) ≤ HT` for every `s ∈ [0, 1]`. -/
theorem interpHittingTime_le_maxHittingTime [Fintype V] [DecidableEq V] [Nontrivial V]
    {P : MarkovChain V} {π : PMF V} (hirr : IsIrreducible P) (hrev : P.IsReversible π)
    (g : V) (s : Set.Icc (0 : ℝ) 1) :
    interpHittingTime P π g s ≤ maxHittingTime P π := by
  rw [interpHittingTime_eq_exact hirr hrev g s]
  have hgpos : 0 < (π g).toReal := hirr.stationary_pos hrev.isStationary g
  have hglt : (π g).toReal < 1 := hirr.stationary_lt_one hrev.isStationary g
  have hden : 0 < 1 - s.1 * (1 - (π g).toReal) := by
    have : s.1 * (1 - (π g).toReal) ≤ 1 - (π g).toReal :=
      mul_le_of_le_one_left (sub_nonneg.mpr hglt.le) s.2.2
    linarith
  have hratio_le : (π g).toReal / (1 - s.1 * (1 - (π g).toReal)) ≤ 1 := by
    rw [div_le_one hden]
    have : s.1 * (1 - (π g).toReal) ≤ 1 - (π g).toReal :=
      mul_le_of_le_one_left (sub_nonneg.mpr hglt.le) s.2.2
    linarith
  have hsq_le : ((π g).toReal / (1 - s.1 * (1 - (π g).toReal))) ^ 2 ≤ 1 := by
    have hnn : 0 ≤ (π g).toReal / (1 - s.1 * (1 - (π g).toReal)) := div_nonneg hgpos.le hden.le
    nlinarith
  calc ((π g).toReal / (1 - s.1 * (1 - (π g).toReal))) ^ 2 * spectralHittingTime P π g
      ≤ 1 * spectralHittingTime P π g :=
        mul_le_mul_of_nonneg_right hsq_le (spectralHittingTime_nonneg P π g)
    _ = spectralHittingTime P π g := one_mul _
    _ ≤ maxHittingTime P π := spectralHittingTime_le_maxHittingTime P π g

end ClassicalEquivalenceAndKrovi17

section KemenyAndSpectralGap

variable {V : Type*} [Fintype V]

/-- Maximum principle for harmonic functions on an irreducible finite Markov chain:
if `P.stepOp f = f`, then `f` is constant. -/
private theorem const_of_stepOp_eq_self [Nonempty V] {P : MarkovChain V}
    (hirr : IsIrreducible P) {f : V → ℝ} (hf : P.stepOp f = f) (x y : V) : f x = f y := by
  classical
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hstep : ∀ a b : V, f a = f x₀ → P a b ≠ 0 → f b = f x₀ := by
    intro a b ha hab
    have hfa := congrFun hf a
    rw [stepOp_apply] at hfa
    have hdiff : ∑ z : V, (P a z).toReal * (f x₀ - f z) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        Cslib.Probability.PMF.sum_toReal (P a), one_mul]
      linarith
    have hnn : ∀ z ∈ (Finset.univ : Finset V), 0 ≤ (P a z).toReal * (f x₀ - f z) :=
      fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hx₀ z (Finset.mem_univ z)))
    have hb0 : (P a b).toReal * (f x₀ - f b) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff b (Finset.mem_univ b)
    have hPpos : 0 < (P a b).toReal := ENNReal.toReal_pos hab ((P a).apply_ne_top b)
    linarith [(mul_eq_zero.mp hb0).resolve_left hPpos.ne']
  have hall : ∀ z : V, f z = f x₀ := by
    intro z
    induction hirr.reachable x₀ z with
    | refl => rfl
    | tail _ hab ih => exact hstep _ _ ih hab
  rw [hall x, hall y]

/-- **Kemeny constant bound**: for any irreducible reversible Markov chain `P` on a nontrivial
state space `V`, `∑ y, π_y · E_x[τ_y] ≤ HT` for every starting vertex `x`. -/
theorem sum_stationary_mul_hittingTime_le_maxHT [DecidableEq V] [Nontrivial V]
    {P : MarkovChain V} {π : PMF V} (hirr : IsIrreducible P) (hrev : P.IsReversible π) (x : V) :
    ∑ y : V, (π y).toReal * (P.hittingTime y x).toReal ≤ maxHittingTime P π := by
  let K : V → ℝ := fun z ↦ ∑ y : V, (π y).toReal * (P.hittingTime y z).toReal
  -- Show `K` is `P`-harmonic: `P.stepOp K = K`.
  have hharm : P.stepOp K = K := by
    ext z
    rw [stepOp_apply]
    dsimp [K]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ y : V,
        ∑ w : V, (P z w).toReal * ((π y).toReal * (P.hittingTime y w).toReal) =
          (π y).toReal * (P.hittingTime y z).toReal +
            (if y = z then 1 - (π z).toReal else -(π y).toReal) := by
      intro y
      have hpull : ∑ w : V, (P z w).toReal * ((π y).toReal * (P.hittingTime y w).toReal) =
          (π y).toReal * ∑ w : V, (P z w).toReal * (P.hittingTime y w).toReal := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ by ring
      rw [hpull]
      by_cases hyz : y = z
      · subst hyz
        simp only [↓reduceIte, MarkovChain.hittingTime_self, ENNReal.toReal_zero, mul_zero,
          zero_add]
        have hret := P.returnTime_eq y
        have hfin_sum : ∑ w : V, P y w * P.hittingTime y w ≠ ⊤ :=
          ENNReal.sum_ne_top.mpr fun w _ ↦
            ENNReal.mul_ne_top ((P y).apply_ne_top w) (hirr.hittingTime_ne_top y w)
        have hret_real : (P.returnTime y).toReal =
            1 + ∑ w : V, (P y w).toReal * (P.hittingTime y w).toReal := by
          have h := congrArg ENNReal.toReal hret
          rw [ENNReal.toReal_add ENNReal.one_ne_top hfin_sum, ENNReal.toReal_one,
            ENNReal.toReal_sum (fun w _ ↦
              ENNReal.mul_ne_top ((P y).apply_ne_top w) (hirr.hittingTime_ne_top y w))] at h
          simpa only [ENNReal.toReal_mul] using h
        have hprod := MarkovChain.IsStationary.mul_returnTime_eq_one hrev.isStationary y
          (fun w _ ↦ hirr.hittingTime_ne_top y w)
        have hprod_real : (π y).toReal * (P.returnTime y).toReal = 1 := by
          have h := congrArg ENNReal.toReal hprod
          rwa [ENNReal.toReal_mul, ENNReal.toReal_one] at h
        rw [hret_real] at hprod_real
        linarith
      · simp only [hyz, ↓reduceIte]
        have hrec := hittingTime_toReal_eq_of_ne hirr (Ne.symm hyz)
        have hsub : ∑ w : V, (P z w).toReal * (P.hittingTime y w).toReal =
            (P.hittingTime y z).toReal - 1 := by linarith
        rw [hsub]
        ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hcorr : ∑ y : V, (if y = z then 1 - (π z).toReal else -(π y).toReal) = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
      simp only [↓reduceIte]
      have herase : ∑ y ∈ Finset.univ.erase z,
          (if y = z then 1 - (π z).toReal else -(π y).toReal) =
          -(∑ y ∈ Finset.univ.erase z, (π y).toReal) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        simp [Finset.ne_of_mem_erase hy]
      rw [herase]
      have htot := Cslib.Probability.PMF.sum_toReal π
      have hsp := Finset.add_sum_erase Finset.univ (fun y ↦ (π y).toReal) (Finset.mem_univ z)
      linarith
    rw [hcorr, add_zero]
  have hconst : ∀ z : V, K z = K x := fun z ↦ const_of_stepOp_eq_self hirr hharm z x
  have havg : K x = ∑ y : V, (π y).toReal *
      ((1 - (π y).toReal) * spectralHittingTime P π y) := by
    calc K x = (∑ z : V, (π z).toReal) * K x := by
          rw [Cslib.Probability.PMF.sum_toReal π, one_mul]
      _ = ∑ z : V, (π z).toReal * K z := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ ↦ by rw [hconst z]
      _ = ∑ y : V, (π y).toReal * ∑ z : V, (π z).toReal * (P.hittingTime y z).toReal := by
          dsimp [K]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
      _ = ∑ y : V, (π y).toReal * ((1 - (π y).toReal) * spectralHittingTime P π y) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [spectralHittingTime_eq_classical hirr hrev y]
          have h1y : 1 - (π y).toReal ≠ 0 :=
            (sub_pos.mpr (hirr.stationary_lt_one hrev.isStationary y)).ne'
          congr 1
          field_simp [h1y]
  change K x ≤ maxHittingTime P π
  rw [havg]
  calc ∑ y : V, (π y).toReal * ((1 - (π y).toReal) * spectralHittingTime P π y)
      ≤ ∑ y : V, (π y).toReal * maxHittingTime P π := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
        have h1y : 1 - (π y).toReal ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := π y)]
        have hht_nn := spectralHittingTime_nonneg P π y
        have hle := spectralHittingTime_le_maxHittingTime P π y
        nlinarith
    _ = maxHittingTime P π := by
        rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal π, one_mul]

/-- **Worst-case hitting time bound**: `E_x[τ_g] ≤ 2 · HT` for all `x, g ∈ V`. -/
theorem hittingTime_toReal_le_two_mul_maxHT [DecidableEq V] [Nontrivial V]
    {P : MarkovChain V} {π : PMF V} (hirr : IsIrreducible P) (hrev : P.IsReversible π)
    (g x : V) : (P.hittingTime g x).toReal ≤ 2 * maxHittingTime P π := by
  have htri : ∀ y : V, (P.hittingTime g x).toReal ≤
      (P.hittingTime y x).toReal + (P.hittingTime g y).toReal := by
    intro y
    have h := P.hittingTime_le_add y g x
    have hle := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hirr.hittingTime_ne_top y x, hirr.hittingTime_ne_top g y⟩) h
    rwa [ENNReal.toReal_add (hirr.hittingTime_ne_top y x) (hirr.hittingTime_ne_top g y)] at hle
  have havg : (P.hittingTime g x).toReal ≤
      (∑ y : V, (π y).toReal * (P.hittingTime y x).toReal) +
        (∑ y : V, (π y).toReal * (P.hittingTime g y).toReal) := by
    calc (P.hittingTime g x).toReal
        = (∑ y : V, (π y).toReal) * (P.hittingTime g x).toReal := by
          rw [Cslib.Probability.PMF.sum_toReal π, one_mul]
      _ = ∑ y : V, (π y).toReal * (P.hittingTime g x).toReal := Finset.sum_mul _ _ _
      _ ≤ ∑ y : V, (π y).toReal * ((P.hittingTime y x).toReal + (P.hittingTime g y).toReal) :=
          Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left (htri y) ENNReal.toReal_nonneg
      _ = _ := by simp_rw [mul_add, Finset.sum_add_distrib]
  have h1 := sum_stationary_mul_hittingTime_le_maxHT hirr hrev x
  have h2 : ∑ y : V, (π y).toReal * (P.hittingTime g y).toReal ≤ maxHittingTime P π := by
    have hspec := spectralHittingTime_eq_classical hirr hrev g
    have h1g_pos : 0 < 1 - (π g).toReal :=
      sub_pos.mpr (hirr.stationary_lt_one hrev.isStationary g)
    have h1g_le : 1 - (π g).toReal ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := π g)]
    have heq : ∑ y : V, (π y).toReal * (P.hittingTime g y).toReal =
        (1 - (π g).toReal) * spectralHittingTime P π g := by
      rw [hspec]
      field_simp [h1g_pos.ne']
    rw [heq]
    have hle := spectralHittingTime_le_maxHittingTime P π g
    have hnn := spectralHittingTime_nonneg P π g
    nlinarith
  linarith

/-- Spectral gap bound for the absorbing chain `D(P')`:
any real vector `v` with `v(g) = 0`, `v ≠ 0`, and `D(P') v = λ v` satisfies
`1 - λ ≥ 1 / (2 · HT)`. -/
private theorem absorbing_eigenvalue_gap [DecidableEq V] [Nontrivial V]
    {P : MarkovChain V} {π : PMF V} (hirr : IsIrreducible P) (hrev : P.IsReversible π) (g : V)
    {v : V → ℝ} {lam : ℝ} (hv_ne : v ≠ 0) (hvg : v g = 0)
    (heig : discriminantMatrix (absorbingChain P {g}) *ᵥ v = lam • v) :
    (2 * maxHittingTime P π)⁻¹ ≤ 1 - lam := by
  set P' := absorbingChain P {g}
  have hHT1 : 1 ≤ maxHittingTime P π := one_le_maxHittingTime hirr hrev
  have h2HT : 0 < 2 * maxHittingTime P π := by linarith
  by_cases hlam : lam ≤ 0
  · have hinv_le : (2 * maxHittingTime P π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  · push Not at hlam
    have hpoint : ∀ x : V, lam * |v x| ≤ (discriminantMatrix P' *ᵥ (fun y ↦ |v y|)) x := by
      intro x
      have hx := congrFun heig x
      simp only [Pi.smul_apply, smul_eq_mul] at hx
      rw [← abs_of_pos hlam, ← abs_mul, ← hx, Matrix.mulVec, dotProduct, Matrix.mulVec,
        dotProduct]
      calc |∑ y : V, discriminantMatrix P' x y * v y|
          ≤ ∑ y : V, |discriminantMatrix P' x y * v y| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ y : V, discriminantMatrix P' x y * |v y| := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [abs_mul, discriminantMatrix_apply, abs_of_nonneg (Real.sqrt_nonneg _)]
    let u₀ : V → ℝ := fun x ↦ Real.sqrt (π x).toReal * (P.hittingTime g x).toReal
    have hu₀_nn : ∀ x : V, 0 ≤ u₀ x := fun x ↦
      mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
    have hsum_le :
        ∑ x : V, u₀ x * (|v x| - (discriminantMatrix P' *ᵥ (fun y ↦ |v y|)) x) ≤
          (1 - lam) * ∑ x : V, u₀ x * |v x| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hx := hpoint x
      have hu := hu₀_nn x
      nlinarith
    have hsym : ∑ x : V, u₀ x * (|v x| - (discriminantMatrix P' *ᵥ (fun y ↦ |v y|)) x) =
        ∑ x : V, (if x = g then 0 else Real.sqrt (π x).toReal) * |v x| := by
      have hcomm : ∑ x : V, u₀ x * (discriminantMatrix P' *ᵥ (fun y ↦ |v y|)) x =
          ∑ y : V, (discriminantMatrix P' *ᵥ u₀) y * |v y| := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        have hD : discriminantMatrix P' x y = discriminantMatrix P' y x := by
          have h := congrFun (congrFun (discriminantMatrix_isHermitian P') y) x
          simpa only [Matrix.conjTranspose_apply, star_trivial] using h
        rw [hD]
        ring
      simp_rw [mul_sub, Finset.sum_sub_distrib, hcomm, ← Finset.sum_sub_distrib, ← sub_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 1
      exact sub_discriminant_absorbing_mulVec_hitting hirr hrev g x
    have hrhs_le : ∑ x : V, u₀ x * |v x| ≤
        (2 * maxHittingTime P π) *
          ∑ x : V, (if x = g then 0 else Real.sqrt (π x).toReal) * |v x| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      by_cases hxg : x = g
      · subst hxg; simp [hvg]
      · simp only [hxg, ↓reduceIte]
        have hle := hittingTime_toReal_le_two_mul_maxHT hirr hrev g x
        have hsq : 0 ≤ Real.sqrt (π x).toReal := Real.sqrt_nonneg _
        have habs : 0 ≤ |v x| := abs_nonneg _
        dsimp [u₀]
        nlinarith [mul_nonneg hsq habs]
    have hpos_sum : 0 < ∑ x : V, (if x = g then 0 else Real.sqrt (π x).toReal) * |v x| := by
      have ⟨x₀, hx₀⟩ : ∃ x₀ : V, v x₀ ≠ 0 := Function.ne_iff.mp hv_ne
      have hx₀g : x₀ ≠ g := fun h ↦ hx₀ (h ▸ hvg)
      have hterm_pos : 0 < (if x₀ = g then 0 else Real.sqrt (π x₀).toReal) * |v x₀| := by
        simp only [hx₀g, ↓reduceIte]
        exact mul_pos (Real.sqrt_pos.mpr (hirr.stationary_pos hrev.isStationary x₀))
          (abs_pos.mpr hx₀)
      refine lt_of_lt_of_le hterm_pos ?_
      exact Finset.single_le_sum
        (f := fun x ↦ (if x = g then 0 else Real.sqrt (π x).toReal) * |v x|)
        (fun x _ ↦ by split_ifs <;> positivity) (Finset.mem_univ x₀)
    have h1 : ∑ x : V, (if x = g then 0 else Real.sqrt (π x).toReal) * |v x| ≤
        (1 - lam) * ((2 * maxHittingTime P π) *
          ∑ x : V, (if x = g then 0 else Real.sqrt (π x).toReal) * |v x|) := by
      have h1mlam : 0 ≤ 1 - lam := by
        have h0 : 0 ≤ (1 - lam) * ∑ x : V, u₀ x * |v x| := by
          rw [← hsym] at hpos_sum
          linarith
        by_contra hneg
        push Not at hneg
        have hu_pos : 0 < ∑ x : V, u₀ x * |v x| := by
          have ⟨x₀, hx₀⟩ : ∃ x₀ : V, v x₀ ≠ 0 := Function.ne_iff.mp hv_ne
          have hx₀g : x₀ ≠ g := fun h ↦ hx₀ (h ▸ hvg)
          have hterm_pos : 0 < u₀ x₀ * |v x₀| := by
            have h1 := one_le_hittingTime_toReal_of_ne hirr hx₀g
            have h2 := Real.sqrt_pos.mpr (hirr.stationary_pos hrev.isStationary x₀)
            have h3 := abs_pos.mpr hx₀
            dsimp [u₀]
            positivity
          exact lt_of_lt_of_le hterm_pos
            (Finset.single_le_sum (f := fun x ↦ u₀ x * |v x|)
              (fun x _ ↦ mul_nonneg (hu₀_nn x) (abs_nonneg _)) (Finset.mem_univ x₀))
        nlinarith
      rw [hsym] at hsum_le
      exact le_trans hsum_le (mul_le_mul_of_nonneg_left hrhs_le h1mlam)
    have h2 : 1 ≤ (1 - lam) * (2 * maxHittingTime P π) := by nlinarith
    rw [inv_le_iff_one_le_mul₀ h2HT]
    linarith

/-- Any eigenvector `v` of `D(P')` with eigenvalue `1` vanishes off `g` (so `1` is a simple
eigenvalue of `D(P')` with eigenspace `ℝ |g⟩`). -/
private theorem absorbing_eigenvector_eq_zero_of_eigenvalue_one [DecidableEq V] [Nontrivial V]
    {P : MarkovChain V} {π : PMF V} (hirr : IsIrreducible P) (hrev : P.IsReversible π)
    (g k : V) (h1 : discEigenvalue (absorbingChain P {g}) k = 1) {x : V} (hxg : x ≠ g) :
    ((discriminantMatrix_isHermitian (absorbingChain P {g})).eigenvectorBasis k).ofLp x = 0 := by
  set P' := absorbingChain P {g}
  let v : V → ℝ := fun y ↦
    if y = g then 0 else ((discriminantMatrix_isHermitian P').eigenvectorBasis k).ofLp y
  by_contra hx0
  have hv_ne : v ≠ 0 := by
    intro hv0
    have := congrFun hv0 x
    simp only [v, hxg, ↓reduceIte, Pi.zero_apply] at this
    exact hx0 this
  have hvg : v g = 0 := by simp [v]
  have heig : discriminantMatrix P' *ᵥ v = (1 : ℝ) • v := by
    ext y
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, one_smul]
    have horig := congrFun (discriminantMatrix_mulVec_eigenvectorBasis P' k) y
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, h1, one_mul] at horig
    by_cases hyg : y = g
    · subst hyg
      simp only [v, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      rw [discriminantMatrix_absorbing_apply]
      by_cases hzg : z = y <;> simp [hzg]
    · simp only [v, hyg, ↓reduceIte]
      rw [← horig]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [discriminantMatrix_absorbing_apply]
      by_cases hzg : z = g <;> simp [hyg, hzg]
  have hgap := absorbing_eigenvalue_gap hirr hrev g hv_ne hvg heig
  rw [sub_self] at hgap
  have hpos : 0 < (2 * maxHittingTime P π)⁻¹ :=
    inv_pos.mpr (by linarith [one_le_maxHittingTime hirr hrev])
  linarith

/-- **Spectral Gap Bound for All Interpolated Chains `P(s)` (`s ∈ [0, 1]`)**:
For every irreducible reversible Markov chain `P` on a nontrivial state space `V`, every
single marked vertex `g`, every `s ∈ [0, 1]`, and every non-`1` eigenvalue `λ_k(s) < 1` of
`D(s)`, we have `1 - λ_k(s) ≥ 1 / (2 · HT)`. -/
theorem one_sub_discEigenvalue_interpolated_ge [DecidableEq V] [Nontrivial V]
    {P : MarkovChain V} {π : PMF V} (hirr : IsIrreducible P) (hrev : P.IsReversible π)
    (g : V) (s : Set.Icc (0 : ℝ) 1) {k : V}
    (hlt : discEigenvalue (interpolatedChain P {g} s) k < 1) :
    (2 * maxHittingTime P π)⁻¹ ≤ 1 - discEigenvalue (interpolatedChain P {g} s) k := by
  by_cases hs1 : s.1 = 1
  · have hseq : s = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext hs1
    subst hseq
    rw [interpolatedChain_one] at hlt ⊢
    set P' := absorbingChain P {g}
    let v : V → ℝ := fun y ↦
      ((discriminantMatrix_isHermitian P').eigenvectorBasis k).ofLp y
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hnorm := (discriminantMatrix_isHermitian P').eigenvectorBasis.orthonormal.1 k
      have hzero : (discriminantMatrix_isHermitian P').eigenvectorBasis k = 0 := by
        ext y; exact congrFun hv0 y
      rw [hzero, norm_zero] at hnorm
      norm_num at hnorm
    have hvg : v g = 0 := by
      have hg := congrFun (discriminantMatrix_mulVec_eigenvectorBasis P' k) g
      rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hg
      have hterm : ∀ y : V, discriminantMatrix P' g y * v y = if y = g then v g else 0 := by
        intro y
        rw [discriminantMatrix_absorbing_apply]
        by_cases hyg : y = g <;> simp [hyg]
      have hsum : ∑ y : V, discriminantMatrix P' g y * v y = v g := by
        simp_rw [hterm]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      change ∑ y : V, discriminantMatrix P' g y * v y = discEigenvalue P' k * v g at hg
      rw [hsum] at hg
      have hne : 1 - discEigenvalue P' k ≠ 0 := (sub_pos.mpr hlt).ne'
      have hmul : (1 - discEigenvalue P' k) * v g = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hne
    exact absorbing_eigenvalue_gap hirr hrev g hv_ne hvg
      (discriminantMatrix_mulVec_eigenvectorBasis P' k)
  · have hslt : s.1 < 1 := lt_of_le_of_ne s.2.2 hs1
    have h1s : 0 < 1 - s.1 := sub_pos.mpr hslt
    have hpos : 0 < interpNorm π {g} s := interpNorm_pos (Or.inl hslt)
    set Ps := interpolatedChain P {g} s
    set πs := interpolatedStationary π {g} s hpos
    have hrevs : Ps.IsReversible πs := isReversible_interpolatedChain hrev {g} s hpos
    have hπs_pos : ∀ x : V, 0 < (πs x).toReal :=
      (hirr.interpolatedChain {g} hslt).stationary_pos hrevs.isStationary
    let v := (discriminantMatrix_isHermitian Ps).eigenvectorBasis k
    let f : V → ℝ := fun x ↦ v.ofLp x / Real.sqrt (πs x).toReal
    have hf_var : ∑ x : V, (πs x).toReal * f x ^ 2 = 1 := by
      have hnorm := (discriminantMatrix_isHermitian Ps).eigenvectorBasis.orthonormal.1 k
      have hsq : ‖v‖ ^ 2 = 1 := by rw [hnorm, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      have hterm : ∀ x : V, (πs x).toReal * f x ^ 2 = ‖v.ofLp x‖ ^ 2 := by
        intro x
        dsimp [f]
        rw [sq_abs, div_pow, Real.sq_sqrt (hπs_pos x).le]
        field_simp [(hπs_pos x).ne']
      simp_rw [hterm]
      exact hsq
    have hf_mean : ∑ x : V, (πs x).toReal * f x = 0 := by
      have hstat_eig := discriminantMatrix_mulVec_sqrt hrevs
      have hsym : ∑ x : V, Real.sqrt (πs x).toReal * (discriminantMatrix Ps *ᵥ v.ofLp) x =
          ∑ x : V, (discriminantMatrix Ps *ᵥ fun y ↦ Real.sqrt (πs y).toReal) x * v.ofLp x := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        have hD : discriminantMatrix Ps x y = discriminantMatrix Ps y x := by
          have h := congrFun (congrFun (discriminantMatrix_isHermitian Ps) y) x
          simpa only [Matrix.conjTranspose_apply, star_trivial] using h
        rw [hD]
        ring
      have heig : ∀ x : V, (discriminantMatrix Ps *ᵥ v.ofLp) x =
          discEigenvalue Ps k * v.ofLp x :=
        fun x ↦ congrFun (discriminantMatrix_mulVec_eigenvectorBasis Ps k) x
      simp_rw [heig, hstat_eig] at hsym
      have hleft : ∑ x : V, Real.sqrt (πs x).toReal * (discEigenvalue Ps k * v.ofLp x) =
          discEigenvalue Ps k * ∑ x : V, Real.sqrt (πs x).toReal * v.ofLp x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hleft] at hsym
      have hzero : ∑ x : V, Real.sqrt (πs x).toReal * v.ofLp x = 0 := by
        have hmul : (1 - discEigenvalue Ps k) *
            ∑ x : V, Real.sqrt (πs x).toReal * v.ofLp x = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left (sub_pos.mpr hlt).ne'
      rw [← hzero]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp [f]
      have hsqx : Real.sqrt (πs x).toReal * Real.sqrt (πs x).toReal = (πs x).toReal :=
        Real.mul_self_sqrt (hπs_pos x).le
      have hsqpos : 0 < Real.sqrt (πs x).toReal := Real.sqrt_pos.mpr (hπs_pos x)
      calc (πs x).toReal * (v.ofLp x / Real.sqrt (πs x).toReal)
          = Real.sqrt (πs x).toReal * Real.sqrt (πs x).toReal *
              (v.ofLp x / Real.sqrt (πs x).toReal) := by rw [hsqx]
        _ = Real.sqrt (πs x).toReal * v.ofLp x := by field_simp [hsqpos.ne']
    have hdir_s : 1 - discEigenvalue Ps k = Ps.dirichletForm πs f := by
      rw [hrevs.dirichletForm_eq_sub, hf_var]
      congr 1
      have hq : ∑ x : V, (πs x).toReal * f x * Ps.stepOp f x = discEigenvalue Ps k := by
        have hstep : ∀ x : V, (πs x).toReal * f x * Ps.stepOp f x =
            v.ofLp x * (discriminantMatrix Ps *ᵥ v.ofLp) x := by
          intro x
          rw [stepOp_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have hsqx : 0 < Real.sqrt (πs x).toReal := Real.sqrt_pos.mpr (hπs_pos x)
          have hsqy : 0 < Real.sqrt (πs y).toReal := Real.sqrt_pos.mpr (hπs_pos y)
          have hmul := discriminantMatrix_mul_sqrt_eq hrevs x y
          have hfx : (πs x).toReal * f x = Real.sqrt (πs x).toReal * v.ofLp x := by
            dsimp [f]
            have hxsq : Real.sqrt (πs x).toReal * Real.sqrt (πs x).toReal = (πs x).toReal :=
              Real.mul_self_sqrt (hπs_pos x).le
            calc (πs x).toReal * (v.ofLp x / Real.sqrt (πs x).toReal)
                = Real.sqrt (πs x).toReal * Real.sqrt (πs x).toReal *
                    (v.ofLp x / Real.sqrt (πs x).toReal) := by rw [hxsq]
              _ = Real.sqrt (πs x).toReal * v.ofLp x := by field_simp [hsqx.ne']
          rw [hfx]
          dsimp [f]
          calc Real.sqrt (πs x).toReal * v.ofLp x *
                  ((Ps x y).toReal * (v.ofLp y / Real.sqrt (πs y).toReal))
              = v.ofLp x * ((Real.sqrt (πs x).toReal * (Ps x y).toReal) /
                  Real.sqrt (πs y).toReal) * v.ofLp y := by ring
            _ = v.ofLp x * ((discriminantMatrix Ps x y * Real.sqrt (πs y).toReal) /
                  Real.sqrt (πs y).toReal) * v.ofLp y := by rw [← hmul]
            _ = v.ofLp x * (discriminantMatrix Ps x y * v.ofLp y) := by field_simp [hsqy.ne']
        simp_rw [hstep]
        have heig : ∀ x : V, (discriminantMatrix Ps *ᵥ v.ofLp) x =
            discEigenvalue Ps k * v.ofLp x :=
          fun x ↦ congrFun (discriminantMatrix_mulVec_eigenvectorBasis Ps k) x
        simp_rw [heig]
        have hsum : ∑ x : V, v.ofLp x * (discEigenvalue Ps k * v.ofLp x) =
            discEigenvalue Ps k * ∑ x : V, v.ofLp x ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
        rw [hsum]
        have hnorm : ∑ x : V, v.ofLp x ^ 2 = 1 := by
          have h1 := (discriminantMatrix_isHermitian Ps).eigenvectorBasis.orthonormal.1 k
          have h2 : ‖v‖ ^ 2 = 1 := by rw [h1, one_pow]
          rw [EuclideanSpace.norm_sq_eq] at h2
          simpa [Real.norm_eq_abs, sq_abs] using h2
        rw [hnorm, mul_one]
      exact hq.symm
    let fShift : V → ℝ := fun x ↦ f x - f g
    have hdir_scale : Ps.dirichletForm πs f =
        (1 - s.1) / interpNorm π {g} s * P.dirichletForm π fShift := by
      rw [← dirichletForm_sub_const Ps πs f (f g)]
      change Ps.dirichletForm πs fShift =
        (1 - s.1) / interpNorm π {g} s * P.dirichletForm π fShift
      rw [hrevs.dirichletForm_eq_sub, hrev.dirichletForm_eq_sub]
      have hvar_eq : ∑ x : V, (πs x).toReal * fShift x ^ 2 =
          (1 - s.1) / interpNorm π {g} s * ∑ x : V, (π x).toReal * fShift x ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hxg : x = g
        · subst hxg; simp [fShift]
        · rw [interpolatedStationary_apply_of_not_mem π s hpos (by simp [hxg])]
          ring
      have hquad_eq : ∑ x : V, (πs x).toReal * fShift x * Ps.stepOp fShift x =
          (1 - s.1) / interpNorm π {g} s *
            ∑ x : V, (π x).toReal * fShift x * P.stepOp fShift x := by
        simp only [stepOp_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hxg : x = g
        · subst hxg; simp [fShift]
        · rw [interpolatedStationary_apply_of_not_mem π s hpos (by simp [hxg]),
            interpolatedChain_apply_of_not_mem P s (by simp [hxg])]
          ring
      rw [hvar_eq, hquad_eq]
      ring
    have hvar_ge :
        1 ≤ (1 - s.1) / interpNorm π {g} s * ∑ x : V, (π x).toReal * fShift x ^ 2 := by
      have hvar_eq : (1 - s.1) / interpNorm π {g} s * ∑ x : V, (π x).toReal * fShift x ^ 2 =
          ∑ x : V, (πs x).toReal * fShift x ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hxg : x = g
        · subst hxg; simp [fShift]
        · rw [interpolatedStationary_apply_of_not_mem π s hpos (by simp [hxg])]
          ring
      rw [hvar_eq]
      have hexp : ∑ x : V, (πs x).toReal * fShift x ^ 2 =
          (∑ x : V, (πs x).toReal * f x ^ 2) -
            2 * f g * (∑ x : V, (πs x).toReal * f x) +
            f g ^ 2 * (∑ x : V, (πs x).toReal) := by
        simp_rw [fShift, sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.mul_sum]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun x _ ↦ by ring
        · refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hexp, hf_var, hf_mean, Cslib.Probability.PMF.sum_toReal πs]
      nlinarith [sq_nonneg (f g)]
    set P' := absorbingChain P {g}
    let w : EuclideanSpace ℝ V := WithLp.toLp 2 fun x ↦ Real.sqrt (π x).toReal * fShift x
    have hw_norm_sq : ‖w‖ ^ 2 = ∑ x : V, (π x).toReal * fShift x ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [w, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    have hdir_w : P.dirichletForm π fShift =
        ‖w‖ ^ 2 - ∑ x : V, w.ofLp x * (discriminantMatrix P' *ᵥ w.ofLp) x := by
      rw [hrev.dirichletForm_eq_sub, hw_norm_sq]
      congr 1
      simp only [stepOp_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hxg : x = g
      · subst hxg; simp [w, fShift]
      · by_cases hyg : y = g
        · subst hyg; simp [w, fShift]
        · rw [discriminantMatrix_absorbing_apply]
          simp only [hxg, hyg, ↓reduceIte]
          have hsim := discriminantMatrix_mul_sqrt_eq hrev x y
          dsimp [w]
          have hxsq : Real.sqrt (π x).toReal * Real.sqrt (π x).toReal = (π x).toReal :=
            Real.mul_self_sqrt ENNReal.toReal_nonneg
          calc (π x).toReal * fShift x * ((P x y).toReal * fShift y)
              = (Real.sqrt (π x).toReal * Real.sqrt (π x).toReal) * fShift x *
                  ((P x y).toReal * fShift y) := by rw [hxsq]
            _ = Real.sqrt (π x).toReal * fShift x *
                  ((Real.sqrt (π x).toReal * (P x y).toReal) * fShift y) := by ring
            _ = Real.sqrt (π x).toReal * fShift x *
                  ((discriminantMatrix P x y * Real.sqrt (π y).toReal) * fShift y) := by rw [← hsim]
            _ = Real.sqrt (π x).toReal * fShift x *
                  (discriminantMatrix P x y * (Real.sqrt (π y).toReal * fShift y)) := by ring
    let b' := (discriminantMatrix_isHermitian P').eigenvectorBasis
    have hparseval : ‖w‖ ^ 2 = ∑ j : V, inner ℝ (b' j) w ^ 2 := by
      have h1 := b'.sum_sq_norm_inner_right w
      simpa only [Real.norm_eq_abs, sq_abs] using h1.symm
    have hquad_spec : ∑ x : V, w.ofLp x * (discriminantMatrix P' *ᵥ w.ofLp) x =
        ∑ j : V, discEigenvalue P' j * inner ℝ (b' j) w ^ 2 := by
      have hw_exp : w = ∑ j : V, inner ℝ (b' j) w • b' j := (b'.sum_repr' w).symm
      have hmul_exp : discriminantMatrix P' *ᵥ w.ofLp =
          ∑ j : V, (discEigenvalue P' j * inner ℝ (b' j) w) • (b' j).ofLp := by
        ext x
        conv_lhs => rw [hw_exp]
        rw [WithLp.ofLp_sum, Matrix.mulVec_sum, Finset.sum_apply, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        have heig := congrFun (discriminantMatrix_mulVec_eigenvectorBasis P' j) x
        change inner ℝ (b' j) w * (discriminantMatrix P' *ᵥ (b' j).ofLp) x = _
        rw [heig, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hmul_exp]
      simp_rw [Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hinner : ∑ x : V, w.ofLp x * (b' j).ofLp x = inner ℝ (b' j) w := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp only [star_trivial]
      calc ∑ x : V, w.ofLp x * ((discEigenvalue P' j * inner ℝ (b' j) w) • (b' j).ofLp) x
          = (discEigenvalue P' j * inner ℝ (b' j) w) * ∑ x : V, w.ofLp x * (b' j).ofLp x := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ by
              simp only [Pi.smul_apply, smul_eq_mul]; ring
        _ = discEigenvalue P' j * inner ℝ (b' j) w ^ 2 := by rw [hinner]; ring
    have hdir_lb : (2 * maxHittingTime P π)⁻¹ * ‖w‖ ^ 2 ≤ P.dirichletForm π fShift := by
      rw [hdir_w, hparseval, hquad_spec, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hfact : inner ℝ (b' j) w ^ 2 - discEigenvalue P' j * inner ℝ (b' j) w ^ 2 =
          (1 - discEigenvalue P' j) * inner ℝ (b' j) w ^ 2 := by ring
      rw [hfact]
      by_cases hj1 : discEigenvalue P' j = 1
      · have hinner0 : inner ℝ (b' j) w = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          by_cases hxg : x = g
          · subst hxg; simp [w, fShift]
          · have h0 := absorbing_eigenvector_eq_zero_of_eigenvalue_one hirr hrev g j hj1 hxg
            simp [b', h0]
        rw [hinner0]
        simp
      · have hjlt : discEigenvalue P' j < 1 :=
          lt_of_le_of_ne (abs_le.mp (abs_discEigenvalue_le_one P' j)).2 hj1
        have hgap_j : (2 * maxHittingTime P π)⁻¹ ≤ 1 - discEigenvalue P' j := by
          let v' : V → ℝ := fun y ↦ (b' j).ofLp y
          have hv'_ne : v' ≠ 0 := by
            intro hv0
            have hnorm := b'.orthonormal.1 j
            have hzero : b' j = 0 := by ext y; exact congrFun hv0 y
            rw [hzero, norm_zero] at hnorm
            norm_num at hnorm
          have hv'g : v' g = 0 := by
            have hg := congrFun (discriminantMatrix_mulVec_eigenvectorBasis P' j) g
            rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hg
            have hterm : ∀ y : V, discriminantMatrix P' g y * v' y = if y = g then v' g else 0 := by
              intro y
              rw [discriminantMatrix_absorbing_apply]
              by_cases hyg : y = g <;> simp [hyg]
            have hsum : ∑ y : V, discriminantMatrix P' g y * v' y = v' g := by
              simp_rw [hterm]
              rw [Finset.sum_ite_eq']
              simp only [Finset.mem_univ, ↓reduceIte]
            change ∑ y : V, discriminantMatrix P' g y * v' y = discEigenvalue P' j * v' g at hg
            rw [hsum] at hg
            have hmul : (1 - discEigenvalue P' j) * v' g = 0 := by linarith
            exact (mul_eq_zero.mp hmul).resolve_left (sub_pos.mpr hjlt).ne'
          exact absorbing_eigenvalue_gap hirr hrev g hv'_ne hv'g
            (discriminantMatrix_mulVec_eigenvectorBasis P' j)
        exact mul_le_mul_of_nonneg_right hgap_j (sq_nonneg _)
    have hcoeff : 0 ≤ (1 - s.1) / interpNorm π {g} s := div_nonneg h1s.le hpos.le
    have h2HT_inv_nn : 0 ≤ (2 * maxHittingTime P π)⁻¹ :=
      inv_nonneg.mpr (by linarith [one_le_maxHittingTime hirr hrev])
    rw [hdir_s, hdir_scale]
    calc (2 * maxHittingTime P π)⁻¹
        = (2 * maxHittingTime P π)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (2 * maxHittingTime P π)⁻¹ *
            ((1 - s.1) / interpNorm π {g} s * ∑ x : V, (π x).toReal * fShift x ^ 2) :=
          mul_le_mul_of_nonneg_left hvar_ge h2HT_inv_nn
      _ = (1 - s.1) / interpNorm π {g} s * ((2 * maxHittingTime P π)⁻¹ * ‖w‖ ^ 2) := by
          rw [hw_norm_sq]; ring
      _ ≤ (1 - s.1) / interpNorm π {g} s * P.dirichletForm π fShift :=
          mul_le_mul_of_nonneg_left hdir_lb hcoeff

end KemenyAndSpectralGap

end Papers.arxiv_2209_04162
