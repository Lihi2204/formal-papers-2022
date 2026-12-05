module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ming-Deh A. Huang, "On product
   decomposition", arXiv:2201.00653, https://arxiv.org/abs/2201.00653. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2201_00653.AlgebraicPreliminaries
public import Papers.arxiv_2201_00653.LastFallDegree

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Univariate Frobenius Systems and Lemma 3.4 (`\label{dp}`)

This module formalizes the single-block univariate Frobenius system
$\mathcal{F} = \{f(X_0), X_0^p - X_1, \ldots, X_{m-1}^p - X_0\}$, degree-controlled Euclidean
reduction and Bézout identities, Lemma 3.4 (`\label{dp}`), and a boundary counterexample at
$\deg f = 0$ under standard Lean axioms, following Subsection 3.2 of Ming-Deh A. Huang,
*On product decomposition* (`arXiv:2201.00653v1`).

## Main declarations

* `Papers.«arxiv-2201.00653».univarFrobSystem`: the univariate Frobenius-chain system
  $\{f(X_0)\} \cup \{X_j^p - X_{j+1} : j \in \mathrm{Fin}\, m\}$.
* `Papers.«arxiv-2201.00653».totalDegree_aeval_X`,
  `Papers.«arxiv-2201.00653».modFall_univar_mod_of_mem`,
  `Papers.«arxiv-2201.00653».exists_bezout_deg_le`: univariate evaluation degree, Euclidean
  remainder congruence, and degree-bounded Bézout identity.
* `Papers.«arxiv-2201.00653».modFall_var_frobeniusChain_univariate`,
  `Papers.«arxiv-2201.00653».modFall_gcd_fieldPoly_zero`,
  `Papers.«arxiv-2201.00653».modFall_gcd_fieldPoly_zero_of_ne_zero`,
  `Papers.«arxiv-2201.00653».modFall_associated_gcd_fieldPoly_zero`: Lemma 3.4 (`\label{dp}`).
* `Papers.«arxiv-2201.00653».lemma_dp_counterexample_deg_zero`: boundary counterexample over
  $\mathbb{F}_4$ showing $1 \le \deg f$ is necessary in part 1 of Lemma 3.4.

## Source correspondence

* Subsection 3.2 (lines 361–379 of `arXiv:2201.00653v1`): `univarFrobSystem`,
  `modFall_var_frobeniusChain_univariate`, `modFall_gcd_fieldPoly_zero`,
  `modFall_gcd_fieldPoly_zero_of_ne_zero` (Lemma 3.4, `\label{dp}`).
-/

public section

namespace Papers.arxiv_2201_00653

open scoped BigOperators

noncomputable section

section UnivariateFrobenius

variable {σ k : Type*}

/-- The single-block Frobenius system
$\mathcal{F} = \{f(X_0),\; X_0^p - X_1, \ldots, X_{m-1}^p - X_0\} \subset k[X_0, \ldots, X_{m-1}]$
associated to a univariate polynomial $f \in k[X]$. -/
def univarFrobSystem (k : Type*) [Field k] (p m : ℕ) [NeZero m] (f : Polynomial k) :
    Set (MvPolynomial (Fin m) k) :=
  insert (Polynomial.aeval (MvPolynomial.X (0 : Fin m)) f)
    (Set.range fun j : Fin m ↦ MvPolynomial.X j ^ p - MvPolynomial.X (j + 1))

/-- Definitional unfolding of `univarFrobSystem`. -/
theorem univarFrobSystem_def (k : Type*) [Field k] (p m : ℕ) [NeZero m] (f : Polynomial k) :
    univarFrobSystem k p m f =
      insert (Polynomial.aeval (MvPolynomial.X (0 : Fin m)) f)
        (Set.range fun j : Fin m ↦ MvPolynomial.X j ^ p - MvPolynomial.X (j + 1)) := by rfl

@[simp]
theorem mem_univarFrobSystem_iff [Field k] {p m : ℕ} [NeZero m] {f : Polynomial k}
    {q : MvPolynomial (Fin m) k} :
    q ∈ univarFrobSystem k p m f ↔
      q = Polynomial.aeval (MvPolynomial.X (0 : Fin m)) f ∨
      ∃ j : Fin m, MvPolynomial.X j ^ p - MvPolynomial.X (j + 1) = q := by
  simp [univarFrobSystem_def]

/-- Total degree of a univariate polynomial embedded at coordinate `i₀` equals its `natDegree`. -/
theorem totalDegree_aeval_X [CommRing k] (i₀ : σ) (u : Polynomial k) :
    (Polynomial.aeval (MvPolynomial.X i₀ : MvPolynomial σ k) u).totalDegree = u.natDegree := by
  classical
  have hcoeff : ∀ (p : Polynomial k) (s : σ →₀ ℕ),
      (Polynomial.aeval (MvPolynomial.X i₀ : MvPolynomial σ k) p).coeff s =
        if s = Finsupp.single i₀ (s i₀) then p.coeff (s i₀) else 0 := by
    intro p s
    induction p using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [map_add]
      change (Polynomial.aeval (MvPolynomial.X i₀) a +
          Polynomial.aeval (MvPolynomial.X i₀) b).coeff s = _
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb, Polynomial.coeff_add]
      split_ifs <;> ring
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_X_pow_eq_monomial,
        MvPolynomial.coeff_monomial, Polynomial.coeff_C_mul_X_pow]
      by_cases hs : s = Finsupp.single i₀ (s i₀)
      · by_cases hn : n = s i₀
        · subst hn; have hsym : Finsupp.single i₀ (s i₀) = s := hs.symm
          split_ifs <;> first | rfl | contradiction
        · have hne : Finsupp.single i₀ n ≠ s :=
            fun h ↦ hn (by simpa using DFunLike.congr_fun h i₀)
          have hne' : s i₀ ≠ n := Ne.symm hn
          split_ifs <;> first | rfl | contradiction
      · have hne : Finsupp.single i₀ n ≠ s := fun h ↦ hs (by rw [← h, Finsupp.single_eq_same])
        split_ifs <;> first | rfl | contradiction
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  · refine le_antisymm (totalDegree_aeval_X_le i₀ u) ?_
    have hmem : Finsupp.single i₀ u.natDegree ∈
        (Polynomial.aeval (MvPolynomial.X i₀ : MvPolynomial σ k) u).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff]
      simp [Polynomial.leadingCoeff_ne_zero.mpr hu0]
    simpa using MvPolynomial.le_totalDegree hmem

/-- Univariate Euclidean remainder reduction inside `fallSubspace F B`: if `aeval (X i₀) f` lies
in `fallSubspace F B` with `f ≠ 0`, then every univariate polynomial `u` with `u.natDegree ≤ B`
satisfies `u(X_{i₀}) ≡_B (u % f)(X_{i₀}) (mod F)`. -/
theorem modFall_univar_mod_of_mem [Field k] {F : Set (MvPolynomial σ k)} {i₀ : σ}
    {f : Polynomial k} (hf : f ≠ 0) {B : ℕ}
    (hfmem : Polynomial.aeval (MvPolynomial.X i₀) f ∈ fallSubspace F B)
    (u : Polynomial k) (hu : u.natDegree ≤ B) :
    ModFall F B (Polynomial.aeval (MvPolynomial.X i₀) u)
      (Polynomial.aeval (MvPolynomial.X i₀) (u % f)) := by
  classical
  have hdiv : u - u % f = (u / f) * f := by
    have h := EuclideanDomain.div_add_mod u f
    linear_combination -h
  have hdeg : ((u / f) * f).natDegree ≤ B := by
    rw [← hdiv]
    rcases eq_or_ne (u / f) 0 with hq0 | hq0
    · rw [hdiv, hq0, zero_mul, Polynomial.natDegree_zero]; exact Nat.zero_le B
    · have hmod_le : (u % f).natDegree ≤ u.natDegree := by
        by_cases hfd : f.natDegree = 0
        · have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hfd
          have hc0 : f.coeff 0 ≠ 0 := by intro h0; apply hf; rw [hfC, h0, map_zero]
          have hdvd : f ∣ u := ⟨u * Polynomial.C (f.coeff 0)⁻¹, by
            have hmul : Polynomial.C (f.coeff 0) * (u * Polynomial.C (f.coeff 0)⁻¹) = u := by
              ext n
              simp only [Polynomial.coeff_C_mul, Polynomial.coeff_mul_C]
              rw [← mul_assoc, mul_comm (f.coeff 0) (u.coeff n), mul_assoc, mul_inv_cancel₀ hc0,
                mul_one]
            simpa [← hfC] using hmul.symm⟩
          have hrem0 : u % f = 0 := EuclideanDomain.mod_eq_zero.mpr hdvd
          simp [hrem0]
        · have hle : f.natDegree ≤ u.natDegree := by
            by_contra hlt
            push Not at hlt
            have hdeg_lt : u.degree < f.degree := by
              rw [Polynomial.degree_eq_natDegree hf]
              exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hlt)
            exact hq0 ((Polynomial.div_eq_zero_iff hf).mpr hdeg_lt)
          exact (Polynomial.natDegree_mod_lt u hfd).le.trans hle
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le hu (hmod_le.trans hu))
  rw [modFall_iff_sub_mem, ← map_sub, hdiv, map_mul]
  refine mul_mem_fallSubspace hfmem (Polynomial.aeval (MvPolynomial.X i₀) (u / f)) ?_
  rw [← map_mul, totalDegree_aeval_X]
  exact hdeg

/-- Degree-controlled Bézout identity over a field: for any `f ≠ 0` and any `h : Polynomial k`,
there exist `A, B` with `A * h + B * f = gcd f h` and both product terms of degree at most
`f.natDegree + h.natDegree`. -/
theorem exists_bezout_deg_le [Field k] [DecidableEq k] (f h : Polynomial k) (hf : f ≠ 0) :
    ∃ A B : Polynomial k,
      A * h + B * f = EuclideanDomain.gcd f h ∧
      (A * h).natDegree ≤ f.natDegree + h.natDegree ∧
      (B * f).natDegree ≤ f.natDegree + h.natDegree := by
  let g := EuclideanDomain.gcd f h
  have hg_dvd_f : g ∣ f := EuclideanDomain.gcd_dvd_left f h
  have hg_deg : g.natDegree ≤ f.natDegree := Polynomial.natDegree_le_of_dvd hg_dvd_f hf
  rcases eq_or_ne h 0 with rfl | hh0
  · obtain ⟨B, hB⟩ := EuclideanDomain.dvd_gcd (dvd_refl f) (dvd_zero f)
    refine ⟨0, B, by rw [zero_mul, zero_add, mul_comm, ← hB], by simp, ?_⟩
    rw [mul_comm, ← hB]; exact hg_deg.trans (Nat.le_add_right _ _)
  · obtain ⟨f', hf'⟩ := hg_dvd_f
    obtain ⟨h', hh'⟩ := EuclideanDomain.gcd_dvd_right f h
    have hf'_ne : f' ≠ 0 := by intro h0; apply hf; rw [hf', h0, mul_zero]
    have hf'_deg : f'.natDegree ≤ f.natDegree :=
      Polynomial.natDegree_le_of_dvd ⟨g, by rw [mul_comm, ← hf']⟩ hf
    let A0 := EuclideanDomain.gcdB f h
    let B0 := EuclideanDomain.gcdA f h
    let A := A0 % f'
    let B := B0 + (A0 / f') * h'
    have hAB : A * h + B * f = g := by
      have hgcd : g = f * B0 + h * A0 := EuclideanDomain.gcd_eq_gcd_ab f h
      have hdiv : f' * (A0 / f') + A = A0 := EuclideanDomain.div_add_mod A0 f'
      calc A * h + B * f
          = A * (g * h') + (B0 + (A0 / f') * h') * (g * f') := by rw [← hf', ← hh']
        _ = (g * f') * B0 + (g * h') * (f' * (A0 / f') + A) := by ring
        _ = f * B0 + h * A0 := by rw [hdiv, ← hf', ← hh']
        _ = g := hgcd.symm
    have hA_deg : (A * h).natDegree ≤ f.natDegree + h.natDegree := by
      by_cases hfd : f'.natDegree = 0
      · have hf'C : f' = Polynomial.C (f'.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hfd
        have hc0 : f'.coeff 0 ≠ 0 := by intro h0; apply hf'_ne; rw [hf'C, h0, map_zero]
        have hdvd : f' ∣ A0 := ⟨A0 * Polynomial.C (f'.coeff 0)⁻¹, by
          have hmul : Polynomial.C (f'.coeff 0) * (A0 * Polynomial.C (f'.coeff 0)⁻¹) = A0 := by
            ext n
            simp only [Polynomial.coeff_C_mul, Polynomial.coeff_mul_C]
            rw [← mul_assoc, mul_comm (f'.coeff 0) (A0.coeff n), mul_assoc, mul_inv_cancel₀ hc0,
              mul_one]
          simpa [← hf'C] using hmul.symm⟩
        have hA0 : A = 0 := EuclideanDomain.mod_eq_zero.mpr hdvd
        simp [hA0]
      · have hAlt : A.natDegree < f'.natDegree := Polynomial.natDegree_mod_lt A0 hfd
        exact Polynomial.natDegree_mul_le.trans
          (Nat.add_le_add_right (hAlt.le.trans hf'_deg) _)
    have hB_deg : (B * f).natDegree ≤ f.natDegree + h.natDegree := by
      have hBf : B * f = g - A * h := by linear_combination hAB
      rw [hBf]
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le (hg_deg.trans (Nat.le_add_right _ _)) hA_deg)
    exact ⟨A, B, hAB, hA_deg, hB_deg⟩

private noncomputable def frobIterPoly [Field k] (p : ℕ) (f : Polynomial k) : ℕ → Polynomial k
  | 0 => Polynomial.X % f
  | r + 1 => (frobIterPoly p f r ^ p) % f

private lemma natDegree_frobIterPoly_lt [Field k] (p : ℕ) {f : Polynomial k}
    (hf : 1 ≤ f.natDegree) (r : ℕ) :
    (frobIterPoly p f r).natDegree < f.natDegree := by
  have hne : f.natDegree ≠ 0 := by omega
  cases r with
  | zero => exact Polynomial.natDegree_mod_lt _ hne
  | succ r => exact Polynomial.natDegree_mod_lt _ hne

private lemma dvd_X_pow_sub_frobIterPoly [Field k] (p : ℕ) (f : Polynomial k) (r : ℕ) :
    f ∣ Polynomial.X ^ p ^ r - frobIterPoly p f r := by
  induction r with
  | zero =>
    refine ⟨Polynomial.X / f, ?_⟩
    have h := EuclideanDomain.div_add_mod (Polynomial.X : Polynomial k) f
    change Polynomial.X ^ 1 - Polynomial.X % f = f * (Polynomial.X / f)
    rw [pow_one]; linear_combination -h
  | succ r ih =>
    have hpow : f ∣ (Polynomial.X ^ p ^ r) ^ p - frobIterPoly p f r ^ p :=
      dvd_trans ih (sub_dvd_pow_sub_pow _ _ p)
    have hmod : f ∣ frobIterPoly p f r ^ p - frobIterPoly p f (r + 1) := by
      refine ⟨frobIterPoly p f r ^ p / f, ?_⟩
      have h := EuclideanDomain.div_add_mod (frobIterPoly p f r ^ p) f
      change frobIterPoly p f r ^ p - (frobIterPoly p f r ^ p) % f = _
      linear_combination -h
    have hcomb := dvd_add hpow hmod
    rw [← pow_mul, ← pow_succ] at hcomb
    simpa [sub_add_sub_cancel] using hcomb

private lemma modFall_frobIterPoly [Field k] {p m : ℕ} [NeZero m] (hp : 2 ≤ p)
    {f : Polynomial k} (hf : 1 ≤ f.natDegree) :
    ∀ (r : ℕ) (hr : r < m),
      ModFall (univarFrobSystem k p m f) (p * f.natDegree)
        (MvPolynomial.X ⟨r, hr⟩)
        (Polynomial.aeval (MvPolynomial.X 0) (frobIterPoly p f r)) := by
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hf
  have hpd_ge_d : f.natDegree ≤ p * f.natDegree := Nat.le_mul_of_pos_left _ (by omega)
  have hpd_ge_p : p ≤ p * f.natDegree := Nat.le_mul_of_pos_right _ (by omega)
  have hfmem : Polynomial.aeval (MvPolynomial.X (0 : Fin m)) f ∈
      fallSubspace (univarFrobSystem k p m f) (p * f.natDegree) :=
    subset_fallSubspace (mem_univarFrobSystem_iff.mpr (Or.inl rfl))
      (by rw [totalDegree_aeval_X]; exact hpd_ge_d)
  intro r
  induction r with
  | zero =>
    intro hr
    have h0 : (⟨0, hr⟩ : Fin m) = 0 := rfl
    rw [h0]
    have hmod := modFall_univar_mod_of_mem hf_ne hfmem Polynomial.X
      (by rw [Polynomial.natDegree_X]; omega)
    simpa [frobIterPoly] using hmod
  | succ r ih =>
    intro hr
    have hr' : r < m := Nat.lt_of_succ_lt hr
    have hsucc : (⟨r, hr'⟩ : Fin m) + 1 = ⟨r + 1, hr⟩ := by
      ext
      have hm1 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
      rw [Fin.val_add, Fin.val_one', hm1, Nat.mod_eq_of_lt hr]
    have hchain : ModFall (univarFrobSystem k p m f) (p * f.natDegree)
        (MvPolynomial.X ⟨r + 1, hr⟩) (MvPolynomial.X ⟨r, hr'⟩ ^ p) := by
      have hsub : MvPolynomial.X ⟨r, hr'⟩ ^ p - MvPolynomial.X ⟨r + 1, hr⟩ ∈
          univarFrobSystem k p m f :=
        mem_univarFrobSystem_iff.mpr (Or.inr ⟨⟨r, hr'⟩, by rw [hsucc]⟩)
      have hdeg : (MvPolynomial.X ⟨r, hr'⟩ ^ p - MvPolynomial.X ⟨r + 1, hr⟩ :
          MvPolynomial (Fin m) k).totalDegree ≤ p * f.natDegree := by
        rw [sub_eq_add_neg, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt,
          MvPolynomial.totalDegree_X_pow]
        · exact hpd_ge_p
        · rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X,
            MvPolynomial.totalDegree_X_pow]; omega
      exact (ModFall.sub_of_mem_of_deg_le hsub hdeg).symm
    have hpow : ModFall (univarFrobSystem k p m f) (p * f.natDegree)
        (MvPolynomial.X ⟨r, hr'⟩ ^ p)
        (Polynomial.aeval (MvPolynomial.X 0) (frobIterPoly p f r ^ p)) := by
      rw [map_pow]
      refine (ih hr').pow_of_deg le_rfl p ?_ ?_
      · rw [MvPolynomial.totalDegree_X, mul_one]; exact hpd_ge_p
      · rw [totalDegree_aeval_X]
        exact Nat.mul_le_mul_left p (natDegree_frobIterPoly_lt p hf r).le
    have hmod : ModFall (univarFrobSystem k p m f) (p * f.natDegree)
        (Polynomial.aeval (MvPolynomial.X 0) (frobIterPoly p f r ^ p))
        (Polynomial.aeval (MvPolynomial.X 0) (frobIterPoly p f (r + 1))) :=
      modFall_univar_mod_of_mem hf_ne hfmem (frobIterPoly p f r ^ p) <|
        Polynomial.natDegree_pow_le.trans <| by
          simpa [mul_comm] using Nat.mul_le_mul_left p (natDegree_frobIterPoly_lt p hf r).le
    exact hchain.trans (hpow.trans hmod)

/-- **Univariate Frobenius coordinate reduction**: for any field $k$, any prime $p$, and any
$f \in k[X]$ of degree $d \ge 1$, every variable $X_j$ in the univariate Frobenius chain system is
congruent at degree $p d$ to a polynomial $g_j(X_0)$ with $\deg g_j < d$. -/
theorem modFall_var_frobeniusChain_univariate [Field k] {p m : ℕ} [NeZero m]
    (hp : Nat.Prime p) {f : Polynomial k} (hf : 1 ≤ f.natDegree) (j : Fin m) :
    ∃ g : Polynomial k, g.natDegree < f.natDegree ∧
      ModFall (univarFrobSystem k p m f) (p * f.natDegree)
        (MvPolynomial.X j) (Polynomial.aeval (MvPolynomial.X 0) g) :=
  ⟨frobIterPoly p f j.val, natDegree_frobIterPoly_lt p hf j.val,
    modFall_frobIterPoly hp.two_le hf j.val j.isLt⟩

/-- **Univariate Frobenius gcd elimination ($d \ge 1$)**: for $f \in k[X]$ of degree $d \ge 1$,
$g = \gcd(f, X^q - X)$ satisfies $g(X_0) \equiv_{p d} 0 \pmod{\mathcal{F}}$. -/
theorem modFall_gcd_fieldPoly_zero [Field k] [Fintype k] [DecidableEq k] {p m : ℕ} [NeZero m]
    (hp : Nat.Prime p) (hcard : Fintype.card k = p ^ m) {f : Polynomial k}
    (hf : 1 ≤ f.natDegree) :
    ModFall (univarFrobSystem k p m f) (p * f.natDegree)
      (Polynomial.aeval (MvPolynomial.X 0)
        (EuclideanDomain.gcd f (Polynomial.X ^ Fintype.card k - Polynomial.X))) 0 := by
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hf
  have h2p : 2 ≤ p := hp.two_le
  have hmpos : 0 < m := NeZero.pos m
  have hpd_ge_d : f.natDegree ≤ p * f.natDegree := Nat.le_mul_of_pos_left _ (by omega)
  have hpd_ge_p : p ≤ p * f.natDegree := Nat.le_mul_of_pos_right _ (by omega)
  have hfmem : Polynomial.aeval (MvPolynomial.X (0 : Fin m)) f ∈
      fallSubspace (univarFrobSystem k p m f) (p * f.natDegree) :=
    subset_fallSubspace (mem_univarFrobSystem_iff.mpr (Or.inl rfl))
      (by rw [totalDegree_aeval_X]; exact hpd_ge_d)
  let last : Fin m := ⟨m - 1, Nat.sub_lt hmpos Nat.one_pos⟩
  have hwrap : last + 1 = 0 := by
    ext
    rw [Fin.val_add, Fin.val_one', Fin.val_zero]
    rcases eq_or_ne m 1 with rfl | hm1
    · simp [last]
    · have h1 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, show last.val + 1 = m by dsimp [last]; omega, Nat.mod_self]
  have hchain : ModFall (univarFrobSystem k p m f) (p * f.natDegree)
      (MvPolynomial.X (0 : Fin m)) (MvPolynomial.X last ^ p) := by
    have hsub : MvPolynomial.X last ^ p - MvPolynomial.X (0 : Fin m) ∈
        univarFrobSystem k p m f :=
      mem_univarFrobSystem_iff.mpr (Or.inr ⟨last, by rw [hwrap]⟩)
    have hdeg : (MvPolynomial.X last ^ p - MvPolynomial.X (0 : Fin m) :
        MvPolynomial (Fin m) k).totalDegree ≤ p * f.natDegree := by
      rw [sub_eq_add_neg, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt,
        MvPolynomial.totalDegree_X_pow]
      · exact hpd_ge_p
      · rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X,
          MvPolynomial.totalDegree_X_pow]; omega
    exact (ModFall.sub_of_mem_of_deg_le hsub hdeg).symm
  have hpow : ModFall (univarFrobSystem k p m f) (p * f.natDegree)
      (MvPolynomial.X last ^ p)
      (Polynomial.aeval (MvPolynomial.X 0) (frobIterPoly p f (m - 1) ^ p)) := by
    rw [map_pow]
    refine (modFall_frobIterPoly h2p hf (m - 1) last.isLt).pow_of_deg le_rfl p ?_ ?_
    · rw [MvPolynomial.totalDegree_X, mul_one]; exact hpd_ge_p
    · rw [totalDegree_aeval_X]
      exact Nat.mul_le_mul_left p (natDegree_frobIterPoly_lt p hf (m - 1)).le
  have hmod : ModFall (univarFrobSystem k p m f) (p * f.natDegree)
      (Polynomial.aeval (MvPolynomial.X 0) (frobIterPoly p f (m - 1) ^ p))
      (Polynomial.aeval (MvPolynomial.X 0) (frobIterPoly p f m)) := by
    have hm_eq : frobIterPoly p f m = (frobIterPoly p f (m - 1) ^ p) % f := by
      conv_lhs => rw [← Nat.sub_add_cancel hmpos]
      rfl
    rw [hm_eq]
    exact modFall_univar_mod_of_mem hf_ne hfmem (frobIterPoly p f (m - 1) ^ p) <|
      Polynomial.natDegree_pow_le.trans <| by
        simpa [mul_comm] using Nat.mul_le_mul_left p (natDegree_frobIterPoly_lt p hf (m - 1)).le
  let h : Polynomial k := frobIterPoly p f m - frobIterPoly p f 0
  have hh_mem : Polynomial.aeval (MvPolynomial.X (0 : Fin m)) h ∈
      fallSubspace (univarFrobSystem k p m f) (p * f.natDegree) := by
    have h0 : ModFall (univarFrobSystem k p m f) (p * f.natDegree)
        (MvPolynomial.X (0 : Fin m))
        (Polynomial.aeval (MvPolynomial.X 0) (frobIterPoly p f 0)) :=
      modFall_frobIterPoly h2p hf 0 hmpos
    have hdiff := (hchain.trans (hpow.trans hmod)).symm.trans h0
    simpa [h, map_sub, modFall_iff_sub_mem] using hdiff
  have hh_deg : h.natDegree < f.natDegree :=
    (Polynomial.natDegree_sub_le _ _).trans_lt
      (max_lt (natDegree_frobIterPoly_lt p hf m) (natDegree_frobIterPoly_lt p hf 0))
  obtain ⟨A, B, hAB, hAdeg, hBdeg⟩ := exists_bezout_deg_le f h hf_ne
  have hsum_bound : f.natDegree + h.natDegree ≤ p * f.natDegree := by
    have : f.natDegree + f.natDegree = 2 * f.natDegree := by omega
    have hmul : 2 * f.natDegree ≤ p * f.natDegree := Nat.mul_le_mul_right _ h2p
    omega
  have hgcd_h : Polynomial.aeval (MvPolynomial.X (0 : Fin m)) (EuclideanDomain.gcd f h) ∈
      fallSubspace (univarFrobSystem k p m f) (p * f.natDegree) := by
    rw [← hAB, map_add, map_mul, map_mul]
    refine add_mem ?_ ?_
    · refine mul_mem_fallSubspace hh_mem _ ?_
      rw [← map_mul, totalDegree_aeval_X]; exact hAdeg.trans hsum_bound
    · refine mul_mem_fallSubspace hfmem _ ?_
      rw [← map_mul, totalDegree_aeval_X]; exact hBdeg.trans hsum_bound
  have hdiff_dvd : f ∣ (Polynomial.X ^ Fintype.card k - Polynomial.X) - h := by
    have h1 := dvd_X_pow_sub_frobIterPoly p f m
    have h2 := dvd_X_pow_sub_frobIterPoly p f 0
    rw [← hcard] at h1
    rw [pow_zero, pow_one] at h2
    have hsub := dvd_sub h1 h2
    convert hsub using 1; dsimp only [h]; ring
  have hdvd1 : EuclideanDomain.gcd f h ∣
      EuclideanDomain.gcd f (Polynomial.X ^ Fintype.card k - Polynomial.X) := by
    refine EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_left f h) ?_
    have hrew : Polynomial.X ^ Fintype.card k - Polynomial.X =
        ((Polynomial.X ^ Fintype.card k - Polynomial.X) - h) + h := by ring
    rw [hrew]
    exact dvd_add (dvd_trans (EuclideanDomain.gcd_dvd_left f h) hdiff_dvd)
      (EuclideanDomain.gcd_dvd_right f h)
  have hdvd2 : EuclideanDomain.gcd f (Polynomial.X ^ Fintype.card k - Polynomial.X) ∣
      EuclideanDomain.gcd f h := by
    refine EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_left _ _) ?_
    have hrew : h = (Polynomial.X ^ Fintype.card k - Polynomial.X) -
        ((Polynomial.X ^ Fintype.card k - Polynomial.X) - h) := by ring
    rw [hrew]
    exact dvd_sub (EuclideanDomain.gcd_dvd_right _ _)
      (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) hdiff_dvd)
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd hdvd1 hdvd2
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hu_eq : EuclideanDomain.gcd f (Polynomial.X ^ Fintype.card k - Polynomial.X) =
      Polynomial.C c * EuclideanDomain.gcd f h := by
    rw [← hu, ← hc, mul_comm]
  rw [modFall_zero_right, hu_eq, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
    MvPolynomial.C_mul']
  exact Submodule.smul_mem _ c hgcd_h

/-- **Univariate Frobenius gcd elimination (all nonzero $f$)**: for every nonzero $f \in k[X]$
(including nonzero constants of degree $0$),
$\gcd(f, X^q - X) \equiv_{p \deg f} 0 \pmod{\mathcal{F}}$. -/
theorem modFall_gcd_fieldPoly_zero_of_ne_zero [Field k] [Fintype k] [DecidableEq k] {p m : ℕ}
    [NeZero m] (hp : Nat.Prime p) (hcard : Fintype.card k = p ^ m) {f : Polynomial k}
    (hf : f ≠ 0) :
    ModFall (univarFrobSystem k p m f) (p * f.natDegree)
      (Polynomial.aeval (MvPolynomial.X 0)
        (EuclideanDomain.gcd f (Polynomial.X ^ Fintype.card k - Polynomial.X))) 0 := by
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · rw [h0, mul_zero, modFall_zero_right]
    have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hc0 : f.coeff 0 ≠ 0 := fun h ↦ hf (by rw [hfC, h, map_zero])
    have h1 : (1 : MvPolynomial (Fin m) k) ∈ fallSubspace (univarFrobSystem k p m f) 0 := by
      have hfmem : MvPolynomial.C (f.coeff 0) ∈ fallSubspace (univarFrobSystem k p m f) 0 := by
        have h := subset_fallSubspace (F := univarFrobSystem k p m f)
          (mem_univarFrobSystem_iff.mpr (Or.inl rfl)) (by rw [totalDegree_aeval_X, h0])
        have haev : Polynomial.aeval (MvPolynomial.X (0 : Fin m)) f =
            MvPolynomial.C (f.coeff 0) := by
          conv_lhs => rw [hfC]
          simp [MvPolynomial.algebraMap_eq]
        rwa [haev] at h
      have hsm := Submodule.smul_mem _ (f.coeff 0)⁻¹ hfmem
      simpa [← MvPolynomial.C_mul', ← map_mul, inv_mul_cancel₀ hc0] using hsm
    rw [one_mem_fallSubspace_iff.mp h1, mem_polyDegLe_iff, totalDegree_aeval_X]
    exact Nat.le_zero.mpr (Nat.le_zero.mp
      (h0 ▸ Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left f _) hf))
  · exact modFall_gcd_fieldPoly_zero hp hcard hpos

/-- **Associate-invariant Frobenius gcd elimination**: any polynomial associated to
$\gcd(f, X^q - X)$ (in particular, its monic normalization) vanishes in `fallSubspace` at degree
$p \deg f$. -/
theorem modFall_associated_gcd_fieldPoly_zero [Field k] [Fintype k] [DecidableEq k] {p m : ℕ}
    [NeZero m] (hp : Nat.Prime p) (hcard : Fintype.card k = p ^ m) {f g : Polynomial k}
    (hf : f ≠ 0)
    (hass : Associated (EuclideanDomain.gcd f (Polynomial.X ^ Fintype.card k - Polynomial.X)) g) :
    ModFall (univarFrobSystem k p m f) (p * f.natDegree)
      (Polynomial.aeval (MvPolynomial.X 0) g) 0 := by
  obtain ⟨u, rfl⟩ := hass
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hbase := modFall_gcd_fieldPoly_zero_of_ne_zero hp hcard hf
  rw [modFall_zero_right] at hbase ⊢
  rw [map_mul, ← hc, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, mul_comm _ (MvPolynomial.C c),
    MvPolynomial.C_mul']
  exact Submodule.smul_mem _ c hbase

/-- **Boundary counterexample for Frobenius coordinate reduction at $d = 0$**: over
$k = \mathbb{F}_4 = \mathrm{GaloisField}\, 2\, 2$ ($p = 2, m = 2$) with $f = 1$ ($\deg f = 0$),
no univariate polynomial $g \in k[X]$ satisfies $X_1 \equiv_0 g(X_0) \pmod{\mathcal{F}}$. -/
theorem lemma_dp_counterexample_deg_zero :
    let k := GaloisField 2 2
    let f : Polynomial k := 1
    f.natDegree = 0 ∧
    ¬ ∃ g : Polynomial k,
      ModFall (univarFrobSystem k 2 2 f) (2 * f.natDegree)
        (MvPolynomial.X (1 : Fin 2)) (Polynomial.aeval (MvPolynomial.X 0) g) := by
  intro k f
  refine ⟨Polynomial.natDegree_one, ?_⟩
  rintro ⟨g, hmod⟩
  have hmem : (MvPolynomial.X (1 : Fin 2) -
      Polynomial.aeval (MvPolynomial.X 0) g : MvPolynomial (Fin 2) k) ∈
      fallSubspace (univarFrobSystem k 2 2 f) 0 := by
    simpa [f, modFall_iff_sub_mem] using hmod
  have hdeg0 : (MvPolynomial.X (1 : Fin 2) -
      Polynomial.aeval (MvPolynomial.X 0) g : MvPolynomial (Fin 2) k).totalDegree ≤ 0 :=
    totalDegree_le_of_mem_fallSubspace hmem
  have hcoeff1 : (MvPolynomial.X (1 : Fin 2) -
      Polynomial.aeval (MvPolynomial.X 0) g : MvPolynomial (Fin 2) k).coeff
        (Finsupp.single 1 1) = 1 := by
    have hcoeff_g : (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) g).coeff
        (Finsupp.single 1 1) = 0 := by
      have hin : Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) g =
          inCoord (0 : Fin 2) g := by
        rw [inCoord_def]
      rw [hin, coeff_inCoord]
      have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2)
          ((Finsupp.single (1 : Fin 2) 1) 0) := by
        intro h
        have h1 := DFunLike.congr_fun h 1
        simp at h1
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
    rw [MvPolynomial.coeff_sub, hcoeff_g, sub_zero, MvPolynomial.coeff_X]
    simp
  have hmem_supp : Finsupp.single (1 : Fin 2) 1 ∈
      (MvPolynomial.X (1 : Fin 2) -
        Polynomial.aeval (MvPolynomial.X 0) g : MvPolynomial (Fin 2) k).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff1]; exact one_ne_zero
  have hge1 : 1 ≤ (MvPolynomial.X (1 : Fin 2) -
      Polynomial.aeval (MvPolynomial.X 0) g : MvPolynomial (Fin 2) k).totalDegree := by
    simpa using MvPolynomial.le_totalDegree hmem_supp
  omega

end UnivariateFrobenius

end

end Papers.arxiv_2201_00653
