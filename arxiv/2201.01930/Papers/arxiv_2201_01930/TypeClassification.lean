module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Mrinmoy Datta, Trygve Johnsen, "Codes from symmetric
polynomials", arXiv:2201.01930 (v3), https://arxiv.org/abs/2201.01930. Original
paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Papers.arxiv_2201_01930.Defs

import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Type I / Type II Classification, Absolute Irreducibility, and the Rational Normal Curve

This module formalizes the geometric and algebraic remarks of Section 2 (, lines
213–221) of Mrinmoy Datta and Trygve Johnsen, *Codes from symmetric polynomials*
(`arXiv:2201.01930v3`):

1. **Absolute irreducibility of Type II symmetric polynomials** (`main.tex`, line 219): for every
   coefficient tuple $a : \mathrm{Fin}(m + 2) \to k$ of Type II (`IsTypeIIPoly a`, meaning
   $f_1 = \mathrm{sigmaFirstPart}\ a$ and $f_2 = \mathrm{sigmaSecondPart}\ a$ are linearly
   independent over $k$), the polynomial $f = \mathrm{sigmaPoly}\ a \in k[x_1, \dots, x_{m+1}]$ is
   absolutely irreducible—that is, irreducible over every field extension $L / k$
   (`irreducible_map_sigmaPoly_of_isTypeIIPoly`), and in particular in `AlgebraicClosure k`
   (`irreducible_algebraicClosure_sigmaPoly_of_isTypeIIPoly`).
2. **Projective correspondence with the rational normal curve** (`main.tex`, line 221): identifying
   nonzero elements $f = \sum_{i=0}^m a_i \sigma_m^i \in \Sigma_m \setminus \{0\}$ with points
   $[a_0 : a_1 : \dots : a_m] \in \mathbb{P}^m(k)$ (`Projectivization k (Fin (m + 1) → k)`), the
   factored Type I polynomials $c \prod_{i=1}^m (x_i - b)$ ($c \neq 0$) correspond precisely to the
   affine-chart $k$-rational points $[\alpha^m : \alpha^{m-1} : \dots : \alpha : 1]$ ($\alpha = -b$)
   of the rational normal curve (`isTypeIPoly_sigmaPoly_iff_projectivization`), while nonzero
   constant polynomials ($m \ge 1$) correspond to the point at infinity $[1 : 0 : \dots : 0]$
   (`eq_C_sigmaPoly_iff_projectivization`), and the full linear-dependence locus
   `¬ IsTypeIIPoly a` corresponds precisely to all $k$-rational points
   $[s^m : s^{m-1}t : \dots : t^m]$ of the rational normal curve
   (`not_isTypeIIPoly_iff_projectivization_rnc`).

## Main declarations

* `Papers.arxiv_2201_01930.not_isTypeIIPoly_zero`: no bivariate split ($m = 0$, $1$ variable)
  can be of Type II.
* `Papers.arxiv_2201_01930.isTypeIIPoly_map`: base-change invariance of `IsTypeIIPoly` along
  field extensions.
* `Papers.arxiv_2201_01930.irreducible_sigmaPoly_of_isTypeIIPoly`,
  `Papers.arxiv_2201_01930.irreducible_map_sigmaPoly_of_isTypeIIPoly`,
  `Papers.arxiv_2201_01930.irreducible_algebraicClosure_sigmaPoly_of_isTypeIIPoly`:
  irreducibility and absolute irreducibility of Type II symmetric polynomials.
* `Papers.arxiv_2201_01930.rncAffineVec`, `Papers.arxiv_2201_01930.rncHomogVec`,
  `Papers.arxiv_2201_01930.isTypeIPoly_sigmaPoly_iff_projectivization`,
  `Papers.arxiv_2201_01930.eq_C_sigmaPoly_iff_projectivization`,
  `Papers.arxiv_2201_01930.not_isTypeIIPoly_iff_projectivization_rnc`: projective
  correspondence between Type I polynomials and $k$-rational points of the rational normal curve in
  $\mathbb{P}^m(k)$.

## Source correspondence

* `main.tex`, Section 2 (, lines 213–221):
  - Line 219 (Type II absolute irreducibility): `not_isTypeIIPoly_zero`, `isTypeIIPoly_map`,
    `irreducible_sigmaPoly_of_isTypeIIPoly`, `irreducible_map_sigmaPoly_of_isTypeIIPoly`,
    `irreducible_algebraicClosure_sigmaPoly_of_isTypeIIPoly`.
  - Line 221 (rational normal curve in $\mathbb{P}^m$): `rncAffineVec`, `rncHomogVec`,
    `rncAffineVec_ne_zero`, `rncHomogVec_ne_zero`, `rncHomogVec_zero_one`,
    `rncHomogVec_one_zero`, `rncHomogVec_one_zero_ne_rncAffineVec`,
    `isTypeIPoly_sigmaPoly_iff_projectivization`, `eq_C_sigmaPoly_iff_projectivization`,
    `not_isTypeIIPoly_iff_projectivization_rnc`.

## Formalization Notes

* In `main.tex` line 221, the $k$-rational points of the rational
  normal curve $\{[s^m : s^{m-1}t : \dots : t^m] \mid (s, t) \in k^2 \setminus \{(0, 0)\}\}$ are
  written as "$[\alpha^m : \cdots : \alpha : 1]$ for some $\alpha \in k$ or $[0 : \cdots : 0 : 1]$".
  For $m \ge 1$, the point $[0 : \cdots : 0 : 1]$ already occurs at $\alpha = 0$
  (`rncHomogVec_zero_one`), whereas the point at infinity ($t = 0, s = 1$) omitted by the affine
  parametrization is $[1 : 0 : \cdots : 0]$ (`rncHomogVec_one_zero`,
  `rncHomogVec_one_zero_ne_rncAffineVec`), which corresponds to nonzero constant polynomials $a_0$
  (`eq_C_sigmaPoly_iff_projectivization`).
-/

public section

namespace Papers.arxiv_2201_01930

/-! ### 1. Absolute irreducibility of Type II symmetric polynomials -/

section AbsoluteIrreducibility

/-- For $m = 0$ (polynomials in $0 + 1 = 1$ variable), `sigmaFirstPart a` and `sigmaSecondPart a`
are constants in $k$, hence never linearly independent over $k$. -/
theorem not_isTypeIIPoly_zero {k : Type*} [Field k] (a : Fin 2 → k) :
    ¬ IsTypeIIPoly (m := 0) a := by
  intro hII
  rw [isTypeIIPoly_def, Fintype.linearIndependent_iff] at hII
  have h0 : sigmaFirstPart (m := 0) a = MvPolynomial.C (a 0) := by
    rw [sigmaFirstPart_def, sigmaPoly_def, Fin.sum_univ_one]
    simp
  have h1 : sigmaSecondPart (m := 0) a = MvPolynomial.C (a 1) := by
    rw [sigmaSecondPart_def, sigmaPoly_def, Fin.sum_univ_one]
    simp
  by_cases ha : a 0 = 0 ∧ a 1 = 0
  · have hlin := hII ![1, 0] (by
      rw [Fin.sum_univ_two, h0, h1, ha.1, ha.2]
      simp) 0
    exact one_ne_zero hlin
  · have hsum : ∑ i : Fin 2, (![a 1, -a 0] i) • ![sigmaFirstPart a, sigmaSecondPart a] i = 0 := by
      rw [Fin.sum_univ_two, h0, h1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.smul_eq_C_mul,
        ← MvPolynomial.C_mul, ← MvPolynomial.C_add]
      rw [show a 1 * a 0 + -a 0 * a 1 = 0 by ring, MvPolynomial.C_0]
    have hg := hII ![a 1, -a 0] hsum
    apply ha
    exact ⟨neg_eq_zero.mp (hg 1), hg 0⟩

private theorem map_sigmaPoly {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {m : ℕ} (a : Fin (m + 1) → R) :
    MvPolynomial.map φ (sigmaPoly a) = sigmaPoly (fun i ↦ φ (a i)) := by
  rw [sigmaPoly_def, sigmaPoly_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, MvPolynomial.map_C, MvPolynomial.map_esymm]

private theorem linearIndependent_pair_iff_exists_minor {k : Type*} [Field k] {n : ℕ}
    (u v : Fin n → k) :
    LinearIndependent k ![u, v] ↔ ∃ i j : Fin n, u i * v j - u j * v i ≠ 0 := by
  constructor
  · intro hli
    by_contra hzero
    push Not at hzero
    rw [Fintype.linearIndependent_iff] at hli
    by_cases hv : v = 0
    · have h1 := hli ![0, 1] (by rw [Fin.sum_univ_two, hv]; simp) 1
      exact one_ne_zero h1
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
      have hlin : ∑ k' : Fin 2, (![v j, -u j] k') • ![u, v] k' = 0 := by
        ext i
        rw [Finset.sum_apply, Fin.sum_univ_two]
        simp only [Pi.zero_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          smul_eq_mul]
        have hij := hzero i j
        linear_combination hij
      exact hj (hli ![v j, -u j] hlin 0)
  · rintro ⟨i, j, hdet⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg k'
    have hgi : g 0 * u i + g 1 * v i = 0 := by
      have h := congr_fun hg i
      rw [Fin.sum_univ_two] at h
      simpa [smul_eq_mul] using h
    have hgj : g 0 * u j + g 1 * v j = 0 := by
      have h := congr_fun hg j
      rw [Fin.sum_univ_two] at h
      simpa [smul_eq_mul] using h
    have hg0 : g 0 * (u i * v j - u j * v i) = 0 := by linear_combination v j * hgi - v i * hgj
    have hg1 : g 1 * (u i * v j - u j * v i) = 0 := by linear_combination -u j * hgi + u i * hgj
    fin_cases k'
    · exact (mul_eq_zero.mp hg0).resolve_right hdet
    · exact (mul_eq_zero.mp hg1).resolve_right hdet

private theorem isTypeIIPoly_iff_exists_minor {k : Type*} [Field k] {m : ℕ}
    (a : Fin (m + 2) → k) :
    IsTypeIIPoly a ↔
      ∃ i j : Fin (m + 1), a i.castSucc * a j.succ - a j.castSucc * a i.succ ≠ 0 := by
  rw [isTypeIIPoly_def, sigmaFirstPart_def, sigmaSecondPart_def]
  let φ : (Fin (m + 1) → k) →ₗ[k] MvPolynomial (Fin m) k :=
    { toFun := sigmaPoly
      map_add' := sigmaPoly_add
      map_smul' := fun c v ↦ sigmaPoly_smul c v }
  have hφ_inj : LinearMap.ker φ = ⊥ := LinearMap.ker_eq_bot.mpr (sigmaPoly_injective k m)
  have hcomp :
      ![sigmaPoly fun i : Fin (m + 1) ↦ a i.castSucc,
        sigmaPoly fun i : Fin (m + 1) ↦ a i.succ] =
      φ ∘ ![fun i : Fin (m + 1) ↦ a i.castSucc, fun i : Fin (m + 1) ↦ a i.succ] := by
    ext idx
    fin_cases idx <;> rfl
  rw [hcomp, LinearMap.linearIndependent_iff_of_injOn _ (fun _ _ _ _ h ↦ LinearMap.ker_eq_bot.mp
    hφ_inj h)]
  exact linearIndependent_pair_iff_exists_minor _ _

/-- The Type II linear-independence condition passes to any field extension $L / k$ (more generally,
along any field homomorphism `φ : k →+* L`). -/
theorem isTypeIIPoly_map {k L : Type*} [Field k] [Field L] (φ : k →+* L) {m : ℕ}
    {a : Fin (m + 2) → k} (ha : IsTypeIIPoly a) :
    IsTypeIIPoly (fun i ↦ φ (a i)) := by
  rw [isTypeIIPoly_iff_exists_minor] at ha ⊢
  rcases ha with ⟨i, j, hdet⟩
  refine ⟨i, j, ?_⟩
  rw [← map_mul, ← map_mul, ← map_sub]
  exact fun h ↦ hdet (φ.injective (h.trans (map_zero φ).symm))

private theorem degreeOf_esymm_le_one {n : ℕ} (R : Type*) [CommSemiring R] (d : ℕ) (j : Fin n) :
    (MvPolynomial.esymm (Fin n) R d).degreeOf j ≤ 1 := by
  classical
  rw [MvPolynomial.degreeOf_le_iff, MvPolynomial.esymm_eq_sum_monomial]
  intro s hs
  have hs' := MvPolynomial.support_sum hs
  rw [Finset.mem_biUnion] at hs'
  rcases hs' with ⟨t, _, ht⟩
  have hst := MvPolynomial.support_monomial_subset ht
  rw [Finset.mem_singleton] at hst
  subst hst
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs <;> decide

private theorem degreeOf_sigmaPoly_le_one {R : Type*} [CommSemiring R] {n : ℕ}
    (a : Fin (n + 1) → R) (j : Fin n) :
    (sigmaPoly a).degreeOf j ≤ 1 := by
  rw [sigmaPoly_def]
  refine (MvPolynomial.degreeOf_sum_le j Finset.univ _).trans ?_
  rw [Finset.sup_le_iff]
  intro i _
  exact (MvPolynomial.degreeOf_C_mul_le _ j _).trans (degreeOf_esymm_le_one R i.val j)

private theorem vars_nonempty_of_ne_zero_of_not_isUnit {σ K : Type*} [Field K]
    {p : MvPolynomial σ K} (hp0 : p ≠ 0) (hp_nu : ¬ IsUnit p) : p.vars.Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty, MvPolynomial.vars_eq_empty_iff_eq_C] at hempty
  apply hp_nu
  rw [hempty]
  have hc0 : p.coeff 0 ≠ 0 := by
    intro h0
    apply hp0
    rw [hempty, h0, MvPolynomial.C_0]
  exact (Ne.isUnit hc0).map (MvPolynomial.C : K →+* MvPolynomial σ K)

private theorem degreeOf_X_sub_C_self {σ K : Type*} [Field K] (k : σ) (β : K) :
    (MvPolynomial.X k - MvPolynomial.C β : MvPolynomial σ K).degreeOf k = 1 := by
  classical
  apply le_antisymm
  · rw [sub_eq_add_neg]
    refine (MvPolynomial.degreeOf_add_le k (MvPolynomial.X k) (-MvPolynomial.C β)).trans ?_
    have hC : (-MvPolynomial.C β : MvPolynomial σ K).degreeOf k = 0 := by
      rw [← MvPolynomial.C_neg, MvPolynomial.degreeOf_C]
    rw [MvPolynomial.degreeOf_X_self, hC]
    decide
  · have hne : (Finsupp.single k 1 : σ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    have hc : (MvPolynomial.X k - MvPolynomial.C β : MvPolynomial σ K).coeff
        (Finsupp.single k 1) = 1 := by
      simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne.symm]
    have hmem : Finsupp.single k 1 ∈
        (MvPolynomial.X k - MvPolynomial.C β : MvPolynomial σ K).support :=
      MvPolynomial.mem_support_iff.mpr (hc ▸ one_ne_zero)
    have hle := MvPolynomial.le_degreeOf_of_mem_support k hmem
    simpa only [Finsupp.single_eq_same] using hle

private theorem degreeOf_X_sub_C_of_ne {σ K : Type*} [Field K] {k j : σ} (hj : j ≠ k) (β : K) :
    (MvPolynomial.X k - MvPolynomial.C β : MvPolynomial σ K).degreeOf j = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [sub_eq_add_neg]
  refine (MvPolynomial.degreeOf_add_le j (MvPolynomial.X k) (-MvPolynomial.C β)).trans ?_
  have hC : (-MvPolynomial.C β : MvPolynomial σ K).degreeOf j = 0 := by
    rw [← MvPolynomial.C_neg, MvPolynomial.degreeOf_C]
  rw [MvPolynomial.degreeOf_X_of_ne hj, hC]
  decide

private theorem irreducible_X_sub_C {σ K : Type*} [Field K] (k : σ) (β : K) :
    Irreducible (MvPolynomial.X k - MvPolynomial.C β) := by
  classical
  let h : MvPolynomial σ K := MvPolynomial.X k - MvPolynomial.C β
  have hdeg_k : h.degreeOf k = 1 := degreeOf_X_sub_C_self k β
  have hdeg_ne : ∀ j : σ, j ≠ k → h.degreeOf j = 0 := fun j hj ↦ degreeOf_X_sub_C_of_ne hj β
  have hne0 : h ≠ 0 := fun h0 ↦ by simp [h0] at hdeg_k
  have hnu : ¬ IsUnit h := fun hu ↦ by
    rcases MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu with ⟨r, _, hr⟩
    rw [hr, MvPolynomial.degreeOf_C] at hdeg_k
    omega
  refine ⟨hnu, fun p q hpq ↦ ?_⟩
  have hp0 : p ≠ 0 := fun h0 ↦ hne0 (by dsimp only [h]; rw [hpq, h0, zero_mul])
  have hq0 : q ≠ 0 := fun h0 ↦ hne0 (by dsimp only [h]; rw [hpq, h0, mul_zero])
  have hadd_k := MvPolynomial.degreeOf_mul_eq (n := k) hp0 hq0
  rw [← hpq, hdeg_k] at hadd_k
  have hzero : p.degreeOf k = 0 ∨ q.degreeOf k = 0 := by omega
  rcases hzero with hpk | hqk
  · left
    have hvars : p.vars = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero] at hj
      by_cases hjk : j = k
      · exact hj (hjk ▸ hpk)
      · have hadd_j := MvPolynomial.degreeOf_mul_eq (n := j) hp0 hq0
        rw [← hpq, hdeg_ne j hjk] at hadd_j
        omega
    rw [MvPolynomial.vars_eq_empty_iff_eq_C] at hvars
    have hc0 : p.coeff 0 ≠ 0 := fun h0 ↦ hp0 (by rw [hvars, h0, MvPolynomial.C_0])
    rw [hvars]
    exact (Ne.isUnit hc0).map (MvPolynomial.C : K →+* MvPolynomial σ K)
  · right
    have hvars : q.vars = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero] at hj
      by_cases hjk : j = k
      · exact hj (hjk ▸ hqk)
      · have hadd_j := MvPolynomial.degreeOf_mul_eq (n := j) hp0 hq0
        rw [← hpq, hdeg_ne j hjk] at hadd_j
        omega
    rw [MvPolynomial.vars_eq_empty_iff_eq_C] at hvars
    have hc0 : q.coeff 0 ≠ 0 := fun h0 ↦ hq0 (by rw [hvars, h0, MvPolynomial.C_0])
    rw [hvars]
    exact (Ne.isUnit hc0).map (MvPolynomial.C : K →+* MvPolynomial σ K)

private theorem dvd_of_vars_subset_singleton {K : Type*} [Field K] {n : ℕ}
    {r f : MvPolynomial (Fin n) K} {i : Fin n} (hsymm : MvPolynomial.IsSymmetric f)
    (hi_deg : r.degreeOf i = 1) (hvars : ∀ v : Fin n, v ∈ r.vars → v = i) (hrf : r ∣ f) :
    ∃ β : K, ∀ k : Fin n, (MvPolynomial.X k - MvPolynomial.C β) ∣ f := by
  classical
  have hsupp_sub : ∀ d ∈ r.support, d = 0 ∨ d = Finsupp.single i 1 := by
    intro d hd
    have hdsupp : d.support ⊆ {i} := by
      intro v hv
      rw [Finset.mem_singleton]
      exact hvars v (MvPolynomial.support_subset_vars_of_mem_support hd hv)
    have hdi : d i ≤ 1 := hi_deg ▸ MvPolynomial.le_degreeOf_of_mem_support i hd
    by_cases hdi0 : d i = 0
    · left
      ext v
      by_cases hvi : v = i
      · exact hvi ▸ hdi0
      · by_contra hv0
        have hv : v ∈ d.support := Finsupp.mem_support_iff.mpr hv0
        have := hdsupp hv
        rw [Finset.mem_singleton] at this
        exact hvi this
    · right
      have hdi1 : d i = 1 := by omega
      ext v
      by_cases hvi : v = i
      · simp [hvi, hdi1]
      · simp only [Finsupp.single_eq_of_ne hvi]
        by_contra hv0
        have hv : v ∈ d.support := Finsupp.mem_support_iff.mpr hv0
        have := hdsupp hv
        rw [Finset.mem_singleton] at this
        exact hvi this
  let c₀ : K := r.coeff 0
  let c₁ : K := r.coeff (Finsupp.single i 1)
  have h0ne : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 :=
    (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  have hr_eq : r = MvPolynomial.C c₀ + MvPolynomial.C c₁ * MvPolynomial.X i := by
    ext d
    have hcoeff_add :
        (MvPolynomial.C c₀ + MvPolynomial.C c₁ * MvPolynomial.X i).coeff d =
          (MvPolynomial.C c₀ : MvPolynomial (Fin n) K).coeff d +
            (MvPolynomial.C c₁ * MvPolynomial.X i : MvPolynomial (Fin n) K).coeff d := by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [hcoeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    by_cases hdr : d ∈ r.support
    · rcases hsupp_sub d hdr with rfl | rfl
      · simp [c₀]
      · simp [c₁, h0ne]
    · have hd0 : r.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hdr
      rw [hd0]
      by_cases hdz : d = 0
      · subst hdz
        have hc₀ : c₀ = 0 := hd0
        simp [hc₀]
      · by_cases hds : d = Finsupp.single i 1
        · subst hds
          have hc₁ : c₁ = 0 := hd0
          simp [hc₁, h0ne]
        · simp [Ne.symm hdz, Ne.symm hds]
  have hc₁ : c₁ ≠ 0 := by
    intro h1
    rw [hr_eq, h1, MvPolynomial.C_0, zero_mul, add_zero, MvPolynomial.degreeOf_C] at hi_deg
    exact one_ne_zero hi_deg.symm
  let β : K := -(c₀ / c₁)
  have hr_fac : r = MvPolynomial.C c₁ * (MvPolynomial.X i - MvPolynomial.C β) := by
    rw [hr_eq, mul_sub, ← MvPolynomial.C_mul]
    have hcβ : c₁ * β = -c₀ := by
      dsimp [β]
      rw [mul_neg, mul_div_cancel₀ _ hc₁]
    rw [hcβ, MvPolynomial.C_neg, sub_neg_eq_add, add_comm]
  have hXdvd : (MvPolynomial.X i - MvPolynomial.C β) ∣ f := by
    refine dvd_trans ⟨MvPolynomial.C c₁, by rw [mul_comm, hr_fac]⟩ hrf
  refine ⟨β, fun k ↦ ?_⟩
  rcases hXdvd with ⟨g, hg⟩
  refine ⟨MvPolynomial.rename (Equiv.swap i k) g, ?_⟩
  have hsymm_eq : MvPolynomial.rename (Equiv.swap i k) f = f := hsymm (Equiv.swap i k)
  rw [← hsymm_eq, hg, map_mul, map_sub, MvPolynomial.rename_X, MvPolynomial.rename_C,
    Equiv.swap_apply_left]

private theorem prod_linear_dvd_of_forall_dvd {K : Type*} [Field K] {n : ℕ}
    {f : MvPolynomial (Fin n) K} {β : K}
    (h : ∀ k : Fin n, (MvPolynomial.X k - MvPolynomial.C β) ∣ f) :
    ∀ s : Finset (Fin n), (∏ k ∈ s, (MvPolynomial.X k - MvPolynomial.C β)) ∣ f := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.prod_insert hk]
    rcases ih with ⟨g, hg⟩
    have hprime : Prime (MvPolynomial.X k - MvPolynomial.C β : MvPolynomial (Fin n) K) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_X_sub_C k β)
    have hkdvd : (MvPolynomial.X k - MvPolynomial.C β) ∣
        (∏ j ∈ s, (MvPolynomial.X j - MvPolynomial.C β)) * g := hg ▸ h k
    rcases hprime.dvd_or_dvd hkdvd with hleft | hright
    · exfalso
      have hdeg_lhs :
          (MvPolynomial.X k - MvPolynomial.C β : MvPolynomial (Fin n) K).degreeOf k = 1 :=
        degreeOf_X_sub_C_self k β
      have hdeg_rhs :
          (∏ j ∈ s, (MvPolynomial.X j - MvPolynomial.C β : MvPolynomial (Fin n) K)).degreeOf k =
            0 := by
        apply Nat.eq_zero_of_le_zero
        refine (MvPolynomial.degreeOf_prod_le k s _).trans ?_
        rw [Finset.sum_eq_zero]
        intro j hj
        have hjk : j ≠ k := fun hEq ↦ hk (hEq ▸ hj)
        exact degreeOf_X_sub_C_of_ne hjk.symm β
      have hprod_ne :
          (∏ j ∈ s, (MvPolynomial.X j - MvPolynomial.C β : MvPolynomial (Fin n) K)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro j _
        exact (irreducible_X_sub_C j β).ne_zero
      rcases hleft with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := fun h0 ↦ hprod_ne (by rw [hq, h0, mul_zero])
      have hxk_ne : (MvPolynomial.X k - MvPolynomial.C β : MvPolynomial (Fin n) K) ≠ 0 :=
        (irreducible_X_sub_C k β).ne_zero
      have hmul := MvPolynomial.degreeOf_mul_eq (n := k) hxk_ne hq_ne
      rw [← hq, hdeg_rhs, hdeg_lhs] at hmul
      omega
    · rcases hright with ⟨q, rfl⟩
      refine ⟨q, ?_⟩
      rw [hg]
      ring

/-- Every Type II symmetric polynomial $f = \mathrm{sigmaPoly}\ a \in K[x_1, \dots, x_{m+1}]$
over any field $K$ is irreducible in $K[x_1, \dots, x_{m+1}]$. -/
theorem irreducible_sigmaPoly_of_isTypeIIPoly {K : Type*} [Field K] {m : ℕ}
    {a : Fin (m + 2) → K} (ha : IsTypeIIPoly a) :
    Irreducible (sigmaPoly (m := m + 1) a) := by
  classical
  let f : MvPolynomial (Fin (m + 1)) K := sigmaPoly (m := m + 1) a
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [show f = sigmaPoly (m := m + 1) a from rfl, sigmaPoly_eq_zero_iff] at h0
    have ha0 : sigmaFirstPart a = 0 := by
      rw [sigmaFirstPart_def, sigmaPoly_eq_zero_iff]
      ext i
      exact congr_fun h0 i.castSucc
    exact ha.ne_zero 0 (by simpa using ha0)
  have hf_deg : ∀ v : Fin (m + 1), f.degreeOf v ≤ 1 := degreeOf_sigmaPoly_le_one a
  have hf_nu : ¬ IsUnit f := by
    intro hu
    rcases MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu with ⟨c, _, hc⟩
    have hC_eq : MvPolynomial.C c =
        sigmaPoly (m := m + 1) (Fin.cases c fun _ : Fin (m + 1) ↦ (0 : K)) := by
      rw [sigmaPoly_def, Fin.sum_univ_succ]
      simp
    have hinj := sigmaPoly_injective K (m + 1) (hc.trans hC_eq)
    have h2 : sigmaSecondPart a = 0 := by
      rw [sigmaSecondPart_def, sigmaPoly_eq_zero_iff]
      ext i
      simpa using congr_fun hinj i.succ
    exact ha.ne_zero 1 (by simpa using h2)
  refine ⟨hf_nu, fun p q hpq ↦ ?_⟩
  by_contra hnot
  rw [not_or] at hnot
  rcases hnot with ⟨hp_nu, hq_nu⟩
  have hp0 : p ≠ 0 := fun h0 ↦ hf_ne (show f = 0 from hpq.trans (by rw [h0, zero_mul]))
  have hq0 : q ≠ 0 := fun h0 ↦ hf_ne (show f = 0 from hpq.trans (by rw [h0, mul_zero]))
  obtain ⟨r, hr_irr, hrp⟩ := WfDvdMonoid.exists_irreducible_factor hp_nu hp0
  have hr0 : r ≠ 0 := hr_irr.ne_zero
  have hr_vars := vars_nonempty_of_ne_zero_of_not_isUnit hr0 hr_irr.not_isUnit
  have hq_vars := vars_nonempty_of_ne_zero_of_not_isUnit hq0 hq_nu
  obtain ⟨i, hi⟩ := hr_vars
  obtain ⟨j, hj⟩ := hq_vars
  have hr_le_p : ∀ v : Fin (m + 1), r.degreeOf v ≤ p.degreeOf v := fun v ↦ by
    rcases hrp with ⟨s, hs⟩
    have hs0 : s ≠ 0 := fun h0 ↦ hp0 (by rw [hs, h0, mul_zero])
    have hm := MvPolynomial.degreeOf_mul_eq (n := v) hr0 hs0
    rw [← hs] at hm
    omega
  have hpq_le : ∀ v : Fin (m + 1), p.degreeOf v + q.degreeOf v ≤ 1 := fun v ↦ by
    have hm := MvPolynomial.degreeOf_mul_eq (n := v) hp0 hq0
    rw [← hpq] at hm
    exact hm.symm ▸ hf_deg v
  have hdisj : ∀ v : Fin (m + 1), v ∈ p.vars → v ∉ q.vars := fun v hv hvq ↦ by
    rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero] at hv hvq
    have := hpq_le v
    omega
  have hr_sub_p : ∀ v : Fin (m + 1), v ∈ r.vars → v ∈ p.vars := fun v hv ↦ by
    rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero] at hv ⊢
    have := hr_le_p v
    omega
  have hij : i ≠ j := fun hEq ↦ hdisj i (hr_sub_p i hi) (hEq ▸ hj)
  let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i j
  have hsymm : MvPolynomial.IsSymmetric f :=
    isSymmetric_of_mem_sigmaSubspace (sigmaPoly_mem_sigmaSubspace a)
  have hτ_dvd : MvPolynomial.rename τ r ∣ p * q := by
    have hsymm_eq :
        MvPolynomial.rename τ (sigmaPoly (m := m + 1) a) = sigmaPoly (m := m + 1) a :=
      hsymm τ
    rw [← hpq, ← hsymm_eq, hpq, map_mul]
    exact dvd_mul_of_dvd_left (map_dvd _ hrp) _
  have hτ_irr : Irreducible (MvPolynomial.rename τ r) :=
    (MulEquiv.irreducible_iff (MvPolynomial.renameEquiv K τ).toMulEquiv).mpr hr_irr
  have hτ_prime : Prime (MvPolynomial.rename τ r) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp hτ_irr
  have hi_deg : r.degreeOf i ≠ 0 := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi
  have hj_deg : q.degreeOf j ≠ 0 := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hj
  have hr_dvd_q : MvPolynomial.rename τ r ∣ q := by
    rcases hτ_prime.dvd_or_dvd hτ_dvd with hdp | hdq
    · exfalso
      rcases hdp with ⟨s, hs⟩
      have hτ0 : MvPolynomial.rename τ r ≠ 0 := hτ_irr.ne_zero
      have hs0 : s ≠ 0 := fun h0 ↦ hp0 (by rw [hs, h0, mul_zero])
      have hdm := MvPolynomial.degreeOf_mul_eq (n := j) hτ0 hs0
      rw [← hs] at hdm
      have hτj : (MvPolynomial.rename τ r).degreeOf j = r.degreeOf i := by
        conv_lhs => rw [show j = τ i from (Equiv.swap_apply_left i j).symm]
        exact MvPolynomial.degreeOf_rename_of_injective τ.injective i
      have hp_j := hpq_le j
      omega
    · exact hdq
  have hr_vars_eq : ∀ v : Fin (m + 1), v ∈ r.vars → v = i := fun v hv ↦ by
    have hv_not_q := hdisj v (hr_sub_p v hv)
    have hv_ne_j : v ≠ j := fun hEq ↦ hv_not_q (hEq ▸ hj)
    by_contra hv_ne_i
    have hτv : τ v = v := Equiv.swap_apply_of_ne_of_ne hv_ne_i hv_ne_j
    rcases hr_dvd_q with ⟨s, hs⟩
    have hτ0 : MvPolynomial.rename τ r ≠ 0 := hτ_irr.ne_zero
    have hs0 : s ≠ 0 := fun h0 ↦ hq0 (by rw [hs, h0, mul_zero])
    have hdm := MvPolynomial.degreeOf_mul_eq (n := v) hτ0 hs0
    rw [← hs] at hdm
    have hτdeg : (MvPolynomial.rename τ r).degreeOf v = r.degreeOf v := by
      conv_lhs => rw [← hτv]
      exact MvPolynomial.degreeOf_rename_of_injective τ.injective v
    have hv_deg : r.degreeOf v ≠ 0 := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hv
    have hqv_deg : q.degreeOf v = 0 := by
      by_contra hne
      exact hv_not_q (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hne)
    omega
  have hri_deg : r.degreeOf i = 1 := by
    have := hr_le_p i
    have := hpq_le i
    omega
  have hrf : r ∣ f := dvd_trans hrp ⟨q, hpq⟩
  obtain ⟨β, hβ⟩ := dvd_of_vars_subset_singleton hsymm hri_deg hr_vars_eq hrf
  obtain ⟨h, hh⟩ := prod_linear_dvd_of_forall_dvd hβ Finset.univ
  have hh0 : h ≠ 0 := fun h0 ↦ hf_ne (by rw [hh, h0, mul_zero])
  have hprod0 :
      (∏ k : Fin (m + 1),
        (MvPolynomial.X k - MvPolynomial.C β : MvPolynomial (Fin (m + 1)) K)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k _
    exact (irreducible_X_sub_C k β).ne_zero
  have hh_vars : h.vars = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro k hk
    rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero] at hk
    have hmul := MvPolynomial.degreeOf_mul_eq (n := k) hprod0 hh0
    rw [← hh] at hmul
    have hprod_deg :
        (∏ j : Fin (m + 1),
          (MvPolynomial.X j - MvPolynomial.C β : MvPolynomial (Fin (m + 1)) K)).degreeOf k =
          ∑ j : Fin (m + 1),
            (MvPolynomial.X j - MvPolynomial.C β : MvPolynomial (Fin (m + 1)) K).degreeOf k :=
      MvPolynomial.degreeOf_prod_eq Finset.univ _ fun j _ ↦ (irreducible_X_sub_C j β).ne_zero
    have hk1 :
        1 ≤ (MvPolynomial.X k - MvPolynomial.C β : MvPolynomial (Fin (m + 1)) K).degreeOf k := by
      rw [degreeOf_X_sub_C_self]
    have hsum1 : 1 ≤ ∑ j : Fin (m + 1),
        (MvPolynomial.X j - MvPolynomial.C β : MvPolynomial (Fin (m + 1)) K).degreeOf k :=
      hk1.trans (Finset.single_le_sum
        (f := fun j : Fin (m + 1) ↦
          (MvPolynomial.X j - MvPolynomial.C β : MvPolynomial (Fin (m + 1)) K).degreeOf k)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k))
    have hf1 := hf_deg k
    omega
  rw [MvPolynomial.vars_eq_empty_iff_eq_C] at hh_vars
  let c : K := h.coeff 0
  have hf_fac : f = factoredTypeIPoly c β (m + 1) := by
    rw [factoredTypeIPoly_def, mul_comm, ← hh_vars, ← hh]
  rw [show f = sigmaPoly (m := m + 1) a from rfl, factoredTypeIPoly_eq_sigmaPoly] at hf_fac
  have ha_eq := sigmaPoly_injective K (m + 1) hf_fac
  have hrel : sigmaFirstPart a = (-β) • sigmaSecondPart a := by
    rw [sigmaFirstPart_def, sigmaSecondPart_def, ← sigmaPoly_smul]
    congr 1
    ext j
    have hj1 := congr_fun ha_eq j.castSucc
    have hj2 := congr_fun ha_eq j.succ
    simp only [Pi.smul_apply, smul_eq_mul, Fin.val_castSucc, Fin.val_succ] at hj1 hj2 ⊢
    rw [hj1, hj2]
    have hpow : m + 1 - j.val = (m + 1 - (j.val + 1)) + 1 := by omega
    rw [hpow, pow_succ]
    ring
  rw [isTypeIIPoly_def, Fintype.linearIndependent_iff] at ha
  have hlin :
      ∑ idx : Fin 2, (![(1 : K), β] idx) • ![sigmaFirstPart a, sigmaSecondPart a] idx = 0 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, hrel]
    rw [← add_smul]
    simp
  exact one_ne_zero (ha ![1, β] hlin 0)

/-- **Type II absolute irreducibility** (`main.tex` line 219): if `a : Fin (m + 2) → k` defines a
Type II polynomial ($f_1$ and $f_2$ linearly independent over $k$), then
`f = sigmaPoly a` remains irreducible in $L[x_1, \dots, x_{m+1}]$ for every field extension
$L / k$. -/
theorem irreducible_map_sigmaPoly_of_isTypeIIPoly {k L : Type*} [Field k] [Field L]
    [Algebra k L] {m : ℕ} {a : Fin (m + 2) → k} (ha : IsTypeIIPoly a) :
    Irreducible (MvPolynomial.map (algebraMap k L) (sigmaPoly (m := m + 1) a)) := by
  rw [map_sigmaPoly]
  exact irreducible_sigmaPoly_of_isTypeIIPoly (isTypeIIPoly_map (algebraMap k L) ha)

/-- Specialization of `irreducible_map_sigmaPoly_of_isTypeIIPoly` to the canonical algebraic
closure `AlgebraicClosure k` (`main.tex` line 219). -/
theorem irreducible_algebraicClosure_sigmaPoly_of_isTypeIIPoly {k : Type*} [Field k] {m : ℕ}
    {a : Fin (m + 2) → k} (ha : IsTypeIIPoly a) :
    Irreducible (MvPolynomial.map (algebraMap k (AlgebraicClosure k)) (sigmaPoly (m := m + 1) a)) :=
  irreducible_map_sigmaPoly_of_isTypeIIPoly ha

end AbsoluteIrreducibility

/-! ### 2. Rational normal curve correspondence in $\mathbb{P}^m(k)$ (`main.tex` line 221) -/

section RationalNormalCurve

open scoped LinearAlgebra.Projectivization

/-- Affine-chart parametrization $[\alpha^m : \alpha^{m-1} : \dots : \alpha : 1] \in
k^{m+1} \setminus \{0\}$ of the rational normal curve in $\mathbb{P}^m(k)$ (`main.tex` line 221).
-/
@[expose] def rncAffineVec (k : Type*) [CommRing k] (m : ℕ) (α : k) : Fin (m + 1) → k :=
  fun i ↦ α ^ (m - i.val)

/-- Definitional unfolding of `rncAffineVec`. -/
theorem rncAffineVec_def (k : Type*) [CommRing k] (m : ℕ) (α : k) :
    rncAffineVec k m α = fun i ↦ α ^ (m - i.val) := rfl

@[simp, grind =]
theorem rncAffineVec_apply (k : Type*) [CommRing k] (m : ℕ) (α : k) (i : Fin (m + 1)) :
    rncAffineVec k m α i = α ^ (m - i.val) := rfl

/-- Over a nontrivial ring, `rncAffineVec k m α` is nonzero because its last entry is $1$. -/
theorem rncAffineVec_ne_zero (k : Type*) [CommRing k] [Nontrivial k] (m : ℕ) (α : k) :
    rncAffineVec k m α ≠ 0 := by
  intro h0
  have hlast := congr_fun h0 (Fin.last m)
  simp [rncAffineVec_apply] at hlast

/-- Homogeneous parametrization $[s^m : s^{m-1} t : \dots : t^m] \in k^{m+1}$ of the rational
normal curve in $\mathbb{P}^m(k)$. -/
@[expose] def rncHomogVec (k : Type*) [CommRing k] (m : ℕ) (s t : k) : Fin (m + 1) → k :=
  fun i ↦ s ^ (m - i.val) * t ^ i.val

/-- Definitional unfolding of `rncHomogVec`. -/
theorem rncHomogVec_def (k : Type*) [CommRing k] (m : ℕ) (s t : k) :
    rncHomogVec k m s t = fun i ↦ s ^ (m - i.val) * t ^ i.val := rfl

@[simp, grind =]
theorem rncHomogVec_apply (k : Type*) [CommRing k] (m : ℕ) (s t : k) (i : Fin (m + 1)) :
    rncHomogVec k m s t i = s ^ (m - i.val) * t ^ i.val := rfl

/-- For $(s, t) \neq (0, 0)$ over a field, `rncHomogVec k m s t` is nonzero. -/
theorem rncHomogVec_ne_zero {k : Type*} [Field k] (m : ℕ) {s t : k} (hst : (s, t) ≠ (0, 0)) :
    rncHomogVec k m s t ≠ 0 := by
  intro h0
  by_cases ht : t = 0
  · have hs : s ≠ 0 := fun h ↦ hst (Prod.ext h ht)
    have hfirst := congr_fun h0 0
    simp only [rncHomogVec_apply, Fin.val_zero, Nat.sub_zero, pow_zero, mul_one, Pi.zero_apply,
      pow_eq_zero_iff'] at hfirst
    exact hs hfirst.1
  · have hlast := congr_fun h0 (Fin.last m)
    simp only [rncHomogVec_apply, Fin.val_last, Nat.sub_self, pow_zero, one_mul, Pi.zero_apply,
      pow_eq_zero_iff'] at hlast
    exact ht hlast.1

/-- At $(s, t) = (\alpha, 1)$, `rncHomogVec k m α 1` equals `rncAffineVec k m α`. -/
theorem rncHomogVec_eq_rncAffineVec (k : Type*) [CommRing k] (m : ℕ) (α : k) :
    rncHomogVec k m α 1 = rncAffineVec k m α := by
  ext i
  simp

/-- At $(s, t) = (0, 1)$, `rncHomogVec k m 0 1` equals $[0 : \cdots : 0 : 1]$, which lies on the
affine chart `rncAffineVec k m 0`. -/
theorem rncHomogVec_zero_one (k : Type*) [CommRing k] (m : ℕ) :
    rncHomogVec k m 0 1 = Pi.single (Fin.last m) (1 : k) := by
  ext i
  by_cases hi : i = Fin.last m
  · subst hi
    simp [Pi.single_eq_same]
  · have hlt : i.val < m := Fin.val_lt_last hi
    have hne : m - i.val ≠ 0 := by omega
    simp [Pi.single_eq_of_ne hi, zero_pow hne]

/-- At $(s, t) = (1, 0)$, `rncHomogVec k m 1 0` equals the point at infinity
$[1 : 0 : \cdots : 0]$. -/
theorem rncHomogVec_one_zero (k : Type*) [CommRing k] (m : ℕ) :
    rncHomogVec k m 1 0 = Pi.single (0 : Fin (m + 1)) (1 : k) := by
  ext i
  by_cases hi : i = 0
  · subst hi
    simp [Pi.single_eq_same]
  · have hne : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [Pi.single_eq_of_ne hi, zero_pow hne]

/-- When $m \ge 1$, the point at infinity $[1 : 0 : \cdots : 0]$ in $\mathbb{P}^m(k)$ is not equal
to any affine-chart point $[\alpha^m : \cdots : \alpha : 1]$. -/
theorem rncHomogVec_one_zero_ne_rncAffineVec {k : Type*} [Field k] {m : ℕ} (hm : 1 ≤ m)
    (α : k) :
    Projectivization.mk k (rncHomogVec k m 1 0) (rncHomogVec_ne_zero m (by simp)) ≠
      Projectivization.mk k (rncAffineVec k m α) (rncAffineVec_ne_zero k m α) := by
  rw [ne_eq, Projectivization.mk_eq_mk_iff']
  rintro ⟨c, hc⟩
  have hlast := congr_fun hc (Fin.last m)
  simp only [Pi.smul_apply, smul_eq_mul, rncAffineVec_apply, Fin.val_last, Nat.sub_self, pow_zero,
    mul_one, rncHomogVec_apply, zero_pow (by omega : m ≠ 0)] at hlast
  subst hlast
  have h0 := congr_fun hc 0
  simp at h0

/-- When $t \neq 0$ over a field $k$, the homogeneous point `rncHomogVec k m s t` represents the
same projective point in $\mathbb{P}^m(k)$ as `rncAffineVec k m (s / t)`. -/
theorem mk_rncHomogVec_eq_mk_rncAffineVec {k : Type*} [Field k] (m : ℕ) {s t : k} (ht : t ≠ 0) :
    Projectivization.mk k (rncHomogVec k m s t)
        (rncHomogVec_ne_zero m fun h ↦ ht (congrArg Prod.snd h)) =
      Projectivization.mk k (rncAffineVec k m (s / t)) (rncAffineVec_ne_zero k m (s / t)) := by
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨t ^ m, ?_⟩
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, rncAffineVec_apply, rncHomogVec_apply, div_pow]
  have hi : i.val ≤ m := Nat.le_of_lt_succ i.isLt
  have htm : t ^ m = t ^ (m - i.val) * t ^ i.val := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  rw [htm]
  have hti0 : t ^ (m - i.val) ≠ 0 := pow_ne_zero _ ht
  calc
    t ^ (m - i.val) * t ^ i.val * (s ^ (m - i.val) / t ^ (m - i.val))
      = t ^ (m - i.val) * (s ^ (m - i.val) / t ^ (m - i.val)) * t ^ i.val := by ring
    _ = s ^ (m - i.val) * t ^ i.val := by rw [mul_div_cancel₀ _ hti0]

/-- When $t = 0$ and $s \neq 0$ over a field $k$, `rncHomogVec k m s 0` represents the same
projective point in $\mathbb{P}^m(k)$ as `[1 : 0 : ... : 0]`. -/
theorem mk_rncHomogVec_zero_eq_one_zero {k : Type*} [Field k] (m : ℕ) {s : k} (hs : s ≠ 0) :
    Projectivization.mk k (rncHomogVec k m s 0)
        (rncHomogVec_ne_zero m fun h ↦ hs (congrArg Prod.fst h)) =
      Projectivization.mk k (rncHomogVec k m 1 0) (rncHomogVec_ne_zero m (by simp)) := by
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨s ^ m, ?_⟩
  ext i
  rw [rncHomogVec_one_zero, Pi.smul_apply, smul_eq_mul, rncHomogVec_apply]
  by_cases hi : i = 0
  · subst hi
    simp [Pi.single_eq_same]
  · have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [Pi.single_eq_of_ne hi, zero_pow hi0]

/-- **Rational normal curve correspondence (`main.tex` line 221)**: for a nonzero coefficient tuple
$a : \mathrm{Fin}(m + 1) \to k$ representing $f = \mathrm{sigmaPoly}\ a \in \Sigma_m \setminus
\{0\}$, $f$ is a factored nonconstant Type I polynomial (`IsTypeIPoly`) if and only if
$[a_0 : \dots : a_m] \in \mathbb{P}^m(k)$ is an affine-chart point
$[\alpha^m : \dots : \alpha : 1]$ of the rational normal curve. -/
theorem isTypeIPoly_sigmaPoly_iff_projectivization {k : Type*} [Field k] {m : ℕ}
    {a : Fin (m + 1) → k} (ha : a ≠ 0) :
    IsTypeIPoly (sigmaPoly a) ↔
      ∃ α : k, Projectivization.mk k a ha =
        Projectivization.mk k (rncAffineVec k m α) (rncAffineVec_ne_zero k m α) := by
  constructor
  · rintro ⟨c, hc, b, hfac⟩
    refine ⟨-b, ?_⟩
    rw [factoredTypeIPoly_eq_sigmaPoly] at hfac
    have hinj := sigmaPoly_injective k m hfac
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨c, ?_⟩
    ext i
    simpa [rncAffineVec_apply] using (congr_fun hinj i).symm
  · rintro ⟨α, hmk⟩
    rw [Projectivization.mk_eq_mk_iff'] at hmk
    rcases hmk with ⟨c, hc⟩
    have hc0 : c ≠ 0 := fun h0 ↦ ha (by rw [← hc, h0, zero_smul])
    refine ⟨c, hc0, -α, ?_⟩
    rw [factoredTypeIPoly_eq_sigmaPoly, neg_neg]
    congr 1
    ext i
    exact (congr_fun hc i).symm

/-- For any $m$ (in particular $m \ge 1$) and $a \neq 0$, `sigmaPoly a` is a nonzero constant
polynomial in $k[x_1, \dots, x_m]$ if and only if $[a_0 : \dots : a_m] \in \mathbb{P}^m(k)$ equals
the point at infinity $[1 : 0 : \dots : 0]$ of the rational normal curve. -/
theorem eq_C_sigmaPoly_iff_projectivization {k : Type*} [Field k] {m : ℕ}
    {a : Fin (m + 1) → k} (ha : a ≠ 0) :
    (∃ c : k, c ≠ 0 ∧ sigmaPoly a = MvPolynomial.C c) ↔
      Projectivization.mk k a ha =
        Projectivization.mk k (rncHomogVec k m 1 0) (rncHomogVec_ne_zero m (by simp)) := by
  constructor
  · rintro ⟨c, hc, hC⟩
    have hC_eq : MvPolynomial.C c = sigmaPoly (Pi.single (0 : Fin (m + 1)) c) := by
      rw [sigmaPoly_def, Finset.sum_eq_single 0]
      · simp
      · intro i _ hi
        simp [Pi.single_eq_of_ne hi]
      · intro hnot
        exact (hnot (Finset.mem_univ 0)).elim
    have hinj := sigmaPoly_injective k m (hC.trans hC_eq)
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨c, ?_⟩
    ext i
    rw [rncHomogVec_one_zero, Pi.smul_apply, smul_eq_mul, (congr_fun hinj i)]
    by_cases hi : i = 0
    · subst hi
      simp [Pi.single_eq_same]
    · simp [Pi.single_eq_of_ne hi]
  · intro hmk
    rw [Projectivization.mk_eq_mk_iff'] at hmk
    rcases hmk with ⟨c, hc⟩
    have hc0 : c ≠ 0 := fun h0 ↦ ha (by rw [← hc, h0, zero_smul])
    refine ⟨c, hc0, ?_⟩
    rw [sigmaPoly_def, Finset.sum_eq_single 0]
    · have h0 := congr_fun hc 0
      rw [rncHomogVec_one_zero, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at h0
      simp [← h0]
    · intro i _ hi
      have hi_eq := congr_fun hc i
      rw [rncHomogVec_one_zero, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne hi, mul_zero] at hi_eq
      simp [← hi_eq]
    · intro hnot
      exact (hnot (Finset.mem_univ 0)).elim

/-- Combining both branches of Type I (`¬ IsTypeIIPoly a` for $f \in \Sigma_{m+1} \setminus \{0\}$),
a nonzero coefficient tuple $a : \mathrm{Fin}(m + 2) \to k$ fails to be Type II if and only if
$[a_0 : \dots : a_{m+1}] \in \mathbb{P}^{m+1}(k)$ lies on the full rational normal curve
$\{[s^{m+1} : s^m t : \dots : t^{m+1}] \mid (s, t) \in k^2 \setminus \{(0, 0)\}\}$. -/
theorem not_isTypeIIPoly_iff_projectivization_rnc {k : Type*} [Field k] {m : ℕ}
    {a : Fin (m + 2) → k} (ha : a ≠ 0) :
    ¬ IsTypeIIPoly a ↔
      ∃ s t : k, ∃ hst : (s, t) ≠ (0, 0),
        Projectivization.mk k a ha =
          Projectivization.mk k (rncHomogVec k (m + 1) s t) (rncHomogVec_ne_zero (m + 1) hst) := by
  constructor
  · intro hnot
    rcases eq_C_or_factoredTypeIPoly_of_not_isTypeIIPoly hnot with ⟨_, hC⟩ | ⟨α, _, hlast, hfac⟩
    · have ha0 : a 0 ≠ 0 := fun h0 ↦ by
        apply ha
        rw [← sigmaPoly_eq_zero_iff (k := k) (m := m + 1), hC, h0, map_zero]
      have hmk := (eq_C_sigmaPoly_iff_projectivization ha).mp ⟨a 0, ha0, hC⟩
      exact ⟨1, 0, by simp, hmk⟩
    · have htypeI : IsTypeIPoly (sigmaPoly (m := m + 1) a) :=
        ⟨a (Fin.last (m + 1)), hlast, -α, hfac⟩
      rcases (isTypeIPoly_sigmaPoly_iff_projectivization ha).mp htypeI with ⟨γ, hγ⟩
      refine ⟨γ, 1, by simp, ?_⟩
      simpa only [rncHomogVec_eq_rncAffineVec] using hγ
  · rintro ⟨s, t, hst, hmk⟩
    by_cases ht : t = 0
    · subst ht
      have hs : s ≠ 0 := fun h0 ↦ hst (Prod.ext h0 rfl)
      rw [mk_rncHomogVec_zero_eq_one_zero (m + 1) hs] at hmk
      rcases (eq_C_sigmaPoly_iff_projectivization ha).mpr hmk with
        ⟨c, _, hC⟩
      intro hII
      have hC_eq : MvPolynomial.C c =
          sigmaPoly (m := m + 1) (Fin.cases c fun _ : Fin (m + 1) ↦ (0 : k)) := by
        rw [sigmaPoly_def, Fin.sum_univ_succ]
        simp
      have hinj := sigmaPoly_injective k (m + 1) (hC.trans hC_eq)
      have h2 : sigmaSecondPart a = 0 := by
        rw [sigmaSecondPart_def, sigmaPoly_eq_zero_iff]
        ext i
        simpa using congr_fun hinj i.succ
      exact hII.ne_zero 1 (by simpa using h2)
    · rw [mk_rncHomogVec_eq_mk_rncAffineVec (m + 1) ht] at hmk
      rcases (isTypeIPoly_sigmaPoly_iff_projectivization ha).mpr ⟨s / t, hmk⟩ with ⟨c, _, b, hfac⟩
      rw [factoredTypeIPoly_eq_sigmaPoly] at hfac
      have hinj := sigmaPoly_injective k (m + 1) hfac
      intro hII
      have hrel : sigmaFirstPart a = (-b) • sigmaSecondPart a := by
        rw [sigmaFirstPart_def, sigmaSecondPart_def, ← sigmaPoly_smul]
        congr 1
        ext j
        have hj1 := congr_fun hinj j.castSucc
        have hj2 := congr_fun hinj j.succ
        simp only [Pi.smul_apply, smul_eq_mul, Fin.val_castSucc, Fin.val_succ] at hj1 hj2 ⊢
        rw [hj1, hj2]
        have hpow : m + 1 - j.val = (m + 1 - (j.val + 1)) + 1 := by omega
        rw [hpow, pow_succ]
        ring
      rw [isTypeIIPoly_def, Fintype.linearIndependent_iff] at hII
      have hlin : ∑ idx : Fin 2,
          (![(1 : k), b] idx) • ![sigmaFirstPart a, sigmaSecondPart a] idx = 0 := by
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, hrel]
        rw [← add_smul]
        simp
      exact one_ne_zero (hII ![1, b] hlin 0)

end RationalNormalCurve

end Papers.arxiv_2201_01930
