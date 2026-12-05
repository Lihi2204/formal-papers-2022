module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shir Peleg, Amir Shpilka, "Robust
   Sylvester-Gallai type theorem for quadratic polynomials", arXiv:2202.04932,
   https://arxiv.org/abs/2202.04932. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04932.QuadraticClaims
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Shpilka's Structure Theorem for Quadratic Polynomials

This module proves Theorem 1.10 of [ShpilkaSG] (`thm:structure` in `arXiv:2202.04932`)
unconditionally under standard Lean axioms, together with Claim `cla:ideal-V` (used in Section 4
to strengthen Case (iii)).

## Main definitions

* `Papers.arxiv_2202_04932.StructureCaseI`: Case (i) of `thm:structure` (`C ∈ span {A, B}`).
* `Papers.arxiv_2202_04932.StructureCaseII`: Case (ii) of `thm:structure`
  (`∃ α β ≠ (0, 0), α A + β B = ℓ²`).
* `Papers.arxiv_2202_04932.StructureCaseIII`: Case (iii) of `thm:structure`
  (`∃ v₁ v₂ ∈ LinearForms n, A, B, C ∈ ⟨v₁, v₂⟩`).

## Main results

* `Papers.arxiv_2202_04932.shpilka_structure_theorem`: Theorem 1.10 of [ShpilkaSG]
  (`thm:structure`).
* `Papers.arxiv_2202_04932.mem_ideal_of_mem_radical_pair_of_mem_polySubalg`: Claim `cla:ideal-V`.
-/

public section

namespace Papers.arxiv_2202_04932

open Finset MvPolynomial

/-! ### The three structural cases of Theorem 1.10 (`thm:structure`) -/

/-- Case (i) of `thm:structure`: `C` lies in the linear span of `A` and `B`. -/
@[expose] def StructureCaseI {n : ℕ} (A B C : MvPolynomial (Fin n) ℂ) : Prop :=
  C ∈ Submodule.span ℂ ({A, B} : Set (MvPolynomial (Fin n) ℂ))

/-- Case (ii) of `thm:structure`: some nontrivial linear combination `α • A + β • B` is the square
of a homogeneous linear form. -/
@[expose] def StructureCaseII {n : ℕ} (A B : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (α β : ℂ), (α ≠ 0 ∨ β ≠ 0) ∧ ∃ ℓ ∈ LinearForms n, α • A + β • B = ℓ ^ 2

/-- Case (iii) of `thm:structure`: there exist two homogeneous linear forms `v₁, v₂` whose ideal
contains `A`, `B`, and `C`. -/
@[expose] def StructureCaseIII {n : ℕ} (A B C : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ v₁ ∈ LinearForms n, ∃ v₂ ∈ LinearForms n,
    A ∈ idealOf (Submodule.span ℂ ({v₁, v₂} : Set (MvPolynomial (Fin n) ℂ))) ∧
    B ∈ idealOf (Submodule.span ℂ ({v₁, v₂} : Set (MvPolynomial (Fin n) ℂ))) ∧
    C ∈ idealOf (Submodule.span ℂ ({v₁, v₂} : Set (MvPolynomial (Fin n) ℂ)))

/-- Symmetry of `StructureCaseI` in `(A, B)`. -/
lemma structureCaseI_symm {n : ℕ} {A B C : MvPolynomial (Fin n) ℂ}
    (h : StructureCaseI A B C) : StructureCaseI B A C := by
  simpa [StructureCaseI, Set.pair_comm] using h

/-- Symmetry of `StructureCaseII` in `(A, B)`. -/
lemma structureCaseII_symm {n : ℕ} {A B : MvPolynomial (Fin n) ℂ}
    (h : StructureCaseII A B) : StructureCaseII B A := by
  rcases h with ⟨α, β, hne, ℓ, hℓ, heq⟩
  exact ⟨β, α, hne.symm, ℓ, hℓ, by rw [add_comm]; exact heq⟩

/-- Symmetry of `StructureCaseIII` in `(A, B)`. -/
lemma structureCaseIII_symm {n : ℕ} {A B C : MvPolynomial (Fin n) ℂ}
    (h : StructureCaseIII A B C) : StructureCaseIII B A C := by
  rcases h with ⟨v₁, hv₁, v₂, hv₂, hA, hB, hC⟩
  exact ⟨v₁, hv₁, v₂, hv₂, hB, hA, hC⟩

/-- If `A, B ∈ ⟨v₁, v₂⟩` and `C ∈ √⟨A, B⟩`, then `StructureCaseIII A B C` holds automatically
because `⟨v₁, v₂⟩` is a prime ideal. -/
lemma structureCaseIII_of_mem_ideal_pair {n : ℕ} {A B C v₁ v₂ : MvPolynomial (Fin n) ℂ}
    (hv₁ : v₁ ∈ LinearForms n) (hv₂ : v₂ ∈ LinearForms n)
    (hC : C ∈ (Ideal.span ({A, B} : Set (MvPolynomial (Fin n) ℂ))).radical)
    (hA : A ∈ idealOf (Submodule.span ℂ ({v₁, v₂} : Set (MvPolynomial (Fin n) ℂ))))
    (hB : B ∈ idealOf (Submodule.span ℂ ({v₁, v₂} : Set (MvPolynomial (Fin n) ℂ)))) :
    StructureCaseIII A B C := by
  refine ⟨v₁, hv₁, v₂, hv₂, hA, hB, ?_⟩
  have hle : Submodule.span ℂ ({v₁, v₂} : Set (MvPolynomial (Fin n) ℂ)) ≤ LinearForms n := by
    rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
  have hprime := isPrime_idealOf hle
  have hrad : (Ideal.span ({A, B} : Set (MvPolynomial (Fin n) ℂ))).radical ≤
      idealOf (Submodule.span ℂ ({v₁, v₂} : Set (MvPolynomial (Fin n) ℂ))) := by
    rw [← hprime.radical]
    refine Ideal.radical_mono ?_
    rw [Ideal.span_le]; rintro _ (rfl | rfl) <;> assumption
  exact hrad hC

/-! ### Auxiliary algebra helpers for homogeneity, quotients, and Nullstellensatz -/

/-- If `p = q * r` is a nonzero homogeneous polynomial of degree `d`, then `q` and `r` are
homogeneous of degrees `q.totalDegree` and `r.totalDegree` summing to `d`. -/
lemma isHomogeneous_of_dvd_isHomogeneous {n d : ℕ} {p q : MvPolynomial (Fin n) ℂ}
    (hp : p.IsHomogeneous d) (hp0 : p ≠ 0) (hq : q ∣ p) :
    q.IsHomogeneous q.totalDegree := by
  classical
  rcases hq with ⟨r, rfl⟩
  have hq0 : q ≠ 0 := left_ne_zero_of_mul hp0
  have hr0 : r ≠ 0 := right_ne_zero_of_mul hp0
  -- Compare lowest and highest homogeneous components of `q` and `r`.
  let q_hi : MvPolynomial (Fin n) ℂ := q.homogeneousComponent q.totalDegree
  let r_hi : MvPolynomial (Fin n) ℂ := r.homogeneousComponent r.totalDegree
  have hdeg_le : ∀ (f : MvPolynomial (Fin n) ℂ) (k : ℕ), f.totalDegree < k →
      f.homogeneousComponent k = 0 := by
    intro f k hk
    ext m
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with hm
    · by_contra hne
      have hle : m.degree ≤ f.totalDegree :=
        MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
      omega
    · simp
  have hlo_aux : ∀ f : MvPolynomial (Fin n) ℂ, f ≠ 0 →
      ∃ df : ℕ, f.homogeneousComponent df ≠ 0 ∧ ∀ k < df, f.homogeneousComponent k = 0 := by
    intro f hf0
    have hne : (Set.ofPred fun k : ℕ => f.homogeneousComponent k ≠ 0).Nonempty := by
      obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero hf0
      exact ⟨m.degree, fun h0 => hm (by
        simpa [MvPolynomial.coeff_homogeneousComponent] using
          congrArg (fun g : MvPolynomial (Fin n) ℂ => g.coeff m) h0)⟩
    exact ⟨Nat.find hne, Nat.find_spec hne, fun k hk => by
      by_contra h; exact Nat.find_min hne hk h⟩
  obtain ⟨dq, hq_dq, hq_lt⟩ := hlo_aux q hq0
  obtain ⟨dr, hr_dr, hr_lt⟩ := hlo_aux r hr0
  have hmul_comp : ∀ k : ℕ, (q * r).homogeneousComponent k =
      ∑ ij ∈ Finset.antidiagonal k, q.homogeneousComponent ij.1 * r.homogeneousComponent ij.2 := by
    intro k
    ext m
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_homogeneousComponent]
    split_ifs with hm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ab hab => ?_
      have hsum : ab.1.degree + ab.2.degree = k := by
        have h := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hab)
        rwa [map_add, hm] at h
      rw [Finset.sum_eq_single (ab.1.degree, ab.2.degree)]
      · simp
      · intro ij _ hne
        by_cases h1 : ab.1.degree = ij.1
        · have h2 : ab.2.degree ≠ ij.2 := fun h2 => hne (Prod.ext h1.symm h2.symm)
          simp [h2]
        · simp [h1]
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr hsum) hnot
    · refine (Finset.sum_eq_zero fun ij hij => Finset.sum_eq_zero fun ab hab => ?_).symm
      have hij_sum : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
      have hab_sum : ab.1.degree + ab.2.degree = m.degree := by
        have h := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hab)
        rwa [map_add] at h
      by_cases h1 : ab.1.degree = ij.1
      · have h2 : ab.2.degree ≠ ij.2 := by omega
        simp [h2]
      · simp [h1]
  have hlo_ne : (q * r).homogeneousComponent (dq + dr) ≠ 0 := by
    rw [hmul_comp, Finset.sum_eq_single (dq, dr)]
    · exact mul_ne_zero hq_dq hr_dr
    · intro ij hij hne
      have hsum : ij.1 + ij.2 = dq + dr := Finset.mem_antidiagonal.mp hij
      by_cases h1 : ij.1 < dq
      · rw [hq_lt ij.1 h1, zero_mul]
      · have h2 : ij.2 < dr := by
          rcases ij with ⟨a, b⟩; dsimp at hsum h1 hne ⊢
          by_contra hge
          have ha : a = dq := by omega
          have hb : b = dr := by omega
          exact hne (Prod.ext ha hb)
        rw [hr_lt ij.2 h2, mul_zero]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (rfl : dq + dr = dq + dr)) hnot
  have hhi_ne_aux : ∀ f : MvPolynomial (Fin n) ℂ, f ≠ 0 →
      f.homogeneousComponent f.totalDegree ≠ 0 := by
    intro f hf0 h0
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image f.support Finsupp.degree
      (MvPolynomial.support_nonempty.mpr hf0)
    have hdeg : m.degree = f.totalDegree :=
      le_antisymm (MvPolynomial.le_totalDegree hm) (Finset.sup_le fun m' hm' => hmax m' hm')
    have hc := congrArg (fun g : MvPolynomial (Fin n) ℂ => g.coeff m) h0
    simp only [MvPolynomial.coeff_homogeneousComponent, hdeg, ↓reduceIte] at hc
    exact (MvPolynomial.mem_support_iff.mp hm) (by simpa using hc)
  have hq_hi_ne : q_hi ≠ 0 := hhi_ne_aux q hq0
  have hr_hi_ne : r_hi ≠ 0 := hhi_ne_aux r hr0
  have hhi_ne : (q * r).homogeneousComponent (q.totalDegree + r.totalDegree) ≠ 0 := by
    rw [hmul_comp, Finset.sum_eq_single (q.totalDegree, r.totalDegree)]
    · exact mul_ne_zero hq_hi_ne hr_hi_ne
    · intro ij hij hne
      have hsum : ij.1 + ij.2 = q.totalDegree + r.totalDegree := Finset.mem_antidiagonal.mp hij
      by_cases h1 : q.totalDegree < ij.1
      · rw [hdeg_le q ij.1 h1, zero_mul]
      · have h2 : r.totalDegree < ij.2 := by
          rcases ij with ⟨a, b⟩; dsimp at hsum h1 hne ⊢
          by_contra hge
          have ha : a = q.totalDegree := by omega
          have hb : b = r.totalDegree := by omega
          exact hne (Prod.ext ha hb)
        rw [hdeg_le r ij.2 h2, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr
        (rfl : q.totalDegree + r.totalDegree = q.totalDegree + r.totalDegree)) hnot
  have hcomp_eq_zero : ∀ k, k ≠ d → (q * r).homogeneousComponent k = 0 := by
    intro k hk
    ext m
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with hm
    · exact hp.coeff_eq_zero (by omega)
    · simp
  have hlo_eq : dq + dr = d := by
    by_contra hne; exact hlo_ne (hcomp_eq_zero _ hne)
  have hhi_eq : q.totalDegree + r.totalDegree = d := by
    by_contra hne; exact hhi_ne (hcomp_eq_zero _ hne)
  have hdq_le : dq ≤ q.totalDegree := by
    by_contra hgt; exact hq_dq (hdeg_le q dq (by omega))
  have hdr_le : dr ≤ r.totalDegree := by
    by_contra hgt; exact hr_dr (hdeg_le r dr (by omega))
  have hdq_eq : dq = q.totalDegree := by omega
  intro m hm
  by_contra hne
  have hdeg_wt : m.degree = (Finsupp.weight (1 : Fin n → ℕ)) m := by
    simp [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum]
  have hle : m.degree ≤ q.totalDegree :=
    MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hm)
  have hlt : m.degree < dq := by omega
  have h0 := congrArg (fun f : MvPolynomial (Fin n) ℂ => f.coeff m) (hq_lt m.degree hlt)
  simp only [MvPolynomial.coeff_homogeneousComponent, ↓reduceIte] at h0
  exact hm (by simpa using h0)

/-- If `q` and `p` are homogeneous of degrees `d₁ ≤ d₂` with `q ≠ 0` and `q ∣ p`, then
`p = q * r` for a homogeneous polynomial `r` of degree `d₂ - d₁`. -/
lemma exists_mul_isHomogeneous_of_dvd_of_le {n d₁ d₂ : ℕ} {p q : MvPolynomial (Fin n) ℂ}
    (hp : p.IsHomogeneous d₂) (hq : q.IsHomogeneous d₁) (_hq0 : q ≠ 0) (hle : d₁ ≤ d₂)
    (hdvd : q ∣ p) :
    ∃ r : MvPolynomial (Fin n) ℂ, r.IsHomogeneous (d₂ - d₁) ∧ p = q * r := by
  by_cases hp0 : p = 0
  · exact ⟨0, isHomogeneous_zero _ _ _, by simp [hp0]⟩
  rcases hdvd with ⟨r, rfl⟩
  have hr_hom : r.IsHomogeneous r.totalDegree :=
    isHomogeneous_of_dvd_isHomogeneous hp hp0 ⟨q, mul_comm q r⟩
  have hmul_hom : (q * r).IsHomogeneous (d₁ + r.totalDegree) := hq.mul hr_hom
  have hdeg_eq : d₁ + r.totalDegree = d₂ := by
    obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero hp0
    have h1 := hmul_hom hm
    have h2 := hp hm
    omega
  exact ⟨r, by simpa [show d₂ - d₁ = r.totalDegree by omega] using hr_hom, rfl⟩

/-- If `q` and `p` are homogeneous of the same degree `d`, `q ≠ 0`, and `q ∣ p`, then `p = c • q`
for some scalar `c : ℂ`. -/
lemma exists_smul_eq_of_dvd_same_deg {n d : ℕ} {p q : MvPolynomial (Fin n) ℂ}
    (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d) (hq0 : q ≠ 0) (hdvd : q ∣ p) :
    ∃ c : ℂ, p = c • q := by
  obtain ⟨r, hr, rfl⟩ := exists_mul_isHomogeneous_of_dvd_of_le hp hq hq0 le_rfl hdvd
  rw [Nat.sub_self] at hr
  have hrC : r = C (r.coeff 0) := by
    ext m
    by_cases hm : m = 0
    · subst hm; simp
    · have hdeg : m.degree ≠ 0 := by
        intro h0
        apply hm
        ext i
        have hi : m i ≤ m.degree := by
          by_cases him : i ∈ m.support
          · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) him
          · simp [Finsupp.notMem_support_iff.mp him]
        rw [Finsupp.zero_apply]; omega
      rw [hr.coeff_eq_zero hdeg, coeff_C]
      simp only [Ne.symm hm, ↓reduceIte]
  exact ⟨r.coeff 0, by conv_lhs => rw [hrC, mul_comm, C_mul']⟩

/-- Homogeneous quadratic `p` divisible by nonzero linear form `q` equals `q * ℓ` for a linear
form `ℓ`. -/
lemma exists_linear_mul_of_dvd_quad {n : ℕ} {p q : MvPolynomial (Fin n) ℂ}
    (hp : p.IsHomogeneous 2) (hq : q ∈ LinearForms n) (hq0 : q ≠ 0) (hdvd : q ∣ p) :
    ∃ ℓ ∈ LinearForms n, p = q * ℓ :=
  exists_mul_isHomogeneous_of_dvd_of_le hp hq hq0 (by omega) hdvd

/-- A homogeneous polynomial `p` of degree `d₁` cannot divide a nonzero homogeneous polynomial
of strictly smaller degree `d₂ < d₁`. -/
lemma eq_zero_of_dvd_of_deg_lt {n d₁ d₂ : ℕ} {p q : MvPolynomial (Fin n) ℂ}
    (hp : p.IsHomogeneous d₂) (hq : q.IsHomogeneous d₁) (_hq0 : q ≠ 0) (hlt : d₂ < d₁)
    (hdvd : q ∣ p) : p = 0 := by
  by_contra hp0
  rcases hdvd with ⟨r, rfl⟩
  have hr_hom : r.IsHomogeneous r.totalDegree :=
    isHomogeneous_of_dvd_isHomogeneous hp hp0 ⟨q, mul_comm q r⟩
  have hmul_hom : (q * r).IsHomogeneous (d₁ + r.totalDegree) := hq.mul hr_hom
  obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero hp0
  have h1 := hmul_hom hm
  have h2 := hp hm
  omega

/-- Nullstellensatz criterion: if every complex root of `I` is a root of `f`, then
`f ∈ I.radical`. -/
lemma mem_radical_of_eval_eq_zero {n : ℕ} {I : Ideal (MvPolynomial (Fin n) ℂ)}
    {f : MvPolynomial (Fin n) ℂ}
    (h : ∀ x : Fin n → ℂ, (∀ g ∈ I, eval x g = 0) → eval x f = 0) :
    f ∈ I.radical := by
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I,
    MvPolynomial.mem_vanishingIdeal_iff]
  intro x hx
  rw [MvPolynomial.mem_zeroLocus_iff] at hx
  simpa [aeval_eq_eval] using h x (fun g hg => by simpa [aeval_eq_eval] using hx g hg)

/-- Nullstellensatz criterion for a finitely generated ideal `Ideal.span S`: if every common root
of `S` is a root of `f`, then `f ∈ (Ideal.span S).radical`. -/
lemma mem_radical_span_of_eval_eq_zero {n : ℕ} {S : Set (MvPolynomial (Fin n) ℂ)}
    {f : MvPolynomial (Fin n) ℂ}
    (h : ∀ x : Fin n → ℂ, (∀ g ∈ S, eval x g = 0) → eval x f = 0) :
    f ∈ (Ideal.span S).radical := by
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) (Ideal.span S),
    MvPolynomial.zeroLocus_span, MvPolynomial.mem_vanishingIdeal_iff]
  intro x hx
  simpa [aeval_eq_eval] using h x (fun g hg => by simpa [aeval_eq_eval] using hx g hg)

/-- Conversely, if `f ∈ (Ideal.span S).radical`, then `eval x f = 0` at every common root `x`
of `S`. -/
lemma eval_eq_zero_of_mem_radical_span {n : ℕ} {S : Set (MvPolynomial (Fin n) ℂ)}
    {f : MvPolynomial (Fin n) ℂ} (hf : f ∈ (Ideal.span S).radical)
    {x : Fin n → ℂ} (hx : ∀ g ∈ S, eval x g = 0) : eval x f = 0 := by
  rcases hf with ⟨k, hk⟩
  have hker : Ideal.span S ≤ RingHom.ker (eval x) := by
    rw [Ideal.span_le]
    intro g hg; exact hx g hg
  have hpow : eval x (f ^ k) = 0 := hker hk
  rw [map_pow] at hpow
  exact eq_zero_of_pow_eq_zero hpow

/-- If `pderiv i p = 0`, every monomial `m` in `p.support` has `m i = 0`. -/
private lemma pderiv_eq_zero_support {n : ℕ} {i : Fin n} {p : MvPolynomial (Fin n) ℂ}
    (hp : pderiv i p = 0) : ∀ m ∈ p.support, m i = 0 := by
  intro m hm
  by_contra hne
  have h1le : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr hne
  have hcoeff := congrArg (fun f : MvPolynomial (Fin n) ℂ =>
    f.coeff (m - Finsupp.single i 1)) hp
  have hpd : (pderiv i p).coeff (m - Finsupp.single i 1) = p.coeff m * (m i : ℂ) := by
    rw [MvPolynomial.coeff_pderiv, Finsupp.sub_add_single_one_cancel hne,
      Finsupp.tsub_apply, Finsupp.single_eq_same]
    have hcast : ((m i - 1 : ℕ) : ℂ) + 1 = (m i : ℂ) := by exact_mod_cast Nat.sub_add_cancel h1le
    rw [hcast]
  have h0 : p.coeff m * (m i : ℂ) = 0 := by rw [← hpd, hcoeff]; simp
  rcases mul_eq_zero.mp h0 with h1 | h2
  · exact MvPolynomial.mem_support_iff.mp hm h1
  · exact hne (Nat.cast_eq_zero.mp h2)

/-- Evaluation on a homogeneous polynomial `p` free of `X 0` (`pderiv 0 p = 0`) is invariant under
updating coordinate `0`. -/
private lemma eval_update_zero_of_pderiv_zero {n : ℕ} (hn : 0 < n)
    {p : MvPolynomial (Fin n) ℂ} (hp : pderiv ⟨0, hn⟩ p = 0) (x : Fin n → ℂ) (t : ℂ) :
    eval (Function.update x ⟨0, hn⟩ t) p = eval x p := by
  have hm0 := pderiv_eq_zero_support hp
  conv_lhs => rw [p.as_sum, map_sum]
  conv_rhs => rw [p.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval_monomial, eval_monomial]
  congr 1
  refine Finsupp.prod_congr fun i hi => ?_
  have hne : i ≠ ⟨0, hn⟩ := fun heq => by
    subst heq; exact Finsupp.mem_support_iff.mp hi (hm0 m hm)
  rw [Function.update_of_ne hne]

/-- If `q ∣ p` with `p ≠ 0` and `pderiv i p = 0`, then `pderiv i q = 0`. -/
private lemma pderiv_eq_zero_of_dvd {n : ℕ} (i : Fin n) {p q : MvPolynomial (Fin n) ℂ}
    (hp0 : p ≠ 0) (hp : pderiv i p = 0) (hdvd : q ∣ p) : pderiv i q = 0 := by
  classical
  let e : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial {j : Fin n // j ≠ i} ℂ) :=
    (MvPolynomial.renameEquiv ℂ (Equiv.optionSubtypeNe i).symm).trans
      (MvPolynomial.optionEquivLeft ℂ _)
  have hmi0 := pderiv_eq_zero_support hp
  have hep_deg : (e p).natDegree = 0 := by
    have hC : ∃ c, e p = Polynomial.C c := by
      refine ⟨∑ m ∈ p.support, monomial ((m.mapDomain (Equiv.optionSubtypeNe i).symm).some)
          (p.coeff m), ?_⟩
      conv_lhs => rw [p.as_sum, map_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [e, AlgEquiv.trans_apply, renameEquiv_apply, rename_monomial,
        optionEquivLeft_monomial]
      have hnone : (m.mapDomain (Equiv.optionSubtypeNe i).symm) none = 0 := by
        rw [Finsupp.mapDomain_equiv_apply]; simpa using hmi0 m hm
      rw [hnone, Polynomial.monomial_zero_left]
    rcases hC with ⟨c, hc⟩
    rw [hc, Polynomial.natDegree_C]
  have hep0 : e p ≠ 0 := fun h0 => hp0 (e.injective (by rw [h0, map_zero]))
  have heq_deg : (e q).natDegree = 0 := by
    have hle := Polynomial.natDegree_le_of_dvd (map_dvd e hdvd) hep0
    omega
  -- Hence every monomial `m ∈ q.support` has `m i = 0`, so `pderiv i q = 0`.
  have hqmi0 : ∀ m ∈ q.support, m i = 0 := by
    intro m hm
    by_contra hne
    have hce : (e q).coeff (m i) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h1 : (e q).coeff (m i) = ∑ d ∈ q.support,
        if d i = m i then
          monomial ((d.mapDomain (Equiv.optionSubtypeNe i).symm).some) (q.coeff d)
        else 0 := by
      conv_lhs =>
        rw [q.as_sum, map_sum, ← Polynomial.lcoeff_apply, map_sum]
        simp only [Polynomial.lcoeff_apply]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [e, AlgEquiv.trans_apply, renameEquiv_apply, rename_monomial,
        optionEquivLeft_monomial, Polynomial.coeff_monomial]
      have hnone : (d.mapDomain (Equiv.optionSubtypeNe i).symm) none = d i := by
        rw [Finsupp.mapDomain_equiv_apply]; simp
      rw [hnone, Finsupp.single_apply]
    have hcm : ((e q).coeff (m i)).coeff ((m.mapDomain (Equiv.optionSubtypeNe i).symm).some) =
        q.coeff m := by
      rw [h1, coeff_sum, Finset.sum_eq_single m]
      · simp
      · intro d _ hdm
        split_ifs with hdi
        · have hne_some : (d.mapDomain (Equiv.optionSubtypeNe i).symm).some ≠
              (m.mapDomain (Equiv.optionSubtypeNe i).symm).some := by
            intro heq_s
            apply hdm
            apply Finsupp.mapDomain_injective (Equiv.optionSubtypeNe i).symm.injective
            ext x
            cases x with
            | none =>
              have hd' : (d.mapDomain (Equiv.optionSubtypeNe i).symm) none = d i := by
                rw [Finsupp.mapDomain_equiv_apply]; simp
              have hm' : (m.mapDomain (Equiv.optionSubtypeNe i).symm) none = m i := by
                rw [Finsupp.mapDomain_equiv_apply]; simp
              rw [hd', hm', hdi]
            | some k => exact congrFun (congrArg DFunLike.coe heq_s) k
          rw [coeff_monomial]
          split_ifs with h
          · exact absurd h hne_some
          · rfl
        · simp
      · intro hnot; exact absurd hm hnot
    exact MvPolynomial.mem_support_iff.mp hm (by simpa [hce] using hcm.symm)
  ext m
  rw [MvPolynomial.coeff_pderiv]
  by_cases hm : m + Finsupp.single i 1 ∈ q.support
  · exfalso
    have h0 := hqmi0 (m + Finsupp.single i 1) hm
    simp at h0
  · simp [MvPolynomial.notMem_support_iff.mp hm]

/-- Decompose a homogeneous quadratic `P` along variable `X 0`:
`P = C c₂ * X 0 ^ 2 + X 0 * p₁ + p₀` with `p₁ ∈ LinearForms n`, `p₀ ∈ QuadForms n`, and
`pderiv 0 p₁ = 0`, `pderiv 0 p₀ = 0`, where `c₂ = eval (Pi.single 0 1) P`. -/
private lemma quad_decompose_X0 {n : ℕ} (hn : 0 < n) {P : MvPolynomial (Fin n) ℂ}
    (hP : P.IsHomogeneous 2) :
    let i0 : Fin n := ⟨0, hn⟩
    let c₂ : ℂ := eval (Pi.single i0 1) P
    ∃ p₁ p₀ : MvPolynomial (Fin n) ℂ,
      p₁ ∈ LinearForms n ∧ p₀.IsHomogeneous 2 ∧
      pderiv i0 p₁ = 0 ∧ pderiv i0 p₀ = 0 ∧
      P = C c₂ * X i0 ^ 2 + X i0 * p₁ + p₀ := by
  intro i0 c₂
  let p₁ : MvPolynomial (Fin n) ℂ := pderiv i0 P - C (2 * c₂) * X i0
  let p₀ : MvPolynomial (Fin n) ℂ := P - C c₂ * X i0 ^ 2 - X i0 * p₁
  have hp₁_lin : p₁ ∈ LinearForms n :=
    sub_mem hP.pderiv ((isHomogeneous_X ℂ i0).C_mul _)
  have hp₀_quad : p₀.IsHomogeneous 2 :=
    (hP.sub (((isHomogeneous_X ℂ i0).pow 2).C_mul _)).sub ((isHomogeneous_X ℂ i0).mul hp₁_lin)
  have hpd_P_i0 : linearVec (pderiv i0 P) i0 = 2 * c₂ := by
    have hev : eval (Pi.single i0 1) (pderiv i0 P) = linearVec (pderiv i0 P) i0 := by
      rw [eval_linearForm hP.pderiv, dotProduct]
      rw [Finset.sum_eq_single i0]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hnot; exact absurd (mem_univ i0) hnot
    have heuler := congrArg (eval (Pi.single i0 1)) hP.sum_X_mul_pderiv
    simp only [map_sum, map_mul, eval_X, Pi.single_apply, nsmul_eq_mul, map_natCast] at heuler
    rw [Finset.sum_eq_single i0] at heuler
    · simp only [↓reduceIte, one_mul] at heuler
      rw [← hev, heuler]
      ring
    · intro j _ hji; simp [hji]
    · intro hnot; exact absurd (mem_univ i0) hnot
  have hp₁_free : pderiv i0 p₁ = 0 := by
    rw [map_sub, pderiv_linearForm hP.pderiv i0, hpd_P_i0, pderiv_C_mul, pderiv_X,
      Pi.single_eq_same, mul_one, sub_self]
  have hp₀_free : pderiv i0 p₀ = 0 := by
    have hpow : pderiv i0 (X i0 ^ 2 : MvPolynomial (Fin n) ℂ) = C (2 : ℂ) * X i0 := by
      rw [sq, pderiv_mul, pderiv_X, Pi.single_eq_same, mul_one, one_mul, ← two_mul,
        show (2 : MvPolynomial (Fin n) ℂ) = C 2 from (map_ofNat C 2).symm]
    rw [map_sub, map_sub, pderiv_C_mul, hpow, pderiv_mul, pderiv_X, Pi.single_eq_same,
      one_mul, hp₁_free, mul_zero, add_zero]
    simp only [p₁, map_mul]
    ring
  exact ⟨p₁, p₀, hp₁_lin, hp₀_quad, hp₁_free, hp₀_free, by simp only [p₀]; ring⟩

/-- A nonzero complex polynomial in `MvPolynomial (Fin n) ℂ` that has no repeated irreducible
factor divides any polynomial divisible by all of its irreducible factors. -/
private lemma dvd_of_squarefree_of_forall_irred_dvd {n : ℕ} {f g : MvPolynomial (Fin n) ℂ}
    (hf0 : f ≠ 0) (hsq : ∀ P : MvPolynomial (Fin n) ℂ, Irreducible P → ¬ (P ^ 2 ∣ f))
    (hdvd : ∀ P : MvPolynomial (Fin n) ℂ, Irreducible P → P ∣ f → P ∣ g) :
    f ∣ g := by
  refine (wellFounded_dvdNotUnit (α := MvPolynomial (Fin n) ℂ)).induction f
    (C := fun f => f ≠ 0 → (∀ P, Irreducible P → ¬ (P ^ 2 ∣ f)) →
      (∀ P, Irreducible P → P ∣ f → P ∣ g) → f ∣ g) ?_ hf0 hsq hdvd
  intro f ih hf0 hsq hdvd
  by_cases hu : IsUnit f
  · exact hu.dvd
  obtain ⟨P, hP_irr, f', rfl⟩ := WfDvdMonoid.exists_irreducible_factor hu hf0
  have hf'0 : f' ≠ 0 := right_ne_zero_of_mul hf0
  have hP_prime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_irr
  have hlt : DvdNotUnit f' (P * f') := ⟨hf'0, P, hP_irr.not_isUnit, mul_comm P f'⟩
  have hf'_dvd_g : f' ∣ g := ih f' hlt hf'0
    (fun Q hQ hQ2 => hsq Q hQ (hQ2.trans (dvd_mul_left f' P)))
    (fun Q hQ hQf' => hdvd Q hQ (hQf'.trans (dvd_mul_left f' P)))
  have hP_dvd_g : P ∣ g := hdvd P hP_irr (dvd_mul_right P f')
  have hP_not_f' : ¬ (P ∣ f') := fun h => hsq P hP_irr (by
    rw [sq]; exact mul_dvd_mul_left P h)
  rcases hf'_dvd_g with ⟨q, rfl⟩
  rcases hP_prime.dvd_or_dvd hP_dvd_g with hPf' | hPq
  · exact absurd hPf' hP_not_f'
  · rcases hPq with ⟨r, rfl⟩
    exact ⟨r, by ring⟩

/-! ### Proof of Theorem 1.10 (`thm:structure`) -/

/-- Step 1 of `thm:structure`: the case where some nontrivial linear combination `α • A + β • B`
is reducible (or zero). -/
private lemma shpilka_structure_of_reducible_comb {n : ℕ} {A B C : MvPolynomial (Fin n) ℂ}
    (hA : A.IsHomogeneous 2) (hB : B.IsHomogeneous 2) (hC : C.IsHomogeneous 2)
    (hCrad : C ∈ (Ideal.span ({A, B} : Set (MvPolynomial (Fin n) ℂ))).radical)
    {α β : ℂ} (hne : α ≠ 0 ∨ β ≠ 0) (hred : ¬ Irreducible (α • A + β • B)) :
    StructureCaseI A B C ∨ StructureCaseII A B ∨ StructureCaseIII A B C := by
  -- WLOG `α ≠ 0` by symmetry of `(A, B)`.
  suffices hmain : ∀ {A' B' : MvPolynomial (Fin n) ℂ},
      A'.IsHomogeneous 2 → B'.IsHomogeneous 2 →
      C ∈ (Ideal.span ({A', B'} : Set (MvPolynomial (Fin n) ℂ))).radical →
      ∀ {α' β' : ℂ}, α' ≠ 0 → ¬ Irreducible (α' • A' + β' • B') →
      StructureCaseI A' B' C ∨ StructureCaseII A' B' ∨ StructureCaseIII A' B' C by
    rcases hne with hα | hβ
    · exact hmain hA hB hCrad hα hred
    · have hCrad' : C ∈ (Ideal.span ({B, A} : Set (MvPolynomial (Fin n) ℂ))).radical := by
        simpa [Set.pair_comm] using hCrad
      have hred' : ¬ Irreducible (β • B + α • A) := by rwa [add_comm]
      rcases hmain hB hA hCrad' hβ hred' with h1 | h2 | h3
      · exact Or.inl (structureCaseI_symm h1)
      · exact Or.inr (Or.inl (structureCaseII_symm h2))
      · exact Or.inr (Or.inr (structureCaseIII_symm h3))
  intro A' B' hA' hB' hCrad' α' β' hα' hred'
  let D : MvPolynomial (Fin n) ℂ := α' • A' + β' • B'
  have hD : D.IsHomogeneous 2 :=
    (Submodule.smul_mem (QuadForms n) α' hA').add (Submodule.smul_mem (QuadForms n) β' hB')
  by_cases hD0 : D = 0
  · exact Or.inr (Or.inl ⟨α', β', Or.inl hα', 0, zero_mem _, by simp [D, hD0]⟩)
  have hrankD : sRank D ≤ 1 := by
    have hlt : ¬ (2 ≤ sRank D) := fun h2 => hred' ((irreducible_iff_two_le_sRank hD).mpr h2)
    omega
  have hrankD1 : sRank D = 1 := by
    have hpos : sRank D ≠ 0 := fun h0 => hD0 ((sRank_eq_zero_iff hD).mp h0)
    omega
  have hD_rep1 : HasQuadRep D 1 := hrankD1 ▸ hasQuadRep_sRank hD
  obtain ⟨f, g, hf, hg, hD_rep⟩ := hD_rep1
  simp only [Fin.sum_univ_one] at hD_rep
  let a : MvPolynomial (Fin n) ℂ := f 0
  let b : MvPolynomial (Fin n) ℂ := g 0
  have ha : a ∈ LinearForms n := hf 0
  have hb : b ∈ LinearForms n := hg 0
  have hD_ab : D = a * b := hD_rep
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (hD_ab ▸ hD0)
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (hD_ab ▸ hD0)
  by_cases hli : LinearIndependent ℂ ![a, b]
  · -- `D = a * b` with `a, b` linearly independent. Notice `⟨A', B'⟩ = ⟨D, B'⟩`.
    have ideal_smul : ∀ {I : Ideal (MvPolynomial (Fin n) ℂ)} (c : ℂ) {p : MvPolynomial (Fin n) ℂ},
        p ∈ I → c • p ∈ I := fun {_} c {_} hp => by
      rw [← C_mul']; exact Ideal.mul_mem_left _ (MvPolynomial.C c) hp
    have hA'_eq : A' = α'⁻¹ • D + (-(α'⁻¹ * β')) • B' := by
      simp only [D, smul_add, smul_smul, inv_mul_cancel₀ hα', one_smul, neg_smul]
      abel
    have hspan_eq : Ideal.span ({A', B'} : Set (MvPolynomial (Fin n) ℂ)) =
        Ideal.span ({D, B'} : Set (MvPolynomial (Fin n) ℂ)) :=
      le_antisymm (Ideal.span_le.mpr <| by
        rintro _ (rfl | rfl)
        · rw [hA'_eq]; exact Ideal.add_mem _ (ideal_smul _ (Ideal.subset_span (Set.mem_insert _ _)))
            (ideal_smul _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
        · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      (Ideal.span_le.mpr <| by
        rintro _ (rfl | rfl)
        · exact Ideal.add_mem _ (ideal_smul _ (Ideal.subset_span (Set.mem_insert _ _)))
            (ideal_smul _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
        · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    have hmod_eq : Submodule.span ℂ ({A', B'} : Set (MvPolynomial (Fin n) ℂ)) =
        Submodule.span ℂ ({D, B'} : Set (MvPolynomial (Fin n) ℂ)) :=
      le_antisymm (Submodule.span_le.mpr <| by
        rintro _ (rfl | rfl)
        · rw [hA'_eq]; exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
        · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
      (Submodule.span_le.mpr <| by
        rintro _ (rfl | rfl)
        · exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
        · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    have hCrad_DB : C ∈ (Ideal.span ({D, B'} : Set (MvPolynomial (Fin n) ℂ))).radical :=
      hspan_eq ▸ hCrad'
    let Va : Submodule ℂ (MvPolynomial (Fin n) ℂ) := Submodule.span ℂ ({a} : Set _)
    let Vb : Submodule ℂ (MvPolynomial (Fin n) ℂ) := Submodule.span ℂ ({b} : Set _)
    have hVa : Va ≤ LinearForms n := by rw [Submodule.span_singleton_le_iff_mem]; exact ha
    have hVb : Vb ≤ LinearForms n := by rw [Submodule.span_singleton_le_iff_mem]; exact hb
    let Ba := restrictPerp Va hVa B'
    let Bb := restrictPerp Vb hVb B'
    have hBa2 : Ba.IsHomogeneous 2 := restrictPerp_isHomogeneous hVa hB'
    have hBb2 : Bb.IsHomogeneous 2 := restrictPerp_isHomogeneous hVb hB'
    have hred_mod : ∀ {v : MvPolynomial (Fin n) ℂ} (hv : v ∈ LinearForms n), v ∣ D →
        ¬ Irreducible (restrictPerp (Submodule.span ℂ ({v} : Set _))
          (by rw [Submodule.span_singleton_le_iff_mem]; exact hv) B') →
        StructureCaseIII A' B' C := by
      intro v hv hvD hBv_irr
      let Vv := Submodule.span ℂ ({v} : Set (MvPolynomial (Fin n) ℂ))
      have hVv : Vv ≤ LinearForms n := by rw [Submodule.span_singleton_le_iff_mem]; exact hv
      let Bv := restrictPerp Vv hVv B'
      have hBv2 : Bv.IsHomogeneous 2 := restrictPerp_isHomogeneous hVv hB'
      have hsr : sRank Bv ≤ 1 := by
        have hlt : ¬ (2 ≤ sRank Bv) :=
          fun h2 => hBv_irr ((irreducible_iff_two_le_sRank hBv2).mpr h2)
        omega
      obtain ⟨c, d, hc, hd, hBv_eq⟩ : ∃ c d : MvPolynomial (Fin n) ℂ,
          c ∈ LinearForms n ∧ d ∈ LinearForms n ∧ Bv = c * d := by
        by_cases h0 : Bv = 0
        · exact ⟨0, 0, zero_mem _, zero_mem _, by simp [h0]⟩
        · have h1 : sRank Bv = 1 := by
            have hne0 : sRank Bv ≠ 0 := fun hs0 => h0 ((sRank_eq_zero_iff hBv2).mp hs0)
            omega
          have hrep1 : HasQuadRep Bv 1 := h1 ▸ hasQuadRep_sRank hBv2
          obtain ⟨f', g', hf', hg', hrep⟩ := hrep1
          simp only [Fin.sum_univ_one] at hrep
          exact ⟨f' 0, g' 0, hf' 0, hg' 0, hrep⟩
      have hB_mem : B' ∈ idealOf (Submodule.span ℂ ({v, c} : Set _)) := by
        have hsub : B' - Bv ∈ idealOf Vv := sub_restrictPerp_mem_idealOf hVv B'
        have hVv_le : idealOf Vv ≤ idealOf (Submodule.span ℂ ({v, c} : Set _)) :=
          Ideal.span_mono (Submodule.span_mono (by intro x hx; simp_all [Vv]))
        have hBv_mem : Bv ∈ idealOf (Submodule.span ℂ ({v, c} : Set _)) := by
          rw [hBv_eq]
          exact Ideal.mul_mem_right d _
            (Ideal.subset_span (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
        simpa using Ideal.add_mem _ (hVv_le hsub) hBv_mem
      have hD_mem : D ∈ idealOf (Submodule.span ℂ ({v, c} : Set _)) := by
        rcases hvD with ⟨w, hw⟩; rw [hw]
        exact Ideal.mul_mem_right w _
          (Ideal.subset_span (Submodule.subset_span (Set.mem_insert _ _)))
      have hA_mem : A' ∈ idealOf (Submodule.span ℂ ({v, c} : Set _)) := by
        rw [hA'_eq]
        exact Ideal.add_mem _ (ideal_smul _ hD_mem) (ideal_smul _ hB_mem)
      exact structureCaseIII_of_mem_ideal_pair hv hc hCrad' hA_mem hB_mem
    by_cases hBa_irr : Irreducible Ba
    · by_cases hBb_irr : Irreducible Bb
      · -- Both `B'|_{a=0}` and `B'|_{b=0}` are irreducible.
        have hC_mod_lin : ∀ {v : MvPolynomial (Fin n) ℂ} (hv : v ∈ LinearForms n) (hv0 : v ≠ 0),
            v ∣ D →
            Irreducible (restrictPerp (Submodule.span ℂ ({v} : Set _))
              (by rw [Submodule.span_singleton_le_iff_mem]; exact hv) B') →
            ∃ (μ : ℂ) (ℓ : MvPolynomial (Fin n) ℂ), ℓ ∈ LinearForms n ∧ C - μ • B' = v * ℓ := by
          intro v hv hv0 hvD hBv_irr
          let Vv := Submodule.span ℂ ({v} : Set (MvPolynomial (Fin n) ℂ))
          have hVv : Vv ≤ LinearForms n := by rw [Submodule.span_singleton_le_iff_mem]; exact hv
          let Bv := restrictPerp Vv hVv B'
          have hCv_rad : restrictPerp Vv hVv C ∈
              (Ideal.span ({Bv} : Set (MvPolynomial (Fin n) ℂ))).radical := by
            rcases hCrad_DB with ⟨k, hk⟩
            refine ⟨k, ?_⟩
            have hmap : restrictPerp Vv hVv (C ^ k) ∈
                Ideal.map (restrictPerp Vv hVv).toRingHom
                  (Ideal.span ({D, B'} : Set (MvPolynomial (Fin n) ℂ))) :=
              Ideal.mem_map_of_mem _ hk
            rw [map_pow, Ideal.map_span] at hmap
            have hsub : Ideal.span ((restrictPerp Vv hVv).toRingHom '' {D, B'}) ≤
                Ideal.span {Bv} := by
              rw [Ideal.span_le]
              rintro _ ⟨q, rfl | rfl, rfl⟩
              · rcases hvD with ⟨w, hw⟩
                change restrictPerp Vv hVv D ∈ Ideal.span {Bv}
                rw [hw, map_mul, (restrictPerp_eq_zero_iff hVv v).mpr
                  (Ideal.subset_span (Submodule.subset_span rfl)), zero_mul]
                exact zero_mem _
              · exact Ideal.subset_span rfl
            exact hsub hmap
          rw [(isPrime_ideal_span_irreducible hBv_irr).radical, Ideal.mem_span_singleton] at hCv_rad
          obtain ⟨μ, hμ⟩ := exists_smul_eq_of_dvd_same_deg (restrictPerp_isHomogeneous hVv hC)
            (restrictPerp_isHomogeneous hVv hB') hBv_irr.ne_zero hCv_rad
          have hdiff_mem : C - μ • B' ∈ idealOf Vv := by
            rw [← restrictPerp_eq_zero_iff hVv, map_sub, map_smul, hμ, sub_self]
          have hideal_eq : idealOf Vv = Ideal.span ({v} : Set (MvPolynomial (Fin n) ℂ)) :=
            idealOf_span_singleton v
          rw [hideal_eq, Ideal.mem_span_singleton] at hdiff_mem
          obtain ⟨ℓ, hℓ, hℓeq⟩ := exists_linear_mul_of_dvd_quad
            (hC.sub (Submodule.smul_mem (QuadForms n) μ hB')) hv hv0 hdiff_mem
          exact ⟨μ, ℓ, hℓ, hℓeq⟩
        obtain ⟨μ₁, ℓ₁, hℓ₁, h1⟩ := hC_mod_lin ha ha0 ⟨b, hD_ab⟩ hBa_irr
        obtain ⟨μ₂, ℓ₂, hℓ₂, h2⟩ := hC_mod_lin hb hb0 ⟨a, by rw [hD_ab, mul_comm]⟩ hBb_irr
        by_cases hμ : μ₁ = μ₂
        · -- `a * ℓ₁ = b * ℓ₂`, so `b ∣ ℓ₁`, giving `C ∈ span {D, B'}` (Case (i)).
          subst hμ
          have heq : a * ℓ₁ = b * ℓ₂ := by rw [← h1, ← h2]
          have hb_prime : Prime b :=
            UniqueFactorizationMonoid.irreducible_iff_prime.mp
              (irreducible_of_mem_linearForms hb hb0)
          have hb_not_a : ¬ (b ∣ a) := by
            intro hdvd
            obtain ⟨c, hc⟩ := exists_smul_eq_of_dvd_same_deg ha hb hb0 hdvd
            have hdep := (Fintype.linearIndependent_iff.mp hli) ![1, -c] (by
              simp [Fin.sum_univ_two, hc]) 0
            simp at hdep
          have hb_dvd_l1 : b ∣ ℓ₁ := (hb_prime.dvd_or_dvd ⟨ℓ₂, heq⟩).resolve_left hb_not_a
          obtain ⟨μ, hμ⟩ := exists_smul_eq_of_dvd_same_deg hℓ₁ hb hb0 hb_dvd_l1
          have hC_eq : C = μ • D + μ₁ • B' := by
            have h3 : C - μ₁ • B' = μ • D := by rw [h1, hμ, mul_smul_comm, hD_ab]
            exact eq_add_of_sub_eq h3
          left
          rw [StructureCaseI, hmod_eq, hC_eq]
          exact Submodule.add_mem _
            (Submodule.smul_mem _ μ (Submodule.subset_span (Set.mem_insert _ _)))
            (Submodule.smul_mem _ μ₁ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
        · -- `μ₁ ≠ μ₂` gives `B' ∈ ⟨a, b⟩`, hence `A', B', C ∈ ⟨a, b⟩` (Case (iii)).
          right; right
          have hB_mem : B' ∈ idealOf (Submodule.span ℂ ({a, b} : Set _)) := by
            have hdiff : (μ₂ - μ₁) • B' = a * ℓ₁ - b * ℓ₂ := by
              rw [← h1, ← h2, sub_smul]; ring
            have hmem : (μ₂ - μ₁) • B' ∈ idealOf (Submodule.span ℂ ({a, b} : Set _)) := by
              rw [hdiff]
              exact Ideal.sub_mem _
                (Ideal.mul_mem_right ℓ₁ _ (Ideal.subset_span (Submodule.subset_span
                  (Set.mem_insert _ _))))
                (Ideal.mul_mem_right ℓ₂ _ (Ideal.subset_span (Submodule.subset_span
                  (Set.mem_insert_of_mem _ rfl))))
            have hne0 : μ₂ - μ₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ)
            simpa [smul_smul, inv_mul_cancel₀ hne0] using
              ideal_smul (μ₂ - μ₁)⁻¹ hmem
          have hD_mem : D ∈ idealOf (Submodule.span ℂ ({a, b} : Set _)) := by
            rw [hD_ab]
            exact Ideal.mul_mem_right b _
              (Ideal.subset_span (Submodule.subset_span (Set.mem_insert _ _)))
          have hA_mem : A' ∈ idealOf (Submodule.span ℂ ({a, b} : Set _)) := by
            rw [hA'_eq]
            exact Ideal.add_mem _ (ideal_smul _ hD_mem) (ideal_smul _ hB_mem)
          exact structureCaseIII_of_mem_ideal_pair ha hb hCrad' hA_mem hB_mem
      · exact Or.inr (Or.inr (hred_mod hb ⟨a, by rw [hD_ab, mul_comm]⟩ hBb_irr))
    · exact Or.inr (Or.inr (hred_mod ha ⟨b, hD_ab⟩ hBa_irr))
  · -- `a, b` linearly dependent: `D = a * b = ℓ ^ 2`, giving Case (ii).
    right; left
    rw [Fintype.linearIndependent_iff] at hli
    push Not at hli
    obtain ⟨c, hc, j, hj⟩ := hli
    have hcomb : c 0 • a + c 1 • b = 0 := by simpa [Fin.sum_univ_two] using hc
    have hc1 : c 1 ≠ 0 := by
      intro h1
      rw [h1, zero_smul, add_zero] at hcomb
      have hc0 : c 0 = 0 := (smul_eq_zero.mp hcomb).resolve_right ha0
      fin_cases j
      · exact hj hc0
      · exact hj h1
    have hb_eq : b = (-(c 1)⁻¹ * c 0) • a := by
      have h1 : c 1 • b = (-c 0) • a := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hcomb
      have h2 := congrArg ((c 1)⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hc1, one_smul, smul_smul] at h2
      simpa [neg_mul] using h2
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-(c 1)⁻¹ * c 0) (show 0 < 2 by omega)
    refine ⟨α', β', Or.inl hα', s • a, Submodule.smul_mem _ s ha, ?_⟩
    change D = (s • a) ^ 2
    rw [hD_ab, hb_eq, smul_pow, hs, mul_smul_comm, sq]

/-- Coordinate change placing a point `x₀ ≠ 0` at `Pi.single ⟨0, hn⟩ 1`. -/
private lemma exists_algEquiv_eval_single_zero {n : ℕ} (hn : 0 < n) {x₀ : Fin n → ℂ}
    (hx₀ : x₀ ≠ 0) :
    ∃ e : LinearForms n ≃ₗ[ℂ] LinearForms n,
      ∀ p : MvPolynomial (Fin n) ℂ,
        eval (Pi.single ⟨0, hn⟩ 1) (algEquivOfLinearEquiv e p) = eval x₀ p := by
  have := finiteDimensional_linearForms n
  have hex : ∃ i₀ : Fin n, x₀ i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hx₀ (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  let L₀ : LinearForms n := ⟨(x₀ i₀)⁻¹ • X i₀, Submodule.smul_mem _ _ (isHomogeneous_X ℂ i₀)⟩
  have hL₀_ev : eval x₀ L₀.1 = 1 := by simp [L₀, inv_mul_cancel₀ hi₀]
  let evL : LinearForms n →ₗ[ℂ] ℂ :=
    { toFun := fun a => eval x₀ a.1
      map_add' := fun a b => map_add (eval x₀) a.1 b.1
      map_smul' := fun c a => by simp }
  let K : Submodule ℂ (LinearForms n) := LinearMap.ker evL
  have hK_dim : Module.finrank ℂ K = n - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker evL
    have hsurj : LinearMap.range evL = ⊤ := by
      rw [eq_top_iff]
      intro c _
      refine ⟨c • L₀, ?_⟩
      simp [evL, hL₀_ev]
    rw [hsurj, finrank_top, Module.finrank_self, linearForms_finrank] at hrn
    change 1 + Module.finrank ℂ K = n at hrn
    omega
  have : FiniteDimensional ℂ K := inferInstance
  let bK : Module.Basis (Fin (n - 1)) ℂ K := Module.finBasisOfFinrankEq ℂ K hK_dim
  have hmemK : ∀ x : LinearForms n, x - evL x • L₀ ∈ K := fun x => by
    simp only [K, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, evL,
      LinearMap.coe_mk, AddHom.coe_mk, hL₀_ev, mul_one, sub_self]
  let eCoord : LinearForms n ≃ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun a j =>
        if hj : j.val = 0 then evL a
        else bK.repr ⟨a - evL a • L₀, hmemK a⟩ ⟨j.val - 1, by omega⟩
      map_add' := fun a b => by
        ext j
        by_cases hj : j.val = 0
        · simp [hj]
        · have hsub : (⟨a + b - evL (a + b) • L₀, hmemK (a + b)⟩ : K) =
              ⟨a - evL a • L₀, hmemK a⟩ + ⟨b - evL b • L₀, hmemK b⟩ := by
            apply Subtype.ext; simp [map_add, add_smul]; abel
          simp only [hj, ↓reduceDIte, Pi.add_apply]
          rw [hsub, map_add, Finsupp.add_apply]
      map_smul' := fun c a => by
        ext j
        by_cases hj : j.val = 0
        · simp [hj]
        · have hsub : (⟨c • a - evL (c • a) • L₀, hmemK (c • a)⟩ : K) =
              c • ⟨a - evL a • L₀, hmemK a⟩ := by
            apply Subtype.ext; simp [map_smul, smul_sub, smul_smul]
          simp only [hj, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [hsub, map_smul, Finsupp.smul_apply, smul_eq_mul]
      invFun := fun f =>
        f ⟨0, hn⟩ • L₀ +
          (bK.repr.symm (Finsupp.equivFunOnFinite.symm fun k => f ⟨k.val + 1, by omega⟩)).1
      left_inv := fun a => by
        have hrepr : (Finsupp.equivFunOnFinite.symm fun k : Fin (n - 1) =>
            bK.repr ⟨a - evL a • L₀, hmemK a⟩ ⟨(k.val + 1) - 1, by omega⟩) =
            bK.repr ⟨a - evL a • L₀, hmemK a⟩ := by
          ext k; simp
        simp only [↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        rw [hrepr, LinearEquiv.symm_apply_apply]
        module
      right_inv := fun f => by
        ext j
        have hk0 : evL (bK.repr.symm (Finsupp.equivFunOnFinite.symm fun k =>
            f ⟨k.val + 1, by omega⟩)).1 = 0 :=
          (bK.repr.symm _).2
        have hev_inv : evL (f ⟨0, hn⟩ • L₀ +
            (bK.repr.symm (Finsupp.equivFunOnFinite.symm fun k =>
              f ⟨k.val + 1, by omega⟩)).1) = f ⟨0, hn⟩ := by
          rw [map_add, map_smul, hk0, add_zero]
          simp [evL, hL₀_ev]
        by_cases hj : j.val = 0
        · have hj0 : j = ⟨0, hn⟩ := Fin.ext hj
          subst hj0
          simp only [↓reduceDIte]
          exact hev_inv
        · simp only [hj, ↓reduceDIte]
          have hsub : (⟨f ⟨0, hn⟩ • L₀ +
              (bK.repr.symm (Finsupp.equivFunOnFinite.symm fun k =>
                f ⟨k.val + 1, by omega⟩)).1 - evL _ • L₀, hmemK _⟩ : K) =
              bK.repr.symm (Finsupp.equivFunOnFinite.symm fun k =>
                f ⟨k.val + 1, by omega⟩) := by
            apply Subtype.ext
            simp only [hev_inv, add_sub_cancel_left]
          rw [hsub, LinearEquiv.apply_symm_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
          congr 1; apply Fin.ext; dsimp; omega }
  let e : LinearForms n ≃ₗ[ℂ] LinearForms n := eCoord.trans (linearFormsEquiv n).symm
  refine ⟨e, fun p => ?_⟩
  have hcomp : (eval (Pi.single ⟨0, hn⟩ 1)).comp (algEquivOfLinearEquiv e).toRingHom = eval x₀ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change eval (Pi.single ⟨0, hn⟩ 1) (algEquivOfLinearEquiv e (C c)) = eval x₀ (C c)
      rw [show algEquivOfLinearEquiv e (C c) = C c from (algEquivOfLinearEquiv e).commutes c,
        eval_C, eval_C]
    · intro i
      change eval (Pi.single ⟨0, hn⟩ 1) (algEquivOfLinearEquiv e (X i)) = eval x₀ (X i)
      rw [algEquivOfLinearEquiv_apply_linear e (isHomogeneous_X ℂ i)]
      have hlin := (e ⟨X i, isHomogeneous_X ℂ i⟩).2
      rw [eval_linearForm hlin, dotProduct, Finset.sum_eq_single ⟨0, hn⟩]
      · rw [← linearFormsEquiv_apply]
        simp [e, eCoord, evL]
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hnot; exact absurd (mem_univ _) hnot
  exact RingHom.congr_fun hcomp p

/-- **Shpilka's Structure Theorem** (Theorem 1.10 of [ShpilkaSG], `thm:structure`):
if `A, B, C ∈ ℂ[x₁,...,xₙ]` are homogeneous quadratic polynomials with `C ∈ √⟨A, B⟩`, then at
least one of `StructureCaseI`, `StructureCaseII`, or `StructureCaseIII` holds. -/
theorem shpilka_structure_theorem {n : ℕ} {A B C : MvPolynomial (Fin n) ℂ}
    (hA : A.IsHomogeneous 2) (hB : B.IsHomogeneous 2) (hC : C.IsHomogeneous 2)
    (hCrad : C ∈ (Ideal.span ({A, B} : Set (MvPolynomial (Fin n) ℂ))).radical) :
    StructureCaseI A B C ∨ StructureCaseII A B ∨ StructureCaseIII A B C := by
  by_cases hred : ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ ¬ Irreducible (α • A + β • B)
  · rcases hred with ⟨α, β, hne, hr⟩
    exact shpilka_structure_of_reducible_comb hA hB hC hCrad hne hr
  push Not at hred
  have hA_irr : Irreducible A := by simpa using hred 1 0 (Or.inl one_ne_zero)
  have hB_irr : Irreducible B := by simpa using hred 0 1 (Or.inr one_ne_zero)
  -- Since `A` is irreducible, `n ≥ 1` (in fact `n ≥ 3`).
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hA0 : A = 0 := by
      ext m
      have hm0 : m = 0 := Finsupp.ext fun i => Fin.elim0 i
      subst hm0
      exact hA.coeff_eq_zero (by simp)
    exact hA_irr.ne_zero hA0
  let i0 : Fin n := ⟨0, hn⟩
  -- Pick `x₀ ∈ Z(B) \ Z(A)` by Nullstellensatz.
  have hx₀_ex : ∃ x₀ : Fin n → ℂ, eval x₀ B = 0 ∧ eval x₀ A ≠ 0 := by
    by_contra hall
    push Not at hall
    have hArad : A ∈ (Ideal.span ({B} : Set (MvPolynomial (Fin n) ℂ))).radical :=
      mem_radical_span_of_eval_eq_zero fun x hx => hall x (hx B rfl)
    rw [(isPrime_ideal_span_irreducible hB_irr).radical, Ideal.mem_span_singleton] at hArad
    obtain ⟨c, hc⟩ := exists_smul_eq_of_dvd_same_deg hA hB hB_irr.ne_zero hArad
    have h0 : (1 : ℂ) • A + (-c) • B = 0 := by rw [one_smul, hc, neg_smul, add_neg_cancel]
    exact (hred 1 (-c) (Or.inl one_ne_zero)).ne_zero h0
  obtain ⟨x₀, hx₀B, hx₀A⟩ := hx₀_ex
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0; subst h0
    have hev0 : eval (0 : Fin n → ℂ) A = 0 := by
      rw [eval_zero, MvPolynomial.constantCoeff_eq]
      exact hA.coeff_eq_zero (d := 0) (by simp)
    exact hx₀A hev0
  -- Change coordinates so `x₀` becomes `Pi.single i0 1`.
  obtain ⟨e, he_ev⟩ := exists_algEquiv_eval_single_zero hn hx₀_ne
  let E := algEquivOfLinearEquiv e
  let c₀ : ℂ := eval x₀ A
  have hc₀ : c₀ ≠ 0 := hx₀A
  let A₁ : MvPolynomial (Fin n) ℂ := c₀⁻¹ • E A
  let B₁ : MvPolynomial (Fin n) ℂ := E B
  let C₁ : MvPolynomial (Fin n) ℂ := E C
  have hA₁ : A₁.IsHomogeneous 2 :=
    Submodule.smul_mem (QuadForms n) _ (algEquivOfLinearEquiv_isHomogeneous e hA)
  have hB₁ : B₁.IsHomogeneous 2 := algEquivOfLinearEquiv_isHomogeneous e hB
  have hC₁ : C₁.IsHomogeneous 2 := algEquivOfLinearEquiv_isHomogeneous e hC
  have hA₁_ev : eval (Pi.single ⟨0, hn⟩ 1) A₁ = 1 := by
    simp only [A₁, E, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, eval_C, he_ev]
    exact inv_mul_cancel₀ hc₀
  have hB₁_ev : eval (Pi.single ⟨0, hn⟩ 1) B₁ = 0 := by
    simp only [B₁, E, he_ev, hx₀B]
  obtain ⟨a₁, a₀, ha₁_lin, ha₀_quad, ha₁_free, ha₀_free, hA₁_eq⟩ := quad_decompose_X0 hn hA₁
  simp only [hA₁_ev, map_one, one_mul] at hA₁_eq
  -- Complete the square via the shear `S`: `X i0 ↦ X i0 - (1 / 2) • a₁`, fixing `X j` (`j ≠ i0`).
  let sLin : LinearForms n ≃ₗ[ℂ] LinearForms n :=
    { toFun := fun a =>
        ⟨a.1 - ((linearVec a.1 i0) / 2) • a₁,
          sub_mem a.2 (Submodule.smul_mem _ _ ha₁_lin)⟩
      map_add' := fun a b => by
        ext; simp [map_add, add_div, add_smul]; ring
      map_smul' := fun c a => by
        ext; simp [map_smul, mul_div_assoc, smul_sub, smul_smul]
      invFun := fun a =>
        ⟨a.1 + ((linearVec a.1 i0) / 2) • a₁,
          add_mem a.2 (Submodule.smul_mem _ _ ha₁_lin)⟩
      left_inv := fun a => by
        have ha₁0 : linearVec a₁ i0 = 0 := by
          have := pderiv_linearForm ha₁_lin i0
          rw [ha₁_free] at this
          exact MvPolynomial.C_injective (Fin n) ℂ (this.symm.trans (map_zero _).symm)
        ext; simp [map_sub, map_smul, ha₁0]
      right_inv := fun a => by
        have ha₁0 : linearVec a₁ i0 = 0 := by
          have := pderiv_linearForm ha₁_lin i0
          rw [ha₁_free] at this
          exact MvPolynomial.C_injective (Fin n) ℂ (this.symm.trans (map_zero _).symm)
        ext; simp [map_add, map_smul, ha₁0] }
  let S := algEquivOfLinearEquiv sLin
  have hS_free : ∀ {p : MvPolynomial (Fin n) ℂ}, pderiv i0 p = 0 → S p = p := by
    intro p hp
    have hm0 := pderiv_eq_zero_support hp
    conv_lhs => rw [p.as_sum, map_sum]
    conv_rhs => rw [p.as_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [monomial_eq, map_mul,
      show S (MvPolynomial.C (p.coeff m)) = MvPolynomial.C (p.coeff m) from S.commutes _,
      map_finsuppProd]
    congr 1
    refine Finsupp.prod_congr fun j hj => ?_
    have hne : j ≠ i0 := fun h => by subst h; exact Finsupp.mem_support_iff.mp hj (hm0 m hm)
    rw [map_pow, algEquivOfLinearEquiv_apply_linear sLin (isHomogeneous_X ℂ j)]
    simp [sLin, linearVec_X, Pi.single_eq_of_ne hne.symm]
  have hS_X0 : S (X i0) = X i0 - ((1 : ℂ) / 2) • a₁ := by
    rw [algEquivOfLinearEquiv_apply_linear sLin (isHomogeneous_X ℂ i0)]
    simp [sLin, linearVec_X]
  let A' : MvPolynomial (Fin n) ℂ := S A₁
  let B' : MvPolynomial (Fin n) ℂ := S B₁
  let cC : ℂ := eval (Pi.single i0 1) (S C₁)
  let C' : MvPolynomial (Fin n) ℂ := S C₁ - cC • A'
  let a'₀ : MvPolynomial (Fin n) ℂ := a₀ - ((1 : ℂ) / 4) • a₁ ^ 2
  have ha'₀_quad : a'₀.IsHomogeneous 2 :=
    ha₀_quad.sub (Submodule.smul_mem (QuadForms n) _ (ha₁_lin.pow 2))
  have ha'₀_free : pderiv i0 a'₀ = 0 := by
    rw [show a'₀ = a₀ - MvPolynomial.C ((1 : ℂ) / 4) * (a₁ * a₁) by simp [a'₀, sq, ← C_mul'],
      map_sub, pderiv_C_mul, pderiv_mul, ha₀_free, ha₁_free]
    simp
  have hA'_eq : A' = X i0 ^ 2 + a'₀ := by
    have h1 : S A₁ = S (X i0) ^ 2 + S (X i0) * S a₁ + S a₀ := by
      simp [i0, hA₁_eq, map_add, map_mul, map_pow]
    rw [show A' = S A₁ from rfl, h1, hS_X0, hS_free ha₁_free, hS_free ha₀_free]
    simp only [a'₀, ← C_mul']
    have h12 : (MvPolynomial.C (1 / 2 : ℂ) : MvPolynomial (Fin n) ℂ) ^ 2 =
        MvPolynomial.C (1 / 4 : ℂ) := by rw [← map_pow]; norm_num
    have h21 : (2 : MvPolynomial (Fin n) ℂ) * MvPolynomial.C (1 / 2 : ℂ) = 1 := by
      rw [show (2 : MvPolynomial (Fin n) ℂ) = MvPolynomial.C 2 from (map_ofNat _ 2).symm,
        ← map_mul]; norm_num
    have hdiff : (X i0 - MvPolynomial.C (1 / 2 : ℂ) * a₁) ^ 2 +
          (X i0 - MvPolynomial.C (1 / 2 : ℂ) * a₁) * a₁ + a₀ -
        (X i0 ^ 2 + (a₀ - MvPolynomial.C (1 / 4 : ℂ) * a₁ ^ 2)) =
        (1 - 2 * MvPolynomial.C (1 / 2 : ℂ)) * (X i0 * a₁) +
          (MvPolynomial.C (1 / 2 : ℂ) ^ 2 - MvPolynomial.C (1 / 2 : ℂ) +
            MvPolynomial.C (1 / 4 : ℂ)) * a₁ ^ 2 := by ring
    apply sub_eq_zero.mp
    rw [hdiff, h21, h12, sub_self, zero_mul, zero_add]
    have hcoeff0 : (MvPolynomial.C (1 / 4 : ℂ) - MvPolynomial.C (1 / 2 : ℂ) +
        MvPolynomial.C (1 / 4 : ℂ) : MvPolynomial (Fin n) ℂ) = 0 := by
      rw [← map_sub, ← map_add]; norm_num
    rw [hcoeff0, zero_mul]
  have hA'_quad : A'.IsHomogeneous 2 := algEquivOfLinearEquiv_isHomogeneous sLin hA₁
  have hB'_quad : B'.IsHomogeneous 2 := algEquivOfLinearEquiv_isHomogeneous sLin hB₁
  have hC'_quad : C'.IsHomogeneous 2 :=
    (algEquivOfLinearEquiv_isHomogeneous sLin hC₁).sub
      (Submodule.smul_mem (QuadForms n) cC hA'_quad)
  have hev_single_zero : ∀ {d : ℕ} {f : MvPolynomial (Fin n) ℂ},
      0 < d → f.IsHomogeneous d → pderiv i0 f = 0 → eval (Pi.single i0 1) f = 0 := by
    intro d f hd hf hfree
    have h1 := eval_update_zero_of_pderiv_zero hn hfree 0 1
    have h0 : eval (0 : Fin n → ℂ) f = 0 := by
      rw [eval_zero, MvPolynomial.constantCoeff_eq]
      exact hf.coeff_eq_zero (d := 0) (by simp; omega)
    have hup : Function.update (0 : Fin n → ℂ) i0 1 = Pi.single i0 1 := by
      ext k; by_cases hk : k = i0 <;> simp [hk]
    rwa [hup, h0] at h1
  have hB'_ev : eval (Pi.single i0 1) B' = 0 := by
    have hS_ev : ∀ p : MvPolynomial (Fin n) ℂ,
        eval (Pi.single i0 1) (S p) = eval (Pi.single i0 1) p := by
      intro p
      have hcomp : (eval (Pi.single i0 1)).comp S.toRingHom = eval (Pi.single i0 1) := by
        apply MvPolynomial.ringHom_ext
        · intro c
          change eval (Pi.single i0 1) (S (MvPolynomial.C c)) =
            eval (Pi.single i0 1) (MvPolynomial.C c)
          rw [show S (MvPolynomial.C c) = MvPolynomial.C c from S.commutes c]
        · intro j
          change eval (Pi.single i0 1) (S (X j)) = eval (Pi.single i0 1) (X j)
          rw [algEquivOfLinearEquiv_apply_linear sLin (isHomogeneous_X ℂ j)]
          have ha₁_ev : eval (Pi.single i0 1) a₁ = 0 :=
            hev_single_zero one_pos ha₁_lin ha₁_free
          simp [sLin, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, eval_C, ha₁_ev]
      exact RingHom.congr_fun hcomp p
    rw [show B' = S B₁ from rfl, hS_ev, hB₁_ev]
  have hC'_ev : eval (Pi.single i0 1) C' = 0 := by
    have hA'_ev : eval (Pi.single i0 1) A' = 1 := by
      rw [hA'_eq, map_add, map_pow, eval_X, Pi.single_eq_same, one_pow,
        hev_single_zero two_pos ha'₀_quad ha'₀_free, add_zero]
    simp [C', cC, hA'_ev]
  -- Pullback from `(A', B', C')` back to `(A, B, C)`.
  let SE : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ := E.trans S
  have hSE_symm : ∀ p : MvPolynomial (Fin n) ℂ,
      SE.symm p = algEquivOfLinearEquiv e.symm (algEquivOfLinearEquiv sLin.symm p) := fun p => by
    simp only [SE, E, S, AlgEquiv.symm_trans_apply, algEquivOfLinearEquiv_symm]
  have hA'_def : A' = c₀⁻¹ • SE A := by simp [A', A₁, SE, map_smul]
  have hB'_def : B' = SE B := rfl
  have hC'_def : C' = SE C - cC • A' := rfl
  have hpull : StructureCaseI A' B' C' ∨ StructureCaseII A' B' ∨ StructureCaseIII A' B' C' →
      StructureCaseI A B C ∨ StructureCaseII A B ∨ StructureCaseIII A B C := by
    rintro (h1 | h2 | h3)
    · left
      rw [StructureCaseI, Submodule.mem_span_pair] at h1 ⊢
      rcases h1 with ⟨u, v, huv⟩
      refine ⟨(u + cC) * c₀⁻¹, v, ?_⟩
      apply SE.injective
      rw [map_add, map_smul, map_smul]
      have hSE_C : SE C = C' + cC • A' := by simp [C', C₁, SE]
      rw [hSE_C, ← huv, hA'_def, hB'_def]
      simp [add_smul, mul_smul]
      abel
    · right; left
      rcases h2 with ⟨α, β, hne, ℓ, hℓ, heq⟩
      refine ⟨α * c₀⁻¹, β, ?_, SE.symm ℓ, ?_, ?_⟩
      · rcases hne with hα | hβ
        · exact Or.inl (mul_ne_zero hα (inv_ne_zero hc₀))
        · exact Or.inr hβ
      · rw [hSE_symm]
        exact algEquivOfLinearEquiv_isHomogeneous e.symm
          (algEquivOfLinearEquiv_isHomogeneous sLin.symm hℓ)
      · apply SE.injective
        rw [map_add, map_smul, map_smul, map_pow, AlgEquiv.apply_symm_apply, ← heq, hA'_def,
          hB'_def, mul_smul]
    · right; right
      rcases h3 with ⟨v₁, hv₁, v₂, hv₂, hA'm, hB'm, _⟩
      let w₁ := SE.symm v₁
      let w₂ := SE.symm v₂
      have hw₁ : w₁ ∈ LinearForms n := by
        change (SE.symm v₁).IsHomogeneous 1
        rw [hSE_symm]
        exact algEquivOfLinearEquiv_isHomogeneous e.symm
          (algEquivOfLinearEquiv_isHomogeneous sLin.symm hv₁)
      have hw₂ : w₂ ∈ LinearForms n := by
        change (SE.symm v₂).IsHomogeneous 1
        rw [hSE_symm]
        exact algEquivOfLinearEquiv_isHomogeneous e.symm
          (algEquivOfLinearEquiv_isHomogeneous sLin.symm hv₂)
      have hmap_id : ∀ {p : MvPolynomial (Fin n) ℂ},
          SE p ∈ idealOf (Submodule.span ℂ ({v₁, v₂} : Set _)) →
          p ∈ idealOf (Submodule.span ℂ ({w₁, w₂} : Set _)) := by
        intro p hp
        have hm := Ideal.mem_map_of_mem SE.symm.toRingHom hp
        have hEq : SE.symm.toRingHom (SE p) = p := AlgEquiv.symm_apply_apply SE p
        rw [hEq] at hm
        have hle : Ideal.map SE.symm.toRingHom (idealOf (Submodule.span ℂ ({v₁, v₂} : Set _))) ≤
            idealOf (Submodule.span ℂ ({w₁, w₂} : Set _)) := by
          rw [Ideal.map_le_iff_le_comap, idealOf_le_iff]
          intro q hq
          rw [Submodule.mem_span_pair] at hq
          rcases hq with ⟨r₁, r₂, rfl⟩
          change SE.symm (r₁ • v₁ + r₂ • v₂) ∈ idealOf (Submodule.span ℂ ({w₁, w₂} : Set _))
          rw [map_add, map_smul, map_smul, ← C_mul', ← C_mul']
          exact Ideal.add_mem _
            (Ideal.mul_mem_left _ (MvPolynomial.C r₁)
              (Ideal.subset_span (Submodule.subset_span (Set.mem_insert _ _))))
            (Ideal.mul_mem_left _ (MvPolynomial.C r₂)
              (Ideal.subset_span (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))))
        exact hle hm
      have hAm : A ∈ idealOf (Submodule.span ℂ ({w₁, w₂} : Set _)) := by
        apply hmap_id
        have hmul := Ideal.mul_mem_left _ (MvPolynomial.C c₀) hA'm
        rw [C_mul'] at hmul
        simpa [hA'_def, smul_smul, mul_inv_cancel₀ hc₀] using hmul
      have hBm : B ∈ idealOf (Submodule.span ℂ ({w₁, w₂} : Set _)) := hmap_id hB'm
      exact structureCaseIII_of_mem_ideal_pair hw₁ hw₂ hCrad hAm hBm
  apply hpull
  -- Establish `C' ∈ √⟨A', B'⟩` and irreducibility of `B'`.
  have hC'rad : C' ∈ (Ideal.span ({A', B'} : Set (MvPolynomial (Fin n) ℂ))).radical := by
    have hSE_Crad : SE C ∈ (Ideal.span ({A', B'} : Set (MvPolynomial (Fin n) ℂ))).radical := by
      rcases hCrad with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hm := Ideal.mem_map_of_mem SE.toRingHom hk
      rw [map_pow] at hm
      change (SE C) ^ k ∈ Ideal.map SE.toRingHom (Ideal.span {A, B}) at hm
      rw [Ideal.map_span] at hm
      have hle : Ideal.span (SE.toRingHom '' {A, B}) ≤ Ideal.span {A', B'} := by
        rw [Ideal.span_le]
        rintro _ ⟨q, hq, rfl⟩
        rcases hq with hqA | hqB
        · change SE q ∈ Ideal.span {A', B'}
          rw [hqA]
          have : SE A = MvPolynomial.C c₀ * A' := by
            rw [C_mul', hA'_def, smul_smul, mul_inv_cancel₀ hc₀, one_smul]
          rw [this]
          exact Ideal.mul_mem_left _ (MvPolynomial.C c₀) (Ideal.subset_span (Set.mem_insert _ _))
        · change SE q ∈ Ideal.span {A', B'}
          rw [hqB]
          exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      exact hle hm
    refine Ideal.sub_mem _ hSE_Crad (Ideal.le_radical ?_)
    rw [← C_mul']
    exact Ideal.mul_mem_left _ (MvPolynomial.C cC) (Ideal.subset_span (Set.mem_insert _ _))
  have hB'_irr : Irreducible B' := hB_irr.map SE.toMulEquiv
  obtain ⟨b₁, b₀, hb₁_lin, hb₀_quad, hb₁_free, hb₀_free, hB'_eq⟩ := quad_decompose_X0 hn hB'_quad
  rw [show eval (Pi.single ⟨0, hn⟩ 1) B' = 0 from hB'_ev, map_zero, zero_mul, zero_add] at hB'_eq
  obtain ⟨c₁, c₀', hc₁_lin, hc₀'_quad, hc₁_free, hc₀'_free, hC'_eq⟩ := quad_decompose_X0 hn hC'_quad
  rw [show eval (Pi.single ⟨0, hn⟩ 1) C' = 0 from hC'_ev, map_zero, zero_mul, zero_add] at hC'_eq
  -- Split on `b₁ = 0` vs `b₁ ≠ 0`.
  by_cases hb₁0 : b₁ = 0
  · -- Case `b₁ = 0`: `B' = b₀` is irreducible and free of `X i0`.
    rw [hb₁0, mul_zero, zero_add] at hB'_eq
    have hb₀_irr : Irreducible b₀ := hB'_eq ▸ hB'_irr
    have hzero : ∀ y : Fin n → ℂ, eval y b₀ = 0 →
        eval y c₀' = 0 ∧ eval y (c₁ ^ 2 * a'₀) = 0 := by
      intro y hy
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-eval y a'₀) (show 0 < 2 by omega)
      have hev_pm : ∀ s : ℂ, s ^ 2 = -eval y a'₀ → s * eval y c₁ + eval y c₀' = 0 := by
        intro s hs
        let y' := Function.update y i0 s
        have hA'y : eval y' A' = 0 := by
          rw [hA'_eq, map_add, map_pow, eval_X]
          simp only [y', i0, Function.update_self, eval_update_zero_of_pderiv_zero hn ha'₀_free y s,
            hs, neg_add_cancel]
        have hB'y : eval y' B' = 0 := by
          rw [hB'_eq, eval_update_zero_of_pderiv_zero hn hb₀_free y s, hy]
        have hC'y := eval_eq_zero_of_mem_radical_span hC'rad (x := y') (by
          rintro _ (rfl | rfl); exacts [hA'y, hB'y])
        rw [hC'_eq, map_add, map_mul, eval_X] at hC'y
        simp only [y', i0, Function.update_self, eval_update_zero_of_pderiv_zero hn hc₁_free y s,
          eval_update_zero_of_pderiv_zero hn hc₀'_free y s] at hC'y
        exact hC'y
      have hplus := hev_pm r hr
      have hminus := hev_pm (-r) (by rw [neg_sq]; exact hr)
      have hc0y : eval y c₀' = 0 := by
        have h2 : (2 : ℂ) * eval y c₀' = 0 := by linear_combination hplus + hminus
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      have hrc1 : r * eval y c₁ = 0 := by linear_combination hplus - hc0y
      refine ⟨hc0y, ?_⟩
      rw [map_mul, map_pow]
      have hsq : (r * eval y c₁) ^ 2 = 0 := by rw [hrc1, zero_pow two_ne_zero]
      rw [mul_pow, hr] at hsq
      linear_combination -hsq
    have hb₀_dvd_c0 : b₀ ∣ c₀' := by
      have hrad : c₀' ∈ (Ideal.span ({b₀} : Set _)).radical :=
        mem_radical_span_of_eval_eq_zero fun y hy => (hzero y (hy b₀ rfl)).1
      rw [(isPrime_ideal_span_irreducible hb₀_irr).radical, Ideal.mem_span_singleton] at hrad
      exact hrad
    have hb₀_dvd_prod : b₀ ∣ c₁ ^ 2 * a'₀ := by
      have hrad : c₁ ^ 2 * a'₀ ∈ (Ideal.span ({b₀} : Set _)).radical :=
        mem_radical_span_of_eval_eq_zero fun y hy => (hzero y (hy b₀ rfl)).2
      rw [(isPrime_ideal_span_irreducible hb₀_irr).radical, Ideal.mem_span_singleton] at hrad
      exact hrad
    have hb₀_prime : Prime b₀ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hb₀_irr
    rcases hb₀_prime.dvd_or_dvd hb₀_dvd_prod with h1 | h2
    · -- `b₀ ∣ c₁ ^ 2` ⇒ `b₀ ∣ c₁` ⇒ `c₁ = 0`, so `C' = c₀' = μ • B'` (Case (i)).
      have hb₀_c1 : b₀ ∣ c₁ := hb₀_prime.dvd_of_dvd_pow h1
      have hc₁0 : c₁ = 0 :=
        eq_zero_of_dvd_of_deg_lt hc₁_lin hb₀_quad hb₀_irr.ne_zero (by omega) hb₀_c1
      obtain ⟨μ, hμ⟩ := exists_smul_eq_of_dvd_same_deg hc₀'_quad hb₀_quad hb₀_irr.ne_zero hb₀_dvd_c0
      left
      rw [StructureCaseI, hC'_eq, hc₁0, mul_zero, zero_add, hμ, ← hB'_eq]
      exact Submodule.smul_mem _ μ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    · -- `b₀ ∣ a'₀` ⇒ `a'₀ = μ • b₀` ⇒ `A' - μ • B' = X i0 ^ 2` (Case (ii)).
      obtain ⟨μ, hμ⟩ := exists_smul_eq_of_dvd_same_deg ha'₀_quad hb₀_quad hb₀_irr.ne_zero h2
      right; left
      refine ⟨1, -μ, Or.inl one_ne_zero, X i0, isHomogeneous_X ℂ i0, ?_⟩
      rw [hA'_eq, hB'_eq, hμ, one_smul, neg_smul, add_assoc, add_neg_cancel, add_zero]
  · -- Case `b₁ ≠ 0`: resultant polynomials `R_A = b₀² + a'₀ b₁²` and `R_C = c₀' b₁ - c₁ b₀`.
    have hb₁_irr : Irreducible b₁ := irreducible_of_mem_linearForms hb₁_lin hb₁0
    have hb₁_prime : Prime b₁ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hb₁_irr
    have hb₁_not_b0 : ¬ (b₁ ∣ b₀) := by
      rintro ⟨q, rfl⟩
      have hfac : B' = b₁ * (X i0 + q) := by rw [hB'_eq]; ring
      rcases hB'_irr.isUnit_or_isUnit hfac with hu | hu
      · exact hb₁_irr.not_isUnit hu
      · obtain ⟨c, _, hc⟩ := isUnit_mvPoly_iff.mp hu
        have hpd := congrArg (pderiv i0) hc
        have hq_free : pderiv i0 q = 0 := by
          by_cases hq0 : q = 0
          · simp [hq0]
          · exact pderiv_eq_zero_of_dvd i0 (mul_ne_zero hb₁0 hq0) hb₀_free (dvd_mul_left q b₁)
        rw [map_add, pderiv_X, Pi.single_eq_same, hq_free, add_zero, pderiv_C] at hpd
        exact one_ne_zero hpd
    let R_A : MvPolynomial (Fin n) ℂ := b₀ ^ 2 + a'₀ * b₁ ^ 2
    let R_C : MvPolynomial (Fin n) ℂ := c₀' * b₁ - c₁ * b₀
    have hRA_hom : R_A.IsHomogeneous 4 :=
      (hb₀_quad.pow 2).add (ha'₀_quad.mul (hb₁_lin.pow 2))
    have hRC_hom : R_C.IsHomogeneous 3 :=
      (hc₀'_quad.mul hb₁_lin).sub (hc₁_lin.mul hb₀_quad)
    have hRA_free : pderiv i0 R_A = 0 := by
      rw [show R_A = b₀ * b₀ + a'₀ * (b₁ * b₁) by simp [R_A, sq],
        map_add, pderiv_mul, pderiv_mul, pderiv_mul, hb₀_free, ha'₀_free, hb₁_free]
      simp
    have hb₁_not_RA : ¬ (b₁ ∣ R_A) := by
      intro hdvd
      have h1 : b₁ ∣ b₀ ^ 2 := by
        have h2 : b₀ ^ 2 = R_A - a'₀ * b₁ ^ 2 := by simp [R_A]
        rw [h2]
        exact dvd_sub hdvd ⟨a'₀ * b₁, by ring⟩
      exact hb₁_not_b0 (hb₁_prime.dvd_of_dvd_pow h1)
    have hRA0 : R_A ≠ 0 := fun h0 => hb₁_not_RA (h0.symm ▸ dvd_zero b₁)
    -- Nullstellensatz: `b₁ * R_C ∈ √⟨R_A⟩`.
    have hrad_RC : b₁ * R_C ∈ (Ideal.span ({R_A} : Set _)).radical := by
      refine mem_radical_span_of_eval_eq_zero fun y hy => ?_
      have hRAy : eval y R_A = 0 := hy R_A rfl
      rw [map_mul]
      by_cases hb1y : eval y b₁ = 0
      · rw [hb1y, zero_mul]
      · let t : ℂ := -eval y b₀ / eval y b₁
        let y' := Function.update y i0 t
        have hB'y : eval y' B' = 0 := by
          rw [hB'_eq, map_add, map_mul, eval_X]
          simp only [y', i0, Function.update_self, eval_update_zero_of_pderiv_zero hn hb₁_free y t,
            eval_update_zero_of_pderiv_zero hn hb₀_free y t]
          dsimp [t]; field_simp; ring
        have hA'y : eval y' A' = 0 := by
          rw [hA'_eq, map_add, map_pow, eval_X]
          simp only [y', i0, Function.update_self, eval_update_zero_of_pderiv_zero hn ha'₀_free y t]
          have h1 : eval y b₀ ^ 2 + eval y a'₀ * eval y b₁ ^ 2 = 0 := by
            simpa [R_A] using hRAy
          dsimp [t]; field_simp
          linear_combination h1
        have hC'y := eval_eq_zero_of_mem_radical_span hC'rad (x := y') (by
          rintro _ (rfl | rfl); exacts [hA'y, hB'y])
        rw [hC'_eq, map_add, map_mul, eval_X] at hC'y
        simp only [y', i0, Function.update_self, eval_update_zero_of_pderiv_zero hn hc₁_free y t,
          eval_update_zero_of_pderiv_zero hn hc₀'_free y t] at hC'y
        have hRCy : eval y R_C = 0 := by
          have hmul := congrArg (eval y b₁ * ·) hC'y
          simp only [mul_zero] at hmul
          have hrew : eval y b₁ * (t * eval y c₁ + eval y c₀') = eval y R_C := by
            simp only [R_C, map_sub, map_mul, t]; field_simp; ring
          rwa [hrew] at hmul
        rw [hRCy, mul_zero]
    by_cases hRC0 : R_C = 0
    · -- `c₀' * b₁ = c₁ * b₀` ⇒ `b₁ ∣ c₁` ⇒ `C' = μ • B'` (Case (i)).
      have heq : c₀' * b₁ = c₁ * b₀ := sub_eq_zero.mp hRC0
      have hb₁_c1 : b₁ ∣ c₁ :=
        (hb₁_prime.dvd_or_dvd ⟨c₀', by linear_combination -heq⟩).resolve_right hb₁_not_b0
      obtain ⟨μ, hμ⟩ := exists_smul_eq_of_dvd_same_deg hc₁_lin hb₁_lin hb₁0 hb₁_c1
      have hc0'_eq : c₀' = μ • b₀ := by
        have hmul : c₀' * b₁ = (μ • b₀) * b₁ := by
          rw [heq, hμ, smul_mul_assoc, smul_mul_assoc, mul_comm b₁ b₀]
        exact mul_right_cancel₀ hb₁0 hmul
      left
      rw [StructureCaseI, hC'_eq, hμ, hc0'_eq, mul_smul_comm, ← smul_add, ← hB'_eq]
      exact Submodule.smul_mem _ μ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    · -- `R_C ≠ 0`: every irreducible factor `P` of `R_A` divides `R_C`, so `R_A` has a repeated
      -- irreducible factor `P` (`P ^ 2 ∣ R_A`).
      have hno_div_b1 : ∀ {P : MvPolynomial (Fin n) ℂ}, Irreducible P → P ∣ R_A → ¬ (P ∣ b₁) := by
        intro P hP hPRA ⟨u, hu⟩
        rcases hb₁_irr.isUnit_or_isUnit hu with hPu | huu
        · exact hP.not_isUnit hPu
        · exact hb₁_not_RA ((Associated.symm ⟨huu.unit, hu.symm⟩).dvd.trans hPRA)
      have hirr_dvd_RC : ∀ P : MvPolynomial (Fin n) ℂ, Irreducible P → P ∣ R_A → P ∣ R_C := by
        intro P hP hPRA
        have hP_prime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP
        rcases hrad_RC with ⟨k, hk⟩
        rw [Ideal.mem_span_singleton] at hk
        have hP_prod : P ∣ b₁ * R_C := hP_prime.dvd_of_dvd_pow (hPRA.trans hk)
        exact (hP_prime.dvd_or_dvd hP_prod).resolve_left (hno_div_b1 hP hPRA)
      have hrep : ∃ P : MvPolynomial (Fin n) ℂ, Irreducible P ∧ P ^ 2 ∣ R_A := by
        by_contra hsq
        push Not at hsq
        have hRA_dvd_RC : R_A ∣ R_C := dvd_of_squarefree_of_forall_irred_dvd hRA0 hsq hirr_dvd_RC
        exact hRC0 (eq_zero_of_dvd_of_deg_lt hRC_hom hRA_hom hRA0 (by omega) hRA_dvd_RC)
      obtain ⟨P, hP_irr, hP2_RA⟩ := hrep
      have hP_RA : P ∣ R_A := (dvd_pow_self P two_ne_zero).trans hP2_RA
      have hP_hom : P.IsHomogeneous P.totalDegree :=
        isHomogeneous_of_dvd_isHomogeneous hRA_hom hRA0 hP_RA
      have hP_free : pderiv i0 P = 0 := pderiv_eq_zero_of_dvd i0 hRA0 hRA_free hP_RA
      have hP_deg_pos : 1 ≤ P.totalDegree := by
        by_contra h0
        have hd0 : P.totalDegree = 0 := by omega
        have hPC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
        exact hP_irr.not_isUnit (isUnit_mvPoly_iff.mpr
          ⟨P.coeff 0, fun hc => hP_irr.ne_zero (by rw [hPC, hc, map_zero]), hPC⟩)
      have hP_deg_le : P.totalDegree ≤ 2 := by
        obtain ⟨r, hr_eq⟩ := hP2_RA
        have hr_hom : r.IsHomogeneous r.totalDegree :=
          isHomogeneous_of_dvd_isHomogeneous hRA_hom hRA0 ⟨P ^ 2, by rw [hr_eq, mul_comm]⟩
        have hmul_hom : (P ^ 2 * r).IsHomogeneous (P.totalDegree * 2 + r.totalDegree) :=
          (hP_hom.pow 2).mul hr_hom
        obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero hRA0
        have hm' : (P ^ 2 * r).coeff m ≠ 0 := by rwa [← hr_eq]
        have h1 := hmul_hom hm'
        have h2 := hRA_hom hm
        omega
      have hP_cases : P.totalDegree = 1 ∨ P.totalDegree = 2 := by omega
      rcases hP_cases with hP1 | hP2
      · -- `deg P = 1`: `b₀ ≡ b₁ d (mod P)` and `a'₀ ≡ -d² (mod P)` ⇒ `A', B', C' ∈ ⟨P, X i0 + d⟩`.
        have hP_lin : P ∈ LinearForms n := by change P.IsHomogeneous 1; rwa [← hP1]
        let VP : Submodule ℂ (MvPolynomial (Fin n) ℂ) := Submodule.span ℂ ({P} : Set _)
        have hVP : VP ≤ LinearForms n := by rw [Submodule.span_singleton_le_iff_mem]; exact hP_lin
        have hP_not_b1 : ¬ (P ∣ b₁) := hno_div_b1 hP_irr hP_RA
        let b₁bar := restrictPerp VP hVP b₁
        let b₀bar := restrictPerp VP hVP b₀
        let a'₀bar := restrictPerp VP hVP a'₀
        have hb₁bar_ne : b₁bar ≠ 0 := by
          intro h0
          have hmem : b₁ ∈ idealOf VP := (restrictPerp_eq_zero_iff hVP b₁).mp h0
          have hVP_eq : idealOf VP = Ideal.span ({P} : Set _) :=
            idealOf_span_singleton P
          rw [hVP_eq, Ideal.mem_span_singleton] at hmem
          exact hP_not_b1 hmem
        have hb₁bar_lin : b₁bar ∈ LinearForms n := restrictPerp_isHomogeneous hVP hb₁_lin
        have hb₀bar_quad : b₀bar.IsHomogeneous 2 := restrictPerp_isHomogeneous hVP hb₀_quad
        have hb₁bar_prime : Prime b₁bar :=
          UniqueFactorizationMonoid.irreducible_iff_prime.mp
            (irreducible_of_mem_linearForms hb₁bar_lin hb₁bar_ne)
        have hRAbar : b₀bar ^ 2 + a'₀bar * b₁bar ^ 2 = 0 := by
          have h1 : restrictPerp VP hVP R_A = 0 := by
            rw [restrictPerp_eq_zero_iff hVP]
            rcases hP_RA with ⟨w, rw_eq⟩
            rw [rw_eq]
            exact Ideal.mul_mem_right w _ (Ideal.subset_span (Submodule.subset_span rfl))
          simpa [R_A, b₀bar, a'₀bar, b₁bar, map_add, map_mul, map_pow] using h1
        have hb₁bar_dvd_b0 : b₁bar ∣ b₀bar := by
          apply hb₁bar_prime.dvd_of_dvd_pow (n := 2)
          refine ⟨-a'₀bar * b₁bar, ?_⟩
          linear_combination hRAbar
        obtain ⟨d, hd_lin, hb0bar_eq⟩ :=
          exists_linear_mul_of_dvd_quad hb₀bar_quad hb₁bar_lin hb₁bar_ne hb₁bar_dvd_b0
        have ha0bar_eq : a'₀bar = -d ^ 2 := by
          have h1 : b₁bar ^ 2 * (a'₀bar + d ^ 2) = 0 := by
            rw [hb0bar_eq, mul_pow] at hRAbar
            linear_combination hRAbar
          have h2 : a'₀bar + d ^ 2 = 0 :=
            (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hb₁bar_ne)
          exact eq_neg_of_add_eq_zero_left h2
        -- Both `A'` and `B'` lie in `idealOf (span {P, X i0 + d})`.
        right; right
        let W : Submodule ℂ (MvPolynomial (Fin n) ℂ) :=
          Submodule.span ℂ ({P, X i0 + d} : Set _)
        have hVP_le : idealOf VP ≤ idealOf W :=
          Ideal.span_mono (Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
        have hXd_mem : X i0 + d ∈ idealOf W :=
          Ideal.subset_span (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
        have hB'_mem : B' ∈ idealOf W := by
          have h1 : B' - b₁ * (X i0 + d) =
              (b₀ - b₀bar) + (b₁bar - b₁) * d := by
            rw [hB'_eq, hb0bar_eq]; ring
          have h2 : B' - b₁ * (X i0 + d) ∈ idealOf W := by
            rw [h1]
            have hneg : b₁bar - b₁ ∈ idealOf W := by
              rw [← neg_sub]
              exact neg_mem (hVP_le (sub_restrictPerp_mem_idealOf hVP b₁))
            exact Ideal.add_mem _ (hVP_le (sub_restrictPerp_mem_idealOf hVP b₀))
              (Ideal.mul_mem_right d _ hneg)
          have := Ideal.add_mem _ h2 (Ideal.mul_mem_left _ b₁ hXd_mem)
          simpa using this
        have hA'_mem : A' ∈ idealOf W := by
          have h1 : A' - (X i0 - d) * (X i0 + d) = a'₀ - a'₀bar := by
            rw [hA'_eq, ha0bar_eq]; ring
          have h2 : A' - (X i0 - d) * (X i0 + d) ∈ idealOf W := by
            rw [h1]; exact hVP_le (sub_restrictPerp_mem_idealOf hVP a'₀)
          have := Ideal.add_mem _ h2 (Ideal.mul_mem_left _ (X i0 - d) hXd_mem)
          simpa using this
        exact structureCaseIII_of_mem_ideal_pair hP_lin
          (add_mem (isHomogeneous_X ℂ i0) hd_lin) hC'rad hA'_mem hB'_mem
      · -- `deg P = 2`: `R_A = c • P ^ 2`, completing the square gives Case (ii).
        have hP_quad : P.IsHomogeneous 2 := hP2 ▸ hP_hom
        obtain ⟨c, hc⟩ := exists_smul_eq_of_dvd_same_deg hRA_hom (hP_quad.pow 2)
          (pow_ne_zero 2 hP_irr.ne_zero) hP2_RA
        obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq c (show 0 < 2 by omega)
        let P' : MvPolynomial (Fin n) ℂ := s • P
        have hP'_quad : P'.IsHomogeneous 2 := Submodule.smul_mem (QuadForms n) s hP_quad
        have hRA_sq : b₀ ^ 2 + a'₀ * b₁ ^ 2 = P' ^ 2 := by
          change R_A = P' ^ 2
          rw [hc, show P' ^ 2 = (s ^ 2) • P ^ 2 by rw [smul_pow], hs]
        have hfac : (b₀ - P') * (b₀ + P') = -a'₀ * b₁ ^ 2 := by linear_combination hRA_sq
        have hbdvd : b₁ ∣ b₀ - P' ∨ b₁ ∣ b₀ + P' :=
          hb₁_prime.dvd_or_dvd ⟨-a'₀ * b₁, by linear_combination hfac⟩
        obtain ⟨P'', hP''_quad, hP''_sq, hP''_dvd⟩ : ∃ P'' : MvPolynomial (Fin n) ℂ,
            P''.IsHomogeneous 2 ∧ b₀ ^ 2 + a'₀ * b₁ ^ 2 = P'' ^ 2 ∧ b₁ ∣ b₀ - P'' := by
          rcases hbdvd with h1 | h2
          · exact ⟨P', hP'_quad, hRA_sq, h1⟩
          · exact ⟨-P', neg_mem (s := QuadForms n) hP'_quad,
              by simpa using hRA_sq, by simpa [sub_neg_eq_add] using h2⟩
        obtain ⟨ℓ, hℓ_lin, hℓ_eq⟩ :=
          exists_linear_mul_of_dvd_quad (hb₀_quad.sub hP''_quad) hb₁_lin hb₁0 hP''_dvd
        have hP''_eq : P'' = b₀ - b₁ * ℓ := by linear_combination -hℓ_eq
        have hident : 2 * b₀ * ℓ = (ℓ ^ 2 - a'₀) * b₁ := by
          have haux : ∀ x y z w : MvPolynomial (Fin n) ℂ,
              y ^ 2 + x * z ^ 2 = (y - z * w) ^ 2 → z * (2 * y * w - (w ^ 2 - x) * z) = 0 :=
            fun _ _ _ _ h => by linear_combination h
          have h1 : b₁ * (2 * b₀ * ℓ - (ℓ ^ 2 - a'₀) * b₁) = 0 :=
            haux a'₀ b₀ b₁ ℓ (hP''_eq ▸ hP''_sq)
          exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hb₁0)
        have hb₁_dvd_l : b₁ ∣ ℓ := by
          have h2 : b₁ ∣ b₀ * ℓ := by
            refine ⟨((1 : ℂ) / 2) • (ℓ ^ 2 - a'₀), ?_⟩
            have h3 : (2 : ℂ) • (b₀ * ℓ) = (ℓ ^ 2 - a'₀) * b₁ := by
              rw [Algebra.smul_def, map_ofNat, ← mul_assoc]
              exact hident
            have h4 := congrArg (((1 : ℂ) / 2) • ·) h3
            rw [smul_smul, show ((1 : ℂ) / 2) * 2 = 1 by norm_num, one_smul] at h4
            rw [h4, mul_comm, ← mul_smul_comm]
          exact (hb₁_prime.dvd_or_dvd h2).resolve_left hb₁_not_b0
        obtain ⟨μ, hμ⟩ := exists_smul_eq_of_dvd_same_deg hℓ_lin hb₁_lin hb₁0 hb₁_dvd_l
        have ha'₀_eq : a'₀ + (2 * μ) • b₀ = (μ • b₁) ^ 2 := by
          have haux : ∀ x y z w : MvPolynomial (Fin n) ℂ,
              y * z = (w - x) * z → z * (x + y - w) = 0 :=
            fun _ _ _ _ h => by linear_combination h
          have h1 : b₁ * (a'₀ + (2 * μ) • b₀ - (μ • b₁) ^ 2) = 0 := by
            rw [hμ] at hident
            have h2 : 2 * b₀ * (μ • b₁) = ((2 * μ) • b₀) * b₁ := by
              simp only [Algebra.smul_def, map_mul, map_ofNat]; ring
            rw [h2] at hident
            exact haux a'₀ ((2 * μ) • b₀) b₁ ((μ • b₁) ^ 2) hident
          exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hb₁0)
        right; left
        refine ⟨1, 2 * μ, Or.inl one_ne_zero, X i0 + μ • b₁,
          add_mem (isHomogeneous_X ℂ i0) (Submodule.smul_mem _ μ hb₁_lin), ?_⟩
        rw [one_smul, hA'_eq, hB'_eq, smul_add]
        have hmul : (2 * μ) • (X i0 * b₁) = 2 * X i0 * (μ • b₁) := by
          simp only [Algebra.smul_def, map_mul, map_ofNat]; ring
        rw [hmul]
        linear_combination ha'₀_eq

end Papers.arxiv_2202_04932

end
