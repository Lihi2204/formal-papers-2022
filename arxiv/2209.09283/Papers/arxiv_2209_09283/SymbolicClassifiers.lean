module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malik Amir, Yang-Hui He, Kyu-Hwan Lee,
   Thomas Oliver, Eldar Sultanow, "Machine Learning Class Numbers of Real Quadratic Fields",
   arXiv:2209.09283v1 (v1), https://arxiv.org/abs/2209.09283, DOI:
   https://doi.org/10.1142/S2810939223500016. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09283.GenusLemmas
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.NumberTheory.LSeries.BoundaryConvergence.DirichletEulerProduct

/-!
# Prime-index feature vectors and symbolic classifiers for class numbers `1`, `2`, and `3`

This module formalizes the prime-index feature vectors and symbolic classification formulas of
Section 4.1 (`\label{ss:pi}`), Section 4.2 (`\label{sym_class_K}`), Section 5.1
(`\label{h=1vs3}`), and Section 5.3 (`\label{13sc}`) of Amir, He, Lee, Oliver, and Sultanow,
*Machine learning class numbers of real quadratic fields* (`arXiv:2209.09283v1`), under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2209.09283».primesUpTo1000`, `card_primesUpTo1000`, `primeZetaFeatureVec`,
  `primeZetaFeatureVec_mem`, `zetaCoeffQuad_eq_of_primeZetaFeatureVec_eq`,
  `detectedRamifiedPrimeCount`: the `168`-dimensional feature vector
  `v(d) = (a_p)_{p ≤ 1000} ∈ {0, 1, 2}^{168}`, recovery of composite coefficients `a_n`
  (`1 ≤ n ≤ 1000`) from `v(d)`, and the count of ramified primes detected up to `1000`
  (`\eqref{eq.vectors}`, lines 709–724, 777).
* `Papers.«arxiv-2209.09283».symbolicFeatures12`, `symbolicScore12`, `symbolicThreshold12`,
  `symbolicPredictor12`: symbolic features `(n_d, p_1, p_2, p_3)`, score `h_d^{(1,2)}`, threshold
  `t = 1.5115`, and predictor `φ(d)` for `h_d ∈ {1, 2}` (`\eqref{f3}`, `\eqref{eq.pred}`).
* `Papers.«arxiv-2209.09283».symbolicPredictor12_eq_one_of_ramifiedPrimeCount_eq_one`,
  `symbolicPredictor12_eq_two_of_three_le_ramifiedPrimeCount`,
  `symbolicScore12_two_lt_threshold_iff_interval_of_prime_lt_2309`,
  `exists_pos_four_mul_interval_iff_mod_four_eq_three_or_eq_two`,
  `symbolicPredictor12_eq_classNumberQuad_of_ramifiedPrimeCount_eq_two`,
  `symbolicPredictor12_eq_one_of_classNumberQuad_eq_one`: analytical verification of `φ(d)` for
  `n_d = 1`, `n_d ≥ 3`, and `n_d = 2` (`p_1 < 2309`, including all `D ≤ 2309²`), recovering the
  genus-theory parity dichotomies (`\eqref{eq.F3t3}`, lines 881–887).
* `Papers.«arxiv-2209.09283».partialSumZetaAt`, `partialSumZeta`, `partialSumKroneckerAt`,
  `partialSumKronecker`, `partialSumZetaAt_eq_sum_kronecker_mul_harmonic`: truncated Dirichlet
  series `S_{ζ_d}` and `S_{χ_D}` and their exact divisor-sum relation (Section 5.1, line 914).
* `Papers.«arxiv-2209.09283».symbolicScore13FirstAt`, `symbolicScore13First`,
  `symbolicThreshold13First`, `symbolicPredictor13FirstAt`, `symbolicPredictor13First`,
  `tendsto_symbolicScore13FirstAt`, `eventually_symbolicPredictor13FirstAt_eq_classNumberQuad`:
  first symbolic classifier for `h_d ∈ {1, 3}` (`\eqref{f1_1-3}`, `\eqref{eq.pred-13-1}`) and its
  exact convergence to `h_d` as `N → ∞` via the analytic class number formula.
* `Papers.«arxiv-2209.09283».symbolicScore13SecondDenom`, `symbolicScore13Second`,
  `symbolicThreshold13Second`, `symbolicPredictor13Second`, `symbolicScore13Second_pos`: second
  symbolic classifier `\tilde{h}_d^{(1,3)}` (`\eqref{f2_1-3}`, `\eqref{eq.pred-13-2}`) and strict
  positivity of its denominator and score for every square-free `d > 1`.

## Source correspondence

* `MLCN.tex`, Section 4.1 (`\label{ss:pi}`, `\eqref{eq.vectors}`,
  `\eqref{eq.LDS}`, lines 706–835), Section 4.2 (`\label{sym_class_K}`, `\eqref{f3}`,
  `\eqref{eq.pred}`, `\eqref{eq.F3t3}`, lines 838–892), Section 5.1 (`\label{h=1vs3}`, lines
  908–916), and Section 5.3 (`\label{13sc}`, `\eqref{f1_1-3}`, `\eqref{eq.pred-13-1}`,
  `\eqref{f2_1-3}`, `\eqref{eq.pred-13-2}`, lines 990–1023).

## Formalization notes

* In Section 4.2 (`\eqref{eq.F3t3}`, line 883), solving `0.17257 sin(1.5703 p_1) + 1.44008 < 1.5115`
  as `4 n - 2.2724 < p_1 < 4 n + 0.27174` (`n ∈ ℤ_{> 0}`) treats `1.5703` as `π / 2`. Because
  `π / 2 - 1.5703 ≈ 0.0004963 > 0`, the accumulated phase drift first crosses the threshold among
  primes at `p_1 = 2309 ≡ 1 (mod 4)` (`prime_2309`, `symbolicScore12_two_lt_threshold_at_2309`).
  For all primes `p_1 < 2309` — which covers every field with `n_d = 2` and `D ≤ 2309² = 5,331,481`
  (in particular the entire LMFDB completeness range `D < 2 × 10⁶`) — the equivalence holds verbatim
  (`symbolicScore12_two_lt_threshold_iff_interval_of_prime_lt_2309`).
-/

public section

open Filter TauCeti.Multiquadratic
open scoped Real Topology

namespace Papers.arxiv_2209_09283

attribute [local instance] Classical.propDecidable

/-! ### Prime-index feature vectors and detected ramified primes -/

/-- The finite set of rational primes `p ≤ 1000`. -/
def primesUpTo1000 : Finset ℕ :=
  (Finset.Icc 1 1000).filter Nat.Prime

/-- Unfolding equation for `primesUpTo1000`. -/
theorem primesUpTo1000_def : primesUpTo1000 = (Finset.Icc 1 1000).filter Nat.Prime := by rfl

@[simp] theorem mem_primesUpTo1000_iff {p : ℕ} : p ∈ primesUpTo1000 ↔ p ≤ 1000 ∧ p.Prime := by
  rw [primesUpTo1000_def, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨_, hle⟩, hp⟩ ↦ ⟨hle, hp⟩, fun ⟨hle, hp⟩ ↦ ⟨⟨hp.pos, hle⟩, hp⟩⟩

private def smallPrimes31 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def sievePrime1000 (n : ℕ) : Bool :=
  decide (2 ≤ n) && smallPrimes31.all fun p ↦ decide (p = n ∨ ¬ p ∣ n)

private lemma prime_iff_sievePrime1000 {n : ℕ} (hn : n ≤ 1000) :
    n.Prime ↔ sievePrime1000 n = true := by
  have hge2 : ∀ p ∈ smallPrimes31, 2 ≤ p := by decide
  have hmem31 : ∀ q ∈ Finset.Icc 2 31, q.Prime → q ∈ smallPrimes31 := by decide
  simp only [sievePrime1000, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun hp ↦ ⟨hp.two_le, fun p hp_in ↦ ?_⟩, fun ⟨hn2, hall⟩ ↦ ?_⟩
  · by_cases hdvd : p ∣ n
    · exact Or.inl (((Nat.dvd_prime hp).mp hdvd).resolve_left
        (by have := hge2 p hp_in; omega))
    · exact Or.inr hdvd
  · by_contra hnp
    let q := n.minFac
    have hqp : q.Prime := Nat.minFac_prime (by omega)
    have hdvd : q ∣ n := Nat.minFac_dvd n
    have hsq : q ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hq_in : q ∈ smallPrimes31 :=
      hmem31 q (Finset.mem_Icc.mpr ⟨hqp.two_le, by nlinarith⟩) hqp
    rcases hall q hq_in with hq_eq | hndvd
    · have := hqp.two_le; nlinarith
    · exact hndvd hdvd

/-- There are `168` primes less than or equal to `1000`. -/
theorem card_primesUpTo1000 : primesUpTo1000.card = 168 := by
  have hcongr : primesUpTo1000 = (Finset.Icc 1 1000).filter (fun n ↦ sievePrime1000 n = true) :=
    Finset.filter_congr fun n hn ↦ prime_iff_sievePrime1000 (Finset.mem_Icc.mp hn).2
  let P : ℕ → Prop := fun n ↦ sievePrime1000 n = true
  have hsplit : ∀ a b c : ℕ, a ≤ b → b < c →
      ((Finset.Icc a c).filter P).card =
        ((Finset.Icc a b).filter P).card + ((Finset.Icc (b + 1) c).filter P).card := by
    intro a b c hab hbc
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc]
      refine ⟨fun ⟨hx, hp⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases hxb : x ≤ b
        · exact Or.inl ⟨⟨hx.1, hxb⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, hx.2⟩, hp⟩
      · rcases h with ⟨hx, hp⟩ | ⟨hx, hp⟩ <;> exact ⟨⟨by omega, by omega⟩, hp⟩
    · rw [Finset.disjoint_left]; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hcongr, show ((Finset.Icc 1 1000).filter P).card = _ from
    hsplit 1 200 1000 (by decide) (by decide),
    hsplit 201 400 1000 (by decide) (by decide),
    hsplit 401 600 1000 (by decide) (by decide),
    hsplit 601 800 1000 (by decide) (by decide)]
  have hc₁ : ((Finset.Icc 1 200).filter P).card = 46 := by decide
  have hc₂ : ((Finset.Icc 201 400).filter P).card = 32 := by decide
  have hc₃ : ((Finset.Icc 401 600).filter P).card = 31 := by decide
  have hc₄ : ((Finset.Icc 601 800).filter P).card = 30 := by decide
  have hc₅ : ((Finset.Icc 801 1000).filter P).card = 29 := by decide
  rw [hc₁, hc₂, hc₃, hc₄, show 800 + 1 = 801 from rfl, hc₅]

/-- The `168`-dimensional prime-index Dedekind zeta feature vector
`v(d) = (a_p)_{p prime, p ≤ 1000} ∈ ℤ^{168}` ordered by increasing `p`. -/
def primeZetaFeatureVec (d : ℤ) (i : Fin 168) : ℤ :=
  zetaCoeffQuad d (primesUpTo1000.orderEmbOfFin card_primesUpTo1000 i)

/-- Evaluation formula for `primeZetaFeatureVec`. -/
@[simp] theorem primeZetaFeatureVec_apply (d : ℤ) (i : Fin 168) :
    primeZetaFeatureVec d i =
      zetaCoeffQuad d (primesUpTo1000.orderEmbOfFin card_primesUpTo1000 i) := by rfl

/-- Every coordinate of `primeZetaFeatureVec d` lies in `{0, 1, 2}`. -/
theorem primeZetaFeatureVec_mem (d : ℤ) (i : Fin 168) :
    primeZetaFeatureVec d i ∈ ({0, 1, 2} : Finset ℤ) := by
  rw [primeZetaFeatureVec_apply]
  exact zetaCoeffQuad_prime_mem d
    (mem_primesUpTo1000_iff.mp (Finset.orderEmbOfFin_mem primesUpTo1000 card_primesUpTo1000 i)).2

/-- If `v(d₁) = v(d₂)`, then all Dedekind zeta coefficients `a_n(d₁)` and `a_n(d₂)` agree for
every `n` with `1 ≤ n ≤ 1000`. -/
theorem zetaCoeffQuad_eq_of_primeZetaFeatureVec_eq {d₁ d₂ : ℤ}
    (hv : primeZetaFeatureVec d₁ = primeZetaFeatureVec d₂) {n : ℕ} (hn1 : 1 ≤ n)
    (hn1000 : n ≤ 1000) : zetaCoeffQuad d₁ n = zetaCoeffQuad d₂ n := by
  refine zetaCoeffQuad_eq_of_forall_prime_dvd_eq (by omega) fun p hp hdvd ↦ ?_
  have hp_mem : p ∈ primesUpTo1000 :=
    mem_primesUpTo1000_iff.mpr ⟨le_trans (Nat.le_of_dvd (by omega) hdvd) hn1000, hp⟩
  rw [← Finset.image_orderEmbOfFin_univ primesUpTo1000 card_primesUpTo1000] at hp_mem
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp_mem
  simpa only [primeZetaFeatureVec_apply] using congrFun hv i

/-- The number of ramified primes of `K_d` detected among primes `p ≤ 1000` via `a_p = 1`. -/
def detectedRamifiedPrimeCount (d : ℤ) : ℕ :=
  {p ∈ primesUpTo1000 | zetaCoeffQuad d p = 1}.card

/-- Unfolding equation for `detectedRamifiedPrimeCount`. -/
theorem detectedRamifiedPrimeCount_def (d : ℤ) :
    detectedRamifiedPrimeCount d = {p ∈ primesUpTo1000 | zetaCoeffQuad d p = 1}.card := by rfl

/-- For `d ≠ 0`, `detectedRamifiedPrimeCount d` equals the number of prime factors `p ≤ 1000` of
`|quadDisc d|`. -/
theorem detectedRamifiedPrimeCount_eq_card_filter_le {d : ℤ} (hd0 : d ≠ 0) :
    detectedRamifiedPrimeCount d =
      {p ∈ (quadDisc d).natAbs.primeFactors | p ≤ 1000}.card := by
  rw [detectedRamifiedPrimeCount_def]
  congr 1
  ext p
  simp only [Finset.mem_filter, mem_primesUpTo1000_iff,
    mem_primeFactors_quadDisc_iff_zetaCoeffQuad_eq_one hd0]
  tauto

/-- For `d ≠ 0`, the number of ramified primes detected up to `1000` is at most `n_d`. -/
theorem detectedRamifiedPrimeCount_le_ramifiedPrimeCount {d : ℤ} (hd0 : d ≠ 0) :
    detectedRamifiedPrimeCount d ≤ ramifiedPrimeCount d := by
  rw [detectedRamifiedPrimeCount_eq_card_filter_le hd0, ramifiedPrimeCount_def]
  exact Finset.card_filter_le _ _

/-- For `d ≠ 0`, if every prime factor of `|quadDisc d|` is at most `1000`, then all `n_d`
ramified primes are detected in `primesUpTo1000`. -/
theorem detectedRamifiedPrimeCount_eq_ramifiedPrimeCount_of_forall_le {d : ℤ} (hd0 : d ≠ 0)
    (hle : ∀ p ∈ (quadDisc d).natAbs.primeFactors, p ≤ 1000) :
    detectedRamifiedPrimeCount d = ramifiedPrimeCount d := by
  rw [detectedRamifiedPrimeCount_eq_card_filter_le hd0, ramifiedPrimeCount_def,
    Finset.filter_true_of_mem hle]

/-- For `d > 0` with `quadDisc d ≤ 1000`, `detectedRamifiedPrimeCount d = ramifiedPrimeCount d`. -/
theorem detectedRamifiedPrimeCount_eq_ramifiedPrimeCount_of_quadDisc_le {d : ℤ} (hd : 0 < d)
    (hD : quadDisc d ≤ 1000) : detectedRamifiedPrimeCount d = ramifiedPrimeCount d := by
  have hDpos := quadDisc_pos_of_pos hd
  refine detectedRamifiedPrimeCount_eq_ramifiedPrimeCount_of_forall_le hd.ne' fun p hp ↦ ?_
  have hdvd : p ≤ (quadDisc d).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hDpos.ne') (Nat.dvd_of_mem_primeFactors hp)
  omega

/-! ### Symbolic classifier for `h_d ∈ {1, 2}` -/

/-- The symbolic classification feature tuple `(n_d, p_1, p_2, p_3)` for `h_d ∈ {1, 2}`. -/
def symbolicFeatures12 (d : ℤ) : ℕ × ℕ × ℕ × ℕ :=
  (ramifiedPrimeCount d, ramifiedPrimeAt d 0, ramifiedPrimeAt d 1, ramifiedPrimeAt d 2)

/-- Unfolding equation for `symbolicFeatures12`. -/
theorem symbolicFeatures12_def (d : ℤ) :
    symbolicFeatures12 d =
      (ramifiedPrimeCount d, ramifiedPrimeAt d 0, ramifiedPrimeAt d 1, ramifiedPrimeAt d 2) := by
  rfl

/-- The symbolic score `h_d^{(1,2)} = 0.17257 sin(1.5703 p_1) + 0.72004 n_d`. -/
noncomputable def symbolicScore12 (d : ℤ) : ℝ :=
  0.17257 * Real.sin (1.5703 * (smallestRamifiedPrime d : ℝ)) +
    0.72004 * (ramifiedPrimeCount d : ℝ)

/-- Unfolding equation for `symbolicScore12`. -/
theorem symbolicScore12_def (d : ℤ) :
    symbolicScore12 d =
      0.17257 * Real.sin (1.5703 * (smallestRamifiedPrime d : ℝ)) +
        0.72004 * (ramifiedPrimeCount d : ℝ) := by rfl

/-- Decision threshold `t = 1.5115` for `symbolicScore12`. -/
def symbolicThreshold12 : ℝ := 1.5115

/-- Unfolding equation for `symbolicThreshold12`. -/
theorem symbolicThreshold12_def : symbolicThreshold12 = 1.5115 := by rfl

/-- The binary predictor `φ(d) ∈ {1, 2}` associated with `symbolicScore12`. -/
noncomputable def symbolicPredictor12 (d : ℤ) : ℕ :=
  if symbolicScore12 d < symbolicThreshold12 then 1 else 2

/-- Unfolding equation for `symbolicPredictor12`. -/
theorem symbolicPredictor12_def (d : ℤ) :
    symbolicPredictor12 d = if symbolicScore12 d < symbolicThreshold12 then 1 else 2 := by rfl

/-- When `n_d = 1`, `symbolicScore12 d < symbolicThreshold12` regardless of `p_1`. -/
theorem symbolicScore12_lt_threshold_of_ramifiedPrimeCount_eq_one {d : ℤ}
    (hr : ramifiedPrimeCount d = 1) : symbolicScore12 d < symbolicThreshold12 := by
  rw [symbolicScore12_def, symbolicThreshold12_def, hr]
  have hsin := Real.sin_le_one (1.5703 * (smallestRamifiedPrime d : ℝ))
  norm_num at hsin ⊢
  linarith

/-- When `n_d = 1`, `symbolicPredictor12 d = 1`. -/
theorem symbolicPredictor12_eq_one_of_ramifiedPrimeCount_eq_one {d : ℤ}
    (hr : ramifiedPrimeCount d = 1) : symbolicPredictor12 d = 1 := by
  rw [symbolicPredictor12_def, ite_eq_left_iff.mpr fun h ↦
    absurd (symbolicScore12_lt_threshold_of_ramifiedPrimeCount_eq_one hr) h]

/-- For square-free `d > 1` with `n_d = 1` and `h_d ≤ 2`, `symbolicPredictor12 d = h_d`. -/
theorem symbolicPredictor12_eq_classNumberQuad_of_ramifiedPrimeCount_eq_one {d : ℤ}
    (hsf : Squarefree d) (hd : 1 < d) (hr : ramifiedPrimeCount d = 1)
    (hle : classNumberQuad d ≤ 2) : symbolicPredictor12 d = classNumberQuad d := by
  rw [symbolicPredictor12_eq_one_of_ramifiedPrimeCount_eq_one hr,
    classNumberQuad_eq_one_of_ramifiedPrimeCount_eq_one_of_le_two hsf hd hr hle]

/-- When `n_d ≥ 3`, `symbolicThreshold12 ≤ symbolicScore12 d` regardless of `p_1`. -/
theorem threshold_le_symbolicScore12_of_three_le_ramifiedPrimeCount {d : ℤ}
    (hr : 3 ≤ ramifiedPrimeCount d) : symbolicThreshold12 ≤ symbolicScore12 d := by
  rw [symbolicScore12_def, symbolicThreshold12_def]
  have hsin := Real.neg_one_le_sin (1.5703 * (smallestRamifiedPrime d : ℝ))
  have hr' : (3 : ℝ) ≤ (ramifiedPrimeCount d : ℝ) := by exact_mod_cast hr
  linarith

/-- When `n_d ≥ 3`, `symbolicPredictor12 d = 2`. -/
theorem symbolicPredictor12_eq_two_of_three_le_ramifiedPrimeCount {d : ℤ}
    (hr : 3 ≤ ramifiedPrimeCount d) : symbolicPredictor12 d = 2 := by
  rw [symbolicPredictor12_def, ite_eq_right_iff.mpr fun hlt ↦
    absurd hlt (not_lt_of_ge (threshold_le_symbolicScore12_of_three_le_ramifiedPrimeCount hr))]

/-- For square-free `d > 1` with `n_d ≥ 3` and `h_d ≤ 2`, `symbolicPredictor12 d = h_d`. -/
theorem symbolicPredictor12_eq_classNumberQuad_of_three_le_ramifiedPrimeCount {d : ℤ}
    (hsf : Squarefree d) (hd : 1 < d) (hr : 3 ≤ ramifiedPrimeCount d)
    (hle : classNumberQuad d ≤ 2) : symbolicPredictor12 d = classNumberQuad d := by
  rw [symbolicPredictor12_eq_two_of_three_le_ramifiedPrimeCount hr,
    classNumberQuad_eq_two_of_three_le_ramifiedPrimeCount_of_le_two hsf hd hr hle]

private lemma sin_three_mul (u : ℝ) : Real.sin (3 * u) = 3 * Real.sin u - 4 * Real.sin u ^ 3 := by
  have hsq : Real.cos u ^ 2 = 1 - Real.sin u ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq u
  calc Real.sin (3 * u) = Real.sin ((u + u) + u) := by ring_nf
    _ = (Real.sin u * Real.cos u + Real.cos u * Real.sin u) * Real.cos u +
        (Real.cos u * Real.cos u - Real.sin u * Real.sin u) * Real.sin u := by
      rw [Real.sin_add, Real.sin_add, Real.cos_add]
    _ = 3 * Real.sin u - 4 * Real.sin u ^ 3 := by linear_combination 3 * Real.sin u * hsq

/-- For every prime `p`, the periodic interval condition `4 n - 2.2724 < p < 4 n + 0.27174` for
some integer `n > 0` holds if and only if `p ≡ 3 (mod 4)` or `p = 2`. -/
theorem exists_pos_four_mul_interval_iff_mod_four_eq_three_or_eq_two {p : ℕ} (hp : p.Prime) :
    (∃ n : ℕ, 0 < n ∧ 4 * (n : ℝ) - 2.2724 < p ∧ (p : ℝ) < 4 * (n : ℝ) + 0.27174) ↔
      (p % 4 = 3 ∨ p = 2) := by
  refine ⟨fun ⟨n, hn, hlo, hhi⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hge : 4 * n - 2 ≤ p := by
      by_contra hlt
      have hp_le : (p : ℝ) ≤ 4 * (n : ℝ) - 3 := by
        have : (p : ℤ) ≤ 4 * (n : ℤ) - 3 := by omega
        exact_mod_cast this
      linarith
    have hle : p ≤ 4 * n := by
      by_contra hgt
      have hp_ge : 4 * (n : ℝ) + 1 ≤ (p : ℝ) := by
        have : 4 * (n : ℤ) + 1 ≤ (p : ℤ) := by omega
        exact_mod_cast this
      linarith
    rcases (by omega : p = 4 * n - 2 ∨ p = 4 * n - 1 ∨ p = 4 * n) with hp2 | hp3 | hp0
    · right
      have hdvd : 2 ∣ p := ⟨2 * n - 1, by omega⟩
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdvd).symm
    · left; omega
    · exfalso
      have hdvd : 2 ∣ p := ⟨2 * n, by omega⟩
      have hp_eq2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdvd).symm
      omega
  · rcases h with hp3 | rfl
    · have hp_eq : (p : ℝ) = 4 * ((p / 4 + 1 : ℕ) : ℝ) - 1 := by
        have : (p : ℤ) = 4 * ((p / 4 + 1 : ℕ) : ℤ) - 1 := by omega
        exact_mod_cast this
      exact ⟨p / 4 + 1, by omega, by linarith, by linarith⟩
    · exact ⟨1, by decide, by norm_num, by norm_num⟩

private lemma score_two_lt_of_prime_eq_two :
    0.17257 * Real.sin (1.5703 * (2 : ℝ)) + 0.72004 * 2 < symbolicThreshold12 := by
  rw [symbolicThreshold12_def]
  have hpi_gt := Real.pi_gt_d6
  have hpi_lt := Real.pi_lt_d6
  have hsin_eq : Real.sin (1.5703 * (2 : ℝ)) = Real.sin (π - 3.1406) := by
    rw [← Real.sin_pi_sub]; ring_nf
  have hle : Real.sin (π - 3.1406) ≤ π - 3.1406 := Real.sin_le (by linarith)
  linarith

private lemma score_two_lt_of_mod_four_eq_three {p : ℕ} (hlt : p < 2309) (hp3 : p % 4 = 3) :
    0.17257 * Real.sin (1.5703 * (p : ℝ)) + 0.72004 * 2 < symbolicThreshold12 := by
  rw [symbolicThreshold12_def]
  let m : ℕ := p / 4
  have hp_eq : p = 4 * m + 3 := by omega
  have hm_le : (m : ℝ) ≤ 577 := by exact_mod_cast (show m ≤ 577 by omega)
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hpi_gt := Real.pi_gt_d6
  have hpi_lt := Real.pi_lt_d6
  let φ : ℝ := 1.5703 * (p : ℝ) - (2 * (m : ℝ) + 1) * π
  have hp_cast : (p : ℝ) = 4 * (m : ℝ) + 3 := by exact_mod_cast hp_eq
  have hsin_eq : Real.sin (1.5703 * (p : ℝ)) = -Real.sin φ := by
    have hang : 1.5703 * (p : ℝ) = (φ + π) + (m : ℝ) * (2 * π) := by dsimp [φ]; ring
    rw [hang, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi]
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi
    (by dsimp [φ]; rw [hp_cast]; nlinarith) (by dsimp [φ]; rw [hp_cast]; nlinarith)
  linarith

private lemma threshold_le_score_two_of_prime_mod_four_eq_one {p : ℕ} (hp : p.Prime)
    (hlt : p < 2309) (hp1 : p % 4 = 1) :
    symbolicThreshold12 ≤ 0.17257 * Real.sin (1.5703 * (p : ℝ)) + 0.72004 * 2 := by
  rw [symbolicThreshold12_def]
  have hne2305 : p ≠ 2305 := fun h ↦ by
    subst h; have := (Nat.dvd_prime hp).mp (⟨461, rfl⟩ : 5 ∣ 2305); omega
  have hne2301 : p ≠ 2301 := fun h ↦ by
    subst h; have := (Nat.dvd_prime hp).mp (⟨767, rfl⟩ : 3 ∣ 2301); omega
  let m : ℕ := p / 4
  have hp_eq : p = 4 * m + 1 := by omega
  have hm_le : (m : ℝ) ≤ 574 := by exact_mod_cast (show m ≤ 574 by omega)
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hpi_gt := Real.pi_gt_d6
  have hpi_lt := Real.pi_lt_d6
  let θ : ℝ := 1.5703 * (p : ℝ) - (m : ℝ) * (2 * π)
  have hp_cast : (p : ℝ) = 4 * (m : ℝ) + 1 := by exact_mod_cast hp_eq
  have hsin_eq : Real.sin (1.5703 * (p : ℝ)) = Real.sin θ := by
    have hang : 1.5703 * (p : ℝ) = θ + (m : ℝ) * (2 * π) := by dsimp [θ]; ring
    rw [hang, Real.sin_add_nat_mul_two_pi]
  have hmono : Real.sin 0.43 ≤ Real.sin θ := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith)
    (by dsimp [θ]; rw [hp_cast]; nlinarith) (by dsimp [θ]; rw [hp_cast]; nlinarith)
  have hcube := Real.sin_gt_sub_cube (x := 0.43) (by norm_num)
  rw [hsin_eq]; linarith

/-- For every prime `p < 2309`, `0.17257 sin(1.5703 p) + 0.72004 · 2 < t` holds if and only if
`p ≡ 3 (mod 4)` or `p = 2`. -/
theorem symbolicScore12_two_lt_threshold_iff_mod_four_of_prime_lt_2309 {p : ℕ} (hp : p.Prime)
    (hlt : p < 2309) :
    0.17257 * Real.sin (1.5703 * (p : ℝ)) + 0.72004 * 2 < symbolicThreshold12 ↔
      (p % 4 = 3 ∨ p = 2) := by
  refine ⟨fun hscore ↦ ?_, fun hmod ↦ ?_⟩
  · rcases hp.eq_two_or_odd with rfl | hodd
    · exact Or.inr rfl
    · rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with hp1 | hp3
      · exact absurd hscore
          (not_lt_of_ge (threshold_le_score_two_of_prime_mod_four_eq_one hp hlt hp1))
      · exact Or.inl hp3
  · rcases hmod with hp3 | rfl
    · exact score_two_lt_of_mod_four_eq_three hlt hp3
    · exact score_two_lt_of_prime_eq_two

/-- For every prime `p < 2309`, `0.17257 sin(1.5703 p) + 0.72004 · 2 < t` holds if and only if
`4 n - 2.2724 < p < 4 n + 0.27174` for some integer `n > 0`. -/
theorem symbolicScore12_two_lt_threshold_iff_interval_of_prime_lt_2309 {p : ℕ} (hp : p.Prime)
    (hlt : p < 2309) :
    0.17257 * Real.sin (1.5703 * (p : ℝ)) + 0.72004 * 2 < symbolicThreshold12 ↔
      (∃ n : ℕ, 0 < n ∧ 4 * (n : ℝ) - 2.2724 < p ∧ (p : ℝ) < 4 * (n : ℝ) + 0.27174) :=
  (symbolicScore12_two_lt_threshold_iff_mod_four_of_prime_lt_2309 hp hlt).trans
    (exists_pos_four_mul_interval_iff_mod_four_eq_three_or_eq_two hp).symm

/-- `2309` is a rational prime (`2309 ≡ 1 (mod 4)`). -/
theorem prime_2309 : Nat.Prime 2309 := by
  by_contra hnp
  let q := (2309).minFac
  have hqp : q.Prime := Nat.minFac_prime (by decide)
  have hsq : q ^ 2 ≤ 2309 := Nat.minFac_sq_le_self (by decide) hnp
  have hnone : ∀ m ∈ Finset.Icc 2 48, ¬ m ∣ 2309 := by decide
  exact hnone q (Finset.mem_Icc.mpr ⟨hqp.two_le, by nlinarith⟩) (Nat.minFac_dvd 2309)

/-- At `p = 2309` (`2309` prime, `2309 ≡ 1 (mod 4)`), accumulated phase drift causes
`0.17257 sin(1.5703 · 2309) + 0.72004 · 2 < symbolicThreshold12`, showing sharpness of the bound
`p < 2309`. -/
theorem symbolicScore12_two_lt_threshold_at_2309 :
    0.17257 * Real.sin (1.5703 * (2309 : ℝ)) + 0.72004 * 2 < symbolicThreshold12 := by
  rw [symbolicThreshold12_def]
  have hpi_gt : (3.14159265 : ℝ) < π := lt_trans (by norm_num) Real.pi_gt_d20
  have hpi_lt : π < (3.14159266 : ℝ) := lt_trans Real.pi_lt_d20 (by norm_num)
  let θ : ℝ := 1.5703 * 2309 - (577 : ℕ) * (2 * π)
  have hsin_eq : Real.sin (1.5703 * (2309 : ℝ)) = Real.sin θ := by
    have hang : 1.5703 * (2309 : ℝ) = θ + (577 : ℕ) * (2 * π) := by dsimp [θ]; ring
    rw [hang, Real.sin_add_nat_mul_two_pi]
  let u : ℝ := θ / 3
  have hu_lo : (0.14159 : ℝ) < u := by dsimp [u, θ]; linarith
  have hu_hi : u < (0.141594 : ℝ) := by dsimp [u, θ]; linarith
  have hsin_u_le : Real.sin u ≤ u := Real.sin_le (by linarith)
  have hsin_u_gt := Real.sin_gt_sub_cube (x := u) (by linarith)
  have hu3 : u ^ 3 < (0.141594 : ℝ) ^ 3 := pow_lt_pow_left₀ hu_hi (by linarith) (by decide)
  have hsin_u_lo : (0.1411 : ℝ) < Real.sin u := by linarith
  have hsin3 : (0.1411 : ℝ) ^ 3 < Real.sin u ^ 3 :=
    pow_lt_pow_left₀ hsin_u_lo (by norm_num) (by decide)
  have h3 : Real.sin θ = 3 * Real.sin u - 4 * Real.sin u ^ 3 := by
    rw [show θ = 3 * u by dsimp [u]; ring, sin_three_mul]
  rw [hsin_eq, h3]; linarith

/-- For square-free `d > 1` with `n_d = 2`, `h_d ∈ {1, 2}`, and odd smallest ramified prime
`2 < p_1 < 2309`, `symbolicPredictor12 d = h_d`. -/
theorem symbolicPredictor12_eq_classNumberQuad_of_ramifiedPrimeCount_eq_two {d : ℤ}
    (hsf : Squarefree d) (hd : 1 < d) (hr : ramifiedPrimeCount d = 2)
    (hh : classNumberQuad d ∈ ({1, 2} : Finset ℕ)) (hodd : 2 < smallestRamifiedPrime d)
    (hlt : smallestRamifiedPrime d < 2309) :
    symbolicPredictor12 d = classNumberQuad d := by
  have hp₁ := smallestRamifiedPrime_prime hd
  have hp₁_mod2 : smallestRamifiedPrime d % 2 = 1 := hp₁.eq_two_or_odd.resolve_left (by omega)
  rw [symbolicPredictor12_def, symbolicScore12_def, hr]
  have hiff := symbolicScore12_two_lt_threshold_iff_mod_four_of_prime_lt_2309 hp₁ hlt
  rcases (by omega : smallestRamifiedPrime d % 4 = 1 ∨ smallestRamifiedPrime d % 4 = 3) with
      hmod1 | hmod3
  · have hnot : ¬ (0.17257 * Real.sin (1.5703 * (smallestRamifiedPrime d : ℝ)) +
        0.72004 * (2 : ℕ) < symbolicThreshold12) := by push_cast; rw [hiff]; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
      classNumberQuad_eq_two_of_smallestRamifiedPrime_mod_four_eq_one hsf hd hr hh hmod1]
  · have hyes : 0.17257 * Real.sin (1.5703 * (smallestRamifiedPrime d : ℝ)) +
        0.72004 * (2 : ℕ) < symbolicThreshold12 := by push_cast; exact hiff.mpr (Or.inl hmod3)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hyes h,
      classNumberQuad_eq_one_of_smallestRamifiedPrime_mod_four_eq_three hsf hd hr hh hmod3]

/-- For every square-free `d > 1` with `quadDisc d ≤ 2309²` (covering the entire LMFDB
completeness range `D < 2 × 10⁶`) and `h_d = 1`, `symbolicPredictor12 d = 1` (zero false
negatives on class number `1`). -/
theorem symbolicPredictor12_eq_one_of_classNumberQuad_eq_one {d : ℤ} (hsf : Squarefree d)
    (hd : 1 < d) (hD : quadDisc d ≤ 2309 ^ 2) (hh : classNumberQuad d = 1) :
    symbolicPredictor12 d = 1 := by
  have hodd : Odd (classNumberQuad d) := hh ▸ odd_one
  rcases (odd_classNumberQuad_iff hsf hd).mp hodd with hr1 | ⟨d₁, hd₁, d₂, hd₂, hne, _, _, hmul⟩
  · exact symbolicPredictor12_eq_one_of_ramifiedPrimeCount_eq_one hr1
  · have hr2 : ramifiedPrimeCount d = 2 := by
      obtain ⟨hs, _, _⟩ := genusPrimeDiscriminants_spec hsf
      have hqd : quadDisc d = fundamentalDiscriminant d :=
        (quadDisc_def d).trans (fundamentalDiscriminant_def d).symm
      have hset : genusPrimeDiscriminants hsf = {d₁, d₂} :=
        genusPrimeDiscriminants_eq hsf (fun P hP ↦ by
          rcases Finset.mem_insert.mp hP with hPd₁ | hP2
          · exact hPd₁ ▸ hs d₁ hd₁
          · exact Finset.mem_singleton.mp hP2 ▸ hs d₂ hd₂)
          (by rw [Finset.prod_pair hne, ← hmul, hqd])
      rw [ramifiedPrimeCount_eq_card_genusPrimeDiscriminants hsf (by omega), hset,
        Finset.card_pair hne]
    have hsq := smallestRamifiedPrime_sq_lt_quadDisc (d := d) (by omega) (by omega)
    have hlt2309 : smallestRamifiedPrime d < 2309 := by
      have : (smallestRamifiedPrime d : ℤ) ^ 2 < 2309 ^ 2 := lt_of_lt_of_le hsq hD
      nlinarith
    have hp₁ := smallestRamifiedPrime_prime hd
    have hiff := symbolicScore12_two_lt_threshold_iff_mod_four_of_prime_lt_2309 hp₁ hlt2309
    have hmod : smallestRamifiedPrime d % 4 = 3 ∨ smallestRamifiedPrime d = 2 := by
      rcases hp₁.eq_two_or_odd with hp2 | hp_odd
      · exact Or.inr hp2
      · rcases (by omega : smallestRamifiedPrime d % 4 = 1 ∨ smallestRamifiedPrime d % 4 = 3) with
            hm1 | hm3
        · exfalso
          have := classNumberQuad_eq_two_of_smallestRamifiedPrime_mod_four_eq_one hsf hd hr2
            (by simp [hh]) hm1
          omega
        · exact Or.inl hm3
    rw [symbolicPredictor12_def, symbolicScore12_def, hr2]
    have hyes : 0.17257 * Real.sin (1.5703 * (smallestRamifiedPrime d : ℝ)) +
        0.72004 * (2 : ℕ) < symbolicThreshold12 := by push_cast; exact hiff.mpr hmod
    exact ite_eq_left_iff.mpr fun h ↦ absurd hyes h

/-! ### Partial sums `S_{ζ_d}` and `S_{χ_D}` and symbolic classifiers for `h_d ∈ {1, 3}` -/

/-- Truncated Dedekind zeta sum `∑_{n = 1}^N a_n / n`. -/
noncomputable def partialSumZetaAt (d : ℤ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (zetaCoeffQuad d n : ℝ) / (n : ℝ)

/-- Definitional formula for `partialSumZetaAt`. -/
theorem partialSumZetaAt_def (d : ℤ) (N : ℕ) :
    partialSumZetaAt d N = ∑ n ∈ Finset.Icc 1 N, (zetaCoeffQuad d n : ℝ) / (n : ℝ) := by rfl

/-- The `N = 1000` Dedekind zeta partial sum feature `S_{ζ_d} = ∑_{n = 1}^{1000} a_n / n`. -/
noncomputable def partialSumZeta (d : ℤ) : ℝ := partialSumZetaAt d 1000

/-- Definitional formula for `partialSumZeta`. -/
theorem partialSumZeta_def (d : ℤ) : partialSumZeta d = partialSumZetaAt d 1000 := by rfl

/-- Truncated Dirichlet `L`-series sum `∑_{n = 1}^N χ_D(n) / n`. -/
noncomputable def partialSumKroneckerAt (d : ℤ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (TauCeti.kroneckerSym (quadDisc d) n : ℝ) / (n : ℝ)

/-- Definitional formula for `partialSumKroneckerAt`. -/
theorem partialSumKroneckerAt_def (d : ℤ) (N : ℕ) :
    partialSumKroneckerAt d N =
      ∑ n ∈ Finset.Icc 1 N, (TauCeti.kroneckerSym (quadDisc d) n : ℝ) / (n : ℝ) := by rfl

/-- The `N = 1000` Dirichlet `L`-series partial sum feature `S_{χ_D} = ∑_{n = 1}^{1000} χ_D(n) / n`.
-/
noncomputable def partialSumKronecker (d : ℤ) : ℝ := partialSumKroneckerAt d 1000

/-- Definitional formula for `partialSumKronecker`. -/
theorem partialSumKronecker_def (d : ℤ) :
    partialSumKronecker d = partialSumKroneckerAt d 1000 := by rfl

/-- Exact finite Dirichlet convolution identity relating `partialSumZetaAt d N` to weighted
harmonic sums of `χ_D(m) / m`. -/
theorem partialSumZetaAt_eq_sum_kronecker_mul_harmonic (d : ℤ) (N : ℕ) :
    partialSumZetaAt d N =
      ∑ m ∈ Finset.Icc 1 N,
        ((TauCeti.kroneckerSym (quadDisc d) m : ℝ) / (m : ℝ)) *
          ∑ k ∈ Finset.Icc 1 (N / m), (1 / (k : ℝ)) := by
  rw [partialSumZetaAt_def]
  have hlhs : (∑ n ∈ Finset.Icc 1 N, (zetaCoeffQuad d n : ℝ) / (n : ℝ)) =
      ∑ x ∈ (Finset.Icc 1 N).sigma (fun n ↦ n.divisors),
        (TauCeti.kroneckerSym (quadDisc d) x.2 : ℝ) / (x.1 : ℝ) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [zetaCoeffQuad_def, Int.cast_sum, Finset.sum_div]
  have hrhs : (∑ m ∈ Finset.Icc 1 N,
      ((TauCeti.kroneckerSym (quadDisc d) m : ℝ) / (m : ℝ)) *
        ∑ k ∈ Finset.Icc 1 (N / m), (1 / (k : ℝ))) =
      ∑ y ∈ (Finset.Icc 1 N).sigma (fun m ↦ Finset.Icc 1 (N / m)),
        ((TauCeti.kroneckerSym (quadDisc d) y.1 : ℝ) / (y.1 : ℝ)) * (1 / (y.2 : ℝ)) := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum _ _ _
  rw [hlhs, hrhs]; symm
  refine Finset.sum_nbij (fun y ↦ ⟨y.1 * y.2, y.1⟩) ?_ ?_ ?_ ?_
  · intro ⟨m, k⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hy ⊢
    have hkm : k * m ≤ N := (Nat.le_div_iff_mul_le hy.1.1).mp hy.2.2
    exact ⟨⟨by nlinarith, by linarith⟩, ⟨k, rfl⟩, mul_ne_zero (by omega) (by omega)⟩
  · intro ⟨m₁, k₁⟩ h₁ ⟨m₂, k₂⟩ _ heq
    simp only [Sigma.mk.inj_iff] at heq
    rcases heq with ⟨hmul, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at h₁
    exact Sigma.ext rfl (heq_of_eq (Nat.eq_of_mul_eq_mul_left h₁.1.1 hmul))
  · intro ⟨n, m⟩ hx
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx
    obtain ⟨⟨hn1, hnN⟩, ⟨k, rfl⟩, _⟩ := hx
    have hm1 : 1 ≤ m := by by_contra hm0; simp [show m = 0 by omega] at hn1
    have hk1 : 1 ≤ k := by by_contra hk0; simp [show k = 0 by omega] at hn1
    refine ⟨⟨m, k⟩, ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc]
    exact ⟨⟨hm1, by nlinarith⟩, ⟨hk1, (Nat.le_div_iff_mul_le hm1).mpr (by linarith)⟩⟩
  · intro ⟨m, k⟩ _; push_cast; ring

/-- First symbolic score `(1 / 2) √D S_{χ_D}(N) / R_d` at truncation length `N`. -/
noncomputable def symbolicScore13FirstAt (d : ℤ) (N : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (Real.sqrt (quadDisc d : ℝ) * partialSumKroneckerAt d N / regulatorQuad d)

/-- Definitional formula for `symbolicScore13FirstAt`. -/
theorem symbolicScore13FirstAt_def (d : ℤ) (N : ℕ) :
    symbolicScore13FirstAt d N =
      (1 / 2 : ℝ) *
        (Real.sqrt (quadDisc d : ℝ) * partialSumKroneckerAt d N / regulatorQuad d) := by rfl

/-- First symbolic score `h_d^{(1,3)} = (1 / 2) √D S_{χ_D} / R_d` (`N = 1000`). -/
noncomputable def symbolicScore13First (d : ℤ) : ℝ := symbolicScore13FirstAt d 1000

/-- Definitional formula for `symbolicScore13First`. -/
theorem symbolicScore13First_def (d : ℤ) :
    symbolicScore13First d =
      (1 / 2 : ℝ) * (Real.sqrt (quadDisc d : ℝ) * partialSumKronecker d / regulatorQuad d) := by
  rfl

/-- Decision threshold `t = 1.963` for `symbolicScore13First`. -/
def symbolicThreshold13First : ℝ := 1.963

/-- Definitional value of `symbolicThreshold13First`. -/
theorem symbolicThreshold13First_def : symbolicThreshold13First = 1.963 := by rfl

/-- Predictor `φ(d) ∈ {1, 3}` for `symbolicScore13FirstAt d N`. -/
noncomputable def symbolicPredictor13FirstAt (d : ℤ) (N : ℕ) : ℕ :=
  if symbolicScore13FirstAt d N < symbolicThreshold13First then 1 else 3

/-- Definitional formula for `symbolicPredictor13FirstAt`. -/
theorem symbolicPredictor13FirstAt_def (d : ℤ) (N : ℕ) :
    symbolicPredictor13FirstAt d N =
      if symbolicScore13FirstAt d N < symbolicThreshold13First then 1 else 3 := by rfl

/-- First symbolic predictor `φ(d) ∈ {1, 3}` at `N = 1000`. -/
noncomputable def symbolicPredictor13First (d : ℤ) : ℕ := symbolicPredictor13FirstAt d 1000

/-- Definitional formula for `symbolicPredictor13First`. -/
theorem symbolicPredictor13First_def (d : ℤ) :
    symbolicPredictor13First d =
      if symbolicScore13First d < symbolicThreshold13First then 1 else 3 := by rfl

/-- For square-free `d > 1`, `partialSumKroneckerAt d N` converges to `2 R_d h_d / √D` as
`N → ∞`. -/
theorem tendsto_partialSumKroneckerAt {d : ℤ} (hsf : Squarefree d) (hd : 1 < d) :
    Tendsto (partialSumKroneckerAt d) atTop
      (𝓝 (2 * regulatorQuad d * (classNumberQuad d : ℝ) / Real.sqrt (quadDisc d : ℝ))) := by
  have hD := isFundamentalDiscr_quadDisc hsf
  have : NeZero (quadDisc d).natAbs := ⟨Int.natAbs_ne_zero.mpr hD.ne_zero⟩
  let χ₀ : DirichletCharacter ℤ (quadDisc d).natAbs := fundamentalDiscriminantChar (quadDisc d) hD
  let χ : DirichletCharacter ℂ (quadDisc d).natAbs := χ₀.ringHomComp (Int.castRingHom ℂ)
  have hχ_ne : χ ≠ 1 := by
    have hD_ne1 : quadDisc d ≠ 1 := by rw [quadDisc_def]; split_ifs <;> omega
    have hχ₀_ne := fundamentalDiscriminantChar_ne_one hD hD_ne1
    intro hχ1; apply hχ₀_ne; ext x
    have hx : χ x = 1 := by simp [hχ1]
    exact Int.cast_injective (α := ℂ) (by simpa [χ] using hx)
  have htend := DirichletCharacter.tendsto_sum_Icc_div_LFunction_one χ hχ_ne
  rw [LFunction_quadField_one_eq hsf hd] at htend
  have hsum_eq : ∀ N : ℕ, (∑ n ∈ Finset.Icc 1 N, χ n / (n : ℂ)) =
      ((partialSumKroneckerAt d N : ℝ) : ℂ) := fun N ↦ by
    rw [partialSumKroneckerAt_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hval : χ n = (TauCeti.kroneckerSym (quadDisc d) n : ℂ) := by
      change ((χ₀ n : ℤ) : ℂ) = _
      rw [← Int.cast_natCast n, fundamentalDiscriminantChar_intCast]
    rw [hval, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast]
  simp_rw [hsum_eq] at htend
  simpa only [Function.comp_def, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp htend

/-- As the truncation length `N → ∞`, `symbolicScore13FirstAt d N` converges to the exact class
number `h_d` for every square-free `d > 1`. -/
theorem tendsto_symbolicScore13FirstAt {d : ℤ} (hsf : Squarefree d) (hd : 1 < d) :
    Tendsto (symbolicScore13FirstAt d) atTop (𝓝 (classNumberQuad d : ℝ)) := by
  have hsqrt : (Real.sqrt (quadDisc d : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast quadDisc_pos_of_pos (by omega))).ne'
  have hreg : regulatorQuad d ≠ 0 := (regulatorQuad_pos hsf (by omega)).ne'
  have hlim : (1 / 2 : ℝ) * (Real.sqrt (quadDisc d : ℝ) *
      (2 * regulatorQuad d * (classNumberQuad d : ℝ) / Real.sqrt (quadDisc d : ℝ)) /
        regulatorQuad d) = (classNumberQuad d : ℝ) := by field_simp
  rw [← hlim]
  exact (((tendsto_const_nhds.mul (tendsto_partialSumKroneckerAt hsf hd)).div_const _).const_mul
    (1 / 2 : ℝ))

/-- For every square-free `d > 1` with `h_d ∈ {1, 3}`, `symbolicPredictor13FirstAt d N` equals
`h_d` for all sufficiently large truncation cutoffs `N`. -/
theorem eventually_symbolicPredictor13FirstAt_eq_classNumberQuad {d : ℤ} (hsf : Squarefree d)
    (hd : 1 < d) (hh : classNumberQuad d ∈ ({1, 3} : Finset ℕ)) :
    ∀ᶠ N in atTop, symbolicPredictor13FirstAt d N = classNumberQuad d := by
  have htend := tendsto_symbolicScore13FirstAt hsf hd
  rcases Finset.mem_insert.mp hh with hh1 | hh3
  · rw [hh1] at htend ⊢
    have hlt1 : ((1 : ℕ) : ℝ) < symbolicThreshold13First := by
      rw [symbolicThreshold13First_def]; norm_num
    filter_upwards [htend.eventually (Iio_mem_nhds hlt1)] with N hN
    rw [symbolicPredictor13FirstAt_def, ite_eq_left_iff.mpr fun h ↦ absurd hN h]
  · rw [Finset.mem_singleton.mp hh3] at htend ⊢
    have hgt3 : symbolicThreshold13First < ((3 : ℕ) : ℝ) := by
      rw [symbolicThreshold13First_def]; norm_num
    filter_upwards [htend.eventually (Ioi_mem_nhds hgt3)] with N hN
    rw [symbolicPredictor13FirstAt_def,
      ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hN.le)]

/-- Denominator `R_d exp(-0.5468 a_2 - 0.2718 a_3) cos(sin(-0.2556 a_3)) cos(-0.1962 a_5)
cos⁴(-0.1952 a_5)` of the second symbolic score for `h_d ∈ {1, 3}`. -/
noncomputable def symbolicScore13SecondDenom (d : ℤ) : ℝ :=
  regulatorQuad d *
    Real.exp (-0.5468 * (zetaCoeffQuad d 2 : ℝ) - 0.2718 * (zetaCoeffQuad d 3 : ℝ)) *
    Real.cos (Real.sin (-0.2556 * (zetaCoeffQuad d 3 : ℝ))) *
    Real.cos (-0.1962 * (zetaCoeffQuad d 5 : ℝ)) *
    Real.cos (-0.1952 * (zetaCoeffQuad d 5 : ℝ)) ^ 4

/-- Unfolding equation for `symbolicScore13SecondDenom`. -/
theorem symbolicScore13SecondDenom_def (d : ℤ) :
    symbolicScore13SecondDenom d =
      regulatorQuad d *
        Real.exp (-0.5468 * (zetaCoeffQuad d 2 : ℝ) - 0.2718 * (zetaCoeffQuad d 3 : ℝ)) *
        Real.cos (Real.sin (-0.2556 * (zetaCoeffQuad d 3 : ℝ))) *
        Real.cos (-0.1962 * (zetaCoeffQuad d 5 : ℝ)) *
        Real.cos (-0.1952 * (zetaCoeffQuad d 5 : ℝ)) ^ 4 := by rfl

/-- Second symbolic score `\tilde{h}_d^{(1,3)} = 1.8858 √D / symbolicScore13SecondDenom d`. -/
noncomputable def symbolicScore13Second (d : ℤ) : ℝ :=
  1.8858 * Real.sqrt (quadDisc d : ℝ) / symbolicScore13SecondDenom d

/-- Unfolding equation for `symbolicScore13Second`. -/
theorem symbolicScore13Second_def (d : ℤ) :
    symbolicScore13Second d =
      1.8858 * Real.sqrt (quadDisc d : ℝ) / symbolicScore13SecondDenom d := by rfl

/-- Decision threshold `t = 15.97` for `symbolicScore13Second`. -/
def symbolicThreshold13Second : ℝ := 15.97

/-- Unfolding equation for `symbolicThreshold13Second`. -/
theorem symbolicThreshold13Second_def : symbolicThreshold13Second = 15.97 := by rfl

/-- Second symbolic predictor `φ(d) ∈ {1, 3}` associated with `symbolicScore13Second`. -/
noncomputable def symbolicPredictor13Second (d : ℤ) : ℕ :=
  if symbolicScore13Second d < symbolicThreshold13Second then 1 else 3

/-- Unfolding equation for `symbolicPredictor13Second`. -/
theorem symbolicPredictor13Second_def (d : ℤ) :
    symbolicPredictor13Second d =
      if symbolicScore13Second d < symbolicThreshold13Second then 1 else 3 := by rfl

private lemma zetaCoeffQuad_prime_bounds (d : ℤ) {p : ℕ} (hp : p.Prime) :
    (0 : ℝ) ≤ (zetaCoeffQuad d p : ℝ) ∧ (zetaCoeffQuad d p : ℝ) ≤ 2 := by
  have hmem := zetaCoeffQuad_prime_mem d hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  exact ⟨by exact_mod_cast (show 0 ≤ zetaCoeffQuad d p by omega),
    by exact_mod_cast (show zetaCoeffQuad d p ≤ 2 by omega)⟩

/-- For every square-free `d > 1`, `symbolicScore13SecondDenom d` is strictly positive (in
particular nonzero). -/
theorem symbolicScore13SecondDenom_pos {d : ℤ} (hsf : Squarefree d) (hd : 1 < d) :
    0 < symbolicScore13SecondDenom d := by
  rw [symbolicScore13SecondDenom_def]
  have hreg := regulatorQuad_pos hsf (by omega)
  have hexp := Real.exp_pos (-0.5468 * (zetaCoeffQuad d 2 : ℝ) - 0.2718 * (zetaCoeffQuad d 3 : ℝ))
  have hpi := Real.pi_gt_d2
  obtain ⟨ha3_lo, ha3_hi⟩ := zetaCoeffQuad_prime_bounds d (by decide : Nat.Prime 3)
  obtain ⟨ha5_lo, ha5_hi⟩ := zetaCoeffQuad_prime_bounds d (by decide : Nat.Prime 5)
  have hsin_abs : |Real.sin (-0.2556 * (zetaCoeffQuad d 3 : ℝ))| ≤ 0.5112 :=
    le_trans Real.abs_sin_le_abs (abs_le.mpr ⟨by linarith, by linarith⟩)
  obtain ⟨hsin_lo, hsin_hi⟩ := abs_le.mp hsin_abs
  have hcos1 : 0 < Real.cos (Real.sin (-0.2556 * (zetaCoeffQuad d 3 : ℝ))) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos2 : 0 < Real.cos (-0.1962 * (zetaCoeffQuad d 5 : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos3 : 0 < Real.cos (-0.1952 * (zetaCoeffQuad d 5 : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  positivity

/-- For every square-free `d > 1`, `symbolicScore13Second d > 0`. -/
theorem symbolicScore13Second_pos {d : ℤ} (hsf : Squarefree d) (hd : 1 < d) :
    0 < symbolicScore13Second d := by
  rw [symbolicScore13Second_def]
  have hD : 0 < Real.sqrt (quadDisc d : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast quadDisc_pos_of_pos (by omega))
  have hden := symbolicScore13SecondDenom_pos hsf hd
  positivity

end Papers.arxiv_2209_09283
