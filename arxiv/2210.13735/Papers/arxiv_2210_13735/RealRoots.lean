module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Angelo, Max Wenqiang Xu, "A
   polynomial with a root mod $p$ for every $p$ has a real root", arXiv:2210.13735,
   https://arxiv.org/abs/2210.13735. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Chebotarev.Polynomial.Defs
public import Papers.arxiv_2210_13735.FrobeniusRoots
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.NaturalDensity
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import TauCeti.Algebra.Group.ConjFinite
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Basic
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.FrobeniusPrimeCount
import TauCeti.NumberTheory.NumberField.ComplexConjugation.Basic
import TauCeti.RingTheory.Polynomial.Factors

/-!
# Polynomials with Modular Roots Modulo Large Primes Have Real Roots

This module formalizes the main real-root existence theorem for rational polynomials, Lenstra's
irreducible-polynomial theorem, the $k$-roots strengthening (both for distinct roots and with
multiplicity), and the Chebotarev modular-root density theorems and sharp boundary analysis, in
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2210.13735».exists_fixed_root_of_eventually_hasRootMod`: if $f \in \mathbb{Q}[X]$
  is nonzero and has a root modulo $p$ for all sufficiently large primes $p$, then every
  automorphism $\sigma \in \mathrm{Gal}(f.\mathrm{SplittingField}/\mathbb{Q})$ fixes a root of $f$.
* `Papers.«arxiv-2210.13735».exists_real_root_of_eventually_hasRootMod`,
  `Papers.«arxiv-2210.13735».exists_real_aeval_eq_zero_of_eventually_hasRootMod`,
  `Papers.«arxiv-2210.13735».exists_real_root_of_forall_prime_hasRootMod`: any polynomial
  $f \in \mathbb{Q}[X]$ with a root modulo $p$ for every large prime $p$ has a real root.
* `Papers.«arxiv-2210.13735».exists_rat_root_and_natDegree_eq_one_of_irreducible` and
  `Papers.«arxiv-2210.13735».exists_rat_root_and_natDegree_eq_one_of_irreducible_forall_prime`:
  Lenstra's theorem that an irreducible rational polynomial with a root modulo every large prime is
  linear and has a rational root.
* `Papers.«arxiv-2210.13735».exists_finset_real_roots_of_eventually_le_modRootCount`,
  `Papers.«arxiv-2210.13735».le_ncard_real_rootSet_of_eventually_le_modRootCount`, and
  `Papers.«arxiv-2210.13735».le_card_real_roots_of_eventually_le_modRootMultCount`: the $k$-roots
  strengthening for both distinct roots and roots counted with multiplicity, together with
  all-primes specializations.
* `Papers.«arxiv-2210.13735».modRootPrimeSetRat` and
  `Papers.«arxiv-2210.13735».galFixedRootDensity`: prime-ideal root set for $f \in \mathbb{Q}[X]$
  and the proportion of Galois automorphisms fixing a root, with exact natural and Dirichlet
  density theorems `hasNaturalDensity_modRootPrimeSetRat` and
  `hasDirichletDensity_modRootPrimeSetRat`.
* `Papers.«arxiv-2210.13735».exists_real_root_of_hasNaturalDensity_gt`,
  `Papers.«arxiv-2210.13735».exists_real_root_of_hasDirichletDensity_gt`, and
  `Papers.«arxiv-2210.13735».hasDensity_compl_modRootPrimeSetRat_of_forall_real_not_isRoot`:
  the strict `>` density criterion for a real root and the contrapositive $\ge 1 / |\mathrm{Gal}|$
  density bound for failing primes.
* `Papers.«arxiv-2210.13735».densityRemarkCounterexamplePoly` and
  `Papers.«arxiv-2210.13735».counterexample_density_remark_ge`: counterexample $X^2 + 1$ showing
  that density $\ge 1 - 1 / |\mathrm{Gal}|$ does not suffice at equality.
* `Papers.«arxiv-2210.13735».witness_exists_rat_root_of_irreducible` and
  `Papers.«arxiv-2210.13735».witness_exists_real_root_of_hasDensity_gt`: non-degenerate
  joint-hypothesis witnesses for the irreducible and strict-density real-root theorems.

## Source correspondence

* Irreducible polynomial remark (`arXiv:2210.13735v2`, Section 1): formalized as
  `exists_rat_root_and_natDegree_eq_one_of_irreducible` and
  `exists_rat_root_and_natDegree_eq_one_of_irreducible_forall_prime`.
* Theorem 1.1 and intermediate Galois fixed-root claim (`arXiv:2210.13735v2`, Sections 1 and 3):
  formalized as `exists_fixed_root_of_eventually_hasRootMod`,
  `exists_real_root_of_eventually_hasRootMod`, `exists_real_aeval_eq_zero_of_eventually_hasRootMod`,
  and `exists_real_root_of_forall_prime_hasRootMod`.
* Theorem 3.1 ($k$-roots generalization, `arXiv:2210.13735v2`, Section 3): formalized as
  `exists_finset_real_roots_of_eventually_le_modRootCount`,
  `le_ncard_real_rootSet_of_eventually_le_modRootCount`, and
  `le_card_real_roots_of_eventually_le_modRootMultCount`.
* Density remarks (`arXiv:2210.13735v2`, Section 3): formalized as
  `hasNaturalDensity_modRootPrimeSetRat`, `hasDirichletDensity_modRootPrimeSetRat`,
  `exists_real_root_of_hasNaturalDensity_gt`, `exists_real_root_of_hasDirichletDensity_gt`, and
  `hasDensity_compl_modRootPrimeSetRat_of_forall_real_not_isRoot`.

## Formalization notes

* In `arXiv:2210.13735v2`, Section 3, the density remark following Theorem 3.1 states that a real
  root is guaranteed whenever $f$ has a root modulo $p$ for a proportion strictly greater than
  $1 - \frac{1}{|\mathrm{Aut}(K/\mathbb{Q})|}$ of primes
  (`exists_real_root_of_hasNaturalDensity_gt`, `exists_real_root_of_hasDirichletDensity_gt`). As a
  sharpness witness showing that equality does not suffice, for $f(X) = X^2 + 1 \in \mathbb{Q}[X]$,
  $|\mathrm{Gal}(K/\mathbb{Q})| = 2$ and the set of primes modulo which $f$ has a root has exact
  natural and Dirichlet density $\frac{1}{2} = 1 - \frac{1}{2}$, while $f$ has no real root
  (`counterexample_density_remark_ge`). The contrapositive remark in Section 3 that a
  real-root-free polynomial fails to have a modular root on a proportion of at least
  $\frac{1}{|\mathrm{Aut}(K/\mathbb{Q})|}$ of primes is formalized in
  `hasDensity_compl_modRootPrimeSetRat_of_forall_real_not_isRoot`.
-/

public section

namespace Papers.arxiv_2210_13735

open Polynomial Filter
open scoped NumberField symmDiff
open IsDedekindDomain (HeightOneSpectrum)

/-! ### 1. Radical companion, irreducible factorization, and complex conjugation helpers -/

/-- Every polynomial over $\mathbb{Q}$ has a Galois splitting field over $\mathbb{Q}$. -/
private instance instIsGaloisSplittingFieldRat (f : Polynomial ℚ) :
    IsGalois ℚ f.SplittingField := ⟨⟩

private noncomputable def factorFinset (f : Polynomial ℚ) : Finset (Polynomial ℚ) :=
  (UniqueFactorizationMonoid.normalizedFactors f).toFinset

private noncomputable def factorMult (f q : Polynomial ℚ) : ℕ :=
  (UniqueFactorizationMonoid.normalizedFactors f).count q

private noncomputable def radPoly (f : Polynomial ℚ) : Polynomial ℚ :=
  ∏ q ∈ factorFinset f, q

private lemma mem_factorFinset_iff {f q : Polynomial ℚ} (hf0 : f ≠ 0) :
    q ∈ factorFinset f ↔ Irreducible q ∧ q.Monic ∧ q ∣ f := by
  rw [factorFinset, Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hf0]

private lemma factorMult_pos {f q : Polynomial ℚ} (hq : q ∈ factorFinset f) :
    0 < factorMult f q :=
  Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hq)

private lemma eq_C_leadingCoeff_mul_prod_factorFinset {f : Polynomial ℚ} (hf0 : f ≠ 0) :
    f = C f.leadingCoeff * ∏ q ∈ factorFinset f, q ^ factorMult f q := by
  set M := UniqueFactorizationMonoid.normalizedFactors f
  have hM_monic : M.prod.Monic := by
    simpa using monic_multiset_prod_of_monic M id fun q hq ↦
      ((Polynomial.mem_normalizedFactors_iff hf0).mp hq).2.1
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  have hnorm_monic : (C f.leadingCoeff⁻¹ * f).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
  have hassoc : Associated M.prod (C f.leadingCoeff⁻¹ * f) :=
    (UniqueFactorizationMonoid.prod_normalizedFactors hf0).trans
      (associated_unit_mul_left f (C f.leadingCoeff⁻¹) (isUnit_C.mpr (inv_ne_zero hlc).isUnit)).symm
  have hprod_eq : M.prod = C f.leadingCoeff⁻¹ * f :=
    eq_of_monic_of_associated hM_monic hnorm_monic hassoc
  have hf_eq : f = C f.leadingCoeff * M.prod := by
    rw [hprod_eq, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc, C_1, one_mul]
  exact hf_eq.trans (congrArg (C f.leadingCoeff * ·) (Finset.prod_multiset_count M))

private lemma radPoly_monic_and_separable {f : Polynomial ℚ} (hf0 : f ≠ 0) :
    (radPoly f).Monic ∧ (radPoly f).Separable := by
  set s := (UniqueFactorizationMonoid.normalizedFactors f).toFinset.val
  have hprod : radPoly f = s.prod := by
    rw [radPoly, Finset.prod_eq_multiset_prod, Multiset.map_id']; rfl
  obtain ⟨hmon, hsq, -⟩ := Polynomial.monic_squarefree_normalizedFactors_prod (s := s)
    (fun q hq ↦ ((Polynomial.mem_normalizedFactors_iff hf0).mp
      (Multiset.mem_toFinset.mp hq)).2.1)
    (fun q hq ↦ ((Polynomial.mem_normalizedFactors_iff hf0).mp
      (Multiset.mem_toFinset.mp hq)).1)
    (UniqueFactorizationMonoid.normalizedFactors f).toFinset.nodup
  exact ⟨hprod ▸ hmon, hprod ▸ PerfectField.separable_iff_squarefree.mpr hsq⟩

private lemma radPoly_dvd {f : Polynomial ℚ} (hf0 : f ≠ 0) : radPoly f ∣ f := by
  have hdvd_prod : (∏ q ∈ factorFinset f, q) ∣ ∏ q ∈ factorFinset f, q ^ factorMult f q :=
    Finset.prod_dvd_prod_of_dvd _ _ fun q hq ↦ dvd_pow_self q (factorMult_pos hq).ne'
  exact hdvd_prod.trans ⟨C f.leadingCoeff, by
    rw [mul_comm, ← eq_C_leadingCoeff_mul_prod_factorFinset hf0]⟩

private lemma radPoly_splits_of_splits {f : Polynomial ℚ} (hf0 : f ≠ 0) {E : Type*} [Field E]
    [Algebra ℚ E] (hsplit : (f.map (algebraMap ℚ E)).Splits) :
    ((radPoly f).map (algebraMap ℚ E)).Splits :=
  hsplit.of_dvd (Polynomial.map_ne_zero hf0)
    (Polynomial.map_dvd (algebraMap ℚ E) (radPoly_dvd hf0))

private lemma radPoly_rootSet_eq {f : Polynomial ℚ} (hf0 : f ≠ 0) (E : Type*) [Field E]
    [Algebra ℚ E] : (radPoly f).rootSet E = f.rootSet E := by
  have hg0 : radPoly f ≠ 0 := (radPoly_monic_and_separable hf0).1.ne_zero
  have hlc : algebraMap ℚ E f.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff (algebraMap ℚ E) (algebraMap ℚ E).injective).mpr
      (leadingCoeff_ne_zero.mpr hf0)
  ext x
  rw [mem_rootSet_of_ne hg0, mem_rootSet_of_ne hf0]
  conv_rhs => rw [eq_C_leadingCoeff_mul_prod_factorFinset hf0]
  rw [radPoly, map_mul, aeval_C, map_prod, map_prod, mul_eq_zero, or_iff_right hlc,
    Finset.prod_eq_zero_iff, Finset.prod_eq_zero_iff]
  exact exists_congr fun q ↦ and_congr_right fun hq ↦ by
    rw [map_pow, pow_eq_zero_iff (factorMult_pos hq).ne']

private lemma eventually_good_finset (S : Finset (Polynomial ℚ))
    (hS : ∀ q ∈ S, Irreducible q ∧ q.Monic) :
    ∀ᶠ p : ℕ in atTop, ∀ q ∈ S, p.Prime →
      IsPIntegral q p ∧ ¬ (p : ℤ) ∣ q.leadingCoeff.num ∧ (modPPoly q p).Separable := by
  classical
  induction S using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ q hq ↦ (Finset.notMem_empty q hq).elim
  | insert a s ha ih =>
    obtain ⟨ha_irr, ha_mon⟩ := hS a (Finset.mem_insert_self a s)
    filter_upwards [eventually_good_prime_of_separable ha_mon.ne_zero ha_irr.separable,
      ih fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)] with p hap hsp q hq hp
    rcases Finset.mem_insert.mp hq with rfl | hqs
    · exact hap hp
    · exact hsp q hqs hp

private lemma eventually_good_factors {f : Polynomial ℚ} (hf0 : f ≠ 0) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      IsPIntegral f p ∧ ¬ (p : ℤ) ∣ f.leadingCoeff.num ∧
      IsPIntegral (radPoly f) p ∧ ¬ (p : ℤ) ∣ (radPoly f).leadingCoeff.num ∧
      (modPPoly (radPoly f) p).Separable ∧
      ∀ q ∈ factorFinset f,
        IsPIntegral q p ∧ ¬ (p : ℤ) ∣ q.leadingCoeff.num ∧ (modPPoly q p).Separable := by
  obtain ⟨hg_mon, hg_sep⟩ := radPoly_monic_and_separable hf0
  have hlc0 : f.leadingCoeff.num ≠ 0 := Rat.num_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf0)
  have hev_lc : ∀ᶠ p : ℕ in atTop, f.leadingCoeff.num.natAbs < p :=
    eventually_atTop.mpr ⟨f.leadingCoeff.num.natAbs + 1, fun _ hp ↦ by omega⟩
  have hev_fac := eventually_good_finset (factorFinset f) fun q hq ↦ by
    obtain ⟨hq_irr, hq_mon, -⟩ := (mem_factorFinset_iff hf0).mp hq
    exact ⟨hq_irr, hq_mon⟩
  filter_upwards [eventually_isPIntegral f, hev_lc,
    eventually_good_prime_of_separable hg_mon.ne_zero hg_sep, hev_fac]
    with p hf_int hlc_lt hg_good hfac_good hp
  have hlc_ndvd : ¬ (p : ℤ) ∣ f.leadingCoeff.num := fun hdvd ↦
    absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hlc0) (Int.ofNat_dvd_left.mp hdvd)) (by omega)
  obtain ⟨hg_int, hg_lc, hg_sep_mod⟩ := hg_good hp
  exact ⟨hf_int hp, hlc_ndvd, hg_int, hg_lc, hg_sep_mod, fun q hq ↦ hfac_good q hq hp⟩

private lemma modPPoly_pow {q : Polynomial ℚ} {p : ℕ} (hp : p.Prime) (hq : IsPIntegral q p)
    (n : ℕ) : modPPoly (q ^ n) p = (modPPoly q p) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, modPPoly_mul hp (isPIntegral_pow hp hq n) hq, ih, pow_succ]

private lemma modPPoly_factorization {f : Polynomial ℚ} (hf0 : f ≠ 0) {p : ℕ} (hp : p.Prime)
    (hf_int : IsPIntegral f p) (hfac_int : ∀ q ∈ factorFinset f, IsPIntegral q p) :
    modPPoly f p =
      C (modPRat p f.leadingCoeff) *
        ∏ q ∈ factorFinset f, (modPPoly q p) ^ factorMult f q := by
  have hlc_int : IsPIntegral (C f.leadingCoeff) p :=
    isPIntegral_C hp.ne_one (hf_int f.natDegree)
  have hpow_int : ∀ q ∈ factorFinset f, IsPIntegral (q ^ factorMult f q) p :=
    fun q hq ↦ isPIntegral_pow hp (hfac_int q hq) (factorMult f q)
  conv_lhs => rw [eq_C_leadingCoeff_mul_prod_factorFinset hf0]
  rw [modPPoly_mul hp hlc_int (isPIntegral_prod _ _ hp hpow_int), modPPoly_C,
    modPPoly_prod _ _ hp hpow_int]
  congr 1
  exact Finset.prod_congr rfl fun q hq ↦ modPPoly_pow hp (hfac_int q hq) (factorMult f q)

private lemma eventually_modRootCount_and_hasRootMod_radPoly {f : Polynomial ℚ} (hf0 : f ≠ 0) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      (modRootCount f p = modRootCount (radPoly f) p ∧
        (HasRootMod f p ↔ HasRootMod (radPoly f) p)) := by
  filter_upwards [eventually_good_factors hf0] with p hp_good hp
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨hf_int, hlc_ndvd, hg_int, -, -, hfac⟩ := hp_good hp
  have hfac_int : ∀ q ∈ factorFinset f, IsPIntegral q p := fun q hq ↦ (hfac q hq).1
  have hc_ne : modPRat p f.leadingCoeff ≠ 0 :=
    mt (modPRat_eq_zero_iff hp (hf_int f.natDegree)).mp hlc_ndvd
  have hmod_f := modPPoly_factorization hf0 hp hf_int hfac_int
  have hmod_g : modPPoly (radPoly f) p = ∏ q ∈ factorFinset f, modPPoly q p :=
    modPPoly_prod _ _ hp hfac_int
  have hset_eq : {x : ZMod p | (modPPoly f p).IsRoot x} =
      {x : ZMod p | (modPPoly (radPoly f) p).IsRoot x} := by
    ext x
    simp only [Set.mem_ofPred_eq, IsRoot.def, hmod_f, hmod_g, eval_mul, eval_C, eval_prod,
      mul_eq_zero, or_iff_right hc_ne, Finset.prod_eq_zero_iff]
    exact exists_congr fun q ↦ and_congr_right fun hq ↦ by
      rw [eval_pow, pow_eq_zero_iff (factorMult_pos hq).ne']
  have hcnt : modRootCount f p = modRootCount (radPoly f) p := by
    rw [modRootCount_def, modRootCount_def, hset_eq]
  refine ⟨hcnt, ?_⟩
  rw [← modRootCount_pos_iff_hasRootMod hp hf_int,
    ← modRootCount_pos_iff_hasRootMod hp hg_int, hcnt]

private lemma filter_roots_prod_pow_card {F : Type*} [Field F]
    (S : Finset (Polynomial ℚ)) (P : Polynomial ℚ → Polynomial F) (m : Polynomial ℚ → ℕ)
    (pred : F → Prop) [DecidablePred pred] (hP : ∀ q ∈ S, P q ≠ 0) :
    (((∏ q ∈ S, P q ^ m q).roots).filter pred).card =
      ∑ q ∈ S, m q * (((P q).roots).filter pred).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_ne : P a ^ m a ≠ 0 := pow_ne_zero (m a) (hP a (Finset.mem_insert_self a s))
    have hs_ne : (∏ q ∈ s, P q ^ m q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq ↦
        pow_ne_zero (m q) (hP q (Finset.mem_insert_of_mem hq))
    rw [Finset.prod_insert ha, roots_mul (mul_ne_zero ha_ne hs_ne), Multiset.filter_add,
      Multiset.card_add, roots_pow, Multiset.filter_nsmul, Multiset.card_nsmul,
      ih fun q hq ↦ hP q (Finset.mem_insert_of_mem hq), Finset.sum_insert ha]

private lemma roots_prod_pow_card {F : Type*} [Field F] (S : Finset (Polynomial ℚ))
    (P : Polynomial ℚ → Polynomial F) (m : Polynomial ℚ → ℕ) (c : F) (hc : c ≠ 0)
    (hP : ∀ q ∈ S, P q ≠ 0) :
    (C c * ∏ q ∈ S, P q ^ m q).roots.card = ∑ q ∈ S, m q * (P q).roots.card := by
  classical
  rw [roots_C_mul _ hc]
  simpa using filter_roots_prod_pow_card S P m (fun _ ↦ True) hP

private noncomputable def fixedArootsCard (f : Polynomial ℚ) {K : Type*} [Field K] [Algebra ℚ K]
    (σ : K ≃ₐ[ℚ] K) : ℕ := by
  classical
  exact ((f.aroots K).filter fun x ↦ σ x = x).card

private lemma fixedArootsCard_eq_sum_factors {f : Polynomial ℚ} (hf0 : f ≠ 0)
    {K : Type*} [Field K] [Algebra ℚ K] (σ : K ≃ₐ[ℚ] K) :
    fixedArootsCard f σ =
      ∑ q ∈ factorFinset f, factorMult f q * {x ∈ q.rootSet K | σ x = x}.ncard := by
  classical
  have hlc : algebraMap ℚ K f.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mpr
      (leadingCoeff_ne_zero.mpr hf0)
  have hq_ne : ∀ q ∈ factorFinset f, q.map (algebraMap ℚ K) ≠ 0 := fun q hq ↦
    Polynomial.map_ne_zero (((mem_factorFinset_iff hf0).mp hq).2.1.ne_zero)
  have hmap_f : f.map (algebraMap ℚ K) =
      C (algebraMap ℚ K f.leadingCoeff) *
        ∏ q ∈ factorFinset f, (q.map (algebraMap ℚ K)) ^ factorMult f q := by
    conv_lhs => rw [eq_C_leadingCoeff_mul_prod_factorFinset hf0]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
    simp only [Polynomial.map_pow]
  have hf_eq : fixedArootsCard f σ =
      (((f.map (algebraMap ℚ K)).roots).filter fun x ↦ σ x = x).card := by
    simp [fixedArootsCard, aroots_def]
  rw [hf_eq, hmap_f, roots_C_mul _ hlc,
    filter_roots_prod_pow_card (factorFinset f) (fun q ↦ q.map (algebraMap ℚ K)) (factorMult f)
      (fun x ↦ σ x = x) hq_ne]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  obtain ⟨hq_irr, -, -⟩ := (mem_factorFinset_iff hf0).mp hq
  have hnodup : (q.aroots K).Nodup := nodup_roots hq_irr.separable.map
  congr 1
  have hset : {x ∈ q.rootSet K | σ x = x} =
      ↑((q.aroots K).toFinset.filter fun x ↦ σ x = x) := by
    ext x; simp [rootSet_def]
  rw [hset, Set.ncard_coe_finset, Finset.card_def, Finset.filter_val,
    Multiset.toFinset_val, hnodup.dedup, aroots_def]

private lemma eventually_modRootMultCount_eq_fixedArootsCard {f : Polynomial ℚ} (hf0 : f ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ (hp : p.Prime),
      let _ : Fact p.Prime := ⟨hp⟩
      ∀ (Q : Ideal (𝓞 f.SplittingField)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
        {σ : f.SplittingField ≃ₐ[ℚ] f.SplittingField}, IsArithFrobAt ℤ σ Q →
        modRootMultCount f p = fixedArootsCard f σ := by
  filter_upwards [eventually_good_factors hf0] with p hp_good hp Q _ _ σ hσ
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨hf_int, hlc_ndvd, -, -, -, hfac⟩ := hp_good hp
  have hfac_int : ∀ q ∈ factorFinset f, IsPIntegral q p := fun q hq ↦ (hfac q hq).1
  have hc_ne : modPRat p f.leadingCoeff ≠ 0 :=
    mt (modPRat_eq_zero_iff hp (hf_int f.natDegree)).mp hlc_ndvd
  have hmod_f := modPPoly_factorization hf0 hp hf_int hfac_int
  rw [modRootMultCount_eq_card_roots, hmod_f,
    roots_prod_pow_card (factorFinset f) (fun q ↦ modPPoly q p) (factorMult f)
      (modPRat p f.leadingCoeff) hc_ne (fun q hq ↦ (hfac q hq).2.2.ne_zero),
    fixedArootsCard_eq_sum_factors hf0 σ]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  obtain ⟨hq_int, hq_lc, hq_sep⟩ := hfac q hq
  obtain ⟨-, -, hq_dvd⟩ := (mem_factorFinset_iff hf0).mp hq
  have hq_split : (q.map (algebraMap ℚ f.SplittingField)).Splits :=
    (SplittingField.splits f).of_dvd (Polynomial.map_ne_zero hf0)
      (Polynomial.map_dvd (algebraMap ℚ f.SplittingField) hq_dvd)
  rw [← modRootMultCount_eq_card_roots, modRootMultCount_eq_modRootCount_of_separable hq_sep,
    modRootCount_eq_fixedPoints_of_isPIntegral_in_field hq_int hq_lc hq_sep hq_split Q hσ]

private lemma absNorm_asIdeal_injective :
    Function.Injective fun v : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm v.asIdeal :=
  fun v₁ v₂ h ↦ HeightOneSpectrum.ext <| by
    dsimp only at h
    rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self v₁.asIdeal,
      ← Rat.RingOfIntegers.ideal_span_absNorm_eq_self v₂.asIdeal, h]

private lemma finite_absNorm_lt (N : ℕ) :
    {v : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm v.asIdeal < N}.Finite :=
  Set.Finite.of_finite_image
    ((Finset.range N).finite_toSet.subset fun _ ⟨_, hv, heq⟩ ↦
      heq ▸ Finset.mem_coe.mpr (Finset.mem_range.mpr hv))
    (fun _ _ _ _ h ↦ absNorm_asIdeal_injective h)

private lemma exists_mem_of_infinite_absNorm_ge {S : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hS : S.Infinite) (N : ℕ) : ∃ v ∈ S, N ≤ Ideal.absNorm v.asIdeal := by
  by_contra h
  push Not at h
  exact hS ((finite_absNorm_lt N).subset fun v hv ↦ h v hv)

private lemma exists_complexEmbedding_isConj (K : Type*) [Field K] [NumberField K]
    [IsGalois ℚ K] :
    ∃ (φ : K →+* ℂ) (τ : K ≃ₐ[ℚ] K), NumberField.ComplexEmbedding.IsConj φ τ := by
  obtain ⟨ψ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  let w : NumberField.InfinitePlace K := NumberField.InfinitePlace.mk ψ
  rcases w.isUnramified_or_isRamified ℚ with hunram | hram
  · have hbase_real : (w.comap (algebraMap ℚ K)).IsReal :=
      NumberField.IsTotallyReal.isReal _
    have hw_real : w.IsReal :=
      (NumberField.InfinitePlace.isUnramified_iff.mp hunram).resolve_right
        (NumberField.InfinitePlace.not_isComplex_iff_isReal.mpr hbase_real)
    exact ⟨w.embedding, 1,
      NumberField.ComplexEmbedding.isConj_one_iff.mpr
        (NumberField.InfinitePlace.isReal_iff.mp hw_real)⟩
  · exact ⟨w.embedding, TauCeti.NumberField.complexConjugationAt ℚ w hram,
      TauCeti.NumberField.isConj_complexConjugationAt ℚ w hram⟩

private lemma coe_re_eq_of_isConj {K : Type*} [Field K] [Algebra ℚ K] {φ : K →+* ℂ}
    {τ : K ≃ₐ[ℚ] K} (hconj : NumberField.ComplexEmbedding.IsConj φ τ) {x : K} (hτx : τ x = x) :
    ((φ x).re : ℂ) = φ x := by
  have hstar : star (φ x) = φ x := by rw [← hconj.eq x, hτx]
  refine Complex.ext rfl ?_
  rw [Complex.ofReal_im, eq_comm, ← Complex.conj_eq_iff_im]
  exact hstar

private lemma isRoot_real_of_fixed_isConj {h : Polynomial ℚ} (hh0 : h ≠ 0)
    {K : Type*} [Field K] [Algebra ℚ K] {φ : K →+* ℂ} {τ : K ≃ₐ[ℚ] K}
    (hconj : NumberField.ComplexEmbedding.IsConj φ τ) {x : K}
    (hx : x ∈ h.rootSet K) (hτx : τ x = x) :
    (h.map (algebraMap ℚ ℝ)).IsRoot (φ x).re := by
  have hcoe := coe_re_eq_of_isConj hconj hτx
  have haev : aeval x h = 0 := (mem_rootSet_of_ne hh0).mp hx
  have hcomp_K : φ.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := RingHom.ext_rat _ _
  have hcomp_R : (Complex.ofRealHom : ℝ →+* ℂ).comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ :=
    RingHom.ext_rat _ _
  rw [IsRoot.def]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero]
  change Complex.ofRealHom ((h.map (algebraMap ℚ ℝ)).eval (φ x).re) = 0
  rw [eval_map, hom_eval₂, hcomp_R, ← hcomp_K]
  change eval₂ (φ.comp (algebraMap ℚ K)) ((φ x).re : ℂ) h = 0
  rw [hcoe, ← hom_eval₂, ← aeval_def, haev, map_zero]

private lemma ncard_fixedRootSet_eq_ncard_real_rootSet {h : Polynomial ℚ} (hh0 : h ≠ 0)
    {K : Type*} [Field K] [Algebra ℚ K] (hsplit : (h.map (algebraMap ℚ K)).Splits)
    {φ : K →+* ℂ} {τ : K ≃ₐ[ℚ] K} (hconj : NumberField.ComplexEmbedding.IsConj φ τ) :
    {x ∈ h.rootSet K | τ x = x}.ncard = (h.rootSet ℝ).ncard := by
  refine Set.ncard_congr (fun x _ ↦ (φ x).re) ?_ ?_ ?_
  · rintro x ⟨hx, hτx⟩
    rw [mem_rootSet_of_ne hh0, aeval_def, ← eval_map]
    exact (isRoot_real_of_fixed_isConj hh0 hconj hx hτx).eq_zero
  · rintro x₁ x₂ ⟨_, hτ₁⟩ ⟨_, hτ₂⟩ hre
    exact φ.injective
      (by rw [← coe_re_eq_of_isConj hconj hτ₁, ← coe_re_eq_of_isConj hconj hτ₂, hre])
  · intro r hr
    have hrC : (r : ℂ) ∈ h.rootSet ℂ := by
      rw [mem_rootSet_of_ne hh0] at hr ⊢
      have hcomp : (Complex.ofRealHom : ℝ →+* ℂ).comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ :=
        RingHom.ext_rat _ _
      rw [aeval_def, ← hcomp]
      change eval₂ (Complex.ofRealHom.comp (algebraMap ℚ ℝ)) (Complex.ofRealHom r) h = 0
      rw [← hom_eval₂, ← aeval_def, hr, map_zero]
    rw [← image_rootSet_eq_of_splits hsplit φ] at hrC
    obtain ⟨x, hx, hφx⟩ := hrC
    refine ⟨x, ⟨hx, ?_⟩, by rw [hφx, Complex.ofReal_re]⟩
    refine φ.injective ?_
    rw [hconj.eq x, hφx, RCLike.star_def, Complex.conj_ofReal]

private lemma fixedArootsCard_eq_card_real_roots {f : Polynomial ℚ} (hf0 : f ≠ 0)
    {K : Type*} [Field K] [Algebra ℚ K] (hsplit : (f.map (algebraMap ℚ K)).Splits)
    {φ : K →+* ℂ} {τ : K ≃ₐ[ℚ] K} (hconj : NumberField.ComplexEmbedding.IsConj φ τ) :
    fixedArootsCard f τ = (f.map (algebraMap ℚ ℝ)).roots.card := by
  classical
  have hlc : algebraMap ℚ ℝ f.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective).mpr
      (leadingCoeff_ne_zero.mpr hf0)
  have hq_ne : ∀ q ∈ factorFinset f, q.map (algebraMap ℚ ℝ) ≠ 0 := fun q hq ↦
    Polynomial.map_ne_zero (((mem_factorFinset_iff hf0).mp hq).2.1.ne_zero)
  have hmap_f : f.map (algebraMap ℚ ℝ) =
      C (algebraMap ℚ ℝ f.leadingCoeff) *
        ∏ q ∈ factorFinset f, (q.map (algebraMap ℚ ℝ)) ^ factorMult f q := by
    conv_lhs => rw [eq_C_leadingCoeff_mul_prod_factorFinset hf0]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
    simp only [Polynomial.map_pow]
  rw [fixedArootsCard_eq_sum_factors hf0 τ, hmap_f,
    roots_prod_pow_card (factorFinset f) (fun q ↦ q.map (algebraMap ℚ ℝ)) (factorMult f)
      (algebraMap ℚ ℝ f.leadingCoeff) hlc hq_ne]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  obtain ⟨hq_irr, hq_mon, hq_dvd⟩ := (mem_factorFinset_iff hf0).mp hq
  have hq_split : (q.map (algebraMap ℚ K)).Splits :=
    hsplit.of_dvd (Polynomial.map_ne_zero hf0) (Polynomial.map_dvd (algebraMap ℚ K) hq_dvd)
  have hnodup : ((q.map (algebraMap ℚ ℝ)).roots).Nodup :=
    nodup_roots (hq_irr.separable.map)
  rw [ncard_fixedRootSet_eq_ncard_real_rootSet hq_mon.ne_zero hq_split hconj,
    rootSet_def, aroots_def, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup hnodup]

/-! ### 2. Galois fixed-root theorems and existence of a real root -/

private lemma le_ncard_fixedRootSet_of_eventually_le_modRootCount {f : Polynomial ℚ} (hf0 : f ≠ 0)
    {k : ℕ} (hf : ∀ᶠ p in atTop, p.Prime → k ≤ modRootCount f p)
    (σ : f.SplittingField ≃ₐ[ℚ] f.SplittingField) :
    k ≤ {x ∈ f.rootSet f.SplittingField | σ x = x}.ncard := by
  obtain ⟨hg_mon, hg_sep⟩ := radPoly_monic_and_separable hf0
  have hev : ∀ᶠ p in atTop, p.Prime →
      k ≤ modRootCount (radPoly f) p ∧
        IsPIntegral (radPoly f) p ∧ ¬ (p : ℤ) ∣ (radPoly f).leadingCoeff.num ∧
        (modPPoly (radPoly f) p).Separable := by
    filter_upwards [hf, eventually_modRootCount_and_hasRootMod_radPoly hf0,
      eventually_good_prime_of_separable hg_mon.ne_zero hg_sep]
      with p hfk hfg hg_good hp
    exact ⟨(hfg hp).1 ▸ hfk hp, hg_good hp⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  obtain ⟨v, hv, hvN⟩ := exists_mem_of_infinite_absNorm_ge
    (NumberField.Chebotarev.infinite_frobeniusPrimeSet ℚ f.SplittingField (ConjClasses.mk σ)) N
  have hp : (Ideal.absNorm v.asIdeal).Prime := Fact.out
  obtain ⟨hk_le, hg_int, hg_lc, hg_sep_mod⟩ := hN (Ideal.absNorm v.asIdeal) hvN hp
  have heq := modRootCount_eq_frobFixedRootCount_of_mem_frobeniusPrimeSet
    (radPoly_splits_of_splits hf0 (SplittingField.splits f)) hg_int hg_lc hg_sep_mod hv
  rw [frobFixedRootCount_mk, radPoly_rootSet_eq hf0 f.SplittingField] at heq
  exact heq ▸ hk_le

private lemma le_fixedArootsCard_of_eventually_le_modRootMultCount {f : Polynomial ℚ}
    (hf0 : f ≠ 0) {k : ℕ}
    (hf : ∀ᶠ p in atTop, p.Prime → k ≤ modRootMultCount f p)
    (σ : f.SplittingField ≃ₐ[ℚ] f.SplittingField) :
    k ≤ fixedArootsCard f σ := by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hf
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (eventually_modRootMultCount_eq_fixedArootsCard hf0)
  obtain ⟨v, hv, hvN⟩ := exists_mem_of_infinite_absNorm_ge
    (NumberField.Chebotarev.infinite_frobeniusPrimeSet ℚ f.SplittingField (ConjClasses.mk σ))
    (max N₁ N₂)
  obtain ⟨⟨Q, _, _⟩, hσ⟩ :=
    NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv
  have hp : (Ideal.absNorm v.asIdeal).Prime := Fact.out
  have _ : Q.LiesOver (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}) :=
    Rat.HeightOneSpectrum.liesOver_span_absNorm v Q
  have hk_le := hN₁ (Ideal.absNorm v.asIdeal) (le_of_max_le_left hvN) hp
  have heq := hN₂ (Ideal.absNorm v.asIdeal) (le_of_max_le_right hvN) hp Q
    ((Ideal.isArithFrobAt_ringOfIntegers_rat_iff σ Q).mp hσ)
  exact heq ▸ hk_le

/-- If $f \in \mathbb{Q}[X]$ is nonzero and has a root modulo $p$ for every sufficiently large
prime $p$, then every automorphism $\sigma \in \mathrm{Gal}(f.\mathrm{SplittingField}/\mathbb{Q})$
fixes at least one root of $f$ in $f.\mathrm{SplittingField}$. -/
theorem exists_fixed_root_of_eventually_hasRootMod {f : Polynomial ℚ} (hf0 : f ≠ 0)
    (hf : ∀ᶠ p in atTop, p.Prime → HasRootMod f p)
    (σ : f.SplittingField ≃ₐ[ℚ] f.SplittingField) :
    ∃ x ∈ f.rootSet f.SplittingField, σ x = x := by
  have hf' : ∀ᶠ p in atTop, p.Prime → 1 ≤ modRootCount f p := by
    filter_upwards [hf] with p hp hprime
    have hrm := hp hprime
    exact Nat.succ_le_of_lt ((modRootCount_pos_iff_hasRootMod hprime hrm.1).mpr hrm)
  have hcard := le_ncard_fixedRootSet_of_eventually_le_modRootCount hf0 hf' σ
  obtain ⟨x, hx, hσx⟩ := (Set.ncard_pos (Set.toFinite _)).mp (Nat.lt_of_succ_le hcard)
  exact ⟨x, hx, hσx⟩

/-- **Existence of a real root from modular roots at large primes.** Every polynomial
$f \in \mathbb{Q}[X]$ that has a root modulo $p$ for all sufficiently large primes $p$ has a real
root. -/
theorem exists_real_root_of_eventually_hasRootMod {f : Polynomial ℚ}
    (hf : ∀ᶠ p in atTop, p.Prime → HasRootMod f p) :
    ∃ x : ℝ, (f.map (algebraMap ℚ ℝ)).IsRoot x := by
  by_cases hf0 : f = 0
  · subst hf0; exact ⟨0, by simp⟩
  · obtain ⟨φ, τ, hconj⟩ := exists_complexEmbedding_isConj f.SplittingField
    obtain ⟨x, hx, hτx⟩ := exists_fixed_root_of_eventually_hasRootMod hf0 hf τ
    exact ⟨(φ x).re, isRoot_real_of_fixed_isConj hf0 hconj hx hτx⟩

/-- `Polynomial.aeval` formulation of `exists_real_root_of_eventually_hasRootMod`. -/
theorem exists_real_aeval_eq_zero_of_eventually_hasRootMod {f : Polynomial ℚ}
    (hf : ∀ᶠ p in atTop, p.Prime → HasRootMod f p) :
    ∃ x : ℝ, aeval x f = 0 := by
  obtain ⟨x, hx⟩ := exists_real_root_of_eventually_hasRootMod hf
  refine ⟨x, ?_⟩
  rw [aeval_def, ← eval_map]
  exact hx.eq_zero

/-- Specialization of `exists_real_root_of_eventually_hasRootMod` to polynomials having a root
modulo $p$ for every prime $p$. -/
theorem exists_real_root_of_forall_prime_hasRootMod {f : Polynomial ℚ}
    (hf : ∀ p : ℕ, p.Prime → HasRootMod f p) :
    ∃ x : ℝ, (f.map (algebraMap ℚ ℝ)).IsRoot x :=
  exists_real_root_of_eventually_hasRootMod (Eventually.of_forall hf)

/-! ### 3. Lenstra's theorem for irreducible rational polynomials -/

private lemma isPretransitive_gal_splittingField {f : Polynomial ℚ} (hirr : Irreducible f) :
    MulAction.IsPretransitive f.Gal (f.rootSet f.SplittingField) := ⟨fun x y ↦ by
  have hx := minpoly.eq_of_irreducible hirr (mem_rootSet.mp x.2).2
  have hy := minpoly.eq_of_irreducible hirr (mem_rootSet.mp y.2).2
  obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit f.SplittingField).mp (hy.symm.trans hx)
  exact ⟨g, Subtype.ext hg⟩⟩

/-- **Lenstra's irreducible polynomial theorem.** If an irreducible polynomial
$f \in \mathbb{Q}[X]$ has a root modulo $p$ for all sufficiently large primes $p$, then $f$ has a
rational root and $\deg(f) = 1$. -/
theorem exists_rat_root_and_natDegree_eq_one_of_irreducible {f : Polynomial ℚ}
    (hirr : Irreducible f) (hf : ∀ᶠ p in atTop, p.Prime → HasRootMod f p) :
    (∃ q : ℚ, f.IsRoot q) ∧ f.natDegree = 1 := by
  classical
  have hf0 : f ≠ 0 := hirr.ne_zero
  have hdeg_pos : 0 < f.natDegree := hirr.natDegree_pos
  have hsep : f.Separable := hirr.separable
  let G := f.Gal
  let X := f.rootSet f.SplittingField
  have _ : MulAction.IsPretransitive G X := isPretransitive_gal_splittingField hirr
  have hcardX : Fintype.card X = f.natDegree :=
    Polynomial.card_rootSet_eq_natDegree hsep (SplittingField.splits f)
  obtain ⟨x₀⟩ : Nonempty X := Fintype.card_pos_iff.mp (hcardX ▸ hdeg_pos)
  have hstab : ∀ x : X,
      Fintype.card X * Fintype.card (MulAction.stabilizer G x) = Fintype.card G := fun x ↦ by
    have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x
    have huniv : MulAction.orbit G x = Set.univ := MulAction.orbit_eq_univ G x
    simpa [huniv] using horb
  have hstab_eq : ∀ x : X,
      Fintype.card (MulAction.stabilizer G x) = Fintype.card (MulAction.stabilizer G x₀) :=
    fun x ↦ Nat.eq_of_mul_eq_mul_left (hcardX ▸ hdeg_pos) ((hstab x).trans (hstab x₀).symm)
  let fixCard : G → ℕ := fun σ ↦ (Finset.univ.filter fun x : X ↦ σ • x = x).card
  have hburnside : ∑ σ : G, fixCard σ = Fintype.card G := by
    have hswap : ∑ σ : G, fixCard σ =
        ∑ x : X, (Finset.univ.filter fun σ : G ↦ σ • x = x).card := by
      simp only [fixCard, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hterm : ∀ x : X, (Finset.univ.filter fun σ : G ↦ σ • x = x).card =
        Fintype.card (MulAction.stabilizer G x₀) := fun x ↦ by
      rw [← hstab_eq x, Fintype.card_of_subtype (Finset.univ.filter fun σ : G ↦ σ • x = x)
        fun σ ↦ by simp [MulAction.mem_stabilizer_iff]]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact hstab x₀
  have hfix_pos : ∀ σ : G, 1 ≤ fixCard σ := fun σ ↦ by
    obtain ⟨x, hx, hσx⟩ := exists_fixed_root_of_eventually_hasRootMod hf0 hf σ
    exact Finset.card_pos.mpr ⟨⟨x, hx⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Subtype.ext hσx⟩⟩
  have hfix_one : fixCard 1 = Fintype.card X := by simp [fixCard]
  have hcardX_le : Fintype.card X ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have herase : ∑ σ ∈ (Finset.univ : Finset G).erase 1, 1 ≤
        ∑ σ ∈ (Finset.univ : Finset G).erase 1, fixCard σ :=
      Finset.sum_le_sum fun σ _ ↦ hfix_pos σ
    rw [Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ (1 : G)), Finset.card_univ] at herase
    have hsplit_sum := (Finset.add_sum_erase (Finset.univ : Finset G) fixCard
      (Finset.mem_univ (1 : G))).symm
    rw [hburnside, hfix_one] at hsplit_sum
    have hG_pos : 1 ≤ Fintype.card G := Fintype.card_pos
    omega
  have hdeg1 : f.natDegree = 1 := by omega
  refine ⟨⟨-f.coeff 0 / f.coeff 1, ?_⟩, hdeg1⟩
  have hlc : f.coeff 1 ≠ 0 := by
    rw [← hdeg1, ← Polynomial.leadingCoeff]
    exact leadingCoeff_ne_zero.mpr hf0
  rw [IsRoot.def]
  conv_lhs =>
    arg 2
    rw [eq_X_add_C_of_natDegree_le_one hdeg1.le]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  field_simp [hlc]
  ring

/-- All-primes specialization of `exists_rat_root_and_natDegree_eq_one_of_irreducible`. -/
theorem exists_rat_root_and_natDegree_eq_one_of_irreducible_forall_prime {f : Polynomial ℚ}
    (hirr : Irreducible f) (hf : ∀ p : ℕ, p.Prime → HasRootMod f p) :
    (∃ q : ℚ, f.IsRoot q) ∧ f.natDegree = 1 :=
  exists_rat_root_and_natDegree_eq_one_of_irreducible hirr (Eventually.of_forall hf)

/-! ### 4. Stronger $k$-roots theorem (distinct roots and roots with multiplicity) -/

/-- **Distinct $k$-roots theorem (`rootSet` form).** If a nonzero polynomial $f \in \mathbb{Q}[X]$
has at least $k$ distinct roots modulo $p$ for every sufficiently large prime $p$, then $f$ has at
least $k$ distinct real roots. -/
theorem le_ncard_real_rootSet_of_eventually_le_modRootCount {f : Polynomial ℚ} (hf0 : f ≠ 0)
    {k : ℕ} (hf : ∀ᶠ p in atTop, p.Prime → k ≤ modRootCount f p) :
    k ≤ (f.rootSet ℝ).ncard := by
  obtain ⟨φ, τ, hconj⟩ := exists_complexEmbedding_isConj f.SplittingField
  rw [← ncard_fixedRootSet_eq_ncard_real_rootSet hf0 (SplittingField.splits f) hconj]
  exact le_ncard_fixedRootSet_of_eventually_le_modRootCount hf0 hf τ

/-- All-primes specialization of `le_ncard_real_rootSet_of_eventually_le_modRootCount`. -/
theorem le_ncard_real_rootSet_of_forall_prime_le_modRootCount {f : Polynomial ℚ} (hf0 : f ≠ 0)
    {k : ℕ} (hf : ∀ p : ℕ, p.Prime → k ≤ modRootCount f p) :
    k ≤ (f.rootSet ℝ).ncard :=
  le_ncard_real_rootSet_of_eventually_le_modRootCount hf0 (Eventually.of_forall hf)

/-- **Distinct $k$-roots theorem (`Finset` form).** For any polynomial $f \in \mathbb{Q}[X]$
(including $f = 0$), if $f$ has at least $k$ distinct roots modulo $p$ for every sufficiently large
prime $p$, then there exist $k$ distinct real roots of $f$. -/
theorem exists_finset_real_roots_of_eventually_le_modRootCount {f : Polynomial ℚ} {k : ℕ}
    (hf : ∀ᶠ p in atTop, p.Prime → k ≤ modRootCount f p) :
    ∃ S : Finset ℝ, S.card = k ∧ ∀ x ∈ S, (f.map (algebraMap ℚ ℝ)).IsRoot x := by
  classical
  by_cases hf0 : f = 0
  · subst hf0
    refine ⟨(Finset.range k).map ⟨Nat.cast, Nat.cast_injective⟩, by simp, fun x _ ↦ by simp⟩
  · have hle := le_ncard_real_rootSet_of_eventually_le_modRootCount hf0 hf
    rw [rootSet_def, Set.ncard_coe_finset] at hle
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hle
    refine ⟨S, hS_card, fun x hx ↦ ?_⟩
    have hmem : x ∈ f.rootSet ℝ := by
      rw [rootSet_def, Finset.mem_coe]
      exact hS_sub hx
    rw [mem_rootSet_of_ne hf0, aeval_def, ← eval_map] at hmem
    exact hmem

/-- All-primes specialization of `exists_finset_real_roots_of_eventually_le_modRootCount`. -/
theorem exists_finset_real_roots_of_forall_prime_le_modRootCount {f : Polynomial ℚ} {k : ℕ}
    (hf : ∀ p : ℕ, p.Prime → k ≤ modRootCount f p) :
    ∃ S : Finset ℝ, S.card = k ∧ ∀ x ∈ S, (f.map (algebraMap ℚ ℝ)).IsRoot x :=
  exists_finset_real_roots_of_eventually_le_modRootCount (Eventually.of_forall hf)

/-- **Multiplicity $k$-roots theorem.** If a nonzero polynomial $f \in \mathbb{Q}[X]$ has at least
$k$ roots counted with multiplicity modulo $p$ for every sufficiently large prime $p$, then $f$ has
at least $k$ real roots counted with multiplicity. -/
theorem le_card_real_roots_of_eventually_le_modRootMultCount {f : Polynomial ℚ} (hf0 : f ≠ 0)
    {k : ℕ} (hf : ∀ᶠ p in atTop, p.Prime → k ≤ modRootMultCount f p) :
    k ≤ (f.map (algebraMap ℚ ℝ)).roots.card := by
  obtain ⟨φ, τ, hconj⟩ := exists_complexEmbedding_isConj f.SplittingField
  rw [← fixedArootsCard_eq_card_real_roots hf0 (SplittingField.splits f) hconj]
  exact le_fixedArootsCard_of_eventually_le_modRootMultCount hf0 hf τ

/-- All-primes specialization of `le_card_real_roots_of_eventually_le_modRootMultCount`. -/
theorem le_card_real_roots_of_forall_prime_le_modRootMultCount {f : Polynomial ℚ} (hf0 : f ≠ 0)
    {k : ℕ} (hf : ∀ p : ℕ, p.Prime → k ≤ modRootMultCount f p) :
    k ≤ (f.map (algebraMap ℚ ℝ)).roots.card :=
  le_card_real_roots_of_eventually_le_modRootMultCount hf0 (Eventually.of_forall hf)

/-! ### 5. Chebotarev modular-root density, strict `>` bound, and `X ^ 2 + 1` counterexample -/

/-- Set of height-one prime ideals $\mathfrak{p}$ of $\mathcal{O}_{\mathbb{Q}}$ at whose rational
prime $p = \mathrm{N}(\mathfrak{p})$ the polynomial $f \in \mathbb{Q}[X]$ is $p$-integral and has a
root modulo $p$. -/
@[expose]
def modRootPrimeSetRat (f : Polynomial ℚ) : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {𝔭 | HasRootMod f (Ideal.absNorm 𝔭.asIdeal)}

theorem modRootPrimeSetRat_def (f : Polynomial ℚ) :
    modRootPrimeSetRat f = {𝔭 | HasRootMod f (Ideal.absNorm 𝔭.asIdeal)} := rfl

/-- Membership characterization for `modRootPrimeSetRat`. -/
@[grind =]
theorem mem_modRootPrimeSetRat_iff {f : Polynomial ℚ} {𝔭 : HeightOneSpectrum (𝓞 ℚ)} :
    𝔭 ∈ modRootPrimeSetRat f ↔ HasRootMod f (Ideal.absNorm 𝔭.asIdeal) := Iff.rfl

@[simp]
theorem modRootPrimeSetRat_map_intCast (g : Polynomial ℤ) :
    modRootPrimeSetRat (g.map (Int.castRingHom ℚ)) = g.modRootPrimeSet := by
  ext 𝔭
  rw [mem_modRootPrimeSetRat_iff, Polynomial.mem_modRootPrimeSet_iff,
    hasRootMod_map_intCast_iff (Fact.out : (Ideal.absNorm 𝔭.asIdeal).Prime)]

/-- Proportion of automorphisms in $\mathrm{Gal}(f.\mathrm{SplittingField}/\mathbb{Q})$ fixing at
least one root of $f$ in $f.\mathrm{SplittingField}$. -/
@[expose]
noncomputable def galFixedRootDensity (f : Polynomial ℚ) : ℝ :=
  (Nat.card {σ : f.SplittingField ≃ₐ[ℚ] f.SplittingField //
      ∃ x ∈ f.rootSet f.SplittingField, σ x = x} : ℝ) /
    (Nat.card (f.SplittingField ≃ₐ[ℚ] f.SplittingField) : ℝ)

theorem galFixedRootDensity_def (f : Polynomial ℚ) :
    galFixedRootDensity f =
      (Nat.card {σ : f.SplittingField ≃ₐ[ℚ] f.SplittingField //
          ∃ x ∈ f.rootSet f.SplittingField, σ x = x} : ℝ) /
        (Nat.card (f.SplittingField ≃ₐ[ℚ] f.SplittingField) : ℝ) := rfl

private lemma sum_card_carrier_eq_natCard_subtype {G : Type*} [Group G] [Finite G]
    (𝒞 : Finset (ConjClasses G)) (Q : G → Prop)
    (h𝒞 : ∀ g : G, ConjClasses.mk g ∈ 𝒞 ↔ Q g) :
    (∑ C ∈ 𝒞, Nat.card C.carrier) = Nat.card {g : G // Q g} := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hterm : ∀ C : ConjClasses G,
      Nat.card C.carrier = (Finset.univ.filter fun g : G ↦ ConjClasses.mk g = C).card := fun C ↦ by
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    exact ConjClasses.card_carrier_mk_eq_card_filter g
  simp_rw [hterm]
  rw [Finset.sum_card_fiberwise_eq_card_filter, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1; ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h𝒞]

/-- **Chebotarev modular-root natural density for $\mathbb{Q}[X]$.** For any nonzero polynomial
$f \in \mathbb{Q}[X]$, the set `modRootPrimeSetRat f` has exact natural density
`galFixedRootDensity f`. -/
theorem hasNaturalDensity_modRootPrimeSetRat {f : Polynomial ℚ} (hf0 : f ≠ 0) :
    NumberField.Set.HasNaturalDensity (modRootPrimeSetRat f) (galFixedRootDensity f) := by
  classical
  set K := f.SplittingField
  set g := radPoly f
  obtain ⟨hg_mon, hg_sep⟩ := radPoly_monic_and_separable hf0
  have hroot_eq : g.rootSet K = f.rootSet K := radPoly_rootSet_eq hf0 K
  have hev : ∀ᶠ p in atTop, p.Prime →
      (HasRootMod f p ↔ HasRootMod g p) ∧
        IsPIntegral g p ∧ ¬ (p : ℤ) ∣ g.leadingCoeff.num ∧ (modPPoly g p).Separable := by
    filter_upwards [eventually_modRootCount_and_hasRootMod_radPoly hf0,
      eventually_good_prime_of_separable hg_mon.ne_zero hg_sep] with p hfg hg_good hp
    exact ⟨(hfg hp).2, hg_good hp⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let 𝒞 : Finset (ConjClasses (K ≃ₐ[ℚ] K)) :=
    Finset.univ.filter fun C ↦ 0 < frobFixedRootCount g K C
  have hbad_fin : ((NumberField.Chebotarev.ramifiedPrimes ℚ K : Set (HeightOneSpectrum (𝓞 ℚ))) ∪
      {𝔭 | Ideal.absNorm 𝔭.asIdeal < N}).Finite :=
    (NumberField.Chebotarev.ramifiedPrimes ℚ K).finite_toSet.union (finite_absNorm_lt N)
  have hsymm : (modRootPrimeSetRat f ∆
      (⋃ C ∈ 𝒞, NumberField.Chebotarev.frobeniusPrimeSet ℚ K C)).Finite := by
    refine hbad_fin.subset fun 𝔭 h𝔭 ↦ ?_
    by_contra hnotbad
    rw [Set.mem_union, Finset.mem_coe, Set.mem_ofPred_eq, not_or] at hnotbad
    obtain ⟨hur, hgeN⟩ := hnotbad
    have hge : N ≤ Ideal.absNorm 𝔭.asIdeal := Nat.le_of_not_lt hgeN
    have hp : (Ideal.absNorm 𝔭.asIdeal).Prime := Fact.out
    obtain ⟨hfg_iff, hg_int, hg_lc, hg_sep_mod⟩ := hN (Ideal.absNorm 𝔭.asIdeal) hge hp
    obtain ⟨C, hC, hCuniq⟩ := NumberField.Chebotarev.existsUnique_mem_frobeniusPrimeSet hur
    have hcnt := modRootCount_eq_frobFixedRootCount_of_mem_frobeniusPrimeSet
      (radPoly_splits_of_splits hf0 (SplittingField.splits f)) hg_int hg_lc hg_sep_mod hC
    have hmem_S : 𝔭 ∈ modRootPrimeSetRat f ↔ 0 < frobFixedRootCount g K C := by
      rw [mem_modRootPrimeSetRat_iff, hfg_iff, ← modRootCount_pos_iff_hasRootMod hp hg_int, hcnt]
    have hmem_U : (𝔭 ∈ ⋃ D ∈ 𝒞, NumberField.Chebotarev.frobeniusPrimeSet ℚ K D) ↔
        0 < frobFixedRootCount g K C := by
      simp only [Set.mem_iUnion, 𝒞, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨D, hDpos, hD⟩ ↦ hCuniq D hD ▸ hDpos, fun hpos ↦ ⟨C, hpos, hC⟩⟩
    rw [Set.mem_symmDiff] at h𝔭
    tauto
  have hdens := (NumberField.Set.hasNaturalDensity_biUnion_finset (s := 𝒞)
    (fun C _ ↦ NumberField.Chebotarev.hasNaturalDensity_frobeniusPrimeSet ℚ K C)
    (fun _ _ _ _ hne ↦ NumberField.Chebotarev.disjoint_frobeniusPrimeSet hne)).of_finite_symmDiff
    hsymm
  have hsum : (∑ C ∈ 𝒞, (Nat.card C.carrier : ℝ) / (Nat.card (K ≃ₐ[ℚ] K) : ℝ)) =
      galFixedRootDensity f := by
    rw [← Finset.sum_div, ← Nat.cast_sum, galFixedRootDensity_def,
      sum_card_carrier_eq_natCard_subtype 𝒞
        (fun σ : K ≃ₐ[ℚ] K ↦ ∃ x ∈ f.rootSet K, σ x = x) fun σ ↦ by
          simp only [𝒞, Finset.mem_filter, Finset.mem_univ, true_and, frobFixedRootCount_mk,
            hroot_eq, Set.ncard_pos (Set.toFinite _)]
          exact ⟨fun ⟨x, hx, hσx⟩ ↦ ⟨x, hx, hσx⟩, fun ⟨x, hx, hσx⟩ ↦ ⟨x, hx, hσx⟩⟩]
  rwa [hsum] at hdens

/-- **Chebotarev modular-root Dirichlet density for $\mathbb{Q}[X]$.** For any nonzero polynomial
$f \in \mathbb{Q}[X]$, the set `modRootPrimeSetRat f` has exact Dirichlet density
`galFixedRootDensity f`. -/
theorem hasDirichletDensity_modRootPrimeSetRat {f : Polynomial ℚ} (hf0 : f ≠ 0) :
    NumberField.Set.HasDirichletDensity (modRootPrimeSetRat f) (galFixedRootDensity f) :=
  NumberField.Set.hasDirichletDensity_of_hasNaturalDensity
    (hasNaturalDensity_modRootPrimeSetRat hf0)

/-- **Strict `>` Dirichlet-density real-root criterion.** For any polynomial $f \in \mathbb{Q}[X]$,
if `modRootPrimeSetRat f` has Dirichlet density $\delta$ strictly exceeding
$1 - 1 / |\mathrm{Gal}(f.\mathrm{SplittingField}/\mathbb{Q})|$, then $f$ has a real root. -/
theorem exists_real_root_of_hasDirichletDensity_gt {f : Polynomial ℚ} {δ : ℝ}
    (hδ : NumberField.Set.HasDirichletDensity (modRootPrimeSetRat f) δ)
    (hgt : 1 - 1 / (Nat.card (f.SplittingField ≃ₐ[ℚ] f.SplittingField) : ℝ) < δ) :
    ∃ x : ℝ, (f.map (algebraMap ℚ ℝ)).IsRoot x := by
  by_cases hf0 : f = 0
  · subst hf0; exact ⟨0, by simp⟩
  · classical
    set G := f.SplittingField ≃ₐ[ℚ] f.SplittingField
    have hδ_eq : δ = galFixedRootDensity f :=
      hδ.unique (hasDirichletDensity_modRootPrimeSetRat hf0)
    rw [hδ_eq, galFixedRootDensity_def] at hgt
    have hG_pos_nat : 0 < Nat.card G := Nat.card_pos
    have hG_pos : (0 : ℝ) < (Nat.card G : ℝ) := Nat.cast_pos.mpr hG_pos_nat
    have hmul : (Nat.card G : ℝ) - 1 <
        (Nat.card {σ : G // ∃ x ∈ f.rootSet f.SplittingField, σ x = x} : ℝ) := by
      have h1 := (lt_div_iff₀ hG_pos).mp hgt
      have h2 : (1 - 1 / (Nat.card G : ℝ)) * (Nat.card G : ℝ) = (Nat.card G : ℝ) - 1 := by
        field_simp [hG_pos.ne']
      linarith
    have hnat_lt : Nat.card G - 1 <
        Nat.card {σ : G // ∃ x ∈ f.rootSet f.SplittingField, σ x = x} := by
      have hcast : ((Nat.card G - 1 : ℕ) : ℝ) <
          (Nat.card {σ : G // ∃ x ∈ f.rootSet f.SplittingField, σ x = x} : ℝ) := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hG_pos_nat), Nat.cast_one]
        exact hmul
      exact_mod_cast hcast
    let _ : Fintype G := Fintype.ofFinite G
    have hsub_le : Nat.card {σ : G // ∃ x ∈ f.rootSet f.SplittingField, σ x = x} ≤ Nat.card G := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_le _
    have hcard_eq : (Finset.univ.filter fun σ : G ↦
        ∃ x ∈ f.rootSet f.SplittingField, σ x = x).card = Fintype.card G := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      omega
    have huniv := Finset.eq_univ_of_card _ hcard_eq
    obtain ⟨φ, τ, hconj⟩ := exists_complexEmbedding_isConj f.SplittingField
    have hτ_mem : τ ∈ Finset.univ.filter
        (fun σ : G ↦ ∃ x ∈ f.rootSet f.SplittingField, σ x = x) := by
      rw [huniv]; exact Finset.mem_univ τ
    obtain ⟨x, hx, hτx⟩ := (Finset.mem_filter.mp hτ_mem).2
    exact ⟨(φ x).re, isRoot_real_of_fixed_isConj hf0 hconj hx hτx⟩

/-- **Strict `>` natural-density real-root criterion.** For any polynomial $f \in \mathbb{Q}[X]$,
if `modRootPrimeSetRat f` has natural density $\delta$ strictly exceeding
$1 - 1 / |\mathrm{Gal}(f.\mathrm{SplittingField}/\mathbb{Q})|$, then $f$ has a real root. -/
theorem exists_real_root_of_hasNaturalDensity_gt {f : Polynomial ℚ} {δ : ℝ}
    (hδ : NumberField.Set.HasNaturalDensity (modRootPrimeSetRat f) δ)
    (hgt : 1 - 1 / (Nat.card (f.SplittingField ≃ₐ[ℚ] f.SplittingField) : ℝ) < δ) :
    ∃ x : ℝ, (f.map (algebraMap ℚ ℝ)).IsRoot x :=
  exists_real_root_of_hasDirichletDensity_gt
    (NumberField.Set.hasDirichletDensity_of_hasNaturalDensity hδ) hgt

/-- **Contrapositive failing-prime density bound.** If $f \in \mathbb{Q}[X]$ has no real root, then
the complement `(modRootPrimeSetRat f)ᶜ` of primes at which $f$ fails to have a modular root has
exact natural and Dirichlet density `1 - galFixedRootDensity f`, and this failing-prime density is
at least $1 / |\mathrm{Gal}(f.\mathrm{SplittingField}/\mathbb{Q})|$. -/
theorem hasDensity_compl_modRootPrimeSetRat_of_forall_real_not_isRoot {f : Polynomial ℚ}
    (hno : ∀ x : ℝ, ¬ (f.map (algebraMap ℚ ℝ)).IsRoot x) :
    NumberField.Set.HasNaturalDensity (modRootPrimeSetRat f)ᶜ (1 - galFixedRootDensity f) ∧
      NumberField.Set.HasDirichletDensity (modRootPrimeSetRat f)ᶜ (1 - galFixedRootDensity f) ∧
      1 / (Nat.card (f.SplittingField ≃ₐ[ℚ] f.SplittingField) : ℝ) ≤
        1 - galFixedRootDensity f := by
  have hf0 : f ≠ 0 := fun h0 ↦ hno 0 (by simp [h0])
  have hnat := hasNaturalDensity_modRootPrimeSetRat hf0
  refine ⟨hnat.compl, (hasDirichletDensity_modRootPrimeSetRat hf0).compl, ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx⟩ := exists_real_root_of_hasNaturalDensity_gt hnat (by linarith)
  exact hno x hx

/-- Boundary counterexample polynomial $X^2 + 1 \in \mathbb{Q}[X]$ for the non-strict density
inequality. -/
@[expose]
noncomputable def densityRemarkCounterexamplePoly : Polynomial ℚ :=
  X ^ 2 + 1

theorem densityRemarkCounterexamplePoly_def :
    densityRemarkCounterexamplePoly = X ^ 2 + 1 := rfl

/-- Boundary counterexample at equality: $f(X) = X^2 + 1 \in \mathbb{Q}[X]$ is irreducible with
$|\mathrm{Gal}(f.\mathrm{SplittingField}/\mathbb{Q})| = 2$, `modRootPrimeSetRat f` has exact natural
and Dirichlet density $1 / 2 \ge 1 - 1 / 2$, yet $f$ has no real root. -/
theorem counterexample_density_remark_ge :
    Irreducible densityRemarkCounterexamplePoly ∧
      Nat.card (densityRemarkCounterexamplePoly.SplittingField ≃ₐ[ℚ]
        densityRemarkCounterexamplePoly.SplittingField) = 2 ∧
      NumberField.Set.HasNaturalDensity (modRootPrimeSetRat densityRemarkCounterexamplePoly)
        (1 / 2) ∧
      NumberField.Set.HasDirichletDensity (modRootPrimeSetRat densityRemarkCounterexamplePoly)
        (1 / 2) ∧
      1 - 1 / (Nat.card (densityRemarkCounterexamplePoly.SplittingField ≃ₐ[ℚ]
        densityRemarkCounterexamplePoly.SplittingField) : ℝ) ≤ 1 / 2 ∧
      ∀ x : ℝ, ¬ (densityRemarkCounterexamplePoly.map (algebraMap ℚ ℝ)).IsRoot x := by
  classical
  set f := densityRemarkCounterexamplePoly
  have hf_def : f = X ^ 2 + 1 := rfl
  have hdeg : f.natDegree = 2 := by rw [hf_def]; compute_degree!
  have hirr : Irreducible f :=
    irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg]) fun q hq ↦ by
      rw [IsRoot.def, hf_def] at hq
      simp only [eval_add, eval_pow, eval_X, eval_one] at hq
      nlinarith [sq_nonneg q]
  have hcard_roots : Fintype.card (f.rootSet f.SplittingField) = 2 := by
    rw [Polynomial.card_rootSet_eq_natDegree hirr.separable (SplittingField.splits f), hdeg]
  have hinj : Function.Injective
      (MulAction.toPermHom f.Gal (f.rootSet f.SplittingField)) := by
    rw [injective_iff_map_eq_one]
    intro σ hσ
    refine Polynomial.Gal.ext f fun x hx ↦ ?_
    have hx' := Equiv.Perm.ext_iff.mp hσ ⟨x, hx⟩
    exact congrArg Subtype.val hx'
  have hcard_gal : Nat.card (f.SplittingField ≃ₐ[ℚ] f.SplittingField) = 2 := by
    change Nat.card f.Gal = 2
    rw [Nat.card_eq_fintype_card]
    have hle : Fintype.card f.Gal ≤ 2 := by
      simpa [Fintype.card_perm, hcard_roots] using Fintype.card_le_of_injective _ hinj
    have _ : MulAction.IsPretransitive f.Gal (f.rootSet f.SplittingField) :=
      isPretransitive_gal_splittingField hirr
    obtain ⟨α, β, hne⟩ :=
      Fintype.exists_pair_of_one_lt_card
        (by omega : 1 < Fintype.card (f.rootSet f.SplittingField))
    obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq f.Gal α β
    have hgt : 1 < Fintype.card f.Gal :=
      Fintype.one_lt_card_iff.mpr ⟨σ, 1, fun h ↦ hne (by simpa [h] using hσ)⟩
    omega
  have hfix_iff : ∀ σ : f.SplittingField ≃ₐ[ℚ] f.SplittingField,
      (∃ x ∈ f.rootSet f.SplittingField, σ x = x) ↔ σ = 1 := fun σ ↦ by
    refine ⟨fun ⟨x, hx, hσx⟩ ↦ ?_, fun h ↦ ?_⟩
    · refine Polynomial.Gal.ext f fun y hy ↦ ?_
      change σ y = y
      by_cases hyx : y = x
      · subst hyx; exact hσx
      · have hne : σ y ≠ x := fun h ↦ hyx (σ.injective (h.trans hσx.symm))
        have hσy_mem : σ y ∈ f.rootSet f.SplittingField :=
          rootSet_mapsTo σ.toAlgHom hy
        by_contra hyne
        have h3 : ({(⟨σ y, hσy_mem⟩ : f.rootSet f.SplittingField), ⟨x, hx⟩, ⟨y, hy⟩} :
            Finset (f.rootSet f.SplittingField)).card ≤
            Fintype.card (f.rootSet f.SplittingField) := Finset.card_le_univ _
        rw [Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, hne, hyne]),
          Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, Ne.symm hyx]),
          Finset.card_singleton] at h3
        omega
    · subst h
      obtain ⟨α⟩ :=
        Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (f.rootSet f.SplittingField))
      exact ⟨α.1, α.2, rfl⟩
  have _ : Unique {σ : f.SplittingField ≃ₐ[ℚ] f.SplittingField //
      ∃ x ∈ f.rootSet f.SplittingField, σ x = x} :=
    ⟨⟨1, (hfix_iff 1).mpr rfl⟩, fun ⟨σ, hσ⟩ ↦ Subtype.ext ((hfix_iff σ).mp hσ)⟩
  have hdens_val : galFixedRootDensity f = 1 / 2 := by
    rw [galFixedRootDensity_def, Nat.card_unique, Nat.cast_one, hcard_gal, Nat.cast_ofNat]
  have hnat := hdens_val ▸ hasNaturalDensity_modRootPrimeSetRat hirr.ne_zero
  have hdir := hdens_val ▸ hasDirichletDensity_modRootPrimeSetRat hirr.ne_zero
  have hle_half : 1 - 1 / (Nat.card (f.SplittingField ≃ₐ[ℚ] f.SplittingField) : ℝ) ≤ 1 / 2 := by
    rw [hcard_gal]; norm_num
  have hno_real : ∀ x : ℝ, ¬ (f.map (algebraMap ℚ ℝ)).IsRoot x := fun x hx ↦ by
    rw [IsRoot.def, hf_def] at hx
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      eval_add, eval_pow, eval_X, eval_one] at hx
    nlinarith [sq_nonneg x]
  exact ⟨hirr, hcard_gal, hnat, hdir, hle_half, hno_real⟩

/-! ### 6. Non-degenerate joint-hypothesis witnesses -/

/-- Non-degenerate joint-hypothesis witness for
`exists_rat_root_and_natDegree_eq_one_of_irreducible`: the non-monic linear polynomial
$2 X - 1 \in \mathbb{Q}[X]$ is irreducible, has a root modulo every odd prime $p$, and has
rational root $1 / 2$. -/
theorem witness_exists_rat_root_of_irreducible :
    let f : Polynomial ℚ := 2 * X - 1
    Irreducible f ∧ (∀ᶠ p in atTop, p.Prime → HasRootMod f p) ∧ f.IsRoot (1 / 2) := by
  dsimp only
  set f : Polynomial ℚ := 2 * X - 1 with hf_def
  have hdeg : f.degree = 1 := by rw [hf_def]; compute_degree!
  have hirr : Irreducible f := Polynomial.irreducible_of_degree_eq_one hdeg
  have hmod : ∀ᶠ p in atTop, p.Prime → HasRootMod f p := by
    refine eventually_atTop.mpr ⟨3, fun p hp hprime ↦ ?_⟩
    let _ : Fact p.Prime := ⟨hprime⟩
    have hf_map : f = ((2 * X - 1 : Polynomial ℤ)).map (Int.castRingHom ℚ) := by
      simp [hf_def]
    rw [hf_map, hasRootMod_map_intCast_iff hprime]
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    refine ⟨(2 : ZMod p)⁻¹, ?_⟩
    rw [IsRoot.def]
    simp [mul_inv_cancel₀ h2]
  have hroot : f.IsRoot (1 / 2) := by
    rw [IsRoot.def, hf_def]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X, eval_one]
    norm_num
  exact ⟨hirr, hmod, hroot⟩

/-- Non-degenerate joint-hypothesis witness for `exists_real_root_of_hasNaturalDensity_gt` and
`exists_real_root_of_hasDirichletDensity_gt`: the reducible degree-$3$ polynomial
$(X - 1)(X^2 + 1) \in \mathbb{Q}[X]$ has Galois group of order $2$, modular-root natural and
Dirichlet density $1 > 1 - 1 / 2$, and real root $1$. -/
theorem witness_exists_real_root_of_hasDensity_gt :
    let f : Polynomial ℚ := (X - 1) * (X ^ 2 + 1)
    f.natDegree = 3 ∧
      Nat.card (f.SplittingField ≃ₐ[ℚ] f.SplittingField) = 2 ∧
      NumberField.Set.HasNaturalDensity (modRootPrimeSetRat f) 1 ∧
      NumberField.Set.HasDirichletDensity (modRootPrimeSetRat f) 1 ∧
      1 - 1 / (Nat.card (f.SplittingField ≃ₐ[ℚ] f.SplittingField) : ℝ) < 1 ∧
      (f.map (algebraMap ℚ ℝ)).IsRoot 1 := by
  classical
  dsimp only
  set f : Polynomial ℚ := (X - 1) * (X ^ 2 + 1) with hf_def
  set g : Polynomial ℚ := X ^ 2 + 1 with hg_def
  have hdeg_lin : (X - 1 : Polynomial ℚ).natDegree = 1 := by compute_degree!
  have hdeg_g : g.natDegree = 2 := by rw [hg_def]; compute_degree!
  have hlin0 : (X - 1 : Polynomial ℚ) ≠ 0 := fun h0 ↦ by simp [h0] at hdeg_lin
  have hg_irr : Irreducible g := counterexample_density_remark_ge.1
  have hg0 : g ≠ 0 := hg_irr.ne_zero
  have hf0 : f ≠ 0 := mul_ne_zero hlin0 hg0
  have hdeg_f : f.natDegree = 3 := by
    rw [hf_def, natDegree_mul hlin0 hg0, hdeg_lin, hdeg_g]
  have hg_split : (g.map (algebraMap ℚ f.SplittingField)).Splits :=
    (SplittingField.splits f).of_dvd (Polynomial.map_ne_zero hf0)
      (Polynomial.map_dvd (algebraMap ℚ f.SplittingField) ⟨X - 1, by rw [hf_def, mul_comm]⟩)
  have hcard_g : Fintype.card (g.rootSet f.SplittingField) = 2 := by
    rw [Polynomial.card_rootSet_eq_natDegree hg_irr.separable hg_split, hdeg_g]
  have hroot_mem : ∀ x ∈ f.rootSet f.SplittingField,
      x = 1 ∨ x ∈ g.rootSet f.SplittingField := fun x hx ↦ by
    have hmul0 : aeval x ((X - 1) * g) = 0 := (mem_rootSet_of_ne hf0).mp hx
    rw [map_mul, mul_eq_zero, map_sub, aeval_X, map_one, sub_eq_zero] at hmul0
    exact hmul0.imp_right fun hgx ↦ (mem_rootSet_of_ne hg0).mpr hgx
  let restrict : f.Gal → Equiv.Perm (g.rootSet f.SplittingField) := fun σ ↦
    { toFun := fun x ↦ ⟨σ x.1, rootSet_mapsTo σ.toAlgHom x.2⟩
      invFun := fun x ↦ ⟨σ.symm x.1, rootSet_mapsTo σ.symm.toAlgHom x.2⟩
      left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (σ.apply_symm_apply x.1) }
  have hinj : Function.Injective restrict := fun σ₁ σ₂ h ↦ by
    refine Polynomial.Gal.ext f fun x hx ↦ ?_
    rcases hroot_mem x hx with rfl | hgx
    · rw [map_one, map_one]
    · exact congrArg Subtype.val (Equiv.Perm.ext_iff.mp h ⟨x, hgx⟩)
  have hcard_gal : Nat.card (f.SplittingField ≃ₐ[ℚ] f.SplittingField) = 2 := by
    change Nat.card f.Gal = 2
    rw [Nat.card_eq_fintype_card]
    have hle : Fintype.card f.Gal ≤ 2 := by
      simpa [Fintype.card_perm, hcard_g] using Fintype.card_le_of_injective restrict hinj
    obtain ⟨α, β, hne⟩ :=
      Fintype.exists_pair_of_one_lt_card
        (by omega : 1 < Fintype.card (g.rootSet f.SplittingField))
    have hα := minpoly.eq_of_irreducible hg_irr (mem_rootSet.mp α.2).2
    have hβ := minpoly.eq_of_irreducible hg_irr (mem_rootSet.mp β.2).2
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit f.SplittingField).mp (hβ.symm.trans hα)
    have hgt : 1 < Fintype.card f.Gal :=
      Fintype.one_lt_card_iff.mpr ⟨σ, 1, fun h ↦ hne (Subtype.ext (by subst h; exact hσ))⟩
    omega
  have huniv : modRootPrimeSetRat f = Set.univ := by
    ext 𝔭
    simp only [Set.mem_univ, iff_true, mem_modRootPrimeSetRat_iff]
    have hp : (Ideal.absNorm 𝔭.asIdeal).Prime := Fact.out
    have hf_map : f = (((X - 1) * (X ^ 2 + 1) : Polynomial ℤ)).map (Int.castRingHom ℚ) := by
      simp [hf_def, hg_def]
    rw [hf_map, hasRootMod_map_intCast_iff hp]
    refine ⟨1, ?_⟩
    simp [IsRoot.def]
  have hnat : NumberField.Set.HasNaturalDensity (modRootPrimeSetRat f) 1 := by
    rw [huniv]
    exact NumberField.Set.hasNaturalDensity_univ
  have hdir : NumberField.Set.HasDirichletDensity (modRootPrimeSetRat f) 1 :=
    NumberField.Set.hasDirichletDensity_of_hasNaturalDensity hnat
  have hlt : 1 - 1 / (Nat.card (f.SplittingField ≃ₐ[ℚ] f.SplittingField) : ℝ) < 1 := by
    rw [hcard_gal]; norm_num
  have hreal : (f.map (algebraMap ℚ ℝ)).IsRoot 1 := by
    simp [hf_def, IsRoot.def]
  exact ⟨hdeg_f, hcard_gal, hnat, hdir, hlt, hreal⟩

end Papers.arxiv_2210_13735
