module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vlad Robu, "A Generalisation of Euler
   Totient Function", arXiv:2211.10644v1, https://arxiv.org/abs/2211.10644v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Chebotarev.Polynomial.FrobeniusDensity
public import PaperLib.NumberTheory.Chebotarev.Polynomial.NonMonicDensity
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Papers.arxiv_2211_10644.Defs
public import TauCeti.NumberTheory.NumberField.SplittingField

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Polynomial.ScaleRoots
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.NumberTheory.NumberField.Frobenius.CycleType

/-!
# Galois Cycle-Type Densities, Dedekind's Theorem, and Root Isotropy

This module establishes the Galois-theoretic and density results used in the analysis of the
generalized Euler totient function $\varphi_P(n)$:

1. **Non-monic modular factor-degree invariance**: away from primes dividing the leading
   coefficient of $f \in \mathbb{Z}[X]$, the modular factor-degree multiset `f.factorDegrees p`
   coincides with that of its monic rescaling `f.monicRescale`.
2. **Dedekind's cycle-type theorem and discriminant hypothesis**: we prove Dedekind's theorem
   for monic and non-monic polynomials away from primes dividing $\mathrm{disc}(f)$ and
   leading coefficients, and construct the explicit irreducible monic quartic
   $X^4 - 8 X^2 + 36$ showing that non-divisibility of the splitting-field discriminant
   $\mathrm{disc}(K)$ at $p = 3$ is insufficient when $p \mid \mathrm{disc}(f)$ (for monic
   irreducible $f$ with root $\alpha$ and stem field $L = \mathbb{Q}(\alpha) \subseteq K$,
   $\mathrm{disc}(f) = [\mathcal{O}_L : \mathbb{Z}[\alpha]]^2 \mathrm{disc}(L)$).
3. **Frobenius density theorem and fixed-point prime sets**: for irreducible $P \in \mathbb{Z}[X]$
   of positive degree, every Galois cycle type occurs infinitely often with natural density
   equal to its proportion in $\mathrm{Gal}(P / \mathbb{Q})$, and the prime sets $P_k$ of primes
   $p > \deg P$ where $P \bmod p$ has $k$ roots counted with multiplicity have natural density
   equal to the proportion of Galois elements with $k$ fixed points.
4. **Transitivity, root-stabilizer isotropy, double counting, and the $q = 1$ characterization**:
   the Galois group acts transitively on the roots of an irreducible polynomial, so every root has
   the same stabilizer size, yielding $q = 1 / \deg P$, the double-counting identity
   $\sum_{k=1}^d k \alpha_k = q d$, and the equivalence
   $q = 1 \iff \deg P = 1 \iff |\mathrm{Gal}(P/\mathbb{Q})| = 1$.

## Main declarations

- `Papers.«arxiv-2211.10644».factorDegrees_monicRescale_eq`: modular factor-degree invariance
  under monic rescaling at primes not dividing the leading coefficient.
- `Papers.«arxiv-2211.10644».dedekind_theorem_monic`, `Papers.«arxiv-2211.10644».dedekind_theorem`:
  Dedekind's cycle-type theorem for monic and non-monic integral polynomials.
- `Papers.«arxiv-2211.10644».dedekindCounterexamplePoly`,
  `Papers.«arxiv-2211.10644».dedekind_fieldDiscr_counterexample`: counterexample $X^4 - 8 X^2 + 36$
  at $p = 3$ showing $p \nmid \mathrm{disc}(K)$ does not imply realization of the modular cycle
  type $(1, 1, 2)$.
- `Papers.«arxiv-2211.10644».hasNaturalDensity_factorDegreesPrimeSet_of_separable`,
  `Papers.«arxiv-2211.10644».frobenius_density_theorem`,
  `Papers.«arxiv-2211.10644».exists_factorization_of_mem_factorDegreesPrimeSet`,
  `Papers.«arxiv-2211.10644».hasNaturalDensity_primeIdealSetWithRootCount`,
  `Papers.«arxiv-2211.10644».hasNaturalDensity_primeIdealSetWithRootCount_fixedPoints`:
  Frobenius's polynomial density theorem and the natural density of $P_k$.
- `Papers.«arxiv-2211.10644».galAction_isPretransitive_of_irreducible`,
  `Papers.«arxiv-2211.10644».card_stabilizer_root_eq`,
  `Papers.«arxiv-2211.10644».rootFixProportion_eq_of_roots`,
  `Papers.«arxiv-2211.10644».rootFixProportion_eq_inv_natDegree`,
  `Papers.«arxiv-2211.10644».sum_mul_fixCount_density_eq`,
  `Papers.«arxiv-2211.10644».rootFixProportion_eq_one_iff_subsingleton_gal`,
  `Papers.«arxiv-2211.10644».rootFixProportion_eq_one_iff_natDegree_eq_one`: root isotropy,
  double counting, and the $q = 1$ equivalence.

## Source correspondence

`main.tex` (`arXiv:2211.10644`):
- Section 1 (`main.tex:245-253`): `dedekind_theorem_monic`, `dedekind_theorem`,
  `dedekind_fieldDiscr_counterexample`.
- Section 1 (`main.tex:255-261`): `hasNaturalDensity_factorDegreesPrimeSet_of_separable`,
  `frobenius_density_theorem`, `exists_factorization_of_mem_factorDegreesPrimeSet`.
- Section 1 (`main.tex:266-268`, Proposition 1.4): `galAction_isPretransitive_of_irreducible`,
  `card_stabilizer_root_eq`, `rootFixProportion_eq_of_roots`.
- Section 2 (`main.tex:335`, `339`): `hasNaturalDensity_primeIdealSetWithRootCount`,
  `hasNaturalDensity_primeIdealSetWithRootCount_fixedPoints`, `sum_mul_fixCount_density_eq`.
- Section 3 (`main.tex:350-354`): `rootFixProportion_eq_inv_natDegree`,
  `rootFixProportion_eq_one_iff_subsingleton_gal`, `rootFixProportion_eq_one_iff_natDegree_eq_one`.
-/

@[expose] public section

open Polynomial
open scoped NumberField symmDiff Matrix
open IsDedekindDomain (HeightOneSpectrum)

namespace Papers.arxiv_2211_10644

/-! ### Non-Monic Modular Factor-Degrees Bridge -/

section MonicRescaleFactorDegrees

private lemma isUnit_scaleRoots_iff {K : Type*} [Field K] (q : K[X]) (a : K) :
    IsUnit (q.scaleRoots a) ↔ IsUnit q := by
  have hiff : ∀ r : K[X], IsUnit r ↔ r ≠ 0 ∧ r.natDegree = 0 := fun r ↦ by
    refine ⟨fun hu ↦ ⟨hu.ne_zero, natDegree_eq_zero_of_isUnit hu⟩, fun ⟨hr0, hdeg⟩ ↦ ?_⟩
    rw [eq_C_of_natDegree_eq_zero hdeg] at hr0 ⊢
    exact isUnit_C.mpr (Ne.isUnit fun hc ↦ hr0 (by simp [hc]))
  rw [hiff, hiff, natDegree_scaleRoots]
  exact ⟨fun ⟨h0, hd⟩ ↦ ⟨fun hq ↦ h0 (by simp [hq]), hd⟩,
    fun ⟨h0, hd⟩ ↦ ⟨scaleRoots_ne_zero h0 a, hd⟩⟩

private lemma irreducible_scaleRoots {K : Type*} [Field K] {q : K[X]} (hq : Irreducible q)
    {a : K} (ha : a ≠ 0) : Irreducible (q.scaleRoots a) := by
  refine ⟨(isUnit_scaleRoots_iff q a).not.mpr hq.not_isUnit, fun u v huv ↦ ?_⟩
  have hq_eq : q = u.scaleRoots a⁻¹ * v.scaleRoots a⁻¹ := by
    calc q = q.scaleRoots (a * a⁻¹) := by rw [mul_inv_cancel₀ ha, scaleRoots_one]
      _ = (q.scaleRoots a).scaleRoots a⁻¹ := scaleRoots_mul q a a⁻¹
      _ = (u * v).scaleRoots a⁻¹ := by rw [huv]
      _ = u.scaleRoots a⁻¹ * v.scaleRoots a⁻¹ := mul_scaleRoots_of_noZeroDivisors u v a⁻¹
  rcases hq.isUnit_or_isUnit hq_eq with hu | hv
  · exact Or.inl ((isUnit_scaleRoots_iff u a⁻¹).mp hu)
  · exact Or.inr ((isUnit_scaleRoots_iff v a⁻¹).mp hv)

private lemma multiset_prod_scaleRoots {K : Type*} [Field K] (s : Multiset K[X]) (a : K) :
    s.prod.scaleRoots a = (s.map (·.scaleRoots a)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons q s ih =>
    rw [Multiset.prod_cons, mul_scaleRoots_of_noZeroDivisors, ih, Multiset.map_cons,
      Multiset.prod_cons]

/-- Away from primes dividing `f.leadingCoeff`, the modular factor-degree multiset
`f.factorDegrees p` coincides with that of `f.monicRescale`. -/
theorem factorDegrees_monicRescale_eq {f : ℤ[X]} (hdeg : 1 ≤ f.natDegree) {p : ℕ} [Fact p.Prime]
    (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff) :
    f.factorDegrees p = f.monicRescale.factorDegrees p := by
  classical
  set φ := Int.castRingHom (ZMod p)
  have ha : φ f.leadingCoeff ≠ 0 := by simpa [φ, ZMod.intCast_zmod_eq_zero_iff_dvd] using hlc
  have hmf_ne : f.map φ ≠ 0 :=
    leadingCoeff_ne_zero.mp (by rwa [leadingCoeff_map_of_leadingCoeff_ne_zero φ ha])
  have hdeg_mf : 1 ≤ (f.map φ).natDegree := by rwa [natDegree_map_of_leadingCoeff_ne_zero φ ha]
  set s := UniqueFactorizationMonoid.normalizedFactors (f.map φ)
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hmf_ne
  change s.prod * (u : (ZMod p)[X]) = f.map φ at hu
  have hs_ne : s ≠ 0 := by
    intro hs0
    have hunit : IsUnit (f.map φ) := by
      rw [← hu, hs0, Multiset.prod_zero, one_mul]
      exact u.isUnit
    have h0 := natDegree_eq_zero_of_isUnit hunit
    omega
  obtain ⟨q₀, hq₀_mem⟩ := Multiset.exists_mem_of_ne_zero hs_ne
  obtain ⟨s', hsq₀⟩ := Multiset.exists_cons_of_mem hq₀_mem
  have hq₀_irr : Irreducible q₀ :=
    (Polynomial.mem_normalizedFactors_iff hmf_ne).mp hq₀_mem |>.1
  have hs'_irr : ∀ q ∈ s', Irreducible q := fun q hq ↦ by
    have hqs : q ∈ UniqueFactorizationMonoid.normalizedFactors (f.map φ) := by
      change q ∈ s; rw [hsq₀]; exact Multiset.mem_cons_of_mem hq
    exact (Polynomial.mem_normalizedFactors_iff hmf_ne).mp hqs |>.1
  set a := φ f.leadingCoeff
  have hlc_map : (f.map φ).leadingCoeff = a := leadingCoeff_map_of_leadingCoeff_ne_zero φ ha
  have hu_scale : IsUnit ((u : (ZMod p)[X]).scaleRoots a) :=
    (isUnit_scaleRoots_iff (u : (ZMod p)[X]) a).mpr u.isUnit
  have hca_inv : IsUnit (C a⁻¹ : (ZMod p)[X]) := isUnit_C.mpr (Ne.isUnit (inv_ne_zero ha))
  obtain ⟨v, hv⟩ := hca_inv.mul hu_scale
  have hmon_prod : f.monicRescale.map φ =
      (((v : (ZMod p)[X]) * q₀.scaleRoots a) ::ₘ (s'.map (·.scaleRoots a))).prod := by
    calc f.monicRescale.map φ
        = (f.map φ).monicRescale := map_monicRescale φ ha
      _ = C a⁻¹ * (f.map φ).scaleRoots a := by
          rw [monicRescale_eq_C_inv_mul_scaleRoots hmf_ne, hlc_map]
      _ = C a⁻¹ * (s.prod * (u : (ZMod p)[X])).scaleRoots a := by rw [hu]
      _ = (C a⁻¹ * (u : (ZMod p)[X]).scaleRoots a) * s.prod.scaleRoots a := by
          rw [mul_scaleRoots_of_noZeroDivisors]; ring
      _ = (v : (ZMod p)[X]) * (q₀.scaleRoots a * (s'.map (·.scaleRoots a)).prod) := by
          rw [hv, multiset_prod_scaleRoots, hsq₀, Multiset.map_cons, Multiset.prod_cons]
      _ = (((v : (ZMod p)[X]) * q₀.scaleRoots a) ::ₘ (s'.map (·.scaleRoots a))).prod := by
          rw [Multiset.prod_cons, mul_assoc]
  have hall_irr : ∀ q ∈ (((v : (ZMod p)[X]) * q₀.scaleRoots a) ::ₘ (s'.map (·.scaleRoots a))),
      Irreducible q := by
    intro q hq
    rcases Multiset.mem_cons.mp hq with rfl | hq'
    · exact (associated_unit_mul_left (q₀.scaleRoots a) (v : (ZMod p)[X]) v.isUnit).symm.irreducible
        (irreducible_scaleRoots hq₀_irr ha)
    · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hq'
      exact irreducible_scaleRoots (hs'_irr r hr) ha
  have hdeg_vq₀ : ((v : (ZMod p)[X]) * q₀.scaleRoots a).natDegree = q₀.natDegree := by
    rw [natDegree_mul v.ne_zero (scaleRoots_ne_zero hq₀_irr.ne_zero a),
      natDegree_eq_zero_of_isUnit v.isUnit, zero_add, natDegree_scaleRoots]
  rw [factorDegrees_eq_map_natDegree_of_map_eq_prod hall_irr hmon_prod, Multiset.map_cons,
    hdeg_vq₀, Multiset.map_map, Function.comp_def]
  have hmap_deg : s'.map (fun x : (ZMod p)[X] ↦ (x.scaleRoots a).natDegree) =
      s'.map natDegree := Multiset.map_congr rfl fun x _ ↦ natDegree_scaleRoots x a
  rw [hmap_deg, ← Multiset.map_cons, ← hsq₀, factorDegrees_def]

end MonicRescaleFactorDegrees

/-! ### Dedekind's Cycle-Type Theorem and Splitting-Field Discriminant Counterexample -/

section DedekindTheorem

attribute [local instance] Gal.splits_ℚ_ℂ

/-- **Dedekind's theorem (monic case).** If $f \in \mathbb{Z}[X]$ is monic and $p$ is a prime
not dividing $\mathrm{disc}(f)$, then $\mathrm{Gal}(f / \mathbb{Q})$ contains an element whose
full cycle type on the roots of $f$ equals the multiset of degrees of the irreducible factors of
$f \bmod p$. -/
theorem dedekind_theorem_monic {f : ℤ[X]} (hf : f.Monic) {p : ℕ} [Fact p.Prime]
    (hp : ¬ (p : ℤ) ∣ f.discr) :
    ∃ σ : (f.map (Int.castRingHom ℚ)).Gal,
      (Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ).fullCycleType =
        f.factorDegrees p :=
  TauCeti.NumberField.exists_gal_fullCycleType_eq_factorizationType f hf p hp

/-- **Dedekind's theorem (general case).** For any $f \in \mathbb{Z}[X]$ of positive degree and
any prime $p$ dividing neither the leading coefficient of $f$ nor $\mathrm{disc}(f)$,
$\mathrm{Gal}(f / \mathbb{Q})$ contains an element whose full cycle type on the roots of $f$
equals `f.factorDegrees p`. -/
theorem dedekind_theorem {f : ℤ[X]} (hdeg : 1 ≤ f.natDegree) {p : ℕ} [Fact p.Prime]
    (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff) (hp : ¬ (p : ℤ) ∣ f.discr) :
    ∃ σ : (f.map (Int.castRingHom ℚ)).Gal,
      (Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ).fullCycleType =
        f.factorDegrees p := by
  classical
  have hf_ne : f ≠ 0 := fun h ↦ by simp [h] at hdeg
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hp_mon : ¬ (p : ℤ) ∣ f.monicRescale.discr := by
    rw [discr_monicRescale hf_ne]
    intro hdvd
    rcases hp_prime.dvd_or_dvd hdvd with hlc_pow | hdisc
    · exact hlc (hp_prime.dvd_of_dvd_pow hlc_pow)
    · exact hp hdisc
  obtain ⟨τ, hτ⟩ := dedekind_theorem_monic (monicRescale_monic f) hp_mon
  set g := f.map (Int.castRingHom ℚ)
  have hg : g ≠ 0 :=
    (Polynomial.map_ne_zero_iff (f := Int.castRingHom ℚ) Int.cast_injective).mpr hf_ne
  have hmap : f.monicRescale.map (Int.castRingHom ℚ) = g.monicRescale :=
    map_monicRescale_of_injective Int.cast_injective f
  have hsplits : (g.monicRescale.map (algebraMap ℚ ℂ)).Splits :=
    (splits_map_monicRescale_iff hg).mpr Fact.out
  let _ : Fact ((g.monicRescale.map (algebraMap ℚ ℂ)).Splits) := ⟨hsplits⟩
  let _ : Fact (((f.monicRescale.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)).Splits) :=
    ⟨hmap.symm ▸ hsplits⟩
  obtain ⟨σ, hσ⟩ := (galMonicRescaleMulEquiv hg).surjective (hmap ▸ τ)
  refine ⟨σ, ?_⟩
  rw [← fullCycleType_galActionHom_galMonicRescaleMulEquiv hg σ, hσ,
    factorDegrees_monicRescale_eq hdeg hlc]
  have hcongr : ∀ (q₁ q₂ : ℚ[X]) (hq : q₁ = q₂)
      [Fact ((q₁.map (algebraMap ℚ ℂ)).Splits)] [Fact ((q₂.map (algebraMap ℚ ℂ)).Splits)]
      (x : q₁.Gal),
      (Gal.galActionHom q₁ ℂ x).fullCycleType =
        (Gal.galActionHom q₂ ℂ (hq ▸ x)).fullCycleType := by
    intro q₁ q₂ hq _ _ x; subst hq; rfl
  rw [← hcongr _ _ hmap τ, hτ]

/-- The monic irreducible polynomial $X^4 - 8 X^2 + 36 \in \mathbb{Z}[X]$ whose splitting field
has discriminant dividing $400$ (coprime to $3$), while $f \bmod 3 = X^2 (X^2 + 1)$ has factor
degrees $\{1, 1, 2\}$ not realized by any element of $\mathrm{Gal}(f / \mathbb{Q})$. -/
noncomputable def dedekindCounterexamplePoly : ℤ[X] := X ^ 4 - 8 * X ^ 2 + 36

/-- Definitional unfolding of `dedekindCounterexamplePoly`. -/
lemma dedekindCounterexamplePoly_def :
    dedekindCounterexamplePoly = X ^ 4 - 8 * X ^ 2 + 36 := rfl

private lemma natDegree_dedekindCounterexamplePoly :
    dedekindCounterexamplePoly.natDegree = 4 := by
  rw [dedekindCounterexamplePoly_def]
  compute_degree!

/-- `dedekindCounterexamplePoly` is monic. -/
theorem dedekindCounterexamplePoly_monic : dedekindCounterexamplePoly.Monic := by
  rw [Monic, leadingCoeff, natDegree_dedekindCounterexamplePoly, dedekindCounterexamplePoly_def]
  compute_degree!

private lemma dedekindCounterexamplePoly_eval (x : ℤ) :
    dedekindCounterexamplePoly.eval x = x ^ 4 - 8 * x ^ 2 + 36 := by
  rw [dedekindCounterexamplePoly_def]
  simp

private lemma dedekindCounterexamplePoly_coeff (i : ℕ) :
    dedekindCounterexamplePoly.coeff i =
      if i = 4 then 1 else if i = 2 then -8 else if i = 0 then 36 else 0 := by
  rw [dedekindCounterexamplePoly_def]
  rcases i with _ | _ | _ | _ | _ | i <;> simp [coeff_X_pow]

/-- `dedekindCounterexamplePoly` is irreducible in `ℤ[X]`. -/
theorem dedekindCounterexamplePoly_irreducible : Irreducible dedekindCounterexamplePoly := by
  rw [irreducible_iff]
  refine ⟨fun hu ↦ ?_, fun g h hgh ↦ ?_⟩
  · have h0 := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_dedekindCounterexamplePoly] at h0
    omega
  · by_contra hnot
    rw [not_or] at hnot
    have hf_mon : dedekindCounterexamplePoly.Monic := dedekindCounterexamplePoly_monic
    have hg0 : g ≠ 0 := fun hg ↦ hf_mon.ne_zero (by simp [hgh, hg])
    have hh0 : h ≠ 0 := fun hh ↦ hf_mon.ne_zero (by simp [hgh, hh])
    have hdeg_sum : g.natDegree + h.natDegree = 4 := by
      rw [← natDegree_mul hg0 hh0, ← hgh, natDegree_dedekindCounterexamplePoly]
    have hlc_prod : g.leadingCoeff * h.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← hgh]; exact hf_mon.leadingCoeff
    have hg_lc_unit : IsUnit g.leadingCoeff :=
      isUnit_iff_exists_inv.mpr ⟨h.leadingCoeff, hlc_prod⟩
    have hh_lc_unit : IsUnit h.leadingCoeff :=
      isUnit_iff_exists_inv.mpr ⟨g.leadingCoeff, mul_comm h.leadingCoeff g.leadingCoeff ▸ hlc_prod⟩
    have hg_deg_pos : 0 < g.natDegree := by
      by_contra h0
      have h0' : g.natDegree = 0 := Nat.eq_zero_of_not_pos h0
      apply hnot.1
      rw [eq_C_of_natDegree_eq_zero h0']
      rw [leadingCoeff, h0'] at hg_lc_unit
      exact isUnit_C.mpr hg_lc_unit
    have hh_deg_pos : 0 < h.natDegree := by
      by_contra h0
      have h0' : h.natDegree = 0 := Nat.eq_zero_of_not_pos h0
      apply hnot.2
      rw [eq_C_of_natDegree_eq_zero h0']
      rw [leadingCoeff, h0'] at hh_lc_unit
      exact isUnit_C.mpr hh_lc_unit
    have hno_root : ∀ p : ℤ[X], p.natDegree = 1 → IsUnit p.leadingCoeff → ¬ p ∣ g * h := by
      intro p hp1 hplc ⟨q, hpq⟩
      have hpeval : p.eval (-p.coeff 0 * p.leadingCoeff) = 0 := by
        have hlc1 : p.leadingCoeff = 1 ∨ p.leadingCoeff = -1 := Int.isUnit_iff.mp hplc
        have hp_eq : p = C p.leadingCoeff * X + C (p.coeff 0) := by
          have h := eq_X_add_C_of_natDegree_le_one hp1.le
          rwa [leadingCoeff, hp1]
        have hpe := congrArg (Polynomial.eval (-p.coeff 0 * p.leadingCoeff)) hp_eq
        simp only [eval_add, eval_mul, eval_C, eval_X] at hpe
        rw [hpe]
        rcases hlc1 with hlc1 | hlc1 <;> rw [hlc1] <;> ring
      have hfeval : dedekindCounterexamplePoly.eval (-p.coeff 0 * p.leadingCoeff) = 0 := by
        rw [hgh, hpq, eval_mul, hpeval, zero_mul]
      rw [dedekindCounterexamplePoly_eval] at hfeval
      nlinarith [sq_nonneg ((-p.coeff 0 * p.leadingCoeff) ^ 2 - 4)]
    have hg_ne1 : g.natDegree ≠ 1 := fun hg1 ↦ hno_root g hg1 hg_lc_unit ⟨h, rfl⟩
    have hh_ne1 : h.natDegree ≠ 1 := fun hh1 ↦ hno_root h hh1 hh_lc_unit ⟨g, mul_comm g h⟩
    have hg2 : g.natDegree = 2 := by omega
    have hh2 : h.natDegree = 2 := by omega
    have hquad_case : ∀ g₁ h₁ : ℤ[X], g₁.Monic → h₁.Monic → g₁.natDegree = 2 →
        h₁.natDegree = 2 → dedekindCounterexamplePoly = g₁ * h₁ → False := by
      intro g₁ h₁ hg₁m hh₁m hg₁2 hh₁2 hprod
      set a := g₁.coeff 1
      set b := g₁.coeff 0
      set c := h₁.coeff 1
      set d := h₁.coeff 0
      have hg₁_eq : g₁ = X ^ 2 + C a * X + C b := by
        ext i
        rcases i with _ | _ | _ | i
        · simp only [b, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
        · simp only [a, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
        · have hlc2 : g₁.coeff 2 = 1 := by rw [← hg₁2]; exact hg₁m.leadingCoeff
          simp only [hlc2, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
        · have hgt : g₁.coeff (i + 3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          simp only [hgt, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
          have h1 : i + 3 ≠ 2 := by omega
          simp [h1]
      have hh₁_eq : h₁ = X ^ 2 + C c * X + C d := by
        ext i
        rcases i with _ | _ | _ | i
        · simp only [d, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
        · simp only [c, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
        · have hlc2 : h₁.coeff 2 = 1 := by rw [← hh₁2]; exact hh₁m.leadingCoeff
          simp only [hlc2, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
        · have hgt : h₁.coeff (i + 3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          simp only [hgt, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
          have h1 : i + 3 ≠ 2 := by omega
          simp [h1]
      have hmul_eq : g₁ * h₁ =
          X ^ 4 + C (a + c) * X ^ 3 + C (b + a * c + d) * X ^ 2 +
            C (a * d + b * c) * X + C (b * d) := by
        rw [hg₁_eq, hh₁_eq]
        simp only [map_add, map_mul]
        ring
      have hc0 := congrArg (fun p : ℤ[X] ↦ p.coeff 0) (hprod.trans hmul_eq)
      have hc1 := congrArg (fun p : ℤ[X] ↦ p.coeff 1) (hprod.trans hmul_eq)
      have hc2 := congrArg (fun p : ℤ[X] ↦ p.coeff 2) (hprod.trans hmul_eq)
      have hc3 := congrArg (fun p : ℤ[X] ↦ p.coeff 3) (hprod.trans hmul_eq)
      simp only [dedekindCounterexamplePoly_coeff, coeff_add, coeff_C_mul, coeff_X_pow,
        coeff_X, coeff_C] at hc0 hc1 hc2 hc3
      norm_num at hc0 hc1 hc2 hc3
      have hca : c = -a := by linarith
      rw [hca] at hc1 hc2
      have hadb : a * (d - b) = 0 := by linarith
      rcases mul_eq_zero.mp hadb with ha0 | hdb
      · rw [ha0] at hc2
        nlinarith [sq_nonneg (b - d)]
      · have hb_eq : d = b := sub_eq_zero.mp hdb
        rw [hb_eq] at hc0 hc2
        have hb6 : b = 6 ∨ b = -6 := by
          have hfac : (b - 6) * (b + 6) = 0 := by linarith
          rcases mul_eq_zero.mp hfac with h1 | h2
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
        rcases hb6 with hb6 | hb6
        · rw [hb6] at hc2
          have ha2 : a ^ 2 = 20 := by linarith
          have ha_lt : a < 5 := by nlinarith
          have ha_gt : -5 < a := by nlinarith
          interval_cases a <;> omega
        · rw [hb6] at hc2
          nlinarith [sq_nonneg a]
    rcases Int.isUnit_iff.mp hg_lc_unit with hg1 | hgm1
    · have hh1 : h.leadingCoeff = 1 := by rw [hg1, one_mul] at hlc_prod; exact hlc_prod
      exact hquad_case g h hg1 hh1 hg2 hh2 hgh
    · have hhm1 : h.leadingCoeff = -1 := by rw [hgm1] at hlc_prod; linarith
      refine hquad_case (-g) (-h) ?_ ?_ (by simp [hg2]) (by simp [hh2]) (by simp [hgh])
      · rw [Monic, leadingCoeff_neg, hgm1, neg_neg]
      · rw [Monic, leadingCoeff_neg, hhm1, neg_neg]

/-- Modulo $3$, `dedekindCounterexamplePoly` factors as $X \cdot X \cdot (X^2 + 1)$, so its
factor-degree multiset at $p = 3$ is $\{1, 1, 2\}$. -/
theorem dedekindCounterexamplePoly_factorDegrees_three :
    dedekindCounterexamplePoly.factorDegrees 3 = {1, 1, 2} := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hdeg2 : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
  have hirr_sq : Irreducible (X ^ 2 + 1 : (ZMod 3)[X]) := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg2]; decide) fun x hx ↦ ?_
    rw [IsRoot.def] at hx
    simp only [eval_add, eval_pow, eval_X, eval_one] at hx
    revert x hx; decide
  have hprod : dedekindCounterexamplePoly.map (Int.castRingHom (ZMod 3)) =
      ({X, X, X ^ 2 + 1} : Multiset (ZMod 3)[X]).prod := by
    rw [dedekindCounterexamplePoly_def]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      map_X, Polynomial.map_ofNat, Multiset.insert_eq_cons, Multiset.prod_cons,
      Multiset.prod_singleton]
    have h8 : (8 : (ZMod 3)[X]) = -1 := by
      have h8z : (8 : ZMod 3) = -1 := by decide
      rw [show (8 : (ZMod 3)[X]) = C (8 : ZMod 3) from rfl, h8z, map_neg, map_one]
    have h36 : (36 : (ZMod 3)[X]) = 0 := by
      have h36z : (36 : ZMod 3) = 0 := by decide
      rw [show (36 : (ZMod 3)[X]) = C (36 : ZMod 3) from rfl, h36z, map_zero]
    rw [h8, h36]
    ring
  have hall : ∀ q ∈ ({X, X, X ^ 2 + 1} : Multiset (ZMod 3)[X]), Irreducible q := by
    intro q hq
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact irreducible_X
    · exact irreducible_X
    · exact hirr_sq
  rw [factorDegrees_eq_map_natDegree_of_map_eq_prod hall hprod]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, natDegree_X,
    hdeg2]

private lemma splittingField_dedekindCounterexamplePoly_props :
    Module.finrank ℚ
        (dedekindCounterexamplePoly.map (Int.castRingHom ℚ)).SplittingField = 4 ∧
      ¬ (3 : ℤ) ∣ NumberField.discr
        (dedekindCounterexamplePoly.map (Int.castRingHom ℚ)).SplittingField := by
  set f := dedekindCounterexamplePoly
  set fℚ := f.map (Int.castRingHom ℚ)
  set K := fℚ.SplittingField
  have hfℚ_eq : fℚ = X ^ 4 - 8 * X ^ 2 + 36 := by
    simp [fℚ, f, dedekindCounterexamplePoly_def]
  have hfℚ_mon : fℚ.Monic := dedekindCounterexamplePoly_monic.map _
  have hfℚ_deg : fℚ.natDegree = 4 := by rw [hfℚ_eq]; compute_degree!
  have hfℚ_irr : Irreducible fℚ :=
    irreducible_map_rat_of_irreducible dedekindCounterexamplePoly_irreducible
      (by rw [natDegree_dedekindCounterexamplePoly]; decide)
  have hfℚ_sep : fℚ.Separable := hfℚ_irr.separable
  have hcard_roots : Fintype.card (fℚ.rootSet K) = 4 := by
    rw [card_rootSet_eq_natDegree hfℚ_sep (SplittingField.splits fℚ), hfℚ_deg]
  obtain ⟨⟨α, hα⟩⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (fℚ.rootSet K))
  have hα_aev : aeval α fℚ = 0 := (mem_rootSet.mp hα).2
  have hα_root : α ^ 4 - 8 * α ^ 2 + 36 = 0 := by
    have h1 := congrArg (aeval α) hfℚ_eq
    rw [hα_aev] at h1
    simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, aeval_X] using h1.symm
  have hα_ne : α ≠ 0 := by
    intro h0; rw [h0] at hα_root; norm_num at hα_root
  have h2α_ne : (2 : K) * α ≠ 0 := mul_ne_zero (by norm_num) hα_ne
  set u : K := (α ^ 2 - 6) / (2 * α)
  set v : K := (α ^ 2 + 6) / (2 * α)
  have hu_sq : u ^ 2 = -1 := by
    dsimp only [u]
    rw [div_pow, div_eq_iff (pow_ne_zero 2 h2α_ne)]
    linear_combination hα_root
  have hv_sq : v ^ 2 = 5 := by
    dsimp only [v]
    rw [div_pow, div_eq_iff (pow_ne_zero 2 h2α_ne)]
    linear_combination hα_root
  have hsplit_K : fℚ.map (algebraMap ℚ K) =
      (X - C (v + u)) * (X - C (v - u)) * (X - C (-v + u)) * (X - C (-v - u)) := by
    have hmap_eq : fℚ.map (algebraMap ℚ K) = X ^ 4 - 8 * X ^ 2 + 36 := by
      have h1 := congrArg (Polynomial.map (algebraMap ℚ K)) hfℚ_eq
      simpa only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        map_X, Polynomial.map_ofNat] using h1
    rw [hmap_eq]
    have hpoly : (X - C (v + u)) * (X - C (v - u)) * (X - C (-v + u)) * (X - C (-v - u)) =
        X ^ 4 - C (2 * v ^ 2 + 2 * u ^ 2) * X ^ 2 + C ((v ^ 2 - u ^ 2) ^ 2) := by
      simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
      ring
    rw [hpoly, hu_sq, hv_sq]
    have hc1 : (2 * (5 : K) + 2 * (-1 : K)) = 8 := by norm_num
    have hc2 : ((5 : K) - (-1 : K)) ^ 2 = 36 := by norm_num
    rw [hc1, hc2, map_ofNat, map_ofNat]
  have hfinrank : Module.finrank ℚ K = 4 := by
    let F := IntermediateField.adjoin ℚ ({α} : Set K)
    have hαF : α ∈ F := IntermediateField.mem_adjoin_simple_self ℚ α
    have h2F : (2 : K) ∈ F := by simp
    have h6F : (6 : K) ∈ F := by simp
    have hα2F : α ^ 2 ∈ F := by rw [sq]; exact F.mul_mem hαF hαF
    have huF : u ∈ F := F.div_mem (F.sub_mem hα2F h6F) (F.mul_mem h2F hαF)
    have hvF : v ∈ F := F.div_mem (F.add_mem hα2F h6F) (F.mul_mem h2F hαF)
    have hroots_sub : (fℚ.rootSet K : Set K) ⊆ (F : Set K) := by
      intro x hx
      have hroot : (fℚ.map (algebraMap ℚ K)).eval x = 0 := by
        rw [eval_map, ← aeval_def]
        exact (mem_rootSet'.mp hx).2
      rw [hsplit_K] at hroot
      simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hroot
      rcases hroot with ((rfl | rfl) | rfl) | rfl
      · exact F.add_mem hvF huF
      · exact F.sub_mem hvF huF
      · exact F.add_mem (F.neg_mem hvF) huF
      · exact F.sub_mem (F.neg_mem hvF) huF
    have hadj_top : F = ⊤ := by
      rw [eq_top_iff]
      have hsp : Algebra.adjoin ℚ (fℚ.rootSet K) = ⊤ :=
        (inferInstance : fℚ.IsSplittingField ℚ K).adjoin_rootSet
      have hle : Algebra.adjoin ℚ (fℚ.rootSet K) ≤ F.toSubalgebra :=
        Algebra.adjoin_le hroots_sub
      rw [hsp] at hle
      exact fun x _ ↦ hle trivial
    have hmin : minpoly ℚ α = fℚ :=
      (minpoly.eq_of_irreducible_of_monic hfℚ_irr hα_aev hfℚ_mon).symm
    have hα_int : IsIntegral ℚ α := ⟨fℚ, hfℚ_mon, by rw [← aeval_def]; exact hα_aev⟩
    have hfrF : Module.finrank ℚ F = 4 := by
      rw [IntermediateField.adjoin.finrank hα_int, hmin, hfℚ_deg]
    rw [← hfrF]
    exact (LinearEquiv.finrank_eq
      (((IntermediateField.equivOfEq hadj_top).trans
        IntermediateField.topEquiv).toLinearEquiv)).symm
  refine ⟨hfinrank, ?_⟩
  set w : K := (1 + v) / 2
  have hw_sq : w ^ 2 = w + 1 := by
    dsimp only [w]
    linear_combination (1 / 4 : K) * hv_sq
  have hw_int : IsIntegral ℤ w := by
    refine ⟨X ^ 2 - X - 1, ?_, ?_⟩
    · have hd : (X ^ 2 - X - 1 : ℤ[X]).natDegree = 2 := by compute_degree!
      rw [Monic, leadingCoeff, hd]; compute_degree!
    · simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_one]
      linear_combination hw_sq
  have hu_int : IsIntegral ℤ u := by
    refine ⟨X ^ 2 + 1, ?_, ?_⟩
    · have hd : (X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
      rw [Monic, leadingCoeff, hd]; compute_degree!
    · simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one]
      linear_combination hu_sq
  have hwu_int : IsIntegral ℤ (w * u) := hw_int.mul hu_int
  let bK : Fin 4 → K := ![1, w, u, w * u]
  have hv_not_rat : ∀ q : ℚ, (q : K) ≠ v := by
    intro q hq
    have hq5 : q ^ 2 = 5 := by
      apply (algebraMap ℚ K).injective
      simp only [map_pow, map_ofNat, eq_ratCast, hq, hv_sq]
    have hprime5 : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)
    have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
    have hq_eq : (q.num : ℚ) ^ 2 = 5 * (q.den : ℚ) ^ 2 := by
      have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hnd : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      rw [hnd, div_pow, div_eq_iff (pow_ne_zero 2 hden0)] at hq5
      exact hq5
    have hq_int : q.num ^ 2 = 5 * (q.den : ℤ) ^ 2 := by exact_mod_cast hq_eq
    have h5a : (5 : ℤ) ∣ q.num := hprime5.dvd_of_dvd_pow ⟨(q.den : ℤ) ^ 2, hq_int⟩
    obtain ⟨k, hk⟩ := h5a
    have h5b2 : (5 : ℤ) ∣ (q.den : ℤ) ^ 2 := ⟨k ^ 2, by rw [hk] at hq_int; linarith⟩
    have h5b : (5 : ℤ) ∣ (q.den : ℤ) := hprime5.dvd_of_dvd_pow h5b2
    have h5_nat : 5 ∣ Nat.gcd q.num.natAbs q.den :=
      Nat.dvd_gcd (by rw [hk]; simp [Int.natAbs_mul]) (Int.ofNat_dvd.mp h5b)
    rw [hcop.gcd_eq_one] at h5_nat
    omega
  have hli : LinearIndependent ℚ bK := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : (c 0 : K) + (c 1 : K) * w + ((c 2 : K) + (c 3 : K) * w) * u = 0 := by
      rw [Fin.sum_univ_four] at hc
      have h0 : bK 0 = 1 := rfl
      have h1 : bK 1 = w := rfl
      have h2 : bK 2 = u := rfl
      have h3 : bK 3 = w * u := rfl
      rw [h0, h1, h2, h3] at hc
      simp only [Algebra.smul_def, eq_ratCast] at hc
      linear_combination hc
    have h1w : ∀ p q : ℚ, (p : K) + (q : K) * w = 0 → p = 0 ∧ q = 0 := by
      intro p q hpq
      by_cases hq0 : q = 0
      · subst hq0; simp only [Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at hpq
        exact ⟨hpq, rfl⟩
      · exfalso
        apply hv_not_rat (-(2 * p + q) / q)
        have hqK : (q : K) ≠ 0 := Rat.cast_ne_zero.mpr hq0
        rw [Rat.cast_div, Rat.cast_neg, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat,
          div_eq_iff hqK]
        dsimp only [w] at hpq
        linear_combination -2 * hpq
    have hc23 : c 2 = 0 ∧ c 3 = 0 := by
      by_contra hne
      have hcw_ne : (c 2 : K) + (c 3 : K) * w ≠ 0 := fun h0 ↦ hne (h1w (c 2) (c 3) h0)
      have hu_eq : u = -((c 0 : K) + (c 1 : K) * w) / ((c 2 : K) + (c 3 : K) * w) := by
        rw [eq_div_iff hcw_ne]
        linear_combination hc'
      have hsq_rel : ((c 0 : K) + (c 1 : K) * w) ^ 2 + ((c 2 : K) + (c 3 : K) * w) ^ 2 = 0 := by
        have h1 : u ^ 2 * ((c 2 : K) + (c 3 : K) * w) ^ 2 =
            ((c 0 : K) + (c 1 : K) * w) ^ 2 := by
          rw [hu_eq, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hcw_ne), neg_sq]
        rw [hu_sq] at h1
        linear_combination -h1
      have hlin_rel : ((c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 : ℚ) : K) +
          ((2 * c 0 * c 1 + c 1 ^ 2 + 2 * c 2 * c 3 + c 3 ^ 2 : ℚ) : K) * w = 0 := by
        push_cast
        linear_combination hsq_rel - ((c 1 : K) ^ 2 + (c 3 : K) ^ 2) * hw_sq
      have hconst := (h1w _ _ hlin_rel).1
      have hc2 : c 2 = 0 := sq_eq_zero_iff.mp (by
        nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2), sq_nonneg (c 3)])
      have hc3 : c 3 = 0 := sq_eq_zero_iff.mp (by
        nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2), sq_nonneg (c 3)])
      exact hne ⟨hc2, hc3⟩
    rcases hc23 with ⟨hc2, hc3⟩
    rw [hc2, hc3] at hc'
    simp only [Rat.cast_zero, zero_mul, add_zero] at hc'
    rcases h1w (c 0) (c 1) hc' with ⟨hc0, hc1⟩
    intro i; fin_cases i <;> assumption
  let B : Module.Basis (Fin 4) ℚ K :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hfinrank])
  have hB0 : B 0 = 1 := by simp [B, bK]
  have hB1 : B 1 = w := by simp [B, bK]
  have hB2 : B 2 = u := by simp [B, bK]
  have hB3 : B 3 = w * u := by simp [B, bK]
  have hdiag : ∀ (x : K) (i : Fin 4), Algebra.leftMulMatrix B x i i = B.repr (x * B i) i :=
    fun x i ↦ by rw [Algebra.leftMulMatrix_eq_repr_mul]
  have htr_1 : Algebra.trace ℚ K 1 = 4 := by
    rw [Algebra.trace_eq_matrix_trace B, map_one, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat]
  have htr_w : Algebra.trace ℚ K w = 2 := by
    rw [Algebra.trace_eq_matrix_trace B]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four, hdiag]
    have h0 : w * B 0 = B 1 := by rw [hB0, hB1, mul_one]
    have h1 : w * B 1 = B 0 + B 1 := by rw [hB0, hB1]; linear_combination hw_sq
    have h2 : w * B 2 = B 3 := by rw [hB2, hB3]
    have h3 : w * B 3 = B 2 + B 3 := by rw [hB2, hB3]; linear_combination u * hw_sq
    rw [h0, h1, h2, h3]
    simp [map_add]
    norm_num
  have htr_u : Algebra.trace ℚ K u = 0 := by
    rw [Algebra.trace_eq_matrix_trace B]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four, hdiag]
    have h0 : u * B 0 = B 2 := by rw [hB0, hB2, mul_one]
    have h1 : u * B 1 = B 3 := by rw [hB1, hB3, mul_comm]
    have h2 : u * B 2 = -B 0 := by rw [hB0, hB2]; linear_combination hu_sq
    have h3 : u * B 3 = -B 1 := by rw [hB1, hB3]; linear_combination w * hu_sq
    rw [h0, h1, h2, h3]
    simp [map_neg]
  have htr_wu : Algebra.trace ℚ K (w * u) = 0 := by
    rw [Algebra.trace_eq_matrix_trace B]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four, hdiag]
    have h0 : w * u * B 0 = B 3 := by rw [hB0, hB3, mul_one]
    have h1 : w * u * B 1 = B 2 + B 3 := by rw [hB1, hB2, hB3]; linear_combination u * hw_sq
    have h2 : w * u * B 2 = -B 1 := by rw [hB1, hB2]; linear_combination w * hu_sq
    have h3 : w * u * B 3 = -B 0 - B 1 := by
      rw [hB0, hB1, hB3]; linear_combination w ^ 2 * hu_sq - hw_sq
    rw [h0, h1, h2, h3]
    simp [map_add, map_sub, map_neg]
  have htr_w2 : Algebra.trace ℚ K (w * w) = 6 := by
    have : w * w = w + 1 := by linear_combination hw_sq
    rw [this, map_add, htr_w, htr_1]; norm_num
  have htr_w2u : Algebra.trace ℚ K (w * (w * u)) = 0 := by
    have : w * (w * u) = w * u + u := by linear_combination u * hw_sq
    rw [this, map_add, htr_wu, htr_u]; norm_num
  have htr_u2 : Algebra.trace ℚ K (u * u) = -4 := by
    have : u * u = -(1 : K) := by linear_combination hu_sq
    rw [this, map_neg, htr_1]
  have htr_wu2 : Algebra.trace ℚ K (u * (w * u)) = -2 := by
    have : u * (w * u) = -w := by linear_combination w * hu_sq
    rw [this, map_neg, htr_w]
  have htr_w2u2 : Algebra.trace ℚ K (w * u * (w * u)) = -6 := by
    have : w * u * (w * u) = -w - 1 := by linear_combination w ^ 2 * hu_sq - hw_sq
    rw [this, map_sub, map_neg, htr_w, htr_1]; norm_num
  have htr_mat : Algebra.traceMatrix ℚ B =
      !![(4 : ℚ), 2, 0, 0; 2, 6, 0, 0; 0, 0, -4, -2; 0, 0, -2, -6] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hB0, hB1, hB2, hB3,
        htr_1, htr_w, htr_u, htr_wu, htr_w2, htr_w2u, htr_u2, htr_wu2, htr_w2u2,
        show u * w = w * u from mul_comm u w,
        show w * u * w = w * (w * u) by ring,
        show w * u * u = u * (w * u) by ring]
  have hdiscr_B : Algebra.discr ℚ B = 400 := by
    rw [Algebra.discr_def, htr_mat, Matrix.det_succ_row_zero]
    have h12 : Fin.succAbove (1 : Fin 4) 2 = 3 := by decide
    simp [Fin.sum_univ_four, Matrix.det_fin_three, h12]
    norm_num
  let bInt : Fin 4 → 𝓞 K := ![1, ⟨w, hw_int⟩, ⟨u, hu_int⟩, ⟨w * u, hwu_int⟩]
  have hbInt_coe : ∀ i : Fin 4, (bInt i : K) = B i := by
    intro i; fin_cases i <;> simp [bInt, hB0, hB1, hB2, hB3] <;> rfl
  let B₀ := NumberField.RingOfIntegers.basis K
  have hcard_idx : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = 4 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank, hfinrank]
  let eIdx : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin 4 :=
    Fintype.equivFinOfCardEq hcard_idx
  let B₀' : Module.Basis (Fin 4) ℤ (𝓞 K) := B₀.reindex eIdx
  let P : Matrix (Fin 4) (Fin 4) ℤ := fun j i ↦ B₀'.repr (bInt i) j
  have hvec : (B : Fin 4 → K) =
      (fun j ↦ (B₀' j : K)) ᵥ* P.map (algebraMap ℤ K) := by
    ext i
    rw [← hbInt_coe i, Matrix.vecMul, dotProduct]
    have hsum : bInt i = ∑ j : Fin 4, B₀'.repr (bInt i) j • B₀' j := (B₀'.sum_repr (bInt i)).symm
    have hcoe := congrArg (algebraMap (𝓞 K) K) hsum
    rw [map_sum] at hcoe
    refine hcoe.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    change algebraMap (𝓞 K) K (B₀'.repr (bInt i) j • B₀' j) =
      (B₀' j : K) * algebraMap ℤ K (B₀'.repr (bInt i) j)
    rw [map_zsmul, zsmul_eq_mul, mul_comm, eq_intCast]
  have hdiscr_rel : Algebra.discr ℚ B = (P.det : ℚ) ^ 2 * (NumberField.discr K : ℚ) := by
    have hmapP : P.map (algebraMap ℤ K) = (P.map (algebraMap ℤ ℚ)).map (algebraMap ℚ K) := by
      ext i j
      simp only [Matrix.map_apply, eq_intCast, map_intCast]
    rw [hvec, hmapP, Algebra.discr_of_matrix_vecMul]
    have hB₀'_discr : Algebra.discr ℚ (fun j ↦ (B₀' j : K)) = (NumberField.discr K : ℚ) := by
      have hloc :=
        Algebra.discr_localizationLocalization (R := ℤ) (S := 𝓞 K) (Rₘ := ℚ)
          (M := nonZeroDivisors ℤ) (Sₘ := K) B₀'
      rw [NumberField.discr_eq_discr K B₀'] at hloc
      have hfun : (⇑(B₀'.localizationLocalization ℚ (nonZeroDivisors ℤ) K) : Fin 4 → K) =
          fun j ↦ (B₀' j : K) := by
        funext j
        exact Module.Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) K B₀' j
      rw [hfun] at hloc
      simpa using hloc
    rw [hB₀'_discr, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simp
  have hdvd400 : NumberField.discr K ∣ 400 := by
    refine ⟨P.det ^ 2, ?_⟩
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_comm, ← hdiscr_rel, hdiscr_B]
  intro h3
  exact (by decide : ¬ (3 : ℤ) ∣ 400) (h3.trans hdvd400)

/-- The splitting field of `dedekindCounterexamplePoly` over `ℚ` has discriminant coprime to
$3$. -/
theorem not_three_dvd_discr_splittingField_dedekindCounterexamplePoly :
    ¬ (3 : ℤ) ∣ NumberField.discr
      (dedekindCounterexamplePoly.map (Int.castRingHom ℚ)).SplittingField :=
  splittingField_dedekindCounterexamplePoly_props.2

/-- **Counterexample to literal Dedekind statement without the index hypothesis:**
$f(X) = X^4 - 8 X^2 + 36 \in \mathbb{Z}[X]$ is monic and irreducible, $p = 3$ is prime and does
not divide $\mathrm{disc}(K)$ where $K$ is the splitting field of $f$ over $\mathbb{Q}$, and
$f \bmod 3$ has factor degrees $\{1, 1, 2\}$, yet no element of $\mathrm{Gal}(f / \mathbb{Q})$
has full cycle type $\{1, 1, 2\}$. -/
theorem dedekind_fieldDiscr_counterexample :
    dedekindCounterexamplePoly.Monic ∧
      Irreducible dedekindCounterexamplePoly ∧
      Nat.Prime 3 ∧
      ¬ (3 : ℤ) ∣ NumberField.discr
        (dedekindCounterexamplePoly.map (Int.castRingHom ℚ)).SplittingField ∧
      dedekindCounterexamplePoly.factorDegrees 3 = {1, 1, 2} ∧
      ∀ σ : (dedekindCounterexamplePoly.map (Int.castRingHom ℚ)).Gal,
        (Gal.galActionHom (dedekindCounterexamplePoly.map (Int.castRingHom ℚ)) ℂ σ).fullCycleType ≠
          dedekindCounterexamplePoly.factorDegrees 3 := by
  classical
  refine ⟨dedekindCounterexamplePoly_monic, dedekindCounterexamplePoly_irreducible,
    Nat.prime_three, not_three_dvd_discr_splittingField_dedekindCounterexamplePoly,
    dedekindCounterexamplePoly_factorDegrees_three, ?_⟩
  set fℚ := dedekindCounterexamplePoly.map (Int.castRingHom ℚ)
  have hfℚ_deg : fℚ.natDegree = 4 := by
    rw [natDegree_map_eq_of_injective Int.cast_injective, natDegree_dedekindCounterexamplePoly]
  have hfℚ_irr : Irreducible fℚ :=
    irreducible_map_rat_of_irreducible dedekindCounterexamplePoly_irreducible
      (by rw [natDegree_dedekindCounterexamplePoly]; decide)
  have hcard_roots : Fintype.card (fℚ.rootSet ℂ) = 4 := by
    rw [card_rootSet_eq_natDegree hfℚ_irr.separable Fact.out, hfℚ_deg]
  have hcard_gal : Fintype.card fℚ.Gal = 4 := by
    rw [← Nat.card_eq_fintype_card, Gal.card_of_separable hfℚ_irr.separable,
      splittingField_dedekindCounterexamplePoly_props.1]
  have htrans : MulAction.IsPretransitive fℚ.Gal (fℚ.rootSet ℂ) :=
    Gal.galAction_isPretransitive fℚ ℂ hfℚ_irr
  intro σ hσ
  rw [dedekindCounterexamplePoly_factorDegrees_three] at hσ
  have hcount : ((Gal.galActionHom fℚ ℂ σ).fullCycleType).count 1 = 2 := by
    rw [hσ]; decide
  rw [Equiv.Perm.count_one_fullCycleType, ← Equiv.Perm.card_subtype_apply_eq] at hcount
  obtain ⟨r, hr⟩ := Fintype.card_pos_iff.mp (by omega :
    0 < Fintype.card {r : fℚ.rootSet ℂ // Gal.galActionHom fℚ ℂ σ r = r})
  have horb_card : Fintype.card (MulAction.orbit fℚ.Gal r) = 4 := by
    rw [← Nat.card_eq_fintype_card, MulAction.orbit_eq_univ fℚ.Gal r,
      Nat.card_congr (Equiv.Set.univ _), Nat.card_eq_fintype_card, hcard_roots]
  have hstab_card : Fintype.card (MulAction.stabilizer fℚ.Gal r) = 1 := by
    have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group fℚ.Gal r
    rw [horb_card, hcard_gal] at hos
    omega
  have hσ_mem : σ ∈ MulAction.stabilizer fℚ.Gal r := hr
  have hσ_eq_one : σ = 1 := by
    have : Subsingleton (MulAction.stabilizer fℚ.Gal r) :=
      Fintype.card_le_one_iff_subsingleton.mp hstab_card.le
    exact congrArg Subtype.val
      (Subsingleton.elim (⟨σ, hσ_mem⟩ : MulAction.stabilizer fℚ.Gal r) 1)
  rw [hσ_eq_one, map_one] at hcount
  have hall : Fintype.card {x : fℚ.rootSet ℂ // (1 : Equiv.Perm (fℚ.rootSet ℂ)) x = x} = 4 := by
    rw [Fintype.card_subtype, Finset.filter_true_of_mem (fun _ _ ↦ Equiv.Perm.one_apply _),
      Finset.card_univ, hcard_roots]
  omega

end DedekindTheorem

/-! ### Frobenius Density Theorem and Natural Density of $P_k$ -/

section FrobeniusDensity

attribute [local instance] Gal.splits_ℚ_ℂ

private lemma finite_symmDiff_factorDegreesPrimeSet_monicRescale {f : ℤ[X]}
    (hdeg : 1 ≤ f.natDegree) (μ : Multiset ℕ) :
    (f.factorDegreesPrimeSet μ ∆ f.monicRescale.factorDegreesPrimeSet μ).Finite := by
  have hlc_ne : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun h ↦ by simp [h] at hdeg)
  have hbad : {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
      (Ideal.absNorm 𝔭.asIdeal : ℤ) ∣ f.leadingCoeff}.Finite := by
    refine Set.Finite.of_finite_image ((f.leadingCoeff.natAbs.divisors.finite_toSet).subset ?_)
      (fun 𝔭₁ _ 𝔭₂ _ h ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h))
    rintro _ ⟨𝔭, h𝔭, rfl⟩
    have hdvd : (Ideal.absNorm 𝔭.asIdeal : ℤ) ∣ f.leadingCoeff := h𝔭
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal] at hdvd
    exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr
      ⟨Int.ofNat_dvd_left.mp hdvd, Int.natAbs_ne_zero.mpr hlc_ne⟩)
  refine hbad.subset fun 𝔭 h𝔭 ↦ ?_
  by_contra hndvd
  have heq : f.factorDegrees (Ideal.absNorm 𝔭.asIdeal) =
      f.monicRescale.factorDegrees (Ideal.absNorm 𝔭.asIdeal) :=
    factorDegrees_monicRescale_eq hdeg hndvd
  rw [Set.mem_symmDiff] at h𝔭
  simp only [mem_factorDegreesPrimeSet_iff, heq] at h𝔭
  tauto

private lemma card_cycleType_eq_of_eq {q₁ q₂ : ℚ[X]} (h : q₁ = q₂) (μ : Multiset ℕ) :
    (Nat.card {σ : q₁.Gal // (Gal.galActionHom q₁ ℂ σ).fullCycleType = μ} : ℝ) /
        (Nat.card q₁.Gal : ℝ) =
      (Nat.card {σ : q₂.Gal // (Gal.galActionHom q₂ ℂ σ).fullCycleType = μ} : ℝ) /
        (Nat.card q₂.Gal : ℝ) := by subst h; rfl

/-- **Frobenius's polynomial density theorem for arbitrary separable integral polynomials.**
For any $f \in \mathbb{Z}[X]$ of positive degree whose image over $\mathbb{Q}$ is separable and
any degree multiset $\mu$, `f.factorDegreesPrimeSet μ` has natural density equal to the
proportion of elements of $\mathrm{Gal}(f / \mathbb{Q})$ having full cycle type $\mu$. -/
theorem hasNaturalDensity_factorDegreesPrimeSet_of_separable {f : ℤ[X]} (hdeg : 1 ≤ f.natDegree)
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (μ : Multiset ℕ) :
    NumberField.Set.HasNaturalDensity (f.factorDegreesPrimeSet μ)
      ((Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
          (Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ).fullCycleType = μ} : ℝ) /
        (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ)) := by
  set g := f.map (Int.castRingHom ℚ)
  have hg : g ≠ 0 :=
    (Polynomial.map_ne_zero_iff (f := Int.castRingHom ℚ) Int.cast_injective).mpr
      (fun h ↦ by simp [h] at hdeg)
  have hmap : f.monicRescale.map (Int.castRingHom ℚ) = g.monicRescale :=
    map_monicRescale_of_injective Int.cast_injective f
  have hmon_dens :=
    (hasNaturalDensity_factorDegreesPrimeSet (monicRescale_monic f)
      (discr_monicRescale_ne_zero_of_separable hdeg hsep) μ).of_finite_symmDiff
      (finite_symmDiff_factorDegreesPrimeSet_monicRescale hdeg μ)
  have hcard_num :
      Nat.card {σ : g.Gal // (Gal.galActionHom g ℂ σ).fullCycleType = μ} =
        Nat.card {σ : g.monicRescale.Gal //
          (Gal.galActionHom g.monicRescale ℂ σ).fullCycleType = μ} :=
    Nat.card_congr ((galMonicRescaleMulEquiv hg).toEquiv.subtypeEquiv fun σ ↦ by
      simp [fullCycleType_galActionHom_galMonicRescaleMulEquiv hg σ])
  rw [card_cycleType_eq_of_eq hmap μ, ← Nat.card_congr (galMonicRescaleMulEquiv hg).toEquiv,
    ← hcard_num] at hmon_dens
  exact hmon_dens

/-- **Frobenius density theorem.** For an irreducible polynomial $f \in \mathbb{Z}[X]$ of positive
degree and any $\sigma \in \mathrm{Gal}(f / \mathbb{Q})$ with cycle type $\mu$, the prime set
`f.factorDegreesPrimeSet μ` is infinite and has natural density equal to the proportion of
elements of $\mathrm{Gal}(f / \mathbb{Q})$ having cycle type $\mu$. -/
theorem frobenius_density_theorem {f : ℤ[X]} (hf : Irreducible f) (hdeg : 0 < f.natDegree)
    (σ : (f.map (Int.castRingHom ℚ)).Gal) :
    let μ := (Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ).fullCycleType
    (f.factorDegreesPrimeSet μ).Infinite ∧
      NumberField.Set.HasNaturalDensity (f.factorDegreesPrimeSet μ)
        ((Nat.card {τ : (f.map (Int.castRingHom ℚ)).Gal //
            (Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ τ).fullCycleType = μ} : ℝ) /
          (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ)) := by
  intro μ
  have hsep : (f.map (Int.castRingHom ℚ)).Separable :=
    (irreducible_map_rat_of_irreducible hf hdeg).separable
  have hdens := hasNaturalDensity_factorDegreesPrimeSet_of_separable hdeg hsep μ
  refine ⟨hdens.infinite ?_, hdens⟩
  have hnum_pos : 0 < Nat.card {τ : (f.map (Int.castRingHom ℚ)).Gal //
      (Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ τ).fullCycleType = μ} := by
    rw [Nat.card_pos_iff]
    exact ⟨⟨σ, rfl⟩, inferInstance⟩
  have hden_pos : 0 < Nat.card (f.map (Int.castRingHom ℚ)).Gal := by
    rw [Nat.card_pos_iff]
    exact ⟨⟨1⟩, inferInstance⟩
  exact div_ne_zero (Nat.cast_ne_zero.mpr hnum_pos.ne') (Nat.cast_ne_zero.mpr hden_pos.ne')

/-- For every prime `𝔭 ∈ f.factorDegreesPrimeSet μ` whose rational prime `p = N(𝔭)` does not
divide `f.leadingCoeff`, `f mod p` factors in `(ZMod p)[X]` into a product of irreducible
polynomials whose multiset of degrees equals `μ`. -/
theorem exists_factorization_of_mem_factorDegreesPrimeSet {f : ℤ[X]} (hdeg : 1 ≤ f.natDegree)
    {μ : Multiset ℕ} {𝔭 : HeightOneSpectrum (𝓞 ℚ)} (h𝔭 : 𝔭 ∈ f.factorDegreesPrimeSet μ)
    (hlc : ¬ (Ideal.absNorm 𝔭.asIdeal : ℤ) ∣ f.leadingCoeff) :
    ∃ s : Multiset (ZMod (Ideal.absNorm 𝔭.asIdeal))[X],
      (∀ q ∈ s, Irreducible q) ∧
      f.map (Int.castRingHom (ZMod (Ideal.absNorm 𝔭.asIdeal))) = s.prod ∧
      s.map Polynomial.natDegree = μ := by
  classical
  set p := Ideal.absNorm 𝔭.asIdeal
  set φ := Int.castRingHom (ZMod p)
  have ha : φ f.leadingCoeff ≠ 0 := by simpa [φ, ZMod.intCast_zmod_eq_zero_iff_dvd] using hlc
  have hmf_ne : f.map φ ≠ 0 :=
    leadingCoeff_ne_zero.mp (by rwa [leadingCoeff_map_of_leadingCoeff_ne_zero φ ha])
  have hdeg_mf : 1 ≤ (f.map φ).natDegree := by rwa [natDegree_map_of_leadingCoeff_ne_zero φ ha]
  set s := UniqueFactorizationMonoid.normalizedFactors (f.map φ)
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hmf_ne
  change s.prod * (u : (ZMod p)[X]) = f.map φ at hu
  have hs_ne : s ≠ 0 := by
    intro hs0
    have hunit : IsUnit (f.map φ) := by
      rw [← hu, hs0, Multiset.prod_zero, one_mul]; exact u.isUnit
    have h0 := natDegree_eq_zero_of_isUnit hunit
    omega
  obtain ⟨q₀, hq₀_mem⟩ := Multiset.exists_mem_of_ne_zero hs_ne
  obtain ⟨s', hsq₀⟩ := Multiset.exists_cons_of_mem hq₀_mem
  have hq₀_irr : Irreducible q₀ :=
    (Polynomial.mem_normalizedFactors_iff hmf_ne).mp hq₀_mem |>.1
  have hs'_irr : ∀ q ∈ s', Irreducible q := fun q hq ↦ by
    have hqs : q ∈ UniqueFactorizationMonoid.normalizedFactors (f.map φ) := by
      change q ∈ s; rw [hsq₀]; exact Multiset.mem_cons_of_mem hq
    exact (Polynomial.mem_normalizedFactors_iff hmf_ne).mp hqs |>.1
  have hdeg_uq₀ : ((u : (ZMod p)[X]) * q₀).natDegree = q₀.natDegree := by
    rw [natDegree_mul u.ne_zero hq₀_irr.ne_zero, natDegree_eq_zero_of_isUnit u.isUnit, zero_add]
  refine ⟨((u : (ZMod p)[X]) * q₀) ::ₘ s', ?_, ?_, ?_⟩
  · intro q hq
    rcases Multiset.mem_cons.mp hq with rfl | hq'
    · exact (associated_unit_mul_left q₀ (u : (ZMod p)[X]) u.isUnit).symm.irreducible hq₀_irr
    · exact hs'_irr q hq'
  · rw [Multiset.prod_cons, ← hu, hsq₀, Multiset.prod_cons]; ring
  · rw [Multiset.map_cons, hdeg_uq₀, ← Multiset.map_cons, ← hsq₀, ← factorDegrees_def]
    exact mem_factorDegreesPrimeSet_iff.mp h𝔭

/-- **Natural density of $P_k$.** For an irreducible polynomial $P \in \mathbb{Z}[X]$ of positive
degree and any $k \in \mathbb{N}$, the prime ideal set `primeIdealSetWithRootCount P k` has
natural density equal to the proportion of elements of $\mathrm{Gal}(P / \mathbb{Q})$ whose
full cycle type on the complex roots contains $1$ with multiplicity $k$. -/
theorem hasNaturalDensity_primeIdealSetWithRootCount {P : ℤ[X]} (hP : Irreducible P)
    (hdeg : 0 < P.natDegree) (k : ℕ) :
    NumberField.Set.HasNaturalDensity (primeIdealSetWithRootCount P k)
      ((Nat.card {σ : (P.map (Int.castRingHom ℚ)).Gal //
          ((Gal.galActionHom (P.map (Int.castRingHom ℚ)) ℂ σ).fullCycleType).count 1 = k} : ℝ) /
        (Nat.card (P.map (Int.castRingHom ℚ)).Gal : ℝ)) := by
  classical
  set Pℚ := P.map (Int.castRingHom ℚ)
  have hPℚ_irr : Irreducible Pℚ := irreducible_map_rat_of_irreducible hP hdeg
  have hPℚ_sep : Pℚ.Separable := hPℚ_irr.separable
  have hPℚ_deg : Pℚ.natDegree = P.natDegree :=
    natDegree_map_eq_of_injective Int.cast_injective P
  have hcard_roots : Fintype.card (Pℚ.rootSet ℂ) = P.natDegree := by
    rw [card_rootSet_eq_natDegree hPℚ_sep Fact.out, hPℚ_deg]
  set M_k : Finset (Multiset ℕ) :=
    (posSumMultisets P.natDegree).filter fun μ ↦ μ.count 1 = k
  have hdens_union :
      NumberField.Set.HasNaturalDensity (⋃ μ ∈ M_k, P.factorDegreesPrimeSet μ)
        (∑ μ ∈ M_k,
          (Nat.card {σ : Pℚ.Gal // (Gal.galActionHom Pℚ ℂ σ).fullCycleType = μ} : ℝ) /
            (Nat.card Pℚ.Gal : ℝ)) :=
    NumberField.Set.hasNaturalDensity_biUnion_finset
      (fun μ _ ↦ hasNaturalDensity_factorDegreesPrimeSet_of_separable hdeg hPℚ_sep μ)
      (fun _ _ _ _ hne ↦ disjoint_factorDegreesPrimeSet hne)
  have hsymm_fin :
      (primeIdealSetWithRootCount P k ∆ ⋃ μ ∈ M_k, P.factorDegreesPrimeSet μ).Finite := by
    have hlc_ne : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP.ne_zero
    have hbad_lc : {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
        (Ideal.absNorm 𝔭.asIdeal : ℤ) ∣ P.leadingCoeff}.Finite := by
      refine Set.Finite.of_finite_image ((P.leadingCoeff.natAbs.divisors.finite_toSet).subset ?_)
        (fun 𝔭₁ _ 𝔭₂ _ h ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h))
      rintro _ ⟨𝔭, h𝔭, rfl⟩
      have hdvd : (Ideal.absNorm 𝔭.asIdeal : ℤ) ∣ P.leadingCoeff := h𝔭
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal] at hdvd
      exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr
        ⟨Int.ofNat_dvd_left.mp hdvd, Int.natAbs_ne_zero.mpr hlc_ne⟩)
    have hbad_le :
        {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal ≤ P.natDegree}.Finite := by
      refine Set.Finite.of_finite_image ((Finset.range (P.natDegree + 1)).finite_toSet.subset ?_)
        (fun 𝔭₁ _ 𝔭₂ _ h ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h))
      rintro _ ⟨𝔭, h𝔭, rfl⟩
      have hle : Ideal.absNorm 𝔭.asIdeal ≤ P.natDegree := h𝔭
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal] at hle
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    refine (hbad_lc.union hbad_le).subset fun 𝔭 h𝔭 ↦ ?_
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    obtain ⟨hndvd, hgt⟩ := hnot
    simp only [Set.mem_ofPred_eq, not_le] at hndvd hgt
    set p := Ideal.absNorm 𝔭.asIdeal
    have hPmod : P.map (Int.castRingHom (ZMod p)) ≠ 0 :=
      map_zmod_ne_zero_of_irreducible hP hdeg p
    have hfd_mem : P.factorDegrees p ∈ posSumMultisets P.natDegree := by
      rw [factorDegrees_monicRescale_eq hdeg hndvd, ← natDegree_monicRescale P]
      exact factorDegrees_mem_posSumMultisets (monicRescale_monic P) p
    have hmem_lhs : 𝔭 ∈ primeIdealSetWithRootCount P k ↔ (P.factorDegrees p).count 1 = k := by
      rw [mem_primeIdealSetWithRootCount_iff, mem_primeSetWithRootCount_iff,
        polyRootCountMod_eq_count_one_factorDegrees P hPmod]
      exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨Fact.out, hgt, h⟩⟩
    have hmem_rhs : (𝔭 ∈ ⋃ μ ∈ M_k, P.factorDegreesPrimeSet μ) ↔
        (P.factorDegrees p).count 1 = k := by
      simp only [Set.mem_iUnion, mem_factorDegreesPrimeSet_iff, M_k, Finset.mem_filter]
      exact ⟨fun ⟨μ, ⟨_, hμk⟩, hμeq⟩ ↦ hμeq ▸ hμk, fun hk ↦ ⟨P.factorDegrees p, ⟨hfd_mem, hk⟩, rfl⟩⟩
    rw [Set.mem_symmDiff] at h𝔭
    tauto
  have hdens := hdens_union.of_finite_symmDiff hsymm_fin
  have hsum_card :
      (∑ μ ∈ M_k, Nat.card {σ : Pℚ.Gal // (Gal.galActionHom Pℚ ℂ σ).fullCycleType = μ}) =
        Nat.card {σ : Pℚ.Gal // ((Gal.galActionHom Pℚ ℂ σ).fullCycleType).count 1 = k} := by
    let _ : Fintype Pℚ.Gal := Fintype.ofFinite Pℚ.Gal
    simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    congr 1; ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, M_k, mem_posSumMultisets_iff]
    refine ⟨fun h ↦ h.2, fun hk ↦ ⟨⟨fun _ hx ↦ Equiv.Perm.pos_of_mem_fullCycleType hx, ?_⟩, hk⟩⟩
    rw [Equiv.Perm.sum_fullCycleType, hcard_roots]
  rw [← Finset.sum_div, ← Nat.cast_sum, hsum_card] at hdens
  exact hdens

/-- **Natural density of $P_k$ (fixed-point form).** Equivalent statement of
`hasNaturalDensity_primeIdealSetWithRootCount` expressing the density via the number of
complex roots fixed by each element of $\mathrm{Gal}(P / \mathbb{Q})$. -/
theorem hasNaturalDensity_primeIdealSetWithRootCount_fixedPoints {P : ℤ[X]} (hP : Irreducible P)
    (hdeg : 0 < P.natDegree) (k : ℕ) :
    NumberField.Set.HasNaturalDensity (primeIdealSetWithRootCount P k)
      ((Nat.card {σ : (P.map (Int.castRingHom ℚ)).Gal //
          Fintype.card {r : (P.map (Int.castRingHom ℚ)).rootSet ℂ //
            Gal.galActionHom (P.map (Int.castRingHom ℚ)) ℂ σ r = r} = k} : ℝ) /
        (Nat.card (P.map (Int.castRingHom ℚ)).Gal : ℝ)) := by
  have h := hasNaturalDensity_primeIdealSetWithRootCount hP hdeg k
  have hcongr :
      Nat.card {σ : (P.map (Int.castRingHom ℚ)).Gal //
          ((Gal.galActionHom (P.map (Int.castRingHom ℚ)) ℂ σ).fullCycleType).count 1 = k} =
        Nat.card {σ : (P.map (Int.castRingHom ℚ)).Gal //
          Fintype.card {r : (P.map (Int.castRingHom ℚ)).rootSet ℂ //
            Gal.galActionHom (P.map (Int.castRingHom ℚ)) ℂ σ r = r} = k} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ ↦ ?_)
    rw [Equiv.Perm.count_one_fullCycleType, ← Equiv.Perm.card_subtype_apply_eq]
  rwa [hcongr] at h

end FrobeniusDensity

/-! ### Transitivity, Root-Stabilizer Isotropy, Double Counting, and $q = 1$ -/

section RootIsotropyAndDoubleCounting

attribute [local instance] Gal.splits_ℚ_ℂ

/-- **Transitivity of the Galois action.** For an irreducible polynomial $P \in \mathbb{Z}[X]$ of
positive degree, $\mathrm{Gal}(P/\mathbb{Q})$ acts transitively on the roots of $P$ in any
splitting extension $E / \mathbb{Q}$. -/
theorem galAction_isPretransitive_of_irreducible {P : ℤ[X]} (hP : Irreducible P)
    (hdeg : 0 < P.natDegree) (E : Type*) [Field E] [Algebra ℚ E]
    [Fact (((P.map (Int.castRingHom ℚ)).map (algebraMap ℚ E)).Splits)] :
    MulAction.IsPretransitive (P.map (Int.castRingHom ℚ)).Gal
      ((P.map (Int.castRingHom ℚ)).rootSet E) :=
  Gal.galAction_isPretransitive (P.map (Int.castRingHom ℚ)) E
    (irreducible_map_rat_of_irreducible hP hdeg)

/-- **Equal root-stabilizer cardinalities.** For an irreducible polynomial $P \in \mathbb{Z}[X]$ of
positive degree, the number of elements of $\mathrm{Gal}(P / \mathbb{Q})$ fixing a root of $P$ is
independent of the choice of root. -/
theorem card_stabilizer_root_eq {P : ℤ[X]} (hP : Irreducible P) (hdeg : 0 < P.natDegree)
    {E : Type*} [Field E] [Algebra ℚ E]
    [Fact (((P.map (Int.castRingHom ℚ)).map (algebraMap ℚ E)).Splits)]
    (r₁ r₂ : (P.map (Int.castRingHom ℚ)).rootSet E) :
    Nat.card {σ : (P.map (Int.castRingHom ℚ)).Gal //
        Gal.galActionHom (P.map (Int.castRingHom ℚ)) E σ r₁ = r₁} =
      Nat.card {σ : (P.map (Int.castRingHom ℚ)).Gal //
        Gal.galActionHom (P.map (Int.castRingHom ℚ)) E σ r₂ = r₂} := by
  let _ : MulAction.IsPretransitive (P.map (Int.castRingHom ℚ)).Gal
      ((P.map (Int.castRingHom ℚ)).rootSet E) :=
    galAction_isPretransitive_of_irreducible hP hdeg E
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (P.map (Int.castRingHom ℚ)).Gal r₁ r₂
  have hact : ∀ (τ : (P.map (Int.castRingHom ℚ)).Gal)
      (x : (P.map (Int.castRingHom ℚ)).rootSet E),
      Gal.galActionHom (P.map (Int.castRingHom ℚ)) E τ x = τ • x := fun _ _ ↦ rfl
  refine Nat.card_congr
    { toFun := fun ⟨σ, hσ⟩ ↦ ⟨g * σ * g⁻¹, by
        rw [hact] at hσ ⊢
        rw [← hg, mul_smul, mul_smul, inv_smul_smul, hσ]⟩
      invFun := fun ⟨τ, hτ⟩ ↦ ⟨g⁻¹ * τ * g, by
        rw [hact] at hτ ⊢
        rw [mul_smul, mul_smul, hg, hτ, ← hg, inv_smul_smul]⟩
      left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext (by group)
      right_inv := fun ⟨τ, _⟩ ↦ Subtype.ext (by group) }

/-- The root-fixing proportion `rootFixProportion P r` is independent of the choice of root
`r` of `P`. -/
theorem rootFixProportion_eq_of_roots {P : ℤ[X]} (hP : Irreducible P) (hdeg : 0 < P.natDegree)
    {E : Type*} [Field E] [Algebra ℚ E]
    [Fact (((P.map (Int.castRingHom ℚ)).map (algebraMap ℚ E)).Splits)]
    (r₁ r₂ : (P.map (Int.castRingHom ℚ)).rootSet E) :
    rootFixProportion P r₁ = rootFixProportion P r₂ := by
  rw [rootFixProportion_def, rootFixProportion_def, card_stabilizer_root_eq hP hdeg r₁ r₂]

/-- For an irreducible polynomial $P \in \mathbb{Z}[X]$ of positive degree, the proportion $q$ of
Galois automorphisms fixing any root $r$ of $P$ equals $1 / \deg P$. -/
theorem rootFixProportion_eq_inv_natDegree {P : ℤ[X]} (hP : Irreducible P)
    (hdeg : 0 < P.natDegree) {E : Type*} [Field E] [Algebra ℚ E]
    [Fact (((P.map (Int.castRingHom ℚ)).map (algebraMap ℚ E)).Splits)]
    (r : (P.map (Int.castRingHom ℚ)).rootSet E) :
    rootFixProportion P r = 1 / (P.natDegree : ℝ) := by
  classical
  have hPℚ_irr : Irreducible (P.map (Int.castRingHom ℚ)) :=
    irreducible_map_rat_of_irreducible hP hdeg
  have hPℚ_deg : (P.map (Int.castRingHom ℚ)).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective Int.cast_injective P
  have hcard_roots : Fintype.card ((P.map (Int.castRingHom ℚ)).rootSet E) = P.natDegree := by
    rw [card_rootSet_eq_natDegree hPℚ_irr.separable Fact.out, hPℚ_deg]
  let _ : MulAction.IsPretransitive (P.map (Int.castRingHom ℚ)).Gal
      ((P.map (Int.castRingHom ℚ)).rootSet E) :=
    galAction_isPretransitive_of_irreducible hP hdeg E
  let _ : Fintype (P.map (Int.castRingHom ℚ)).Gal :=
    Fintype.ofFinite (P.map (Int.castRingHom ℚ)).Gal
  have horb : Fintype.card (MulAction.orbit (P.map (Int.castRingHom ℚ)).Gal r) = P.natDegree := by
    rw [← Nat.card_eq_fintype_card, MulAction.orbit_eq_univ (P.map (Int.castRingHom ℚ)).Gal r,
      Nat.card_congr (Equiv.Set.univ _), Nat.card_eq_fintype_card, hcard_roots]
  have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
    (P.map (Int.castRingHom ℚ)).Gal r
  rw [horb] at hos
  have hstab_eq : Nat.card {σ : (P.map (Int.castRingHom ℚ)).Gal //
        Gal.galActionHom (P.map (Int.castRingHom ℚ)) E σ r = r} =
      Fintype.card (MulAction.stabilizer (P.map (Int.castRingHom ℚ)).Gal r) := by
    rw [Nat.card_eq_fintype_card]; rfl
  have hgal_pos : 0 < Nat.card (P.map (Int.castRingHom ℚ)).Gal := by
    rw [Nat.card_pos_iff]; exact ⟨⟨1⟩, inferInstance⟩
  have hdeg_ne : (P.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg.ne'
  have hgal_ne : (Nat.card (P.map (Int.castRingHom ℚ)).Gal : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hgal_pos.ne'
  rw [rootFixProportion_def, hstab_eq, div_eq_div_iff hgal_ne hdeg_ne, one_mul]
  have hosR : (P.natDegree : ℝ) *
      (Fintype.card (MulAction.stabilizer (P.map (Int.castRingHom ℚ)).Gal r) : ℝ) =
      (Nat.card (P.map (Int.castRingHom ℚ)).Gal : ℝ) := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast hos
  linarith

private lemma rootFixProportion_eq_complex {P : ℤ[X]}
    {E : Type*} [Field E] [Algebra ℚ E]
    [Fact (((P.map (Int.castRingHom ℚ)).map (algebraMap ℚ E)).Splits)]
    (r : (P.map (Int.castRingHom ℚ)).rootSet E) :
    rootFixProportion P r =
      rootFixProportion P (Gal.rootsEquivRoots (P.map (Int.castRingHom ℚ)) E ℂ r) := by
  rw [rootFixProportion_def, rootFixProportion_def]
  congr 2
  refine Nat.card_congr (Equiv.subtypeEquivRight fun σ ↦ ?_)
  change σ • r = r ↔
    σ • Gal.rootsEquivRoots (P.map (Int.castRingHom ℚ)) E ℂ r =
      Gal.rootsEquivRoots (P.map (Int.castRingHom ℚ)) E ℂ r
  rw [Gal.smul_rootsEquivRoots, Equiv.apply_eq_iff_eq]

/-- **Double-counting identity for fixed-point densities.** For an irreducible polynomial
$P \in \mathbb{Z}[X]$ of degree $d > 0$ and any root $r$ of $P$, counting fixed-point pairs
$(\sigma, y) \in \mathrm{Gal}(P/\mathbb{Q}) \times \mathrm{Root}(P)$ by permutation fixed-point
counts versus by roots yields $\sum_{k=1}^d k \alpha_k = q d$. -/
theorem sum_mul_fixCount_density_eq {P : ℤ[X]} (hP : Irreducible P) (hdeg : 0 < P.natDegree)
    {E : Type*} [Field E] [Algebra ℚ E]
    [Fact (((P.map (Int.castRingHom ℚ)).map (algebraMap ℚ E)).Splits)]
    (r : (P.map (Int.castRingHom ℚ)).rootSet E) :
    (∑ k ∈ Finset.Icc 1 P.natDegree,
        (k : ℝ) *
          ((Nat.card {σ : (P.map (Int.castRingHom ℚ)).Gal //
              ((Gal.galActionHom (P.map (Int.castRingHom ℚ)) ℂ σ).fullCycleType).count 1 = k} :
                ℝ) /
            (Nat.card (P.map (Int.castRingHom ℚ)).Gal : ℝ))) =
      rootFixProportion P r * (P.natDegree : ℝ) := by
  classical
  let rℂ : (P.map (Int.castRingHom ℚ)).rootSet ℂ :=
    Gal.rootsEquivRoots (P.map (Int.castRingHom ℚ)) E ℂ r
  rw [rootFixProportion_eq_complex r, rootFixProportion_def]
  have hPℚ_irr : Irreducible (P.map (Int.castRingHom ℚ)) :=
    irreducible_map_rat_of_irreducible hP hdeg
  have hPℚ_deg : (P.map (Int.castRingHom ℚ)).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective Int.cast_injective P
  have hcard_roots : Fintype.card ((P.map (Int.castRingHom ℚ)).rootSet ℂ) = P.natDegree := by
    rw [card_rootSet_eq_natDegree hPℚ_irr.separable Fact.out, hPℚ_deg]
  let _ : Fintype (P.map (Int.castRingHom ℚ)).Gal :=
    Fintype.ofFinite (P.map (Int.castRingHom ℚ)).Gal
  set fixCount : (P.map (Int.castRingHom ℚ)).Gal → ℕ :=
    fun σ ↦ ((Gal.galActionHom (P.map (Int.castRingHom ℚ)) ℂ σ).fullCycleType).count 1
  have hfix_card : ∀ σ : (P.map (Int.castRingHom ℚ)).Gal,
      fixCount σ = (Finset.univ.filter fun y : (P.map (Int.castRingHom ℚ)).rootSet ℂ ↦
        Gal.galActionHom (P.map (Int.castRingHom ℚ)) ℂ σ y = y).card := fun σ ↦ by
    dsimp only [fixCount]
    rw [Equiv.Perm.count_one_fullCycleType, ← Equiv.Perm.card_subtype_apply_eq,
      Fintype.card_subtype]
  have hfix_le : ∀ σ : (P.map (Int.castRingHom ℚ)).Gal, fixCount σ ≤ P.natDegree := fun σ ↦ by
    rw [hfix_card, ← hcard_roots]; exact Finset.card_le_univ _
  have hnat :
      (∑ k ∈ Finset.Icc 1 P.natDegree,
          k * Nat.card {σ : (P.map (Int.castRingHom ℚ)).Gal // fixCount σ = k}) =
        Nat.card {σ : (P.map (Int.castRingHom ℚ)).Gal //
          Gal.galActionHom (P.map (Int.castRingHom ℚ)) ℂ σ rℂ = rℂ} * P.natDegree := by
    have h1 :
        (∑ k ∈ Finset.Icc 1 P.natDegree,
            k * Nat.card {σ : (P.map (Int.castRingHom ℚ)).Gal // fixCount σ = k}) =
          ∑ k ∈ Finset.range (P.natDegree + 1),
            k * (Finset.univ.filter fun σ : (P.map (Int.castRingHom ℚ)).Gal ↦
              fixCount σ = k).card := by
      have hsub : Finset.Icc 1 P.natDegree = (Finset.range (P.natDegree + 1)).erase 0 := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]; omega
      rw [hsub]
      simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr (Nat.succ_pos _)), zero_mul, add_zero]
    have h2 :
        (∑ k ∈ Finset.range (P.natDegree + 1),
            k * (Finset.univ.filter fun σ : (P.map (Int.castRingHom ℚ)).Gal ↦
              fixCount σ = k).card) =
          ∑ σ : (P.map (Int.castRingHom ℚ)).Gal, fixCount σ := by
      calc (∑ k ∈ Finset.range (P.natDegree + 1),
              k * (Finset.univ.filter fun σ : (P.map (Int.castRingHom ℚ)).Gal ↦
                fixCount σ = k).card)
          = ∑ k ∈ Finset.range (P.natDegree + 1),
              ∑ σ ∈ Finset.univ.filter (fun σ : (P.map (Int.castRingHom ℚ)).Gal ↦
                fixCount σ = k), fixCount σ := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.sum_congr rfl fun σ hσ ↦ (Finset.mem_filter.mp hσ).2, Finset.sum_const,
                smul_eq_mul, mul_comm]
        _ = ∑ σ : (P.map (Int.castRingHom ℚ)).Gal, fixCount σ :=
              Finset.sum_fiberwise_of_maps_to
                (fun σ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hfix_le σ))) _
    have h3 :
        (∑ σ : (P.map (Int.castRingHom ℚ)).Gal, fixCount σ) =
          ∑ y : (P.map (Int.castRingHom ℚ)).rootSet ℂ,
            (Finset.univ.filter fun σ : (P.map (Int.castRingHom ℚ)).Gal ↦
              Gal.galActionHom (P.map (Int.castRingHom ℚ)) ℂ σ y = y).card := by
      simp_rw [hfix_card, Finset.card_filter]
      exact Finset.sum_comm
    have h4 :
        (∑ y : (P.map (Int.castRingHom ℚ)).rootSet ℂ,
            (Finset.univ.filter fun σ : (P.map (Int.castRingHom ℚ)).Gal ↦
              Gal.galActionHom (P.map (Int.castRingHom ℚ)) ℂ σ y = y).card) =
          Nat.card {σ : (P.map (Int.castRingHom ℚ)).Gal //
            Gal.galActionHom (P.map (Int.castRingHom ℚ)) ℂ σ rℂ = rℂ} * P.natDegree := by
      have hterm : ∀ y : (P.map (Int.castRingHom ℚ)).rootSet ℂ,
          (Finset.univ.filter fun σ : (P.map (Int.castRingHom ℚ)).Gal ↦
            Gal.galActionHom (P.map (Int.castRingHom ℚ)) ℂ σ y = y).card =
            Nat.card {σ : (P.map (Int.castRingHom ℚ)).Gal //
              Gal.galActionHom (P.map (Int.castRingHom ℚ)) ℂ σ rℂ = rℂ} := fun y ↦ by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact card_stabilizer_root_eq hP hdeg y rℂ
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, hcard_roots, smul_eq_mul, mul_comm]
    exact h1.trans (h2.trans (h3.trans h4))
  calc (∑ k ∈ Finset.Icc 1 P.natDegree,
          (k : ℝ) * ((Nat.card {σ : (P.map (Int.castRingHom ℚ)).Gal // fixCount σ = k} : ℝ) /
            (Nat.card (P.map (Int.castRingHom ℚ)).Gal : ℝ)))
      = (∑ k ∈ Finset.Icc 1 P.natDegree,
          (k : ℝ) * (Nat.card {σ : (P.map (Int.castRingHom ℚ)).Gal // fixCount σ = k} : ℝ)) /
            (Nat.card (P.map (Int.castRingHom ℚ)).Gal : ℝ) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_div_assoc]
    _ = ((∑ k ∈ Finset.Icc 1 P.natDegree,
            k * Nat.card {σ : (P.map (Int.castRingHom ℚ)).Gal // fixCount σ = k} : ℕ) : ℝ) /
          (Nat.card (P.map (Int.castRingHom ℚ)).Gal : ℝ) := by
          push_cast; rfl
    _ = ((Nat.card {σ : (P.map (Int.castRingHom ℚ)).Gal //
            Gal.galActionHom (P.map (Int.castRingHom ℚ)) ℂ σ rℂ = rℂ} * P.natDegree : ℕ) : ℝ) /
          (Nat.card (P.map (Int.castRingHom ℚ)).Gal : ℝ) := by rw [hnat]
    _ = (Nat.card {σ : (P.map (Int.castRingHom ℚ)).Gal //
            Gal.galActionHom (P.map (Int.castRingHom ℚ)) ℂ σ rℂ = rℂ} : ℝ) /
          (Nat.card (P.map (Int.castRingHom ℚ)).Gal : ℝ) * (P.natDegree : ℝ) := by
          push_cast; rw [mul_div_right_comm]

/-- For an irreducible polynomial $P \in \mathbb{Z}[X]$ of positive degree, the root-fixing
proportion $q$ equals $1$ if and only if $\mathrm{Gal}(P / \mathbb{Q})$ is trivial. -/
theorem rootFixProportion_eq_one_iff_subsingleton_gal {P : ℤ[X]} (hP : Irreducible P)
    (hdeg : 0 < P.natDegree) {E : Type*} [Field E] [Algebra ℚ E]
    [Fact (((P.map (Int.castRingHom ℚ)).map (algebraMap ℚ E)).Splits)]
    (r : (P.map (Int.castRingHom ℚ)).rootSet E) :
    rootFixProportion P r = 1 ↔ Subsingleton (P.map (Int.castRingHom ℚ)).Gal := by
  classical
  let _ : Fintype (P.map (Int.castRingHom ℚ)).Gal :=
    Fintype.ofFinite (P.map (Int.castRingHom ℚ)).Gal
  have hgal_pos : 0 < Nat.card (P.map (Int.castRingHom ℚ)).Gal := by
    rw [Nat.card_pos_iff]; exact ⟨⟨1⟩, inferInstance⟩
  have hgal_ne : (Nat.card (P.map (Int.castRingHom ℚ)).Gal : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hgal_pos.ne'
  rw [rootFixProportion_def, div_eq_one_iff_eq hgal_ne, Nat.cast_inj]
  constructor
  · intro hcard
    have hfix_all : ∀ (y : (P.map (Int.castRingHom ℚ)).rootSet E)
        (σ : (P.map (Int.castRingHom ℚ)).Gal),
        Gal.galActionHom (P.map (Int.castRingHom ℚ)) E σ y = y := by
      intro y σ
      have hy_card : Nat.card {τ : (P.map (Int.castRingHom ℚ)).Gal //
            Gal.galActionHom (P.map (Int.castRingHom ℚ)) E τ y = y} =
          Nat.card (P.map (Int.castRingHom ℚ)).Gal :=
        (card_stabilizer_root_eq hP hdeg y r).trans hcard
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] at hy_card
      have hfilt : (Finset.univ.filter fun τ : (P.map (Int.castRingHom ℚ)).Gal ↦
            Gal.galActionHom (P.map (Int.castRingHom ℚ)) E τ y = y) =
          Finset.univ := Finset.eq_univ_of_card _ hy_card
      have hmem : σ ∈ Finset.univ.filter fun τ : (P.map (Int.castRingHom ℚ)).Gal ↦
          Gal.galActionHom (P.map (Int.castRingHom ℚ)) E τ y = y := by
        rw [hfilt]; exact Finset.mem_univ σ
      exact (Finset.mem_filter.mp hmem).2
    refine ⟨fun σ τ ↦ ?_⟩
    have hσ : σ = 1 := Gal.galActionHom_injective (P.map (Int.castRingHom ℚ)) E (by
      rw [map_one]; exact Equiv.Perm.ext fun y ↦ hfix_all y σ)
    have hτ : τ = 1 := Gal.galActionHom_injective (P.map (Int.castRingHom ℚ)) E (by
      rw [map_one]; exact Equiv.Perm.ext fun y ↦ hfix_all y τ)
    exact hσ.trans hτ.symm
  · intro hsub
    have h1 : ∀ σ : (P.map (Int.castRingHom ℚ)).Gal,
        Gal.galActionHom (P.map (Int.castRingHom ℚ)) E σ r = r := fun σ ↦ by
      rw [Subsingleton.elim σ 1, map_one]; rfl
    refine Nat.card_congr
      { toFun := Subtype.val
        invFun := fun σ ↦ ⟨σ, h1 σ⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }

/-- For an irreducible polynomial $P \in \mathbb{Z}[X]$ of positive degree, the root-fixing
proportion $q$ equals $1$ if and only if $\deg P = 1$. -/
theorem rootFixProportion_eq_one_iff_natDegree_eq_one {P : ℤ[X]} (hP : Irreducible P)
    (hdeg : 0 < P.natDegree) {E : Type*} [Field E] [Algebra ℚ E]
    [Fact (((P.map (Int.castRingHom ℚ)).map (algebraMap ℚ E)).Splits)]
    (r : (P.map (Int.castRingHom ℚ)).rootSet E) :
    rootFixProportion P r = 1 ↔ P.natDegree = 1 := by
  rw [rootFixProportion_eq_inv_natDegree hP hdeg r,
    div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hdeg.ne'), eq_comm]
  exact_mod_cast Iff.rfl

end RootIsotropyAndDoubleCounting

end Papers.arxiv_2211_10644
