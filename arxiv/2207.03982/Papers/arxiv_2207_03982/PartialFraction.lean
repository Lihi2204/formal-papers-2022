module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael W. Fisher, Gabriela Hug, Florian
   Dörfler, "Approximation by Simple Poles -- Part I: Density and Geometric Convergence Rate in
   Hardy Space", arXiv:2207.03982 (v1), https://arxiv.org/abs/2207.03982. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03982.TransferFunction

import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.RatFunc.Degree
import TauCeti.Analysis.Contour.PolarPart.PartialFraction

/-!
# Canonical Partial Fraction Decompositions and Simple-Pole Synthesis

Formalizes pole multiplicities (`poleMultiplicity`, `maxPoleMultiplicity`), canonical matrix
partial fraction coefficients (`pfdCoeff`) with conjugation symmetry and evaluation identity
(`eval_eq_pfd`), and real rational simple-pole synthesis (`simplePoleTransferFun`,
`simplePoleTransferFun_of_conjClosed`) on $\frac{1}{z}\mathcal{R}\mathcal{H}_\infty$.
-/

public section

noncomputable section

open Complex Filter Metric Polynomial Set Topology
open scoped BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_2207_03982

/-! ### 1. Scalar Partial Fraction and Real-Part Polynomial Helpers -/

section ScalarHelpers

private lemma eval_map_ofReal (p : ℝ[X]) (z : ℂ) :
    (p.map Complex.ofRealHom).eval z = Polynomial.aeval z p := by rw [Polynomial.eval_map]; congr 1
private lemma aeval_star_ofReal (p : ℝ[X]) (z : ℂ) :
    Polynomial.aeval (star z) p = star (Polynomial.aeval z p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, star_add, hp, hq]
  | monomial n a => simp [star_pow]
private lemma hasRootsInUnitDisk_of_dvd {p q : ℝ[X]} (hpq : p ∣ q)
    (hq : q.HasRootsInUnitDisk) : p.HasRootsInUnitDisk := by
  rw [Polynomial.hasRootsInUnitDisk_iff] at hq ⊢
  rintro z hz; rcases hpq with ⟨k, rfl⟩; exact hq z (by simp [hz])
private lemma rootMultiplicity_map_ofReal_star (p : ℝ[X]) (hp : p ≠ 0) (q : ℂ) :
    (p.map Complex.ofRealHom).rootMultiplicity (star q) =
      (p.map Complex.ofRealHom).rootMultiplicity q := by
  let P : ℂ[X] := p.map Complex.ofRealHom; have hP : P ≠ 0 := Polynomial.map_ne_zero hp
  have hconj : P.map (starRingEnd ℂ) = P := by
    rw [Polynomial.map_map]; congr 1; ext x; exact Complex.conj_ofReal x
  have hle : ∀ a : ℂ, P.rootMultiplicity a ≤ P.rootMultiplicity (star a) := fun a ↦ by
    rw [Polynomial.le_rootMultiplicity_iff hP]
    obtain ⟨Q, hQ⟩ := Polynomial.pow_rootMultiplicity_dvd P a
    have h1 := congrArg (Polynomial.map (starRingEnd ℂ)) hQ
    rw [hconj, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C] at h1
    exact ⟨Q.map (starRingEnd ℂ), h1⟩
  exact le_antisymm (by simpa using hle (star q)) (hle q)
private lemma isCoprime_X_sub_C_of_ne {q₁ q₂ : ℂ} (hne : q₁ ≠ q₂) :
    IsCoprime (X - C q₁) (X - C q₂) :=
  ⟨-C (q₁ - q₂)⁻¹, C (q₁ - q₂)⁻¹, by
    rw [← C.map_one, ← inv_mul_cancel₀ (sub_ne_zero.mpr hne), map_mul, map_sub]; ring⟩
private lemma prod_roots_eq_monic (D : ℂ[X]) (hD : D.Monic) :
    D = ∏ q ∈ D.roots.toFinset, (X - C q) ^ D.rootMultiplicity q := by
  classical
  have hcnt := Finset.prod_multiset_map_count D.roots (fun q : ℂ ↦ X - C q)
  conv_lhs => rw [(IsAlgClosed.splits D).eq_prod_roots_of_monic hD, hcnt]
  exact Finset.prod_congr rfl fun q _ ↦ by rw [Polynomial.count_roots D]

private theorem exists_unique_scalar_pfd (x : RatFunc ℝ) (hx : x.num.degree < x.denom.degree) :
    ∃! rem : (q : ℂ) → Fin ((x.denom.map Complex.ofRealHom).rootMultiplicity q) → ℂ,
      algebraMap ℂ[X] (RatFunc ℂ) (x.num.map Complex.ofRealHom) *
        ∏ q ∈ (x.denom.map Complex.ofRealHom).roots.toFinset,
          (algebraMap ℂ[X] (RatFunc ℂ) (X - C q))⁻¹ ^
            ((x.denom.map Complex.ofRealHom).rootMultiplicity q) =
        ∑ q ∈ (x.denom.map Complex.ofRealHom).roots.toFinset,
          ∑ k : Fin ((x.denom.map Complex.ofRealHom).rootMultiplicity q),
            algebraMap ℂ[X] (RatFunc ℂ) (C (rem q k)) *
              (algebraMap ℂ[X] (RatFunc ℂ) (X - C q))⁻¹ ^ (k.1 + 1) := by
  classical
  let f : ℂ[X] := x.num.map Complex.ofRealHom; let D : ℂ[X] := x.denom.map Complex.ofRealHom
  let Q : Finset ℂ := D.roots.toFinset; let n : ℂ → ℕ := fun q ↦ D.rootMultiplicity q
  let gi : ℂ → RatFunc ℂ := fun q ↦ (algebraMap ℂ[X] (RatFunc ℂ) (X - C q))⁻¹
  have hD_monic : D.Monic := (RatFunc.monic_denom x).map Complex.ofRealHom
  have hg : ∀ q ∈ Q, (X - C q).Monic := fun q _ ↦ Polynomial.monic_X_sub_C q
  have hgg : Set.Pairwise (Q : Set ℂ) fun q₁ q₂ ↦ IsCoprime (X - C q₁) (X - C q₂) :=
    fun _ _ _ _ hne ↦ isCoprime_X_sub_C_of_ne hne
  have hgi : ∀ q ∈ Q, gi q * algebraMap ℂ[X] (RatFunc ℂ) (X - C q) = 1 :=
    fun q _ ↦ inv_mul_cancel₀ (RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero q))
  obtain ⟨quo, remPoly, hdeg_rem, heq⟩ :=
    Polynomial.mul_prod_pow_inverse_eq_quo_add_sum_rem_mul_pow_inverse f hg hgg n hgi
  have hD_prod : D = ∏ q ∈ Q, (X - C q) ^ n q := prod_roots_eq_monic D hD_monic
  have hquo : quo = 0 := by
    have hmul := congrArg (· * ∏ q ∈ Q, algebraMap ℂ[X] (RatFunc ℂ) (X - C q) ^ n q) heq
    have hcanc1 : (∏ q ∈ Q, gi q ^ n q) *
        (∏ q ∈ Q, algebraMap ℂ[X] (RatFunc ℂ) (X - C q) ^ n q) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun q hq ↦ by rw [← mul_pow, hgi q hq, one_pow]
    have hterm : ∀ q ∈ Q, ∀ k : Fin (n q),
        (algebraMap ℂ[X] (RatFunc ℂ) (remPoly q k) * gi q ^ (k.1 + 1)) *
          (∏ q' ∈ Q, algebraMap ℂ[X] (RatFunc ℂ) (X - C q') ^ n q') =
        algebraMap ℂ[X] (RatFunc ℂ) (remPoly q k * (X - C q) ^ (n q - (k.1 + 1)) *
          ∏ q' ∈ Q.erase q, (X - C q') ^ n q') := fun q hq k ↦ by
      rw [← Finset.mul_prod_erase Q _ hq, ← mul_assoc,
        mul_assoc (algebraMap ℂ[X] (RatFunc ℂ) (remPoly q k))]
      have hpow : (X - C q) ^ n q = (X - C q) ^ (k.1 + 1) * (X - C q) ^ (n q - (k.1 + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [show gi q ^ (k.1 + 1) * algebraMap ℂ[X] (RatFunc ℂ) (X - C q) ^ n q =
        algebraMap ℂ[X] (RatFunc ℂ) ((X - C q) ^ (n q - (k.1 + 1))) by
          rw [← map_pow, hpow, map_mul, ← mul_assoc, map_pow, ← mul_pow, hgi q hq, one_pow,
            one_mul]]
      simp only [map_mul, map_prod, map_pow]
    rw [mul_assoc, hcanc1, mul_one, add_mul, Finset.sum_mul] at hmul
    simp_rw [Finset.sum_mul] at hmul
    set Srem := ∑ q ∈ Q, ∑ k : Fin (n q),
      remPoly q k * (X - C q) ^ (n q - (k.1 + 1)) * ∏ q' ∈ Q.erase q, (X - C q') ^ n q'
    have hpoly : f = quo * D + Srem := RatFunc.algebraMap_injective ℂ (by
      rw [hmul, map_add, map_mul, hD_prod, map_prod]; congr 1
      · simp only [map_pow]
      · rw [map_sum]; exact Finset.sum_congr rfl fun q hq ↦ by
          rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ hterm q hq k)
    have hdeg_D : D.degree = (∑ q ∈ Q, n q : ℕ) := by
      rw [hD_prod, Polynomial.degree_prod_of_monic Q _ fun q hq ↦ (hg q hq).pow (n q)]
      simp [Polynomial.degree_X_sub_C]
    have hdeg_Srem : Srem.degree < D.degree := by
      have hbot : ⊥ < D.degree := hdeg_D ▸ WithBot.bot_lt_coe _
      refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff hbot).2 fun q hq ↦
        (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff hbot).2 fun k _ ↦ ?_))
      have h1 : (remPoly q k).degree < 1 := by
        simpa [Polynomial.degree_X_sub_C] using hdeg_rem q hq k
      have h2 : ((X - C q) ^ (n q - (k.1 + 1))).degree = ((n q - (k.1 + 1) : ℕ) : WithBot ℕ) := by
        simp [Polynomial.degree_X_sub_C]
      have h3 : (∏ q' ∈ Q.erase q, (X - C q') ^ n q').degree =
          ((∑ q' ∈ Q.erase q, n q' : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_prod_of_monic (Q.erase q) _
          fun q' hq' ↦ (hg q' (Finset.mem_of_mem_erase hq')).pow (n q')]
        simp [Polynomial.degree_X_sub_C]
      refine (Polynomial.degree_mul_le _ _).trans_lt ((WithBot.add_lt_add_of_lt_of_le
        (h3 ▸ WithBot.natCast_ne_bot _)
        ((Polynomial.degree_mul_le _ _).trans_lt (WithBot.add_lt_add_of_lt_of_le
          (h2 ▸ WithBot.natCast_ne_bot _) h1 h2.le)) h3.le).trans_le ?_)
      rw [hdeg_D]; norm_cast; rw [← Finset.add_sum_erase Q n hq]; omega
    have hdeg_qd : (quo * D).degree < D.degree := by
      rw [show quo * D = f - Srem by linear_combination -hpoly]
      exact (Polynomial.degree_sub_le f Srem).trans_lt (max_lt (by
        rw [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective,
          Polynomial.degree_map_eq_of_injective Complex.ofReal_injective]; exact hx) hdeg_Srem)
    by_contra hq0
    rw [hD_monic.degree_mul, Polynomial.degree_eq_natDegree hq0,
      Polynomial.degree_eq_natDegree hD_monic.ne_zero, ← Nat.cast_add, Nat.cast_lt] at hdeg_qd
    omega
  have hrem_C : ∀ q ∈ Q, ∀ k : Fin (n q), remPoly q k = C ((remPoly q k).coeff 0) :=
    fun q hq k ↦ by
      by_cases hk0 : remPoly q k = 0; · simp [hk0]
      have hlt : (remPoly q k).degree < 1 := by
        simpa [Polynomial.degree_X_sub_C] using hdeg_rem q hq k
      rw [Polynomial.degree_eq_natDegree hk0, ← Nat.cast_one, Nat.cast_lt] at hlt
      exact Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  let rem₀ : (q : ℂ) → Fin (n q) → ℂ := fun q k ↦ if hq : q ∈ Q then (remPoly q k).coeff 0 else 0
  have hrem_sum : (∑ q ∈ Q, ∑ k : Fin (n q), algebraMap ℂ[X] (RatFunc ℂ) (remPoly q k) *
      gi q ^ (k.1 + 1)) = ∑ q ∈ Q, ∑ k : Fin (n q),
      algebraMap ℂ[X] (RatFunc ℂ) (C (rem₀ q k)) * gi q ^ (k.1 + 1) :=
    Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun k _ ↦ by
      simp only [rem₀, dite_eq_left hq, ← hrem_C q hq k]
  refine ⟨rem₀, by rw [heq, hquo, map_zero, zero_add, hrem_sum], fun rem' hrem' ↦ ?_⟩
  have hcdeg : ∀ (r : (q : ℂ) → Fin (n q) → ℂ) (q : ℂ), q ∈ Q → ∀ k : Fin (n q),
      (C (r q k)).degree < (X - C q).degree := fun _ _ _ _ ↦ by
    simpa [Polynomial.degree_X_sub_C] using
      Polynomial.degree_C_le.trans_lt (by norm_num : (0 : WithBot ℕ) < 1)
  have huniq := (Polynomial.quo_add_sum_rem_mul_pow_inverse_unique (K := RatFunc ℂ) hg hgg hgi
    (q₁ := 0) (q₂ := 0) (r₁ := fun q k ↦ C (rem' q k)) (r₂ := fun q k ↦ C (rem₀ q k))
    (hcdeg rem') (hcdeg rem₀)
    (by simp only [map_zero, zero_add]; rw [← hrem', heq, hquo, map_zero, zero_add, hrem_sum])).2
  ext q k; by_cases hq : q ∈ Q
  · exact Polynomial.C_inj.mp (congrFun (huniq q hq) k)
  · exact Fin.elim0 ((Polynomial.rootMultiplicity_eq_zero fun h ↦
      hq (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD_monic.ne_zero).mpr h))) ▸ k)

private def scalarPfdRem (x : RatFunc ℝ) (hx : x.num.degree < x.denom.degree) :
    (q : ℂ) → Fin ((x.denom.map Complex.ofRealHom).rootMultiplicity q) → ℂ :=
  Classical.choose (exists_unique_scalar_pfd x hx)
private lemma scalarPfdRem_spec (x : RatFunc ℝ) (hx : x.num.degree < x.denom.degree) :
    algebraMap ℂ[X] (RatFunc ℂ) (x.num.map Complex.ofRealHom) *
      ∏ q ∈ (x.denom.map Complex.ofRealHom).roots.toFinset,
        (algebraMap ℂ[X] (RatFunc ℂ) (X - C q))⁻¹ ^
          ((x.denom.map Complex.ofRealHom).rootMultiplicity q) =
      ∑ q ∈ (x.denom.map Complex.ofRealHom).roots.toFinset,
        ∑ k : Fin ((x.denom.map Complex.ofRealHom).rootMultiplicity q),
          algebraMap ℂ[X] (RatFunc ℂ) (C (scalarPfdRem x hx q k)) *
            (algebraMap ℂ[X] (RatFunc ℂ) (X - C q))⁻¹ ^ (k.1 + 1) :=
  (Classical.choose_spec (exists_unique_scalar_pfd x hx)).1
private lemma scalarPfdRem_star (x : RatFunc ℝ) (hx : x.num.degree < x.denom.degree)
    (q : ℂ) (k : Fin ((x.denom.map Complex.ofRealHom).rootMultiplicity q)) :
    scalarPfdRem x hx (star q) ⟨k.1, by
      rw [rootMultiplicity_map_ofReal_star x.denom (RatFunc.denom_ne_zero x) q]; exact k.2⟩ =
      star (scalarPfdRem x hx q k) := by
  let Q : Finset ℂ := (x.denom.map Complex.ofRealHom).roots.toFinset
  have hn_star : ∀ z, (x.denom.map Complex.ofRealHom).rootMultiplicity (star z) =
      (x.denom.map Complex.ofRealHom).rootMultiplicity z :=
    fun z ↦ rootMultiplicity_map_ofReal_star x.denom (RatFunc.denom_ne_zero x) z
  have hQ_star : ∀ z, star z ∈ Q ↔ z ∈ Q := fun z ↦ by
    simp only [Q, Multiset.mem_toFinset, Polynomial.mem_roots
      (Polynomial.map_ne_zero (RatFunc.denom_ne_zero x)), Polynomial.IsRoot.def, eval_map_ofReal,
      aeval_star_ofReal, star_eq_zero]
  let σP : ℂ[X] →+* ℂ[X] := Polynomial.mapRingHom (starRingEnd ℂ)
  have hσP_inj : Function.Injective σP :=
    Polynomial.map_injective (starRingEnd ℂ) (starRingEnd ℂ).injective
  let σR : RatFunc ℂ →+* RatFunc ℂ :=
    RatFunc.mapRingHom σP (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective σP hσP_inj)
  have hσR_alg : ∀ p : ℂ[X], σR (algebraMap ℂ[X] (RatFunc ℂ) p) =
      algebraMap ℂ[X] (RatFunc ℂ) (σP p) := fun p ↦ by
    simpa [σR, RatFunc.coe_mapRingHom_eq_coe_map] using RatFunc.map_apply_div
      σP (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective σP hσP_inj) p 1
  have hf_conj : σP (x.num.map Complex.ofRealHom) = x.num.map Complex.ofRealHom := by
    change (x.num.map Complex.ofRealHom).map (starRingEnd ℂ) = _
    rw [Polynomial.map_map]; congr 1; ext r; exact Complex.conj_ofReal r
  let rem' : (z : ℂ) → Fin ((x.denom.map Complex.ofRealHom).rootMultiplicity z) → ℂ :=
    fun z m ↦ star (scalarPfdRem x hx (star z) ⟨m.1, by rw [hn_star]; exact m.2⟩)
  have hcongr : ∀ {a b : ℂ} (_ : a = b) {idx : ℕ}
      (ha : idx < (x.denom.map Complex.ofRealHom).rootMultiplicity a)
      (hb : idx < (x.denom.map Complex.ofRealHom).rootMultiplicity b),
      scalarPfdRem x hx a ⟨idx, ha⟩ = scalarPfdRem x hx b ⟨idx, hb⟩ := by rintro a _ rfl _ _ _; rfl
  have hrem'_eq : rem' = scalarPfdRem x hx := by
    refine (exists_unique_scalar_pfd x hx).unique ?_ (scalarPfdRem_spec x hx)
    have hmap := congrArg σR (scalarPfdRem_spec x hx)
    rw [map_mul, map_prod, hσR_alg, hf_conj, show (∏ z ∈ Q,
        σR ((algebraMap ℂ[X] (RatFunc ℂ) (X - C z))⁻¹ ^
          ((x.denom.map Complex.ofRealHom).rootMultiplicity z))) =
        ∏ z ∈ Q, (algebraMap ℂ[X] (RatFunc ℂ) (X - C z))⁻¹ ^
          ((x.denom.map Complex.ofRealHom).rootMultiplicity z) from
      Finset.prod_bij (fun z _ ↦ star z) (fun z hz ↦ (hQ_star z).mpr hz)
        (fun _ _ _ _ h ↦ star_injective h)
        (fun z hz ↦ ⟨star z, (hQ_star z).mpr hz, star_star z⟩) fun z _ ↦ by
        rw [map_pow, map_inv₀, hσR_alg, hn_star]; simp [σP]] at hmap
    rw [hmap, map_sum]
    refine Finset.sum_bij (fun z _ ↦ star z) (fun z hz ↦ (hQ_star z).mpr hz)
      (fun _ _ _ _ h ↦ star_injective h)
      (fun z hz ↦ ⟨star z, (hQ_star z).mpr hz, star_star z⟩) fun z _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_bij (fun m _ ↦ ⟨m.1, by rw [hn_star]; exact m.2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun m _ ↦ ⟨⟨m.1, by rw [← hn_star z]; exact m.2⟩, Finset.mem_univ _, rfl⟩) fun m _ ↦ ?_
    rw [map_mul, map_pow, map_inv₀, hσR_alg, hσR_alg]
    simp only [σP, Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.map_sub,
      Polynomial.map_X, starRingEnd_apply, rem']
    rw [hcongr (star_star z)]
  have hk := congrFun (congrFun hrem'_eq (star q)) ⟨k.1, by rw [hn_star]; exact k.2⟩
  dsimp only [rem'] at hk; rw [hcongr (star_star q)] at hk; exact hk.symm
private lemma ratFunc_complex_eval_algebraMap_div (P Q : ℂ[X]) {z : ℂ} (hQ : Q.eval z ≠ 0) :
    RatFunc.eval (RingHom.id ℂ) z
      (algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q) = P.eval z / Q.eval z := by
  let u : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q
  have hu_den : u.denom.eval z ≠ 0 := fun h ↦
    hQ (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ (RatFunc.denom_div_dvd P Q) h)
  have hev : u.num.eval z * Q.eval z = P.eval z * u.denom.eval z := by
    simpa only [Polynomial.eval_mul] using congrArg (Polynomial.eval z)
      ((RatFunc.num_mul_eq_mul_denom_iff (fun h ↦ hQ (by simp [h]))).mpr rfl)
  exact (div_eq_div_iff hu_den hQ).mpr hev
private lemma denom_sum_eval_ne_zero {ι : Type*} (s : Finset ι) (F : ι → RatFunc ℂ)
    {z : ℂ} (hz : ∀ i ∈ s, (F i).denom.eval z ≠ 0) : (∑ i ∈ s, F i).denom.eval z ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; intro h0
    have hdvd := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (RingHom.id ℂ) z
      (RatFunc.denom_add_dvd (F a) (∑ i ∈ s, F i)) h0
    rcases mul_eq_zero.mp (by rwa [Polynomial.eval₂_mul] at hdvd) with ha0 | hs0
    · exact hz a (Finset.mem_insert_self a s) ha0
    · exact ih (fun i hi ↦ hz i (Finset.mem_insert_of_mem hi)) hs0
private lemma ratFunc_complex_eval_sum {ι : Type*} (s : Finset ι) (F : ι → RatFunc ℂ)
    {z : ℂ} (hz : ∀ i ∈ s, (F i).denom.eval z ≠ 0) :
    RatFunc.eval (RingHom.id ℂ) z (∑ i ∈ s, F i) =
      ∑ i ∈ s, RatFunc.eval (RingHom.id ℂ) z (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (RatFunc.eval_add (RingHom.id ℂ) z (hz a (Finset.mem_insert_self a s))
      (denom_sum_eval_ne_zero s F fun i hi ↦ hz i (Finset.mem_insert_of_mem hi))).trans
      (congrArg (_ + ·) (ih fun i hi ↦ hz i (Finset.mem_insert_of_mem hi)))
private def realPartPoly (f : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ f.support, Polynomial.monomial k (f.coeff k).re
private def simplePoleDenomC (P : Finset ℂ) : ℂ[X] := ∏ p ∈ P, (X - C p)
private def simplePoleNumC (P : Finset ℂ) (g : ℂ → ℂ) : ℂ[X] :=
  ∑ p ∈ P, C (g p) * ∏ q ∈ P.erase p, (X - C q)
private def simplePoleEntry (P : Finset ℂ) (g : ℂ → ℂ) : RatFunc ℝ :=
  algebraMap ℝ[X] (RatFunc ℝ) (realPartPoly (simplePoleNumC P g)) /
    algebraMap ℝ[X] (RatFunc ℝ) (realPartPoly (simplePoleDenomC P))
private lemma realPartPoly_map_ofReal {f : ℂ[X]} (hf : f.map (starRingEnd ℂ) = f) :
    (realPartPoly f).map Complex.ofRealHom = f := by
  ext k
  have him : (f.coeff k).im = 0 := Complex.conj_eq_iff_im.mp
    (by simpa [Polynomial.coeff_map] using congrArg (fun p : ℂ[X] ↦ p.coeff k) hf)
  have hre : (realPartPoly f).coeff k = (f.coeff k).re := by
    rw [realPartPoly]; change (Polynomial.lcoeff ℝ k) _ = _; rw [map_sum]
    simp_rw [Polynomial.lcoeff_apply]
    by_cases hk : k ∈ f.support
    · rw [Finset.sum_eq_single k
        (fun j _ hjk ↦ by simp [Polynomial.coeff_monomial, hjk.symm])
        (fun h ↦ absurd hk h)]
      simp [Polynomial.coeff_monomial]
    · have hfk : f.coeff k = 0 := by_contra fun h ↦ hk (Polynomial.mem_support_iff.mpr h)
      rw [hfk, Complex.zero_re]
      exact Finset.sum_eq_zero fun j hj ↦ by
        have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
        simp [Polynomial.coeff_monomial, hjk.symm]
  rw [Polynomial.coeff_map, hre]; exact Complex.ext rfl him.symm
private lemma simplePoleDenomC_conj {P : Finset ℂ} (hP : ∀ p ∈ P, star p ∈ P) :
    (simplePoleDenomC P).map (starRingEnd ℂ) = simplePoleDenomC P := by
  simp only [simplePoleDenomC, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, starRingEnd_apply]
  exact Finset.prod_bij (fun p _ ↦ star p) hP (fun _ _ _ _ h ↦ star_injective h)
    (fun q hq ↦ ⟨star q, hP q hq, star_star q⟩) (fun _ _ ↦ rfl)
private lemma simplePoleNumC_conj {P : Finset ℂ} (hP : ∀ p ∈ P, star p ∈ P)
    {g : ℂ → ℂ} (hg : ∀ p ∈ P, g (star p) = star (g p)) :
    (simplePoleNumC P g).map (starRingEnd ℂ) = simplePoleNumC P g := by
  simp only [simplePoleNumC, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_prod,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, starRingEnd_apply]
  refine Finset.sum_bij (fun p _ ↦ star p) hP (fun _ _ _ _ h ↦ star_injective h)
    (fun q hq ↦ ⟨star q, hP q hq, star_star q⟩) fun p hp ↦ ?_
  rw [← hg p hp]; congr 1
  refine Finset.prod_bij (fun q _ ↦ star q) (fun q hq ↦ ?_) (fun _ _ _ _ h ↦ star_injective h)
    (fun q hq ↦ ⟨star q, ?_, star_star q⟩) (fun _ _ ↦ rfl)
  · rw [Finset.mem_erase] at hq ⊢; exact ⟨fun h ↦ hq.1 (star_injective h), hP q hq.2⟩
  · rw [Finset.mem_erase] at hq ⊢; exact ⟨fun h ↦ hq.1 (by simpa using congrArg star h), hP q hq.2⟩
private lemma simplePoleDenomR_ne_zero {P : Finset ℂ} (hP_conj : ∀ p ∈ P, star p ∈ P) :
    realPartPoly (simplePoleDenomC P) ≠ 0 := fun h ↦ by
  have h0 := (realPartPoly_map_ofReal (simplePoleDenomC_conj hP_conj)).symm
  rw [h, Polynomial.map_zero] at h0
  exact (Polynomial.monic_prod_of_monic P _ fun p _ ↦ Polynomial.monic_X_sub_C p).ne_zero h0

private theorem simplePoleDenomR_hasRootsInUnitDisk {P : Finset ℂ}
    (hP_disk : (P : Set ℂ) ⊆ Complex.openUnitDisk) (hP_conj : ∀ p ∈ P, star p ∈ P) :
    (realPartPoly (simplePoleDenomC P)).HasRootsInUnitDisk := by
  rw [Polynomial.hasRootsInUnitDisk_iff]; intro z hz
  rw [← eval_map_ofReal, realPartPoly_map_ofReal (simplePoleDenomC_conj hP_conj),
    simplePoleDenomC, Polynomial.eval_prod] at hz
  obtain ⟨p, hp, hzp⟩ := Finset.prod_eq_zero_iff.mp hz
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hzp
  exact Complex.mem_openUnitDisk_iff.mp (hP_disk (hzp ▸ hp))

private theorem simplePoleEntry_strictlyProper {P : Finset ℂ} (hP_conj : ∀ p ∈ P, star p ∈ P)
    {g : ℂ → ℂ} (hg_conj : ∀ p ∈ P, g (star p) = star (g p)) :
    (simplePoleEntry P g).num.degree < (simplePoleEntry P g).denom.degree := by
  let NR := realPartPoly (simplePoleNumC P g); let DR := realPartPoly (simplePoleDenomC P)
  have hDR_map := realPartPoly_map_ofReal (simplePoleDenomC_conj hP_conj)
  have hNR_map := realPartPoly_map_ofReal (simplePoleNumC_conj hP_conj hg_conj)
  have hDR_ne := simplePoleDenomR_ne_zero hP_conj
  by_cases hNR0 : NR = 0
  · have hNR0' : realPartPoly (simplePoleNumC P g) = 0 := hNR0
    have h0 : simplePoleEntry P g = 0 := by
      rw [simplePoleEntry, hNR0', map_zero, zero_div]
    rw [h0]; simp
  have hdeg_lt : NR.natDegree < DR.natDegree := by
    have hDC_monic : (simplePoleDenomC P).Monic :=
      Polynomial.monic_prod_of_monic P _ fun p _ ↦ Polynomial.monic_X_sub_C p
    have hD_deg : (simplePoleDenomC P).degree = (P.card : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hDC_monic.ne_zero, simplePoleDenomC,
        Polynomial.natDegree_prod_of_monic P _ fun p _ ↦ Polynomial.monic_X_sub_C p]; simp
    have hN_deg : (simplePoleNumC P g).degree < (simplePoleDenomC P).degree := by
      rw [hD_deg]; rcases P.eq_empty_or_nonempty with rfl | hne; · simp [simplePoleNumC]
      refine (Polynomial.degree_sum_le _ _).trans_lt
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe P.card)).2 fun p hp ↦ ?_)
      have hm : (∏ q ∈ P.erase p, (X - C q)).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun q _ ↦ Polynomial.monic_X_sub_C q
      have h2 : (∏ q ∈ P.erase p, (X - C q)).degree = ((P.card - 1 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hm.ne_zero, Polynomial.natDegree_prod_of_monic _ _
          fun q _ ↦ Polynomial.monic_X_sub_C q]; simp [Finset.card_erase_of_mem hp]
      refine (Polynomial.degree_mul_le _ _).trans_lt
        ((add_le_add Polynomial.degree_C_le h2.le).trans_lt ?_)
      rw [zero_add]; exact WithBot.coe_lt_coe.mpr (Nat.sub_lt hne.card_pos one_pos)
    rwa [← hNR_map, Polynomial.degree_map_eq_of_injective Complex.ofReal_injective,
      ← hDR_map, Polynomial.degree_map_eq_of_injective Complex.ofReal_injective,
      Polynomial.degree_eq_natDegree hNR0, Polynomial.degree_eq_natDegree hDR_ne, Nat.cast_lt]
      at hN_deg
  have hr_ne : simplePoleEntry P g ≠ 0 :=
    div_ne_zero (RatFunc.algebraMap_ne_zero hNR0) (RatFunc.algebraMap_ne_zero hDR_ne)
  have hnd : (simplePoleEntry P g).num * DR = NR * (simplePoleEntry P g).denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hDR_ne).mpr rfl
  have hnat : (simplePoleEntry P g).num.natDegree + DR.natDegree =
      NR.natDegree + (simplePoleEntry P g).denom.natDegree := by
    rw [← Polynomial.natDegree_mul (RatFunc.num_ne_zero hr_ne) hDR_ne, hnd,
      Polynomial.natDegree_mul hNR0 (RatFunc.denom_ne_zero _)]
  rw [Polynomial.degree_eq_natDegree (RatFunc.num_ne_zero hr_ne),
    Polynomial.degree_eq_natDegree (RatFunc.denom_ne_zero _), Nat.cast_lt]; omega

private lemma eval_simplePoleEntry {P : Finset ℂ} (hP_conj : ∀ p ∈ P, star p ∈ P)
    {g : ℂ → ℂ} (hg_conj : ∀ p ∈ P, g (star p) = star (g p)) {z : ℂ} (hz : z ∉ P) :
    RatFunc.eval Complex.ofRealHom z (simplePoleEntry P g) = ∑ p ∈ P, (z - p)⁻¹ * g p := by
  have hDR_map := realPartPoly_map_ofReal (simplePoleDenomC_conj hP_conj)
  have hNR_map := realPartPoly_map_ofReal (simplePoleNumC_conj hP_conj hg_conj)
  have hDR_ne := simplePoleDenomR_ne_zero hP_conj
  have hD_eval : (realPartPoly (simplePoleDenomC P)).eval₂ Complex.ofRealHom z =
      ∏ p ∈ P, (z - p) := by
    rw [← Polynomial.eval_map, hDR_map, simplePoleDenomC, Polynomial.eval_prod]; simp
  have hD_ne0 : (realPartPoly (simplePoleDenomC P)).eval₂ Complex.ofRealHom z ≠ 0 := by
    rw [hD_eval, Finset.prod_ne_zero_iff]; exact fun p hp ↦ sub_ne_zero.mpr fun h ↦ hz (h ▸ hp)
  have hN_eval : (realPartPoly (simplePoleNumC P g)).eval₂ Complex.ofRealHom z =
      ∑ p ∈ P, g p * ∏ q ∈ P.erase p, (z - q) := by
    rw [← Polynomial.eval_map, hNR_map, simplePoleNumC, ← Polynomial.coe_evalRingHom z, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [Polynomial.coe_evalRingHom, Polynomial.eval_prod]
  have hr_den : (simplePoleEntry P g).denom.eval₂ Complex.ofRealHom z ≠ 0 := fun h ↦
    hD_ne0 (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ (RatFunc.denom_div_dvd _ _) h)
  have hev := congrArg (Polynomial.eval₂ Complex.ofRealHom z)
    ((RatFunc.num_mul_eq_mul_denom_iff hDR_ne).mpr rfl :
      (simplePoleEntry P g).num * realPartPoly (simplePoleDenomC P) =
        realPartPoly (simplePoleNumC P g) * (simplePoleEntry P g).denom)
  simp only [Polynomial.eval₂_mul] at hev
  change (simplePoleEntry P g).num.eval₂ Complex.ofRealHom z /
      (simplePoleEntry P g).denom.eval₂ Complex.ofRealHom z = _
  rw [(div_eq_div_iff hr_den hD_ne0).mpr hev, hN_eval, hD_eval, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← Finset.mul_prod_erase P (fun q ↦ z - q) hp]
  have hp_ne : z - p ≠ 0 := sub_ne_zero.mpr fun h ↦ hz (h ▸ hp)
  have hprod_ne : ∏ q ∈ P.erase p, (z - q) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    fun q hq ↦ sub_ne_zero.mpr fun h ↦ hz (h ▸ Finset.mem_of_mem_erase hq)
  field_simp [hp_ne, hprod_ne]

private lemma rootMultiplicity_prod_X_sub_C_le_one (P : Finset ℂ) (q : ℂ) :
    (∏ p ∈ P, (X - C p)).rootMultiplicity q ≤ 1 := by
  classical
  by_cases hq : q ∈ P
  · rw [← Finset.mul_prod_erase P (fun p ↦ X - C p) hq, mul_comm, ← pow_one (X - C q),
      Polynomial.rootMultiplicity_mul_X_sub_C_pow
        (Finset.prod_ne_zero_iff.mpr fun p _ ↦ Polynomial.X_sub_C_ne_zero p),
      Polynomial.rootMultiplicity_eq_zero (by
        rw [Polynomial.IsRoot.def, Polynomial.eval_prod, ← ne_eq, Finset.prod_ne_zero_iff]
        intro p hp; simp [sub_ne_zero.mpr (Finset.ne_of_mem_erase hp).symm])]
  · rw [Polynomial.rootMultiplicity_eq_zero (by
      rw [Polynomial.IsRoot.def, Polynomial.eval_prod, ← ne_eq, Finset.prod_ne_zero_iff]
      intro p hp; simp [sub_ne_zero.mpr fun h : q = p ↦ hq (h ▸ hp)])]
    exact zero_le_one

end ScalarHelpers

/-! ### 2. Pole Multiplicities and Canonical Partial Fraction Decomposition -/

namespace StrictlyProperTransferFun

variable {mHat nHat : Type*} [Fintype mHat] [Fintype nHat]

/-- The multiplicity of `q : ℂ` as a pole of `S : StrictlyProperTransferFun mHat nHat`. -/
def poleMultiplicity (S : StrictlyProperTransferFun mHat nHat) (q : ℂ) : ℕ :=
  Finset.univ.sup fun p : mHat × nHat ↦
    ((S.entry p.1 p.2).denom.map Complex.ofRealHom).rootMultiplicity q
/-- Definitional expansion of `StrictlyProperTransferFun.poleMultiplicity`. -/
theorem poleMultiplicity_def (S : StrictlyProperTransferFun mHat nHat) (q : ℂ) :
    S.poleMultiplicity q = Finset.univ.sup fun p : mHat × nHat ↦
      ((S.entry p.1 p.2).denom.map Complex.ofRealHom).rootMultiplicity q := by rfl

/-- `q` has positive pole multiplicity in `S` if and only if `q ∈ S.poles`. -/
theorem poleMultiplicity_pos_iff (S : StrictlyProperTransferFun mHat nHat) (q : ℂ) :
    0 < S.poleMultiplicity q ↔ q ∈ S.poles := by
  rw [poleMultiplicity_def, S.mem_poles_iff, Finset.lt_sup_iff]
  simp only [Finset.mem_univ, true_and, Prod.exists]
  exact exists₂_congr fun i j ↦ by
    rw [Polynomial.rootMultiplicity_pos (Polynomial.map_ne_zero (RatFunc.denom_ne_zero _)),
      Polynomial.IsRoot.def, eval_map_ofReal]
/-- Every `q ∉ S.poles` has zero pole multiplicity. -/
theorem poleMultiplicity_eq_zero_of_not_mem (S : StrictlyProperTransferFun mHat nHat)
    {q : ℂ} (hq : q ∉ S.poles) : S.poleMultiplicity q = 0 :=
  Nat.eq_zero_of_not_pos ((S.poleMultiplicity_pos_iff q).not.mpr hq)
/-- Conjugation symmetry of `S.poleMultiplicity`. -/
theorem poleMultiplicity_star (S : StrictlyProperTransferFun mHat nHat) (q : ℂ) :
    S.poleMultiplicity (star q) = S.poleMultiplicity q := by
  simp only [poleMultiplicity_def]
  exact Finset.sup_congr rfl fun p _ ↦
    rootMultiplicity_map_ofReal_star (S.entry p.1 p.2).denom (RatFunc.denom_ne_zero _) q
/-- The maximum pole multiplicity across all complex poles of `S`. -/
def maxPoleMultiplicity (S : StrictlyProperTransferFun mHat nHat) : ℕ :=
  S.poles.sup S.poleMultiplicity
/-- Definitional expansion of `StrictlyProperTransferFun.maxPoleMultiplicity`. -/
theorem maxPoleMultiplicity_def (S : StrictlyProperTransferFun mHat nHat) :
    S.maxPoleMultiplicity = S.poles.sup S.poleMultiplicity := by rfl
/-- Every point `q : ℂ` has pole multiplicity bounded by `S.maxPoleMultiplicity`. -/
theorem poleMultiplicity_le_maxPoleMultiplicity (S : StrictlyProperTransferFun mHat nHat) (q : ℂ) :
    S.poleMultiplicity q ≤ S.maxPoleMultiplicity := by
  by_cases hq : q ∈ S.poles
  · rw [maxPoleMultiplicity_def]; exact Finset.le_sup hq
  · rw [S.poleMultiplicity_eq_zero_of_not_mem hq]; exact Nat.zero_le _
/-- `S.maxPoleMultiplicity = 0` if and only if `S = 0`. -/
@[simp] theorem maxPoleMultiplicity_eq_zero_iff (S : StrictlyProperTransferFun mHat nHat) :
    S.maxPoleMultiplicity = 0 ↔ S = 0 := by
  rw [maxPoleMultiplicity_def, ← Nat.le_zero, Finset.sup_le_iff, ← S.poles_eq_empty_iff,
    Finset.eq_empty_iff_forall_notMem]
  exact forall_congr' fun q ↦
    ⟨fun h hq ↦ absurd (Nat.le_zero.mp (h hq)) ((S.poleMultiplicity_pos_iff q).mpr hq).ne',
      fun h hq ↦ absurd hq h⟩
/-- `0 < S.maxPoleMultiplicity` if and only if `S ≠ 0`. -/
theorem maxPoleMultiplicity_pos_iff (S : StrictlyProperTransferFun mHat nHat) :
    0 < S.maxPoleMultiplicity ↔ S ≠ 0 :=
  Nat.pos_iff_ne_zero.trans (not_congr S.maxPoleMultiplicity_eq_zero_iff)
/-- Every nonzero strictly proper transfer function attains `S.maxPoleMultiplicity` at some pole
`q ∈ S.poles`. -/
theorem exists_mem_poles_poleMultiplicity_eq_maxPoleMultiplicity
    {S : StrictlyProperTransferFun mHat nHat} (hS : S ≠ 0) :
    ∃ q ∈ S.poles, S.poleMultiplicity q = S.maxPoleMultiplicity := by
  obtain ⟨q, hq, hmax⟩ := S.poles.exists_max_image S.poleMultiplicity (S.poles_nonempty_iff.mpr hS)
  rw [maxPoleMultiplicity_def]; exact ⟨q, hq, le_antisymm (Finset.le_sup hq) (Finset.sup_le hmax)⟩
/-- Canonical partial fraction coefficient matrix $G_{(q,j)}^*$ of `S` at pole `q : ℂ` and
order `j : ℕ` (`1 ≤ j ≤ S.poleMultiplicity q`, and `0` otherwise). -/
def pfdCoeff (S : StrictlyProperTransferFun mHat nHat) (q : ℂ) (j : ℕ) : Matrix mHat nHat ℂ :=
  Matrix.of fun i l ↦
    if _ : j = 0 then 0
    else if hj : j ≤ ((S.entry i l).denom.map Complex.ofRealHom).rootMultiplicity q then
      scalarPfdRem (S.entry i l) (S.strictlyProper i l) q ⟨j - 1, by omega⟩
    else 0
/-- Conjugation symmetry of canonical partial fraction coefficients:
`S.pfdCoeff (star q) j = (S.pfdCoeff q j).map star`. -/
theorem pfdCoeff_star (S : StrictlyProperTransferFun mHat nHat) (q : ℂ) (j : ℕ) :
    S.pfdCoeff (star q) j = (S.pfdCoeff q j).map star := by
  ext i l; simp only [pfdCoeff, Matrix.of_apply, Matrix.map_apply]
  have hn := rootMultiplicity_map_ofReal_star (S.entry i l).denom (RatFunc.denom_ne_zero _) q
  by_cases hj0 : j = 0; · simp [hj0]
  simp only [hj0, ↓reduceDIte]
  by_cases hj : j ≤ ((S.entry i l).denom.map Complex.ofRealHom).rootMultiplicity q
  · rw [dite_eq_left (hn ▸ hj), dite_eq_left hj]
    exact scalarPfdRem_star (S.entry i l) (S.strictlyProper i l) q ⟨j - 1, by omega⟩
  · rw [dite_eq_right (hn ▸ hj), dite_eq_right hj, star_zero]
/-- Zeroth-order partial fraction coefficients vanish. -/
@[simp] theorem pfdCoeff_eq_zero_of_zero (S : StrictlyProperTransferFun mHat nHat) (q : ℂ) :
    S.pfdCoeff q 0 = 0 := by ext i l; simp [pfdCoeff]
/-- Partial fraction coefficients vanish for orders strictly exceeding `S.poleMultiplicity q`. -/
theorem pfdCoeff_eq_zero_of_gt (S : StrictlyProperTransferFun mHat nHat) {q : ℂ} {j : ℕ}
    (hj : S.poleMultiplicity q < j) : S.pfdCoeff q j = 0 := by
  ext i l; simp only [pfdCoeff, Matrix.of_apply, Matrix.zero_apply]
  have hle : ((S.entry i l).denom.map Complex.ofRealHom).rootMultiplicity q ≤
      S.poleMultiplicity q := by
    rw [poleMultiplicity_def]
    exact Finset.le_sup (f := fun p : mHat × nHat ↦
      ((S.entry p.1 p.2).denom.map Complex.ofRealHom).rootMultiplicity q) (Finset.mem_univ (i, l))
  have hnot : ¬ j ≤ ((S.entry i l).denom.map Complex.ofRealHom).rootMultiplicity q := by omega
  split_ifs <;> rfl
/-- Partial fraction coefficients of the zero transfer function vanish. -/
@[simp] theorem zero_pfdCoeff (q : ℂ) (j : ℕ) :
    (0 : StrictlyProperTransferFun mHat nHat).pfdCoeff q j = 0 := by
  rcases eq_or_ne j 0 with rfl | hj
  · exact pfdCoeff_eq_zero_of_zero 0 q
  · exact pfdCoeff_eq_zero_of_gt 0
      (by rw [poleMultiplicity_eq_zero_of_not_mem 0 (by simp)]; exact Nat.pos_of_ne_zero hj)

/-- Canonical partial fraction decomposition of $S \in \frac{1}{z}\mathcal{R}\mathcal{H}_\infty$:
for every `z ∉ S.poles`, `S.eval z = ∑ q ∈ S.poles, ∑ j ∈ Icc 1 (m_q), (z - q) ^ (-j) • G_{q,j}`. -/
theorem eval_eq_pfd (S : StrictlyProperTransferFun mHat nHat) {z : ℂ} (hz : z ∉ S.poles) :
    S.eval z = ∑ q ∈ S.poles, ∑ j ∈ Finset.Icc 1 (S.poleMultiplicity q),
      ((z - q) ^ j)⁻¹ • S.pfdCoeff q j := by
  classical
  ext i l; simp only [eval_apply]
  let x := S.entry i l; have hx := S.strictlyProper i l
  let f : ℂ[X] := x.num.map Complex.ofRealHom; let D : ℂ[X] := x.denom.map Complex.ofRealHom
  let Q : Finset ℂ := D.roots.toFinset; let n : ℂ → ℕ := fun q ↦ D.rootMultiplicity q
  have hQ_sub : Q ⊆ S.poles := fun q hq ↦ (S.mem_poles_iff q).mpr ⟨i, l,
    (eval_map_ofReal _ _).symm.trans ((Polynomial.mem_roots
      (Polynomial.map_ne_zero (RatFunc.denom_ne_zero x))).mp (Multiset.mem_toFinset.mp hq))⟩
  have hD_eval : D.eval z ≠ 0 := fun h0 ↦ hz ((S.mem_poles_iff z).mpr
    ⟨i, l, (eval_map_ofReal _ _).symm.trans h0⟩)
  have hzq_ne : ∀ q ∈ Q, z - q ≠ 0 := fun q hq h0 ↦ hz (hQ_sub (sub_eq_zero.mp h0 ▸ hq))
  have hrat_eq : algebraMap ℂ[X] (RatFunc ℂ) f / algebraMap ℂ[X] (RatFunc ℂ) D =
      ∑ q ∈ Q, ∑ k : Fin (n q),
        algebraMap ℂ[X] (RatFunc ℂ) (C (scalarPfdRem x hx q k)) /
          algebraMap ℂ[X] (RatFunc ℂ) ((X - C q) ^ (k.1 + 1)) := by
    rw [div_eq_mul_inv, prod_roots_eq_monic D ((RatFunc.monic_denom x).map Complex.ofRealHom),
      map_prod, ← Finset.prod_inv_distrib,
      show (∏ q ∈ Q, (algebraMap ℂ[X] (RatFunc ℂ) ((X - C q) ^ n q))⁻¹) =
        ∏ q ∈ Q, (algebraMap ℂ[X] (RatFunc ℂ) (X - C q))⁻¹ ^ n q from
        Finset.prod_congr rfl fun q _ ↦ by rw [map_pow, inv_pow],
      scalarPfdRem_spec x hx]
    exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [div_eq_mul_inv, map_pow, inv_pow]
  have hterm_den : ∀ q ∈ Q, ∀ k : Fin (n q),
      (algebraMap ℂ[X] (RatFunc ℂ) (C (scalarPfdRem x hx q k)) /
        algebraMap ℂ[X] (RatFunc ℂ) ((X - C q) ^ (k.1 + 1))).denom.eval z ≠ 0 :=
    fun q hq k h0 ↦ pow_ne_zero (k.1 + 1) (hzq_ne q hq) (by
      simpa using Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (RingHom.id ℂ) z
        (RatFunc.denom_div_dvd _ _) h0)
  have hev_eq := congrArg (RatFunc.eval (RingHom.id ℂ) z) hrat_eq
  rw [ratFunc_complex_eval_algebraMap_div f D hD_eval,
    ratFunc_complex_eval_sum Q _ fun q hq ↦ denom_sum_eval_ne_zero Finset.univ _
      fun k _ ↦ hterm_den q hq k,
    show f.eval z / D.eval z = RatFunc.eval Complex.ofRealHom z x by
      simp [RatFunc.eval, f, D, Polynomial.eval_map]] at hev_eq
  rw [hev_eq]
  have hinner : ∀ q ∈ Q,
      RatFunc.eval (RingHom.id ℂ) z (∑ k : Fin (n q),
        algebraMap ℂ[X] (RatFunc ℂ) (C (scalarPfdRem x hx q k)) /
          algebraMap ℂ[X] (RatFunc ℂ) ((X - C q) ^ (k.1 + 1))) =
      ∑ j ∈ Finset.Icc 1 (S.poleMultiplicity q), ((z - q) ^ j)⁻¹ * S.pfdCoeff q j i l := by
    intro q hq
    rw [ratFunc_complex_eval_sum Finset.univ _ fun k _ ↦ hterm_den q hq k]
    simp_rw [show ∀ k : Fin (n q), RatFunc.eval (RingHom.id ℂ) z
        (algebraMap ℂ[X] (RatFunc ℂ) (C (scalarPfdRem x hx q k)) /
          algebraMap ℂ[X] (RatFunc ℂ) ((X - C q) ^ (k.1 + 1))) =
        ((z - q) ^ (k.1 + 1))⁻¹ * S.pfdCoeff q (k.1 + 1) i l from fun k ↦ by
      rw [ratFunc_complex_eval_algebraMap_div _ _ (by simp [pow_ne_zero _ (hzq_ne q hq)])]
      simp only [Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        div_eq_mul_inv, mul_comm, pfdCoeff, Matrix.of_apply]
      rw [dite_eq_right (Nat.succ_ne_zero k.1), dite_eq_left (by omega : k.1 + 1 ≤ n q)]; rfl]
    rw [Finset.sum_bij (g := fun j ↦ ((z - q) ^ j)⁻¹ * S.pfdCoeff q j i l) (fun k _ ↦ k.1 + 1)
      (fun k _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, k.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
      (fun j hj ↦ ⟨⟨j - 1, by have := Finset.mem_Icc.mp hj; omega⟩, Finset.mem_univ _,
        Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1⟩) (fun _ _ ↦ rfl)]
    have hn_le : n q ≤ S.poleMultiplicity q := by
      rw [poleMultiplicity_def]
      exact Finset.le_sup (f := fun p : mHat × nHat ↦
        ((S.entry p.1 p.2).denom.map Complex.ofRealHom).rootMultiplicity q) (Finset.mem_univ (i, l))
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hn_le) fun j hj hj_not ↦ ?_
    rw [Finset.mem_Icc] at hj hj_not; push Not at hj_not
    have hj_gt : ((S.entry i l).denom.map Complex.ofRealHom).rootMultiplicity q < j := hj_not hj.1
    simp [pfdCoeff, Nat.ne_of_gt hj.1, not_le.mpr hj_gt]
  rw [Finset.sum_congr rfl hinner]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_subset hQ_sub fun q _ hq_not ↦ Finset.sum_eq_zero fun j hj ↦ ?_
  have hn0 : ((S.entry i l).denom.map Complex.ofRealHom).rootMultiplicity q = 0 :=
    Polynomial.rootMultiplicity_eq_zero fun hr ↦ hq_not (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (Polynomial.map_ne_zero (RatFunc.denom_ne_zero x))).mpr hr))
  simp [pfdCoeff, Nat.ne_of_gt (Finset.mem_Icc.mp hj).1, hn0]

/-- Canonical partial fraction decomposition of `S` for `1 ≤ ‖z‖`. -/
theorem eval_eq_pfd_of_one_le_norm (S : StrictlyProperTransferFun mHat nHat) {z : ℂ}
    (hz : 1 ≤ ‖z‖) : S.eval z = ∑ q ∈ S.poles, ∑ j ∈ Finset.Icc 1 (S.poleMultiplicity q),
      ((z - q) ^ j)⁻¹ • S.pfdCoeff q j :=
  S.eval_eq_pfd fun hmem ↦ by
    linarith [Complex.mem_openUnitDisk_iff.mp (S.poles_subset_openUnitDisk hmem)]

end StrictlyProperTransferFun

/-! ### 3. Simple-Pole Real Rational Transfer Function Synthesis -/

section SimplePoleSynthesis

variable {mHat nHat : Type*} [Fintype mHat] [Fintype nHat]

/-- Construct a real strictly proper stable transfer function `∑ p ∈ P, (z - p)⁻¹ • G p` from a
conjugation-closed finite set `P ⊆ Complex.openUnitDisk` and matrix residues `G` satisfying
`G (star p) = (G p).map star`. -/
def simplePoleTransferFun (P : Finset ℂ) (hP_disk : (P : Set ℂ) ⊆ Complex.openUnitDisk)
    (hP_conj : ∀ p ∈ P, star p ∈ P) (G : ℂ → Matrix mHat nHat ℂ)
    (hG_conj : ∀ p ∈ P, G (star p) = (G p).map star) :
    StrictlyProperTransferFun mHat nHat where
  entry := Matrix.of fun i j ↦ simplePoleEntry P (fun p ↦ G p i j)
  stable i j := hasRootsInUnitDisk_of_dvd (RatFunc.denom_div_dvd _ _)
    (simplePoleDenomR_hasRootsInUnitDisk hP_disk hP_conj)
  strictlyProper i j := simplePoleEntry_strictlyProper hP_conj fun p hp ↦
    by simpa using congrFun (congrFun (hG_conj p hp) i) j

/-- Evaluation of `simplePoleTransferFun` away from its candidate pole set `P`. -/
theorem eval_simplePoleTransferFun (P : Finset ℂ) (hP_disk : (P : Set ℂ) ⊆ Complex.openUnitDisk)
    (hP_conj : ∀ p ∈ P, star p ∈ P) (G : ℂ → Matrix mHat nHat ℂ)
    (hG_conj : ∀ p ∈ P, G (star p) = (G p).map star) {z : ℂ} (hz : z ∉ P) :
    (simplePoleTransferFun P hP_disk hP_conj G hG_conj).eval z = ∑ p ∈ P, (z - p)⁻¹ • G p := by
  ext i j
  simp only [StrictlyProperTransferFun.eval_apply, simplePoleTransferFun, Matrix.of_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact eval_simplePoleEntry hP_conj (g := fun p ↦ G p i j)
    (fun p hp ↦ by simpa using congrFun (congrFun (hG_conj p hp) i) j) hz
/-- Evaluation of `simplePoleTransferFun` for `1 ≤ ‖z‖`. -/
theorem eval_simplePoleTransferFun_of_one_le_norm (P : Finset ℂ)
    (hP_disk : (P : Set ℂ) ⊆ Complex.openUnitDisk) (hP_conj : ∀ p ∈ P, star p ∈ P)
    (G : ℂ → Matrix mHat nHat ℂ) (hG_conj : ∀ p ∈ P, G (star p) = (G p).map star)
    {z : ℂ} (hz : 1 ≤ ‖z‖) :
    (simplePoleTransferFun P hP_disk hP_conj G hG_conj).eval z = ∑ p ∈ P, (z - p)⁻¹ • G p :=
  eval_simplePoleTransferFun P hP_disk hP_conj G hG_conj fun hp ↦ by
    linarith [Complex.mem_openUnitDisk_iff.mp (hP_disk hp)]
/-- Every pole of `simplePoleTransferFun P hP_disk hP_conj G hG_conj` belongs to `P`. -/
theorem poles_simplePoleTransferFun_subset (P : Finset ℂ)
    (hP_disk : (P : Set ℂ) ⊆ Complex.openUnitDisk) (hP_conj : ∀ p ∈ P, star p ∈ P)
    (G : ℂ → Matrix mHat nHat ℂ) (hG_conj : ∀ p ∈ P, G (star p) = (G p).map star) :
    (simplePoleTransferFun P hP_disk hP_conj G hG_conj).poles ⊆ P := by
  intro q hq
  obtain ⟨i, j, hij⟩ := ((simplePoleTransferFun P hP_disk hP_conj G hG_conj).mem_poles_iff q).mp hq
  have h0 := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _
    (RatFunc.denom_div_dvd (realPartPoly (simplePoleNumC P fun p ↦ G p i j))
      (realPartPoly (simplePoleDenomC P))) hij
  change Polynomial.aeval q (realPartPoly (simplePoleDenomC P)) = 0 at h0
  rw [← eval_map_ofReal, realPartPoly_map_ofReal (simplePoleDenomC_conj hP_conj),
    simplePoleDenomC, Polynomial.eval_prod] at h0
  obtain ⟨p, hp, hqp⟩ := Finset.prod_eq_zero_iff.mp h0
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hqp
  exact hqp ▸ hp
/-- Every pole of `simplePoleTransferFun` has multiplicity at most `1`. -/
theorem maxPoleMultiplicity_simplePoleTransferFun_le_one (P : Finset ℂ)
    (hP_disk : (P : Set ℂ) ⊆ Complex.openUnitDisk) (hP_conj : ∀ p ∈ P, star p ∈ P)
    (G : ℂ → Matrix mHat nHat ℂ) (hG_conj : ∀ p ∈ P, G (star p) = (G p).map star) :
    (simplePoleTransferFun P hP_disk hP_conj G hG_conj).maxPoleMultiplicity ≤ 1 := by
  rw [StrictlyProperTransferFun.maxPoleMultiplicity_def]; refine Finset.sup_le fun q _ ↦ ?_
  rw [StrictlyProperTransferFun.poleMultiplicity_def]; refine Finset.sup_le fun p _ ↦ ?_
  have hdvd : ((simplePoleEntry P (fun r ↦ G r p.1 p.2)).denom.map Complex.ofRealHom) ∣
      simplePoleDenomC P := by
    rw [← realPartPoly_map_ofReal (simplePoleDenomC_conj hP_conj)]
    exact Polynomial.map_dvd Complex.ofRealHom (RatFunc.denom_div_dvd _ _)
  exact (Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd
    (Finset.prod_ne_zero_iff.mpr fun r _ ↦ Polynomial.X_sub_C_ne_zero r) hdvd q).trans
    (rootMultiplicity_prod_X_sub_C_le_one P q)
/-- First-order partial fraction residue recovery for `simplePoleTransferFun`. -/
theorem pfdCoeff_simplePoleTransferFun (P : Finset ℂ)
    (hP_disk : (P : Set ℂ) ⊆ Complex.openUnitDisk) (hP_conj : ∀ p ∈ P, star p ∈ P)
    (G : ℂ → Matrix mHat nHat ℂ) (hG_conj : ∀ p ∈ P, G (star p) = (G p).map star)
    {p : ℂ} (hp : p ∈ P) :
    (simplePoleTransferFun P hP_disk hP_conj G hG_conj).pfdCoeff p 1 = G p := by
  classical
  let S := simplePoleTransferFun P hP_disk hP_conj G hG_conj
  have hS_sub := poles_simplePoleTransferFun_subset P hP_disk hP_conj G hG_conj
  have hS_mult := maxPoleMultiplicity_simplePoleTransferFun_le_one P hP_disk hP_conj G hG_conj
  ext i l
  have heqOn : Set.EqOn (fun z ↦ ∑ q : P, (G q.1 i l) / (z - q.1))
      (fun z ↦ ∑ q : P, (S.pfdCoeff q.1 1 i l) / (z - q.1)) (P : Set ℂ)ᶜ := by
    intro z hz
    have h1 := congrFun (congrFun (eval_simplePoleTransferFun P hP_disk hP_conj G hG_conj hz) i) l
    have h2 := congrFun (congrFun (S.eval_eq_pfd fun h ↦ hz (hS_sub h)) i) l
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2
    have h3 : (∑ q ∈ S.poles, ∑ j ∈ Finset.Icc 1 (S.poleMultiplicity q),
        ((z - q) ^ j)⁻¹ * S.pfdCoeff q j i l) =
        ∑ q ∈ P, ((z - q) ^ 1)⁻¹ * S.pfdCoeff q 1 i l := by
      rw [Finset.sum_congr rfl fun q hq ↦ by
        rw [le_antisymm ((S.poleMultiplicity_le_maxPoleMultiplicity q).trans hS_mult)
          ((S.poleMultiplicity_pos_iff q).mpr hq), Finset.Icc_self, Finset.sum_singleton]]
      refine Finset.sum_subset hS_sub fun q _ hq_not ↦ ?_
      rw [S.pfdCoeff_eq_zero_of_gt (by rw [S.poleMultiplicity_eq_zero_of_not_mem hq_not]; decide)]
      simp
    have h4 := h1.symm.trans (h2.trans h3)
    simp only [pow_one, ← div_eq_inv_mul, Finset.univ_eq_attach] at h4 ⊢
    exact (Finset.sum_attach P fun x ↦ G x i l / (z - x)).trans
      (h4.trans (Finset.sum_attach P fun x ↦ S.pfdCoeff x 1 i l / (z - x)).symm)
  have hacc : ∀ q : P, AccPt q.1 (𝓟 (P : Set ℂ)ᶜ) := fun q ↦ by
    rw [accPt_principal_iff_nhdsWithin, Filter.neBot_iff, ne_eq, ← Filter.empty_mem_iff_bot,
      Metric.mem_nhdsWithin_iff]
    rintro ⟨ε, hε, hsub⟩
    let seq : ℕ → ℂ := fun n ↦ q.1 + Complex.ofReal (ε / ((n + 2 : ℕ) : ℝ))
    have hinj : Function.Injective seq := fun a b hab ↦ by
      have hre : ε * (((a + 2 : ℕ) : ℝ))⁻¹ = ε * (((b + 2 : ℕ) : ℝ))⁻¹ := by
        simpa [div_eq_mul_inv] using Complex.ofReal_injective (add_left_cancel hab)
      exact Nat.add_right_cancel
        (Nat.cast_injective (inv_injective (mul_left_cancel₀ hε.ne' hre)))
    have ⟨n, hn⟩ : ∃ n, seq n ∉ (P : Set ℂ) := by
      by_contra! hall
      exact (Set.infinite_range_of_injective hinj).not_finite
        (P.finite_toSet.subset (Set.range_subset_iff.mpr hall))
    refine Set.notMem_empty (seq n) (hsub ⟨?_, hn, fun hq ↦ ?_⟩)
    · rw [Metric.mem_ball, dist_eq_norm,
        show seq n - q.1 = Complex.ofReal (ε / ((n + 2 : ℕ) : ℝ)) by simp [seq],
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact div_lt_self hε (by exact_mod_cast (by omega : 1 < n + 2))
    · exact (by positivity : (0 : ℝ) < ε / ((n + 2 : ℕ) : ℝ)).ne'
        (Complex.ofReal_eq_zero.mp (add_eq_left.mp hq))
  exact (congrFun (TauCeti.Contour.eq_of_eqOn_sum_div_sub Subtype.coe_injective hacc heqOn)
    ⟨p, hp⟩).symm
/-- Construct a real strictly proper stable transfer function in
`StrictlyProperTransferFun mHat nHat` whose simple poles realize a prescribed conjugation-closed
finite subset `Q ⊆ Complex.openUnitDisk` using unit all-ones residue matrices. -/
def simplePoleTransferFun_of_conjClosed
    (Q : Finset ℂ) (hQ_disk : (Q : Set ℂ) ⊆ Complex.openUnitDisk)
    (hQ_conj : ∀ q ∈ Q, star q ∈ Q) : StrictlyProperTransferFun mHat nHat :=
  simplePoleTransferFun Q hQ_disk hQ_conj (fun _ ↦ Matrix.of fun _ _ ↦ (1 : ℂ))
    (fun _ _ ↦ by ext i j; simp)
/-- For nonempty dimensions `mHat` and `nHat`, the pole set of `simplePoleTransferFun_of_conjClosed`
equals `Q`. -/
@[simp] theorem poles_simplePoleTransferFun_of_conjClosed [Nonempty mHat] [Nonempty nHat]
    (Q : Finset ℂ) (hQ_disk : (Q : Set ℂ) ⊆ Complex.openUnitDisk)
    (hQ_conj : ∀ q ∈ Q, star q ∈ Q) :
    (simplePoleTransferFun_of_conjClosed (mHat := mHat) (nHat := nHat) Q hQ_disk hQ_conj).poles =
      Q := by
  let S := simplePoleTransferFun_of_conjClosed (mHat := mHat) (nHat := nHat) Q hQ_disk hQ_conj
  refine Finset.Subset.antisymm
    (poles_simplePoleTransferFun_subset Q hQ_disk hQ_conj _ _) fun q hq ↦ ?_
  by_contra hnot
  obtain ⟨i₀⟩ := ‹Nonempty mHat›; obtain ⟨j₀⟩ := ‹Nonempty nHat›
  have h1 : S.pfdCoeff q 1 = Matrix.of fun _ _ ↦ (1 : ℂ) :=
    pfdCoeff_simplePoleTransferFun Q hQ_disk hQ_conj _ _ hq
  have h0 : S.pfdCoeff q 1 = 0 :=
    S.pfdCoeff_eq_zero_of_gt (by rw [S.poleMultiplicity_eq_zero_of_not_mem hnot]; decide)
  have h01 := congrFun (congrFun (h0.symm.trans h1) i₀) j₀; simp at h01
/-- Every pole of `simplePoleTransferFun_of_conjClosed` has multiplicity at most `1`. -/
theorem maxPoleMultiplicity_simplePoleTransferFun_of_conjClosed
    (Q : Finset ℂ) (hQ_disk : (Q : Set ℂ) ⊆ Complex.openUnitDisk)
    (hQ_conj : ∀ q ∈ Q, star q ∈ Q) :
    (simplePoleTransferFun_of_conjClosed (mHat := mHat) (nHat := nHat) Q hQ_disk
      hQ_conj).maxPoleMultiplicity ≤ 1 :=
  maxPoleMultiplicity_simplePoleTransferFun_le_one Q hQ_disk hQ_conj _ _
/-- For nonempty dimensions `mHat` and `nHat`, every `q ∈ Q` has exact pole multiplicity `1` in
`simplePoleTransferFun_of_conjClosed`. -/
theorem poleMultiplicity_simplePoleTransferFun_of_conjClosed [Nonempty mHat] [Nonempty nHat]
    (Q : Finset ℂ) (hQ_disk : (Q : Set ℂ) ⊆ Complex.openUnitDisk)
    (hQ_conj : ∀ q ∈ Q, star q ∈ Q) {q : ℂ} (hq : q ∈ Q) :
    (simplePoleTransferFun_of_conjClosed (mHat := mHat) (nHat := nHat) Q hQ_disk
      hQ_conj).poleMultiplicity q = 1 := by
  let S := simplePoleTransferFun_of_conjClosed (mHat := mHat) (nHat := nHat) Q hQ_disk hQ_conj
  exact le_antisymm
    ((S.poleMultiplicity_le_maxPoleMultiplicity q).trans
      (maxPoleMultiplicity_simplePoleTransferFun_of_conjClosed Q hQ_disk hQ_conj))
    ((S.poleMultiplicity_pos_iff q).mpr (by simpa [S] using hq))

end SimplePoleSynthesis

end Papers.arxiv_2207_03982
