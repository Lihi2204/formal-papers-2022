module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandar Juvekar, Arian Nadjimzadah, "Notions
   of Tensor Rank", arXiv:2210.01183, https://arxiv.org/abs/2210.01183. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.KrullDimension.Basic
public import Papers.arxiv_2210_01183.HomogeneousHilbert

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Hilbert–Serre Polynomials and Homogeneous Degree

Proves the Hilbert–Serre polynomial theorem for homogeneous prime ideals of positive Krull
dimension in `MvPolynomial σ K` and defines their projective degree `homogDegree`.

## Main definitions

* `Papers.arxiv_2210_01183.homogDegree`: the Hilbert-polynomial degree of a homogeneous prime
  ideal $P$ of positive Krull dimension.

## Main results

* `Papers.arxiv_2210_01183.exists_hilbertPoly_of_isHomogIdeal_isPrime`: Hilbert–Serre polynomial
  theorem for homogeneous prime ideals of positive Krull dimension.
* `Papers.arxiv_2210_01183.homogDegree_bot`: $\deg(\bot) = 1$ in $K[x_0, \dots, x_n]$.
-/

public section

namespace Papers.arxiv_2210_01183

/-! ### Part 3: Hilbert–Serre polynomial theorem and degree of homogeneous prime ideals -/

section HilbertPolynomial

theorem mem_filtration_of_mem_minimalPrimes {σ K : Type*} [CommRing K]
    {J Q : Ideal (MvPolynomial σ K)} {L : List (Ideal (MvPolynomial σ K) × ℕ)}
    (hmem : ∀ pa ∈ L, pa.1.IsPrime ∧ J ≤ pa.1) (hprod : (L.map Prod.fst).prod ≤ J)
    (hQ : Q ∈ J.minimalPrimes) : ∃ a : ℕ, (Q, a) ∈ L := by
  have : Q.IsPrime := hQ.1.1
  have hprod_le : (L.map Prod.fst).prod ≤ Q := hprod.trans hQ.1.2
  have hex : ∃ pa ∈ L, pa.1 ≤ Q := by
    clear hmem hprod hQ
    induction L with
    | nil =>
      simp only [List.map_nil, List.prod_nil] at hprod_le
      exact absurd (top_le_iff.mp (Ideal.one_eq_top (R := MvPolynomial σ K) ▸ hprod_le))
        ‹Q.IsPrime›.ne_top
    | cons pa tl ih =>
      simp only [List.map_cons, List.prod_cons] at hprod_le
      rcases ‹Q.IsPrime›.mul_le.mp hprod_le with h1 | h2
      · exact ⟨pa, List.mem_cons_self, h1⟩
      · rcases ih h2 with ⟨p, hp, hpQ⟩
        exact ⟨p, List.mem_cons_of_mem _ hp, hpQ⟩
  rcases hex with ⟨⟨P', a⟩, hpa, hP'Q⟩
  rcases hmem (P', a) hpa with ⟨hP'prime, hJleP'⟩
  have hP'eq : P' = Q := le_antisymm hP'Q (hQ.2 ⟨hP'prime, hJleP'⟩ hP'Q)
  exact hP'eq ▸ ⟨a, hpa⟩

theorem ringKrullDim_quotient_eq_nat {σ K : Type*} [Field K] [Finite σ]
    (P : Ideal (MvPolynomial σ K)) [P.IsPrime] :
    ∃ d : ℕ, ringKrullDim (MvPolynomial σ K ⧸ P) = (d : WithBot ℕ∞) := by
  have : Nontrivial (MvPolynomial σ K ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr ‹P.IsPrime›.ne_top
  have hne_bot : ringKrullDim (MvPolynomial σ K ⧸ P) ≠ ⊥ := by
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (MvPolynomial σ K ⧸ P)
    have : Nonempty (PrimeSpectrum (MvPolynomial σ K ⧸ P)) := ⟨⟨M, hM.isPrime⟩⟩
    exact Order.krullDim_ne_bot_iff.mpr inferInstance
  have hle : ringKrullDim (MvPolynomial σ K ⧸ P) ≤ (Nat.card σ : WithBot ℕ∞) := by
    calc ringKrullDim (MvPolynomial σ K ⧸ P)
        ≤ ringKrullDim (MvPolynomial σ K) := ringKrullDim_quotient_le P
      _ = ringKrullDim K + Nat.card σ := MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite
      _ = (Nat.card σ : WithBot ℕ∞) := by rw [ringKrullDim_eq_zero_of_field, zero_add]
  obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp hne_bot
  have he_lt : e < ⊤ := by
    by_contra htop
    rw [not_lt_top_iff.mp htop] at he
    rw [← he] at hle
    have : (⊤ : ℕ∞) ≤ (Nat.card σ : ℕ∞) := WithBot.coe_le_coe.mp (by
      simpa only [WithBot.coe_natCast] using hle)
    exact (ENat.natCast_lt_top (Nat.card σ)).not_ge this
  obtain ⟨d, rfl⟩ := ENat.ne_top_iff_exists.mp he_lt.ne
  exact ⟨d, by rw [← he, WithBot.coe_natCast]⟩

theorem ringKrullDim_quotient_strict_mono {σ K : Type*} [Field K] [Finite σ]
    {P Q : Ideal (MvPolynomial σ K)} [P.IsPrime] [Q.IsPrime] (hPQ : P < Q) :
    ringKrullDim (MvPolynomial σ K ⧸ Q) < ringKrullDim (MvPolynomial σ K ⧸ P) := by
  let A := MvPolynomial σ K ⧸ P
  have : IsDomain A := Ideal.Quotient.isDomain P
  have : Algebra.FiniteType K A := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ K P) Ideal.Quotient.mk_surjective
  let Qbar : Ideal A := Q.map (Ideal.Quotient.mk P)
  have hQbar_prime : Qbar.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hPQ.le)
  have hQbar_ne : Qbar ≠ ⊥ := by
    intro hbot
    have hle : Q ≤ P := by
      intro x hx
      have h0 : Ideal.Quotient.mk P x = 0 := by
        rw [← Ideal.mem_bot, ← hbot]
        exact Ideal.mem_map_of_mem _ hx
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    exact hPQ.not_ge hle
  have hht_pos : 0 < Qbar.height := by
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero, Ideal.height_eq_zero_iff_eq_bot] at h0
    exact hQbar_ne h0
  have heq := Ideal.height_add_ringKrullDim_quotient_of_finiteType (k := K) Qbar
  have hiso : (A ⧸ Qbar) ≃+* (MvPolynomial σ K ⧸ Q) :=
    DoubleQuot.quotQuotEquivQuotOfLE hPQ.le
  rw [ringKrullDim_eq_of_ringEquiv hiso] at heq
  obtain ⟨dP, hdP⟩ := ringKrullDim_quotient_eq_nat P
  obtain ⟨dQ, hdQ⟩ := ringKrullDim_quotient_eq_nat Q
  rw [hdP, hdQ] at heq ⊢
  have hht_ge : (1 : ℕ∞) ≤ Qbar.height := Order.one_le_iff_pos.mpr hht_pos
  have hht_le : ((1 : ℕ∞) : WithBot ℕ∞) + ((dQ : ℕ∞) : WithBot ℕ∞) ≤
      ((dP : ℕ∞) : WithBot ℕ∞) := by
    have heq' : ((Qbar.height : ℕ∞) : WithBot ℕ∞) + ((dQ : ℕ∞) : WithBot ℕ∞) =
        ((dP : ℕ∞) : WithBot ℕ∞) := by
      simpa only [WithBot.coe_natCast] using heq
    rw [← heq']
    exact add_le_add (WithBot.coe_le_coe.mpr hht_ge) le_rfl
  have hnat : 1 + dQ ≤ dP := by
    rw [← WithBot.coe_add, WithBot.coe_le_coe] at hht_le
    exact_mod_cast hht_le
  exact_mod_cast (by omega : dQ < dP)

theorem ringKrullDim_minimalPrime_add_one {σ K : Type*} [Field K] [Finite σ]
    {P Q : Ideal (MvPolynomial σ K)} [P.IsPrime] {g : MvPolynomial σ K} (hgP : g ∉ P)
    (hQ : Q ∈ (P ⊔ Ideal.span {g}).minimalPrimes) :
    ringKrullDim (MvPolynomial σ K ⧸ Q) + 1 = ringKrullDim (MvPolynomial σ K ⧸ P) := by
  have : Q.IsPrime := hQ.1.1
  let A := MvPolynomial σ K ⧸ P
  have : IsDomain A := Ideal.Quotient.isDomain P
  have : Algebra.FiniteType K A := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ K P) Ideal.Quotient.mk_surjective
  let mkP := Ideal.Quotient.mk P
  let Qbar : Ideal A := Q.map mkP
  have hPQ : P ≤ Q := le_sup_left.trans hQ.1.2
  have hQbar_prime : Qbar.IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hPQ)
  have hQbar_min : Qbar ∈ (Ideal.span {mkP g} : Ideal A).minimalPrimes := by
    refine ⟨⟨hQbar_prime, ?_⟩, ?_⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_map_of_mem _ (hQ.1.2 (Ideal.mem_sup_right (Ideal.subset_span rfl)))
    · intro R ⟨hRprime, hRg⟩ hRQ
      let R' := R.comap mkP
      have hR'prime : R'.IsPrime := Ideal.IsPrime.comap _
      have hPR' : P ≤ R' := fun x hx ↦ by
        change mkP x ∈ R
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact R.zero_mem
      have hgR' : g ∈ R' := hRg (Ideal.subset_span rfl)
      have hR'Q : R' ≤ Q := fun x hx ↦ by
        have hxQbar : mkP x ∈ Qbar := hRQ hx
        rw [Ideal.mem_map_iff_of_surjective mkP Ideal.Quotient.mk_surjective] at hxQbar
        rcases hxQbar with ⟨y, hyQ, hyx⟩
        have hsub : x - y ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hyx, sub_self])
        simpa using Ideal.add_mem Q (hPQ hsub) hyQ
      have hQleR' : Q ≤ R' :=
        hQ.2 ⟨hR'prime, sup_le hPR' (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hgR'))⟩ hR'Q
      intro a ha
      rw [Ideal.mem_map_iff_of_surjective mkP Ideal.Quotient.mk_surjective] at ha
      rcases ha with ⟨x, hxQ, rfl⟩
      exact hQleR' hxQ
  have hht_le : Qbar.height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {mkP g}) Qbar hQbar_min
  have hQbar_ne : Qbar ≠ ⊥ := by
    intro hbot
    have hmem : mkP g ∈ Qbar := hQbar_min.1.2 (Ideal.subset_span rfl)
    rw [hbot, Ideal.mem_bot] at hmem
    exact hgP (Ideal.Quotient.eq_zero_iff_mem.mp hmem)
  have hht_pos : 0 < Qbar.height := by
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero, Ideal.height_eq_zero_iff_eq_bot] at h0
    exact hQbar_ne h0
  have hht_eq : Qbar.height = 1 := le_antisymm hht_le (Order.one_le_iff_pos.mpr hht_pos)
  have heq := Ideal.height_add_ringKrullDim_quotient_of_finiteType (k := K) Qbar
  have hiso : (A ⧸ Qbar) ≃+* (MvPolynomial σ K ⧸ Q) :=
    DoubleQuot.quotQuotEquivQuotOfLE hPQ
  rw [hht_eq, ringKrullDim_eq_of_ringEquiv hiso, add_comm] at heq
  exact heq

private lemma hilbertFun_eq_zero_of_ringKrullDim_zero {σ K : Type*} [Field K] [Finite σ]
    {P : Ideal (MvPolynomial σ K)} (hPhom : IsHomogIdeal P) [P.IsPrime]
    (hdim : ringKrullDim (MvPolynomial σ K ⧸ P) = 0) (t : ℕ) (ht : 1 ≤ t) :
    hilbertFun P t = 0 := by
  have hX_mem : ∀ i : σ, MvPolynomial.X i ∈ P := by
    intro i
    by_contra hiP
    have hne : Ideal.Quotient.mk P (MvPolynomial.X i) ≠ 0 := fun h0 ↦
      hiP (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have : IsDomain (MvPolynomial σ K ⧸ P) := Ideal.Quotient.isDomain P
    have hunit : IsUnit (Ideal.Quotient.mk P (MvPolynomial.X i)) := by
      by_contra hnu
      obtain ⟨M, hMmax, hMmem⟩ := Ideal.exists_le_maximal
        (Ideal.span {Ideal.Quotient.mk P (MvPolynomial.X i)})
        (Ideal.span_singleton_ne_top hnu)
      have hMne : M ≠ ⊥ := fun hbot ↦ hne (Ideal.mem_bot.mp (hbot ▸ hMmem (Ideal.subset_span rfl)))
      have hlt : ringKrullDim (MvPolynomial σ K ⧸ M.comap (Ideal.Quotient.mk P)) <
          ringKrullDim (MvPolynomial σ K ⧸ P) := by
        have hP_lt : P < M.comap (Ideal.Quotient.mk P) := lt_of_le_of_ne
          (fun x hx ↦ by
            change Ideal.Quotient.mk P x ∈ M
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact M.zero_mem)
          (fun heq ↦ hMne (by
            ext y
            obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
            simp only [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
            exact ⟨fun hx ↦ heq.symm ▸ hx, fun hx ↦ by
              rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact M.zero_mem⟩))
        have : (M.comap (Ideal.Quotient.mk P)).IsPrime := Ideal.IsPrime.comap _
        exact ringKrullDim_quotient_strict_mono hP_lt
      rw [hdim] at hlt
      have : (M.comap (Ideal.Quotient.mk P)).IsPrime := Ideal.IsPrime.comap _
      obtain ⟨dM, hdM⟩ := ringKrullDim_quotient_eq_nat (M.comap (Ideal.Quotient.mk P))
      rw [hdM] at hlt
      have : (dM : ℕ) < 0 := by exact_mod_cast hlt
      omega
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hunit
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective u
    have hmem : MvPolynomial.X i * q - 1 ∈ P :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_mul, map_one, hu, sub_self])
    have h0 := hPhom.homogeneousComponent_mem hmem 0
    rw [map_sub, mul_comm,
      homogeneousComponent_mul_of_isHomogeneous (MvPolynomial.isHomogeneous_X K i),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), zero_sub,
      MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_one σ K)] at h0
    exact ‹P.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem P (neg_mem_iff.mp h0) isUnit_one)
  have hpiece : homogPiece P t = ⊤ := by
    ext ⟨p, hp⟩
    rw [mem_homogPiece_iff]
    simp only [Submodule.mem_top, iff_true]
    rw [MvPolynomial.mem_homogeneousSubmodule] at hp
    rw [p.as_sum]
    refine Ideal.sum_mem _ fun m hm ↦ ?_
    have hdeg := hp (MvPolynomial.mem_support_iff.mp hm)
    have hne0 : m ≠ 0 := fun h0 ↦ by simp [h0] at hdeg; omega
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne0
    have hipos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hfac : MvPolynomial.monomial m (p.coeff m) =
        MvPolynomial.monomial (m - Finsupp.single i 1) (p.coeff m) * MvPolynomial.X i := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hipos)]
    rw [hfac]
    exact Ideal.mul_mem_left _ _ (hX_mem i)
  have : Module.Finite K (MvPolynomial.homogeneousSubmodule σ K t) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg σ K t)
  rw [hilbertFun_eq, hpiece]
  have h := Submodule.finrank_quotient_add_finrank
    (⊤ : Submodule K (MvPolynomial.homogeneousSubmodule σ K t))
  rw [finrank_top] at h
  omega

/-- **Hilbert–Serre polynomial theorem** for homogeneous prime ideals of positive Krull dimension:
if `P ⊆ K[σ]` is a homogeneous prime ideal with `ringKrullDim (K[σ] / P) = k + 1`, then there exist
`H : Polynomial ℚ`, `T₀ : ℕ`, and `e > 0` such that `H.natDegree = k`, `H.leadingCoeff = e / k!`,
and `(hilbertFun P t : ℚ) = H.eval t` for all `t ≥ T₀`. -/
theorem exists_hilbertPoly_of_isHomogIdeal_isPrime {σ K : Type*} [Field K] [Finite σ]
    {P : Ideal (MvPolynomial σ K)} (hPhom : IsHomogIdeal P) [P.IsPrime] {k : ℕ}
    (hdim : ringKrullDim (MvPolynomial σ K ⧸ P) = ((k + 1 : ℕ) : WithBot ℕ∞)) :
    ∃ (H : Polynomial ℚ) (T₀ e : ℕ), 0 < e ∧ H.natDegree = k ∧
      H.leadingCoeff = (e : ℚ) / (k.factorial : ℚ) ∧
      ∀ t : ℕ, T₀ ≤ t → (hilbertFun P t : ℚ) = H.eval (t : ℚ) := by
  classical
  induction k using Nat.strong_induction_on generalizing P with
  | ind k ih =>
    -- Find a variable `X i ∉ P` (otherwise `K[σ] / P` is a field of dim `0`).
    have hexX : ∃ i : σ, MvPolynomial.X i ∉ P := by
      by_contra hall
      push Not at hall
      have hsurj : Function.Surjective (algebraMap K (MvPolynomial σ K ⧸ P)) := by
        intro y
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
        refine ⟨f.coeff 0, ?_⟩
        rw [← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]
        symm
        rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
        have hsub : f - MvPolynomial.C (f.coeff 0) ∈
            Ideal.span (Set.range MvPolynomial.X) := by
          have hde : f - MvPolynomial.C (f.coeff 0) =
              ∑ d ∈ Finset.range f.totalDegree, MvPolynomial.homogeneousComponent (d + 1) f := by
            have hf := MvPolynomial.sum_homogeneousComponent f
            rw [Finset.sum_range_succ', MvPolynomial.homogeneousComponent_zero] at hf
            exact sub_eq_of_eq_add hf.symm
          rw [hde]
          refine Ideal.sum_mem _ fun d _ ↦ ?_
          have hmem : MvPolynomial.homogeneousComponent (d + 1) f ∈
              (MvPolynomial.homogeneousSubmodule σ K 1) ^ (d + 1) := by
            rw [MvPolynomial.homogeneousSubmodule_one_pow]
            exact MvPolynomial.homogeneousComponent_mem (d + 1) f
          have hle : (MvPolynomial.homogeneousSubmodule σ K 1) ^ (d + 1) ≤
              (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ K))).restrictScalars
                K := by
            -- Every degree-`(d+1)` element is a sum of monomials, each divisible by some `X i`.
            intro p hp
            rw [MvPolynomial.homogeneousSubmodule_one_pow,
              MvPolynomial.mem_homogeneousSubmodule] at hp
            rw [p.as_sum]
            refine Ideal.sum_mem _ fun m hm ↦ ?_
            have hdeg := hp (MvPolynomial.mem_support_iff.mp hm)
            have hne0 : m ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
            obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne0
            have hipos : 0 < m i := Finsupp.mem_support_iff.mp hi |> Nat.pos_of_ne_zero
            have hfac : MvPolynomial.monomial m (p.coeff m) =
                MvPolynomial.monomial (m - Finsupp.single i 1) (p.coeff m) * MvPolynomial.X i := by
              rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
                tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hipos)]
            rw [hfac]
            exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
          exact hle hmem
        exact (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hall i)) hsub
      have hfield : IsField (MvPolynomial σ K ⧸ P) :=
        { exists_pair_ne :=
            (Ideal.Quotient.nontrivial_iff.mpr ‹P.IsPrime›.ne_top).exists_pair_ne
          mul_comm := mul_comm
          mul_inv_cancel := fun {x} hx ↦ by
            obtain ⟨a, rfl⟩ := hsurj x
            have ha : a ≠ 0 := fun h0 ↦ hx (by rw [h0, map_zero])
            exact ⟨algebraMap K _ a⁻¹, by rw [← map_mul, mul_inv_cancel₀ ha, map_one]⟩ }
      have h0 := ringKrullDim_eq_zero_of_isField hfield
      rw [hdim] at h0
      have : (k + 1 : ℕ) = 0 := by exact_mod_cast h0
      omega
    obtain ⟨i, hiP⟩ := hexX
    have hcol : P.colon (Ideal.span {(MvPolynomial.X i : MvPolynomial σ K)}) = P := by
      ext f
      simp only [Ideal.mem_colon_span_singleton]
      exact ⟨fun hf ↦ (‹P.IsPrime›.mem_or_mem hf).resolve_right hiP,
        fun hf ↦ Ideal.mul_mem_right _ _ hf⟩
    have hdiff_nat (t : ℕ) :
        hilbertFun P (t + 1) = hilbertFun (P ⊔ Ideal.span {MvPolynomial.X i}) (t + 1) +
          hilbertFun P t := by
      have h := hilbertFun_exact_seq hPhom (MvPolynomial.isHomogeneous_X K i)
        (by omega : 1 ≤ t + 1)
      simpa only [hcol, Nat.add_sub_cancel] using h
    set J := P ⊔ Ideal.span {MvPolynomial.X i}
    have hJhom : IsHomogIdeal J :=
      isHomogIdeal_sup_span_singleton hPhom (MvPolynomial.isHomogeneous_X K i)
    obtain ⟨L, hLmem, hLprod, hLhilb⟩ := exists_homog_prime_filtration J hJhom
    have hJ_ne_top : J ≠ ⊤ := by
      intro htop
      have h1 : (1 : MvPolynomial σ K) ∈ J := htop ▸ trivial
      rw [Submodule.mem_sup] at h1
      rcases h1 with ⟨p, hp, r, hr, h1eq⟩
      rw [Ideal.mem_span_singleton] at hr
      rcases hr with ⟨q, rfl⟩
      have h0 := congrArg (MvPolynomial.homogeneousComponent 0) h1eq
      rw [map_add, mul_comm (MvPolynomial.X i),
        homogeneousComponent_mul_of_isHomogeneous (MvPolynomial.isHomogeneous_X K i),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), add_zero,
        MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_one σ K)] at h0
      exact ‹P.IsPrime›.ne_top
        (Ideal.eq_top_of_isUnit_mem P (h0 ▸ hPhom.homogeneousComponent_mem hp 0) isUnit_one)
    have hJmin_ne : J.minimalPrimes.Nonempty := by
      obtain ⟨M, hMmax, hJM⟩ := Ideal.exists_le_maximal J hJ_ne_top
      have := hMmax.isPrime
      obtain ⟨Q, hQmin, _⟩ := Ideal.exists_minimalPrimes_le hJM
      exact ⟨Q, hQmin⟩
    -- Every `(Q, a) ∈ L` satisfies `dim(S/Q) ≤ k`.
    have hLdim_le : ∀ pa ∈ L, ∃ dQ : ℕ, dQ ≤ k ∧
        ringKrullDim (MvPolynomial σ K ⧸ pa.1) = (dQ : WithBot ℕ∞) := by
      intro pa hpa
      rcases hLmem pa hpa with ⟨_, hQprime, hJQ⟩
      have := hQprime
      obtain ⟨dQ, hdQ⟩ := ringKrullDim_quotient_eq_nat pa.1
      have hPltQ : P < pa.1 := lt_of_le_of_ne (le_sup_left.trans hJQ) fun heq ↦
        hiP (heq ▸ hJQ (Ideal.mem_sup_right (Ideal.subset_span rfl)))
      have hlt := ringKrullDim_quotient_strict_mono hPltQ
      rw [hdQ, hdim] at hlt
      have hnat : dQ < k + 1 := by exact_mod_cast hlt
      exact ⟨dQ, by omega, hdQ⟩
    cases k with
    | zero =>
      -- Every `(Q, a) ∈ L` has `dim Q = 0`, so `hilbertFun J t = 0` for large `t`.
      let T₀ := (L.map fun pa ↦ pa.2 + 1).foldr max 1
      have hT₀_ge : ∀ pa ∈ L, pa.2 + 1 ≤ T₀ := by
        intro pa hpa
        have : ∀ (l : List (Ideal (MvPolynomial σ K) × ℕ)) (b : ℕ),
            pa ∈ l → pa.2 + 1 ≤ (l.map fun x ↦ x.2 + 1).foldr max b := by
          intro l b hl
          induction l with
          | nil => cases hl
          | cons hd tl ihtl =>
            simp only [List.map_cons, List.foldr_cons]
            rcases List.mem_cons.mp hl with rfl | htl
            · exact le_max_left _ _
            · exact (ihtl htl).trans (le_max_right _ _)
        exact this L 1 hpa
      have hJzero : ∀ t : ℕ, T₀ ≤ t → hilbertFun J t = 0 := by
        intro t ht
        rw [hLhilb t]
        refine List.sum_eq_zero fun x hx ↦ ?_
        rcases List.mem_map.mp hx with ⟨pa, hpa, rfl⟩
        rcases hLmem pa hpa with ⟨hQhom, hQprime, _⟩
        have := hQprime
        rcases hLdim_le pa hpa with ⟨dQ, hdQle, hdQ⟩
        have hdQ0 : dQ = 0 := Nat.eq_zero_of_le_zero hdQle
        subst hdQ0
        have hpa_le : pa.2 + 1 ≤ t := (hT₀_ge pa hpa).trans ht
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : pa.2 ≤ t) h]
        exact hilbertFun_eq_zero_of_ringKrullDim_zero hQhom (by simpa using hdQ) (t - pa.2)
          (by omega)
      have hconst : ∀ t : ℕ, T₀ ≤ t → hilbertFun P t = hilbertFun P T₀ := by
        intro t ht
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [show T₀ + (m + 1) = (T₀ + m) + 1 by omega, hdiff_nat,
            hJzero _ (by omega), zero_add, ihm (Nat.le_add_right _ _)]
      have he_pos : 0 < hilbertFun P T₀ := by
        by_contra h0
        have h0' : hilbertFun P T₀ = 0 := Nat.eq_zero_of_not_pos h0
        have : Module.Finite K (MvPolynomial.homogeneousSubmodule σ K T₀) :=
          Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg σ K T₀)
        have hfr := Submodule.finrank_quotient_add_finrank (homogPiece P T₀)
        rw [← hilbertFun_eq, h0', zero_add] at hfr
        have htop : homogPiece P T₀ = ⊤ := Submodule.eq_top_of_finrank_eq hfr
        have hmem : (⟨MvPolynomial.X i ^ T₀, MvPolynomial.isHomogeneous_X_pow i T₀⟩ :
            MvPolynomial.homogeneousSubmodule σ K T₀) ∈ homogPiece P T₀ := htop ▸ trivial
        exact hiP (‹P.IsPrime›.mem_of_pow_mem T₀ ((mem_homogPiece_iff P T₀ _).mp hmem))
      refine ⟨Polynomial.C (hilbertFun P T₀ : ℚ), T₀, hilbertFun P T₀, he_pos,
        Polynomial.natDegree_C _, ?_, fun t ht ↦ by simp [hconst t ht]⟩
      rw [Polynomial.leadingCoeff_C, Nat.factorial_zero, Nat.cast_one, div_one]
    | succ k' =>
      -- Build the Hilbert polynomial of `J = P ⊔ span {X i}` by summing over `L`.
      have hLpoly : ∀ pa ∈ L, ∃ (Hp : Polynomial ℚ) (Tp : ℕ),
          (∀ t : ℕ, Tp ≤ t →
            ((if pa.2 ≤ t then hilbertFun pa.1 (t - pa.2) else 0 : ℕ) : ℚ) = Hp.eval (t : ℚ)) ∧
          (Hp.natDegree ≤ k') ∧
          (ringKrullDim (MvPolynomial σ K ⧸ pa.1) = ((k' + 1 : ℕ) : WithBot ℕ∞) →
            ∃ ep : ℕ, 0 < ep ∧ Hp.natDegree = k' ∧
              Hp.leadingCoeff = (ep : ℚ) / (k'.factorial : ℚ)) ∧
          (ringKrullDim (MvPolynomial σ K ⧸ pa.1) ≠ ((k' + 1 : ℕ) : WithBot ℕ∞) →
            Hp.coeff k' = 0) := by
        intro pa hpa
        rcases hLmem pa hpa with ⟨hQhom, hQprime, _⟩
        have := hQprime
        rcases hLdim_le pa hpa with ⟨dQ, hdQle, hdQ⟩
        cases dQ with
        | zero =>
          refine ⟨0, pa.2 + 1, fun t ht ↦ ?_, by simp, fun heq ↦ by
            rw [hdQ] at heq
            have : (0 : ℕ) = k' + 1 := by exact_mod_cast heq
            omega, fun _ ↦ by simp⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : pa.2 ≤ t) h,
            hilbertFun_eq_zero_of_ringKrullDim_zero hQhom
            (by simpa using hdQ) (t - pa.2) (by omega)]
          simp
        | succ m =>
          have hm_lt : m < k' + 1 := by omega
          obtain ⟨Hq, Tq, eq, heq_pos, hHq_deg, hHq_lc, hHq_eval⟩ :=
            ih m hm_lt hQhom hdQ
          let Hp : Polynomial ℚ := Hq.comp (Polynomial.X - Polynomial.C (pa.2 : ℚ))
          have ⟨hHp_deg, hHp_lc⟩ := comp_X_sub_C_natDegree_and_leadingCoeff Hq (pa.2 : ℚ)
          refine ⟨Hp, Tq + pa.2, fun t ht ↦ ?_, by rw [hHp_deg, hHq_deg]; omega,
            fun heq ↦ ?_, fun hne ↦ ?_⟩
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : pa.2 ≤ t) h,
              hHq_eval (t - pa.2) (by omega)]
            simp only [Hp, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C]
            rw [Nat.cast_sub (by omega)]
          · rw [hdQ] at heq
            have hmk : m = k' := by
              have : m + 1 = k' + 1 := by exact_mod_cast heq
              omega
            subst hmk
            exact ⟨eq, heq_pos, by rw [hHp_deg, hHq_deg], by rwa [hHp_lc]⟩
          · have hlt : m < k' := by
              have hne' : m + 1 ≠ k' + 1 := fun h ↦ hne (by rw [hdQ, h])
              omega
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hHp_deg, hHq_deg]; omega)
      -- Choose `(Hp, Tp)` for each element of `L` and sum them.
      let Hfn (pa : Ideal (MvPolynomial σ K) × ℕ) : Polynomial ℚ :=
        if h : pa ∈ L then (hLpoly pa h).choose else 0
      let Tfn (pa : Ideal (MvPolynomial σ K) × ℕ) : ℕ :=
        if h : pa ∈ L then (hLpoly pa h).choose_spec.choose else 0
      let HJ : Polynomial ℚ := (L.map Hfn).sum
      let TJ : ℕ := (L.map Tfn).foldr max 1
      have hTJ_ge : ∀ pa ∈ L, Tfn pa ≤ TJ := by
        intro pa hpa
        have : ∀ (l : List (Ideal (MvPolynomial σ K) × ℕ)) (b : ℕ),
            pa ∈ l → Tfn pa ≤ (l.map Tfn).foldr max b := by
          intro l b hl
          induction l with
          | nil => cases hl
          | cons hd tl ihtl =>
            simp only [List.map_cons, List.foldr_cons]
            rcases List.mem_cons.mp hl with rfl | htl
            · exact le_max_left _ _
            · exact (ihtl htl).trans (le_max_right _ _)
        exact this L 1 hpa
      have hHJ_eval : ∀ t : ℕ, TJ ≤ t → (hilbertFun J t : ℚ) = HJ.eval (t : ℚ) := by
        intro t ht
        rw [hLhilb t]
        have hlist : ∀ l : List (Ideal (MvPolynomial σ K) × ℕ), (∀ pa ∈ l, pa ∈ L) →
            ((l.map fun pa ↦ if pa.2 ≤ t then hilbertFun pa.1 (t - pa.2) else 0).sum : ℚ) =
              ((l.map Hfn).sum).eval (t : ℚ) := by
          intro l hl
          induction l with
          | nil => simp
          | cons pa tl ihtl =>
            have hpa := hl pa List.mem_cons_self
            have hspec := (hLpoly pa hpa).choose_spec.choose_spec
            have hTpa : (hLpoly pa hpa).choose_spec.choose ≤ t := by
              have h1 := (hTJ_ge pa hpa).trans ht
              dsimp only [Tfn] at h1
              split_ifs at h1
              exact h1
            have hev := hspec.1 t hTpa
            simp only [List.map_cons, List.sum_cons, Nat.cast_add, Polynomial.eval_add,
              ihtl fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)]
            congr 1
            have hHpa : Hfn pa = (hLpoly pa hpa).choose := by
              dsimp only [Hfn]; split_ifs; rfl
            rw [hHpa]
            exact hev
        exact hlist L fun _ h ↦ h
      have hHJ_deg_le : HJ.natDegree ≤ k' := by
        have hlist : ∀ l : List (Ideal (MvPolynomial σ K) × ℕ), (∀ pa ∈ l, pa ∈ L) →
            ((l.map Hfn).sum).natDegree ≤ k' := by
          intro l hl
          induction l with
          | nil => simp
          | cons pa tl ihtl =>
            have hpa := hl pa List.mem_cons_self
            have hspec := (hLpoly pa hpa).choose_spec.choose_spec
            simp only [List.map_cons, List.sum_cons]
            refine Polynomial.natDegree_add_le_of_degree_le ?_ (ihtl fun x hx ↦ hl x
              (List.mem_cons_of_mem _ hx))
            simpa only [Hfn, hpa, ↓reduceDIte] using hspec.2.1
        exact hlist L fun _ h ↦ h
      -- Express `HJ.coeff k'` as `(eSum : ℚ) / k'!` with `eSum > 0`.
      let efn (pa : Ideal (MvPolynomial σ K) × ℕ) : ℕ :=
        if h : pa ∈ L then
          if hd : ringKrullDim (MvPolynomial σ K ⧸ pa.1) = ((k' + 1 : ℕ) : WithBot ℕ∞) then
            ((hLpoly pa h).choose_spec.choose_spec.2.2.1 hd).choose
          else 0
        else 0
      have hHcoeff : ∀ pa ∈ L, (Hfn pa).coeff k' = (efn pa : ℚ) / (k'.factorial : ℚ) := by
        intro pa hpa
        dsimp only [Hfn, efn]
        split_ifs with hd
        · have hs := ((hLpoly pa hpa).choose_spec.choose_spec.2.2.1 hd).choose_spec
          rw [← hs.2.2, Polynomial.leadingCoeff, hs.2.1]
        · rw [(hLpoly pa hpa).choose_spec.choose_spec.2.2.2 hd, Nat.cast_zero, zero_div]
      set eSum : ℕ := (L.map efn).sum
      have hHJ_coeff : HJ.coeff k' = (eSum : ℚ) / (k'.factorial : ℚ) := by
        have hlist : ∀ l : List (Ideal (MvPolynomial σ K) × ℕ), (∀ pa ∈ l, pa ∈ L) →
            ((l.map Hfn).sum).coeff k' = ((l.map efn).sum : ℚ) / (k'.factorial : ℚ) := by
          intro l hl
          induction l with
          | nil => simp
          | cons pa tl ihtl =>
            have hpa := hl pa List.mem_cons_self
            simp only [List.map_cons, List.sum_cons, Polynomial.coeff_add, Nat.cast_add, add_div,
              hHcoeff pa hpa, ihtl fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)]
        exact hlist L fun _ h ↦ h
      have heSum_pos : 0 < eSum := by
        obtain ⟨Q, hQmin⟩ := hJmin_ne
        obtain ⟨a, haL⟩ := mem_filtration_of_mem_minimalPrimes
          (fun pa hpa ↦ ⟨(hLmem pa hpa).2.1, (hLmem pa hpa).2.2⟩) hLprod hQmin
        have hQdim : ringKrullDim (MvPolynomial σ K ⧸ Q) = ((k' + 1 : ℕ) : WithBot ℕ∞) := by
          have hadd := ringKrullDim_minimalPrime_add_one hiP hQmin
          rw [hdim] at hadd
          have : Q.IsPrime := hQmin.1.1
          obtain ⟨dQ, hdQ⟩ := ringKrullDim_quotient_eq_nat Q
          rw [hdQ] at hadd ⊢
          have hadd' : ((dQ + 1 : ℕ) : WithBot ℕ∞) = ((k' + 1 + 1 : ℕ) : WithBot ℕ∞) := by
            simpa only [Nat.cast_add, Nat.cast_one] using hadd
          have : dQ + 1 = k' + 1 + 1 := by exact_mod_cast hadd'
          have : dQ = k' + 1 := by omega
          rw [this]
        have heQ_pos : 0 < efn (Q, a) := by
          dsimp only [efn]
          split_ifs with h1
          · exact ((hLpoly (Q, a) h1).choose_spec.choose_spec.2.2.1 hQdim).choose_spec.1
          · exact absurd haL h1
        have hmem_e : efn (Q, a) ∈ L.map efn := List.mem_map_of_mem haL
        exact lt_of_lt_of_le heQ_pos (List.le_sum_of_mem hmem_e)
      have hHJ_coeff_ne : HJ.coeff k' ≠ 0 := by
        rw [hHJ_coeff]
        exact div_ne_zero (by positivity) (by positivity)
      have hHJ_ne : HJ ≠ 0 := fun h0 ↦ hHJ_coeff_ne (by simp [h0])
      have hHJ_deg : HJ.natDegree = k' :=
        le_antisymm hHJ_deg_le (Polynomial.le_natDegree_of_ne_zero hHJ_coeff_ne)
      have hHJ_lc : HJ.leadingCoeff = (eSum : ℚ) / (k'.factorial : ℚ) := by
        rw [Polynomial.leadingCoeff, hHJ_deg, hHJ_coeff]
      obtain ⟨HP, hHP_deg, hHP_lc, hHP_eval⟩ :=
        discrete_integrate_hilbert (hilbertFun P) TJ k' HJ hHJ_deg hHJ_ne fun t ht ↦ by
          have h1 := hdiff_nat t
          have h2 := hHJ_eval (t + 1) (by omega)
          have h1q : (hilbertFun P (t + 1) : ℚ) =
              (hilbertFun J (t + 1) : ℚ) + (hilbertFun P t : ℚ) := by exact_mod_cast h1
          linarith
      refine ⟨HP, TJ, eSum, heSum_pos, hHP_deg, ?_, hHP_eval⟩
      rw [hHP_lc, hHJ_lc, div_div, ← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_mul,
        mul_comm k'.factorial, ← Nat.factorial_succ]

/-- The **Hilbert degree** (projective degree) of a homogeneous prime ideal `P ⊆ K[σ]` of positive
Krull dimension, extracted from the leading coefficient of its Hilbert polynomial (`0` otherwise).
-/
noncomputable def homogDegree {σ K : Type*} [Field K] [Finite σ]
    (P : Ideal (MvPolynomial σ K)) : ℕ := by
  classical
  exact if h : IsHomogIdeal P ∧ P.IsPrime ∧
      ∃ k : ℕ, ringKrullDim (MvPolynomial σ K ⧸ P) = ((k + 1 : ℕ) : WithBot ℕ∞) then
    have : P.IsPrime := h.2.1
    (exists_hilbertPoly_of_isHomogIdeal_isPrime h.1
      h.2.2.choose_spec).choose_spec.choose_spec.choose
  else 0

theorem homogDegree_spec {σ K : Type*} [Field K] [Finite σ]
    {P : Ideal (MvPolynomial σ K)} (hPhom : IsHomogIdeal P) [P.IsPrime] {k : ℕ}
    (hdim : ringKrullDim (MvPolynomial σ K ⧸ P) = ((k + 1 : ℕ) : WithBot ℕ∞)) :
    0 < homogDegree P ∧ ∃ (H : Polynomial ℚ) (T₀ : ℕ), H.natDegree = k ∧
      H.leadingCoeff = (homogDegree P : ℚ) / (k.factorial : ℚ) ∧
      ∀ t : ℕ, T₀ ≤ t → (hilbertFun P t : ℚ) = H.eval (t : ℚ) := by
  classical
  have hcond : IsHomogIdeal P ∧ P.IsPrime ∧
      ∃ k' : ℕ, ringKrullDim (MvPolynomial σ K ⧸ P) = ((k' + 1 : ℕ) : WithBot ℕ∞) :=
    ⟨hPhom, inferInstance, k, hdim⟩
  let k' := hcond.2.2.choose
  let hex := exists_hilbertPoly_of_isHomogIdeal_isPrime hPhom hcond.2.2.choose_spec
  have heq : homogDegree P = hex.choose_spec.choose_spec.choose := by
    dsimp only [homogDegree, hex]
    split_ifs
    rfl
  have hk_eq : k' = k := by
    have h1 : ((k' + 1 : ℕ) : WithBot ℕ∞) = ((k + 1 : ℕ) : WithBot ℕ∞) :=
      hcond.2.2.choose_spec.symm.trans hdim
    have : k' + 1 = k + 1 := by exact_mod_cast h1
    omega
  rcases hex.choose_spec.choose_spec.choose_spec with ⟨hpos, hdeg, hlc, heval⟩
  refine ⟨heq ▸ hpos, hex.choose, hex.choose_spec.choose, hdeg.trans hk_eq, ?_, heval⟩
  calc hex.choose.leadingCoeff
      = (hex.choose_spec.choose_spec.choose : ℚ) / (k'.factorial : ℚ) := hlc
    _ = (homogDegree P : ℚ) / (k.factorial : ℚ) := by rw [heq, hk_eq]

private lemma homogDegree_eq_of_hilbertPoly {σ K : Type*} [Field K] [Finite σ]
    {P : Ideal (MvPolynomial σ K)} (hPhom : IsHomogIdeal P) [P.IsPrime] {k e T₀ : ℕ}
    (hdim : ringKrullDim (MvPolynomial σ K ⧸ P) = ((k + 1 : ℕ) : WithBot ℕ∞))
    {H : Polynomial ℚ} (hlc : H.leadingCoeff = (e : ℚ) / (k.factorial : ℚ))
    (heval : ∀ t : ℕ, T₀ ≤ t → (hilbertFun P t : ℚ) = H.eval (t : ℚ)) :
    homogDegree P = e := by
  obtain ⟨_, H', T', _, hlc', heval'⟩ := homogDegree_spec hPhom hdim
  have hHH' : H = H' := polynomial_eq_of_eventually_eval_eq H H' (max T₀ T') fun t ht ↦ by
    rw [← heval t (le_trans (le_max_left _ _) ht), heval' t (le_trans (le_max_right _ _) ht)]
  rw [hHH', hlc'] at hlc
  have hf : (k.factorial : ℚ) ≠ 0 := by positivity
  have hq : (homogDegree P : ℚ) = (e : ℚ) := by
    field_simp [hf] at hlc
    exact hlc
  exact_mod_cast hq

private lemma hilbertFun_bot {σ K : Type*} [Field K] [Fintype σ] (t : ℕ) :
    hilbertFun (⊥ : Ideal (MvPolynomial σ K)) t = Nat.choose (t + Fintype.card σ - 1) t := by
  classical
  have hbot : homogPiece (⊥ : Ideal (MvPolynomial σ K)) t = ⊥ := by
    ext ⟨p, _⟩
    rw [mem_homogPiece_iff]
    simp
  rw [hilbertFun_eq, hbot,
    (Submodule.quotEquivOfEqBot _ rfl).finrank_eq]
  -- Basis of `homogeneousSubmodule σ K t` indexed by `{m : σ →₀ ℕ // m.degree = t} ≃ Sym σ t`.
  let eMon : {m : σ →₀ ℕ // m.degree = t} ≃ Sym σ t :=
    { toFun := fun m ↦ ⟨Multiset.toFinsupp.symm m.1, by
        change Multiset.card (Finsupp.toMultiset m.1) = t
        rw [Finsupp.card_toMultiset]
        exact m.2⟩
      invFun := fun s ↦ ⟨Multiset.toFinsupp s.1, by
        change (Multiset.toFinsupp s.1).sum (fun _ ↦ id) = t
        rw [← Finsupp.card_toMultiset]
        change Multiset.card (Multiset.toFinsupp.symm (Multiset.toFinsupp s.1)) = t
        rw [AddEquiv.symm_apply_apply]
        exact s.2⟩
      left_inv := fun m ↦ Subtype.ext (Multiset.toFinsupp.apply_symm_apply m.1)
      right_inv := fun s ↦ Subtype.ext (Multiset.toFinsupp.symm_apply_apply s.1) }
  let : Fintype {m : σ →₀ ℕ // m.degree = t} := Fintype.ofEquiv (Sym σ t) eMon.symm
  let b : Module.Basis {m : σ →₀ ℕ // m.degree = t} K (MvPolynomial.homogeneousSubmodule σ K t) :=
    Module.Basis.mk
      (v := fun m ↦ ⟨MvPolynomial.monomial m.1 1, MvPolynomial.isHomogeneous_monomial 1 m.2⟩)
      (by
        rw [linearIndependent_iff']
        intro s c hc m hm
        have h0 := congrArg (fun x : MvPolynomial.homogeneousSubmodule σ K t ↦ x.1.coeff m.1) hc
        simp only [ZeroMemClass.coe_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
          Submodule.coe_sum, SetLike.val_smul, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
          MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero] at h0
        rw [Finset.sum_eq_single m] at h0
        · simpa using h0
        · intro m' _ hne; exact ite_eq_right_iff.mpr (fun heq ↦ absurd (Subtype.ext heq) hne)
        · intro hnot; exact absurd hm hnot)
      (by
        intro ⟨p, hp⟩ _
        rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨fun m ↦ p.coeff m.1, Subtype.ext ?_⟩
        ext d
        simp only [Submodule.coe_sum, SetLike.val_smul, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one,
          mul_zero]
        by_cases hd : d.degree = t
        · rw [Finset.sum_eq_single ⟨d, hd⟩]
          · simp
          · intro m _ hne; exact ite_eq_right_iff.mpr (fun heq ↦ absurd (Subtype.ext heq) hne)
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · have h0 : ∑ m : {m : σ →₀ ℕ // m.degree = t},
              (if m.1 = d then p.coeff m.1 else 0) = 0 :=
            Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ m.2) hd
          rw [h0]
          exact (hp.coeff_eq_zero hd).symm)
  rw [Module.finrank_eq_card_basis b, Fintype.card_congr eMon, Sym.card_sym_eq_choose, add_comm]

theorem homogDegree_bot {n : ℕ} {K : Type*} [Field K] :
    homogDegree (⊥ : Ideal (MvPolynomial (Option (Fin n)) K)) = 1 := by
  have hdim : ringKrullDim
      (MvPolynomial (Option (Fin n)) K ⧸ (⊥ : Ideal (MvPolynomial (Option (Fin n)) K))) =
      ((n + 1 : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
  refine homogDegree_eq_of_hilbertPoly isHomogIdeal_bot hdim (H := binomPoly n) (T₀ := 0)
    (by rw [binomPoly_leadingCoeff, Nat.cast_one, one_div]) fun t _ ↦ ?_
  rw [hilbertFun_bot, Fintype.card_option, Fintype.card_fin, show t + (n + 1) - 1 = t + n by omega,
    eval_binomPoly, Nat.choose_symm_add]

end HilbertPolynomial


end Papers.arxiv_2210_01183
