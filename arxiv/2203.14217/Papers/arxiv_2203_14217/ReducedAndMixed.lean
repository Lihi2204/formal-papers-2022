module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rameez Raja, Samir Ahmad Wagay,
   "Realization of zero-divisor graphs of finite commutative rings as threshold graphs",
   arXiv:2203.14217v1, https://arxiv.org/abs/2203.14217. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.AlternatingThreshold
public import PaperLib.Combinatorics.SimpleGraph.BeckZeroDivisor
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Artinian.Ring

import Mathlib.Algebra.Ring.Fin
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.FinCases

/-!
# Threshold Realization of Zero-Divisor Graphs: Reduced, Local-Product, and Mixed Rings

This module formalizes Mahadev–Peled's criterion, reduced rings, products of
`r ≥ 2` local non-field rings, mixed Artinian products, and general finite
commutative ring threshold classification from Rameez Raja and Samir Ahmad Wagay, *"Realization
of zero-divisor graphs of finite commutative rings as threshold graphs"* (`arXiv:2203.14217v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations and source correspondence

* Mahadev–Peled: `thm5_isThresholdGraph_iff_not_hasAlternatingFourCycle`,
  `thm5_isThresholdGraph_iff_isEmpty_forbidden`.
* Reduced: `thm6_prod_fields_isThresholdGraph`, `thm6_prod_fields_iff`,
  `thm6_pi_fields_iff`, `thm6_reduced_ring_iff`, `thm6_reduced_ring_iff_zmod`.
* Local/mixed: `exists_mem_nonZeroZeroDivisors_of_not_isField`,
  `lem10_prod_local_not_threshold`, `lem10_prod_two_local_not_threshold`,
  `thm11_mixed_not_threshold`.
* Decomposition & classification: `finite_commRing_artinian_decomp`,
  `nonLocal_finite_commRing_isThresholdGraph_iff`, `finite_commRing_not_isThresholdGraph_iff`,
  `finite_commRing_isThresholdGraph_iff`, and `witness_*`.
-/

public section

namespace Papers.arxiv_2203_14217

universe u

/-- A finite simple graph `G` is a threshold graph iff `G` contains no alternating 4-cycle. -/
theorem thm5_isThresholdGraph_iff_not_hasAlternatingFourCycle
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.IsThresholdGraph ↔ ¬ G.HasAlternatingFourCycle :=
  SimpleGraph.isThresholdGraph_iff_not_hasAlternatingFourCycle

/-- A finite simple graph `G` is a threshold graph iff it contains no induced `pathGraph 4`,
`cycleGraph 4`, or `twoK2Graph`. -/
theorem thm5_isThresholdGraph_iff_isEmpty_forbidden
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.IsThresholdGraph ↔
      IsEmpty (SimpleGraph.pathGraph 4 ↪g G) ∧
        IsEmpty (SimpleGraph.cycleGraph 4 ↪g G) ∧
        IsEmpty (SimpleGraph.twoK2Graph ↪g G) :=
  SimpleGraph.isThresholdGraph_iff_isEmpty_forbidden_embeddings

private lemma two_le_natCard_of_nontrivial {A : Type*} [Finite A] [Nontrivial A] :
    2 ≤ Nat.card A := by
  cases nonempty_fintype A; rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card

private lemma eq_zero_or_one_of_card_eq_two {F : Type*} [Field F] [Finite F]
    (hF : Nat.card F = 2) (x : F) : x = 0 ∨ x = 1 := by
  classical
  cases nonempty_fintype F
  rw [Nat.card_eq_fintype_card] at hF
  have hpair : ({0, 1} : Finset F).card = Fintype.card F := by
    rw [Finset.card_pair (zero_ne_one : (0 : F) ≠ 1), hF]
  have hx : x ∈ ({0, 1} : Finset F) := (Finset.eq_univ_of_card _ hpair) ▸ Finset.mem_univ x
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hx

private lemma exists_ne_zero_ne_one_of_two_lt_card {F : Type*} [Field F] [Finite F]
    (hF : 2 < Nat.card F) : ∃ x : F, x ≠ 0 ∧ x ≠ 1 := by
  classical
  by_contra! hall
  cases nonempty_fintype F
  have hsub : (Finset.univ : Finset F) ⊆ {0, 1} := fun x _ ↦ by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using or_iff_not_imp_left.mpr (hall x)
  have hle : Fintype.card F ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
  rw [Nat.card_eq_fintype_card] at hF
  omega

private lemma hasAlternatingFourCycle_beck_of_witness {R : Type*} [CommRing R]
    {a b c d : R} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (eab : a * b = 0) (ecd : c * d = 0) (nac : a * c ≠ 0) (nbd : b * d ≠ 0) :
    (SimpleGraph.beckZeroDivisorGraph R).HasAlternatingFourCycle :=
  SimpleGraph.hasAlternatingFourCycle_iff.mpr
    ⟨a, b, c, d, SimpleGraph.isAlternatingFourCycle_iff.mpr
      ⟨hab, hac, had, hbc, hbd, hcd,
        SimpleGraph.beckZeroDivisorGraph_adj.mpr ⟨hab, eab⟩,
        SimpleGraph.beckZeroDivisorGraph_adj.mpr ⟨hcd, ecd⟩,
        fun h ↦ nac (SimpleGraph.beckZeroDivisorGraph_adj.mp h).2,
        fun h ↦ nbd (SimpleGraph.beckZeroDivisorGraph_adj.mp h).2⟩⟩

private lemma not_hasAlternatingFourCycle_prod_of_forall_zero_or_one
    {F₁ F₂ : Type*} [Field F₁] [Field F₂] (h₁ : ∀ x : F₁, x = 0 ∨ x = 1) :
    ¬ (SimpleGraph.beckZeroDivisorGraph (F₁ × F₂)).HasAlternatingFourCycle := by
  intro hAlt
  obtain ⟨a, b, c, d, h⟩ := SimpleGraph.hasAlternatingFourCycle_iff.mp hAlt
  rw [SimpleGraph.isAlternatingFourCycle_iff] at h
  rcases h with ⟨hab, hac, had, hbc, hbd, hcd, eab, ecd, nac, nbd⟩
  have huniv := SimpleGraph.isUniversal_zero_beckZeroDivisorGraph (F₁ × F₂)
  have ha0 : a ≠ (0, 0) := fun h ↦ by subst h; exact nac (huniv hac)
  have hb0 : b ≠ (0, 0) := fun h ↦ by subst h; exact nbd (huniv hbd)
  have hc0 : c ≠ (0, 0) := fun h ↦ by subst h; exact nac (huniv hac.symm).symm
  have hd0 : d ≠ (0, 0) := fun h ↦ by subst h; exact nbd (huniv hbd.symm).symm
  have hsnd_zero : ∀ u : F₁ × F₂, u ≠ (0, 0) → u.2 = 0 → u = (1, 0) := fun u hu0 hu2 ↦ by
    rcases h₁ u.1 with hu1 | hu1
    · exact absurd (Prod.ext hu1 hu2) hu0
    · exact Prod.ext hu1 hu2
  have hindep : ∀ {u v : F₁ × F₂}, u.2 ≠ 0 → v.2 ≠ 0 →
      ¬ (SimpleGraph.beckZeroDivisorGraph (F₁ × F₂)).Adj u v := fun hu hv hadj ↦
    mul_ne_zero hu hv (congrArg Prod.snd (SimpleGraph.beckZeroDivisorGraph_adj.mp hadj).2)
  by_cases ha2 : a.2 = 0
  · have ha_eq : a = (1, 0) := hsnd_zero a ha0 ha2
    exact hindep (fun hc2 ↦ hac (ha_eq.trans (hsnd_zero c hc0 hc2).symm))
      (fun hd2 ↦ had (ha_eq.trans (hsnd_zero d hd0 hd2).symm)) ecd
  · by_cases hb2 : b.2 = 0
    · have hb_eq : b = (1, 0) := hsnd_zero b hb0 hb2
      exact hindep (fun hc2 ↦ hbc (hb_eq.trans (hsnd_zero c hc0 hc2).symm))
        (fun hd2 ↦ hbd (hb_eq.trans (hsnd_zero d hd0 hd2).symm)) ecd
    · exact hindep ha2 hb2 eab

/-- The Beck zero-divisor graph of a product `F₁ × F₂` of two finite fields with `Nat.card F₁ = 2`
or `Nat.card F₂ = 2` is a threshold graph. -/
theorem thm6_prod_fields_isThresholdGraph {F₁ F₂ : Type*}
    [Field F₁] [Field F₂] [Finite F₁] [Finite F₂]
    (h : Nat.card F₁ = 2 ∨ Nat.card F₂ = 2) :
    (SimpleGraph.beckZeroDivisorGraph (F₁ × F₂)).IsThresholdGraph := by
  rcases h with h1 | h2
  · exact (thm5_isThresholdGraph_iff_not_hasAlternatingFourCycle _).mpr
      (not_hasAlternatingFourCycle_prod_of_forall_zero_or_one (eq_zero_or_one_of_card_eq_two h1))
  · exact (RingEquiv.prodComm (R := F₁) (S := F₂)).beckZeroDivisorGraphIso.isThresholdGraph_iff.mpr
      ((thm5_isThresholdGraph_iff_not_hasAlternatingFourCycle _).mpr
        (not_hasAlternatingFourCycle_prod_of_forall_zero_or_one (eq_zero_or_one_of_card_eq_two h2)))

/-- For finite fields `F₁, F₂`, `SimpleGraph.beckZeroDivisorGraph (F₁ × F₂)` is a threshold graph
iff `Nat.card F₁ = 2` or `Nat.card F₂ = 2`. -/
theorem thm6_prod_fields_iff {F₁ F₂ : Type*} [Field F₁] [Field F₂] [Finite F₁] [Finite F₂] :
    (SimpleGraph.beckZeroDivisorGraph (F₁ × F₂)).IsThresholdGraph ↔
      Nat.card F₁ = 2 ∨ Nat.card F₂ = 2 := by
  refine ⟨fun hT ↦ ?_, thm6_prod_fields_isThresholdGraph⟩
  by_contra! hne
  obtain ⟨x, hx0, hx1⟩ := exists_ne_zero_ne_one_of_two_lt_card
    (lt_of_le_of_ne two_le_natCard_of_nontrivial hne.1.symm)
  obtain ⟨y, hy0, hy1⟩ := exists_ne_zero_ne_one_of_two_lt_card
    (lt_of_le_of_ne two_le_natCard_of_nontrivial hne.2.symm)
  refine (thm5_isThresholdGraph_iff_not_hasAlternatingFourCycle _).mp hT ?_
  refine hasAlternatingFourCycle_beck_of_witness (a := ((1 : F₁), (0 : F₂)))
    (b := (0, y)) (c := (x, 0)) (d := (0, 1))
    (fun h ↦ one_ne_zero (congrArg Prod.fst h)) (fun h ↦ hx1 (congrArg Prod.fst h).symm)
    (fun h ↦ one_ne_zero (congrArg Prod.fst h)) (fun h ↦ hx0 (congrArg Prod.fst h).symm)
    (fun h ↦ hy1 (congrArg Prod.snd h)) (fun h ↦ hx0 (congrArg Prod.fst h))
    (by simp) (by simp) (by simp [hx0]) (by simp [hy0])

private lemma piSingle_mul_piSingle_eq_zero {n : ℕ} {A : Fin n → Type*}
    [∀ i, CommRing (A i)] {i j : Fin n} (hij : i ≠ j) (a : A i) (b : A j) :
    Pi.single i a * Pi.single j b = 0 := by
  ext k; simp only [Pi.mul_apply, Pi.zero_apply]
  by_cases hki : k = i
  · subst hki; rw [Pi.single_eq_same, Pi.single_eq_of_ne hij, mul_zero]
  · rw [Pi.single_eq_of_ne hki, zero_mul]

private lemma piSingle_mul_piSingle_self {n : ℕ} {A : Fin n → Type*}
    [∀ i, CommRing (A i)] (i : Fin n) (a b : A i) :
    Pi.single i a * Pi.single i b = Pi.single i (a * b) := by
  ext k; simp only [Pi.mul_apply]
  by_cases hki : k = i
  · subst hki; simp only [Pi.single_eq_same]
  · simp only [Pi.single_eq_of_ne hki, zero_mul]

private lemma piSingle_ne_zero {n : ℕ} {A : Fin n → Type*}
    [∀ i, CommRing (A i)] (i : Fin n) {a : A i} (ha : a ≠ 0) : Pi.single i a ≠ 0 :=
  fun h ↦ ha (by simpa using congrFun h i)

private lemma hasAlternatingFourCycle_pi_fields {n : ℕ} {F : Fin n → Type*}
    [∀ i, Field (F i)] (hn : 3 ≤ n) :
    (SimpleGraph.beckZeroDivisorGraph (∀ i, F i)).HasAlternatingFourCycle := by
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩; let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  let e0 : ∀ i, F i := Pi.single i0 (1 : F i0)
  let e1 : ∀ i, F i := Pi.single i1 (1 : F i1)
  let e2 : ∀ i, F i := Pi.single i2 (1 : F i2)
  refine hasAlternatingFourCycle_beck_of_witness
    (a := e0 + e2) (b := e1) (c := e0) (d := e1 + e2)
    (fun h ↦ by have := congrFun h i1; simp [e0, e1, e2, h01.symm, h12.symm] at this)
    (fun h ↦ by have := congrFun h i2; simp [e0, e2, h02.symm] at this)
    (fun h ↦ by have := congrFun h i0; simp [e0, e1, e2, h01, h02] at this)
    (fun h ↦ by have := congrFun h i0; simp [e0, e1, h01] at this)
    (fun h ↦ by have := congrFun h i2; simp [e1, e2, h12] at this)
    (fun h ↦ by have := congrFun h i0; simp [e0, e1, e2, h01, h02] at this)
    (by rw [add_mul, piSingle_mul_piSingle_eq_zero h01, piSingle_mul_piSingle_eq_zero h12.symm,
          add_zero])
    (by rw [mul_add, piSingle_mul_piSingle_eq_zero h01,
          piSingle_mul_piSingle_eq_zero h02, add_zero])
    (by rw [add_mul, piSingle_mul_piSingle_self, piSingle_mul_piSingle_eq_zero h02.symm, add_zero,
          one_mul]; exact piSingle_ne_zero i0 one_ne_zero)
    (by rw [mul_add, piSingle_mul_piSingle_self, piSingle_mul_piSingle_eq_zero h12, add_zero,
          one_mul]; exact piSingle_ne_zero i1 one_ne_zero)

/-- For `n ≥ 1` finite fields `F : Fin n → Type*`, `SimpleGraph.beckZeroDivisorGraph (∀ i, F i)`
is a connected threshold graph iff `n = 1`, or `n = 2` and at least one factor has cardinality
`2`. -/
theorem thm6_pi_fields_iff {n : ℕ} {F : Fin n → Type*}
    [∀ i, Field (F i)] [∀ i, Finite (F i)] (hn : 1 ≤ n) :
    ((SimpleGraph.beckZeroDivisorGraph (∀ i, F i)).IsThresholdGraph ∧
        (SimpleGraph.beckZeroDivisorGraph (∀ i, F i)).Connected) ↔
      n = 1 ∨ (n = 2 ∧ ∃ i : Fin n, Nat.card (F i) = 2) := by
  refine ⟨fun ⟨hT, _⟩ ↦ ?_, fun h ↦ ⟨?_, SimpleGraph.beckZeroDivisorGraph_connected _⟩⟩
  · by_cases h1 : n = 1
    · exact Or.inl h1
    · by_cases h2 : n = 2
      · subst h2
        have hT2 := (RingEquiv.piFinTwo F).beckZeroDivisorGraphIso.isThresholdGraph_iff.mp hT
        rcases thm6_prod_fields_iff.mp hT2 with hc0 | hc1
        · exact Or.inr ⟨rfl, 0, hc0⟩
        · exact Or.inr ⟨rfl, 1, hc1⟩
      · exact absurd (hasAlternatingFourCycle_pi_fields (F := F) (by omega))
          ((thm5_isThresholdGraph_iff_not_hasAlternatingFourCycle _).mp hT)
  · rcases h with rfl | ⟨rfl, i, hi⟩
    · exact (RingEquiv.piUnique F).beckZeroDivisorGraphIso.isThresholdGraph_iff.mpr
        (SimpleGraph.beckZeroDivisorGraph_isThresholdGraph_of_noZeroDivisors (F 0))
    · refine (RingEquiv.piFinTwo F).beckZeroDivisorGraphIso.isThresholdGraph_iff.mpr ?_
      fin_cases i
      · exact thm6_prod_fields_isThresholdGraph (Or.inl hi)
      · exact thm6_prod_fields_isThresholdGraph (Or.inr hi)

private lemma isField_iff_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    IsField R ↔ IsField S :=
  ⟨fun h ↦ e.symm.toMulEquiv.isField h, fun h ↦ e.toMulEquiv.isField h⟩

/-- For a nontrivial finite reduced commutative ring `R : Type u`,
`SimpleGraph.beckZeroDivisorGraph R` is a threshold graph iff `R` is a field or `R ≃+* F₁ × F₂`
for finite fields `F₁, F₂ : Type u` with `Nat.card F₁ = 2`. -/
theorem thm6_reduced_ring_iff {R : Type u} [CommRing R] [Nontrivial R] [Finite R] [IsReduced R] :
    (SimpleGraph.beckZeroDivisorGraph R).IsThresholdGraph ↔
      IsField R ∨
        ∃ (F₁ F₂ : Type u) (_ : Field F₁) (_ : Field F₂),
          Finite F₁ ∧ Finite F₂ ∧ Nat.card F₁ = 2 ∧ Nonempty (R ≃+* F₁ × F₂) := by
  classical
  refine ⟨fun hT ↦ ?_, fun h ↦ ?_⟩
  · have : IsArtinianRing R := isArtinian_of_finite
    cases nonempty_fintype (MaximalSpectrum R)
    obtain ⟨n, hn⟩ : ∃ n, Fintype.card (MaximalSpectrum R) = n := ⟨_, rfl⟩
    let eqv : Fin n ≃ MaximalSpectrum R :=
      (finCongr hn.symm).trans (Fintype.equivFin (MaximalSpectrum R)).symm
    let F : Fin n → Type u := fun i ↦ R ⧸ (eqv i).asIdeal
    let _ : ∀ i, Field (F i) := fun i ↦ Ideal.Quotient.field (eqv i).asIdeal
    have hfin : ∀ i, Finite (F i) := fun i ↦ Finite.of_surjective _ Ideal.Quotient.mk_surjective
    have eR : R ≃+* ∀ i : Fin n, F i :=
      (IsArtinianRing.equivPi R).toRingEquiv.trans (RingEquiv.piCongrLeft _ eqv).symm
    have hne : Nonempty (MaximalSpectrum R) := by
      obtain ⟨M, hM, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal R) bot_ne_top
      exact ⟨⟨M, hM⟩⟩
    have hn_pos : 1 ≤ n := hn ▸ Fintype.card_pos
    have hTpi := eR.beckZeroDivisorGraphIso.isThresholdGraph_iff.mp hT
    rcases (thm6_pi_fields_iff hn_pos).mp
        ⟨hTpi, SimpleGraph.beckZeroDivisorGraph_connected _⟩ with h1 | ⟨h2, i, hi⟩
    · subst h1
      left
      exact (isField_iff_of_ringEquiv (eR.trans (RingEquiv.piUnique F))).mpr
        (Field.toIsField (F 0))
    · subst h2
      right
      have e2 : R ≃+* F 0 × F 1 := eR.trans (RingEquiv.piFinTwo F)
      fin_cases i
      · exact ⟨F 0, F 1, inferInstance, inferInstance, hfin 0, hfin 1, hi, ⟨e2⟩⟩
      · exact ⟨F 1, F 0, inferInstance, inferInstance, hfin 1, hfin 0, hi,
          ⟨e2.trans (RingEquiv.prodComm (R := F 0) (S := F 1))⟩⟩
  · rcases h with hF | ⟨F₁, F₂, _, _, _, _, hcard, ⟨e⟩⟩
    · let _ : Field R := hF.toField
      exact SimpleGraph.beckZeroDivisorGraph_isThresholdGraph_of_noZeroDivisors R
    · exact e.beckZeroDivisorGraphIso.isThresholdGraph_iff.mpr
        (thm6_prod_fields_isThresholdGraph (Or.inl hcard))

/-- For a nontrivial finite reduced commutative ring `R : Type u`,
`SimpleGraph.beckZeroDivisorGraph R` is a threshold graph iff `R` is a field or
`R ≃+* ZMod 2 × F` for some finite field `F : Type u`. -/
theorem thm6_reduced_ring_iff_zmod {R : Type u} [CommRing R] [Nontrivial R] [Finite R]
    [IsReduced R] :
    (SimpleGraph.beckZeroDivisorGraph R).IsThresholdGraph ↔
      IsField R ∨ ∃ (F : Type u) (_ : Field F), Finite F ∧ Nonempty (R ≃+* ZMod 2 × F) := by
  refine ⟨fun hT ↦ ?_, fun h ↦ ?_⟩
  · rcases thm6_reduced_ring_iff.mp hT with hF | ⟨F₁, F₂, _, _, _, _, hcard, ⟨e⟩⟩
    · exact Or.inl hF
    · right
      cases nonempty_fintype F₁; rw [Nat.card_eq_fintype_card] at hcard
      let eZ : F₁ ≃+* ZMod 2 := (ZMod.ringEquivOfPrime F₁ Nat.prime_two hcard).symm
      exact ⟨F₂, inferInstance, inferInstance,
        ⟨e.trans (RingEquiv.prodCongr eZ (RingEquiv.refl F₂))⟩⟩
  · rcases h with hF | ⟨F, _, _, ⟨e⟩⟩
    · let _ : Field R := hF.toField
      exact SimpleGraph.beckZeroDivisorGraph_isThresholdGraph_of_noZeroDivisors R
    · have hcard : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
      exact e.beckZeroDivisorGraphIso.isThresholdGraph_iff.mpr
        (thm6_prod_fields_isThresholdGraph (Or.inl hcard))

/-- Every nontrivial finite commutative ring that is not a field has a nonzero zero divisor. -/
theorem exists_mem_nonZeroZeroDivisors_of_not_isField
    {A : Type*} [CommRing A] [Nontrivial A] [Finite A] (hnf : ¬ IsField A) :
    (Ring.nonZeroZeroDivisors A).Nonempty := by
  by_contra! h_empty
  have : NoZeroDivisors A := Ring.nonZeroZeroDivisors_eq_empty_iff_noZeroDivisors.mp h_empty
  have : IsDomain A := NoZeroDivisors.to_isDomain A; exact hnf (Finite.isField_of_domain A)

private lemma ne_zero_and_ne_one_of_mem_nonZeroZeroDivisors {A : Type*} [CommRing A]
    {a : A} (ha : a ∈ Ring.nonZeroZeroDivisors A) : a ≠ 0 ∧ a ≠ 1 :=
  ⟨ha.1, fun h1 ↦ Ring.not_isUnit_of_mem_zeroDivisors ha.2 (h1 ▸ isUnit_one)⟩

/-- If `r ≥ 2` and each `R i` is a finite commutative local ring that is not a field, then
`SimpleGraph.beckZeroDivisorGraph (∀ i, R i)` is not a threshold graph. -/
theorem lem10_prod_local_not_threshold {r : ℕ} (hr : 2 ≤ r) {R : Fin r → Type*}
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)] [∀ i, IsLocalRing (R i)]
    (hnf : ∀ i, ¬ IsField (R i)) :
    ¬ (SimpleGraph.beckZeroDivisorGraph (∀ i, R i)).IsThresholdGraph := by
  let i0 : Fin r := ⟨0, by omega⟩; let i1 : Fin r := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  obtain ⟨a, ha⟩ := exists_mem_nonZeroZeroDivisors_of_not_isField (hnf i0)
  obtain ⟨b, hb⟩ := exists_mem_nonZeroZeroDivisors_of_not_isField (hnf i1)
  obtain ⟨ha0, ha1⟩ := ne_zero_and_ne_one_of_mem_nonZeroZeroDivisors ha
  obtain ⟨hb0, hb1⟩ := ne_zero_and_ne_one_of_mem_nonZeroZeroDivisors hb
  refine fun hT ↦ (thm5_isThresholdGraph_iff_not_hasAlternatingFourCycle _).mp hT ?_
  refine hasAlternatingFourCycle_beck_of_witness (a := Pi.single i0 (1 : R i0))
    (b := Pi.single i1 (1 : R i1)) (c := Pi.single i0 a) (d := Pi.single i1 b)
    (fun h ↦ by have := congrFun h i0; simp [h01.symm] at this)
    (fun h ↦ ha1.symm (by simpa using congrFun h i0))
    (fun h ↦ by have := congrFun h i0; simp [h01.symm] at this)
    (fun h ↦ by have := congrFun h i1; simp [h01] at this)
    (fun h ↦ hb1.symm (by simpa using congrFun h i1))
    (fun h ↦ ha0 (by simpa [h01.symm] using congrFun h i0))
    (piSingle_mul_piSingle_eq_zero h01 _ _) (piSingle_mul_piSingle_eq_zero h01 _ _)
    (by rw [piSingle_mul_piSingle_self, one_mul]; exact piSingle_ne_zero i0 ha0)
    (by rw [piSingle_mul_piSingle_self, one_mul]; exact piSingle_ne_zero i1 hb0)

/-- If `R₁, R₂` are finite commutative local rings that are not fields, then
`SimpleGraph.beckZeroDivisorGraph (R₁ × R₂)` is not a threshold graph. -/
theorem lem10_prod_two_local_not_threshold {R₁ R₂ : Type*}
    [CommRing R₁] [CommRing R₂] [Finite R₁] [Finite R₂] [IsLocalRing R₁] [IsLocalRing R₂]
    (hnf₁ : ¬ IsField R₁) (hnf₂ : ¬ IsField R₂) :
    ¬ (SimpleGraph.beckZeroDivisorGraph (R₁ × R₂)).IsThresholdGraph := by
  obtain ⟨a, ha⟩ := exists_mem_nonZeroZeroDivisors_of_not_isField hnf₁
  obtain ⟨b, hb⟩ := exists_mem_nonZeroZeroDivisors_of_not_isField hnf₂
  obtain ⟨ha0, ha1⟩ := ne_zero_and_ne_one_of_mem_nonZeroZeroDivisors ha
  obtain ⟨hb0, hb1⟩ := ne_zero_and_ne_one_of_mem_nonZeroZeroDivisors hb
  refine fun hT ↦ (thm5_isThresholdGraph_iff_not_hasAlternatingFourCycle _).mp hT ?_
  refine hasAlternatingFourCycle_beck_of_witness (a := ((1 : R₁), (0 : R₂)))
    (b := (0, 1)) (c := (a, 0)) (d := (0, b))
    (fun h ↦ one_ne_zero (congrArg Prod.fst h)) (fun h ↦ ha1.symm (congrArg Prod.fst h))
    (fun h ↦ one_ne_zero (congrArg Prod.fst h)) (fun h ↦ one_ne_zero (congrArg Prod.snd h))
    (fun h ↦ hb1.symm (congrArg Prod.snd h)) (fun h ↦ ha0 (congrArg Prod.fst h))
    (by simp) (by simp) (by simp [ha0]) (by simp [hb0])

/-- If `r ≥ 1`, `s ≥ 1`, each `R i` is a finite commutative local ring that is not a field, and each
`F j` is a finite field, then `SimpleGraph.beckZeroDivisorGraph ((∀ i, R i) × (∀ j, F j))` is not
a threshold graph. -/
theorem thm11_mixed_not_threshold {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    {R : Fin r → Type*} {F : Fin s → Type*}
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)] [∀ i, IsLocalRing (R i)]
    (hnf : ∀ i, ¬ IsField (R i)) [∀ j, Field (F j)] [∀ j, Finite (F j)] :
    ¬ (SimpleGraph.beckZeroDivisorGraph ((∀ i, R i) × (∀ j, F j))).IsThresholdGraph := by
  let i0 : Fin r := ⟨0, by omega⟩; let j0 : Fin s := ⟨0, by omega⟩
  obtain ⟨a, ha⟩ := exists_mem_nonZeroZeroDivisors_of_not_isField (hnf i0)
  obtain ⟨ha0, ha1⟩ := ne_zero_and_ne_one_of_mem_nonZeroZeroDivisors ha
  obtain ⟨a', ha'0, haa'⟩ := ha.2
  let e0 : ∀ i, R i := Pi.single i0 (1 : R i0)
  let ea : ∀ i, R i := Pi.single i0 a
  let ea' : ∀ i, R i := Pi.single i0 a'
  let f0 : ∀ j, F j := Pi.single j0 (1 : F j0)
  refine fun hT ↦ (thm5_isThresholdGraph_iff_not_hasAlternatingFourCycle _).mp hT ?_
  refine hasAlternatingFourCycle_beck_of_witness (a := (e0, (0 : ∀ j, F j)))
    (b := (0, f0)) (c := (ea, 0)) (d := (ea', f0))
    (fun h ↦ by have := congrFun (congrArg Prod.fst h) i0; simp [e0] at this)
    (fun h ↦ ha1.symm (by simpa [e0, ea] using congrFun (congrArg Prod.fst h) i0))
    (fun h ↦ by have := congrFun (congrArg Prod.snd h) j0; simp [f0] at this)
    (fun h ↦ by have := congrFun (congrArg Prod.snd h) j0; simp [f0] at this)
    (fun h ↦ ha'0
      (by have hv := congrFun (congrArg Prod.fst h) i0; simp [ea'] at hv; exact hv.symm))
    (fun h ↦ by have := congrFun (congrArg Prod.snd h) j0; simp [f0] at this)
    (by simp)
    (by refine Prod.ext ?_ (by simp); change ea * ea' = 0
        rw [piSingle_mul_piSingle_self i0 a a', haa', Pi.single_zero])
    (fun h ↦ ha0 (by simpa [e0, ea] using congrFun (congrArg Prod.fst h) i0))
    (fun h ↦ by have := congrFun (congrArg Prod.snd h) j0; simp [f0] at this)

private def prodSubsingletonRightEquiv (A B : Type*) [CommRing A] [CommRing B] [Subsingleton B] :
    A × B ≃+* A where
  toFun p := p.1; invFun a := (a, 0); left_inv _ := Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl

private def prodSubsingletonLeftEquiv (A B : Type*) [CommRing A] [CommRing B] [Subsingleton A] :
    A × B ≃+* B where
  toFun p := p.2; invFun b := (0, b); left_inv _ := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl

private lemma isLocalRing_quotient_pow_of_isMaximal {R : Type*} [CommRing R]
    (m : Ideal R) [hm : m.IsMaximal] (k : ℕ) (hk : k ≠ 0) : IsLocalRing (R ⧸ m ^ k) := by
  have : Nontrivial (R ⧸ m ^ k) := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    hm.ne_top (top_unique (htop ▸ Ideal.pow_le_self hk))
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦ ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  by_cases ha : a ∈ m
  · right; rw [← map_one (Ideal.Quotient.mk (m ^ k)), ← map_sub]
    refine Ideal.Quotient.isUnit_mk_pow_of_notMem m fun h1a ↦ hm.ne_top ?_
    rw [Ideal.eq_top_iff_one]; simpa using m.add_mem ha h1a
  · exact Or.inl (Ideal.Quotient.isUnit_mk_pow_of_notMem m ha)

/-- Every finite commutative ring `R : Type u` admits `n ≠ 0` such that every quotient
`R ⧸ I.asIdeal ^ n` (`I : MaximalSpectrum R`) is a finite local ring and `R` decomposes into the
product of its non-field local factors and its field factors. -/
theorem finite_commRing_artinian_decomp (R : Type u) [CommRing R] [Finite R] :
    ∃ n : ℕ, n ≠ 0 ∧
      (∀ I : MaximalSpectrum R, IsLocalRing (R ⧸ I.asIdeal ^ n)) ∧
      Nonempty (R ≃+*
        (∀ i : {I : MaximalSpectrum R // ¬ IsField (R ⧸ I.asIdeal ^ n)},
          R ⧸ i.1.asIdeal ^ n) ×
        (∀ j : {I : MaximalSpectrum R // IsField (R ⧸ I.asIdeal ^ n)},
          R ⧸ j.1.asIdeal ^ n)) := by
  classical
  have : IsArtinianRing R := isArtinian_of_finite
  obtain ⟨m, hm⟩ := IsArtinianRing.isNilpotent_nilradical (R := R)
  have hn_nil : nilradical R ^ (m + 1) = ⊥ := by rw [pow_succ, hm, zero_mul, Ideal.zero_eq_bot]
  have hloc : ∀ I : MaximalSpectrum R, IsLocalRing (R ⧸ I.asIdeal ^ (m + 1)) := fun I ↦
    have : I.asIdeal.IsMaximal := I.isMaximal
    isLocalRing_quotient_pow_of_isMaximal I.asIdeal (m + 1) (Nat.succ_ne_zero m)
  let e1 : R ≃+* ∀ I : MaximalSpectrum R, R ⧸ I.asIdeal ^ (m + 1) :=
    ((RingEquiv.quotientBot R).symm.trans (Ideal.quotEquivOfEq hn_nil.symm)).trans
      (IsArtinianRing.quotNilradicalPowEquivPi R (m + 1)).toRingEquiv
  let e2 := RingEquiv.piEquivPiSubtypeProd (fun I : MaximalSpectrum R ↦
    IsField (R ⧸ I.asIdeal ^ (m + 1))) (fun I ↦ R ⧸ I.asIdeal ^ (m + 1))
  exact ⟨m + 1, Nat.succ_ne_zero m, hloc, ⟨(e1.trans e2).trans RingEquiv.prodComm⟩⟩

private lemma not_isLocalRing_of_prod_nontrivial {A B : Type*}
    [CommRing A] [CommRing B] [Nontrivial A] [Nontrivial B] : ¬ IsLocalRing (A × B) := by
  intro _
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (a := ((1, 0) : A × B))
      (b := ((0, 1) : A × B)) (by simp) with h | h
  · exact zero_ne_one (isUnit_zero_iff.mp (h.map (RingHom.snd A B)))
  · exact zero_ne_one (isUnit_zero_iff.mp (h.map (RingHom.fst A B)))

private lemma exists_artinian_fin_decomp (R : Type u) [CommRing R] [Finite R] :
    ∃ (r s : ℕ) (A : Fin r → Type u) (K : Fin s → Type u)
      (_ : ∀ i, CommRing (A i)) (_ : ∀ i, Finite (A i)) (_ : ∀ i, IsLocalRing (A i))
      (_ : ∀ j, Field (K j)) (_ : ∀ j, Finite (K j)),
      (∀ i, ¬ IsField (A i)) ∧ Nonempty (R ≃+* (∀ i, A i) × (∀ j, K j)) := by
  classical
  obtain ⟨n, _, hloc, ⟨eDecomp⟩⟩ := finite_commRing_artinian_decomp R
  let α₁ := {I : MaximalSpectrum R // ¬ IsField (R ⧸ I.asIdeal ^ n)}
  let α₂ := {I : MaximalSpectrum R // IsField (R ⧸ I.asIdeal ^ n)}
  have : IsArtinianRing R := isArtinian_of_finite
  cases nonempty_fintype α₁; cases nonempty_fintype α₂
  let r := Fintype.card α₁; let s := Fintype.card α₂
  let eqv₁ : Fin r ≃ α₁ := (Fintype.equivFin α₁).symm
  let eqv₂ : Fin s ≃ α₂ := (Fintype.equivFin α₂).symm
  let A : Fin r → Type u := fun i ↦ R ⧸ (eqv₁ i).1.asIdeal ^ n
  let K : Fin s → Type u := fun j ↦ R ⧸ (eqv₂ j).1.asIdeal ^ n
  let _ : ∀ i, IsLocalRing (A i) := fun i ↦ hloc (eqv₁ i).1
  have hfinA : ∀ i, Finite (A i) := fun i ↦ Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have hnfA : ∀ i, ¬ IsField (A i) := fun i ↦ (eqv₁ i).2
  let _ : ∀ j, Field (K j) := fun j ↦ (eqv₂ j).2.toField
  have hfinK : ∀ j, Finite (K j) := fun j ↦ Finite.of_surjective _ Ideal.Quotient.mk_surjective
  let e : R ≃+* (∀ i, A i) × (∀ j, K j) := eDecomp.trans
    (RingEquiv.prodCongr (RingEquiv.piCongrLeft _ eqv₁).symm
      (RingEquiv.piCongrLeft _ eqv₂).symm)
  exact ⟨r, s, A, K, inferInstance, hfinA, inferInstance, inferInstance, hfinK, hnfA, ⟨e⟩⟩

private lemma nonLocal_decomp_counts {R : Type u} [CommRing R] [Nontrivial R]
    (hnl : ¬ IsLocalRing R) {r s : ℕ} {A : Fin r → Type u} {K : Fin s → Type u}
    [∀ i, CommRing (A i)] [∀ i, IsLocalRing (A i)] [∀ j, Field (K j)]
    (e : R ≃+* (∀ i, A i) × (∀ j, K j)) :
    ¬ (r = 0 ∧ s = 0) ∧ ¬ (r = 1 ∧ s = 0) ∧ ¬ (r = 0 ∧ s = 1) := by
  refine ⟨fun ⟨hr0, hs0⟩ ↦ ?_, fun ⟨hr1, hs0⟩ ↦ ?_, fun ⟨hr0, hs1⟩ ↦ ?_⟩
  · subst hr0; subst hs0
    have : Subsingleton R := e.toEquiv.subsingleton
    exact false_of_nontrivial_of_subsingleton R
  · subst hr1; subst hs0
    let eR : R ≃+* A 0 := e.trans ((prodSubsingletonRightEquiv (∀ i, A i)
      (∀ j : Fin 0, K j)).trans (RingEquiv.piUnique A))
    exact hnl (IsLocalRing.of_surjective' eR.symm.toRingHom eR.symm.surjective)
  · subst hr0; subst hs1
    let eR : R ≃+* K 0 := e.trans ((prodSubsingletonLeftEquiv (∀ i : Fin 0, A i)
      (∀ j : Fin 1, K j)).trans (RingEquiv.piUnique K))
    exact hnl (IsLocalRing.of_surjective' eR.symm.toRingHom eR.symm.surjective)

private lemma artinian_branch_not_isThresholdGraph {r s : ℕ}
    {A : Fin r → Type*} {K : Fin s → Type*} [∀ i, CommRing (A i)] [∀ i, Finite (A i)]
    [∀ i, IsLocalRing (A i)] (hnf : ∀ i, ¬ IsField (A i))
    [∀ j, Field (K j)] [∀ j, Finite (K j)]
    (hcase : (2 ≤ r ∧ s = 0) ∨ (1 ≤ r ∧ 1 ≤ s) ∨
      (r = 0 ∧ s = 2 ∧ ∀ j : Fin s, 2 < Nat.card (K j)) ∨ (r = 0 ∧ 3 ≤ s)) :
    ¬ (SimpleGraph.beckZeroDivisorGraph ((∀ i, A i) × (∀ j, K j))).IsThresholdGraph := by
  rcases hcase with ⟨hr, rfl⟩ | ⟨hr, hs⟩ | ⟨rfl, rfl, hgt⟩ | ⟨rfl, hs⟩
  · have e := prodSubsingletonRightEquiv (∀ i, A i) (∀ j : Fin 0, K j)
    exact fun hT ↦ lem10_prod_local_not_threshold hr hnf
      (e.beckZeroDivisorGraphIso.isThresholdGraph_iff.mp hT)
  · exact thm11_mixed_not_threshold hr hs hnf
  · have e := (prodSubsingletonLeftEquiv (∀ i : Fin 0, A i) (∀ j : Fin 2, K j)).trans
      (RingEquiv.piFinTwo K)
    intro hT
    rcases thm6_prod_fields_iff.mp (e.beckZeroDivisorGraphIso.isThresholdGraph_iff.mp hT) with
      h0 | h1
    · exact absurd h0 (ne_of_gt (hgt 0))
    · exact absurd h1 (ne_of_gt (hgt 1))
  · have e := prodSubsingletonLeftEquiv (∀ i : Fin 0, A i) (∀ j : Fin s, K j)
    intro hT
    rcases (thm6_pi_fields_iff (by omega)).mp
        ⟨e.beckZeroDivisorGraphIso.isThresholdGraph_iff.mp hT,
          SimpleGraph.beckZeroDivisorGraph_connected _⟩ with
      h1 | ⟨h2, _⟩ <;> omega

/-- A nontrivial non-local finite commutative ring `R : Type u` has a threshold Beck zero-divisor
graph iff `R ≃+* F₁ × F₂` for finite fields `F₁, F₂ : Type u` with `Nat.card F₁ = 2`. -/
theorem nonLocal_finite_commRing_isThresholdGraph_iff
    {R : Type u} [CommRing R] [Nontrivial R] [Finite R] (hnl : ¬ IsLocalRing R) :
    (SimpleGraph.beckZeroDivisorGraph R).IsThresholdGraph ↔
      ∃ (F₁ F₂ : Type u) (_ : Field F₁) (_ : Field F₂),
        Finite F₁ ∧ Finite F₂ ∧ Nat.card F₁ = 2 ∧ Nonempty (R ≃+* F₁ × F₂) := by
  classical
  refine ⟨fun hT ↦ ?_, fun ⟨F₁, F₂, _, _, _, _, hcard, ⟨e⟩⟩ ↦
    e.beckZeroDivisorGraphIso.isThresholdGraph_iff.mpr
      (thm6_prod_fields_isThresholdGraph (Or.inl hcard))⟩
  obtain ⟨r, s, A, K, _, _, _, _, _, hnfA, ⟨e⟩⟩ := exists_artinian_fin_decomp R
  obtain ⟨hrs, hr1, hs1⟩ := nonLocal_decomp_counts hnl e
  have hTe := e.beckZeroDivisorGraphIso.isThresholdGraph_iff.mp hT
  have hr_le : r = 0 := by
    by_contra hr_ne
    by_cases hs0 : s = 0
    · exact artinian_branch_not_isThresholdGraph hnfA (Or.inl ⟨by omega, hs0⟩) hTe
    · exact artinian_branch_not_isThresholdGraph hnfA (Or.inr (Or.inl ⟨by omega, by omega⟩)) hTe
  subst hr_le
  have hs_le : s ≤ 2 := by
    by_contra hs3
    exact artinian_branch_not_isThresholdGraph (A := A) (K := K) hnfA
      (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))) hTe
  have hs2 : s = 2 := by omega
  subst hs2
  let e2 : R ≃+* K 0 × K 1 := e.trans ((prodSubsingletonLeftEquiv (∀ i : Fin 0, A i)
    (∀ j : Fin 2, K j)).trans (RingEquiv.piFinTwo K))
  rcases thm6_prod_fields_iff.mp (e2.beckZeroDivisorGraphIso.isThresholdGraph_iff.mp hT) with
    h0 | h1
  · exact ⟨K 0, K 1, inferInstance, inferInstance, inferInstance, inferInstance, h0, ⟨e2⟩⟩
  · exact ⟨K 1, K 0, inferInstance, inferInstance, inferInstance, inferInstance, h1,
      ⟨e2.trans (RingEquiv.prodComm (R := K 0) (S := K 1))⟩⟩

/-- A nontrivial finite commutative ring `R : Type u` has a non-threshold Beck zero-divisor graph
iff either `R` is local and embeds `P₄`, `C₄`, or `2K₂`, or `R` is non-local and its Artinian
decomposition falls into one of the four non-threshold product classes. -/
theorem finite_commRing_not_isThresholdGraph_iff
    {R : Type u} [CommRing R] [Nontrivial R] [Finite R] :
    ¬ (SimpleGraph.beckZeroDivisorGraph R).IsThresholdGraph ↔
      (IsLocalRing R ∧
        (Nonempty (SimpleGraph.pathGraph 4 ↪g SimpleGraph.beckZeroDivisorGraph R) ∨
          Nonempty (SimpleGraph.cycleGraph 4 ↪g SimpleGraph.beckZeroDivisorGraph R) ∨
          Nonempty (SimpleGraph.twoK2Graph ↪g SimpleGraph.beckZeroDivisorGraph R))) ∨
      (∃ (r s : ℕ) (A : Fin r → Type u) (K : Fin s → Type u)
          (_ : ∀ i, CommRing (A i)) (_ : ∀ i, Finite (A i)) (_ : ∀ i, IsLocalRing (A i))
          (_ : ∀ j, Field (K j)) (_ : ∀ j, Finite (K j)),
          (∀ i, ¬ IsField (A i)) ∧ Nonempty (R ≃+* (∀ i, A i) × (∀ j, K j)) ∧
          ((2 ≤ r ∧ s = 0) ∨ (1 ≤ r ∧ 1 ≤ s) ∨
            (r = 0 ∧ s = 2 ∧ ∀ j : Fin s, 2 < Nat.card (K j)) ∨ (r = 0 ∧ 3 ≤ s))) := by
  classical
  refine ⟨fun hnT ↦ ?_, fun h ↦ ?_⟩
  · by_cases hloc : IsLocalRing R
    · refine Or.inl ⟨hloc, SimpleGraph.hasAlternatingFourCycle_iff_exists_embedding.mp ?_⟩
      exact not_not.mp (mt (thm5_isThresholdGraph_iff_not_hasAlternatingFourCycle _).mpr hnT)
    · right
      obtain ⟨r, s, A, K, _, hfinA, _, _, hfinK, hnfA, ⟨e⟩⟩ := exists_artinian_fin_decomp R
      obtain ⟨hrs, hr1, hs1⟩ := nonLocal_decomp_counts hloc e
      refine ⟨r, s, A, K, inferInstance, hfinA, inferInstance, inferInstance, hfinK, hnfA, ⟨e⟩, ?_⟩
      by_cases hr0 : r = 0
      · subst hr0
        by_cases hs2 : s = 2
        · subst hs2
          refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, fun j ↦ ?_⟩))
          refine lt_of_le_of_ne two_le_natCard_of_nontrivial fun hj ↦ hnT ?_
          let e2 : R ≃+* K 0 × K 1 := e.trans ((prodSubsingletonLeftEquiv (∀ i : Fin 0, A i)
            (∀ j : Fin 2, K j)).trans (RingEquiv.piFinTwo K))
          refine e2.beckZeroDivisorGraphIso.isThresholdGraph_iff.mpr ?_
          fin_cases j
          · exact thm6_prod_fields_isThresholdGraph (Or.inl hj.symm)
          · exact thm6_prod_fields_isThresholdGraph (Or.inr hj.symm)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))
      · by_cases hs0 : s = 0
        · exact Or.inl ⟨by omega, hs0⟩
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · rcases h with ⟨_, hforb⟩ | ⟨r, s, A, K, _, _, _, _, _, hnf, ⟨e⟩, hcase⟩
    · exact fun hT ↦ ((thm5_isThresholdGraph_iff_not_hasAlternatingFourCycle _).mp hT)
        (SimpleGraph.hasAlternatingFourCycle_iff_exists_embedding.mpr hforb)
    · exact fun hT ↦ artinian_branch_not_isThresholdGraph hnf hcase
        (e.beckZeroDivisorGraphIso.isThresholdGraph_iff.mp hT)

/-- A nontrivial finite commutative ring `R : Type u` has a threshold Beck zero-divisor graph iff
either `R` is local and avoids alternating 4-cycles, or `R ≃+* F₁ × F₂` for finite fields
`F₁, F₂ : Type u` with `Nat.card F₁ = 2`. -/
theorem finite_commRing_isThresholdGraph_iff
    {R : Type u} [CommRing R] [Nontrivial R] [Finite R] :
    (SimpleGraph.beckZeroDivisorGraph R).IsThresholdGraph ↔
      (IsLocalRing R ∧ ¬ (SimpleGraph.beckZeroDivisorGraph R).HasAlternatingFourCycle) ∨
      ∃ (F₁ F₂ : Type u) (_ : Field F₁) (_ : Field F₂),
        Finite F₁ ∧ Finite F₂ ∧ Nat.card F₁ = 2 ∧ Nonempty (R ≃+* F₁ × F₂) := by
  by_cases hloc : IsLocalRing R
  · refine ⟨fun hT ↦ Or.inl ⟨hloc,
        (thm5_isThresholdGraph_iff_not_hasAlternatingFourCycle _).mp hT⟩, ?_⟩
    rintro (⟨_, hno⟩ | ⟨F₁, F₂, _, _, _, _, hcard, ⟨e⟩⟩)
    · exact (thm5_isThresholdGraph_iff_not_hasAlternatingFourCycle _).mpr hno
    · exact e.beckZeroDivisorGraphIso.isThresholdGraph_iff.mpr
        (thm6_prod_fields_isThresholdGraph (Or.inl hcard))
  · rw [nonLocal_finite_commRing_isThresholdGraph_iff hloc]
    exact ⟨Or.inr, fun h ↦ h.elim (fun ⟨hl, _⟩ ↦ absurd hl hloc) id⟩

/-- `ZMod 2 × ZMod 3` is a nontrivial non-local reduced finite commutative ring whose Beck
zero-divisor graph is a threshold graph. -/
theorem witness_thm6_reduced_threshold_zmod_two_three :
    IsReduced (ZMod 2 × ZMod 3) ∧ ¬ IsLocalRing (ZMod 2 × ZMod 3) ∧
      (SimpleGraph.beckZeroDivisorGraph (ZMod 2 × ZMod 3)).IsThresholdGraph := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨inferInstance, not_isLocalRing_of_prod_nontrivial,
    thm6_prod_fields_isThresholdGraph (Or.inl (by rw [Nat.card_eq_fintype_card, ZMod.card]))⟩

/-- `ZMod 3 × ZMod 3` is reduced, yet its Beck zero-divisor graph is not a threshold graph. -/
theorem witness_thm6_reduced_not_threshold_zmod_three_three :
    IsReduced (ZMod 3 × ZMod 3) ∧
      ¬ (SimpleGraph.beckZeroDivisorGraph (ZMod 3 × ZMod 3)).IsThresholdGraph := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨inferInstance, fun hT ↦ ?_⟩
  rcases thm6_prod_fields_iff.mp hT with h | h <;>
    rw [Nat.card_eq_fintype_card, ZMod.card] at h <;> exact absurd h (by decide)

/-- `Fin 3 → ZMod 2` is reduced with three field factors, and its Beck zero-divisor graph is not
a threshold graph. -/
theorem witness_thm6_reduced_not_threshold_zmod_two_cube :
    IsReduced (Fin 3 → ZMod 2) ∧
      ¬ (SimpleGraph.beckZeroDivisorGraph (Fin 3 → ZMod 2)).IsThresholdGraph := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨inferInstance, fun hT ↦ ?_⟩
  rcases (thm6_pi_fields_iff (F := fun _ : Fin 3 ↦ ZMod 2) (by decide)).mp
      ⟨hT, SimpleGraph.beckZeroDivisorGraph_connected _⟩ with h1 | ⟨h2, _⟩ <;> omega

/-- `ZMod 4` is a finite commutative local ring that is not a field, and
`SimpleGraph.beckZeroDivisorGraph (ZMod 4 × ZMod 4)` is not a threshold graph. -/
theorem witness_lem10_local_prod_zmod_four :
    IsLocalRing (ZMod 4) ∧ ¬ IsField (ZMod 4) ∧
      ¬ (SimpleGraph.beckZeroDivisorGraph (ZMod 4 × ZMod 4)).IsThresholdGraph := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : IsLocalRing (ZMod 4) := inferInstanceAs (IsLocalRing (ZMod (2 ^ 2)))
  have h22 : (2 : ZMod 4) * 2 = 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have hnf : ¬ IsField (ZMod 4) := fun hf ↦ by
    obtain ⟨u, hu⟩ := hf.mul_inv_cancel h20
    have h1 : (2 : ZMod 4) * (2 * u) = 0 := by rw [← mul_assoc, h22, zero_mul]
    rw [hu, mul_one] at h1; exact h20 h1
  exact ⟨inferInstance, hnf, lem10_prod_two_local_not_threshold hnf hnf⟩

/-- `SimpleGraph.beckZeroDivisorGraph (ZMod 4 × ZMod 2)` is not a threshold graph. -/
theorem witness_thm11_mixed_zmod_four_two :
    ¬ (SimpleGraph.beckZeroDivisorGraph (ZMod 4 × ZMod 2)).IsThresholdGraph := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : IsLocalRing (ZMod 4) := inferInstanceAs (IsLocalRing (ZMod (2 ^ 2)))
  have hnf : ¬ IsField (ZMod 4) := witness_lem10_local_prod_zmod_four.2.1
  let e : (∀ _ : Fin 1, ZMod 4) × (∀ _ : Fin 1, ZMod 2) ≃+* ZMod 4 × ZMod 2 :=
    RingEquiv.prodCongr (RingEquiv.piUnique (fun _ : Fin 1 ↦ ZMod 4))
      (RingEquiv.piUnique (fun _ : Fin 1 ↦ ZMod 2))
  exact fun hT ↦ thm11_mixed_not_threshold (r := 1) (s := 1) (le_refl 1) (le_refl 1)
    (R := fun _ ↦ ZMod 4) (F := fun _ ↦ ZMod 2) (fun _ ↦ hnf)
    (e.beckZeroDivisorGraphIso.isThresholdGraph_iff.mpr hT)

end Papers.arxiv_2203_14217
