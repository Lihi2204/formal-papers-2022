module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwei Zhu, Minjia Shi, "The b-symbol
   weight distribution of irreducible cyclic codes and related consequences", arXiv:2203.11567
   (v1), https://arxiv.org/abs/2203.11567. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_11567.CyclicBSymbol
public import Papers.arxiv_2203_11567.Defs
public import Papers.arxiv_2203_11567.GaussianPeriods

import Mathlib.FieldTheory.Finite.Trace

/-!
# Generalized Hamming Weight Hierarchy of Irreducible Cyclic Codes (`N₁ = 1`)

Formalization of the double-counting support identity and the generalized Hamming weight
hierarchy for irreducible cyclic codes with `N₁ = 1` (Corollary 21, ) in
`arXiv:2203.11567v1`, proved unconditionally under standard Lean axioms. Theorem 23
(, `N₁ = 2`) lives in `Papers.arxiv-2203.11567.WeightHierarchyN1Two`.

## Main declarations

* `Papers.arxiv_2203_11567.card_mul_ncard_subcodeSupport_eq_sum_hammingNorm`:
  double counting relating `(subcodeSupport D).ncard` to the sum of Hamming weights in `D \ {0}`.
* `Papers.arxiv_2203_11567.mul_card_zero_irrCyclicWord_eq`:
  unified character-sum formula for zero-coordinates in `irrCyclicWord Fq FQ N α β`.
* `Papers.arxiv_2203_11567.hammingWeight_irrCyclicWord_of_n1Param_eq_one`,
  `Papers.arxiv_2203_11567.generalizedHammingWeight_irrCyclicCode_of_n1Param_eq_one`:
  constant Hamming weight and `dd_b(C(Q, N)) = (q^b - 1) * Q / (q^b * N)` when `N₁ = 1`.

## Source correspondence

* `main.tex` (`arXiv:2203.11567v1`, Section 4):
  * Double-counting identity (L908–910): `card_mul_ncard_subcodeSupport_eq_sum_hammingNorm`.
  * Corollary 21 (, L910–913):
    `generalizedHammingWeight_irrCyclicCode_of_n1Param_eq_one`.

## Formalization Notes

None in this module; see companion modules and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2203_11567

open Finset Polynomial

/-! ### Double Counting for Subcode Support -/

section DoubleCounting

/-- Double-counting identity for the coordinate support of a `b`-dimensional subcode `D`
(`1 ≤ b`): `q^(b - 1) * (q - 1) * |Supp(D)| = ∑ x ∈ univ.erase 0, hammingNorm x`. -/
theorem card_mul_ncard_subcodeSupport_eq_sum_hammingNorm {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] {n b : ℕ} (D : TauCeti.LinearCode Fq (Fin n)) [Fintype D] [DecidableEq D]
    (hdim : Module.finrank Fq D = b) (hb : 1 ≤ b) :
    Fintype.card Fq ^ (b - 1) * (Fintype.card Fq - 1) * (TauCeti.subcodeSupport D).ncard =
      ∑ x ∈ (Finset.univ : Finset D).erase 0, hammingNorm (x : Fin n → Fq) := by
  classical
  have hsum_all :
      (∑ x ∈ (Finset.univ : Finset D).erase 0, hammingNorm (x : Fin n → Fq)) =
        ∑ x : D, hammingNorm (x : Fin n → Fq) := by
    have hadd := Finset.add_sum_erase (Finset.univ : Finset D)
      (fun x : D ↦ hammingNorm (x : Fin n → Fq)) (Finset.mem_univ (0 : D))
    have h0 : hammingNorm ((0 : D) : Fin n → Fq) = 0 := by simp
    rw [h0, zero_add] at hadd
    exact hadd
  rw [hsum_all]
  have hswap : (∑ x : D, hammingNorm (x : Fin n → Fq)) =
      ∑ i : Fin n, ∑ x : D, if (x : Fin n → Fq) i ≠ 0 then 1 else 0 := by
    simp_rw [hammingNorm, Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  have hfiber : ∀ i : Fin n,
      (∑ x : D, if (x : Fin n → Fq) i ≠ 0 then 1 else 0) =
        if i ∈ TauCeti.subcodeSupport D then
          Fintype.card Fq ^ (b - 1) * (Fintype.card Fq - 1)
        else 0 := by
    intro i
    let φ : D →ₗ[Fq] Fq := (LinearMap.proj i).comp D.subtype
    change (∑ x : D, if φ x ≠ 0 then 1 else 0) = _
    by_cases hi : i ∈ TauCeti.subcodeSupport D
    · simp only [hi, ↓reduceIte]
      rw [TauCeti.mem_subcodeSupport] at hi
      obtain ⟨c, hcD, hci⟩ := hi
      have hrange : LinearMap.range φ = ⊤ := by
        refine eq_top_iff.mpr fun a _ ↦ ?_
        refine ⟨(a * (c i)⁻¹) • ⟨c, hcD⟩, ?_⟩
        simp [φ, mul_assoc, inv_mul_cancel₀ hci]
      have hker_dim : Module.finrank Fq (LinearMap.ker φ) = b - 1 := by
        have hrn := φ.finrank_range_add_finrank_ker
        rw [hrange, finrank_top, Module.finrank_self, hdim] at hrn
        omega
      have hker_card : Fintype.card (LinearMap.ker φ) = Fintype.card Fq ^ (b - 1) := by
        have hnc := Module.natCard_eq_pow_finrank (K := Fq) (V := LinearMap.ker φ)
        rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hker_dim] at hnc
      have hD_card : Fintype.card D = Fintype.card Fq ^ b := by
        have hnc := Module.natCard_eq_pow_finrank (K := Fq) (V := D)
        rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hdim] at hnc
      have hfilt_eq : (Finset.univ.filter fun x : D ↦ φ x = 0).card =
          Fintype.card Fq ^ (b - 1) := by
        have hbij : (Finset.univ.filter fun x : D ↦ φ x = 0).card =
            Fintype.card (LinearMap.ker φ) := by
          rw [← Fintype.card_subtype]
          exact Fintype.card_congr
            { toFun := fun ⟨x, hx⟩ ↦ ⟨x, LinearMap.mem_ker.mpr hx⟩
              invFun := fun ⟨x, hx⟩ ↦ ⟨x, LinearMap.mem_ker.mp hx⟩
              left_inv := fun ⟨_, _⟩ ↦ rfl
              right_inv := fun ⟨_, _⟩ ↦ rfl }
        rw [hbij, hker_card]
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset D)) (fun x ↦ φ x = 0)
      rw [Finset.card_univ, hD_card, hfilt_eq] at hpart
      have hne_card : (∑ x : D, if φ x ≠ 0 then 1 else 0) =
          (Finset.univ.filter fun x : D ↦ ¬ φ x = 0).card := by
        rw [Finset.card_filter]
      have hpow_b : Fintype.card Fq ^ b = Fintype.card Fq ^ (b - 1) * Fintype.card Fq := by
        conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
      have hq1 : 1 ≤ Fintype.card Fq := Fintype.card_pos
      have hdiff : Fintype.card Fq ^ (b - 1) * Fintype.card Fq - Fintype.card Fq ^ (b - 1) =
          Fintype.card Fq ^ (b - 1) * (Fintype.card Fq - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      omega
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hφ0 : φ x = 0 := by
        by_contra hne
        exact hi (TauCeti.mem_subcodeSupport.mpr ⟨x, x.2, hne⟩)
      simp [hφ0]
  simp_rw [hfiber]
  have hite : (∑ i : Fin n, if i ∈ TauCeti.subcodeSupport D then
      Fintype.card Fq ^ (b - 1) * (Fintype.card Fq - 1) else 0) =
      ∑ i : Fin n, if i ∈ (TauCeti.subcodeSupport D).toFinset then
        Fintype.card Fq ^ (b - 1) * (Fintype.card Fq - 1) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Set.mem_toFinset]
  rw [hite, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul,
    ← Set.ncard_eq_toFinset_card', mul_comm]

end DoubleCounting

/-! ### Shared Cyclotomic Product Homomorphism and `N₁ = 1` Case -/

section N1ParamOne

private lemma sub_one_dvd_pow_sub_one' (a k : ℕ) : a - 1 ∣ a ^ k - 1 := by
  simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow a 1 k

private lemma card_fiber_hom_eq_card_ker {G H : Type*} [Group G] [Group H] [Fintype G]
    [DecidableEq H] (φ : G →* H) (x₀ : G) :
    (Finset.univ.filter fun x : G ↦ φ x = φ x₀).card = Nat.card φ.ker := by
  classical
  rw [← Fintype.card_coe (s := Finset.univ.filter fun x : G ↦ φ x = φ x₀),
    Nat.card_eq_fintype_card]
  refine Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x * x₀⁻¹, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [MonoidHom.mem_ker, map_mul, map_inv, hx, mul_inv_cancel]⟩
      invFun := fun ⟨k, hk⟩ ↦ ⟨k * x₀, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [map_mul, MonoidHom.mem_ker.mp hk, one_mul]⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (inv_mul_cancel_right x x₀)
      right_inv := fun ⟨k, _⟩ ↦ Subtype.ext (mul_inv_cancel_right k x₀) }

private lemma range_prod_hom_eq {Fq FQ : Type*} [Field Fq] [Fintype Fq] [Field FQ] [Fintype FQ]
    [Algebra Fq FQ] {N : ℕ} {α : FQˣ} (hα : IsPrimitiveElem α) (hN : N ∣ Fintype.card FQ - 1) :
    let H := Subgroup.zpowers (α ^ N)
    let ι : Fqˣ →* FQˣ := Units.map (algebraMap Fq FQ).toMonoidHom
    let Ψ : Fqˣ × H →* FQˣ :=
      (ι.comp (MonoidHom.fst Fqˣ H)) * ((Subgroup.subtype H).comp (MonoidHom.snd Fqˣ H))
    Ψ.range = Subgroup.zpowers (α ^ n1Param Fq FQ N) := by
  classical
  intro H ι Ψ
  obtain ⟨a₀, ha₀⟩ := IsCyclic.exists_generator (α := Fqˣ)
  have hι_inj : Function.Injective ι := fun x y hxy ↦
    Units.ext ((algebraMap Fq FQ).injective (congrArg Units.val hxy))
  have ha₀_ord : orderOf a₀ = Fintype.card Fq - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers ha₀, Nat.card_eq_fintype_card, Fintype.card_units]
  have hιa₀_ord : orderOf (ι a₀) = Fintype.card Fq - 1 := by
    rw [orderOf_injective ι hι_inj a₀, ha₀_ord]
  obtain ⟨e, _, he⟩ := hα.exists_pow_eq (ι a₀)
  have he_ord : (Fintype.card FQ - 1) / Nat.gcd (Fintype.card FQ - 1) e = Fintype.card Fq - 1 := by
    rw [← he, orderOf_pow, hα.orderOf_eq] at hιa₀_ord
    exact hιa₀_ord
  have hq1_dvd_Q1 : Fintype.card Fq - 1 ∣ Fintype.card FQ - 1 := by
    obtain ⟨hcard, _⟩ := card_eq_pow_finrank Fq FQ
    rw [hcard]
    exact sub_one_dvd_pow_sub_one' _ _
  have hq1_pos : 0 < Fintype.card Fq - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hgcd_Q1_e : Nat.gcd (Fintype.card FQ - 1) e =
      (Fintype.card FQ - 1) / (Fintype.card Fq - 1) := by
    have h1 : Nat.gcd (Fintype.card FQ - 1) e * (Fintype.card Fq - 1) = Fintype.card FQ - 1 := by
      rw [← he_ord]
      exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have h2 : ((Fintype.card FQ - 1) / (Fintype.card Fq - 1)) * (Fintype.card Fq - 1) =
        Fintype.card FQ - 1 := Nat.div_mul_cancel hq1_dvd_Q1
    exact Nat.mul_right_cancel hq1_pos (h1.trans h2.symm)
  have hgcd_e_N : Nat.gcd e N = n1Param Fq FQ N := by
    rw [n1Param_def, ← hgcd_Q1_e, Nat.gcd_comm (Fintype.card FQ - 1) e, Nat.gcd_assoc,
      Nat.gcd_eq_right hN]
  apply le_antisymm
  · rintro _ ⟨⟨a, ⟨h, hh⟩⟩, rfl⟩
    simp only [Ψ, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.coe_fst,
      MonoidHom.coe_snd, Subgroup.coe_subtype]
    have ha_mem : ι a ∈ Subgroup.zpowers (α ^ n1Param Fq FQ N) := by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (ha₀ a)
      have hda : n1Param Fq FQ N ∣ e := by
        rw [← hgcd_e_N]; exact Nat.gcd_dvd_left e N
      obtain ⟨c, hc⟩ := hda
      have ha_pow : ι a = (α ^ n1Param Fq FQ N) ^ ((c : ℤ) * k) := by
        rw [← hk, map_zpow, ← he, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul]
        congr 1
        rw [hc]
        push_cast
        ring
      rw [ha_pow]
      exact Subgroup.mem_zpowers_iff.mpr ⟨(c : ℤ) * k, rfl⟩
    have hh_mem : h ∈ Subgroup.zpowers (α ^ n1Param Fq FQ N) := by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hh
      have hdN : n1Param Fq FQ N ∣ N := (n1Param_dvd_and_pos Fq FQ hN).1
      obtain ⟨c, hc⟩ := hdN
      have hh_pow : h = (α ^ n1Param Fq FQ N) ^ ((c : ℤ) * k) := by
        rw [← hk, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul]
        congr 1
        conv_lhs => rw [hc]
        push_cast
        ring
      rw [hh_pow]
      exact Subgroup.mem_zpowers_iff.mpr ⟨(c : ℤ) * k, rfl⟩
    exact Subgroup.mul_mem _ ha_mem hh_mem
  · rw [Subgroup.zpowers_le]
    have hbez : (n1Param Fq FQ N : ℤ) = (e : ℤ) * Nat.gcdA e N + (N : ℤ) * Nat.gcdB e N := by
      rw [← hgcd_e_N]
      exact Nat.gcd_eq_gcd_ab e N
    have hgen : α ^ n1Param Fq FQ N =
        (ι a₀) ^ Nat.gcdA e N * (α ^ N) ^ Nat.gcdB e N := by
      rw [← zpow_natCast, hbez, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, he]
    rw [hgen]
    refine Subgroup.mul_mem _ ?_ ?_
    · refine ⟨(a₀ ^ Nat.gcdA e N, 1), ?_⟩
      simp [Ψ]
    · refine ⟨(1, ⟨(α ^ N) ^ Nat.gcdB e N, Subgroup.zpow_mem_zpowers (α ^ N) _⟩), ?_⟩
      simp [Ψ]

/-- Unified character-sum identity for the number of zero coordinates in `irrCyclicWord`:
`q * N * #{i | c(β)_i = 0} = (Q - 1) + N₁ * (q - 1) * ∑ x ∈ C_0^{(N₁, Q)}, χ(β * x)`. -/
theorem mul_card_zero_irrCyclicWord_eq {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Field FQ] [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] {N : ℕ} {α : FQˣ}
    (hα : IsPrimitiveElem α) (hN : N ∣ Fintype.card FQ - 1) (p : ℕ) [Fact p.Prime]
    [CharP FQ p] [CharP Fq p] (β : FQ) :
    (Fintype.card Fq : ℂ) * (N : ℂ) *
        ((Finset.univ.filter fun i : Fin ((Fintype.card FQ - 1) / N) ↦
          irrCyclicWord Fq FQ N α β i = 0).card : ℂ) =
      ((Fintype.card FQ - 1 : ℕ) : ℂ) +
        ((n1Param Fq FQ N * (Fintype.card Fq - 1) : ℕ) : ℂ) *
          ∑ x ∈ cyclotomicClass FQ (n1Param Fq FQ N) α 0,
            FiniteField.traceAddChar p FQ (β * x) := by
  classical
  set q := Fintype.card Fq
  set Q := Fintype.card FQ
  set n := (Q - 1) / N
  set k := n1Param Fq FQ N
  let H := Subgroup.zpowers (α ^ N)
  let ι : Fqˣ →* FQˣ := Units.map (algebraMap Fq FQ).toMonoidHom
  let Ψ : Fqˣ × H →* FQˣ :=
    (ι.comp (MonoidHom.fst Fqˣ H)) * ((Subgroup.subtype H).comp (MonoidHom.snd Fqˣ H))
  let _ : Algebra (ZMod p) Fq := ZMod.algebra Fq p
  let _ : Algebra (ZMod p) FQ := ZMod.algebra FQ p
  have _ : IsScalarTower (ZMod p) Fq FQ :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have _ : Module.Finite (ZMod p) Fq := Module.Finite.of_finite
  have _ : Module.Finite Fq FQ := Module.Finite.of_finite
  have hzero_ind : ∀ i : Fin n,
      ∑ a : Fq,
          FiniteField.traceAddChar p FQ (algebraMap Fq FQ a * (β * ((α : FQ) ^ N) ^ i.1)) =
        if irrCyclicWord Fq FQ N α β i = 0 then (q : ℂ) else 0 := by
    intro i
    have htr : ∀ a : Fq,
        FiniteField.traceAddChar p FQ (algebraMap Fq FQ a * (β * ((α : FQ) ^ N) ^ i.1)) =
          FiniteField.traceAddChar p Fq (a * irrCyclicWord Fq FQ N α β i) := by
      intro a
      rw [FiniteField.traceAddChar_apply, FiniteField.traceAddChar_apply, irrCyclicWord_apply]
      congr 1
      rw [← Algebra.trace_trace (R := ZMod p) (S := Fq) (T := FQ),
        ← Algebra.smul_def, map_smul, smul_eq_mul]
    simp_rw [htr, mul_comm _ (irrCyclicWord Fq FQ N α β i)]
    have hsum := FiniteField.sum_traceAddChar_mul p (irrCyclicWord Fq FQ N α β i)
    simpa only [apply_ite Nat.cast, Nat.cast_zero] using hsum
  have hsum_lhs :
      (q : ℂ) *
          ((Finset.univ.filter fun i : Fin n ↦ irrCyclicWord Fq FQ N α β i = 0).card : ℂ) =
        ∑ i : Fin n, ∑ a : Fq,
          FiniteField.traceAddChar p FQ (algebraMap Fq FQ a * (β * ((α : FQ) ^ N) ^ i.1)) := by
    simp_rw [hzero_ind, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_comm]
  have hsplit_a : ∀ i : Fin n,
      (∑ a : Fq,
        FiniteField.traceAddChar p FQ (algebraMap Fq FQ a * (β * ((α : FQ) ^ N) ^ i.1))) =
      1 + ∑ a : Fqˣ,
        FiniteField.traceAddChar p FQ (algebraMap Fq FQ (a : Fq) * (β * ((α : FQ) ^ N) ^ i.1)) := by
    intro i
    have hadd := Finset.add_sum_erase (Finset.univ : Finset Fq)
      (fun a ↦ FiniteField.traceAddChar p FQ
        (algebraMap Fq FQ a * (β * ((α : FQ) ^ N) ^ i.1)))
      (Finset.mem_univ (0 : Fq))
    rw [map_zero, zero_mul, AddChar.map_zero_eq_one] at hadd
    rw [← hadd]
    congr 1
    refine Finset.sum_bij (fun a ha ↦ Units.mk0 a (Finset.mem_erase.mp ha).1)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by simpa [Units.ext_iff] using h)
      (fun u _ ↦ ⟨(u : Fq), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, by simp⟩)
      (fun _ _ ↦ rfl)
  have hordH : orderOf (α ^ N) = n := by
    rw [orderOf_pow, hα.orderOf_eq, Nat.gcd_eq_right hN]
  have hcardH : Fintype.card H = n := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hordH]
  let fH : Fin n → H := fun i ↦ ⟨(α ^ N) ^ i.1, Subgroup.npow_mem_zpowers (α ^ N) i.1⟩
  have hfH_inj : Function.Injective fH := by
    intro i j hij
    have hpow_u : (α ^ N) ^ i.1 = (α ^ N) ^ j.1 := congrArg Subtype.val hij
    have hmod : i.1 ≡ j.1 [MOD orderOf (α ^ N)] := pow_eq_pow_iff_modEq.mp hpow_u
    rw [hordH] at hmod
    exact Fin.ext (hmod.eq_of_lt_of_lt i.2 j.2)
  have hfH_bij : Function.Bijective fH :=
    (Fintype.bijective_iff_injective_and_card fH).mpr
      ⟨hfH_inj, by rw [Fintype.card_fin, hcardH]⟩
  let eH : Fin n ≃ H := Equiv.ofBijective fH hfH_bij
  have hreidx :
      (∑ i : Fin n, ∑ a : Fqˣ,
        FiniteField.traceAddChar p FQ (algebraMap Fq FQ (a : Fq) * (β * ((α : FQ) ^ N) ^ i.1))) =
      ∑ r : Fqˣ × H, FiniteField.traceAddChar p FQ (β * ((Ψ r : FQˣ) : FQ)) := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl Fqˣ) eH) _ _ fun ⟨a, i⟩ ↦ ?_
    congr 1
    have hψ_val : ((Ψ (a, fH i) : FQˣ) : FQ) =
        algebraMap Fq FQ (a : Fq) * ((α : FQ) ^ N) ^ i.1 := by
      change ((ι a * (fH i : FQˣ) : FQˣ) : FQ) = _
      rw [Units.val_mul]
      simp only [fH, Units.val_pow_eq_pow_val]
      rfl
    rw [Equiv.prodCongr_apply]
    change algebraMap Fq FQ (a : Fq) * (β * ((α : FQ) ^ N) ^ i.1) =
      β * ((Ψ (a, fH i) : FQˣ) : FQ)
    rw [hψ_val]
    ring
  have hsum_eq :
      (q : ℂ) *
          ((Finset.univ.filter fun i : Fin n ↦ irrCyclicWord Fq FQ N α β i = 0).card : ℂ) =
        (n : ℂ) + (Nat.card Ψ.ker : ℂ) *
          ∑ u : FQˣ, if u ∈ Ψ.range then FiniteField.traceAddChar p FQ (β * (u : FQ)) else 0 := by
    rw [hsum_lhs]
    simp_rw [hsplit_a, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_one]
    congr 1
    rw [hreidx]
    have hfib := Finset.sum_fiberwise (Finset.univ : Finset (Fqˣ × H)) Ψ
      (fun r ↦ FiniteField.traceAddChar p FQ (β * ((Ψ r : FQˣ) : FQ)))
    rw [← hfib]
    have hrange_sum :
        (∑ y : FQˣ, ∑ x ∈ Finset.univ.filter (fun r : Fqˣ × H ↦ Ψ r = y),
          FiniteField.traceAddChar p FQ (β * ((Ψ x : FQˣ) : FQ))) =
        ∑ u : FQˣ,
          if u ∈ Ψ.range then
            (Nat.card Ψ.ker : ℂ) * FiniteField.traceAddChar p FQ (β * (u : FQ))
          else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs with hu
      · rcases hu with ⟨r₀, hr₀⟩
        have hconst : ∀ r ∈ Finset.univ.filter (fun r : Fqˣ × H ↦ Ψ r = u),
            FiniteField.traceAddChar p FQ (β * ((Ψ r : FQˣ) : FQ)) =
              FiniteField.traceAddChar p FQ (β * (u : FQ)) := fun r hr ↦ by
          rw [(Finset.mem_filter.mp hr).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, ← hr₀, card_fiber_hom_eq_card_ker,
          nsmul_eq_mul]
      · have hempty : (Finset.univ.filter fun r : Fqˣ × H ↦ Ψ r = u) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro r _ hr
          exact hu ⟨r, hr⟩
        rw [hempty, Finset.sum_empty]
    rw [hrange_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs <;> simp
  have hk_dvd : k ∣ Q - 1 := (n1Param_dvd_and_pos Fq FQ hN).2.2.1
  have hΨ_range : Ψ.range = Subgroup.zpowers (α ^ k) := range_prod_hom_eq hα hN
  have hmem_iff : ∀ u : FQˣ, u ∈ Ψ.range ↔ (u : FQ) ∈ cyclotomicClass FQ k α 0 := by
    intro u
    rw [hΨ_range, mem_cyclotomicClass_iff hα hk_dvd]
    constructor
    · intro hu
      obtain ⟨e, he⟩ := Subgroup.mem_zpowers_iff.mp hu
      have hord_pos : (0 : ℤ) < orderOf (α ^ k) := Int.natCast_pos.mpr (orderOf_pos _)
      refine ⟨(e % (orderOf (α ^ k) : ℤ)).toNat, ?_⟩
      have hu_pow : (α ^ k) ^ (e % (orderOf (α ^ k) : ℤ)).toNat = u := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg e hord_pos.ne'),
          zpow_mod_orderOf, he]
      have hval := congrArg Units.val hu_pow.symm
      simpa [← pow_mul, zero_add] using hval
    · rintro ⟨t, ht⟩
      have hu_eq : u = (α ^ k) ^ t := Units.ext (by simpa [← pow_mul, zero_add] using ht)
      rw [hu_eq]
      exact Subgroup.npow_mem_zpowers (α ^ k) t
  have hsum_cyc :
      (∑ u : FQˣ, if u ∈ Ψ.range then FiniteField.traceAddChar p FQ (β * (u : FQ)) else 0) =
        ∑ x ∈ cyclotomicClass FQ k α 0, FiniteField.traceAddChar p FQ (β * x) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun u _ ↦ (u : FQ))
      (fun u hu ↦ (hmem_iff u).mp (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ h ↦ Units.ext h)
      (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
    have hx0 : x ≠ 0 := by
      rw [mem_cyclotomicClass_iff hα hk_dvd] at hx
      rcases hx with ⟨t, rfl⟩
      exact pow_ne_zero _ α.ne_zero
    exact ⟨Units.mk0 x hx0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_iff _).mpr hx⟩, rfl⟩
  have hordk : orderOf (α ^ k) = (Q - 1) / k := by
    rw [orderOf_pow, hα.orderOf_eq, Nat.gcd_eq_right hk_dvd]
  have hker_mul : N * Nat.card Ψ.ker = k * (q - 1) := by
    have hcard_mul : Nat.card Ψ.ker * Nat.card Ψ.range = Nat.card (Fqˣ × H) := by
      have hcp := Subgroup.card_eq_card_quotient_mul_card_subgroup Ψ.ker
      have hq := Nat.card_congr (QuotientGroup.quotientKerEquivRange Ψ).toEquiv
      rw [hq, mul_comm] at hcp
      exact hcp.symm
    have h1 : Nat.card Ψ.range = (Q - 1) / k := by
      rw [hΨ_range, Nat.card_zpowers, hordk]
    have h2 : Nat.card (Fqˣ × H) = (q - 1) * n := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_units, Nat.card_zpowers, hordH]
    rw [h1, h2] at hcard_mul
    have hQ1 : 0 < Q - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
    have hmul : (N * Nat.card Ψ.ker) * (Q - 1) = (k * (q - 1)) * (Q - 1) := by
      calc (N * Nat.card Ψ.ker) * (Q - 1)
          = N * (Nat.card Ψ.ker * (k * ((Q - 1) / k))) := by
            conv_lhs => rw [← Nat.mul_div_cancel' hk_dvd]
            ring
        _ = k * (N * (Nat.card Ψ.ker * ((Q - 1) / k))) := by ring
        _ = k * (N * ((q - 1) * n)) := by rw [hcard_mul]
        _ = (k * (q - 1)) * (N * n) := by ring
        _ = (k * (q - 1)) * (Q - 1) := by rw [Nat.mul_div_cancel' hN]
    exact Nat.mul_right_cancel hQ1 hmul
  rw [hsum_cyc] at hsum_eq
  have hmulN := congrArg ((N : ℂ) * ·) hsum_eq
  have hNn : (N : ℂ) * (n : ℂ) = ((Q - 1 : ℕ) : ℂ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hN]
  have hNk : (N : ℂ) * (Nat.card Ψ.ker : ℂ) = ((k * (q - 1) : ℕ) : ℂ) := by
    rw [← Nat.cast_mul, hker_mul]
  calc (q : ℂ) * (N : ℂ) *
        ((Finset.univ.filter fun i : Fin n ↦ irrCyclicWord Fq FQ N α β i = 0).card : ℂ)
      = (N : ℂ) * ((q : ℂ) *
          ((Finset.univ.filter fun i : Fin n ↦ irrCyclicWord Fq FQ N α β i = 0).card : ℂ)) := by
        ring
    _ = (N : ℂ) * (n : ℂ) + (N : ℂ) * (Nat.card Ψ.ker : ℂ) *
          ∑ x ∈ cyclotomicClass FQ k α 0, FiniteField.traceAddChar p FQ (β * x) := by
        rw [hmulN]; ring
    _ = ((Q - 1 : ℕ) : ℂ) + ((k * (q - 1) : ℕ) : ℂ) *
          ∑ x ∈ cyclotomicClass FQ k α 0, FiniteField.traceAddChar p FQ (β * x) := by
        rw [hNn, hNk]

/-- When `n1Param Fq FQ N = 1` and `N ∣ Fintype.card FQ - 1`, every nonzero codeword `c(β)`
in `irrCyclicCode Fq FQ N α` has constant Hamming weight `(q - 1) * Q / (q * N)`. -/
theorem hammingWeight_irrCyclicWord_of_n1Param_eq_one {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Field FQ] [Fintype FQ] [Algebra Fq FQ] {N : ℕ} {α : FQˣ}
    (hα : IsPrimitiveElem α) (hN : N ∣ Fintype.card FQ - 1) (hN1 : n1Param Fq FQ N = 1)
    {β : FQ} (hβ : β ≠ 0) :
    Fintype.card Fq * N * hammingNorm (irrCyclicWord Fq FQ N α β) =
      (Fintype.card Fq - 1) * Fintype.card FQ := by
  classical
  obtain ⟨p, hp_char⟩ := CharP.exists Fq
  have _ : CharP Fq p := hp_char
  have _ : Fact p.Prime := ⟨CharP.char_is_prime Fq p⟩
  have _ : CharP FQ p := charP_of_injective_algebraMap (algebraMap Fq FQ).injective p
  set q := Fintype.card Fq
  set Q := Fintype.card FQ
  set n := (Q - 1) / N
  set z : ℕ := (Finset.univ.filter fun i : Fin n ↦ irrCyclicWord Fq FQ N α β i = 0).card
  have hsum_eq := mul_card_zero_irrCyclicWord_eq (Fq := Fq) hα hN p β
  have hcyc1 : cyclotomicClass FQ (n1Param Fq FQ N) α 0 = Finset.univ.erase (0 : FQ) := by
    rw [hN1]
    have hbi := biUnion_cyclotomicClass_eq_erase_zero hα (one_dvd (Q - 1))
    simpa only [Finset.range_one, Finset.singleton_biUnion] using hbi
  have hsum_cyc :
      ∑ x ∈ cyclotomicClass FQ (n1Param Fq FQ N) α 0, FiniteField.traceAddChar p FQ (β * x) =
        -1 := by
    rw [hcyc1]
    have h := FiniteField.sum_erase_zero_traceAddChar_mul p β
    simpa [hβ] using h
  rw [hsum_cyc, hN1, one_mul] at hsum_eq
  have hqNz : q * N * z + (q - 1) = Q - 1 := by
    have hC : ((q * N * z + (q - 1) : ℕ) : ℂ) = ((Q - 1 : ℕ) : ℂ) := by
      push_cast
      linear_combination hsum_eq
    exact Nat.cast_injective hC
  have hwt_add_z : hammingNorm (irrCyclicWord Fq FQ N α β) + z = n := by
    rw [hammingNorm]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun i ↦ irrCyclicWord Fq FQ N α β i ≠ 0)
    simp only [ne_eq, not_not, Finset.card_univ, Fintype.card_fin] at hpart
    exact hpart
  have hwt_mul : q * N * hammingNorm (irrCyclicWord Fq FQ N α β) + q * N * z = q * (Q - 1) := by
    calc q * N * hammingNorm (irrCyclicWord Fq FQ N α β) + q * N * z
        = q * N * (hammingNorm (irrCyclicWord Fq FQ N α β) + z) := by ring
      _ = q * N * n := by rw [hwt_add_z]
      _ = q * (N * n) := by ring
      _ = q * (Q - 1) := by rw [Nat.mul_div_cancel' hN]
  have hq_pos : 1 ≤ q := Fintype.card_pos
  have hQ_pos : 1 ≤ Q := Fintype.card_pos
  change q * N * hammingNorm (irrCyclicWord Fq FQ N α β) = (q - 1) * Q
  zify [hq_pos, hQ_pos] at hqNz hwt_mul ⊢
  linear_combination hwt_mul - hqNz

/-- **Corollary 21 (, `main.tex:910-913`)**: when `n1Param Fq FQ N = 1`,
`N ∣ Q - 1`, and `1 ≤ b ≤ Module.finrank Fq FQ` (covering `2 ≤ b ≤ m - 1`),
`q^b * N ∣ (q^b - 1) * Q` and `dd_b(C(Q, N)) = (q^b - 1) * Q / (q^b * N)`. -/
theorem generalizedHammingWeight_irrCyclicCode_of_n1Param_eq_one {Fq FQ : Type*} [Field Fq]
    [Fintype Fq] [Field FQ] [Fintype FQ] [Algebra Fq FQ] {N b : ℕ} {α : FQˣ}
    (hα : IsPrimitiveElem α) (hN : N ∣ Fintype.card FQ - 1) (hN1 : n1Param Fq FQ N = 1)
    (hb1 : 1 ≤ b) (hbm : b ≤ Module.finrank Fq FQ) :
    Fintype.card Fq ^ b * N ∣ (Fintype.card Fq ^ b - 1) * Fintype.card FQ ∧
      TauCeti.generalizedHammingWeight (irrCyclicCode Fq FQ N α) b =
        (Fintype.card Fq ^ b - 1) * Fintype.card FQ / (Fintype.card Fq ^ b * N) := by
  classical
  set q := Fintype.card Fq
  set Q := Fintype.card FQ
  set C := irrCyclicCode Fq FQ N α
  have hk0 : qOrderMod q ((Q - 1) / N) = Module.finrank Fq FQ :=
    qOrderMod_eq_finrank_of_n1Param_le_two Fq FQ hN (by omega)
  have hdimC : Module.finrank Fq C = Module.finrank Fq FQ := by
    rw [finrank_irrCyclicCode hα hN, hk0]
  have hinj : Function.Injective (irrCyclicWord Fq FQ N α) :=
    irrCyclicWord_injective_of_qOrderMod_eq_finrank hα hN hk0
  have hconst_sub : ∀ D : TauCeti.LinearCode Fq (Fin ((Q - 1) / N)),
      D ≤ C → Module.finrank Fq D = b →
      q ^ b * N * (TauCeti.subcodeSupport D).ncard = (q ^ b - 1) * Q := by
    intro D hDC hdimD
    have hdc := card_mul_ncard_subcodeSupport_eq_sum_hammingNorm D hdimD hb1
    have hD_card : Fintype.card D = q ^ b := by
      have hnc := Module.natCard_eq_pow_finrank (K := Fq) (V := D)
      rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hdimD] at hnc
    have hterm : ∀ x ∈ (Finset.univ : Finset D).erase 0,
        q * N * hammingNorm (x : Fin ((Q - 1) / N) → Fq) = (q - 1) * Q := by
      intro x hx
      have hx0 : (x : Fin ((Q - 1) / N) → Fq) ≠ 0 := fun h ↦
        (Finset.mem_erase.mp hx).1 (Subtype.ext h)
      obtain ⟨β, hβ_eq⟩ := (mem_irrCyclicCode_iff (Fq := Fq) (FQ := FQ)).mp (hDC x.2)
      have hβ0 : β ≠ 0 := by
        rintro rfl
        apply hx0
        rw [← hβ_eq, map_zero]
      rw [← hβ_eq]
      exact hammingWeight_irrCyclicWord_of_n1Param_eq_one hα hN hN1 hβ0
    have hsum_scaled :
        (∑ x ∈ (Finset.univ : Finset D).erase 0,
            q * N * hammingNorm (x : Fin ((Q - 1) / N) → Fq)) =
          (q ^ b - 1) * ((q - 1) * Q) := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ (0 : D)), Finset.card_univ, hD_card,
        smul_eq_mul]
    rw [← Finset.mul_sum, ← hdc] at hsum_scaled
    have hpow_b : q * q ^ (b - 1) = q ^ b := by
      conv_rhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
    have hreassoc : q * N * (q ^ (b - 1) * (q - 1) * (TauCeti.subcodeSupport D).ncard) =
        (q - 1) * (q ^ b * N * (TauCeti.subcodeSupport D).ncard) := by
      calc q * N * (q ^ (b - 1) * (q - 1) * (TauCeti.subcodeSupport D).ncard)
          = (q - 1) * ((q * q ^ (b - 1)) * N * (TauCeti.subcodeSupport D).ncard) := by ring
        _ = (q - 1) * (q ^ b * N * (TauCeti.subcodeSupport D).ncard) := by rw [hpow_b]
    rw [hreassoc] at hsum_scaled
    have hq1 : 0 < q - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
    exact Nat.mul_left_cancel hq1 (hsum_scaled.trans (by ring))
  obtain ⟨D₀, hD₀C, hD₀dim, hD₀supp⟩ :=
    TauCeti.exists_subcode_ncard_subcodeSupport_eq C (hdimC ▸ hbm)
  have hmul₀ := hconst_sub D₀ hD₀C hD₀dim
  have hdvd : q ^ b * N ∣ (q ^ b - 1) * Q := ⟨(TauCeti.subcodeSupport D₀).ncard, hmul₀.symm⟩
  have hden_pos : 0 < q ^ b * N :=
    Nat.mul_pos (pow_pos Fintype.card_pos b) (pos_of_dvd_card_sub_one hN).1
  refine ⟨hdvd, ?_⟩
  rw [← hD₀supp]
  exact (Nat.div_eq_of_eq_mul_right hden_pos hmul₀.symm).symm

end N1ParamOne

end Papers.arxiv_2203_11567
