module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Pinzauti, Daniela Bubboloni, "Power
   Graphs of Finite Groups", arXiv:2208.13042, https://arxiv.org/abs/2208.13042. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_13042.Equivalence

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow

/-!
# Abelian Group Structure Helpers for Power-Graph Reconstruction

This module provides the finite abelian, cyclic, `p`-group, and Sylow-complement structural
lemmas used in Chapter 3.1 of Pinzauti–Bubboloni, *Power Graphs of Finite
Groups* (`arXiv:2208.13042`, dated `2022-08-27`; version tag `vN` unstated in staged
`SOURCE_LICENSE.txt`):

1. Cyclic and `p`-group subgroup tools (`mem_zpowers_of_orderOf_dvd_of_isCyclic`,
   `not_nonempty_mulEquiv_quaternion_of_comm`, `exists_two_orderOf_eq_prime_of_not_isCyclic`).
2. Finite abelian `p`-group reconstruction from element counts of orders dividing `p ^ r`
   (`mulEquiv_of_isPGroup_of_card_pow_eq`).
3. Sylow-complement decomposition and power-graph characterization of the `p'`-Hall complement
   (`coprimeSubgroup`, `sylow_mem_iff_exists_orderOf_eq_pow`, `mulEquiv_sylow_prod_coprime`).
4. Power-graph order-preservation helpers (`orderOf_eq_two_iff_card_diamondClass`,
   `orderOf_dvd_primePow_iff_of_pres`).
-/

@[expose] public section

namespace Papers.arxiv_2208_13042

section GroupStructure

/-- In a finite cyclic group `H`, `orderOf u ∣ orderOf v` implies `u ∈ Subgroup.zpowers v`. -/
lemma mem_zpowers_of_orderOf_dvd_of_isCyclic {H : Type*} [Group H] [Finite H]
    [IsCyclic H] {u v : H} (hdvd : orderOf u ∣ orderOf v) : u ∈ Subgroup.zpowers v := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic H›
  obtain ⟨i, rfl⟩ := (Subgroup.eq_top_iff' _).mp hg u
  obtain ⟨j, rfl⟩ := (Subgroup.eq_top_iff' _).mp hg v
  rw [← Subgroup.zpowers_le, Subgroup.zpowers_le_zpowers_iff]
  rw [orderOf_zpow, orderOf_zpow] at hdvd
  obtain ⟨c, hc⟩ := hdvd
  have hmul : orderOf g * (orderOf g).gcd j.natAbs * c =
      orderOf g * (orderOf g).gcd i.natAbs := by
    calc orderOf g * (orderOf g).gcd j.natAbs * c
        = (orderOf g / (orderOf g).gcd i.natAbs * (orderOf g).gcd i.natAbs) *
            (orderOf g).gcd j.natAbs * c := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
      _ = (orderOf g / (orderOf g).gcd i.natAbs * c) * (orderOf g).gcd i.natAbs *
            (orderOf g).gcd j.natAbs := by ring
      _ = (orderOf g / (orderOf g).gcd j.natAbs) * (orderOf g).gcd j.natAbs *
            (orderOf g).gcd i.natAbs := by rw [← hc]; ring
      _ = orderOf g * (orderOf g).gcd i.natAbs := by
            rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  rw [show (j.gcd (orderOf g) : ℕ) = (orderOf g).gcd j.natAbs from Nat.gcd_comm _ _,
    show (i.gcd (orderOf g) : ℕ) = (orderOf g).gcd i.natAbs from Nat.gcd_comm _ _]
  exact (Nat.mul_dvd_mul_iff_left (orderOf_pos g)).mp ⟨c, hmul.symm⟩

/-- No abelian group is isomorphic to a generalized quaternion group `QuaternionGroup (2 ^ k)`
with `1 ≤ k`. -/
lemma not_nonempty_mulEquiv_quaternion_of_comm {G : Type*} [CommGroup G]
    {k : ℕ} (hk1 : 1 ≤ k) : ¬ Nonempty (G ≃* QuaternionGroup (2 ^ k)) := by
  rintro ⟨e⟩
  have hcomm : (QuaternionGroup.xa (0 : ZMod (2 * 2 ^ k)) : QuaternionGroup (2 ^ k)) *
      QuaternionGroup.xa 1 = QuaternionGroup.xa 1 * QuaternionGroup.xa 0 := by
    apply e.symm.injective; rw [map_mul, map_mul, mul_comm]
  have hl : (QuaternionGroup.xa (0 : ZMod (2 * 2 ^ k)) : QuaternionGroup (2 ^ k)) *
      QuaternionGroup.xa 1 = QuaternionGroup.a (2 ^ k + 1) := by simp [QuaternionGroup.xa_mul_xa]
  have hr : (QuaternionGroup.xa (1 : ZMod (2 * 2 ^ k)) : QuaternionGroup (2 ^ k)) *
      QuaternionGroup.xa 0 = QuaternionGroup.a (2 ^ k - 1) := by
    simp [QuaternionGroup.xa_mul_xa, sub_eq_add_neg, add_comm]
  rw [hl, hr, QuaternionGroup.a.injEq] at hcomm
  have h2 : (2 : ZMod (2 * 2 ^ k)) = 0 := by
    have := congrArg (· - ((2 ^ k : ZMod (2 * 2 ^ k)) - 1)) hcomm
    ring_nf at this; simpa using this
  have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 (2 * 2 ^ k)).mp h2)
  have hn2 : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hk1
  omega

/-- Every non-cyclic finite abelian `p`-group contains two elements of order `p` generating
distinct subgroups. -/
lemma exists_two_orderOf_eq_prime_of_not_isCyclic {P : Type*} [CommGroup P] [Finite P]
    {p : ℕ} (hp : p.Prime) (hP : IsPGroup p P) (hnc : ¬ IsCyclic P) :
    ∃ b c : P, orderOf b = p ∧ orderOf c = p ∧ Subgroup.zpowers b ≠ Subgroup.zpowers c := by
  have : Fact p.Prime := ⟨hp⟩
  have hex : ∃ H : Subgroup P,
      Nonempty (H ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
    by_contra hno
    have hno' := fun H hH ↦ hno ⟨H, hH⟩
    rcases eq_or_ne p 2 with rfl | hp2
    · rcases hP.isCyclic_or_quaternion_of_two_of_no_elemAbelian_sq hno' with
          hcyc | ⟨k, hk1, hq⟩
      · exact hnc hcyc
      · exact not_nonempty_mulEquiv_quaternion_of_comm hk1 hq
    · exact hnc (hP.isCyclic_of_odd_of_no_elemAbelian_sq hp2 hno')
  obtain ⟨H, ⟨e⟩⟩ := hex
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let u : Multiplicative (ZMod p) := Multiplicative.ofAdd 1
  have hu : orderOf u = p := orderOf_eq_prime
    (by change Multiplicative.ofAdd (1 : ZMod p) ^ p = 1
        rw [← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl)
    fun h ↦ one_ne_zero (congrArg (Multiplicative.toAdd : Multiplicative (ZMod p) → ZMod p) h)
  have ha₁ : orderOf (u, (1 : Multiplicative (ZMod p))) = p := by
    rw [Prod.orderOf_mk, hu, orderOf_one, Nat.lcm_one_right]
  have ha₂ : orderOf ((1 : Multiplicative (ZMod p)), u) = p := by
    rw [Prod.orderOf_mk, hu, orderOf_one, Nat.lcm_one_left]
  refine ⟨(e.symm (u, 1) : P), (e.symm (1, u) : P),
    by simpa [Subgroup.orderOf_coe, MulEquiv.orderOf_eq] using ha₁,
    by simpa [Subgroup.orderOf_coe, MulEquiv.orderOf_eq] using ha₂, fun heq ↦ ?_⟩
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp
    (heq ▸ Subgroup.mem_zpowers ((e.symm (1, u) : H) : P))
  have hm' : e.symm (u, (1 : Multiplicative (ZMod p))) ^ m = e.symm (1, u) :=
    Subtype.ext (by simpa using hm)
  have h2 := congrArg (MonoidHom.snd (Multiplicative (ZMod p)) (Multiplicative (ZMod p)))
    (by simpa [map_zpow] using congrArg e hm' : (u, (1 : Multiplicative (ZMod p))) ^ m = (1, u))
  rw [map_zpow] at h2
  simp only [MonoidHom.coe_snd, one_zpow] at h2
  exact one_ne_zero (congrArg Multiplicative.toAdd h2).symm

end GroupStructure

section PGroupAndSylow

/-- The subgroup of elements of a commutative group whose order is coprime to `p`. -/
def coprimeSubgroup (G : Type*) [CommGroup G] (p : ℕ) : Subgroup G where
  carrier := {z : G | Nat.Coprime p (orderOf z)}
  mul_mem' {a b} ha hb :=
    (ha.mul_right hb).coprime_dvd_right (Commute.orderOf_mul_dvd_mul_orderOf (Commute.all a b))
  one_mem' := by simp
  inv_mem' {a} ha := by simpa [orderOf_inv] using ha

private lemma card_zmod_pow_primePow_eq_one {p r a : ℕ} (hp : p.Prime) :
    Nat.card {u : Multiplicative (ZMod (p ^ a)) | u ^ p ^ r = 1} = p ^ min r a := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  let d := min r a; let c := a - d
  have hdc : d + c = a := Nat.add_sub_cancel' (min_le_right r a)
  have hpa : p ^ d * p ^ c = p ^ a := by rw [← pow_add, hdc]
  have hrc : a ≤ r + c := by omega
  let f : Fin (p ^ d) ≃ {u : Multiplicative (ZMod (p ^ a)) | u ^ p ^ r = 1} :=
    { toFun := fun k ↦ ⟨Multiplicative.ofAdd ((k.1 * p ^ c : ℕ) : ZMod (p ^ a)), by
        change Multiplicative.ofAdd ((p ^ r : ℕ) • ((k.1 * p ^ c : ℕ) : ZMod (p ^ a))) = 1
        have hdvd : p ^ a ∣ p ^ r * (k.1 * p ^ c) := by
          rw [mul_left_comm, ← pow_add]; exact dvd_mul_of_dvd_right (pow_dvd_pow p hrc) k.1
        rw [nsmul_eq_mul, ← Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd]; rfl⟩
      invFun := fun ⟨u, _⟩ ↦ ⟨(Multiplicative.toAdd u).val / p ^ c, by
        rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), hpa]; exact ZMod.val_lt _⟩
      left_inv := fun k ↦ by
        ext
        have hk_lt : k.1 * p ^ c < p ^ a :=
          (Nat.mul_lt_mul_of_pos_right k.isLt (pow_pos hp.pos _)).trans_eq hpa
        simp only [toAdd_ofAdd, ZMod.val_natCast_of_lt hk_lt,
          Nat.mul_div_cancel _ (pow_pos hp.pos _)]
      right_inv := fun ⟨u, hu⟩ ↦ by
        apply Subtype.ext
        change Multiplicative.ofAdd (((Multiplicative.toAdd u).val / p ^ c * p ^ c : ℕ) :
          ZMod (p ^ a)) = u
        have hu' : ((p ^ r * (Multiplicative.toAdd u).val : ℕ) : ZMod (p ^ a)) = 0 := by
          have h1 := congrArg Multiplicative.toAdd hu
          change (p ^ r : ℕ) • Multiplicative.toAdd u = 0 at h1
          rwa [nsmul_eq_mul, ← ZMod.natCast_zmod_val (Multiplicative.toAdd u),
            ← Nat.cast_mul] at h1
        have hdvd : p ^ c ∣ (Multiplicative.toAdd u).val := by
          rcases le_or_gt a r with har | hra
          · simp [c, d, min_eq_right har]
          · have hc : c = a - r := by simp [c, d, min_eq_left hra.le]
            have h0 : p ^ r * p ^ c ∣ p ^ r * (Multiplicative.toAdd u).val :=
              dvd_trans (by rw [← pow_add, hc, Nat.add_sub_cancel' hra.le])
                ((ZMod.natCast_eq_zero_iff _ _).mp hu')
            exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos r)).mp h0
        rw [Nat.div_mul_cancel hdvd, ZMod.natCast_zmod_val, ofAdd_toAdd] }
  rw [Nat.card_congr f.symm, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma extract_pGroup_exponents {p : ℕ} (hp : p.Prime)
    {P : Type*} [CommGroup P] {ι : Type}
    (n : ι → ℕ) (hn : ∀ i, 1 < n i) (hP : IsPGroup p P)
    (e : P ≃* ((i : ι) → Multiplicative (ZMod (n i)))) :
    ∃ a : ι → ℕ, (∀ i, 1 ≤ a i) ∧
      Nonempty (P ≃* ((i : ι) → Multiplicative (ZMod (p ^ a i)))) := by
  classical
  have hex : ∀ i : ι, ∃ ai : ℕ, 1 ≤ ai ∧ n i = p ^ ai := fun i ↦ by
    have : NeZero (n i) := ⟨by have := hn i; omega⟩
    let u : (i' : ι) → Multiplicative (ZMod (n i')) :=
      fun i' ↦ if h : i' = i then h ▸ Multiplicative.ofAdd 1 else 1
    obtain ⟨k, hk⟩ := hP (e.symm u)
    have hk_e : u ^ p ^ k = 1 := by simpa [map_pow, e.apply_symm_apply] using congrArg e hk
    have hcoord : (Multiplicative.ofAdd (1 : ZMod (n i))) ^ p ^ k = 1 := by
      have hk' := congrFun hk_e i
      simp only [Pi.pow_apply, Pi.one_apply, u] at hk'
      exact hk'
    have hdvd : n i ∣ p ^ k := by
      have h1 := congrArg Multiplicative.toAdd hcoord
      change (p ^ k : ℕ) • (1 : ZMod (n i)) = 0 at h1
      rw [nsmul_eq_mul, mul_one] at h1
      exact (ZMod.natCast_eq_zero_iff _ _).mp h1
    obtain ⟨ai, _, hai⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hni := hn i
    refine ⟨ai, by by_contra h0; rw [show ai = 0 by omega, pow_zero] at hai; omega, hai⟩
  refine ⟨fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec.1, ⟨e.trans
    (MulEquiv.piCongrRight fun i ↦
      AddEquiv.toMultiplicative (ZMod.ringEquivCongr (hex i).choose_spec.2).toAddEquiv)⟩⟩

private lemma card_pGroup_pow_eq_one {p : ℕ} (hp : p.Prime)
    {P : Type*} [CommGroup P] {ι : Type} [Fintype ι] (a : ι → ℕ)
    (e : P ≃* ((i : ι) → Multiplicative (ZMod (p ^ a i)))) (r : ℕ) :
    Nat.card {x : P | x ^ p ^ r = 1} = p ^ ∑ i : ι, min r (a i) := by
  let e' : {x : P | x ^ p ^ r = 1} ≃
      ((i : ι) → {u : Multiplicative (ZMod (p ^ a i)) | u ^ p ^ r = 1}) :=
    { toFun := fun ⟨x, hx⟩ i ↦ ⟨e x i, congrFun (by simpa [map_pow] using congrArg e hx) i⟩
      invFun := fun f ↦ ⟨e.symm (fun i ↦ (f i).1),
        e.injective (by rw [map_pow, map_one, e.apply_symm_apply]; ext i; exact (f i).2)⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun f ↦ by ext i; exact congrFun (e.apply_symm_apply _) i }
  rw [Nat.card_congr e', Nat.card_pi]
  simp_rw [card_zmod_pow_primePow_eq_one hp]
  rw [Finset.prod_pow_eq_pow_sum]

/-- Two finite abelian `p`-groups having the same number of solutions to `x ^ p ^ r = 1` for every
`r : ℕ` are isomorphic. -/
lemma mulEquiv_of_isPGroup_of_card_pow_eq {p : ℕ} (hp : p.Prime)
    {P₁ P₂ : Type*} [CommGroup P₁] [CommGroup P₂] [Finite P₁] [Finite P₂]
    (hP₁ : IsPGroup p P₁) (hP₂ : IsPGroup p P₂)
    (hcnt : ∀ r : ℕ, Nat.card {x : P₁ | x ^ p ^ r = 1} = Nat.card {y : P₂ | y ^ p ^ r = 1}) :
    Nonempty (P₁ ≃* P₂) := by
  classical
  obtain ⟨ι₁, _, n₁, hn₁, ⟨e₁⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite P₁
  obtain ⟨ι₂, _, n₂, hn₂, ⟨e₂⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite P₂
  obtain ⟨a₁, ha₁_pos, ⟨e₁'⟩⟩ := extract_pGroup_exponents hp n₁ hn₁ hP₁ e₁
  obtain ⟨a₂, ha₂_pos, ⟨e₂'⟩⟩ := extract_pGroup_exponents hp n₂ hn₂ hP₂ e₂
  have hsum_eq : ∀ r : ℕ, ∑ i : ι₁, min r (a₁ i) = ∑ j : ι₂, min r (a₂ j) := fun r ↦ by
    have h1 := hcnt r
    rw [card_pGroup_pow_eq_one hp a₁ e₁' r, card_pGroup_pow_eq_one hp a₂ e₂' r] at h1
    exact Nat.pow_right_injective hp.one_lt h1
  have hge_eq : ∀ r : ℕ, (Finset.univ.filter fun i : ι₁ ↦ r + 1 ≤ a₁ i).card =
      (Finset.univ.filter fun j : ι₂ ↦ r + 1 ≤ a₂ j).card := fun r ↦ by
    have step : ∀ {ι : Type} [Fintype ι] (a : ι → ℕ),
        ∑ i : ι, min (r + 1) (a i) =
          (∑ i : ι, min r (a i)) + (Finset.univ.filter fun i : ι ↦ r + 1 ≤ a i).card := by
      intro ι _ a
      simp_rw [fun i : ι ↦ show min (r + 1) (a i) = min r (a i) + if r + 1 ≤ a i then 1 else 0
        from by split_ifs <;> omega, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    have hs1 := hsum_eq (r + 1)
    rw [step a₁, step a₂, hsum_eq r] at hs1; omega
  have hfiber_eq : ∀ m : ℕ,
      Fintype.card {i : ι₁ // a₁ i = m} = Fintype.card {j : ι₂ // a₂ j = m} := by
    intro m; simp only [Fintype.card_subtype]
    rcases m with _ | m
    · have h0₁ : Finset.univ.filter (fun i : ι₁ ↦ a₁ i = 0) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i _ ↦ by have := ha₁_pos i; omega
      have h0₂ : Finset.univ.filter (fun j : ι₂ ↦ a₂ j = 0) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j _ ↦ by have := ha₂_pos j; omega
      simp [h0₁, h0₂]
    · have split : ∀ {ι : Type} [Fintype ι] (a : ι → ℕ),
          (Finset.univ.filter fun i : ι ↦ a i = m + 1).card +
            (Finset.univ.filter fun i : ι ↦ m + 1 + 1 ≤ a i).card =
          (Finset.univ.filter fun i : ι ↦ m + 1 ≤ a i).card := fun a ↦ by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and]; omega
        · rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
      have hs1 := split a₁; have hs2 := split a₂
      rw [hge_eq m, hge_eq (m + 1)] at hs1; omega
  let σ : ι₁ ≃ ι₂ := (Equiv.sigmaFiberEquiv a₁).symm.trans
    ((Equiv.sigmaCongrRight fun m ↦ Fintype.equivOfCardEq (hfiber_eq m)).trans
      (Equiv.sigmaFiberEquiv a₂))
  have hσ : ∀ i : ι₁, p ^ a₁ i = p ^ a₂ (σ i) := fun i ↦ congrArg (p ^ ·)
    ((Fintype.equivOfCardEq (hfiber_eq (a₁ i)) ⟨i, rfl⟩).2).symm
  let e_mid : ((i : ι₁) → Multiplicative (ZMod (p ^ a₁ i))) ≃*
      ((i : ι₁) → Multiplicative (ZMod (p ^ a₂ (σ i)))) :=
    MulEquiv.piCongrRight fun i ↦
      AddEquiv.toMultiplicative (ZMod.ringEquivCongr (hσ i)).toAddEquiv
  let e_perm : ((j : ι₂) → Multiplicative (ZMod (p ^ a₂ j))) ≃*
      ((i : ι₁) → Multiplicative (ZMod (p ^ a₂ (σ i)))) :=
    { (Equiv.piCongrLeft (fun j ↦ Multiplicative (ZMod (p ^ a₂ j))) σ).symm with
      map_mul' := fun _ _ ↦ rfl }
  exact ⟨(e₁'.trans (e_mid.trans e_perm.symm)).trans e₂'.symm⟩

/-- An element of a finite abelian group belongs to its Sylow `p`-subgroup if and only if its
order is a power of `p`. -/
lemma sylow_mem_iff_exists_orderOf_eq_pow {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) (x : G) :
    x ∈ (P : Subgroup G) ↔ ∃ k : ℕ, orderOf x = p ^ k := by
  refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := P.isPGroup (⟨x, hx⟩ : P)
    exact (Nat.dvd_prime_pow Fact.out).mp
      (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hk)) |>.imp fun _ h ↦ h.2
  · have hzp : IsPGroup p (Subgroup.zpowers x) := by
      rw [IsPGroup.iff_card, Nat.card_zpowers, hk]; exact ⟨k, rfl⟩
    exact hzp.le_sylow_of_normal P (Subgroup.mem_zpowers x)

/-- Direct-product decomposition `G ≃* P × coprimeSubgroup G p` together with the power-graph
characterization of the `p'`-Hall complement `coprimeSubgroup G p`. -/
lemma mulEquiv_sylow_prod_coprime {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    Nonempty (G ≃* P × coprimeSubgroup G p) ∧
      ∀ z : G, z ∈ coprimeSubgroup G p ↔
        z = 1 ∨ (z ∉ (P : Subgroup G) ∧
          ∀ w ∈ (P : Subgroup G), w ≠ 1 → ¬ (Group.powerGraph G).Adj z w) := by
  let H := coprimeSubgroup G p
  have hinf : (P : Subgroup G) ⊓ H = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨hxP, hxH⟩; rw [Subgroup.mem_bot]
    obtain ⟨k, hk⟩ := (sylow_mem_iff_exists_orderOf_eq_pow P x).mp hxP
    have hcop : Nat.Coprime p (p ^ k) := hk ▸ hxH
    rcases k with _ | k
    · exact orderOf_eq_one_iff.mp (by simpa using hk)
    · exact absurd (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd dvd_rfl (dvd_pow_self p (by omega))))
        (Fact.out : p.Prime).ne_one
  let φ : P × H →* G :=
    { toFun := fun q ↦ q.1.1 * q.2.1
      map_one' := mul_one 1
      map_mul' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by
        dsimp; exact (mul_mul_mul_comm a₁.1 b₁.1 a₂.1 b₂.1).symm }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hab
    have hab' : a * b = 1 := hab
    have hmem : a ∈ (P : Subgroup G) ⊓ H := ⟨ha, (eq_inv_of_mul_eq_one_left hab') ▸ H.inv_mem hb⟩
    rw [hinf, Subgroup.mem_bot] at hmem
    have hb1 : b = 1 := by simpa [hmem] using hab'
    ext <;> simp [hmem, hb1]
  have hsurj : Function.Surjective φ := fun g ↦ by
    let m := orderOf g; let k := m.factorization p; let r := m / p ^ k
    have hmr : p ^ k * r = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
    have hcop := (Nat.coprime_ordCompl (Fact.out : p.Prime) (orderOf_pos g).ne').pow_left k
    have hgr : g ^ r ∈ (P : Subgroup G) := (sylow_mem_iff_exists_orderOf_eq_pow P _).mpr <|
      (Nat.dvd_prime_pow Fact.out).mp (orderOf_dvd_of_pow_eq_one (by
        rw [← pow_mul, mul_comm, hmr, pow_orderOf_eq_one])) |>.imp fun _ h ↦ h.2
    have hgp : g ^ p ^ k ∈ H :=
      (Nat.coprime_ordCompl (Fact.out : p.Prime) (orderOf_pos g).ne').coprime_dvd_right
        (orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, hmr, pow_orderOf_eq_one]))
    have hgcd : ((r : ℤ).gcd ((p ^ k : ℕ) : ℤ) : ℤ) = 1 := by
      have : Nat.gcd r (p ^ k) = 1 := hcop.symm.gcd_eq_one
      exact_mod_cast this
    have hg_mem :
        g ∈ Subgroup.zpowers (g ^ (r : ℤ)) ⊔ Subgroup.zpowers (g ^ ((p ^ k : ℕ) : ℤ)) := by
      rw [Subgroup.zpowers_zpow_sup, hgcd, zpow_one]; exact Subgroup.mem_zpowers g
    have hsup : Subgroup.zpowers (g ^ (r : ℤ)) ⊔ Subgroup.zpowers (g ^ ((p ^ k : ℕ) : ℤ)) ≤
        (P : Subgroup G) ⊔ H := sup_le
      (le_sup_of_le_left (Subgroup.zpowers_le.mpr (by rw [zpow_natCast]; exact hgr)))
      (le_sup_of_le_right (Subgroup.zpowers_le.mpr (by rw [zpow_natCast]; exact hgp)))
    obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup.mp (hsup hg_mem)
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩
  refine ⟨⟨(MulEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm⟩, fun z ↦ ⟨fun hzH ↦ ?_, ?_⟩⟩
  · by_cases hz1 : z = 1
    · exact Or.inl hz1
    · refine Or.inr ⟨fun hzP ↦ hz1 ?_, fun w hwP hw1 hadj ↦ ?_⟩
      · have hmem : z ∈ (P : Subgroup G) ⊓ H := ⟨hzP, hzH⟩
        rwa [hinf, Subgroup.mem_bot] at hmem
      · obtain ⟨k, hk⟩ := (sylow_mem_iff_exists_orderOf_eq_pow P w).mp hwP
        have hk_pos : 1 ≤ k := by
          by_contra hk0
          rw [show k = 0 by omega, pow_zero] at hk
          exact hw1 (orderOf_eq_one_iff.mp hk)
        rcases hadj.2 with hzw | hwz
        · have hcop : Nat.Coprime (orderOf z) (orderOf z) :=
            (hzH.symm.pow_right k).coprime_dvd_right (hk ▸ orderOf_dvd_of_mem_zpowers hzw)
          exact hz1 (orderOf_eq_one_iff.mp ((Nat.coprime_self _).mp hcop))
        · have hp_dvd := (dvd_pow_self p (by omega)).trans (hk ▸ orderOf_dvd_of_mem_zpowers hwz)
          exact (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp (hzH ▸ Nat.dvd_gcd dvd_rfl hp_dvd))
  · rintro (rfl | ⟨hz_notP, hno_adj⟩)
    · exact H.one_mem
    · change Nat.Coprime p (orderOf z); rw [(Fact.out : p.Prime).coprime_iff_not_dvd]
      intro hp_dvd
      let w := z ^ (orderOf z / p)
      have hw_ord : orderOf w = p := by
        rw [orderOf_pow, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hp_dvd),
          Nat.div_div_self hp_dvd (orderOf_pos z).ne']
      have hwP : w ∈ (P : Subgroup G) :=
        (sylow_mem_iff_exists_orderOf_eq_pow P w).mpr ⟨1, by simpa using hw_ord⟩
      have hw1 : w ≠ 1 := fun h ↦ (Fact.out : p.Prime).ne_one (by simpa [h] using hw_ord.symm)
      exact hno_adj w hwP hw1 ⟨fun h ↦ hz_notP (h ▸ hwP), Or.inr (Subgroup.npow_mem_zpowers z _)⟩

/-- An element of a finite group has order `2` if and only if its `◇`-class is a singleton
distinct from `[1]_◇`. -/
lemma orderOf_eq_two_iff_card_diamondClass {G : Type*} [Group G] [Finite G] (u : G) :
    orderOf u = 2 ↔ diamondClass u ≠ diamondClass 1 ∧ Nat.card (diamondClass u) = 1 := by
  refine ⟨fun hu ↦ ⟨fun h ↦ ?_, card_diamondClass_eq_one_iff.mpr (Or.inr hu)⟩, fun ⟨hne1, hc1⟩ ↦
    (card_diamondClass_eq_one_iff.mp hc1).elim (fun h ↦ absurd (h ▸ rfl) hne1) id⟩
  have h1 : (1 : G) ∈ diamondClass u := h ▸ diamondRel_refl 1
  rw [mem_diamondClass_iff, diamondRel_iff_zpowers_eq, Subgroup.zpowers_one_eq_bot] at h1
  have hcard1 : orderOf u = 1 := by rw [← Nat.card_zpowers, h1, Subgroup.card_bot]
  omega

/-- Lifting `orderOf (f x) = p ^ j ↔ orderOf x = p ^ j` (`1 ≤ j ≤ k`) to `∣ p ^ k`. -/
lemma orderOf_dvd_primePow_iff_of_pres {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {f : G₁ → G₂} {p k : ℕ} (hp : p.Prime) (hf1 : ∀ x, f x = 1 ↔ x = 1)
    (hpres : ∀ j, 1 ≤ j → j ≤ k → ∀ x, orderOf (f x) = p ^ j ↔ orderOf x = p ^ j)
    (x : G₁) : orderOf (f x) ∣ p ^ k ↔ orderOf x ∣ p ^ k := by
  simp only [Nat.dvd_prime_pow hp]
  refine exists_congr fun j ↦ and_congr_right fun hj ↦ ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · simp [hf1]
  · exact hpres j hj_pos hj x

end PGroupAndSylow

end Papers.arxiv_2208_13042
