module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Aivazidis, Maria Loukaki,
   "Subgroup congruences for groups of prime power order", arXiv:2201.07504,
   https://arxiv.org/abs/2201.07504, DOI: https://doi.org/10.1016/j.jalgebra.2022.08.002.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.SetTheory.Cardinal.NatCard
public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import PaperLib.GroupTheory.PGroup.ElemAbelian
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.GroupTheory.PGroup.CentralOmega
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.GroupTheory.PGroup.NormalAbelianExponent
import PaperLib.GroupTheory.PGroup.SubgroupCongruence
import Papers.arxiv_2201_07504.ElemAbelianTwoParity
import Papers.arxiv_2201_07504.ElemAbelianTwoEquality

/-!
# Auxiliary Lemmas and `c = 2` Subcase for Order-`8` Elementary Abelian `2`-Subgroups

This module provides:

1. `natCard_le_ohm_two_mul_index_pow`: sharpened Laffey index bound
   `|H| ≤ |Ω₂(H)| * [Ω₂(H) : Ω₁(H)] ^ (e - 2)` when `Ω₂(H) ≤ Z(H)` and `exp(H) ∣ 2 ^ e`.
2. `twistSubgroup` and its involutive properties over an index-`2` subgroup of an `E₈`.
3. `elemAbelian_two_order_eight_of_central_card_four`: the subcase `r = 4, |Z₁| = 4` of the
   `p = 2, k = 3` odd-parity congruence, proved via `8 ∣ |{x : G | x ^ 2 = 1}|`.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2201_07504

universe u

/-! ### Private Helpers -/

private lemma natCard_map_subtype {G : Type u} [Group G] {H : Subgroup G} (K : Subgroup ↥H) :
    Nat.card ↥(K.map H.subtype) = Nat.card ↥K :=
  (Nat.card_congr (Subgroup.equivMapOfInjective K H.subtype H.subtype_injective).toEquiv).symm

private lemma map_subgroupOf_eq_self {G : Type u} [Group G] {A B : Subgroup G} (hAB : A ≤ B) :
    (A.subgroupOf B).map B.subtype = A := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype, Subtype.exists,
    exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hAB hx, hx⟩⟩

private lemma natCard_subgroupOf_eq {G : Type u} [Group G] {A B : Subgroup G} (hAB : A ≤ B) :
    Nat.card ↥(A.subgroupOf B) = Nat.card ↥A := by
  rw [← natCard_map_subtype (A.subgroupOf B), map_subgroupOf_eq_self hAB]

private lemma natCard_lt_of_lt {G : Type u} [Group G] [Finite G] {A B : Subgroup G}
    (hAB : A < B) : Nat.card ↥A < Nat.card ↥B := by
  classical
  let _ : Fintype ↥A := Fintype.ofFinite ↥A
  let _ : Fintype ↥B := Fintype.ofFinite ↥B
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  obtain ⟨b, hbB, hbA⟩ := Set.exists_of_ssubset hAB
  refine Fintype.card_lt_of_injective_of_notMem
    (Subgroup.inclusion hAB.le) (Subgroup.inclusion_injective hAB.le) (b := ⟨b, hbB⟩) ?_
  rintro ⟨⟨a, ha⟩, heq⟩
  have hab : a = b := congrArg Subtype.val heq
  exact hbA (hab ▸ ha)

private lemma even_of_invol_fpf {α : Type*} [Finite α] (f : α → α)
    (hinv : ∀ a : α, f (f a) = a) (hne : ∀ a : α, f a ≠ a) :
    2 ∣ Nat.card α := by
  classical
  let s : Setoid α :=
    { r := fun a b ↦ b = a ∨ b = f a
      iseqv :=
        { refl := fun _ ↦ Or.inl rfl
          symm := by
            rintro a b (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (hinv a).symm
          trans := by
            rintro a b c (rfl | rfl) (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact Or.inr rfl
            · exact Or.inl (hinv a) } }
  let e : α ≃ Σ q : Quotient s, {a : α // Quotient.mk s a = q} :=
    { toFun := fun a ↦ ⟨Quotient.mk s a, a, rfl⟩
      invFun := fun ⟨_, a, _⟩ ↦ a
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _, h⟩ ↦ by subst h; rfl }
  have hfiber : ∀ q : Quotient s, Nat.card {a : α // Quotient.mk s a = q} = 2 := by
    intro q
    let u : α := Quotient.out q
    have hu : Quotient.mk s u = q := Quotient.out_eq q
    have hfu : Quotient.mk s (f u) = q := by
      rw [← hu]
      exact (Quotient.sound (Or.inr rfl : s.r u (f u))).symm
    let eb : Bool ≃ {a : α // Quotient.mk s a = q} :=
      { toFun := fun b ↦ if b then ⟨f u, hfu⟩ else ⟨u, hu⟩
        invFun := fun ⟨a, _⟩ ↦ decide (a = f u)
        left_inv := fun b ↦ by
          cases b with
          | false => simp [(hne u).symm]
          | true => simp
        right_inv := fun ⟨a, ha⟩ ↦ by
          have hr : s.r u a := Quotient.exact (hu.trans ha.symm)
          rcases hr with rfl | rfl
          · simp [(hne u).symm]
          · simp }
    rw [← Nat.card_congr eb, Nat.card_eq_fintype_card, Fintype.card_bool]
  let _ : Fintype (Quotient s) := Fintype.ofFinite (Quotient s)
  rw [Nat.card_congr e, Nat.card_sigma]
  refine Finset.dvd_sum fun q _ ↦ ?_
  rw [hfiber q]

private lemma dvd_eight_of_fiber_dvd {α β : Type*} [Finite α] [Finite β] (f : α → β)
    (hf : ∀ b : β, 8 ∣ Nat.card {a : α // f a = b}) :
    8 ∣ Nat.card α := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  let e : α ≃ Σ b : β, {a : α // f a = b} :=
    { toFun := fun a ↦ ⟨f a, a, rfl⟩
      invFun := fun ⟨_, a, _⟩ ↦ a
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _, h⟩ ↦ by subst h; rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  exact Finset.dvd_sum fun b _ ↦ hf b

private lemma modEq_two_of_partition {α : Type*} [Finite α] (p : α → Prop)
    (hin : Nat.card {a : α // p a} ≡ 1 [MOD 2])
    (hout : 2 ∣ Nat.card {a : α // ¬ p a}) :
    Nat.card α ≡ 1 [MOD 2] := by
  classical
  let e : α ≃ {a : α // p a} ⊕ {a : α // ¬ p a} :=
    { toFun := fun a ↦ if ha : p a then Sum.inl ⟨a, ha⟩ else Sum.inr ⟨a, ha⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun a ↦ by by_cases ha : p a <;> simp [ha]
      right_inv := fun x ↦ by rcases x with ⟨a, ha⟩ | ⟨a, ha⟩ <;> simp [ha] }
  rw [Nat.card_congr e, Nat.card_sum]
  obtain ⟨m, hm⟩ := hout
  change Nat.card {a : α // p a} % 2 = 1 % 2 at hin
  change (Nat.card {a : α // p a} + Nat.card {a : α // ¬ p a}) % 2 = 1 % 2
  rw [hm]
  omega

private lemma isElemAbelian_two_sup_of_central {G : Type u} [Group G] {K Z₁ : Subgroup G}
    (hK : K.IsElemAbelian 2) (hZ₁ : Z₁.IsElemAbelian 2) (hZC : Z₁ ≤ Subgroup.center G) :
    (K ⊔ Z₁).IsElemAbelian 2 := by
  have hmem : ∀ x ∈ K ⊔ Z₁, ∃ k ∈ K, ∃ z ∈ Z₁, x = k * z := by
    intro x hx
    have hle : K ⊔ Z₁ ≤
        { carrier := {y | ∃ k ∈ K, ∃ z ∈ Z₁, y = k * z}
          one_mem' := ⟨1, K.one_mem, 1, Z₁.one_mem, (mul_one 1).symm⟩
          mul_mem' := by
            rintro a b ⟨k1, hk1, z1, hz1, rfl⟩ ⟨k2, hk2, z2, hz2, rfl⟩
            refine ⟨k1 * k2, K.mul_mem hk1 hk2, z1 * z2, Z₁.mul_mem hz1 hz2, ?_⟩
            rw [mul_assoc, ← mul_assoc z1 k2 z2, (hZC hz1).comm k2, mul_assoc k2 z1 z2,
              ← mul_assoc k1 k2 (z1 * z2)]
          inv_mem' := by
            rintro a ⟨k, hk, z, hz, rfl⟩
            refine ⟨k⁻¹, K.inv_mem hk, z⁻¹, Z₁.inv_mem hz, ?_⟩
            rw [mul_inv_rev, (hZC (Z₁.inv_mem hz)).comm k⁻¹] } :=
      sup_le (fun k hk ↦ ⟨k, hk, 1, Z₁.one_mem, (mul_one k).symm⟩)
        (fun z hz ↦ ⟨1, K.one_mem, z, hz, (one_mul z).symm⟩)
    exact hle hx
  refine ⟨⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ?_⟩⟩, fun x hx ↦ ?_⟩
  · obtain ⟨k1, hk1, z1, hz1, rfl⟩ := hmem a ha
    obtain ⟨k2, hk2, z2, hz2, rfl⟩ := hmem b hb
    have hk : k1 * k2 = k2 * k1 :=
      congrArg Subtype.val (hK.1.is_comm.comm ⟨k1, hk1⟩ ⟨k2, hk2⟩)
    have hz : z1 * z2 = z2 * z1 :=
      congrArg Subtype.val (hZ₁.1.is_comm.comm ⟨z1, hz1⟩ ⟨z2, hz2⟩)
    calc (k1 * z1) * (k2 * z2)
        = k1 * (z1 * k2) * z2 := by group
      _ = k1 * (k2 * z1) * z2 := by rw [(hZC hz1).comm k2]
      _ = (k1 * k2) * (z1 * z2) := by group
      _ = (k2 * k1) * (z2 * z1) := by rw [hk, hz]
      _ = k2 * (k1 * z2) * z1 := by group
      _ = k2 * (z2 * k1) * z1 := by rw [(hZC hz2).comm k1]
      _ = (k2 * z2) * (k1 * z1) := by group
  · obtain ⟨k, hk, z, hz, rfl⟩ := hmem x hx
    calc (k * z) ^ 2 = k * z * (k * z) := sq _
      _ = k * (z * k) * z := by group
      _ = k * (k * z) * z := by rw [(hZC hz).comm k]
      _ = k ^ 2 * z ^ 2 := by rw [sq k, sq z]; group
      _ = 1 := by rw [hK.2 k hk, hZ₁.2 z hz, mul_one]

/-! ### Sharpened Laffey Index Bound -/

private lemma natCard_top_ohm_succ_div_ohm_le :
    ∀ (i : ℕ) (H : Type u) [Group H] [Finite H], IsPGroup 2 H →
      (⊤ : Subgroup H).ohm 2 2 ≤ Subgroup.center H →
      Nat.card (↥((⊤ : Subgroup H).ohm 2 (i + 2)) ⧸
        ((⊤ : Subgroup H).ohm 2 (i + 1)).subgroupOf ((⊤ : Subgroup H).ohm 2 (i + 2))) ≤
        Nat.card (↥((⊤ : Subgroup H).ohm 2 2) ⧸
          ((⊤ : Subgroup H).ohm 2 1).subgroupOf ((⊤ : Subgroup H).ohm 2 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hbase : ∀ (H : Type u) [Group H] [Finite H], IsPGroup 2 H →
      (⊤ : Subgroup H).ohm 2 2 ≤ Subgroup.center H →
      Nat.card (↥((⊤ : Subgroup H).ohm 2 3) ⧸
        ((⊤ : Subgroup H).ohm 2 2).subgroupOf ((⊤ : Subgroup H).ohm 2 3)) ≤
        Nat.card (↥((⊤ : Subgroup H).ohm 2 2) ⧸
          ((⊤ : Subgroup H).ohm 2 1).subgroupOf ((⊤ : Subgroup H).ohm 2 2)) := by
    intro H _ _ hH hΩ2
    let Ω₁ : Subgroup H := (⊤ : Subgroup H).ohm 2 1
    let Ω₂ : Subgroup H := (⊤ : Subgroup H).ohm 2 2
    let Ω₃ : Subgroup H := (⊤ : Subgroup H).ohm 2 3
    let π : H →* H ⧸ Ω₁ := QuotientGroup.mk' Ω₁
    have hQ : IsPGroup 2 (H ⧸ Ω₁) := hH.to_quotient Ω₁
    have hQΩ2 : (⊤ : Subgroup (H ⧸ Ω₁)).ohm 2 2 ≤ Subgroup.center (H ⧸ Ω₁) :=
      hH.ohm_quotient_ohm_one_le_center (by simpa using hΩ2)
    have hsq_mem : ∀ x ∈ Ω₃, x ^ 2 ∈ Ω₂ := fun x hx ↦ by
      rw [hH.mem_top_ohm_iff_pow_eq_one (by simpa using hΩ2) 2]
      rw [hH.mem_top_ohm_iff_pow_eq_one (by simpa using hΩ2) 3] at hx
      calc (x ^ 2) ^ (2 ^ 2) = x ^ (2 * 2 ^ 2) := (pow_mul x 2 (2 ^ 2)).symm
        _ = x ^ (2 ^ 3) := by ring_nf
        _ = 1 := hx
    have hf_wd : ∀ a b : ↥Ω₃, (QuotientGroup.leftRel (Ω₂.subgroupOf Ω₃)).r a b →
        (QuotientGroup.leftRel (Ω₁.subgroupOf Ω₂)).r
          (⟨a.1 ^ 2, hsq_mem a.1 a.2⟩ : ↥Ω₂) (⟨b.1 ^ 2, hsq_mem b.1 b.2⟩ : ↥Ω₂) := by
      intro a b hab
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      change ((a.1 ^ 2)⁻¹ * b.1 ^ 2) ∈ Ω₁
      rw [← QuotientGroup.eq_one_iff]
      change (π (a.1 ^ 2))⁻¹ * π (b.1 ^ 2) = 1
      have hub : a.1⁻¹ * b.1 ∈ Ω₂ := hab
      have hpow4 : (a.1⁻¹ * b.1) ^ 4 = 1 := by
        simpa using (hH.mem_top_ohm_iff_pow_eq_one (by simpa using hΩ2) 2 (a.1⁻¹ * b.1)).mp hub
      have hu2 : (π (a.1⁻¹ * b.1)) ^ 2 = 1 := by
        rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        rw [hH.mem_top_ohm_iff_pow_eq_one (by simpa using hΩ2) 1]
        simpa [← pow_mul] using hpow4
      have hu_ohm1 : π (a.1⁻¹ * b.1) ∈ (⊤ : Subgroup (H ⧸ Ω₁)).ohm 2 1 :=
        Subgroup.mem_ohm_of_pow_eq_one trivial (by simpa using hu2)
      have hu_cent : π (a.1⁻¹ * b.1) ∈ Subgroup.center (H ⧸ Ω₁) :=
        le_trans (Subgroup.ohm_le_succ 1) hQΩ2 hu_ohm1
      have hb_eq : π b.1 = π a.1 * π (a.1⁻¹ * b.1) := by
        rw [← map_mul, mul_inv_cancel_left]
      rw [map_pow, map_pow, hb_eq]
      have hcomm : Commute (π a.1) (π (a.1⁻¹ * b.1)) :=
        Subgroup.mem_center_iff.mp hu_cent (π a.1)
      rw [hcomm.mul_pow, hu2, mul_one, inv_mul_cancel]
    let f : (↥Ω₃ ⧸ Ω₂.subgroupOf Ω₃) → (↥Ω₂ ⧸ Ω₁.subgroupOf Ω₂) :=
      Quotient.lift (fun a ↦ QuotientGroup.mk ⟨a.1 ^ 2, hsq_mem a.1 a.2⟩)
        (fun _ _ hab ↦ Quotient.sound (hf_wd _ _ hab))
    have hf_inj : Function.Injective f := by
      intro q₁ q₂ hq
      rcases QuotientGroup.mk_surjective q₁ with ⟨a, rfl⟩
      rcases QuotientGroup.mk_surjective q₂ with ⟨b, rfl⟩
      change QuotientGroup.mk (⟨a.1 ^ 2, hsq_mem a.1 a.2⟩ : ↥Ω₂) =
        QuotientGroup.mk (⟨b.1 ^ 2, hsq_mem b.1 b.2⟩ : ↥Ω₂) at hq
      have hsq_eq : (a.1 ^ 2)⁻¹ * b.1 ^ 2 ∈ Ω₁ :=
        (QuotientGroup.eq (s := Ω₁.subgroupOf Ω₂)).mp hq
      have hπ_eq : (π a.1) ^ 2 = (π b.1) ^ 2 := by
        rw [← map_pow, ← map_pow]
        apply eq_of_inv_mul_eq_one
        rw [← map_inv, ← map_mul]
        exact (QuotientGroup.eq_one_iff _).mpr hsq_eq
      have hdiff2 : ((π a.1)⁻¹ * π b.1) ^ 2 = 1 :=
        hQ.pow_prime_inv_mul_eq_one_of_ohm_le_center (by simpa using hQΩ2) hπ_eq
      have hdiff_mem : (a.1⁻¹ * b.1) ^ 2 ∈ Ω₁ := (QuotientGroup.eq_one_iff _).mp (by
        change π ((a.1⁻¹ * b.1) ^ 2) = 1
        rw [map_pow, map_mul, map_inv]
        exact hdiff2)
      have hdiff_pow4 : (a.1⁻¹ * b.1) ^ (2 ^ 2) = 1 := by
        have h2 : ((a.1⁻¹ * b.1) ^ 2) ^ 2 = 1 := by
          simpa using (hH.mem_top_ohm_iff_pow_eq_one (by simpa using hΩ2) 1 _).mp hdiff_mem
        simpa [← pow_mul] using h2
      have hdiff_mem2 : a.1⁻¹ * b.1 ∈ Ω₂ :=
        (hH.mem_top_ohm_iff_pow_eq_one (by simpa using hΩ2) 2 _).mpr hdiff_pow4
      exact QuotientGroup.eq.mpr hdiff_mem2
    exact Nat.card_le_card_of_injective f hf_inj
  intro i
  induction i with
  | zero =>
    intro H _ _ _ _
    exact le_rfl
  | succ i ih =>
    intro H _ _ hH hΩ2
    let Ω₁ : Subgroup H := (⊤ : Subgroup H).ohm 2 1
    let Q := H ⧸ Ω₁
    let π : H →* Q := QuotientGroup.mk' Ω₁
    have hQ : IsPGroup 2 Q := hH.to_quotient Ω₁
    have hQΩ2 : (⊤ : Subgroup Q).ohm 2 2 ≤ Subgroup.center Q :=
      hH.ohm_quotient_ohm_one_le_center (by simpa using hΩ2)
    have hcomap : ∀ j : ℕ, ((⊤ : Subgroup Q).ohm 2 j).comap π = (⊤ : Subgroup H).ohm 2 (j + 1) := by
      intro j
      ext x
      simp only [Subgroup.mem_comap]
      rw [hQ.mem_top_ohm_iff_pow_eq_one (by simpa using hQΩ2) j,
        hH.mem_top_ohm_iff_pow_eq_one (by simpa using hΩ2) (j + 1),
        ← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
        hH.mem_top_ohm_iff_pow_eq_one (by simpa using hΩ2) 1, ← pow_mul, pow_one, ← pow_succ]
    have hstep : ∀ j : ℕ,
        Nat.card (↥((⊤ : Subgroup H).ohm 2 (j + 2)) ⧸
          ((⊤ : Subgroup H).ohm 2 (j + 1)).subgroupOf ((⊤ : Subgroup H).ohm 2 (j + 2))) =
          Nat.card (↥((⊤ : Subgroup Q).ohm 2 (j + 1)) ⧸
            ((⊤ : Subgroup Q).ohm 2 j).subgroupOf ((⊤ : Subgroup Q).ohm 2 (j + 1))) := by
      intro j
      let Aⱼ := (⊤ : Subgroup H).ohm 2 (j + 1)
      let Bⱼ := (⊤ : Subgroup H).ohm 2 (j + 2)
      let A' := (⊤ : Subgroup Q).ohm 2 j
      let B' := (⊤ : Subgroup Q).ohm 2 (j + 1)
      let f : ↥Bⱼ →* ↥B' :=
        { toFun := fun x ↦ ⟨π x.1, by
            have hcj := hcomap (j + 1)
            rw [show j + 1 + 1 = j + 2 from rfl] at hcj
            change x.1 ∈ B'.comap π
            dsimp only [B']
            rw [hcj]
            exact x.2⟩
          map_one' := Subtype.ext (map_one π)
          map_mul' := fun x y ↦ Subtype.ext (map_mul π x.1 y.1) }
      have hf_surj : Function.Surjective f := by
        rintro ⟨q, hq⟩
        rcases QuotientGroup.mk_surjective q with ⟨x, rfl⟩
        have hxB : x ∈ Bⱼ := by
          dsimp only [Bⱼ]
          have hcj := hcomap (j + 1)
          rw [show j + 1 + 1 = j + 2 from rfl] at hcj
          rw [← hcj]
          exact hq
        exact ⟨⟨x, hxB⟩, rfl⟩
      let g : ↥Bⱼ →* (↥B' ⧸ A'.subgroupOf B') := (QuotientGroup.mk' (A'.subgroupOf B')).comp f
      have hg_surj : Function.Surjective g :=
        QuotientGroup.mk_surjective.comp hf_surj
      have hg_ker : g.ker = Aⱼ.subgroupOf Bⱼ := by
        ext ⟨x, hx⟩
        simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
        change QuotientGroup.mk (f ⟨x, hx⟩) = (1 : ↥B' ⧸ A'.subgroupOf B') ↔ x ∈ Aⱼ
        rw [QuotientGroup.eq_one_iff]
        change π x ∈ A' ↔ x ∈ Aⱼ
        dsimp only [A', Aⱼ]
        rw [← hcomap j]
        rfl
      have heq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective g hg_surj).toEquiv
      rwa [hg_ker] at heq
    calc Nat.card (↥((⊤ : Subgroup H).ohm 2 (i + 3)) ⧸
          ((⊤ : Subgroup H).ohm 2 (i + 2)).subgroupOf ((⊤ : Subgroup H).ohm 2 (i + 3)))
        = Nat.card (↥((⊤ : Subgroup Q).ohm 2 (i + 2)) ⧸
            ((⊤ : Subgroup Q).ohm 2 (i + 1)).subgroupOf ((⊤ : Subgroup Q).ohm 2 (i + 2))) :=
          hstep (i + 1)
      _ ≤ Nat.card (↥((⊤ : Subgroup Q).ohm 2 2) ⧸
            ((⊤ : Subgroup Q).ohm 2 1).subgroupOf ((⊤ : Subgroup Q).ohm 2 2)) :=
          ih Q hQ hQΩ2
      _ = Nat.card (↥((⊤ : Subgroup H).ohm 2 3) ⧸
            ((⊤ : Subgroup H).ohm 2 2).subgroupOf ((⊤ : Subgroup H).ohm 2 3)) :=
          (hstep 1).symm
      _ ≤ Nat.card (↥((⊤ : Subgroup H).ohm 2 2) ⧸
            ((⊤ : Subgroup H).ohm 2 1).subgroupOf ((⊤ : Subgroup H).ohm 2 2)) :=
          hbase H hH hΩ2

/-- Sharpened Laffey index bound for a finite `2`-group `H` with `Ω₂(H) ≤ Z(H)` and
`exp(H) ∣ 2 ^ e` (`2 ≤ e`): `|H| ≤ |Ω₂(H)| * [Ω₂(H) : Ω₁(H)] ^ (e - 2)`. -/
theorem natCard_le_ohm_two_mul_index_pow {H : Type u} [Group H] [Finite H]
    (hH : IsPGroup 2 H) {e : ℕ} (hexp : Monoid.exponent H ∣ 2 ^ e) (he2 : 2 ≤ e)
    (hΩ2 : (⊤ : Subgroup H).ohm 2 2 ≤ Subgroup.center H) :
    Nat.card H ≤
      Nat.card ↥((⊤ : Subgroup H).ohm 2 2) *
        Nat.card (↥((⊤ : Subgroup H).ohm 2 2) ⧸
          ((⊤ : Subgroup H).ohm 2 1).subgroupOf ((⊤ : Subgroup H).ohm 2 2)) ^ (e - 2) := by
  have hstep_le : ∀ k : ℕ,
      Nat.card ↥((⊤ : Subgroup H).ohm 2 (k + 2)) ≤
        Nat.card ↥((⊤ : Subgroup H).ohm 2 2) *
          Nat.card (↥((⊤ : Subgroup H).ohm 2 2) ⧸
            ((⊤ : Subgroup H).ohm 2 1).subgroupOf ((⊤ : Subgroup H).ohm 2 2)) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hle : (⊤ : Subgroup H).ohm 2 (k + 2) ≤ (⊤ : Subgroup H).ohm 2 (k + 3) :=
        Subgroup.ohm_le_succ (k + 2)
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup
        (((⊤ : Subgroup H).ohm 2 (k + 2)).subgroupOf ((⊤ : Subgroup H).ohm 2 (k + 3)))
      rw [natCard_subgroupOf_eq hle] at hmul
      have hq := natCard_top_ohm_succ_div_ohm_le (k + 1) H hH hΩ2
      calc Nat.card ↥((⊤ : Subgroup H).ohm 2 (k + 3))
          = Nat.card (↥((⊤ : Subgroup H).ohm 2 (k + 3)) ⧸
              ((⊤ : Subgroup H).ohm 2 (k + 2)).subgroupOf ((⊤ : Subgroup H).ohm 2 (k + 3))) *
            Nat.card ↥((⊤ : Subgroup H).ohm 2 (k + 2)) := hmul
        _ ≤ Nat.card (↥((⊤ : Subgroup H).ohm 2 2) ⧸
              ((⊤ : Subgroup H).ohm 2 1).subgroupOf ((⊤ : Subgroup H).ohm 2 2)) *
            (Nat.card ↥((⊤ : Subgroup H).ohm 2 2) *
              Nat.card (↥((⊤ : Subgroup H).ohm 2 2) ⧸
                ((⊤ : Subgroup H).ohm 2 1).subgroupOf ((⊤ : Subgroup H).ohm 2 2)) ^ k) :=
            Nat.mul_le_mul hq ih
        _ = Nat.card ↥((⊤ : Subgroup H).ohm 2 2) *
              Nat.card (↥((⊤ : Subgroup H).ohm 2 2) ⧸
                ((⊤ : Subgroup H).ohm 2 1).subgroupOf ((⊤ : Subgroup H).ohm 2 2)) ^ (k + 1) := by
            ring
  have htop : (⊤ : Subgroup H).ohm 2 e = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact Subgroup.mem_ohm_of_pow_eq_one trivial
      ((Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp) x)
  have hmain := hstep_le (e - 2)
  rw [show e - 2 + 2 = e by omega, htop, Subgroup.card_top] at hmain
  exact hmain

/-! ### Twist of `E₈` over an Index-`2` Subgroup -/

/-- Twist of an elementary abelian subgroup `K` of order `8` over an index-`2` subgroup `S₀ ≤ K`
by a centralizing involution `a₀ ∈ C_G(K)`. -/
def twistSubgroup {G : Type u} [Group G] [Finite G] (hG : IsPGroup 2 G)
    {S₀ K : Subgroup G} (hSK : S₀ ≤ K) (hS₀card : Nat.card ↥S₀ = 4)
    (_hKea : K.IsElemAbelian 2) (hKcard : Nat.card ↥K = 8)
    {a₀ : G} (ha₀_sq : a₀ ^ 2 = 1) (ha₀C : a₀ ∈ Subgroup.centralizer (K : Set G)) :
    Subgroup G where
  carrier := {y : G | y ∈ S₀ ∨ ∃ x ∈ K, x ∉ S₀ ∧ y = x * a₀}
  one_mem' := Or.inl S₀.one_mem
  mul_mem' := by
    classical
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hidx : Nat.card (↥K ⧸ S₀.subgroupOf K) = 2 := by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (S₀.subgroupOf K)
      rw [natCard_subgroupOf_eq hSK, hKcard, hS₀card] at hmul
      omega
    have htop_norm := (hG.to_subgroup K).normal_subgroupOf_of_card_eq_prime_mul
      (le_top : S₀.subgroupOf K ≤ ⊤)
      (by rw [Subgroup.card_top, natCard_subgroupOf_eq hSK, hKcard, hS₀card])
    have hS₀_norm : (S₀.subgroupOf K).Normal :=
      ⟨fun n hn g ↦ htop_norm.conj_mem ⟨n, trivial⟩ hn ⟨g, trivial⟩⟩
    have hq_sq : ∀ q : ↥K ⧸ S₀.subgroupOf K, q ^ 2 = 1 := fun q ↦ by
      let _ : Fintype (↥K ⧸ S₀.subgroupOf K) := Fintype.ofFinite _
      simpa [← Nat.card_eq_fintype_card, hidx] using pow_card_eq_one (x := q)
    rintro a b (haS | ⟨x₁, hx₁K, hx₁S, rfl⟩) (hbS | ⟨x₂, hx₂K, hx₂S, rfl⟩)
    · exact Or.inl (S₀.mul_mem haS hbS)
    · refine Or.inr ⟨a * x₂, K.mul_mem (hSK haS) hx₂K, fun hax ↦ ?_, by group⟩
      exact hx₂S (by simpa using S₀.mul_mem (S₀.inv_mem haS) hax)
    · have hcomm : a₀ * b = b * a₀ := (ha₀C b (hSK hbS)).symm
      refine Or.inr ⟨x₁ * b, K.mul_mem hx₁K (hSK hbS), fun hxb ↦ ?_, ?_⟩
      · exact hx₁S (by simpa using S₀.mul_mem hxb (S₀.inv_mem hbS))
      · rw [mul_assoc, hcomm, ← mul_assoc]
    · have hcomm : a₀ * x₂ = x₂ * a₀ := (ha₀C x₂ hx₂K).symm
      refine Or.inl ?_
      have heq : (x₁ * a₀) * (x₂ * a₀) = x₁ * x₂ := by
        calc (x₁ * a₀) * (x₂ * a₀) = x₁ * (a₀ * x₂) * a₀ := by group
          _ = x₁ * (x₂ * a₀) * a₀ := by rw [hcomm]
          _ = x₁ * x₂ * a₀ ^ 2 := by rw [sq a₀]; group
          _ = x₁ * x₂ := by rw [ha₀_sq, mul_one]
      rw [heq]
      let q₁ : ↥K ⧸ S₀.subgroupOf K := QuotientGroup.mk ⟨x₁, hx₁K⟩
      let q₂ : ↥K ⧸ S₀.subgroupOf K := QuotientGroup.mk ⟨x₂, hx₂K⟩
      have hq₁ : q₁ ≠ 1 := fun h ↦ hx₁S ((QuotientGroup.eq_one_iff (⟨x₁, hx₁K⟩ : ↥K)).mp h)
      have hq₂ : q₂ ≠ 1 := fun h ↦ hx₂S ((QuotientGroup.eq_one_iff (⟨x₂, hx₂K⟩ : ↥K)).mp h)
      have hq_eq : q₁ = q₂ := by
        let _ : Fintype (↥K ⧸ S₀.subgroupOf K) := Fintype.ofFinite _
        have hfc : Fintype.card (↥K ⧸ S₀.subgroupOf K) = 2 := by
          rw [← Nat.card_eq_fintype_card, hidx]
        have hle : ({1, q₁, q₂} : Finset (↥K ⧸ S₀.subgroupOf K)).card ≤ 2 := by
          rw [← hfc]; exact Finset.card_le_univ _
        by_contra hne
        have h3 : ({1, q₁, q₂} : Finset (↥K ⧸ S₀.subgroupOf K)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
          simp [hq₁.symm, hq₂.symm]
        omega
      have hprod1 : q₁ * q₂ = 1 := by rw [← hq_eq, ← sq]; exact hq_sq q₁
      have hmk : QuotientGroup.mk (⟨x₁ * x₂, K.mul_mem hx₁K hx₂K⟩ : ↥K) = q₁ * q₂ := rfl
      exact (QuotientGroup.eq_one_iff (⟨x₁ * x₂, K.mul_mem hx₁K hx₂K⟩ : ↥K)).mp
        (hmk.trans hprod1)
  inv_mem' := by
    have ha₀_inv : a₀⁻¹ = a₀ := inv_eq_of_mul_eq_one_left (by simpa [sq] using ha₀_sq)
    rintro a (haS | ⟨x, hxK, hxS, rfl⟩)
    · exact Or.inl (S₀.inv_mem haS)
    · have hx_inv : x⁻¹ ∈ K := K.inv_mem hxK
      have hcomm : a₀ * x⁻¹ = x⁻¹ * a₀ := (ha₀C x⁻¹ hx_inv).symm
      refine Or.inr ⟨x⁻¹, hx_inv, fun hx ↦ hxS (by simpa using S₀.inv_mem hx), ?_⟩
      rw [mul_inv_rev, ha₀_inv, hcomm]

theorem twistSubgroup_iff {G : Type u} [Group G] [Finite G] (hG : IsPGroup 2 G)
    {S₀ K : Subgroup G} (hSK : S₀ ≤ K) (hS₀card : Nat.card ↥S₀ = 4)
    (hKea : K.IsElemAbelian 2) (hKcard : Nat.card ↥K = 8)
    {a₀ : G} (ha₀_sq : a₀ ^ 2 = 1) (ha₀C : a₀ ∈ Subgroup.centralizer (K : Set G)) (y : G) :
    y ∈ twistSubgroup hG hSK hS₀card hKea hKcard ha₀_sq ha₀C ↔
      y ∈ S₀ ∨ ∃ x ∈ K, x ∉ S₀ ∧ y = x * a₀ :=
  Iff.rfl

theorem twistSubgroup_le {G : Type u} [Group G] [Finite G] (hG : IsPGroup 2 G)
    {S₀ K : Subgroup G} (hSK : S₀ ≤ K) (hS₀card : Nat.card ↥S₀ = 4)
    (hKea : K.IsElemAbelian 2) (hKcard : Nat.card ↥K = 8)
    {a₀ : G} (ha₀_sq : a₀ ^ 2 = 1) (ha₀C : a₀ ∈ Subgroup.centralizer (K : Set G)) :
    S₀ ≤ twistSubgroup hG hSK hS₀card hKea hKcard ha₀_sq ha₀C :=
  fun _ hx ↦ Or.inl hx

theorem twistSubgroup_ea {G : Type u} [Group G] [Finite G] (hG : IsPGroup 2 G)
    {S₀ K : Subgroup G} (hSK : S₀ ≤ K) (hS₀card : Nat.card ↥S₀ = 4)
    (hKea : K.IsElemAbelian 2) (hKcard : Nat.card ↥K = 8)
    {a₀ : G} (ha₀_sq : a₀ ^ 2 = 1) (ha₀C : a₀ ∈ Subgroup.centralizer (K : Set G)) :
    (twistSubgroup hG hSK hS₀card hKea hKcard ha₀_sq ha₀C).IsElemAbelian 2 := by
  have hcomm : ∀ x y : G,
      x ∈ twistSubgroup hG hSK hS₀card hKea hKcard ha₀_sq ha₀C →
      y ∈ twistSubgroup hG hSK hS₀card hKea hKcard ha₀_sq ha₀C → x * y = y * x := by
    rintro x y (hxS | ⟨x₁, hx₁K, _, rfl⟩) (hyS | ⟨x₂, hx₂K, _, rfl⟩)
    · exact congrArg Subtype.val (hKea.1.is_comm.comm ⟨x, hSK hxS⟩ ⟨y, hSK hyS⟩)
    · have hxK : x ∈ K := hSK hxS
      have hxy : x * x₂ = x₂ * x :=
        congrArg Subtype.val (hKea.1.is_comm.comm ⟨x, hxK⟩ ⟨x₂, hx₂K⟩)
      rw [← mul_assoc, hxy, mul_assoc, ha₀C x hxK, ← mul_assoc]
    · have hyK : y ∈ K := hSK hyS
      have hxy : x₁ * y = y * x₁ :=
        congrArg Subtype.val (hKea.1.is_comm.comm ⟨x₁, hx₁K⟩ ⟨y, hyK⟩)
      rw [mul_assoc, ← ha₀C y hyK, ← mul_assoc, hxy, mul_assoc]
    · have hxy : x₁ * x₂ = x₂ * x₁ :=
        congrArg Subtype.val (hKea.1.is_comm.comm ⟨x₁, hx₁K⟩ ⟨x₂, hx₂K⟩)
      calc (x₁ * a₀) * (x₂ * a₀) = x₁ * (a₀ * x₂) * a₀ := by group
        _ = x₁ * (x₂ * a₀) * a₀ := by rw [(ha₀C x₂ hx₂K).symm]
        _ = (x₁ * x₂) * a₀ * a₀ := by group
        _ = (x₂ * x₁) * a₀ * a₀ := by rw [hxy]
        _ = x₂ * (x₁ * a₀) * a₀ := by group
        _ = x₂ * (a₀ * x₁) * a₀ := by rw [ha₀C x₁ hx₁K]
        _ = (x₂ * a₀) * (x₁ * a₀) := by group
  refine ⟨⟨⟨fun a b ↦ Subtype.ext (hcomm a.1 b.1 a.2 b.2)⟩⟩, ?_⟩
  rintro x (hxS | ⟨x₁, hx₁K, _, rfl⟩)
  · exact hKea.2 x (hSK hxS)
  · calc (x₁ * a₀) ^ 2 = x₁ ^ 2 * a₀ ^ 2 := Commute.mul_pow (ha₀C x₁ hx₁K) 2
      _ = 1 := by rw [hKea.2 x₁ hx₁K, ha₀_sq, mul_one]

theorem twistSubgroup_card {G : Type u} [Group G] [Finite G] (hG : IsPGroup 2 G)
    {S₀ K : Subgroup G} (hSK : S₀ ≤ K) (hS₀card : Nat.card ↥S₀ = 4)
    (hKea : K.IsElemAbelian 2) (hKcard : Nat.card ↥K = 8)
    {a₀ : G} (ha₀_sq : a₀ ^ 2 = 1) (ha₀C : a₀ ∈ Subgroup.centralizer (K : Set G))
    (ha₀_nK : a₀ ∉ K) :
    Nat.card ↥(twistSubgroup hG hSK hS₀card hKea hKcard ha₀_sq ha₀C) = 8 := by
  classical
  let K' := twistSubgroup hG hSK hS₀card hKea hKcard ha₀_sq ha₀C
  let e : ↥K ≃ ↥K' :=
    { toFun := fun x ↦ ⟨if x.1 ∈ S₀ then x.1 else x.1 * a₀, by
        by_cases hxS : x.1 ∈ S₀
        · simp only [hxS, ite_true]; exact Or.inl hxS
        · simp only [hxS, ite_false]; exact Or.inr ⟨x.1, x.2, hxS, rfl⟩⟩
      invFun := fun y ↦ ⟨if y.1 ∈ S₀ then y.1 else y.1 * a₀, by
        rcases y.2 with hyS | ⟨x, hxK, _, hy⟩
        · simp only [hyS, ite_true]; exact hSK hyS
        · have hyS : y.1 ∉ S₀ := fun h ↦ ha₀_nK (by
            have : x * a₀ ∈ K := hSK (hy ▸ h)
            simpa using K.mul_mem (K.inv_mem hxK) this)
          simp only [hyS, ite_false]
          rw [hy, mul_assoc, ← sq, ha₀_sq, mul_one]
          exact hxK⟩
      left_inv := fun ⟨x, hxK⟩ ↦ Subtype.ext (by
        dsimp only
        by_cases hxS : x ∈ S₀
        · simp [hxS]
        · have hxaS : x * a₀ ∉ S₀ := fun h ↦ ha₀_nK (by
            simpa using K.mul_mem (K.inv_mem hxK) (hSK h))
          simp [hxS, hxaS, mul_assoc, ← sq, ha₀_sq])
      right_inv := fun ⟨y, hyK'⟩ ↦ Subtype.ext (by
        dsimp only
        rcases hyK' with hyS | ⟨x, hxK, hxS, rfl⟩
        · simp [hyS]
        · have hxaS : x * a₀ ∉ S₀ := fun h ↦ ha₀_nK (by
            simpa using K.mul_mem (K.inv_mem hxK) (hSK h))
          simp [hxaS, mul_assoc, ← sq, ha₀_sq, hxS]) }
  rw [← Nat.card_congr e, hKcard]

theorem twistSubgroup_cent {G : Type u} [Group G] [Finite G] (hG : IsPGroup 2 G)
    {S₀ K : Subgroup G} (hSK : S₀ ≤ K) (hS₀card : Nat.card ↥S₀ = 4)
    (hKea : K.IsElemAbelian 2) (hKcard : Nat.card ↥K = 8)
    {a₀ : G} (ha₀_sq : a₀ ^ 2 = 1) (ha₀C : a₀ ∈ Subgroup.centralizer (K : Set G)) :
    a₀ ∈ Subgroup.centralizer
      ((twistSubgroup hG hSK hS₀card hKea hKcard ha₀_sq ha₀C : Subgroup G) : Set G) := by
  rintro y (hyS | ⟨x, hxK, _, rfl⟩)
  · exact ha₀C y (hSK hyS)
  · calc x * a₀ * a₀ = x * a₀ * a₀ := rfl
      _ = (a₀ * x) * a₀ := by rw [ha₀C x hxK]
      _ = a₀ * (x * a₀) := by group

theorem twistSubgroup_ne {G : Type u} [Group G] [Finite G] (hG : IsPGroup 2 G)
    {S₀ K : Subgroup G} (hSK : S₀ ≤ K) (hS₀card : Nat.card ↥S₀ = 4)
    (hKea : K.IsElemAbelian 2) (hKcard : Nat.card ↥K = 8)
    {a₀ : G} (ha₀_sq : a₀ ^ 2 = 1) (ha₀C : a₀ ∈ Subgroup.centralizer (K : Set G))
    (ha₀_nK : a₀ ∉ K) :
    twistSubgroup hG hSK hS₀card hKea hKcard ha₀_sq ha₀C ≠ K := by
  intro heq
  have hx_ex : ∃ x ∈ K, x ∉ S₀ := by
    by_contra h
    push Not at h
    have : Nat.card ↥K ≤ Nat.card ↥S₀ :=
      Nat.card_le_card_of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective h)
    omega
  obtain ⟨x, hxK, hxS⟩ := hx_ex
  have hmemK' : x * a₀ ∈ twistSubgroup hG hSK hS₀card hKea hKcard ha₀_sq ha₀C :=
    Or.inr ⟨x, hxK, hxS, rfl⟩
  rw [heq] at hmemK'
  exact ha₀_nK (by simpa using K.mul_mem (K.inv_mem hxK) hmemK')

theorem twistSubgroup_invol {G : Type u} [Group G] [Finite G] (hG : IsPGroup 2 G)
    {S₀ K : Subgroup G} (hSK : S₀ ≤ K) (hS₀card : Nat.card ↥S₀ = 4)
    (hKea : K.IsElemAbelian 2) (hKcard : Nat.card ↥K = 8)
    {a₀ : G} (ha₀_sq : a₀ ^ 2 = 1) (ha₀C : a₀ ∈ Subgroup.centralizer (K : Set G))
    (ha₀_nK : a₀ ∉ K) :
    twistSubgroup hG
      (twistSubgroup_le hG hSK hS₀card hKea hKcard ha₀_sq ha₀C)
      hS₀card
      (twistSubgroup_ea hG hSK hS₀card hKea hKcard ha₀_sq ha₀C)
      (twistSubgroup_card hG hSK hS₀card hKea hKcard ha₀_sq ha₀C ha₀_nK)
      ha₀_sq
      (twistSubgroup_cent hG hSK hS₀card hKea hKcard ha₀_sq ha₀C) = K := by
  ext y
  change (y ∈ S₀ ∨
    ∃ u ∈ twistSubgroup hG hSK hS₀card hKea hKcard ha₀_sq ha₀C, u ∉ S₀ ∧ y = u * a₀) ↔ y ∈ K
  constructor
  · rintro (hyS | ⟨u, huK', huS, rfl⟩)
    · exact hSK hyS
    · rcases huK' with huS' | ⟨x, hxK, _, rfl⟩
      · exact absurd huS' huS
      · simpa [mul_assoc, ← sq, ha₀_sq] using hxK
  · intro hyK
    by_cases hyS : y ∈ S₀
    · exact Or.inl hyS
    · refine Or.inr ⟨y * a₀, Or.inr ⟨y, hyK, hyS, rfl⟩, fun h ↦ ha₀_nK ?_, by
        simp [mul_assoc, ← sq, ha₀_sq]⟩
      simpa using K.mul_mem (K.inv_mem hyK) (hSK h)

/-! ### Subcase `r = 4, c = 2` (`|Z₁| = 4`, `8 ∣ |{x : G | x ^ 2 = 1}|`) -/

/-- Subcase `r = 4, |Ω₁(Z(G))| = 4` of the order-`8` odd-parity congruence. -/
theorem elemAbelian_two_order_eight_of_central_card_four {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup 2 G) {n e : ℕ} (hcard : Nat.card G = 2 ^ n)
    (he2 : 2 ≤ e) {A : Subgroup G}
    (hmax : Maximal (fun H : Subgroup G ↦ H.Normal ∧ H.IsElemAbelian 2) A)
    (hAcard : Nat.card ↥A = 2 ^ 4)
    (hZ₁card : Nat.card ↥((Subgroup.center G).ohm 2 1) = 4)
    (hn : 12 + 3 * e ≤ n) :
    Nat.card {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 8} ≡ 1 [MOD 2] := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hAnorm : A.Normal := hmax.prop.1
  have hAelem : A.IsElemAbelian 2 := hmax.prop.2
  let Z₁ : Subgroup G := (Subgroup.center G).ohm 2 1
  have hZ₁_cent : Z₁ ≤ Subgroup.center G := Subgroup.ohm_le_self
  have hZ₁_ea : Z₁.IsElemAbelian 2 := by
    refine ⟨⟨⟨fun a b ↦ Subtype.ext ((hZ₁_cent a.2).comm b.1)⟩⟩, fun x hx ↦ ?_⟩
    dsimp only [Z₁] at hx
    rw [Subgroup.ohm_def] at hx
    refine Subgroup.closure_induction (p := fun y _ ↦ y ^ 2 = 1)
      (fun y hy ↦ by simpa using hy.2) (one_pow 2)
      (fun a b ha hb ha2 hb2 ↦ ?_)
      (fun a _ ha2 ↦ by rw [inv_pow, ha2, inv_one]) hx
    have haC : a ∈ Subgroup.center G := Subgroup.ohm_le_self (by rw [Subgroup.ohm_def]; exact ha)
    rw [(haC.comm b).mul_pow, ha2, hb2, one_mul]
  have hE_out_even :
      2 ∣ Nat.card {K : {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 8} // ¬ Z₁ ≤ K.1} := by
    let S := {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 8 ∧ ¬ K ≤ Z₁ ∧ ¬ Z₁ ≤ K}
    let eOut : {K : {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 8} // ¬ Z₁ ≤ K.1} ≃ S :=
      { toFun := fun ⟨⟨K, hKea, hKcard⟩, hZnK⟩ ↦ ⟨K, hKea, hKcard, fun hKZ ↦ by
          have hle : Nat.card ↥K ≤ Nat.card ↥Z₁ :=
            Nat.card_le_card_of_injective
              (Subgroup.inclusion hKZ) (Subgroup.inclusion_injective hKZ)
          rw [hKcard, hZ₁card] at hle
          omega, hZnK⟩
        invFun := fun ⟨K, hKea, hKcard, _, hZnK⟩ ↦ ⟨⟨K, hKea, hKcard⟩, hZnK⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eOut]
    simpa [S] using elemAbelian_two_card_disjoint_both_even hG 3 hZ₁_cent hZ₁_ea
  let F := {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 8 ∧ Z₁ ≤ K}
  have hI_div_eight : 8 ∣ Nat.card {x : G | x ^ 2 = 1} := by
    set C : Subgroup G := Subgroup.centralizer (A : Set G)
    have hCnorm : C.Normal := normal_centralizer_of_normal A
    have hAC : A ≤ C := fun a ha b hb ↦
      (congrArg Subtype.val (hAelem.1.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)).symm
    rcases IsPGroup.iff_card.mp (hG.to_quotient C) with ⟨m, hm⟩
    have hm_bound : 2 * m ≤ 4 * (4 - 1) :=
      two_mul_natCard_quotient_centralizer_le hG hAelem hAcard hm
    have hn18 : 18 ≤ n := by omega
    have hm6 : m ≤ 6 := by omega
    have hCcard_gt : 16 < Nat.card ↥C := by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup C
      rw [hcard, hm] at hmul
      rcases IsPGroup.iff_card.mp (hG.to_subgroup C) with ⟨nc, hnc⟩
      rw [hnc, ← pow_add] at hmul
      have hnm : n = m + nc := Nat.pow_right_injective (by decide) hmul
      have hnc12 : 12 ≤ nc := by omega
      calc 16 = 2 ^ 4 := by norm_num
        _ < 2 ^ 12 := Nat.pow_lt_pow_right (by decide) (by omega)
        _ ≤ 2 ^ nc := Nat.pow_le_pow_right (by decide) hnc12
        _ = Nat.card ↥C := hnc.symm
    have hAC_lt : A.subgroupOf C < ⊤ := by
      refine lt_of_le_of_ne le_top fun htop ↦ ?_
      have heq := natCard_subgroupOf_eq hAC
      rw [htop, Subgroup.card_top, hAcard] at heq
      omega
    have hCA_nt : Nontrivial (↥C ⧸ A.subgroupOf C) :=
      QuotientGroup.nontrivial_iff.mpr hAC_lt.ne
    have hCA_norm : (A.subgroupOf C).Normal := ⟨fun n hn g ↦ hAnorm.conj_mem n hn g.1⟩
    obtain ⟨cBar, hcBar_mem, hcBar_ord⟩ :=
      ((hG.to_subgroup C).to_quotient (A.subgroupOf C)).exists_mem_inf_center_orderOf_eq_prime
        (N := ⊤) top_ne_bot
    obtain ⟨⟨c, hcC⟩, rfl⟩ := QuotientGroup.mk_surjective cBar
    have hcBar_ne1 : (⟨c, hcC⟩ : ↥C) ∉ A.subgroupOf C := by
      intro hmem
      have h1 : QuotientGroup.mk (⟨c, hcC⟩ : ↥C) = (1 : ↥C ⧸ A.subgroupOf C) :=
        (QuotientGroup.eq_one_iff _).mpr hmem
      rw [h1, orderOf_one] at hcBar_ord
      omega
    have hc_nA : c ∉ A := hcBar_ne1
    have hc_sq_A : c ^ 2 ∈ A := by
      have h2 : (QuotientGroup.mk (⟨c, hcC⟩ : ↥C) : ↥C ⧸ A.subgroupOf C) ^ 2 = 1 := by
        rw [← hcBar_ord]; exact pow_orderOf_eq_one _
      rw [← QuotientGroup.mk_pow] at h2
      exact (QuotientGroup.eq_one_iff (⟨c ^ 2, C.pow_mem hcC 2⟩ : ↥C)).mp h2
    have hc_cent : ∀ g ∈ C, g * c * g⁻¹ * c⁻¹ ∈ A := by
      intro g hgC
      let πCA : ↥C →* ↥C ⧸ A.subgroupOf C := QuotientGroup.mk' (A.subgroupOf C)
      have hcomm : πCA ⟨g, hgC⟩ * πCA ⟨c, hcC⟩ = πCA ⟨c, hcC⟩ * πCA ⟨g, hgC⟩ :=
        Subgroup.mem_center_iff.mp hcBar_mem.2 _
      have hmem : (⟨g * c * g⁻¹ * c⁻¹,
          C.mul_mem (C.mul_mem (C.mul_mem hgC hcC) (C.inv_mem hgC)) (C.inv_mem hcC)⟩ : ↥C) ∈
          A.subgroupOf C := by
        rw [← QuotientGroup.eq_one_iff]
        change πCA ⟨g * c * g⁻¹ * c⁻¹, _⟩ = 1
        have hmul : (⟨g * c * g⁻¹ * c⁻¹,
            C.mul_mem (C.mul_mem (C.mul_mem hgC hcC) (C.inv_mem hgC)) (C.inv_mem hcC)⟩ : ↥C) =
            ⟨g, hgC⟩ * ⟨c, hcC⟩ * (⟨g, hgC⟩)⁻¹ * (⟨c, hcC⟩)⁻¹ := rfl
        rw [hmul, map_mul, map_mul, map_mul, map_inv, map_inv, hcomm,
          mul_inv_cancel_right, mul_inv_cancel]
      exact hmem
    let I := {x : G | x ^ 2 = 1}
    refine dvd_eight_of_fiber_dvd (fun x : I ↦ (x.1 : G ⧸ C)) fun q ↦ ?_
    by_cases hq1 : q = 1
    · subst hq1
      refine dvd_eight_of_fiber_dvd (fun x : {x : I // (x.1 : G ⧸ C) = 1} ↦ (x.1.1 : G ⧸ A))
        fun L ↦ ?_
      by_cases hneL : Nonempty {x : {x : I // (x.1 : G ⧸ C) = 1} // (x.1.1 : G ⧸ A) = L}
      swap
      · rw [Nat.card_eq_zero.mpr (Or.inl (not_nonempty_iff.mp hneL))]; exact dvd_zero 8
      obtain ⟨⟨⟨y, hy2⟩, hyC1⟩, rfl⟩ := hneL
      have hyC : y ∈ C := (QuotientGroup.eq_one_iff y).mp hyC1
      let eL : ↥A ≃ {x : {x : I // (x.1 : G ⧸ C) = 1} // (x.1.1 : G ⧸ A) = (y : G ⧸ A)} :=
        { toFun := fun a ↦ ⟨⟨⟨y * a.1, by
            have ha_comm : y * a.1 = a.1 * y := (hyC a.1 a.2).symm
            calc (y * a.1) ^ 2 = y ^ 2 * a.1 ^ 2 := (Commute.mul_pow ha_comm 2)
              _ = 1 := by rw [hy2, hAelem.2 a.1 a.2, mul_one]⟩, by
            rw [QuotientGroup.eq_one_iff]
            exact C.mul_mem hyC (hAC a.2)⟩, by
            change ((y * a.1 : G) : G ⧸ A) = (y : G ⧸ A)
            rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff a.1).mpr a.2, mul_one]⟩
          invFun := fun x ↦ ⟨y⁻¹ * x.1.1.1, (QuotientGroup.eq_one_iff (y⁻¹ * x.1.1.1)).mp (by
            have hx : (x.1.1.1 : G ⧸ A) = (y : G ⧸ A) := x.2
            change ((y⁻¹ * x.1.1.1 : G) : G ⧸ A) = 1
            rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hx, inv_mul_cancel])⟩
          left_inv := fun a ↦ Subtype.ext (by group)
          right_inv := fun x ↦ Subtype.ext (Subtype.ext (Subtype.ext (by group))) }
      rw [← Nat.card_congr eL, hAcard]
      decide
    · let πAC : G ⧸ A →* G ⧸ C :=
        QuotientGroup.lift A (QuotientGroup.mk' C)
          (fun a ha ↦ (QuotientGroup.eq_one_iff a).mpr (hAC ha))
      let Lset := {L : G ⧸ A | πAC L = q ∧ ∃ y : G, y ^ 2 = 1 ∧ (y : G ⧸ A) = L}
      let cnt (L : Lset) : ℕ :=
        Nat.card {x : {x : I // (x.1 : G ⧸ C) = q} // (x.1.1 : G ⧸ A) = L.1}
      have hca_props : ∀ {y : G} (hy2 : y ^ 2 = 1) (hyq : (y : G ⧸ C) = q),
          let CA := A ⊓ Subgroup.centralizer ({y} : Set G)
          Nat.card {x : {x : I // (x.1 : G ⧸ C) = q} // (x.1.1 : G ⧸ A) = (y : G ⧸ A)} =
            Nat.card ↥CA ∧
          (Nat.card ↥CA = 4 ∨ Nat.card ↥CA = 8) ∧
          (Nat.card ↥CA = 4 → ∀ w ∈ CA, ∃ a ∈ A, (y * a) ^ 2 = w) := by
        intro y hy2 hyq CA
        have hy_inv : y⁻¹ = y := inv_eq_of_mul_eq_one_left (by simpa [sq] using hy2)
        have hsq_mem : ∀ a ∈ A, (y * a) ^ 2 ∈ CA := fun a ha ↦ by
          have hmemA : (y * a) ^ 2 ∈ A := by
            have hc : y * a * y⁻¹ ∈ A := hAnorm.conj_mem a ha y
            simpa [sq, hy_inv, mul_assoc] using A.mul_mem hc ha
          refine ⟨hmemA, fun u hu ↦ ?_⟩
          rw [Set.mem_singleton_iff] at hu
          rw [hu]
          have hinv_mem : ((y * a) ^ 2)⁻¹ = (y * a) ^ 2 :=
            inv_eq_of_mul_eq_one_left (by simpa [sq] using hAelem.2 _ hmemA)
          have ha_inv : a⁻¹ = a :=
            inv_eq_of_mul_eq_one_left (by simpa [sq] using hAelem.2 a ha)
          have hconj : y * (y * a) ^ 2 * y = (a * y) ^ 2 := by
            rw [sq, sq]
            calc y * (y * a * (y * a)) * y
                = (y * y) * (a * y * a * y) := by group
              _ = a * y * (a * y) := by rw [← sq y, hy2, one_mul]; group
          have hsq_inv : (a * y) ^ 2 = ((y * a) ^ 2)⁻¹ := by
            rw [← inv_pow]
            congr 1
            rw [mul_inv_rev, ha_inv, hy_inv]
          calc y * (y * a) ^ 2
              = y * (y * a) ^ 2 * (y * y) := by rw [← sq y, hy2, mul_one]
            _ = (y * (y * a) ^ 2 * y) * y := by group
            _ = (a * y) ^ 2 * y := by rw [hconj]
            _ = ((y * a) ^ 2)⁻¹ * y := by rw [hsq_inv]
            _ = (y * a) ^ 2 * y := by rw [hinv_mem]
        have hiff : ∀ a ∈ A, (y * a) ^ 2 = 1 ↔ a ∈ CA := fun a ha ↦ by
          constructor
          · intro h2
            refine ⟨ha, fun u hu ↦ ?_⟩
            rw [Set.mem_singleton_iff] at hu
            rw [hu]
            have ha_inv : a⁻¹ = a :=
              inv_eq_of_mul_eq_one_left (by simpa [sq] using hAelem.2 a ha)
            have hya : (y * a) * (y * a) = 1 := by simpa [sq] using h2
            calc y * a = (y * a)⁻¹ := (inv_eq_of_mul_eq_one_left hya).symm
              _ = a⁻¹ * y⁻¹ := mul_inv_rev y a
              _ = a * y := by rw [ha_inv, hy_inv]
          · intro ⟨_, haC⟩
            have hc : Commute y a := haC y rfl
            rw [hc.mul_pow, hy2, hAelem.2 a ha, one_mul]
        let eCA : ↥CA ≃ {x : {x : I // (x.1 : G ⧸ C) = q} // (x.1.1 : G ⧸ A) = (y : G ⧸ A)} :=
          { toFun := fun a ↦ ⟨⟨⟨y * a.1, (hiff a.1 a.2.1).mpr a.2⟩, by
              change ((y * a.1 : G) : G ⧸ C) = q
              rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff a.1).mpr (hAC a.2.1),
                mul_one, hyq]⟩,
              by
                change ((y * a.1 : G) : G ⧸ A) = (y : G ⧸ A)
                rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff a.1).mpr a.2.1, mul_one]⟩
            invFun := fun x ↦ ⟨y⁻¹ * x.1.1.1, by
              have hxA : y⁻¹ * x.1.1.1 ∈ A := (QuotientGroup.eq_one_iff _).mp (by
                have hx : (x.1.1.1 : G ⧸ A) = (y : G ⧸ A) := x.2
                change ((y⁻¹ * x.1.1.1 : G) : G ⧸ A) = 1
                rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hx, inv_mul_cancel])
              have hx2 : x.1.1.1 ^ 2 = 1 := x.1.1.2
              refine (hiff _ hxA).mp ?_
              rw [mul_inv_cancel_left]
              exact hx2⟩
            left_inv := fun a ↦ Subtype.ext (by group)
            right_inv := fun x ↦ Subtype.ext (Subtype.ext (Subtype.ext (by group))) }
        let _ : CommGroup ↥A := hAelem.commGroup
        let φ : ↥A →* ↥A := (MulAut.conjNormal y).toMonoidHom * MonoidHom.id ↥A
        have hφ_apply : ∀ a : ↥A, (φ a).1 = (y * a.1) ^ 2 := fun a ↦ by
          change (y * a.1 * y⁻¹) * a.1 = (y * a.1) ^ 2
          calc (y * a.1 * y⁻¹) * a.1 = y * a.1 * y * a.1 := by rw [hy_inv]
            _ = (y * a.1) ^ 2 := by rw [sq]; group
        have hφ_ker : φ.ker = CA.subgroupOf A := by
          ext a
          simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff,
            OneMemClass.coe_one, hφ_apply]
          exact hiff a.1 a.2
        have hφ_range : φ.range ≤ CA.subgroupOf A := by
          rintro _ ⟨a, rfl⟩
          rw [Subgroup.mem_subgroupOf, hφ_apply]
          exact hsq_mem a.1 a.2
        have hrange_card : Nat.card ↥φ.range * Nat.card ↥CA = 16 := by
          have heq := Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
          have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
          rw [heq, hφ_ker, natCard_subgroupOf_eq inf_le_left, hAcard] at hmul
          exact hmul.symm
        have hrange_le : Nat.card ↥φ.range ≤ Nat.card ↥CA := by
          rw [← natCard_subgroupOf_eq (A := CA) (B := A) inf_le_left]
          exact Nat.card_le_card_of_injective (Subgroup.inclusion hφ_range)
            (Subgroup.inclusion_injective hφ_range)
        have hCA_ne16 : Nat.card ↥CA ≠ 16 := by
          intro h16
          let _ : Fintype ↥CA := Fintype.ofFinite ↥CA
          let _ : Fintype ↥A := Fintype.ofFinite ↥A
          have hCA_eq : CA = A := by
            by_contra hne
            have hlt : CA < A := lt_of_le_of_ne inf_le_left hne
            have hclt := natCard_lt_of_lt hlt
            rw [hAcard] at hclt
            omega
          have hyC : y ∈ C := fun a ha ↦ by
            have haCA : a ∈ CA := hCA_eq ▸ ha
            exact (haCA.2 y rfl).symm
          exact hq1 (hyq ▸ (QuotientGroup.eq_one_iff y).mpr hyC)
        have hCA_dvd : Nat.card ↥CA ∣ 16 := ⟨Nat.card ↥φ.range, by linarith⟩
        have hCA_4_or_8 : Nat.card ↥CA = 4 ∨ Nat.card ↥CA = 8 := by
          have h4_le : 4 ≤ Nat.card ↥CA := by nlinarith
          rcases IsPGroup.iff_card.mp (hG.to_subgroup CA) with ⟨c, hc⟩
          rw [hc] at h4_le hCA_dvd hCA_ne16
          have hc_ge2 : 2 ≤ c := by
            by_contra hc2
            rcases show c = 0 ∨ c = 1 by omega with rfl | rfl <;> norm_num at h4_le
          have hc_le4 : c ≤ 4 :=
            (Nat.pow_le_pow_iff_right (by decide)).mp (Nat.le_of_dvd (by decide) hCA_dvd)
          have hc_ne4 : c ≠ 4 := fun h4 ↦ hCA_ne16 (by rw [h4]; norm_num)
          rcases show c = 2 ∨ c = 3 by omega with rfl | rfl <;> [left; right] <;>
            rw [hc] <;> norm_num
        refine ⟨(Nat.card_congr eCA).symm, hCA_4_or_8, fun hCA4 w hwCA ↦ ?_⟩
        have hrange4 : Nat.card ↥φ.range = 4 := by nlinarith
        have hrange_eq : φ.range = CA.subgroupOf A := by
          let _ : Fintype ↥φ.range := Fintype.ofFinite _
          let _ : Fintype ↥(CA.subgroupOf A) := Fintype.ofFinite _
          by_contra hne
          have hlt := natCard_lt_of_lt (lt_of_le_of_ne hφ_range hne)
          rw [natCard_subgroupOf_eq inf_le_left, hCA4, hrange4] at hlt
          omega
        have hmem : (⟨w, hwCA.1⟩ : ↥A) ∈ φ.range := by
          rw [hrange_eq, Subgroup.mem_subgroupOf]
          exact hwCA
        obtain ⟨⟨a, haA⟩, haeq⟩ := hmem
        exact ⟨a, haA, by rw [← hφ_apply ⟨a, haA⟩]; exact congrArg Subtype.val haeq⟩
      have hcnt_vals : ∀ L : Lset, cnt L = 4 ∨ cnt L = 8 := by
        rintro ⟨L, _, y, hy2, rfl⟩
        have hyq : (y : G ⧸ C) = q := by
          change πAC (y : G ⧸ A) = q
          assumption
        obtain ⟨hcnt_eq, h48, _⟩ := hca_props hy2 hyq
        rw [show cnt ⟨(y : G ⧸ A), _⟩ = Nat.card {x : {x : I // (x.1 : G ⧸ C) = q} //
          (x.1.1 : G ⧸ A) = (y : G ⧸ A)} from rfl, hcnt_eq]
        exact h48
      let Lset4 := {L : Lset // cnt L = 4}
      let Lset8 := {L : Lset // cnt L = 8}
      let fL : {x : I // (x.1 : G ⧸ C) = q} → Lset :=
        fun ⟨⟨x, hx2⟩, hxq⟩ ↦ ⟨(x : G ⧸ A), hxq, x, hx2, rfl⟩
      let _ : Fintype Lset := Fintype.ofFinite Lset
      let _ : Fintype Lset4 := Fintype.ofFinite Lset4
      let _ : Fintype Lset8 := Fintype.ofFinite Lset8
      let eI_sig : {x : I // (x.1 : G ⧸ C) = q} ≃ Σ L : Lset, {x // fL x = L} :=
        { toFun := fun x ↦ ⟨fL x, x, rfl⟩
          invFun := fun ⟨_, x, _⟩ ↦ x
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨_, _, h⟩ ↦ by subst h; rfl }
      have hfiber_cnt : ∀ L : Lset, Nat.card {x // fL x = L} = cnt L := fun L ↦
        Nat.card_congr
          { toFun := fun ⟨x, hx⟩ ↦ ⟨x, congrArg Subtype.val hx⟩
            invFun := fun ⟨x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      have hsum_split : Nat.card {x : I // (x.1 : G ⧸ C) = q} =
          4 * Nat.card Lset4 + 8 * Nat.card Lset8 := by
        rw [Nat.card_congr eI_sig, Nat.card_sigma]
        have hpart : (Finset.univ : Finset Lset) =
            (Finset.univ.filter fun L : Lset ↦ cnt L = 4) ∪
            (Finset.univ.filter fun L : Lset ↦ cnt L = 8) := by
          ext L
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
          exact hcnt_vals L
        have hdisj : Disjoint (Finset.univ.filter fun L : Lset ↦ cnt L = 4)
            (Finset.univ.filter fun L : Lset ↦ cnt L = 8) := by
          rw [Finset.disjoint_filter]
          intro L _ h4 h8; omega
        rw [hpart, Finset.sum_union hdisj]
        have h4sum : ∑ L ∈ Finset.univ.filter (fun L : Lset ↦ cnt L = 4),
            Nat.card {x // fL x = L} = 4 * Nat.card Lset4 := by
          have : ∑ L ∈ Finset.univ.filter (fun L : Lset ↦ cnt L = 4),
              Nat.card {x // fL x = L} =
              ∑ _ ∈ Finset.univ.filter (fun L : Lset ↦ cnt L = 4), 4 :=
            Finset.sum_congr rfl fun L hL ↦ by
              rw [hfiber_cnt L, (Finset.mem_filter.mp hL).2]
          rw [this, Finset.sum_const, smul_eq_mul, mul_comm, ← Fintype.card_subtype,
            ← Nat.card_eq_fintype_card]
        have h8sum : ∑ L ∈ Finset.univ.filter (fun L : Lset ↦ cnt L = 8),
            Nat.card {x // fL x = L} = 8 * Nat.card Lset8 := by
          have : ∑ L ∈ Finset.univ.filter (fun L : Lset ↦ cnt L = 8),
              Nat.card {x // fL x = L} =
              ∑ _ ∈ Finset.univ.filter (fun L : Lset ↦ cnt L = 8), 8 :=
            Finset.sum_congr rfl fun L hL ↦ by
              rw [hfiber_cnt L, (Finset.mem_filter.mp hL).2]
          rw [this, Finset.sum_const, smul_eq_mul, mul_comm, ← Fintype.card_subtype,
            ← Nat.card_eq_fintype_card]
        rw [h4sum, h8sum]
      have hLset4_even : 2 ∣ Nat.card Lset4 := by
        let conjQuot (g : G) : (G ⧸ A) →* (G ⧸ A) :=
          QuotientGroup.map A A (MulAut.conj g).toMonoidHom
            (fun a ha ↦ hAnorm.conj_mem a ha g)
        have hconj_mk : ∀ (g x : G), conjQuot g (x : G ⧸ A) = (g * x * g⁻¹ : G ⧸ A) :=
          fun _ _ ↦ rfl
        have hconj_memL : ∀ (g : ↥C) (L : Lset), conjQuot g.1 L.1 ∈ Lset := by
          rintro ⟨g, hgC⟩ ⟨L, hLq, y, hy2, rfl⟩
          refine ⟨?_, g * y * g⁻¹, by simp [conj_pow, hy2], (hconj_mk g y).symm⟩
          change πAC (conjQuot g (y : G ⧸ A)) = q
          rw [hconj_mk]
          change πAC (y : G ⧸ A) = q at hLq
          have hqg : (g : G ⧸ C) = 1 := (QuotientGroup.eq_one_iff g).mpr hgC
          change ((g * y * g⁻¹ : G) : G ⧸ C) = q
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hqg, one_mul,
            inv_one, mul_one]
          exact hLq
        have hconj_cnt : ∀ (g : ↥C) (L : Lset),
            cnt ⟨conjQuot g.1 L.1, hconj_memL g L⟩ = cnt L := by
          rintro ⟨g, hgC⟩ ⟨L, hLq, y, hy2, hyL⟩
          subst hyL
          let eCnt : {x : {x : I // (x.1 : G ⧸ C) = q} // (x.1.1 : G ⧸ A) = (y : G ⧸ A)} ≃
              {x : {x : I // (x.1 : G ⧸ C) = q} //
                (x.1.1 : G ⧸ A) = conjQuot g (y : G ⧸ A)} :=
            { toFun := fun ⟨⟨⟨x, hx2⟩, hxq⟩, hxL⟩ ↦ ⟨⟨⟨g * x * g⁻¹, by
                change (g * x * g⁻¹) ^ 2 = 1
                rw [conj_pow, (hx2 : x ^ 2 = 1)]
                group⟩, by
                have hqg : (g : G ⧸ C) = 1 := (QuotientGroup.eq_one_iff g).mpr hgC
                change ((g * x * g⁻¹ : G) : G ⧸ C) = q
                rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hqg,
                  one_mul, inv_one, mul_one]
                exact hxq⟩, by
                rw [hconj_mk, ← hxL]
                rfl⟩
              invFun := fun ⟨⟨⟨x, hx2⟩, hxq⟩, hxL⟩ ↦ ⟨⟨⟨g⁻¹ * x * g, by
                change (g⁻¹ * x * g) ^ 2 = 1
                rw [show g⁻¹ * x * g = g⁻¹ * x * (g⁻¹)⁻¹ by rw [inv_inv], conj_pow,
                  (hx2 : x ^ 2 = 1)]
                group⟩, by
                have hqg : (g : G ⧸ C) = 1 := (QuotientGroup.eq_one_iff g).mpr hgC
                change ((g⁻¹ * x * g : G) : G ⧸ C) = q
                rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hqg,
                  inv_one, one_mul, mul_one]
                exact hxq⟩, by
                have h1 := congrArg (conjQuot g⁻¹) hxL
                have hid : ∀ z : G ⧸ A, conjQuot g⁻¹ (conjQuot g z) = z := fun z ↦ by
                  rcases QuotientGroup.mk_surjective z with ⟨u, rfl⟩
                  simp only [hconj_mk]
                  change ((g⁻¹ * (g * u * g⁻¹) * g⁻¹⁻¹ : G) : G ⧸ A) = (u : G ⧸ A)
                  congr 1; group
                rw [hid] at h1
                rw [hconj_mk] at h1
                simpa [inv_inv] using h1⟩
              left_inv := fun _ ↦ Subtype.ext (Subtype.ext (Subtype.ext (by group)))
              right_inv := fun _ ↦ Subtype.ext (Subtype.ext (Subtype.ext (by group))) }
          exact (Nat.card_congr eCnt).symm
        let : MulAction ↥C Lset4 :=
          { smul := fun g L ↦ ⟨⟨conjQuot g.1 L.1.1, hconj_memL g L.1⟩, by
              rw [hconj_cnt g L.1]; exact L.2⟩
            one_smul := fun L ↦ Subtype.ext (Subtype.ext (by
              rcases QuotientGroup.mk_surjective L.1.1 with ⟨u, hu⟩
              change conjQuot 1 L.1.1 = L.1.1
              rw [← hu, hconj_mk]; simp))
            mul_smul := fun g₁ g₂ L ↦ Subtype.ext (Subtype.ext (by
              rcases QuotientGroup.mk_surjective L.1.1 with ⟨u, hu⟩
              change conjQuot (g₁.1 * g₂.1) L.1.1 = conjQuot g₁.1 (conjQuot g₂.1 L.1.1)
              rw [← hu, hconj_mk, hconj_mk]
              change ((g₁.1 * g₂.1 * u * (g₁.1 * g₂.1)⁻¹ : G) : G ⧸ A) =
                conjQuot g₁.1 ((g₂.1 * u * g₂.1⁻¹ : G) : G ⧸ A)
              rw [hconj_mk]
              congr 1; group)) }
        have hmodL := (hG.to_subgroup C).card_modEq_card_fixedPoints (α := Lset4)
        have hfix_even : 2 ∣ Nat.card (MulAction.fixedPoints ↥C Lset4) := by
          have hstep_fix : ∀ L : MulAction.fixedPoints ↥C Lset4,
              ∃ (hmem : L.1.1.1 * (c : G ⧸ A) ∈ Lset),
                cnt ⟨L.1.1.1 * (c : G ⧸ A), hmem⟩ = 4 := by
            rintro ⟨⟨⟨L₀, hLq, y, hy2, hyL⟩, hcnt4⟩, hfix⟩
            subst hyL
            have hfix_c := congrArg (fun z : Lset4 ↦ z.1.1) (hfix ⟨c, hcC⟩)
            change conjQuot c (y : G ⧸ A) = (y : G ⧸ A) at hfix_c
            have hy_inv : y⁻¹ = y := inv_eq_of_mul_eq_one_left (by simpa [sq] using hy2)
            have hycq : (y : G ⧸ C) = q := hLq
            have hwc_A : (y * c) ^ 2 ∈ A := by
              have hc_eq : (y⁻¹ * (c * y * c⁻¹) : G) ∈ A := (QuotientGroup.eq_one_iff _).mp (by
                rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv,
                  show ((c * y * c⁻¹ : G) : G ⧸ A) = (y : G ⧸ A) from hfix_c, inv_mul_cancel])
              have hc_eq' : y * c * y * c⁻¹ ∈ A := by simpa [hy_inv, mul_assoc] using hc_eq
              simpa [sq, mul_assoc] using A.mul_mem hc_eq' hc_sq_A
            have hwc_comm : y * (y * c) ^ 2 = (y * c) ^ 2 * y := by
              have hw_c : (y * c) ^ 2 * c = c * (y * c) ^ 2 := hcC _ hwc_A
              have hw_yc : (y * c) * (y * c) ^ 2 = (y * c) ^ 2 * (y * c) := by simp [sq]; group
              have hmul_c : y * (y * c) ^ 2 * c = (y * c) ^ 2 * y * c := by
                calc y * (y * c) ^ 2 * c = y * ((y * c) ^ 2 * c) := by group
                  _ = y * (c * (y * c) ^ 2) := by rw [hw_c]
                  _ = (y * c) * (y * c) ^ 2 := by group
                  _ = (y * c) ^ 2 * (y * c) := hw_yc
                  _ = (y * c) ^ 2 * y * c := by group
              exact mul_right_cancel hmul_c
            have hCA4 : Nat.card ↥(A ⊓ Subgroup.centralizer ({y} : Set G)) = 4 := by
              obtain ⟨h1, _, _⟩ := hca_props hy2 hycq
              change cnt ⟨(y : G ⧸ A), hLq, y, hy2, rfl⟩ = 4 at hcnt4
              rw [show cnt ⟨(y : G ⧸ A), _⟩ =
                Nat.card {x : {x : I // (x.1 : G ⧸ C) = q} //
                  (x.1.1 : G ⧸ A) = (y : G ⧸ A)} from rfl, h1] at hcnt4
              exact hcnt4
            obtain ⟨_, _, hsurj⟩ := hca_props hy2 hycq
            have hwc_CA : (y * c) ^ 2 ∈ A ⊓ Subgroup.centralizer ({y} : Set G) :=
              ⟨hwc_A, fun u hu ↦ by rw [Set.mem_singleton_iff] at hu; rw [hu]; exact hwc_comm⟩
            obtain ⟨a, haA, ha_eq⟩ := hsurj hCA4 _ hwc_CA
            have hyca_sq : (y * c * a) ^ 2 = 1 := by
              have hyay : y * a * y⁻¹ ∈ A := hAnorm.conj_mem a haA y
              have hc_yay : c⁻¹ * (y * a * y⁻¹) * c = y * a * y⁻¹ := by
                have hc_comm : y * a * y⁻¹ * c = c * (y * a * y⁻¹) := hcC _ hyay
                calc c⁻¹ * (y * a * y⁻¹) * c = c⁻¹ * ((y * a * y⁻¹) * c) := by group
                  _ = c⁻¹ * (c * (y * a * y⁻¹)) := by rw [hc_comm]
                  _ = y * a * y⁻¹ := by group
              have hsq_a : (y * c) ^ 2 * (y * a * y⁻¹ * a) = 1 := by
                have hya_sq : y * a * y⁻¹ * a = (y * a) ^ 2 := by rw [hy_inv, sq]; group
                rw [hya_sq, ha_eq, ← sq, hAelem.2 _ hwc_A]
              calc (y * c * a) ^ 2
                  = (y * c) * a * (y * c) * a := by rw [sq]; group
                _ = (y * c) ^ 2 * (c⁻¹ * (y⁻¹ * a * y) * c) * a := by rw [sq]; group
                _ = (y * c) ^ 2 * (c⁻¹ * (y * a * y⁻¹) * c) * a := by rw [hy_inv]
                _ = (y * c) ^ 2 * (y * a * y⁻¹ * a) := by rw [hc_yay]; group
                _ = 1 := hsq_a
            have hyca_mk : ((y * c * a : G) : G ⧸ A) = (y : G ⧸ A) * (c : G ⧸ A) := by
              rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul,
                (QuotientGroup.eq_one_iff a).mpr haA, mul_one]
            have hyca_q : πAC ((y : G ⧸ A) * (c : G ⧸ A)) = q := by
              rw [← hyca_mk]
              change ((y * c * a : G) : G ⧸ C) = q
              rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul,
                (QuotientGroup.eq_one_iff c).mpr hcC,
                (QuotientGroup.eq_one_iff a).mpr (hAC haA), mul_one, mul_one]
              exact hycq
            refine ⟨⟨hyca_q, y * c * a, hyca_sq, hyca_mk⟩, ?_⟩
            obtain ⟨h1, _, _⟩ := hca_props hyca_sq (by
              rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul,
                (QuotientGroup.eq_one_iff c).mpr hcC,
                (QuotientGroup.eq_one_iff a).mpr (hAC haA), mul_one, mul_one]
              exact hycq)
            have hCA_eq : A ⊓ Subgroup.centralizer ({y * c * a} : Set G) =
                A ⊓ Subgroup.centralizer ({y} : Set G) := by
              ext u
              simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff]
              refine and_congr_right fun huA ↦ ⟨fun hu z hz ↦ ?_, fun hu z hz ↦ ?_⟩
              · rw [hz]
                have h1 := hu (y * c * a) rfl
                have huc : u * c = c * u := hcC u huA
                have hua : u * a = a * u := congrArg Subtype.val
                  (hAelem.1.is_comm.comm ⟨u, huA⟩ ⟨a, haA⟩)
                calc y * u = (y * c * a) * u * a⁻¹ * c⁻¹ := by
                      rw [mul_assoc (y * c) a u, ← hua, ← mul_assoc (y * c) u a,
                        mul_assoc y c u, ← huc]; group
                  _ = u * (y * c * a) * a⁻¹ * c⁻¹ := by rw [h1]
                  _ = u * y := by group
              · rw [hz]
                have h1 := hu y rfl
                have huc : u * c = c * u := hcC u huA
                have hua : u * a = a * u := congrArg Subtype.val
                  (hAelem.1.is_comm.comm ⟨u, huA⟩ ⟨a, haA⟩)
                calc (y * c * a) * u = y * c * (a * u) := mul_assoc _ _ _
                  _ = y * c * (u * a) := by rw [← hua]
                  _ = y * (c * u) * a := by group
                  _ = y * (u * c) * a := by rw [← huc]
                  _ = (y * u) * c * a := by group
                  _ = u * y * c * a := by rw [h1]
                  _ = u * (y * c * a) := by group
            change Nat.card {x : {x : I // (x.1 : G ⧸ C) = q} //
              (x.1.1 : G ⧸ A) = (y : G ⧸ A) * (c : G ⧸ A)} = 4
            rw [← hyca_mk, h1, hCA_eq, hCA4]
          let invL : MulAction.fixedPoints ↥C Lset4 → MulAction.fixedPoints ↥C Lset4 :=
            fun L ↦ ⟨⟨⟨L.1.1.1 * (c : G ⧸ A), (hstep_fix L).1⟩, (hstep_fix L).2⟩, fun g ↦ by
              apply Subtype.ext; apply Subtype.ext
              have hfixg := congrArg (fun z : Lset4 ↦ z.1.1) (L.2 g)
              have hcm : conjQuot g.1 (L.1.1.1 * (c : G ⧸ A)) =
                  conjQuot g.1 L.1.1.1 * conjQuot g.1 (c : G ⧸ A) := map_mul _ _ _
              have hc_fix : conjQuot g.1 (c : G ⧸ A) = (c : G ⧸ A) := by
                rw [hconj_mk]
                exact (QuotientGroup.eq_iff_div_mem.mpr (by
                  rw [div_eq_mul_inv]
                  simpa [mul_assoc] using A.inv_mem (hc_cent g.1 g.2))).symm
              change conjQuot g.1 (L.1.1.1 * (c : G ⧸ A)) = L.1.1.1 * (c : G ⧸ A)
              rw [hcm, hc_fix]
              rw [show conjQuot g.1 L.1.1.1 = L.1.1.1 from hfixg]⟩
          refine even_of_invol_fpf invL (fun L ↦ ?_) (fun L hL ↦ ?_)
          · apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
            change L.1.1.1 * (c : G ⧸ A) * (c : G ⧸ A) = L.1.1.1
            rw [mul_assoc, ← QuotientGroup.mk_mul, ← sq, (QuotientGroup.eq_one_iff _).mpr hc_sq_A,
              mul_one]
          · have heq := congrArg (fun z : MulAction.fixedPoints ↥C Lset4 ↦ z.1.1.1) hL
            change L.1.1.1 * (c : G ⧸ A) = L.1.1.1 at heq
            have hc1 : (c : G ⧸ A) = 1 := mul_left_cancel (heq.trans (mul_one L.1.1.1).symm)
            exact hc_nA ((QuotientGroup.eq_one_iff c).mp hc1)
        exact Nat.modEq_zero_iff_dvd.mp (hmodL.trans (Nat.modEq_zero_iff_dvd.mpr hfix_even))
      rw [hsum_split]
      obtain ⟨k4, hk4⟩ := hLset4_even
      rw [hk4]
      exact ⟨k4 + Nat.card Lset8, by ring⟩
  have hF_odd : Nat.card F ≡ 1 [MOD 2] := by
    let I_in := {x : G | x ^ 2 = 1 ∧ x ∈ Z₁}
    let I_out := {x : G | x ^ 2 = 1 ∧ x ∉ Z₁}
    let eI : {x : G | x ^ 2 = 1} ≃ I_in ⊕ I_out :=
      { toFun := fun x ↦ if hx : x.1 ∈ Z₁ then Sum.inl ⟨x.1, x.2, hx⟩
          else Sum.inr ⟨x.1, x.2, hx⟩
        invFun := fun s ↦ match s with
          | Sum.inl ⟨x, h2, _⟩ => ⟨x, h2⟩
          | Sum.inr ⟨x, h2, _⟩ => ⟨x, h2⟩
        left_inv := fun ⟨x, _⟩ ↦ by by_cases hx : x ∈ Z₁ <;> simp [hx]
        right_inv := fun s ↦ by rcases s with ⟨x, h2, hx⟩ | ⟨x, h2, hx⟩ <;> simp [hx] }
    have hI_in_card : Nat.card I_in = 4 := by
      let eZ : ↥Z₁ ≃ I_in :=
        { toFun := fun z ↦ ⟨z.1, hZ₁_ea.2 z.1 z.2, z.2⟩
          invFun := fun z ↦ ⟨z.1, z.2.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Nat.card_congr eZ, hZ₁card]
    let gF : I_out → F := fun ⟨x, hx2, hxnZ⟩ ↦
      let K := Z₁ ⊔ Subgroup.zpowers x
      have hKea : K.IsElemAbelian 2 :=
        (isElemAbelian_two_sup_of_central
          (by
            refine ⟨⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩, fun y hy ↦ ?_⟩
            · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp a.2
              obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp b.2
              rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hm, ← hk, ← zpow_add, add_comm, zpow_add]
            · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hy
              rw [← hm, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx2,
                one_zpow])
          hZ₁_ea hZ₁_cent).mono (sup_comm Z₁ (Subgroup.zpowers x)).le
      have hKcard : Nat.card ↥K = 8 := by
        have hZ₁_norm : Z₁.Normal := Subgroup.ohm_normal
        have hKZ_norm : (Z₁.subgroupOf K).Normal := ⟨fun n hn g ↦ hZ₁_norm.conj_mem n hn g.1⟩
        have hq_card : Nat.card (↥K ⧸ Z₁.subgroupOf K) = 2 := by
          let eb : Bool ≃ (↥K ⧸ Z₁.subgroupOf K) :=
            { toFun := fun b ↦ if b then
                  QuotientGroup.mk ⟨x, (le_sup_right : Subgroup.zpowers x ≤ K)
                    (Subgroup.mem_zpowers x)⟩
                else 1
              invFun := fun q ↦ decide (q ≠ 1)
              left_inv := fun b ↦ by
                cases b with
                | false => simp
                | true =>
                  have hne : QuotientGroup.mk (⟨x, (le_sup_right : Subgroup.zpowers x ≤ K)
                      (Subgroup.mem_zpowers x)⟩ : ↥K) ≠
                      (1 : ↥K ⧸ Z₁.subgroupOf K) := fun h ↦
                    hxnZ ((QuotientGroup.eq_one_iff
                      (⟨x, (le_sup_right : Subgroup.zpowers x ≤ K)
                        (Subgroup.mem_zpowers x)⟩ : ↥K)).mp h)
                  simp [hne]
              right_inv := fun q ↦ by
                rcases QuotientGroup.mk_surjective q with ⟨⟨y, hyK⟩, rfl⟩
                have hmem : ∀ z ∈ K, z ∈ Z₁ ∨ ∃ u ∈ Z₁, z = u * x := by
                  intro z hz
                  have hle : K ≤
                      { carrier := {w | w ∈ Z₁ ∨ ∃ u ∈ Z₁, w = u * x}
                        one_mem' := Or.inl Z₁.one_mem
                        mul_mem' := by
                          rintro a b (ha | ⟨u, hu, rfl⟩) (hb | ⟨v, hv, rfl⟩)
                          · exact Or.inl (Z₁.mul_mem ha hb)
                          · exact Or.inr ⟨a * v, Z₁.mul_mem ha hv, by group⟩
                          · exact Or.inr ⟨u * b, Z₁.mul_mem hu hb, by
                              rw [mul_assoc, ← (hZ₁_cent hb).comm x, ← mul_assoc]⟩
                          · refine Or.inl ?_
                            have hprod : (u * x) * (v * x) = u * v := by
                              calc (u * x) * (v * x) = u * (x * v) * x := by group
                                _ = u * (v * x) * x := by rw [(hZ₁_cent hv).comm x]
                                _ = (u * v) * x ^ 2 := by rw [sq]; group
                                _ = u * v := by rw [hx2, mul_one]
                            rw [hprod]
                            exact Z₁.mul_mem hu hv
                        inv_mem' := by
                          have hx_inv : x⁻¹ = x :=
                            inv_eq_of_mul_eq_one_left (by simpa [sq] using hx2)
                          rintro a (ha | ⟨u, hu, rfl⟩)
                          · exact Or.inl (Z₁.inv_mem ha)
                          · exact Or.inr ⟨u⁻¹, Z₁.inv_mem hu, by
                              rw [mul_inv_rev, hx_inv, (hZ₁_cent (Z₁.inv_mem hu)).comm x]⟩ } :=
                    sup_le (fun z hz ↦ Or.inl hz) (fun z hz ↦ by
                      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
                      rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
                      · left
                        have hx2z : x ^ (2 : ℤ) = 1 := by simpa using hx2
                        have : x ^ k = 1 := by
                          rw [hm, ← two_mul, zpow_mul, hx2z, one_zpow]
                        rw [this]; exact Z₁.one_mem
                      · right
                        refine ⟨1, Z₁.one_mem, ?_⟩
                        have hx2z : x ^ (2 : ℤ) = 1 := by simpa using hx2
                        rw [one_mul, hm, zpow_add, zpow_one, zpow_mul, hx2z,
                          one_zpow, one_mul])
                  exact hle hz
                rcases hmem y hyK with hyZ | ⟨u, huZ, rfl⟩
                · have h1 : QuotientGroup.mk (⟨y, hyK⟩ : ↥K) = (1 : ↥K ⧸ Z₁.subgroupOf K) :=
                    (QuotientGroup.eq_one_iff _).mpr hyZ
                  simp [h1]
                · have heq : (QuotientGroup.mk (⟨u * x, hyK⟩ : ↥K) : ↥K ⧸ Z₁.subgroupOf K) =
                      QuotientGroup.mk (⟨x, (le_sup_right : Subgroup.zpowers x ≤ K)
                        (Subgroup.mem_zpowers x)⟩ : ↥K) := by
                    symm
                    rw [QuotientGroup.eq]
                    change x⁻¹ * (u * x) ∈ Z₁
                    rw [(hZ₁_cent huZ).comm x]
                    simpa using huZ
                  have hne_x : (QuotientGroup.mk (⟨x, (le_sup_right : Subgroup.zpowers x ≤ K)
                        (Subgroup.mem_zpowers x)⟩ : ↥K) : ↥K ⧸ Z₁.subgroupOf K) ≠ 1 := fun h ↦
                    hxnZ ((QuotientGroup.eq_one_iff
                      (⟨x, (le_sup_right : Subgroup.zpowers x ≤ K)
                        (Subgroup.mem_zpowers x)⟩ : ↥K)).mp h)
                  simp [heq, hne_x] }
          rw [← Nat.card_congr eb, Nat.card_eq_fintype_card, Fintype.card_bool]
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Z₁.subgroupOf K)
        rw [hq_card, natCard_subgroupOf_eq le_sup_left, hZ₁card] at hmul
        exact hmul
      ⟨K, hKea, hKcard, le_sup_left⟩
    have hfiber_four : ∀ K : F, Nat.card {x : I_out // gF x = K} = 4 := by
      rintro ⟨K, hKea, hKcard, hZK⟩
      let eK : {x : K // x.1 ∉ Z₁} ≃ {x : I_out // gF x = ⟨K, hKea, hKcard, hZK⟩} :=
        { toFun := fun ⟨⟨x, hxK⟩, hxnZ⟩ ↦ ⟨⟨x, hKea.2 x hxK, hxnZ⟩, by
            apply Subtype.ext
            dsimp only [gF]
            have hle : Z₁ ⊔ Subgroup.zpowers x ≤ K :=
              sup_le hZK (Subgroup.zpowers_le.mpr hxK)
            let _ : Fintype ↥(Z₁ ⊔ Subgroup.zpowers x) := Fintype.ofFinite _
            let _ : Fintype ↥K := Fintype.ofFinite _
            by_contra hne
            have hlt := natCard_lt_of_lt (lt_of_le_of_ne hle hne)
            have hc : Nat.card ↥(Z₁ ⊔ Subgroup.zpowers x) = 8 :=
              (gF ⟨x, hKea.2 x hxK, hxnZ⟩).2.2.1
            omega⟩
          invFun := fun ⟨⟨x, _, hxnZ⟩, hgf⟩ ↦ ⟨⟨x, by
            have hsup : Z₁ ⊔ Subgroup.zpowers x = K := congrArg Subtype.val hgf
            rw [← hsup]
            exact (le_sup_right : Subgroup.zpowers x ≤ Z₁ ⊔ Subgroup.zpowers x)
              (Subgroup.mem_zpowers x)⟩, hxnZ⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Nat.card_congr eK]
      let eSplit : ↥K ≃ ↥Z₁ ⊕ {x : K // x.1 ∉ Z₁} :=
        { toFun := fun x ↦ if hx : x.1 ∈ Z₁ then Sum.inl ⟨x.1, hx⟩ else Sum.inr ⟨x, hx⟩
          invFun := Sum.elim (fun z ↦ ⟨z.1, hZK z.2⟩) Subtype.val
          left_inv := fun x ↦ by by_cases hx : x.1 ∈ Z₁ <;> simp [hx]
          right_inv := fun s ↦ by
            rcases s with ⟨z, hz⟩ | ⟨x, hx⟩
            · simp [hz]
            · simp [hx] }
      have hcard_split := Nat.card_congr eSplit
      rw [Nat.card_sum, hKcard, hZ₁card] at hcard_split
      omega
    let _ : Fintype F := Fintype.ofFinite F
    let eOut_sig : I_out ≃ Σ K : F, {x : I_out // gF x = K} :=
      { toFun := fun x ↦ ⟨gF x, x, rfl⟩
        invFun := fun ⟨_, x, _⟩ ↦ x
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, _, h⟩ ↦ by subst h; rfl }
    have hI_out_card : Nat.card I_out = 4 * Nat.card F := by
      rw [Nat.card_congr eOut_sig, Nat.card_sigma]
      have hsum : ∑ K : F, Nat.card {x : I_out // gF x = K} = ∑ _ : F, 4 :=
        Finset.sum_congr rfl fun K _ ↦ hfiber_four K
      rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm, Finset.card_univ,
        ← Nat.card_eq_fintype_card]
    have hI_card : Nat.card {x : G | x ^ 2 = 1} = 4 + 4 * Nat.card F := by
      rw [Nat.card_congr eI, Nat.card_sum, hI_in_card, hI_out_card]
    obtain ⟨m, hm⟩ := hI_div_eight
    rw [hm] at hI_card
    change Nat.card F % 2 = 1 % 2
    omega
  have hFin :
      Nat.card {K : {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 8} // Z₁ ≤ K.1} ≡
        1 [MOD 2] := by
    let eIn : {K : {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 8} // Z₁ ≤ K.1} ≃ F :=
      { toFun := fun ⟨⟨K, h1, h2⟩, h3⟩ ↦ ⟨K, h1, h2, h3⟩
        invFun := fun ⟨K, h1, h2, h3⟩ ↦ ⟨⟨K, h1, h2⟩, h3⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rwa [Nat.card_congr eIn]
  exact modEq_two_of_partition (fun K : {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 8} ↦
    Z₁ ≤ K.1) hFin hE_out_even

end Papers.arxiv_2201_07504
